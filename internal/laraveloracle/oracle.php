<?php

// Runs Laravel's LazyCollection on the requests of oracle_test.go, one JSON
// object per line on stdin, and answers each on stdout with what the run did:
// the reads of the source, the values the consumer was given, and how the run
// ended. Usage: php oracle.php LARAVEL_DIR, where LARAVEL_DIR is a checkout of
// laravel/framework (scripts/laravel.sh makes one).
//
// Nothing of composer runs. Illuminate's classes load through the PSR-4 maps
// of laravel/framework's composer.json, and the two files of helpers that the
// collections need are required.

declare(strict_types=1);

use Illuminate\Support\LazyCollection;

error_reporting(E_ALL);
set_error_handler(function (int $no, string $message, string $file, int $line): bool {
    throw new ErrorException($message, 0, $no, $file, $line);
});

$laravel = $argv[1] ?? '';
if (! is_file("$laravel/src/Illuminate/Collections/LazyCollection.php")) {
    fwrite(STDERR, "usage: php oracle.php LARAVEL_DIR\n");
    exit(2);
}

// composer.json's "autoload": "psr-4" of laravel/framework.
spl_autoload_register(function (string $class) use ($laravel): void {
    $maps = [
        'Illuminate\\Support\\' => ['Macroable', 'Collections', 'Conditionable', 'Reflection', 'Support'],
        'Illuminate\\' => [''],
    ];
    foreach ($maps as $prefix => $dirs) {
        if (! str_starts_with($class, $prefix)) {
            continue;
        }
        $rest = str_replace('\\', '/', substr($class, strlen($prefix)));
        foreach ($dirs as $dir) {
            $file = $dir === '' ? "$laravel/src/Illuminate/$rest.php" : "$laravel/src/Illuminate/$dir/$rest.php";
            if (is_file($file)) {
                require $file;

                return;
            }
        }
    }
});
require "$laravel/src/Illuminate/Collections/functions.php";
require "$laravel/src/Illuminate/Collections/helpers.php";

// PHP 8.6 has SortDirection. Laravel loads symfony/polyfill-php86 for older
// versions, and this is the same enum.
if (! enum_exists('SortDirection')) {
    eval('enum SortDirection { case Ascending; case Descending; }');
}

/** A source that read past its limit: a source that would go on for ever. */
final class Diverged extends Exception
{
}

/** What the run did, in order: "r" for a read, "y:v:t" or "y:v:f" for a value given to the consumer. */
final class Log
{
    /** @var list<string> */
    public static array $events = [];
}

// A function of the generator, as oracle_test.go's fn: x, x + c, x * c, -x, x % m
// (with Go's sign, which is PHP's), or outer(inner(x)).
function fn_of(array $f): Closure
{
    return match ($f['f']) {
        'id' => fn (int $x): int => $x,
        'add' => fn (int $x): int => $x + $f['c'],
        'mul' => fn (int $x): int => $x * $f['c'],
        'neg' => fn (int $x): int => -$x,
        'rem' => fn (int $x): int => $x % $f['m'],
        'comp' => (function () use ($f): Closure {
            $outer = fn_of($f['outer']);
            $inner = fn_of($f['inner']);

            return fn (int $x): int => $outer($inner($x));
        })(),
    };
}

// A predicate of the generator, as oracle_test.go's pred.
function pred_of(array $p): Closure
{
    return match ($p['p']) {
        'true' => fn (int $x): bool => true,
        'false' => fn (int $x): bool => false,
        'lt' => fn (int $x): bool => $x < $p['t'],
        'gt' => fn (int $x): bool => $x > $p['t'],
        'rem' => fn (int $x): bool => $x % $p['m'] === $p['r'],
        'not' => (function () use ($p): Closure {
            $q = pred_of($p['q']);

            return fn (int $x): bool => ! $q($x);
        })(),
        'and' => (function () use ($p): Closure {
            [$a, $b] = [pred_of($p['a']), pred_of($p['b'])];

            return fn (int $x): bool => $a($x) && $b($x);
        })(),
        'or' => (function () use ($p): Closure {
            [$a, $b] = [pred_of($p['a']), pred_of($p['b'])];

            return fn (int $x): bool => $a($x) || $b($x);
        })(),
    };
}

// What a callback reads of a value and its key: the value, the key, or their
// sum. Laravel passes the value first.
function sel_of(?string $sel): Closure
{
    return match ($sel ?? 'value') {
        'value' => fn (int $v, int $k): int => $v,
        'key' => fn (int $v, int $k): int => $k,
        'sum' => fn (int $v, int $k): int => $k + $v,
    };
}

// ChunkWhile's keep, as oracle_test.go's keep, asked of a value and the chunk so far.
function keep_of(array $k): Closure
{
    return match ($k['keep']) {
        'always' => fn ($v, $key, $chunk): bool => true,
        'never' => fn ($v, $key, $chunk): bool => false,
        'ascending' => fn ($v, $key, $chunk): bool => $v >= $chunk->last(),
        'shorter' => fn ($v, $key, $chunk): bool => $chunk->count() < $k['k'],
        'sumBelow' => fn ($v, $key, $chunk): bool => $chunk->sum() + $v <= $k['t'],
        'sameParity' => fn ($v, $key, $chunk): bool => $v % 2 === $chunk->first() % 2,
    };
}

function source_of(array $s): LazyCollection
{
    if ($s['kind'] === 'list') {
        $items = $s['items'];

        return new LazyCollection(function () use ($items) {
            foreach ($items as $v) {
                Log::$events[] = 'r';
                yield $v;
            }
        });
    }
    [$start, $step, $limit] = [$s['start'], $s['step'], $s['limit']];

    return new LazyCollection(function () use ($start, $step, $limit) {
        for ($i = 0, $v = $start; ; $i++, $v += $step) {
            if ($i === $limit) {
                throw new Diverged;
            }
            Log::$events[] = 'r';
            yield $v;
        }
    });
}

function apply_op(LazyCollection $c, array $op): LazyCollection
{
    $sel = sel_of($op['sel'] ?? null);
    $f = isset($op['f']) ? fn_of($op['f']) : null;
    $p = isset($op['pred']) ? pred_of($op['pred']) : null;
    $by = fn ($v, $k) => $f($sel($v, $k));
    $match = fn ($v, $k) => $p($sel($v, $k));

    return match ($op['op']) {
        'map' => $c->map($by),
        'filter' => $c->filter($match),
        'reject' => $c->reject($match),
        'take' => $c->take($op['n']),
        'skip' => $c->skip($op['n']),
        'takeWhile' => $c->takeWhile($match),
        'takeUntil' => $c->takeUntil($match),
        'skipWhile' => $c->skipWhile($match),
        'skipUntil' => $c->skipUntil($match),
        'reverse' => $c->reverse(),
        'sortBy' => $c->sortBy($by),
        'sortByDesc' => $c->sortByDesc($by),
        'unique' => $c->unique($by),
        'nth' => $c->nth($op['step'], $op['offset']),
        'multiply' => $c->multiply($op['n']),
        'pad' => $c->pad($op['size'], $op['fill']),
        'slice' => $c->slice($op['offset'], $op['length']),
        'forPage' => $c->forPage($op['page'], $op['perPage']),
    };
}

// A value, a pair or a group as oracle_test.go writes it.
function show(bool $keyed, $k, $v): string
{
    if (is_iterable($v)) {
        $parts = [];
        foreach ($v as $gk => $gv) {
            $parts[] = $keyed ? "$gk,$gv" : (string) $gv;
        }

        return '['.implode($keyed ? ';' : ',', $parts).']';
    }

    return $keyed ? "$k,$v" : (string) $v;
}

// A float as oracle_test.go writes it: its IEEE 754 bits in hex. gophper's PHP
// is 32-bit, so the bits do not fit in an int.
function show_float(float $f): string
{
    return 'f:'.bin2hex(pack('E', $f));
}

function show_result($r): string
{
    return match (true) {
        $r === null => 'none',
        is_bool($r) => $r ? 'true' : 'false',
        is_float($r) => show_float($r),
        is_int($r) => (string) $r,
        is_string($r) => json_encode($r),
    };
}

function term(LazyCollection $c, array $t)
{
    $f = isset($t['f']) ? fn_of($t['f']) : null;
    $p = isset($t['pred']) ? pred_of($t['pred']) : null;
    $sel = sel_of($t['sel'] ?? null);
    $match = fn ($v, $k) => $p($sel($v, $k));

    return match ($t['term']) {
        'first' => $c->first(),
        'firstWhere' => $c->first($match),
        'last' => $c->last(),
        'count' => $c->count(),
        'sum' => $c->sum(fn ($v) => $f($v)),
        // avg, median and percentage return an int when the division is exact,
        // where Go returns a float64. The value is the same.
        'avg' => ($r = $c->avg(fn ($v) => $f($v))) === null ? null : (float) $r,
        'median' => ($r = $c->map(fn ($v) => $f($v))->median()) === null ? null : (float) $r,
        'min' => $c->min(fn ($v) => $f($v)),
        'max' => $c->max(fn ($v) => $f($v)),
        'contains' => $c->contains($match),
        'every' => $c->every($match),
        'reduce' => $c->reduce(fn ($carry, $v) => ($carry * 3 + $f($v)) % 1000003, $t['init']),
        'implode' => $c->implode($t['glue']),
        'join' => (string) $c->join($t['glue'], $t['final']),
        'before' => $c->before($match),
        'after' => $c->after($match),
        'search' => ($r = $c->search($match)) === false ? null : $r,
        'sole' => $c->sole(),
        'isEmpty' => $c->isEmpty(),
        'isNotEmpty' => $c->isNotEmpty(),
        'hasSole' => $c->containsOneItem(),
        'hasMany' => $c->containsManyItems(),
    };
}

function group(LazyCollection $c, array $g): LazyCollection
{
    return match ($g['group']) {
        'chunk' => $c->chunk($g['n']),
        'chunkWhile' => $c->chunkWhile(keep_of($g)),
        'chunkBy' => $c->chunkBy(fn ($v) => fn_of($g['f'])($v)),
        'sliding' => $c->sliding($g['size'], $g['step']),
        'split' => $c->split($g['n']),
        'splitIn' => $c->splitIn($g['n']),
    };
}

function run(array $req): array
{
    Log::$events = [];
    $result = null;
    try {
        $c = source_of($req['source']);
        foreach ($req['ops'] as $op) {
            $c = apply_op($c, $op);
        }
        $end = $req['end'] ?? null;
        if (isset($end['term'])) {
            $result = show_result(term($c, $end));
        } else {
            if (isset($end['group'])) {
                $c = group($c, $end);
            } elseif (($end['end'] ?? null) === 'keys') {
                $c = $c->keys();
            } elseif (($end['end'] ?? null) === 'values') {
                $c = $c->values();
            }
            $pairs = ($end['end'] ?? null) === 'pairs';
            $n = 0;
            foreach ($c as $k => $v) {
                $go = $n !== $req['stop'];
                Log::$events[] = 'y:'.show($pairs, $k, $v).':'.($go ? 't' : 'f');
                if (! $go) {
                    break;
                }
                $n++;
            }
        }
        $outcome = 'returned';
    } catch (Diverged) {
        $outcome = 'diverged';
    } catch (Illuminate\Support\ItemNotFoundException) {
        [$outcome, $result] = ['returned', 'error:notfound'];
    } catch (Illuminate\Support\MultipleItemsFoundException) {
        [$outcome, $result] = ['returned', 'error:multiple'];
    } catch (InvalidArgumentException) {
        $outcome = 'error';
    }

    return ['events' => Log::$events, 'outcome' => $outcome, 'result' => $result];
}

while (($line = fgets(STDIN)) !== false) {
    echo json_encode(run(json_decode($line, true, flags: JSON_THROW_ON_ERROR)), JSON_THROW_ON_ERROR), "\n";
}
