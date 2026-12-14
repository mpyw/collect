import Collect.Terminals

/-!
# Laravel's LazyCollection, ported from its source

This is a port of what `Illuminate\Support\LazyCollection` does, made from
laravel/framework v13.46.0 (commit 7129f8a3). Each definition names the file
and the lines it comes from, under `src/Illuminate/Collections/`. It is not a
port of collect: the oracle test, `internal/laraveloracle`, holds this port to
Laravel itself on generated inputs, and collect to both.

A LazyCollection holds a generator function. Iterating it runs the function,
and a method's generator pulls from the one before it. PHP's `foreach` over a
generator is the loop of `forRange`: a read of the source is a step of the
generator, `yield` hands one value to the consumer, and a consumer's `break`
ends the loop, so that the generators are dropped where they stand. A method
written with `$iterator->valid()` and `$iterator->next()` reads one value at
each `next()`, and the port reads at the same points.

Every value has a key, as in PHP. A generator's `yield $value` with no key
takes the largest int key it yielded so far, plus one, and the port carries
that where a method yields without keys.

| Laravel | Port |
| --- | --- |
| A method that throws `InvalidArgumentException` when it is called | `none`: the chain is never run, as the exception leaves it before any later method is called |
| `passthru`: an eager `Collection` method | `passthru g`: read every value, then yield `g` of the array |
| A method that returns a value | a `Loop`, as for collect's terminal methods |
-/

namespace Collect.Laravel

/-- A key and its value. Every key here is an int. -/
abbrev KV := Int × Int

/-- `$array[$key] = $value`: a key the array has keeps its place and takes the
value, and a new key goes last. -/
def put (a : List KV) (p : KV) : List KV :=
  if a.any (·.1 == p.1) then a.map (fun q => if q.1 == p.1 then p else q) else a ++ [p]

/-- `iterator_to_array($iterator)`, which keeps the keys: the last value of a
key wins, in the place of its first. -/
def toArray (l : List KV) : List KV := l.foldl put []

/-- Values with the keys `0, 1, 2, ...`, as `$new->push(...)` and
`array_slice` without `$preserve_keys` give them. -/
def renumber (l : List Int) : List KV := l.zipIdx.map fun (v, i) => ((i : Int), v)

/-- The source of a list: a generator function that `yield`s each value with
no key, so with the keys `0, 1, 2, ...`. Each value is one read. -/
def listSource (items : List Int) : Proc KV := ofList 0 (renumber items)

/-- An endless source, `start`, `start + step`, ..., cut after `limit` reads. -/
def endlessSource (start step : Int) (limit : Nat) : Proc KV :=
  stream 0 (fun i => some ((i : Int), start + i * step)) limit 0

/-- `LazyCollection::passthru`, LazyCollection.php:1926-1931:
`yield from $this->collect()->$method(...$params)`. `collect()`
(Traits/EnumeratesValues.php:998-1001) is `new Collection($this->all())`, and
`all()` (LazyCollection.php:122-129) is `iterator_to_array` of the iterator.
So it reads every value before it yields any, and yields `g` of the array,
with its keys. -/
def passthru (g : List KV → List KV) (c : Proc KV) : Proc KV :=
  Proc.readAllThen (fun l => g (toArray l)) c

/-- `LazyCollection::map`, LazyCollection.php:805-812:
`foreach ($this as $key => $value) { yield $key => $callback($value, $key); }`. -/
def map (f : KV → Int) (c : Proc KV) : Proc KV :=
  forRange (fun _ p => Ctl.yieldThen (p.1, f p) ()) (fun _ => .done) c ()

/-- `LazyCollection::filter`, LazyCollection.php:446-457:
`if ($callback($value, $key)) { yield $key => $value; }`. -/
def filter (keep : KV → Bool) (c : Proc KV) : Proc KV :=
  forRange (fun _ p => if keep p then Ctl.yieldThen p () else .cont ()) (fun _ => .done) c ()

/-- `reject`, Traits/EnumeratesValues.php:921-930: `filter` of
`! $callback($value, $key)`. -/
def reject (drop : KV → Bool) (c : Proc KV) : Proc KV := filter (fun p => !drop p) c

/-- The loop of `take` for a positive `$limit`, LazyCollection.php:1584-1593:
`while ($limit--) { if (! $iterator->valid()) break; yield ...; if ($limit)
$iterator->next(); }`. The state is how many it yielded. It does not call
`next()` after the last one, so it never reads past it. -/
def takeBody (n : Nat) (i : Nat) (p : KV) : Ctl KV Nat :=
  .emit p (fun b => if b then (if i + 1 = n then .brk else .cont (i + 1)) else .brk)

/-- `LazyCollection::take`, LazyCollection.php:1557-1594. A negative
`$limit` keeps the last `abs($limit)` pairs in a ring buffer as it reads every
value (1559-1575), and yields them in order once the source ends: the port
keeps them all and drops what the ring would have. `$limit` of 0 never enters
the loop, and reads nothing. -/
def take (n : Int) (c : Proc KV) : Proc KV :=
  if n < 0 then Proc.readAllThen (Proc.keepLast n.natAbs) c
  else if n = 0 then .done
  else forRange (takeBody n.toNat) (fun _ => .done) c 0

/-- The two loops of `skip`, LazyCollection.php:1238-1246:
`while ($iterator->valid() && $count--) { $iterator->next(); }`, then
`while ($iterator->valid()) { yield ...; $iterator->next(); }`. The state is
`some $count` in the first loop, and `none` in the second. `$count--` is true
for any count but 0, so a negative count skips every value. -/
def skipBody (s : Option Int) (p : KV) : Ctl KV (Option Int) :=
  match s with
  | some count => if count ≠ 0 then .cont (some (count - 1)) else Ctl.yieldThen p none
  | none => Ctl.yieldThen p none

/-- `LazyCollection::skip`, LazyCollection.php:1234-1249. -/
def skip (n : Int) (c : Proc KV) : Proc KV := forRange skipBody (fun _ => .done) c (some n)

/-- `LazyCollection::takeUntil`, LazyCollection.php:1602-1616:
`foreach ($this as $key => $item) { if ($callback($item, $key)) break;
yield $key => $item; }`. -/
def takeUntil (m : KV → Bool) (c : Proc KV) : Proc KV :=
  forRange (fun _ p => if m p then .brk else Ctl.yieldThen p ()) (fun _ => .done) c ()

/-- `LazyCollection::takeWhile`, LazyCollection.php:1657-1663: `takeUntil`
of `! $callback($item, $key)`. -/
def takeWhile (m : KV → Bool) (c : Proc KV) : Proc KV := takeUntil (fun p => !m p) c

/-- The two loops of `skipWhile`, LazyCollection.php:1274-1284: skip while
the callback is true, then yield every pair. The state is whether it is in the
first loop. -/
def skipWhileBody (m : KV → Bool) (skipping : Bool) (p : KV) : Ctl KV Bool :=
  if skipping && m p then .cont true else Ctl.yieldThen p false

/-- `LazyCollection::skipWhile`, LazyCollection.php:1270-1287. -/
def skipWhile (m : KV → Bool) (c : Proc KV) : Proc KV :=
  forRange (skipWhileBody m) (fun _ => .done) c true

/-- `LazyCollection::skipUntil`, LazyCollection.php:1257-1262: `skipWhile` of
the negation. -/
def skipUntil (m : KV → Bool) (c : Proc KV) : Proc KV := skipWhile (fun p => !m p) c

/-- `LazyCollection::reverse`, LazyCollection.php:1082-1085, passes through to
`Collection::reverse`, Collection.php:1210-1213: `array_reverse($this->items,
true)`, which keeps the keys. -/
def reverse (c : Proc KV) : Proc KV := passthru List.reverse c

/-- `Collection::sortBy`, Collection.php:1606-1636, which
`LazyCollection::sortBy` (LazyCollection.php:1510-1513) passes through to: it
sorts the callback's results with `asort`, or `arsort` when `$descending`,
and keeps the keys. PHP's sort is stable, so pairs with the same result keep
their order. `sortByDesc` (Collection.php:1710-1723) is `sortBy` with
`$descending`. -/
def sortWith (f : KV → Int) (desc : Bool) (a : List KV) : List KV :=
  a.mergeSort fun x y => if desc then decide (f x ≥ f y) else decide (f x ≤ f y)

/-- `LazyCollection::sortBy`, LazyCollection.php:1510-1513. -/
def sortBy (f : KV → Int) (c : Proc KV) : Proc KV := passthru (sortWith f false) c

/-- `LazyCollection::sortByDesc`, LazyCollection.php:1519-1522. -/
def sortByDesc (f : KV → Int) (c : Proc KV) : Proc KV := passthru (sortWith f true) c

/-- The loop of `unique`, LazyCollection.php:1737-1744:
`if (! in_array($id = $callback($item, $key), $exists, $strict)) { yield $key
=> $item; $exists[] = $id; }`. The state is `$exists`. -/
def uniqueBody (f : KV → Int) (seen : List Int) (p : KV) : Ctl KV (List Int) :=
  if seen.contains (f p) then .cont seen else Ctl.yieldThen p (seen ++ [f p])

/-- `LazyCollection::unique`, LazyCollection.php:1731-1746. -/
def unique (f : KV → Int) (c : Proc KV) : Proc KV := forRange (uniqueBody f) (fun _ => .done) c []

/-- `array_slice($array, $offset, $length, true)`: from `$offset`, counted from
the end when negative, take `$length`, or stop `-$length` from the end when
`$length` is negative, or take the rest when it is null. -/
def arraySlice (offset : Int) (length : Option Int) (a : List KV) : List KV :=
  let n : Int := a.length
  let start := if offset < 0 then max 0 (n + offset) else min offset n
  let stop := match length with
    | none => n
    | some l => if l < 0 then max start (n + l) else min n (start + l)
  (a.drop start.toNat).take (stop - start).toNat

/-- `LazyCollection::slice`, LazyCollection.php:1293-1302: a negative
`$offset` or `$length` passes through to `Collection::slice`
(Collection.php:1388-1391, `array_slice` that keeps the keys). Otherwise it is
`skip($offset)`, then `take($length)` when there is a length. -/
def slice (offset : Int) (length : Option Int) (c : Proc KV) : Proc KV :=
  if offset < 0 ∨ (length.getD 0) < 0 then passthru (arraySlice offset length) c
  else match length with
    | none => skip offset c
    | some l => take l (skip offset c)

/-- The loop of `nth`, LazyCollection.php:928-935:
`if ($position % $step === 0) { yield $item; } $position++;`. The state is
`$position` and how many it yielded, as `yield $item` has no key: the
generator numbers them from 0. -/
def nthBody (step : Int) (s : Nat × Nat) (p : KV) : Ctl KV (Nat × Nat) :=
  if (s.1 : Int) % step = 0 then Ctl.yieldThen ((s.2 : Int), p.2) (s.1 + 1, s.2 + 1)
  else .cont (s.1 + 1, s.2)

/-- `LazyCollection::nth`, LazyCollection.php:920-937. A `$step` under 1
throws when it is called. The loop ranges over `$this->slice($offset)`. -/
def nth (step offset : Int) (c : Proc KV) : Option (Proc KV) :=
  if step < 1 then none
  else some (forRange (nthBody step) (fun _ => .done) (slice offset none c) (0, 0))

/-- `Collection::multiply`, Collection.php:923-932:
`for ($i = 0; $i < $multiplier; $i++) { $new->push(...$this->items); }`,
which numbers the values again. -/
def multiplyArray (n : Int) (a : List KV) : List KV :=
  renumber (List.replicate n.toNat (a.map Prod.snd)).flatten

/-- `LazyCollection::multiply`, LazyCollection.php:866-869, passes through to
`Collection::multiply`. -/
def multiply (n : Int) (c : Proc KV) : Proc KV := passthru (multiplyArray n) c

/-- `array_pad($array, $size, $value)`, which `Collection::pad`
(Collection.php:1927-1930) is: a negative `$size` pads at the front. An array
that is padded has its int keys numbered again. -/
def arrayPad (size fill : Int) (a : List KV) : List KV :=
  if size.natAbs ≤ a.length then a
  else
    let pad := List.replicate (size.natAbs - a.length) fill
    let vs := a.map Prod.snd
    renumber (if size < 0 then pad ++ vs else vs ++ pad)

/-- The loop of `pad`, LazyCollection.php:1839-1842:
`yield $index => $item; $yielded++;`. The state is `$yielded` and the largest
int key yielded, from which the generator numbers the `yield $value` that
follow. -/
def padBody (s : Nat × Int) (p : KV) : Ctl KV (Nat × Int) :=
  Ctl.yieldThen p (s.1 + 1, max s.2 p.1)

/-- `while ($yielded++ < $size) { yield $value; }`, LazyCollection.php:1844-1846. -/
def padTail (size fill : Int) (s : Nat × Int) : List KV :=
  (List.range (size.toNat - s.1)).map fun (i : Nat) => (s.2 + 1 + (i : Int), fill)

/-- `LazyCollection::pad`, LazyCollection.php:1830-1849. A negative `$size`
passes through to `Collection::pad`. -/
def pad (size fill : Int) (c : Proc KV) : Proc KV :=
  if size < 0 then passthru (arrayPad size fill) c
  else forRange padBody (fun s => Proc.emitAll (padTail size fill s)) c (0, -1)

/-- `forPage`, Traits/EnumeratesValues.php:528-533:
`$offset = max(0, ($page - 1) * $perPage); return $this->slice($offset,
$perPage);`. -/
def forPage (page perPage : Int) (c : Proc KV) : Proc KV :=
  slice (max 0 ((page - 1) * perPage)) (some perPage) c

/-! ## Methods that yield groups -/

/-- The loops of `chunk`, LazyCollection.php:1410-1430: add the current pair
to the chunk, and yield the chunk when it holds `$size`, before it reads the
next value. A short chunk is yielded when the source ends. -/
def chunkBody (size : Nat) (buf : List KV) (p : KV) : Ctl (List KV) (List KV) :=
  if (put buf p).length < size then .cont (put buf p) else Ctl.yieldThen (put buf p) []

/-- `LazyCollection::chunk`, LazyCollection.php:1396-1432. A `$size` of 0 or
less returns `static::empty()`, which reads nothing. -/
def chunk (size : Int) (c : Proc KV) : Proc (List KV) :=
  if size ≤ 0 then .done
  else forRange (chunkBody size.toNat) (fun buf => if buf.isEmpty then .done else Proc.emitAll [buf]) c []

/-- The loops of `chunkWhile`, LazyCollection.php:1460-1485. The first pair
starts the chunk. Each later pair is asked of with the chunk so far: when the
callback is false, the chunk is yielded and a new one starts. The state is the
chunk, or none before the first pair. -/
def chunkWhileBody (keep : KV → List KV → Bool) (s : Option (List KV)) (p : KV) :
    Ctl (List KV) (Option (List KV)) :=
  match s with
  | none => .cont (some (put [] p))
  | some ch => if keep p ch then .cont (some (put ch p)) else Ctl.yieldThen ch (some (put [] p))

/-- `LazyCollection::chunkWhile`, LazyCollection.php:1457-1486. The last
chunk is yielded when it is not empty. -/
def chunkWhile (keep : KV → List KV → Bool) (c : Proc KV) : Proc (List KV) :=
  forRange (chunkWhileBody keep) (fun s => match s with
    | some ch => Proc.emitAll [ch]
    | none => .done) c none

/-- `chunkBy`, Traits/EnumeratesValues.php:938-945: `chunkWhile` of
`$callback($value, $key) == $callback($chunk->last(), $chunk->keys()->last())`. -/
def chunkBy (f : KV → Int) (c : Proc KV) : Proc (List KV) :=
  chunkWhile (fun p ch => match ch.getLast? with
    | some q => f p == f q
    | none => false) c

/-- The loop of `sliding`, LazyCollection.php:1199-1224. The state is the
chunk and how many values are left to skip. A full chunk is yielded, and then
cut with `array_slice($chunk, $step, null, true)`. When `$step` is more than
`$size`, the next `$step - $size` values are read and skipped. -/
def slidingBody (size step : Nat) (s : List KV × Nat) (p : KV) : Ctl (List KV) (List KV × Nat) :=
  if s.2 > 0 then .cont (s.1, s.2 - 1)
  else if (put s.1 p).length = size then Ctl.yieldThen (put s.1 p) ((put s.1 p).drop step, step - size)
  else .cont (put s.1 p, 0)

/-- `LazyCollection::sliding`, LazyCollection.php:1190-1226. A `$size` or
`$step` under 1 throws when it is called. -/
def sliding (size step : Int) (c : Proc KV) : Option (Proc (List KV)) :=
  if size < 1 ∨ step < 1 then none
  else some (forRange (slidingBody size.toNat step.toNat) (fun _ => .done) c ([], 0))

/-- The groups of `Collection::split`, Collection.php:1401-1434: the first
`count % n` groups have one more value, an empty group is left out, and each
group is an `array_slice` with new keys. -/
def splitGroups (n : Nat) (a : List KV) : List (List KV) :=
  let size := a.length / n
  let remain := a.length % n
  let vs := a.map Prod.snd
  ((List.range n).foldl (fun (acc : List (List KV) × Nat) i =>
    let len := size + (if i < remain then 1 else 0)
    if len = 0 then acc
    else (acc.1 ++ [renumber ((vs.drop acc.2).take len)], acc.2 + len)) ([], 0)).1

/-- `LazyCollection::split`, LazyCollection.php:1310-1317: a count under 1
throws when it is called, and any other passes through to
`Collection::split`, which yields the groups. -/
def split (n : Int) (c : Proc KV) : Option (Proc (List KV)) :=
  if n < 1 then none else some (Proc.readAllThen (fun l => splitGroups n.toNat (toArray l)) c)

/-- `iterator_count`, which `count()` (LazyCollection.php:1864-1871) is: it
reads every value, and then the run goes on as `k` of the count. -/
def countThen : Proc KV → Nat → (Nat → Proc β) → Proc β
  | .done, n, k => k n
  | .diverge, _, _ => .diverge
  | .panic, _, _ => .panic
  | .read t p, n, k => .read t (countThen p n k)
  | .emit _ p, n, k => countThen (p true) (n + 1) k

/-- `LazyCollection::splitIn`, LazyCollection.php:1442-1449:
`$this->chunk((int) ceil($this->count() / $numberOfGroups))`. It counts the
values when it is called, which reads the source once, and `chunk` reads it
again. The oracle iterates it right after the call, so the count's reads are
the first of the run. -/
def splitIn (n : Int) (c : Proc KV) : Option (Proc (List KV)) :=
  if n < 1 then none
  else some (countThen c 0 fun count => chunk (((count : Int) + n - 1) / n) c)

/-! ## Methods that return a value -/

/-- What a method returned, as the oracle writes it: an int, a float, a
string, a bool, `null`, or the exception it threw. -/
inductive Res where
  | int (v : Int)
  | float (f : Float)
  | str (s : String)
  | bool (b : Bool)
  | null
  | notFound
  | multiple

/-- A loop that returns a value and calls nothing the test logs. -/
def loop (init : σ) (body : σ → KV → Step σ Res) (fin : σ → Res) : Loop KV σ Res :=
  { init, body := fun s p => (false, body s p), fin }

/-- `LazyCollection::first`, LazyCollection.php:468-487, with no callback:
`$iterator->valid()` reads the first value, and it returns it. -/
def first (c : Proc KV) : Tm KV Res := (loop () (fun _ p => .ret (.int p.2)) (fun _ => .null)).run c

/-- `first($callback)`, LazyCollection.php:479-484: the first value the
callback is true for. -/
def firstWhere (m : KV → Bool) (c : Proc KV) : Tm KV Res :=
  (loop () (fun _ p => if m p then .ret (.int p.2) else .cont ()) (fun _ => .null)).run c

/-- `LazyCollection::last`, LazyCollection.php:750-761, with no callback: it
reads every value and keeps the last. -/
def last (c : Proc KV) : Tm KV Res :=
  (loop Res.null (fun _ p => .cont (.int p.2)) id).run c

/-- `LazyCollection::count`, LazyCollection.php:1864-1871: `iterator_count`. -/
def count (c : Proc KV) : Tm KV Res :=
  (loop 0 (fun n _ => .cont (n + 1)) (fun n => .int n)).run c

/-- `sum($callback)`, Traits/EnumeratesValues.php:580-587:
`reduce(fn ($result, $item, $key) => $result + $callback($item, $key), 0)`. -/
def sum (f : KV → Int) (c : Proc KV) : Tm KV Res :=
  (loop (0 : Int) (fun s p => .cont (s + f p)) .int).run c

/-- `avg($callback)`, Traits/EnumeratesValues.php:202-216: it sums the results
and counts them in one `reduce`, and divides. PHP divides two ints as doubles
when the division is not exact. -/
def avg (f : KV → Int) (c : Proc KV) : Tm KV Res :=
  (loop ((0 : Int), (0 : Nat)) (fun s p => .cont (s.1 + f p, s.2 + 1))
    (fun s => if s.2 = 0 then .null else .float (Float.ofInt s.1 / Float.ofNat s.2))).run c

/-- `min($callback)`, Traits/EnumeratesValues.php:493-500: `reduce` with
`is_null($result) || $value < $result ? $value : $result`. -/
def minBy (f : KV → Int) (c : Proc KV) : Tm KV Res :=
  (loop (none : Option Int) (fun r p => .cont (match r with
      | none => some (f p)
      | some m => if f p < m then some (f p) else some m))
    (fun r => match r with | some m => .int m | none => .null)).run c

/-- `max($callback)`, Traits/EnumeratesValues.php:510-519: `reduce` with
`is_null($result) || $value > $result ? $value : $result`. -/
def maxBy (f : KV → Int) (c : Proc KV) : Tm KV Res :=
  (loop (none : Option Int) (fun r p => .cont (match r with
      | none => some (f p)
      | some m => if f p > m then some (f p) else some m))
    (fun r => match r with | some m => .int m | none => .null)).run c

/-- `Collection::median`, Collection.php:99-120, of the values, which
`LazyCollection::median` (LazyCollection.php:185-188) reaches through
`collect()`: it sorts them, and takes the middle one, or the average of the
two in the middle. -/
def medianOf (l : List Int) : Res :=
  let s := l.mergeSort (· ≤ ·)
  let n := s.length
  if n = 0 then .null
  else if n % 2 = 1 then .float (Float.ofInt (s.getD (n / 2) 0))
  else .float (Float.ofInt (s.getD (n / 2 - 1) 0 + s.getD (n / 2) 0) / 2)

/-- What `collect()` reads, as a loop that keeps every pair. -/
def readAll (g : List KV → Res) (c : Proc KV) : Tm KV Res :=
  (loop ([] : List KV) (fun buf p => .cont (buf ++ [p])) (fun buf => g (toArray buf))).run c

/-- `LazyCollection::median`, LazyCollection.php:185-188. -/
def median (c : Proc KV) : Tm KV Res := readAll (fun a => medianOf (a.map Prod.snd)) c

/-- `contains($callback)`, LazyCollection.php:245-267: `first($callback,
$placeholder) !== $placeholder`, so it returns at the first match. -/
def contains (m : KV → Bool) (c : Proc KV) : Tm KV Res :=
  (loop () (fun _ p => if m p then .ret (.bool true) else .cont ()) (fun _ => .bool false)).run c

/-- `every($callback)`, Traits/EnumeratesValues.php:306-321: it returns false
at the first value the callback is false for. -/
def every (m : KV → Bool) (c : Proc KV) : Tm KV Res :=
  (loop () (fun _ p => if m p then .cont () else .ret (.bool false)) (fun _ => .bool true)).run c

/-- `reduce($callback, $initial)`, Traits/EnumeratesValues.php:845-854, with
the oracle's callback `($carry * 3 + f($value)) % 1000003`, whose result
depends on the order, and stays in 32 bits. -/
def reduce (f : KV → Int) (init : Int) (c : Proc KV) : Tm KV Res :=
  (loop init (fun r p => .cont ((r * 3 + f p).tmod 1000003)) .int).run c

/-- `implode($glue, $this->items)` of ints, Collection.php:653-666, which
`LazyCollection::implode` (LazyCollection.php:633-636) reaches through
`collect()`. -/
def implodeOf (glue : String) (l : List Int) : String := glue.intercalate (l.map toString)

/-- `LazyCollection::implode`, LazyCollection.php:633-636. -/
def implode (glue : String) (c : Proc KV) : Tm KV Res :=
  readAll (fun a => .str (implodeOf glue (a.map Prod.snd))) c

/-- `Collection::join`, Collection.php:774-795: `implode` when `$finalGlue` is
empty, the empty string for no values, the value for one, and otherwise the
values but the last, joined, then `$finalGlue` and the last. -/
def joinOf (glue final : String) (l : List Int) : String :=
  if final = "" then implodeOf glue l
  else match l.reverse with
    | [] => ""
    | [v] => toString v
    | v :: rest => implodeOf glue rest.reverse ++ final ++ toString v

/-- `LazyCollection::join`, LazyCollection.php:722-725. -/
def join (glue final : String) (c : Proc KV) : Tm KV Res :=
  readAll (fun a => .str (joinOf glue final (a.map Prod.snd))) c

/-- `LazyCollection::before`, LazyCollection.php:1119-1139: the value before
the first match, which is `null` when the first value matches. -/
def before (m : KV → Bool) (c : Proc KV) : Tm KV Res :=
  (loop Res.null (fun prev p => if m p then .ret prev else .cont (.int p.2)) (fun _ => .null)).run c

/-- `LazyCollection::after`, LazyCollection.php:1148-1170: the value after the
first match. -/
def after (m : KV → Bool) (c : Proc KV) : Tm KV Res :=
  (loop false (fun found p => if found then .ret (.int p.2) else .cont (m p)) (fun _ => .null)).run c

/-- `LazyCollection::search`, LazyCollection.php:1094-1110: the key of the
first match, or false, which the oracle writes as `null`. -/
def search (m : KV → Bool) (c : Proc KV) : Tm KV Res :=
  (loop () (fun _ p => if m p then .ret (.int p.1) else .cont ()) (fun _ => .null)).run c

/-- `LazyCollection::sole`, LazyCollection.php:1330-1343, with no filter:
`$this->take(2)->values()->collect()->sole()`, which reads at most two values.
`Collection::sole` (Collection.php:1464-1483) throws `ItemNotFoundException`
for none and `MultipleItemsFoundException` for more than one. -/
def sole (c : Proc KV) : Tm KV Res :=
  readAll (fun a => match a with
    | [] => .notFound
    | [p] => .int p.2
    | _ => .multiple) (take 2 c)

/-- `LazyCollection::isEmpty`, LazyCollection.php:688-691:
`! $this->getIterator()->valid()`, which reads the first value. -/
def isEmpty (c : Proc KV) : Tm KV Res :=
  (loop () (fun _ _ => .ret (.bool false)) (fun _ => .bool true)).run c

/-- `isNotEmpty`, Traits/EnumeratesValues.php:414-417: `! $this->isEmpty()`. -/
def isNotEmpty (c : Proc KV) : Tm KV Res :=
  (loop () (fun _ _ => .ret (.bool true)) (fun _ => .bool false)).run c

/-- `containsOneItem`, LazyCollection.php:700-703, is `hasSole`
(LazyCollection.php:1352-1363), which with no filter is
`$this->take(2)->count() === 1`. -/
def hasSole (c : Proc KV) : Tm KV Res :=
  (loop 0 (fun n _ => .cont (n + 1)) (fun n => .bool (n == 1))).run (take 2 c)

/-- `containsManyItems`, LazyCollection.php:710-713, is `hasMany`
(Traits/EnumeratesValues.php:343-354), which with no filter is
`$this->take(2)->count() === 2`. -/
def hasMany (c : Proc KV) : Tm KV Res :=
  (loop 0 (fun n _ => .cont (n + 1)) (fun n => .bool (n == 2))).run (take 2 c)

/-- `LazyCollection::keys`, LazyCollection.php:732-739: `yield $key`, which
the generator numbers from 0. -/
def keys (c : Proc KV) : Proc KV :=
  forRange (fun (i : Nat) p => Ctl.yieldThen ((i : Int), p.1) (i + 1)) (fun _ => .done) c 0

/-- `LazyCollection::values`, LazyCollection.php:1753-1760: `yield $item`. -/
def values (c : Proc KV) : Proc KV :=
  forRange (fun (i : Nat) p => Ctl.yieldThen ((i : Int), p.2) (i + 1)) (fun _ => .done) c 0

end Collect.Laravel
