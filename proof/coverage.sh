#!/usr/bin/env bash
# Fails when the package exports a function or method that the Coverage
# table of INVARIANTS.md does not list, when the table lists one the package
# does not export, when a row names a claim that is not in the tables above
# it, or when a method is on a type its row does not say. A row is Open until
# a claim covers it, and COVERAGE_STRICT=1 fails on an Open row. Running it
# needs Go, for `go doc`.

set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here/.."

# "<name>|<types>" for each exported name: C for Collection, K for
# KeyedCollection, fn for a package function. A method of TryCollection
# (TC) or TryKeyedCollection (TK) is named Try.<name>, a row of its own: the
# claims of the plain method are not about it.
exported=$(go doc -all . | grep -E '^func ' |
    sed -E 's/^func (\(([a-z]+) ([A-Za-z]+)\[[^]]*\]\) )?([A-Za-z0-9]+).*/\3 \4/' |
    sort -u |
    awk '{
        if (NF == 1) { t = "fn"; n = $1 }
        else if ($1 == "TryCollection") { t = "TC"; n = "Try." $2 }
        else if ($1 == "TryKeyedCollection") { t = "TK"; n = "Try." $2 }
        else { t = ($1 == "Collection") ? "C" : "K"; n = $2 }
        on[n] = on[n] (on[n] == "" ? "" : " ") t
    } END { for (n in on) print n "|" on[n] }' |
    sort)

awk -F'|' -v strict="${COVERAGE_STRICT:-}" '
    function trim(s) { gsub(/^[ \t]+|[ \t]+$/, "", s); return s }
    FNR == NR { want[$1] = $2; next }
    # A claim of the tables above the Coverage table: a row of P, R, V, L or T.
    !incov && $2 ~ /^ *[PRVLT][0-9]+ *$/ { known[trim($2)] = 1 }
    /^## Coverage/ { incov = 1; next }
    /^## / { incov = 0 }
    incov && $2 ~ /^ *`[A-Za-z0-9.]+` *$/ {
        name = trim($2); gsub(/`/, "", name)
        on = trim($3)
        claims = trim($5)
        rows++
        if (name in seen) { print "Coverage lists " name " twice"; bad = 1 }
        seen[name] = 1
        if (!(name in want)) { print "Coverage lists " name ", which the package does not export"; bad = 1 }
        else if (want[name] != on) { print "Coverage says " name " is on \"" on "\", but the package has it on \"" want[name] "\""; bad = 1 }
        if (claims == "") { print "Coverage row of " name " names no claim; write Open when none covers it"; bad = 1 }
        else if (claims == "Open") open++
        else if (claims !~ /^n\/a: ./) {
            m = split(claims, ids, " ")
            for (j = 1; j <= m; j++) if (!(ids[j] in known)) { print "Coverage row of " name " names " ids[j] ", which is not a claim in the tables"; bad = 1 }
        }
    }
    END {
        for (name in want) if (!(name in seen)) { print "Coverage does not list " name " (on " want[name] ")"; bad = 1 }
        if (rows == 0) { print "INVARIANTS.md has no Coverage table"; bad = 1 }
        if (strict != "" && open > 0) { print open " rows of Coverage are Open"; bad = 1 }
        if (bad) exit 1
        print "coverage: " rows " names listed, " open + 0 " Open"
    }' <(printf '%s\n' "$exported") "$here/INVARIANTS.md"
