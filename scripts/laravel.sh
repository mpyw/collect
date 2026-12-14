#!/usr/bin/env bash
# Fetches the laravel/framework source that the Laravel oracle runs into DIR,
# at the tag that proof/Collect/Laravel.lean cites, and checks its commit.
# It only clones: no code of Laravel's runs, and composer is not used.
#
# Usage: scripts/laravel.sh DIR, then set COLLECT_LARAVEL=DIR.

set -euo pipefail

tag=v13.46.0
commit=7129f8a374a0fa604800440050edb827a3d9113e
dir=${1:?usage: scripts/laravel.sh DIR}

if [ ! -e "$dir" ]; then
    git -c advice.detachedHead=false clone --quiet --depth 1 --branch "$tag" \
        https://github.com/laravel/framework.git "$dir"
fi
if [ "$(git -C "$dir" rev-parse HEAD)" != "$commit" ]; then
    echo "laravel.sh: $dir is not laravel/framework $tag ($commit)" >&2
    exit 1
fi
