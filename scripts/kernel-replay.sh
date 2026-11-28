#!/usr/bin/env bash
# Independent kernel replay of every module of the library with `leanchecker`.
#
# `leanchecker X` replays every .olean on the search path whose module name has `X` as a
# (component-wise) prefix, and with the Lean v4.36.0 toolchain it crashes (segmentation fault)
# as soon as one invocation has to replay more than one module.  This also happens for Mathlib's
# own modules (e.g. `lake env leanchecker Mathlib.Order.Atoms`).  Therefore:
#
#   * the modules are replayed ONE AT A TIME;
#   * build products of renamed or deleted modules (which Lake never removes, and which a
#     restored CI cache may contain) are deleted first, because they would be matched as well;
#   * apart from the root module `ImpurityBound` (imports only, no declarations, not replayed),
#     no module name of the library may be a prefix of another module name.
set -euo pipefail
cd "$(dirname "$0")/.."

lib=.lake/build/lib/lean
if [ -d "$lib/ImpurityBound" ]; then
  while IFS= read -r o; do
    src="${o#"$lib"/}"
    src="${src%.olean}.lean"
    if [ ! -f "$src" ]; then
      b="${o%.olean}"
      echo "removing stale build product (no source file $src): $o"
      rm -f "$b.olean" "$b.olean.hash" "$b.ilean" "$b.ilean.hash" "$b.trace"
    fi
  done < <(find "$lib/ImpurityBound" -name '*.olean' | sort)
fi

mapfile -t files < <(find ImpurityBound -name '*.lean' | sort)
if [ "${#files[@]}" -eq 0 ]; then
  echo "kernel-replay: no modules found under ImpurityBound/" >&2
  exit 1
fi

count=0
for f in "${files[@]}"; do
  m="$(echo "${f%.lean}" | sed 's#/#.#g')"
  echo "replaying $m"
  lake env leanchecker "$m"
  count=$((count + 1))
done
echo "KERNEL REPLAY OK: $count modules"
