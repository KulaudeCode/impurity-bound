#!/usr/bin/env bash
# Independent kernel replay of every module of the library with `leanchecker`.
#
# The modules are replayed ONE AT A TIME.  With the Lean v4.36.0 toolchain, `leanchecker` crashes
# (segmentation fault) when a single invocation has to replay several modules — this also happens
# for Mathlib's own modules (e.g. `lake env leanchecker Mathlib.Order.Atoms`, whose name is a
# prefix of other module names).  For the same reason no module of this library may have a name
# that is a prefix of another module's name (e.g. `X.lean` next to a directory `X/`).
set -euo pipefail
cd "$(dirname "$0")/.."
count=0
for f in $(find ImpurityBound -name '*.lean' | sort); do
  m="$(echo "${f%.lean}" | sed 's#/#.#g')"
  lake env leanchecker "$m"
  count=$((count + 1))
done
echo "KERNEL REPLAY OK: $count modules"
