#!/usr/bin/env bash
# Reproducible setup (Lean v4.34.1 + pinned Mathlib + pinned openai/math + no-big-claims/twoband).
# Usage:
#   OAI_MATH_DIR=/path/to/openai-math TWOBAND_DIR=/path/to/twoband ./scripts/setup.sh
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
OAI_COMMIT="25d68c071b4859f800ddbe07a3d51f37830104d2"
OPP_ONLY=0

# 1. Link or fetch pinned openai/math (lean/OAI)
if [[ -n "${OAI_MATH_DIR:-}" ]]; then
  HAVE="$(git -C "$OAI_MATH_DIR" rev-parse HEAD 2>/dev/null || echo none)"
  [[ "$HAVE" == "$OAI_COMMIT" ]] || { echo "ERROR: OAI_MATH_DIR at $HAVE, expected $OAI_COMMIT" >&2; exit 1; }
  ln -sfn "$OAI_MATH_DIR/lean/OAI" "$ROOT/OAI"
else
  if [[ ! -d "$ROOT/.oai-math/.git" ]]; then
    git clone --filter=blob:none --no-checkout https://github.com/openai/math.git "$ROOT/.oai-math"
    git -C "$ROOT/.oai-math" sparse-checkout init --cone
    git -C "$ROOT/.oai-math" sparse-checkout set lean/OAI
  fi
  git -C "$ROOT/.oai-math" fetch --depth 1 origin "$OAI_COMMIT" 2>/dev/null || true
  git -C "$ROOT/.oai-math" checkout "$OAI_COMMIT"
  ln -sfn "$ROOT/.oai-math/lean/OAI" "$ROOT/OAI"
fi

# 2. Link shared TwoBand core modules (unless --opposite-only)
if [[ "$OPP_ONLY" -eq 0 ]]; then
  if [[ -z "${TWOBAND_DIR:-}" ]]; then
    if [[ -d "$ROOT/../twoband/TwoBand/Core" ]]; then
      TWOBAND_DIR="$(cd "$ROOT/../twoband" && pwd)"
    else
      echo "ERROR: Set TWOBAND_DIR=/path/to/no-big-claims/twoband (or place twoband next to this repo)." >&2
      exit 1
    fi
  fi
  for sub in Jets Archimedean Calibration Volume Height Core Quadratic; do
    ln -sfn "$TWOBAND_DIR/TwoBand/$sub" "$ROOT/TwoBand/$sub"
  done
fi

[[ -d "$HOME/.elan/bin" ]] && export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
echo "Setup complete."
