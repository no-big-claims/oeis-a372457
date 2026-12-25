# `no-big-claims/oeis-a372457`

Modular Lean `v4.34.1` proof of `OMA.R_oeis_a372457_R2.H2` ($r(7, n) \le r(p, n)$ for $p \in \{31, 37, 43\}$ and **every $n > 128$**, unrestricted; 2 problem-specific modules) built on top of `no-big-claims/twoband` and pinned `openai/math` (`25d68c071b4859f800ddbe07a3d51f37830104d2`).

## Reproduce
```sh
OAI_MATH_DIR=/path/to/openai-math TWOBAND_DIR=/path/to/twoband ./scripts/setup.sh
./scripts/verify.sh
```
