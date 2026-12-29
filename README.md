> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# erdos-820-lean

Standalone zero-Mathlib Lean 4.37.1 formalization proving from-scratch Fermat's Little Theorem, the Fermat lower-bound barrier (`p - 1 | n => p <= H(n)`), unboundedness of `H(n)`, the general common-order obstruction for `H(n) = 3` (including the odd-`n` blockers `11 | n` via `p = 23` and `23 | n` via `p = 47`), and the universal upper bound `H(n) <= 2^n - 1` for Erdos Problem #820.

Author: Jarett Dunn (`@staccoverflow`).

## Context and Exact Scope

Erdos Problem #820 (`google-deepmind/formal-conjectures`, `ErdosProblems/820.lean`) defines `H(n)` as the least `l` such that some `2 <= k < l` satisfies `gcd(k^n - 1, l^n - 1) = 1`. In particular, `H(n) = 3` iff `gcd(2^n - 1, 3^n - 1) = 1`.

The main conjecture (`{n | H n = 3}.Infinite`) remains open. This repository proves unconditionally in standalone Lean 4.37.1 (`import Init` only, zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`, standard axioms only):

- `Erdos820.fermat_pow_mod_eq`: from-scratch Fermat's Little Theorem via the binomial theorem (`a^p % p = a % p`). (Minor comment nit: header line 10 writes `fermat_pow_mod_one` instead of `fermat_pow_mod_eq`.)
- `Erdos820.erdos820_prime_sub_one_dvd_barrier`: for all primes `p` with `(p - 1) | n` and all `l < p`, `not IsGoodL n l` (so `p <= H(n)`).
- `Erdos820.erdos820_H_unbounded`: for all `M`, there exists `n >= 1` such that `not IsGoodL n l` for all `l < M` (`H(n)` is unbounded).
- `Erdos820.erdos820_H_eq_three_order_obstruction`: if `d | n`, `2^d % p = 1`, and `3^d % p = 1` (`p >= 2`), then `not IsGoodPair n 2 3`.
- `Erdos820.erdos820_H_ne_three_explicit_divisors`: if `IsGoodPair n 2 3` (i.e. `H(n) = 3`), then `not (4 | n)`, `not (6 | n)`, `not (10 | n)`, `not (11 | n)`, and `not (23 | n)` (witnessed by `p = 5, 7, 11, 23, 47`; `11 | n` and `23 | n` block infinite families of odd `n`).
- `Erdos820.erdos820_upper_bound`: for all `n >= 2`, `IsGoodPair n 2 (2^n - 1)` (`H(n) <= 2^n - 1`).
- `Erdos820.erdos820_small_values_11_blocked`: `IsGoodPair 1 2 3`, `IsGoodPair 2 2 3`, `IsGoodPair 3 2 3`, and `not IsGoodPair 11 2 3` (odd `n = 11` blocked by `p = 23`).

## Verification

Toolchain: Lean `4.37.1`.

```sh
lean -DautoImplicit=false Erdos820.lean
shasum -a 256 -c SHA256SUMS.txt
```

Axiom audit output (all 7/7 theorems):

- `Erdos820.fermat_pow_mod_eq`: `[propext, Classical.choice, Quot.sound]`
- `Erdos820.erdos820_prime_sub_one_dvd_barrier`: `[propext, Classical.choice, Quot.sound]`
- `Erdos820.erdos820_H_unbounded`: `[propext, Classical.choice, Quot.sound]`
- `Erdos820.erdos820_H_eq_three_order_obstruction`: `[propext, Classical.choice, Quot.sound]`
- `Erdos820.erdos820_H_ne_three_explicit_divisors`: `[propext, Classical.choice, Quot.sound]`
- `Erdos820.erdos820_upper_bound`: `[propext, Classical.choice, Quot.sound]`
- `Erdos820.erdos820_small_values_11_blocked`: `[propext, Classical.choice, Quot.sound]`

No `sorry`, no `native_decide`, no custom axioms, no Mathlib, and no warnings.

## License

MIT. See [LICENSE](LICENSE).
