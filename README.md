# The sewing lemma in Lean 4

A machine-checked proof of the sewing lemma (Gubinelli 2004; Feyel–de La Pradelle 2006;
Friz–Hairer, *A Course on Rough Paths*, Lemma 4.2) in Lean 4 with Mathlib, with the Young
integral and the rough integral as applications.

Everything is proved without `sorry`, and all main results depend only on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contents (`Sewing.lean`)

| Result | Lean name |
|---|---|
| Maximal inequality for arbitrary monotone partitions | `Sewing.Hyp.maximal` |
| Sewing lemma for a general modulus ω: existence and uniqueness | `Sewing.Hyp.exists_sew`, `Sewing.Hyp.sew_unique` |
| Riemann sums along arbitrary partitions | `Sewing.Hyp.riemann_sum_le` |
| Hölder version, β > 1, and convergence as the mesh tends to 0 | `Sewing.sewing_holder`, `Sewing.riemann_sum_holder` |
| Young integral ∫ Y dX for α + γ > 1 | `Sewing.young_integral` |
| Rough integral ∫ Y d𝐗 for α > 1/3 (scalar driver, Chen's relation, controlled path) | `Sewing.rough_integral` |

## Statement

Assume ‖δΞ_{s,u,t}‖ ≤ ω(t − s) for a ≤ s ≤ u ≤ t ≤ b, where
δΞ_{s,u,t} = Ξ_{s,t} − Ξ_{s,u} − Ξ_{u,t}. The modulus ω is nonnegative and monotone and
satisfies ω(x/2) ≤ θ·ω(x) with θ < 1/2. Then there is a unique path I with I(a) = 0 and

  ‖I(t) − I(s) − Ξ_{s,t}‖ ≤ 2/(1 − 2θ) · ω(t − s).

For ω(x) = K·x^β we have θ = 2^{−β}, and the constant becomes 2/(1 − 2^{1−β}).

## Proof strategy

1. **Maximal inequality.** Split the partition at the cell containing the midpoint. This
   gives E(L) ≤ 2·E(L/2) + 2·ω(L), and hence the constant 2/(1 − 2θ) directly, without
   ζ(β) and without Young's point-removal argument.
2. **Construction.** I(t) is the limit of dyadic Riemann sums J_n(t) along the grid
   a + j(b − a)/2^n, with the last cell cut off at t. Refining the grid changes J_n(t) by
   at most ω(b − a)·(2θ)^n, so the sequence is Cauchy. Since I is a path, additivity comes
   for free.
3. **Estimate.** J_n(t) − J_n(s) is the Riemann sum along the grid clamped to [s, t], plus
   one boundary term from the cell containing s. The maximal inequality controls the sum.
4. **Uniqueness.** A path with ‖f(t) − f(s)‖ ≤ D·ω(t − s) is constant, since
   2^n·ω(x/2^n) ≤ (2θ)^n·ω(x) → 0.

## Building

Requires [elan](https://github.com/leanprover/elan). From the project directory:

```
lake update
lake exe cache get
lake build
```

The project is pinned to Mathlib commit `a6b5aff` and Lean `v4.37.0-rc1`.

## License

Apache 2.0, the same license as Mathlib. See `LICENSE`.
