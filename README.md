# Sewing-lemmaet i Lean 4

Maskinsjekket bevis av sewing-lemmaet (Gubinelli 2004; Feyel–de La Pradelle 2006;
Friz–Hairer, *A Course on Rough Paths*, Lemma 4.2) i Lean 4 og Mathlib. Young-integralet og
rough-integralet er med som anvendelser.

Alt er bevist uten `sorry`, og alle hovedresultatene avhenger bare av Leans tre
standardaksiomer (`propext`, `Classical.choice`, `Quot.sound`).

## Innhold (`Sewing.lean`)

| Resultat | Lean-navn |
|---|---|
| Maksimalulikhet for vilkårlige monotone partisjoner | `Sewing.Hyp.maximal` |
| Sewing-lemmaet for en generell modulus ω: eksistens og entydighet | `Sewing.Hyp.exists_sew`, `Sewing.Hyp.sew_unique` |
| Riemann-summer langs vilkårlige partisjoner | `Sewing.Hyp.riemann_sum_le` |
| Hölder-versjonen, β > 1, og konvergens når masken går mot 0 | `Sewing.sewing_holder`, `Sewing.riemann_sum_holder` |
| Young-integralet ∫ Y dX for α + γ > 1 | `Sewing.young_integral` |
| Rough-integralet ∫ Y d𝐗 for α > 1/3 (skalar driver, Chen-relasjon, kontrollert sti) | `Sewing.rough_integral` |

## Utsagnet

Antakelsen er ‖δΞ_{s,u,t}‖ ≤ ω(t − s) for a ≤ s ≤ u ≤ t ≤ b, der
δΞ_{s,u,t} = Ξ_{s,t} − Ξ_{s,u} − Ξ_{u,t}. Modulusen ω er ikke-negativ og monoton og
oppfyller ω(x/2) ≤ θ·ω(x) med θ < 1/2. Da finnes det en entydig bane I med I(a) = 0 og

  ‖I(t) − I(s) − Ξ_{s,t}‖ ≤ 2/(1 − 2θ) · ω(t − s).

For ω(x) = K·x^β er θ = 2^{−β}, og konstanten blir 2/(1 − 2^{1−β}).

## Bevisstrategi

1. **Maksimalulikheten.** Partisjonen splittes i cellen som inneholder midtpunktet. Det gir
   E(L) ≤ 2·E(L/2) + 2·ω(L) og dermed konstanten 2/(1 − 2θ) direkte, uten ζ(β) og uten
   Youngs punktfjerning.
2. **Konstruksjonen.** I(t) er grensen av dyadiske Riemann-summer J_n(t) langs gitteret
   a + j(b − a)/2^n, der siste celle kuttes ved t. Når gitteret forfines, endres J_n(t) med
   høyst ω(b − a)·(2θ)^n, så følgen er Cauchy. Siden I er en bane, kommer additiviteten
   gratis.
3. **Estimatet.** J_n(t) − J_n(s) er Riemann-summen langs gitteret klemt inn i [s, t], pluss
   ett grenseledd fra cellen som inneholder s. Maksimalulikheten kontrollerer summen.
4. **Entydighet.** En bane med ‖f(t) − f(s)‖ ≤ D·ω(t − s) er konstant, fordi
   2^n·ω(x/2^n) ≤ (2θ)^n·ω(x) → 0.

## Bygge

Krever [elan](https://github.com/leanprover/elan). Kjør dette fra prosjektmappen:

```
lake update
lake exe cache get
lake build
```

Prosjektet er festet til Mathlib-commit `a6b5aff` og Lean `v4.37.0-rc1`.

## Lisens

Apache 2.0, samme lisens som Mathlib. Se `LICENSE`.
