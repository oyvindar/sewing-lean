module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# The sewing lemma

Let `E` be a Banach space and `Ξ : ℝ → ℝ → E` a germ on `[a, b]` whose coboundary
`δΞ_{s,u,t} = Ξ_{s,t} - Ξ_{s,u} - Ξ_{u,t}` is small: `‖δΞ_{s,u,t}‖ ≤ ω (t - s)` for
`a ≤ s ≤ u ≤ t ≤ b`, where the modulus `ω` satisfies `ω (x / 2) ≤ θ ω x` with `θ < 1/2`.
The model case is `ω x = K x^β` with `β > 1` (Friz–Hairer, *A Course on Rough Paths*, Lemma 4.2).

Then there is a unique path `I` with `I a = 0` and

  `‖I t - I s - Ξ s t‖ ≤ 2 / (1 - 2θ) · ω (t - s)`,

and Riemann sums `∑ Ξ_{tᵢ,tᵢ₊₁}` along any partition of `[s, t]` approximate `I t - I s`.

## Proof strategy

* `Hyp.maximal`: a Young-type maximal inequality for *arbitrary* monotone partitions, proved by
  splitting the partition at the cell containing the midpoint. This gives the constant
  `2 / (1 - 2θ)` directly (no `ζ(β)` is needed).
* `approx`: dyadic approximations `Jₙ(t) = ∑ⱼ Ξ (xⱼ, clamp t)` along the global grid
  `xⱼ = a + j (b - a) / 2ⁿ`. Refining the grid changes `Jₙ(t)` by at most `ω(b-a) (2θ)ⁿ`, so
  `Jₙ(t)` is Cauchy, and `sew Ξ a b t` is its limit. Being a path, `sew` is automatically
  additive, so no separate additivity argument is needed.
* `Hyp.approx_sub_approx`: `Jₙ(t) - Jₙ(s)` is the Riemann sum of `Ξ` along the grid clamped to
  `[s, t]`, up to one boundary cell; the maximal inequality controls it.
* `Hyp.eq_of_le_ω`: a path with `‖f t - f s‖ ≤ D ω(t - s)` is constant, which gives uniqueness.

## Main results

* `Sewing.Hyp.exists_sew`, `Sewing.Hyp.sew_unique`: the sewing lemma for a general modulus `ω`.
* `Sewing.Hyp.riemann_sum_le`: Riemann sums along arbitrary partitions.
* `Sewing.sewing_holder`, `Sewing.riemann_sum_holder`: the Hölder case `ω x = K x^β`, `β > 1`,
  with constant `2 / (1 - 2^{1-β})`, and convergence of Riemann sums as the mesh tends to `0`.
* `Sewing.young_integral`: the Young integral `∫ Y dX` for `α + γ > 1`.
* `Sewing.rough_integral`: the rough integral `∫ Y d𝐗` of a controlled path against a
  (one-dimensional) `α`-Hölder rough path, `α > 1/3`.
-/

@[expose] public section

open Finset Filter Topology

namespace Sewing

variable {E : Type*} [NormedAddCommGroup E]

/-- The coboundary `δΞ_{s,u,t} = Ξ_{s,t} - Ξ_{s,u} - Ξ_{u,t}`. -/
def delta (Ξ : ℝ → ℝ → E) (s u t : ℝ) : E := Ξ s t - Ξ s u - Ξ u t

/-- Hypotheses of the sewing lemma on `[a, b]`, with modulus `ω` and halving constant `θ`. -/
structure Hyp (Ξ : ℝ → ℝ → E) (a b : ℝ) (ω : ℝ → ℝ) (θ : ℝ) : Prop where
  hab : a ≤ b
  θ_nonneg : 0 ≤ θ
  θ_lt : θ < 1 / 2
  ω_nonneg : ∀ x, 0 ≤ x → 0 ≤ ω x
  ω_mono : ∀ x y, 0 ≤ x → x ≤ y → ω x ≤ ω y
  ω_half : ∀ x, 0 ≤ x → ω (x / 2) ≤ θ * ω x
  delta_le : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b → ‖delta Ξ s u t‖ ≤ ω (t - s)

/-- The constant in the sewing estimate. -/
noncomputable def sewC (θ : ℝ) : ℝ := 2 / (1 - 2 * θ)

/-! ### Dyadic grids -/

/-- The dyadic grid points `a + j (b - a) / 2ⁿ`. -/
noncomputable def grid (a b : ℝ) (n j : ℕ) : ℝ := a + j * ((b - a) / 2 ^ n)

@[simp] lemma grid_zero (a b : ℝ) (n : ℕ) : grid a b n 0 = a := by simp [grid]

@[simp] lemma grid_top (a b : ℝ) (n : ℕ) : grid a b n (2 ^ n) = b := by
  have : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp only [grid, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

lemma grid_two_mul (a b : ℝ) (n j : ℕ) : grid a b (n + 1) (2 * j) = grid a b n j := by
  have : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp only [grid, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp

lemma grid_succ_sub (a b : ℝ) (n j : ℕ) :
    grid a b n (j + 1) - grid a b n j = (b - a) / 2 ^ n := by
  simp only [grid, Nat.cast_add, Nat.cast_one]
  ring

lemma grid_mono {a b : ℝ} (hab : a ≤ b) (n : ℕ) : Monotone (grid a b n) := by
  intro i j hij
  have h : (0 : ℝ) ≤ (b - a) / 2 ^ n := div_nonneg (sub_nonneg.2 hab) (by positivity)
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  simp only [grid]
  nlinarith

lemma le_grid {a b : ℝ} (hab : a ≤ b) (n j : ℕ) : a ≤ grid a b n j := by
  simpa using grid_mono hab n (Nat.zero_le j)

lemma grid_le {a b : ℝ} (hab : a ≤ b) {n j : ℕ} (hj : j ≤ 2 ^ n) : grid a b n j ≤ b := by
  simpa using grid_mono hab n hj

/-- `t` clamped to the `j`-th cell `[xⱼ, xⱼ₊₁]` of the level-`n` grid. -/
noncomputable def cl (a b : ℝ) (n j : ℕ) (t : ℝ) : ℝ :=
  max (grid a b n j) (min t (grid a b n (j + 1)))

/-- The dyadic approximation of the sewn path at level `n`: the Riemann sum of `Ξ` along the
grid points below `t`, with the last cell cut off at `t`. -/
noncomputable def approx (Ξ : ℝ → ℝ → E) (a b : ℝ) (n : ℕ) (t : ℝ) : E :=
  ∑ j ∈ range (2 ^ n), Ξ (grid a b n j) (cl a b n j t)

/-- The sewn path: the limit of the dyadic approximations. -/
noncomputable def sew (Ξ : ℝ → ℝ → E) (a b : ℝ) (t : ℝ) : E :=
  limUnder atTop fun n => approx Ξ a b n t

/-! ### Two combinatorial lemmas -/

lemma sum_range_two_mul (f : ℕ → E) (m : ℕ) :
    ∑ i ∈ range (2 * m), f i = ∑ j ∈ range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    abel

/-- A discrete intermediate value theorem. -/
lemma exists_crossing (p : ℕ → ℝ) {m : ℝ} (h0 : p 0 ≤ m) :
    ∀ n, 0 < n → m ≤ p n → ∃ k < n, p k ≤ m ∧ m ≤ p (k + 1) := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | succ k ih =>
    intro _ hm
    by_cases hk : m ≤ p k
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact ⟨0, Nat.zero_lt_one, h0, hm⟩
      · obtain ⟨j, hj, hj'⟩ := ih hkpos hk
        exact ⟨j, Nat.lt_succ_of_lt hj, hj'⟩
    · exact ⟨k, Nat.lt_succ_self k, (not_le.mp hk).le, hm⟩

namespace Hyp

variable {Ξ : ℝ → ℝ → E} {a b : ℝ} {ω : ℝ → ℝ} {θ : ℝ} (H : Hyp Ξ a b ω θ)
include H

/-! ### Elementary consequences of the hypotheses -/

lemma ω_zero : ω 0 = 0 := by
  have h1 := H.ω_half 0 le_rfl
  have h2 := H.ω_nonneg 0 le_rfl
  have hθ := H.θ_lt
  rw [zero_div] at h1
  refine le_antisymm ?_ h2
  nlinarith [mul_nonneg (sub_nonneg.2 hθ.le) h2]

lemma diag {s : ℝ} (hs : a ≤ s) (hs' : s ≤ b) : Ξ s s = 0 := by
  have h := H.delta_le s s s hs le_rfl le_rfl hs'
  rw [sub_self, H.ω_zero, delta] at h
  have h' : ‖Ξ s s‖ ≤ 0 := by simpa using h
  exact norm_le_zero_iff.mp h'

lemma ω_div_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : ω (x / 2 ^ n) ≤ θ ^ n * ω x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx' : 0 ≤ x / 2 ^ n := by positivity
    calc ω (x / 2 ^ (n + 1)) = ω (x / 2 ^ n / 2) := by rw [pow_succ, div_div]
      _ ≤ θ * ω (x / 2 ^ n) := H.ω_half _ hx'
      _ ≤ θ * (θ ^ n * ω x) := mul_le_mul_of_nonneg_left ih H.θ_nonneg
      _ = θ ^ (n + 1) * ω x := by ring

lemma sewC_nonneg : 0 ≤ sewC θ := div_nonneg (by norm_num) (by linarith [H.θ_lt])

lemma sewC_rel : 2 * θ * sewC θ + 2 = sewC θ := by
  have h : 1 - 2 * θ ≠ 0 := by linarith [H.θ_lt]
  unfold sewC
  field_simp
  ring

/-! ### The maximal inequality -/

/-- **Maximal inequality.** Riemann sums of `Ξ` along any weakly monotone partition
`p 0 ≤ p 1 ≤ ⋯ ≤ p n` inside `[a, b]` are close to `Ξ (p 0) (p n)`. -/
theorem maximal (n : ℕ) : ∀ p : ℕ → ℝ, Monotone p → a ≤ p 0 → p n ≤ b →
    ‖(∑ i ∈ range n, Ξ (p i) (p (i + 1))) - Ξ (p 0) (p n)‖ ≤ sewC θ * ω (p n - p 0) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hp ha hb
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : Ξ (p 0) (p 0) = 0 := H.diag ha hb
    simp [h0, H.ω_zero]
  -- split at the cell containing the midpoint
  have hst : p 0 ≤ p n := hp (Nat.zero_le n)
  obtain ⟨k, hk, hk1, hk2⟩ :=
    exists_crossing p (m := (p 0 + p n) / 2) (by linarith) n hn (by linarith)
  obtain ⟨r, rfl⟩ : ∃ r, n = k + 1 + r := ⟨n - (k + 1), by omega⟩
  have hC0 : 0 ≤ sewC θ := H.sewC_nonneg
  have hsplit : (∑ i ∈ range (k + 1 + r), Ξ (p i) (p (i + 1))) =
      (∑ i ∈ range k, Ξ (p i) (p (i + 1))) + Ξ (p k) (p (k + 1)) +
        ∑ i ∈ range r, Ξ (p (k + 1 + i)) (p (k + 1 + i + 1)) := by
    rw [sum_range_add, sum_range_succ]
  have hpk : p 0 ≤ p k := hp (Nat.zero_le k)
  have hpk1 : p k ≤ p (k + 1) := hp (Nat.le_succ k)
  have hpk1t : p (k + 1) ≤ p (k + 1 + r) := hp (by omega)
  -- the induction hypothesis on the two halves
  have hA : ‖(∑ i ∈ range k, Ξ (p i) (p (i + 1))) - Ξ (p 0) (p k)‖ ≤
      sewC θ * ω (p k - p 0) :=
    ih k (by omega) p hp ha (hpk1.trans (hpk1t.trans hb))
  have hB : ‖(∑ i ∈ range r, Ξ (p (k + 1 + i)) (p (k + 1 + i + 1))) -
      Ξ (p (k + 1)) (p (k + 1 + r))‖ ≤ sewC θ * ω (p (k + 1 + r) - p (k + 1)) :=
    ih r (by omega) (fun i => p (k + 1 + i)) (fun i j hij => hp (by omega))
      (ha.trans (hpk.trans hpk1)) hb
  have hδ1 := H.delta_le (p 0) (p k) (p (k + 1)) ha hpk hpk1 (hpk1t.trans hb)
  have hδ2 := H.delta_le (p 0) (p (k + 1)) (p (k + 1 + r)) ha (hpk.trans hpk1) hpk1t hb
  -- both halves have length at most half of the total length
  have hW : ∀ x, 0 ≤ x → x ≤ (p (k + 1 + r) - p 0) / 2 →
      ω x ≤ θ * ω (p (k + 1 + r) - p 0) := fun x hx hx' =>
    (H.ω_mono _ _ hx hx').trans (H.ω_half _ (by linarith))
  have hA' := hA.trans (mul_le_mul_of_nonneg_left (hW _ (by linarith) (by linarith)) hC0)
  have hB' := hB.trans (mul_le_mul_of_nonneg_left (hW _ (by linarith) (by linarith)) hC0)
  have hδ1' : ‖delta Ξ (p 0) (p k) (p (k + 1))‖ ≤ ω (p (k + 1 + r) - p 0) :=
    hδ1.trans (H.ω_mono _ _ (by linarith) (by linarith))
  have key : (∑ i ∈ range k, Ξ (p i) (p (i + 1))) + Ξ (p k) (p (k + 1)) +
        (∑ i ∈ range r, Ξ (p (k + 1 + i)) (p (k + 1 + i + 1))) - Ξ (p 0) (p (k + 1 + r)) =
      ((∑ i ∈ range k, Ξ (p i) (p (i + 1))) - Ξ (p 0) (p k)) +
        ((∑ i ∈ range r, Ξ (p (k + 1 + i)) (p (k + 1 + i + 1))) -
          Ξ (p (k + 1)) (p (k + 1 + r))) -
        delta Ξ (p 0) (p k) (p (k + 1)) - delta Ξ (p 0) (p (k + 1)) (p (k + 1 + r)) := by
    simp only [delta]; abel
  rw [hsplit, key]
  calc _ ≤ ‖((∑ i ∈ range k, Ξ (p i) (p (i + 1))) - Ξ (p 0) (p k)) +
          ((∑ i ∈ range r, Ξ (p (k + 1 + i)) (p (k + 1 + i + 1))) -
            Ξ (p (k + 1)) (p (k + 1 + r)))‖ +
        ‖delta Ξ (p 0) (p k) (p (k + 1))‖ +
        ‖delta Ξ (p 0) (p (k + 1)) (p (k + 1 + r))‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (sewC θ * (θ * ω (p (k + 1 + r) - p 0)) + sewC θ * (θ * ω (p (k + 1 + r) - p 0))) +
          ω (p (k + 1 + r) - p 0) + ω (p (k + 1 + r) - p 0) :=
        add_le_add (add_le_add ((norm_add_le _ _).trans (add_le_add hA' hB')) hδ1') hδ2
    _ = (2 * θ * sewC θ + 2) * ω (p (k + 1 + r) - p 0) := by ring
    _ = sewC θ * ω (p (k + 1 + r) - p 0) := by rw [H.sewC_rel]

/-! ### Dyadic approximations -/

lemma cell_refine {lo mid hi : ℝ} (t : ℝ) (hlo : a ≤ lo) (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (hhi : hi ≤ b) :
    Ξ lo (max lo (min t mid)) + Ξ mid (max mid (min t hi)) - Ξ lo (max lo (min t hi)) =
      -delta Ξ lo (max lo (min t mid)) (max lo (min t hi)) := by
  rcases le_or_gt mid t with ht | ht
  · have hA : max lo (min t mid) = mid := by rw [min_eq_right ht, max_eq_right h1]
    have hB : max mid (min t hi) = max lo (min t hi) := by
      rw [max_eq_right (le_min ht h2), max_eq_right (h1.trans (le_min ht h2))]
    rw [hA, hB, delta]
    abel
  · have hB : max lo (min t hi) = max lo (min t mid) := by
      rw [min_eq_left (ht.le.trans h2), min_eq_left ht.le]
    have hM : max mid (min t hi) = mid := max_eq_left ((min_le_left _ _).trans ht.le)
    have hc : a ≤ max lo (min t mid) := hlo.trans (le_max_left _ _)
    have hc' : max lo (min t mid) ≤ b :=
      max_le (h1.trans (h2.trans hhi)) ((min_le_right _ _).trans (h2.trans hhi))
    rw [hB, hM, delta, H.diag (hlo.trans h1) (h2.trans hhi), H.diag hc hc']
    abel

lemma cell_bound {lo mid hi : ℝ} (t : ℝ) (hlo : a ≤ lo) (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (hhi : hi ≤ b) :
    ‖delta Ξ lo (max lo (min t mid)) (max lo (min t hi))‖ ≤ ω (hi - lo) := by
  have hA : lo ≤ max lo (min t mid) := le_max_left _ _
  have hAB : max lo (min t mid) ≤ max lo (min t hi) := max_le_max le_rfl (min_le_min le_rfl h2)
  have hB : max lo (min t hi) ≤ hi := max_le (h1.trans h2) (min_le_right _ _)
  calc _ ≤ ω (max lo (min t hi) - lo) := H.delta_le _ _ _ hlo hA hAB (hB.trans hhi)
    _ ≤ ω (hi - lo) := H.ω_mono _ _ (by linarith) (by linarith)

/-- Refining the dyadic grid changes the approximation by at most `2ⁿ ω((b - a) / 2ⁿ)`. -/
lemma approx_succ_sub (n : ℕ) (t : ℝ) :
    ‖approx Ξ a b (n + 1) t - approx Ξ a b n t‖ ≤ 2 ^ n * ω ((b - a) / 2 ^ n) := by
  have hsplit : approx Ξ a b (n + 1) t = ∑ j ∈ range (2 ^ n),
      (Ξ (grid a b n j) (max (grid a b n j) (min t (grid a b (n + 1) (2 * j + 1)))) +
        Ξ (grid a b (n + 1) (2 * j + 1))
          (max (grid a b (n + 1) (2 * j + 1)) (min t (grid a b n (j + 1))))) := by
    rw [approx, pow_succ', sum_range_two_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [cl, cl, grid_two_mul, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, grid_two_mul]
  rw [hsplit, approx, ← sum_sub_distrib]
  calc _ ≤ ∑ j ∈ range (2 ^ n), ω ((b - a) / 2 ^ n) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
        have hj' : j + 1 ≤ 2 ^ n := mem_range.mp hj
        have hlo := le_grid H.hab n j
        have h1 : grid a b n j ≤ grid a b (n + 1) (2 * j + 1) := by
          rw [← grid_two_mul a b n j]; exact grid_mono H.hab _ (by omega)
        have h2 : grid a b (n + 1) (2 * j + 1) ≤ grid a b n (j + 1) := by
          rw [← grid_two_mul a b n (j + 1)]; exact grid_mono H.hab _ (by omega)
        have hhi := grid_le H.hab hj'
        rw [cl, H.cell_refine t hlo h1 h2 hhi, norm_neg]
        refine (H.cell_bound t hlo h1 h2 hhi).trans (le_of_eq ?_)
        rw [grid_succ_sub]
    _ = 2 ^ n * ω ((b - a) / 2 ^ n) := by simp

lemma approx_dist_le (n : ℕ) (t : ℝ) :
    dist (approx Ξ a b n t) (approx Ξ a b (n + 1) t) ≤ ω (b - a) * (2 * θ) ^ n := by
  rw [dist_eq_norm, norm_sub_rev]
  refine (H.approx_succ_sub n t).trans ?_
  calc 2 ^ n * ω ((b - a) / 2 ^ n) ≤ 2 ^ n * (θ ^ n * ω (b - a)) :=
        mul_le_mul_of_nonneg_left (H.ω_div_pow (sub_nonneg.2 H.hab) n) (by positivity)
    _ = ω (b - a) * (2 * θ) ^ n := by rw [mul_pow]; ring

lemma cauchySeq_approx (t : ℝ) : CauchySeq fun n => approx Ξ a b n t :=
  cauchySeq_of_le_geometric (2 * θ) (ω (b - a)) (by linarith [H.θ_lt])
    (fun n => H.approx_dist_le n t)

lemma tendsto_approx [CompleteSpace E] (t : ℝ) :
    Tendsto (fun n => approx Ξ a b n t) atTop (𝓝 (sew Ξ a b t)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (H.cauchySeq_approx t))

/-! ### The main estimate -/

/-- Clamping the cell `[x, x']` to `[s, t]` or `[s, t]` to the cell gives the same increment. -/
lemma clamp_swap {x x' s t : ℝ} (hxa : a ≤ x) (hxx' : x ≤ x') (hx'b : x' ≤ b) (hs : a ≤ s)
    (hst : s ≤ t) (ht : t ≤ b) :
    Ξ (max s (min x t)) (max s (min x' t)) = Ξ (max x (min s x')) (max x (min t x')) := by
  rcases le_or_gt t x with hA | hA
  · have e1 : max s (min x t) = t := by rw [min_eq_right hA, max_eq_right hst]
    have e2 : max s (min x' t) = t := by rw [min_eq_right (hA.trans hxx'), max_eq_right hst]
    have e3 : max x (min s x') = x := max_eq_left ((min_le_left _ _).trans (hst.trans hA))
    have e4 : max x (min t x') = x := max_eq_left ((min_le_left _ _).trans hA)
    rw [e1, e2, e3, e4, H.diag (hs.trans hst) ht, H.diag hxa (hxx'.trans hx'b)]
  rcases le_or_gt x' s with hB | hB
  · have e1 : max s (min x t) = s := max_eq_left ((min_le_left _ _).trans (hxx'.trans hB))
    have e2 : max s (min x' t) = s := max_eq_left ((min_le_left _ _).trans hB)
    have e3 : max x (min s x') = x' := by rw [min_eq_right hB, max_eq_right hxx']
    have e4 : max x (min t x') = x' := by rw [min_eq_right (hB.trans hst), max_eq_right hxx']
    rw [e1, e2, e3, e4, H.diag hs (hst.trans ht), H.diag (hxa.trans hxx') hx'b]
  · have e1 : max s (min x t) = max x (min s x') := by
      rw [min_eq_left hA.le, min_eq_left hB.le, max_comm]
    have e2 : max s (min x' t) = max x (min t x') := by
      rw [min_comm x' t, max_eq_right (le_min hst hB.le), max_eq_right (le_min hA.le hxx')]
    rw [e1, e2]

/-- The coboundary term of a cell vanishes unless `s` lies strictly inside the cell. -/
lemma delta_cell_eq_zero {x x' s t : ℝ} (hxa : a ≤ x) (hxx' : x ≤ x') (hx'b : x' ≤ b)
    (hst : s ≤ t) (h : s ≤ x ∨ x' ≤ s) :
    delta Ξ x (max x (min s x')) (max x (min t x')) = 0 := by
  rcases h with h | h
  · have e : max x (min s x') = x := max_eq_left ((min_le_left _ _).trans h)
    rw [e, delta, H.diag hxa (hxx'.trans hx'b)]
    abel
  · have e1 : max x (min s x') = x' := by rw [min_eq_right h, max_eq_right hxx']
    have e2 : max x (min t x') = x' := by rw [min_eq_right (h.trans hst), max_eq_right hxx']
    rw [e1, e2, delta, H.diag (hxa.trans hxx') hx'b]
    abel

/-- The boundary terms in `Jₙ(t) - Jₙ(s)`: at most one cell contributes. -/
lemma boundary_le (n : ℕ) {s t : ℝ} (hst : s ≤ t) :
    ‖∑ j ∈ range (2 ^ n), delta Ξ (grid a b n j) (cl a b n j s) (cl a b n j t)‖ ≤
      ω ((b - a) / 2 ^ n) := by
  set F := (range (2 ^ n)).filter fun j => grid a b n j < s ∧ s < grid a b n (j + 1) with hF
  have hne : ∀ j ∈ range (2 ^ n),
      ‖delta Ξ (grid a b n j) (cl a b n j s) (cl a b n j t)‖ ≠ 0 →
        grid a b n j < s ∧ s < grid a b n (j + 1) := by
    intro j hj hne
    have hj' : j + 1 ≤ 2 ^ n := mem_range.mp hj
    by_contra hc
    apply hne
    have hz : s ≤ grid a b n j ∨ grid a b n (j + 1) ≤ s := by
      by_cases h1 : s ≤ grid a b n j
      · exact Or.inl h1
      · exact Or.inr (not_lt.mp fun h2 => hc ⟨not_le.mp h1, h2⟩)
    rw [cl, cl, H.delta_cell_eq_zero (le_grid H.hab n j) (grid_mono H.hab n (Nat.le_succ j))
      (grid_le H.hab hj') hst hz, norm_zero]
  have hcard : F.card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    simp only [hF, mem_filter] at hi hj
    by_contra hij
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have := grid_mono H.hab n (show i + 1 ≤ j by omega)
      linarith [hi.2.2, hj.2.1]
    · have := grid_mono H.hab n (show j + 1 ≤ i by omega)
      linarith [hj.2.2, hi.2.1]
  have hω0 : 0 ≤ ω ((b - a) / 2 ^ n) :=
    H.ω_nonneg _ (div_nonneg (sub_nonneg.2 H.hab) (by positivity))
  calc _ ≤ ∑ j ∈ range (2 ^ n), ‖delta Ξ (grid a b n j) (cl a b n j s) (cl a b n j t)‖ :=
        norm_sum_le _ _
    _ = ∑ j ∈ F, ‖delta Ξ (grid a b n j) (cl a b n j s) (cl a b n j t)‖ :=
        (sum_filter_of_ne hne).symm
    _ ≤ ∑ j ∈ F, ω ((b - a) / 2 ^ n) := by
        refine sum_le_sum fun j hj => ?_
        have hj' : j + 1 ≤ 2 ^ n := mem_range.mp (mem_filter.mp hj).1
        have hlo := le_grid H.hab n j
        have hhi := grid_le H.hab hj'
        have hle := grid_mono H.hab n (Nat.le_succ j)
        have hS : grid a b n j ≤ cl a b n j s := le_max_left _ _
        have hST : cl a b n j s ≤ cl a b n j t := max_le_max le_rfl (min_le_min hst le_rfl)
        have hT : cl a b n j t ≤ grid a b n (j + 1) := max_le hle (min_le_right _ _)
        calc _ ≤ ω (cl a b n j t - grid a b n j) :=
              H.delta_le _ _ _ hlo hS hST (hT.trans hhi)
          _ ≤ ω (grid a b n (j + 1) - grid a b n j) :=
              H.ω_mono _ _ (by linarith) (by linarith)
          _ = ω ((b - a) / 2 ^ n) := by rw [grid_succ_sub]
    _ = F.card * ω ((b - a) / 2 ^ n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 1 * ω ((b - a) / 2 ^ n) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hω0
    _ = ω ((b - a) / 2 ^ n) := one_mul _

lemma approx_sub_approx (n : ℕ) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    ‖approx Ξ a b n t - approx Ξ a b n s - Ξ s t‖ ≤
      sewC θ * ω (t - s) + ω ((b - a) / 2 ^ n) := by
  have hdecomp : approx Ξ a b n t - approx Ξ a b n s =
      (∑ j ∈ range (2 ^ n),
        Ξ (max s (min (grid a b n j) t)) (max s (min (grid a b n (j + 1)) t))) +
      ∑ j ∈ range (2 ^ n), delta Ξ (grid a b n j) (cl a b n j s) (cl a b n j t) := by
    rw [approx, approx, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j + 1 ≤ 2 ^ n := mem_range.mp hj
    rw [H.clamp_swap (le_grid H.hab n j) (grid_mono H.hab n (Nat.le_succ j)) (grid_le H.hab hj')
      hs hst ht, delta, cl, cl]
    abel
  have hmax := H.maximal (2 ^ n) (fun j => max s (min (grid a b n j) t))
    (fun i j hij => max_le_max le_rfl (min_le_min (grid_mono H.hab n hij) le_rfl))
    (by simp only [grid_zero, min_eq_left (hs.trans hst), max_eq_left hs]; exact hs)
    (by simp only [grid_top, min_eq_right ht, max_eq_right hst]; exact ht)
  simp only [grid_zero, grid_top, min_eq_left (hs.trans hst), max_eq_left hs, min_eq_right ht,
    max_eq_right hst] at hmax
  rw [hdecomp]
  calc _ = ‖((∑ j ∈ range (2 ^ n),
            Ξ (max s (min (grid a b n j) t)) (max s (min (grid a b n (j + 1)) t))) - Ξ s t) +
          ∑ j ∈ range (2 ^ n), delta Ξ (grid a b n j) (cl a b n j s) (cl a b n j t)‖ := by
        congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hmax (H.boundary_le n hst))

/-- **The sewing estimate.** -/
theorem sew_estimate [CompleteSpace E] {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    ‖sew Ξ a b t - sew Ξ a b s - Ξ s t‖ ≤ sewC θ * ω (t - s) := by
  have hlim : Tendsto (fun n => ‖approx Ξ a b n t - approx Ξ a b n s - Ξ s t‖) atTop
      (𝓝 ‖sew Ξ a b t - sew Ξ a b s - Ξ s t‖) :=
    (((H.tendsto_approx t).sub (H.tendsto_approx s)).sub tendsto_const_nhds).norm
  have hbound : Tendsto (fun n : ℕ => sewC θ * ω (t - s) + ω (b - a) * θ ^ n) atTop
      (𝓝 (sewC θ * ω (t - s) + ω (b - a) * 0)) :=
    tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one H.θ_nonneg (by linarith [H.θ_lt])).const_mul _)
  rw [mul_zero, add_zero] at hbound
  refine le_of_tendsto_of_tendsto' hlim hbound fun n => ?_
  refine (H.approx_sub_approx n hs hst ht).trans (add_le_add le_rfl ?_)
  calc ω ((b - a) / 2 ^ n) ≤ θ ^ n * ω (b - a) := H.ω_div_pow (sub_nonneg.2 H.hab) n
    _ = ω (b - a) * θ ^ n := mul_comm _ _

lemma approx_left (n : ℕ) : approx Ξ a b n a = 0 := by
  unfold approx
  refine sum_eq_zero fun j hj => ?_
  have hj' : j + 1 ≤ 2 ^ n := mem_range.mp hj
  rw [cl, min_eq_left (le_grid H.hab n (j + 1)), max_eq_left (le_grid H.hab n j),
    H.diag (le_grid H.hab n j) (grid_le H.hab (by omega))]

theorem sew_left [CompleteSpace E] : sew Ξ a b a = 0 := by
  have h := H.tendsto_approx a
  simp only [H.approx_left] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- **The sewing lemma** (existence). -/
theorem exists_sew [CompleteSpace E] : ∃ I : ℝ → E, I a = 0 ∧
    ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖I t - I s - Ξ s t‖ ≤ sewC θ * ω (t - s) :=
  ⟨sew Ξ a b, H.sew_left, fun _ _ hs hst ht => H.sew_estimate hs hst ht⟩

/-! ### Uniqueness -/

/-- A path whose increments are `O(ω)` is constant (because `2ⁿ ω(x / 2ⁿ) → 0`). -/
lemma eq_of_le_ω {f : ℝ → E} {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖f t - f s‖ ≤ D * ω (t - s))
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : f t = f s := by
  have key : ∀ n : ℕ, ‖f t - f s‖ ≤ D * ω (t - s) * (2 * θ) ^ n := by
    intro n
    have htel := sum_range_sub (fun i => f (grid s t n i)) (2 ^ n)
    simp only [grid_top, grid_zero] at htel
    rw [← htel]
    calc ‖∑ i ∈ range (2 ^ n), (f (grid s t n (i + 1)) - f (grid s t n i))‖
        ≤ ∑ i ∈ range (2 ^ n), D * ω ((t - s) / 2 ^ n) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
          have hi' : i + 1 ≤ 2 ^ n := mem_range.mp hi
          have h := hf (grid s t n i) (grid s t n (i + 1)) (hs.trans (le_grid hst n i))
            (grid_mono hst n (Nat.le_succ i)) ((grid_le hst hi').trans ht)
          rwa [grid_succ_sub] at h
      _ = 2 ^ n * (D * ω ((t - s) / 2 ^ n)) := by simp
      _ ≤ 2 ^ n * (D * (θ ^ n * ω (t - s))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (H.ω_div_pow (sub_nonneg.2 hst) n) hD) (by positivity)
      _ = D * ω (t - s) * (2 * θ) ^ n := by rw [mul_pow]; ring
  have hlim : Tendsto (fun n : ℕ => D * ω (t - s) * (2 * θ) ^ n) atTop
      (𝓝 (D * ω (t - s) * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [H.θ_nonneg])
      (by linarith [H.θ_lt])).const_mul _
  rw [mul_zero] at hlim
  have h0 : ‖f t - f s‖ ≤ 0 := ge_of_tendsto' hlim key
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- **The sewing lemma** (uniqueness): two paths satisfying a sewing estimate agree. -/
theorem sew_unique {I₁ I₂ : ℝ → E} {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (h₁a : I₁ a = 0) (h₂a : I₂ a = 0)
    (h₁ : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖I₁ t - I₁ s - Ξ s t‖ ≤ D₁ * ω (t - s))
    (h₂ : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖I₂ t - I₂ s - Ξ s t‖ ≤ D₂ * ω (t - s))
    {t : ℝ} (ha : a ≤ t) (hb : t ≤ b) : I₁ t = I₂ t := by
  have hf : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖(I₁ - I₂) t - (I₁ - I₂) s‖ ≤ (D₁ + D₂) * ω (t - s) := by
    intro s t hs hst ht
    have e : (I₁ - I₂) t - (I₁ - I₂) s = (I₁ t - I₁ s - Ξ s t) - (I₂ t - I₂ s - Ξ s t) := by
      simp only [Pi.sub_apply]; abel
    rw [e, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h₁ s t hs hst ht) (h₂ s t hs hst ht))
  have h := H.eq_of_le_ω (add_nonneg hD₁ hD₂) hf le_rfl ha hb
  simp only [Pi.sub_apply, h₁a, h₂a, sub_zero] at h
  exact sub_eq_zero.mp h

/-! ### Riemann sums -/

/-- Riemann sums of `Ξ` along any partition approximate the increments of the sewn path. -/
theorem riemann_sum_le [CompleteSpace E] (n : ℕ) (p : ℕ → ℝ) (hp : Monotone p)
    (ha : a ≤ p 0) (hb : p n ≤ b) :
    ‖(∑ i ∈ range n, Ξ (p i) (p (i + 1))) - (sew Ξ a b (p n) - sew Ξ a b (p 0))‖ ≤
      sewC θ * ∑ i ∈ range n, ω (p (i + 1) - p i) := by
  have htel := sum_range_sub (fun i => sew Ξ a b (p i)) n
  rw [← htel, ← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  have hi' : i + 1 ≤ n := mem_range.mp hi
  rw [norm_sub_rev]
  exact H.sew_estimate (ha.trans (hp (Nat.zero_le i))) (hp (Nat.le_succ i)) ((hp hi').trans hb)

end Hyp

/-! ### The Hölder case `ω x = K x^β` with `β > 1` -/

lemma hyp_holder {Ξ : ℝ → ℝ → E} {a b K β : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (hβ : 1 < β)
    (hδ : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b → ‖delta Ξ s u t‖ ≤ K * (t - s) ^ β) :
    Hyp Ξ a b (fun x => K * x ^ β) (1 / 2 ^ β) where
  hab := hab
  θ_nonneg := by positivity
  θ_lt := by
    have h2 : (2 : ℝ) < 2 ^ β := by
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ < 2 ^ β := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hβ
    exact one_div_lt_one_div_of_lt (by norm_num) h2
  ω_nonneg x hx := mul_nonneg hK (Real.rpow_nonneg hx β)
  ω_mono x y hx hxy := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy (by linarith)) hK
  ω_half x hx := by
    show K * (x / 2) ^ β ≤ 1 / 2 ^ β * (K * x ^ β)
    rw [Real.div_rpow hx (by norm_num : (0 : ℝ) ≤ 2)]
    exact le_of_eq (by ring)
  delta_le := hδ

/-- **The sewing lemma, Hölder version** (Friz–Hairer, Lemma 4.2): if
`‖δΞ_{s,u,t}‖ ≤ K |t - s|^β` with `β > 1`, there is a path `I` with `I a = 0` and
`‖I t - I s - Ξ s t‖ ≤ C_β K |t - s|^β`, where `C_β = 2 / (1 - 2^{1-β})`. -/
theorem sewing_holder [CompleteSpace E] {Ξ : ℝ → ℝ → E} {a b K β : ℝ} (hab : a ≤ b)
    (hK : 0 ≤ K) (hβ : 1 < β)
    (hδ : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b → ‖delta Ξ s u t‖ ≤ K * (t - s) ^ β) :
    ∃ I : ℝ → E, I a = 0 ∧ ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖I t - I s - Ξ s t‖ ≤ sewC (1 / 2 ^ β) * K * (t - s) ^ β := by
  obtain ⟨I, hI0, hI⟩ := (hyp_holder hab hK hβ hδ).exists_sew
  exact ⟨I, hI0, fun s t hs hst ht =>
    (hI s t hs hst ht).trans (le_of_eq (by simp only [mul_assoc]))⟩

/-! ### Application: the Young integral -/

/-- **The Young integral.** If `X` is `α`-Hölder, `Y` is `γ`-Hölder and `α + γ > 1`, then
`∫ Y dX` exists: there is a path `I` with `I a = 0` and
`‖I t - I s - Y s • (X t - X s)‖ ≤ C (t - s)^(α + γ)`. -/
theorem young_integral [NormedSpace ℝ E] [CompleteSpace E] {X : ℝ → E} {Y : ℝ → ℝ}
    {a b α γ Mx My : ℝ} (hab : a ≤ b) (hα : 0 < α) (hγ : 0 < γ) (hαγ : 1 < α + γ)
    (hMx : 0 ≤ Mx) (hMy : 0 ≤ My)
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖X t - X s‖ ≤ Mx * (t - s) ^ α)
    (hY : ∀ s t, a ≤ s → s ≤ t → t ≤ b → |Y t - Y s| ≤ My * (t - s) ^ γ) :
    ∃ I : ℝ → E, I a = 0 ∧ ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖I t - I s - Y s • (X t - X s)‖ ≤
        sewC (1 / 2 ^ (α + γ)) * (Mx * My) * (t - s) ^ (α + γ) := by
  apply sewing_holder (Ξ := fun s t => Y s • (X t - X s)) hab (mul_nonneg hMx hMy) hαγ
  intro s u t hs hsu hut ht
  have e : delta (fun s t => Y s • (X t - X s)) s u t = (Y s - Y u) • (X t - X u) := by
    simp only [delta, sub_smul, smul_sub]; abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  have h1 : |Y u - Y s| ≤ My * (t - s) ^ γ :=
    (hY s u hs hsu (hut.trans ht)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hγ.le) hMy)
  have h2 : ‖X t - X u‖ ≤ Mx * (t - s) ^ α :=
    (hX u t (hs.trans hsu) hut ht).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hα.le) hMx)
  calc |Y u - Y s| * ‖X t - X u‖ ≤ (My * (t - s) ^ γ) * (Mx * (t - s) ^ α) :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hMy (Real.rpow_nonneg (by linarith) _))
    _ = Mx * My * (t - s) ^ (α + γ) := by
        rw [Real.rpow_add' (by linarith) (by linarith : (0 : ℝ) < α + γ).ne']; ring

/-- **Riemann sums, Hölder case.** Along any partition of mesh `≤ δ`, the Riemann sums of `Ξ` are
within `C K δ^(β-1) (t - s)` of the increment of the sewn path. Hence
`sew Ξ a b t - sew Ξ a b s = lim_{mesh → 0} ∑ Ξ_{tᵢ,tᵢ₊₁}`. -/
theorem riemann_sum_holder [CompleteSpace E] {Ξ : ℝ → ℝ → E} {a b K β δ : ℝ} (hab : a ≤ b)
    (hK : 0 ≤ K) (hβ : 1 < β)
    (hδ : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b → ‖delta Ξ s u t‖ ≤ K * (t - s) ^ β)
    (n : ℕ) (p : ℕ → ℝ) (hp : Monotone p) (ha : a ≤ p 0) (hb : p n ≤ b)
    (hmesh : ∀ i < n, p (i + 1) - p i ≤ δ) :
    ‖(∑ i ∈ range n, Ξ (p i) (p (i + 1))) - (sew Ξ a b (p n) - sew Ξ a b (p 0))‖ ≤
      sewC (1 / 2 ^ β) * (K * δ ^ (β - 1) * (p n - p 0)) := by
  refine ((hyp_holder hab hK hβ hδ).riemann_sum_le n p hp ha hb).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (hyp_holder hab hK hβ hδ).sewC_nonneg
  rw [← sum_range_sub p n, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' : i < n := mem_range.mp hi
  have h0 : 0 ≤ p (i + 1) - p i := sub_nonneg.2 (hp (Nat.le_succ i))
  have hsplit : (p (i + 1) - p i) ^ β = (p (i + 1) - p i) ^ (β - 1) * (p (i + 1) - p i) := by
    rw [← Real.rpow_add_one' h0 (by linarith : β - 1 + 1 ≠ 0), sub_add_cancel]
  show K * (p (i + 1) - p i) ^ β ≤ K * δ ^ (β - 1) * (p (i + 1) - p i)
  rw [hsplit, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK) h0
  exact Real.rpow_le_rpow h0 (hmesh i hi') (by linarith)

/-! ### Application: the rough integral against a one-dimensional rough path -/

/-- **The rough integral** (scalar driver). Let `(X, 𝕏)` be an `α`-Hölder rough path over `ℝ`
with `α > 1/3`: `|X t - X s| ≤ M (t - s)^α`, `|𝕏 s t| ≤ M (t - s)^(2α)` and Chen's relation
`𝕏 s t = 𝕏 s u + 𝕏 u t + (X u - X s) (X t - X u)`. Let `(Y, Y')` be controlled by `X`:
`‖Y' t - Y' s‖ ≤ M (t - s)^α`, and the remainder `Y t - Y s - (X t - X s) • Y' s` is
`O((t - s)^(2α))`. Then the compensated Riemann sums `Ξ s t = (X t - X s) • Y s + 𝕏 s t • Y' s`
sew to the rough integral `∫ Y d𝐗`, with a `3α`-estimate. -/
theorem rough_integral [NormedSpace ℝ E] [CompleteSpace E] {X : ℝ → ℝ} {𝕏 : ℝ → ℝ → ℝ}
    {Y Y' : ℝ → E} {a b α M : ℝ} (hab : a ≤ b) (hα : 1 / 3 < α) (hM : 0 ≤ M)
    (hchen : ∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
      𝕏 s t = 𝕏 s u + 𝕏 u t + (X u - X s) * (X t - X u))
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → |X t - X s| ≤ M * (t - s) ^ α)
    (h𝕏 : ∀ s t, a ≤ s → s ≤ t → t ≤ b → |𝕏 s t| ≤ M * (t - s) ^ (2 * α))
    (hY' : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖Y' t - Y' s‖ ≤ M * (t - s) ^ α)
    (hR : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖Y t - Y s - (X t - X s) • Y' s‖ ≤ M * (t - s) ^ (2 * α)) :
    ∃ I : ℝ → E, I a = 0 ∧ ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖I t - I s - ((X t - X s) • Y s + 𝕏 s t • Y' s)‖ ≤
        sewC (1 / 2 ^ (3 * α)) * (2 * M ^ 2) * (t - s) ^ (3 * α) := by
  apply sewing_holder (Ξ := fun s t => (X t - X s) • Y s + 𝕏 s t • Y' s) hab (by positivity)
    (by linarith)
  intro s u t hs hsu hut ht
  have e : delta (fun s t => (X t - X s) • Y s + 𝕏 s t • Y' s) s u t =
      -((X t - X u) • (Y u - Y s - (X u - X s) • Y' s)) - 𝕏 u t • (Y' u - Y' s) := by
    simp only [delta]
    rw [hchen s u t hs hsu hut ht]
    module
  have hα0 : 0 < α := by linarith
  have h0 : 0 ≤ t - s := by linarith
  have h1 : |X t - X u| ≤ M * (t - s) ^ α :=
    (hX u t (hs.trans hsu) hut ht).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hα0.le) hM)
  have h2 : ‖Y u - Y s - (X u - X s) • Y' s‖ ≤ M * (t - s) ^ (2 * α) :=
    (hR s u hs hsu (hut.trans ht)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) hM)
  have h3 : |𝕏 u t| ≤ M * (t - s) ^ (2 * α) :=
    (h𝕏 u t (hs.trans hsu) hut ht).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) hM)
  have h4 : ‖Y' u - Y' s‖ ≤ M * (t - s) ^ α :=
    (hY' s u hs hsu (hut.trans ht)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hα0.le) hM)
  have hpow : (t - s) ^ (3 * α) = (t - s) ^ α * (t - s) ^ (2 * α) := by
    rw [show 3 * α = α + 2 * α by ring,
      Real.rpow_add' h0 (by linarith : (0 : ℝ) < α + 2 * α).ne']
  have hA : 0 ≤ M * (t - s) ^ α := mul_nonneg hM (Real.rpow_nonneg h0 _)
  have hB : 0 ≤ M * (t - s) ^ (2 * α) := mul_nonneg hM (Real.rpow_nonneg h0 _)
  rw [e]
  calc ‖-((X t - X u) • (Y u - Y s - (X u - X s) • Y' s)) - 𝕏 u t • (Y' u - Y' s)‖
      ≤ |X t - X u| * ‖Y u - Y s - (X u - X s) • Y' s‖ + |𝕏 u t| * ‖Y' u - Y' s‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (M * (t - s) ^ α) * (M * (t - s) ^ (2 * α)) +
          (M * (t - s) ^ (2 * α)) * (M * (t - s) ^ α) :=
        add_le_add (mul_le_mul h1 h2 (norm_nonneg _) hA) (mul_le_mul h3 h4 (norm_nonneg _) hB)
    _ = 2 * M ^ 2 * (t - s) ^ (3 * α) := by rw [hpow]; ring

end Sewing

end
