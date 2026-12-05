module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Khakimov, M. T. Makhammadaliev, U. A.
   Rozikov, "Gibbs measures for HC-model with a countable set of spin values on a Cayley tree",
   arXiv:2205.02025 (v1), https://arxiv.org/abs/2205.02025v1, DOI:
   https://doi.org/10.1007/s11040-023-09453-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02025.SShaped
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hard-Core Tree Recursion, Conjugate Roots, and Exact $S$-Shaped Regime

This module develops the one-step hard-core tree recursion `hcMap k Λ x = Λ / (1 + x) ^ k`, its
second iterate `hcIteratedMap k Λ`, and the critical activity threshold
`hcCriticalActivity k = k ^ k / (k - 1) ^ (k + 1)` from Sections 3–4 of R. M. Khakimov,
M. T. Makhammadaliev, and U. A. Rozikov, *Gibbs measures for HC-model with a countable set of spin
values on a Cayley tree* (`arXiv:2205.02025v1`), proved under standard Lean axioms.

## Main declarations

* `hcCriticalActivity`, `hcMap`, `hcIteratedMap`, `hcUniqueFixedPoint`.
* `existsUnique_pos_fixedPoint_hcMap`, `neg_one_le_deriv_hcMap_hcUniqueFixedPoint_iff`,
  `deriv_hcMap_hcUniqueFixedPoint_lt_neg_one_iff`.
* `existsUnique_pos_conjugate_of_ne`: unique conjugate root `B ≠ A` solving
  `A * (1 + B) ^ k = B * (1 + A) ^ k` for `A > 0` with `A ≠ 1 / (k - 1)`.
* `hasDerivAt_hcIteratedMap`, `deriv_hcIteratedMap`, `strictMonoOn_hcIteratedMap`.
* `strictAntiOn_deriv_hcIteratedMap_of_le`, `not_isSShaped_hcIteratedMap_two_half`,
  `isSShaped_hcIteratedMap_iff`: sharp $S$-shaped criterion `IsSShaped (hcIteratedMap k Λ) ↔
  1 / (k - 1) < Λ`.

## Source correspondence

* `RKhM-HardCore-grad-English.tex` (`arXiv:2205.02025v1`):
  * Section 3 (`\label{P1}`, `lines 428–439`): `existsUnique_pos_fixedPoint_hcMap`,
    `hcUniqueFixedPoint`.
  * Section 4 (`lines 620–654`): `existsUnique_pos_conjugate_of_ne`.
  * Section 4 (`\label{e16}`, `lines 674–699`): `hcCriticalActivity`, `hcMap`, `hcIteratedMap`,
    `sSup_hcIteratedMap_Ici`, `isSShaped_hcIteratedMap_iff`.

## Formalization Notes

* Section 4, `lines 682–684` (`arXiv:2205.02025v1`): the text asserts without lower bound on
  `Λ > 0` that `h(x) = f(f(x))` with `f(x) = Λ / (1 + x)^k` is $S$-shaped on `[0, ∞)` in the sense
  of `lines 657–664`. Because `h''(x)` has sign governed by `(k - 1) Λ - (1 + x)^k`, the unique
  inflection point `((k - 1) Λ)^(1 / k) - 1` lies in `(0, ∞)` if and only if `Λ > 1 / (k - 1)`
  (`isSShaped_hcIteratedMap_iff`). When `0 < Λ ≤ 1 / (k - 1)`, `h'` is strictly decreasing on all
  of `[0, ∞)` (`strictAntiOn_deriv_hcIteratedMap_of_le`, concrete counterexample `k = 2, Λ = 1 / 2`
  in `not_isSShaped_hcIteratedMap_two_half`).
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2205_02025

/-- Critical total activity `Λ_cr(k) = k^k / (k - 1)^(k + 1)` governing the uniqueness-to-three-
solution phase transition of two-periodic hard-core boundary laws on a Cayley tree of order `k`. -/
noncomputable def hcCriticalActivity (k : ℕ) : ℝ :=
  (k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k + 1)

theorem hcCriticalActivity_def (k : ℕ) :
    hcCriticalActivity k = (k : ℝ) ^ k / ((k : ℝ) - 1) ^ (k + 1) := rfl

@[simp, grind =]
theorem hcCriticalActivity_two : hcCriticalActivity 2 = 4 := by
  norm_num [hcCriticalActivity]

/-- For branching order `k ≥ 2`, the critical activity `hcCriticalActivity k` is strictly
positive. -/
theorem hcCriticalActivity_pos {k : ℕ} (hk : 2 ≤ k) : 0 < hcCriticalActivity k := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    linarith
  exact div_pos (pow_pos hk0 _) (pow_pos hk1 _)

/-- For `k ≥ 2`, the inflection threshold `1 / (k - 1)` lies strictly below `hcCriticalActivity k`.
-/
theorem one_div_sub_one_lt_hcCriticalActivity {k : ℕ} (hk : 2 ≤ k) :
    1 / ((k : ℝ) - 1) < hcCriticalActivity k := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  rw [hcCriticalActivity_def, div_lt_div_iff₀ hk1 (pow_pos hk1 (k + 1)), one_mul, pow_succ]
  have hpow : ((k : ℝ) - 1) ^ k < (k : ℝ) ^ k :=
    pow_lt_pow_left₀ (by linarith) hk1.le (by omega)
  nlinarith [pow_pos hk1 k]

/-- One-step hard-core tree recursion `f(x) = Λ / (1 + x)^k`. -/
noncomputable def hcMap (k : ℕ) (Λ x : ℝ) : ℝ :=
  Λ / (1 + x) ^ k

theorem hcMap_def (k : ℕ) (Λ x : ℝ) : hcMap k Λ x = Λ / (1 + x) ^ k := rfl

@[simp, grind =]
theorem hcMap_zero (k : ℕ) (Λ : ℝ) : hcMap k Λ 0 = Λ := by
  simp [hcMap]

/-- Second iterate `h(x) = f(f(x))` of the hard-core tree recursion. -/
noncomputable def hcIteratedMap (k : ℕ) (Λ x : ℝ) : ℝ :=
  hcMap k Λ (hcMap k Λ x)

theorem hcIteratedMap_def (k : ℕ) (Λ x : ℝ) :
    hcIteratedMap k Λ x = hcMap k Λ (hcMap k Λ x) := rfl

@[simp, grind =]
theorem hcIteratedMap_zero (k : ℕ) (Λ : ℝ) :
    hcIteratedMap k Λ 0 = Λ / (1 + Λ) ^ k := by
  simp [hcIteratedMap, hcMap]

theorem hcMap_nonneg {k : ℕ} {Λ x : ℝ} (hΛ : 0 ≤ Λ) (hx : -1 ≤ x) : 0 ≤ hcMap k Λ x :=
  div_nonneg hΛ (pow_nonneg (by linarith) k)

theorem hcMap_pos {k : ℕ} {Λ x : ℝ} (hΛ : 0 < Λ) (hx : -1 < x) : 0 < hcMap k Λ x :=
  div_pos hΛ (pow_pos (by linarith) k)

theorem hcMap_le_self {k : ℕ} {Λ x : ℝ} (hΛ : 0 ≤ Λ) (hx : 0 ≤ x) : hcMap k Λ x ≤ Λ :=
  div_le_self hΛ (one_le_pow₀ (by linarith))

theorem hcIteratedMap_nonneg {k : ℕ} {Λ x : ℝ} (hΛ : 0 ≤ Λ) (hx : -1 ≤ x) :
    0 ≤ hcIteratedMap k Λ x :=
  @hcMap_nonneg k Λ (hcMap k Λ x) hΛ (by linarith [@hcMap_nonneg k Λ x hΛ hx])

theorem hcIteratedMap_le_self {k : ℕ} {Λ x : ℝ} (hΛ : 0 ≤ Λ) (hx : -1 ≤ x) :
    hcIteratedMap k Λ x ≤ Λ :=
  hcMap_le_self hΛ (@hcMap_nonneg k Λ x hΛ hx)

/-- For `k ≥ 1`, `hcIteratedMap k Λ x` converges to `Λ` as `x → +∞`. -/
theorem tendsto_hcIteratedMap_atTop {k : ℕ} (hk : 1 ≤ k) (Λ : ℝ) :
    Tendsto (hcIteratedMap k Λ) atTop (𝓝 Λ) := by
  have h1 : Tendsto (fun x : ℝ ↦ (1 + x) ^ k) atTop atTop :=
    (tendsto_pow_atTop (by omega : k ≠ 0)).comp (tendsto_const_nhds.add_atTop tendsto_id)
  have h2 : Tendsto (hcMap k Λ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h1
  have hcont : ContinuousAt (hcMap k Λ) 0 := by
    refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
    norm_num
  change Tendsto (hcMap k Λ ∘ hcMap k Λ) atTop (𝓝 Λ)
  have hcomp := hcont.tendsto.comp h2
  rwa [hcMap_zero] at hcomp

/-- On `[0, ∞)`, `hcIteratedMap k Λ` is bounded above with exact supremum `Λ` for `0 ≤ Λ`. -/
theorem sSup_hcIteratedMap_Ici (k : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    BddAbove (hcIteratedMap k Λ '' Set.Ici 0) ∧
      sSup (hcIteratedMap k Λ '' Set.Ici 0) = Λ := by
  have hbdd : BddAbove (hcIteratedMap k Λ '' Set.Ici 0) := by
    refine ⟨Λ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hcIteratedMap_le_self hΛ (by linarith [Set.mem_Ici.mp hx])
  refine ⟨hbdd, le_antisymm (csSup_le (Set.nonempty_Ici.image _) ?_) ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hcIteratedMap_le_self hΛ (by linarith [Set.mem_Ici.mp hx])
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · refine le_trans ?_ (le_csSup hbdd ⟨0, le_rfl, rfl⟩)
      simp [hcIteratedMap, hcMap]
    · refine le_of_forall_lt fun b hb ↦ ?_
      have hev := (tendsto_hcIteratedMap_atTop hk_pos Λ).eventually (Ioi_mem_nhds hb)
      obtain ⟨x, hbx, hx_ge⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
      exact lt_of_lt_of_le hbx (le_csSup hbdd ⟨x, hx_ge, rfl⟩)

/-- Every `Λ > 0` admits a unique `A > 0` solving `A * (1 + A) ^ k = Λ`. -/
theorem existsUnique_pos_fixedPoint_hcMap (k : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃! A : ℝ, 0 < A ∧ A * (1 + A) ^ k = Λ := by
  set G : ℝ → ℝ := fun A ↦ A * (1 + A) ^ k
  have hG_mono : StrictMonoOn G (Set.Ici 0) := fun a ha b _ hab ↦ by
    have ha0 : 0 ≤ a := ha
    have hpow : (1 + a) ^ k ≤ (1 + b) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    have hpos_b : 0 < (1 + b) ^ k := pow_pos (by linarith) k
    calc a * (1 + a) ^ k ≤ a * (1 + b) ^ k := mul_le_mul_of_nonneg_left hpow ha0
      _ < b * (1 + b) ^ k := mul_lt_mul_of_pos_right hab hpos_b
  have hG_cont : Continuous G := by fun_prop
  have hG0 : G 0 = 0 := by simp [G]
  have hGΛ : Λ ≤ G Λ := le_mul_of_one_le_right hΛ.le (one_le_pow₀ (by linarith))
  obtain ⟨A, hA_mem, hGA⟩ := intermediate_value_Icc hΛ.le hG_cont.continuousOn
    ⟨by rw [hG0]; exact hΛ.le, hGΛ⟩
  have hA_pos : 0 < A := lt_of_le_of_ne hA_mem.1 fun heq ↦ by linarith [heq ▸ hG0]
  exact ⟨A, ⟨hA_pos, hGA⟩, fun B ⟨hB_pos, hGB⟩ ↦
    hG_mono.injOn hB_pos.le hA_pos.le (hGB.trans hGA.symm)⟩

/-- Unique positive fixed point `A₀ > 0` of `hcMap k Λ` for `Λ > 0`, solving
`A₀ * (1 + A₀)^k = Λ`. -/
noncomputable def hcUniqueFixedPoint (k : ℕ) (Λ : ℝ) (hΛ : 0 < Λ) : ℝ :=
  (existsUnique_pos_fixedPoint_hcMap k hΛ).choose

theorem hcUniqueFixedPoint_def (k : ℕ) (Λ : ℝ) (hΛ : 0 < Λ) :
    hcUniqueFixedPoint k Λ hΛ = (existsUnique_pos_fixedPoint_hcMap k hΛ).choose := rfl

theorem hcUniqueFixedPoint_pos (k : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < hcUniqueFixedPoint k Λ hΛ :=
  (existsUnique_pos_fixedPoint_hcMap k hΛ).choose_spec.1.1

theorem hcUniqueFixedPoint_mul_pow (k : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    hcUniqueFixedPoint k Λ hΛ * (1 + hcUniqueFixedPoint k Λ hΛ) ^ k = Λ :=
  (existsUnique_pos_fixedPoint_hcMap k hΛ).choose_spec.1.2

@[simp, grind =]
theorem hcMap_hcUniqueFixedPoint (k : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    hcMap k Λ (hcUniqueFixedPoint k Λ hΛ) = hcUniqueFixedPoint k Λ hΛ := by
  have hpos : 0 < 1 + hcUniqueFixedPoint k Λ hΛ := by linarith [hcUniqueFixedPoint_pos k hΛ]
  rw [hcMap_def, div_eq_iff (pow_ne_zero k hpos.ne')]
  exact (hcUniqueFixedPoint_mul_pow k hΛ).symm

@[simp, grind =]
theorem hcIteratedMap_hcUniqueFixedPoint (k : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    hcIteratedMap k Λ (hcUniqueFixedPoint k Λ hΛ) = hcUniqueFixedPoint k Λ hΛ := by
  rw [hcIteratedMap_def, hcMap_hcUniqueFixedPoint, hcMap_hcUniqueFixedPoint]

theorem eq_hcUniqueFixedPoint_iff {k : ℕ} {Λ A : ℝ} (hΛ : 0 < Λ) :
    (0 < A ∧ A * (1 + A) ^ k = Λ) ↔ A = hcUniqueFixedPoint k Λ hΛ :=
  ⟨(existsUnique_pos_fixedPoint_hcMap k hΛ).choose_spec.2 A, fun h ↦
    h ▸ ⟨hcUniqueFixedPoint_pos k hΛ, hcUniqueFixedPoint_mul_pow k hΛ⟩⟩

/-- Characterization of `hcUniqueFixedPoint k Λ hΛ` as the unique nonnegative fixed point of
`hcMap k Λ`. -/
theorem hcMap_fixedPoint_iff {k : ℕ} {Λ A : ℝ} (hΛ : 0 < Λ) :
    (0 ≤ A ∧ hcMap k Λ A = A) ↔ A = hcUniqueFixedPoint k Λ hΛ := by
  rw [← eq_hcUniqueFixedPoint_iff hΛ]
  refine ⟨fun ⟨hA0, hfix⟩ ↦ ?_, fun ⟨hApos, hmul⟩ ↦ ?_⟩
  · have hApos : 0 < A := hfix ▸ hcMap_pos hΛ (by linarith)
    have h1A : (1 + A) ^ k ≠ 0 := pow_ne_zero k (by linarith)
    exact ⟨hApos, ((div_eq_iff h1A).mp hfix).symm⟩
  · have h1A : (1 + A) ^ k ≠ 0 := pow_ne_zero k (by linarith)
    exact ⟨hApos.le, (div_eq_iff h1A).mpr hmul.symm⟩

theorem hcUniqueFixedPoint_lt_self {k : ℕ} {Λ : ℝ} (hk : 1 ≤ k) (hΛ : 0 < Λ) :
    hcUniqueFixedPoint k Λ hΛ < Λ := by
  set A := hcUniqueFixedPoint k Λ hΛ
  have hA : 0 < A := hcUniqueFixedPoint_pos k hΛ
  have hpow : 1 < (1 + A) ^ k := one_lt_pow₀ (by linarith) (by omega)
  calc A = A * 1 := (mul_one A).symm
    _ < A * (1 + A) ^ k := mul_lt_mul_of_pos_left hpow hA
    _ = Λ := hcUniqueFixedPoint_mul_pow k hΛ

theorem hcUniqueFixedPoint_le_iff {k : ℕ} {Λ B : ℝ} (hΛ : 0 < Λ) (hB : 0 ≤ B) :
    hcUniqueFixedPoint k Λ hΛ ≤ B ↔ Λ ≤ B * (1 + B) ^ k := by
  set A := hcUniqueFixedPoint k Λ hΛ
  have hA0 : 0 ≤ A := (hcUniqueFixedPoint_pos k hΛ).le
  rw [← hcUniqueFixedPoint_mul_pow k hΛ]
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · exact mul_le_mul hle (pow_le_pow_left₀ (by linarith) (by linarith) k)
      (pow_nonneg (by linarith) k) hB
  · by_contra hgt
    push Not at hgt
    have hpow : (1 + B) ^ k ≤ (1 + A) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    have hlt : B * (1 + B) ^ k < A * (1 + A) ^ k :=
      calc B * (1 + B) ^ k ≤ B * (1 + A) ^ k := mul_le_mul_of_nonneg_left hpow hB
        _ < A * (1 + A) ^ k := mul_lt_mul_of_pos_right hgt (pow_pos (by linarith) k)
    linarith

theorem le_hcUniqueFixedPoint_iff {k : ℕ} {Λ B : ℝ} (hΛ : 0 < Λ) (hB : 0 ≤ B) :
    B ≤ hcUniqueFixedPoint k Λ hΛ ↔ B * (1 + B) ^ k ≤ Λ := by
  set A := hcUniqueFixedPoint k Λ hΛ
  have hA0 : 0 ≤ A := (hcUniqueFixedPoint_pos k hΛ).le
  rw [← hcUniqueFixedPoint_mul_pow k hΛ]
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · exact mul_le_mul hle (pow_le_pow_left₀ (by linarith) (by linarith) k)
      (pow_nonneg (by linarith) k) hA0
  · by_contra hgt
    push Not at hgt
    have hpow : (1 + A) ^ k ≤ (1 + B) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    have hlt : A * (1 + A) ^ k < B * (1 + B) ^ k :=
      calc A * (1 + A) ^ k ≤ A * (1 + B) ^ k := mul_le_mul_of_nonneg_left hpow hA0
        _ < B * (1 + B) ^ k := mul_lt_mul_of_pos_right hgt (pow_pos (by linarith) k)
    linarith

/-- At the critical activity `hcCriticalActivity k` (`k ≥ 2`), the unique positive fixed point
equals `1 / (k - 1)`. -/
theorem hcUniqueFixedPoint_hcCriticalActivity {k : ℕ} (hk : 2 ≤ k) :
    hcUniqueFixedPoint k (hcCriticalActivity k) (hcCriticalActivity_pos hk) =
      1 / ((k : ℝ) - 1) := by
  symm
  rw [← eq_hcUniqueFixedPoint_iff (hcCriticalActivity_pos hk)]
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  refine ⟨one_div_pos.mpr hk1, ?_⟩
  have h1 : 1 + 1 / ((k : ℝ) - 1) = (k : ℝ) / ((k : ℝ) - 1) := by field_simp; ring
  rw [h1, div_pow, hcCriticalActivity_def, one_div_mul_eq_div, div_div, ← pow_succ]

/-- `HasDerivAt` formula for `hcMap k Λ` on `(-1, ∞)`. -/
theorem hasDerivAt_hcMap (k : ℕ) (Λ : ℝ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (hcMap k Λ) (-(k : ℝ) * Λ / (1 + x) ^ (k + 1)) x := by
  have h1x : 0 < 1 + x := by linarith
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ k) ((k : ℝ) * (1 + x) ^ (k - 1)) x := by
    convert ((hasDerivAt_id x).const_add 1).pow k using 1
    · rfl
    · simp
  have hdiv : HasDerivAt (hcMap k Λ)
      (-(Λ * ((k : ℝ) * (1 + x) ^ (k - 1))) / ((1 + x) ^ k) ^ 2) x := by
    convert (hpow.inv (pow_ne_zero k h1x.ne')).const_mul Λ using 1
    · ext t; simp [hcMap_def, div_eq_mul_inv]
    · ring
  refine hdiv.congr_deriv ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hexp : 2 * k = (k - 1) + (k + 1) := by omega
    rw [← pow_mul', hexp, pow_add]
    have hne : (1 + x) ^ (k - 1) ≠ 0 := pow_ne_zero _ h1x.ne'
    have hne2 : (1 + x) ^ (k + 1) ≠ 0 := pow_ne_zero _ h1x.ne'
    field_simp

/-- Derivative of `hcMap k Λ` on `(-1, ∞)`. -/
theorem deriv_hcMap (k : ℕ) (Λ : ℝ) {x : ℝ} (hx : -1 < x) :
    deriv (hcMap k Λ) x = -(k : ℝ) * Λ / (1 + x) ^ (k + 1) :=
  (hasDerivAt_hcMap k Λ hx).deriv

/-- Derivative of `hcMap k Λ` evaluated at its unique positive fixed point. -/
theorem deriv_hcMap_hcUniqueFixedPoint (k : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    deriv (hcMap k Λ) (hcUniqueFixedPoint k Λ hΛ) =
      -(k : ℝ) * hcUniqueFixedPoint k Λ hΛ / (1 + hcUniqueFixedPoint k Λ hΛ) := by
  set A := hcUniqueFixedPoint k Λ hΛ
  have hA : 0 < A := hcUniqueFixedPoint_pos k hΛ
  rw [deriv_hcMap k Λ (by linarith), ← hcUniqueFixedPoint_mul_pow k hΛ, pow_succ']
  have hne : (1 + A) ^ k ≠ 0 := pow_ne_zero k (by linarith)
  have hne1 : 1 + A ≠ 0 := by linarith
  dsimp [A] at hne hne1 ⊢
  field_simp

/-- For `k ≥ 2` and `Λ > 0`, `-1 ≤ deriv (hcMap k Λ) A₀` holds if and only if
`Λ ≤ hcCriticalActivity k`. -/
theorem neg_one_le_deriv_hcMap_hcUniqueFixedPoint_iff {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k)
    (hΛ : 0 < Λ) :
    -1 ≤ deriv (hcMap k Λ) (hcUniqueFixedPoint k Λ hΛ) ↔ Λ ≤ hcCriticalActivity k := by
  set A := hcUniqueFixedPoint k Λ hΛ
  have hA : 0 < A := hcUniqueFixedPoint_pos k hΛ
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have h1A : 0 < 1 + A := by linarith
  have hcrit_eq : (1 / ((k : ℝ) - 1)) * (1 + 1 / ((k : ℝ) - 1)) ^ k = hcCriticalActivity k := by
    have h := hcUniqueFixedPoint_mul_pow k (hcCriticalActivity_pos hk)
    rwa [hcUniqueFixedPoint_hcCriticalActivity hk] at h
  rw [deriv_hcMap_hcUniqueFixedPoint k hΛ, le_div_iff₀ h1A]
  change -1 * (1 + A) ≤ -(k : ℝ) * A ↔ Λ ≤ hcCriticalActivity k
  have hstep1 : -1 * (1 + A) ≤ -(k : ℝ) * A ↔ ((k : ℝ) - 1) * A ≤ 1 := by
    constructor <;> intro h <;> linarith
  rw [hstep1, ← le_div_iff₀' hk1, hcUniqueFixedPoint_le_iff hΛ (one_div_nonneg.mpr hk1.le),
    hcrit_eq]

/-- Strict supercritical derivative criterion:
`deriv (hcMap k Λ) A₀ < -1 ↔ hcCriticalActivity k < Λ`. -/
theorem deriv_hcMap_hcUniqueFixedPoint_lt_neg_one_iff {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k)
    (hΛ : 0 < Λ) :
    deriv (hcMap k Λ) (hcUniqueFixedPoint k Λ hΛ) < -1 ↔ hcCriticalActivity k < Λ := by
  rw [← not_le, neg_one_le_deriv_hcMap_hcUniqueFixedPoint_iff hk hΛ, not_le]

/-! ### Conjugate positive roots of `A * (1 + B)^k = B * (1 + A)^k` -/

private noncomputable def hcConjAux (k : ℕ) (t : ℝ) : ℝ :=
  (1 + t) ^ k / t

private lemma hasDerivAt_hcConjAux {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (hcConjAux k)
      ((1 + t) ^ (k - 1) * (((k : ℝ) - 1) * t - 1) / t ^ 2) t := by
  have hnum : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ k) ((k : ℝ) * (1 + t) ^ (k - 1)) t := by
    convert ((hasDerivAt_id t).const_add 1).pow k using 1
    · rfl
    · simp
  have hquot := hnum.div (hasDerivAt_id t) ht.ne'
  refine hquot.congr_deriv ?_
  have hpow : (1 + t) ^ k = (1 + t) ^ (k - 1) * (1 + t) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  simp only [id_eq] at *
  rw [hpow]
  ring

private lemma strictAntiOn_hcConjAux {k : ℕ} (hk : 2 ≤ k) :
    StrictAntiOn (hcConjAux k) (Set.Ioc 0 (1 / ((k : ℝ) - 1))) := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hcont : ContinuousOn (hcConjAux k) (Set.Ioc 0 (1 / ((k : ℝ) - 1))) := by
    refine ContinuousOn.div (by fun_prop) continuousOn_id fun t ht ↦ ?_
    exact ne_of_gt ht.1
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 _) hcont fun t ht ↦ ?_
  rw [interior_Ioc] at ht
  rw [(hasDerivAt_hcConjAux (by omega) ht.1).deriv]
  have hlt : ((k : ℝ) - 1) * t - 1 < 0 := by
    have := (lt_div_iff₀' hk1).mp ht.2
    linarith
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos (by linarith [ht.1]) _) hlt) (sq_pos_of_pos ht.1)

private lemma strictMonoOn_hcConjAux {k : ℕ} (hk : 2 ≤ k) :
    StrictMonoOn (hcConjAux k) (Set.Ici (1 / ((k : ℝ) - 1))) := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have ht0_pos : 0 < 1 / ((k : ℝ) - 1) := one_div_pos.mpr hk1
  have hcont : ContinuousOn (hcConjAux k) (Set.Ici (1 / ((k : ℝ) - 1))) := by
    refine ContinuousOn.div (by fun_prop) continuousOn_id fun t ht ↦ ?_
    exact ne_of_gt (ht0_pos.trans_le ht)
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have ht_pos : 0 < t := ht0_pos.trans ht
  rw [(hasDerivAt_hcConjAux (by omega) ht_pos).deriv]
  have hgt : 0 < ((k : ℝ) - 1) * t - 1 := by
    have := (div_lt_iff₀' hk1).mp ht
    linarith
  exact div_pos (mul_pos (pow_pos (by linarith) _) hgt) (sq_pos_of_pos ht_pos)

/-- For `k ≥ 2` and any `A > 0` with `A ≠ 1 / (k - 1)`, there exists a unique `B > 0` distinct
from `A` satisfying `A * (1 + B)^k = B * (1 + A)^k`. -/
theorem existsUnique_pos_conjugate_of_ne {k : ℕ} {A : ℝ} (hk : 2 ≤ k) (hA : 0 < A)
    (hne : A ≠ 1 / ((k : ℝ) - 1)) :
    ∃! B : ℝ, 0 < B ∧ B ≠ A ∧ A * (1 + B) ^ k = B * (1 + A) ^ k := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  set t₀ := 1 / ((k : ℝ) - 1)
  have ht₀ : 0 < t₀ := one_div_pos.mpr hk1
  have hanti := strictAntiOn_hcConjAux hk
  have hmono := strictMonoOn_hcConjAux hk
  have heq_iff : ∀ {B : ℝ}, 0 < B →
      (A * (1 + B) ^ k = B * (1 + A) ^ k ↔ hcConjAux k B = hcConjAux k A) := fun {B} hB ↦ by
    rw [hcConjAux, hcConjAux, div_eq_div_iff hB.ne' hA.ne']
    constructor <;> intro h <;> linarith
  have hcont_pos : ∀ {a b : ℝ}, 0 < a → ContinuousOn (hcConjAux k) (Set.Icc a b) :=
    fun {a b} ha ↦ ContinuousOn.div (by fun_prop) continuousOn_id
      fun x hx ↦ ne_of_gt (ha.trans_le hx.1)
  set y := hcConjAux k A
  have hy_pos : 0 < y := div_pos (pow_pos (by linarith) k) hA
  rcases lt_or_gt_of_ne hne with hAt₀ | ht₀A
  · have hyt₀ : hcConjAux k t₀ < y := hanti ⟨hA, hAt₀.le⟩ ⟨ht₀, le_rfl⟩ hAt₀
    set S := max (t₀ + 1) y
    have ht₀S : t₀ < S := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hS_pos : 0 < S := ht₀.trans ht₀S
    have hyS : y < hcConjAux k S := by
      have hpow2 : (1 + S) ^ 2 ≤ (1 + S) ^ k :=
        pow_le_pow_right₀ (by linarith) hk
      have hgt : S * S < (1 + S) ^ k := by nlinarith
      have hdiv : S < hcConjAux k S := by
        rw [hcConjAux, lt_div_iff₀ hS_pos]
        exact hgt
      exact (le_max_right (t₀ + 1) y).trans_lt hdiv
    obtain ⟨B, hB_mem, hB_eq⟩ := intermediate_value_Icc ht₀S.le (hcont_pos ht₀)
      ⟨hyt₀.le, hyS.le⟩
    have ht₀B : t₀ < B := lt_of_le_of_ne hB_mem.1 fun h ↦ by linarith [h ▸ hB_eq]
    have hB_pos : 0 < B := ht₀.trans ht₀B
    refine ⟨B, ⟨hB_pos, ne_of_gt (hAt₀.trans ht₀B), (heq_iff hB_pos).mpr hB_eq⟩,
      fun B' ⟨hB'_pos, hB'_ne, hB'_mul⟩ ↦ ?_⟩
    have hB'_eq : hcConjAux k B' = y := (heq_iff hB'_pos).mp hB'_mul
    have ht₀_lt_B' : t₀ < B' := by
      by_contra hle; push Not at hle
      exact hB'_ne (hanti.injOn ⟨hB'_pos, hle⟩ ⟨hA, hAt₀.le⟩ hB'_eq)
    exact hmono.injOn ht₀_lt_B'.le ht₀B.le (hB'_eq.trans hB_eq.symm)
  · have hyt₀ : hcConjAux k t₀ < y := hmono le_rfl ht₀A.le ht₀A
    set s := min (t₀ / 2) (1 / (y + 1))
    have hs_pos : 0 < s := lt_min (half_pos ht₀) (by positivity)
    have hst₀ : s < t₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hys : y < hcConjAux k s := by
      have hs_le : s ≤ 1 / (y + 1) := min_le_right _ _
      have hsy : s * (y + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hs_le
      have h1s : 1 ≤ (1 + s) ^ k := one_le_pow₀ (by linarith)
      rw [hcConjAux, lt_div_iff₀ hs_pos]
      nlinarith
    obtain ⟨B, hB_mem, hB_eq⟩ := intermediate_value_Icc' hst₀.le (hcont_pos hs_pos)
      ⟨hyt₀.le, hys.le⟩
    have hBt₀ : B < t₀ := lt_of_le_of_ne hB_mem.2 fun h ↦ by linarith [h ▸ hB_eq]
    have hB_pos : 0 < B := hs_pos.trans_le hB_mem.1
    refine ⟨B, ⟨hB_pos, ne_of_lt (hBt₀.trans ht₀A), (heq_iff hB_pos).mpr hB_eq⟩,
      fun B' ⟨hB'_pos, hB'_ne, hB'_mul⟩ ↦ ?_⟩
    have hB'_eq : hcConjAux k B' = y := (heq_iff hB'_pos).mp hB'_mul
    have hB'_lt_t₀ : B' < t₀ := by
      by_contra hge; push Not at hge
      exact hB'_ne (hmono.injOn hge ht₀A.le hB'_eq)
    exact hanti.injOn ⟨hB'_pos, hB'_lt_t₀.le⟩ ⟨hB_pos, hBt₀.le⟩ (hB'_eq.trans hB_eq.symm)

/-! ### Derivatives and exact $S$-shaped characterization of `hcIteratedMap` -/

/-- Auxiliary denominator `1 + x + Λ / (1 + x)^(k - 1)` governing `deriv (hcIteratedMap k Λ) x`. -/
noncomputable def hcAuxDenom (k : ℕ) (Λ x : ℝ) : ℝ :=
  1 + x + hcMap (k - 1) Λ x

theorem hcAuxDenom_def (k : ℕ) (Λ x : ℝ) :
    hcAuxDenom k Λ x = 1 + x + hcMap (k - 1) Λ x := rfl

theorem hcAuxDenom_pos (k : ℕ) {Λ x : ℝ} (hΛ : 0 ≤ Λ) (hx : -1 < x) :
    0 < hcAuxDenom k Λ x := by
  have h1 : 0 ≤ hcMap (k - 1) Λ x := hcMap_nonneg hΛ hx.le
  rw [hcAuxDenom]
  linarith

private lemma mul_one_add_hcMap_eq_hcAuxDenom {k : ℕ} (hk : 1 ≤ k) (Λ : ℝ) {x : ℝ}
    (hx : -1 < x) : (1 + hcMap k Λ x) * (1 + x) = hcAuxDenom k Λ x := by
  have h1x : 1 + x ≠ 0 := by linarith
  have hpow : (1 + x) ^ k = (1 + x) ^ (k - 1) * (1 + x) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [hcAuxDenom, hcMap_def, hcMap_def, hpow]
  have hpow_ne : (1 + x) ^ (k - 1) ≠ 0 := pow_ne_zero _ h1x
  field_simp

/-- Smoothness `ContDiffOn ℝ n (hcIteratedMap k Λ) [0, ∞)` for any `0 ≤ Λ` and order `n`. -/
theorem contDiffOn_hcIteratedMap (k : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) (n : ℕ∞ω) :
    ContDiffOn ℝ n (hcIteratedMap k Λ) (Set.Ici 0) := by
  have hmap_smooth : ContDiffOn ℝ n (hcMap k Λ) (Set.Ioi (-1)) := by
    refine ContDiffOn.div contDiffOn_const ((contDiffOn_const.add contDiffOn_id).pow k)
      fun x hx ↦ ?_
    exact pow_ne_zero k (by linarith [Set.mem_Ioi.mp hx])
  have hmaps : Set.MapsTo (hcMap k Λ) (Set.Ioi (-1)) (Set.Ioi (-1)) := fun x hx ↦ by
    have h0 : 0 ≤ hcMap k Λ x := hcMap_nonneg hΛ (le_of_lt (Set.mem_Ioi.mp hx))
    exact Set.mem_Ioi.mpr (by linarith)
  exact (hmap_smooth.comp hmap_smooth hmaps).mono fun x (hx : 0 ≤ x) ↦
    Set.mem_Ioi.mpr (by linarith)

/-- `HasDerivAt` formula for `hcIteratedMap k Λ` (`k ≥ 1`, `0 ≤ Λ`, `x > -1`). -/
theorem hasDerivAt_hcIteratedMap {k : ℕ} (hk : 1 ≤ k) {Λ x : ℝ} (hΛ : 0 ≤ Λ) (hx : -1 < x) :
    HasDerivAt (hcIteratedMap k Λ)
      ((k : ℝ) ^ 2 * Λ ^ 2 / (1 + x + Λ / (1 + x) ^ (k - 1)) ^ (k + 1)) x := by
  have hy : -1 < hcMap k Λ x := by linarith [@hcMap_nonneg k Λ x hΛ hx.le]
  have hcomp := (hasDerivAt_hcMap k Λ hy).comp x (hasDerivAt_hcMap k Λ hx)
  refine hcomp.congr_deriv ?_
  rw [div_mul_div_comm, ← mul_pow, mul_one_add_hcMap_eq_hcAuxDenom hk Λ hx, hcAuxDenom, hcMap_def]
  ring

/-- Derivative of `hcIteratedMap k Λ` (`k ≥ 1`, `0 ≤ Λ`, `x > -1`). -/
theorem deriv_hcIteratedMap {k : ℕ} (hk : 1 ≤ k) {Λ x : ℝ} (hΛ : 0 ≤ Λ) (hx : -1 < x) :
    deriv (hcIteratedMap k Λ) x =
      (k : ℝ) ^ 2 * Λ ^ 2 / (1 + x + Λ / (1 + x) ^ (k - 1)) ^ (k + 1) :=
  (hasDerivAt_hcIteratedMap hk hΛ hx).deriv

private lemma hasDerivAt_hcAuxDenom {k : ℕ} (hk : 1 ≤ k) (Λ : ℝ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (hcAuxDenom k Λ) (1 - ((k : ℝ) - 1) * Λ / (1 + x) ^ k) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  have h2 := hasDerivAt_hcMap (k - 1) Λ hx
  have hsub_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simp [Nat.cast_sub hk]
  have hadd : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  rw [hsub_cast, hadd] at h2
  refine (h1.add h2).congr_deriv ?_
  ring

/-- For `k ≥ 1` and `Λ > 0`, `hcIteratedMap k Λ` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_hcIteratedMap {k : ℕ} {Λ : ℝ} (hk : 1 ≤ k) (hΛ : 0 < Λ) :
    StrictMonoOn (hcIteratedMap k Λ) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (contDiffOn_hcIteratedMap k hΛ.le 1).continuousOn
    fun x hx ↦ ?_
  have hx_pos : 0 < x := by
    rw [interior_Ici] at hx
    exact Set.mem_Ioi.mp hx
  rw [deriv_hcIteratedMap hk hΛ.le (by linarith)]
  have hk_pos : (0 : ℝ) < k := by positivity
  have hden : 0 < 1 + x + Λ / (1 + x) ^ (k - 1) := by
    have hdiv : 0 < Λ / (1 + x) ^ (k - 1) := div_pos hΛ (pow_pos (by linarith) (k - 1))
    linarith
  exact div_pos (mul_pos (sq_pos_of_pos hk_pos) (sq_pos_of_pos hΛ)) (pow_pos hden _)

theorem deriv_hcIteratedMap_lt_of_hcAuxDenom_gt {k : ℕ} {Λ a b : ℝ} (hk : 1 ≤ k)
    (hΛ : 0 < Λ) (ha : -1 < a) (hb : -1 < b) (hgt : hcAuxDenom k Λ a < hcAuxDenom k Λ b) :
    deriv (hcIteratedMap k Λ) b < deriv (hcIteratedMap k Λ) a := by
  rw [deriv_hcIteratedMap hk hΛ.le hb, deriv_hcIteratedMap hk hΛ.le ha]
  have hcAux_a : 0 < hcAuxDenom k Λ a := hcAuxDenom_pos k hΛ.le ha
  have hnum_pos : 0 < (k : ℝ) ^ 2 * Λ ^ 2 := by
    have hk_pos : (0 : ℝ) < k := by positivity
    exact mul_pos (sq_pos_of_pos hk_pos) (sq_pos_of_pos hΛ)
  have hpow_lt : (hcAuxDenom k Λ a) ^ (k + 1) < (hcAuxDenom k Λ b) ^ (k + 1) :=
    pow_lt_pow_left₀ hgt hcAux_a.le (by omega)
  simpa [hcAuxDenom, hcMap_def] using
    div_lt_div_of_pos_left hnum_pos (pow_pos hcAux_a (k + 1)) hpow_lt

/-- Candidate inflection point `((k - 1) * Λ)^(1 / k) - 1` of `hcIteratedMap k Λ`. -/
noncomputable def hcInflectionPoint (k : ℕ) (Λ : ℝ) : ℝ :=
  (((k : ℝ) - 1) * Λ) ^ (1 / (k : ℝ)) - 1

theorem hcInflectionPoint_def (k : ℕ) (Λ : ℝ) :
    hcInflectionPoint k Λ = (((k : ℝ) - 1) * Λ) ^ (1 / (k : ℝ)) - 1 := rfl

theorem one_add_hcInflectionPoint_pos {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k) (hΛ : 0 < Λ) :
    0 < 1 + hcInflectionPoint k Λ := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hbase : 0 < ((k : ℝ) - 1) * Λ := mul_pos (by linarith) hΛ
  simpa [hcInflectionPoint] using Real.rpow_pos_of_pos hbase (1 / (k : ℝ))

theorem one_add_hcInflectionPoint_pow {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k) (hΛ : 0 < Λ) :
    (1 + hcInflectionPoint k Λ) ^ k = ((k : ℝ) - 1) * Λ := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hbase : 0 ≤ ((k : ℝ) - 1) * Λ := mul_nonneg (by linarith) hΛ.le
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  calc (1 + hcInflectionPoint k Λ) ^ k
      = ((((k : ℝ) - 1) * Λ) ^ (1 / (k : ℝ))) ^ k := by simp [hcInflectionPoint]
    _ = (((k : ℝ) - 1) * Λ) ^ ((1 / (k : ℝ)) * (k : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
    _ = ((k : ℝ) - 1) * Λ := by rw [one_div_mul_cancel hk_ne, Real.rpow_one]

theorem strictAntiOn_hcAuxDenom_Ioc {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k) (hΛ : 0 < Λ) :
    StrictAntiOn (hcAuxDenom k Λ) (Set.Ioc (-1) (hcInflectionPoint k Λ)) := by
  have hcont : ContinuousOn (hcAuxDenom k Λ) (Set.Ioc (-1) (hcInflectionPoint k Λ)) := by
    refine ContinuousOn.add (continuousOn_const.add continuousOn_id)
      (ContinuousOn.div continuousOn_const ((continuousOn_const.add continuousOn_id).pow _)
        fun x hx ↦ pow_ne_zero _ (by linarith [hx.1]))
  refine strictAntiOn_of_deriv_neg (convex_Ioc (-1) _) hcont fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_hcAuxDenom (by omega) Λ hx.1).deriv]
  have hpow_lt : (1 + x) ^ k < ((k : ℝ) - 1) * Λ := by
    rw [← one_add_hcInflectionPoint_pow hk hΛ]
    exact pow_lt_pow_left₀ (by linarith [hx.2]) (by linarith [hx.1]) (by omega)
  have h1 : 1 < ((k : ℝ) - 1) * Λ / (1 + x) ^ k :=
    (one_lt_div (pow_pos (by linarith [hx.1]) k)).mpr hpow_lt
  linarith

theorem strictMonoOn_hcAuxDenom_Ici {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k) (hΛ : 0 < Λ) :
    StrictMonoOn (hcAuxDenom k Λ) (Set.Ici (hcInflectionPoint k Λ)) := by
  have hxtilde : -1 < hcInflectionPoint k Λ := by
    linarith [one_add_hcInflectionPoint_pos hk hΛ]
  have hcont : ContinuousOn (hcAuxDenom k Λ) (Set.Ici (hcInflectionPoint k Λ)) := by
    refine ContinuousOn.add (continuousOn_const.add continuousOn_id)
      (ContinuousOn.div continuousOn_const ((continuousOn_const.add continuousOn_id).pow _)
        fun x hx ↦ pow_ne_zero _ (by linarith [Set.mem_Ici.mp hx]))
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont fun x hx ↦ ?_
  have hx_gt : hcInflectionPoint k Λ < x := by
    rw [interior_Ici] at hx
    exact Set.mem_Ioi.mp hx
  have hx1 : -1 < x := hxtilde.trans hx_gt
  rw [(hasDerivAt_hcAuxDenom (by omega) Λ hx1).deriv]
  have hpow_gt : ((k : ℝ) - 1) * Λ < (1 + x) ^ k := by
    rw [← one_add_hcInflectionPoint_pow hk hΛ]
    exact pow_lt_pow_left₀ (by linarith) (one_add_hcInflectionPoint_pos hk hΛ).le (by omega)
  have h1 : ((k : ℝ) - 1) * Λ / (1 + x) ^ k < 1 :=
    (div_lt_one (pow_pos (by linarith) k)).mpr hpow_gt
  linarith

/-- When `0 < Λ ≤ 1 / (k - 1)` (`k ≥ 2`), `deriv (hcIteratedMap k Λ)` is strictly decreasing on
all of `[0, ∞)`. -/
theorem strictAntiOn_deriv_hcIteratedMap_of_le {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k) (hΛ : 0 < Λ)
    (hle : Λ ≤ 1 / ((k : ℝ) - 1)) :
    StrictAntiOn (deriv (hcIteratedMap k Λ)) (Set.Ici 0) := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hxtilde_nonpos : hcInflectionPoint k Λ ≤ 0 := by
    have hmul : ((k : ℝ) - 1) * Λ ≤ 1 := (le_div_iff₀' hk1).mp hle
    have hpos : 0 ≤ ((k : ℝ) - 1) * Λ := mul_nonneg hk1.le hΛ.le
    have hrpow : (((k : ℝ) - 1) * Λ) ^ (1 / (k : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow hpos hmul (by positivity : 0 ≤ 1 / (k : ℝ))
    simpa [hcInflectionPoint] using hrpow
  intro a ha b hb hab
  have ha1 : -1 < a := by linarith [Set.mem_Ici.mp ha]
  have hb1 : -1 < b := by linarith [Set.mem_Ici.mp hb]
  exact deriv_hcIteratedMap_lt_of_hcAuxDenom_gt (by omega) hΛ ha1 hb1
    (strictMonoOn_hcAuxDenom_Ici hk hΛ (hxtilde_nonpos.trans ha) (hxtilde_nonpos.trans hb) hab)

/-- When `0 < Λ ≤ 1 / (k - 1)` (`k ≥ 2`), `hcIteratedMap k Λ` is not $S$-shaped on `[0, ∞)`. -/
theorem not_isSShaped_hcIteratedMap_of_le {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k) (hΛ : 0 < Λ)
    (hle : Λ ≤ 1 / ((k : ℝ) - 1)) : ¬ IsSShaped (hcIteratedMap k Λ) := by
  intro hS
  obtain ⟨x₀, hx₀, hm, _⟩ := hS.2.2.2.2.2
  have hanti := strictAntiOn_deriv_hcIteratedMap_of_le hk hΛ hle
  set a := x₀ / 3
  set b := 2 * x₀ / 3
  have hab : a < b := by dsimp [a, b]; linarith
  have ha_mem : a ∈ Set.Ioo 0 x₀ := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hb_mem : b ∈ Set.Ioo 0 x₀ := ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  exact lt_asymm (hm ha_mem hb_mem hab)
    (hanti (le_of_lt ha_mem.1) (le_of_lt hb_mem.1) hab)

/-- Concrete positive-parameter counterexample (`k = 2`, `Λ = 1 / 2`) showing that
`hcIteratedMap 2 (1 / 2)` is not $S$-shaped on `[0, ∞)`. -/
theorem not_isSShaped_hcIteratedMap_two_half :
    ¬ IsSShaped (hcIteratedMap 2 (1 / 2)) :=
  not_isSShaped_hcIteratedMap_of_le (le_refl 2) (by norm_num) (by norm_num)

/-- **Sharp $S$-shaped criterion for `hcIteratedMap`.** For `k ≥ 2` and any real `Λ`,
`hcIteratedMap k Λ` is $S$-shaped on `[0, ∞)` if and only if `1 / (k - 1) < Λ`. -/
theorem isSShaped_hcIteratedMap_iff {k : ℕ} {Λ : ℝ} (hk : 2 ≤ k) :
    IsSShaped (hcIteratedMap k Λ) ↔ 1 / ((k : ℝ) - 1) < Λ := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  refine ⟨fun hS ↦ ?_, fun hgt ↦ ?_⟩
  · by_contra hle
    push Not at hle
    rcases lt_trichotomy Λ 0 with hneg | rfl | hpos
    · set x := -Λ + 1
      have hx0 : x ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
      have h1x_pow : -Λ < (1 + x) ^ k := by
        have h1x_ge : 1 + x ≤ (1 + x) ^ k := le_self_pow₀ (by linarith) (by omega)
        linarith
      have hmap_gt : -1 < hcMap k Λ x := by
        rw [hcMap_def, neg_lt_iff_pos_add', add_comm]
        have hdiv : -Λ / (1 + x) ^ k < 1 :=
          (div_lt_one (pow_pos (by linarith) k)).mpr h1x_pow
        linarith [show Λ / (1 + x) ^ k = -(-Λ / (1 + x) ^ k) by ring]
      have hiter_neg : hcIteratedMap k Λ x < 0 :=
        div_neg_of_neg_of_pos hneg (pow_pos (by linarith) k)
      exact hiter_neg.not_ge (hS.mapsTo hx0)
    · have h0 := hS.pos_zero
      simp at h0
    · exact not_isSShaped_hcIteratedMap_of_le hk hpos hle hS
  · have hΛ : 0 < Λ := (one_div_pos.mpr hk1).trans hgt
    have hxtilde_pos : 0 < hcInflectionPoint k Λ := by
      have hmul : 1 < ((k : ℝ) - 1) * Λ := (div_lt_iff₀' hk1).mp hgt
      have hrpow : 1 < (((k : ℝ) - 1) * Λ) ^ (1 / (k : ℝ)) := by
        simpa using Real.rpow_lt_rpow zero_le_one hmul (by positivity : 0 < 1 / (k : ℝ))
      simpa [hcInflectionPoint] using hrpow
    refine ⟨contDiffOn_hcIteratedMap k hΛ.le 2,
      fun x (hx : 0 ≤ x) ↦ hcIteratedMap_nonneg hΛ.le (by linarith),
      (strictMonoOn_hcIteratedMap (by omega) hΛ).monotoneOn,
      by rw [hcIteratedMap_zero]; exact div_pos hΛ (pow_pos (by linarith) k),
      (sSup_hcIteratedMap_Ici k hΛ.le).1,
      hcInflectionPoint k Λ, hxtilde_pos, ?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨ha0, hax⟩ := Set.mem_Ioo.mp ha
      obtain ⟨hb0, hbx⟩ := Set.mem_Ioo.mp hb
      exact deriv_hcIteratedMap_lt_of_hcAuxDenom_gt (by omega) hΛ (by linarith) (by linarith)
        (strictAntiOn_hcAuxDenom_Ioc hk hΛ ⟨by linarith, hax.le⟩ ⟨by linarith, hbx.le⟩ hab)
    · intro a ha b hb hab
      have ha' := Set.mem_Ioi.mp ha
      have hb' := Set.mem_Ioi.mp hb
      exact deriv_hcIteratedMap_lt_of_hcAuxDenom_gt (by omega) hΛ (by linarith) (by linarith)
        (strictMonoOn_hcAuxDenom_Ici hk hΛ ha'.le hb'.le hab)

end Papers.arxiv_2205_02025
