module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Subharmonic solutions for a class of predator-prey models
   with degenerate weights in periodic environments", arXiv:2212.11280 (v1),
   https://arxiv.org/abs/2212.11280. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2212_11280.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Equilibrium Uniqueness, Exact `2T` Multiplicity, and `α`-Shear Conjugation

Uniqueness of `T`-periodic coexistence states, exact `2`-state multiplicity of nontrivial
`2T`-periodic coexistence states, `α`-shear conjugacy `coexistenceStateEquivABToBA`,
time-translation equivalence `singleHumpBA_timeShift_ab`, and the `BA` antidiagonal `2T`-slice
in `arXiv:2212.11280v1`. -/

@[expose] public section
namespace Papers.arxiv_2212_11280
open Function intervalIntegral Real Set Topology

/-! ### 1. Equilibrium Uniqueness, Exact `2T` Multiplicity, and `α`-Shear Conjugation -/
/-- Iteration conjugacy between `singleHumpMapAB` and `singleHumpMapBA` via `alphaShear`. -/
theorem alphaShear_iterate_singleHumpMapAB (lam A B : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    alphaShear lam A ((singleHumpMapAB lam A B)^[n] p) =
      (singleHumpMapBA lam A B)^[n] (alphaShear lam A p) := by
  induction n generalizing p with | zero => rfl | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl
/-- Injectivity of `alphaShear lam A` on `ℝ × ℝ`. -/
theorem alphaShear_injective (lam A : ℝ) : Injective (alphaShear lam A) :=
  (show LeftInverse (alphaShear (-lam) A) (alphaShear lam A) from alphaShear_inv lam A).injective
/-- Characterization of `(1, 1)` as the unique preimage of `(1, 1)` under `alphaShear`. -/
theorem alphaShear_eq_one_iff (lam A : ℝ) {p : ℝ × ℝ} :
    alphaShear lam A p = (1, 1) ↔ p = (1, 1) :=
  ⟨fun h ↦ alphaShear_injective lam A (h.trans (by ext <;> simp [alphaShear_apply])),
   by rintro rfl; ext <;> simp [alphaShear_apply]⟩
/-- Positive fixed points of `singleHumpMapAB lam A B` reduce to `(1, 1)`. -/
theorem singleHumpMapAB_fixed_iff {lam A B : ℝ} (hlam : lam ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) : singleHumpMapAB lam A B p = p ↔ p = (1, 1) := by
  refine ⟨fun h ↦ ?_, by rintro rfl; ext <;> simp [singleHumpMapAB_apply, alphaShear_apply,
    betaShear_apply]⟩
  rw [singleHumpMapAB_apply, betaShear_apply] at h; obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rw [alphaShear_apply] at h1 h2; rw [h1] at h2
  have he2 := (exp_eq_one_iff _).mp (mul_left_cancel₀ hp.2.ne' (by simpa using h2))
  have hp1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp he2).resolve_right hB)).resolve_right hlam)
  rw [hp1, one_mul, exp_eq_one_iff] at h1
  exact Prod.ext hp1 (sub_eq_zero.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hA)).resolve_right hlam)).symm
/-- Positive fixed points of `singleHumpMapBA lam A B` reduce to `(1, 1)`. -/
theorem singleHumpMapBA_fixed_iff {lam A B : ℝ} (hlam : lam ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) : singleHumpMapBA lam A B p = p ↔ p = (1, 1) := by
  set q := alphaShear (-lam) A p
  have hpq : alphaShear lam A q = p := by simpa [q] using alphaShear_inv (-lam) A p
  have hba : singleHumpMapBA lam A B p = alphaShear lam A (singleHumpMapAB lam A B q) := by
    rw [← hpq]; rfl
  have hq : 0 < q.1 ∧ 0 < q.2 := ⟨mul_pos hp.1 (exp_pos _), hp.2⟩
  rw [show (singleHumpMapBA lam A B p = p) ↔
      alphaShear lam A (singleHumpMapAB lam A B q) = alphaShear lam A q by rw [hba, hpq],
    (alphaShear_injective lam A).eq_iff,
    singleHumpMapAB_fixed_iff hlam hA hB hq, alphaShear_eq_one_iff]
/-- Algebraic characterization of positive period-2 points of `singleHumpMapAB`. -/
theorem singleHumpMapAB_sq_fixed_iff {lam A B : ℝ} (hlam : lam ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) : (singleHumpMapAB lam A B)^[2] p = p ↔
      2 - p.1 = p.1 * exp ((1 - p.2) * lam * A) ∧ 2 - p.2 = p.2 * exp ((1 - p.1) * lam * B) := by
  have ha : lam * A ≠ 0 := mul_ne_zero hlam hA; have hb : lam * B ≠ 0 := mul_ne_zero hlam hB
  set u₁ := p.1 * exp ((1 - p.2) * lam * A); set v₁ := p.2 * exp ((u₁ - 1) * lam * B)
  change singleHumpMapAB lam A B (u₁, v₁) = p ↔ _
  simp only [singleHumpMapAB_apply, alphaShear_apply, betaShear_apply]; rw [Prod.ext_iff]
  refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
  · have hu' : u₁ * exp ((1 - v₁) * lam * A) = p.1 := hu
    have he1 := (exp_eq_one_iff _).mp <|
      mul_left_cancel₀ hp.1.ne' (by simpa [u₁, mul_assoc, ← exp_add] using hu')
    have hv1 : v₁ = 2 - p.2 := by linarith [(mul_eq_zero.mp
      (by linear_combination he1 : (2 - p.2 - v₁) * (lam * A) = 0)).resolve_right ha]
    have hv' : v₁ * exp ((p.1 - 1) * lam * B) = p.2 := by simpa [hu'] using hv
    have he2 := (exp_eq_one_iff _).mp <|
      mul_left_cancel₀ hp.2.ne' (by simpa [v₁, mul_assoc, ← exp_add] using hv')
    have hu1 : u₁ = 2 - p.1 := by linarith [(mul_eq_zero.mp
      (by linear_combination he2 : (u₁ + p.1 - 2) * (lam * B) = 0)).resolve_right hb]
    exact ⟨hu1.symm, by rw [← hv1]; dsimp [v₁]; rw [show u₁ - 1 = 1 - p.1 by linarith]⟩
  · have hv1 : v₁ = 2 - p.2 := by dsimp [v₁]; rw [show u₁ - 1 = 1 - p.1 by linarith [hu], ← hv]
    have hu2 : u₁ * exp ((1 - v₁) * lam * A) = p.1 := by
      dsimp [u₁]; rw [mul_assoc, ← exp_add, show (1 - p.2) * lam * A + (1 - v₁) * lam * A = 0 by
        rw [hv1]; ring, exp_zero, mul_one]
    exact ⟨hu2, by rw [hu2]; dsimp [v₁]; rw [mul_assoc, ← exp_add,
      show (u₁ - 1) * lam * B + (p.1 - 1) * lam * B = 0 by rw [← hu]; ring, exp_zero, mul_one]⟩
/-- Symmetric `A = B` positive period-2 points of `singleHumpMapAB` lie on `u = v`. -/
theorem singleHumpMapAB_sq_fixed_diag {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A) {p : ℝ × ℝ}
    (hp : 0 < p.1 ∧ 0 < p.2) (hfix : (singleHumpMapAB lam A A)^[2] p = p) : p.1 = p.2 := by
  obtain ⟨h1, h2⟩ := (singleHumpMapAB_sq_fixed_iff hlam.ne' hA.ne' hA.ne' hp).mp hfix
  let g : ℝ → ℝ := fun u ↦ 2 / (1 + exp ((1 - u) * lam * A))
  have hg : StrictMono g := fun u v huv ↦ div_lt_div_of_pos_left two_pos (by positivity) <|
    add_lt_add_right (exp_lt_exp.mpr (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (by linarith : 1 - v < 1 - u) hlam) hA)) 1
  have hp1 : p.1 = g p.2 := eq_div_of_mul_eq (by positivity) (by linarith)
  have hp2 : p.2 = g p.1 := eq_div_of_mul_eq (by positivity) (by linarith)
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  exacts [(by linarith [hg hlt]), heq, (by linarith [hg hgt])]
/-- Symmetric `A = B` positive period-2 points of `singleHumpMapBA` lie on `u + v = 2`. -/
theorem singleHumpMapBA_sq_fixed_antidiag {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A) {q : ℝ × ℝ}
    (hq : 0 < q.1 ∧ 0 < q.2) (hfix : (singleHumpMapBA lam A A)^[2] q = q) : q.1 + q.2 = 2 := by
  set p := alphaShear (-lam) A q; have hp : 0 < p.1 ∧ 0 < p.2 := ⟨mul_pos hq.1 (exp_pos _), hq.2⟩
  have hpq : alphaShear lam A p = q := by simpa [p] using alphaShear_inv (-lam) A q
  have hfp : (singleHumpMapAB lam A A)^[2] p = p := alphaShear_injective lam A
    (by rw [alphaShear_iterate_singleHumpMapAB, hpq, hfix])
  have hd := singleHumpMapAB_sq_fixed_diag hlam hA hp hfp
  obtain ⟨h1, -⟩ := (singleHumpMapAB_sq_fixed_iff hlam.ne' hA.ne' hA.ne' hp).mp hfp
  rw [← hpq, alphaShear_apply]; linarith
private noncomputable def h2T (a b t : ℝ) : ℝ :=
  log (1 + t) - log (1 - t) - b * (1 - 2 * (exp (a * t) + 1)⁻¹)
private noncomputable def h2TDeriv (a b t : ℝ) : ℝ :=
  (1 + t)⁻¹ + (1 - t)⁻¹ - 2 * a * b * exp (a * t) / (exp (a * t) + 1) ^ 2
private lemma hasDerivAt_h2T {a b t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    HasDerivAt (h2T a b) (h2TDeriv a b t) t := by
  have h1 := ((hasDerivAt_id' t).const_add 1).log (by linarith [ht.1])
  have h2 : HasDerivAt (fun s ↦ log (1 - s)) (-1 / (1 - t)) t := by
    simpa [neg_div] using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).log
      (by linarith [ht.2])
  have he : HasDerivAt (fun s ↦ exp (a * s) + 1) (a * exp (a * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul a).exp.add_const 1
  exact ((h1.fun_sub h2).fun_sub (((hasDerivAt_const t (1 : ℝ)).fun_sub
    ((he.inv (by positivity)).const_mul 2)).const_mul b)).congr_deriv (by dsimp [h2TDeriv]; ring)
private lemma strictMonoOn_h2TDeriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (h2TDeriv a b) (Ico 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt; dsimp only [h2TDeriv]
  have hinv {s : ℝ} (hs : s ∈ Ico 0 1) : (1 + s)⁻¹ + (1 - s)⁻¹ = 2 / (1 - s ^ 2) := by
    rw [inv_eq_one_div, inv_eq_one_div, div_add_div _ _ (by linarith [hs.1]) (by linarith [hs.2])]
    exact congrArg₂ (· / ·) (by ring) (by ring)
  have hfrac1 : (1 + t₁)⁻¹ + (1 - t₁)⁻¹ < (1 + t₂)⁻¹ + (1 - t₂)⁻¹ := hinv ht₁ ▸ hinv ht₂ ▸
    div_lt_div_of_pos_left two_pos (by nlinarith [ht₂.1, ht₂.2]) (by nlinarith [ht₁.1, hlt])
  set u₁ := exp (a * t₁); set u₂ := exp (a * t₂)
  have hu1 : 1 ≤ u₁ := one_le_exp (mul_nonneg ha.le ht₁.1)
  have hu12 : u₁ < u₂ := exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt ha)
  have hprod : 0 ≤ (u₂ - u₁) * (u₁ * u₂ - 1) := mul_nonneg (sub_nonneg.mpr hu12.le) (by nlinarith)
  have hfrac2 : u₂ / (u₂ + 1) ^ 2 ≤ u₁ / (u₁ + 1) ^ 2 :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
  have hm := mul_le_mul_of_nonneg_left hfrac2 (show 0 ≤ 2 * a * b by positivity)
  simp only [mul_div_assoc] at hm ⊢; linarith
private lemma exists_unique_pos_root_h2T {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 4 < a * b) :
    ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∀ t, (t ∈ Ioo (-1) 1 ∧ t ≠ 0 ∧ h2T a b t = 0) ↔ t = t₀ ∨ t = -t₀ := by
  have h0 : h2T a b 0 = 0 := by simp [h2T]; norm_num
  have hd0 : h2TDeriv a b 0 < 0 := by dsimp [h2TDeriv]; rw [mul_zero, exp_zero]; linarith
  have hc_drv : ContinuousAt (h2TDeriv a b) 0 := by unfold h2TDeriv; fun_prop (disch := positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (hc_drv.eventually (gt_mem_nhds hd0))
  set t₁ := min (1 / 4) (δ₁ / 2); have ht₁_pos : 0 < t₁ := by positivity
  have ht₁_lt1 : t₁ < 1 := by linarith [min_le_left (1 / 4) (δ₁ / 2)]
  have hc_sub {l u : ℝ} (hl : -1 < l) (hu : u < 1) : ContinuousOn (h2T a b) (Icc l u) :=
    fun s hs ↦ (hasDerivAt_h2T ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ).continuousAt.continuousWithinAt
  have ht₁_neg : h2T a b t₁ < 0 := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (h2T a b) (h2TDeriv a b) ht₁_pos
      (hc_sub (by norm_num) ht₁_lt1) fun s hs ↦
        hasDerivAt_h2T ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hc_neg : h2TDeriv a b c < 0 := hδ₁ (y := c) <| by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2, min_le_right (1 / 4) (δ₁ / 2)]
    rw [h0, sub_zero, sub_zero, eq_div_iff ht₁_pos.ne'] at hslope; nlinarith
  set δ₂ := min (1 / 2) (exp (-(b + 1))); set t₂ := 1 - δ₂
  have hδ₂_pos : 0 < δ₂ := by positivity
  have ht₂_lt1 : t₂ < 1 := by linarith
  have ht₂_gt : t₁ ≤ t₂ := by
    linarith [min_le_left (1 / 4) (δ₁ / 2), min_le_left (1 / 2) (exp (-(b + 1)))]
  have ht₂_pos : 0 < h2T a b t₂ := by
    have hl1 : 0 < log (1 + t₂) := log_pos (by linarith [min_le_left (1 / 2) (exp (-(b + 1)))])
    have hl2 : log (1 - t₂) ≤ -(b + 1) := by
      rw [show 1 - t₂ = δ₂ by ring, ← log_exp (-(b + 1))]
      exact log_le_log (by positivity) (min_le_right _ _)
    have : 0 ≤ 2 * (exp (a * t₂) + 1)⁻¹ := by positivity
    dsimp [h2T]; nlinarith
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc ht₂_gt
    (hc_sub (by linarith) ht₂_lt1) ⟨ht₁_neg.le, ht₂_pos.le⟩
  have ht₀_Ioo : t₀ ∈ Ioo 0 1 := ⟨by linarith [ht₀_mem.1], by linarith [ht₀_mem.2]⟩
  have huniq {r₁ r₂ : ℝ} (hr1 : 0 < r₁) (hr12 : r₁ < r₂) (hr2 : r₂ < 1)
      (hz1 : h2T a b r₁ = 0) (hz2 : h2T a b r₂ = 0) : False := by
    obtain ⟨c₁, hc₁, hdc₁⟩ := exists_hasDerivAt_eq_zero hr1 (hc_sub (by norm_num) (hr12.trans hr2))
      (h0.trans hz1.symm) fun s hs ↦ hasDerivAt_h2T ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨c₂, hc₂, hdc₂⟩ := exists_hasDerivAt_eq_zero hr12 (hc_sub (by linarith) hr2)
      (hz1.trans hz2.symm) fun s hs ↦ hasDerivAt_h2T ⟨by linarith [hs.1], by linarith [hs.2]⟩
    linarith [strictMonoOn_h2TDeriv ha hb ⟨hc₁.1.le, by linarith [hc₁.2]⟩
      ⟨by linarith [hc₂.1], by linarith [hc₂.2]⟩ (hc₁.2.trans hc₂.1)]
  have hodd {s : ℝ} (hs : s ∈ Ioo (-1) 1) : h2T a b (-s) = -h2T a b s := by
    dsimp [h2T]; rw [show 1 + -s = 1 - s by ring, show 1 - -s = 1 + s by ring, mul_neg, exp_neg]
    have hinv : 1 - 2 * ((exp (a * s))⁻¹ + 1)⁻¹ = -(1 - 2 * (exp (a * s) + 1)⁻¹) := by
      field_simp [(show exp (a * s) + 1 ≠ 0 by positivity),
        (show (exp (a * s))⁻¹ + 1 ≠ 0 by positivity), (exp_pos (a * s)).ne']; ring
    rw [hinv]; ring
  have hpos_eq {s : ℝ} (hs : s ∈ Ioo 0 1) (hz : h2T a b s = 0) : s = t₀ := by
    rcases lt_trichotomy s t₀ with h1 | h2 | h3
    exacts [(huniq hs.1 h1 ht₀_Ioo.2 hz ht₀_zero).elim, h2,
      (huniq ht₀_Ioo.1 h3 hs.2 ht₀_zero hz).elim]
  refine ⟨t₀, ht₀_Ioo, fun t ↦ ⟨fun ⟨ht, ht0, hz⟩ ↦ ?_, fun ht ↦ ?_⟩⟩
  · rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · exact Or.inr <| neg_eq_iff_eq_neg.mp <|
        hpos_eq ⟨by linarith, by linarith [ht.1]⟩ (by rw [hodd ht, hz, neg_zero])
    · exact (ht0 rfl).elim
    · exact Or.inl <| hpos_eq ⟨hpos, ht.2⟩ hz
  · rcases ht with rfl | rfl
    · exact ⟨⟨by linarith [ht₀_Ioo.1], ht₀_Ioo.2⟩, ht₀_Ioo.1.ne', ht₀_zero⟩
    · exact ⟨⟨by linarith [ht₀_Ioo.2], by linarith [ht₀_Ioo.1]⟩, by linarith [ht₀_Ioo.1],
        by rw [hodd ⟨by linarith [ht₀_Ioo.1], ht₀_Ioo.2⟩, ht₀_zero, neg_zero]⟩
/-- Equivalence `2 / √(A * B) < lam → 0 < lam ∧ 4 < (lam * A) * (lam * B)` for `A, B > 0`. -/
theorem four_lt_mul_of_div_sqrt_lt {lam A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlam : 2 / √(A * B) < lam) : 0 < lam ∧ 4 < (lam * A) * (lam * B) := by
  have hs : 0 < √(A * B) := sqrt_pos.mpr (mul_pos hA hB)
  have h2 : 2 < lam * √(A * B) := (div_lt_iff₀ hs).mp hlam
  have hsq : 4 < (lam * √(A * B)) ^ 2 := by nlinarith
  rw [mul_pow, sq_sqrt (mul_pos hA hB).le] at hsq
  exact ⟨lt_trans (div_pos two_pos hs) hlam, by linarith⟩
/-- Exact cardinality `2` for nontrivial positive period-2 points of `singleHumpMapAB`. -/
theorem ncard_singleHumpMapAB_sq_fixed {lam A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlam : 2 / √(A * B) < lam) :
    {p : ℝ × ℝ | (0 < p.1 ∧ 0 < p.2) ∧ p ≠ (1, 1) ∧ (singleHumpMapAB lam A B)^[2] p = p}.ncard =
      2 := by
  obtain ⟨hlam_pos, hab⟩ := four_lt_mul_of_div_sqrt_lt hA hB hlam
  set a := lam * A; set b := lam * B
  obtain ⟨t₀, ht₀, hroots⟩ :=
    exists_unique_pos_root_h2T (mul_pos hlam_pos hA) (mul_pos hlam_pos hB) hab
  let Φ : ℝ → ℝ × ℝ := fun t ↦ (2 * exp (a * t) / (exp (a * t) + 1), 1 + t)
  refine Set.ncard_eq_two.mpr ⟨Φ t₀, Φ (-t₀), fun h ↦ by linarith [ht₀.1, congrArg Prod.snd h], ?_⟩
  ext p; simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hp, hne, hfix⟩ ↦ ?_, fun hp_mem ↦ ?_⟩
  · obtain ⟨hu, hv⟩ := (singleHumpMapAB_sq_fixed_iff hlam_pos.ne' hA.ne' hB.ne' hp).mp hfix
    set t := p.2 - 1
    have ht_Ioo : t ∈ Ioo (-1) 1 :=
      ⟨by linarith [hp.2], by linarith [mul_pos hp.2 (exp_pos ((1 - p.1) * lam * B)), hv]⟩
    have hp1 : p.1 = 2 * exp (a * t) / (exp (a * t) + 1) := by
      have h1 : p.1 * (1 + (exp (a * t))⁻¹) = 2 := by
        rw [← exp_neg, show -(a * t) = (1 - p.2) * lam * A by dsimp [a, t]; ring]; linarith
      exact eq_div_of_mul_eq (by positivity) <| by
        have h2 : p.1 * (exp (a * t) + 1) = p.1 * (1 + (exp (a * t))⁻¹) * exp (a * t) := by
          field_simp [(exp_pos (a * t)).ne']
        rw [h2, h1]
    have ht0 : t ≠ 0 := fun ht0 ↦ hne <| Prod.ext (by rw [hp1, ht0]; norm_num) (by linarith)
    have hh : h2T a b t = 0 := by
      have hexp_eq : (1 - p.1) * lam * B = -(b * (1 - 2 * (exp (a * t) + 1)⁻¹)) := by
        rw [hp1]; dsimp [b]; field_simp [(show exp (a * t) + 1 ≠ 0 by positivity)]; ring
      have hv' : (1 + t) / (1 - t) = exp (b * (1 - 2 * (exp (a * t) + 1)⁻¹)) := by
        rw [show 2 - p.2 = 1 - t by dsimp [t]; ring, show p.2 = 1 + t by dsimp [t]; ring,
          hexp_eq, exp_neg, ← div_eq_mul_inv, eq_div_iff (exp_pos _).ne'] at hv
        exact (div_eq_iff (by linarith [ht_Ioo.2])).mpr (by linarith)
      have hlog := congrArg log hv'
      rw [log_div (by linarith [ht_Ioo.1]) (by linarith [ht_Ioo.2]), log_exp] at hlog
      dsimp [h2T]; linarith
    rcases (hroots t).mp ⟨ht_Ioo, ht0, hh⟩ with h_eq | h_eq <;> [left; right] <;>
      exact Prod.ext (by dsimp [Φ]; rw [← h_eq, hp1]) (by dsimp [Φ]; rw [← h_eq]; ring)
  · obtain ⟨t, ht_or, rfl⟩ : ∃ t, (t = t₀ ∨ t = -t₀) ∧ p = Φ t :=
      hp_mem.elim (fun h ↦ ⟨t₀, Or.inl rfl, h⟩) (fun h ↦ ⟨-t₀, Or.inr rfl, h⟩)
    obtain ⟨ht_Ioo, ht0, hh⟩ := (hroots t).mpr ht_or
    have hp_pos : 0 < (Φ t).1 ∧ 0 < (Φ t).2 :=
      ⟨by dsimp [Φ]; positivity, by dsimp [Φ]; linarith [ht_Ioo.1]⟩
    refine ⟨hp_pos, fun heq ↦ ht0 (by linarith [congrArg Prod.snd heq]),
      (singleHumpMapAB_sq_fixed_iff hlam_pos.ne' hA.ne' hB.ne' hp_pos).mpr ⟨?_, ?_⟩⟩
    · dsimp [Φ]; rw [show (1 - (1 + t)) * lam * A = -(a * t) by dsimp [a]; ring, exp_neg]
      field_simp [(exp_pos (a * t)).ne', (show exp (a * t) + 1 ≠ 0 by positivity)]; ring
    · have hexp : (1 + t) / (1 - t) = exp (b * (1 - 2 * (exp (a * t) + 1)⁻¹)) := by
        rw [← exp_log (div_pos (by linarith [ht_Ioo.1]) (by linarith [ht_Ioo.2]))]
        exact congrArg exp <| by
          rw [log_div (by linarith [ht_Ioo.1]) (by linarith [ht_Ioo.2])]
          dsimp [h2T] at hh; linarith
      dsimp [Φ]; rw [show (1 - 2 * exp (a * t) / (exp (a * t) + 1)) * lam * B =
          -(b * (1 - 2 * (exp (a * t) + 1)⁻¹)) by
        dsimp [b]; field_simp [(show exp (a * t) + 1 ≠ 0 by positivity)]; ring, exp_neg, ← hexp]
      field_simp [show 1 - t ≠ 0 by linarith [ht_Ioo.2], show 1 + t ≠ 0 by linarith [ht_Ioo.1]]
      ring
/-- Exact cardinality `2` for nontrivial positive period-2 points of `singleHumpMapBA`. -/
theorem ncard_singleHumpMapBA_sq_fixed {lam A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlam : 2 / √(A * B) < lam) :
    {q : ℝ × ℝ | (0 < q.1 ∧ 0 < q.2) ∧ q ≠ (1, 1) ∧ (singleHumpMapBA lam A B)^[2] q = q}.ncard =
      2 := by
  have himg : {q : ℝ × ℝ | (0 < q.1 ∧ 0 < q.2) ∧ q ≠ (1, 1) ∧
      (singleHumpMapBA lam A B)^[2] q = q} = alphaShear lam A ''
        {p : ℝ × ℝ | (0 < p.1 ∧ 0 < p.2) ∧ p ≠ (1, 1) ∧ (singleHumpMapAB lam A B)^[2] p = p} := by
    ext q; simp only [Set.mem_ofPred_eq, mem_image]
    refine ⟨fun ⟨hq, hne, hfix⟩ ↦ ⟨alphaShear (-lam) A q, ?_,
        by simpa using alphaShear_inv (-lam) A q⟩, fun ⟨p, ⟨hp, hne, hfix⟩, hqp⟩ ↦ ?_⟩
    · refine ⟨⟨mul_pos hq.1 (exp_pos _), hq.2⟩,
        mt (alphaShear_eq_one_iff (-lam) A).mp hne, alphaShear_injective lam A ?_⟩
      rw [alphaShear_iterate_singleHumpMapAB, show alphaShear lam A (alphaShear (-lam) A q) = q
        by simpa using alphaShear_inv (-lam) A q, hfix]
    · subst hqp; exact ⟨⟨mul_pos hp.1 (exp_pos _), hp.2⟩,
        mt (alphaShear_eq_one_iff lam A).mp hne, by rw [← alphaShear_iterate_singleHumpMapAB, hfix]⟩
  rw [himg, Set.ncard_image_of_injective _ (alphaShear_injective lam A),
    ncard_singleHumpMapAB_sq_fixed hA hB hlam]
/-- Iterates of `volterraPoincareMap` on `posQuadrant` match `F` whenever both agree there. -/
theorem poincare_iterate_eq_of_eq_on_pos {T lam : ℝ} {α β : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ × ℝ} (hF_pos : MapsTo F posQuadrant posQuadrant)
    (hPF : ∀ p, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β p = F p) (n : ℕ) {p : ℝ × ℝ}
    (hp : 0 < p.1 ∧ 0 < p.2) : (volterraPoincareMap T lam α β)^[n] p = F^[n] p := by
  induction n generalizing p with | zero => simp | succ m ih =>
    rw [iterate_succ_apply, iterate_succ_apply, hPF p hp, ih (hF_pos hp)]
/-- Characterization of `nT`-periodic coexistence states via fixed points of `F^[n]`. -/
theorem isCoexistenceState_iff_mapFixed {n : ℕ} (hn : 1 ≤ n) {T lam : ℝ} (hlam : 0 ≤ lam)
    {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β) {F : ℝ × ℝ → ℝ × ℝ}
    (hF_pos : MapsTo F posQuadrant posQuadrant)
    (hPF : ∀ p, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β p = F p) {z : ℝ → ℝ × ℝ} :
    IsCoexistenceState ((n : ℝ) * T) lam α β z ↔
      (∀ t, z t = volterraFlow lam α β 0 t (z 0)) ∧ (0 < (z 0).1 ∧ 0 < (z 0).2) ∧
        F^[n] (z 0) = z 0 := by
  refine ⟨fun hz ↦ ?_, fun ⟨hz_eq, hp, hfix⟩ ↦ ?_⟩
  · have hflow (t : ℝ) := eq_volterraFlow_of_isGlobalODESol hw.2.1 hw.2.2.1 hz.2 hz.1.2 0 t
    have hit := (isCoexistenceState_volterraFlow_iff_iterate_eq hlam hw hn (hz.2 0)).mp
      ((funext hflow : z = _) ▸ hz)
    rw [poincare_iterate_eq_of_eq_on_pos hF_pos hPF n (hz.2 0)] at hit
    exact ⟨hflow, hz.2 0, hit⟩
  · rwa [funext hz_eq, isCoexistenceState_volterraFlow_iff_iterate_eq hlam hw hn hp,
      poincare_iterate_eq_of_eq_on_pos hF_pos hPF n hp]
/-- General equilibrium uniqueness for `T`-periodic coexistence states via Poincaré map `F`. -/
theorem unique_T_periodic_of_poincare {T lam : ℝ} (hlam : 0 < lam) {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) {F : ℝ × ℝ → ℝ × ℝ} (hF_pos : MapsTo F posQuadrant posQuadrant)
    (hPF : ∀ p, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β p = F p)
    (hF1 : ∀ p, 0 < p.1 ∧ 0 < p.2 → F p = p → p = (1, 1)) {z : ℝ → ℝ × ℝ} :
    IsCoexistenceState T lam α β z ↔ ∀ t, z t = (1, 1) := by
  refine ⟨fun hz t ↦ ?_, fun h ↦ (funext h : z = _) ▸ equilibrium_isCoexistenceState T lam α β⟩
  have hz' : IsCoexistenceState (((1 : ℕ) : ℝ) * T) lam α β z := by simpa using hz
  obtain ⟨hfl, hp, hfix⟩ := (isCoexistenceState_iff_mapFixed le_rfl hlam.le hw hF_pos hPF).mp hz'
  rw [hfl t, hF1 _ hp hfix, volterraFlow_equilibrium hw.2.1 hw.2.2.1]
private lemma ncard_nontrivialCoexistence_of_poincare {T lam : ℝ} (hlam : 0 ≤ lam) {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) {F : ℝ × ℝ → ℝ × ℝ} (hF_pos : MapsTo F posQuadrant posQuadrant)
    (hPF : ∀ p, 0 < p.1 ∧ 0 < p.2 → volterraPoincareMap T lam α β p = F p)
    (hc : {p : ℝ × ℝ | (0 < p.1 ∧ 0 < p.2) ∧ p ≠ (1, 1) ∧ F^[2] p = p}.ncard = 2) :
    {z : ℝ → ℝ × ℝ | IsNontrivialCoexistenceState (2 * T) lam α β z}.Finite ∧
      {z : ℝ → ℝ × ℝ | IsNontrivialCoexistenceState (2 * T) lam α β z}.ncard = 2 := by
  obtain ⟨p₁, p₂, hpne, hpair⟩ := Set.ncard_eq_two.mp hc
  have hm1 : p₁ ∈ {p : ℝ × ℝ | (0 < p.1 ∧ 0 < p.2) ∧ p ≠ (1, 1) ∧ F^[2] p = p} := hpair ▸ Or.inl rfl
  have hm2 : p₂ ∈ {p : ℝ × ℝ | (0 < p.1 ∧ 0 < p.2) ∧ p ≠ (1, 1) ∧ F^[2] p = p} := hpair ▸ Or.inr rfl
  let z₁ : ℝ → ℝ × ℝ := fun t ↦ volterraFlow lam α β 0 t p₁
  let z₂ : ℝ → ℝ × ℝ := fun t ↦ volterraFlow lam α β 0 t p₂
  have hz_eq : {z : ℝ → ℝ × ℝ | IsNontrivialCoexistenceState (2 * T) lam α β z} = {z₁, z₂} := by
    ext z; simp only [Set.mem_ofPred_eq, isNontrivialCoexistenceState_iff, mem_insert_iff,
      mem_singleton_iff, show (2 : ℝ) * T = ((2 : ℕ) : ℝ) * T by norm_num,
      isCoexistenceState_iff_mapFixed (by omega : 1 ≤ 2) hlam hw hF_pos hPF]
    refine ⟨fun ⟨⟨hfl, hp, hfix⟩, hne⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · rcases (hpair ▸ ⟨hp, hne, hfix⟩ : z 0 ∈ ({p₁, p₂} : Set _)) with h1 | h2
      · exact Or.inl (funext fun t ↦ by rw [hfl t, h1])
      · exact Or.inr (funext fun t ↦ by rw [hfl t, h2])
    · rcases hmem with rfl | rfl
      · have h0 : z₁ 0 = p₁ := volterraFlow_init lam α β 0 hm1.1
        exact ⟨⟨fun t ↦ congrArg (volterraFlow lam α β 0 t) h0.symm,
          h0 ▸ hm1.1, h0 ▸ hm1.2.2⟩, h0 ▸ hm1.2.1⟩
      · have h0 : z₂ 0 = p₂ := volterraFlow_init lam α β 0 hm2.1
        exact ⟨⟨fun t ↦ congrArg (volterraFlow lam α β 0 t) h0.symm,
          h0 ▸ hm2.1, h0 ▸ hm2.2.2⟩, h0 ▸ hm2.2.1⟩
  have hzne : z₁ ≠ z₂ := fun h ↦ hpne <| by
    simpa [z₁, z₂, volterraFlow_init lam α β 0 hm1.1, volterraFlow_init lam α β 0 hm2.1] using
      congrFun h 0
  rw [hz_eq]; exact ⟨Set.toFinite _, Set.ncard_pair hzne⟩
/-- Explicit `α`-shear bijection between `nT`-periodic coexistence states under `AB` and `BA`. -/
noncomputable def coexistenceStateEquivABToBA {n : ℕ} (hn : 1 ≤ n) {T lam : ℝ} (hlam : 0 ≤ lam)
    {α₁ β₁ α₂ β₂ : ℝ → ℝ} (hw₁ : AdmissibleWeights T α₁ β₁) (hw₂ : AdmissibleWeights T α₂ β₂)
    {t₀ t₁ t₂ t₃ s₀ s₁ s₂ s₃ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T)
    (hs₀ : 0 ≤ s₀) (hs₀₁ : s₀ < s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂₃ : s₂ < s₃) (hs₃ : s₃ ≤ T)
    (hα₁ : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → α₁ t = 0) (hβ₁ : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → β₁ t = 0)
    (hβ₂ : ∀ t ∈ Icc 0 T, t ∉ Icc s₀ s₁ → β₂ t = 0) (hα₂ : ∀ t ∈ Icc 0 T, t ∉ Icc s₂ s₃ → α₂ t = 0)
    (hA : ∫ s in 0..T, α₁ s = ∫ s in 0..T, α₂ s) (hB : ∫ s in 0..T, β₁ s = ∫ s in 0..T, β₂ s) :
    {z : ℝ → ℝ × ℝ // IsCoexistenceState ((n : ℝ) * T) lam α₁ β₁ z} ≃
      {w : ℝ → ℝ × ℝ // IsCoexistenceState ((n : ℝ) * T) lam α₂ β₂ w} :=
  (coexistenceStateEquivFixedPoints hlam hw₁ hn).trans <| Equiv.trans
    ⟨fun p ↦ ⟨alphaShear lam (∫ s in 0..T, α₁ s) p.1,
        ⟨mul_pos p.2.1.1 (exp_pos _), p.2.1.2⟩, by
          set A := ∫ s in 0..T, α₁ s; set B := ∫ s in 0..T, β₁ s
          have hIt1 (r : ℝ × ℝ) (hr : 0 < r.1 ∧ 0 < r.2) := poincare_iterate_eq_of_eq_on_pos
            (bijOn_singleHumpMapAB_posQuadrant lam A B).mapsTo (fun _ hx ↦
              volterraPoincareMap_eq_singleHumpMapAB hlam hw₁ ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃ hα₁ hβ₁ hx)
            n hr
          have hIt2 (r : ℝ × ℝ) (hr : 0 < r.1 ∧ 0 < r.2) := poincare_iterate_eq_of_eq_on_pos
            (bijOn_singleHumpMapBA_posQuadrant lam A B).mapsTo (fun _ hy ↦ by
              rw [volterraPoincareMap_eq_singleHumpMapBA hlam hw₂ hs₀ hs₀₁ hs₁₂ hs₂₃ hs₃
                hβ₂ hα₂ hy, ← hA, ← hB]) n hr
          rw [hIt2 (alphaShear lam A p.1) ⟨mul_pos p.2.1.1 (exp_pos _), p.2.1.2⟩,
            ← alphaShear_iterate_singleHumpMapAB, ← hIt1 p.1 p.2.1, p.2.2]⟩,
     fun q ↦ ⟨alphaShear (-lam) (∫ s in 0..T, α₁ s) q.1,
        ⟨mul_pos q.2.1.1 (exp_pos _), q.2.1.2⟩, by
          set A := ∫ s in 0..T, α₁ s; set B := ∫ s in 0..T, β₁ s
          have hIt1 (r : ℝ × ℝ) (hr : 0 < r.1 ∧ 0 < r.2) := poincare_iterate_eq_of_eq_on_pos
            (bijOn_singleHumpMapAB_posQuadrant lam A B).mapsTo (fun _ hx ↦
              volterraPoincareMap_eq_singleHumpMapAB hlam hw₁ ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃ hα₁ hβ₁ hx)
            n hr
          have hIt2 (r : ℝ × ℝ) (hr : 0 < r.1 ∧ 0 < r.2) := poincare_iterate_eq_of_eq_on_pos
            (bijOn_singleHumpMapBA_posQuadrant lam A B).mapsTo (fun _ hy ↦ by
              rw [volterraPoincareMap_eq_singleHumpMapBA hlam hw₂ hs₀ hs₀₁ hs₁₂ hs₂₃ hs₃
                hβ₂ hα₂ hy, ← hA, ← hB]) n hr
          rw [hIt1 (alphaShear (-lam) A q.1) ⟨mul_pos q.2.1.1 (exp_pos _), q.2.1.2⟩]
          exact alphaShear_injective lam A <| by
            rw [alphaShear_iterate_singleHumpMapAB, show alphaShear lam A (alphaShear (-lam) A q.1)
              = q.1 by simpa using alphaShear_inv (-lam) A q.1, ← hIt2 q.1 q.2.1, q.2.2]⟩,
     fun p ↦ Subtype.ext (alphaShear_inv lam _ p.1),
     fun q ↦ Subtype.ext (by simpa using alphaShear_inv (-lam) _ q.1)⟩
    (coexistenceStateEquivFixedPoints hlam hw₂ hn).symm
/-- Time-translation equivalence from a `BA` weight configuration at `τ₀ ∈ (t₁, t₂)` to `AB`. -/
theorem singleHumpBA_timeShift_ab {T ω lam t₀ t₁ t₂ t₃ τ₀ : ℝ} {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁)
    (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T) (hτ₀ : τ₀ ∈ Ioo t₁ t₂)
    (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → β t = 0) (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → α t = 0) :
    let α' := fun t ↦ α (t + τ₀); let β' := fun t ↦ β (t + τ₀)
    AdmissibleWeights T α' β' ∧ (∫ s in 0..T, α' s = ∫ s in 0..T, α s) ∧
      (∫ s in 0..T, β' s = ∫ s in 0..T, β s) ∧
      (0 ≤ t₂ - τ₀ ∧ t₂ - τ₀ < t₃ - τ₀ ∧ t₃ - τ₀ ≤ T + t₀ - τ₀ ∧ T + t₀ - τ₀ < T + t₁ - τ₀ ∧
        T + t₁ - τ₀ ≤ T) ∧
      (∀ t ∈ Icc 0 T, t ∉ Icc (t₂ - τ₀) (t₃ - τ₀) → α' t = 0) ∧
      (∀ t ∈ Icc 0 T, t ∉ Icc (T + t₀ - τ₀) (T + t₁ - τ₀) → β' t = 0) ∧
      ∀ z : ℝ → ℝ × ℝ, IsCoexistenceState ω lam α β z ↔
        IsCoexistenceState ω lam α' β' (timeShift τ₀ z) := by
  intro α' β'
  have hw' : AdmissibleWeights T α' β' := ⟨hw.1, hw.2.1.comp (by fun_prop),
    hw.2.2.1.comp (by fun_prop), fun t ↦ by dsimp [α']; rw [add_right_comm, hw.2.2.2.1 (t + τ₀)],
    fun t ↦ by dsimp [β']; rw [add_right_comm, hw.2.2.2.2.1 (t + τ₀)],
    fun t ↦ hw.2.2.2.2.2 (t + τ₀)⟩
  have hint {f : ℝ → ℝ} (hf : Periodic f T) : ∫ s in 0..T, f (s + τ₀) = ∫ s in 0..T, f s := by
    rw [integral_comp_add_right f τ₀, zero_add, add_comm T τ₀, hf.intervalIntegral_add_eq τ₀ 0,
      zero_add]
  refine ⟨hw', hint hw.2.2.2.1, hint hw.2.2.2.2.1, ⟨by linarith [hτ₀.2], by linarith, by linarith,
    by linarith, by linarith [hτ₀.1]⟩, fun t ht hnot ↦ ?_, fun t ht hnot ↦ ?_, fun z ↦ ?_⟩
  · dsimp [α']; rcases le_or_gt (t + τ₀) T with hle | hgt
    · exact hα (t + τ₀) ⟨by linarith [ht.1, hτ₀.1], hle⟩ fun h ↦
        hnot ⟨by linarith [h.1], by linarith [h.2]⟩
    · rw [show t + τ₀ = (t + τ₀ - T) + T by ring, hw.2.2.2.1 _]
      exact hα (t + τ₀ - T) ⟨by linarith, by linarith [ht.2, hτ₀.2, ht₂₃, ht₃]⟩
        fun h ↦ by linarith [h.1, ht.2, hτ₀.2]
  · dsimp [β']; rcases lt_or_ge (t + τ₀) T with hlt | hge
    · exact hβ (t + τ₀) ⟨by linarith [ht.1, hτ₀.1], hlt.le⟩ fun h ↦ by linarith [h.2, ht.1, hτ₀.1]
    · rw [show t + τ₀ = (t + τ₀ - T) + T by ring, hw.2.2.2.2.1 _]
      exact hβ (t + τ₀ - T) ⟨by linarith, by linarith [ht.2, hτ₀.2, ht₂₃, ht₃]⟩ fun h ↦
        hnot ⟨by linarith [h.1], by linarith [h.2]⟩
  · simp only [isCoexistenceState_iff, isPeriodicSol_iff, isGlobalODESol_iff]
    refine ⟨fun ⟨⟨hp, hs⟩, hpos⟩ ↦ ⟨⟨fun t ↦ by simp only [timeShift_apply]; rw [add_right_comm,
        hp (t + τ₀)], fun t ↦ ?_⟩, fun t ↦ hpos (t + τ₀)⟩,
      fun ⟨⟨hp, hs⟩, hpos⟩ ↦ ⟨⟨fun t ↦ by
          have h := hp (t - τ₀); simp only [timeShift_apply] at h
          rwa [sub_add_cancel, show t - τ₀ + ω + τ₀ = t + ω by ring] at h,
        fun t ↦ ?_⟩, fun t ↦ by simpa using hpos (t - τ₀)⟩⟩
    · have hd := (hs (t + τ₀)).scomp t ((hasDerivAt_id' t).add_const τ₀)
      rw [show (z ∘ fun x ↦ x + τ₀) = timeShift τ₀ z from funext fun _ ↦ by simp] at hd
      simpa [timeShift_apply, volterraField_apply, α', β'] using hd
    · have hd := (hs (t - τ₀)).scomp t ((hasDerivAt_id' t).sub_const τ₀)
      rw [show (timeShift τ₀ z ∘ fun x ↦ x - τ₀) = z from funext fun _ ↦ by simp] at hd
      simpa [timeShift_apply, volterraField_apply, α', β', sub_add_cancel] using hd
/-- Under single-hump `AB` support, `(1, 1)` is the unique `T`-periodic coexistence state. -/
theorem singleHumpAB_unique_T_periodic {T lam t₀ t₁ t₂ t₃ : ℝ} {α β : ℝ → ℝ} (hlam : 0 < lam)
    (hw : AdmissibleWeights T α β) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T) (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → α t = 0)
    (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → β t = 0) (hA : 0 < ∫ s in 0..T, α s)
    (hB : 0 < ∫ s in 0..T, β s) {z : ℝ → ℝ × ℝ} :
    IsCoexistenceState T lam α β z ↔ ∀ t, z t = (1, 1) :=
  unique_T_periodic_of_poincare hlam hw (bijOn_singleHumpMapAB_posQuadrant lam _ _).mapsTo
    (fun _ hp ↦ volterraPoincareMap_eq_singleHumpMapAB hlam.le hw ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃ hα hβ hp)
    fun _ hp ↦ (singleHumpMapAB_fixed_iff hlam.ne' hA.ne' hB.ne' hp).mp
/-- Under single-hump `AB` support and `lam > 2 / √(A₁ B₁)`, there are exact `2` nontrivial
`2T`-periodic coexistence states. -/
theorem singleHumpAB_twoT_ncard {T lam t₀ t₁ t₂ t₃ : ℝ} {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T) (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → α t = 0)
    (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → β t = 0) (hA : 0 < ∫ s in 0..T, α s)
    (hB : 0 < ∫ s in 0..T, β s) (hlam : 2 / √((∫ s in 0..T, α s) * ∫ s in 0..T, β s) < lam) :
    {z : ℝ → ℝ × ℝ | IsNontrivialCoexistenceState (2 * T) lam α β z}.Finite ∧
      {z : ℝ → ℝ × ℝ | IsNontrivialCoexistenceState (2 * T) lam α β z}.ncard = 2 :=
  have hlam_pos := (four_lt_mul_of_div_sqrt_lt hA hB hlam).1
  ncard_nontrivialCoexistence_of_poincare hlam_pos.le hw
    (bijOn_singleHumpMapAB_posQuadrant lam _ _).mapsTo
    (fun _ hp ↦ volterraPoincareMap_eq_singleHumpMapAB hlam_pos.le hw ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃
      hα hβ hp) (ncard_singleHumpMapAB_sq_fixed hA hB hlam)
/-- Under single-hump `BA` support, `(1, 1)` is the unique `T`-periodic coexistence state. -/
theorem singleHumpBA_unique_T_periodic {T lam t₀ t₁ t₂ t₃ : ℝ} {α β : ℝ → ℝ} (hlam : 0 < lam)
    (hw : AdmissibleWeights T α β) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T) (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → β t = 0)
    (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → α t = 0) (hA : 0 < ∫ s in 0..T, α s)
    (hB : 0 < ∫ s in 0..T, β s) {z : ℝ → ℝ × ℝ} :
    IsCoexistenceState T lam α β z ↔ ∀ t, z t = (1, 1) :=
  unique_T_periodic_of_poincare hlam hw (bijOn_singleHumpMapBA_posQuadrant lam _ _).mapsTo
    (fun _ hp ↦ volterraPoincareMap_eq_singleHumpMapBA hlam.le hw ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃ hβ hα hp)
    fun _ hp ↦ (singleHumpMapBA_fixed_iff hlam.ne' hA.ne' hB.ne' hp).mp
/-- Under single-hump `BA` support and `lam > 2 / √(A₁ B₁)`, there are exact `2` nontrivial
`2T`-periodic coexistence states. -/
theorem singleHumpBA_twoT_ncard {T lam t₀ t₁ t₂ t₃ : ℝ} {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T) (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → β t = 0)
    (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → α t = 0) (hA : 0 < ∫ s in 0..T, α s)
    (hB : 0 < ∫ s in 0..T, β s) (hlam : 2 / √((∫ s in 0..T, α s) * ∫ s in 0..T, β s) < lam) :
    {z : ℝ → ℝ × ℝ | IsNontrivialCoexistenceState (2 * T) lam α β z}.Finite ∧
      {z : ℝ → ℝ × ℝ | IsNontrivialCoexistenceState (2 * T) lam α β z}.ncard = 2 :=
  have hlam_pos := (four_lt_mul_of_div_sqrt_lt hA hB hlam).1
  ncard_nontrivialCoexistence_of_poincare hlam_pos.le hw
    (bijOn_singleHumpMapBA_posQuadrant lam _ _).mapsTo
    (fun _ hp ↦ volterraPoincareMap_eq_singleHumpMapBA hlam_pos.le hw ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃
      hβ hα hp) (ncard_singleHumpMapBA_sq_fixed hA hB hlam)
/-- Under symmetric single-hump `BA` support (`A₁ = B₁`) and `lam > 2 / A₁`, both nontrivial
`2T`-periodic coexistence states satisfy `(z 0).1 + (z 0).2 = 2`. -/
theorem singleHumpBA_twoT_antidiagonal {T lam t₀ t₁ t₂ t₃ : ℝ} {α β : ℝ → ℝ}
    (hw : AdmissibleWeights T α β) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T) (hβ : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → β t = 0)
    (hα : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → α t = 0) (hA : 0 < ∫ s in 0..T, α s)
    (hAB : ∫ s in 0..T, α s = ∫ s in 0..T, β s) (hlam : 2 / ∫ s in 0..T, α s < lam) :
    {z : ℝ → ℝ × ℝ | IsNontrivialCoexistenceState (2 * T) lam α β z ∧ (z 0).1 + (z 0).2 = 2} =
      {z : ℝ → ℝ × ℝ | IsNontrivialCoexistenceState (2 * T) lam α β z} ∧
    {z : ℝ → ℝ × ℝ | IsNontrivialCoexistenceState (2 * T) lam α β z ∧
      (z 0).1 + (z 0).2 = 2}.ncard = 2 := by
  have hlam_pos : 0 < lam := lt_trans (div_pos two_pos hA) hlam
  have hlam' : 2 / √((∫ s in 0..T, α s) * ∫ s in 0..T, β s) < lam := by
    rwa [← hAB, sqrt_mul_self hA.le]
  set A := ∫ s in 0..T, α s
  have heq : {z : ℝ → ℝ × ℝ | IsNontrivialCoexistenceState (2 * T) lam α β z ∧
      (z 0).1 + (z 0).2 = 2} =
        {z : ℝ → ℝ × ℝ | IsNontrivialCoexistenceState (2 * T) lam α β z} := by
    ext z; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro ⟨hz, _⟩
    have hz' : IsCoexistenceState (((2 : ℕ) : ℝ) * T) lam α β z := by simpa using hz
    obtain ⟨_, hp, hfix⟩ := (isCoexistenceState_iff_mapFixed (by omega : 1 ≤ 2) hlam_pos.le hw
      (bijOn_singleHumpMapBA_posQuadrant lam A A).mapsTo fun q hq ↦ by
        rw [volterraPoincareMap_eq_singleHumpMapBA hlam_pos.le hw ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃ hβ hα hq,
          ← hAB]).mp hz'
    exact singleHumpMapBA_sq_fixed_antidiag hlam_pos hA hp hfix
  exact ⟨heq, heq ▸ (singleHumpBA_twoT_ncard hw ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃ hβ hα hA
    (hAB ▸ hA) hlam').2⟩

end Papers.arxiv_2212_11280
