module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Goseling, Milan Lopuhaä-Zwakenberg,
   "Robust Optimization for Local Differential Privacy", arXiv:2205.05015 (v1),
   https://arxiv.org/abs/2205.05015. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05015.RobustDuality

import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Closed-Form Support Function of the Chi-Squared Uncertainty Set and Robust Utility

Formalization of Theorem `\ref{th:F_support}` (Section `\ref{sec:results}` and Appendix C) and
the convex reformulation `\eqref{eq:robuti2}` of the robust expected-distortion constraint in
Goseling and Lopuhaä-Zwakenberg (`arXiv:2205.05015v1`):

1. **Dual objective (`chiSqSupportDualObj`)**:
   `-2 * √c * ∑ (s, u), P_hat (s, u) * √(w (s, u) - v (s, u)) + max_{s, u} w (s, u) + c * (B + 1)`.
2. **Weak and strong duality (`supportFun_chiSqUncertaintySet_le_chiSqSupportDualObj`,
   `exists_supportFun_chiSqUncertaintySet_eq`, `supportFun_chiSqUncertaintySet_eq_sInf`)**:
   closed-form support function `\delta^*(v | \mathcal{F})` of `chiSqUncertaintySet P_hat B`
   (Theorem `\ref{th:F_support}`).
3. **Robust utility reformulation (`forall_expectedDistortion_le_chiSq_iff`)**:
   equivalence of `∀ P ∈ chiSqUncertaintySet P_hat B, expectedDistortion d P P_Y ≤ D` with
   the explicit convex dual constraint `\eqref{eq:robuti2}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2205_05015

section ChiSqSupport

/-- Dual objective for the support function of `chiSqUncertaintySet P_hat B`
(Theorem `\ref{th:F_support}`). -/
noncomputable def chiSqSupportDualObj {S U : Type*} [Fintype S] [Fintype U]
    [Nonempty S] [Nonempty U] (P_hat : S × U → ℝ) (B : ℝ)
    (v w : S × U → ℝ) (c : ℝ) : ℝ :=
  -2 * √c * ∑ p : S × U, P_hat p * √(w p - v p) +
    Finset.univ.sup' Finset.univ_nonempty w + c * (B + 1)

/-- Unfolding formula for `chiSqSupportDualObj`. -/
theorem chiSqSupportDualObj_def {S U : Type*} [Fintype S] [Fintype U]
    [Nonempty S] [Nonempty U] (P_hat : S × U → ℝ) (B : ℝ)
    (v w : S × U → ℝ) (c : ℝ) :
    chiSqSupportDualObj P_hat B v w c =
      -2 * √c * ∑ p : S × U, P_hat p * √(w p - v p) +
        Finset.univ.sup' Finset.univ_nonempty w + c * (B + 1) := by rfl

/-- Pointwise evaluation formula for `chiSqSupportDualObj`. -/
@[simp, grind =]
theorem chiSqSupportDualObj_apply {S U : Type*} [Fintype S] [Fintype U]
    [Nonempty S] [Nonempty U] (P_hat : S × U → ℝ) (B : ℝ)
    (v w : S × U → ℝ) (c : ℝ) :
    chiSqSupportDualObj P_hat B v w c =
      -2 * √c * ∑ p : S × U, P_hat p * √(w p - v p) +
        Finset.univ.sup' Finset.univ_nonempty w + c * (B + 1) := by rfl

private lemma ereal_sub_coe_le_sub_coe {x y : EReal} {c : ℝ} (h : x ≤ y) :
    x - (c : EReal) ≤ y - (c : EReal) := by
  cases x <;> cases y <;> simp_all [← EReal.coe_sub]

private lemma isOpen_setOf_forall_lt {ι : Type*} [Finite ι] (a : ℝ) :
    IsOpen {x : ι → ℝ | ∀ i, a < x i} := by
  have heq : {x : ι → ℝ | ∀ i, a < x i} = ⋂ i : ι, (fun x : ι → ℝ ↦ x i) ⁻¹' Ioi a := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

private lemma mem_intrinsicInterior_stdSimplex {ι : Type*} [Fintype ι]
    {P : ι → ℝ} (hP : ProbabilityTheory.IsProbDist P) (hpos : ∀ i, 0 < P i) :
    P ∈ intrinsicInterior ℝ {Q : ι → ℝ | ProbabilityTheory.IsProbDist Q} := by
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  refine ⟨subset_affineSpan ℝ _ hP, ?_⟩
  filter_upwards [(isOpen_setOf_forall_lt (0 : ℝ)).mem_nhds hpos] with Q hQpos hQaff
  let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun R := ∑ i : ι, R i
      map_add' R₁ R₂ := Finset.sum_add_distrib
      map_smul' r R := by simp [smul_eq_mul, Finset.mul_sum] }
  let H : AffineSubspace ℝ (ι → ℝ) := AffineSubspace.mk' P (LinearMap.ker L)
  have hsub : {R : ι → ℝ | ProbabilityTheory.IsProbDist R} ⊆ (H : Set (ι → ℝ)) := by
    intro R hR
    dsimp [H]
    change R -ᵥ P ∈ LinearMap.ker L
    rw [vsub_eq_sub, LinearMap.mem_ker, map_sub]
    change ∑ i : ι, R i - ∑ i : ι, P i = 0
    rw [hR.sum_eq_one, hP.sum_eq_one, sub_self]
  have hQH : Q ∈ (H : Set (ι → ℝ)) := affineSpan_le.2 hsub hQaff
  dsimp [H] at hQH
  change Q -ᵥ P ∈ LinearMap.ker L at hQH
  rw [vsub_eq_sub, LinearMap.mem_ker, map_sub] at hQH
  have hQsum : ∑ i : ι, Q i = 1 := by
    have h1 : (∑ i : ι, Q i) - ∑ i : ι, P i = 0 := hQH
    rw [hP.sum_eq_one] at h1
    linarith
  exact ProbabilityTheory.isProbDist_iff.2 ⟨fun i ↦ (hQpos i).le, hQsum⟩

private lemma slaterPointChiSq {ι : Type*} [Fintype ι] [Nonempty ι]
    {P_hat : ι → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat) {B : ℝ} (hB : 0 < B) :
    ∃ P₀ : ι → ℝ, ProbabilityTheory.IsProbDist P₀ ∧ (∀ i, 0 < P₀ i) ∧
      ∑ i : ι, P_hat i ^ 2 / P₀ i < B + 1 := by
  set θ : ℝ := B / (2 * (B + 1))
  have hθ_pos : 0 < θ := div_pos hB (by linarith)
  have hθ_lt : θ < 1 / 2 := by
    dsimp [θ]; rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith
  have h1θ : 0 < 1 - θ := by linarith
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  let unif : ι → ℝ := fun _ ↦ 1 / n
  let P₀ : ι → ℝ := (1 - θ) • P_hat + θ • unif
  have hP₀_pos : ∀ i, 0 < P₀ i := fun i ↦ by
    simp only [P₀, unif, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : 0 ≤ (1 - θ) * P_hat i := mul_nonneg h1θ.le (hP_hat.nonneg i)
    have h2 : 0 < θ * (1 / n) := mul_pos hθ_pos (div_pos zero_lt_one hn)
    linarith
  have hP₀_sum : ∑ i : ι, P₀ i = 1 := by
    simp only [P₀, unif, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP_hat.sum_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (1 - θ) * 1 + θ * (n * (1 / n)) = 1
    rw [mul_one_div_cancel hn.ne']
    ring
  have hterm : ∀ i, P_hat i ^ 2 / P₀ i ≤ P_hat i / (1 - θ) := fun i ↦ by
    rcases (hP_hat.nonneg i).eq_or_lt with hi0 | hipos
    · simp [← hi0]
    · have hge : (1 - θ) * P_hat i ≤ P₀ i := by
        simp only [P₀, unif, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [mul_nonneg hθ_pos.le (div_nonneg zero_le_one hn.le)]
      calc
        P_hat i ^ 2 / P₀ i ≤ P_hat i ^ 2 / ((1 - θ) * P_hat i) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos h1θ hipos) hge
        _ = P_hat i / (1 - θ) := by field_simp [h1θ.ne', hipos.ne']
  have hsum_lt : ∑ i : ι, P_hat i ^ 2 / P₀ i < B + 1 := by
    have hle : ∑ i : ι, P_hat i ^ 2 / P₀ i ≤ 1 / (1 - θ) := by
      calc
        ∑ i : ι, P_hat i ^ 2 / P₀ i ≤ ∑ i : ι, P_hat i / (1 - θ) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : ι, P_hat i) / (1 - θ) := (Finset.sum_div _ _ _).symm
        _ = 1 / (1 - θ) := by rw [hP_hat.sum_eq_one]
    have hstrict : 1 / (1 - θ) < B + 1 := by
      rw [div_lt_iff₀ h1θ]
      dsimp [θ]
      have h1 : (B + 1) * (1 - B / (2 * (B + 1))) = (B + 2) / 2 := by
        field_simp [show B + 1 ≠ 0 by linarith]; ring
      linarith
    exact hle.trans_lt hstrict
  exact ⟨P₀, ProbabilityTheory.isProbDist_iff.2 ⟨fun i ↦ (hP₀_pos i).le, hP₀_sum⟩,
    hP₀_pos, hsum_lt⟩

private lemma convexOn_invSqDiv (κ : ℝ) :
    ConvexOn ℝ {x : ℝ | 0 ≤ x ∧ (x = 0 → κ = 0)} (fun x ↦ κ ^ 2 / x) := by
  refine ⟨fun x hx y hy a b ha hb hab ↦ ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    fun h0 ↦ ?_⟩, ?_⟩
  · simp only [smul_eq_mul] at h0
    have hax : a * x = 0 := by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
    have hby : b * y = 0 := by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
    rcases mul_eq_zero.1 hax with rfl | hx0
    · have hb1 : b = 1 := by linarith
      rw [hb1, one_mul] at hby; exact hy.2 hby
    · exact hx.2 hx0
  · intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    by_cases hκ : κ = 0
    · simp [hκ]
    · have hxpos : 0 < x := hx.1.lt_of_ne' fun h0 ↦ hκ (hx.2 h0)
      have hypos : 0 < y := hy.1.lt_of_ne' fun h0 ↦ hκ (hy.2 h0)
      have hcomb : 0 < a * x + b * y := by
        rcases ha.eq_or_lt with rfl | hapos
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using hypos
        · linarith [mul_pos hapos hxpos, mul_nonneg hb hypos.le]
      have hdiff : a * (κ ^ 2 / x) + b * (κ ^ 2 / y) - κ ^ 2 / (a * x + b * y) =
          a * b * κ ^ 2 * (x - y) ^ 2 / (x * y * (a * x + b * y)) := by
        have h1 : a ^ 2 + 2 * a * b + b ^ 2 = 1 := by
          linear_combination (a + b + 1) * hab
        field_simp [hxpos.ne', hypos.ne', hcomb.ne']
        linear_combination x * y * h1
      rw [← sub_nonneg, hdiff]
      positivity

private lemma invSqDivConj_biSup {κ : ℝ} (hκ : 0 ≤ κ) (z : ℝ) :
    (⨆ x ∈ {x : ℝ | 0 ≤ x ∧ (x = 0 → κ = 0)}, ((x * z - κ ^ 2 / x : ℝ) : EReal)) =
      if z ≤ 0 then ((-2 * κ * √(-z) : ℝ) : EReal) else ⊤ := by
  let Sκ : Set ℝ := {x : ℝ | 0 ≤ x ∧ (x = 0 → κ = 0)}
  change (⨆ x ∈ Sκ, ((x * z - κ ^ 2 / x : ℝ) : EReal)) =
    if z ≤ 0 then ((-2 * κ * √(-z) : ℝ) : EReal) else ⊤
  by_cases hz : z ≤ 0
  · simp only [hz, ↓reduceIte]
    refine le_antisymm (iSup₂_le fun x hx ↦ ?_) ?_
    · rw [EReal.coe_le_coe_iff]
      rcases hx.1.eq_or_lt with rfl | hxpos
      · simp [hx.2 rfl]
      · have hamgm : 2 * (√(-z) * √x) * (κ / √x) ≤
            (√(-z) * √x) ^ 2 + (κ / √x) ^ 2 :=
          two_mul_le_add_sq _ _
        have h1 : √(-z) * √x * (κ / √x) = κ * √(-z) := by
          have hsq : √x ≠ 0 := (Real.sqrt_pos.2 hxpos).ne'
          field_simp [hsq]
        have h2 : (√(-z) * √x) ^ 2 = (-z) * x := by
          rw [mul_pow, Real.sq_sqrt (neg_nonneg.2 hz), Real.sq_sqrt hxpos.le]
        have h3 : (κ / √x) ^ 2 = κ ^ 2 / x := by
          rw [div_pow, Real.sq_sqrt hxpos.le]
        linarith
    · by_cases hκ0 : κ = 0
      · subst hκ0; simp only [mul_zero, zero_mul]
        have hle0 := le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ Sκ) ↦
          ((x * z - (0 : ℝ) ^ 2 / x : ℝ) : EReal)) (0 : ℝ) ⟨le_rfl, fun _ ↦ rfl⟩
        simpa using hle0
      · by_cases hz0 : z = 0
        · subst hz0; simp only [neg_zero, Real.sqrt_zero, mul_zero]
          cases hval : ⨆ x ∈ Sκ, ((0 - κ ^ 2 / x : ℝ) : EReal) with
          | top => exact le_top
          | bot =>
            have hle1 := le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ Sκ) ↦
              ((0 - κ ^ 2 / x : ℝ) : EReal)) (1 : ℝ) ⟨zero_le_one, fun h ↦ absurd h one_ne_zero⟩
            rw [hval] at hle1; cases hle1
          | coe M =>
            rw [EReal.coe_le_coe_iff]; by_contra! hM
            set x₀ : ℝ := 2 * κ ^ 2 / (-M)
            have hx₀ : 0 < x₀ := div_pos (by positivity) (by linarith)
            have hval0 : 0 - κ ^ 2 / x₀ = M / 2 := by
              dsimp [x₀]; field_simp [show -M ≠ 0 by linarith, hκ0]; ring
            have hle := le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ Sκ) ↦
              ((0 - κ ^ 2 / x : ℝ) : EReal)) x₀ ⟨hx₀.le, fun h ↦ absurd h hx₀.ne'⟩
            rw [hval0, hval, EReal.coe_le_coe_iff] at hle; linarith
        · have hκpos : 0 < κ := hκ.lt_of_ne' hκ0
          have hzneg : 0 < -z := neg_pos.2 (hz.lt_of_ne hz0)
          set x₀ : ℝ := κ / √(-z)
          have hx₀ : 0 < x₀ := div_pos hκpos (Real.sqrt_pos.2 hzneg)
          have hval : x₀ * z - κ ^ 2 / x₀ = -2 * κ * √(-z) := by
            dsimp [x₀]
            have hsq : √(-z) * √(-z) = -z := Real.mul_self_sqrt hzneg.le
            field_simp [(Real.sqrt_pos.2 hzneg).ne']
            nlinarith
          have hle := le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ Sκ) ↦
            ((x * z - κ ^ 2 / x : ℝ) : EReal)) x₀ ⟨hx₀.le, fun h ↦ absurd h hx₀.ne'⟩
          rwa [hval] at hle
  · simp only [hz, ↓reduceIte]
    have hzpos : 0 < z := lt_of_not_ge hz
    cases hval : ⨆ x ∈ Sκ, ((x * z - κ ^ 2 / x : ℝ) : EReal) with
    | top => rfl
    | bot =>
      have hle1 := le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ Sκ) ↦
        ((x * z - κ ^ 2 / x : ℝ) : EReal)) (1 : ℝ) ⟨zero_le_one, fun h ↦ absurd h one_ne_zero⟩
      rw [hval] at hle1; cases hle1
    | coe M =>
      exfalso
      set x₀ : ℝ := max 1 ((M + κ ^ 2 + 1) / z)
      have hx₀ : 0 < x₀ := zero_lt_one.trans_le (le_max_left _ _)
      have hdiv_le : κ ^ 2 / x₀ ≤ κ ^ 2 := div_le_self (sq_nonneg _) (le_max_left _ _)
      have hmul_ge : M + κ ^ 2 + 1 ≤ x₀ * z := by
        have h1 := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((M + κ ^ 2 + 1) / z)) hzpos.le
        rwa [div_mul_cancel₀ _ hzpos.ne'] at h1
      have hle := le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ Sκ) ↦
        ((x * z - κ ^ 2 / x : ℝ) : EReal)) x₀ ⟨hx₀.le, fun h ↦ absurd h hx₀.ne'⟩
      rw [hval, EReal.coe_le_coe_iff] at hle; linarith

private lemma unitSublevelConj_eq_invSqDivConj_add (κ c t C : ℝ) :
    (⨆ y ∈ {y : Unit → ℝ | 0 ≤ y () ∧ (y () = 0 → κ = 0)},
        ((TauCeti.piDotPairing Unit y (c⁻¹ • fun _ ↦ t) - (κ ^ 2 / y () - C) : ℝ) : EReal)) =
      (⨆ x ∈ {x : ℝ | 0 ≤ x ∧ (x = 0 → κ = 0)},
        ((x * (c⁻¹ * t) - κ ^ 2 / x : ℝ) : EReal)) + (C : EReal) := by
  let Dκ : Set (Unit → ℝ) := {y : Unit → ℝ | 0 ≤ y () ∧ (y () = 0 → κ = 0)}
  let Sκ : Set ℝ := {x : ℝ | 0 ≤ x ∧ (x = 0 → κ = 0)}
  refine le_antisymm (iSup₂_le fun y hy ↦ ?_) ?_
  · have hval : ((TauCeti.piDotPairing Unit y (c⁻¹ • fun _ ↦ t) - (κ ^ 2 / y () - C) : ℝ) : EReal) =
        ((y () * (c⁻¹ * t) - κ ^ 2 / y () : ℝ) : EReal) + (C : EReal) := by
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff]; simp [TauCeti.piDotPairing_apply,
        smul_eq_mul]; ring
    exact hval ▸ add_le_add_left (le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ Sκ) ↦
      ((x * (c⁻¹ * t) - κ ^ 2 / x : ℝ) : EReal)) (y ()) hy) _
  · have hsub_le : (⨆ x ∈ Sκ, ((x * (c⁻¹ * t) - κ ^ 2 / x : ℝ) : EReal)) ≤
        (⨆ y ∈ Dκ, ((TauCeti.piDotPairing Unit y (c⁻¹ • fun _ ↦ t) -
          (κ ^ 2 / y () - C) : ℝ) : EReal)) - (C : EReal) := iSup₂_le fun x hx ↦ by
      have hval : ((x * (c⁻¹ * t) - κ ^ 2 / x : ℝ) : EReal) =
          ((TauCeti.piDotPairing Unit (fun _ ↦ x) (c⁻¹ • fun _ ↦ t) -
            (κ ^ 2 / x - C) : ℝ) : EReal) - (C : EReal) := by
        rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]; simp [TauCeti.piDotPairing_apply,
          smul_eq_mul]; ring
      exact hval ▸ ereal_sub_coe_le_sub_coe (le_iSup₂ (f := fun (y : Unit → ℝ) (_ : y ∈ Dκ) ↦
        ((TauCeti.piDotPairing Unit y (c⁻¹ • fun _ ↦ t) - (κ ^ 2 / y () - C) : ℝ) : EReal))
        (fun _ ↦ x) hx)
    exact (add_le_add_left hsub_le _).trans_eq EReal.sub_add_cancel

/-- Weak duality for the support function of `chiSqUncertaintySet P_hat B`
(Theorem `\ref{th:F_support}`). -/
theorem supportFun_chiSqUncertaintySet_le_chiSqSupportDualObj
    {S U : Type*} [Fintype S] [Fintype U] [Nonempty S] [Nonempty U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    (B : ℝ) (v w : S × U → ℝ) (hw : ∀ p, v p ≤ w p)
    {c : ℝ} (hc : 0 ≤ c) :
    VariationalAnalysis.supportFun (TauCeti.piDotPairing (S × U))
        (chiSqUncertaintySet P_hat B) v ≤
      (chiSqSupportDualObj P_hat B v w c : EReal) := by
  refine (VariationalAnalysis.supportFun_le_iff _).2 fun P hP ↦ ?_
  rw [EReal.coe_le_coe_iff, TauCeti.piDotPairing_apply, chiSqSupportDualObj_apply]
  have hP_sum := (mem_chiSqUncertaintySet_iff_sum_sq_div hP_hat).1 hP
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  have hPv_le : ∑ p : S × U, P p * v p ≤ M - ∑ p : S × U, P p * (w p - v p) := by
    have h1 : ∑ p : S × U, P p * w p ≤ M := by
      calc
        ∑ p : S × U, P p * w p ≤ ∑ p : S × U, P p * M :=
          Finset.sum_le_sum fun p _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' w (Finset.mem_univ p)) (hP_sum.1.nonneg p)
        _ = (∑ p : S × U, P p) * M := (Finset.sum_mul _ _ _).symm
        _ = M := by rw [hP_sum.1.sum_eq_one, one_mul]
    have h2 : ∑ p : S × U, P p * v p =
        ∑ p : S × U, P p * w p - ∑ p : S × U, P p * (w p - v p) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    linarith
  have hcs_term : ∀ p : S × U,
      2 * √c * (P_hat p * √(w p - v p)) ≤
        P p * (w p - v p) + c * (P_hat p ^ 2 / P p) := fun p ↦ by
    rcases (hP_sum.1.nonneg p).eq_or_lt with hp0 | hppos
    · simp [← hp0, hP_sum.2.1 p hp0.symm]
    · have hamgm : 2 * (√(P p) * √(w p - v p)) * (√c * P_hat p / √(P p)) ≤
          (√(P p) * √(w p - v p)) ^ 2 + (√c * P_hat p / √(P p)) ^ 2 :=
        two_mul_le_add_sq _ _
      have h1 : √(P p) * √(w p - v p) * (√c * P_hat p / √(P p)) =
          √c * (P_hat p * √(w p - v p)) := by
        have hsqrt_ne : √(P p) ≠ 0 := (Real.sqrt_pos.2 hppos).ne'
        field_simp [hsqrt_ne]
      have h2 : (√(P p) * √(w p - v p)) ^ 2 = P p * (w p - v p) := by
        rw [mul_pow, Real.sq_sqrt hppos.le, Real.sq_sqrt (sub_nonneg.2 (hw p))]
      have h3 : (√c * P_hat p / √(P p)) ^ 2 = c * (P_hat p ^ 2 / P p) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hc, Real.sq_sqrt hppos.le]; ring
      linarith
  have hsum_cs := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hcs_term p
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_cs
  have hc_bound : c * ∑ p : S × U, P_hat p ^ 2 / P p ≤ c * (B + 1) :=
    mul_le_mul_of_nonneg_left hP_sum.2.2 hc
  linarith

/-- Strong duality attainment for the support function of `chiSqUncertaintySet P_hat B` when
`0 < B` (Theorem `\ref{th:F_support}`). -/
theorem exists_supportFun_chiSqUncertaintySet_eq
    {S U : Type*} [Fintype S] [Fintype U] [Nonempty S] [Nonempty U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {B : ℝ} (hB : 0 < B) (v : S × U → ℝ) :
    ∃ (w : S × U → ℝ) (c : ℝ), (∀ p, v p ≤ w p) ∧ 0 ≤ c ∧
      VariationalAnalysis.supportFun (TauCeti.piDotPairing (S × U))
          (chiSqUncertaintySet P_hat B) v =
        (chiSqSupportDualObj P_hat B v w c : EReal) := by
  classical
  let A : Set (S × U → ℝ) := {P : S × U → ℝ | ProbabilityTheory.IsProbDist P}
  let Bset : Set (S × U → ℝ) :=
    {P : S × U → ℝ | (∀ p, 0 ≤ P p) ∧ (∀ p, P p = 0 → P_hat p = 0) ∧
      ∑ p : S × U, P_hat p ^ 2 / P p ≤ B + 1}
  have hF_eq : chiSqUncertaintySet P_hat B = A ∩ Bset := by
    ext P
    rw [mem_chiSqUncertaintySet_iff_sum_sq_div hP_hat]
    simp only [A, Bset, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h1.nonneg, h2, h3⟩,
      fun ⟨h1, _, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hA_conv : Convex ℝ A := by
    intro P₁ hP₁ P₂ hP₂ a b ha hb hab
    exact ProbabilityTheory.isProbDist_iff.2
      ⟨fun p ↦ add_nonneg (mul_nonneg ha (hP₁.nonneg p)) (mul_nonneg hb (hP₂.nonneg p)), by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hP₁.sum_eq_one, hP₂.sum_eq_one, mul_one]; exact hab⟩
  obtain ⟨P₀, hP₀_prob, hP₀_pos, hP₀_sum⟩ := slaterPointChiSq hP_hat hB
  set N : ℝ := (Fintype.card (S × U) : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  let D : (S × U) → Set (Unit → ℝ) :=
    fun p ↦ {y : Unit → ℝ | 0 ≤ y () ∧ (y () = 0 → P_hat p = 0)}
  let h : (S × U) → (Unit → ℝ) → ℝ :=
    fun p y ↦ P_hat p ^ 2 / y () - (B + 1) / N
  have hD_conv : ∀ p, Convex ℝ (D p) := fun p y₁ hy₁ y₂ hy₂ a b ha hb hab ↦
    (convexOn_invSqDiv (P_hat p)).1 hy₁ hy₂ ha hb hab
  have hh_conv : ∀ p, ConvexOn ℝ (D p) (h p) := fun p ↦ by
    refine ⟨hD_conv p, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
    have h1 := (convexOn_invSqDiv (P_hat p)).2 hy₁ hy₂ ha hb hab
    simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    have hconst : (a + b) * ((B + 1) / N) = (B + 1) / N := by rw [hab, one_mul]
    linarith
  have hBset_conv : Convex ℝ Bset := by
    intro P₁ hP₁ P₂ hP₂ a b ha hb hab
    refine ⟨fun p ↦ add_nonneg (mul_nonneg ha (hP₁.1 p)) (mul_nonneg hb (hP₂.1 p)),
      fun p hp0 ↦ ?_, ?_⟩
    · have hy : a • (fun _ : Unit ↦ P₁ p) + b • (fun _ : Unit ↦ P₂ p) ∈ D p :=
        hD_conv p ⟨hP₁.1 p, hP₁.2.1 p⟩ ⟨hP₂.1 p, hP₂.2.1 p⟩ ha hb hab
      exact hy.2 hp0
    · have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦
        (convexOn_invSqDiv (P_hat p)).2 ⟨hP₁.1 p, hP₁.2.1 p⟩ ⟨hP₂.1 p, hP₂.2.1 p⟩ ha hb hab
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum] at hsum ⊢
      nlinarith [hP₁.2.2, hP₂.2.2]
  have hP₀_int_Bset : P₀ ∈ intrinsicInterior ℝ Bset := by
    let Uopen : Set (S × U → ℝ) :=
      {Q : S × U → ℝ | (∀ p, 0 < Q p) ∧ ∑ p : S × U, P_hat p ^ 2 / Q p < B + 1}
    have hU_open : IsOpen Uopen := by
      have h1 : IsOpen {Q : S × U → ℝ | ∀ p, 0 < Q p} := isOpen_setOf_forall_lt 0
      have hcont : ContinuousOn (fun Q : S × U → ℝ ↦ ∑ p : S × U, P_hat p ^ 2 / Q p)
          {Q : S × U → ℝ | ∀ p, 0 < Q p} := by
        induction (Finset.univ : Finset (S × U)) using Finset.induction_on with
        | empty => exact continuousOn_const
        | insert p s hp ih =>
          simp only [Finset.sum_insert hp]
          exact (continuousOn_const.div (continuous_apply p).continuousOn
            fun Q hQ ↦ (hQ p).ne').add ih
      have h2 := hcont.isOpen_inter_preimage h1 (isOpen_Iio (a := B + 1))
      convert h2 using 1
      ext Q; simp [Uopen]
    have hU_sub : Uopen ⊆ Bset := fun Q ⟨hQpos, hQsum⟩ ↦
      ⟨fun p ↦ (hQpos p).le, fun p hp0 ↦ absurd hp0 (hQpos p).ne', hQsum.le⟩
    exact interior_subset_intrinsicInterior
      (interior_maximal hU_sub hU_open ⟨hP₀_pos, hP₀_sum⟩)
  have hri : (intrinsicInterior ℝ A ∩ intrinsicInterior ℝ Bset).Nonempty :=
    ⟨P₀, mem_intrinsicInterior_stdSimplex hP₀_prob hP₀_pos, hP₀_int_Bset⟩
  obtain ⟨w, t, hwt, hsplit⟩ := exists_supportFun_inter_eq_add hA_conv hBset_conv hri v
  have hslater : ∃ x₀ : (S × U) → Unit → ℝ,
      (∀ p, x₀ p ∈ D p) ∧ ∑ p : S × U, h p (x₀ p) < 0 := by
    refine ⟨fun p _ ↦ P₀ p, fun p ↦ ⟨(hP₀_pos p).le, fun hp0 ↦ absurd hp0 (hP₀_pos p).ne'⟩, ?_⟩
    simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hN_cancel : N * ((B + 1) / N) = B + 1 := mul_div_cancel₀ _ hN.ne'
    change (∑ p : S × U, P_hat p ^ 2 / P₀ p) - N * ((B + 1) / N) < 0
    rw [hN_cancel]; linarith
  have hB_rw : VariationalAnalysis.supportFun (TauCeti.piDotPairing (S × U)) Bset t =
      VariationalAnalysis.supportFun (TauCeti.piDotPairing ((S × U) × Unit))
        (sublevelSet D h) (Function.uncurry fun p _ ↦ t p) := by
    rw [VariationalAnalysis.supportFun_apply, VariationalAnalysis.supportFun_apply]
    refine le_antisymm (iSup₂_le fun P hP ↦ ?_) (iSup₂_le fun Q hQ ↦ ?_)
    · have hQ : (fun p : (S × U) × Unit ↦ P p.1) ∈ sublevelSet D h := by
        rw [mem_sublevelSet_iff]
        simp only [D, h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hN_cancel : N * ((B + 1) / N) = B + 1 := mul_div_cancel₀ _ hN.ne'
        refine ⟨fun p ↦ ⟨hP.1 p, hP.2.1 p⟩, ?_⟩
        change (∑ p : S × U, P_hat p ^ 2 / P p) - N * ((B + 1) / N) ≤ 0
        rw [hN_cancel]; linarith [hP.2.2]
      have hpair : TauCeti.piDotPairing (S × U) P t =
          TauCeti.piDotPairing ((S × U) × Unit) (fun p ↦ P p.1)
            (Function.uncurry fun p _ ↦ t p) := by
        simp [TauCeti.piDotPairing_apply, Fintype.sum_prod_type]
      rw [hpair]
      exact le_iSup₂ (f := fun (R : (S × U) × Unit → ℝ) (_ : R ∈ sublevelSet D h) ↦
        (TauCeti.piDotPairing ((S × U) × Unit) R
          (Function.uncurry fun p _ ↦ t p) : EReal)) (fun p ↦ P p.1) hQ
    · rw [mem_sublevelSet_iff] at hQ
      have hP : (fun p : S × U ↦ Q (p, ())) ∈ Bset := by
        simp only [D, h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul] at hQ
        have hN_cancel : N * ((B + 1) / N) = B + 1 := mul_div_cancel₀ _ hN.ne'
        refine ⟨fun p ↦ (hQ.1 p).1, fun p ↦ (hQ.1 p).2, ?_⟩
        have h2 := hQ.2
        change (∑ p : S × U, P_hat p ^ 2 / Q (p, ())) - N * ((B + 1) / N) ≤ 0 at h2
        rw [hN_cancel] at h2; linarith
      have hpair : TauCeti.piDotPairing ((S × U) × Unit) Q (Function.uncurry fun p _ ↦ t p) =
          TauCeti.piDotPairing (S × U) (fun p ↦ Q (p, ())) t := by
        simp [TauCeti.piDotPairing_apply, Fintype.sum_prod_type]
      rw [hpair]
      exact le_iSup₂ (f := fun (R : S × U → ℝ) (_ : R ∈ Bset) ↦
        (TauCeti.piDotPairing (S × U) R t : EReal)) (fun p ↦ Q (p, ())) hP
  obtain ⟨c, hc, hc_eq⟩ := exists_supportFun_sublevelSet_eq hD_conv hh_conv hslater
    (fun p _ ↦ t p)
  have hF_ne_top : VariationalAnalysis.supportFun (TauCeti.piDotPairing (S × U))
      (chiSqUncertaintySet P_hat B) v ≠ ⊤ := by
    have hle := supportFun_chiSqUncertaintySet_le_chiSqSupportDualObj hP_hat B v
      (fun p ↦ Finset.univ.sup' Finset.univ_nonempty v)
      (fun p ↦ Finset.le_sup' v (Finset.mem_univ p)) le_rfl
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  rw [hF_eq, hsplit, hB_rw, hc_eq, supportFun_stdSimplex_eq_sup' w] at hF_ne_top ⊢
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  have ht_nonpos : ∀ p, t p ≤ 0 := by
    intro p
    by_contra! htp
    have hP₀_D : ∀ q : S × U, (fun _ : Unit ↦ P₀ q) ∈ D q :=
      fun q ↦ ⟨(hP₀_pos q).le, fun h0 ↦ absurd h0 (hP₀_pos q).ne'⟩
    rcases hc.eq_or_lt with rfl | hcpos
    · rw [sumSublevelDualTerm_zero] at hF_ne_top
      have htop_p : VariationalAnalysis.supportFun (TauCeti.piDotPairing Unit) (D p)
          (fun _ ↦ t p) = ⊤ := by
        cases hval : VariationalAnalysis.supportFun (TauCeti.piDotPairing Unit) (D p)
            (fun _ ↦ t p) with
        | top => rfl
        | bot =>
          have hle1 := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing Unit)
            (hP₀_D p) (fun _ ↦ t p)
          rw [hval] at hle1; cases hle1
        | coe R =>
          exfalso
          set x₀ : ℝ := max 1 ((R + 1) / t p)
          have hx₀ : 0 < x₀ := zero_lt_one.trans_le (le_max_left _ _)
          have hy : (fun _ : Unit ↦ x₀) ∈ D p := ⟨hx₀.le, fun h ↦ absurd h hx₀.ne'⟩
          have hmul : R + 1 ≤ x₀ * t p := by
            have h1 := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((R + 1) / t p)) htp.le
            rwa [div_mul_cancel₀ _ htp.ne'] at h1
          have hle := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing Unit) hy
            (fun _ ↦ t p)
          simp only [TauCeti.piDotPairing_apply, Finset.univ_unique, PUnit.default_eq_unit,
            Finset.sum_singleton, hval, EReal.coe_le_coe_iff] at hle
          linarith
      have hsum_top : (∑ q : S × U, VariationalAnalysis.supportFun (TauCeti.piDotPairing Unit)
          (D q) (fun _ ↦ t q)) = ⊤ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), htop_p]
        refine EReal.top_add_of_ne_bot ?_
        have hne_bot : ∀ q : S × U,
            VariationalAnalysis.supportFun (TauCeti.piDotPairing Unit) (D q) (fun _ ↦ t q) ≠ ⊥ :=
          fun q ↦ ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
            (VariationalAnalysis.le_supportFun (TauCeti.piDotPairing Unit)
              (hP₀_D q) (fun _ ↦ t q))
        clear hF_ne_top htop_p
        induction (Finset.univ.erase p) using Finset.induction_on with
        | empty => simp
        | insert q s hq ih =>
          rw [Finset.sum_insert hq]
          exact EReal.add_ne_bot_iff.2 ⟨hne_bot q, ih⟩
      rw [hsum_top, EReal.coe_add_top] at hF_ne_top
      exact hF_ne_top rfl
    · rw [sumSublevelDualTerm_of_pos _ _ _ hcpos] at hF_ne_top
      have hnot_le : ¬(c⁻¹ * t p ≤ 0) := not_le.2 (mul_pos (inv_pos.2 hcpos) htp)
      have htop_p : (⨆ y ∈ D p, ((TauCeti.piDotPairing Unit y
          (c⁻¹ • fun _ ↦ t p) - h p y : ℝ) : EReal)) = ⊤ := by
        rw [unitSublevelConj_eq_invSqDivConj_add (P_hat p) c (t p) ((B + 1) / N),
          invSqDivConj_biSup (hP_hat.nonneg p) (c⁻¹ * t p)]
        simp only [hnot_le, ↓reduceIte, EReal.top_add_coe]
      have hsum_top : (∑ q : S × U, ⨆ y ∈ D q, ((TauCeti.piDotPairing Unit y
          (c⁻¹ • fun _ ↦ t q) - h q y : ℝ) : EReal)) = ⊤ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), htop_p]
        refine EReal.top_add_of_ne_bot ?_
        have hne_bot : ∀ q : S × U,
            (⨆ y ∈ D q, ((TauCeti.piDotPairing Unit y
              (c⁻¹ • fun _ ↦ t q) - h q y : ℝ) : EReal)) ≠ ⊥ := fun q ↦
          ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
            (le_iSup₂ (f := fun (y : Unit → ℝ) (_ : y ∈ D q) ↦
              ((TauCeti.piDotPairing Unit y (c⁻¹ • fun _ ↦ t q) - h q y : ℝ) : EReal))
              (fun _ ↦ P₀ q) (hP₀_D q))
        clear hF_ne_top htop_p
        induction (Finset.univ.erase p) using Finset.induction_on with
        | empty => simp
        | insert q s hq ih =>
          rw [Finset.sum_insert hq]
          exact EReal.add_ne_bot_iff.2 ⟨hne_bot q, ih⟩
      rw [hsum_top, EReal.coe_mul_top_of_pos hcpos, EReal.coe_add_top] at hF_ne_top
      exact hF_ne_top rfl
  have hw_ge : ∀ p, v p ≤ w p := fun p ↦ by
    have hp := congr_fun hwt p
    simp only [Pi.add_apply] at hp
    linarith [ht_nonpos p]
  refine ⟨w, c, hw_ge, hc, ?_⟩
  rcases hc.eq_or_lt with rfl | hcpos
  · rw [sumSublevelDualTerm_zero, chiSqSupportDualObj_apply]
    have hzero_sum : (∑ q : S × U, VariationalAnalysis.supportFun (TauCeti.piDotPairing Unit)
        (D q) (fun _ ↦ t q)) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      refine le_antisymm ((VariationalAnalysis.supportFun_le_iff _).2 fun y hy ↦ ?_) ?_
      · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
        simp only [TauCeti.piDotPairing_apply, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.sum_singleton]
        exact mul_nonpos_of_nonneg_of_nonpos hy.1 (ht_nonpos q)
      · have hP₀_mem : (fun _ : Unit ↦ P₀ q) ∈ D q :=
          ⟨(hP₀_pos q).le, fun h0 ↦ absurd h0 (hP₀_pos q).ne'⟩
        have hle := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing Unit) hP₀_mem
          (fun _ ↦ t q)
        by_cases hq0 : P_hat q = 0
        · have hy0 : (fun _ : Unit ↦ (0 : ℝ)) ∈ D q := ⟨le_rfl, fun _ ↦ hq0⟩
          have hle0 := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing Unit) hy0
            (fun _ ↦ t q)
          simpa [TauCeti.piDotPairing_apply] using hle0
        · by_cases htq0 : t q = 0
          · simpa [TauCeti.piDotPairing_apply, htq0] using hle
          · have htq_neg : 0 < -t q := neg_pos.2 ((ht_nonpos q).lt_of_ne htq0)
            cases hval : VariationalAnalysis.supportFun (TauCeti.piDotPairing Unit)
                (D q) (fun _ ↦ t q) with
            | top => exact le_top
            | bot => rw [hval] at hle; cases hle
            | coe R =>
              rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
              by_contra! hR
              set x₀ : ℝ := (-R) / (2 * (-t q))
              have hx₀ : 0 < x₀ := div_pos (by linarith) (by positivity)
              have hx₀_mem : (fun _ : Unit ↦ x₀) ∈ D q :=
                ⟨hx₀.le, fun h ↦ absurd h hx₀.ne'⟩
              have hle_x := VariationalAnalysis.le_supportFun (TauCeti.piDotPairing Unit) hx₀_mem
                (fun _ ↦ t q)
              simp only [TauCeti.piDotPairing_apply, Finset.univ_unique, PUnit.default_eq_unit,
                Finset.sum_singleton, hval] at hle_x
              have hval' : x₀ * t q = R / 2 := by
                dsimp [x₀]; field_simp [htq_neg.ne']
              rw [hval', EReal.coe_le_coe_iff] at hle_x
              linarith
    rw [hzero_sum]
    simp [M]
  · rw [sumSublevelDualTerm_of_pos _ _ _ hcpos, chiSqSupportDualObj_apply]
    have hterm_eq : ∀ q : S × U,
        (⨆ y ∈ D q, ((TauCeti.piDotPairing Unit y (c⁻¹ • fun _ ↦ t q) - h q y : ℝ) : EReal)) =
          ((-2 * P_hat q * √(c⁻¹ * (w q - v q)) + (B + 1) / N : ℝ) : EReal) := fun q ↦ by
      have htq : t q = -(w q - v q) := by
        have hq := congr_fun hwt q
        simp only [Pi.add_apply] at hq
        linarith
      have hnonpos_q : c⁻¹ * t q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hcpos.le) (ht_nonpos q)
      rw [unitSublevelConj_eq_invSqDivConj_add (P_hat q) c (t q) ((B + 1) / N),
        invSqDivConj_biSup (hP_hat.nonneg q) (c⁻¹ * t q)]
      simp only [hnonpos_q, ↓reduceIte, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      have hneg : -(c⁻¹ * t q) = c⁻¹ * (w q - v q) := by rw [htq]; ring
      rw [hneg]
    simp_rw [hterm_eq]
    have hsum_coe :
        (∑ q : S × U, ((-2 * P_hat q * √(c⁻¹ * (w q - v q)) + (B + 1) / N : ℝ) : EReal)) =
          ((∑ q : S × U, (-2 * P_hat q * √(c⁻¹ * (w q - v q)) + (B + 1) / N) : ℝ) : EReal) := by
      induction (Finset.univ : Finset (S × U)) using Finset.induction_on with
      | empty => simp
      | insert q s hq ih =>
        rw [Finset.sum_insert hq, Finset.sum_insert hq, ih, ← EReal.coe_add]
    rw [hsum_coe, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    have hcalc : c * ∑ q : S × U, (-2 * P_hat q * √(c⁻¹ * (w q - v q)) + (B + 1) / N) =
        -2 * √c * ∑ q : S × U, P_hat q * √(w q - v q) + c * (B + 1) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hN_cancel : c * (N * ((B + 1) / N)) = c * (B + 1) := by
        rw [mul_div_cancel₀ _ hN.ne']
      have h1 : c * ∑ q : S × U, (-2 * P_hat q * √(c⁻¹ * (w q - v q))) =
          -2 * √c * ∑ q : S × U, P_hat q * √(w q - v q) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Real.sqrt_mul (inv_nonneg.2 hcpos.le), Real.sqrt_inv]
        have hsqrt_c : √c * (√c)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.2 hcpos).ne'
        calc
          c * (-2 * P_hat q * ((√c)⁻¹ * √(w q - v q)))
              = -2 * (√c * √c) * P_hat q * ((√c)⁻¹ * √(w q - v q)) := by
            rw [Real.mul_self_sqrt hcpos.le]; ring
          _ = -2 * √c * (√c * (√c)⁻¹) * (P_hat q * √(w q - v q)) := by ring
          _ = -2 * √c * (P_hat q * √(w q - v q)) := by rw [hsqrt_c, mul_one]
      change c * ((∑ q : S × U, -2 * P_hat q * √(c⁻¹ * (w q - v q))) + N * ((B + 1) / N)) =
        -2 * √c * ∑ q : S × U, P_hat q * √(w q - v q) + c * (B + 1)
      rw [mul_add, h1, hN_cancel]
    rw [hcalc]
    dsimp [M]
    ring

private lemma exists_chiSqSupportDualObj_zero_le_add
    {S U : Type*} [Fintype S] [Fintype U] [Nonempty S] [Nonempty U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    (v : S × U → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : S × U → ℝ) (c : ℝ), (∀ p, v p ≤ w p) ∧ 0 ≤ c ∧
      chiSqSupportDualObj P_hat 0 v w c ≤ (∑ p : S × U, P_hat p * v p) + ε := by
  set V : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |v p|) + 1
  have habs_le : ∀ p, |v p| ≤ V := fun p ↦
    (Finset.le_sup' (fun q : S × U ↦ |v q|) (Finset.mem_univ p)).trans (by linarith)
  have hV_pos : 0 < V := by
    obtain ⟨p₀⟩ := (inferInstance : Nonempty (S × U))
    linarith [abs_nonneg (v p₀), Finset.le_sup' (fun q : S × U ↦ |v q|) (Finset.mem_univ p₀)]
  set M : ℝ := max (2 * V) (2 * V ^ 2 / ε + 1)
  have hM_pos : 0 < M := by linarith [le_max_left (2 * V) (2 * V ^ 2 / ε + 1)]
  have hsqrtM_pos : 0 < √M := Real.sqrt_pos.2 hM_pos
  have hv_le_M : ∀ p, v p ≤ M := fun p ↦ by
    linarith [le_abs_self (v p), habs_le p, le_max_left (2 * V) (2 * V ^ 2 / ε + 1)]
  let a : S × U → ℝ := fun p ↦ √(M - v p)
  set t : ℝ := ∑ p : S × U, P_hat p * a p
  have ht_nonneg : 0 ≤ t :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (hP_hat.nonneg p) (Real.sqrt_nonneg _)
  refine ⟨fun _ ↦ M, t ^ 2, hv_le_M, sq_nonneg t, ?_⟩
  have hobj : chiSqSupportDualObj P_hat 0 v (fun _ ↦ M) (t ^ 2) = M - t ^ 2 := by
    rw [chiSqSupportDualObj_apply, Real.sqrt_sq ht_nonneg, Finset.sup'_const]
    change -2 * t * t + M + t ^ 2 * (0 + 1) = M - t ^ 2; ring
  rw [hobj]
  have hden_pos : ∀ p, 0 < √M + a p := fun p ↦
    add_pos_of_pos_of_nonneg hsqrtM_pos (Real.sqrt_nonneg _)
  have hdiff_a : ∀ p, √M - a p = v p / (√M + a p) := fun p ↦ by
    rw [eq_div_iff (hden_pos p).ne']
    nlinarith [Real.sq_sqrt hM_pos.le, Real.sq_sqrt (sub_nonneg.2 (hv_le_M p))]
  have hsqrtM_sub_t : √M - t = ∑ p, P_hat p * (√M - a p) := by
    simp only [t, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP_hat.sum_eq_one, one_mul]
  have hdiff_eq : (M - t ^ 2) - ∑ p, P_hat p * v p =
      ∑ p, P_hat p * (v p * ((t - a p) / (√M + a p))) := by
    have h1 : M - t ^ 2 = (√M - t) * (√M + t) := by nlinarith [Real.sq_sqrt hM_pos.le]
    rw [h1, hsqrtM_sub_t, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hdiff_a p]; have hne := (hden_pos p).ne'; field_simp [hne]; ring
  have habs_a : ∀ q, |√M - a q| ≤ V / √M := fun q ↦ by
    rw [hdiff_a q, abs_div, abs_of_pos (hden_pos q)]
    exact (div_le_div_of_nonneg_right (habs_le q) (hden_pos q).le).trans
      (div_le_div_of_nonneg_left hV_pos.le hsqrtM_pos (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  have habs_t : |√M - t| ≤ V / √M := by
    rw [hsqrtM_sub_t]
    calc |∑ q, P_hat q * (√M - a q)| ≤ ∑ q, |P_hat q * (√M - a q)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ q, P_hat q * |√M - a q| :=
        Finset.sum_congr rfl fun q _ ↦ by rw [abs_mul, abs_of_nonneg (hP_hat.nonneg q)]
      _ ≤ ∑ q, P_hat q * (V / √M) :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (habs_a q) (hP_hat.nonneg q)
      _ = V / √M := by rw [← Finset.sum_mul, hP_hat.sum_eq_one, one_mul]
  have hterm_le : ∀ p, v p * ((t - a p) / (√M + a p)) ≤ 2 * V ^ 2 / M := fun p ↦ by
    have hta : |t - a p| ≤ 2 * V / √M := by
      have hsub : |(√M - a p) - (√M - t)| ≤ |√M - a p| + |√M - t| := abs_sub _ _
      rw [show (√M - a p) - (√M - t) = t - a p by ring] at hsub
      have h2 : V / √M + V / √M = 2 * V / √M := by ring
      linarith [habs_a p, habs_t]
    have hfrac : |(t - a p) / (√M + a p)| ≤ 2 * V / M := by
      rw [abs_div, abs_of_pos (hden_pos p)]
      calc |t - a p| / (√M + a p) ≤ (2 * V / √M) / (√M + a p) :=
            div_le_div_of_nonneg_right hta (hden_pos p).le
        _ ≤ (2 * V / √M) / √M := div_le_div_of_nonneg_left (by positivity) hsqrtM_pos
            (le_add_of_nonneg_right (Real.sqrt_nonneg _))
        _ = 2 * V / M := by rw [div_div, Real.mul_self_sqrt hM_pos.le]
    calc v p * ((t - a p) / (√M + a p)) ≤ |v p| * |(t - a p) / (√M + a p)| :=
          (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ V * (2 * V / M) := mul_le_mul (habs_le p) hfrac (abs_nonneg _) hV_pos.le
      _ = 2 * V ^ 2 / M := by ring
  have hsum_le : (M - t ^ 2) - ∑ p, P_hat p * v p ≤ 2 * V ^ 2 / M := by
    rw [hdiff_eq]
    calc ∑ p, P_hat p * (v p * ((t - a p) / (√M + a p)))
        ≤ ∑ p, P_hat p * (2 * V ^ 2 / M) :=
          Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hterm_le p) (hP_hat.nonneg p)
      _ = 2 * V ^ 2 / M := by rw [← Finset.sum_mul, hP_hat.sum_eq_one, one_mul]
  have hdiv_le : 2 * V ^ 2 / M ≤ ε := by
    rw [div_le_iff₀ hM_pos]
    have hM_ge : 2 * V ^ 2 / ε ≤ M := by linarith [le_max_right (2 * V) (2 * V ^ 2 / ε + 1)]
    linarith [(div_le_iff₀ hε).1 hM_ge]
  linarith

/-- Closed-form infimum formula for the support function of `chiSqUncertaintySet P_hat B`
for all `0 ≤ B` (Theorem `\ref{th:F_support}`). -/
theorem supportFun_chiSqUncertaintySet_eq_sInf
    {S U : Type*} [Fintype S] [Fintype U] [Nonempty S] [Nonempty U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {B : ℝ} (hB : 0 ≤ B) (v : S × U → ℝ) :
    VariationalAnalysis.supportFun (TauCeti.piDotPairing (S × U))
        (chiSqUncertaintySet P_hat B) v =
      ((sInf {val : ℝ | ∃ (w : S × U → ℝ) (c : ℝ),
        (∀ p, v p ≤ w p) ∧ 0 ≤ c ∧ val = chiSqSupportDualObj P_hat B v w c} : ℝ) : EReal) := by
  rcases hB.eq_or_lt with rfl | hBpos
  · have hsupp_zero : VariationalAnalysis.supportFun (TauCeti.piDotPairing (S × U))
        (chiSqUncertaintySet P_hat 0) v = ((∑ p : S × U, P_hat p * v p : ℝ) : EReal) := by
      rw [chiSqUncertaintySet_zero_eq_singleton hP_hat]
      refine le_antisymm ?_ ?_
      · exact (VariationalAnalysis.supportFun_le_iff _).2 fun P hP ↦ by
          rw [Set.mem_singleton_iff.1 hP, TauCeti.piDotPairing_apply]
      · simpa only [TauCeti.piDotPairing_apply] using
          VariationalAnalysis.le_supportFun (TauCeti.piDotPairing (S × U))
            (Set.mem_singleton P_hat) v
    rw [hsupp_zero, EReal.coe_eq_coe_iff]
    let Sdual : Set ℝ := {val : ℝ | ∃ (w : S × U → ℝ) (c : ℝ),
      (∀ p, v p ≤ w p) ∧ 0 ≤ c ∧ val = chiSqSupportDualObj P_hat 0 v w c}
    have hlb : ∀ val ∈ Sdual, ∑ p : S × U, P_hat p * v p ≤ val := by
      rintro _ ⟨w, c, hw, hc, rfl⟩
      have hle := supportFun_chiSqUncertaintySet_le_chiSqSupportDualObj hP_hat 0 v w hw hc
      rwa [hsupp_zero, EReal.coe_le_coe_iff] at hle
    have hne : Sdual.Nonempty :=
      ⟨chiSqSupportDualObj P_hat 0 v (fun _ ↦ Finset.univ.sup' Finset.univ_nonempty v) 0,
        fun _ ↦ Finset.univ.sup' Finset.univ_nonempty v, 0,
        fun p ↦ Finset.le_sup' v (Finset.mem_univ p), le_rfl, rfl⟩
    refine le_antisymm (le_csInf hne hlb) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨w, c, hw, hc, hle⟩ := exists_chiSqSupportDualObj_zero_le_add hP_hat v hε
    exact (csInf_le ⟨_, hlb⟩ ⟨w, c, hw, hc, rfl⟩).trans hle
  · obtain ⟨w₀, c₀, hw₀, hc₀, heq₀⟩ := exists_supportFun_chiSqUncertaintySet_eq hP_hat hBpos v
    have hlb : ∀ val ∈ {val : ℝ | ∃ (w : S × U → ℝ) (c : ℝ),
        (∀ p, v p ≤ w p) ∧ 0 ≤ c ∧ val = chiSqSupportDualObj P_hat B v w c},
        chiSqSupportDualObj P_hat B v w₀ c₀ ≤ val := by
      rintro _ ⟨w, c, hw, hc, rfl⟩
      have hle := supportFun_chiSqUncertaintySet_le_chiSqSupportDualObj hP_hat B v w hw hc
      rwa [heq₀, EReal.coe_le_coe_iff] at hle
    rw [heq₀, EReal.coe_eq_coe_iff]
    exact le_antisymm
      (le_csInf ⟨chiSqSupportDualObj P_hat B v w₀ c₀, w₀, c₀, hw₀, hc₀, rfl⟩ hlb)
      (csInf_le ⟨_, hlb⟩ ⟨w₀, c₀, hw₀, hc₀, rfl⟩)

/-- Convex dual reformulation `\eqref{eq:robuti2}` of the robust expected-distortion constraint
`∀ P ∈ chiSqUncertaintySet P_hat B, expectedDistortion d P P_Y ≤ D` when `0 < B`. -/
theorem forall_expectedDistortion_le_chiSq_iff
    {S U Y : Type*} [Fintype S] [Fintype U] [Fintype Y] [Nonempty S] [Nonempty U]
    {P_hat : S × U → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {B : ℝ} (hB : 0 < B) (d : U → Y → ℝ) (P_Y : S × U → Y → ℝ) (D : ℝ) :
    (∀ P ∈ chiSqUncertaintySet P_hat B, expectedDistortion d P P_Y ≤ D) ↔
      ∃ (w : S × U → ℝ) (c : ℝ),
        (∀ s u, ∑ y : Y, P_Y (s, u) y * d u y ≤ w (s, u)) ∧
          0 ≤ c ∧
          chiSqSupportDualObj P_hat B (fun p ↦ ∑ y : Y, P_Y p y * d p.2 y) w c ≤ D := by
  rw [forall_expectedDistortion_le_iff_supportFun_le
    (convex_chiSqUncertaintySet P_hat B)
    (intrinsicInterior_chiSqUncertaintySet_nonempty hP_hat hB.le) d P_Y D]
  let v : S × U → ℝ := fun p ↦ ∑ y : Y, P_Y p y * d p.2 y
  obtain ⟨w₀, c₀, hw₀, hc₀, heq₀⟩ := exists_supportFun_chiSqUncertaintySet_eq hP_hat hB v
  refine ⟨fun hle ↦ ?_, fun ⟨w, c, hw, hc, hle⟩ ↦ ?_⟩
  · rw [heq₀, EReal.coe_le_coe_iff] at hle
    exact ⟨w₀, c₀, fun s u ↦ hw₀ (s, u), hc₀, hle⟩
  · exact (supportFun_chiSqUncertaintySet_le_chiSqSupportDualObj hP_hat B v w
      (fun ⟨s, u⟩ ↦ hw s u) hc).trans (EReal.coe_le_coe_iff.2 hle)

end ChiSqSupport

end Papers.arxiv_2205_05015
