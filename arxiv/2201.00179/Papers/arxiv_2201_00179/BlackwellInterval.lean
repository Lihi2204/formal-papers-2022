module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Sinha, K. G. Bakshi, "On Zero-Sum Two
   Person Perfect Information Semi-Markov Games", arXiv:2201.00179 (v2),
   https://arxiv.org/abs/2201.00179. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2201_00179.DiscountedBellman

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cesàro Deviation Matrix and Blackwell Optimal Pure Stationary Pairs

This module constructs the algebraic Cesàro deviation matrix and proves the existence of a
Blackwell optimal pure stationary strategy pair for every finite zero-sum two-person perfect
information semi-Markov game (PISMG), supporting our unconditional proof of Theorem 1
(`main.tex`, , lines 225–388) and Definition 3
behavioral optimality (lines 178–183 and 222–223) from Sagnik Sinha and Kushal Guha Bakshi,
*On Zero-Sum Two Person Perfect Information Semi-Markov Games* (`arXiv:2201.00179v2`):

1. **Cesàro deviation matrix $B_0$
   (`Papers.arxiv_2201_00179.FiniteSemiMarkovGame.rawLazariDeviation`,
   `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.cesaroDeviationMatrix`)**:
   evaluating $(T_Q(X) - T_Q(1)) / (X - 1)$ at $Q$ and projecting onto $(I - Q^*)$ yields a
   deviation matrix $B_0$ satisfying $(I - Q) B_0 = I - Q^*$
   (`one_sub_mul_cesaroDeviationMatrix`) and $Q^* B_0 = 0$
   (`cesaroLimitMatrix_mul_cesaroDeviationMatrix`).
2. **Blackwell optimality interval
   (`Papers.arxiv_2201_00179.FiniteSemiMarkovGame.exists_blackwell_pure_pair`)**:
   lifting $I - X Q(f_0, g_0)$ to matrices over $\mathbb{R}[X]$ expresses every pure discounted
   value as a rational function of $\beta$, so `Polynomial.roots` finiteness across the finite
   strategy space $F_1^s \times F_2^s$ produces a threshold $\beta_0 \in [0, 1)$ and a single pure
   stationary pair $(f_0^*, g_0^*) \in F_1^s \times F_2^s$ that is a $\beta$-discounted saddle
   point for all $\beta \in [\beta_0, 1)$.

## Main declarations

* `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.rawLazariDeviation`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.rawLazariDeviation_def`.
* `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.cesaroDeviationMatrix`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.cesaroDeviationMatrix_def`.
* `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.one_sub_mul_cesaroDeviationMatrix`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.cesaroLimitMatrix_mul_cesaroDeviationMatrix`.
* `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.exists_blackwell_pure_pair`.

## Source correspondence

* `main.tex`:
  * Section 3, Theorem 1 (, lines 225–388) and Definition 3 behavioral optimality
    (lines 178–183, 222–223): algebraic deviation matrix and uniform Blackwell optimal pair
    $(f_0^*, g_0^*)$ near $\beta = 1$ without assuming equation (256).

## Formalization notes

None in this auxiliary module; see `Papers/arxiv_2201_00179/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_00179

open Filter Finset Function Matrix Polynomial Preorder ProbabilityTheory
open scoped BigOperators Matrix NNReal Topology

namespace FiniteSemiMarkovGame

section BlackwellAndLaurent

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Polynomial Cesàro deviation auxiliary matrix**: for any matrix $Q \in M_S(\mathbb{R})$,
evaluation at $Q$ of $(T_Q(X) - T_Q(1)) / (X - 1)$ scaled by $T_Q(1)^{-1}$. -/
noncomputable def rawLazariDeviation (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  ((lazariQuotientPoly Q).eval 1)⁻¹ •
    aeval Q ((lazariQuotientPoly Q - C ((lazariQuotientPoly Q).eval 1)) /ₘ (X - C 1))

theorem rawLazariDeviation_def (Q : Matrix S S ℝ) :
    rawLazariDeviation Q =
      ((lazariQuotientPoly Q).eval 1)⁻¹ •
        aeval Q ((lazariQuotientPoly Q - C ((lazariQuotientPoly Q).eval 1)) /ₘ (X - C 1)) := by
  rfl

/-- **Cesàro deviation matrix $B_0$** of a stochastic matrix $Q$: projecting
`rawLazariDeviation Q` onto $(I - Q^*)$ gives a matrix satisfying $(I - Q) B_0 = I - Q^*$ and
$Q^* B_0 = 0$. -/
noncomputable def cesaroDeviationMatrix (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  (1 - cesaroLimitMatrix Q) * rawLazariDeviation Q

theorem cesaroDeviationMatrix_def (Q : Matrix S S ℝ) :
    cesaroDeviationMatrix Q = (1 - cesaroLimitMatrix Q) * rawLazariDeviation Q := by
  rfl

private lemma one_sub_mul_rawLazariDeviation (Q : Matrix S S ℝ) :
    (1 - Q) * rawLazariDeviation Q = 1 - cesaroLimitMatrix Q := by
  let T := lazariQuotientPoly Q
  let c := T.eval 1
  have hc : c ≠ 0 := lazariQuotientPoly_eval_one_ne_zero Q
  have hdvd : X - C (1 : ℝ) ∣ T - C c := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C]
    exact sub_self c
  have hmod : (T - C c) %ₘ (X - C (1 : ℝ)) = 0 :=
    (modByMonic_eq_zero_iff_dvd (monic_X_sub_C (1 : ℝ))).mpr hdvd
  have hdiv := modByMonic_add_div (T - C c) (X - C (1 : ℝ))
  rw [hmod, zero_add] at hdiv
  have haeval := congr_arg (aeval Q) hdiv
  simp only [map_mul, map_sub, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, one_smul] at haeval
  have hscale := congr_arg (fun M : Matrix S S ℝ ↦ c⁻¹ • M) haeval
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul] at hscale
  have hW : c⁻¹ • aeval Q T = cesaroLimitMatrix Q := by
    rw [cesaroLimitMatrix_def, lazariQuotientMatrix_def]
  rw [hW] at hscale
  change (1 - Q) * (c⁻¹ • aeval Q ((T - C c) /ₘ (X - C 1))) = 1 - cesaroLimitMatrix Q
  calc
    (1 - Q) * (c⁻¹ • aeval Q ((T - C c) /ₘ (X - C 1)))
        = -(c⁻¹ • ((Q - 1) * aeval Q ((T - C c) /ₘ (X - C 1)))) := by
          rw [Matrix.mul_smul, ← smul_neg, ← Matrix.neg_mul, neg_sub]
    _ = -(cesaroLimitMatrix Q - 1) := by rw [hscale]
    _ = 1 - cesaroLimitMatrix Q := by abel

/-- Left deviation equation $(I - Q) B_0 = I - Q^*$ for a row-stochastic matrix $Q$. -/
theorem one_sub_mul_cesaroDeviationMatrix {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) :
    (1 - Q) * cesaroDeviationMatrix Q = 1 - cesaroLimitMatrix Q := by
  have hcomm : (1 - Q) * (1 - cesaroLimitMatrix Q) = (1 - cesaroLimitMatrix Q) * (1 - Q) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      mul_cesaroLimitMatrix hQ, cesaroLimitMatrix_mul hQ]
    abel
  rw [cesaroDeviationMatrix_def, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc,
    one_sub_mul_rawLazariDeviation Q, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    Matrix.one_mul, cesaroLimitMatrix_mul_self hQ]
  abel

/-- Left orthogonality $Q^* B_0 = 0$ for the Cesàro deviation matrix of a row-stochastic
matrix $Q$. -/
theorem cesaroLimitMatrix_mul_cesaroDeviationMatrix {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) :
    cesaroLimitMatrix Q * cesaroDeviationMatrix Q = 0 := by
  rw [cesaroDeviationMatrix_def, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
    cesaroLimitMatrix_mul_self hQ, sub_self, Matrix.zero_mul]

private lemma polynomial_resolvent_det_eval (Q : Matrix S S ℝ) (β : ℝ) :
    (evalRingHom β) (1 - (X : ℝ[X]) • Q.map Polynomial.C).det =
      ((1 : Matrix S S ℝ) - β • Q).det := by
  rw [RingHom.map_det]
  congr 1
  ext s s'
  simp only [RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.map_apply, coe_evalRingHom]
  split_ifs
  · simp only [X_mul_C, eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_right_inj]
    exact mul_comm _ _
  · simp only [X_mul_C, zero_sub, eval_neg, eval_mul, eval_C, eval_X, neg_inj]
    exact mul_comm _ _

private lemma polynomial_resolvent_adjugate_eval (Q : Matrix S S ℝ) (β : ℝ) :
    ((evalRingHom β).mapMatrix (1 - (X : ℝ[X]) • Q.map Polynomial.C).adjugate) =
      ((1 : Matrix S S ℝ) - β • Q).adjugate := by
  rw [RingHom.map_adjugate]
  congr 1
  ext s s'
  simp only [RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.map_apply, coe_evalRingHom]
  split_ifs
  · simp only [X_mul_C, eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_right_inj]
    exact mul_comm _ _
  · simp only [X_mul_C, zero_sub, eval_neg, eval_mul, eval_C, eval_X, neg_inj]
    exact mul_comm _ _

private lemma polynomial_resolvent_det_ne_zero (Q : Matrix S S ℝ) :
    (1 - (X : ℝ[X]) • Q.map Polynomial.C).det ≠ 0 := by
  intro hzero
  have h0 : ((1 - (X : ℝ[X]) • Q.map Polynomial.C).det).eval (0 : ℝ) = 0 := by
    rw [hzero, eval_zero]
  have hev := polynomial_resolvent_det_eval Q 0
  simp only [coe_evalRingHom, zero_smul, sub_zero, det_one] at hev
  rw [hev] at h0
  exact one_ne_zero h0

section PureRationalEvaluation

variable {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]

private lemma pureDiscountedValue_eq_rat_eval (Γ : FiniteSemiMarkovGame S A B)
    (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B) (s : S) :
    ∃ num den : ℝ[X], den ≠ 0 ∧
      ∀ {β : ℝ}, 0 ≤ β → β < 1 →
        den.eval β ≠ 0 ∧ Γ.pureDiscountedValue β f₀ g₀ s = num.eval β / den.eval β := by
  classical
  let _ : ∀ s', DecidableEq (A s') := fun s' ↦ Classical.decEq (A s')
  let _ : ∀ s', DecidableEq (B s') := fun s' ↦ Classical.decEq (B s')
  let Q := Γ.transitionMatrix (PureStationaryStrategyI.toStationary f₀)
    (PureStationaryStrategyII.toStationary g₀)
  let r := Γ.stationaryReward (PureStationaryStrategyI.toStationary f₀)
    (PureStationaryStrategyII.toStationary g₀)
  have hQ := Γ.isStochasticMatrix_transitionMatrix (PureStationaryStrategyI.toStationary f₀)
    (PureStationaryStrategyII.toStationary g₀)
  let Mpoly : Matrix S S ℝ[X] := 1 - (X : ℝ[X]) • Q.map Polynomial.C
  let rpoly : S → ℝ[X] := fun s' ↦ C (r s')
  refine ⟨(Mpoly.adjugate *ᵥ rpoly) s, Mpoly.det, polynomial_resolvent_det_ne_zero Q, ?_⟩
  intro β hβ₀ hβ₁
  have hunit := isUnit_one_sub_smul_stochastic hQ hβ₀ hβ₁
  have hdet : Mpoly.det.eval β = ((1 : Matrix S S ℝ) - β • Q).det := by
    simpa only [coe_evalRingHom] using polynomial_resolvent_det_eval Q β
  have hdet_ne : Mpoly.det.eval β ≠ 0 := by
    rw [hdet]
    exact hunit.ne_zero
  refine ⟨hdet_ne, ?_⟩
  rw [pureDiscountedValue_eq_mulVec, Matrix.inv_def, Ring.inverse_eq_inv',
    Matrix.smul_mulVec]
  change (((1 : Matrix S S ℝ) - β • Q).det⁻¹ *
      (((1 : Matrix S S ℝ) - β • Q).adjugate *ᵥ r) s) =
    ((Mpoly.adjugate *ᵥ rpoly) s).eval β / Mpoly.det.eval β
  rw [inv_mul_eq_div, hdet]
  congr 1
  have hmulVec :
      ((Mpoly.adjugate *ᵥ rpoly) s).eval β =
        (((evalRingHom β).mapMatrix Mpoly.adjugate) *ᵥ r) s := by
    simp only [mulVec, dotProduct, ← coe_evalRingHom, map_sum, map_mul,
      RingHom.mapMatrix_apply, Matrix.map_apply, rpoly]
    simp only [coe_evalRingHom, eval_C]
  rw [hmulVec, polynomial_resolvent_adjugate_eval Q β]

end PureRationalEvaluation

omit [Fintype S] [DecidableEq S] in
private lemma exists_interval_sign_const_of_diff_rat {n₁ n₂ d₁ d₂ : ℝ[X]}
    (hden : ∀ {β : ℝ}, 0 ≤ β → β < 1 → d₁.eval β ≠ 0 ∧ d₂.eval β ≠ 0) :
    ∃ b ∈ Set.Ico (0 : ℝ) 1,
      (∀ β ∈ Set.Ico b 1, n₁.eval β / d₁.eval β = n₂.eval β / d₂.eval β) ∨
      (∀ β ∈ Set.Ico b 1, n₁.eval β / d₁.eval β < n₂.eval β / d₂.eval β) ∨
      (∀ β ∈ Set.Ico b 1, n₂.eval β / d₂.eval β < n₁.eval β / d₁.eval β) := by
  let P : ℝ[X] := (n₁ * d₂ - n₂ * d₁) * (d₁ * d₂)
  by_cases hP : P = 0
  · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, Or.inl ?_⟩
    intro β hβ
    have hd1 : d₁.eval β ≠ 0 := (hden hβ.1 hβ.2).1
    have hd2 : d₂.eval β ≠ 0 := (hden hβ.1 hβ.2).2
    have hPev := congr_arg (Polynomial.eval β) hP
    simp only [P, eval_mul, eval_sub, eval_zero, mul_eq_zero] at hPev
    have hdiff : n₁.eval β * d₂.eval β - n₂.eval β * d₁.eval β = 0 := by
      rcases hPev with h | h | h
      · exact h
      · exact absurd h hd1
      · exact absurd h hd2
    rw [div_eq_div_iff hd1 hd2]
    linarith
  · let S1 := P.roots.toFinset.filter (fun x : ℝ ↦ x < 1)
    let b : ℝ := if h : S1.Nonempty then max 0 ((1 + S1.max' h) / 2) else 0
    have hb_ge0 : 0 ≤ b := by
      dsimp only [b]
      split_ifs with h
      · exact le_max_left _ _
      · exact le_rfl
    have hb_lt1 : b < 1 := by
      dsimp only [b]
      split_ifs with h
      · have hmax : S1.max' h < 1 :=
          (Finset.mem_filter.mp (Finset.max'_mem S1 h)).2
        rw [max_lt_iff]
        exact ⟨zero_lt_one, by linarith⟩
      · exact zero_lt_one
    have hno_root : ∀ β ∈ Set.Ico b 1, P.eval β ≠ 0 := by
      intro β hβ hroot
      have hmem : β ∈ S1 := Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hroot), hβ.2⟩
      have hne : S1.Nonempty := ⟨β, hmem⟩
      have hle_max : β ≤ S1.max' hne := Finset.le_max' S1 β hmem
      have hmax_lt1 : S1.max' hne < 1 :=
        (Finset.mem_filter.mp (Finset.max'_mem S1 hne)).2
      have hb_ge_mid : (1 + S1.max' hne) / 2 ≤ b := by
        dsimp only [b]
        split_ifs
        exact le_max_right _ _
      linarith [hβ.1]
    have hpos_or_neg :
        (∀ β ∈ Set.Ico b 1, 0 < P.eval β) ∨ (∀ β ∈ Set.Ico b 1, P.eval β < 0) := by
      have hb_mem : b ∈ Set.Ico b 1 := ⟨le_rfl, hb_lt1⟩
      rcases lt_trichotomy 0 (P.eval b) with hgt | heq | hlt
      · left
        intro β hβ
        by_contra hle
        push Not at hle
        have hmem0 : (0 : ℝ) ∈ Set.Icc (P.eval β) (P.eval b) := ⟨hle, hgt.le⟩
        obtain ⟨c, hcIcc, hceq⟩ := intermediate_value_Icc' hβ.1
          (Polynomial.continuous P).continuousOn hmem0
        exact hno_root c ⟨hcIcc.1, hcIcc.2.trans_lt hβ.2⟩ hceq
      · exact absurd heq.symm (hno_root b hb_mem)
      · right
        intro β hβ
        by_contra hge
        push Not at hge
        have hmem0 : (0 : ℝ) ∈ Set.Icc (P.eval b) (P.eval β) := ⟨hlt.le, hge⟩
        obtain ⟨c, hcIcc, hceq⟩ := intermediate_value_Icc hβ.1
          (Polynomial.continuous P).continuousOn hmem0
        exact hno_root c ⟨hcIcc.1, hcIcc.2.trans_lt hβ.2⟩ hceq
    refine ⟨b, ⟨hb_ge0, hb_lt1⟩, ?_⟩
    rcases hpos_or_neg with hpos | hneg
    · right; right
      intro β hβ
      have hd1 : d₁.eval β ≠ 0 := (hden (hb_ge0.trans hβ.1) hβ.2).1
      have hd2 : d₂.eval β ≠ 0 := (hden (hb_ge0.trans hβ.1) hβ.2).2
      have hPev := hpos β hβ
      have hfac : P.eval β =
          ((n₁.eval β / d₁.eval β) - (n₂.eval β / d₂.eval β)) *
            (d₁.eval β * d₂.eval β) ^ 2 := by
        simp only [P, eval_mul, eval_sub]
        field_simp [hd1, hd2]
      rw [hfac] at hPev
      have hsq_pos : 0 < (d₁.eval β * d₂.eval β) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero hd1 hd2)
      have hsub_pos : 0 < n₁.eval β / d₁.eval β - n₂.eval β / d₂.eval β :=
        pos_of_mul_pos_left hPev hsq_pos.le
      linarith
    · right; left
      intro β hβ
      have hd1 : d₁.eval β ≠ 0 := (hden (hb_ge0.trans hβ.1) hβ.2).1
      have hd2 : d₂.eval β ≠ 0 := (hden (hb_ge0.trans hβ.1) hβ.2).2
      have hPev := hneg β hβ
      have hfac : P.eval β =
          ((n₁.eval β / d₁.eval β) - (n₂.eval β / d₂.eval β)) *
            (d₁.eval β * d₂.eval β) ^ 2 := by
        simp only [P, eval_mul, eval_sub]
        field_simp [hd1, hd2]
      rw [hfac] at hPev
      have hsq_pos : 0 < (d₁.eval β * d₂.eval β) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero hd1 hd2)
      have hsub_neg : n₁.eval β / d₁.eval β - n₂.eval β / d₂.eval β < 0 :=
        neg_of_mul_neg_left hPev hsq_pos.le
      linarith

section BlackwellOptimality

variable {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]

/-- **Existence of a Blackwell optimal pure stationary strategy pair**: for every finite PISMG,
there exist $\beta_0 \in [0, 1)$ and a single pure stationary pair
$(f_0^*, g_0^*) \in F_1^s \times F_2^s$ that forms a $\beta$-discounted saddle point for every
$\beta \in [\beta_0, 1)$. -/
theorem exists_blackwell_pure_pair [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    (Γ : FiniteSemiMarkovGame S A B) {S₁ S₂ : Finset S} (hPI : Γ.IsPerfectInformation S₁ S₂) :
    ∃ (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B)
      (β₀ : ℝ) (_hβ₀ : 0 ≤ β₀) (_hβ₁ : β₀ < 1),
      ∀ {β : ℝ} (hβ₀' : 0 ≤ β) (hβ₁' : β < 1), β₀ ≤ β →
        Γ.pureDiscountedValue β f₀ g₀ = Γ.discountedValue hβ₀' hβ₁' ∧
        (∀ (f' : PureStationaryStrategyI S A) (s : S),
          Γ.pureDiscountedValue β f' g₀ s ≤ Γ.discountedValue hβ₀' hβ₁' s) ∧
        (∀ (g' : PureStationaryStrategyII S B) (s : S),
          Γ.discountedValue hβ₀' hβ₁' s ≤ Γ.pureDiscountedValue β f₀ g' s) := by
  by_cases hS : Nonempty S
  · let Pairs := PureStationaryStrategyI S A × PureStationaryStrategyII S B
    let _ : Fintype Pairs := inferInstance
    let Quad := (Pairs × Pairs) × S
    let _ : Fintype Quad := inferInstance
    have hcomp : ∀ q : Quad, ∃ b ∈ Set.Ico (0 : ℝ) 1,
        (∀ β ∈ Set.Ico b 1,
          Γ.pureDiscountedValue β q.1.1.1 q.1.1.2 q.2 =
            Γ.pureDiscountedValue β q.1.2.1 q.1.2.2 q.2) ∨
        (∀ β ∈ Set.Ico b 1,
          Γ.pureDiscountedValue β q.1.1.1 q.1.1.2 q.2 <
            Γ.pureDiscountedValue β q.1.2.1 q.1.2.2 q.2) ∨
        (∀ β ∈ Set.Ico b 1,
          Γ.pureDiscountedValue β q.1.2.1 q.1.2.2 q.2 <
            Γ.pureDiscountedValue β q.1.1.1 q.1.1.2 q.2) := by
      rintro ⟨⟨⟨f₁, g₁⟩, ⟨f₂, g₂⟩⟩, s⟩
      obtain ⟨n₁, d₁, _, hrat1⟩ := Γ.pureDiscountedValue_eq_rat_eval f₁ g₁ s
      obtain ⟨n₂, d₂, _, hrat2⟩ := Γ.pureDiscountedValue_eq_rat_eval f₂ g₂ s
      obtain ⟨b, hb, htri⟩ := exists_interval_sign_const_of_diff_rat
        (fun h0 h1 ↦ ⟨(hrat1 h0 h1).1, (hrat2 h0 h1).1⟩)
      refine ⟨b, hb, ?_⟩
      rcases htri with hEq | hLt | hGt
      · left; intro β hβ
        rw [(hrat1 (hb.1.trans hβ.1) hβ.2).2, (hrat2 (hb.1.trans hβ.1) hβ.2).2]
        exact hEq β hβ
      · right; left; intro β hβ
        rw [(hrat1 (hb.1.trans hβ.1) hβ.2).2, (hrat2 (hb.1.trans hβ.1) hβ.2).2]
        exact hLt β hβ
      · right; right; intro β hβ
        rw [(hrat1 (hb.1.trans hβ.1) hβ.2).2, (hrat2 (hb.1.trans hβ.1) hβ.2).2]
        exact hGt β hβ
    choose bfn hbfn_mem hbfn_tri using hcomp
    have hneQ : (Finset.univ : Finset Quad).Nonempty := by
      let fD : PureStationaryStrategyI S A := fun s ↦ Classical.arbitrary (A s)
      let gD : PureStationaryStrategyII S B := fun s ↦ Classical.arbitrary (B s)
      exact ⟨⟨⟨⟨fD, gD⟩, ⟨fD, gD⟩⟩, Classical.arbitrary S⟩, Finset.mem_univ _⟩
    let β₀ : ℝ := Finset.univ.sup' hneQ bfn
    obtain ⟨qmax, _, hqmax⟩ := Finset.exists_mem_eq_sup' hneQ bfn
    have hβ₀_eq : β₀ = bfn qmax := hqmax
    have hβ₀_ge0 : 0 ≤ β₀ :=
      (hbfn_mem qmax).1.trans (hβ₀_eq ▸ le_rfl)
    have hβ₀_lt1 : β₀ < 1 := by
      rw [hβ₀_eq]
      exact (hbfn_mem qmax).2
    have htri_all : ∀ (f₁ f₂ : PureStationaryStrategyI S A)
        (g₁ g₂ : PureStationaryStrategyII S B) (s : S),
        (∀ β ∈ Set.Ico β₀ 1,
          Γ.pureDiscountedValue β f₁ g₁ s = Γ.pureDiscountedValue β f₂ g₂ s) ∨
        (∀ β ∈ Set.Ico β₀ 1,
          Γ.pureDiscountedValue β f₁ g₁ s < Γ.pureDiscountedValue β f₂ g₂ s) ∨
        (∀ β ∈ Set.Ico β₀ 1,
          Γ.pureDiscountedValue β f₂ g₂ s < Γ.pureDiscountedValue β f₁ g₁ s) := by
      intro f₁ f₂ g₁ g₂ s
      let q : Quad := ⟨⟨⟨f₁, g₁⟩, ⟨f₂, g₂⟩⟩, s⟩
      have hsub : Set.Ico β₀ 1 ⊆ Set.Ico (bfn q) 1 :=
        fun β hβ ↦ ⟨(Finset.le_sup' bfn (Finset.mem_univ q)).trans hβ.1, hβ.2⟩
      rcases hbfn_tri q with h | h | h
      · exact Or.inl fun β hβ ↦ h β (hsub hβ)
      · exact Or.inr (Or.inl fun β hβ ↦ h β (hsub hβ))
      · exact Or.inr (Or.inr fun β hβ ↦ h β (hsub hβ))
    obtain ⟨f₀, g₀, hval, hrow, hcol⟩ := Γ.exists_discounted_saddle_pair hPI hβ₀_ge0 hβ₀_lt1
    refine ⟨f₀, g₀, β₀, hβ₀_ge0, hβ₀_lt1, ?_⟩
    intro β hβ₀' hβ₁' hle
    obtain ⟨fβ, gβ, hvalβ, hrowβ, hcolβ⟩ := Γ.exists_discounted_saddle_pair hPI hβ₀' hβ₁'
    have hV_eq_at : ∀ s : S,
        Γ.pureDiscountedValue β f₀ g₀ s = Γ.discountedValue hβ₀' hβ₁' s := by
      intro s
      have h0_le : Γ.pureDiscountedValue β₀ fβ g₀ s ≤ Γ.pureDiscountedValue β₀ f₀ g₀ s := by
        rw [hval]
        exact hrow fβ s
      have h0_ge : Γ.pureDiscountedValue β₀ f₀ g₀ s ≤ Γ.pureDiscountedValue β₀ f₀ gβ s := by
        rw [hval]
        exact hcol gβ s
      have hb_le : Γ.pureDiscountedValue β f₀ gβ s ≤ Γ.pureDiscountedValue β fβ gβ s := by
        rw [hvalβ]
        exact hrowβ f₀ s
      have hb_ge : Γ.pureDiscountedValue β fβ gβ s ≤ Γ.pureDiscountedValue β fβ g₀ s := by
        rw [hvalβ]
        exact hcolβ g₀ s
      have htri1 := htri_all fβ f₀ g₀ g₀ s
      have h1_all : ∀ γ ∈ Set.Ico β₀ 1,
          Γ.pureDiscountedValue γ fβ g₀ s ≤ Γ.pureDiscountedValue γ f₀ g₀ s := by
        rcases htri1 with h | h | h
        · exact fun γ hγ ↦ (h γ hγ).le
        · exact fun γ hγ ↦ (h γ hγ).le
        · exact absurd (h β₀ ⟨le_rfl, hβ₀_lt1⟩) (not_lt_of_ge h0_le)
      have htri2 := htri_all f₀ f₀ g₀ gβ s
      have h2_all : ∀ γ ∈ Set.Ico β₀ 1,
          Γ.pureDiscountedValue γ f₀ g₀ s ≤ Γ.pureDiscountedValue γ f₀ gβ s := by
        rcases htri2 with h | h | h
        · exact fun γ hγ ↦ (h γ hγ).le
        · exact fun γ hγ ↦ (h γ hγ).le
        · exact absurd (h β₀ ⟨le_rfl, hβ₀_lt1⟩) (not_lt_of_ge h0_ge)
      have htri3 := htri_all f₀ fβ gβ gβ s
      have h3_all : ∀ γ ∈ Set.Ico β₀ 1,
          Γ.pureDiscountedValue γ f₀ gβ s ≤ Γ.pureDiscountedValue γ fβ gβ s := by
        rcases htri3 with h | h | h
        · exact fun γ hγ ↦ (h γ hγ).le
        · exact fun γ hγ ↦ (h γ hγ).le
        · exact absurd (h β ⟨hle, hβ₁'⟩) (not_lt_of_ge hb_le)
      have htri4 := htri_all fβ fβ gβ g₀ s
      have h4_all : ∀ γ ∈ Set.Ico β₀ 1,
          Γ.pureDiscountedValue γ fβ gβ s ≤ Γ.pureDiscountedValue γ fβ g₀ s := by
        rcases htri4 with h | h | h
        · exact fun γ hγ ↦ (h γ hγ).le
        · exact fun γ hγ ↦ (h γ hγ).le
        · exact absurd (h β ⟨hle, hβ₁'⟩) (not_lt_of_ge hb_ge)
      have hchain_0 :
          Γ.pureDiscountedValue β₀ f₀ g₀ s = Γ.pureDiscountedValue β₀ fβ gβ s :=
        le_antisymm
          ((h2_all β₀ ⟨le_rfl, hβ₀_lt1⟩).trans (h3_all β₀ ⟨le_rfl, hβ₀_lt1⟩))
          ((h4_all β₀ ⟨le_rfl, hβ₀_lt1⟩).trans (h1_all β₀ ⟨le_rfl, hβ₀_lt1⟩))
      have hchain_b :
          Γ.pureDiscountedValue β f₀ g₀ s = Γ.pureDiscountedValue β fβ gβ s :=
        le_antisymm
          ((h2_all β ⟨hle, hβ₁'⟩).trans (h3_all β ⟨hle, hβ₁'⟩))
          ((h4_all β ⟨hle, hβ₁'⟩).trans (h1_all β ⟨hle, hβ₁'⟩))
      rw [hvalβ] at hchain_b
      exact hchain_b
    have hV_vec : Γ.pureDiscountedValue β f₀ g₀ = Γ.discountedValue hβ₀' hβ₁' := funext hV_eq_at
    refine ⟨hV_vec, ?_, ?_⟩
    · intro f' s
      have htri := htri_all f' f₀ g₀ g₀ s
      have h0_le : Γ.pureDiscountedValue β₀ f' g₀ s ≤ Γ.pureDiscountedValue β₀ f₀ g₀ s := by
        rw [hval]
        exact hrow f' s
      rw [← hV_eq_at s]
      rcases htri with h | h | h
      · exact (h β ⟨hle, hβ₁'⟩).le
      · exact (h β ⟨hle, hβ₁'⟩).le
      · exact absurd (h β₀ ⟨le_rfl, hβ₀_lt1⟩) (not_lt_of_ge h0_le)
    · intro g' s
      have htri := htri_all f₀ f₀ g₀ g' s
      have h0_ge : Γ.pureDiscountedValue β₀ f₀ g₀ s ≤ Γ.pureDiscountedValue β₀ f₀ g' s := by
        rw [hval]
        exact hcol g' s
      rw [← hV_eq_at s]
      rcases htri with h | h | h
      · exact (h β ⟨hle, hβ₁'⟩).le
      · exact (h β ⟨hle, hβ₁'⟩).le
      · exact absurd (h β₀ ⟨le_rfl, hβ₀_lt1⟩) (not_lt_of_ge h0_ge)
  · have hEmpty : IsEmpty S := not_nonempty_iff.mp hS
    refine ⟨fun s ↦ (hEmpty.false s).elim, fun s ↦ (hEmpty.false s).elim, 0, le_rfl,
      zero_lt_one, fun _ _ _ ↦ ⟨funext fun s ↦ (hEmpty.false s).elim,
        fun _ s ↦ (hEmpty.false s).elim, fun _ s ↦ (hEmpty.false s).elim⟩⟩

end BlackwellOptimality

end BlackwellAndLaurent

end FiniteSemiMarkovGame

end Papers.arxiv_2201_00179
