module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shtoff, "Efficient algorithms for
   implementing incremental proximal-point methods", arXiv:2205.01457 (v1),
   https://arxiv.org/abs/2205.01457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01457.MiniBatchProx
public import Papers.arxiv_2205_01457.QuadraticSaddle
public import Papers.arxiv_2205_01457.RegularizedProx

import PaperLib.Analysis.Variational.InfimalConvolution
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Source Discrepancy Counterexamples and Joint Non-Vacuity Witnesses

Concrete Euclidean and matrix counterexamples for the statement discrepancies in
`arXiv:2205.01457v1` (Theorem 1 / Sections 3.2 and 4.2 Slater qualification omissions,
Section 2.2.2 `a = 0` strong-concavity/uniqueness omission, Section 5.2 strict concavity omission at
`proxpt.tex:1159`, and Lemmas 6–9) together with non-degenerate two-dimensional joint witnesses for
strong duality, regularized convex-onto-linear proximal reduction, and
convex-Lipschitz-onto-quadratic saddle-point proximal minimization, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2205_01457.exists_lemma6_max_step_bound_counterexample`: diagonal `2 × 2`
  counterexample showing that bounding `η` by the maximum of `1 / (L * |λ_i|)` over eigenvalues
  does not ensure positive semidefiniteness of `s • A + η⁻¹ • 1` or primal convexity of
  `quadSaddleReal`.
* `Papers.arxiv_2205_01457.exists_lemma7_min_slice_counterexample`: one-dimensional saddle-point
  counterexample refuting dual slice minimization `Q(x*, s*) = ⨅ s ∈ S, Q(x*, s)`.
* `Papers.arxiv_2205_01457.exists_lemma8_empty_sublevel_counterexample`: closed convex-concave
  counterexample with vacuously compact empty sublevel set and empty saddle-point set.
* `Papers.arxiv_2205_01457.exists_lemma9_minus_sign_counterexample`: scalar matrix-inverse
  quadratic derivative counterexample refuting the minus sign before `⟪b, z⟫`.
* `Papers.arxiv_2205_01457.exists_thm1_strongDuality_unattained_counterexample`: `Fin 2` feasible
  convex closed counterexample without relative-interior Slater qualification refuting Theorem 1
  dual attainment.
* `Papers.arxiv_2205_01457.exists_regCvxLin_unattained_counterexample`: `Fin 2` counterexample
  for `proxpt.tex:566` failing regularized dual attainment without relative-interior qualification.
* `Papers.arxiv_2205_01457.exists_miniBatch_unattained_counterexample`: `1 × 2` counterexample
  for `proxpt.tex:852` failing mini-batch dual attainment without relative-interior qualification.
* `Papers.arxiv_2205_01457.exists_cvxLin_zero_vector_counterexample`: `Fin 1`, `a = 0`
  counterexamples for `proxpt.tex:321-326` showing failure of strong/strict concavity, uniqueness,
  and attainment when `a = 0`.
* `Papers.arxiv_2205_01457.exists_quadDualReal_not_strictConcave_counterexample`: `Fin 1`
  counterexample for `proxpt.tex:1159` showing `quadDualReal` need not be strictly concave or
  uniquely maximized under positive definiteness of `s • A + η⁻¹ • 1`.
* `Papers.arxiv_2205_01457.nonvacuity_strongDuality_fin2`: two-dimensional joint witness for
  `strongDuality` with non-zero primal and dual optimizers and unit optimal value.
* `Papers.arxiv_2205_01457.nonvacuity_regularizedProx_l1_halfSquared_fin2`: two-dimensional joint
  witness for `existsUnique_halfSquared_regCvxLinDual_and_dyadic_bracket` and
  `proximalMap_eq_of_isMaxOn_regCvxLinDual` with `ℓ₁` regularization and half-squared loss.
* `Papers.arxiv_2205_01457.nonvacuity_quadraticSaddle_logistic_fin2`: two-dimensional joint
  witness for `posDef_and_strictConvexOn_of_lipschitz_step_bound` and
  `quadPrimalSol_unique_minimizer_of_isMaxOn_quadDualReal` on a non-diagonal indefinite symmetric
  matrix with `Real.softplus` loss and non-convex unregularized objective.

## Source correspondence

* Theorem 1 (`thm:strong_duality`, `proxpt.tex:261-271`):
  `exists_thm1_strongDuality_unattained_counterexample`.
* Unregularized `a = 0` claim (`proxpt.tex:321-326`): `exists_cvxLin_zero_vector_counterexample`.
* Regularized dual attainment (`proxpt.tex:566`): `exists_regCvxLin_unattained_counterexample`.
* Mini-batch dual attainment (`proxpt.tex:852`): `exists_miniBatch_unattained_counterexample`.
* Lemma 6 (`lem:convex_q`(ii), `proxpt.tex:1060`): `exists_lemma6_max_step_bound_counterexample`.
* Lemma 7 (`lem:saddle_pnt_minmax`, `proxpt.tex:1113`): `exists_lemma7_min_slice_counterexample`.
* Lemma 8 (`lem:saddle_pnt_exist`, `proxpt.tex:1126-1131`):
  `exists_lemma8_empty_sublevel_counterexample`.
* Section 5.2 strict concavity claim (`proxpt.tex:1159`):
  `exists_quadDualReal_not_strictConcave_counterexample`.
* Lemma 9 (`lem:inv_mat_derivative`, `proxpt.tex:1173`): `exists_lemma9_minus_sign_counterexample`.

## Formalization Notes

Documents concrete genuine-carrier counterexamples under all standing and local assumptions for the
statement discrepancies in `arXiv:2205.01457v1` (repaired in `ConvexDuality`, `RegularizedProx`,
`MiniBatchProx`, and `QuadraticSaddle`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01457

open Filter Set Topology
open scoped Matrix NNReal RealInnerProductSpace

/-! ### Private Euclidean and matrix evaluation helpers -/

section Helpers

private lemma fin1_norm_sq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp

private lemma fin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp

private lemma fin1_inner (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫ = x 0 * y 0 := by
  simp [PiLp.inner_apply, mul_comm]

private lemma fin2_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma setOf_fenchelConjugate_absLoss_ne_top :
    {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (absLoss z : EReal)) s ≠ ⊤} =
      Set.Icc (-1 : ℝ) 1 := by
  ext s
  rw [mem_ofPred_eq, fenchelConjugate_absLoss, not_iff_comm, TauCeti.erealIndicator_eq_top_iff]

private lemma setOf_fenchelConjugate_softplus_ne_top :
    {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (Real.softplus z : EReal)) s ≠ ⊤} =
      Set.Icc (0 : ℝ) 1 := by
  ext s
  rw [mem_ofPred_eq, fenchelConjugate_softplus]
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · rw [TauCeti.erealIndicator_of_mem hs, add_zero]
    exact ⟨fun _ ↦ hs, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [TauCeti.erealIndicator_of_notMem hs, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    simp [hs]

private def parabolicLinear (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  if (x 0) ^ 2 ≤ x 1 then (x 0 : EReal) else ⊤

private lemma parabolicLinear_ne_bot (x : EuclideanSpace ℝ (Fin 2)) :
    parabolicLinear x ≠ ⊥ := by
  dsimp only [parabolicLinear]; split_ifs <;> simp

private lemma parabolicLinear_isProper : TauCeti.IsProper parabolicLinear :=
  TauCeti.isProper_iff.mpr ⟨parabolicLinear_ne_bot, 0, by simp [parabolicLinear]⟩

private lemma convex_epigraph_parabolicLinear :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | parabolicLinear p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a₁ a₂ ha₁ ha₂ hsum
  simp only [mem_ofPred_eq, parabolicLinear] at hp hq ⊢
  have hp' : (p.1 0) ^ 2 ≤ p.1 1 ∧ p.1 0 ≤ p.2 := by
    by_cases h : (p.1 0) ^ 2 ≤ p.1 1
    · simp only [h, ↓reduceIte, EReal.coe_le_coe_iff] at hp; exact ⟨h, hp⟩
    · simp only [h, ↓reduceIte] at hp; exact absurd hp (not_le.mpr (EReal.coe_lt_top _))
  have hq' : (q.1 0) ^ 2 ≤ q.1 1 ∧ q.1 0 ≤ q.2 := by
    by_cases h : (q.1 0) ^ 2 ≤ q.1 1
    · simp only [h, ↓reduceIte, EReal.coe_le_coe_iff] at hq; exact ⟨h, hq⟩
    · simp only [h, ↓reduceIte] at hq; exact absurd hq (not_le.mpr (EReal.coe_lt_top _))
  have hcomb : (a₁ * p.1 0 + a₂ * q.1 0) ^ 2 ≤ a₁ * p.1 1 + a₂ * q.1 1 := by
    have hsq : a₁ * (p.1 0) ^ 2 + a₂ * (q.1 0) ^ 2 - (a₁ * p.1 0 + a₂ * q.1 0) ^ 2 =
        a₁ * a₂ * (p.1 0 - q.1 0) ^ 2 := by
      have hid : a₁ = 1 - a₂ := by linarith
      rw [hid]; ring
    nlinarith [mul_nonneg (mul_nonneg ha₁ ha₂) (sq_nonneg (p.1 0 - q.1 0)), hp'.1, hq'.1]
  change (if ((a₁ • p + a₂ • q).1 0) ^ 2 ≤ (a₁ • p + a₂ • q).1 1 then
      ((a₁ • p + a₂ • q).1 0 : EReal) else ⊤) ≤ ((a₁ • p + a₂ • q).2 : EReal)
  split_ifs with hbad
  · rw [EReal.coe_le_coe_iff]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    nlinarith [hp'.2, hq'.2]
  · simp only [Prod.smul_fst, Prod.fst_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hbad
    exact absurd hcomb hbad

private lemma lsc_parabolicLinear : LowerSemicontinuous parabolicLinear := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro t
  induction t using EReal.rec with
  | bot =>
    have hset : parabolicLinear ⁻¹' Set.Ioi ⊥ = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ bot_lt_iff_ne_bot.mpr (parabolicLinear_ne_bot x)
    rw [hset]; exact isOpen_univ
  | coe r =>
    have hset : parabolicLinear ⁻¹' Set.Ioi (r : EReal) =
        {x : EuclideanSpace ℝ (Fin 2) | x 1 < (x 0) ^ 2} ∪
          {x : EuclideanSpace ℝ (Fin 2) | r < x 0} := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, mem_ofPred_eq,
        parabolicLinear]
      by_cases h : (x 0) ^ 2 ≤ x 1
      · simp only [h, ↓reduceIte, EReal.coe_lt_coe_iff]
        exact ⟨fun hr ↦ Or.inr hr, fun hor ↦ hor.elim (fun hlt ↦ absurd h (not_le.mpr hlt)) id⟩
      · simp only [h, ↓reduceIte]; exact ⟨fun _ ↦ Or.inl (not_le.mp h), fun _ ↦ EReal.coe_lt_top _⟩
    have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      (continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)
    have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      (continuous_apply (1 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)
    rw [hset]
    exact (isOpen_lt hc1 (hc0.pow 2)).union (isOpen_lt continuous_const hc0)
  | top =>
    have hset : parabolicLinear ⁻¹' Set.Ioi ⊤ = ∅ := by
      ext x
      exact ⟨fun hx ↦ not_top_lt (Set.mem_Ioi.mp (Set.mem_preimage.mp hx)), False.elim⟩
    rw [hset]; exact isOpen_empty

private def negSqrtEreal (z : ℝ) : EReal :=
  if 0 ≤ z then ((-Real.sqrt z : ℝ) : EReal) else ⊤

private lemma negSqrtEreal_ne_bot (z : ℝ) : negSqrtEreal z ≠ ⊥ := by
  dsimp only [negSqrtEreal]; split_ifs <;> simp

private lemma isProper_negSqrtEreal : TauCeti.IsProper negSqrtEreal :=
  TauCeti.isProper_iff.mpr ⟨negSqrtEreal_ne_bot, 0, by simp [negSqrtEreal]⟩

private lemma convex_epigraph_negSqrtEreal :
    Convex ℝ {p : ℝ × ℝ | negSqrtEreal p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a₁ a₂ ha₁ ha₂ hsum
  simp only [mem_ofPred_eq, negSqrtEreal] at hp hq ⊢
  have hp' : 0 ≤ p.1 ∧ -Real.sqrt p.1 ≤ p.2 := by
    by_cases h : 0 ≤ p.1
    · simp only [h, ↓reduceIte, EReal.coe_le_coe_iff] at hp; exact ⟨h, hp⟩
    · simp only [h, ↓reduceIte] at hp; exact absurd hp (not_le.mpr (EReal.coe_lt_top _))
  have hq' : 0 ≤ q.1 ∧ -Real.sqrt q.1 ≤ q.2 := by
    by_cases h : 0 ≤ q.1
    · simp only [h, ↓reduceIte, EReal.coe_le_coe_iff] at hq; exact ⟨h, hq⟩
    · simp only [h, ↓reduceIte] at hq; exact absurd hq (not_le.mpr (EReal.coe_lt_top _))
  have hnn : 0 ≤ a₁ * p.1 + a₂ * q.1 := add_nonneg (mul_nonneg ha₁ hp'.1) (mul_nonneg ha₂ hq'.1)
  have hsqrt : a₁ * Real.sqrt p.1 + a₂ * Real.sqrt q.1 ≤ Real.sqrt (a₁ * p.1 + a₂ * q.1) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hdiff : (a₁ * p.1 + a₂ * q.1) - (a₁ * Real.sqrt p.1 + a₂ * Real.sqrt q.1) ^ 2 =
        a₁ * a₂ * (Real.sqrt p.1 - Real.sqrt q.1) ^ 2 := by
      have hid : a₁ = 1 - a₂ := by linarith
      calc (a₁ * p.1 + a₂ * q.1) - (a₁ * Real.sqrt p.1 + a₂ * Real.sqrt q.1) ^ 2
          = a₁ * (Real.sqrt p.1) ^ 2 + a₂ * (Real.sqrt q.1) ^ 2 -
              (a₁ * Real.sqrt p.1 + a₂ * Real.sqrt q.1) ^ 2 := by
            rw [Real.sq_sqrt hp'.1, Real.sq_sqrt hq'.1]
        _ = a₁ * a₂ * (Real.sqrt p.1 - Real.sqrt q.1) ^ 2 := by rw [hid]; ring
    linarith [mul_nonneg (mul_nonneg ha₁ ha₂) (sq_nonneg (Real.sqrt p.1 - Real.sqrt q.1))]
  change (if 0 ≤ (a₁ • p + a₂ • q).1 then
      ((-Real.sqrt (a₁ • p + a₂ • q).1 : ℝ) : EReal) else ⊤) ≤ ((a₁ • p + a₂ • q).2 : EReal)
  split_ifs with hbad
  · rw [EReal.coe_le_coe_iff]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hbad ⊢
    nlinarith [mul_le_mul_of_nonneg_left hp'.2 ha₁, mul_le_mul_of_nonneg_left hq'.2 ha₂]
  · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hbad
    exact absurd hnn hbad

private lemma lsc_negSqrtEreal : LowerSemicontinuous negSqrtEreal := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro t
  induction t using EReal.rec with
  | bot =>
    have hset : negSqrtEreal ⁻¹' Set.Ioi ⊥ = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun z ↦ bot_lt_iff_ne_bot.mpr (negSqrtEreal_ne_bot z)
    rw [hset]; exact isOpen_univ
  | coe r =>
    have hset : negSqrtEreal ⁻¹' Set.Ioi (r : EReal) =
        {z : ℝ | z < 0} ∪ {z : ℝ | r < -Real.sqrt z} := by
      ext z; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, mem_ofPred_eq, negSqrtEreal]
      by_cases h : 0 ≤ z
      · simp only [h, ↓reduceIte, EReal.coe_lt_coe_iff]
        exact ⟨fun hr ↦ Or.inr hr, fun hor ↦ hor.elim (fun hlt ↦ absurd h (not_le.mpr hlt)) id⟩
      · simp only [h, ↓reduceIte]; exact ⟨fun _ ↦ Or.inl (not_le.mp h), fun _ ↦ EReal.coe_lt_top _⟩
    rw [hset]
    exact isOpen_Iio.union (isOpen_Ioi.preimage Real.continuous_sqrt.neg)
  | top =>
    have hset : negSqrtEreal ⁻¹' Set.Ioi ⊤ = ∅ := by
      ext z
      exact ⟨fun hz ↦ not_top_lt (Set.mem_Ioi.mp (Set.mem_preimage.mp hz)), False.elim⟩
    rw [hset]; exact isOpen_empty

private lemma fenchelConjugate_negSqrtEreal_of_neg {u : ℝ} (hu : u < 0) :
    TauCeti.fenchelConjugate (innerₗ ℝ) negSqrtEreal u = ((-1 / (4 * u) : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun z ↦ ?_) ?_
  · rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    by_cases hz : 0 ≤ z
    · simp only [negSqrtEreal, hz, ↓reduceIte]
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hdiff : -1 / (4 * u) - (u * z - -Real.sqrt z) =
          (2 * u * Real.sqrt z + 1) ^ 2 / (-4 * u) := by
        have h4u : 4 * u ≠ 0 := by linarith
        calc -1 / (4 * u) - (u * z - -Real.sqrt z)
            = -1 / (4 * u) - (u * Real.sqrt z ^ 2 - -Real.sqrt z) := by rw [Real.sq_sqrt hz]
          _ = (2 * u * Real.sqrt z + 1) ^ 2 / (-4 * u) := by field_simp [hu.ne, h4u]; ring
      have hnonneg : 0 ≤ (2 * u * Real.sqrt z + 1) ^ 2 / (-4 * u) :=
        div_nonneg (sq_nonneg _) (by linarith)
      linarith
    · simp only [negSqrtEreal, hz, ↓reduceIte, EReal.sub_top]
      exact bot_le
  · have hz_pos : 0 ≤ 1 / (4 * u ^ 2) := by positivity
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) negSqrtEreal (1 / (4 * u ^ 2)) u
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hsub
    refine le_trans ?_ hsub
    simp only [negSqrtEreal, hz_pos, ↓reduceIte]
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsqrt : Real.sqrt (1 / (4 * u ^ 2)) = 1 / (-2 * u) := by
      have hid : 1 / (4 * u ^ 2) = (1 / (-2 * u)) ^ 2 := by field_simp [hu.ne]; ring
      rw [hid, Real.sqrt_sq (div_nonneg (by norm_num) (by linarith))]
    rw [hsqrt]
    have heq : u * (1 / (4 * u ^ 2)) - -(1 / (-2 * u)) = -1 / (4 * u) := by
      field_simp [hu.ne]; ring
    linarith

private lemma fenchelConjugate_negSqrtEreal_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    TauCeti.fenchelConjugate (innerₗ ℝ) negSqrtEreal u = ⊤ := by
  rw [← top_le_iff]
  have hle (r : ℝ) : (r : EReal) ≤ TauCeti.fenchelConjugate (innerₗ ℝ) negSqrtEreal u := by
    let t := max 0 r
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) negSqrtEreal (t ^ 2) u
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hsub
    simp only [negSqrtEreal, sq_nonneg t, ↓reduceIte] at hsub
    rw [Real.sqrt_sq (le_max_left 0 r), ← EReal.coe_sub] at hsub
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hsub
    have ht_nonneg : 0 ≤ t := le_max_left 0 r
    nlinarith [le_max_right (0 : ℝ) r, mul_nonneg hu (sq_nonneg t)]
  generalize TauCeti.fenchelConjugate (innerₗ ℝ) negSqrtEreal u = w at hle ⊢
  induction w using EReal.rec with
  | bot => exact absurd (hle 0) (by simp)
  | coe a => have h1 := hle (a + 1); norm_cast at h1; linarith
  | top => exact le_rfl

private lemma coe_mul_ne_bot_of_nonneg {c : ℝ} (hc : 0 ≤ c) {z : EReal} (hz : z ≠ ⊥) :
    ((c : ℝ) : EReal) * z ≠ ⊥ :=
  (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _), Or.inr hz,
    Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.mpr hc)⟩

end Helpers

/-! ### Part A: Counterexamples for source statement discrepancies -/

section ErrataCounterexamples

/-- There exist a diagonal `2 × 2` symmetric matrix `A = Matrix.diagonal ![-2, 1]` with nonzero
eigenvalues, vectors `b, xₜ : EuclideanSpace ℝ (Fin 2)`, scalar `c`, Lipschitz constant `L = 1` for
`absLoss`, and step size `η = 3 / 4 > 0` satisfying
`η < sup_i (1 / (L * |λ_i|))`, together with `s = 1` in the conjugate effective domain of
`absLoss`, such that `s • A + η⁻¹ • 1` is not positive semidefinite and
`x ↦ quadSaddleReal (fun z ↦ (absLoss z : EReal)) A b xₜ c η x s` is not convex on `Set.univ`. -/
theorem exists_lemma6_max_step_bound_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian)
      (b xₜ : EuclideanSpace ℝ (Fin 2)) (c L η : ℝ),
      ConvexOn ℝ Set.univ absLoss ∧
      (∀ w z : ℝ, |absLoss w - absLoss z| ≤ L * |w - z|) ∧
      0 < L ∧ 0 < η ∧
      (∀ i : Fin 2, hA.eigenvalues i ≠ 0) ∧
      (∃ i : Fin 2, η < 1 / (L * |hA.eigenvalues i|)) ∧
      η < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ 1 / (L * |hA.eigenvalues i|)) ∧
      ∃ s ∈ {s : ℝ |
          TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (absLoss z : EReal)) s ≠ ⊤},
        ¬ (s • A + η⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
        ¬ ConvexOn ℝ Set.univ
          (fun x ↦ quadSaddleReal (fun z ↦ (absLoss z : EReal)) A b xₜ c η x s) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2, 1]
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  let v := hA.eigenvectorBasis
  have hv_eq0 (i : Fin 2) : -2 * (v i 0) = hA.eigenvalues i * (v i 0) := by
    have h0 := congrFun (hA.mulVec_eigenvectorBasis i) 0
    simpa [A, Matrix.mulVec_diagonal] using h0
  have hv_eq1 (i : Fin 2) : v i 1 = hA.eigenvalues i * (v i 1) := by
    have h1 := congrFun (hA.mulVec_eigenvectorBasis i) 1
    simpa [A, Matrix.mulVec_diagonal] using h1
  have heig_ne : ∀ i : Fin 2, hA.eigenvalues i ≠ 0 := fun i h0 ↦ by
    have hn : ‖v i‖ ^ 2 = 1 := by rw [v.orthonormal.1 i]; norm_num
    rw [fin2_norm_sq] at hn
    have hv0 : v i 0 = 0 := by have := hv_eq0 i; rw [h0] at this; linarith
    have hv1 : v i 1 = 0 := by have := hv_eq1 i; rw [h0] at this; linarith
    rw [hv0, hv1] at hn; norm_num at hn
  have hex_eig1 : ∃ i : Fin 2, hA.eigenvalues i = 1 := by
    by_contra! hne1
    have hv1_zero : ∀ i : Fin 2, v i 1 = 0 := fun i ↦ by
      by_contra hv1_ne
      exact hne1 i (mul_right_cancel₀ hv1_ne ((hv_eq1 i).symm.trans (one_mul _).symm))
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hrepr := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (v.sum_repr' e₁)
    simp [Fin.sum_univ_two, hv1_zero, e₁] at hrepr
  obtain ⟨i₁, hi₁⟩ := hex_eig1
  have hex_step : ∃ i : Fin 2, (3 / 4 : ℝ) < 1 / ((1 : ℝ) * |hA.eigenvalues i|) :=
    ⟨i₁, by rw [hi₁]; norm_num⟩
  have hsup_step : (3 / 4 : ℝ) <
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ 1 / ((1 : ℝ) * |hA.eigenvalues i|)) :=
    (Finset.lt_sup'_iff Finset.univ_nonempty).mpr ⟨i₁, Finset.mem_univ i₁, by rw [hi₁]; norm_num⟩
  refine ⟨A, hA, 0, 0, 0, 1, 3 / 4, convexOn_absLoss,
    fun w z ↦ by simpa using abs_absLoss_sub_le w z, by norm_num, by norm_num,
    heig_ne, hex_step, hsup_step, 1, ?_, ?_, ?_⟩
  · rw [setOf_fenchelConjugate_absLoss_ne_top]
    exact ⟨by norm_num, by norm_num⟩
  · intro hpsd
    have hdot := hpsd.dotProduct_mulVec_nonneg ![1, 0]
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hdot
    linarith
  · intro hcvx
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hmid := @hcvx.2 e₀ (mem_univ e₀) (-e₀) (mem_univ (-e₀))
      (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hcomb : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • (-e₀) = 0 := by
      ext j; fin_cases j <;> simp [e₀]
    rw [hcomb] at hmid
    have hAe₀ : ⟪e₀, A.toEuclideanLin e₀⟫ = -2 := by
      simp [fin2_inner, e₀, A, Matrix.toLpLin_apply]
    have hAne₀ : ⟪-e₀, A.toEuclideanLin (-e₀)⟫ = -2 := by
      rw [map_neg, inner_neg_left, inner_neg_right, neg_neg, hAe₀]
    have hne₀ : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
    simp only [smul_eq_mul, quadSaddleReal_apply, quadForm_apply, inner_zero_left, inner_zero_right,
      map_zero, sub_zero, norm_zero, norm_neg, hAe₀, hAne₀, hne₀] at hmid
    linarith

/-- There exist `A = 0` on `Fin 1`, vectors `b = EuclideanSpace.single 0 1` and
`xₜ = EuclideanSpace.single 0 2`, scalars `c = 0` and `η = 1 > 0`, primal point
`xStar = EuclideanSpace.single 0 1`, and dual point `sStar = 1` in the conjugate effective domain
`S` of `absLoss` such that `(xStar, sStar)` is a saddle point of `quadSaddleReal` on
`Set.univ ×ˢ S`, yet `Q xStar sStar ≠ ⨅ s ∈ S, Q xStar s` and `sStar` does not minimize
`s ↦ Q xStar s` on `S`. -/
theorem exists_lemma7_min_slice_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (b xₜ : EuclideanSpace ℝ (Fin 1))
      (c η : ℝ) (xStar : EuclideanSpace ℝ (Fin 1)) (sStar : ℝ),
      A.IsHermitian ∧ 0 < η ∧
      let hE : ℝ → EReal := fun z ↦ (absLoss z : EReal)
      let S := {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) hE s ≠ ⊤}
      let Q : EuclideanSpace ℝ (Fin 1) → ℝ → EReal :=
        fun x s ↦ (quadSaddleReal hE A b xₜ c η x s : EReal)
      sStar ∈ S ∧
      IsSaddlePointOn Set.univ S Q xStar sStar ∧
      Q xStar sStar ≠ (⨅ s ∈ S, Q xStar s) ∧
      ¬ IsMinOn (fun s ↦ Q xStar s) S sStar := by
  let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let xₜ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  let xStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let hE : ℝ → EReal := fun z ↦ (absLoss z : EReal)
  have hS : {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) hE s ≠ ⊤} = Set.Icc (-1 : ℝ) 1 :=
    setOf_fenchelConjugate_absLoss_ne_top
  have hval (x : EuclideanSpace ℝ (Fin 1)) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
      quadSaddleReal hE 0 b xₜ 0 1 x s = s * (x 0) + (1 / 2) * (x 0 - 2) ^ 2 := by
    have hconj : (TauCeti.fenchelConjugate (innerₗ ℝ) hE s).toReal = 0 := by
      rw [fenchelConjugate_absLoss, TauCeti.erealIndicator_of_mem hs]; rfl
    rw [quadSaddleReal_apply, quadForm_apply, hconj, fin1_norm_sq]
    simp_rw [fin1_inner]
    simp [b, xₜ]
  have hs1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsn1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨0, b, xₜ, 0, 1, xStar, 1, Matrix.isHermitian_zero, by norm_num, ?_⟩
  dsimp only
  refine ⟨hS ▸ hs1, fun x _ s hs ↦ ?_, ?_, ?_⟩
  · have hs' : s ∈ Set.Icc (-1 : ℝ) 1 := hS ▸ hs
    rw [EReal.coe_le_coe_iff, hval xStar hs', hval x hs1]
    have hxStar0 : xStar 0 = 1 := by simp [xStar]
    rw [hxStar0]
    nlinarith [hs'.2, sq_nonneg (x 0 - 1)]
  · intro heq
    have hle : (⨅ s ∈ {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) hE s ≠ ⊤},
        (quadSaddleReal hE 0 b xₜ 0 1 xStar s : EReal)) ≤
        (quadSaddleReal hE 0 b xₜ 0 1 xStar (-1) : EReal) :=
      iInf₂_le (-1) (hS ▸ hsn1)
    rw [← heq, EReal.coe_le_coe_iff, hval xStar hs1, hval xStar hsn1] at hle
    have hxStar0 : xStar 0 = 1 := by simp [xStar]
    rw [hxStar0] at hle; linarith
  · intro hmin
    have hle := isMinOn_iff.mp hmin (-1) (hS ▸ hsn1)
    rw [EReal.coe_le_coe_iff, hval xStar hs1, hval xStar hsn1] at hle
    have hxStar0 : xStar 0 = 1 := by simp [xStar]
    rw [hxStar0] at hle; linarith

/-- The bivariate function `ω x s = Real.exp (-x 0)` on `EuclideanSpace ℝ (Fin 1) × ℝ` with
`S = Set.Icc 0 1`, `sBar = 0`, and `γ = 0` satisfies nonemptiness, convexity, and compactness of
`S`, closedness and convexity in `x` for each `s ∈ S`, closedness and concavity in `s` on `S` for
each `x`, and compactness of `{x | ω x sBar ≤ γ}` (since that sublevel set is empty), yet its set
of saddle points on `Set.univ ×ˢ S` is empty. -/
theorem exists_lemma8_empty_sublevel_counterexample :
    ∃ (ω : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ) (S : Set ℝ) (sBar γ : ℝ),
      S.Nonempty ∧ Convex ℝ S ∧ IsCompact S ∧
      (∀ s ∈ S, ConvexOn ℝ Set.univ (fun x ↦ ω x s)) ∧
      (∀ s ∈ S, Continuous (fun x ↦ ω x s)) ∧
      (∀ s ∈ S, LowerSemicontinuous (fun x ↦ ω x s)) ∧
      (∀ x, ConcaveOn ℝ S (fun s ↦ ω x s)) ∧
      (∀ x, ContinuousOn (fun s ↦ ω x s) S) ∧
      (∀ x, UpperSemicontinuousOn (fun s ↦ ω x s) S) ∧
      sBar ∈ S ∧ IsCompact {x : EuclideanSpace ℝ (Fin 1) | ω x sBar ≤ γ} ∧
      {p : EuclideanSpace ℝ (Fin 1) × ℝ |
        p.2 ∈ S ∧ IsSaddlePointOn Set.univ S ω p.1 p.2} = ∅ := by
  let ω : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x _ ↦ Real.exp (-x 0)
  let S : Set ℝ := Set.Icc 0 1
  have hcont_x : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-x 0)) :=
    Real.continuous_exp.comp (((continuous_apply (0 : Fin 1)).comp
      (PiLp.continuous_ofLp 2 _)).neg)
  have hconv_x : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-x 0)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hsum ↦ ?_⟩
    have hexp := @convexOn_exp.2 (-x 0) (mem_univ _) (-y 0) (mem_univ _) a b ha hb hsum
    simpa [smul_eq_mul, show -(a * x 0 + b * y 0) = a * (-x 0) + b * (-y 0) by ring] using hexp
  have hsub_empty : {x : EuclideanSpace ℝ (Fin 1) | ω x 0 ≤ 0} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, ω]
    exact Real.exp_pos (-x 0)
  refine ⟨ω, S, 0, 0, ⟨0, left_mem_Icc.mpr zero_le_one⟩, convex_Icc 0 1, isCompact_Icc,
    fun _ _ ↦ hconv_x, fun _ _ ↦ hcont_x, fun _ _ ↦ hcont_x.lowerSemicontinuous,
    fun x ↦ concaveOn_const (Real.exp (-x 0)) (convex_Icc 0 1),
    fun _ ↦ continuousOn_const, fun _ ↦ continuousOn_const.upperSemicontinuousOn,
    left_mem_Icc.mpr zero_le_one, hsub_empty.symm ▸ isCompact_empty, ?_⟩
  ext ⟨xStar, sStar⟩
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hs hsad
  let x' : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (xStar 0 + 1)
  have hle := hsad x' (mem_univ x') sStar hs
  simp only [ω, x', PiLp.single_apply, ite_true, Real.exp_le_exp] at hle
  linarith

/-- On `Fin 1` with `A = 1`, `a = b = EuclideanSpace.single 0 1`, `μ = 1`, and `s₀ = 0`, `A` is
symmetric, `s₀ • A + μ • 1` is invertible, and with `z = (s₀ • A + μ • 1)⁻¹ (a - s₀ • b)`,
`quadInvForm A a b μ` has derivative `(1 / 2) * ⟪z, A z⟫ + ⟪b, z⟫` (equal to `3 / 2`) at `s₀` and
does not have derivative `(1 / 2) * ⟪z, A z⟫ - ⟪b, z⟫` (equal to `-1 / 2`) at `s₀`. -/
theorem exists_lemma9_minus_sign_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (a b : EuclideanSpace ℝ (Fin 1)) (μ s₀ : ℝ),
      A.IsSymm ∧
      IsUnit (s₀ • A + μ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      let z := (s₀ • A + μ • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.toEuclideanLin (a - s₀ • b)
      HasDerivAt (quadInvForm A a b μ) ((1 / 2) * ⟪z, A.toEuclideanLin z⟫ + ⟪b, z⟫) s₀ ∧
      ¬ HasDerivAt (quadInvForm A a b μ) ((1 / 2) * ⟪z, A.toEuclideanLin z⟫ - ⟪b, z⟫) s₀ := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let a : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hA : A.IsSymm := Matrix.isSymm_one
  have hM : (0 : ℝ) • A + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by simp [A]
  have hinv : IsUnit ((0 : ℝ) • A + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    hM.symm ▸ isUnit_one
  have hd := hasDerivAt_quadInvForm hA a a 1 hinv
  refine ⟨A, a, a, 1, 0, hA, hinv, hd, fun hd_minus ↦ ?_⟩
  have heq := hd.unique hd_minus
  set z := ((0 : ℝ) • A + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.toEuclideanLin
    (a - (0 : ℝ) • a)
  have hz : z = a := by
    ext i; fin_cases i; simp [z, a]
  have haz : ⟪a, z⟫ = 1 := by rw [hz, fin1_inner]; simp [a]
  linarith

/-- Concrete `Fin 2` counterexample showing that literal Theorem 1 (`thm:strong_duality`,
`proxpt.tex:261-271`) fails without a relative-interior Slater qualification: with
`f x = if (x 0)^2 ≤ x 1 then (x 0 : EReal) else ⊤`, `A = Matrix.of ![![0, 1]]`, and `b = 0`,
`f` is proper, closed, convex, finite-optimal (`linConstrPrimalVal = 0`), and feasible (`xHat = 0`),
yet `linConstrDualObj f A b s < 0` for every `s` and `linConstrDualObj` attains no maximum. -/
theorem exists_thm1_strongDuality_unattained_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EReal) (A : Matrix (Fin 1) (Fin 2) ℝ)
      (b : EuclideanSpace ℝ (Fin 1)),
      (∀ x, f x ≠ ⊥) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous f ∧
      linConstrPrimalVal f A b ≠ ⊥ ∧
      linConstrPrimalVal f A b ≠ ⊤ ∧
      (∃ xHat, f xHat ≠ ⊤ ∧ A.toEuclideanLin xHat = b) ∧
      (∀ s : EuclideanSpace ℝ (Fin 1), linConstrDualObj f A b s < linConstrPrimalVal f A b) ∧
      ¬ ∃ sStar : EuclideanSpace ℝ (Fin 1), IsMaxOn (linConstrDualObj f A b) Set.univ sStar := by
  let f : EuclideanSpace ℝ (Fin 2) → EReal := parabolicLinear
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
  let b : EuclideanSpace ℝ (Fin 1) := 0
  have hAx (x : EuclideanSpace ℝ (Fin 2)) : A.toEuclideanLin x 0 = x 1 := by
    simp [A, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hinner (s : EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 2)) :
      ⟪s, A.toEuclideanLin x - b⟫ = s 0 * x 1 := by
    rw [sub_zero, fin1_inner, hAx, mul_comm]
  have hfeas0 : f 0 ≠ ⊤ ∧ A.toEuclideanLin 0 = b := by
    refine ⟨by simp [f, parabolicLinear], ?_⟩
    ext i; fin_cases i; simp [b]
  have hpval : linConstrPrimalVal f A b = 0 := by
    refine le_antisymm
      ((linConstrPrimalVal_le hfeas0.2).trans_eq (by simp [f, parabolicLinear]))
      (le_linConstrPrimalVal_iff.mpr fun x hx ↦ ?_)
    have hx1 : x 1 = 0 := by rw [← hAx x, hx]; rfl
    dsimp only [f, parabolicLinear]
    by_cases h : (x 0) ^ 2 ≤ x 1
    · have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (h.trans_eq hx1) (sq_nonneg _))
      split_ifs with hc
      · rw [hx0, EReal.coe_zero]
      · exact absurd h hc
    · simp only [h, ↓reduceIte]; exact le_top
  have hdual_lb {σ : ℝ} (hσ : 0 < σ) :
      ((-1 / (4 * σ) : ℝ) : EReal) ≤ linConstrDualObj f A b (EuclideanSpace.single 0 σ) := by
    refine le_linConstrDualObj_iff.mpr fun x ↦ ?_
    rw [linConstrLagrangian_apply, hinner]
    simp only [PiLp.single_apply, ↓reduceIte]
    dsimp only [f, parabolicLinear]
    by_cases h : (x 0) ^ 2 ≤ x 1
    · simp only [h, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have h4σ : 0 < 4 * σ := by linarith
      rw [div_le_iff₀' h4σ]
      have hsq : 0 ≤ (2 * σ * x 0 + 1) ^ 2 := sq_nonneg _
      have hmul : 4 * σ * (x 0) ^ 2 ≤ 4 * σ * x 1 := mul_le_mul_of_nonneg_left h h4σ.le
      nlinarith
    · simp only [h, ↓reduceIte, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  have hstrict_gap : ∀ s : EuclideanSpace ℝ (Fin 1), linConstrDualObj f A b s < (0 : EReal) := by
    intro s
    rcases le_or_gt (s 0) 0 with hs | hs
    · let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
      have hle := linConstrDualObj_le f A b x s
      rw [linConstrLagrangian_apply, hinner] at hle
      have hx_eq : f x = ((-1 : ℝ) : EReal) := by simp [f, parabolicLinear, x]
      rw [hx_eq, ← EReal.coe_add] at hle
      refine lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr ?_)
      have hx1 : x 1 = 1 := rfl
      rw [hx1, mul_one]; linarith
    · let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / (2 * s 0), 1 / (4 * (s 0) ^ 2)]
      have hle := linConstrDualObj_le f A b x s
      rw [linConstrLagrangian_apply, hinner] at hle
      have hx_cond : (x 0) ^ 2 ≤ x 1 := by
        change (-1 / (2 * s 0)) ^ 2 ≤ 1 / (4 * (s 0) ^ 2)
        field_simp [hs.ne']; ring_nf; exact le_rfl
      have hx_eq : f x = ((-1 / (2 * s 0) : ℝ) : EReal) := by
        simp only [f, parabolicLinear, hx_cond, ↓reduceIte]; rfl
      rw [hx_eq, ← EReal.coe_add] at hle
      refine lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr ?_)
      have hx1 : x 1 = 1 / (4 * (s 0) ^ 2) := rfl
      rw [hx1]
      have hval : -1 / (2 * s 0) + s 0 * (1 / (4 * (s 0) ^ 2)) = -1 / (4 * s 0) := by
        field_simp [hs.ne']; ring
      rw [hval]
      exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
  have hno_max : ¬ ∃ sStar : EuclideanSpace ℝ (Fin 1),
      IsMaxOn (linConstrDualObj f A b) Set.univ sStar := by
    rintro ⟨s, hs_max⟩
    rcases le_or_gt (s 0) 0 with hs | hs
    · let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
      have hle := linConstrDualObj_le f A b x s
      rw [linConstrLagrangian_apply, hinner] at hle
      have hx_eq : f x = ((-1 : ℝ) : EReal) := by simp [f, parabolicLinear, x]
      rw [hx_eq, ← EReal.coe_add] at hle
      have hlt_pt : (-1 + s 0 * x 1 : ℝ) < -1 / 4 := by
        have hx1 : x 1 = 1 := rfl
        rw [hx1, mul_one]; linarith
      have hstrict := hle.trans_lt (EReal.coe_lt_coe_iff.mpr hlt_pt)
      have hdom := hstrict.trans_le
        (le_trans (EReal.coe_le_coe_iff.mpr (by norm_num)) (hdual_lb (by norm_num : (0 : ℝ) < 1)))
      exact not_le.mpr hdom (isMaxOn_univ_iff.mp hs_max _)
    · let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / (2 * s 0), 1 / (4 * (s 0) ^ 2)]
      have hle := linConstrDualObj_le f A b x s
      rw [linConstrLagrangian_apply, hinner] at hle
      have hx_cond : (x 0) ^ 2 ≤ x 1 := by
        change (-1 / (2 * s 0)) ^ 2 ≤ 1 / (4 * (s 0) ^ 2)
        field_simp [hs.ne']; ring_nf; exact le_rfl
      have hx_eq : f x = ((-1 / (2 * s 0) : ℝ) : EReal) := by
        simp only [f, parabolicLinear, hx_cond, ↓reduceIte]; rfl
      rw [hx_eq, ← EReal.coe_add] at hle
      have hx1 : x 1 = 1 / (4 * (s 0) ^ 2) := rfl
      have hval : -1 / (2 * s 0) + s 0 * x 1 = -1 / (4 * s 0) := by
        rw [hx1]; field_simp [hs.ne']; ring
      have hlt_pt : -1 / (4 * s 0) < -1 / (4 * (2 * s 0)) := by
        have hid1 : -1 / (4 * (2 * s 0)) - (-1 / (4 * s 0)) = 1 / (8 * s 0) := by
          field_simp [hs.ne']; ring
        have hpos : 0 < 1 / (8 * s 0) := by positivity
        linarith
      rw [hval] at hle
      have hdom := (hle.trans_lt (EReal.coe_lt_coe_iff.mpr hlt_pt)).trans_le
        (hdual_lb (by linarith : 0 < 2 * s 0))
      exact not_le.mpr hdom (isMaxOn_univ_iff.mp hs_max _)
  refine ⟨f, A, b, parabolicLinear_ne_bot, convex_epigraph_parabolicLinear, lsc_parabolicLinear,
    by rw [hpval]; simp, by rw [hpval]; simp, ⟨0, hfeas0⟩, ?_, hno_max⟩
  intro s; rw [hpval]; exact hstrict_gap s

/-- Concrete `Fin 2` counterexample showing that regularized dual attainment (`proxpt.tex:566`)
can fail when relative-interior qualification is omitted: with `r = parabolicLinear`,
`h = TauCeti.erealIndicator (Set.Iic 0)`, `a = EuclideanSpace.single 1 1`, `xₜ = 0`, `b = 0`, and
`η = 1`, the primal problem is feasible with finite minimum `0`, yet `regCvxLinDual < 0` everywhere
and attains no maximum on `ℝ`. -/
theorem exists_regCvxLin_unattained_counterexample :
    ∃ (h : ℝ → EReal) (r : EuclideanSpace ℝ (Fin 2) → EReal)
      (a xₜ : EuclideanSpace ℝ (Fin 2)) (b η : ℝ),
      TauCeti.IsProper h ∧
      Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous h ∧
      TauCeti.IsProper r ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | r p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous r ∧
      0 < η ∧
      (⨅ x, regCvxLinObj h r a xₜ b η x) ≠ ⊥ ∧
      (⨅ x, regCvxLinObj h r a xₜ b η x) ≠ ⊤ ∧
      (∃ xHat, r xHat ≠ ⊤ ∧ h (⟪a, xHat⟫ + b) ≠ ⊤) ∧
      (∀ s : ℝ, regCvxLinDual h r a xₜ b η s < ⨅ x, regCvxLinObj h r a xₜ b η x) ∧
      ¬ ∃ sStar : ℝ, IsMaxOn (regCvxLinDual h r a xₜ b η) Set.univ sStar := by
  let h : ℝ → EReal := TauCeti.erealIndicator (Set.Iic (0 : ℝ))
  let r : EuclideanSpace ℝ (Fin 2) → EReal := parabolicLinear
  let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let xₜ : EuclideanSpace ℝ (Fin 2) := 0
  let b : ℝ := 0
  let η : ℝ := 1
  have hh_prop : TauCeti.IsProper h :=
    TauCeti.isProper_erealIndicator_iff.mpr ⟨0, Set.mem_Iic.mpr le_rfl⟩
  have hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)} :=
    TauCeti.convex_epigraph_erealIndicator_iff.mpr (convex_Iic (0 : ℝ))
  have hh_lsc : LowerSemicontinuous h :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr isClosed_Iic
  have hax (x : EuclideanSpace ℝ (Fin 2)) : ⟪a, x⟫ = x 1 := by
    rw [fin2_inner]; simp [a]
  have hpval : (⨅ x, regCvxLinObj h r a xₜ b η x) = 0 := by
    refine le_antisymm
      ((iInf_le _ 0).trans_eq (by simp [regCvxLinObj_apply, h, r, parabolicLinear, xₜ, a, b]))
      (le_iInf_iff.mpr fun x ↦ ?_)
    rw [regCvxLinObj_apply, hax, sub_zero, add_zero]
    by_cases hx1 : x 1 ≤ 0
    · dsimp only [h]
      rw [TauCeti.erealIndicator_of_mem hx1, zero_add]
      by_cases hx0 : (x 0) ^ 2 ≤ x 1
      · have hx0z : x 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (hx0.trans hx1) (sq_nonneg _))
        have hx1z : x 1 = 0 := le_antisymm hx1 (hx0.trans' (sq_nonneg _))
        simp [r, parabolicLinear, hx0z, hx1z, fin2_norm_sq]
      · rw [show r x = ⊤ by simp [r, parabolicLinear, hx0],
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
    · dsimp only [h]
      rw [TauCeti.erealIndicator_of_notMem (by simpa using hx1),
        EReal.top_add_of_ne_bot (parabolicLinear_ne_bot x),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hconj_nonneg {s : ℝ} (hs : 0 ≤ s) : TauCeti.fenchelConjugate (innerₗ ℝ) h s = 0 := by
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun z ↦ ?_) ?_
    · rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
      dsimp only [h]
      by_cases hz : z ≤ 0
      · rw [TauCeti.erealIndicator_of_mem hz, sub_zero, EReal.coe_nonpos]
        exact mul_nonpos_of_nonneg_of_nonpos hs hz
      · rw [TauCeti.erealIndicator_of_notMem hz, EReal.sub_top]; exact bot_le
    · have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) h 0 s
      simpa [h, TauCeti.erealIndicator_of_mem (Set.mem_Iic.mpr le_rfl)] using h0
  have hconj_neg {s : ℝ} (hs : s < 0) : TauCeti.fenchelConjugate (innerₗ ℝ) h s = ⊤ := by
    rw [← top_le_iff]
    have hle (t : ℝ) : (t : EReal) ≤ TauCeti.fenchelConjugate (innerₗ ℝ) h s := by
      let z := min 0 (t / s)
      have hz : z ≤ 0 := min_le_left _ _
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) h z s
      dsimp only [h] at hsub
      rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
        TauCeti.erealIndicator_of_mem hz, sub_zero] at hsub
      refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hsub
      nlinarith [min_le_right 0 (t / s), mul_div_cancel₀ t hs.ne]
    generalize TauCeti.fenchelConjugate (innerₗ ℝ) h s = w at hle ⊢
    induction w using EReal.rec with
    | bot => exact absurd (hle 0) (by simp)
    | coe v => have h1 := hle (v + 1); norm_cast at h1; linarith
    | top => exact le_rfl
  have hdual_lb {s : ℝ} (hs : 0 ≤ s) :
      ((-1 / (4 * s + 2) : ℝ) : EReal) ≤ regCvxLinDual h r a xₜ b η s := by
    rw [← iInf_regCvxLinLagrangian_eq_regCvxLinDual h parabolicLinear_isProper
      convex_epigraph_parabolicLinear lsc_parabolicLinear a xₜ b zero_lt_one s]
    refine le_iInf_iff.mpr fun x ↦ le_iInf_iff.mpr fun z ↦ ?_
    rw [regCvxLinLagrangian_apply, hax, sub_zero, add_zero]
    dsimp only [h]
    by_cases hz : z ≤ 0
    · rw [TauCeti.erealIndicator_of_mem hz, zero_add]
      by_cases hx : (x 0) ^ 2 ≤ x 1
      · have hrx : parabolicLinear x = (x 0 : EReal) := by simp [parabolicLinear, hx]
        rw [hrx, ← EReal.coe_add, EReal.coe_le_coe_iff, fin2_norm_sq]
        have hpos : 0 < 4 * s + 2 := by linarith
        rw [div_le_iff₀' hpos]
        have hsq : 0 ≤ ((2 * s + 1) * x 0 + 1) ^ 2 := sq_nonneg _
        have hsz : 0 ≤ -s * z := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hs) hz
        have h1 : x 0 + (2 * s + 1) / 2 * (x 0) ^ 2 ≤
            x 0 + 1 / (2 * 1) * ((x 0) ^ 2 + (x 1) ^ 2) + s * (x 1 - z) := by
          have hsx : s * (x 0) ^ 2 ≤ s * x 1 := mul_le_mul_of_nonneg_left hx hs
          linarith [sq_nonneg (x 1)]
        have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
        have hid : (4 * s + 2) * (x 0 + (2 * s + 1) / 2 * (x 0) ^ 2) + 1 =
            ((2 * s + 1) * x 0 + 1) ^ 2 := by ring
        linarith
      · have hrx : parabolicLinear x = ⊤ := by simp [parabolicLinear, hx]
        rw [hrx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    · rw [TauCeti.erealIndicator_of_notMem hz, EReal.top_add_of_ne_bot (parabolicLinear_ne_bot x),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hdual_ub {s : ℝ} (hs : 0 ≤ s) :
      regCvxLinDual h r a xₜ b η s ≤ ((-(s + 2) / (2 * s + 3) ^ 2 : ℝ) : EReal) := by
    rw [← iInf_regCvxLinLagrangian_eq_regCvxLinDual h parabolicLinear_isProper
      convex_epigraph_parabolicLinear lsc_parabolicLinear a xₜ b zero_lt_one s]
    let u : ℝ := (2 * s + 3)⁻¹
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-u, u ^ 2]
    refine (iInf₂_le x 0).trans ?_
    dsimp only [h]
    rw [regCvxLinLagrangian_apply, hax, sub_zero, add_zero, sub_zero,
      TauCeti.erealIndicator_of_mem (Set.mem_Iic.mpr le_rfl), zero_add]
    have hx_cond : (x 0) ^ 2 ≤ x 1 := by change (-u) ^ 2 ≤ u ^ 2; ring_nf; exact le_rfl
    have hrx : parabolicLinear x = ((-u : ℝ) : EReal) := by
      simp only [parabolicLinear, hx_cond, ↓reduceIte]; rfl
    rw [hrx, ← EReal.coe_add, EReal.coe_le_coe_iff, fin2_norm_sq]
    have hx0 : x 0 = -u := rfl
    have hx1 : x 1 = u ^ 2 := rfl
    rw [hx0, hx1]
    have hu_pos : 0 < u := inv_pos.mpr (by linarith)
    have hu_le1 : u ≤ 1 := (inv_le_one_of_one_le₀ (by linarith)).trans_eq rfl
    have hpow : u ^ 4 ≤ u ^ 2 := by
      have : u ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg u]
    have hcalc : -u + (1 / (2 * 1)) * ((-u) ^ 2 + (u ^ 2) ^ 2) + s * u ^ 2 ≤
        -u + (s + 1) * u ^ 2 := by linarith
    have hid : -u + (s + 1) * u ^ 2 = -(s + 2) / (2 * s + 3) ^ 2 := by
      dsimp only [u]
      have h2s3 : 2 * s + 3 ≠ 0 := by linarith
      field_simp [h2s3]; ring
    linarith
  have hneg_lt_zero (s : ℝ) : regCvxLinDual h r a xₜ b η s < 0 := by
    rcases lt_or_ge s 0 with hs | hs
    · rw [regCvxLinDual_apply, hconj_neg hs, EReal.sub_top]; exact EReal.bot_lt_coe 0
    · refine lt_of_le_of_lt (hdual_ub hs) (EReal.coe_lt_coe_iff.mpr ?_)
      exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (by linarith))
  have hno_max : ¬ ∃ sStar : ℝ, IsMaxOn (regCvxLinDual h r a xₜ b η) Set.univ sStar := by
    rintro ⟨s, hs_max⟩
    rcases lt_or_ge s 0 with hs | hs
    · have hbot : regCvxLinDual h r a xₜ b η s = ⊥ := by
        rw [regCvxLinDual_apply, hconj_neg hs, EReal.sub_top]
      have hlt : regCvxLinDual h r a xₜ b η s < regCvxLinDual h r a xₜ b η 0 := by
        rw [hbot]; exact (EReal.bot_lt_coe _).trans_le (hdual_lb le_rfl)
      exact not_le.mpr hlt (isMaxOn_univ_iff.mp hs_max 0)
    · let s' : ℝ := (2 * s + 3) ^ 2
      have hs' : 0 ≤ s' := sq_nonneg _
      have hlt_real : -(s + 2) / (2 * s + 3) ^ 2 < -1 / (4 * s' + 2) := by
        have h1 : (1 : ℝ) < s + 2 := by linarith
        have hden : 0 < (2 * s + 3) ^ 2 := sq_pos_of_pos (by linarith)
        have hden' : (2 * s + 3) ^ 2 < 4 * s' + 2 := by dsimp only [s']; linarith
        have h1_lt : 1 / (4 * s' + 2) < 1 / (2 * s + 3) ^ 2 :=
          one_div_lt_one_div_of_lt hden hden'
        have h2_le : 1 / (2 * s + 3) ^ 2 ≤ (s + 2) / (2 * s + 3) ^ 2 :=
          div_le_div_of_nonneg_right h1.le hden.le
        rw [neg_div, neg_div, neg_lt_neg_iff]
        exact h1_lt.trans_le h2_le
      have hlt : regCvxLinDual h r a xₜ b η s < regCvxLinDual h r a xₜ b η s' :=
        (hdual_ub hs).trans_lt ((EReal.coe_lt_coe_iff.mpr hlt_real).trans_le (hdual_lb hs'))
      exact not_le.mpr hlt (isMaxOn_univ_iff.mp hs_max s')
  refine ⟨h, r, a, xₜ, b, η, hh_prop, hh_conv, hh_lsc, parabolicLinear_isProper,
    convex_epigraph_parabolicLinear, lsc_parabolicLinear, zero_lt_one,
    by rw [hpval]; simp, by rw [hpval]; simp,
    ⟨0, by simp [r, parabolicLinear], by
      dsimp only [h, b]
      rw [inner_zero_right, zero_add, TauCeti.erealIndicator_of_mem (Set.mem_Iic.mpr le_rfl)]
      exact EReal.zero_ne_top⟩,
    fun s ↦ by rw [hpval]; exact hneg_lt_zero s, hno_max⟩

/-- Concrete `2 × 1` counterexample showing that mini-batch dual attainment (`proxpt.tex:852`)
can fail without a relative-interior Slater qualification: with
`h z = if 0 ≤ z then (-Real.sqrt z : EReal) else ⊤`, `A = Matrix.of ![![1], ![-1]]`, `b = 0`,
`xₜ = 0`, and `η = 1`, the primal objective is feasible at `x = 0` with finite minimum `0`, yet
`miniBatchDual h A xₜ b η s < 0` for all `s` and `miniBatchDual` attains no maximum. -/
theorem exists_miniBatch_unattained_counterexample :
    ∃ (h : ℝ → EReal) (A : Matrix (Fin 2) (Fin 1) ℝ)
      (xₜ : EuclideanSpace ℝ (Fin 1)) (b : EuclideanSpace ℝ (Fin 2)) (η : ℝ),
      TauCeti.IsProper h ∧
      Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous h ∧
      0 < η ∧
      (⨅ x, (miniBatchLoss h A b x + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal))) ≠ ⊥ ∧
      (⨅ x, (miniBatchLoss h A b x + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal))) ≠ ⊤ ∧
      (∃ xHat, ∀ i : Fin 2, h (A.toEuclideanLin xHat i + b i) ≠ ⊤) ∧
      (∀ s : EuclideanSpace ℝ (Fin 2),
        miniBatchDual h A xₜ b η s <
          ⨅ x, (miniBatchLoss h A b x + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal))) ∧
      ¬ ∃ sStar : EuclideanSpace ℝ (Fin 2), IsMaxOn (miniBatchDual h A xₜ b η) Set.univ sStar := by
  let h : ℝ → EReal := negSqrtEreal
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
  let xₜ : EuclideanSpace ℝ (Fin 1) := 0
  let b : EuclideanSpace ℝ (Fin 2) := 0
  let η : ℝ := 1
  have hAx0 (x : EuclideanSpace ℝ (Fin 1)) : A.toEuclideanLin x 0 = x 0 := by
    simp [A, Matrix.toLpLin_apply, dotProduct]
  have hAx1 (x : EuclideanSpace ℝ (Fin 1)) : A.toEuclideanLin x 1 = -(x 0) := by
    simp [A, Matrix.toLpLin_apply, dotProduct]
  have hATs (s : EuclideanSpace ℝ (Fin 2)) : ‖Aᵀ.toEuclideanLin s‖ ^ 2 = (s 0 - s 1) ^ 2 := by
    rw [fin1_norm_sq]
    have h0 : Aᵀ.toEuclideanLin s 0 = s 0 - s 1 := by
      simp [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [h0]
  have hpval :
      (⨅ x, (miniBatchLoss h A b x + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal))) = 0 := by
    refine le_antisymm
      ((iInf_le _ 0).trans_eq (by
        simp [miniBatchLoss_apply, h, negSqrtEreal, xₜ, b]))
      (le_iInf_iff.mpr fun x ↦ ?_)
    rw [miniBatchLoss_apply, Fin.sum_univ_two, hAx0, hAx1]
    simp only [b, PiLp.zero_apply, add_zero, sub_zero, xₜ]
    rcases lt_trichotomy (x 0) 0 with hx | hx | hx
    · have h0 : h (x 0) = ⊤ := by simp [h, negSqrtEreal, not_le.mpr hx]
      rw [h0, EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ)⁻¹),
        EReal.top_add_of_ne_bot (coe_mul_ne_bot_of_nonneg (by positivity)
          (isProper_negSqrtEreal.ne_bot _)),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    · rw [hx, neg_zero]
      simp [h, negSqrtEreal, fin1_norm_sq, hx]
    · have h1 : h (-(x 0)) = ⊤ := by simp [h, negSqrtEreal, hx]
      rw [h1, EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ)⁻¹),
        EReal.add_top_of_ne_bot (coe_mul_ne_bot_of_nonneg (by positivity)
          (isProper_negSqrtEreal.ne_bot _)),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hdual_neg {s : EuclideanSpace ℝ (Fin 2)} (hs0 : s 0 < 0) (hs1 : s 1 < 0) :
      miniBatchDual h A xₜ b η s =
        ((-(1 / 2) * (s 0 - s 1) ^ 2 + 1 / (16 * s 0) + 1 / (16 * s 1) : ℝ) : EReal) := by
    rw [miniBatchDual_apply, Fin.sum_univ_two, hATs]
    have hc0 :
        TauCeti.fenchelConjugate (innerₗ ℝ) h (2 * s 0) = ((-1 / (8 * s 0) : ℝ) : EReal) := by
      rw [fenchelConjugate_negSqrtEreal_of_neg (by linarith)]
      congr 1; ring
    have hc1 :
        TauCeti.fenchelConjugate (innerₗ ℝ) h (2 * s 1) = ((-1 / (8 * s 1) : ℝ) : EReal) := by
      rw [fenchelConjugate_negSqrtEreal_of_neg (by linarith)]
      congr 1; ring
    simp only [xₜ, b, map_zero, add_zero, inner_zero_left]
    rw [Nat.cast_ofNat, hc0, hc1, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    dsimp only [η]; ring
  have hdual_bot {s : EuclideanSpace ℝ (Fin 2)} (hnon : 0 ≤ s 0 ∨ 0 ≤ s 1) :
      miniBatchDual h A xₜ b η s = ⊥ := by
    rw [miniBatchDual_apply, Fin.sum_univ_two]
    have hb0 := coe_mul_ne_bot_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℕ) : ℝ)⁻¹)
      (TauCeti.fenchelConjugate_ne_bot (B := innerₗ ℝ)
        (by simp [h, negSqrtEreal] : h 0 ≠ ⊤) (((2 : ℕ) : ℝ) * s 0))
    have hb1 := coe_mul_ne_bot_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℕ) : ℝ)⁻¹)
      (TauCeti.fenchelConjugate_ne_bot (B := innerₗ ℝ)
        (by simp [h, negSqrtEreal] : h 0 ≠ ⊤) (((2 : ℕ) : ℝ) * s 1))
    rcases hnon with h0 | h1
    · have ht0 : TauCeti.fenchelConjugate (innerₗ ℝ) h (((2 : ℕ) : ℝ) * s 0) = ⊤ :=
        fenchelConjugate_negSqrtEreal_of_nonneg (mul_nonneg (by positivity) h0)
      rw [ht0, EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ)⁻¹),
        EReal.top_add_of_ne_bot hb1, EReal.sub_top]
    · have ht1 : TauCeti.fenchelConjugate (innerₗ ℝ) h (((2 : ℕ) : ℝ) * s 1) = ⊤ :=
        fenchelConjugate_negSqrtEreal_of_nonneg (mul_nonneg (by positivity) h1)
      rw [ht1, EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ)⁻¹),
        EReal.add_top_of_ne_bot hb0, EReal.sub_top]
  have hstrict_gap : ∀ s : EuclideanSpace ℝ (Fin 2), miniBatchDual h A xₜ b η s < 0 := by
    intro s
    by_cases hneg : s 0 < 0 ∧ s 1 < 0
    · rw [hdual_neg hneg.1 hneg.2, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      have h1 : 1 / (16 * s 0) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
      have h2 : 1 / (16 * s 1) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
      nlinarith [sq_nonneg (s 0 - s 1)]
    · rw [not_and_or, not_lt, not_lt] at hneg
      rw [hdual_bot hneg]; exact EReal.bot_lt_coe 0
  have hno_max : ¬ ∃ sStar : EuclideanSpace ℝ (Fin 2),
      IsMaxOn (miniBatchDual h A xₜ b η) Set.univ sStar := by
    rintro ⟨s, hs_max⟩
    by_cases hneg : s 0 < 0 ∧ s 1 < 0
    · set v := -(1 / 2) * (s 0 - s 1) ^ 2 + 1 / (16 * s 0) + 1 / (16 * s 1)
      have hv : v < 0 := by
        have h1 : 1 / (16 * s 0) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
        have h2 : 1 / (16 * s 1) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
        have hv_def :
            v = -(1 / 2) * (s 0 - s 1) ^ 2 + 1 / (16 * s 0) + 1 / (16 * s 1) := rfl
        rw [hv_def]
        nlinarith [sq_nonneg (s 0 - s 1)]
      let R : ℝ := max 1 (-1 / (4 * v))
      have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left 1 _)
      have hR_ge : -1 / (4 * v) ≤ R := le_max_right 1 _
      let s' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-R, -R]
      have hs'0 : s' 0 = -R := rfl
      have hs'1 : s' 1 = -R := rfl
      have hs'_val : miniBatchDual h A xₜ b η s' = ((-1 / (8 * R) : ℝ) : EReal) := by
        rw [hdual_neg (by rw [hs'0]; linarith) (by rw [hs'1]; linarith), hs'0, hs'1]
        congr 1; ring
      have hlt_real : v < -1 / (8 * R) := by
        have h8R : (8 * R) * (-v) ≥ 2 := by
          have hmv : 0 < -v := neg_pos.mpr hv
          have h1 : 4 * R * (-v) ≥ 1 := by
            have := mul_le_mul_of_nonneg_right hR_ge (by positivity : 0 ≤ 4 * (-v))
            have hid : (-1 / (4 * v)) * (4 * (-v)) = 1 := by field_simp [hv.ne]
            linarith
          linarith
        have hgt : v / 2 < -1 / (8 * R) ∨ v < v / 2 := Or.inr (by linarith)
        have hle : -1 / (8 * R) ≥ v / 2 := by
          rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        linarith
      have hlt : miniBatchDual h A xₜ b η s < miniBatchDual h A xₜ b η s' := by
        rw [hdual_neg hneg.1 hneg.2, hs'_val, EReal.coe_lt_coe_iff]; exact hlt_real
      exact not_le.mpr hlt (isMaxOn_univ_iff.mp hs_max s')
    · rw [not_and_or, not_lt, not_lt] at hneg
      let s' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
      have hlt : miniBatchDual h A xₜ b η s < miniBatchDual h A xₜ b η s' := by
        rw [hdual_bot hneg, hdual_neg (by simp [s'] : s' 0 < 0) (by simp [s'] : s' 1 < 0)]
        exact EReal.bot_lt_coe _
      exact not_le.mpr hlt (isMaxOn_univ_iff.mp hs_max s')
  refine ⟨h, A, xₜ, b, η, isProper_negSqrtEreal, convex_epigraph_negSqrtEreal, lsc_negSqrtEreal,
    zero_lt_one, by rw [hpval]; simp, by rw [hpval]; simp,
    ⟨0, fun i ↦ by simp [h, negSqrtEreal, b]⟩,
    fun s ↦ by rw [hpval]; exact hstrict_gap s, hno_max⟩

/-- Concrete `Fin 1`, `a = 0` counterexamples refuting the unguarded claim (`proxpt.tex:321-326`)
that `cvxLinDual` is strongly concave with a unique maximizer regardless of whether `a = 0`:
`(i)` with `h₁ z = (Real.relu z : EReal)` and `b₁ = 0`, `cvxLinDual` vanishes identically on
`[0, 1]`, failing strong concavity, strict concavity, and uniqueness of the maximizer; `(ii)` with
`h₂ = negSqrtEreal` and `b₂ = 0` (feasible since `h₂ (⟪0, 0⟫ + 0) = 0 ≠ ⊤`), `cvxLinDual` equals
`1 / (4 * s)` on `(-∞, 0)` and attains no maximum. -/
theorem exists_cvxLin_zero_vector_counterexample :
    ∃ (h₁ h₂ : ℝ → EReal) (a xₜ : EuclideanSpace ℝ (Fin 1)) (b₁ b₂ η : ℝ),
      a = 0 ∧ 0 < η ∧
      TauCeti.IsProper h₁ ∧
      Convex ℝ {p : ℝ × ℝ | h₁ p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous h₁ ∧
      (∀ μ : ℝ, 0 < μ →
        ¬ StrongConcaveOn {s : ℝ | cvxLinDual h₁ a xₜ b₁ η s ≠ ⊥} μ
          (fun s ↦ (cvxLinDual h₁ a xₜ b₁ η s).toReal)) ∧
      ¬ StrictConcaveOn ℝ {s : ℝ | cvxLinDual h₁ a xₜ b₁ η s ≠ ⊥}
          (fun s ↦ (cvxLinDual h₁ a xₜ b₁ η s).toReal) ∧
      IsMaxOn (cvxLinDual h₁ a xₜ b₁ η) Set.univ 0 ∧
      IsMaxOn (cvxLinDual h₁ a xₜ b₁ η) Set.univ 1 ∧
      (0 : ℝ) ≠ 1 ∧
      (¬ ∃! sStar : ℝ, IsMaxOn (cvxLinDual h₁ a xₜ b₁ η) Set.univ sStar) ∧
      TauCeti.IsProper h₂ ∧
      Convex ℝ {p : ℝ × ℝ | h₂ p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous h₂ ∧
      (∃ xHat, h₂ (⟪a, xHat⟫ + b₂) ≠ ⊤) ∧
      ¬ ∃ sStar : ℝ, IsMaxOn (cvxLinDual h₂ a xₜ b₂ η) Set.univ sStar := by
  let h₁ : ℝ → EReal := fun z ↦ (Real.relu z : EReal)
  let h₂ : ℝ → EReal := negSqrtEreal
  let a : EuclideanSpace ℝ (Fin 1) := 0
  let xₜ : EuclideanSpace ℝ (Fin 1) := 0
  have hq₁_val (s : ℝ) : cvxLinDual h₁ a xₜ 0 1 s =
      if s ∈ Set.Icc (0 : ℝ) 1 then (0 : EReal) else ⊥ := by
    rw [cvxLinDual_apply, fenchelConjugate_relu]
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · simp only [hs, ↓reduceIte, TauCeti.erealIndicator_of_mem hs]; simp [a]
    · simp only [hs, ↓reduceIte, TauCeti.erealIndicator_of_notMem hs]; simp [a]
  have hdom₁ : {s : ℝ | cvxLinDual h₁ a xₜ 0 1 s ≠ ⊥} = Set.Icc (0 : ℝ) 1 := by
    ext s; simp only [mem_ofPred_eq, hq₁_val]; split_ifs with hs <;> simp [hs]
  have hmax0 : IsMaxOn (cvxLinDual h₁ a xₜ 0 1) Set.univ 0 := isMaxOn_univ_iff.mpr fun s ↦ by
    rw [hq₁_val 0]; simp only [Set.mem_Icc, le_rfl, zero_le_one, and_self, ↓reduceIte, hq₁_val s]
    split_ifs <;> simp
  have hmax1 : IsMaxOn (cvxLinDual h₁ a xₜ 0 1) Set.univ 1 := isMaxOn_univ_iff.mpr fun s ↦ by
    rw [hq₁_val 1]; simp only [Set.mem_Icc, zero_le_one, le_rfl, and_self, ↓reduceIte, hq₁_val s]
    split_ifs <;> simp
  have hnot_strong : ∀ μ : ℝ, 0 < μ →
      ¬ StrongConcaveOn {s : ℝ | cvxLinDual h₁ a xₜ 0 1 s ≠ ⊥} μ
        (fun s ↦ (cvxLinDual h₁ a xₜ 0 1 s).toReal) := fun μ hμ hs ↦ by
    rw [hdom₁, strongConcaveOn_iff_convex] at hs
    have hc := hs.2 (by exact ⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
      (by exact ⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hm0 : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
    have hm1 : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
    have hmm : (1 / 2 * 0 + 1 / 2 * 1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, hq₁_val, hm0, hm1, hmm, ↓reduceIte] at hc
    norm_num at hc; linarith
  have hnot_strict : ¬ StrictConcaveOn ℝ {s : ℝ | cvxLinDual h₁ a xₜ 0 1 s ≠ ⊥}
      (fun s ↦ (cvxLinDual h₁ a xₜ 0 1 s).toReal) := fun hs ↦ by
    rw [hdom₁] at hs
    have hc := hs.2 (by exact ⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
      (by exact ⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) zero_ne_one
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hm0 : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
    have hm1 : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
    have hmm : (1 / 2 * 0 + 1 / 2 * 1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
    simp only [smul_eq_mul, hq₁_val, hm0, hm1, hmm, ↓reduceIte] at hc
    norm_num at hc
  have hnot_uniq : ¬ ∃! sStar : ℝ, IsMaxOn (cvxLinDual h₁ a xₜ 0 1) Set.univ sStar := by
    rintro ⟨sStar, _, hs_uniq⟩
    have h0 := hs_uniq 0 hmax0; have h1 := hs_uniq 1 hmax1; linarith
  have hno_max₂ : ¬ ∃ sStar : ℝ, IsMaxOn (cvxLinDual h₂ a xₜ 0 1) Set.univ sStar := by
    rintro ⟨s, hs_max⟩
    rcases lt_or_ge s 0 with hs | hs
    · have hq_s : cvxLinDual h₂ a xₜ 0 1 s = ((1 / (4 * s) : ℝ) : EReal) := by
        rw [cvxLinDual_apply, fenchelConjugate_negSqrtEreal_of_neg hs]
        simp only [a, inner_zero_left, norm_zero, zero_add]
        rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]; field_simp [hs.ne]; ring
      have hq_2s : cvxLinDual h₂ a xₜ 0 1 (2 * s) = ((1 / (8 * s) : ℝ) : EReal) := by
        rw [cvxLinDual_apply, fenchelConjugate_negSqrtEreal_of_neg (by linarith)]
        simp only [a, inner_zero_left, norm_zero, zero_add]
        rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]; field_simp [hs.ne]; ring
      have hlt_real : 1 / (4 * s) < 1 / (8 * s) := by
        have hpos : 0 < -1 / (8 * s) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
        have hid : 1 / (8 * s) - 1 / (4 * s) = -1 / (8 * s) := by field_simp [hs.ne]; ring
        linarith
      have hlt : cvxLinDual h₂ a xₜ 0 1 s < cvxLinDual h₂ a xₜ 0 1 (2 * s) := by
        rw [hq_s, hq_2s, EReal.coe_lt_coe_iff]; exact hlt_real
      exact not_le.mpr hlt (isMaxOn_univ_iff.mp hs_max (2 * s))
    · have hq_s : cvxLinDual h₂ a xₜ 0 1 s = ⊥ := by
        rw [cvxLinDual_apply, fenchelConjugate_negSqrtEreal_of_nonneg hs]
        simp [a]
      have hq_n1 : cvxLinDual h₂ a xₜ 0 1 (-1) = ((-1 / 4 : ℝ) : EReal) := by
        rw [cvxLinDual_apply, fenchelConjugate_negSqrtEreal_of_neg (by norm_num)]
        simp [a]; norm_num
      have hlt : cvxLinDual h₂ a xₜ 0 1 s < cvxLinDual h₂ a xₜ 0 1 (-1) := by
        rw [hq_s, hq_n1]; exact EReal.bot_lt_coe _
      exact not_le.mpr hlt (isMaxOn_univ_iff.mp hs_max (-1))
  exact ⟨h₁, h₂, a, xₜ, 0, 0, 1, rfl, zero_lt_one, isProper_relu, convex_epigraph_relu,
    lowerSemicontinuous_relu_ereal, hnot_strong, hnot_strict, hmax0, hmax1, zero_ne_one, hnot_uniq,
    isProper_negSqrtEreal, convex_epigraph_negSqrtEreal, lsc_negSqrtEreal,
    ⟨0, by simp [h₂, negSqrtEreal]⟩, hno_max₂⟩

/-- Concrete `Fin 1` counterexample showing that the literal strict-concavity and uniqueness
claim for `quadDualReal` (`proxpt.tex:1159`) fails under all standing and local assumptions of
Section 5.2: with `A = 0`, `b = 0`, `xₜ = 0`, `c = 0`, `η = 1`, and `h = absLoss`,
`s • A + η⁻¹ • 1 = 1` is positive definite for every `s ∈ dom(h*) = [-1, 1]`, yet
`quadDualReal ≡ 0` on `[-1, 1]` and fails strict concavity and uniqueness of the maximizer. -/
theorem exists_quadDualReal_not_strictConcave_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (hA : A.IsHermitian)
      (b xₜ : EuclideanSpace ℝ (Fin 1)) (c L η : ℝ),
      ConvexOn ℝ Set.univ absLoss ∧
      (∀ w z : ℝ, |absLoss w - absLoss z| ≤ L * |w - z|) ∧
      0 < L ∧ 0 < η ∧
      (∀ i : Fin 1, η * L * |hA.eigenvalues i| < 1) ∧
      (let S := {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (absLoss z : EReal)) s ≠ ⊤}
       (∀ s ∈ S, (s • A + η⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef) ∧
       ¬ StrictConcaveOn ℝ S (quadDualReal (fun z ↦ (absLoss z : EReal)) A b xₜ c η) ∧
       (-1 : ℝ) ∈ S ∧ (1 : ℝ) ∈ S ∧ (-1 : ℝ) ≠ 1 ∧
       IsMaxOn (quadDualReal (fun z ↦ (absLoss z : EReal)) A b xₜ c η) S (-1) ∧
       IsMaxOn (quadDualReal (fun z ↦ (absLoss z : EReal)) A b xₜ c η) S 1 ∧
       ¬ ∃! sStar ∈ S,
         IsMaxOn (quadDualReal (fun z ↦ (absLoss z : EReal)) A b xₜ c η) S sStar) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hA : A.IsHermitian := Matrix.isHermitian_zero
  have heig : ∀ i : Fin 1, (1 : ℝ) * 1 * |hA.eigenvalues i| < 1 := fun i ↦ by
    have hv := hA.mulVec_eigenvectorBasis i
    have h0 : hA.eigenvalues i • hA.eigenvectorBasis i = 0 := by
      simpa [A] using hv.symm
    have hne : hA.eigenvectorBasis i ≠ 0 := by
      intro hzero
      have hn := hA.eigenvectorBasis.orthonormal.1 i
      rw [hzero, norm_zero] at hn; norm_num at hn
    have hlam : hA.eigenvalues i = 0 := (smul_eq_zero.mp h0).resolve_right hne
    rw [hlam, abs_zero, mul_zero]; exact zero_lt_one
  have hS : {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (absLoss z : EReal)) s ≠ ⊤} =
      Set.Icc (-1 : ℝ) 1 := setOf_fenchelConjugate_absLoss_ne_top
  have hpos : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (s • A + (1 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := fun s hs ↦
    (posDef_and_strictConvexOn_of_mem_Icc (fun z ↦ (absLoss z : EReal)) hA 0 0 0 zero_lt_one
      heig hs).1
  have hq_zero : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      quadDualReal (fun z ↦ (absLoss z : EReal)) A 0 0 0 1 s = 0 := fun s hs ↦ by
    rw [quadDualReal_apply, fenchelConjugate_absLoss, TauCeti.erealIndicator_of_mem hs]
    simp [A]
  have hnot_sc : ¬ StrictConcaveOn ℝ (Set.Icc (-1 : ℝ) 1)
      (quadDualReal (fun z ↦ (absLoss z : EReal)) A 0 0 0 1) := fun hs ↦ by
    have hc := hs.2 (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
      (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1) (by norm_num : (-1 : ℝ) ≠ 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, hq_zero (-1) (by norm_num), hq_zero 1 (by norm_num),
      hq_zero (1 / 2 * -1 + 1 / 2 * 1) (by norm_num)] at hc
    norm_num at hc
  have hmax_n1 : IsMaxOn (quadDualReal (fun z ↦ (absLoss z : EReal)) A 0 0 0 1)
      (Set.Icc (-1) 1) (-1) := isMaxOn_iff.mpr fun s hs ↦ by
    rw [hq_zero s hs, hq_zero (-1) (by norm_num)]
  have hmax_1 : IsMaxOn (quadDualReal (fun z ↦ (absLoss z : EReal)) A 0 0 0 1)
      (Set.Icc (-1) 1) 1 := isMaxOn_iff.mpr fun s hs ↦ by
    rw [hq_zero s hs, hq_zero 1 (by norm_num)]
  have hnot_uniq : ¬ ∃! sStar ∈ Set.Icc (-1 : ℝ) 1,
      IsMaxOn (quadDualReal (fun z ↦ (absLoss z : EReal)) A 0 0 0 1) (Set.Icc (-1) 1) sStar := by
    rintro ⟨sStar, _, hs_uniq⟩
    have hn1 := hs_uniq (-1) ⟨by norm_num, hmax_n1⟩
    have h1 := hs_uniq 1 ⟨by norm_num, hmax_1⟩
    linarith
  refine ⟨A, hA, 0, 0, 0, 1, 1, convexOn_absLoss,
    fun w z ↦ by simpa using abs_absLoss_sub_le w z, zero_lt_one, zero_lt_one, heig, ?_⟩
  dsimp only
  rw [hS]
  exact ⟨hpos, hnot_sc, by norm_num, by norm_num, by norm_num, hmax_n1, hmax_1, hnot_uniq⟩

end ErrataCounterexamples

/-! ### Part B: Non-degenerate two-dimensional joint non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate joint witness on `EuclideanSpace ℝ (Fin 2)` for `strongDuality` with
`f x = ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal)`, `A = Matrix.of ![![1, 1]]`, and
`b = EuclideanSpace.single 0 2`, discharging all five hypotheses simultaneously and exhibiting
non-zero primal and dual optimizers `xStar ≠ 0` and `sStar ≠ 0` with optimal value `1`. -/
theorem nonvacuity_strongDuality_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ (((1 / 2) * ‖x‖ ^ 2 : ℝ) : EReal)
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    (∀ x, f x ≠ ⊥) ∧
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
    LowerSemicontinuous f ∧
    linConstrPrimalVal f A b ≠ ⊥ ∧
    (∃ xHat ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}, A.toEuclideanLin xHat = b) ∧
    ∃ (xStar : EuclideanSpace ℝ (Fin 2)) (sStar : EuclideanSpace ℝ (Fin 1)),
      xStar ≠ 0 ∧ sStar ≠ 0 ∧
      A.toEuclideanLin xStar = b ∧
      (∀ x, A.toEuclideanLin x = b → f xStar ≤ f x) ∧
      linConstrDualObj f A b sStar = linConstrPrimalVal f A b ∧
      linConstrPrimalVal f A b = (1 : EReal) ∧
      IsMaxOn (linConstrDualObj f A b) Set.univ sStar ∧
      IsMinOn (fun x ↦ linConstrLagrangian f A b x sStar) Set.univ xStar := by
  intro f A b
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hf_eq : f = fun x ↦ (l2SqReg 1 x : EReal) := by ext x; simp [f, l2SqReg_apply]
  have hf_bot : ∀ x, f x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | f p.1 ≤ (p.2 : EReal)} :=
    hf_eq ▸ convex_epigraph_l2SqReg zero_le_one
  have hf_lsc : LowerSemicontinuous f := hf_eq ▸ lowerSemicontinuous_l2SqReg_ereal 1
  have hxStar_feas : A.toEuclideanLin xStar = b := by
    ext i; fin_cases i; simp [A, b, xStar, Matrix.toLpLin_apply]; norm_num
  have hxStar_val : f xStar = (1 : EReal) := by simp only [f, fin2_norm_sq, xStar]; norm_num
  have hfeas_ge : ∀ x, A.toEuclideanLin x = b → (1 : EReal) ≤ f x := fun x hx ↦ by
    have hx0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hx
    simp [A, b, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] at hx0
    simp only [f, fin2_norm_sq]
    exact EReal.coe_le_coe_iff.mpr (by nlinarith [sq_nonneg (x 0 - x 1)])
  have hpval : linConstrPrimalVal f A b = (1 : EReal) :=
    le_antisymm ((linConstrPrimalVal_le hxStar_feas).trans_eq hxStar_val)
      (le_linConstrPrimalVal_iff.mpr hfeas_ge)
  have hopt_bot : linConstrPrimalVal f A b ≠ ⊥ := by rw [hpval]; exact EReal.coe_ne_bot 1
  have hdom : {x : EuclideanSpace ℝ (Fin 2) | f x ≠ ⊤} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ ↦ EReal.coe_ne_top _
  have hqual : ∃ xHat ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}, A.toEuclideanLin xHat = b :=
    ⟨xStar, by rw [hdom]; exact interior_subset_intrinsicInterior (by simp), hxStar_feas⟩
  obtain ⟨sStar, hs_eq, hs_max, hchar, _⟩ := strongDuality hf_bot hf_conv hf_lsc hopt_bot hqual
  have hxStar_opt : ∀ x, A.toEuclideanLin x = b → f xStar ≤ f x :=
    fun x hx ↦ hxStar_val.symm ▸ hfeas_ge x hx
  have hxStar_lag : IsMinOn (fun x ↦ linConstrLagrangian f A b x sStar) Set.univ xStar :=
    ((hchar xStar).mp ⟨hxStar_feas, hxStar_opt⟩).2
  have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0; simp [xStar] at h1
  have hsStar_ne : sStar ≠ 0 := fun hs0 ↦ by
    have hd0 : linConstrDualObj f A b 0 ≤ (0 : EReal) :=
      (linConstrDualObj_le f A b 0 0).trans_eq (by simp [linConstrLagrangian_apply, f])
    rw [← hs0, hs_eq, hpval] at hd0
    exact absurd (EReal.coe_le_coe_iff.mp hd0) (by norm_num)
  exact ⟨hf_bot, hf_conv, hf_lsc, hopt_bot, hqual, xStar, sStar, hxStar_ne, hsStar_ne,
    hxStar_feas, hxStar_opt, hs_eq, hpval, hs_max, hxStar_lag⟩

/-- Non-degenerate joint witness on `EuclideanSpace ℝ (Fin 2)` for
`existsUnique_halfSquared_regCvxLinDual_and_dyadic_bracket` and
`proximalMap_eq_of_isMaxOn_regCvxLinDual` with `r x = ((1 * EuclideanSpace.l1Norm x : ℝ) : EReal)`,
`h = halfSquaredLoss`, `a = WithLp.toLp 2 ![2, -1]`, `xₜ = WithLp.toLp 2 ![3, 2]`, `b = 1`, and
`η = 1 / 2`, discharging all hypotheses simultaneously and recovering the non-zero proximal point
via `EuclideanSpace.softThreshold` from the unique non-zero dual maximizer `sStar` and dyadic
bracket `k`. -/
theorem nonvacuity_regularizedProx_l1_halfSquared_fin2 :
    let hE : ℝ → EReal := fun z ↦ (halfSquaredLoss z : EReal)
    let r : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun x ↦ ((1 * EuclideanSpace.l1Norm x : ℝ) : EReal)
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1]
    let xₜ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 2]
    let b : ℝ := 1
    let η : ℝ := 1 / 2
    TauCeti.IsProper hE ∧
    Convex ℝ {p : ℝ × ℝ | hE p.1 ≤ (p.2 : EReal)} ∧
    LowerSemicontinuous hE ∧
    TauCeti.IsProper r ∧
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | r p.1 ≤ (p.2 : EReal)} ∧
    LowerSemicontinuous r ∧
    0 < η ∧ a ≠ 0 ∧ xₜ ≠ 0 ∧
    (∃! sStar : ℝ, IsMaxOn (regCvxLinDual hE r a xₜ b η) Set.univ sStar ∧
      regCvxLinDualDeriv id r a xₜ b η sStar = 0 ∧
      ∃ j₁ j₂ : ℕ, 0 < regCvxLinDualDeriv id r a xₜ b η (-(2 : ℝ) ^ j₁) ∧
        regCvxLinDualDeriv id r a xₜ b η ((2 : ℝ) ^ j₂) < 0 ∧
        -(2 : ℝ) ^ j₁ < sStar ∧ sStar < (2 : ℝ) ^ j₂) ∧
    ∃ (sStar : ℝ) (k : ℕ),
      sStar ≠ 0 ∧
      IsMaxOn (regCvxLinDual hE r a xₜ b η) Set.univ sStar ∧
      0 < regCvxLinDualDeriv id r a xₜ b η (-(2 : ℝ) ^ k) ∧
      regCvxLinDualDeriv id r a xₜ b η ((2 : ℝ) ^ k) < 0 ∧
      -(2 : ℝ) ^ k < sStar ∧ sStar < (2 : ℝ) ^ k ∧
      TauCeti.proximalMap (fun x ↦ hE (⟪a, x⟫ + b) + r x) η.toNNReal xₜ =
        EuclideanSpace.softThreshold (1 / 2) (xₜ - (η * sStar) • a) ∧
      TauCeti.proximalMap (fun x ↦ hE (⟪a, x⟫ + b) + r x) η.toNNReal xₜ ≠ 0 := by
  intro hE r a xₜ b η
  have hh_prop : TauCeti.IsProper hE := isProper_halfSquaredLoss
  have hh_conv : Convex ℝ {p : ℝ × ℝ | hE p.1 ≤ (p.2 : EReal)} := convex_epigraph_halfSquaredLoss
  have hh_lsc : LowerSemicontinuous hE := lowerSemicontinuous_halfSquaredLoss_ereal
  have hr_prop : TauCeti.IsProper r := isProper_mul_l1Norm 1
  have hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | r p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_mul_l1Norm zero_le_one
  have hr_lsc : LowerSemicontinuous r := lowerSemicontinuous_mul_l1Norm_ereal 1
  have hη : 0 < η := by norm_num [η]
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0; simp [a] at h1
  have hxₜ_ne : xₜ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0; simp [xₜ] at h1
  have hexu := existsUnique_halfSquared_regCvxLinDual_and_dyadic_bracket
    hr_prop hr_conv hr_lsc a xₜ b hη
  have ⟨sStar, ⟨hs_max, hz, _⟩, _⟩ := hexu
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_dyadic_bracket sStar
  have hanti := strictAntiOn_regCvxLinDualDeriv (strictMono_id.strictMonoOn Set.univ)
    hr_prop hr_conv hr_lsc a xₜ b hη
  have hnn : η.toNNReal = ⟨η, hη.le⟩ := Subtype.ext (Real.coe_toNNReal η hη.le)
  have hprox_eq : TauCeti.proximalMap (fun x ↦ hE (⟪a, x⟫ + b) + r x) η.toNNReal xₜ =
      EuclideanSpace.softThreshold (1 / 2) (xₜ - (η * sStar) • a) :=
    (proximalMap_eq_of_isMaxOn_regCvxLinDual hh_prop hh_conv hh_lsc
      hr_prop hr_conv hr_lsc a xₜ b hη hs_max).trans <| by
      rw [hnn, proximalMap_mul_l1Norm hη zero_le_one]; congr 1; norm_num [η]
  have hq0_pos : 0 < regCvxLinDualDeriv id r a xₜ b η 0 := by
    have hp0 : TauCeti.proximalMap r η.toNNReal (xₜ - (η * 0) • a) =
        EuclideanSpace.softThreshold (1 / 2) xₜ := by
      rw [mul_zero, zero_smul, sub_zero, hnn, proximalMap_mul_l1Norm hη zero_le_one]
      congr 1; norm_num [η]
    have hs0_c : (EuclideanSpace.softThreshold (1 / 2) xₜ) 0 = 5 / 2 := by
      rw [EuclideanSpace.softThreshold_apply, Real.softThreshold_of_ge (by norm_num)
        (by simp [xₜ]; norm_num)]; simp [xₜ]; norm_num
    have hs1_c : (EuclideanSpace.softThreshold (1 / 2) xₜ) 1 = 3 / 2 := by
      rw [EuclideanSpace.softThreshold_apply, Real.softThreshold_of_ge (by norm_num)
        (by simp [xₜ]; norm_num)]; simp [xₜ]; norm_num
    rw [regCvxLinDualDeriv_apply, hp0, fin2_inner, hs0_c, hs1_c]; simp [a, b]; norm_num
  have hs_pos : 0 < sStar :=
    not_le.mp fun hle ↦ by linarith [hanti.antitoneOn (mem_univ sStar) (mem_univ 0) hle]
  have hprox_ne : TauCeti.proximalMap (fun x ↦ hE (⟪a, x⟫ + b) + r x) η.toNNReal xₜ ≠ 0 := by
    rw [hprox_eq]
    intro h0
    have hc1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h0
    have hu1 : 1 / 2 ≤ (xₜ - (η * sStar) • a) 1 := by simp [xₜ, a, η]; linarith
    rw [EuclideanSpace.softThreshold_apply, Real.softThreshold_of_ge (by norm_num) hu1] at hc1
    simp [xₜ, a, η] at hc1; linarith
  exact ⟨hh_prop, hh_conv, hh_lsc, hr_prop, hr_conv, hr_lsc, hη, ha_ne, hxₜ_ne, hexu,
    sStar, k, hs_pos.ne', hs_max, hz ▸ hanti (mem_univ _) (mem_univ _) hk_lo,
    hz ▸ hanti (mem_univ _) (mem_univ _) hk_hi, hk_lo, hk_hi, hprox_eq, hprox_ne⟩

/-- Non-degenerate joint witness on `EuclideanSpace ℝ (Fin 2)` for
`posDef_and_strictConvexOn_of_lipschitz_step_bound` and
`quadPrimalSol_unique_minimizer_of_isMaxOn_quadDualReal` with non-diagonal indefinite symmetric
`A = Matrix.of ![![0, 1], ![1, 0]]`, `h = Real.softplus`, `b = WithLp.toLp 2 ![1, -1]`,
`xₜ = WithLp.toLp 2 ![2, 1]`, `c = -1 / 2`, and `η = 1 / 2`, discharging all hypotheses jointly
on a genuinely non-convex unregularized objective `x ↦ Real.softplus (quadForm A b c x)` and
obtaining a saddle point and non-zero unique global proximal minimizer. -/
theorem nonvacuity_quadraticSaddle_logistic_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let xₜ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let c : ℝ := -1 / 2
    let η : ℝ := 1 / 2
    let hE : ℝ → EReal := fun z ↦ (Real.softplus z : EReal)
    let S := {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) hE s ≠ ⊤}
    ∃ hA : A.IsHermitian,
      A ≠ 0 ∧ A 0 1 ≠ 0 ∧ ¬ A.PosSemidef ∧
      ¬ ConvexOn ℝ Set.univ (fun x ↦ Real.softplus (quadForm A b c x)) ∧
      ConvexOn ℝ Set.univ Real.softplus ∧
      (∀ w z : ℝ, |Real.softplus w - Real.softplus z| ≤ 1 * |w - z|) ∧
      0 < η ∧
      (∀ i : Fin 2, η * 1 * |hA.eigenvalues i| < 1) ∧
      (∀ s ∈ S, (s • A + η⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
        StrictConvexOn ℝ Set.univ (fun x ↦ quadSaddleReal hE A b xₜ c η x s)) ∧
      ∃ sStar ∈ S,
        quadPrimalSol A b xₜ η sStar ≠ 0 ∧
        IsMaxOn (quadDualReal hE A b xₜ c η) S sStar ∧
        IsSaddlePointOn Set.univ S (quadSaddleReal hE A b xₜ c η)
          (quadPrimalSol A b xₜ η sStar) sStar ∧
        IsMinOn (fun x ↦ Real.softplus (quadForm A b c x) + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2)
          Set.univ (quadPrimalSol A b xₜ η sStar) ∧
        (∀ y, IsMinOn (fun x ↦ Real.softplus (quadForm A b c x) + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2)
          Set.univ y → y = quadPrimalSol A b xₜ η sStar) ∧
        Real.softplus (quadForm A b c (quadPrimalSol A b xₜ η sStar)) +
          (1 / (2 * η)) * ‖quadPrimalSol A b xₜ η sStar - xₜ‖ ^ 2 =
            quadDualReal hE A b xₜ c η sStar := by
  intro A b xₜ c η hE S
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA_ne : A ≠ 0 := fun h0 ↦ by have h01 := congrFun (congrFun h0 0) 1; simp [A] at h01
  have hA_offdiag : A 0 1 ≠ 0 := by simp [A]
  have hA_not_psd : ¬ A.PosSemidef := fun hpsd ↦ by
    have hdot := hpsd.dotProduct_mulVec_nonneg ![1, -1]
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hdot; linarith
  have hobj_noncvx : ¬ ConvexOn ℝ Set.univ (fun x ↦ Real.softplus (quadForm A b c x)) := by
    intro hcvx
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -2]
    have hmid := @hcvx.2 v (mem_univ v) (-v) (mem_univ (-v))
      (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hcomb : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by ext j; fin_cases j <;> simp [v]
    have hqv : quadForm A b c v = -1 / 2 := by
      simp [quadForm_apply, fin2_inner, A, b, c, v, Matrix.toLpLin_apply]; norm_num
    have hqnv : quadForm A b c (-v) = -17 / 2 := by
      simp [quadForm_apply, fin2_inner, A, b, c, v, Matrix.toLpLin_apply]; norm_num
    have hq0 : quadForm A b c 0 = -1 / 2 := by simp [quadForm_apply, c]
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hmid; dsimp only at hmid
    rw [hqv, hqnv, hq0] at hmid
    have hexp : Real.exp (-17 / 2) < Real.exp (-1 / 2) := Real.exp_lt_exp.mpr (by norm_num)
    have hlt : Real.softplus (-17 / 2) < Real.softplus (-1 / 2) := by
      simp only [Real.softplus_def]; exact Real.log_lt_log (by positivity) (by linarith)
    linarith
  have hlip : ∀ w z : ℝ, |Real.softplus w - Real.softplus z| ≤ 1 * |w - z| :=
    fun w z ↦ by simpa using Real.abs_softplus_sub_le w z
  have hη : 0 < η := by norm_num [η]
  have hbound : ∀ i : Fin 2, η * 1 * |hA.eigenvalues i| < 1 := fun i ↦ by
    let u := hA.eigenvectorBasis i
    have hu_norm : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
      have hn : ‖u‖ ^ 2 = 1 := by rw [hA.eigenvectorBasis.orthonormal.1 i]; norm_num
      rwa [fin2_norm_sq] at hn
    have hu0 : u 1 = hA.eigenvalues i * u 0 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun (hA.mulVec_eigenvectorBasis i) 0
    have hu1 : u 0 = hA.eigenvalues i * u 1 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun (hA.mulVec_eigenvectorBasis i) 1
    have hsq : |hA.eigenvalues i| ^ 2 = 1 := calc
      |hA.eigenvalues i| ^ 2 = hA.eigenvalues i ^ 2 * ((u 0) ^ 2 + (u 1) ^ 2) := by
        rw [sq_abs, hu_norm, mul_one]
      _ = (hA.eigenvalues i * u 0) ^ 2 + (hA.eigenvalues i * u 1) ^ 2 := by ring
      _ = (u 1) ^ 2 + (u 0) ^ 2 := by rw [← hu0, ← hu1]
      _ = 1 := by linarith
    have habs : |hA.eigenvalues i| ≤ 1 := by nlinarith [abs_nonneg (hA.eigenvalues i)]
    dsimp only [η]; linarith
  have hpd_sc : ∀ s ∈ S, (s • A + η⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      StrictConvexOn ℝ Set.univ (fun x ↦ quadSaddleReal hE A b xₜ c η x s) :=
    fun s hs ↦ posDef_and_strictConvexOn_of_lipschitz_step_bound hlip hA b xₜ c hη hbound hs
  obtain ⟨⟨sStar, hsStar_S, hsStar_max⟩, hrec⟩ :=
    quadPrimalSol_unique_minimizer_of_isMaxOn_quadDualReal
      Real.convexOn_softplus hlip (A := A) b xₜ c hη (fun s hs ↦ (hpd_sc s hs).1)
  obtain ⟨hsad, hmin_p, huniq_p, hval_p⟩ := hrec sStar hsStar_S hsStar_max
  have hsol_ne : quadPrimalSol A b xₜ η sStar ≠ 0 := fun h0 ↦ by
    have hs_icc : sStar ∈ Set.Icc (0 : ℝ) 1 :=
      setOf_fenchelConjugate_softplus_ne_top ▸ hsStar_S
    let M := sStar • A + η⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hdet : IsUnit M.det :=
      (Matrix.isUnit_iff_isUnit_det M).mp (hpd_sc sStar hsStar_S).1.isUnit
    have hinv_eq : M.toEuclideanLin (quadPrimalSol A b xₜ η sStar) = η⁻¹ • xₜ - sStar • b := by
      rw [quadPrimalSol_apply]
      change M.toEuclideanLin (M⁻¹.toEuclideanLin (η⁻¹ • xₜ - sStar • b)) = _
      ext j
      simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
        congrFun (congrArg (fun N ↦ N *ᵥ (η⁻¹ • xₜ - sStar • b).ofLp)
          (Matrix.mul_nonsing_inv M hdet)) j
    rw [h0, map_zero] at hinv_eq
    have hc0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hinv_eq
    simp [η, xₜ, b] at hc0; linarith [hs_icc.2]
  exact ⟨hA, hA_ne, hA_offdiag, hA_not_psd, hobj_noncvx, Real.convexOn_softplus, hlip, hη,
    hbound, hpd_sc, sStar, hsStar_S, hsol_ne, hsStar_max, hsad, hmin_p, huniq_p, hval_p⟩

end NonVacuityWitnesses

end Papers.arxiv_2205_01457

end

end
