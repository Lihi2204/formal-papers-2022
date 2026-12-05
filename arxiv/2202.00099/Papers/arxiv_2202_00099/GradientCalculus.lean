module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicklas Sindlev Andersen, Marco Chiarandini,
   and Kristian Debrabant, "A Comparison of Different Approaches to Dynamic Origin-Destination
   Matrix Estimation in Urban Traffic", arXiv:2202.00099 (v1), https://arxiv.org/abs/2202.00099.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2202_00099.ProblemFormulation

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Assignment-Matrix Gradient Calculus and Steepest-Descent Analysis for DODE

Formalization of the gradient-based optimization step, the causal Assignment Matrix (AM) linear
traffic-count relation, the exact Fréchet, directional, and coordinate partial derivatives of the
Dynamic Origin-Destination Estimation (DODE) objective terms, the denominator discrepancy in the
printed second-term gradient formula, and strict local descent along the exact negative gradient
from Section 4.1, Section 4.1.1, and Appendix A of Andersen, Chiarandini, and Debrabant,
*"A Comparison of Different Approaches to Dynamic Origin-Destination Matrix Estimation in Urban
Traffic"*, `arXiv:2202.00099v1`.

## Main declarations

* **Gradient update step and causal assignment-matrix relation**:
  `TrafficDODE.gradientUpdateStep`, `TrafficDODE.gradientUpdateStep_def`,
  `TrafficDODE.gradientUpdateStep_zero`, `TrafficDODE.gradientUpdateStep_apply`,
  `TrafficDODE.IsAssignmentMatrix`, `TrafficDODE.isAssignmentMatrix_def`,
  `TrafficDODE.isAssignmentMatrix_iff`, `TrafficDODE.assignMatCounts`,
  `TrafficDODE.assignMatCounts_def`, `TrafficDODE.assignMatCounts_apply`,
  `TrafficDODE.assignMatCounts_zero`, `TrafficDODE.assignMatCounts_add`,
  `TrafficDODE.assignMatCounts_smul`, `TrafficDODE.assignMatCounts_sub`,
  `TrafficDODE.assignMatCountsLinearMap`, `TrafficDODE.assignMatCountsLinearMap_apply`,
  `TrafficDODE.assignMatCountsCLM`, `TrafficDODE.assignMatCountsCLM_apply`,
  `TrafficDODE.continuous_assignMatCounts`, `TrafficDODE.assignMatCounts_nonneg`,
  `TrafficDODE.assignMatCounts_eq_of_eq_on_le`,
  `TrafficDODE.exists_isMinOn_dodeObjective_assignMat`.
* **First objective term gradient and cone kink boundary**:
  `TrafficDODE.firstGradCoord`, `TrafficDODE.firstGradCoord_def`,
  `TrafficDODE.firstGradCoord_self`, `TrafficDODE.firstGradCoord_zero_right`,
  `TrafficDODE.hasFDerivAt_demandDiscrepancy`, `TrafficDODE.hasDerivAt_demandDiscrepancy_dir`,
  `TrafficDODE.hasDerivAt_demandDiscrepancy_single`,
  `TrafficDODE.hasDerivAt_demandDiscrepancy_coord`,
  `TrafficDODE.not_differentiableAt_demandDiscrepancy_self`,
  `TrafficDODE.differentiableAt_demandDiscrepancy_iff`.
* **Second objective term gradient and denominator exponent analysis**:
  `TrafficDODE.secondGradPaper`, `TrafficDODE.secondGradPaper_def`,
  `TrafficDODE.secondGradPaper_self`, `TrafficDODE.secondGradExact`,
  `TrafficDODE.secondGradExact_def`, `TrafficDODE.secondGradExact_self`,
  `TrafficDODE.hasFDerivAt_countDiscrepancy_assignMat`,
  `TrafficDODE.hasDerivAt_countDiscrepancy_assignMat_dir`,
  `TrafficDODE.hasDerivAt_countDiscrepancy_assignMat_single`,
  `TrafficDODE.hasDerivAt_countDiscrepancy_assignMat_coord`,
  `TrafficDODE.sum_nat_eq_sum_sq_iff_le_one`,
  `TrafficDODE.secondGradPaper_eq_secondGradExact_iff`,
  `TrafficDODE.secondGradPaper_nat_eq_secondGradExact_iff`,
  `TrafficDODE.exists_secondGradPaper_ne_hasDerivAt`.
* **Combined DODE gradient, descent direction, and strict local descent**:
  `TrafficDODE.amGradExact`, `TrafficDODE.amGradExact_def`, `TrafficDODE.amGradExact_apply`,
  `TrafficDODE.amGradPaper`, `TrafficDODE.amGradPaper_def`, `TrafficDODE.amGradPaper_apply`,
  `TrafficDODE.amDescentDirExact`, `TrafficDODE.amDescentDirExact_def`,
  `TrafficDODE.amDescentDirExact_apply`, `TrafficDODE.amDescentDirPaper`,
  `TrafficDODE.amDescentDirPaper_def`, `TrafficDODE.amDescentDirPaper_apply`,
  `TrafficDODE.hasFDerivAt_dodeObjective_assignMat`,
  `TrafficDODE.hasDerivAt_dodeObjective_assignMat_dir`,
  `TrafficDODE.hasDerivAt_dodeObjective_assignMat_single`,
  `TrafficDODE.hasDerivAt_dodeObjective_amDescentDirExact`,
  `TrafficDODE.strict_descent_amDescentDirExact`,
  `TrafficDODE.exists_amDescentDirExact_strict_descent_witness`.

## Source correspondence

`main.tex` (`arXiv:2202.00099v1`):
* Section 4.1 (Gradient-based Approaches), Eq. (8):
  `gradientUpdateStep`, `gradientUpdateStep_zero`, `gradientUpdateStep_apply`.
* Section 4.1.1 (An Assignment Matrix-based Approach), Eq. (9):
  `IsAssignmentMatrix`, `assignMatCounts`, `assignMatCountsLinearMap`, `assignMatCountsCLM`,
  `assignMatCounts_nonneg`, `assignMatCounts_eq_of_eq_on_le`,
  `exists_isMinOn_dodeObjective_assignMat`.
* Section 4.1.1, Eq. (11), and Appendix A:
  `firstGradCoord`, `hasFDerivAt_demandDiscrepancy`, `hasDerivAt_demandDiscrepancy_dir`,
  `hasDerivAt_demandDiscrepancy_single`, `hasDerivAt_demandDiscrepancy_coord`,
  `not_differentiableAt_demandDiscrepancy_self`, `differentiableAt_demandDiscrepancy_iff`.
* Section 4.1.1, Eq. (12): `secondGradPaper`, `secondGradExact`,
  `hasFDerivAt_countDiscrepancy_assignMat`, `hasDerivAt_countDiscrepancy_assignMat_dir`,
  `hasDerivAt_countDiscrepancy_assignMat_single`, `hasDerivAt_countDiscrepancy_assignMat_coord`,
  `sum_nat_eq_sum_sq_iff_le_one`, `secondGradPaper_eq_secondGradExact_iff`,
  `secondGradPaper_nat_eq_secondGradExact_iff`, `exists_secondGradPaper_ne_hasDerivAt`.
* Section 4.1.1, Eqs. (10) and (13): `amGradExact`, `amGradPaper`,
  `amDescentDirExact`, `amDescentDirPaper`, `hasFDerivAt_dodeObjective_assignMat`,
  `hasDerivAt_dodeObjective_assignMat_dir`, `strict_descent_amDescentDirExact`,
  `exists_amDescentDirExact_strict_descent_witness`.

## Formalization notes

* Section 4.1.1, Eq. (12) (`arXiv:2202.00099v1`): the displayed formula
  for $g^{(2)}_{ws} = \partial f^{(2)} / \partial x_{ws}$ writes the second square-root factor in
  the denominator as $\sqrt{\sum_{q' \in Q, r' \in S} \hat{c}_{q'r'}}$, omitting the square
  exponent on $\hat{c}_{q'r'}$ present in the definition of $f^{(2)}$
  (Eq. (6)) and in $g^{(1)}_{ws}$ (Eq. (11)). Both
  the literal formula (`secondGradPaper`) and the true partial derivative (`secondGradExact`,
  carrying $\sqrt{\sum_{q', r'} \hat{c}_{q'r'}^2}$) are formalized. Theorem
  `hasDerivAt_countDiscrepancy_assignMat_single` proves that `secondGradExact` is the exact partial
  derivative whenever `assignMatCounts p x ≠ cObs`, `secondGradPaper_nat_eq_secondGradExact_iff`
  shows that for integer observed arc counts the two formulas agree on non-vanishing coordinates if
  and only if every observed count lies in `{0, 1}`, and `exists_secondGradPaper_ne_hasDerivAt`
  provides a concrete positive-count traffic instance where `secondGradPaper` differs from the true
  derivative by a factor of `2`.
-/

@[expose] public section

namespace Papers.arxiv_2202_00099.TrafficDODE

open scoped Topology

section GradientStep

/-- Single-iteration gradient-based parameter update `x + η • d` moving an incumbent estimate `x`
along direction `d` with scalar step rate `η`. -/
def gradientUpdateStep {ι : Type*} (x d : ι → ℝ) (η : ℝ) : ι → ℝ :=
  x + η • d

/-- Definitional expansion of `TrafficDODE.gradientUpdateStep`. -/
theorem gradientUpdateStep_def {ι : Type*} (x d : ι → ℝ) (η : ℝ) :
    gradientUpdateStep x d η = x + η • d := rfl

/-- Zero step rate leaves the incumbent estimate unchanged. -/
@[simp, grind =]
theorem gradientUpdateStep_zero {ι : Type*} (x d : ι → ℝ) :
    gradientUpdateStep x d 0 = x := by
  simp [gradientUpdateStep_def]

/-- Coordinatewise evaluation of `TrafficDODE.gradientUpdateStep`. -/
@[simp, grind =]
theorem gradientUpdateStep_apply {ι : Type*} (x d : ι → ℝ) (η : ℝ) (i : ι) :
    gradientUpdateStep x d η i = x i + η * d i := by
  simp [gradientUpdateStep_def]

end GradientStep

section AssignmentMatrix

/-- Validity predicate for an assignment matrix `p`: every entry `p q r w s` is a trip proportion
lying in `[0, 1]`. -/
def IsAssignmentMatrix {W Q S : Type*} (p : Q → S → W → S → ℝ) : Prop :=
  ∀ q r w s, p q r w s ∈ Set.Icc 0 1

/-- Definitional expansion of `TrafficDODE.IsAssignmentMatrix`. -/
theorem isAssignmentMatrix_def {W Q S : Type*} (p : Q → S → W → S → ℝ) :
    IsAssignmentMatrix p = ∀ q r w s, p q r w s ∈ Set.Icc 0 1 := rfl

/-- Pointwise `[0, 1]`-bound characterization of `TrafficDODE.IsAssignmentMatrix`. -/
@[simp, grind =]
theorem isAssignmentMatrix_iff {W Q S : Type*} (p : Q → S → W → S → ℝ) :
    IsAssignmentMatrix p ↔ ∀ q r w s, 0 ≤ p q r w s ∧ p q r w s ≤ 1 := by
  simp [isAssignmentMatrix_def, Set.mem_Icc]

section CausalRelation

variable {W Q S : Type*} [Fintype W] [Fintype S] [Preorder S]
  [DecidableRel ((· ≤ ·) : S → S → Prop)]

/-- Causal linear assignment-matrix map relating OD demand `x` to sensor arc counts:
`c_{qr} = ∑_{w ∈ W} ∑_{s ∈ S, s ≤ r} p_{qrws} * x_{ws}`. -/
def assignMatCounts (p : Q → S → W → S → ℝ) (x : W × S → ℝ) : Q × S → ℝ :=
  fun qr ↦ ∑ w : W, ∑ s : S with s ≤ qr.2, p qr.1 qr.2 w s * x (w, s)

/-- Definitional expansion of `TrafficDODE.assignMatCounts`. -/
theorem assignMatCounts_def (p : Q → S → W → S → ℝ) (x : W × S → ℝ) :
    assignMatCounts p x =
      fun qr ↦ ∑ w : W, ∑ s : S with s ≤ qr.2, p qr.1 qr.2 w s * x (w, s) := rfl

/-- Coordinatewise evaluation of `TrafficDODE.assignMatCounts`. -/
@[simp, grind =]
theorem assignMatCounts_apply (p : Q → S → W → S → ℝ) (x : W × S → ℝ) (qr : Q × S) :
    assignMatCounts p x qr =
      ∑ w : W, ∑ s : S with s ≤ qr.2, p qr.1 qr.2 w s * x (w, s) := rfl

/-- Zero OD demand produces zero assigned arc counts. -/
@[simp, grind =]
theorem assignMatCounts_zero (p : Q → S → W → S → ℝ) :
    assignMatCounts p (0 : W × S → ℝ) = 0 := by
  ext qr
  simp [assignMatCounts_apply]

/-- Additivity of `TrafficDODE.assignMatCounts` in the demand vector `x`. -/
theorem assignMatCounts_add (p : Q → S → W → S → ℝ) (x y : W × S → ℝ) :
    assignMatCounts p (x + y) = assignMatCounts p x + assignMatCounts p y := by
  ext qr
  simp only [assignMatCounts_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `TrafficDODE.assignMatCounts` in the demand vector `x`. -/
theorem assignMatCounts_smul (p : Q → S → W → S → ℝ) (a : ℝ) (x : W × S → ℝ) :
    assignMatCounts p (a • x) = a • assignMatCounts p x := by
  ext qr
  simp only [assignMatCounts_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Subtraction compatibility of `TrafficDODE.assignMatCounts` in the demand vector `x`. -/
theorem assignMatCounts_sub (p : Q → S → W → S → ℝ) (x y : W × S → ℝ) :
    assignMatCounts p (x - y) = assignMatCounts p x - assignMatCounts p y := by
  rw [sub_eq_add_neg, assignMatCounts_add, show -y = (-1 : ℝ) • y by simp,
    assignMatCounts_smul]
  ext qr
  simp [sub_eq_add_neg]

/-- Linear map `(W × S → ℝ) →ₗ[ℝ] (Q × S → ℝ)` bundling `TrafficDODE.assignMatCounts`. -/
def assignMatCountsLinearMap (p : Q → S → W → S → ℝ) :
    (W × S → ℝ) →ₗ[ℝ] (Q × S → ℝ) where
  toFun := assignMatCounts p
  map_add' := assignMatCounts_add p
  map_smul' a x := by simpa using assignMatCounts_smul p a x

/-- Applying `assignMatCountsLinearMap` evaluates `assignMatCounts`. -/
@[simp, grind =]
theorem assignMatCountsLinearMap_apply (p : Q → S → W → S → ℝ) (x : W × S → ℝ) :
    assignMatCountsLinearMap p x = assignMatCounts p x := rfl

/-- Continuous linear map `(W × S → ℝ) →L[ℝ] (Q × S → ℝ)` bundling `TrafficDODE.assignMatCounts`
in the product topology. -/
def assignMatCountsCLM (p : Q → S → W → S → ℝ) :
    (W × S → ℝ) →L[ℝ] (Q × S → ℝ) :=
  ContinuousLinearMap.pi fun qr ↦
    ∑ w : W, ∑ s : S with s ≤ qr.2,
      p qr.1 qr.2 w s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : W × S ↦ ℝ) (w, s)

/-- Applying `assignMatCountsCLM` evaluates `assignMatCounts`. -/
@[simp, grind =]
theorem assignMatCountsCLM_apply (p : Q → S → W → S → ℝ) (x : W × S → ℝ) :
    assignMatCountsCLM p x = assignMatCounts p x := by
  ext qr
  simp [assignMatCountsCLM, assignMatCounts_apply]

/-- Continuity of `TrafficDODE.assignMatCounts` in the product topology. -/
theorem continuous_assignMatCounts (p : Q → S → W → S → ℝ) :
    Continuous (assignMatCounts p) := by
  have heq : assignMatCounts p = ⇑(assignMatCountsCLM p) :=
    funext fun x ↦ (assignMatCountsCLM_apply p x).symm
  rw [heq]
  exact (assignMatCountsCLM p).continuous

/-- Assigned arc counts are nonnegative whenever `p` is a valid assignment matrix and all OD
demands are nonnegative. -/
theorem assignMatCounts_nonneg {p : Q → S → W → S → ℝ} (hp : IsAssignmentMatrix p)
    {x : W × S → ℝ} (hx : ∀ ws, 0 ≤ x ws) (qr : Q × S) :
    0 ≤ assignMatCounts p x qr := by
  rw [assignMatCounts_apply]
  refine Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun s _ ↦ ?_
  exact mul_nonneg ((isAssignmentMatrix_iff p).mp hp qr.1 qr.2 w s).1 (hx (w, s))

/-- Causal independence of `TrafficDODE.assignMatCounts`: the arc count at sensor `q` during time
interval `r` depends solely on OD demands in intervals `s ≤ r` and is independent of demands in
intervals `s` with `¬ (s ≤ r)`. -/
theorem assignMatCounts_eq_of_eq_on_le (p : Q → S → W → S → ℝ) {x y : W × S → ℝ}
    (q : Q) (r : S) (hxy : ∀ w s, s ≤ r → x (w, s) = y (w, s)) :
    assignMatCounts p x (q, r) = assignMatCounts p y (q, r) := by
  rw [assignMatCounts_apply, assignMatCounts_apply]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  rw [hxy w s (Finset.mem_filter.mp hs).2]

/-- Global minimum existence for the assignment-matrix DODE objective on any nonempty combined
box-and-generation feasible set. -/
theorem exists_isMinOn_dodeObjective_assignMat [Fintype Q] {O : Type*} [DecidableEq O]
    (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ) (xSeed : W × S → ℝ) (cObs : Q × S → ℝ)
    (xLower xUpper : W × S → ℝ) (originOf : W → O) (o : O → ℝ)
    (hne : (dodeFeasibleSet xLower xUpper originOf o).Nonempty) :
    ∃ xStar ∈ dodeFeasibleSet xLower xUpper originOf o,
      IsMinOn (dodeObjective ω₁ ω₂ xSeed cObs (assignMatCounts p))
        (dodeFeasibleSet xLower xUpper originOf o) xStar :=
  exists_isMinOn_dodeObjective_of_continuous ω₁ ω₂ xSeed cObs (assignMatCounts p)
    xLower xUpper originOf o hne (continuous_assignMatCounts p).continuousOn

end CausalRelation

end AssignmentMatrix

section CalculusHelpers

private lemma sum_sq_sub_pos_of_ne {ι : Type*} [Fintype ι] {u v : ι → ℝ} (huv : u ≠ v) :
    0 < ∑ i : ι, (u i - v i) ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp huv
  have hpos : 0 < (u i₀ - v i₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i - v i)) (Finset.mem_univ i₀))

private lemma hasFDerivAt_sqrt_sum_sq_div {ι : Type*} [Fintype ι]
    {u uRef : ι → ℝ} (hu : u ≠ uRef) :
    HasFDerivAt
      (fun y : ι → ℝ ↦
        Real.sqrt (∑ i : ι, (y i - uRef i) ^ 2) / Real.sqrt (∑ i : ι, (uRef i) ^ 2))
      (∑ i : ι,
        ((u i - uRef i) /
          (Real.sqrt (∑ j : ι, (u j - uRef j) ^ 2) * Real.sqrt (∑ j : ι, (uRef j) ^ 2))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) u := by
  set S : ℝ := ∑ j : ι, (u j - uRef j) ^ 2
  set R : ℝ := Real.sqrt (∑ j : ι, (uRef j) ^ 2)
  have hS_pos : 0 < S := sum_sq_sub_pos_of_ne hu
  have hsqrtS_ne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
  have hcoord : ∀ i ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun y : ι → ℝ ↦ (y i - uRef i) ^ 2)
        ((2 • (u i - uRef i) ^ (2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) u := by
    intro i _
    exact ((hasFDerivAt_apply (𝕜 := ℝ) i u).sub_const (uRef i)).pow 2
  have hsum : HasFDerivAt (fun y : ι → ℝ ↦ ∑ i : ι, (y i - uRef i) ^ 2)
      (∑ i : ι, (2 • (u i - uRef i) ^ (2 - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) u := by
    have hraw := HasFDerivAt.sum hcoord
    rwa [show (∑ i : ι, fun y : ι → ℝ ↦ (y i - uRef i) ^ 2) =
      fun y : ι → ℝ ↦ ∑ i : ι, (y i - uRef i) ^ 2 by ext y; simp] at hraw
  have hsqrt := hsum.sqrt hS_pos.ne'
  have hscaled := hsqrt.const_smul R⁻¹
  have hfun : (R⁻¹ • fun y : ι → ℝ ↦ Real.sqrt (∑ i : ι, (y i - uRef i) ^ 2)) =
      fun y : ι → ℝ ↦ Real.sqrt (∑ i : ι, (y i - uRef i) ^ 2) / R := by
    ext y
    simp [div_eq_inv_mul]
  rw [hfun] at hscaled
  refine hscaled.congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfold : ∑ x : ι, (u x - uRef x) ^ 2 = S := rfl
  rw [hfold]
  field_simp [hsqrtS_ne]

private lemma comp_hasDerivAt_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x v : E} (hf : HasFDerivAt f f' x) :
    HasDerivAt (fun α : ℝ ↦ f (x + α • v)) (f' v) 0 := by
  have hray : HasDerivAt (fun α : ℝ ↦ x + α • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf' : HasFDerivAt f f' (x + (0 : ℝ) • v) := by simpa using hf
  exact hf'.comp_hasDerivAt 0 hray

private lemma update_eq_add_sub_smul_single {ι : Type*} [DecidableEq ι]
    (x : ι → ℝ) (i : ι) (t : ℝ) :
    Function.update x i t = x + (t - x i) • (Pi.single i (1 : ℝ) : ι → ℝ) := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp
  · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]

private lemma hasDerivAt_update_of_single {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) {x : ι → ℝ} {i : ι} {d : ℝ}
    (hsingle : HasDerivAt (fun α : ℝ ↦ f (x + α • Pi.single i (1 : ℝ))) d 0) :
    HasDerivAt (fun t : ℝ ↦ f (Function.update x i t)) d (x i) := by
  have hshift : HasDerivAt (fun t : ℝ ↦ t - x i) 1 (x i) :=
    (hasDerivAt_id (x i)).sub_const (x i)
  have hbase : HasDerivAt (fun α : ℝ ↦ f (x + α • Pi.single i (1 : ℝ))) d (x i - x i) := by
    simpa only [sub_self] using hsingle
  have hcomp := HasDerivAt.comp (h := fun t : ℝ ↦ t - x i) (x i) hbase hshift
  have hfun : ((fun α : ℝ ↦ f (x + α • Pi.single i (1 : ℝ))) ∘ fun t : ℝ ↦ t - x i) =
      fun t : ℝ ↦ f (Function.update x i t) := by
    ext t
    simp only [Function.comp_apply, update_eq_add_sub_smul_single]
  rw [hfun, mul_one] at hcomp
  exact hcomp

private lemma sum_mul_single_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (i : ι) :
    ∑ j : ι, f j * (Pi.single i (1 : ℝ) : ι → ℝ) j = f i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma exists_Ioo_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {L : ℝ}
    (hf : HasDerivAt f L 0) (hL : L < 0) :
    ∃ δ > 0, ∀ α ∈ Set.Ioo 0 δ, f α < f 0 := by
  have hmem : {t : ℝ | t⁻¹ • (f (0 + t) - f 0) < 0} ∈ 𝓝[>] (0 : ℝ) :=
    hf.tendsto_slope_zero_right (Iio_mem_nhds hL)
  rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hmem with ⟨δ, hδ, hsub⟩
  refine ⟨δ, hδ, fun α hα ↦ ?_⟩
  have hslope : α⁻¹ * (f α - f 0) < 0 := by
    simpa only [Set.mem_ofPred_eq, zero_add, smul_eq_mul] using hsub hα
  have hneg : f α - f 0 < 0 := by
    have hmul := mul_lt_mul_of_pos_left hslope hα.1
    rwa [← mul_assoc, mul_inv_cancel₀ hα.1.ne', one_mul, mul_zero] at hmul
  linarith

end CalculusHelpers

section FirstTermGradient

variable {W S : Type*} [Fintype W] [Fintype S]

/-- Analytical coordinate `(x_{ws} - xSeed_{ws}) / (√(∑ (x - xSeed)^2) * √(∑ xSeed^2))` of the
gradient `g^(1)` of the demand discrepancy term `demandDiscrepancy`. -/
noncomputable def firstGradCoord (x xSeed : W × S → ℝ) (ws : W × S) : ℝ :=
  (x ws - xSeed ws) /
    (Real.sqrt (∑ ws' : W × S, (x ws' - xSeed ws') ^ 2) *
      Real.sqrt (∑ ws' : W × S, (xSeed ws') ^ 2))

/-- Definitional expansion of `TrafficDODE.firstGradCoord`. -/
theorem firstGradCoord_def (x xSeed : W × S → ℝ) (ws : W × S) :
    firstGradCoord x xSeed ws =
      (x ws - xSeed ws) /
        (Real.sqrt (∑ ws' : W × S, (x ws' - xSeed ws') ^ 2) *
          Real.sqrt (∑ ws' : W × S, (xSeed ws') ^ 2)) := rfl

/-- At `x = xSeed`, every coordinate of `firstGradCoord` evaluates to `0`. -/
@[simp, grind =]
theorem firstGradCoord_self (xSeed : W × S → ℝ) (ws : W × S) :
    firstGradCoord xSeed xSeed ws = 0 := by
  simp [firstGradCoord_def]

/-- When `xSeed = 0`, `firstGradCoord` evaluates to `0` by real division totalization, matching
the identically zero function `demandDiscrepancy · 0`. -/
@[simp, grind =]
theorem firstGradCoord_zero_right (x : W × S → ℝ) (ws : W × S) :
    firstGradCoord x 0 ws = 0 := by
  simp [firstGradCoord_def]

/-- Exact Fréchet derivative of `demandDiscrepancy · xSeed` at any point `x ≠ xSeed`. -/
theorem hasFDerivAt_demandDiscrepancy {x xSeed : W × S → ℝ} (hx : x ≠ xSeed) :
    HasFDerivAt (fun y ↦ demandDiscrepancy y xSeed)
      (∑ ws : W × S,
        firstGradCoord x xSeed ws •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : W × S ↦ ℝ) ws) x := by
  have hfun : (fun y ↦ demandDiscrepancy y xSeed) =
      fun y : W × S → ℝ ↦
        Real.sqrt (∑ ws : W × S, (y ws - xSeed ws) ^ 2) /
          Real.sqrt (∑ ws : W × S, (xSeed ws) ^ 2) :=
    funext fun y ↦ demandDiscrepancy_eq_sqrt_div y xSeed
  rw [hfun]
  exact (hasFDerivAt_sqrt_sum_sq_div hx).congr_fderiv rfl

/-- Directional derivative of `demandDiscrepancy` along any direction `v` at `x ≠ xSeed`. -/
theorem hasDerivAt_demandDiscrepancy_dir {x xSeed : W × S → ℝ} (hx : x ≠ xSeed)
    (v : W × S → ℝ) :
    HasDerivAt (fun α : ℝ ↦ demandDiscrepancy (x + α • v) xSeed)
      (∑ ws : W × S, firstGradCoord x xSeed ws * v ws) 0 := by
  refine (comp_hasDerivAt_ray (v := v) (hasFDerivAt_demandDiscrepancy hx)).congr_deriv ?_
  simp [sum_apply, smul_eq_mul]

/-- Exact partial derivative of `demandDiscrepancy` along a single coordinate basis vector
`Pi.single ws 1` whenever `x ≠ xSeed`. -/
theorem hasDerivAt_demandDiscrepancy_single [DecidableEq W] [DecidableEq S]
    {x xSeed : W × S → ℝ} (hx : x ≠ xSeed) (ws : W × S) :
    HasDerivAt (fun α : ℝ ↦ demandDiscrepancy (x + α • Pi.single ws 1) xSeed)
      (firstGradCoord x xSeed ws) 0 := by
  simpa only [sum_mul_single_one] using
    hasDerivAt_demandDiscrepancy_dir hx (Pi.single ws (1 : ℝ))

/-- Exact coordinatewise partial derivative of
`t ↦ demandDiscrepancy (Function.update x ws t) xSeed` at `t = x ws` whenever `x ≠ xSeed`. -/
theorem hasDerivAt_demandDiscrepancy_coord [DecidableEq W] [DecidableEq S]
    {x xSeed : W × S → ℝ} (hx : x ≠ xSeed) (ws : W × S) :
    HasDerivAt (fun t ↦ demandDiscrepancy (Function.update x ws t) xSeed)
      (firstGradCoord x xSeed ws) (x ws) :=
  hasDerivAt_update_of_single (fun y ↦ demandDiscrepancy y xSeed)
    (hasDerivAt_demandDiscrepancy_single hx ws)

/-- Non-differentiability of `demandDiscrepancy · xSeed` at the cone apex `x = xSeed` whenever
`xSeed ≠ 0`, establishing that the regularity condition `x ≠ xSeed` is sharp. -/
theorem not_differentiableAt_demandDiscrepancy_self {xSeed : W × S → ℝ} (hx : xSeed ≠ 0) :
    ¬ DifferentiableAt ℝ (fun x ↦ demandDiscrepancy x xSeed) xSeed := by
  intro hdiff
  have hpos : 0 < ∑ ws : W × S, (xSeed ws) ^ 2 := by
    simpa using sum_sq_sub_pos_of_ne hx
  have hsqrt_ne : Real.sqrt (∑ ws : W × S, (xSeed ws) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  have hray_diff : DifferentiableAt ℝ (fun t : ℝ ↦ xSeed + t • xSeed) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const xSeed).const_add xSeed).differentiableAt
  have hcomp : DifferentiableAt ℝ
      ((fun x ↦ demandDiscrepancy x xSeed) ∘ fun t : ℝ ↦ xSeed + t • xSeed) 0 := by
    refine DifferentiableAt.comp 0 ?_ hray_diff
    simpa using hdiff
  have habs : ((fun x ↦ demandDiscrepancy x xSeed) ∘ fun t : ℝ ↦ xSeed + t • xSeed) =
      (abs : ℝ → ℝ) := by
    ext t
    simp only [Function.comp_apply, demandDiscrepancy_eq_sqrt_div, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_sub_cancel_left]
    have hsq : ∑ ws : W × S, (t * xSeed ws) ^ 2 = t ^ 2 * ∑ ws : W × S, (xSeed ws) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ws _ ↦ by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg t), mul_div_cancel_right₀ _ hsqrt_ne, Real.sqrt_sq_eq_abs]
  rw [habs] at hcomp
  exact not_differentiableAt_abs_zero hcomp

/-- Exact differentiability characterization for `demandDiscrepancy · xSeed` when `xSeed ≠ 0`:
it is differentiable at `x` if and only if `x ≠ xSeed`. -/
theorem differentiableAt_demandDiscrepancy_iff {x xSeed : W × S → ℝ} (hx : xSeed ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ demandDiscrepancy y xSeed) x ↔ x ≠ xSeed := by
  refine ⟨fun hd heq ↦ ?_, fun hne ↦ (hasFDerivAt_demandDiscrepancy hne).differentiableAt⟩
  subst heq
  exact not_differentiableAt_demandDiscrepancy_self hx hd

end FirstTermGradient

section SecondTermGradient

section Definitions

variable {W Q S : Type*} [Fintype Q] [Fintype S] [Preorder S]
  [DecidableRel ((· ≤ ·) : S → S → Prop)]

/-- Literal coordinate formula from the printed second-term gradient display, whose second
denominator factor is `√(∑ qr, cObs qr)` without the square exponent on `cObs`. -/
noncomputable def secondGradPaper (p : Q → S → W → S → ℝ) (c cObs : Q × S → ℝ)
    (ws : W × S) : ℝ :=
  (∑ q' : Q, ∑ r' : S with ws.2 ≤ r', (c (q', r') - cObs (q', r')) * p q' r' ws.1 ws.2) /
    (Real.sqrt (∑ qr : Q × S, (c qr - cObs qr) ^ 2) * Real.sqrt (∑ qr : Q × S, cObs qr))

/-- Definitional expansion of `TrafficDODE.secondGradPaper`. -/
theorem secondGradPaper_def (p : Q → S → W → S → ℝ) (c cObs : Q × S → ℝ) (ws : W × S) :
    secondGradPaper p c cObs ws =
      (∑ q' : Q, ∑ r' : S with ws.2 ≤ r', (c (q', r') - cObs (q', r')) * p q' r' ws.1 ws.2) /
        (Real.sqrt (∑ qr : Q × S, (c qr - cObs qr) ^ 2) *
          Real.sqrt (∑ qr : Q × S, cObs qr)) := rfl

/-- At `c = cObs`, `secondGradPaper` vanishes on every coordinate. -/
@[simp, grind =]
theorem secondGradPaper_self (p : Q → S → W → S → ℝ) (cObs : Q × S → ℝ) (ws : W × S) :
    secondGradPaper p cObs cObs ws = 0 := by
  simp [secondGradPaper_def]

/-- Exact coordinate formula for the partial derivative of
`countDiscrepancy (assignMatCounts p x) cObs` with respect to `x_{ws}`, carrying
`√(∑ qr, (cObs qr) ^ 2)` in the second denominator factor. -/
noncomputable def secondGradExact (p : Q → S → W → S → ℝ) (c cObs : Q × S → ℝ)
    (ws : W × S) : ℝ :=
  (∑ q' : Q, ∑ r' : S with ws.2 ≤ r', (c (q', r') - cObs (q', r')) * p q' r' ws.1 ws.2) /
    (Real.sqrt (∑ qr : Q × S, (c qr - cObs qr) ^ 2) * Real.sqrt (∑ qr : Q × S, (cObs qr) ^ 2))

/-- Definitional expansion of `TrafficDODE.secondGradExact`. -/
theorem secondGradExact_def (p : Q → S → W → S → ℝ) (c cObs : Q × S → ℝ) (ws : W × S) :
    secondGradExact p c cObs ws =
      (∑ q' : Q, ∑ r' : S with ws.2 ≤ r', (c (q', r') - cObs (q', r')) * p q' r' ws.1 ws.2) /
        (Real.sqrt (∑ qr : Q × S, (c qr - cObs qr) ^ 2) *
          Real.sqrt (∑ qr : Q × S, (cObs qr) ^ 2)) := rfl

/-- At `c = cObs`, `secondGradExact` vanishes on every coordinate. -/
@[simp, grind =]
theorem secondGradExact_self (p : Q → S → W → S → ℝ) (cObs : Q × S → ℝ) (ws : W × S) :
    secondGradExact p cObs cObs ws = 0 := by
  simp [secondGradExact_def]

/-- Exact characterization of when `secondGradPaper` coincides with `secondGradExact` on a
coordinate with nonzero numerator and `c ≠ cObs` for nonnegative observed counts `cObs`. -/
theorem secondGradPaper_eq_secondGradExact_iff (p : Q → S → W → S → ℝ)
    {c cObs : Q × S → ℝ} {ws : W × S} (hc : c ≠ cObs) (hcObs : ∀ qr, 0 ≤ cObs qr)
    (hnum : (∑ q' : Q, ∑ r' : S with ws.2 ≤ r',
      (c (q', r') - cObs (q', r')) * p q' r' ws.1 ws.2) ≠ 0) :
    secondGradPaper p c cObs ws = secondGradExact p c cObs ws ↔
      ∑ qr : Q × S, cObs qr = ∑ qr : Q × S, (cObs qr) ^ 2 := by
  set N : ℝ := ∑ q' : Q, ∑ r' : S with ws.2 ≤ r',
    (c (q', r') - cObs (q', r')) * p q' r' ws.1 ws.2
  set A : ℝ := Real.sqrt (∑ qr : Q × S, (c qr - cObs qr) ^ 2)
  set S₁ : ℝ := ∑ qr : Q × S, cObs qr
  set S₂ : ℝ := ∑ qr : Q × S, (cObs qr) ^ 2
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (sum_sq_sub_pos_of_ne hc)
  have hS₁_nonneg : 0 ≤ S₁ := Finset.sum_nonneg fun qr _ ↦ hcObs qr
  have hS₂_nonneg : 0 ≤ S₂ := Finset.sum_nonneg fun qr _ ↦ sq_nonneg (cObs qr)
  rw [secondGradPaper_def, secondGradExact_def]
  change N / (A * Real.sqrt S₁) = N / (A * Real.sqrt S₂) ↔ S₁ = S₂
  by_cases hc0 : cObs = 0
  · subst hc0
    simp [S₁, S₂]
  · obtain ⟨qr₀, hqr₀⟩ := Function.ne_iff.mp hc0
    have hpos₀ : 0 < cObs qr₀ := lt_of_le_of_ne (hcObs qr₀) (Ne.symm hqr₀)
    have hS₁_pos : 0 < S₁ := lt_of_lt_of_le hpos₀
      (Finset.single_le_sum (fun qr _ ↦ hcObs qr) (Finset.mem_univ qr₀))
    have hS₂_pos : 0 < S₂ := lt_of_lt_of_le (sq_pos_of_pos hpos₀)
      (Finset.single_le_sum (fun qr _ ↦ sq_nonneg (cObs qr)) (Finset.mem_univ qr₀))
    have hD₁ : A * Real.sqrt S₁ ≠ 0 := (mul_pos hA_pos (Real.sqrt_pos.mpr hS₁_pos)).ne'
    have hD₂ : A * Real.sqrt S₂ ≠ 0 := (mul_pos hA_pos (Real.sqrt_pos.mpr hS₂_pos)).ne'
    constructor
    · intro heq
      have hmul : A * Real.sqrt S₁ = A * Real.sqrt S₂ := by
        have h1 : N * (A * Real.sqrt S₂) = N * (A * Real.sqrt S₁) :=
          (div_eq_div_iff hD₁ hD₂).mp heq
        exact (mul_right_inj' hnum).mp h1.symm
      have hsqrt_eq : Real.sqrt S₁ = Real.sqrt S₂ := (mul_right_inj' hA_pos.ne').mp hmul
      exact (Real.sqrt_inj hS₁_nonneg hS₂_nonneg).mp hsqrt_eq
    · intro hS
      rw [hS]

end Definitions

/-- A finite sum of natural numbers equals the sum of their squares if and only if every summand
lies in `{0, 1}` (i.e., `c i ≤ 1`). -/
theorem sum_nat_eq_sum_sq_iff_le_one {ι : Type*} [Fintype ι] (c : ι → ℕ) :
    ∑ i : ι, c i = ∑ i : ι, (c i) ^ 2 ↔ ∀ i : ι, c i ≤ 1 := by
  have hle : ∀ i : ι, c i ≤ (c i) ^ 2 := fun i ↦ Nat.le_self_pow two_ne_zero (c i)
  constructor
  · intro hsum i
    by_contra hgt
    have hge2 : 2 ≤ c i := Nat.lt_of_not_le hgt
    have hlt_i : c i < (c i) ^ 2 := by nlinarith
    have hlt_sum : ∑ j : ι, c j < ∑ j : ι, (c j) ^ 2 :=
      Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt_i⟩
    exact hlt_sum.ne hsum
  · intro hall
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hall i
    interval_cases c i <;> rfl

/-- Integer-count specialization of `secondGradPaper_eq_secondGradExact_iff`: for natural-number
observed arc counts `cObs : Q × S → ℕ`, `secondGradPaper` agrees with `secondGradExact` on a
coordinate with nonzero numerator and `c ≠ cObs` if and only if `cObs qr ≤ 1` for every `(q, r)`. -/
theorem secondGradPaper_nat_eq_secondGradExact_iff {W Q S : Type*} [Fintype Q] [Fintype S]
    [Preorder S] [DecidableRel ((· ≤ ·) : S → S → Prop)]
    (p : Q → S → W → S → ℝ) {c : Q × S → ℝ} {cObs : Q × S → ℕ} {ws : W × S}
    (hc : c ≠ fun qr ↦ (cObs qr : ℝ))
    (hnum : (∑ q' : Q, ∑ r' : S with ws.2 ≤ r',
      (c (q', r') - (cObs (q', r') : ℝ)) * p q' r' ws.1 ws.2) ≠ 0) :
    secondGradPaper p c (fun qr ↦ (cObs qr : ℝ)) ws =
        secondGradExact p c (fun qr ↦ (cObs qr : ℝ)) ws ↔
      ∀ qr : Q × S, cObs qr ≤ 1 := by
  rw [secondGradPaper_eq_secondGradExact_iff p hc (fun qr ↦ Nat.cast_nonneg (cObs qr)) hnum,
    ← sum_nat_eq_sum_sq_iff_le_one cObs]
  norm_cast

section ChainRule

variable {W Q S : Type*} [Fintype W] [Fintype Q] [Fintype S] [Preorder S]
  [DecidableRel ((· ≤ ·) : S → S → Prop)]

private lemma sum_count_residual_assignMatCounts (p : Q → S → W → S → ℝ)
    (c cObs : Q × S → ℝ) (v : W × S → ℝ) :
    ∑ qr : Q × S, (c qr - cObs qr) * assignMatCounts p v qr =
      ∑ ws : W × S,
        (∑ q' : Q, ∑ r' : S with ws.2 ≤ r',
          (c (q', r') - cObs (q', r')) * p q' r' ws.1 ws.2) * v ws := by
  have hL : ∑ qr : Q × S, (c qr - cObs qr) * assignMatCounts p v qr =
      ∑ qr : Q × S, ∑ ws : W × S,
        if ws.2 ≤ qr.2 then (c qr - cObs qr) * p qr.1 qr.2 ws.1 ws.2 * v ws else 0 := by
    refine Finset.sum_congr rfl fun qr _ ↦ ?_
    rw [assignMatCounts_apply, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs
    · ring
    · ring
  have hR : ∑ ws : W × S,
        (∑ q' : Q, ∑ r' : S with ws.2 ≤ r',
          (c (q', r') - cObs (q', r')) * p q' r' ws.1 ws.2) * v ws =
      ∑ ws : W × S, ∑ qr : Q × S,
        if ws.2 ≤ qr.2 then (c qr - cObs qr) * p qr.1 qr.2 ws.1 ws.2 * v ws else 0 := by
    refine Finset.sum_congr rfl fun ws _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_filter]
  rw [hL, hR, Finset.sum_comm]

/-- Exact Fréchet derivative of `y ↦ countDiscrepancy (assignMatCounts p y) cObs` at any `x` with
`assignMatCounts p x ≠ cObs`. -/
theorem hasFDerivAt_countDiscrepancy_assignMat (p : Q → S → W → S → ℝ)
    {x : W × S → ℝ} {cObs : Q × S → ℝ} (hc : assignMatCounts p x ≠ cObs) :
    HasFDerivAt (fun y ↦ countDiscrepancy (assignMatCounts p y) cObs)
      (∑ ws : W × S,
        secondGradExact p (assignMatCounts p x) cObs ws •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : W × S ↦ ℝ) ws) x := by
  have hout : HasFDerivAt (fun c : Q × S → ℝ ↦ countDiscrepancy c cObs)
      (∑ qr : Q × S,
        ((assignMatCounts p x qr - cObs qr) /
          (Real.sqrt (∑ qr' : Q × S, (assignMatCounts p x qr' - cObs qr') ^ 2) *
            Real.sqrt (∑ qr' : Q × S, (cObs qr') ^ 2))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Q × S ↦ ℝ) qr)
      (assignMatCounts p x) := by
    have hfun : (fun c : Q × S → ℝ ↦ countDiscrepancy c cObs) =
        fun c : Q × S → ℝ ↦
          Real.sqrt (∑ qr : Q × S, (c qr - cObs qr) ^ 2) /
            Real.sqrt (∑ qr : Q × S, (cObs qr) ^ 2) :=
      funext fun c ↦ countDiscrepancy_eq_sqrt_div c cObs
    rw [hfun]
    exact hasFDerivAt_sqrt_sum_sq_div hc
  have hin : HasFDerivAt (assignMatCounts p) (assignMatCountsCLM p) x := by
    have heq : assignMatCounts p = ⇑(assignMatCountsCLM p) :=
      funext fun y ↦ (assignMatCountsCLM_apply p y).symm
    rw [heq]
    exact (assignMatCountsCLM p).hasFDerivAt
  have hcomp := hout.comp x hin
  have hfun_comp : ((fun c ↦ countDiscrepancy c cObs) ∘ assignMatCounts p) =
      fun y ↦ countDiscrepancy (assignMatCounts p y) cObs := rfl
  rw [hfun_comp] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  set D : ℝ := Real.sqrt (∑ qr' : Q × S, (assignMatCounts p x qr' - cObs qr') ^ 2) *
    Real.sqrt (∑ qr' : Q × S, (cObs qr') ^ 2)
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    assignMatCountsCLM_apply, smul_eq_mul, secondGradExact_def]
  calc ∑ qr : Q × S, ((assignMatCounts p x qr - cObs qr) / D) * assignMatCounts p v qr
      = (∑ qr : Q × S, (assignMatCounts p x qr - cObs qr) * assignMatCounts p v qr) / D := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun qr _ ↦ div_mul_eq_mul_div _ _ _
    _ = (∑ ws : W × S,
          (∑ q' : Q, ∑ r' : S with ws.2 ≤ r',
            (assignMatCounts p x (q', r') - cObs (q', r')) * p q' r' ws.1 ws.2) * v ws) / D := by
        rw [sum_count_residual_assignMatCounts]
    _ = ∑ ws : W × S,
          ((∑ q' : Q, ∑ r' : S with ws.2 ≤ r',
            (assignMatCounts p x (q', r') - cObs (q', r')) * p q' r' ws.1 ws.2) / D) * v ws := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun ws _ ↦ (div_mul_eq_mul_div _ _ _).symm

/-- Directional derivative of `countDiscrepancy (assignMatCounts p ·) cObs` along any direction `v`
whenever `assignMatCounts p x ≠ cObs`. -/
theorem hasDerivAt_countDiscrepancy_assignMat_dir (p : Q → S → W → S → ℝ)
    {x : W × S → ℝ} {cObs : Q × S → ℝ} (hc : assignMatCounts p x ≠ cObs) (v : W × S → ℝ) :
    HasDerivAt (fun α : ℝ ↦ countDiscrepancy (assignMatCounts p (x + α • v)) cObs)
      (∑ ws : W × S, secondGradExact p (assignMatCounts p x) cObs ws * v ws) 0 := by
  refine (comp_hasDerivAt_ray (v := v) (hasFDerivAt_countDiscrepancy_assignMat p hc)).congr_deriv ?_
  simp [sum_apply, smul_eq_mul]

/-- Exact partial derivative of `countDiscrepancy (assignMatCounts p ·) cObs` along a single
coordinate basis vector `Pi.single ws 1` whenever `assignMatCounts p x ≠ cObs`. -/
theorem hasDerivAt_countDiscrepancy_assignMat_single [DecidableEq W] [DecidableEq S]
    (p : Q → S → W → S → ℝ) {x : W × S → ℝ} {cObs : Q × S → ℝ}
    (hc : assignMatCounts p x ≠ cObs) (ws : W × S) :
    HasDerivAt (fun α : ℝ ↦ countDiscrepancy (assignMatCounts p (x + α • Pi.single ws 1)) cObs)
      (secondGradExact p (assignMatCounts p x) cObs ws) 0 := by
  simpa only [sum_mul_single_one] using
    hasDerivAt_countDiscrepancy_assignMat_dir p hc (Pi.single ws (1 : ℝ))

/-- Exact coordinatewise partial derivative of
`t ↦ countDiscrepancy (assignMatCounts p (Function.update x ws t)) cObs` at `t = x ws` whenever
`assignMatCounts p x ≠ cObs`. -/
theorem hasDerivAt_countDiscrepancy_assignMat_coord [DecidableEq W] [DecidableEq S]
    (p : Q → S → W → S → ℝ) {x : W × S → ℝ} {cObs : Q × S → ℝ}
    (hc : assignMatCounts p x ≠ cObs) (ws : W × S) :
    HasDerivAt (fun t ↦ countDiscrepancy (assignMatCounts p (Function.update x ws t)) cObs)
      (secondGradExact p (assignMatCounts p x) cObs ws) (x ws) :=
  hasDerivAt_update_of_single (fun y ↦ countDiscrepancy (assignMatCounts p y) cObs)
    (hasDerivAt_countDiscrepancy_assignMat_single p hc ws)

end ChainRule

/-- Concrete positive-demand, positive-integer-count counterexample on `W = Q = S = Fin 1`
satisfying `IsAssignmentMatrix p` (`p = 1`), `x = 6 > 0`, integer observed arc count `cObs = 4 > 0`,
and `assignMatCounts p x ≠ cObs`, where `secondGradExact` (`1 / 4`) is the true partial derivative
while `secondGradPaper` (`1 / 2`) is off by a factor of `2` and fails `HasDerivAt`. -/
theorem exists_secondGradPaper_ne_hasDerivAt :
    ∃ (p : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ)
      (x : Fin 1 × Fin 1 → ℝ)
      (cObsNat : Fin 1 × Fin 1 → ℕ)
      (ws : Fin 1 × Fin 1),
      let cObs : Fin 1 × Fin 1 → ℝ := fun qr ↦ (cObsNat qr : ℝ)
      IsAssignmentMatrix p ∧
      (∀ ws', 0 < x ws') ∧
      (∀ qr, 0 < cObsNat qr) ∧
      assignMatCounts p x ≠ cObs ∧
      secondGradExact p (assignMatCounts p x) cObs ws = 1 / 4 ∧
      secondGradPaper p (assignMatCounts p x) cObs ws = 1 / 2 ∧
      secondGradPaper p (assignMatCounts p x) cObs ws ≠
        secondGradExact p (assignMatCounts p x) cObs ws ∧
      HasDerivAt (fun α : ℝ ↦ countDiscrepancy (assignMatCounts p (x + α • Pi.single ws 1)) cObs)
        (secondGradExact p (assignMatCounts p x) cObs ws) 0 ∧
      ¬ HasDerivAt (fun α : ℝ ↦ countDiscrepancy (assignMatCounts p (x + α • Pi.single ws 1)) cObs)
        (secondGradPaper p (assignMatCounts p x) cObs ws) 0 := by
  let p : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ _ ↦ 1
  let x : Fin 1 × Fin 1 → ℝ := fun _ ↦ 6
  let cObsNat : Fin 1 × Fin 1 → ℕ := fun _ ↦ 4
  let cObs : Fin 1 × Fin 1 → ℝ := fun qr ↦ (cObsNat qr : ℝ)
  let ws : Fin 1 × Fin 1 := (0, 0)
  have hp : IsAssignmentMatrix p := by
    rw [isAssignmentMatrix_iff]
    intro _ _ _ _
    norm_num [p]
  have hc_eval : ∀ qr : Fin 1 × Fin 1, assignMatCounts p x qr = 6 := by
    intro qr
    have hqr : qr = (0, 0) := Subsingleton.elim _ _
    subst hqr
    simp [assignMatCounts_apply, p, x]
  have hc_ne : assignMatCounts p x ≠ cObs := by
    intro h
    have h0 := congrFun h (0, 0)
    rw [hc_eval (0, 0)] at h0
    norm_num [cObs, cObsNat] at h0
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexact : secondGradExact p (assignMatCounts p x) cObs ws = 1 / 4 := by
    rw [secondGradExact_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.sum_filter, Fin.sum_univ_one, Fin.isValue, le_refl, ↓reduceIte,
      hc_eval, cObs, cObsNat, Nat.cast_ofNat, p, ws]
    norm_num [hsqrt4, hsqrt16]
  have hpaper : secondGradPaper p (assignMatCounts p x) cObs ws = 1 / 2 := by
    rw [secondGradPaper_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.sum_filter, Fin.sum_univ_one, Fin.isValue, le_refl, ↓reduceIte,
      hc_eval, cObs, cObsNat, Nat.cast_ofNat, p, ws]
    norm_num [hsqrt4]
  have hne_grad : secondGradPaper p (assignMatCounts p x) cObs ws ≠
      secondGradExact p (assignMatCounts p x) cObs ws := by
    rw [hpaper, hexact]
    norm_num
  have hderiv := hasDerivAt_countDiscrepancy_assignMat_single p hc_ne ws
  refine ⟨p, x, cObsNat, ws, hp, fun _ ↦ by norm_num [x], fun _ ↦ by decide,
    hc_ne, hexact, hpaper, hne_grad, hderiv, fun hbad ↦ ?_⟩
  exact hne_grad (hbad.unique hderiv)

end SecondTermGradient

section CombinedObjectiveGradientAndDescent

variable {W Q S : Type*} [Fintype W] [Fintype Q] [Fintype S] [Preorder S]
  [DecidableRel ((· ≤ ·) : S → S → Prop)]

/-- Exact gradient vector `ω₁ * g^(1) + ω₂ * g^(2)` of the assignment-matrix DODE objective using
`secondGradExact`. -/
noncomputable def amGradExact (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ)
    (x xSeed : W × S → ℝ) (cObs : Q × S → ℝ) : W × S → ℝ :=
  fun ws ↦ ω₁ * firstGradCoord x xSeed ws +
    ω₂ * secondGradExact p (assignMatCounts p x) cObs ws

/-- Definitional expansion of `TrafficDODE.amGradExact`. -/
theorem amGradExact_def (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ)
    (x xSeed : W × S → ℝ) (cObs : Q × S → ℝ) :
    amGradExact ω₁ ω₂ p x xSeed cObs =
      fun ws ↦ ω₁ * firstGradCoord x xSeed ws +
        ω₂ * secondGradExact p (assignMatCounts p x) cObs ws := rfl

/-- Coordinatewise evaluation of `TrafficDODE.amGradExact`. -/
theorem amGradExact_apply (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ)
    (x xSeed : W × S → ℝ) (cObs : Q × S → ℝ) (ws : W × S) :
    amGradExact ω₁ ω₂ p x xSeed cObs ws =
      ω₁ * firstGradCoord x xSeed ws +
        ω₂ * secondGradExact p (assignMatCounts p x) cObs ws := rfl

/-- Literal combined gradient vector formed using `secondGradPaper`. -/
noncomputable def amGradPaper (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ)
    (x xSeed : W × S → ℝ) (cObs : Q × S → ℝ) : W × S → ℝ :=
  fun ws ↦ ω₁ * firstGradCoord x xSeed ws +
    ω₂ * secondGradPaper p (assignMatCounts p x) cObs ws

/-- Definitional expansion of `TrafficDODE.amGradPaper`. -/
theorem amGradPaper_def (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ)
    (x xSeed : W × S → ℝ) (cObs : Q × S → ℝ) :
    amGradPaper ω₁ ω₂ p x xSeed cObs =
      fun ws ↦ ω₁ * firstGradCoord x xSeed ws +
        ω₂ * secondGradPaper p (assignMatCounts p x) cObs ws := rfl

/-- Coordinatewise evaluation of `TrafficDODE.amGradPaper`. -/
theorem amGradPaper_apply (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ)
    (x xSeed : W × S → ℝ) (cObs : Q × S → ℝ) (ws : W × S) :
    amGradPaper ω₁ ω₂ p x xSeed cObs ws =
      ω₁ * firstGradCoord x xSeed ws +
        ω₂ * secondGradPaper p (assignMatCounts p x) cObs ws := rfl

/-- Exact steepest-descent direction `-amGradExact` for the assignment-matrix DODE objective. -/
noncomputable def amDescentDirExact (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ)
    (x xSeed : W × S → ℝ) (cObs : Q × S → ℝ) : W × S → ℝ :=
  -amGradExact ω₁ ω₂ p x xSeed cObs

/-- Definitional expansion of `TrafficDODE.amDescentDirExact`. -/
theorem amDescentDirExact_def (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ)
    (x xSeed : W × S → ℝ) (cObs : Q × S → ℝ) :
    amDescentDirExact ω₁ ω₂ p x xSeed cObs = -amGradExact ω₁ ω₂ p x xSeed cObs := rfl

/-- Coordinatewise evaluation of `TrafficDODE.amDescentDirExact`. -/
@[simp, grind =]
theorem amDescentDirExact_apply (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ)
    (x xSeed : W × S → ℝ) (cObs : Q × S → ℝ) (ws : W × S) :
    amDescentDirExact ω₁ ω₂ p x xSeed cObs ws =
      -amGradExact ω₁ ω₂ p x xSeed cObs ws := rfl

/-- Literal descent direction `-amGradPaper` formed using `secondGradPaper`. -/
noncomputable def amDescentDirPaper (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ)
    (x xSeed : W × S → ℝ) (cObs : Q × S → ℝ) : W × S → ℝ :=
  -amGradPaper ω₁ ω₂ p x xSeed cObs

/-- Definitional expansion of `TrafficDODE.amDescentDirPaper`. -/
theorem amDescentDirPaper_def (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ)
    (x xSeed : W × S → ℝ) (cObs : Q × S → ℝ) :
    amDescentDirPaper ω₁ ω₂ p x xSeed cObs = -amGradPaper ω₁ ω₂ p x xSeed cObs := rfl

/-- Coordinatewise evaluation of `TrafficDODE.amDescentDirPaper`. -/
@[simp, grind =]
theorem amDescentDirPaper_apply (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ)
    (x xSeed : W × S → ℝ) (cObs : Q × S → ℝ) (ws : W × S) :
    amDescentDirPaper ω₁ ω₂ p x xSeed cObs ws =
      -amGradPaper ω₁ ω₂ p x xSeed cObs ws := rfl

/-- Exact Fréchet derivative of the assignment-matrix DODE objective whenever `x ≠ xSeed` and
`assignMatCounts p x ≠ cObs`. -/
theorem hasFDerivAt_dodeObjective_assignMat (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ)
    {x xSeed : W × S → ℝ} {cObs : Q × S → ℝ}
    (hx : x ≠ xSeed) (hc : assignMatCounts p x ≠ cObs) :
    HasFDerivAt (dodeObjective ω₁ ω₂ xSeed cObs (assignMatCounts p))
      (∑ ws : W × S,
        amGradExact ω₁ ω₂ p x xSeed cObs ws •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : W × S ↦ ℝ) ws) x := by
  have hfun : dodeObjective ω₁ ω₂ xSeed cObs (assignMatCounts p) =
      fun y ↦ ω₁ • demandDiscrepancy y xSeed +
        ω₂ • countDiscrepancy (assignMatCounts p y) cObs :=
    funext fun y ↦ by rw [dodeObjective_def, smul_eq_mul, smul_eq_mul]
  rw [hfun]
  have h1 := (hasFDerivAt_demandDiscrepancy hx).const_smul ω₁
  have h2 := (hasFDerivAt_countDiscrepancy_assignMat p hc).const_smul ω₂
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, amGradExact_apply]
  refine Finset.sum_congr rfl fun ws _ ↦ ?_
  ring

/-- Directional derivative of `dodeObjective` under `assignMatCounts p` along any direction `d`
whenever `x ≠ xSeed` and `assignMatCounts p x ≠ cObs`. -/
theorem hasDerivAt_dodeObjective_assignMat_dir (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ)
    {x xSeed : W × S → ℝ} {cObs : Q × S → ℝ}
    (hx : x ≠ xSeed) (hc : assignMatCounts p x ≠ cObs) (d : W × S → ℝ) :
    HasDerivAt (fun α : ℝ ↦ dodeObjective ω₁ ω₂ xSeed cObs (assignMatCounts p) (x + α • d))
      (∑ ws : W × S, amGradExact ω₁ ω₂ p x xSeed cObs ws * d ws) 0 := by
  refine (comp_hasDerivAt_ray (v := d)
    (hasFDerivAt_dodeObjective_assignMat ω₁ ω₂ p hx hc)).congr_deriv ?_
  simp [sum_apply, smul_eq_mul]

/-- Exact partial derivative of `dodeObjective` under `assignMatCounts p` along a single coordinate
basis vector `Pi.single ws 1` whenever `x ≠ xSeed` and `assignMatCounts p x ≠ cObs`. -/
theorem hasDerivAt_dodeObjective_assignMat_single [DecidableEq W] [DecidableEq S]
    (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ) {x xSeed : W × S → ℝ} {cObs : Q × S → ℝ}
    (hx : x ≠ xSeed) (hc : assignMatCounts p x ≠ cObs) (ws : W × S) :
    HasDerivAt
      (fun α : ℝ ↦ dodeObjective ω₁ ω₂ xSeed cObs (assignMatCounts p) (x + α • Pi.single ws 1))
      (amGradExact ω₁ ω₂ p x xSeed cObs ws) 0 := by
  simpa only [sum_mul_single_one] using
    hasDerivAt_dodeObjective_assignMat_dir ω₁ ω₂ p hx hc (Pi.single ws (1 : ℝ))

/-- Directional derivative of `dodeObjective` along `amDescentDirExact` at `α = 0` equals the
negative squared Euclidean norm `-∑ ws, (amGradExact ... ws) ^ 2`. -/
theorem hasDerivAt_dodeObjective_amDescentDirExact (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ)
    {x xSeed : W × S → ℝ} {cObs : Q × S → ℝ}
    (hx : x ≠ xSeed) (hc : assignMatCounts p x ≠ cObs) :
    HasDerivAt
      (fun α : ℝ ↦ dodeObjective ω₁ ω₂ xSeed cObs (assignMatCounts p)
        (x + α • amDescentDirExact ω₁ ω₂ p x xSeed cObs))
      (-∑ ws : W × S, (amGradExact ω₁ ω₂ p x xSeed cObs ws) ^ 2) 0 := by
  refine (hasDerivAt_dodeObjective_assignMat_dir ω₁ ω₂ p hx hc
    (amDescentDirExact ω₁ ω₂ p x xSeed cObs)).congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ws _ ↦ ?_
  rw [amDescentDirExact_apply]
  ring

/-- Strict local descent along `amDescentDirExact`: whenever `x ≠ xSeed`,
`assignMatCounts p x ≠ cObs`, and `amGradExact ω₁ ω₂ p x xSeed cObs ≠ 0`, the directional
derivative at `α = 0` is `-∑ ws, (amGradExact ... ws) ^ 2 < 0` and there exists `δ > 0` such that
every step size `α ∈ (0, δ)` strictly decreases `dodeObjective`. -/
theorem strict_descent_amDescentDirExact (ω₁ ω₂ : ℝ) (p : Q → S → W → S → ℝ)
    {x xSeed : W × S → ℝ} {cObs : Q × S → ℝ}
    (hx : x ≠ xSeed) (hc : assignMatCounts p x ≠ cObs)
    (hg : amGradExact ω₁ ω₂ p x xSeed cObs ≠ 0) :
    HasDerivAt
      (fun α : ℝ ↦ dodeObjective ω₁ ω₂ xSeed cObs (assignMatCounts p)
        (x + α • amDescentDirExact ω₁ ω₂ p x xSeed cObs))
      (-∑ ws : W × S, (amGradExact ω₁ ω₂ p x xSeed cObs ws) ^ 2) 0 ∧
    -∑ ws : W × S, (amGradExact ω₁ ω₂ p x xSeed cObs ws) ^ 2 < 0 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Set.Ioo (0 : ℝ) δ,
      dodeObjective ω₁ ω₂ xSeed cObs (assignMatCounts p)
        (x + α • amDescentDirExact ω₁ ω₂ p x xSeed cObs) <
      dodeObjective ω₁ ω₂ xSeed cObs (assignMatCounts p) x := by
  have hderiv := hasDerivAt_dodeObjective_amDescentDirExact ω₁ ω₂ p hx hc
  have hpos : 0 < ∑ ws : W × S, (amGradExact ω₁ ω₂ p x xSeed cObs ws) ^ 2 := by
    simpa using sum_sq_sub_pos_of_ne hg
  have hneg : -∑ ws : W × S, (amGradExact ω₁ ω₂ p x xSeed cObs ws) ^ 2 < 0 :=
    neg_lt_zero.mpr hpos
  rcases exists_Ioo_lt_of_hasDerivAt_neg hderiv hneg with ⟨δ, hδ, hlt⟩
  refine ⟨hderiv, hneg, δ, hδ, fun α hα ↦ ?_⟩
  simpa using hlt α hα

end CombinedObjectiveGradientAndDescent

section MultiIntervalWitness

/-- Non-vacuity witness on a 2-OD, 2-sensor, 2-interval (`Fin 2`) causal traffic assignment
instance with `IsAssignmentMatrix p`, positive demands `x`, positive seed demands `xSeed`,
positive integer observed counts `cObs ≥ 2`, non-constant causal counts across time intervals,
`amGradExact ≠ 0`, `amDescentDirPaper ≠ amDescentDirExact`, and strict objective decrease along
`gradientUpdateStep x (amDescentDirExact ...) α` for all `α ∈ (0, δ)`. -/
theorem exists_amDescentDirExact_strict_descent_witness :
    ∃ (p : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
      (x xSeed : Fin 2 × Fin 2 → ℝ)
      (cObsNat : Fin 2 × Fin 2 → ℕ),
      let cObs : Fin 2 × Fin 2 → ℝ := fun qr ↦ (cObsNat qr : ℝ)
      IsAssignmentMatrix p ∧
      (∀ ws, 0 < x ws ∧ 0 < xSeed ws) ∧
      (∀ qr, 2 ≤ cObsNat qr) ∧
      assignMatCounts p x (0, 0) ≠ assignMatCounts p x (0, 1) ∧
      x ≠ xSeed ∧
      assignMatCounts p x ≠ cObs ∧
      amGradExact (1 / 2) (1 / 2) p x xSeed cObs ≠ 0 ∧
      amDescentDirPaper (1 / 2) (1 / 2) p x xSeed cObs ≠
        amDescentDirExact (1 / 2) (1 / 2) p x xSeed cObs ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Set.Ioo (0 : ℝ) δ,
        dodeObjective (1 / 2) (1 / 2) xSeed cObs (assignMatCounts p)
          (gradientUpdateStep x (amDescentDirExact (1 / 2) (1 / 2) p x xSeed cObs) α) <
        dodeObjective (1 / 2) (1 / 2) xSeed cObs (assignMatCounts p) x := by
  let p : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun q _ w _ ↦ if q = w then 1 / 2 else 0
  let x : Fin 2 × Fin 2 → ℝ := fun _ ↦ 8
  let xSeed : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
  let cObsNat : Fin 2 × Fin 2 → ℕ := fun _ ↦ 2
  let cObs : Fin 2 × Fin 2 → ℝ := fun qr ↦ (cObsNat qr : ℝ)
  have hp : IsAssignmentMatrix p := by
    rw [isAssignmentMatrix_iff]
    intro q _ w _
    by_cases hqw : q = w
    · simp only [p, hqw, ↓reduceIte]; norm_num
    · simp [p, hqw]
  have hc00 : assignMatCounts p x (0, 0) = 4 := by
    simp only [assignMatCounts_apply, Finset.sum_filter, Fin.sum_univ_two, Fin.isValue,
      Fin.le_iff_val_le_val, Fin.val_zero, Fin.val_one, p, x]
    norm_num
  have hc01 : assignMatCounts p x (0, 1) = 8 := by
    simp only [assignMatCounts_apply, Finset.sum_filter, Fin.sum_univ_two, Fin.isValue,
      Fin.le_iff_val_le_val, Fin.val_zero, Fin.val_one, p, x]
    norm_num
  have hc_causal : assignMatCounts p x (0, 0) ≠ assignMatCounts p x (0, 1) := by
    rw [hc00, hc01]
    norm_num
  have hx_ne : x ≠ xSeed := by
    intro h
    have h0 := congrFun h (0, 0)
    norm_num [x, xSeed] at h0
  have hc_ne : assignMatCounts p x ≠ cObs := by
    intro h
    have h0 := congrFun h (0, 0)
    rw [hc00] at h0
    norm_num [cObs, cObsNat] at h0
  have hnum00_pos : 0 < ∑ q' : Fin 2, ∑ r' : Fin 2 with (0 : Fin 2) ≤ r',
      (assignMatCounts p x (q', r') - cObs (q', r')) * p q' r' 0 0 := by
    simp only [Finset.sum_filter, Fin.sum_univ_two, Fin.isValue, Fin.le_iff_val_le_val,
      Fin.val_zero, Fin.val_one, hc00, hc01, cObs, cObsNat, Nat.cast_ofNat, p]
    norm_num
  have hg1_pos : 0 < firstGradCoord x xSeed (0, 0) := by
    rw [firstGradCoord_def]
    have hden1 : 0 < Real.sqrt (∑ ws' : Fin 2 × Fin 2, (x ws' - xSeed ws') ^ 2) :=
      Real.sqrt_pos.mpr (sum_sq_sub_pos_of_ne hx_ne)
    have hden2 : 0 < Real.sqrt (∑ ws' : Fin 2 × Fin 2, (xSeed ws') ^ 2) := by
      refine Real.sqrt_pos.mpr ?_
      have h0 : 0 < (xSeed (0, 0)) ^ 2 := by norm_num [xSeed]
      exact lt_of_lt_of_le h0
        (Finset.single_le_sum (fun ws' _ ↦ sq_nonneg (xSeed ws')) (Finset.mem_univ (0, 0)))
    exact div_pos (by norm_num [x, xSeed]) (mul_pos hden1 hden2)
  have hg2_pos : 0 < secondGradExact p (assignMatCounts p x) cObs (0, 0) := by
    rw [secondGradExact_def]
    have hden1 : 0 < Real.sqrt (∑ qr : Fin 2 × Fin 2, (assignMatCounts p x qr - cObs qr) ^ 2) :=
      Real.sqrt_pos.mpr (sum_sq_sub_pos_of_ne hc_ne)
    have hden2 : 0 < Real.sqrt (∑ qr : Fin 2 × Fin 2, (cObs qr) ^ 2) := by
      refine Real.sqrt_pos.mpr ?_
      have h0 : 0 < (cObs (0, 0)) ^ 2 := by norm_num [cObs, cObsNat]
      exact lt_of_lt_of_le h0
        (Finset.single_le_sum (fun qr _ ↦ sq_nonneg (cObs qr)) (Finset.mem_univ (0, 0)))
    exact div_pos hnum00_pos (mul_pos hden1 hden2)
  have hg_ne : amGradExact (1 / 2) (1 / 2) p x xSeed cObs ≠ 0 := by
    intro h
    have h0 := congrFun h (0, 0)
    rw [amGradExact_apply, Pi.zero_apply] at h0
    linarith
  have hg2_ne : secondGradPaper p (assignMatCounts p x) cObs (0, 0) ≠
      secondGradExact p (assignMatCounts p x) cObs (0, 0) := by
    intro heq
    have hle := (secondGradPaper_nat_eq_secondGradExact_iff p hc_ne hnum00_pos.ne').mp heq (0, 0)
    norm_num [cObsNat] at hle
  have hdir_ne : amDescentDirPaper (1 / 2) (1 / 2) p x xSeed cObs ≠
      amDescentDirExact (1 / 2) (1 / 2) p x xSeed cObs := by
    intro heq
    have h0 := congrFun heq (0, 0)
    rw [amDescentDirPaper_apply, amDescentDirExact_apply, amGradPaper_apply,
      amGradExact_apply] at h0
    exact hg2_ne (by linarith)
  rcases (strict_descent_amDescentDirExact (1 / 2) (1 / 2) p hx_ne hc_ne hg_ne).2.2 with
    ⟨δ, hδ, hdesc⟩
  refine ⟨p, x, xSeed, cObsNat, hp,
    fun _ ↦ ⟨by norm_num [x], by norm_num [xSeed]⟩,
    fun _ ↦ by norm_num [cObsNat],
    hc_causal, hx_ne, hc_ne, hg_ne, hdir_ne, δ, hδ, fun α hα ↦ ?_⟩
  rw [gradientUpdateStep_def]
  exact hdesc α hα

end MultiIntervalWitness

end Papers.arxiv_2202_00099.TrafficDODE
