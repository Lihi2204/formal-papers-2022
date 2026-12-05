module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wu, Mario E. Villanueva, Boris Houska,
   "Ambiguity Tube MPC", arXiv:2206.09085, https://arxiv.org/abs/2206.09085. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09085.LinearLyapunov
public import Papers.arxiv_2206_09085.MPCFeedback

/-!
# Linear Stochastic Systems, Parametric Affine Policies, and Shifted Disturbances

This module formalizes Section 4.1 (`\label{sec::implementation}`, lines 794–832) of
Wu–Villanueva–Houska (`arXiv:2206.09085`) on genuine `Mathlib` and `TauCeti` carriers:

1. **Projected linear discrete-time dynamics**:
   `linearNominalStep` ($\hat{f}(x, u, w) = A x + B u + w$), `linearProjStep`
   ($f = \mathrm{proj}_X \circ \hat{f}$), and joint triple-product Lipschitz bounds
   `lipschitzWith_linearNominalStep` and `lipschitzWith_linearProjStep`.
2. **Parametric affine ancillary policies**:
   `parametricAffinePolicy` ($\mu[u_{\mathrm{c}}](x) = u_{\mathrm{c}} + K x$), compact set
   `parametricAffinePolicySet`, and `AncillaryFamily` instantiation `parametricAffineFamily`.
3. **Shifted disturbance ambiguity sets and remarks**:
   `shiftedDisturbance` ($\omega[w_{\mathrm{c}}]$), `shiftedDisturbanceSet` ($\Omega$),
   forward-invariant projection elimination `linearProjStep_parametricAffine_eq_of_invariant`,
   and nonlinear perturbation overestimation `nonlinear_disturbance_enclosed`
   (`\label{rem::nonlinear}`).

## Main declarations

- `Papers.«arxiv-2206.09085».linearNominalStep`, `Papers.«arxiv-2206.09085».linearProjStep`,
  `Papers.«arxiv-2206.09085».linearSystemLipConst`,
  `Papers.«arxiv-2206.09085».lipschitzWith_linearNominalStep`,
  `Papers.«arxiv-2206.09085».lipschitzWith_linearProjStep`.
- `Papers.«arxiv-2206.09085».parametricAffinePolicy`,
  `Papers.«arxiv-2206.09085».parametricAffinePolicySet`,
  `Papers.«arxiv-2206.09085».parametricAffineFamily`.
- `Papers.«arxiv-2206.09085».shiftedDisturbance`,
  `Papers.«arxiv-2206.09085».shiftedDisturbanceSet`,
  `Papers.«arxiv-2206.09085».linearProjStep_parametricAffine_eq_of_invariant`,
  `Papers.«arxiv-2206.09085».nonlinear_disturbance_mem_shiftedDisturbanceSet`,
  `Papers.«arxiv-2206.09085».nonlinear_disturbance_enclosed`.

## Source correspondence

- `paper.tex` (`arXiv:2206.09085`), Section 4.1
  (`\label{sec::implementation}`, lines 794–832), including Remark 7 (forward invariance) and
  Remark 8 (`\label{rem::nonlinear}`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Matrix NNReal Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2206_09085

section LinearSystemAndDisturbance

/-- Nominal linear discrete-time dynamics $\hat{f}(x, u, w) = A x + B u + w$. -/
@[expose] def linearNominalStep {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu))
    (w : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin nx) :=
  WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp) + w

theorem linearNominalStep_def {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ) :
    linearNominalStep A B = fun x u w ↦ WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp) + w := rfl

@[simp]
theorem linearNominalStep_apply {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu))
    (w : EuclideanSpace ℝ (Fin nx)) :
    linearNominalStep A B x u w = WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp) + w := rfl

/-- Projected linear discrete-time dynamics $f = \mathrm{proj}_X \circ \hat{f}$ on convex compact
`X`. -/
@[expose] def linearProjStep {nx nu : ℕ} (X : EuclideanDomain nx)
    (hX : Convex ℝ (X : Set (EuclideanSpace ℝ (Fin nx))))
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {U : EuclideanDomain nu} {W : EuclideanDomain nx}
    (x : ↥X) (u : ↥U) (w : ↥W) : ↥X :=
  projEuclideanDomain X hX (linearNominalStep A B x.1 u.1 w.1)

theorem linearProjStep_def {nx nu : ℕ} (X : EuclideanDomain nx)
    (hX : Convex ℝ (X : Set (EuclideanSpace ℝ (Fin nx))))
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {U : EuclideanDomain nu} {W : EuclideanDomain nx} :
    linearProjStep (U := U) (W := W) X hX A B =
      fun x u w ↦ projEuclideanDomain X hX (linearNominalStep A B x.1 u.1 w.1) := rfl

@[simp]
theorem linearProjStep_apply {nx nu : ℕ} (X : EuclideanDomain nx)
    (hX : Convex ℝ (X : Set (EuclideanSpace ℝ (Fin nx))))
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {U : EuclideanDomain nu} {W : EuclideanDomain nx}
    (x : ↥X) (u : ↥U) (w : ↥W) :
    linearProjStep X hX A B x u w =
      projEuclideanDomain X hX (linearNominalStep A B x.1 u.1 w.1) := rfl

/-- Lipschitz constant for `linearNominalStep` and `linearProjStep`. -/
@[expose] def linearSystemLipConst {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ) : ℝ≥0 :=
  max ‖A‖₊ (max ‖B‖₊ 1)

theorem linearSystemLipConst_def {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ) :
    linearSystemLipConst A B = max ‖A‖₊ (max ‖B‖₊ 1) := rfl

/-- Global triple-product Lipschitz continuity of `linearNominalStep`. -/
theorem lipschitzWith_linearNominalStep {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nx} :
    LipschitzWith (linearSystemLipConst A B)
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦
        linearNominalStep A B z.ofLp.1.1 z.ofLp.2.ofLp.1.1 z.ofLp.2.ofLp.2.1) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [dist_toLp_one_prod a.ofLp.1 b.ofLp.1 a.ofLp.2 b.ofLp.2,
    dist_toLp_one_prod a.ofLp.2.ofLp.1 b.ofLp.2.ofLp.1 a.ofLp.2.ofLp.2 b.ofLp.2.ofLp.2,
    dist_eq_norm]
  set x₁ := a.ofLp.1; set x₂ := b.ofLp.1
  set u₁ := a.ofLp.2.ofLp.1; set u₂ := b.ofLp.2.ofLp.1
  set w₁ := a.ofLp.2.ofLp.2; set w₂ := b.ofLp.2.ofLp.2
  let LA := (Matrix.toEuclideanLin A).toContinuousLinearMap
  let LB := (Matrix.toEuclideanLin B).toContinuousLinearMap
  have hLA : (LA (x₁.1 - x₂.1)).ofLp = A *ᵥ (x₁.1 - x₂.1).ofLp := by
    ext j; simp [LA, Matrix.toLpLin_apply]
  have hLB : (LB (u₁.1 - u₂.1)).ofLp = B *ᵥ (u₁.1 - u₂.1).ofLp := by
    ext j; simp [LB, Matrix.toLpLin_apply]
  have hsub : linearNominalStep A B x₁.1 u₁.1 w₁.1 - linearNominalStep A B x₂.1 u₂.1 w₂.1 =
      LA (x₁.1 - x₂.1) + LB (u₁.1 - u₂.1) + (w₁.1 - w₂.1) := by
    ext i
    simp only [linearNominalStep_apply, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply,
      Pi.add_apply, hLA, hLB, Matrix.mulVec_sub]
    ring
  rw [hsub]
  set K := linearSystemLipConst A B
  have hKA : ‖LA‖ ≤ (K : ℝ) := by
    have hnorm : ‖LA‖ = ‖A‖ := (Matrix.l2_opNorm_def A).symm
    rw [hnorm]
    exact_mod_cast le_max_left ‖A‖₊ (max ‖B‖₊ 1)
  have hKB : ‖LB‖ ≤ (K : ℝ) := by
    have hnorm : ‖LB‖ = ‖B‖ := (Matrix.l2_opNorm_def B).symm
    rw [hnorm]
    exact_mod_cast (le_max_left ‖B‖₊ 1).trans (le_max_right _ _)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (le_max_right ‖B‖₊ 1).trans (le_max_right _ _)
  calc ‖LA (x₁.1 - x₂.1) + LB (u₁.1 - u₂.1) + (w₁.1 - w₂.1)‖
      ≤ ‖LA (x₁.1 - x₂.1)‖ + ‖LB (u₁.1 - u₂.1)‖ + ‖w₁.1 - w₂.1‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖LA‖ * dist x₁ x₂ + ‖LB‖ * dist u₁ u₂ + 1 * dist w₁ w₂ := by
        rw [one_mul, Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
          dist_eq_norm, dist_eq_norm, dist_eq_norm]
        exact add_le_add (add_le_add (LA.le_opNorm _) (LB.le_opNorm _)) le_rfl
    _ ≤ (K : ℝ) * dist x₁ x₂ + (K : ℝ) * dist u₁ u₂ + (K : ℝ) * dist w₁ w₂ := by gcongr
    _ = (K : ℝ) * (dist x₁ x₂ + (dist u₁ u₂ + dist w₁ w₂)) := by ring

/-- Global triple-product Lipschitz continuity of `linearProjStep`. -/
theorem lipschitzWith_linearProjStep {nx nu : ℕ} (X : EuclideanDomain nx)
    (hX : Convex ℝ (X : Set (EuclideanSpace ℝ (Fin nx))))
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {U : EuclideanDomain nu} {W : EuclideanDomain nx} :
    LipschitzWith (linearSystemLipConst A B)
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦
        linearProjStep X hX A B z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2) := by
  simpa only [linearProjStep_apply] using
    lipschitzWith_projEuclideanDomain_comp X hX
      (fRaw := fun (x : ↥X) (u : ↥U) (w : ↥W) ↦ linearNominalStep A B x.1 u.1 w.1)
      (lipschitzWith_linearNominalStep A B)

/-- Parametric affine ancillary policy $\mu[u_{\mathrm{c}}](x) = u_{\mathrm{c}} + K x$. -/
@[expose] def parametricAffinePolicy {nx nu : ℕ} (X : EuclideanDomain nx) (U : EuclideanDomain nu)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (hUc_mem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (uc : ↥Uc) : LipPolicy X U :=
  affineLipPolicy K uc.1 fun x hx ↦ by
    have heq : affineFun K uc.1 x = WithLp.toLp 2 (uc.1.ofLp + K *ᵥ x.ofLp) := by
      ext i; simp [affineFun_def, add_comm]
    rw [heq]
    exact hUc_mem x hx uc.1 uc.2

theorem parametricAffinePolicy_def {nx nu : ℕ} (X : EuclideanDomain nx) (U : EuclideanDomain nu)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (hUc_mem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (uc : ↥Uc) :
    parametricAffinePolicy X U K Uc hUc_mem uc =
      affineLipPolicy K uc.1 fun x hx ↦ by
        have heq : affineFun K uc.1 x = WithLp.toLp 2 (uc.1.ofLp + K *ᵥ x.ofLp) := by
          ext i; simp [affineFun_def, add_comm]
        rw [heq]; exact hUc_mem x hx uc.1 uc.2 := rfl

@[simp]
theorem parametricAffinePolicy_apply {nx nu : ℕ} (X : EuclideanDomain nx)
    (U : EuclideanDomain nu) (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (hUc_mem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (uc : ↥Uc) (x : ↥X) :
    (parametricAffinePolicy X U K Uc hUc_mem uc x).1 =
      WithLp.toLp 2 (uc.1.ofLp + K *ᵥ x.1.ofLp) := by
  ext i; simp [parametricAffinePolicy, affineLipPolicy_apply, affineFun_def, add_comm]

/-- Compact set $\mathcal{U} = \{\mu[u_{\mathrm{c}}] \mid u_{\mathrm{c}} \in U_{\mathrm{c}}\}$ of
parametric affine policies. -/
@[expose] def parametricAffinePolicySet {nx nu : ℕ} (X : EuclideanDomain nx)
    (U : EuclideanDomain nu) (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (hUc_mem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu)))) :
    Set (LipPolicy X U) :=
  Set.range (parametricAffinePolicy X U K Uc hUc_mem)

@[simp]
theorem mem_parametricAffinePolicySet_iff {nx nu : ℕ} (X : EuclideanDomain nx)
    (U : EuclideanDomain nu) (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (hUc_mem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (μ : LipPolicy X U) :
    μ ∈ parametricAffinePolicySet X U K Uc hUc_mem ↔
      ∃ uc : ↥Uc, parametricAffinePolicy X U K Uc hUc_mem uc = μ := Iff.rfl

theorem parametricAffinePolicySet_subset_affinePolicySet {nx nu : ℕ}
    (X : EuclideanDomain nx) (U : EuclideanDomain nu)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (hUc_mem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu)))) :
    parametricAffinePolicySet X U K Uc hUc_mem ⊆ affinePolicySet X U ‖K‖₊ := by
  rintro _ ⟨uc, rfl⟩
  exact ⟨K, uc.1, _, le_rfl, rfl⟩

/-- Continuity of `parametricAffinePolicy` in `uc : ↥Uc` with respect to `hilbertSobolevDist`. -/
theorem continuous_parametricAffinePolicy {nx nu : ℕ}
    (X : EuclideanDomain nx) (U : EuclideanDomain nu)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (hUc_mem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu)))) :
    Continuous (parametricAffinePolicy X U K Uc hUc_mem) := by
  let V : ℝ := volume.real (X : Set (EuclideanSpace ℝ (Fin nx)))
  have hVnonneg : 0 ≤ V := MeasureTheory.measureReal_nonneg
  rw [Metric.continuous_iff]
  intro uc₁ ε hε
  refine ⟨ε / (√V + 1), div_pos hε (by positivity), fun uc₂ hdist ↦ ?_⟩
  rw [dist_lipPolicy_eq_hilbertSobolevDist]
  rw [Subtype.dist_eq, dist_eq_norm] at hdist
  have hgrad_ae :
      (fun x ↦ ‖weakJacobian (parametricAffinePolicy X U K Uc hUc_mem uc₂) x -
        weakJacobian (parametricAffinePolicy X U K Uc hUc_mem uc₁) x‖ ^ 2) =ᵐ[
        volume.restrict (X : Set (EuclideanSpace ℝ (Fin nx)))] fun _ ↦ (0 : ℝ) := by
    simp_rw [parametricAffinePolicy_def]
    filter_upwards [weakJacobian_affineLipPolicy K uc₂.1 _,
      weakJacobian_affineLipPolicy K uc₁.1 _] with x hx₂ hx₁
    rw [hx₂, hx₁, sub_self, norm_zero, sq, zero_mul]
  have hval_pt : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ‖policyExtendZero (parametricAffinePolicy X U K Uc hUc_mem uc₂) x -
        policyExtendZero (parametricAffinePolicy X U K Uc hUc_mem uc₁) x‖ ^ 2 ≤
        ‖uc₂.1 - uc₁.1‖ ^ 2 := by
    intro x hx
    rw [policyExtendZero_of_mem _ hx, policyExtendZero_of_mem _ hx]
    have hdiff : (parametricAffinePolicy X U K Uc hUc_mem uc₂ ⟨x, hx⟩).1 -
        (parametricAffinePolicy X U K Uc hUc_mem uc₁ ⟨x, hx⟩).1 = uc₂.1 - uc₁.1 := by
      ext i
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Pi.add_apply, parametricAffinePolicy_apply]
      ring
    rw [hdiff]
  have hval_int : ∫ x in (X : Set (EuclideanSpace ℝ (Fin nx))),
      ‖policyExtendZero (parametricAffinePolicy X U K Uc hUc_mem uc₂) x -
        policyExtendZero (parametricAffinePolicy X U K Uc hUc_mem uc₁) x‖ ^ 2 ≤
      V * ‖uc₂.1 - uc₁.1‖ ^ 2 := by
    calc ∫ x in (X : Set (EuclideanSpace ℝ (Fin nx))),
            ‖policyExtendZero (parametricAffinePolicy X U K Uc hUc_mem uc₂) x -
              policyExtendZero (parametricAffinePolicy X U K Uc hUc_mem uc₁) x‖ ^ 2
        ≤ ∫ _ in (X : Set (EuclideanSpace ℝ (Fin nx))), ‖uc₂.1 - uc₁.1‖ ^ 2 :=
          setIntegral_mono_on (integrableOn_policyExtendZero_sub_sq _ _)
            (integrableOn_const (hs := X.isCompact.measure_lt_top.ne))
            X.isCompact.isClosed.measurableSet hval_pt
      _ = V * ‖uc₂.1 - uc₁.1‖ ^ 2 := by simp [V, smul_eq_mul]
  have hsq : hilbertSobolevDist (parametricAffinePolicy X U K Uc hUc_mem uc₂)
      (parametricAffinePolicy X U K Uc hUc_mem uc₁) ^ 2 ≤ V * ‖uc₂.1 - uc₁.1‖ ^ 2 := by
    rw [hilbertSobolevDist_sq_eq_integral, integral_congr_ae hgrad_ae]
    simp only [integral_zero, add_zero]
    exact hval_int
  calc hilbertSobolevDist (parametricAffinePolicy X U K Uc hUc_mem uc₂)
        (parametricAffinePolicy X U K Uc hUc_mem uc₁)
      = √(hilbertSobolevDist (parametricAffinePolicy X U K Uc hUc_mem uc₂)
          (parametricAffinePolicy X U K Uc hUc_mem uc₁) ^ 2) :=
        (Real.sqrt_sq (hilbertSobolevDist_nonneg _ _)).symm
    _ ≤ √(V * ‖uc₂.1 - uc₁.1‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √V * ‖uc₂.1 - uc₁.1‖ := by
        rw [Real.sqrt_mul hVnonneg, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ √V * (ε / (√V + 1)) := mul_le_mul_of_nonneg_left hdist.le (Real.sqrt_nonneg _)
    _ < (√V + 1) * (ε / (√V + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- `parametricAffinePolicySet` is compact in `hilbertSobolevDist`. -/
theorem isCompact_parametricAffinePolicySet {nx nu : ℕ}
    (X : EuclideanDomain nx) (U : EuclideanDomain nu)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (hUc_mem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu)))) :
    IsCompact (parametricAffinePolicySet X U K Uc hUc_mem) := by
  have : CompactSpace ↥Uc := isCompact_iff_compactSpace.1 Uc.isCompact
  exact isCompact_range (continuous_parametricAffinePolicy X U K Uc hUc_mem)

/-- Package `parametricAffinePolicySet` as an `AncillaryFamily X U` whenever
`closure (interior (X : Set _)) = X`. -/
@[expose] def parametricAffineFamily {nx nu : ℕ} (X : EuclideanDomain nx) (U : EuclideanDomain nu)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (hUc_mem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (hX_reg : closure (interior (X : Set (EuclideanSpace ℝ (Fin nx)))) =
      (X : Set (EuclideanSpace ℝ (Fin nx)))) :
    AncillaryFamily X U :=
  have hint_ne : (interior (X : Set (EuclideanSpace ℝ (Fin nx)))).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hX_empty : (X : Set (EuclideanSpace ℝ (Fin nx))) = ∅ := by
      rw [← hX_reg, hempty, closure_empty]
    exact X.nonempty.ne_empty hX_empty
  have hball_ex : ∃ c r, 0 < r ∧
      Metric.closedBall c r ⊆ interior (X : Set (EuclideanSpace ℝ (Fin nx))) := by
    obtain ⟨c, hc⟩ := hint_ne
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_interior.mem_nhds hc)
    exact ⟨c, r, hr, hsub⟩
  let c := hball_ex.choose
  let r := hball_ex.choose_spec.choose
  let hr := hball_ex.choose_spec.choose_spec.1
  let hball := hball_ex.choose_spec.choose_spec.2
  let hdom := exists_dist_le_mul_hilbertSobolevDist_affine U ‖K‖₊ c r hr hball
  uniformLipFamily (parametricAffinePolicySet X U K Uc hUc_mem)
    ⟨parametricAffinePolicy X U K Uc hUc_mem ⟨Uc.nonempty.choose, Uc.nonempty.choose_spec⟩,
      ⟨_, rfl⟩⟩
    (isCompact_parametricAffinePolicySet X U K Uc hUc_mem)
    ‖K‖₊
    (fun _ hμ ↦ lipschitzWith_of_mem_affinePolicySet
      (parametricAffinePolicySet_subset_affinePolicySet X U K Uc hUc_mem hμ))
    hdom.choose hdom.choose_spec.1
    (fun _ hμ _ hν x ↦ hdom.choose_spec.2 _
      (parametricAffinePolicySet_subset_affinePolicySet X U K Uc hUc_mem hμ) _
      (parametricAffinePolicySet_subset_affinePolicySet X U K Uc hUc_mem hν) x)

@[simp]
theorem carrier_parametricAffineFamily {nx nu : ℕ}
    (X : EuclideanDomain nx) (U : EuclideanDomain nu)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (hUc_mem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (hX_reg : closure (interior (X : Set (EuclideanSpace ℝ (Fin nx)))) =
      (X : Set (EuclideanSpace ℝ (Fin nx)))) :
    (parametricAffineFamily X U K Uc hUc_mem hX_reg).carrier =
      parametricAffinePolicySet X U K Uc hUc_mem := rfl

/-- Disturbance-shift map $\overline{w} \mapsto w_{\mathrm{c}} + \overline{w}$ into `W`. -/
@[expose] def shiftWbarMap {nx : ℕ} (Wbar Wc W : EuclideanDomain nx)
    (hW_add : ∀ wc ∈ (Wc : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ wbar ∈ (Wbar : Set (EuclideanSpace ℝ (Fin nx))),
        wc + wbar ∈ (W : Set (EuclideanSpace ℝ (Fin nx))))
    (wc : ↥Wc) (wbar : ↥Wbar) : ↥W :=
  ⟨wc.1 + wbar.1, hW_add wc.1 wc.2 wbar.1 wbar.2⟩

/-- Continuity of `shiftWbarMap` for each fixed central shift `wc : ↥Wc`. -/
theorem continuous_shiftWbarMap {nx : ℕ} (Wbar Wc W : EuclideanDomain nx)
    (hW_add : ∀ wc ∈ (Wc : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ wbar ∈ (Wbar : Set (EuclideanSpace ℝ (Fin nx))),
        wc + wbar ∈ (W : Set (EuclideanSpace ℝ (Fin nx))))
    (wc : ↥Wc) : Continuous (shiftWbarMap Wbar Wc W hW_add wc) :=
  Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _

/-- Shifted disturbance distribution $\omega[w_{\mathrm{c}}]$ pushing forward $\overline{\omega}$
under $\overline{w} \mapsto w_{\mathrm{c}} + \overline{w}$. -/
@[expose] def shiftedDisturbance {nx : ℕ} (Wbar Wc W : EuclideanDomain nx)
    (hW_add : ∀ wc ∈ (Wc : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ wbar ∈ (Wbar : Set (EuclideanSpace ℝ (Fin nx))),
        wc + wbar ∈ (W : Set (EuclideanSpace ℝ (Fin nx))))
    (wbar_law : ProbSpace ↥Wbar) (wc : ↥Wc) : ProbSpace ↥W :=
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 W.isCompact
  have : Nonempty ↥W := W.nonempty.to_subtype
  let m : Measure ↥W :=
    ((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar).map
      (shiftWbarMap Wbar Wc W hW_add wc)
  have hprob : IsProbabilityMeasure m :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_shiftWbarMap Wbar Wc W hW_add wc).measurable.aemeasurable).2 inferInstance
  let pm : ProbabilityMeasure ↥W := ⟨m, hprob⟩
  TauCeti.WassersteinSpace.mk pm (TauCeti.hasFiniteMoment_of_boundedSpace (pm : Measure ↥W))

@[simp]
theorem toMeasure_shiftedDisturbance {nx : ℕ} (Wbar Wc W : EuclideanDomain nx)
    (hW_add : ∀ wc ∈ (Wc : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ wbar ∈ (Wbar : Set (EuclideanSpace ℝ (Fin nx))),
        wc + wbar ∈ (W : Set (EuclideanSpace ℝ (Fin nx))))
    (wbar_law : ProbSpace ↥Wbar) (wc : ↥Wc) :
    ((shiftedDisturbance Wbar Wc W hW_add wbar_law wc : ProbabilityMeasure ↥W) : Measure ↥W) =
      ((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar).map
        (fun wbar : ↥Wbar ↦ (⟨wc.1 + wbar.1, hW_add wc.1 wc.2 wbar.1 wbar.2⟩ : ↥W)) :=
  (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

/-- Integration against `shiftedDisturbance` for continuous functions on `↥W`. -/
theorem integral_shiftedDisturbance {nx : ℕ} (Wbar Wc W : EuclideanDomain nx)
    (hW_add : ∀ wc ∈ (Wc : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ wbar ∈ (Wbar : Set (EuclideanSpace ℝ (Fin nx))),
        wc + wbar ∈ (W : Set (EuclideanSpace ℝ (Fin nx))))
    (wbar_law : ProbSpace ↥Wbar) (wc : ↥Wc) {φ : ↥W → ℝ} (hφ : Continuous φ) :
    ∫ w, φ w ∂((shiftedDisturbance Wbar Wc W hW_add wbar_law wc : ProbabilityMeasure ↥W) :
      Measure ↥W) =
      ∫ wbar, φ ⟨wc.1 + wbar.1, hW_add wc.1 wc.2 wbar.1 wbar.2⟩
        ∂((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar) := by
  rw [toMeasure_shiftedDisturbance]
  change ∫ w, φ w ∂(((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar).map
      (shiftWbarMap Wbar Wc W hW_add wc)) = _
  rw [integral_map (continuous_shiftWbarMap Wbar Wc W hW_add wc).measurable.aemeasurable
    hφ.aestronglyMeasurable]
  rfl

/-- `shiftedDisturbance` is `1`-Lipschitz in `wc : ↥Wc` with respect to Wasserstein-1 distance. -/
theorem lipschitzWith_one_shiftedDisturbance {nx : ℕ} (Wbar Wc W : EuclideanDomain nx)
    (hW_add : ∀ wc ∈ (Wc : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ wbar ∈ (Wbar : Set (EuclideanSpace ℝ (Fin nx))),
        wc + wbar ∈ (W : Set (EuclideanSpace ℝ (Fin nx))))
    (wbar_law : ProbSpace ↥Wbar) :
    LipschitzWith 1 (shiftedDisturbance Wbar Wc W hW_add wbar_law) := by
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 W.isCompact
  have : CompactSpace ↥Wbar := isCompact_iff_compactSpace.1 Wbar.isCompact
  have : Nonempty (Lip1 ↥W) := nonempty_lip1 ↥W
  refine LipschitzWith.of_dist_le_mul fun wc₁ wc₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_probSpace_eq_kantorovich]
  refine ciSup_le fun φ ↦ ?_
  rw [integral_shiftedDisturbance Wbar Wc W hW_add wbar_law wc₁ φ.2.continuous,
    integral_shiftedDisturbance Wbar Wc W hW_add wbar_law wc₂ φ.2.continuous]
  let g₁ : ↥Wbar → ℝ := fun wbar ↦ φ.1 ⟨wc₁.1 + wbar.1, hW_add wc₁.1 wc₁.2 wbar.1 wbar.2⟩
  let g₂ : ↥Wbar → ℝ := fun wbar ↦ φ.1 ⟨wc₂.1 + wbar.1, hW_add wc₂.1 wc₂.2 wbar.1 wbar.2⟩
  have hg₁ : Continuous g₁ :=
    φ.2.continuous.comp (continuous_shiftWbarMap Wbar Wc W hW_add wc₁)
  have hg₂ : Continuous g₂ :=
    φ.2.continuous.comp (continuous_shiftWbarMap Wbar Wc W hW_add wc₂)
  rw [← integral_sub (integrable_of_continuous_probSpace hg₁ wbar_law)
    (integrable_of_continuous_probSpace hg₂ wbar_law)]
  calc |∫ wbar, (g₁ wbar - g₂ wbar) ∂((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar)|
      ≤ ∫ wbar, |g₁ wbar - g₂ wbar| ∂((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar) := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (μ := ((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar))
            (fun wbar ↦ g₁ wbar - g₂ wbar)
    _ ≤ ∫ _ : ↥Wbar, dist wc₁ wc₂ ∂((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (integrable_const _) (ae_of_all _ fun wbar ↦ ?_)
        have hφ1 := φ.2.dist_le_mul
          (⟨wc₁.1 + wbar.1, hW_add wc₁.1 wc₁.2 wbar.1 wbar.2⟩ : ↥W)
          ⟨wc₂.1 + wbar.1, hW_add wc₂.1 wc₂.2 wbar.1 wbar.2⟩
        rw [NNReal.coe_one, one_mul, Real.dist_eq] at hφ1
        refine hφ1.trans_eq ?_
        simp only [Subtype.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub]
    _ = dist wc₁ wc₂ := by simp [integral_const]

/-- Compact disturbance ambiguity set
$\Omega = \{\omega[w_{\mathrm{c}}] \mid w_{\mathrm{c}} \in W_{\mathrm{c}}\}$. -/
@[expose] def shiftedDisturbanceSet {nx : ℕ} (Wbar Wc W : EuclideanDomain nx)
    (hW_add : ∀ wc ∈ (Wc : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ wbar ∈ (Wbar : Set (EuclideanSpace ℝ (Fin nx))),
        wc + wbar ∈ (W : Set (EuclideanSpace ℝ (Fin nx))))
    (wbar_law : ProbSpace ↥Wbar) : AmbiguitySet ↥W :=
  have : CompactSpace ↥Wc := isCompact_iff_compactSpace.1 Wc.isCompact
  have : Nonempty ↥Wc := Wc.nonempty.to_subtype
  (⟨⟨Set.univ, isCompact_univ⟩, Set.univ_nonempty⟩ : TopologicalSpace.NonemptyCompacts ↥Wc).map
    (shiftedDisturbance Wbar Wc W hW_add wbar_law)
    (lipschitzWith_one_shiftedDisturbance Wbar Wc W hW_add wbar_law).continuous

@[simp]
theorem mem_shiftedDisturbanceSet_iff {nx : ℕ} (Wbar Wc W : EuclideanDomain nx)
    (hW_add : ∀ wc ∈ (Wc : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ wbar ∈ (Wbar : Set (EuclideanSpace ℝ (Fin nx))),
        wc + wbar ∈ (W : Set (EuclideanSpace ℝ (Fin nx))))
    (wbar_law : ProbSpace ↥Wbar) (ω : ProbSpace ↥W) :
    ω ∈ shiftedDisturbanceSet Wbar Wc W hW_add wbar_law ↔
      ∃ wc : ↥Wc, shiftedDisturbance Wbar Wc W hW_add wbar_law wc = ω := by
  rw [← SetLike.mem_coe, shiftedDisturbanceSet, NonemptyCompacts.coe_map]
  simp

/-- Under forward invariance of `X` for `(A + BK) X ⊕ B U_c ⊕ W`, `linearProjStep` under
`parametricAffinePolicy` coincides with the unprojected linear dynamics. -/
theorem linearProjStep_parametricAffine_eq_of_invariant {nx nu : ℕ}
    (X : EuclideanDomain nx) (hX : Convex ℝ (X : Set (EuclideanSpace ℝ (Fin nx))))
    (U : EuclideanDomain nu) (W : EuclideanDomain nx)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (hUc_mem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (hinv : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        ∀ w ∈ (W : Set (EuclideanSpace ℝ (Fin nx))),
          linearNominalStep A B x (WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp)) w ∈
            (X : Set (EuclideanSpace ℝ (Fin nx))))
    (x : ↥X) (uc : ↥Uc) (w : ↥W) :
    (linearProjStep X hX A B x (parametricAffinePolicy X U K Uc hUc_mem uc x) w).1 =
      linearNominalStep A B x.1 (WithLp.toLp 2 (uc.1.ofLp + K *ᵥ x.1.ofLp)) w.1 := by
  rw [linearProjStep_apply, parametricAffinePolicy_apply]
  exact projEuclideanDomain_of_mem X hX (hinv x.1 x.2 uc.1 uc.2 w.1 w.2)

/-- For a nonlinear perturbation `g : ↥X → ℝ^{nx}` bounded inside `Wc`, the induced disturbance
law $\omega_g$ belongs to `shiftedDisturbanceSet` and is enclosed by it. -/
theorem nonlinear_disturbance_mem_shiftedDisturbanceSet {nx : ℕ}
    (X Wbar Wc W : EuclideanDomain nx)
    (hW_add : ∀ wc ∈ (Wc : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ wbar ∈ (Wbar : Set (EuclideanSpace ℝ (Fin nx))),
        wc + wbar ∈ (W : Set (EuclideanSpace ℝ (Fin nx))))
    (wbar_law : ProbSpace ↥Wbar)
    (g : ↥X → EuclideanSpace ℝ (Fin nx))
    (hg : ∀ x : ↥X, g x ∈ (Wc : Set (EuclideanSpace ℝ (Fin nx)))) (x : ↥X) :
    shiftedDisturbance Wbar Wc W hW_add wbar_law ⟨g x, hg x⟩ ∈
      shiftedDisturbanceSet Wbar Wc W hW_add wbar_law :=
  (mem_shiftedDisturbanceSet_iff Wbar Wc W hW_add wbar_law _).2 ⟨⟨g x, hg x⟩, rfl⟩

/-- Singleton enclosure $\{\omega_g\} \preceq \Omega$ for a bounded nonlinear perturbation
`g x ∈ Wc`. -/
theorem nonlinear_disturbance_enclosed {nx : ℕ}
    (X Wbar Wc W : EuclideanDomain nx)
    (hW_add : ∀ wc ∈ (Wc : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ wbar ∈ (Wbar : Set (EuclideanSpace ℝ (Fin nx))),
        wc + wbar ∈ (W : Set (EuclideanSpace ℝ (Fin nx))))
    (wbar_law : ProbSpace ↥Wbar)
    (g : ↥X → EuclideanSpace ℝ (Fin nx))
    (hg : ∀ x : ↥X, g x ∈ (Wc : Set (EuclideanSpace ℝ (Fin nx)))) (x : ↥X) :
    AmbiguityEnclosed
      (singletonAmbiguity (shiftedDisturbance Wbar Wc W hW_add wbar_law ⟨g x, hg x⟩))
      (shiftedDisturbanceSet Wbar Wc W hW_add wbar_law) :=
  ambiguityEnclosed_singleton_of_mem
    (nonlinear_disturbance_mem_shiftedDisturbanceSet X Wbar Wc W hW_add wbar_law g hg x)

end LinearSystemAndDisturbance

end Papers.arxiv_2206_09085

end
