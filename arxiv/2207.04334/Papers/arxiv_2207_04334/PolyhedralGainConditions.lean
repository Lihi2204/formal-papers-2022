module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Kousoulidis and Fulvio Forni,
   "Polyhedral Estimation of L_1 and L_infty Incremental Gains of Nonlinear Systems",
   arXiv:2207.04334 (v1), https://arxiv.org/abs/2207.04334v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2207_04334.LinearAndAbstractGains
public import Papers.arxiv_2207_04334.PolyhedralPreliminaries

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polyhedral Gain Conditions and Proofs

Formalizes Sections 3.2 and 3.3 (lines 537–995) of Kousoulidis and Forni (`arXiv:2207.04334v1`):
differential polyhedral relaxations, polyhedral `ℒ₁` and `ℒ_∞` gain feasibility and dissipation
inequalities, Nagumo H-representation forward invariance, adjoint duality, and scale normalization.

## Main declarations

`loneOutputVertexNorms`, `linftyInputFacetNorms`, `hRepFacet`,
`vRepSet_smul`, `zero_mem_interior_vRepSet_smul_iff`, `hRepSet_inv_smul`,
`HasDiffPolyhedralRelaxation`, `hasDiffPolyhedralRelaxation_iff_mem_convexHull`,
`hasDiffPolyhedralRelaxation_mulVec`, `sub_eq_integral_fderiv_lineSegment`,
`dotProduct_sub_eq_integral_fderiv_lineSegment`,
`lipschitzWith_of_hasDiffPolyhedralRelaxation`,
`exists_lipschitzWith_of_hasDiffPolyhedralRelaxation`, `IsLoneGainInputFeasible`,
`IsLoneGainStateFeasible`, `IsLoneGainFeasible`,
`vRepGauge_mulVec_le_of_isLoneGainInputFeasible`,
`vRepDirDeriv_mulVec_le_of_isLoneGainInputFeasible`,
`vRepDirDeriv_sub_le_sup_of_hasDiffPolyhedralRelaxation`,
`vRepDirDeriv_mulVec_self_le_of_isLoneGainStateFeasible`,
`vRepDirDeriv_sub_le_of_isLoneGainStateFeasible`,
`vRepDirDeriv_dissipation_of_isLoneGainFeasible`, `incr_lone_storage_dissipation`,
`loneIncrGainRel_le_of_isLoneGainFeasible`,
`loneIncrGainRel_le_sInf_loneGainFeasible`, `IsLinftyGainStateFeasible`,
`IsLinftyGainOutputFeasible`, `IsLinftyGainFeasible`,
`dotProduct_mulVec_le_of_isLinftyGainStateFeasible`,
`dotProduct_sub_le_of_isLinftyGainStateFeasible`,
`abs_dotProduct_mulVec_le_linftyInputFacetNorms`,
`nagumo_facet_le_zero_of_state_invariance_inequality`,
`nagumo_facet_le_zero_of_isLinftyGainStateFeasible`,
`mem_hRepSet_of_nagumo_invariance`, `mem_hRepSet_of_isLinftyGainStateFeasible`,
`norm_mulVec_le_max_of_isLinftyGainOutputFeasible`,
`norm_mulVec_le_of_isLinftyGainOutputFeasible`,
`linftySignalNorm_output_le_of_isLinftyGainOutputFeasible`,
`incr_linfty_gain_bound`, `linftyIncrGainRel_le_of_isLinftyGainFeasible`,
`linftyIncrGainRel_le_sInf_linftyGainFeasible`,
`isLoneGainInputFeasible_iff_isLinftyGainOutputFeasible_transpose`,
`isLoneGainStateFeasible_iff_isLinftyGainStateFeasible_transpose`,
`isLoneGainFeasible_iff_isLinftyGainFeasible_adjoint`,
`isLoneGainFeasible_scale_iff`, `isLinftyGainFeasible_scale_iff`,
`isLoneGainFeasible_unit_iff`, `isLinftyGainFeasible_unit_iff`.

## Source correspondence

`paper.tex` (`arXiv:2207.04334v1`), lines 537–995:
Eq. (20) (`HasDiffPolyhedralRelaxation`,
`hasDiffPolyhedralRelaxation_mulVec`); Theorem 1, Eqs. (21a)–(21b)
(`loneOutputVertexNorms`, `IsLoneGainFeasible`, `loneIncrGainRel_le_of_isLoneGainFeasible`);
Theorem 2, Eqs. (22a)–(22b) (`linftyInputFacetNorms`, `hRepFacet`,
`IsLinftyGainFeasible`, `incr_linfty_gain_bound`, `linftyIncrGainRel_le_of_isLinftyGainFeasible`);
lines 729–767 (`isLoneGainFeasible_iff_isLinftyGainFeasible_adjoint`, `isLoneGainFeasible_unit_iff`,
`isLinftyGainFeasible_unit_iff`); Eqs. (23)–(28), lines 771–988 (`mem_hRepSet_of_nagumo_invariance`,
`vRepDirDeriv_dissipation_of_isLoneGainFeasible`, `dotProduct_sub_le_of_isLinftyGainStateFeasible`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2207_04334
open Filter Matrix MeasureTheory Set
open scoped ENNReal Matrix NNReal Pointwise Topology

/-! ### 1. Polyhedral Vertex/Facet Norms, Boundary Facets, and Set Scaling -/

section NormVectors
variable {n n_w n_z m : Type*} [Fintype n]
/-- Columnwise `ℓ₁` output norm vector `j ↦ vecL1Norm (C *ᵥ Vᵀ j)` for columns `Vᵀ j` of `V`. -/
noncomputable def loneOutputVertexNorms [Fintype n_z] (C : Matrix n_z n ℝ) (V : Matrix n m ℝ) :
    m → ℝ := fun j ↦ vecL1Norm (C *ᵥ Vᵀ j)
theorem loneOutputVertexNorms_def [Fintype n_z] (C : Matrix n_z n ℝ) (V : Matrix n m ℝ) :
    loneOutputVertexNorms C V = fun j ↦ vecL1Norm (C *ᵥ Vᵀ j) := by rfl
@[simp, grind =] theorem loneOutputVertexNorms_apply [Fintype n_z] (C : Matrix n_z n ℝ)
    (V : Matrix n m ℝ) (j : m) : loneOutputVertexNorms C V j = vecL1Norm (C *ᵥ Vᵀ j) := by rfl
/-- Nonnegativity of `loneOutputVertexNorms`. -/
theorem loneOutputVertexNorms_nonneg [Fintype n_z] (C : Matrix n_z n ℝ) (V : Matrix n m ℝ)
    (j : m) : 0 ≤ loneOutputVertexNorms C V j := vecL1Norm_nonneg _
@[simp] theorem loneOutputVertexNorms_smul_right [Fintype n_z] (C : Matrix n_z n ℝ) (c : ℝ)
    (V : Matrix n m ℝ) : loneOutputVertexNorms C (c • V) = |c| • loneOutputVertexNorms C V := by
  ext j; rw [loneOutputVertexNorms_apply, show (c • V)ᵀ j = c • Vᵀ j from rfl,
    mulVec_smul, vecL1Norm_smul]; rfl
/-- Rowwise `ℓ₁` input norm vector `j ↦ vecL1Norm (Bᵀ *ᵥ H j)` for rows `H j` of `H`. -/
noncomputable def linftyInputFacetNorms [Fintype n_w] (B : Matrix n n_w ℝ) (H : Matrix m n ℝ) :
    m → ℝ := fun j ↦ vecL1Norm (Bᵀ *ᵥ H j)
theorem linftyInputFacetNorms_def [Fintype n_w] (B : Matrix n n_w ℝ) (H : Matrix m n ℝ) :
    linftyInputFacetNorms B H = fun j ↦ vecL1Norm (Bᵀ *ᵥ H j) := by rfl
@[simp, grind =] theorem linftyInputFacetNorms_apply [Fintype n_w] (B : Matrix n n_w ℝ)
    (H : Matrix m n ℝ) (j : m) : linftyInputFacetNorms B H j = vecL1Norm (Bᵀ *ᵥ H j) := by rfl
/-- Nonnegativity of `linftyInputFacetNorms`. -/
theorem linftyInputFacetNorms_nonneg [Fintype n_w] (B : Matrix n n_w ℝ) (H : Matrix m n ℝ)
    (j : m) : 0 ≤ linftyInputFacetNorms B H j := vecL1Norm_nonneg _
@[simp] theorem linftyInputFacetNorms_smul_right [Fintype n_w] (B : Matrix n n_w ℝ) (c : ℝ)
    (H : Matrix m n ℝ) : linftyInputFacetNorms B (c • H) = |c| • linftyInputFacetNorms B H := by
  ext j; rw [linftyInputFacetNorms_apply, show (c • H) j = c • H j from rfl,
    mulVec_smul, vecL1Norm_smul]; rfl
/-- Transpose identification `loneOutputVertexNorms C V = linftyInputFacetNorms Cᵀ Vᵀ`. -/
theorem loneOutputVertexNorms_eq_linftyInputFacetNorms_transpose [Fintype n_z]
    (C : Matrix n_z n ℝ) (V : Matrix n m ℝ) :
    loneOutputVertexNorms C V = linftyInputFacetNorms Cᵀ Vᵀ := by rfl
end NormVectors

section FacetsAndScaling
/-- The `j`-th boundary facet `{x | H j ⬝ᵥ x = 1 ∧ x ∈ hRepSet H}` of `hRepSet H`. -/
def hRepFacet {m n : Type*} [Fintype n] (H : Matrix m n ℝ) (j : m) : Set (n → ℝ) :=
  {x | H j ⬝ᵥ x = 1 ∧ x ∈ hRepSet H}
theorem hRepFacet_def {m n : Type*} [Fintype n] (H : Matrix m n ℝ) (j : m) :
    hRepFacet H j = {x | H j ⬝ᵥ x = 1 ∧ x ∈ hRepSet H} := by rfl
@[simp, grind =] theorem mem_hRepFacet_iff {m n : Type*} [Fintype n] {H : Matrix m n ℝ} {j : m}
    {x : n → ℝ} : x ∈ hRepFacet H j ↔ H j ⬝ᵥ x = 1 ∧ x ∈ hRepSet H := by exact Iff.rfl
/-- Every boundary facet `hRepFacet H j` is contained in `hRepSet H`. -/
theorem hRepFacet_subset_hRepSet {m n : Type*} [Fintype n] (H : Matrix m n ℝ) (j : m) :
    hRepFacet H j ⊆ hRepSet H := fun _ hx ↦ hx.2
/-- Scalar multiplication of a V-representation matrix scales `vRepSet` pointwise. -/
theorem vRepSet_smul {n m : Type*} [Fintype m] (c : ℝ) (V : Matrix n m ℝ) :
    vRepSet (c • V) = c • vRepSet V := by
  ext x; simp only [mem_vRepSet_iff, Set.mem_smul_set]
  exact ⟨fun ⟨p, hx, hp0, hp1⟩ ↦ ⟨V *ᵥ p, ⟨p, rfl, hp0, hp1⟩, by rw [hx, smul_mulVec]⟩,
    fun ⟨_, ⟨p, rfl, hp0, hp1⟩, hcx⟩ ↦ ⟨p, by rw [← hcx, smul_mulVec], hp0, hp1⟩⟩
/-- Nonzero scalar multiplication of `V` preserves `(0 : n → ℝ) ∈ interior (vRepSet V)`. -/
theorem zero_mem_interior_vRepSet_smul_iff {n m : Type*} [Fintype m] {c : ℝ} (hc : c ≠ 0)
    (V : Matrix n m ℝ) :
    (0 : n → ℝ) ∈ interior (vRepSet (c • V)) ↔ (0 : n → ℝ) ∈ interior (vRepSet V) := by
  rw [vRepSet_smul, interior_smul₀ hc, zero_mem_smul_set_iff hc]
/-- Scaling an H-representation matrix by `c⁻¹` (`0 < c`) dilates `hRepSet` by `c`. -/
theorem hRepSet_inv_smul {m n : Type*} [Fintype n] {c : ℝ} (hc : 0 < c) (H : Matrix m n ℝ) :
    hRepSet (c⁻¹ • H) = c • hRepSet H := by
  ext x; rw [mem_hRepSet_iff, Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_hRepSet_iff,
    smul_mulVec, ← mulVec_smul]
end FacetsAndScaling

/-! ### 2. Differential Polyhedral Relaxation -/

section DiffPolyhedralLinear
variable {n : Type*} [Fintype n]
private lemma hasDerivAt_comp_lineSegment {f : (n → ℝ) → (n → ℝ)} (hf : ContDiff ℝ 1 f)
    (x₁ x₂ : n → ℝ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ f (u • x₁ + (1 - u) • x₂))
      (fderiv ℝ f (s • x₁ + (1 - s) • x₂) (x₁ - x₂)) s :=
  ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s
    ((((hasDerivAt_id s).smul_const x₁).add (((hasDerivAt_const s (1 : ℝ)).sub
      (hasDerivAt_id s)).smul_const x₂)).congr_deriv (by ext i; simp [sub_eq_add_neg]))
private lemma continuous_fderiv_lineSegment {f : (n → ℝ) → (n → ℝ)} (hf : ContDiff ℝ 1 f)
    (x₁ x₂ v : n → ℝ) : Continuous fun s : ℝ ↦ fderiv ℝ f (s • x₁ + (1 - s) • x₂) v :=
  ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop : Continuous fun s : ℝ ↦
    s • x₁ + (1 - s) • x₂)).clm_apply continuous_const
/-- Line-segment FTC identity for `C¹` vector fields `f : (n → ℝ) → (n → ℝ)`. -/
theorem sub_eq_integral_fderiv_lineSegment {f : (n → ℝ) → (n → ℝ)} (hf : ContDiff ℝ 1 f)
    (x₁ x₂ : n → ℝ) :
    f x₁ - f x₂ = ∫ s in (0 : ℝ)..1, fderiv ℝ f (s • x₁ + (1 - s) • x₂) (x₁ - x₂) := by
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun s _ ↦ hasDerivAt_comp_lineSegment hf x₁ x₂ s)
    ((continuous_fderiv_lineSegment hf x₁ x₂ (x₁ - x₂)).intervalIntegrable 0 1)).symm
/-- Scalar dot-product FTC increment identity along `s ↦ s • x₁ + (1 - s) • x₂`. -/
theorem dotProduct_sub_eq_integral_fderiv_lineSegment {f : (n → ℝ) → (n → ℝ)} (hf : ContDiff ℝ 1 f)
    (h x₁ x₂ : n → ℝ) :
    h ⬝ᵥ (f x₁ - f x₂) = ∫ s in (0 : ℝ)..1, h ⬝ᵥ fderiv ℝ f (s • x₁ + (1 - s) • x₂) (x₁ - x₂) := by
  let φ : (n → ℝ) →L[ℝ] ℝ := ⟨dotProductBilin ℝ ℝ h, LinearMap.continuous_of_finiteDimensional _⟩
  rw [sub_eq_integral_fderiv_lineSegment hf x₁ x₂]
  exact (φ.intervalIntegral_comp_comm
    ((continuous_fderiv_lineSegment hf x₁ x₂ (x₁ - x₂)).intervalIntegrable (μ := volume) 0 1)).symm
end DiffPolyhedralLinear

section DiffPolyhedralRelaxation
variable {n k : Type*} [Fintype n] [Fintype k]
/-- Differential V-representation polyhedral relaxation of `f` by vertex matrices `A`. -/
@[expose] def HasDiffPolyhedralRelaxation (f : (n → ℝ) → (n → ℝ)) (A : k → Matrix n n ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ∀ x : n → ℝ, ∃ lam : k → ℝ, 0 ≤ lam ∧ ∑ i, lam i = 1 ∧
    ∀ v : n → ℝ, fderiv ℝ f x v = ∑ i, lam i • (A i *ᵥ v)
theorem hasDiffPolyhedralRelaxation_def (f : (n → ℝ) → (n → ℝ)) (A : k → Matrix n n ℝ) :
    HasDiffPolyhedralRelaxation f A = (ContDiff ℝ 1 f ∧ ∀ x : n → ℝ, ∃ lam : k → ℝ,
      0 ≤ lam ∧ ∑ i, lam i = 1 ∧ ∀ v : n → ℝ, fderiv ℝ f x v = ∑ i, lam i • (A i *ᵥ v)) := by rfl
@[grind =] theorem hasDiffPolyhedralRelaxation_iff {f : (n → ℝ) → (n → ℝ)}
    {A : k → Matrix n n ℝ} : HasDiffPolyhedralRelaxation f A ↔ ContDiff ℝ 1 f ∧ ∀ x : n → ℝ,
      ∃ lam : k → ℝ, 0 ≤ lam ∧ ∑ i, lam i = 1 ∧
        ∀ v : n → ℝ, fderiv ℝ f x v = ∑ i, lam i • (A i *ᵥ v) := by exact Iff.rfl
section RelaxationAPI
variable {f : (n → ℝ) → (n → ℝ)} {A : k → Matrix n n ℝ}
/-- `HasDiffPolyhedralRelaxation f A` entails `ContDiff ℝ 1 f`. -/
theorem HasDiffPolyhedralRelaxation.contDiff (hf : HasDiffPolyhedralRelaxation f A) :
    ContDiff ℝ 1 f := hf.1
/-- `HasDiffPolyhedralRelaxation f A` entails continuity of `f`. -/
theorem HasDiffPolyhedralRelaxation.continuous (hf : HasDiffPolyhedralRelaxation f A) :
    Continuous f := hf.contDiff.continuous
/-- `HasDiffPolyhedralRelaxation f A` entails global differentiability of `f`. -/
theorem HasDiffPolyhedralRelaxation.differentiable (hf : HasDiffPolyhedralRelaxation f A) :
    Differentiable ℝ f := hf.contDiff.differentiable one_ne_zero
/-- Any differential polyhedral relaxation has a nonempty index family `k`. -/
theorem HasDiffPolyhedralRelaxation.nonempty (hf : HasDiffPolyhedralRelaxation f A) : Nonempty k :=
  by obtain ⟨_, _, hsum, _⟩ := hf.2 0
     by_contra hempty; have : IsEmpty k := not_nonempty_iff.mp hempty; simp at hsum
/-- Equivalence between `HasDiffPolyhedralRelaxation f A` and pointwise `convexHull` membership. -/
theorem hasDiffPolyhedralRelaxation_iff_mem_convexHull :
    HasDiffPolyhedralRelaxation f A ↔ ContDiff ℝ 1 f ∧ ∀ x : n → ℝ,
      fderiv ℝ f x ∈ convexHull ℝ
        (Set.range fun i : k ↦ (Matrix.mulVecLin (A i)).toContinuousLinearMap) := by
  classical
  let L : k → (n → ℝ) →L[ℝ] (n → ℝ) := fun i ↦ (Matrix.mulVecLin (A i)).toContinuousLinearMap
  rw [hasDiffPolyhedralRelaxation_iff, convexHull_range_eq_exists_affineCombination]
  refine and_congr_right' (forall_congr' fun x ↦ ⟨?_, ?_⟩)
  · rintro ⟨lam, hlam0, hsum, hfd⟩; refine ⟨Finset.univ, lam, fun i _ ↦ hlam0 i, hsum, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
    ext v j; rw [hfd v, FunLike.coe_sum, Finset.sum_apply]; rfl
  · rintro ⟨s, w, hw0, hsum, hcomb⟩
    refine ⟨fun i ↦ if i ∈ s then w i else 0,
      fun i ↦ by dsimp only; split_ifs with hi <;> [exact hw0 i hi; exact le_rfl],
      by simp [Finset.sum_ite_mem, hsum], fun v ↦ ?_⟩
    rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hsum, FunLike.coe_sum,
      Finset.sum_apply, show (∑ i ∈ s, (w i • L i) v) = ∑ i ∈ s, w i • (A i *ᵥ v) from rfl]
    symm; simp [ite_smul, Finset.sum_ite_mem]
private lemma dotProduct_sub_le_of_hasDiffPolyhedralRelaxation
    (hf : HasDiffPolyhedralRelaxation f A) {h x₁ x₂ : n → ℝ} {b : ℝ}
    (hb : ∀ i : k, h ⬝ᵥ (A i *ᵥ (x₁ - x₂)) ≤ b) : h ⬝ᵥ (f x₁ - f x₂) ≤ b := by
  set x : n → ℝ := x₁ - x₂; rw [dotProduct_sub_eq_integral_fderiv_lineSegment hf.contDiff h x₁ x₂]
  have hint_cont : Continuous fun s : ℝ ↦ h ⬝ᵥ fderiv ℝ f (s • x₁ + (1 - s) • x₂) x := by
    have hfd := continuous_fderiv_lineSegment hf.contDiff x₁ x₂ x
    change Continuous fun s : ℝ ↦ ∑ r : n, h r * fderiv ℝ f (s • x₁ + (1 - s) • x₂) x r; fun_prop
  refine (intervalIntegral.integral_mono_on (g := fun _ ↦ b) zero_le_one
    (hint_cont.intervalIntegrable 0 1) intervalIntegrable_const fun s _ ↦ ?_).trans_eq (by simp)
  obtain ⟨lam, hlam0, hsum, hfd⟩ := hf.2 (s • x₁ + (1 - s) • x₂); rw [hfd x, dotProduct_sum]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hsum, one_mul])
  rw [dotProduct_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hb i) (hlam0 i)
/-- Explicit global Lipschitz bound on `f` induced by `HasDiffPolyhedralRelaxation f A`. -/
theorem lipschitzWith_of_hasDiffPolyhedralRelaxation (hf : HasDiffPolyhedralRelaxation f A) :
    LipschitzWith (Finset.univ.sup fun i : k ↦
      ‖(Matrix.mulVecLin (A i)).toContinuousLinearMap‖₊) f := by
  let L : k → (n → ℝ) →L[ℝ] (n → ℝ) := fun i ↦ (Matrix.mulVecLin (A i)).toContinuousLinearMap
  set K : ℝ≥0 := Finset.univ.sup fun i : k ↦ ‖L i‖₊
  refine lipschitzWith_iff_norm_sub_le.mpr fun x₁ x₂ ↦ ?_
  have hpt : ∀ y v : n → ℝ, ‖fderiv ℝ f y v‖ ≤ (K : ℝ) * ‖v‖ := fun y v ↦ by
    obtain ⟨lam, hlam0, hsum, hfd⟩ := hf.2 y; rw [hfd v]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, hsum, one_mul]))
    rw [norm_smul, Real.norm_of_nonneg (hlam0 i)]
    exact mul_le_mul_of_nonneg_left (((L i).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : k ↦ ‖L j‖₊) (Finset.mem_univ i)))
      (norm_nonneg v))) (hlam0 i)
  rw [sub_eq_integral_fderiv_lineSegment hf.contDiff x₁ x₂]
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one
      ((continuous_fderiv_lineSegment hf.contDiff x₁ x₂ (x₁ - x₂)).norm.intervalIntegrable 0 1)
      intervalIntegrable_const fun s _ ↦ hpt _ (x₁ - x₂)).trans_eq (by simp))
/-- Every vector field admitting a differential polyhedral relaxation is globally Lipschitz. -/
theorem exists_lipschitzWith_of_hasDiffPolyhedralRelaxation (hf : HasDiffPolyhedralRelaxation f A) :
    ∃ K : ℝ≥0, LipschitzWith K f := ⟨_, lipschitzWith_of_hasDiffPolyhedralRelaxation hf⟩
end RelaxationAPI
end DiffPolyhedralRelaxation

/-- Linear time-invariant specialization: `x ↦ A₀ *ᵥ x` admits relaxation `fun _ : Unit ↦ A₀`. -/
theorem hasDiffPolyhedralRelaxation_mulVec {n : Type*} [Fintype n] (A₀ : Matrix n n ℝ) :
    HasDiffPolyhedralRelaxation (fun x ↦ A₀ *ᵥ x) (fun _ : Unit ↦ A₀) := by
  let L : (n → ℝ) →L[ℝ] (n → ℝ) := (Matrix.mulVecLin A₀).toContinuousLinearMap
  have hfun : (fun x : n → ℝ ↦ A₀ *ᵥ x) = L := by rfl
  refine ⟨hfun ▸ L.contDiff, fun _ ↦ ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, fun _ ↦ ?_⟩⟩
  rw [hfun, L.fderiv]; simp [L]

/-! ### 3. Polyhedral Bound on Incremental `ℒ₁` Gain -/

section LoneInputDefs
variable {n n_w m : Type*} [Fintype m]
/-- Input feasibility condition for polyhedral incremental `ℒ₁` gain estimation. -/
@[expose] def IsLoneGainInputFeasible (B : Matrix n n_w ℝ) (V : Matrix n m ℝ) (η_w : ℝ)
    (P : Matrix m (n_w ⊕ n_w) ℝ) : Prop :=
  IsEntrywiseNonneg P ∧ hStack B (-B) = V * P ∧ η_w • (1 : n_w ⊕ n_w → ℝ) = Pᵀ *ᵥ 1
theorem isLoneGainInputFeasible_def (B : Matrix n n_w ℝ) (V : Matrix n m ℝ) (η_w : ℝ)
    (P : Matrix m (n_w ⊕ n_w) ℝ) : IsLoneGainInputFeasible B V η_w P = (IsEntrywiseNonneg P ∧
      hStack B (-B) = V * P ∧ η_w • (1 : n_w ⊕ n_w → ℝ) = Pᵀ *ᵥ 1) := by rfl
@[grind =] theorem isLoneGainInputFeasible_iff {B : Matrix n n_w ℝ} {V : Matrix n m ℝ}
    {η_w : ℝ} {P : Matrix m (n_w ⊕ n_w) ℝ} : IsLoneGainInputFeasible B V η_w P ↔
      IsEntrywiseNonneg P ∧ hStack B (-B) = V * P ∧
        η_w • (1 : n_w ⊕ n_w → ℝ) = Pᵀ *ᵥ 1 := by exact Iff.rfl
section Projections
variable {B : Matrix n n_w ℝ} {V : Matrix n m ℝ} {η_w : ℝ} {P : Matrix m (n_w ⊕ n_w) ℝ}
theorem IsLoneGainInputFeasible.nonneg (h : IsLoneGainInputFeasible B V η_w P) :
    IsEntrywiseNonneg P := h.1
theorem IsLoneGainInputFeasible.hStack_eq (h : IsLoneGainInputFeasible B V η_w P) :
    hStack B (-B) = V * P := h.2.1
theorem IsLoneGainInputFeasible.smul_one_eq (h : IsLoneGainInputFeasible B V η_w P) :
    η_w • (1 : n_w ⊕ n_w → ℝ) = Pᵀ *ᵥ 1 := h.2.2
/-- When the disturbance input dimension `n_w` is nonempty, input feasibility forces `0 ≤ η_w`. -/
theorem IsLoneGainInputFeasible.eta_nonneg [Nonempty n_w] (h : IsLoneGainInputFeasible B V η_w P) :
    0 ≤ η_w := by
  obtain ⟨j₀⟩ := ‹Nonempty n_w›; have hj := congrFun h.smul_one_eq (.inl j₀)
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply] at hj; exact hj ▸ Finset.sum_nonneg fun r _ ↦ h.nonneg r (.inl j₀)
end Projections
end LoneInputDefs

section LoneStateAndFeasibleDefs
variable {n n_w n_z m k : Type*} [Fintype n] [Fintype n_z] [Fintype m]
/-- State-output feasibility condition for polyhedral incremental `ℒ₁` gain estimation. -/
@[expose] def IsLoneGainStateFeasible (A : k → Matrix n n ℝ) (C : Matrix n_z n ℝ) (V : Matrix n m ℝ)
    (η_z : ℝ) (M : k → Matrix m m ℝ) : Prop := 0 < η_z ∧ ∀ i : k, IsOffDiagNonneg (M i) ∧
  A i * V = V * M i ∧ -η_z • loneOutputVertexNorms C V = (M i)ᵀ *ᵥ 1
theorem isLoneGainStateFeasible_def (A : k → Matrix n n ℝ) (C : Matrix n_z n ℝ) (V : Matrix n m ℝ)
    (η_z : ℝ) (M : k → Matrix m m ℝ) : IsLoneGainStateFeasible A C V η_z M = (0 < η_z ∧ ∀ i : k,
      IsOffDiagNonneg (M i) ∧ A i * V = V * M i ∧
        -η_z • loneOutputVertexNorms C V = (M i)ᵀ *ᵥ 1) := by rfl
@[grind =] theorem isLoneGainStateFeasible_iff {A : k → Matrix n n ℝ} {C : Matrix n_z n ℝ}
    {V : Matrix n m ℝ} {η_z : ℝ} {M : k → Matrix m m ℝ} : IsLoneGainStateFeasible A C V η_z M ↔
      0 < η_z ∧ ∀ i : k, IsOffDiagNonneg (M i) ∧ A i * V = V * M i ∧
        -η_z • loneOutputVertexNorms C V = (M i)ᵀ *ᵥ 1 := by exact Iff.rfl
section StateProjections
variable {A : k → Matrix n n ℝ} {C : Matrix n_z n ℝ} {V : Matrix n m ℝ} {η_z : ℝ}
  {M : k → Matrix m m ℝ}
theorem IsLoneGainStateFeasible.eta_pos (h : IsLoneGainStateFeasible A C V η_z M) : 0 < η_z := h.1
theorem IsLoneGainStateFeasible.offDiagNonneg (h : IsLoneGainStateFeasible A C V η_z M) (i : k) :
    IsOffDiagNonneg (M i) := (h.2 i).1
theorem IsLoneGainStateFeasible.mul_eq (h : IsLoneGainStateFeasible A C V η_z M) (i : k) :
    A i * V = V * M i := (h.2 i).2.1
theorem IsLoneGainStateFeasible.neg_smul_eq (h : IsLoneGainStateFeasible A C V η_z M) (i : k) :
    -η_z • loneOutputVertexNorms C V = (M i)ᵀ *ᵥ 1 := (h.2 i).2.2
end StateProjections
/-- Combined feasibility predicate for the polyhedral incremental `ℒ₁` gain optimization problem. -/
@[expose] def IsLoneGainFeasible (A : k → Matrix n n ℝ) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ)
    (V : Matrix n m ℝ) (η_w η_z : ℝ) (P : Matrix m (n_w ⊕ n_w) ℝ) (M : k → Matrix m m ℝ) : Prop :=
  IsLoneGainInputFeasible B V η_w P ∧ IsLoneGainStateFeasible A C V η_z M
theorem isLoneGainFeasible_def (A : k → Matrix n n ℝ) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ)
    (V : Matrix n m ℝ) (η_w η_z : ℝ) (P : Matrix m (n_w ⊕ n_w) ℝ) (M : k → Matrix m m ℝ) :
    IsLoneGainFeasible A B C V η_w η_z P M =
      (IsLoneGainInputFeasible B V η_w P ∧ IsLoneGainStateFeasible A C V η_z M) := by rfl
@[grind =] theorem isLoneGainFeasible_iff {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ}
    {C : Matrix n_z n ℝ} {V : Matrix n m ℝ} {η_w η_z : ℝ} {P : Matrix m (n_w ⊕ n_w) ℝ}
    {M : k → Matrix m m ℝ} : IsLoneGainFeasible A B C V η_w η_z P M ↔
      IsLoneGainInputFeasible B V η_w P ∧ IsLoneGainStateFeasible A C V η_z M := by exact Iff.rfl
section FeasibleProjections
variable {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ} {V : Matrix n m ℝ}
  {η_w η_z : ℝ} {P : Matrix m (n_w ⊕ n_w) ℝ} {M : k → Matrix m m ℝ}
theorem IsLoneGainFeasible.input (h : IsLoneGainFeasible A B C V η_w η_z P M) :
    IsLoneGainInputFeasible B V η_w P := h.1
theorem IsLoneGainFeasible.state (h : IsLoneGainFeasible A B C V η_w η_z P M) :
    IsLoneGainStateFeasible A C V η_z M := h.2
theorem IsLoneGainFeasible.eta_z_pos (h : IsLoneGainFeasible A B C V η_w η_z P M) : 0 < η_z :=
  h.state.eta_pos
theorem IsLoneGainFeasible.eta_w_nonneg [Nonempty n_w]
    (h : IsLoneGainFeasible A B C V η_w η_z P M) : 0 ≤ η_w := h.input.eta_nonneg
theorem IsLoneGainFeasible.div_nonneg [Nonempty n_w] (h : IsLoneGainFeasible A B C V η_w η_z P M) :
    0 ≤ η_w / η_z := _root_.div_nonneg h.eta_w_nonneg h.eta_z_pos.le
end FeasibleProjections
end LoneStateAndFeasibleDefs

section LoneDissipationHelpers
private lemma mulVec_nonneg_of_entrywiseNonneg {r c : Type*} [Fintype c] {M : Matrix r c ℝ}
    (hM : IsEntrywiseNonneg M) {p : c → ℝ} (hp : 0 ≤ p) : 0 ≤ M *ᵥ p := fun i ↦
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM i j) (hp j)
private lemma one_dotProduct_mulVec_eq {r c : Type*} [Fintype r] [Fintype c] (M : Matrix r c ℝ)
    (p : c → ℝ) : (1 : r → ℝ) ⬝ᵥ (M *ᵥ p) = (Mᵀ *ᵥ 1) ⬝ᵥ p := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
private lemma vecL1Norm_sum_le {ι n_z : Type*} [Fintype n_z] (s : Finset ι) (g : ι → n_z → ℝ) :
    vecL1Norm (∑ j ∈ s, g j) ≤ ∑ j ∈ s, vecL1Norm (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      linarith [vecL1Norm_add_le (g a) (∑ j ∈ s, g j), ih]
private lemma rightDirDeriv_div_const {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → ℝ)
    {c : ℝ} (hc : 0 < c) (x v : E) :
    TauCeti.rightDirDeriv (fun y ↦ g y / c) x v = TauCeti.rightDirDeriv g x v / c := by
  rw [TauCeti.rightDirDeriv_def, TauCeti.rightDirDeriv_def]
  conv_rhs => rw [div_eq_inv_mul, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg (inv_nonneg.mpr hc.le)]
  congr 1; ext r; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
  exact ⟨fun ⟨t, ht, hr⟩ ↦ ⟨(g (x + t • v) - g x) / t, ⟨t, ht, rfl⟩, by rw [← hr]; ring⟩,
    fun ⟨_, ⟨t, ht, rfl⟩, hr⟩ ↦ ⟨t, ht, by rw [← hr]; ring⟩⟩
/-- Primal gauge bound `vRepGauge V (B *ᵥ w) ≤ η_w * vecL1Norm w` under input feasibility. -/
theorem vRepGauge_mulVec_le_of_isLoneGainInputFeasible {n n_w m : Type*} [Fintype n_w] [Fintype m]
    {B : Matrix n n_w ℝ} {V : Matrix n m ℝ} {η_w : ℝ} {P : Matrix m (n_w ⊕ n_w) ℝ}
    (hIn : IsLoneGainInputFeasible B V η_w P) (w : n_w → ℝ) :
    vRepGauge V (B *ᵥ w) ≤ η_w * vecL1Norm w := by
  obtain ⟨p, hp0, hp_sum, hBp⟩ := exists_nonneg_hStack_mulVec_eq w
  have hBw : B *ᵥ w = V *ᵥ (P *ᵥ p) := by rw [← hBp B, hIn.hStack_eq, Matrix.mulVec_mulVec]
  refine (vRepGauge_le_of_primal hBw
    (mulVec_nonneg_of_entrywiseNonneg hIn.nonneg hp0)).trans_eq ?_
  rw [one_dotProduct_mulVec_eq, ← hIn.smul_one_eq, smul_dotProduct, smul_eq_mul, hp_sum]
/-- Input directional-derivative bound `vRepDirDeriv V x (B *ᵥ w) ≤ η_w * vecL1Norm w`. -/
theorem vRepDirDeriv_mulVec_le_of_isLoneGainInputFeasible {n n_w m : Type*} [Finite n]
    [Fintype n_w] [Fintype m] {B : Matrix n n_w ℝ} {V : Matrix n m ℝ} {η_w : ℝ}
    {P : Matrix m (n_w ⊕ n_w) ℝ} (hV : (0 : n → ℝ) ∈ interior (vRepSet V))
    (hIn : IsLoneGainInputFeasible B V η_w P) (x : n → ℝ) (w : n_w → ℝ) :
    vRepDirDeriv V x (B *ᵥ w) ≤ η_w * vecL1Norm w := by
  let _ := Fintype.ofFinite n
  obtain ⟨⟨h, _, hhV, hhz⟩, _⟩ := isGreatest_vRepDirDeriv_primal hV x (B *ᵥ w)
  exact (hhz ▸ (isGreatest_vRepGauge_dual hV (B *ᵥ w)).2 ⟨h, hhV, rfl⟩).trans
    (vRepGauge_mulVec_le_of_isLoneGainInputFeasible hIn w)

section StateDissipation
variable {n n_z m k : Type*} [Fintype n] [Fintype n_z] [Fintype m]
/-- Upper bound on `vRepDirDeriv V (x₁ - x₂) (f x₁ - f x₂)` via `A i *ᵥ (x₁ - x₂)`. -/
theorem vRepDirDeriv_sub_le_sup_of_hasDiffPolyhedralRelaxation [Fintype k]
    {f : (n → ℝ) → (n → ℝ)} {A : k → Matrix n n ℝ} (hf : HasDiffPolyhedralRelaxation f A)
    {V : Matrix n m ℝ} (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) (x₁ x₂ : n → ℝ) :
    vRepDirDeriv V (x₁ - x₂) (f x₁ - f x₂) ≤
      Finset.univ.sup' (@Finset.univ_nonempty k _ hf.nonempty)
        (fun i : k ↦ vRepDirDeriv V (x₁ - x₂) (A i *ᵥ (x₁ - x₂))) := by
  obtain ⟨h, hh, hhz⟩ := (isGreatest_vRepDirDeriv_subdiff hV (x₁ - x₂) (f x₁ - f x₂)).1
  dsimp only at hhz; rw [← hhz]
  exact dotProduct_sub_le_of_hasDiffPolyhedralRelaxation hf fun i ↦
    ((isGreatest_vRepDirDeriv_subdiff hV (x₁ - x₂) (A i *ᵥ (x₁ - x₂))).2 ⟨h, hh, rfl⟩).trans
      (Finset.le_sup' (fun j : k ↦ vRepDirDeriv V (x₁ - x₂) (A j *ᵥ (x₁ - x₂)))
        (Finset.mem_univ i))
/-- Vertex-matrix dissipation bound `vRepDirDeriv V x (A i *ᵥ x) ≤ -η_z * vecL1Norm (C *ᵥ x)`. -/
theorem vRepDirDeriv_mulVec_self_le_of_isLoneGainStateFeasible {A : k → Matrix n n ℝ}
    {C : Matrix n_z n ℝ} {V : Matrix n m ℝ} {η_z : ℝ} {M : k → Matrix m m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) (hSt : IsLoneGainStateFeasible A C V η_z M)
    (i : k) (x : n → ℝ) : vRepDirDeriv V x (A i *ᵥ x) ≤ -η_z * vecL1Norm (C *ᵥ x) := by
  obtain ⟨p, hxp, hp0, hp_sum⟩ := exists_vRepGauge_primal_eq hV x
  obtain ⟨Q, c, hQ0, hM_mul, _⟩ :=
    exists_entrywiseNonneg_add_smul_of_isOffDiagNonneg (hSt.offDiagNonneg i)
  have hAx : A i *ᵥ x = V *ᵥ (Q *ᵥ p) + c • x := by
    rw [hxp, Matrix.mulVec_mulVec, hSt.mul_eq i, ← Matrix.mulVec_mulVec, hM_mul p,
      Matrix.mulVec_add, Matrix.mulVec_smul]
  have hdir_le := vRepDirDeriv_le_of_decomp hV hAx (mulVec_nonneg_of_entrywiseNonneg hQ0 hp0)
  have hrhs_eq : (1 : m → ℝ) ⬝ᵥ (Q *ᵥ p) + vRepGauge V x * c =
      -η_z * ∑ j : m, vecL1Norm (C *ᵥ Vᵀ j) * p j := by
    rw [show (1 : m → ℝ) ⬝ᵥ (Q *ᵥ p) + vRepGauge V x * c = (1 : m → ℝ) ⬝ᵥ (Q *ᵥ p + c • p) by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, ← hp_sum, mul_comm], ← hM_mul p,
      one_dotProduct_mulVec_eq, ← hSt.neg_smul_eq i]; simp [dotProduct, Finset.mul_sum, mul_assoc]
  have hCx_eq : C *ᵥ x = ∑ j : m, p j • (C *ᵥ Vᵀ j) := by
    rw [hxp, show V *ᵥ p = ∑ j : m, p j • Vᵀ j by ext r; simp [Matrix.mulVec, dotProduct, mul_comm]]
    simpa only [Matrix.mulVecLin_apply, map_smul] using
      map_sum C.mulVecLin (fun j : m ↦ p j • Vᵀ j) Finset.univ
  have hnorm_le : vecL1Norm (C *ᵥ x) ≤ ∑ j : m, vecL1Norm (C *ᵥ Vᵀ j) * p j := by
    rw [hCx_eq]; refine (vecL1Norm_sum_le Finset.univ _).trans_eq ?_
    exact Finset.sum_congr rfl fun j _ ↦ by rw [vecL1Norm_smul, abs_of_nonneg (hp0 j), mul_comm]
  linarith [hdir_le.trans_eq hrhs_eq,
    mul_le_mul_of_nonpos_left hnorm_le (neg_nonpos.mpr hSt.eta_pos.le)]
/-- Unforced incremental state-output dissipation bound under `IsLoneGainStateFeasible`. -/
theorem vRepDirDeriv_sub_le_of_isLoneGainStateFeasible [Fintype k] {f : (n → ℝ) → (n → ℝ)}
    {A : k → Matrix n n ℝ} {C : Matrix n_z n ℝ} {V : Matrix n m ℝ} {η_z : ℝ} {M : k → Matrix m m ℝ}
    (hf : HasDiffPolyhedralRelaxation f A) (hV : (0 : n → ℝ) ∈ interior (vRepSet V))
    (hSt : IsLoneGainStateFeasible A C V η_z M) (x₁ x₂ : n → ℝ) :
    vRepDirDeriv V (x₁ - x₂) (f x₁ - f x₂) + η_z * vecL1Norm (C *ᵥ (x₁ - x₂)) ≤ 0 := by
  linarith [(vRepDirDeriv_sub_le_sup_of_hasDiffPolyhedralRelaxation hf hV x₁ x₂).trans
    (Finset.sup'_le (@Finset.univ_nonempty k _ hf.nonempty) _ fun i _ ↦
      vRepDirDeriv_mulVec_self_le_of_isLoneGainStateFeasible hV hSt i (x₁ - x₂))]
end StateDissipation
end LoneDissipationHelpers

section LoneMainTheorems
variable {n n_w n_z m k : Type*} [Fintype n] [Fintype n_w] [Fintype n_z] [Fintype m] [Fintype k]
  {f : (n → ℝ) → (n → ℝ)} {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ}
  {V : Matrix n m ℝ} {η_w η_z : ℝ} {P : Matrix m (n_w ⊕ n_w) ℝ} {M : k → Matrix m m ℝ}
/-- Combined polyhedral directional-derivative dissipation inequality under `IsLoneGainFeasible`. -/
theorem vRepDirDeriv_dissipation_of_isLoneGainFeasible (hf : HasDiffPolyhedralRelaxation f A)
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V))
    (hFeas : IsLoneGainFeasible A B C V η_w η_z P M) (x₁ x₂ : n → ℝ) (w₁ w₂ : n_w → ℝ) :
    vRepDirDeriv V (x₁ - x₂) (f x₁ - f x₂ + B *ᵥ (w₁ - w₂)) ≤
      -η_z * vecL1Norm (C *ᵥ (x₁ - x₂)) + η_w * vecL1Norm (w₁ - w₂) := by
  linarith [vRepDirDeriv_add_le hV (x₁ - x₂) (f x₁ - f x₂) (B *ᵥ (w₁ - w₂)),
    vRepDirDeriv_sub_le_of_isLoneGainStateFeasible hf hV hFeas.state x₁ x₂,
    vRepDirDeriv_mulVec_le_of_isLoneGainInputFeasible hV hFeas.input (x₁ - x₂) (w₁ - w₂)]
/-- Pointwise incremental `ℒ₁` storage dissipation for `x ↦ vRepGauge V x / η_z`. -/
theorem incr_lone_storage_dissipation (hf : HasDiffPolyhedralRelaxation f A)
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V))
    (hFeas : IsLoneGainFeasible A B C V η_w η_z P M) (x₁ x₂ : n → ℝ) (w₁ w₂ : n_w → ℝ) :
    TauCeti.rightDirDeriv (fun x ↦ vRepGauge V x / η_z) (x₁ - x₂)
        (f x₁ - f x₂ + B *ᵥ (w₁ - w₂)) ≤
      -vecL1Norm (C *ᵥ x₁ - C *ᵥ x₂) + (η_w / η_z) * vecL1Norm (w₁ - w₂) := by
  have hpos : 0 < η_z := hFeas.eta_z_pos
  rw [rightDirDeriv_div_const _ hpos, ← vRepDirDeriv_def, ← Matrix.mulVec_sub]
  exact (div_le_div_of_nonneg_right
    (vRepDirDeriv_dissipation_of_isLoneGainFeasible hf hV hFeas x₁ x₂ w₁ w₂) hpos.le).trans_eq
    (by field_simp [hpos.ne'])
/-- **Polyhedral Bound on Incremental `ℒ₁` Gain**: every feasible tuple `(V, η_w, η_z, P, M)` with
`0 ∈ interior (vRepSet V)` bounds `loneIncrGainRel` above by `ENNReal.ofReal (η_w / η_z)`. -/
theorem loneIncrGainRel_le_of_isLoneGainFeasible (hf : HasDiffPolyhedralRelaxation f A)
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V))
    (hFeas : IsLoneGainFeasible A B C V η_w η_z P M) :
    loneIncrGainRel (openStateSpaceRel f B C) ≤ ENNReal.ofReal (η_w / η_z) := by
  classical
  by_cases hnw : Nonempty n_w
  · have hpos : 0 < η_z := hFeas.eta_z_pos
    refine loneIncrGainRel_openStateSpaceRel_le (ψ := fun x ↦ vRepGauge V x / η_z)
      (fun v ↦ div_nonneg (vRepGauge_nonneg V v) hpos.le) (by simp) hFeas.div_nonneg
      fun w₁ z₁ w₂ z₂ x₁ x₂ htraj₁ htraj₂ _ ↦
        ⟨((continuous_vRepGauge hV).comp_continuousOn
          (htraj₁.continuousOn_state.sub htraj₂.continuousOn_state)).div_const η_z, fun t ht ↦ ?_⟩
    have hx_deriv : HasDerivWithinAt (fun s ↦ x₁ s - x₂ s)
        (f (x₁ t) - f (x₂ t) + B *ᵥ (w₁ t - w₂ t)) (Set.Ici 0) t :=
      ((htraj₁.1 t ht.le).sub (htraj₂.1 t ht.le)).congr_deriv (by rw [Matrix.mulVec_sub]; abel)
    refine ⟨_, (hasDerivWithinAt_vRepGauge_Ici_zero hV ht.le hx_deriv).div_const η_z, ?_⟩
    rw [htraj₁.2.2 t ht.le, htraj₂.2.2 t ht.le, vRepDirDeriv_def,
      ← rightDirDeriv_div_const _ hpos]
    exact incr_lone_storage_dissipation hf hV hFeas (x₁ t) (x₂ t) (w₁ t) (w₂ t)
  · have : IsEmpty n_w := not_nonempty_iff.mp hnw
    exact (loneIncrGainRel_le_ofReal_iff _ _).mpr fun w₁ _ w₂ _ _ _ _ hpos ↦
      absurd (by rw [l1SignalNorm_def]; simp [vecL1Norm_def]) hpos.ne'
/-- Infimum formulation of the polyhedral incremental `ℒ₁` gain upper bound. -/
theorem loneIncrGainRel_le_sInf_loneGainFeasible (f : (n → ℝ) → (n → ℝ))
    (A : k → Matrix n n ℝ) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ)
    (hf : HasDiffPolyhedralRelaxation f A) :
    loneIncrGainRel (openStateSpaceRel f B C) ≤
      sInf {γ : ℝ≥0∞ | ∃ (η_w η_z : ℝ) (V : Matrix n m ℝ) (P : Matrix m (n_w ⊕ n_w) ℝ)
        (M : k → Matrix m m ℝ), (0 : n → ℝ) ∈ interior (vRepSet V) ∧
          IsLoneGainFeasible A B C V η_w η_z P M ∧ γ = ENNReal.ofReal (η_w / η_z)} := by
  refine le_sInf ?_; rintro _ ⟨_, _, _, _, _, hV, hFeas, rfl⟩
  exact loneIncrGainRel_le_of_isLoneGainFeasible hf hV hFeas
end LoneMainTheorems

/-! ### 4. Polyhedral Bound on Incremental `ℒ_∞` Gain and Nagumo Invariance -/

section LinftyOutputDefs
variable {n n_z m : Type*} [Fintype m]
/-- Output feasibility condition for polyhedral incremental `ℒ_∞` gain estimation. -/
@[expose] def IsLinftyGainOutputFeasible (C : Matrix n_z n ℝ) (H : Matrix m n ℝ) (η_z : ℝ)
    (P : Matrix (n_z ⊕ n_z) m ℝ) : Prop :=
  IsEntrywiseNonneg P ∧ vStack C (-C) = P * H ∧ η_z • (1 : n_z ⊕ n_z → ℝ) = P *ᵥ 1
theorem isLinftyGainOutputFeasible_def (C : Matrix n_z n ℝ) (H : Matrix m n ℝ) (η_z : ℝ)
    (P : Matrix (n_z ⊕ n_z) m ℝ) : IsLinftyGainOutputFeasible C H η_z P =
      (IsEntrywiseNonneg P ∧ vStack C (-C) = P * H ∧
        η_z • (1 : n_z ⊕ n_z → ℝ) = P *ᵥ 1) := by rfl
@[grind =] theorem isLinftyGainOutputFeasible_iff {C : Matrix n_z n ℝ} {H : Matrix m n ℝ}
    {η_z : ℝ} {P : Matrix (n_z ⊕ n_z) m ℝ} : IsLinftyGainOutputFeasible C H η_z P ↔
      IsEntrywiseNonneg P ∧ vStack C (-C) = P * H ∧
        η_z • (1 : n_z ⊕ n_z → ℝ) = P *ᵥ 1 := by exact Iff.rfl
section OutputProjections
variable {C : Matrix n_z n ℝ} {H : Matrix m n ℝ} {η_z : ℝ} {P : Matrix (n_z ⊕ n_z) m ℝ}
theorem IsLinftyGainOutputFeasible.nonneg (h : IsLinftyGainOutputFeasible C H η_z P) :
    IsEntrywiseNonneg P := h.1
theorem IsLinftyGainOutputFeasible.vStack_eq (h : IsLinftyGainOutputFeasible C H η_z P) :
    vStack C (-C) = P * H := h.2.1
theorem IsLinftyGainOutputFeasible.smul_one_eq (h : IsLinftyGainOutputFeasible C H η_z P) :
    η_z • (1 : n_z ⊕ n_z → ℝ) = P *ᵥ 1 := h.2.2
/-- When the output dimension `n_z` is nonempty, output feasibility forces `0 ≤ η_z`. -/
theorem IsLinftyGainOutputFeasible.eta_nonneg [Nonempty n_z]
    (h : IsLinftyGainOutputFeasible C H η_z P) : 0 ≤ η_z := by
  obtain ⟨i₀⟩ := ‹Nonempty n_z›; have hi := congrFun h.smul_one_eq (.inl i₀)
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Matrix.mulVec, dotProduct] at hi
  exact hi ▸ Finset.sum_nonneg fun j _ ↦ h.nonneg (.inl i₀) j
end OutputProjections
end LinftyOutputDefs

section LinftyStateAndFeasibleDefs
variable {n n_w n_z m k : Type*} [Fintype n] [Fintype n_w] [Fintype m]
/-- State-input feasibility condition for polyhedral incremental `ℒ_∞` gain estimation. -/
@[expose]
def IsLinftyGainStateFeasible (A : k → Matrix n n ℝ) (B : Matrix n n_w ℝ) (H : Matrix m n ℝ)
    (η_w : ℝ) (M : k → Matrix m m ℝ) : Prop := 0 < η_w ∧ ∀ i : k, IsOffDiagNonneg (M i) ∧
  H * A i = M i * H ∧ -η_w • linftyInputFacetNorms B H = M i *ᵥ 1
theorem isLinftyGainStateFeasible_def (A : k → Matrix n n ℝ) (B : Matrix n n_w ℝ)
    (H : Matrix m n ℝ) (η_w : ℝ) (M : k → Matrix m m ℝ) : IsLinftyGainStateFeasible A B H η_w M =
      (0 < η_w ∧ ∀ i : k, IsOffDiagNonneg (M i) ∧ H * A i = M i * H ∧
        -η_w • linftyInputFacetNorms B H = M i *ᵥ 1) := by rfl
@[grind =] theorem isLinftyGainStateFeasible_iff {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ}
    {H : Matrix m n ℝ} {η_w : ℝ} {M : k → Matrix m m ℝ} : IsLinftyGainStateFeasible A B H η_w M ↔
      0 < η_w ∧ ∀ i : k, IsOffDiagNonneg (M i) ∧ H * A i = M i * H ∧
        -η_w • linftyInputFacetNorms B H = M i *ᵥ 1 := by exact Iff.rfl
section LinftyStateProjections
variable {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ} {H : Matrix m n ℝ} {η_w : ℝ}
  {M : k → Matrix m m ℝ}
theorem IsLinftyGainStateFeasible.eta_pos (h : IsLinftyGainStateFeasible A B H η_w M) : 0 < η_w :=
  h.1
theorem IsLinftyGainStateFeasible.offDiagNonneg (h : IsLinftyGainStateFeasible A B H η_w M)
    (i : k) : IsOffDiagNonneg (M i) := (h.2 i).1
theorem IsLinftyGainStateFeasible.mul_eq (h : IsLinftyGainStateFeasible A B H η_w M) (i : k) :
    H * A i = M i * H := (h.2 i).2.1
theorem IsLinftyGainStateFeasible.neg_smul_eq (h : IsLinftyGainStateFeasible A B H η_w M) (i : k) :
    -η_w • linftyInputFacetNorms B H = M i *ᵥ 1 := (h.2 i).2.2
end LinftyStateProjections
/-- Combined feasibility predicate for polyhedral incremental `ℒ_∞` gain estimation. -/
@[expose] def IsLinftyGainFeasible (A : k → Matrix n n ℝ) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ)
    (H : Matrix m n ℝ) (η_z η_w : ℝ) (P : Matrix (n_z ⊕ n_z) m ℝ) (M : k → Matrix m m ℝ) : Prop :=
  IsLinftyGainStateFeasible A B H η_w M ∧ IsLinftyGainOutputFeasible C H η_z P
theorem isLinftyGainFeasible_def (A : k → Matrix n n ℝ) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ)
    (H : Matrix m n ℝ) (η_z η_w : ℝ) (P : Matrix (n_z ⊕ n_z) m ℝ) (M : k → Matrix m m ℝ) :
    IsLinftyGainFeasible A B C H η_z η_w P M =
      (IsLinftyGainStateFeasible A B H η_w M ∧ IsLinftyGainOutputFeasible C H η_z P) := by rfl
@[grind =] theorem isLinftyGainFeasible_iff {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ}
    {C : Matrix n_z n ℝ} {H : Matrix m n ℝ} {η_z η_w : ℝ} {P : Matrix (n_z ⊕ n_z) m ℝ}
    {M : k → Matrix m m ℝ} : IsLinftyGainFeasible A B C H η_z η_w P M ↔
      IsLinftyGainStateFeasible A B H η_w M ∧ IsLinftyGainOutputFeasible C H η_z P := by
  exact Iff.rfl
section LinftyFeasibleProjections
variable {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ} {H : Matrix m n ℝ}
  {η_z η_w : ℝ} {P : Matrix (n_z ⊕ n_z) m ℝ} {M : k → Matrix m m ℝ}
theorem IsLinftyGainFeasible.state (h : IsLinftyGainFeasible A B C H η_z η_w P M) :
    IsLinftyGainStateFeasible A B H η_w M := h.1
theorem IsLinftyGainFeasible.output (h : IsLinftyGainFeasible A B C H η_z η_w P M) :
    IsLinftyGainOutputFeasible C H η_z P := h.2
theorem IsLinftyGainFeasible.eta_w_pos (h : IsLinftyGainFeasible A B C H η_z η_w P M) : 0 < η_w :=
  h.state.eta_pos
theorem IsLinftyGainFeasible.eta_z_nonneg [Nonempty n_z]
    (h : IsLinftyGainFeasible A B C H η_z η_w P M) : 0 ≤ η_z := h.output.eta_nonneg
theorem IsLinftyGainFeasible.div_nonneg [Nonempty n_z]
    (h : IsLinftyGainFeasible A B C H η_z η_w P M) : 0 ≤ η_z / η_w :=
  _root_.div_nonneg h.eta_z_nonneg h.eta_w_pos.le
/-- Positive-scalar rescaling of `IsLinftyGainFeasible` under any `α > 0`. -/
theorem IsLinftyGainFeasible.scale (hFeas : IsLinftyGainFeasible A B C H η_z η_w P M) {α : ℝ}
    (hα : 0 < α) : IsLinftyGainFeasible A B C (α⁻¹ • H) (α * η_z) (α * η_w) (α • P) M := by
  refine ⟨⟨mul_pos hα hFeas.eta_w_pos, fun i ↦ ⟨hFeas.state.offDiagNonneg i,
      by rw [Matrix.smul_mul, Matrix.mul_smul, hFeas.state.mul_eq i], ?_⟩⟩,
    ⟨fun r j ↦ mul_nonneg hα.le (hFeas.output.nonneg r j),
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
         exact hFeas.output.vStack_eq,
      by rw [Matrix.smul_mulVec, ← hFeas.output.smul_one_eq, smul_smul]⟩⟩
  rw [linftyInputFacetNorms_smul_right, abs_of_pos (inv_pos.mpr hα), smul_smul,
    show -(α * η_w) * α⁻¹ = -η_w by field_simp [hα.ne']]; exact hFeas.state.neg_smul_eq i
/-- Exact scale-invariance equivalence for `IsLinftyGainFeasible` under any `α > 0`. -/
theorem isLinftyGainFeasible_scale_iff {α : ℝ} (hα : 0 < α) :
    IsLinftyGainFeasible A B C (α⁻¹ • H) (α * η_z) (α * η_w) (α • P) M ↔
      IsLinftyGainFeasible A B C H η_z η_w P M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.scale hα⟩; have h' := h.scale (inv_pos.mpr hα)
  rwa [inv_inv, smul_smul, mul_inv_cancel₀ hα.ne', one_smul, smul_smul, inv_mul_cancel₀ hα.ne',
    one_smul, inv_mul_cancel_left₀ hα.ne', inv_mul_cancel_left₀ hα.ne'] at h'
end LinftyFeasibleProjections
end LinftyStateAndFeasibleDefs

section LinftyProofSteps
private lemma linftySignalNorm_eq_zero_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (v : ℝ → ι → ℝ) : linftySignalNorm v = 0 := by
  rw [linftySignalNorm_def]
  exact le_antisymm (iSup_le fun t ↦ by simp [Subsingleton.elim (v t) 0]) zero_le
section FacetInequalities
variable {n n_w m k : Type*} [Fintype n] [Fintype n_w]
/-- Hölder `(ℓ₁, ℓ_∞)` facet input bound `|H j ⬝ᵥ (B *ᵥ w)| ≤ linftyInputFacetNorms B H j * ‖w‖`. -/
theorem abs_dotProduct_mulVec_le_linftyInputFacetNorms (B : Matrix n n_w ℝ) (H : Matrix m n ℝ)
    (j : m) (w : n_w → ℝ) : |H j ⬝ᵥ (B *ᵥ w)| ≤ linftyInputFacetNorms B H j * ‖w‖ := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, linftyInputFacetNorms_apply]
  exact abs_dotProduct_le_vecL1Norm_mul_norm (Bᵀ *ᵥ H j) w
/-- Deduction of the Nagumo facet condition from the unforced facet inequality for `‖w‖ ≤ η_w`. -/
theorem nagumo_facet_le_zero_of_state_invariance_inequality {f : (n → ℝ) → (n → ℝ)}
    {B : Matrix n n_w ℝ} {H : Matrix m n ℝ} {η_w : ℝ} {j : m}
    (hineq : ∀ x₁ x₂ : n → ℝ, x₁ - x₂ ∈ hRepFacet H j →
      H j ⬝ᵥ (f x₁ - f x₂) ≤ -η_w * linftyInputFacetNorms B H j)
    {x₁ x₂ : n → ℝ} (hx : x₁ - x₂ ∈ hRepFacet H j) {w : n_w → ℝ} (hw : ‖w‖ ≤ η_w) :
    H j ⬝ᵥ (f x₁ - f x₂) + H j ⬝ᵥ (B *ᵥ w) ≤ 0 := by
  linarith [hineq x₁ x₂ hx, ((le_abs_self _).trans
    (abs_dotProduct_mulVec_le_linftyInputFacetNorms B H j w)).trans
      ((mul_le_mul_of_nonneg_left hw (linftyInputFacetNorms_nonneg B H j)).trans_eq
        (mul_comm _ _))]
variable [Fintype m]
/-- Facet inward-velocity bound `H j ⬝ᵥ (A i *ᵥ x) ≤ -η_w * linftyInputFacetNorms B H j`. -/
theorem dotProduct_mulVec_le_of_isLinftyGainStateFeasible {A : k → Matrix n n ℝ}
    {B : Matrix n n_w ℝ} {H : Matrix m n ℝ} {η_w : ℝ} {M : k → Matrix m m ℝ}
    (hSt : IsLinftyGainStateFeasible A B H η_w M) (i : k) {j : m} {x : n → ℝ}
    (hx : x ∈ hRepFacet H j) :
    H j ⬝ᵥ (A i *ᵥ x) ≤ -η_w * linftyInputFacetNorms B H j := by
  obtain ⟨Q, c, hQ0, hM_mul, _⟩ :=
    exists_entrywiseNonneg_add_smul_of_isOffDiagNonneg (hSt.offDiagNonneg i)
  obtain ⟨hx_eq, hx_le⟩ := mem_hRepFacet_iff.mp hx; rw [mem_hRepSet_iff] at hx_le
  have hHA : H j ⬝ᵥ (A i *ᵥ x) = (Q *ᵥ (H *ᵥ x)) j + c := by
    rw [show H j ⬝ᵥ (A i *ᵥ x) = ((H * A i) *ᵥ x) j by rw [← Matrix.mulVec_mulVec]; rfl,
      hSt.mul_eq i, ← Matrix.mulVec_mulVec, hM_mul (H *ᵥ x), Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, show (H *ᵥ x) j = 1 from hx_eq, mul_one]
  have hQ_le : (Q *ᵥ (H *ᵥ x)) j ≤ (Q *ᵥ 1) j :=
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hx_le r) (hQ0 j r)
  have h1 := congrFun (hSt.neg_smul_eq i) j; rw [hM_mul 1] at h1
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h1; linarith
variable [Fintype k]
/-- Nonlinear facet inward-velocity inequality on `hRepFacet H j`. -/
theorem dotProduct_sub_le_of_isLinftyGainStateFeasible {f : (n → ℝ) → (n → ℝ)}
    {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ} {H : Matrix m n ℝ} {η_w : ℝ} {M : k → Matrix m m ℝ}
    (hf : HasDiffPolyhedralRelaxation f A) (hSt : IsLinftyGainStateFeasible A B H η_w M) {j : m}
    {x₁ x₂ : n → ℝ} (hx : x₁ - x₂ ∈ hRepFacet H j) :
    H j ⬝ᵥ (f x₁ - f x₂) ≤ -η_w * linftyInputFacetNorms B H j :=
  dotProduct_sub_le_of_hasDiffPolyhedralRelaxation hf fun i ↦
    dotProduct_mulVec_le_of_isLinftyGainStateFeasible hSt i hx
/-- Facet Nagumo inwardness under `HasDiffPolyhedralRelaxation` and `IsLinftyGainStateFeasible`. -/
theorem nagumo_facet_le_zero_of_isLinftyGainStateFeasible {f : (n → ℝ) → (n → ℝ)}
    {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ} {H : Matrix m n ℝ} {η_w : ℝ} {M : k → Matrix m m ℝ}
    (hf : HasDiffPolyhedralRelaxation f A) (hSt : IsLinftyGainStateFeasible A B H η_w M) {j : m}
    {x₁ x₂ : n → ℝ} (hx : x₁ - x₂ ∈ hRepFacet H j) {w : n_w → ℝ} (hw : ‖w‖ ≤ η_w) :
    H j ⬝ᵥ (f x₁ - f x₂ + B *ᵥ w) ≤ 0 := by
  rw [dotProduct_add]
  exact nagumo_facet_le_zero_of_state_invariance_inequality
    (fun _ _ hy ↦ dotProduct_sub_le_of_isLinftyGainStateFeasible hf hSt hy) hx hw
end FacetInequalities

private lemma exists_last_zero_Ico {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg_cont : ContinuousOn g (Set.Icc 0 T)) (hg0 : g 0 ≤ 0) (hgT : 0 < g T) :
    ∃ t₀ ∈ Set.Ico 0 T, g t₀ = 0 ∧ ∀ s ∈ Set.Ioc t₀ T, 0 < g s := by
  let S : Set ℝ := {s ∈ Set.Icc 0 T | g s ≤ 0}; set t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Iic).csSup_mem ⟨0, ⟨le_rfl, hT⟩, hg0⟩ ⟨T, fun _ hs ↦ hs.1.2⟩
  have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by linarith [heq ▸ ht₀_mem.2]
  have hpos : ∀ s ∈ Set.Ioc t₀ T, 0 < g s := fun s hs ↦ by
    by_contra hle; push Not at hle
    exact not_le_of_gt hs.1 (le_csSup ⟨T, fun _ h ↦ h.1.2⟩ ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩)
  have hcwa : ContinuousWithinAt g (Set.Ioc t₀ T) t₀ :=
    (hg_cont t₀ ht₀_mem.1).mono fun _ hs ↦ ⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩
  have hne : (𝓝[Set.Ioc t₀ T] t₀).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt]; infer_instance
  exact ⟨t₀, ⟨ht₀_mem.1.1, ht₀_lt⟩, le_antisymm ht₀_mem.2 (ge_of_tendsto hcwa
    (eventually_nhdsWithin_of_forall fun s hs ↦ (hpos s hs).le)), hpos⟩

private lemma nagumo_radial_lip_bound {n n_w m : Type*} [Fintype n] [Fintype n_w] [Fintype m]
    [Nonempty m] {f : (n → ℝ) → (n → ℝ)} {B : Matrix n n_w ℝ} {H : Matrix m n ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {η_w : ℝ}
    (hnag : ∀ j : m, ∀ y₁ y₂ : n → ℝ, y₁ - y₂ ∈ hRepFacet H j →
      ∀ v : n_w → ℝ, ‖v‖ ≤ η_w → H j ⬝ᵥ (f y₁ - f y₂ + B *ᵥ v) ≤ 0)
    {p₁ p₂ : n → ℝ} {v : n_w → ℝ} (hv : ‖v‖ ≤ η_w) {Mx : ℝ} (hMx : ‖p₁ - p₂‖ ≤ Mx) {j : m}
    (hgt : 1 < Finset.univ.sup' Finset.univ_nonempty (fun r : m ↦ H r ⬝ᵥ (p₁ - p₂)))
    (hj : H j ⬝ᵥ (p₁ - p₂) = Finset.univ.sup' Finset.univ_nonempty (fun r : m ↦ H r ⬝ᵥ (p₁ - p₂))) :
    H j ⬝ᵥ (f p₁ - f p₂ + B *ᵥ v) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun r : m ↦ vecL1Norm (H r)) * (L : ℝ) * Mx *
        (Finset.univ.sup' Finset.univ_nonempty (fun r : m ↦ H r ⬝ᵥ (p₁ - p₂)) - 1) := by
  set μp : ℝ := Finset.univ.sup' Finset.univ_nonempty fun r : m ↦ H r ⬝ᵥ (p₁ - p₂)
  have hμ_pos : 0 < μp := zero_lt_one.trans hgt; let ptilde : n → ℝ := p₂ + μp⁻¹ • (p₁ - p₂)
  have hfacet : ptilde - p₂ ∈ hRepFacet H j := by
    rw [add_sub_cancel_left, mem_hRepFacet_iff, dotProduct_smul, smul_eq_mul, hj,
      inv_mul_cancel₀ hμ_pos.ne']
    refine ⟨rfl, mem_hRepSet_iff.mpr fun r ↦ ?_⟩
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun q : m ↦ H q ⬝ᵥ (p₁ - p₂)) (Finset.mem_univ r))
      (inv_nonneg.mpr hμ_pos.le)).trans_eq (inv_mul_cancel₀ hμ_pos.ne')
  have hnag_j := hnag j ptilde p₂ hfacet v hv
  have hsplit : H j ⬝ᵥ (f p₁ - f p₂ + B *ᵥ v) =
      H j ⬝ᵥ (f p₁ - f ptilde) + H j ⬝ᵥ (f ptilde - f p₂ + B *ᵥ v) := by
    rw [← dotProduct_add]; congr 1; abel
  have hdiff : ‖p₁ - ptilde‖ ≤ Mx * (μp - 1) := by
    have hsub : p₁ - ptilde = (1 - μp⁻¹) • (p₁ - p₂) := by
      ext r; simp only [ptilde, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h1θ : 1 - μp⁻¹ ≤ μp - 1 := (show 1 - μp⁻¹ = (μp - 1) / μp by field_simp [hμ_pos.ne']) ▸
      div_le_self (sub_pos.mpr hgt).le hgt.le
    rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hgt).le)]
    exact (mul_le_mul h1θ hMx (norm_nonneg _) (sub_pos.mpr hgt).le).trans_eq (mul_comm _ _)
  set CH : ℝ := Finset.univ.sup' Finset.univ_nonempty fun r : m ↦ vecL1Norm (H r)
  have hCH : 0 ≤ CH := (vecL1Norm_nonneg (H j)).trans
    (Finset.le_sup' (fun r : m ↦ vecL1Norm (H r)) (Finset.mem_univ j))
  have hf_lip : ‖f p₁ - f ptilde‖ ≤ (L : ℝ) * ‖p₁ - ptilde‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul p₁ ptilde
  have hlip : H j ⬝ᵥ (f p₁ - f ptilde) ≤ CH * (L : ℝ) * Mx * (μp - 1) :=
    ((le_abs_self _).trans (abs_dotProduct_le_vecL1Norm_mul_norm _ _)).trans
      ((mul_le_mul (Finset.le_sup' (fun r : m ↦ vecL1Norm (H r)) (Finset.mem_univ j))
        (hf_lip.trans (mul_le_mul_of_nonneg_left hdiff L.coe_nonneg)) (norm_nonneg _)
        hCH).trans_eq (by ring))
  linarith

/-- **Nagumo H-Representation Forward Invariance**: for any globally Lipschitz `f` and `0 ≤ η_w`,
inward facet velocity `H j ⬝ᵥ (f x₁ - f x₂ + B *ᵥ v) ≤ 0` on `hRepFacet H j` for `‖v‖ ≤ η_w`
implies `x₁ t - x₂ t ∈ hRepSet H` for all `t ≥ 0` whenever
`linftySignalNorm (w₁ - w₂) ≤ ENNReal.ofReal η_w`. -/
theorem mem_hRepSet_of_nagumo_invariance {n n_w n_z m : Type*} [Fintype n] [Fintype n_w] [Finite m]
    {f : (n → ℝ) → (n → ℝ)} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ} {H : Matrix m n ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {η_w : ℝ} (hη_w : 0 ≤ η_w)
    (hnag : ∀ j : m, ∀ x₁ x₂ : n → ℝ, x₁ - x₂ ∈ hRepFacet H j →
      ∀ v : n_w → ℝ, ‖v‖ ≤ η_w → H j ⬝ᵥ (f x₁ - f x₂ + B *ᵥ v) ≤ 0)
    {x₁ x₂ : ℝ → n → ℝ} {w₁ w₂ : ℝ → n_w → ℝ} {z₁ z₂ : ℝ → n_z → ℝ}
    (htraj₁ : IsOpenStateSpaceTraj f B C x₁ w₁ z₁) (htraj₂ : IsOpenStateSpaceTraj f B C x₂ w₂ z₂)
    (hw : linftySignalNorm (w₁ - w₂) ≤ ENNReal.ofReal η_w) :
    ∀ t ≥ 0, x₁ t - x₂ t ∈ hRepSet H := by
  classical
  let _ := Fintype.ofFinite m
  by_cases hm : Nonempty m
  · intro T hT
    have hw_pt : ∀ s ≥ 0, ‖w₁ s - w₂ s‖ ≤ η_w := (linftySignalNorm_le_ofReal_iff _ hη_w).mp hw
    let x : ℝ → n → ℝ := fun s ↦ x₁ s - x₂ s
    let x' : ℝ → n → ℝ := fun s ↦ f (x₁ s) - f (x₂ s) + B *ᵥ (w₁ s - w₂ s)
    have hx_cont : ContinuousOn x (Set.Ici 0) :=
      htraj₁.continuousOn_state.sub htraj₂.continuousOn_state
    have hx_deriv : ∀ s ≥ 0, HasDerivWithinAt x (x' s) (Set.Ioi s) s := fun s hs ↦
      (((htraj₁.1 s hs).sub (htraj₂.1 s hs)).congr_deriv (by
        dsimp only [x']; rw [Matrix.mulVec_sub]; abel)).mono fun _ (hu : s < _) ↦ hs.trans hu.le
    let μ : (n → ℝ) → ℝ := fun y ↦ Finset.univ.sup' Finset.univ_nonempty fun j : m ↦ H j ⬝ᵥ y
    have hμ_cont : Continuous μ := (Continuous.finset_sup' Finset.univ_nonempty fun j _ ↦ by
      change Continuous fun y : n → ℝ ↦ ∑ r : n, H j r * y r; fun_prop).congr fun y ↦
        Finset.sup'_apply Finset.univ_nonempty _ y
    suffices hμT : μ (x T) ≤ 1 from mem_hRepSet_iff.mpr fun j ↦
      (Finset.le_sup' (fun r : m ↦ H r ⬝ᵥ x T) (Finset.mem_univ j)).trans hμT
    by_contra hgt; push Not at hgt; let g : ℝ → ℝ := fun s ↦ μ (x s) - 1
    have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
      (hμ_cont.comp_continuousOn (hx_cont.mono Set.Icc_subset_Ici_self)).sub continuousOn_const
    obtain ⟨t₀, ⟨ht₀_0, ht₀_lt_T⟩, hg_t₀, hg_pos⟩ := exists_last_zero_Ico hT hg_cont
      (by simp [g, μ, x, htraj₁.2.1, htraj₂.2.1]) (sub_pos.mpr hgt)
    obtain ⟨Mx0, hMx0⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (hx_cont.mono Set.Icc_subset_Ici_self)
    set K : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun j : m ↦ vecL1Norm (H j)) *
      (L : ℝ) * max Mx0 0
    have hsl : ∀ s ∈ Set.Ioo t₀ T, ∀ r : ℝ, K * g s < r →
        ∃ᶠ u in 𝓝[>] s, (u - s)⁻¹ * (g u - g s) < r := fun s hs r hr ↦ by
      have hs0 : 0 ≤ s := ht₀_0.trans hs.1.le
      have h_all : ∀ᶠ u in 𝓝[>] s, ∀ j ∈ (Finset.univ : Finset m),
          H j ⬝ᵥ x u < μ (x s) + r * (u - s) :=
        (Filter.eventually_all_finset Finset.univ).mpr fun j _ ↦ by
          have hdj : HasDerivWithinAt (fun u ↦ H j ⬝ᵥ x u) (H j ⬝ᵥ x' s) (Set.Ioi s) s :=
            (⟨dotProductBilin ℝ ℝ (H j), LinearMap.continuous_of_finiteDimensional _⟩ :
              (n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hx_deriv s hs0)
          by_cases hj : H j ⬝ᵥ x s = μ (x s)
          · have hbj : H j ⬝ᵥ x' s < r := (nagumo_radial_lip_bound hf hnag (hw_pt s hs0)
              ((hMx0 s ⟨hs0, hs.2.le⟩).trans (le_max_left _ _))
              (by linarith [hg_pos s ⟨hs.1, hs.2.le⟩]) hj).trans_lt hr
            have htend := hasDerivWithinAt_iff_tendsto_slope.mp hdj
            rw [Set.sdiff_singleton_eq_self (lt_irrefl s)] at htend
            filter_upwards [htend.eventually (gt_mem_nhds hbj), self_mem_nhdsWithin]
              with u hu (hus : s < u)
            rw [slope_def_field, hj, div_lt_iff₀ (sub_pos.mpr hus)] at hu; linarith
          · have hlt : H j ⬝ᵥ x s < μ (x s) := lt_of_le_of_ne
              (Finset.le_sup' (fun q : m ↦ H q ⬝ᵥ x s) (Finset.mem_univ j)) hj
            have hcr : ContinuousWithinAt (fun u ↦ μ (x s) + r * (u - s)) (Set.Ioi s) s :=
              (by fun_prop : Continuous _).continuousWithinAt
            exact (hcr.sub hdj.continuousWithinAt).eventually
              (lt_mem_nhds (by simp [sub_pos, hlt])) |>.mono fun _ hu ↦ sub_pos.mp hu
      refine Eventually.frequently ?_
      filter_upwards [h_all, self_mem_nhdsWithin] with u hu (hus : s < u)
      have hμu : μ (x u) < μ (x s) + r * (u - s) := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr hu
      exact (inv_mul_lt_iff₀ (sub_pos.mpr hus)).mpr (by dsimp only [g]; linarith)
    have hgron : ∀ t₁ ∈ Set.Ioo t₀ T, g T ≤ g t₁ * Real.exp (K * (T - t₁)) := fun t₁ ht₁ ↦ by
      simpa only [gronwallBound_ε0] using le_gronwallBound_of_liminf_deriv_right_le (f := g)
        (f' := fun s ↦ K * g s) (δ := g t₁) (K := K) (ε := 0) (a := t₁) (b := T)
        (hg_cont.mono (Set.Icc_subset_Icc (ht₀_0.trans ht₁.1.le) le_rfl))
        (fun s hs r hr ↦ hsl s ⟨ht₁.1.trans_le hs.1, hs.2⟩ r hr) le_rfl (fun _ _ ↦ by linarith)
        T ⟨ht₁.2.le, le_rfl⟩
    have hlim : Tendsto (fun t₁ ↦ g t₁ * Real.exp (K * (T - t₁))) (𝓝[>] t₀) (𝓝 0) := by
      have hc1 : ContinuousWithinAt g (Set.Ioc t₀ T) t₀ :=
        (hg_cont t₀ ⟨ht₀_0, ht₀_lt_T.le⟩).mono fun _ hs ↦ ⟨ht₀_0.trans hs.1.le, hs.2⟩
      have hc2 : ContinuousWithinAt (fun t₁ : ℝ ↦ Real.exp (K * (T - t₁))) (Set.Ioc t₀ T) t₀ :=
        (by fun_prop : Continuous fun t₁ : ℝ ↦ Real.exp (K * (T - t₁))).continuousWithinAt
      have hm : Tendsto (fun t₁ ↦ g t₁ * Real.exp (K * (T - t₁))) (𝓝[Set.Ioc t₀ T] t₀)
          (𝓝 (g t₀ * Real.exp (K * (T - t₀)))) := hc1.mul hc2
      rwa [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt_T, hg_t₀, zero_mul] at hm
    linarith [sub_pos.mpr hgt, ge_of_tendsto hlim
      (eventually_of_mem (Ioo_mem_nhdsGT ht₀_lt_T) fun t₁ ht₁ ↦ hgron t₁ ht₁)]
  · have : IsEmpty m := not_nonempty_iff.mp hm
    exact fun _ _ ↦ mem_hRepSet_iff.mpr fun j ↦ (IsEmpty.false j).elim

/-- Forward invariance of `hRepSet H` under `HasDiffPolyhedralRelaxation` and
`IsLinftyGainStateFeasible`. -/
theorem mem_hRepSet_of_isLinftyGainStateFeasible {n n_w n_z m k : Type*} [Fintype n] [Fintype n_w]
    [Fintype m] [Fintype k] {f : (n → ℝ) → (n → ℝ)} {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ}
    {C : Matrix n_z n ℝ} {H : Matrix m n ℝ} {η_w : ℝ} {M : k → Matrix m m ℝ}
    (hf : HasDiffPolyhedralRelaxation f A) (hSt : IsLinftyGainStateFeasible A B H η_w M)
    {x₁ x₂ : ℝ → n → ℝ} {w₁ w₂ : ℝ → n_w → ℝ} {z₁ z₂ : ℝ → n_z → ℝ}
    (htraj₁ : IsOpenStateSpaceTraj f B C x₁ w₁ z₁) (htraj₂ : IsOpenStateSpaceTraj f B C x₂ w₂ z₂)
    (hw : linftySignalNorm (w₁ - w₂) ≤ ENNReal.ofReal η_w) :
    ∀ t ≥ 0, x₁ t - x₂ t ∈ hRepSet H :=
  mem_hRepSet_of_nagumo_invariance (lipschitzWith_of_hasDiffPolyhedralRelaxation hf) hSt.eta_pos.le
    (fun _ _ _ hx _ hv ↦ nagumo_facet_le_zero_of_isLinftyGainStateFeasible hf hSt hx hv)
    htraj₁ htraj₂ hw

section OutputBounds
variable {n n_z m : Type*} [Fintype n] [Fintype n_z] [Fintype m]
  {C : Matrix n_z n ℝ} {H : Matrix m n ℝ} {η_z : ℝ} {P : Matrix (n_z ⊕ n_z) m ℝ}
/-- Unconditional point-wise output norm bound `‖C *ᵥ x‖ ≤ max η_z 0` on `hRepSet H`. -/
theorem norm_mulVec_le_max_of_isLinftyGainOutputFeasible
    (hOut : IsLinftyGainOutputFeasible C H η_z P) {x : n → ℝ} (hx : x ∈ hRepSet H) :
    ‖C *ᵥ x‖ ≤ max η_z 0 := by
  rw [norm_mulVec_le_iff_vStack_le (le_max_right η_z 0), hOut.vStack_eq, ← Matrix.mulVec_mulVec]
  intro r; have hx_le := mem_hRepSet_iff.mp hx
  have hPr : (P *ᵥ (H *ᵥ x)) r ≤ (P *ᵥ 1) r :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx_le j) (hOut.nonneg r j)
  rw [← hOut.smul_one_eq, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hPr
  rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; exact hPr.trans (le_max_left η_z 0)
/-- Point-wise output norm bound `‖C *ᵥ x‖ ≤ η_z` on `hRepSet H` when `0 ≤ η_z`. -/
theorem norm_mulVec_le_of_isLinftyGainOutputFeasible (hOut : IsLinftyGainOutputFeasible C H η_z P)
    (hη_z : 0 ≤ η_z) {x : n → ℝ} (hx : x ∈ hRepSet H) : ‖C *ᵥ x‖ ≤ η_z :=
  (norm_mulVec_le_max_of_isLinftyGainOutputFeasible hOut hx).trans_eq (max_eq_left hη_z)
/-- Point-wise output norm bound `‖C *ᵥ x‖ ≤ η_z` on `hRepSet H` when `n_z` is nonempty. -/
theorem norm_mulVec_le_of_isLinftyGainOutputFeasible_nonempty [Nonempty n_z]
    (hOut : IsLinftyGainOutputFeasible C H η_z P) {x : n → ℝ} (hx : x ∈ hRepSet H) :
    ‖C *ᵥ x‖ ≤ η_z := norm_mulVec_le_of_isLinftyGainOutputFeasible hOut hOut.eta_nonneg hx
end OutputBounds

/-- Trajectory output `ℒ_∞` bound from H-representation state confinement. -/
theorem linftySignalNorm_output_le_of_isLinftyGainOutputFeasible {n n_w n_z m : Type*} [Fintype n]
    [Fintype n_w] [Fintype n_z] [Fintype m] {f : (n → ℝ) → (n → ℝ)} {B : Matrix n n_w ℝ}
    {C : Matrix n_z n ℝ} {H : Matrix m n ℝ} {η_z : ℝ} {P : Matrix (n_z ⊕ n_z) m ℝ}
    (hOut : IsLinftyGainOutputFeasible C H η_z P) {x₁ x₂ : ℝ → n → ℝ} {w₁ w₂ : ℝ → n_w → ℝ}
    {z₁ z₂ : ℝ → n_z → ℝ} (htraj₁ : IsOpenStateSpaceTraj f B C x₁ w₁ z₁)
    (htraj₂ : IsOpenStateSpaceTraj f B C x₂ w₂ z₂) (hx : ∀ t ≥ 0, x₁ t - x₂ t ∈ hRepSet H) :
    linftySignalNorm (z₁ - z₂) ≤ ENNReal.ofReal η_z := by
  classical
  by_cases hnz : Nonempty n_z
  · rw [linftySignalNorm_le_ofReal_iff _ hOut.eta_nonneg]; intro t ht
    rw [Pi.sub_apply, htraj₁.2.2 t ht, htraj₂.2.2 t ht, ← Matrix.mulVec_sub]
    exact norm_mulVec_le_of_isLinftyGainOutputFeasible_nonempty hOut (hx t ht)
  · have : IsEmpty n_z := not_nonempty_iff.mp hnz
    simp [linftySignalNorm_eq_zero_of_isEmpty (z₁ - z₂)]
end LinftyProofSteps

section LinftyMainTheorems
variable {n n_w n_z m k : Type*} [Fintype n] [Fintype n_w] [Fintype n_z] [Fintype m] [Fintype k]
/-- **Set-Invariance Form of the Polyhedral Incremental `ℒ_∞` Gain Bound** on
`X = η_w⁻¹ • hRepSet H` with gain `η_z / η_w`. -/
theorem incr_linfty_gain_bound {f : (n → ℝ) → (n → ℝ)} {A : k → Matrix n n ℝ}
    {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ} {H : Matrix m n ℝ} {η_z η_w : ℝ}
    {P : Matrix (n_z ⊕ n_z) m ℝ} {M : k → Matrix m m ℝ}
    (hf : HasDiffPolyhedralRelaxation f A) (hFeas : IsLinftyGainFeasible A B C H η_z η_w P M) :
    let X : Set (n → ℝ) := η_w⁻¹ • hRepSet H
    (∀ x₁ x₂ w₁ w₂ z₁ z₂, IsOpenStateSpaceTraj f B C x₁ w₁ z₁ →
      IsOpenStateSpaceTraj f B C x₂ w₂ z₂ → linftySignalNorm (w₁ - w₂) ≤ 1 →
        (∀ t ≥ 0, x₁ t - x₂ t ∈ X) ∧
          linftySignalNorm (z₁ - z₂) ≤ ENNReal.ofReal (η_z / η_w)) ∧
      (0 ≤ η_z → ∀ v ∈ X, ‖C *ᵥ v‖ ≤ η_z / η_w) := by
  have hpos : 0 < η_w := hFeas.eta_w_pos
  have hunit := hFeas.scale (inv_pos.mpr hpos)
  rw [inv_inv, inv_mul_cancel₀ hpos.ne', inv_mul_eq_div] at hunit
  have hH_eq : hRepSet (η_w • H) = η_w⁻¹ • hRepSet H := by
    simpa [inv_inv] using hRepSet_inv_smul (inv_pos.mpr hpos) H
  refine ⟨fun x₁ x₂ w₁ w₂ z₁ z₂ htraj₁ htraj₂ hw ↦ ?_, fun hη_z v hv ↦
    norm_mulVec_le_of_isLinftyGainOutputFeasible hunit.output (div_nonneg hη_z hpos.le)
      (hH_eq.symm ▸ hv)⟩
  have hx_mem : ∀ t ≥ 0, x₁ t - x₂ t ∈ hRepSet (η_w • H) :=
    mem_hRepSet_of_isLinftyGainStateFeasible hf hunit.state htraj₁ htraj₂ (by simpa using hw)
  exact ⟨fun t ht ↦ hH_eq ▸ hx_mem t ht,
    linftySignalNorm_output_le_of_isLinftyGainOutputFeasible hunit.output htraj₁ htraj₂ hx_mem⟩
/-- **Polyhedral Bound on Incremental `ℒ_∞` Gain**: every feasible tuple `(H, η_z, η_w, P, M)`
yields `linftyIncrGainRel (openStateSpaceRel f B C) ≤ ENNReal.ofReal (η_z / η_w)`. -/
theorem linftyIncrGainRel_le_of_isLinftyGainFeasible {f : (n → ℝ) → (n → ℝ)}
    {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ} {H : Matrix m n ℝ}
    {η_z η_w : ℝ} {P : Matrix (n_z ⊕ n_z) m ℝ} {M : k → Matrix m m ℝ}
    (hf : HasDiffPolyhedralRelaxation f A) (hFeas : IsLinftyGainFeasible A B C H η_z η_w P M) :
    linftyIncrGainRel (openStateSpaceRel f B C) ≤ ENNReal.ofReal (η_z / η_w) := by
  classical
  by_cases hnz : Nonempty n_z
  · have hpos : 0 < η_w := hFeas.eta_w_pos
    refine linftyIncrGainRel_openStateSpaceRel_le (X := η_w⁻¹ • hRepSet H)
      hFeas.div_nonneg ((incr_linfty_gain_bound hf hFeas).2 hFeas.eta_z_nonneg)
      fun w₁ z₁ w₂ z₂ x₁ x₂ htraj₁ htraj₂ R hR hw t ht ↦ ?_
    have hα : 0 < R / η_w := div_pos hR hpos
    have hscaled := hFeas.scale hα; rw [div_mul_cancel₀ _ hpos.ne'] at hscaled
    have hmem := mem_hRepSet_of_isLinftyGainStateFeasible hf hscaled.state htraj₁ htraj₂ hw t ht
    rwa [hRepSet_inv_smul hα, div_eq_mul_inv, mul_smul] at hmem
  · have : IsEmpty n_z := not_nonempty_iff.mp hnz
    exact (linftyIncrGainRel_le_ofReal_iff _ _).mpr fun _ z₁ _ z₂ _ _ _ _ ↦ by
      simp [linftySignalNorm_eq_zero_of_isEmpty (z₁ - z₂)]
/-- Infimum formulation of the polyhedral incremental `ℒ_∞` gain upper bound. -/
theorem linftyIncrGainRel_le_sInf_linftyGainFeasible (f : (n → ℝ) → (n → ℝ))
    (A : k → Matrix n n ℝ) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ)
    (hf : HasDiffPolyhedralRelaxation f A) :
    linftyIncrGainRel (openStateSpaceRel f B C) ≤
      sInf {γ : ℝ≥0∞ | ∃ (η_z η_w : ℝ) (H : Matrix m n ℝ) (P : Matrix (n_z ⊕ n_z) m ℝ)
        (M : k → Matrix m m ℝ),
          IsLinftyGainFeasible A B C H η_z η_w P M ∧ γ = ENNReal.ofReal (η_z / η_w)} := by
  refine le_sInf ?_; rintro _ ⟨_, _, _, _, _, hFeas, rfl⟩
  exact linftyIncrGainRel_le_of_isLinftyGainFeasible hf hFeas
end LinftyMainTheorems

/-! ### 5. Adjoint Duality and Scale Normalization -/

section AdjointAndNormalization
/-- Exact transpose equivalence between the `ℒ₁` input constraint and the `ℒ_∞` output constraint.
-/
theorem isLoneGainInputFeasible_iff_isLinftyGainOutputFeasible_transpose {n n_w m : Type*}
    [Fintype m] (B : Matrix n n_w ℝ) (V : Matrix n m ℝ) (η_w : ℝ) (P : Matrix m (n_w ⊕ n_w) ℝ) :
    IsLoneGainInputFeasible B V η_w P ↔ IsLinftyGainOutputFeasible Bᵀ Vᵀ η_w Pᵀ := by
  rw [isLoneGainInputFeasible_iff, isLinftyGainOutputFeasible_iff]
  refine ⟨fun ⟨hP, hVP, h1⟩ ↦ ⟨hP.transpose, ?_, h1⟩, fun ⟨hPT, hPV, h1⟩ ↦ ⟨hPT.transpose, ?_, h1⟩⟩
  · have ht := congrArg Matrix.transpose hVP
    rwa [transpose_hStack, Matrix.transpose_neg, Matrix.transpose_mul] at ht
  · have ht := congrArg Matrix.transpose hPV
    rwa [transpose_vStack, Matrix.transpose_neg, Matrix.transpose_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose] at ht

section AdjointStateAndFull
variable {n n_w n_z m k : Type*} [Fintype n] [Fintype n_z] [Fintype m]
/-- Exact transpose equivalence between the `ℒ₁` state constraint and the adjoint `ℒ_∞` state
constraint. -/
theorem isLoneGainStateFeasible_iff_isLinftyGainStateFeasible_transpose
    (A : k → Matrix n n ℝ) (C : Matrix n_z n ℝ) (V : Matrix n m ℝ) (η_z : ℝ)
    (M : k → Matrix m m ℝ) : IsLoneGainStateFeasible A C V η_z M ↔
      IsLinftyGainStateFeasible (fun i ↦ (A i)ᵀ) Cᵀ Vᵀ η_z (fun i ↦ (M i)ᵀ) := by
  rw [isLoneGainStateFeasible_iff, isLinftyGainStateFeasible_iff]
  refine and_congr_right' (forall_congr' fun i ↦ ⟨?_, ?_⟩)
  · rintro ⟨hM, hAV, h1⟩; refine ⟨hM.transpose, ?_, h1⟩
    have ht := congrArg Matrix.transpose hAV; rwa [Matrix.transpose_mul, Matrix.transpose_mul] at ht
  · rintro ⟨hMT, hVA, h1⟩; refine ⟨hMT.transpose, ?_, h1⟩
    have ht := congrArg Matrix.transpose hVA
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.transpose_transpose] at ht
/-- **Adjoint Duality**: `(V, η_w, η_z, P, M)` is `IsLoneGainFeasible` for `(A, B, C)` iff
`(Vᵀ, η_w, η_z, Pᵀ, fun i ↦ (M i)ᵀ)` is `IsLinftyGainFeasible` for `(fun i ↦ (A i)ᵀ, Cᵀ, Bᵀ)`. -/
theorem isLoneGainFeasible_iff_isLinftyGainFeasible_adjoint
    (A : k → Matrix n n ℝ) (B : Matrix n n_w ℝ) (C : Matrix n_z n ℝ) (V : Matrix n m ℝ)
    (η_w η_z : ℝ) (P : Matrix m (n_w ⊕ n_w) ℝ) (M : k → Matrix m m ℝ) :
    IsLoneGainFeasible A B C V η_w η_z P M ↔
      IsLinftyGainFeasible (fun i ↦ (A i)ᵀ) Cᵀ Bᵀ Vᵀ η_w η_z Pᵀ (fun i ↦ (M i)ᵀ) := by
  rw [isLoneGainFeasible_iff, isLinftyGainFeasible_iff, and_comm,
    isLoneGainInputFeasible_iff_isLinftyGainOutputFeasible_transpose,
    isLoneGainStateFeasible_iff_isLinftyGainStateFeasible_transpose]
/-- Positive-scalar rescaling of `IsLoneGainFeasible` under any `α > 0`. -/
theorem IsLoneGainFeasible.scale {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ}
    {C : Matrix n_z n ℝ} {V : Matrix n m ℝ} {η_w η_z : ℝ} {P : Matrix m (n_w ⊕ n_w) ℝ}
    {M : k → Matrix m m ℝ} (hFeas : IsLoneGainFeasible A B C V η_w η_z P M) {α : ℝ} (hα : 0 < α) :
    IsLoneGainFeasible A B C (α⁻¹ • V) (α * η_w) (α * η_z) (α • P) M := by
  rw [isLoneGainFeasible_iff_isLinftyGainFeasible_adjoint] at hFeas ⊢
  simpa only [Matrix.transpose_smul] using hFeas.scale hα
/-- Exact scale-invariance equivalence for `IsLoneGainFeasible` under any `α > 0`. -/
theorem isLoneGainFeasible_scale_iff {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ}
    {C : Matrix n_z n ℝ} {V : Matrix n m ℝ} {η_w η_z : ℝ} {P : Matrix m (n_w ⊕ n_w) ℝ}
    {M : k → Matrix m m ℝ} {α : ℝ} (hα : 0 < α) :
    IsLoneGainFeasible A B C (α⁻¹ • V) (α * η_w) (α * η_z) (α • P) M ↔
      IsLoneGainFeasible A B C V η_w η_z P M := by
  rw [isLoneGainFeasible_iff_isLinftyGainFeasible_adjoint,
    isLoneGainFeasible_iff_isLinftyGainFeasible_adjoint, Matrix.transpose_smul,
    Matrix.transpose_smul]
  exact isLinftyGainFeasible_scale_iff hα
/-- Unit-normalization equivalence for the `ℒ₁` gain feasibility conditions when `0 < η_w`. -/
theorem isLoneGainFeasible_unit_iff {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ}
    {C : Matrix n_z n ℝ} {V : Matrix n m ℝ} {η_w η_z : ℝ} {P : Matrix m (n_w ⊕ n_w) ℝ}
    {M : k → Matrix m m ℝ} (hη_w : 0 < η_w) :
    (IsLoneGainFeasible A B C V η_w η_z P M ↔
      IsLoneGainFeasible A B C (η_w • V) 1 (η_z / η_w) (η_w⁻¹ • P) M) ∧
      ((0 : n → ℝ) ∈ interior (vRepSet (η_w • V)) ↔
        (0 : n → ℝ) ∈ interior (vRepSet V)) ∧ 1 / (η_z / η_w) = η_w / η_z := by
  refine ⟨?_, zero_mem_interior_vRepSet_smul_iff hη_w.ne' V, one_div_div η_z η_w⟩
  have hiff := (isLoneGainFeasible_scale_iff (A := A) (B := B) (C := C) (V := V)
    (η_w := η_w) (η_z := η_z) (P := P) (M := M) (inv_pos.mpr hη_w)).symm
  rwa [inv_inv, inv_mul_cancel₀ hη_w.ne', inv_mul_eq_div] at hiff
end AdjointStateAndFull

/-- Unit-normalization equivalence for the `ℒ_∞` gain feasibility conditions when `0 < η_z`. -/
theorem isLinftyGainFeasible_unit_iff {n n_w n_z m k : Type*} [Fintype n] [Fintype n_w]
    [Fintype m] {A : k → Matrix n n ℝ} {B : Matrix n n_w ℝ} {C : Matrix n_z n ℝ}
    {H : Matrix m n ℝ} {η_z η_w : ℝ} {P : Matrix (n_z ⊕ n_z) m ℝ} {M : k → Matrix m m ℝ}
    (hη_z : 0 < η_z) :
    (IsLinftyGainFeasible A B C H η_z η_w P M ↔
      IsLinftyGainFeasible A B C (η_z • H) 1 (η_w / η_z) (η_z⁻¹ • P) M) ∧
      1 / (η_w / η_z) = η_z / η_w := by
  refine ⟨?_, one_div_div η_w η_z⟩
  have hiff := (isLinftyGainFeasible_scale_iff (A := A) (B := B) (C := C) (H := H)
    (η_z := η_z) (η_w := η_w) (P := P) (M := M) (inv_pos.mpr hη_z)).symm
  rwa [inv_inv, inv_mul_cancel₀ hη_z.ne', inv_mul_eq_div] at hiff
end AdjointAndNormalization
end Papers.arxiv_2207_04334
