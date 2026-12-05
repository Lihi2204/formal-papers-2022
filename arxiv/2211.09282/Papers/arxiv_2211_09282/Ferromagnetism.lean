module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gordon W. Semenoff, "Boundary
   ferromagnetism in zigzag edged graphene", arXiv:2211.09282, https://arxiv.org/abs/2211.09282,
   DOI: https://doi.org/10.1063/5.0135165. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Papers.arxiv_2211_09282.Contractions
public import Papers.arxiv_2211_09282.InteractionKernel
public import Papers.arxiv_2211_09282.SpinSinglet
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Projected Edge Hamiltonian, Fourier-Vandermonde Reduction, and Boundary Ferromagnetism

Cylinder edge fields, shifted charge density, projected interaction Hamiltonian $h_{\mathrm{int}}$,
positivity kernel theorem, longitudinal Fourier transform, reflection pairing, Cauchy residue and
Vandermonde pole-stripping, commutator reduction to `suNSingletSubspace (EdgeMode L)`, and boundary
ferromagnetism for Gordon W. Semenoff, *Boundary ferromagnetism in zigzag edged graphene*, *J. Math.
Phys.* 64, 072301 (2023) (`arXiv:2211.09282v1`), proved under standard Lean axioms.

## Source correspondence
* Abstract, Sec. III & IV (42–56, 481–685): `cylinderEdgeFieldAnnih`, `cylinderEdgeFieldCreate`,
  `cylinderEdgeFieldCreate_cylinderEdgeFieldAnnih_add`, `cylinderEdgeChargeDensity`,
  `cylinderEdgeChargeDensity_eq_sum_modes`, `summable_norm_cylinderEdgeChargeDensity`,
  `cylinderEdgeInteractionHam`, `inner_cylinderEdgeInteractionHam_self_re_eq_sum_basis`,
  `finite_patch_interaction_re_eq_sum_kernelEigenvalue`, `cylinderEdgeInteractionHam_eq_zero_iff`,
  `edgeModeFourierCoeff`, `sum_exp_neg_cylinderEdgeChargeDensity`, `fourier_edge_constraint_paired`,
  `sum_exp_pos_cylinderEdgeChargeDensity`, `fourier_edge_constraint_repaired`,
  `four_cos_mul_cos_eq_iff`, `cauchy_circleIntegral_sub_inv_sum`, `paired_edge_constraint_eq_zero`,
  `upper_edge_constraint_offdiag_same`, `upper_edge_constraint_offdiag_reflect`,
  `upper_edge_constraint_diag_pair`, `lie_paired_spinHopping_siteElectronNumber`,
  `upper_edge_spinHopping_eq_zero_same`, `upper_edge_spinHopping_eq_zero_reflect`,
  `forall_cylinderEdgeChargeDensity_eq_zero_iff`, `ker_cylinderEdgeInteractionHam_eq`,
  `ker_cylinderEdgeInteractionHam_eq_lieSubmodule`, `finrank_ker_cylinderEdgeInteractionHam`,
  `spinCasimir_eq_of_mem_ker_cylinderEdgeInteractionHam`, `boundary_ferromagnetism_main`,
  `exists_polarized_groundState_of_norm_eq_one`, `ker_cylinderEdgeInteractionHam_hubbard`,
  `ker_cylinderEdgeInteractionHam_coulomb`, `finrank_ker_hubbard_five`, `finrank_ker_coulomb_five`,
  `exists_polarized_coulomb_groundState_five`.

## Formalization Notes
* `arXiv:2211.09282v1`, `edge_zigzag.tex` `(\ref{constraint001})`–`(\ref{constraint003})` (lines
  570, 579, 586): the Fourier-transformed normal-ordering offset inside the $\ell$-sum is written as
  $-N\delta_{q,0}$, whereas each mode $\ell$ in $P_{\mathrm{edge}}^{(L)}(p, p) = \sum_\ell
  |\phi_\ell^{(0)}(p)|^2$ contributes $1 \cdot \delta_{q,0}$ (`fourier_edge_constraint_repaired`)
  and $2 \cdot \delta_{q,0}$ after pairing $\ell \leftrightarrow L - \ell$
  (`fourier_edge_constraint_paired`, matching $-2$ in `(\ref{constraint006})`). At $L = 5$, $q = 0$,
  $n = 0$, the $-N\delta_{q,0}$ sum is nonzero on `highestWeightSinglet` despite zero edge charge
  density (`fourier_edge_constraint_paper_offset_ne_zero_five`).
* `arXiv:2211.09282v1`, `edge_zigzag.tex` Section I (lines 107–110): the unscreened 3D Coulomb
  kernel fails positivity on `ZigzagCylinderA L` ($L \ge 2$) when $U_0 \le \kappa / \sqrt{3}$
  (`not_isPositiveInteractionKernel_coulomb_of_le`); `ker_cylinderEdgeInteractionHam_coulomb`,
  `finrank_ker_coulomb_five`, and `exists_polarized_coulomb_groundState_five` assume the
  regularization condition $0 \le \kappa$ and $2\kappa < U_0$.
-/

public section
namespace Papers.arxiv_2211_09282
open scoped InnerProductSpace ComplexConjugate Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

section CylinderEdgeOperators
variable {L : ℕ}

/-- Edge-band electron annihilation field $\psi_\sigma^{(0)}(p)$ on `ZigzagCylinderA L`. -/
noncomputable def cylinderEdgeFieldAnnih (σ : Fin 2) (p : ZigzagCylinderA L) :
    Module.End ℂ (SpinFermionFock (EdgeMode L)) :=
  ∑ ℓ : EdgeMode L, cylinderEdgeWave ℓ p • fermionAnnih σ ℓ
theorem cylinderEdgeFieldAnnih_def (σ : Fin 2) (p : ZigzagCylinderA L) :
    cylinderEdgeFieldAnnih σ p = ∑ ℓ : EdgeMode L, cylinderEdgeWave ℓ p • fermionAnnih σ ℓ := (rfl)
@[simp] theorem cylinderEdgeFieldAnnih_apply (σ : Fin 2) (p : ZigzagCylinderA L)
    (F : SpinFermionFock (EdgeMode L)) :
    cylinderEdgeFieldAnnih σ p F = ∑ ℓ : EdgeMode L, cylinderEdgeWave ℓ p • fermionAnnih σ ℓ F := by
  rw [cylinderEdgeFieldAnnih_def, LinearMap.sum_apply]; rfl

/-- Edge-band electron creation field $\psi_\sigma^{(0)\dagger}(p)$ on `ZigzagCylinderA L`. -/
noncomputable def cylinderEdgeFieldCreate (σ : Fin 2) (p : ZigzagCylinderA L) :
    Module.End ℂ (SpinFermionFock (EdgeMode L)) :=
  ∑ ℓ : EdgeMode L, star (cylinderEdgeWave ℓ p) • fermionCreate σ ℓ
theorem cylinderEdgeFieldCreate_def (σ : Fin 2) (p : ZigzagCylinderA L) :
    cylinderEdgeFieldCreate σ p =
      ∑ ℓ : EdgeMode L, star (cylinderEdgeWave ℓ p) • fermionCreate σ ℓ := (rfl)
@[simp] theorem cylinderEdgeFieldCreate_apply (σ : Fin 2) (p : ZigzagCylinderA L)
    (F : SpinFermionFock (EdgeMode L)) : cylinderEdgeFieldCreate σ p F =
      ∑ ℓ : EdgeMode L, star (cylinderEdgeWave ℓ p) • fermionCreate σ ℓ F := by
  rw [cylinderEdgeFieldCreate_def, LinearMap.sum_apply]; rfl
@[simp] theorem adjoint_cylinderEdgeFieldAnnih (σ : Fin 2) (p : ZigzagCylinderA L) :
    LinearMap.adjoint (cylinderEdgeFieldAnnih σ p) = cylinderEdgeFieldCreate σ p := by
  rw [cylinderEdgeFieldAnnih_def, cylinderEdgeFieldCreate_def, map_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [map_smulₛₗ, adjoint_fermionAnnih, RCLike.star_def]
@[simp] theorem adjoint_cylinderEdgeFieldCreate (σ : Fin 2) (p : ZigzagCylinderA L) :
    LinearMap.adjoint (cylinderEdgeFieldCreate σ p) = cylinderEdgeFieldAnnih σ p := by
  rw [← adjoint_cylinderEdgeFieldAnnih, LinearMap.adjoint_adjoint]
theorem cylinderEdgeFieldCreate_cylinderEdgeFieldAnnih_add (σ ρ : Fin 2) (p q : ZigzagCylinderA L)
    (F : SpinFermionFock (EdgeMode L)) :
    cylinderEdgeFieldCreate σ p (cylinderEdgeFieldAnnih ρ q F) +
        cylinderEdgeFieldAnnih ρ q (cylinderEdgeFieldCreate σ p F) =
      if σ = ρ then cylinderEdgeProjector q p • F else 0 := by
  simp only [cylinderEdgeFieldCreate_apply, cylinderEdgeFieldAnnih_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul]
  conv_lhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib]
  have hterm (ℓ ℓ' : EdgeMode L) : (cylinderEdgeWave ℓ' q * star (cylinderEdgeWave ℓ p)) •
        fermionCreate σ ℓ (fermionAnnih ρ ℓ' F) + (star (cylinderEdgeWave ℓ p) *
        cylinderEdgeWave ℓ' q) • fermionAnnih ρ ℓ' (fermionCreate σ ℓ F) =
      (cylinderEdgeWave ℓ' q * star (cylinderEdgeWave ℓ p)) •
        (if ρ = σ ∧ ℓ' = ℓ then F else 0) := by
    rw [mul_comm (star (cylinderEdgeWave ℓ p)), ← smul_add, add_comm (fermionCreate _ _ _),
      fermionAnnih_fermionCreate_add]; congr 1; split_ifs <;> rfl
  simp_rw [hterm]; by_cases hσρ : σ = ρ
  · subst hσρ; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, cylinderEdgeProjector_def,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun ℓ _ ↦ (Finset.sum_eq_single ℓ ?_ ?_).trans (by simp)
    · intro ℓ' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ ℓ) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσρ]
    exact Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun ℓ' _ ↦ by simp [Ne.symm hσρ]

/-- Shifted edge charge density $\rho^{(0)}(p)$ on `ZigzagCylinderA L`. -/
noncomputable def cylinderEdgeChargeDensity (p : ZigzagCylinderA L) :
    Module.End ℂ (SpinFermionFock (EdgeMode L)) :=
  (∑ σ : Fin 2, cylinderEdgeFieldCreate σ p ∘ₗ cylinderEdgeFieldAnnih σ p) -
    cylinderEdgeProjector p p • 1
theorem cylinderEdgeChargeDensity_def (p : ZigzagCylinderA L) : cylinderEdgeChargeDensity p =
    (∑ σ : Fin 2, cylinderEdgeFieldCreate σ p ∘ₗ cylinderEdgeFieldAnnih σ p) -
      cylinderEdgeProjector p p • 1 := (rfl)
@[simp] theorem cylinderEdgeChargeDensity_apply (p : ZigzagCylinderA L)
    (F : SpinFermionFock (EdgeMode L)) : cylinderEdgeChargeDensity p F =
      (∑ σ : Fin 2, cylinderEdgeFieldCreate σ p (cylinderEdgeFieldAnnih σ p F)) -
        cylinderEdgeProjector p p • F := by
  rw [cylinderEdgeChargeDensity_def, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, one_apply_eq_self]; rfl
theorem cylinderEdgeChargeDensity_eq_sum_modes (p : ZigzagCylinderA L) :
    cylinderEdgeChargeDensity p = ∑ ℓ : EdgeMode L, ∑ ℓ' : EdgeMode L,
      (star (cylinderEdgeWave ℓ p) * cylinderEdgeWave ℓ' p) •
        (if ℓ = ℓ' then siteChargeDensity ℓ else spinHopping ℓ ℓ') := by
  ext F; rw [cylinderEdgeChargeDensity_apply, LinearMap.sum_apply]
  simp_rw [LinearMap.sum_apply, LinearMap.smul_apply]
  have hquad : (∑ σ : Fin 2, cylinderEdgeFieldCreate σ p (cylinderEdgeFieldAnnih σ p F)) =
      ∑ ℓ : EdgeMode L, ∑ ℓ' : EdgeMode L,
        (star (cylinderEdgeWave ℓ p) * cylinderEdgeWave ℓ' p) • spinHopping ℓ ℓ' F := by
    trans ∑ σ : Fin 2, ∑ ℓ : EdgeMode L, ∑ ℓ' : EdgeMode L, (star (cylinderEdgeWave ℓ p) *
        cylinderEdgeWave ℓ' p) • fermionCreate σ ℓ (fermionAnnih σ ℓ' F)
    · refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [cylinderEdgeFieldCreate_apply, cylinderEdgeFieldAnnih_apply, map_sum, map_smul,
        Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun ℓ' _ ↦ by rw [mul_comm]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun ℓ' _ ↦ by rw [← Finset.smul_sum, spinHopping_apply])
  have hproj : cylinderEdgeProjector p p • F = ∑ ℓ : EdgeMode L, ∑ ℓ' : EdgeMode L,
        (star (cylinderEdgeWave ℓ p) * cylinderEdgeWave ℓ' p) • (if ℓ = ℓ' then F else 0) := by
    rw [cylinderEdgeProjector_def, Finset.sum_smul]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.sum_eq_single ℓ]; · simp [mul_comm]
    · intro ℓ' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ ℓ) h
  rw [hquad, hproj, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  rw [← smul_sub]; congr 1; by_cases h : ℓ = ℓ'
  · subst h; simp [siteChargeDensity_apply, siteElectronNumber_eq_spinHopping]
  · simp [h]
@[simp] theorem adjoint_cylinderEdgeChargeDensity (p : ZigzagCylinderA L) :
    LinearMap.adjoint (cylinderEdgeChargeDensity p) = cylinderEdgeChargeDensity p := by
  rw [cylinderEdgeChargeDensity_eq_sum_modes, map_sum]; simp_rw [map_sum, map_smulₛₗ]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  rw [show (starRingEnd ℂ) (star (cylinderEdgeWave ℓ' p) * cylinderEdgeWave ℓ p) =
    star (cylinderEdgeWave ℓ p) * cylinderEdgeWave ℓ' p by
      rw [RCLike.star_def, map_mul, starRingEnd_self_apply, mul_comm]]
  congr 1; by_cases h : ℓ' = ℓ
  · subst h; simp
  · simp [h, Ne.symm h]
private lemma lie_sum_right {ι R M : Type*} [LieRing R] [AddCommGroup M] [LieRingModule R M]
    (x : R) (s : Finset ι) (f : ι → M) : ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  exact Finset.induction_on s (by simp) fun a t ha ih ↦ by
    rw [Finset.sum_insert ha, lie_add, ih, Finset.sum_insert ha]
private lemma end_comm_apply {X : Type*} {A B : Module.End ℂ (SpinFermionFock X)}
    (h : ⁅A, B⁆ = 0) (v : SpinFermionFock X) : A (B v) = B (A v) := by
  rw [Ring.lie_def] at h
  simpa only [mul_apply_eq_comp] using LinearMap.congr_fun (sub_eq_zero.mp h) v
@[simp] theorem lie_spinJ_cylinderEdgeChargeDensity (a : Fin 3) (p : ZigzagCylinderA L) :
    ⁅(spinJ a : Module.End ℂ (SpinFermionFock (EdgeMode L))), cylinderEdgeChargeDensity p⁆ = 0 := by
  rw [cylinderEdgeChargeDensity_eq_sum_modes, lie_sum_right]
  refine Finset.sum_eq_zero fun ℓ _ ↦ (lie_sum_right _ _ _).trans (Finset.sum_eq_zero fun ℓ' _ ↦ ?_)
  rw [lie_smul]; by_cases h : ℓ = ℓ' <;> simp [h]
@[simp] theorem lie_totalCharge_cylinderEdgeChargeDensity (p : ZigzagCylinderA L) :
    ⁅(totalCharge : Module.End ℂ (SpinFermionFock (EdgeMode L))),
      cylinderEdgeChargeDensity p⁆ = 0 := by
  rw [cylinderEdgeChargeDensity_eq_sum_modes, lie_sum_right]
  refine Finset.sum_eq_zero fun ℓ _ ↦ (lie_sum_right _ _ _).trans (Finset.sum_eq_zero fun ℓ' _ ↦ ?_)
  rw [lie_smul]; by_cases h : ℓ = ℓ'
  · subst h; rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, siteChargeDensity_def, lie_sub,
      siteElectronNumber_eq_spinHopping, lie_totalCharge_spinHopping, Ring.lie_def, mul_one,
      one_mul, sub_self, sub_zero, smul_zero]
  · simp [h]
theorem spinSU2Action_cylinderEdgeChargeDensity (g : TauCeti.SU2) (p : ZigzagCylinderA L)
    (F : SpinFermionFock (EdgeMode L)) : spinSU2Action g (cylinderEdgeChargeDensity p F) =
      cylinderEdgeChargeDensity p (spinSU2Action g F) := by
  rw [cylinderEdgeChargeDensity_eq_sum_modes, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply]; congr 1; by_cases h : ℓ = ℓ'
  · subst h; rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, spinSU2Action_siteChargeDensity]
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h, spinSU2Action_spinHopping]
theorem summable_norm_cylinderEdgeChargeDensity [NeZero L] : Summable (fun p : ZigzagCylinderA L ↦
      ‖LinearMap.toContinuousLinearMap (cylinderEdgeChargeDensity p)‖) := by
  let op (ℓ ℓ' : EdgeMode L) :=
    LinearMap.toContinuousLinearMap (if ℓ = ℓ' then siteChargeDensity ℓ else spinHopping ℓ ℓ')
  refine (summable_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦ summable_sum fun ℓ' (_ : ℓ' ∈ Finset.univ) ↦
    (summable_norm_star_cylinderEdgeWave_mul ℓ ℓ').mul_right ‖op ℓ ℓ'‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [cylinderEdgeChargeDensity_eq_sum_modes, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  rw [map_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ' _ ↦ ?_)
  rw [map_smul, norm_smul]
theorem summable_norm_cylinderEdgeChargeDensity_apply [NeZero L]
    (F : SpinFermionFock (EdgeMode L)) :
    Summable (fun p : ZigzagCylinderA L ↦ ‖cylinderEdgeChargeDensity p F‖) :=
  ((summable_norm_cylinderEdgeChargeDensity (L := L)).mul_right ‖F‖).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun p ↦
      (LinearMap.toContinuousLinearMap (cylinderEdgeChargeDensity p)).le_opNorm F
end CylinderEdgeOperators

section ProjectedEdgeInteraction

/-- Projected two-body edge interaction Hamiltonian $h_{\mathrm{int}}$ on
`SpinFermionFock (EdgeMode L)`. -/
noncomputable def cylinderEdgeInteractionHam {L : ℕ}
    (V : ZigzagCylinderA L → ZigzagCylinderA L → ℝ) : Module.End ℂ (SpinFermionFock (EdgeMode L)) :=
  ContinuousLinearMap.toLinearMap ((2 : ℂ)⁻¹ • ∑' p : ZigzagCylinderA L, ∑' q : ZigzagCylinderA L,
    (V p q : ℂ) •
      LinearMap.toContinuousLinearMap (cylinderEdgeChargeDensity p ∘ₗ cylinderEdgeChargeDensity q))
theorem cylinderEdgeInteractionHam_def {L : ℕ} (V : ZigzagCylinderA L → ZigzagCylinderA L → ℝ) :
    cylinderEdgeInteractionHam V = ContinuousLinearMap.toLinearMap ((2 : ℂ)⁻¹ •
      ∑' p : ZigzagCylinderA L, ∑' q : ZigzagCylinderA L, (V p q : ℂ) •
        LinearMap.toContinuousLinearMap
          (cylinderEdgeChargeDensity p ∘ₗ cylinderEdgeChargeDensity q)) := (rfl)
private lemma clm_tsum_apply {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ι → E →L[ℂ] E} (hf : Summable f) (v : E) : (∑' i, f i) v = ∑' i, f i v :=
  (ContinuousLinearMap.apply ℂ E v).map_tsum hf
private lemma clm_summable_apply {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ι → E →L[ℂ] E} (hf : Summable f) (v : E) : Summable (fun i ↦ f i v) :=
  (ContinuousLinearMap.apply ℂ E v).summable hf
private noncomputable abbrev densityCLM {L : ℕ} (p : ZigzagCylinderA L) :=
  LinearMap.toContinuousLinearMap (cylinderEdgeChargeDensity p)
private noncomputable def pairDensityCLM {L : ℕ} (V : ZigzagCylinderA L → ZigzagCylinderA L → ℝ)
    (p q : ZigzagCylinderA L) : SpinFermionFock (EdgeMode L) →L[ℂ] SpinFermionFock (EdgeMode L) :=
  (V p q : ℂ) •
    LinearMap.toContinuousLinearMap (cylinderEdgeChargeDensity p ∘ₗ cylinderEdgeChargeDensity q)
private lemma norm_pair_density_le {L : ℕ} {V : ZigzagCylinderA L → ZigzagCylinderA L → ℝ} {B : ℝ}
    (hVB : ∀ p q, |V p q| ≤ B) (p q : ZigzagCylinderA L) :
    ‖pairDensityCLM V p q‖ ≤ max B 0 * (‖densityCLM p‖ * ‖densityCLM q‖) := by
  have hcomp : LinearMap.toContinuousLinearMap
      (cylinderEdgeChargeDensity p ∘ₗ cylinderEdgeChargeDensity q) =
      (densityCLM p).comp (densityCLM q) := by apply ContinuousLinearMap.ext; intro _; rfl
  rw [pairDensityCLM, norm_smul, Complex.norm_real, Real.norm_eq_abs, hcomp]
  exact mul_le_mul ((hVB p q).trans (le_max_left B 0))
    (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (le_max_right B 0)

section BoundedAndPositive
variable {L : ℕ} [NeZero L] {V : ZigzagCylinderA L → ZigzagCylinderA L → ℝ}

private lemma summable_norm_pair_prod (hB : ∃ B : ℝ, ∀ p q, |V p q| ≤ B) :
    Summable (fun pq : ZigzagCylinderA L × ZigzagCylinderA L ↦ ‖pairDensityCLM V pq.1 pq.2‖) := by
  obtain ⟨B, hVB⟩ := hB; have hρ := summable_norm_cylinderEdgeChargeDensity (L := L)
  exact ((hρ.mul_of_nonneg hρ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_left
    (max B 0)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun pq ↦ norm_pair_density_le hVB pq.1 pq.2
theorem summable_norm_cylinderEdgeInteractionHam_inner (hB : ∃ B : ℝ, ∀ p q, |V p q| ≤ B)
    (p : ZigzagCylinderA L) : Summable (fun q : ZigzagCylinderA L ↦ ‖(V p q : ℂ) •
      LinearMap.toContinuousLinearMap
        (cylinderEdgeChargeDensity p ∘ₗ cylinderEdgeChargeDensity q)‖) :=
  (summable_norm_pair_prod hB).prod_factor p
theorem summable_norm_cylinderEdgeInteractionHam_outer (hB : ∃ B : ℝ, ∀ p q, |V p q| ≤ B) :
    Summable (fun p : ZigzagCylinderA L ↦ ‖∑' q : ZigzagCylinderA L, (V p q : ℂ) •
      LinearMap.toContinuousLinearMap
        (cylinderEdgeChargeDensity p ∘ₗ cylinderEdgeChargeDensity q)‖) := by
  obtain ⟨B, hVB⟩ := hB; have hρ := summable_norm_cylinderEdgeChargeDensity (L := L)
  set C : ℝ := max B 0 * ∑' q : ZigzagCylinderA L, ‖densityCLM q‖
  refine (hρ.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  have hinn := summable_norm_cylinderEdgeInteractionHam_inner ⟨B, hVB⟩ p
  calc ‖∑' q, pairDensityCLM V p q‖ ≤ ∑' q, ‖pairDensityCLM V p q‖ := norm_tsum_le_tsum_norm hinn
    _ ≤ ∑' q, (max B 0 * ‖densityCLM p‖) * ‖densityCLM q‖ :=
        Summable.tsum_le_tsum (fun q ↦ by linarith [norm_pair_density_le hVB p q])
          hinn (hρ.mul_left _)
    _ = C * ‖densityCLM p‖ := by dsimp [C]; rw [tsum_mul_left]; ring
theorem cylinderEdgeInteractionHam_apply_of_bdd (hB : ∃ B : ℝ, ∀ p q, |V p q| ≤ B)
    (F : SpinFermionFock (EdgeMode L)) :
    cylinderEdgeInteractionHam V F = (2 : ℂ)⁻¹ • ∑' p : ZigzagCylinderA L, ∑' q : ZigzagCylinderA L,
      (V p q : ℂ) • cylinderEdgeChargeDensity p (cylinderEdgeChargeDensity q F) := by
  rw [cylinderEdgeInteractionHam_def, ContinuousLinearMap.coe_coe, smul_apply,
    clm_tsum_apply (summable_norm_cylinderEdgeInteractionHam_outer hB).of_norm F]
  exact congrArg ((2 : ℂ)⁻¹ • ·) (tsum_congr fun p ↦
    clm_tsum_apply (summable_norm_cylinderEdgeInteractionHam_inner hB p).of_norm F)
private lemma summable_vec_inner (hB : ∃ B : ℝ, ∀ p q, |V p q| ≤ B)
    (F : SpinFermionFock (EdgeMode L)) (p : ZigzagCylinderA L) :
    Summable (fun q : ZigzagCylinderA L ↦
      (V p q : ℂ) • cylinderEdgeChargeDensity p (cylinderEdgeChargeDensity q F)) :=
  clm_summable_apply (summable_norm_cylinderEdgeInteractionHam_inner hB p).of_norm F
private lemma summable_vec_outer (hB : ∃ B : ℝ, ∀ p q, |V p q| ≤ B)
    (F : SpinFermionFock (EdgeMode L)) : Summable (fun p : ZigzagCylinderA L ↦
      ∑' q : ZigzagCylinderA L,
        (V p q : ℂ) • cylinderEdgeChargeDensity p (cylinderEdgeChargeDensity q F)) :=
  (clm_summable_apply (summable_norm_cylinderEdgeInteractionHam_outer hB).of_norm F).congr fun p ↦
    clm_tsum_apply (summable_norm_cylinderEdgeInteractionHam_inner hB p).of_norm F
theorem inner_cylinderEdgeInteractionHam_of_bdd (hB : ∃ B : ℝ, ∀ p q, |V p q| ≤ B)
    (u v : SpinFermionFock (EdgeMode L)) : ⟪u, cylinderEdgeInteractionHam V v⟫_ℂ =
      (2 : ℂ)⁻¹ * ∑' p : ZigzagCylinderA L, ∑' q : ZigzagCylinderA L,
        (V p q : ℂ) * ⟪cylinderEdgeChargeDensity p u, cylinderEdgeChargeDensity q v⟫_ℂ := by
  let φ : SpinFermionFock (EdgeMode L) →L[ℂ] ℂ := innerSL ℂ u
  rw [cylinderEdgeInteractionHam_apply_of_bdd hB v, inner_smul_right]; congr 1
  change φ (∑' p, ∑' q, (V p q : ℂ) •
    cylinderEdgeChargeDensity p (cylinderEdgeChargeDensity q v)) = _
  rw [φ.map_tsum (summable_vec_outer hB v)]
  refine tsum_congr fun p ↦ (φ.map_tsum (summable_vec_inner hB v p)).trans (tsum_congr fun q ↦ ?_)
  change ⟪u, (V p q : ℂ) • cylinderEdgeChargeDensity p (cylinderEdgeChargeDensity q v)⟫_ℂ = _
  rw [inner_smul_right, ← LinearMap.adjoint_inner_left, adjoint_cylinderEdgeChargeDensity]
private lemma summable_inner_density_prod (hB : ∃ B : ℝ, ∀ p q, |V p q| ≤ B)
    (u v : SpinFermionFock (EdgeMode L)) : Summable (fun pq : ZigzagCylinderA L ×
      ZigzagCylinderA L ↦ (V pq.1 pq.2 : ℂ) *
        ⟪cylinderEdgeChargeDensity pq.1 u, cylinderEdgeChargeDensity pq.2 v⟫_ℂ) := by
  obtain ⟨B, hVB⟩ := hB
  have hρu := summable_norm_cylinderEdgeChargeDensity_apply (L := L) u
  have hρv := summable_norm_cylinderEdgeChargeDensity_apply (L := L) v
  refine Summable.of_norm_bounded
    ((hρu.mul_of_nonneg hρv (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_left (max B 0))
    fun pq ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul ((hVB pq.1 pq.2).trans (le_max_left B 0))
    (norm_inner_le_norm _ _) (norm_nonneg _) (le_max_right B 0)
theorem adjoint_cylinderEdgeInteractionHam_of_symm_of_bdd (hsymm : ∀ p q, V p q = V q p)
    (hB : ∃ B : ℝ, ∀ p q, |V p q| ≤ B) :
    LinearMap.adjoint (cylinderEdgeInteractionHam V) = cylinderEdgeInteractionHam V := by
  ext u; refine ext_inner_right ℂ fun v ↦ ?_
  rw [LinearMap.adjoint_inner_left, inner_cylinderEdgeInteractionHam_of_bdd hB,
    ← inner_conj_symm (cylinderEdgeInteractionHam V u) v,
    inner_cylinderEdgeInteractionHam_of_bdd hB, map_mul, map_inv₀, map_ofNat]; congr 1
  have hstar (f : ZigzagCylinderA L → ℂ) :
      starRingEnd ℂ (∑' x, f x) = ∑' x, starRingEnd ℂ (f x) := Complex.conjCLE.map_tsum
  rw [hstar, show (∑' p, starRingEnd ℂ (∑' q,
      (V p q : ℂ) * ⟪cylinderEdgeChargeDensity p v, cylinderEdgeChargeDensity q u⟫_ℂ)) =
      ∑' p, ∑' q, (V q p : ℂ) * ⟪cylinderEdgeChargeDensity q u, cylinderEdgeChargeDensity p v⟫_ℂ
    from tsum_congr fun p ↦ (hstar _).trans (tsum_congr fun q ↦ by
      rw [map_mul, Complex.conj_ofReal, inner_conj_symm, hsymm p q])]
  exact (summable_inner_density_prod hB u v).tsum_comm.symm
@[simp] theorem adjoint_cylinderEdgeInteractionHam
    (V : ZigzagCylinderA L → ZigzagCylinderA L → ℝ) [hV : IsPositiveInteractionKernel V] :
    LinearMap.adjoint (cylinderEdgeInteractionHam V) = cylinderEdgeInteractionHam V :=
  adjoint_cylinderEdgeInteractionHam_of_symm_of_bdd hV.symm hV.bdd
private lemma map_cylinderEdgeInteractionHam_of_comm (hB : ∃ B : ℝ, ∀ p q, |V p q| ≤ B)
    (T : SpinFermionFock (EdgeMode L) →ₗ[ℂ] SpinFermionFock (EdgeMode L))
    (hT : ∀ p u, T (cylinderEdgeChargeDensity p u) = cylinderEdgeChargeDensity p (T u))
    (F : SpinFermionFock (EdgeMode L)) :
    T (cylinderEdgeInteractionHam V F) = cylinderEdgeInteractionHam V (T F) := by
  let Tc := LinearMap.toContinuousLinearMap T
  rw [cylinderEdgeInteractionHam_apply_of_bdd hB F,
    cylinderEdgeInteractionHam_apply_of_bdd hB (T F), map_smul]; congr 1
  change Tc (∑' p, ∑' q, (V p q : ℂ) •
    cylinderEdgeChargeDensity p (cylinderEdgeChargeDensity q F)) = _
  rw [Tc.map_tsum (summable_vec_outer hB F)]
  refine tsum_congr fun p ↦ (Tc.map_tsum (summable_vec_inner hB F p)).trans (tsum_congr fun q ↦ ?_)
  change T ((V p q : ℂ) • cylinderEdgeChargeDensity p (cylinderEdgeChargeDensity q F)) = _
  rw [map_smul, hT p, hT q]
@[simp] theorem lie_spinJ_cylinderEdgeInteractionHam
    (V : ZigzagCylinderA L → ZigzagCylinderA L → ℝ) [hV : IsPositiveInteractionKernel V]
    (a : Fin 3) : ⁅(spinJ a : Module.End ℂ (SpinFermionFock (EdgeMode L))),
      cylinderEdgeInteractionHam V⁆ = 0 := by
  ext F; rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    LinearMap.zero_apply, sub_eq_zero]
  exact map_cylinderEdgeInteractionHam_of_comm hV.bdd (spinJ a)
    (fun p u ↦ end_comm_apply (lie_spinJ_cylinderEdgeChargeDensity a p) u) F
@[simp] theorem lie_totalCharge_cylinderEdgeInteractionHam
    (V : ZigzagCylinderA L → ZigzagCylinderA L → ℝ) [hV : IsPositiveInteractionKernel V] :
    ⁅(totalCharge : Module.End ℂ (SpinFermionFock (EdgeMode L))),
      cylinderEdgeInteractionHam V⁆ = 0 := by
  ext F; rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    LinearMap.zero_apply, sub_eq_zero]
  exact map_cylinderEdgeInteractionHam_of_comm hV.bdd totalCharge
    (fun p u ↦ end_comm_apply (lie_totalCharge_cylinderEdgeChargeDensity p) u) F
@[simp] theorem spinSU2Action_cylinderEdgeInteractionHam
    (V : ZigzagCylinderA L → ZigzagCylinderA L → ℝ) [hV : IsPositiveInteractionKernel V]
    (g : TauCeti.SU2) (F : SpinFermionFock (EdgeMode L)) :
    spinSU2Action g (cylinderEdgeInteractionHam V F) =
      cylinderEdgeInteractionHam V (spinSU2Action g F) :=
  map_cylinderEdgeInteractionHam_of_comm hV.bdd (spinSU2Action g).toLinearMap
    (spinSU2Action_cylinderEdgeChargeDensity g) F
@[simp] theorem inner_cylinderEdgeInteractionHam_self_im
    (V : ZigzagCylinderA L → ZigzagCylinderA L → ℝ) [IsPositiveInteractionKernel V]
    (F : SpinFermionFock (EdgeMode L)) : (⟪F, cylinderEdgeInteractionHam V F⟫_ℂ).im = 0 := by
  have him := congrArg Complex.im (show starRingEnd ℂ ⟪F, cylinderEdgeInteractionHam V F⟫_ℂ =
      ⟪F, cylinderEdgeInteractionHam V F⟫_ℂ by
    rw [inner_conj_symm, ← LinearMap.adjoint_inner_right, adjoint_cylinderEdgeInteractionHam V])
  rw [starRingEnd_apply, Complex.star_def, Complex.conj_im] at him; linarith
private lemma summable_norm_inner_density (u F : SpinFermionFock (EdgeMode L)) :
    Summable (fun p : ZigzagCylinderA L ↦ ‖⟪u, cylinderEdgeChargeDensity p F⟫_ℂ‖) :=
  ((summable_norm_cylinderEdgeChargeDensity_apply (L := L) F).mul_left ‖u‖).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun p ↦ norm_inner_le_norm u (cylinderEdgeChargeDensity p F)
theorem inner_cylinderEdgeInteractionHam_self_re_eq_sum_basis (hB : ∃ B : ℝ, ∀ p q, |V p q| ≤ B)
    {γ : Type*} [Fintype γ] (b : OrthonormalBasis γ ℂ (SpinFermionFock (EdgeMode L)))
    (F : SpinFermionFock (EdgeMode L)) : (⟪F, cylinderEdgeInteractionHam V F⟫_ℂ).re =
      (1 / 2 : ℝ) * ∑ g : γ, ∑' p : ZigzagCylinderA L, ∑' q : ZigzagCylinderA L,
        (star ⟪b g, cylinderEdgeChargeDensity p F⟫_ℂ * (V p q : ℂ) *
          ⟪b g, cylinderEdgeChargeDensity q F⟫_ℂ).re := by
  rw [inner_cylinderEdgeInteractionHam_of_bdd hB F F,
    show ((2 : ℂ)⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]; congr 1
  have hprod := summable_inner_density_prod hB F F
  rw [Complex.re_tsum hprod.prod]
  have hinner (p : ZigzagCylinderA L) :
      (∑' q, (V p q : ℂ) * ⟪cylinderEdgeChargeDensity p F, cylinderEdgeChargeDensity q F⟫_ℂ).re =
        ∑ g : γ, ∑' q : ZigzagCylinderA L, (star ⟪b g, cylinderEdgeChargeDensity p F⟫_ℂ *
          (V p q : ℂ) * ⟪b g, cylinderEdgeChargeDensity q F⟫_ℂ).re := by
    rw [Complex.re_tsum (hprod.prod_factor p)]
    simp_rw [show ∀ q : ZigzagCylinderA L,
      ((V p q : ℂ) * ⟪cylinderEdgeChargeDensity p F, cylinderEdgeChargeDensity q F⟫_ℂ).re =
        ∑ g : γ, (star ⟪b g, cylinderEdgeChargeDensity p F⟫_ℂ * (V p q : ℂ) *
          ⟪b g, cylinderEdgeChargeDensity q F⟫_ℂ).re from fun q ↦ by
      rw [← b.sum_inner_mul_inner (cylinderEdgeChargeDensity p F) (cylinderEdgeChargeDensity q F),
        Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun g _ ↦ congrArg Complex.re
        (by rw [RCLike.star_def, inner_conj_symm]; ring)]
    exact (hasSum_sum fun g (_ : g ∈ Finset.univ) ↦
      (summable_kernel_inner hB (summable_norm_inner_density (b g) F) p).hasSum).tsum_eq
  simp_rw [hinner]
  exact (hasSum_sum fun g (_ : g ∈ Finset.univ) ↦
    (summable_kernel_outer hB (summable_norm_inner_density (b g) F)).hasSum).tsum_eq
theorem inner_cylinderEdgeInteractionHam_self_re_nonneg
    (V : ZigzagCylinderA L → ZigzagCylinderA L → ℝ) [hV : IsPositiveInteractionKernel V]
    (F : SpinFermionFock (EdgeMode L)) : 0 ≤ (⟪F, cylinderEdgeInteractionHam V F⟫_ℂ).re := by
  let b := stdOrthonormalBasis ℂ (SpinFermionFock (EdgeMode L))
  rw [inner_cylinderEdgeInteractionHam_self_re_eq_sum_basis hV.bdd b F]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ ↦
    hV.quad_nonneg _ (summable_norm_inner_density (b g) F))
private lemma inner_re_eq_zero_iff_forall_charge [hV : IsPositiveInteractionKernel V]
    (F : SpinFermionFock (EdgeMode L)) : (⟪F, cylinderEdgeInteractionHam V F⟫_ℂ).re = 0 ↔
      ∀ p : ZigzagCylinderA L, cylinderEdgeChargeDensity p F = 0 := by
  let b := stdOrthonormalBasis ℂ (SpinFermionFock (EdgeMode L))
  refine ⟨fun hre p ↦ ?_, fun hzero ↦ ?_⟩
  · rw [inner_cylinderEdgeInteractionHam_self_re_eq_sum_basis hV.bdd b F, mul_eq_zero] at hre
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦
      hV.quad_nonneg _ (summable_norm_inner_density (b g) F)).mp (hre.resolve_left (by norm_num))
    rw [← b.sum_repr' (cylinderEdgeChargeDensity p F)]; refine Finset.sum_eq_zero fun g _ ↦ ?_
    rw [hV.eq_zero_of_quad_eq_zero _ (summable_norm_inner_density (b g) F)
      (hall g (Finset.mem_univ g)) p, zero_smul]
  · rw [cylinderEdgeInteractionHam_apply_of_bdd hV.bdd F]; simp [hzero]

/-- **Positivity kernel theorem**: `cylinderEdgeInteractionHam V F = 0` iff
`cylinderEdgeChargeDensity p F = 0` at every `p : ZigzagCylinderA L`. -/
theorem cylinderEdgeInteractionHam_eq_zero_iff
    (V : ZigzagCylinderA L → ZigzagCylinderA L → ℝ) [hV : IsPositiveInteractionKernel V]
    (F : SpinFermionFock (EdgeMode L)) : cylinderEdgeInteractionHam V F = 0 ↔
      ∀ p : ZigzagCylinderA L, cylinderEdgeChargeDensity p F = 0 := by
  refine ⟨fun h0 ↦ (inner_re_eq_zero_iff_forall_charge F).mp
    (by rw [h0, inner_zero_right, Complex.zero_re]), fun hall ↦ ?_⟩
  rw [cylinderEdgeInteractionHam_apply_of_bdd hV.bdd F]; simp [hall]
theorem inner_cylinderEdgeInteractionHam_self_eq_zero_iff
    (V : ZigzagCylinderA L → ZigzagCylinderA L → ℝ) [IsPositiveInteractionKernel V]
    (F : SpinFermionFock (EdgeMode L)) :
    ⟪F, cylinderEdgeInteractionHam V F⟫_ℂ = 0 ↔ cylinderEdgeInteractionHam V F = 0 :=
  ⟨fun h ↦ by rw [cylinderEdgeInteractionHam_eq_zero_iff V, ← inner_re_eq_zero_iff_forall_charge
    (V := V), h, Complex.zero_re], fun h ↦ by rw [h, inner_zero_right]⟩
theorem inner_cylinderEdgeInteractionHam_self_re_eq_zero_iff
    (V : ZigzagCylinderA L → ZigzagCylinderA L → ℝ) [IsPositiveInteractionKernel V]
    (F : SpinFermionFock (EdgeMode L)) : (⟪F, cylinderEdgeInteractionHam V F⟫_ℂ).re = 0 ↔
      F ∈ LinearMap.ker (cylinderEdgeInteractionHam V) := by
  rw [LinearMap.mem_ker, cylinderEdgeInteractionHam_eq_zero_iff V,
    inner_re_eq_zero_iff_forall_charge]
end BoundedAndPositive

theorem finite_patch_interaction_re_eq_sum_kernelEigenvalue {α H γ : Type*} [Fintype α]
    [DecidableEq α] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [Fintype γ] {V : α → α → ℝ} (hV : Matrix.IsHermitian V) (ρ : α → Module.End ℂ H)
    (hρ : ∀ x, LinearMap.adjoint (ρ x) = ρ x) (b : OrthonormalBasis γ ℂ H) (F : H) :
    (((2 : ℂ)⁻¹ * ∑ x : α, ∑ y : α, (V x y : ℂ) * ⟪F, ρ x (ρ y F)⟫_ℂ)).re =
      (1 / 2 : ℝ) * ∑ g : γ, ∑ v : α, kernelEigenvalue hV v *
        ‖∑ x : α, (kernelEigenfunction hV v x : ℂ) * ⟪b g, ρ x F⟫_ℂ‖ ^ 2 := by
  rw [show ((2 : ℂ)⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]; congr 1
  have hpair (x y : α) : ⟪F, ρ x (ρ y F)⟫_ℂ = ∑ g : γ, star ⟪b g, ρ x F⟫_ℂ * ⟪b g, ρ y F⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_left, hρ x, ← b.sum_inner_mul_inner (ρ x F) (ρ y F)]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [RCLike.star_def, inner_conj_symm]
  simp_rw [hpair, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm, Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  let z (v : α) : ℂ := ∑ x : α, (kernelEigenfunction hV v x : ℂ) * ⟪b g, ρ x F⟫_ℂ
  have hsum_c : (∑ x : α, ∑ y : α, (V x y : ℂ) * (star ⟪b g, ρ x F⟫_ℂ * ⟪b g, ρ y F⟫_ℂ)) =
      ∑ v : α, (kernelEigenvalue hV v : ℂ) * (star (z v) * z v) := by
    simp_rw [kernel_eq_sum_kernelEigenvalue_mul hV, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [z]; rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by
      simp only [Complex.ofReal_mul, star_mul', RCLike.star_def, Complex.conj_ofReal]; ring
  rw [hsum_c, Complex.re_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Complex.re_ofReal_mul, show (star (z v) * z v).re = ‖z v‖ ^ 2 by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]]
end ProjectedEdgeInteraction

section FourierVandermondeReduction

/-- Reflection involution $\ell \mapsto L - \ell$ on `EdgeMode L`. -/
def edgeReflect {L : ℕ} (ℓ : EdgeMode L) : EdgeMode L :=
  ⟨(L : ℤ) - ℓ.1, sub_mem_edgeModeFinset_iff.2 ℓ.2⟩
theorem edgeReflect_def {L : ℕ} (ℓ : EdgeMode L) :
    edgeReflect ℓ = ⟨(L : ℤ) - ℓ.1, sub_mem_edgeModeFinset_iff.2 ℓ.2⟩ := (rfl)
private lemma edgeMode_ext {L : ℕ} {a b : EdgeMode L} (h : a.1 = b.1) : a = b := Subtype.ext h
private lemma edgeMode_ne {L : ℕ} {a b : EdgeMode L} (h : a.1 ≠ b.1) : a ≠ b :=
  fun heq ↦ h (congrArg Subtype.val heq)
@[simp] theorem edgeReflect_edgeReflect {L : ℕ} (ℓ : EdgeMode L) :
    edgeReflect (edgeReflect ℓ) = ℓ := edgeMode_ext (by dsimp [edgeReflect]; ring)
private lemma ne_reflect_of_upper {L : ℕ} {a b : EdgeMode L} (ha : a.1 ∈ edgeUpperFinset L)
    (hb : b.1 ∈ edgeUpperFinset L) : a ≠ edgeReflect b := edgeMode_ne (by
  have := mem_edgeUpperFinset.mp ha; have := mem_edgeUpperFinset.mp hb; dsimp [edgeReflect]; omega)
private lemma three_mul_abs_lt_iff {q b : ℤ} : 3 * |q| < b ↔ -b < 3 * q ∧ 3 * q < b := by
  rcases le_or_gt 0 q with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h]] <;> omega
private noncomputable def edgeAmp (L : ℕ) (ℓ₁ ℓ₂ : ℤ) : ℝ :=
  Real.sqrt ((1 - 4 * Real.cos (Real.pi * (ℓ₁ : ℝ) / (L : ℝ)) ^ 2) *
    (1 - 4 * Real.cos (Real.pi * (ℓ₂ : ℝ) / (L : ℝ)) ^ 2))
private noncomputable def edgeBase (L : ℕ) (ℓ₁ ℓ₂ : ℤ) : ℝ :=
  4 * Real.cos (Real.pi * (ℓ₁ : ℝ) / (L : ℝ)) * Real.cos (Real.pi * (ℓ₂ : ℝ) / (L : ℝ))

/-- Longitudinal Fourier mode-pair coefficient $\sqrt{(1 - 4\cos^2(\pi\ell_1/L))
(1 - 4\cos^2(\pi\ell_2/L))}\,(4\cos(\pi\ell_1/L)\cos(\pi\ell_2/L))^n$. -/
noncomputable def edgeModeFourierCoeff (L : ℕ) (ℓ₁ ℓ₂ : ℤ) (n : ℕ) : ℂ :=
  ((Real.sqrt ((1 - 4 * Real.cos (Real.pi * (ℓ₁ : ℝ) / (L : ℝ)) ^ 2) *
      (1 - 4 * Real.cos (Real.pi * (ℓ₂ : ℝ) / (L : ℝ)) ^ 2)) : ℝ) : ℂ) *
    ((4 * Real.cos (Real.pi * (ℓ₁ : ℝ) / (L : ℝ)) *
      Real.cos (Real.pi * (ℓ₂ : ℝ) / (L : ℝ)) : ℝ) : ℂ) ^ n
theorem edgeModeFourierCoeff_def (L : ℕ) (ℓ₁ ℓ₂ : ℤ) (n : ℕ) : edgeModeFourierCoeff L ℓ₁ ℓ₂ n =
    ((Real.sqrt ((1 - 4 * Real.cos (Real.pi * (ℓ₁ : ℝ) / (L : ℝ)) ^ 2) *
        (1 - 4 * Real.cos (Real.pi * (ℓ₂ : ℝ) / (L : ℝ)) ^ 2)) : ℝ) : ℂ) *
      ((4 * Real.cos (Real.pi * (ℓ₁ : ℝ) / (L : ℝ)) *
        Real.cos (Real.pi * (ℓ₂ : ℝ) / (L : ℝ)) : ℝ) : ℂ) ^ n := (rfl)
private lemma edgeModeFourierCoeff_eq (L : ℕ) (ℓ₁ ℓ₂ : ℤ) (n : ℕ) :
    edgeModeFourierCoeff L ℓ₁ ℓ₂ n =
      ((edgeAmp L ℓ₁ ℓ₂ : ℝ) : ℂ) * ((edgeBase L ℓ₁ ℓ₂ : ℝ) : ℂ) ^ n := (rfl)
private lemma one_sub_four_cos_sq_pos_of_mem {L : ℕ} {ℓ : ℤ} (hℓ : ℓ ∈ edgeModeFinset L) :
    0 < 1 - 4 * Real.cos (Real.pi * (ℓ : ℝ) / (L : ℝ)) ^ 2 := by
  have hb := mem_edgeModeFinset.mp hℓ
  nlinarith [(sq_lt_one_iff_abs_lt_one _).mpr
    (((mem_edgeModeFinset_iff_cos (by omega) (by omega) (by omega)).mp hℓ).1)]
private lemma edgeAmp_pos {L : ℕ} {ℓ₁ ℓ₂ : ℤ} (h₁ : ℓ₁ ∈ edgeModeFinset L)
    (h₂ : ℓ₂ ∈ edgeModeFinset L) : 0 < edgeAmp L ℓ₁ ℓ₂ :=
  Real.sqrt_pos.mpr
    (mul_pos (one_sub_four_cos_sq_pos_of_mem h₁) (one_sub_four_cos_sq_pos_of_mem h₂))
private lemma cos_sub_L_div {L : ℕ} (hL : (L : ℝ) ≠ 0) (z : ℤ) :
    Real.cos (Real.pi * (((L : ℤ) - z : ℤ) : ℝ) / (L : ℝ)) =
      -Real.cos (Real.pi * (z : ℝ) / (L : ℝ)) := by
  rw [show Real.pi * (((L : ℤ) - z : ℤ) : ℝ) / (L : ℝ) =
    Real.pi - Real.pi * (z : ℝ) / (L : ℝ) by push_cast; field_simp [hL], Real.cos_pi_sub]
private lemma edgeAmp_reflect_shift {L : ℕ} (hL : (L : ℝ) ≠ 0) (ℓ q : ℤ) :
    edgeAmp L ((L : ℤ) - (ℓ + q)) ((L : ℤ) - ℓ) = edgeAmp L ℓ (ℓ + q) := by
  dsimp only [edgeAmp]; rw [cos_sub_L_div hL (ℓ + q), cos_sub_L_div hL ℓ, neg_sq, neg_sq, mul_comm]
private lemma edgeBase_reflect_shift {L : ℕ} (hL : (L : ℝ) ≠ 0) (ℓ q : ℤ) :
    edgeBase L ((L : ℤ) - (ℓ + q)) ((L : ℤ) - ℓ) = edgeBase L ℓ (ℓ + q) := by
  dsimp only [edgeBase]; rw [cos_sub_L_div hL (ℓ + q), cos_sub_L_div hL ℓ]; ring
theorem edgeModeFourierCoeff_reflect_shift {L : ℕ} [NeZero L] (ℓ q : ℤ) (n : ℕ) :
    edgeModeFourierCoeff L ((L : ℤ) - (ℓ + q)) ((L : ℤ) - ℓ) n =
      edgeModeFourierCoeff L ℓ (ℓ + q) n := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [edgeModeFourierCoeff_eq, edgeModeFourierCoeff_eq, edgeAmp_reflect_shift hL,
    edgeBase_reflect_shift hL]
theorem cylinderEdgeChargeDensity_eq_zero_of_mem_suNSingletSubspace {L : ℕ}
    {F : SpinFermionFock (EdgeMode L)} (hF : F ∈ suNSingletSubspace (EdgeMode L))
    (p : ZigzagCylinderA L) : cylinderEdgeChargeDensity p F = 0 := by
  obtain ⟨hoff, hrho⟩ := mem_suNSingletSubspace_iff_siteChargeDensity_eq_zero.mp hF
  rw [cylinderEdgeChargeDensity_eq_sum_modes, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun ℓ _ ↦
    (LinearMap.sum_apply _ _ _).trans (Finset.sum_eq_zero fun ℓ' _ ↦ ?_)
  rw [LinearMap.smul_apply]; by_cases h : ℓ = ℓ'
  · subst h; simp [hrho ℓ]
  · simp [h, hoff ℓ ℓ' h]
theorem four_cos_mul_cos_eq_iff {L : ℕ} (hL : 0 < L) {q ℓ₁ ℓ₂ : ℤ}
    (hℓ₁ : ℓ₁ ∈ edgeModeFinset L) (hq₁ : ℓ₁ + q ∈ edgeModeFinset L)
    (hℓ₂ : ℓ₂ ∈ edgeModeFinset L) (hq₂ : ℓ₂ + q ∈ edgeModeFinset L) :
    4 * Real.cos (Real.pi * (ℓ₁ : ℝ) / (L : ℝ)) *
        Real.cos (Real.pi * ((ℓ₁ + q : ℤ) : ℝ) / (L : ℝ)) =
      4 * Real.cos (Real.pi * (ℓ₂ : ℝ) / (L : ℝ)) *
        Real.cos (Real.pi * ((ℓ₂ + q : ℤ) : ℝ) / (L : ℝ)) ↔
      ℓ₁ = ℓ₂ ∨ ℓ₁ = (L : ℤ) - ℓ₂ - q := by
  have hLr : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  refine ⟨fun heq ↦ ?_, fun hor ↦ ?_⟩
  · let m (ℓ : ℤ) : ℤ := 2 * ℓ + q - (L : ℤ)
    have hprod (ℓ : ℤ) : 4 * Real.cos (Real.pi * (ℓ : ℝ) / (L : ℝ)) *
        Real.cos (Real.pi * ((ℓ + q : ℤ) : ℝ) / (L : ℝ)) =
        -2 * Real.cos (Real.pi * |(m ℓ : ℝ)| / (L : ℝ)) +
          2 * Real.cos (Real.pi * (q : ℝ) / (L : ℝ)) := by
      set α := Real.pi * (ℓ : ℝ) / (L : ℝ); set β := Real.pi * ((ℓ + q : ℤ) : ℝ) / (L : ℝ)
      set δ := Real.pi * (m ℓ : ℝ) / (L : ℝ)
      rw [show 4 * Real.cos α * Real.cos β = 2 * Real.cos (α + β) + 2 * Real.cos (β - α) by
          rw [Real.cos_add, Real.cos_sub]; ring,
        show β - α = Real.pi * (q : ℝ) / (L : ℝ) by
          dsimp [α, β]; push_cast; field_simp [hLr.ne']; ring,
        show α + β = δ + Real.pi by dsimp [α, β, δ, m]; push_cast; field_simp [hLr.ne']; ring,
        Real.cos_add_pi, ← Real.cos_abs δ, show |δ| = Real.pi * |(m ℓ : ℝ)| / (L : ℝ) by
          dsimp [δ]; rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hLr]]; ring
    rw [hprod ℓ₁, hprod ℓ₂] at heq
    have hmem_Icc {ℓ : ℤ} (h1 : ℓ ∈ edgeModeFinset L) (h2 : ℓ + q ∈ edgeModeFinset L) :
        Real.pi * |(m ℓ : ℝ)| / (L : ℝ) ∈ Set.Icc 0 Real.pi := by
      have hb1 := mem_edgeModeFinset.mp h1; have hb2 := mem_edgeModeFinset.mp h2
      have habs_lt : |(m ℓ : ℝ)| < (L : ℝ) := by
        exact_mod_cast (show |m ℓ| < (L : ℤ) by dsimp [m]; rw [abs_lt]; omega)
      exact ⟨div_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg _)) hLr.le,
        (div_le_iff₀ hLr).mpr (by nlinarith [Real.pi_pos])⟩
    have hinj := Real.strictAntiOn_cos.injOn (hmem_Icc hℓ₁ hq₁) (hmem_Icc hℓ₂ hq₂) (by linarith)
    have habs_eq : |(m ℓ₁ : ℝ)| = |(m ℓ₂ : ℝ)| := by
      field_simp [hLr.ne', Real.pi_ne_zero] at hinj; linarith
    rcases abs_eq_abs.mp habs_eq with hpos | hneg
    · have hz : m ℓ₁ = m ℓ₂ := by exact_mod_cast hpos
      exact Or.inl (by dsimp [m] at hz; omega)
    · have hz : m ℓ₁ = -m ℓ₂ := by exact_mod_cast hneg
      exact Or.inr (by dsimp [m] at hz; omega)
  · rcases hor with rfl | rfl; · rfl
    rw [show (L : ℤ) - ℓ₂ - q = (L : ℤ) - (ℓ₂ + q) by ring,
      show (L : ℤ) - (ℓ₂ + q) + q = (L : ℤ) - ℓ₂ by ring]
    exact edgeBase_reflect_shift hLr.ne' ℓ₂ q
theorem cauchy_circleIntegral_sub_inv_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (s : Finset ι) (x : ι → ℂ) (v : ι → E) {j : ι} (hj : j ∈ s) {R : ℝ}
    (hR : 0 < R) (hsep : ∀ i ∈ s, i ≠ j → R < ‖x j - x i‖) :
    ((2 * ↑Real.pi * Complex.I : ℂ)⁻¹) • (∮ z in C(x j, R), ∑ i ∈ s, (z - x i)⁻¹ • v i) = v j := by
  classical
  have hterm_ci : ∀ i ∈ s, CircleIntegrable (fun z : ℂ ↦ (z - x i)⁻¹ • v i) (x j) R := fun i hi ↦
    ContinuousOn.circleIntegrable hR.le
      (((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦ sub_ne_zero.mpr fun hzx ↦ by
        dsimp at hzx; rw [Metric.mem_sphere, hzx, dist_eq_norm] at hz; by_cases hij : i = j
        · subst hij; simp at hz; linarith
        · linarith [hsep i hi hij, norm_sub_rev (x i) (x j)]).smul continuousOn_const)
  rw [circleIntegral.integral_fun_sum hterm_ci, Finset.sum_eq_single j]
  · rw [circleIntegral.integral_smul_const, circleIntegral.integral_sub_center_inv (x j) hR.ne',
      inv_smul_smul₀ (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)]
  · intro i hi hij
    have hd : ∀ z ∈ Metric.closedBall (x j) R,
        DifferentiableAt ℂ (fun z : ℂ ↦ (z - x i)⁻¹ • v i) z := fun z hz ↦
      ((differentiableAt_id.sub (differentiableAt_const _)).inv (sub_ne_zero.mpr fun hzx ↦ by
        rw [Metric.mem_closedBall, hzx, dist_eq_norm, norm_sub_rev] at hz
        linarith [hsep i hi hij])).smul_const (v i)
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
      Set.countable_empty (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ hd z (Metric.ball_subset_closedBall hz.1))
  · exact fun hnj ↦ absurd hj hnj
private lemma eq_zero_of_forall_pow_sum_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (s : Finset ℂ) (v : ℂ → E)
    (hsum : ∀ n : ℕ, ∑ x ∈ s, x ^ n • v x = 0) : ∀ x ∈ s, v x = 0 := by
  intro x₀ hx₀; let e := s.equivFin; let w : Fin s.card → ℂ := fun k ↦ (e.symm k).1
  let c : Fin s.card → ℂ := fun k ↦ ⟪v x₀, v (e.symm k).1⟫_ℂ
  have hdet : ((Matrix.vandermonde w)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact fun k₁ k₂ h ↦ e.symm.injective (Subtype.ext h)
  have hmul : (Matrix.vandermonde w)ᵀ.mulVec c = 0 := by
    ext k; simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.vandermonde_apply]
    have hk := congrArg (fun u ↦ ⟪v x₀, u⟫_ℂ) (hsum k.1)
    rw [inner_zero_right, inner_sum] at hk; rw [← hk, ← Finset.sum_attach s]
    exact (Fintype.sum_equiv e _ _ fun z ↦ by simp [w, c, inner_smul_right]).symm
  have hc0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul) (e ⟨x₀, hx₀⟩)
  dsimp [c] at hc0; rw [e.symm_apply_apply] at hc0; exact inner_self_eq_zero.mp hc0
theorem lie_paired_spinHopping_siteElectronNumber {X : Type*} {a b c d : X}
    (hba : b ≠ a) (hbc : b ≠ c) (hac : a ≠ c) (hda : d ≠ a) (hdc : d ≠ c) :
    ⁅spinHopping a b + spinHopping d c, siteElectronNumber a + siteElectronNumber c⁆ =
      -spinHopping a b + spinHopping d c := by
  rw [siteElectronNumber_eq_spinHopping, siteElectronNumber_eq_spinHopping, add_lie, lie_add,
    lie_add, lie_spinHopping, lie_spinHopping, lie_spinHopping, lie_spinHopping]
  split_ifs <;> simp_all [Ne.symm hac]
private lemma spinHopping_pair_eq_zero_of_comm {X : Type*} {a b c d : X}
    (hba : b ≠ a) (hbc : b ≠ c) (hac : a ≠ c) (hda : d ≠ a) (hdc : d ≠ c)
    {F : SpinFermionFock X} (hpair : spinHopping a b F + spinHopping d c F = 0)
    (hdiag : siteElectronNumber a F + siteElectronNumber c F - (2 : ℂ) • F = 0) :
    spinHopping a b F = 0 ∧ spinHopping d c F = 0 := by
  have hcomm := lie_paired_spinHopping_siteElectronNumber hba hbc hac hda hdc
  have h2F : (siteElectronNumber a + siteElectronNumber c) F = (2 : ℂ) • F :=
    sub_eq_zero.mp (by simpa only [LinearMap.add_apply] using hdiag)
  have h1F : (spinHopping a b + spinHopping d c) F = 0 := by rw [LinearMap.add_apply]; exact hpair
  have hdiff : -spinHopping a b F + spinHopping d c F = 0 := by
    change (-spinHopping a b + spinHopping d c) F = 0
    rw [← hcomm, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      h2F, h1F, map_smul, map_zero, h1F, smul_zero, sub_zero]
  have hdc0 : spinHopping d c F = 0 := (smul_eq_zero.mp (show (2 : ℂ) • spinHopping d c F = 0 by
    rw [show (2 : ℂ) • spinHopping d c F =
      (spinHopping a b F + spinHopping d c F) + (-spinHopping a b F + spinHopping d c F) by
        rw [two_smul]; abel, hpair, hdiff, add_zero])).resolve_left two_ne_zero
  rw [hdc0, add_zero] at hpair; exact ⟨hpair, hdc0⟩

section NeZeroPeriod
variable {L : ℕ} [NeZero L]

private lemma sum_zmod_exp_I {d : ℤ} (hd_gt : -(L : ℤ) < d) (hd_lt : d < (L : ℤ)) :
    ∑ m : ZMod L,
      Complex.exp (Complex.I * ((2 * Real.pi * (d : ℝ) / (L : ℝ) * (m.val : ℝ) : ℝ) : ℂ)) =
      if d = 0 then (L : ℂ) else 0 := by
  by_cases hd0 : d = 0
  · subst hd0; simp [ZMod.card]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd0]
    set ω : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (d : ℝ) / (L : ℝ) : ℝ) : ℂ))
    simp_rw [show ∀ m : ZMod L,
      Complex.exp (Complex.I * ((2 * Real.pi * (d : ℝ) / (L : ℝ) * (m.val : ℝ) : ℝ) : ℂ)) =
        ω ^ m.val from fun m ↦ by dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    have hfin : ∑ m : ZMod L, ω ^ m.val = ∑ j ∈ Finset.range L, ω ^ j := by
      refine (Fintype.sum_equiv (ZMod.finEquiv L).symm.toEquiv _ (fun j : Fin L ↦ ω ^ j.1)
        fun m ↦ ?_).trans (Fin.sum_univ_eq_sum_range (fun j ↦ ω ^ j) L)
      cases L with | zero => exact absurd rfl (NeZero.ne 0) | succ _ => rfl
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
    have hω_ne : ω ≠ 1 := fun h1 ↦ by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have hre : 2 * Real.pi * (d : ℝ) / (L : ℝ) = (k : ℝ) * (2 * Real.pi) :=
        Complex.ofReal_injective <| mul_left_cancel₀ Complex.I_ne_zero <| by
          rw [hk]; push_cast; ring
      have hd_int : d = k * (L : ℤ) := by
        exact_mod_cast (show (d : ℝ) = (k : ℝ) * (L : ℝ) by
          field_simp [hL_pos.ne'] at hre; nlinarith [Real.pi_pos])
      have hk0 : k ≠ 0 := fun h0 ↦ hd0 (by rw [hd_int, h0, zero_mul])
      have hLi : (0 : ℤ) < (L : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
      rcases lt_or_gt_of_ne hk0 with hkn | hkp <;> nlinarith
    have hωL : ω ^ L = 1 := by
      dsimp [ω]; rw [← Complex.exp_nat_mul, show (L : ℂ) * (Complex.I *
        ((2 * Real.pi * (d : ℝ) / (L : ℝ) : ℝ) : ℂ)) = (d : ℂ) * (2 * ↑Real.pi * Complex.I) by
          push_cast; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne L)]]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [hfin, geom_sum_eq hω_ne, hωL, sub_self, zero_div]
theorem sum_exp_neg_cylinderEdgeChargeDensity (F : SpinFermionFock (EdgeMode L)) (q : ℤ)
    (hq : 3 * |q| < 2 * (L : ℤ)) (n : ℕ) :
    (∑ m : ZMod L, Complex.exp (-Complex.I * ((2 * Real.pi * (q : ℝ) / (Real.sqrt 3 * (L : ℝ)) *
        cylinderAPos ((m, n) : ZigzagCylinderA L) 1 : ℝ) : ℂ)) •
      cylinderEdgeChargeDensity ((m, n) : ZigzagCylinderA L) F) =
    ∑ ℓ : EdgeMode L, if hqℓ : ℓ.1 + q ∈ edgeModeFinset L then
      edgeModeFourierCoeff L ℓ.1 (ℓ.1 + q) n •
        (spinHopping ℓ ⟨ℓ.1 + q, hqℓ⟩ F - (if q = 0 then (1 : ℂ) else 0) • F) else 0 := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hLc_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hsqrt_ne : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hqb := three_mul_abs_lt_iff.mp hq
  let pt (m : ZMod L) : ZigzagCylinderA L := (m, n)
  let φ (m : ZMod L) : ℂ := Complex.exp (-Complex.I *
    ((2 * Real.pi * (q : ℝ) / (Real.sqrt 3 * (L : ℝ)) * cylinderAPos (pt m) 1 : ℝ) : ℂ))
  let op (ℓ ℓ' : EdgeMode L) := (if ℓ = ℓ' then siteChargeDensity ℓ else spinHopping ℓ ℓ') F
  have hexp_m (m : ZMod L) (ℓ ℓ' : EdgeMode L) :
      φ m * (star (cylinderEdgeWave ℓ (pt m)) * cylinderEdgeWave ℓ' (pt m)) =
        (((edgeAmp L ℓ.1 ℓ'.1 / (L : ℝ) : ℝ) : ℂ) * ((edgeBase L ℓ.1 ℓ'.1 : ℝ) : ℂ) ^ n *
          Complex.exp (Complex.I * ((-Real.pi * ((ℓ'.1 - ℓ.1 - q : ℤ) : ℝ) / (L : ℝ) *
            (n : ℝ) : ℝ) : ℂ))) * Complex.exp (Complex.I *
          ((2 * Real.pi * ((ℓ'.1 - ℓ.1 - q : ℤ) : ℝ) / (L : ℝ) * (m.val : ℝ) : ℝ) : ℂ)) := by
    dsimp only [φ, edgeAmp, edgeBase]; rw [star_cylinderEdgeWave_mul, cylinderAPos_one_apply]
    dsimp only [pt]; rw [show 2 * Real.pi * (q : ℝ) / (Real.sqrt 3 * (L : ℝ)) *
        (Real.sqrt 3 * (m.val : ℝ) - Real.sqrt 3 / 2 * (n : ℝ)) =
        2 * Real.pi * (q : ℝ) / (L : ℝ) * (m.val : ℝ) -
          Real.pi * (q : ℝ) / (L : ℝ) * (n : ℝ) by field_simp [hsqrt_ne, hL_ne],
      mul_left_comm (Complex.exp _), ← Complex.exp_add, mul_assoc _ (Complex.exp _),
      ← Complex.exp_add]; congr 2; push_cast; ring
  have hm_expand (m : ZMod L) : φ m • cylinderEdgeChargeDensity (pt m) F = ∑ ℓ : EdgeMode L,
      ∑ ℓ' : EdgeMode L, (φ m * (star (cylinderEdgeWave ℓ (pt m)) * cylinderEdgeWave ℓ' (pt m))) •
        op ℓ ℓ' := by
    rw [cylinderEdgeChargeDensity_eq_sum_modes, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ (by rw [LinearMap.sum_apply, Finset.smul_sum] :
      _ = ∑ ℓ' : EdgeMode L, φ m • _).trans (Finset.sum_congr rfl fun ℓ' _ ↦ by
        rw [LinearMap.smul_apply, smul_smul])
  change (∑ m : ZMod L, φ m • cylinderEdgeChargeDensity (pt m) F) = _
  simp_rw [hm_expand]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner (ℓ' : EdgeMode L) : (∑ m : ZMod L,
      (φ m * (star (cylinderEdgeWave ℓ (pt m)) * cylinderEdgeWave ℓ' (pt m))) • op ℓ ℓ') =
      if ℓ'.1 = ℓ.1 + q then edgeModeFourierCoeff L ℓ.1 ℓ'.1 n • op ℓ ℓ' else 0 := by
    simp_rw [hexp_m, ← Finset.sum_smul, ← Finset.mul_sum, edgeModeFourierCoeff_eq]
    have hb₁ := mem_edgeModeFinset.mp ℓ.2; have hb₂ := mem_edgeModeFinset.mp ℓ'.2
    rw [sum_zmod_exp_I (by omega) (by omega)]; by_cases hd : ℓ'.1 = ℓ.1 + q
    · have hd0 : ℓ'.1 - ℓ.1 - q = 0 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hd0 h, ite_eq_left_iff.mpr fun h ↦ absurd hd h, hd0]
      congr 1; rw [show ((-Real.pi * ((0 : ℤ) : ℝ) / (L : ℝ) * (n : ℝ) : ℝ) : ℂ) = 0 by simp,
        mul_zero, Complex.exp_zero, mul_one]; push_cast; field_simp [hLc_ne]
    · simp only [show ℓ'.1 - ℓ.1 - q ≠ 0 by omega, hd, ite_false, mul_zero, zero_smul]
  simp_rw [hinner]; by_cases hqℓ : ℓ.1 + q ∈ edgeModeFinset L
  · simp only [hqℓ, dite_true]; rw [Finset.sum_eq_single ⟨ℓ.1 + q, hqℓ⟩]
    · simp only [ite_true]; dsimp only [op]; congr 1; by_cases hq0 : q = 0
      · subst hq0; rw [show (⟨ℓ.1 + 0, hqℓ⟩ : EdgeMode L) = ℓ from edgeMode_ext (add_zero _)]
        simp only [ite_true, one_smul, siteChargeDensity_apply, siteElectronNumber_eq_spinHopping]
      · simp only [hq0, ite_false, zero_smul, sub_zero]
        split_ifs with heq <;> [exact absurd heq (edgeMode_ne (by dsimp; omega)); rfl]
    · exact fun ℓ' _ hne ↦ ite_eq_right_iff.mpr fun hval ↦ False.elim (hne (edgeMode_ext hval))
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [hqℓ, dite_false]; exact Finset.sum_eq_zero fun ℓ' _ ↦
      ite_eq_right_iff.mpr fun hval ↦ False.elim (hqℓ (by rw [← hval]; exact ℓ'.2))
theorem sum_exp_pos_cylinderEdgeChargeDensity (F : SpinFermionFock (EdgeMode L)) (q : ℤ)
    (hq : 3 * |q| < 2 * (L : ℤ)) (n : ℕ) :
    (∑ m : ZMod L, Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) / (Real.sqrt 3 * (L : ℝ)) *
        cylinderAPos ((m, n) : ZigzagCylinderA L) 1 : ℝ) : ℂ)) •
      cylinderEdgeChargeDensity ((m, n) : ZigzagCylinderA L) F) =
    ∑ ℓ : EdgeMode L, if hqℓ : ℓ.1 + (-q) ∈ edgeModeFinset L then
      edgeModeFourierCoeff L ℓ.1 (ℓ.1 + (-q)) n •
        (spinHopping ℓ ⟨ℓ.1 + (-q), hqℓ⟩ F - (if q = 0 then (1 : ℂ) else 0) • F) else 0 := by
  have hneg := sum_exp_neg_cylinderEdgeChargeDensity F (-q) (by simpa only [abs_neg] using hq) n
  simp only [neg_eq_zero] at hneg
  exact (Finset.sum_congr rfl fun m _ ↦ by congr 2; push_cast; ring).trans hneg

/-- **Repaired longitudinal Fourier-transformed edge constraint** with offset
`if q = 0 then 1 else 0`. -/
theorem fourier_edge_constraint_repaired {F : SpinFermionFock (EdgeMode L)}
    (hF : ∀ p : ZigzagCylinderA L, cylinderEdgeChargeDensity p F = 0)
    (q : ℤ) (hq : 3 * |q| < 2 * (L : ℤ)) (n : ℕ) :
    (∑ ℓ : EdgeMode L, if hqℓ : ℓ.1 + q ∈ edgeModeFinset L then edgeModeFourierCoeff L ℓ.1
      (ℓ.1 + q) n • (spinHopping ℓ ⟨ℓ.1 + q, hqℓ⟩ F - (if q = 0 then (1 : ℂ) else 0) • F) else
        0) = 0 := by
  rw [← sum_exp_neg_cylinderEdgeChargeDensity F q hq n]
  exact Finset.sum_eq_zero fun m _ ↦ by rw [hF ((m, n) : ZigzagCylinderA L), smul_zero]
theorem fourier_edge_constraint_paired {F : SpinFermionFock (EdgeMode L)}
    (hF : ∀ p : ZigzagCylinderA L, cylinderEdgeChargeDensity p F = 0)
    (q : ℤ) (hq : 3 * |q| < 2 * (L : ℤ)) (n : ℕ) :
    (∑ ℓ : EdgeMode L, if hqℓ : ℓ.1 + q ∈ edgeModeFinset L then
      edgeModeFourierCoeff L ℓ.1 (ℓ.1 + q) n • (spinHopping ℓ ⟨ℓ.1 + q, hqℓ⟩ F +
        spinHopping (edgeReflect ⟨ℓ.1 + q, hqℓ⟩) (edgeReflect ℓ) F -
        (if q = 0 then (2 : ℂ) else 0) • F) else 0) = 0 := by
  have h1 := fourier_edge_constraint_repaired hF q hq n
  let t (a b : EdgeMode L) := spinHopping a b F - (if q = 0 then (1 : ℂ) else 0) • F
  let g1 (ℓ : EdgeMode L) := if hqℓ : ℓ.1 + q ∈ edgeModeFinset L then
      edgeModeFourierCoeff L ℓ.1 (ℓ.1 + q) n • t ℓ ⟨ℓ.1 + q, hqℓ⟩ else 0
  let g2 (ℓ : EdgeMode L) := if hqℓ : ℓ.1 + q ∈ edgeModeFinset L then
      edgeModeFourierCoeff L ℓ.1 (ℓ.1 + q) n • t (edgeReflect ⟨ℓ.1 + q, hqℓ⟩) (edgeReflect ℓ) else 0
  let σ : EdgeMode L → EdgeMode L := fun ℓ ↦
    if hqℓ : ℓ.1 + q ∈ edgeModeFinset L then edgeReflect ⟨ℓ.1 + q, hqℓ⟩ else ℓ
  have hq' {ℓ : EdgeMode L} (hqℓ : ℓ.1 + q ∈ edgeModeFinset L) :
      (edgeReflect ⟨ℓ.1 + q, hqℓ⟩).1 + q ∈ edgeModeFinset L := by
    dsimp [edgeReflect]; rw [show (L : ℤ) - (ℓ.1 + q) + q = (L : ℤ) - ℓ.1 by ring]
    exact sub_mem_edgeModeFinset_iff.2 ℓ.2
  have hσ_invol (ℓ : EdgeMode L) : σ (σ ℓ) = ℓ := by
    dsimp only [σ]; by_cases hqℓ : ℓ.1 + q ∈ edgeModeFinset L
    · simp only [hqℓ, dite_true]; simp only [hq' hqℓ, dite_true]
      exact edgeMode_ext (by dsimp [edgeReflect]; ring)
    · simp only [hqℓ, dite_false]
  have hsum2 : ∑ ℓ : EdgeMode L, g2 ℓ = ∑ ℓ : EdgeMode L, g1 ℓ := by
    refine Fintype.sum_equiv ⟨σ, σ, hσ_invol, hσ_invol⟩ g2 g1 fun ℓ ↦ ?_
    change g2 ℓ = g1 (σ ℓ); dsimp only [σ, g1, g2]; by_cases hqℓ : ℓ.1 + q ∈ edgeModeFinset L
    · simp only [hqℓ, dite_true]; simp only [hq' hqℓ, dite_true]
      rw [show (⟨(edgeReflect ⟨ℓ.1 + q, hqℓ⟩).1 + q, hq' hqℓ⟩ : EdgeMode L) = edgeReflect ℓ from
        edgeMode_ext (by dsimp [edgeReflect]; ring)]; dsimp only [edgeReflect]
      rw [show (L : ℤ) - (ℓ.1 + q) + q = (L : ℤ) - ℓ.1 by ring, edgeModeFourierCoeff_reflect_shift]
    · simp only [hqℓ, dite_false]
  refine (Finset.sum_congr rfl fun ℓ _ ↦ ?_).trans
    ((Finset.sum_add_distrib (f := g1) (g := g2)).trans (by rw [hsum2, h1, add_zero]))
  dsimp only [g1, g2, t]; by_cases hqℓ : ℓ.1 + q ∈ edgeModeFinset L
  · simp only [hqℓ, dite_true, ← smul_add]; congr 1
    by_cases hq0 : q = 0 <;>
      simp only [hq0, ite_true, ite_false, one_smul, two_smul, zero_smul] <;> abel
  · simp only [hqℓ, dite_false, add_zero]
theorem paired_edge_constraint_eq_zero {F : SpinFermionFock (EdgeMode L)}
    (hF : ∀ p : ZigzagCylinderA L, cylinderEdgeChargeDensity p F = 0)
    {q : ℤ} (hq : 3 * |q| < 2 * (L : ℤ)) (ℓ : EdgeMode L) (hqℓ : ℓ.1 + q ∈ edgeModeFinset L) :
    spinHopping ℓ ⟨ℓ.1 + q, hqℓ⟩ F +
      spinHopping (edgeReflect ⟨ℓ.1 + q, hqℓ⟩) (edgeReflect ℓ) F -
      (if q = 0 then (2 : ℂ) else 0) • F = 0 := by
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  let S : Finset (EdgeMode L) := Finset.univ.filter fun m : EdgeMode L ↦ m.1 + q ∈ edgeModeFinset L
  let f : EdgeMode L → ℂ := fun m ↦ (edgeBase L m.1 (m.1 + q) : ℂ)
  let W (m : EdgeMode L) : SpinFermionFock (EdgeMode L) := if hm : m.1 + q ∈ edgeModeFinset L then
      ((edgeAmp L m.1 (m.1 + q) : ℝ) : ℂ) • (spinHopping m ⟨m.1 + q, hm⟩ F +
        spinHopping (edgeReflect ⟨m.1 + q, hm⟩) (edgeReflect m) F -
        (if q = 0 then (2 : ℂ) else 0) • F) else 0
  let B : Finset ℂ := S.image f
  have hpow : ∀ n : ℕ, ∑ x ∈ B, x ^ n • (∑ m ∈ S with f m = x, W m) = 0 := fun n ↦ by
    have hp := fourier_edge_constraint_paired hF q hq n
    have hrew : (∑ m ∈ S, f m ^ n • W m) = 0 := by
      rw [← hp, Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [f, W]; by_cases hm : m.1 + q ∈ edgeModeFinset L
      · simp only [hm, dite_true, ite_true, edgeModeFourierCoeff_eq, smul_smul, mul_comm]
      · simp only [hm, dite_false, ite_false, smul_zero]
    simp_rw [Finset.smul_sum]
    exact (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun m hm ↦ by
      rw [(Finset.mem_filter.mp hm).2]).trans ((Finset.sum_fiberwise_of_maps_to (s := S) (t := B)
        (g := f) (fun m hm ↦ Finset.mem_image_of_mem f hm) (fun m ↦ f m ^ n • W m)).trans hrew)
  have hℓS : ℓ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hqℓ⟩
  have hfib0 := eq_zero_of_forall_pow_sum_eq_zero B (fun x ↦ ∑ m ∈ S with f m = x, W m) hpow
    (f ℓ) (Finset.mem_image_of_mem f hℓS)
  have hconst : ∀ m ∈ S.filter (fun m ↦ f m = f ℓ), W m = W ℓ := fun m hm ↦ by
    obtain ⟨hmS, hfm⟩ := Finset.mem_filter.mp hm
    have hmq : m.1 + q ∈ edgeModeFinset L := (Finset.mem_filter.mp hmS).2
    rcases (four_cos_mul_cos_eq_iff hL_pos m.2 hmq ℓ.2 hqℓ).mp
        (Complex.ofReal_injective hfm) with heq | hrefl
    · exact congrArg W (edgeMode_ext heq)
    · dsimp only [W]; simp only [hmq, hqℓ, dite_true]
      rw [show edgeAmp L m.1 (m.1 + q) = edgeAmp L ℓ.1 (ℓ.1 + q) by
          rw [hrefl, show (L : ℤ) - ℓ.1 - q = (L : ℤ) - (ℓ.1 + q) by ring,
            show (L : ℤ) - (ℓ.1 + q) + q = (L : ℤ) - ℓ.1 by ring]
          exact edgeAmp_reflect_shift hL_ne ℓ.1 q,
        show edgeReflect (⟨m.1 + q, hmq⟩ : EdgeMode L) = ℓ from
          edgeMode_ext (by dsimp [edgeReflect]; omega),
        show edgeReflect m = ⟨ℓ.1 + q, hqℓ⟩ from edgeMode_ext (by dsimp [edgeReflect]; omega),
        show (⟨m.1 + q, hmq⟩ : EdgeMode L) = edgeReflect ℓ from
          edgeMode_ext (by dsimp [edgeReflect]; omega),
        show m = edgeReflect ⟨ℓ.1 + q, hqℓ⟩ from edgeMode_ext (by dsimp [edgeReflect]; omega),
        add_comm (spinHopping _ _ F)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ] at hfib0
  have hcard_pos : 0 < (S.filter fun m ↦ f m = f ℓ).card :=
    Finset.card_pos.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨hℓS, rfl⟩⟩
  have hW0 : W ℓ = 0 := (smul_eq_zero.mp hfib0).resolve_left (Nat.cast_ne_zero.mpr hcard_pos.ne')
  dsimp only [W] at hW0; simp only [hqℓ, dite_true] at hW0
  exact (smul_eq_zero.mp hW0).resolve_left (Complex.ofReal_ne_zero.mpr (edgeAmp_pos ℓ.2 hqℓ).ne')
theorem upper_edge_constraint_offdiag_same {F : SpinFermionFock (EdgeMode L)}
    (hF : ∀ p : ZigzagCylinderA L, cylinderEdgeChargeDensity p F = 0)
    {ℓ ℓ' : EdgeMode L} (hne : ℓ ≠ ℓ') :
    spinHopping ℓ ℓ' F + spinHopping (edgeReflect ℓ') (edgeReflect ℓ) F = 0 := by
  have hb₁ := mem_edgeModeFinset.mp ℓ.2; have hb₂ := mem_edgeModeFinset.mp ℓ'.2
  have hq : 3 * |ℓ'.1 - ℓ.1| < 2 * (L : ℤ) := by rw [three_mul_abs_lt_iff]; omega
  have hqℓ : ℓ.1 + (ℓ'.1 - ℓ.1) ∈ edgeModeFinset L := by
    rw [show ℓ.1 + (ℓ'.1 - ℓ.1) = ℓ'.1 by ring]; exact ℓ'.2
  have hp := paired_edge_constraint_eq_zero hF hq ℓ hqℓ
  simp only [show ℓ'.1 - ℓ.1 ≠ 0 from fun h ↦ hne (edgeMode_ext (by omega)), ite_false,
    zero_smul, sub_zero] at hp
  rwa [show (⟨ℓ.1 + (ℓ'.1 - ℓ.1), hqℓ⟩ : EdgeMode L) = ℓ' from edgeMode_ext (by dsimp; ring)] at hp
private lemma spinHopping_add_edgeReflect_of_ne {F : SpinFermionFock (EdgeMode L)}
    (hF : ∀ p : ZigzagCylinderA L, cylinderEdgeChargeDensity p F = 0)
    {a b : EdgeMode L} (hab : a.1 + b.1 ≠ (L : ℤ)) :
    spinHopping a (edgeReflect b) F + spinHopping b (edgeReflect a) F = 0 := by
  have hb₁ := mem_edgeModeFinset.mp a.2; have hb₂ := mem_edgeModeFinset.mp b.2
  set q : ℤ := (L : ℤ) - b.1 - a.1
  have hqℓ : a.1 + q ∈ edgeModeFinset L := by
    rw [show a.1 + q = (L : ℤ) - b.1 by dsimp [q]; ring]; exact (edgeReflect b).2
  have hp := paired_edge_constraint_eq_zero hF (by rw [three_mul_abs_lt_iff]; dsimp [q]; omega)
    a hqℓ
  simp only [show q ≠ 0 by dsimp [q]; omega, ite_false, zero_smul, sub_zero] at hp
  rwa [show (⟨a.1 + q, hqℓ⟩ : EdgeMode L) = edgeReflect b from
    edgeMode_ext (by dsimp [q, edgeReflect]; ring), edgeReflect_edgeReflect] at hp
theorem upper_edge_constraint_offdiag_reflect {F : SpinFermionFock (EdgeMode L)}
    (hF : ∀ p : ZigzagCylinderA L, cylinderEdgeChargeDensity p F = 0)
    {ℓ ℓ' : EdgeMode L} (hℓ : ℓ.1 ∈ edgeUpperFinset L) (hℓ' : ℓ'.1 ∈ edgeUpperFinset L) :
    spinHopping ℓ (edgeReflect ℓ') F + spinHopping ℓ' (edgeReflect ℓ) F = 0 := by
  have := mem_edgeUpperFinset.mp hℓ; have := mem_edgeUpperFinset.mp hℓ'
  exact spinHopping_add_edgeReflect_of_ne hF (by omega)
theorem upper_edge_constraint_diag_pair {F : SpinFermionFock (EdgeMode L)}
    (hF : ∀ p : ZigzagCylinderA L, cylinderEdgeChargeDensity p F = 0) (ℓ : EdgeMode L) :
    siteElectronNumber ℓ F + siteElectronNumber (edgeReflect ℓ) F - (2 : ℂ) • F = 0 := by
  have hL : 0 < (L : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hqℓ : ℓ.1 + 0 ∈ edgeModeFinset L := by simpa using ℓ.2
  have hp := paired_edge_constraint_eq_zero hF (q := 0) (by simp; omega) ℓ hqℓ
  simp only [ite_true] at hp
  rwa [show (⟨ℓ.1 + 0, hqℓ⟩ : EdgeMode L) = ℓ from edgeMode_ext (add_zero _),
    ← siteElectronNumber_eq_spinHopping, ← siteElectronNumber_eq_spinHopping] at hp
theorem upper_edge_spinHopping_eq_zero_same {F : SpinFermionFock (EdgeMode L)}
    (hF : ∀ p : ZigzagCylinderA L, cylinderEdgeChargeDensity p F = 0)
    {ℓ ℓ' : EdgeMode L} (hℓ : ℓ.1 ∈ edgeUpperFinset L) (hℓ' : ℓ'.1 ∈ edgeUpperFinset L)
    (hne : ℓ ≠ ℓ') :
    spinHopping ℓ ℓ' F = 0 ∧ spinHopping (edgeReflect ℓ') (edgeReflect ℓ) F = 0 :=
  spinHopping_pair_eq_zero_of_comm (Ne.symm hne) (ne_reflect_of_upper hℓ' hℓ)
    (ne_reflect_of_upper hℓ hℓ) (ne_reflect_of_upper hℓ hℓ').symm
    (edgeMode_ne fun h ↦ hne (edgeMode_ext (by dsimp [edgeReflect] at h; omega)))
    (upper_edge_constraint_offdiag_same hF hne) (upper_edge_constraint_diag_pair hF ℓ)
theorem upper_edge_spinHopping_eq_zero_reflect {F : SpinFermionFock (EdgeMode L)}
    (hF : ∀ p : ZigzagCylinderA L, cylinderEdgeChargeDensity p F = 0)
    {ℓ ℓ' : EdgeMode L} (hℓ : ℓ.1 ∈ edgeUpperFinset L) (hℓ' : ℓ'.1 ∈ edgeUpperFinset L) :
    spinHopping ℓ (edgeReflect ℓ') F = 0 ∧ spinHopping (edgeReflect ℓ) ℓ' F = 0 := by
  have := mem_edgeUpperFinset.mp hℓ; have := mem_edgeUpperFinset.mp hℓ'
  have hlow : spinHopping (edgeReflect ℓ) ℓ' F + spinHopping (edgeReflect ℓ') ℓ F = 0 := by
    simpa only [edgeReflect_edgeReflect] using spinHopping_add_edgeReflect_of_ne hF
      (a := edgeReflect ℓ) (b := edgeReflect ℓ') (by dsimp [edgeReflect]; omega)
  by_cases hne : ℓ = ℓ'
  · subst hne; have h1 := upper_edge_constraint_offdiag_reflect hF hℓ hℓ
    rw [← two_smul ℂ] at h1 hlow
    exact ⟨(smul_eq_zero.mp h1).resolve_left two_ne_zero,
      (smul_eq_zero.mp hlow).resolve_left two_ne_zero⟩
  · have hr_ne {a b : EdgeMode L} (hab : a ≠ b) : edgeReflect a ≠ edgeReflect b :=
      edgeMode_ne fun h ↦ hab (edgeMode_ext (by dsimp [edgeReflect] at h; omega))
    exact ⟨(spinHopping_pair_eq_zero_of_comm (ne_reflect_of_upper hℓ hℓ').symm
        (hr_ne (Ne.symm hne)) (ne_reflect_of_upper hℓ hℓ) (Ne.symm hne)
        (ne_reflect_of_upper hℓ' hℓ) (upper_edge_constraint_offdiag_reflect hF hℓ hℓ')
        (upper_edge_constraint_diag_pair hF ℓ)).1,
      (spinHopping_pair_eq_zero_of_comm (ne_reflect_of_upper hℓ' hℓ) (Ne.symm hne)
        (ne_reflect_of_upper hℓ hℓ).symm (hr_ne (Ne.symm hne)) (ne_reflect_of_upper hℓ hℓ').symm
        hlow (by rw [add_comm]; exact upper_edge_constraint_diag_pair hF ℓ)).1⟩

/-- **Exact characterization of zero edge charge density**: `∀ p, cylinderEdgeChargeDensity p F = 0`
iff `F ∈ suNSingletSubspace (EdgeMode L)`. -/
theorem forall_cylinderEdgeChargeDensity_eq_zero_iff (F : SpinFermionFock (EdgeMode L)) :
    (∀ p : ZigzagCylinderA L, cylinderEdgeChargeDensity p F = 0) ↔
      F ∈ suNSingletSubspace (EdgeMode L) := by
  refine ⟨fun hF ↦ ?_, fun hF p ↦ cylinderEdgeChargeDensity_eq_zero_of_mem_suNSingletSubspace hF p⟩
  have hoff : ∀ x y : EdgeMode L, x ≠ y → spinHopping x y F = 0 := fun x y hxy ↦ by
    have hcases (m : EdgeMode L) : m.1 ∈ edgeUpperFinset L ∨
        ∃ u : EdgeMode L, u.1 ∈ edgeUpperFinset L ∧ m = edgeReflect u := by
      have hb := mem_edgeModeFinset.mp m.2; by_cases hgt : (L : ℤ) < 2 * m.1
      · exact Or.inl (mem_edgeUpperFinset.mpr ⟨hgt, hb.2.1⟩)
      · exact Or.inr ⟨edgeReflect m, mem_edgeUpperFinset.mpr ⟨by dsimp [edgeReflect]; omega,
          by dsimp [edgeReflect]; omega⟩, (edgeReflect_edgeReflect m).symm⟩
    rcases hcases x with hx | ⟨u, hu, rfl⟩ <;> rcases hcases y with hy | ⟨v, hv, rfl⟩
    · exact (upper_edge_spinHopping_eq_zero_same hF hx hy hxy).1
    · exact (upper_edge_spinHopping_eq_zero_reflect hF hx hv).1
    · exact (upper_edge_spinHopping_eq_zero_reflect hF hu hy).2
    · exact (upper_edge_spinHopping_eq_zero_same hF hv hu (fun h ↦ hxy (h ▸ rfl))).2
  have hdiff (x y : EdgeMode L) : siteElectronNumber x F = siteElectronNumber y F := by
    by_cases hxy : x = y; · rw [hxy]
    have hlie : ⁅spinHopping x y, spinHopping y x⁆ =
        siteElectronNumber x - siteElectronNumber y := by
      rw [lie_spinHopping, siteElectronNumber_eq_spinHopping, siteElectronNumber_eq_spinHopping]
      split_ifs <;> simp_all
    exact sub_eq_zero.mp (by simpa only [LinearMap.sub_apply] using
      (show (siteElectronNumber x - siteElectronNumber y) F = 0 by
        rw [← hlie, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
          hoff y x (Ne.symm hxy), hoff x y hxy, map_zero, map_zero, sub_zero]))
  rw [mem_suNSingletSubspace_iff_siteChargeDensity_eq_zero]; refine ⟨hoff, fun x ↦ ?_⟩
  have hpair := upper_edge_constraint_diag_pair hF x
  rw [← hdiff x (edgeReflect x), ← two_smul ℂ, ← smul_sub] at hpair
  rw [siteChargeDensity_apply]; exact (smul_eq_zero.mp hpair).resolve_left two_ne_zero
theorem spinHopping_eq_zero_of_forall_cylinderEdgeChargeDensity {F : SpinFermionFock (EdgeMode L)}
    (hF : ∀ p : ZigzagCylinderA L, cylinderEdgeChargeDensity p F = 0)
    {ℓ ℓ' : EdgeMode L} (hne : ℓ ≠ ℓ') : spinHopping ℓ ℓ' F = 0 :=
  (mem_suNSingletSubspace_iff.mp ((forall_cylinderEdgeChargeDensity_eq_zero_iff F).mp hF)).1 ℓ ℓ'
    hne
theorem siteElectronNumber_sub_eq_zero_of_forall_cylinderEdgeChargeDensity
    {F : SpinFermionFock (EdgeMode L)}
    (hF : ∀ p : ZigzagCylinderA L, cylinderEdgeChargeDensity p F = 0) (ℓ ℓ' : EdgeMode L) :
    (siteElectronNumber ℓ - siteElectronNumber ℓ') F = 0 :=
  (mem_suNSingletSubspace_iff.mp ((forall_cylinderEdgeChargeDensity_eq_zero_iff F).mp hF)).2.1 ℓ ℓ'
theorem totalCharge_eq_of_forall_cylinderEdgeChargeDensity {F : SpinFermionFock (EdgeMode L)}
    (hF : ∀ p : ZigzagCylinderA L, cylinderEdgeChargeDensity p F = 0) :
    totalCharge F = (edgeModeCount L : ℂ) • F := by
  simpa only [card_edgeMode] using
    (mem_suNSingletSubspace_iff.mp ((forall_cylinderEdgeChargeDensity_eq_zero_iff F).mp hF)).2.2
end NeZeroPeriod

theorem fourier_edge_constraint_paper_offset_ne_zero_five :
    let F := highestWeightSinglet (Fintype.equivFin (EdgeMode 5)).symm
    (∀ p : ZigzagCylinderA 5, cylinderEdgeChargeDensity p F = 0) ∧
      (∑ ℓ : EdgeMode 5, edgeModeFourierCoeff 5 ℓ.1 ℓ.1 0 •
        (spinHopping ℓ ℓ F - (edgeModeCount 5 : ℂ) • F)) ≠ 0 := by
  set F := highestWeightSinglet (Fintype.equivFin (EdgeMode 5)).symm
  have hmem : F ∈ suNSingletSubspace (EdgeMode 5) := highestWeightSinglet_mem_suNSingletSubspace _
  refine ⟨cylinderEdgeChargeDensity_eq_zero_of_mem_suNSingletSubspace hmem, ?_⟩
  have hrho := (mem_suNSingletSubspace_iff_siteChargeDensity_eq_zero.mp hmem).2
  have hop (ℓ : EdgeMode 5) : spinHopping ℓ ℓ F - (edgeModeCount 5 : ℂ) • F = -F := by
    have h1 : spinHopping ℓ ℓ F = F := sub_eq_zero.mp
      (by simpa [siteChargeDensity_apply, siteElectronNumber_eq_spinHopping] using hrho ℓ)
    rw [h1, edgeModeCount_five]
    exact (by rw [sub_smul, one_smul] : F - (2 : ℂ) • F = ((1 : ℂ) - 2) • F).trans (by norm_num)
  have hamp (ℓ : EdgeMode 5) : edgeModeFourierCoeff 5 ℓ.1 ℓ.1 0 =
      ((1 - 4 * Real.cos (Real.pi * (ℓ.1 : ℝ) / 5) ^ 2 : ℝ) : ℂ) := by
    rw [edgeModeFourierCoeff_def, pow_zero, mul_one,
      Real.sqrt_mul_self (one_sub_four_cos_sq_pos_of_mem ℓ.2).le]; push_cast; rfl
  simp_rw [hop, hamp, smul_neg, Finset.sum_neg_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum]
  rw [neg_ne_zero, smul_ne_zero_iff]; refine ⟨Complex.ofReal_ne_zero.mpr ?_, fun hF0 ↦ ?_⟩
  · let ℓ₀ : EdgeMode 5 := ⟨2, by decide⟩
    exact (lt_of_lt_of_le (one_sub_four_cos_sq_pos_of_mem ℓ₀.2) (Finset.single_le_sum
      (fun ℓ _ ↦ (one_sub_four_cos_sq_pos_of_mem ℓ.2).le) (Finset.mem_univ ℓ₀))).ne'
  · have hn : ‖F‖ = 1 := norm_highestWeightSinglet (Fintype.equivFin (EdgeMode 5)).symm
    rw [hF0, norm_zero] at hn; norm_num at hn
end FourierVandermondeReduction

section BoundaryFerromagnetism
section GeneralPositiveKernel
variable {L : ℕ} [NeZero L] (V : ZigzagCylinderA L → ZigzagCylinderA L → ℝ)
  [IsPositiveInteractionKernel V]

/-- **Exact ground-state kernel of `cylinderEdgeInteractionHam V`**. -/
theorem ker_cylinderEdgeInteractionHam_eq :
    LinearMap.ker (cylinderEdgeInteractionHam V) = suNSingletSubspace (EdgeMode L) :=
  Submodule.ext fun _ ↦ by rw [LinearMap.mem_ker, cylinderEdgeInteractionHam_eq_zero_iff V,
    forall_cylinderEdgeChargeDensity_eq_zero_iff]
theorem ker_cylinderEdgeInteractionHam_eq_lieSubmodule :
    LinearMap.ker (cylinderEdgeInteractionHam V) =
      (suNSingletLieSubmodule (EdgeMode L) : Submodule ℂ (SpinFermionFock (EdgeMode L))) := by
  rw [coe_toSubmodule_suNSingletLieSubmodule]; exact ker_cylinderEdgeInteractionHam_eq V
@[simp] theorem finrank_ker_cylinderEdgeInteractionHam :
    Module.finrank ℂ (LinearMap.ker (cylinderEdgeInteractionHam V)) = edgeModeCount L + 1 := by
  rw [ker_cylinderEdgeInteractionHam_eq V, finrank_suNSingletSubspace, card_edgeMode]
theorem spinCasimir_eq_of_mem_ker_cylinderEdgeInteractionHam {F : SpinFermionFock (EdgeMode L)}
    (hF : F ∈ LinearMap.ker (cylinderEdgeInteractionHam V)) :
    spinCasimir F = (((edgeModeCount L : ℂ) / 2) * ((edgeModeCount L : ℂ) / 2 + 1)) • F := by
  rw [ker_cylinderEdgeInteractionHam_eq V] at hF
  simpa only [card_edgeMode] using spinCasimir_eq_of_mem_suNSingletSubspace hF
theorem exists_polarized_groundState_of_norm_eq_one {ê : EuclideanSpace ℝ (Fin 3)} (hê : ‖ê‖ = 1) :
    ∃ F ∈ LinearMap.ker (cylinderEdgeInteractionHam V),
      ‖F‖ = 1 ∧ spinExpectationVec F = ((edgeModeCount L : ℝ) / 2) • ê := by
  obtain ⟨g, hmem, hnorm, hvec⟩ :=
    exists_coherent_singlet_polarized (Fintype.equivFin (EdgeMode L)).symm hê
  rw [ker_cylinderEdgeInteractionHam_eq V]
  exact ⟨_, hmem, hnorm, hvec.trans (by rw [card_edgeMode])⟩
theorem norm_spinExpectationVec_le_of_mem_ker_cylinderEdgeInteractionHam
    {F : SpinFermionFock (EdgeMode L)} (hF : F ∈ LinearMap.ker (cylinderEdgeInteractionHam V)) :
    ‖spinExpectationVec F‖ ≤ ((edgeModeCount L : ℝ) / 2) * ‖F‖ ^ 2 := by
  rw [ker_cylinderEdgeInteractionHam_eq V] at hF
  simpa only [card_edgeMode] using norm_spinExpectationVec_le_of_mem_suNSingletSubspace hF

/-- **Main theorem of boundary ferromagnetism on the semi-infinite zigzag cylinder**. -/
theorem boundary_ferromagnetism_main :
    (∀ F : SpinFermionFock (EdgeMode L), 0 ≤ (⟪F, cylinderEdgeInteractionHam V F⟫_ℂ).re) ∧
    (∀ F : SpinFermionFock (EdgeMode L), (⟪F, cylinderEdgeInteractionHam V F⟫_ℂ).re = 0 ↔
      F ∈ LinearMap.ker (cylinderEdgeInteractionHam V)) ∧
    LinearMap.ker (cylinderEdgeInteractionHam V) =
      (suNSingletLieSubmodule (EdgeMode L) : Submodule ℂ (SpinFermionFock (EdgeMode L))) ∧
    Module.finrank ℂ (LinearMap.ker (cylinderEdgeInteractionHam V)) = edgeModeCount L + 1 ∧
    (∀ F ∈ LinearMap.ker (cylinderEdgeInteractionHam V),
      spinCasimir F = (((edgeModeCount L : ℂ) / 2) * ((edgeModeCount L : ℂ) / 2 + 1)) • F) ∧
    (∀ ê : EuclideanSpace ℝ (Fin 3), ‖ê‖ = 1 → ∃ F ∈ LinearMap.ker (cylinderEdgeInteractionHam V),
      ‖F‖ = 1 ∧ spinExpectationVec F = ((edgeModeCount L : ℝ) / 2) • ê) ∧
    (∀ F ∈ LinearMap.ker (cylinderEdgeInteractionHam V), ‖F‖ = 1 →
      ‖spinExpectationVec F‖ ≤ (edgeModeCount L : ℝ) / 2) :=
  ⟨inner_cylinderEdgeInteractionHam_self_re_nonneg V,
    inner_cylinderEdgeInteractionHam_self_re_eq_zero_iff V,
    ker_cylinderEdgeInteractionHam_eq_lieSubmodule V, finrank_ker_cylinderEdgeInteractionHam V,
    fun _ hF ↦ spinCasimir_eq_of_mem_ker_cylinderEdgeInteractionHam V hF,
    fun _ hê ↦ exists_polarized_groundState_of_norm_eq_one V hê, fun _ hF h1 ↦ by
      simpa [h1] using norm_spinExpectationVec_le_of_mem_ker_cylinderEdgeInteractionHam V hF⟩
end GeneralPositiveKernel

theorem ker_cylinderEdgeInteractionHam_hubbard {L : ℕ} [NeZero L] {U₀ : ℝ} (hU : 0 < U₀) :
    LinearMap.ker (cylinderEdgeInteractionHam (L := L) (hubbardKernel U₀)) =
      suNSingletSubspace (EdgeMode L) := by
  have := isPositiveInteractionKernel_hubbard (α := ZigzagCylinderA L) hU
  exact ker_cylinderEdgeInteractionHam_eq (hubbardKernel U₀)
theorem ker_cylinderEdgeInteractionHam_coulomb {L : ℕ} [NeZero L] {U₀ κ : ℝ}
    (hκ : 0 ≤ κ) (hU : 2 * κ < U₀) :
    LinearMap.ker (cylinderEdgeInteractionHam (L := L) (coulombKernel U₀ κ cylinderAPos)) =
      suNSingletSubspace (EdgeMode L) := by
  have := isPositiveInteractionKernel_coulomb_cylinderAPos (L := L) hκ hU
  exact ker_cylinderEdgeInteractionHam_eq (coulombKernel U₀ κ cylinderAPos)
theorem finrank_ker_hubbard_five : Module.finrank ℂ
    (LinearMap.ker (cylinderEdgeInteractionHam (L := 5) (hubbardKernel 1))) = 3 := by
  have := isPositiveInteractionKernel_hubbard (α := ZigzagCylinderA 5) zero_lt_one
  rw [finrank_ker_cylinderEdgeInteractionHam (hubbardKernel 1), edgeModeCount_five]
theorem finrank_ker_coulomb_five : Module.finrank ℂ
    (LinearMap.ker (cylinderEdgeInteractionHam (L := 5) (coulombKernel 3 1 cylinderAPos))) = 3 := by
  have := isPositiveInteractionKernel_coulomb_cylinderAPos (L := 5) (U₀ := 3) (κ := 1)
    zero_le_one (by norm_num)
  rw [finrank_ker_cylinderEdgeInteractionHam (coulombKernel 3 1 cylinderAPos), edgeModeCount_five]
theorem exists_polarized_coulomb_groundState_five {ê : EuclideanSpace ℝ (Fin 3)} (hê : ‖ê‖ = 1) :
    ∃ F ∈ LinearMap.ker (cylinderEdgeInteractionHam (L := 5) (coulombKernel 3 1 cylinderAPos)),
      ‖F‖ = 1 ∧ spinExpectationVec F = ê := by
  have := isPositiveInteractionKernel_coulomb_cylinderAPos (L := 5) (U₀ := 3) (κ := 1)
    zero_le_one (by norm_num)
  obtain ⟨F, hF, hn, hvec⟩ := exists_polarized_groundState_of_norm_eq_one (L := 5)
    (coulombKernel 3 1 cylinderAPos) hê
  rw [edgeModeCount_five] at hvec; exact ⟨F, hF, hn, by simpa using hvec⟩
end BoundaryFerromagnetism

end Papers.arxiv_2211_09282
