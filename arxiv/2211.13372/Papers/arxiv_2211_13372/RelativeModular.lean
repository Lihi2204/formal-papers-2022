module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Chun Lin, Isaac H. Kim, Min-Hsiu
   Hsieh, "A new operator extension of strong subadditivity of quantum entropy",
   arXiv:2211.13372 (v3), https://arxiv.org/abs/2211.13372, DOI:
   https://doi.org/10.1007/s11005-023-01688-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Relative Tomita Operators, Closability, and Modular Resolvent Monotonicity

This module formalizes the relative Tomita and modular operator theory in Section 3
(`\label{sec:qft}`, lines 296–305) of Lin, Kim, and Hsieh (*Lett. Math. Phys.* 113, 68 (2023),
`arXiv:2211.13372v3`) on general and finite-dimensional complex Hilbert spaces:

1. **General Hilbert-space theory**: `orbitSubmodule`, `preRelativeTomitaS` (with subalgebra
   compatibility `preRelativeTomitaS_inclusion_eq`), `relativeTomitaGraph`, Araki closability
   (`eq_zero_of_zero_mem_relativeTomitaGraph`, `eq_of_mem_relativeTomitaGraph`), and the bounded
   resolvent `relativeModularResolvent` ($(1 + \Delta_{\Psi|\Phi; M})^{-1}$) with positivity,
   `≤ 1`, and subalgebra monotonicity `relativeModularResolvent_mono`.
2. **Finite-dimensional theory and strict witness**: `relativeTomitaS`, `antilinearAdjoint`,
   `relativeModularOperator` ($S^\dagger S$), `relativeModularOperator_le_of_le`, the two-sided
   inverse bridge with `relativeModularResolvent`, and a strict monotonicity witness on
   `EuclideanSpace ℂ (Fin 2)` for `VonNeumannAlgebra.diagVonNeumannAlgebra < ⊤`.

## Main declarations

- `Papers.arxiv_2211_13372.orbitSubmodule`, `Papers.arxiv_2211_13372.preRelativeTomitaS`,
  `Papers.arxiv_2211_13372.relativeTomitaGraph`,
  `Papers.arxiv_2211_13372.eq_zero_of_zero_mem_relativeTomitaGraph`,
  `Papers.arxiv_2211_13372.relativeModularResolvent`,
  `Papers.arxiv_2211_13372.relativeModularResolvent_mono`
- `Papers.arxiv_2211_13372.existsUnique_mem_apply_eq`,
  `Papers.arxiv_2211_13372.relativeTomitaS`, `Papers.arxiv_2211_13372.antilinearAdjoint`,
  `Papers.arxiv_2211_13372.relativeModularOperator`,
  `Papers.arxiv_2211_13372.relativeModularOperator_le_of_le`
- `Papers.arxiv_2211_13372.one_add_relativeModularOperator_mul_relativeModularResolvent`,
  `Papers.arxiv_2211_13372.relativeModularResolvent_mul_one_add_relativeModularOperator`,
  `Papers.arxiv_2211_13372.relativeModularResolvent_strict_mono_witness`

## Source correspondence

- `main_arxiv3.tex` (`arXiv:2211.13372v3`,
  lines 296–305):
  - Relative Tomita operator Eq. (16) (line 298): `orbitSubmodule`, `preRelativeTomitaS`,
    `preRelativeTomitaS_inclusion_eq`, `relativeTomitaGraph`,
    `eq_zero_of_zero_mem_relativeTomitaGraph`, `relativeTomitaS`, `existsUnique_relativeTomitaS`.
  - Relative modular operator and monotonicity `\label{eq:ineq_qft}` Eq. (17) (lines 296–305):
    `relativeModularResolvent`, `relativeModularResolvent_mono`, `antilinearAdjoint`,
    `relativeModularOperator`, `relativeModularOperator_le_of_le`,
    `relativeModularResolvent_mul_one_add_relativeModularOperator`,
    `relativeModularResolvent_strict_mono_witness`.

## Formalization Notes

- At `main_arxiv3.tex` line 296 (`arXiv:2211.13372v3`), the inline
  formula writes $S_{\Psi|\Phi;\mathcal{A}} S_{\Psi|\Phi;\mathcal{A}}^\dagger$ rather than
  $S_{\Psi|\Phi;\mathcal{A}}^\dagger S_{\Psi|\Phi;\mathcal{A}}$ required for Eq. (18) (lines
  318–319). Both `relativeModularResolvent` and `relativeModularOperator` use $S^\dagger S$.
-/

public section
noncomputable section

namespace Papers.arxiv_2211_13372

open scoped ComplexOrder InnerProductSpace

section RealOrthProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def realOrthProj (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) : E →L[ℝ] E :=
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have : CompleteSpace S := hS.completeSpace_coe; S.starProjection

private lemma realOrthProj_mem (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) (x : E) :
    realOrthProj S hS x ∈ S := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have : CompleteSpace S := hS.completeSpace_coe; exact (S.orthogonalProjectionOnto x).2

private lemma realOrthProj_eq_self {S : Submodule ℝ E} (hS : IsClosed (S : Set E))
    {x : E} (hx : x ∈ S) : realOrthProj S hS x = x := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have : CompleteSpace S := hS.completeSpace_coe; exact S.starProjection_eq_self_iff.mpr hx

private lemma realOrthProj_re_inner (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) (x y : E) :
    (⟪realOrthProj S hS x, y⟫_ℂ).re = (⟪x, realOrthProj S hS y⟫_ℂ).re := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have : CompleteSpace S := hS.completeSpace_coe; exact S.inner_starProjection_left_eq_right x y

private lemma realOrthProj_eq_zero_iff (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) (x : E) :
    realOrthProj S hS x = 0 ↔ ∀ y ∈ S, (⟪y, x⟫_ℂ).re = 0 := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have : CompleteSpace S := hS.completeSpace_coe
  change S.starProjection x = 0 ↔ ∀ y ∈ S, ⟪y, x⟫_ℝ = 0
  rw [S.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]

private lemma realOrthProj_sub_orth (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) (x : E)
    {y : E} (hy : y ∈ S) : (⟪y, x - realOrthProj S hS x⟫_ℂ).re = 0 := by
  refine (realOrthProj_eq_zero_iff S hS (x - realOrthProj S hS x)).mp ?_ y hy
  rw [map_sub, realOrthProj_eq_self hS (realOrthProj_mem S hS x), sub_self]

private lemma realOrthProj_eq_iff (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) (x p : E) :
    realOrthProj S hS x = p ↔ p ∈ S ∧ ∀ y ∈ S, (⟪y, x - p⟫_ℂ).re = 0 :=
  ⟨fun hp ↦ ⟨hp ▸ realOrthProj_mem S hS x, fun y hy ↦ hp ▸ realOrthProj_sub_orth S hS x hy⟩,
   fun ⟨hp, h⟩ ↦ sub_eq_zero.mp <| by
     simpa [realOrthProj_eq_self hS hp] using (realOrthProj_eq_zero_iff S hS (x - p)).mpr h⟩

private lemma realOrthProj_re_inner_self (S : Submodule ℝ E) (hS : IsClosed (S : Set E))
    (x : E) : (⟪x, realOrthProj S hS x⟫_ℂ).re = ‖realOrthProj S hS x‖ ^ 2 := by
  have h1 := realOrthProj_re_inner S hS x (realOrthProj S hS x)
  rw [realOrthProj_eq_self hS (realOrthProj_mem S hS x), inner_self_eq_norm_sq_to_K] at h1
  simpa [sq, Complex.mul_re] using h1.symm

private lemma realOrthProj_norm_sq_add_sub (S : Submodule ℝ E) (hS : IsClosed (S : Set E))
    (x : E) : ‖realOrthProj S hS x‖ ^ 2 + ‖x - realOrthProj S hS x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hre : ∀ z : E, (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [inner_self_eq_norm_sq_to_K]; simp [sq, Complex.mul_re]
  have hsub : (⟪x, x - realOrthProj S hS x⟫_ℂ).re = ‖x - realOrthProj S hS x‖ ^ 2 := by
    rw [← hre (x - _), inner_sub_left, Complex.sub_re,
      realOrthProj_sub_orth S hS x (realOrthProj_mem S hS x), sub_zero]
  rw [← realOrthProj_re_inner_self, ← hsub, ← Complex.add_re, ← inner_add_right,
    add_sub_cancel, hre]

end RealOrthProj

section GraphTwist

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def graphTwist : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 (Complex.I • z.ofLp.1, (-Complex.I) • z.ofLp.2)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (by ext <;> simp [smul_add])
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (by ext <;> exact smul_comm _ _ _) }
    1 fun z ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg z)
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      change ‖Complex.I • z.ofLp.1‖ ^ 2 + ‖(-Complex.I) • z.ofLp.2‖ ^ 2 ≤ _; simp [norm_smul]

@[simp]
private lemma graphTwist_toLp (x y : H) :
    graphTwist (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (Complex.I • x, (-Complex.I) • y) := rfl

private lemma graphTwist_graphTwist (z : WithLp 2 (H × H)) : graphTwist (graphTwist z) = -z :=
  WithLp.ofLp_injective 2 <| by
    ext
    · change Complex.I • (Complex.I • z.ofLp.1) = -z.ofLp.1
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    · change (-Complex.I) • ((-Complex.I) • z.ofLp.2) = -z.ofLp.2
      rw [smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]

private lemma inner_graphTwist (z₁ z₂ : WithLp 2 (H × H)) :
    ⟪graphTwist z₁, graphTwist z₂⟫_ℂ = ⟪z₁, z₂⟫_ℂ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪Complex.I • z₁.ofLp.1, Complex.I • z₂.ofLp.1⟫_ℂ +
      ⟪(-Complex.I) • z₁.ofLp.2, (-Complex.I) • z₂.ofLp.2⟫_ℂ =
    ⟪z₁.ofLp.1, z₂.ofLp.1⟫_ℂ + ⟪z₁.ofLp.2, z₂.ofLp.2⟫_ℂ
  rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [Complex.conj_I, map_neg, neg_neg, ← mul_assoc, Complex.I_mul_I, neg_mul, one_mul]
  ring_nf; rw [Complex.I_sq]; ring

end GraphTwist

/-! ### General Hilbert-Space Relative Tomita Operator, Closability, and Modular Resolvent -/

section GeneralHilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The algebraic orbit subspace $\{a\Psi : a \in M\}$ of a vector `Ψ : H` under `M`. -/
def orbitSubmodule (M : VonNeumannAlgebra H) (Ψ : H) : Submodule ℂ H :=
  M.toStarSubalgebra.toSubalgebra.toSubmodule.map (ContinuousLinearMap.apply ℂ H Ψ).toLinearMap

@[simp, grind =]
theorem mem_orbitSubmodule_iff {M : VonNeumannAlgebra H} {Ψ v : H} :
    v ∈ orbitSubmodule M Ψ ↔ ∃ a ∈ M, a Ψ = v := by exact Submodule.mem_map

/-- Monotonicity of `orbitSubmodule` with respect to inclusion of von Neumann algebras. -/
theorem orbitSubmodule_mono {M₁ M₂ : VonNeumannAlgebra H} (hM : M₂ ≤ M₁) (Ψ : H) :
    orbitSubmodule M₂ Ψ ≤ orbitSubmodule M₁ Ψ := by exact Submodule.map_mono hM

private def orbitSubmoduleEquiv (M : VonNeumannAlgebra H) (Ψ : H)
    (hsep : M.IsSeparatingVector Ψ) :
    M.toStarSubalgebra.toSubalgebra.toSubmodule ≃ₗ[ℂ] orbitSubmodule M Ψ :=
  LinearEquiv.ofBijective (LinearMap.codRestrict (orbitSubmodule M Ψ)
    ((ContinuousLinearMap.apply ℂ H Ψ).toLinearMap.comp
      M.toStarSubalgebra.toSubalgebra.toSubmodule.subtype) fun a ↦ ⟨a.1, a.2, rfl⟩)
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ Subtype.ext <| sub_eq_zero.mp <|
      VonNeumannAlgebra.isSeparatingVector_iff.mp hsep (sub_mem ha hb)
        (by rw [sub_apply, show a Ψ = b Ψ from congrArg Subtype.val hab, sub_self]),
     fun ⟨_, ⟨a, ha, hv⟩⟩ ↦ ⟨⟨a, ha⟩, Subtype.ext hv⟩⟩

private def starApplyAntilinear (M : VonNeumannAlgebra H) (Φ : H) :
    M.toStarSubalgebra.toSubalgebra.toSubmodule →ₗ⋆[ℂ] H where
  toFun a := (star (a : H →L[ℂ] H)) Φ
  map_add' a b := by
    change (star ((a : H →L[ℂ] H) + (b : H →L[ℂ] H))) Φ = _; rw [star_add, add_apply]
  map_smul' c a := by
    change (star (c • (a : H →L[ℂ] H))) Φ = _; rw [star_smul, RCLike.star_def, smul_apply]

/-- The conjugate-linear pre-Tomita operator $S_{0,\Psi|\Phi; M}$ on `orbitSubmodule M Ψ`
for a separating vector `Ψ` of `M`, mapping `a Ψ` (`a ∈ M`) to `(star a) Φ`. -/
def preRelativeTomitaS (M : VonNeumannAlgebra H) (Ψ Φ : H)
    (hsep : M.IsSeparatingVector Ψ) : orbitSubmodule M Ψ →ₗ⋆[ℂ] H :=
  (starApplyAntilinear M Φ).comp (orbitSubmoduleEquiv M Ψ hsep).symm.toLinearMap

@[simp, grind =]
theorem preRelativeTomitaS_apply_mem {M : VonNeumannAlgebra H} {Ψ Φ : H}
    (hsep : M.IsSeparatingVector Ψ) {a : H →L[ℂ] H} (ha : a ∈ M)
    {hmem : a Ψ ∈ orbitSubmodule M Ψ} :
    preRelativeTomitaS M Ψ Φ hsep ⟨a Ψ, hmem⟩ = (star a) Φ := by
  have heq : orbitSubmoduleEquiv M Ψ hsep ⟨a, ha⟩ = ⟨a Ψ, hmem⟩ := rfl; rw [← heq]
  change starApplyAntilinear M Φ
    ((orbitSubmoduleEquiv M Ψ hsep).symm (orbitSubmoduleEquiv M Ψ hsep ⟨a, ha⟩)) = (star a) Φ
  rw [LinearEquiv.symm_apply_apply]; rfl

/-- Extension compatibility of `preRelativeTomitaS` under subalgebra inclusion `M₂ ≤ M₁`. -/
theorem preRelativeTomitaS_inclusion_eq {M₁ M₂ : VonNeumannAlgebra H} (hM : M₂ ≤ M₁)
    {Ψ Φ : H} (hsep₁ : M₁.IsSeparatingVector Ψ) (v : orbitSubmodule M₂ Ψ) :
    preRelativeTomitaS M₁ Ψ Φ hsep₁ (Submodule.inclusion (orbitSubmodule_mono hM Ψ) v) =
      preRelativeTomitaS M₂ Ψ Φ (hsep₁.antitone hM) v := by
  rcases v with ⟨v, hv⟩; obtain ⟨a, ha₂, rfl⟩ := mem_orbitSubmodule_iff.mp hv
  change preRelativeTomitaS M₁ Ψ Φ hsep₁ ⟨a Ψ, orbitSubmodule_mono hM Ψ hv⟩ =
    preRelativeTomitaS M₂ Ψ Φ (hsep₁.antitone hM) ⟨a Ψ, hv⟩
  rw [preRelativeTomitaS_apply_mem hsep₁ (hM ha₂),
    preRelativeTomitaS_apply_mem (hsep₁.antitone hM) ha₂]

private def tomitaPairLinearMap (Ψ Φ : H) : (H →L[ℂ] H) →ₗ[ℝ] WithLp 2 (H × H) where
  toFun a := WithLp.toLp 2 (a Ψ, (star a) Φ)
  map_add' _ _ := WithLp.ofLp_injective 2 (by ext <;> simp [star_add])
  map_smul' _ _ := WithLp.ofLp_injective 2 (by ext <;> simp [star_smul])

/-- The closed `ℝ`-linear graph of the relative Tomita operator associated with `M` and `Ψ, Φ : H`,
defined as the norm closure in `WithLp 2 (H × H)` of `{(a Ψ, (star a) Φ) | a ∈ M}`. -/
def relativeTomitaGraph (M : VonNeumannAlgebra H) (Ψ Φ : H) : Submodule ℝ (WithLp 2 (H × H)) :=
  ((M.toStarSubalgebra.toSubalgebra.toSubmodule.restrictScalars ℝ).map
    (tomitaPairLinearMap Ψ Φ)).topologicalClosure

/-- Every `relativeTomitaGraph M Ψ Φ` is closed in `WithLp 2 (H × H)`. -/
theorem isClosed_relativeTomitaGraph (M : VonNeumannAlgebra H) (Ψ Φ : H) :
    IsClosed (relativeTomitaGraph M Ψ Φ : Set (WithLp 2 (H × H))) := by
  exact Submodule.isClosed_topologicalClosure _

private lemma pair_mem_relativeTomitaGraph {M : VonNeumannAlgebra H} {a : H →L[ℂ] H}
    (ha : a ∈ M) (Ψ Φ : H) : WithLp.toLp 2 (a Ψ, (star a) Φ) ∈ relativeTomitaGraph M Ψ Φ :=
  Submodule.le_topologicalClosure _ ⟨a, ha, rfl⟩

private lemma mem_closure_of_mem_relativeTomitaGraph {M : VonNeumannAlgebra H} {Ψ Φ : H}
    {z : WithLp 2 (H × H)} (hz : z ∈ relativeTomitaGraph M Ψ Φ) :
    z ∈ closure (((M.toStarSubalgebra.toSubalgebra.toSubmodule.restrictScalars ℝ).map
      (tomitaPairLinearMap Ψ Φ) : Submodule ℝ (WithLp 2 (H × H))) : Set (WithLp 2 (H × H))) := by
  rwa [← Submodule.topologicalClosure_coe
    ((M.toStarSubalgebra.toSubalgebra.toSubmodule.restrictScalars ℝ).map (tomitaPairLinearMap Ψ Φ))]

/-- Monotonicity of `relativeTomitaGraph` with respect to inclusion of von Neumann algebras. -/
theorem relativeTomitaGraph_mono {M₁ M₂ : VonNeumannAlgebra H} (hM : M₂ ≤ M₁) (Ψ Φ : H) :
    relativeTomitaGraph M₂ Ψ Φ ≤ relativeTomitaGraph M₁ Ψ Φ := by
  exact Submodule.topologicalClosure_mono (Submodule.map_mono (Submodule.restrictScalars_mono ℝ hM))

/-- **Araki closability theorem**: on any complex Hilbert space `H`, if `Ψ` is separating for `M`,
then `relativeTomitaGraph M Ψ Φ` contains no nonzero vertical vector `(0, w)`. -/
theorem eq_zero_of_zero_mem_relativeTomitaGraph {M : VonNeumannAlgebra H} {Ψ Φ w : H}
    (hsep : M.IsSeparatingVector Ψ)
    (hw : WithLp.toLp 2 (0, w) ∈ relativeTomitaGraph M Ψ Φ) : w = 0 := by
  have horth_re : ∀ {b' : H →L[ℂ] H}, b' ∈ M.commutant → (⟪w, b' Ψ⟫_ℂ).re = 0 :=
    fun {b'} hb' ↦ by
      let q : WithLp 2 (H × H) := WithLp.toLp 2 (-((star b') Φ), b' Ψ)
      have hmem : WithLp.toLp 2 (0, w) ∈ {z : WithLp 2 (H × H) | (⟪z, q⟫_ℂ).re = 0} := by
        refine closure_minimal ?_
          (isClosed_eq (Complex.continuous_re.comp (continuous_id.inner continuous_const))
            continuous_const) (mem_closure_of_mem_relativeTomitaGraph hw)
        rintro _ ⟨a, ha, rfl⟩
        change (⟪WithLp.toLp 2 (a Ψ, (star a) Φ), q⟫_ℂ).re = 0; rw [WithLp.prod_inner_apply]
        change (⟪a Ψ, -((star b') Φ)⟫_ℂ + ⟪(star a) Φ, b' Ψ⟫_ℂ).re = 0
        have hcomm : b' (a Ψ) = a (b' Ψ) :=
          DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hb' a ha).symm Ψ
        have hadj : ⟪a Ψ, (star b') Φ⟫_ℂ = ⟪b' Ψ, (star a) Φ⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hcomm,
            ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
        rw [inner_neg_right, Complex.add_re, Complex.neg_re, hadj, ← inner_conj_symm (b' Ψ),
          Complex.conj_re, neg_add_cancel]
      change (⟪WithLp.toLp 2 (0, w), q⟫_ℂ).re = 0 at hmem
      rw [WithLp.prod_inner_apply] at hmem; simpa [q] using hmem
  have horth : ∀ {b' : H →L[ℂ] H}, b' ∈ M.commutant → ⟪w, b' Ψ⟫_ℂ = 0 := fun {b'} hb' ↦ by
    apply Complex.ext (horth_re hb')
    have him := horth_re (M.commutant.smul_mem hb' (-Complex.I))
    rw [smul_apply, inner_smul_right] at him; simpa [Complex.mul_re] using him
  have hcyc' : M.commutant.cyclicSubspace Ψ = ⊤ :=
    VonNeumannAlgebra.isCyclicVector_iff.mp
      (VonNeumannAlgebra.isSeparatingVector_iff_isCyclicVector_commutant.mp hsep)
  have hker : M.commutant.cyclicSubspace Ψ ≤ LinearMap.ker (innerₛₗ ℂ w : H →ₗ[ℂ] ℂ) := by
    refine Submodule.topologicalClosure_minimal _ ?_
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
    rintro _ ⟨b', hb', rfl⟩; exact horth hb'
  rw [hcyc', top_le_iff] at hker
  exact inner_self_eq_zero.mp
    (LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top : w ∈ LinearMap.ker (innerₛₗ ℂ w)))

/-- Single-valuedness of `relativeTomitaGraph M Ψ Φ` when `Ψ` is separating for `M`. -/
theorem eq_of_mem_relativeTomitaGraph {M : VonNeumannAlgebra H} {Ψ Φ v w₁ w₂ : H}
    (hsep : M.IsSeparatingVector Ψ)
    (hw₁ : WithLp.toLp 2 (v, w₁) ∈ relativeTomitaGraph M Ψ Φ)
    (hw₂ : WithLp.toLp 2 (v, w₂) ∈ relativeTomitaGraph M Ψ Φ) : w₁ = w₂ := by
  have heq : WithLp.toLp 2 (v, w₁) - WithLp.toLp 2 (v, w₂) = WithLp.toLp 2 (0, w₁ - w₂) :=
    WithLp.ofLp_injective 2 (by ext <;> simp)
  exact sub_eq_zero.mp (eq_zero_of_zero_mem_relativeTomitaGraph hsep (heq ▸ sub_mem hw₁ hw₂))

private lemma graphTwist_mem_relativeTomitaGraph {M : VonNeumannAlgebra H} {Ψ Φ : H}
    {z : WithLp 2 (H × H)} (hz : z ∈ relativeTomitaGraph M Ψ Φ) :
    graphTwist z ∈ relativeTomitaGraph M Ψ Φ := by
  change z ∈ graphTwist ⁻¹' (relativeTomitaGraph M Ψ Φ : Set (WithLp 2 (H × H)))
  refine closure_minimal ?_ ((isClosed_relativeTomitaGraph M Ψ Φ).preimage graphTwist.continuous)
    (mem_closure_of_mem_relativeTomitaGraph hz)
  rintro _ ⟨a, ha, rfl⟩
  change graphTwist (WithLp.toLp 2 (a Ψ, (star a) Φ)) ∈ relativeTomitaGraph M Ψ Φ
  have heq : graphTwist (WithLp.toLp 2 (a Ψ, (star a) Φ)) =
      WithLp.toLp 2 ((Complex.I • a) Ψ, (star (Complex.I • a)) Φ) := by
    rw [graphTwist_toLp]; exact WithLp.ofLp_injective 2 (by ext <;> simp [star_smul])
  exact heq ▸ pair_mem_relativeTomitaGraph (M.smul_mem ha Complex.I) Ψ Φ

private lemma realOrthProj_relativeTomitaGraph_graphTwist (M : VonNeumannAlgebra H) (Ψ Φ : H)
    (x : WithLp 2 (H × H)) :
    realOrthProj (relativeTomitaGraph M Ψ Φ) (isClosed_relativeTomitaGraph M Ψ Φ)
        (graphTwist x) =
      graphTwist (realOrthProj (relativeTomitaGraph M Ψ Φ)
        (isClosed_relativeTomitaGraph M Ψ Φ) x) := by
  let G := relativeTomitaGraph M Ψ Φ; let hG := isClosed_relativeTomitaGraph M Ψ Φ
  rw [realOrthProj_eq_iff G hG]
  refine ⟨graphTwist_mem_relativeTomitaGraph (realOrthProj_mem G hG x), fun g hg ↦ ?_⟩
  have hrestore : graphTwist (-graphTwist g) = g := by rw [map_neg, graphTwist_graphTwist, neg_neg]
  rw [← map_sub, ← hrestore, inner_graphTwist]
  exact realOrthProj_sub_orth G hG x (neg_mem (graphTwist_mem_relativeTomitaGraph hg))

/-- The bounded **relative modular resolvent** $(1 + \Delta_{\Psi|\Phi; M})^{-1} : H \to_L H$
associated with `M : VonNeumannAlgebra H` and `Ψ, Φ : H`, defined via real orthogonal projection of
`(w, 0)` onto `relativeTomitaGraph M Ψ Φ`. -/
def relativeModularResolvent (M : VonNeumannAlgebra H) (Ψ Φ : H) : H →L[ℂ] H :=
  let P := realOrthProj (relativeTomitaGraph M Ψ Φ) (isClosed_relativeTomitaGraph M Ψ Φ)
  LinearMap.mkContinuous
    { toFun := fun w ↦ (P (WithLp.toLp 2 (w, 0))).ofLp.1
      map_add' := fun w₁ w₂ ↦ by
        have hpair : WithLp.toLp 2 (w₁ + w₂, (0 : H)) =
            WithLp.toLp 2 (w₁, 0) + WithLp.toLp 2 (w₂, 0) :=
          WithLp.ofLp_injective 2 (by ext <;> simp)
        rw [hpair, map_add]; rfl
      map_smul' := fun c w ↦ by
        have hpair : WithLp.toLp 2 (c • w, (0 : H)) =
            c.re • WithLp.toLp 2 (w, 0) + c.im • graphTwist (WithLp.toLp 2 (w, 0)) :=
          WithLp.ofLp_injective 2 <| by
            ext
            · change c • w = c.re • w + c.im • (Complex.I • w)
              conv_lhs => rw [← Complex.re_add_im c]
              rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
            · simp
        change (P (WithLp.toLp 2 (c • w, 0))).ofLp.1 = c • (P (WithLp.toLp 2 (w, 0))).ofLp.1
        rw [hpair, map_add, map_smul, map_smul, realOrthProj_relativeTomitaGraph_graphTwist]
        change c.re • (P (WithLp.toLp 2 (w, 0))).ofLp.1 +
            c.im • (Complex.I • (P (WithLp.toLp 2 (w, 0))).ofLp.1) = _
        conv_rhs => rw [← Complex.re_add_im c]
        rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul] }
    1 fun w ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg w)
      let x : WithLp 2 (H × H) := WithLp.toLp 2 (w, 0)
      have h1 : ‖(P x).ofLp.1‖ ^ 2 ≤ ‖P x‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)
      have h2 : ‖P x‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        have hx : ‖x‖ ^ 2 = ‖w‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [x]
        rw [← hx, ← realOrthProj_norm_sq_add_sub (relativeTomitaGraph M Ψ Φ)
          (isClosed_relativeTomitaGraph M Ψ Φ) x]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact h1.trans h2

private lemma inner_relativeModularResolvent_right (M : VonNeumannAlgebra H) (Ψ Φ u v : H) :
    ⟪u, relativeModularResolvent M Ψ Φ v⟫_ℂ =
      ⟪WithLp.toLp 2 (u, (0 : H)),
        realOrthProj (relativeTomitaGraph M Ψ Φ) (isClosed_relativeTomitaGraph M Ψ Φ)
          (WithLp.toLp 2 (v, 0))⟫_ℂ := by
  rw [WithLp.prod_inner_apply]; simp [relativeModularResolvent]

private lemma re_inner_relativeModularResolvent_self (M : VonNeumannAlgebra H) (Ψ Φ v : H) :
    (⟪v, relativeModularResolvent M Ψ Φ v⟫_ℂ).re =
      ‖realOrthProj (relativeTomitaGraph M Ψ Φ) (isClosed_relativeTomitaGraph M Ψ Φ)
        (WithLp.toLp 2 (v, 0))‖ ^ 2 := by
  rw [inner_relativeModularResolvent_right, realOrthProj_re_inner_self]

/-- Every `relativeModularResolvent M Ψ Φ` is self-adjoint (`IsSelfAdjoint`). -/
theorem isSelfAdjoint_relativeModularResolvent (M : VonNeumannAlgebra H) (Ψ Φ : H) :
    IsSelfAdjoint (relativeModularResolvent M Ψ Φ) := by
  let R := relativeModularResolvent M Ψ Φ
  have hre : ∀ u v : H, (⟪R u, v⟫_ℂ).re = (⟪u, R v⟫_ℂ).re := fun u v ↦ by
    rw [← inner_conj_symm (R u) v, Complex.conj_re, inner_relativeModularResolvent_right,
      inner_relativeModularResolvent_right, ← realOrthProj_re_inner,
      ← inner_conj_symm, Complex.conj_re]
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]; symm
  rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
  apply Complex.ext (hre u v)
  have him := hre u ((-Complex.I) • v)
  rw [inner_smul_right, map_smul, inner_smul_right] at him; simpa [Complex.mul_re] using him

private lemma isPositive_of_isSelfAdjoint_re_nonneg {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (hre : ∀ v : H, 0 ≤ (⟪v, T v⟫_ℂ).re) : T.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]; intro v
  exact ⟨hT.isSymmetric.coe_re_inner_apply_self v, (hT.isSymmetric v v) ▸ hre v⟩

/-- Every `relativeModularResolvent M Ψ Φ` is a positive bounded operator. -/
theorem isPositive_relativeModularResolvent (M : VonNeumannAlgebra H) (Ψ Φ : H) :
    (relativeModularResolvent M Ψ Φ).IsPositive :=
  isPositive_of_isSelfAdjoint_re_nonneg (isSelfAdjoint_relativeModularResolvent M Ψ Φ) fun v ↦ by
    rw [re_inner_relativeModularResolvent_self]; exact sq_nonneg _

/-- Every `relativeModularResolvent M Ψ Φ` is nonnegative in the Loewner order (`0 ≤ R`). -/
theorem relativeModularResolvent_nonneg (M : VonNeumannAlgebra H) (Ψ Φ : H) :
    0 ≤ relativeModularResolvent M Ψ Φ :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_relativeModularResolvent M Ψ Φ)

/-- Every `relativeModularResolvent M Ψ Φ` is bounded above by `1` in the Loewner order. -/
theorem relativeModularResolvent_le_one (M : VonNeumannAlgebra H) (Ψ Φ : H) :
    relativeModularResolvent M Ψ Φ ≤ 1 := by
  rw [ContinuousLinearMap.le_def]
  refine isPositive_of_isSelfAdjoint_re_nonneg
    ((IsSelfAdjoint.one (R := H →L[ℂ] H)).sub
      (isSelfAdjoint_relativeModularResolvent M Ψ Φ)) fun v ↦ ?_
  have hx : ‖WithLp.toLp 2 (v, (0 : H))‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp
  have hv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp [sq, Complex.mul_re]
  rw [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re, hv,
    re_inner_relativeModularResolvent_self, ← hx,
    ← realOrthProj_norm_sq_add_sub (relativeTomitaGraph M Ψ Φ)
      (isClosed_relativeTomitaGraph M Ψ Φ) _, add_sub_cancel_left]
  exact sq_nonneg _

/-- **General Hilbert-space monotonicity of the relative modular resolvent**: for any complex
Hilbert space `H`, concrete von Neumann algebras `M₂ ≤ M₁` on `H`, and vectors `Ψ, Φ : H`,
`relativeModularResolvent M₂ Ψ Φ ≤ relativeModularResolvent M₁ Ψ Φ`, expressing
$(1 + \Delta_{\Psi|\Phi; M_2})^{-1} \le (1 + \Delta_{\Psi|\Phi; M_1})^{-1}$. -/
theorem relativeModularResolvent_mono {M₁ M₂ : VonNeumannAlgebra H} (hM : M₂ ≤ M₁) (Ψ Φ : H) :
    relativeModularResolvent M₂ Ψ Φ ≤ relativeModularResolvent M₁ Ψ Φ := by
  rw [ContinuousLinearMap.le_def]
  refine isPositive_of_isSelfAdjoint_re_nonneg
    ((isSelfAdjoint_relativeModularResolvent M₁ Ψ Φ).sub
      (isSelfAdjoint_relativeModularResolvent M₂ Ψ Φ)) fun v ↦ ?_
  let G₁ := relativeTomitaGraph M₁ Ψ Φ; let hG₁ := isClosed_relativeTomitaGraph M₁ Ψ Φ
  let G₂ := relativeTomitaGraph M₂ Ψ Φ; let hG₂ := isClosed_relativeTomitaGraph M₂ Ψ Φ
  let x : WithLp 2 (H × H) := WithLp.toLp 2 (v, 0)
  let p₁ := realOrthProj G₁ hG₁ x; let p₂ := realOrthProj G₂ hG₂ x
  have htower : realOrthProj G₂ hG₂ p₁ = p₂ :=
    (realOrthProj_eq_iff G₂ hG₂ p₁ p₂).mpr ⟨realOrthProj_mem G₂ hG₂ x, fun g₂ hg₂ ↦ by
      rw [show p₁ - p₂ = (x - p₂) - (x - p₁) by abel, inner_sub_right, Complex.sub_re,
        realOrthProj_sub_orth G₂ hG₂ x hg₂,
        realOrthProj_sub_orth G₁ hG₁ x (relativeTomitaGraph_mono hM Ψ Φ hg₂), sub_zero]⟩
  have hpyth : ‖p₂‖ ^ 2 + ‖p₁ - p₂‖ ^ 2 = ‖p₁‖ ^ 2 := by
    simpa [htower] using realOrthProj_norm_sq_add_sub G₂ hG₂ p₁
  rw [sub_apply, inner_sub_right, Complex.sub_re,
    re_inner_relativeModularResolvent_self, re_inner_relativeModularResolvent_self]
  change 0 ≤ ‖p₁‖ ^ 2 - ‖p₂‖ ^ 2; rw [← hpyth, add_sub_cancel_left]; exact sq_nonneg _

end GeneralHilbertSpace

/-! ### Relative Tomita and Modular Operators on Finite-Dimensional Hilbert Spaces -/

section FiniteDimensional

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [FiniteDimensional ℂ K]

/-- Every `v : K` lies in the algebraic orbit of a cyclic vector `Ψ` in finite dimensions. -/
theorem exists_mem_apply_eq_of_isCyclicVector {M : VonNeumannAlgebra K} {Ψ : K}
    (hcyc : M.IsCyclicVector Ψ) (v : K) : ∃ a ∈ M, a Ψ = v := by
  have htop : M.cyclicSubspace Ψ = ⊤ := VonNeumannAlgebra.isCyclicVector_iff.mp hcyc
  rw [VonNeumannAlgebra.cyclicSubspace_def, Submodule.topologicalClosure_eq_self] at htop
  rcases Submodule.mem_map.mp (htop ▸ Submodule.mem_top : v ∈ _) with ⟨a, ha, hav⟩
  exact ⟨a, ha, hav⟩

/-- Surjectivity characterization of `VonNeumannAlgebra.IsCyclicVector` in finite dimensions. -/
theorem isCyclicVector_iff_forall_exists_mem_apply_eq {M : VonNeumannAlgebra K} {Ψ : K} :
    M.IsCyclicVector Ψ ↔ ∀ v : K, ∃ a ∈ M, a Ψ = v := by
  refine ⟨exists_mem_apply_eq_of_isCyclicVector, fun h ↦ ?_⟩
  rw [VonNeumannAlgebra.isCyclicVector_iff, Submodule.eq_top_iff']; intro v
  obtain ⟨a, ha, rfl⟩ := h v; exact M.apply_mem_cyclicSubspace ha Ψ

/-- Unique orbit representation `v = a Ψ` (`a ∈ M`) for a cyclic separating vector on `K`. -/
theorem existsUnique_mem_apply_eq {M : VonNeumannAlgebra K} {Ψ : K}
    (hcyc : M.IsCyclicVector Ψ) (hsep : M.IsSeparatingVector Ψ) (v : K) :
    ∃! a : K →L[ℂ] K, a ∈ M ∧ a Ψ = v := by
  obtain ⟨a, haM, haΨ⟩ := exists_mem_apply_eq_of_isCyclicVector hcyc v
  refine ⟨a, ⟨haM, haΨ⟩, fun b ⟨hbM, hbΨ⟩ ↦ sub_eq_zero.mp ?_⟩
  exact VonNeumannAlgebra.isSeparatingVector_iff.mp hsep (sub_mem hbM haM)
    (by rw [sub_apply, hbΨ, haΨ, sub_self])

/-- If `M₂ ≤ M₁` and `Ψ` is cyclic for `M₂` and separating for `M₁`, then `M₂ = M₁` on `K`. -/
theorem eq_of_le_of_isCyclic_isSeparating {M₁ M₂ : VonNeumannAlgebra K} {Ψ : K}
    (hM : M₂ ≤ M₁) (hsep₁ : M₁.IsSeparatingVector Ψ) (hcyc₂ : M₂.IsCyclicVector Ψ) :
    M₂ = M₁ := by
  refine le_antisymm hM fun a ha₁ ↦ ?_
  obtain ⟨b, hb₂, hbΨ⟩ := exists_mem_apply_eq_of_isCyclicVector hcyc₂ (a Ψ)
  exact sub_eq_zero.mp (VonNeumannAlgebra.isSeparatingVector_iff.mp hsep₁ (sub_mem ha₁ (hM hb₂))
    (by rw [sub_apply, hbΨ, sub_self])) ▸ hb₂

private def orbitLinearEquiv (M : VonNeumannAlgebra K) (Ψ : K)
    (hcyc : M.IsCyclicVector Ψ) (hsep : M.IsSeparatingVector Ψ) :
    M.toStarSubalgebra.toSubalgebra.toSubmodule ≃ₗ[ℂ] K :=
  LinearEquiv.ofBijective ((ContinuousLinearMap.apply ℂ K Ψ).toLinearMap.comp
    M.toStarSubalgebra.toSubalgebra.toSubmodule.subtype)
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ Subtype.ext <| sub_eq_zero.mp <|
      VonNeumannAlgebra.isSeparatingVector_iff.mp hsep (sub_mem ha hb)
        (by rw [sub_apply, show a Ψ = b Ψ from hab, sub_self]),
     fun v ↦ let ⟨a, ha, hv⟩ := exists_mem_apply_eq_of_isCyclicVector hcyc v; ⟨⟨a, ha⟩, hv⟩⟩

/-- The conjugate-linear **relative Tomita operator** $S_{\Psi|\Phi; M}$ on `K`, uniquely
determined by $S(a\Psi) = a^* \Phi$ for all $a \in M$. -/
def relativeTomitaS (M : VonNeumannAlgebra K) (Ψ Φ : K)
    (hcyc : M.IsCyclicVector Ψ) (hsep : M.IsSeparatingVector Ψ) : K →ₗ⋆[ℂ] K :=
  (starApplyAntilinear M Φ).comp (orbitLinearEquiv M Ψ hcyc hsep).symm.toLinearMap

@[simp, grind =]
theorem relativeTomitaS_apply_mem {M : VonNeumannAlgebra K} {Ψ Φ : K}
    (hcyc : M.IsCyclicVector Ψ) (hsep : M.IsSeparatingVector Ψ) {a : K →L[ℂ] K} (ha : a ∈ M) :
    relativeTomitaS M Ψ Φ hcyc hsep (a Ψ) = (star a) Φ := by
  have heq : orbitLinearEquiv M Ψ hcyc hsep ⟨a, ha⟩ = a Ψ := rfl; rw [← heq]
  change starApplyAntilinear M Φ
    ((orbitLinearEquiv M Ψ hcyc hsep).symm (orbitLinearEquiv M Ψ hcyc hsep ⟨a, ha⟩)) = (star a) Φ
  rw [LinearEquiv.symm_apply_apply]; rfl

/-- Uniqueness of `relativeTomitaS` among conjugate-linear maps sending `a Ψ ↦ (star a) Φ`. -/
theorem eq_relativeTomitaS_of_forall_mem {M : VonNeumannAlgebra K} {Ψ Φ : K}
    (hcyc : M.IsCyclicVector Ψ) (hsep : M.IsSeparatingVector Ψ)
    {S : K →ₗ⋆[ℂ] K} (hS : ∀ a ∈ M, S (a Ψ) = (star a) Φ) :
    S = relativeTomitaS M Ψ Φ hcyc hsep := by
  ext v; obtain ⟨a, ha, rfl⟩ := exists_mem_apply_eq_of_isCyclicVector hcyc v
  rw [hS a ha, relativeTomitaS_apply_mem hcyc hsep ha]

/-- Existence and uniqueness of `S : K →ₗ⋆[ℂ] K` satisfying `S (a Ψ) = (star a) Φ` for `a ∈ M`. -/
theorem existsUnique_relativeTomitaS (M : VonNeumannAlgebra K) (Ψ Φ : K)
    (hcyc : M.IsCyclicVector Ψ) (hsep : M.IsSeparatingVector Ψ) :
    ∃! S : K →ₗ⋆[ℂ] K, ∀ a ∈ M, S (a Ψ) = (star a) Φ :=
  ⟨relativeTomitaS M Ψ Φ hcyc hsep, fun _ ha ↦ relativeTomitaS_apply_mem hcyc hsep ha,
   fun _ hS ↦ eq_relativeTomitaS_of_forall_mem hcyc hsep hS⟩

private def antilinearPairing (S : K →ₗ⋆[ℂ] K) : K →ₗ[ℂ] (K →ₗ[ℂ] ℂ) where
  toFun u :=
    { toFun := fun v ↦ ⟪S v, u⟫_ℂ, map_add' := fun _ _ ↦ by rw [map_add, inner_add_left]
      map_smul' := fun _ _ ↦ by
        rw [LinearMap.map_smulₛₗ, inner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply,
          smul_eq_mul] }
  map_add' _ _ := by ext; exact inner_add_right _ _ _
  map_smul' _ _ := by ext; exact inner_smul_right _ _ _

/-- The anti-linear adjoint $S^\dagger$ of `S : K →ₗ⋆[ℂ] K` on `K`, characterized by
$\langle u, S v \rangle = \langle v, S^\dagger u \rangle$. -/
def antilinearAdjoint (S : K →ₗ⋆[ℂ] K) : K →ₗ⋆[ℂ] K :=
  (InnerProductSpace.toDual ℂ K).symm.toLinearMap.comp
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (antilinearPairing S))

/-- Companion inner-product identity $\langle S^\dagger u, v \rangle = \langle S v, u \rangle$. -/
theorem inner_antilinearAdjoint_left (S : K →ₗ⋆[ℂ] K) (u v : K) :
    ⟪antilinearAdjoint S u, v⟫_ℂ = ⟪S v, u⟫_ℂ := by exact InnerProductSpace.toDual_symm_apply

@[simp, grind =]
theorem inner_antilinearAdjoint_right (S : K →ₗ⋆[ℂ] K) (u v : K) :
    ⟪v, antilinearAdjoint S u⟫_ℂ = ⟪u, S v⟫_ℂ := by
  rw [← inner_conj_symm v (antilinearAdjoint S u), inner_antilinearAdjoint_left, inner_conj_symm]

/-- Uniqueness characterization of `antilinearAdjoint`. -/
theorem eq_antilinearAdjoint_iff {S T : K →ₗ⋆[ℂ] K} :
    T = antilinearAdjoint S ↔ ∀ u v : K, ⟪u, S v⟫_ℂ = ⟪v, T u⟫_ℂ :=
  ⟨fun h u v ↦ by rw [h, inner_antilinearAdjoint_right], fun h ↦ LinearMap.ext fun u ↦
    ext_inner_left ℂ fun v ↦ by rw [← h u v, inner_antilinearAdjoint_right]⟩

/-- Taking the anti-linear adjoint is an involution: $(S^\dagger)^\dagger = S$. -/
@[simp]
theorem antilinearAdjoint_antilinearAdjoint (S : K →ₗ⋆[ℂ] K) :
    antilinearAdjoint (antilinearAdjoint S) = S :=
  (eq_antilinearAdjoint_iff.mpr fun u v ↦ inner_antilinearAdjoint_right S v u).symm

/-- The Araki–Tomita–Takesaki **relative modular operator** $\Delta_{\Psi|\Phi; M} = S^\dagger S$.
-/
def relativeModularOperator (M : VonNeumannAlgebra K) (Ψ Φ : K)
    (hcyc : M.IsCyclicVector Ψ) (hsep : M.IsSeparatingVector Ψ) : K →L[ℂ] K :=
  LinearMap.toContinuousLinearMap
    ((antilinearAdjoint (relativeTomitaS M Ψ Φ hcyc hsep)).comp (relativeTomitaS M Ψ Φ hcyc hsep))

theorem relativeModularOperator_def (M : VonNeumannAlgebra K) (Ψ Φ : K)
    (hcyc : M.IsCyclicVector Ψ) (hsep : M.IsSeparatingVector Ψ) :
    relativeModularOperator M Ψ Φ hcyc hsep =
      LinearMap.toContinuousLinearMap ((antilinearAdjoint (relativeTomitaS M Ψ Φ hcyc hsep)).comp
        (relativeTomitaS M Ψ Φ hcyc hsep)) := by rfl

theorem relativeModularOperator_apply (M : VonNeumannAlgebra K) (Ψ Φ : K)
    (hcyc : M.IsCyclicVector Ψ) (hsep : M.IsSeparatingVector Ψ) (v : K) :
    relativeModularOperator M Ψ Φ hcyc hsep v =
      antilinearAdjoint (relativeTomitaS M Ψ Φ hcyc hsep)
        (relativeTomitaS M Ψ Φ hcyc hsep v) := by rfl

/-- Inner-product identity $\langle u, \Delta_{\Psi|\Phi; M} v \rangle =
\langle S_{\Psi|\Phi; M} v, S_{\Psi|\Phi; M} u \rangle$. -/
theorem inner_relativeModularOperator_right (M : VonNeumannAlgebra K) (Ψ Φ : K)
    (hcyc : M.IsCyclicVector Ψ) (hsep : M.IsSeparatingVector Ψ) (u v : K) :
    ⟪u, relativeModularOperator M Ψ Φ hcyc hsep v⟫_ℂ =
      ⟪relativeTomitaS M Ψ Φ hcyc hsep v, relativeTomitaS M Ψ Φ hcyc hsep u⟫_ℂ := by
  rw [relativeModularOperator_apply, inner_antilinearAdjoint_right]

/-- Companion inner-product identity $\langle \Delta_{\Psi|\Phi; M} u, v \rangle =
\langle S_{\Psi|\Phi; M} v, S_{\Psi|\Phi; M} u \rangle$. -/
theorem inner_relativeModularOperator_left (M : VonNeumannAlgebra K) (Ψ Φ : K)
    (hcyc : M.IsCyclicVector Ψ) (hsep : M.IsSeparatingVector Ψ) (u v : K) :
    ⟪relativeModularOperator M Ψ Φ hcyc hsep u, v⟫_ℂ =
      ⟪relativeTomitaS M Ψ Φ hcyc hsep v, relativeTomitaS M Ψ Φ hcyc hsep u⟫_ℂ := by
  rw [← inner_conj_symm (relativeModularOperator M Ψ Φ hcyc hsep u) v,
    inner_relativeModularOperator_right, inner_conj_symm]

/-- Every relative modular operator is positive (`ContinuousLinearMap.IsPositive`). -/
theorem isPositive_relativeModularOperator (M : VonNeumannAlgebra K) (Ψ Φ : K)
    (hcyc : M.IsCyclicVector Ψ) (hsep : M.IsSeparatingVector Ψ) :
    (relativeModularOperator M Ψ Φ hcyc hsep).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]; intro x; rw [inner_relativeModularOperator_left]
  exact ⟨RCLike.conj_eq_iff_re.mp
    (inner_self_conj (𝕜 := ℂ) (x := relativeTomitaS M Ψ Φ hcyc hsep x)), inner_self_nonneg⟩

/-- Every relative modular operator is self-adjoint (`IsSelfAdjoint`). -/
theorem isSelfAdjoint_relativeModularOperator (M : VonNeumannAlgebra K) (Ψ Φ : K)
    (hcyc : M.IsCyclicVector Ψ) (hsep : M.IsSeparatingVector Ψ) :
    IsSelfAdjoint (relativeModularOperator M Ψ Φ hcyc hsep) :=
  (isPositive_relativeModularOperator M Ψ Φ hcyc hsep).isSelfAdjoint

/-- Every relative modular operator is nonnegative in the Loewner order (`0 ≤ Δ`). -/
theorem relativeModularOperator_nonneg (M : VonNeumannAlgebra K) (Ψ Φ : K)
    (hcyc : M.IsCyclicVector Ψ) (hsep : M.IsSeparatingVector Ψ) :
    0 ≤ relativeModularOperator M Ψ Φ hcyc hsep :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_relativeModularOperator M Ψ Φ hcyc hsep)

/-- Equality of finite-dimensional relative modular operators for `M₂ ≤ M₁` when `Ψ` is cyclic
and separating for both `M₁` and `M₂`. -/
theorem relativeModularOperator_eq_of_le {M₁ M₂ : VonNeumannAlgebra K} {Ψ Φ : K}
    (hM : M₂ ≤ M₁) (hcyc₁ : M₁.IsCyclicVector Ψ) (hsep₁ : M₁.IsSeparatingVector Ψ)
    (hcyc₂ : M₂.IsCyclicVector Ψ) (hsep₂ : M₂.IsSeparatingVector Ψ) :
    relativeModularOperator M₁ Ψ Φ hcyc₁ hsep₁ = relativeModularOperator M₂ Ψ Φ hcyc₂ hsep₂ := by
  cases eq_of_le_of_isCyclic_isSeparating hM hsep₁ hcyc₂; rfl

/-- Finite-dimensional subalgebra monotonicity of the relative modular operator for `M₂ ≤ M₁`. -/
theorem relativeModularOperator_le_of_le {M₁ M₂ : VonNeumannAlgebra K} {Ψ Φ : K}
    (hM : M₂ ≤ M₁) (hcyc₁ : M₁.IsCyclicVector Ψ) (hsep₁ : M₁.IsSeparatingVector Ψ)
    (hcyc₂ : M₂.IsCyclicVector Ψ) (hsep₂ : M₂.IsSeparatingVector Ψ) :
    relativeModularOperator M₁ Ψ Φ hcyc₁ hsep₁ ≤ relativeModularOperator M₂ Ψ Φ hcyc₂ hsep₂ :=
  (relativeModularOperator_eq_of_le hM hcyc₁ hsep₁ hcyc₂ hsep₂).le

/-- On a finite-dimensional complex Hilbert space `K`, `(x, y) ∈ relativeTomitaGraph M Ψ Φ` (with
`Ψ` cyclic and separating for `M`) iff `y = relativeTomitaS M Ψ Φ hcyc hsep x`. -/
theorem mem_relativeTomitaGraph_iff_eq_relativeTomitaS {M : VonNeumannAlgebra K} {Ψ Φ : K}
    (hcyc : M.IsCyclicVector Ψ) (hsep : M.IsSeparatingVector Ψ) {x y : K} :
    WithLp.toLp 2 (x, y) ∈ relativeTomitaGraph M Ψ Φ ↔
      y = relativeTomitaS M Ψ Φ hcyc hsep x := by
  let S := relativeTomitaS M Ψ Φ hcyc hsep
  refine ⟨fun hxy ↦ ?_, fun hy ↦ ?_⟩
  · have : Module.Finite ℝ K := Module.Finite.trans ℂ K
    let SR : K →ₗ[ℝ] K :=
      { toFun := S, map_add' := S.map_add, map_smul' := fun r u ↦ by
          rw [← Complex.coe_smul, S.map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]; rfl }
    refine closure_minimal
      (by rintro _ ⟨a, ha, rfl⟩; exact (relativeTomitaS_apply_mem hcyc hsep ha).symm)
      (isClosed_eq (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 K K))
        (SR.continuous_of_finiteDimensional.comp
          (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 K K))))
      (mem_closure_of_mem_relativeTomitaGraph hxy)
  · obtain ⟨a, ha, rfl⟩ := exists_mem_apply_eq_of_isCyclicVector hcyc x
    rw [hy, relativeTomitaS_apply_mem hcyc hsep ha]; exact pair_mem_relativeTomitaGraph ha Ψ Φ

/-- Right-inverse resolvent identity on a finite-dimensional complex Hilbert space:
`(1 + relativeModularOperator M Ψ Φ hcyc hsep) * relativeModularResolvent M Ψ Φ = 1`. -/
theorem one_add_relativeModularOperator_mul_relativeModularResolvent
    (M : VonNeumannAlgebra K) (Ψ Φ : K)
    (hcyc : M.IsCyclicVector Ψ) (hsep : M.IsSeparatingVector Ψ) :
    (1 + relativeModularOperator M Ψ Φ hcyc hsep) * relativeModularResolvent M Ψ Φ = 1 := by
  let R := relativeModularResolvent M Ψ Φ; let Δ := relativeModularOperator M Ψ Φ hcyc hsep
  let S := relativeTomitaS M Ψ Φ hcyc hsep
  let G := relativeTomitaGraph M Ψ Φ; let hG := isClosed_relativeTomitaGraph M Ψ Φ
  ext w; rw [mul_apply_eq_comp, add_apply, one_apply_eq_self, one_apply_eq_self]
  let p := realOrthProj G hG (WithLp.toLp 2 (w, 0))
  have hp2 : p.ofLp.2 = S (R w) :=
    (mem_relativeTomitaGraph_iff_eq_relativeTomitaS hcyc hsep).mp (realOrthProj_mem G hG _)
  have horth : ∀ x : K, (⟪x, w - (R w + Δ (R w))⟫_ℂ).re = 0 := fun x ↦ by
    have h0 := realOrthProj_sub_orth G hG (WithLp.toLp 2 (w, 0))
      ((mem_relativeTomitaGraph_iff_eq_relativeTomitaS hcyc hsep).mpr (rfl : S x = S x))
    change (⟪WithLp.toLp 2 (x, S x), WithLp.toLp 2 (w, 0) - p⟫_ℂ).re = 0 at h0
    rw [WithLp.prod_inner_apply] at h0
    change (⟪x, w - R w⟫_ℂ + ⟪S x, 0 - p.ofLp.2⟫_ℂ).re = 0 at h0
    rw [hp2, zero_sub, inner_neg_right, ← inner_relativeModularOperator_left,
      ← inner_conj_symm (Δ (R w)) x, Complex.add_re, Complex.neg_re, Complex.conj_re] at h0
    rw [sub_add_eq_sub_sub, inner_sub_right, Complex.sub_re]; linarith
  have hself := horth (w - (R w + Δ (R w))); rw [inner_self_eq_norm_sq_to_K] at hself
  have hnorm0 : ‖w - (R w + Δ (R w))‖ ^ 2 = 0 := by simpa [sq, Complex.mul_re] using hself
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))).symm

/-- Left-inverse resolvent identity on a finite-dimensional complex Hilbert space:
`relativeModularResolvent M Ψ Φ * (1 + relativeModularOperator M Ψ Φ hcyc hsep) = 1`. -/
theorem relativeModularResolvent_mul_one_add_relativeModularOperator
    (M : VonNeumannAlgebra K) (Ψ Φ : K)
    (hcyc : M.IsCyclicVector Ψ) (hsep : M.IsSeparatingVector Ψ) :
    relativeModularResolvent M Ψ Φ * (1 + relativeModularOperator M Ψ Φ hcyc hsep) = 1 := by
  let R := relativeModularResolvent M Ψ Φ; let Δ := relativeModularOperator M Ψ Φ hcyc hsep
  let A : K →L[ℂ] K := 1 + Δ
  have hR : A * R = 1 :=
    one_add_relativeModularOperator_mul_relativeModularResolvent M Ψ Φ hcyc hsep
  have hinj : Function.Injective A := fun u₁ u₂ hu ↦ by
    have hre : (⟪u₁ - u₂, A (u₁ - u₂)⟫_ℂ).re = 0 := by
      rw [map_sub, hu, sub_self, inner_zero_right]; rfl
    rw [add_apply, one_apply_eq_self, inner_add_right, Complex.add_re,
      inner_self_eq_norm_sq_to_K] at hre
    have hpos := (ContinuousLinearMap.isPositive_iff_complex _).mp
      (isPositive_relativeModularOperator M Ψ Φ hcyc hsep) (u₁ - u₂)
    have hΔre : 0 ≤ (⟪u₁ - u₂, Δ (u₁ - u₂)⟫_ℂ).re :=
      ((isSelfAdjoint_relativeModularOperator M Ψ Φ hcyc hsep).isSymmetric
        (u₁ - u₂) (u₁ - u₂)) ▸ hpos.2
    have h1 : ‖u₁ - u₂‖ ^ 2 + (⟪u₁ - u₂, Δ (u₁ - u₂)⟫_ℂ).re = 0 := by
      simpa [sq, Complex.mul_re] using hre
    exact sub_eq_zero.mp
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))
  ext v; apply hinj; rw [mul_apply_eq_comp, one_apply_eq_self]
  exact (DFunLike.congr_fun hR (A v)).trans (one_apply_eq_self _)

end FiniteDimensional

/-! ### Strict Resolvent Monotonicity Witness on $\mathbb{C}^2$ -/

/-- Concrete strict-inclusion witness on `EuclideanSpace ℂ (Fin 2)`: for
`VonNeumannAlgebra.diagVonNeumannAlgebra < ⊤` and `Ψ = (1, 1)`, the relative modular resolvents
satisfy `relativeModularResolvent diagVonNeumannAlgebra Ψ Ψ ≤ relativeModularResolvent ⊤ Ψ Ψ` and
`relativeModularResolvent diagVonNeumannAlgebra Ψ Ψ ≠ relativeModularResolvent ⊤ Ψ Ψ`. -/
theorem relativeModularResolvent_strict_mono_witness :
    let Ψ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
    VonNeumannAlgebra.diagVonNeumannAlgebra < (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ∧
    VonNeumannAlgebra.diagVonNeumannAlgebra.IsCyclicVector Ψ ∧
    VonNeumannAlgebra.diagVonNeumannAlgebra.IsSeparatingVector Ψ ∧
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsCyclicVector Ψ ∧
    relativeModularResolvent VonNeumannAlgebra.diagVonNeumannAlgebra Ψ Ψ ≤
      relativeModularResolvent (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) Ψ Ψ ∧
    relativeModularResolvent VonNeumannAlgebra.diagVonNeumannAlgebra Ψ Ψ ≠
      relativeModularResolvent (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) Ψ Ψ := by
  let Ψ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hlt : VonNeumannAlgebra.diagVonNeumannAlgebra <
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
    lt_top_iff_ne_top.mpr fun htop ↦ VonNeumannAlgebra.not_isFactor_diagVonNeumannAlgebra
      (by rw [htop]; exact VonNeumannAlgebra.isFactor_top)
  obtain ⟨hcyc₂, hsep₂⟩ :=
    VonNeumannAlgebra.isCyclicVector_and_isSeparatingVector_diagVonNeumannAlgebra_ones
  refine ⟨hlt, hcyc₂, hsep₂, hcyc₂.mono le_top, relativeModularResolvent_mono le_top Ψ Ψ,
    fun hEq ↦ ?_⟩
  let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let a := (InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin 2))
    (PiLp.single 2 0 (1 : ℂ))).smulRight w
  have haΨ : a Ψ = w := by
    rw [ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply]
    have h1 : ⟪(PiLp.single 2 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)), Ψ⟫_ℂ = 1 := by
      simp [PiLp.inner_apply, Ψ]
    rw [h1, one_smul]
  have hstaraΨ : (star a) Ψ = 0 := by
    refine ext_inner_left ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_zero_right, ContinuousLinearMap.smulRight_apply, inner_smul_left]
    have hwΨ : ⟪w, Ψ⟫_ℂ = 0 := by simp [PiLp.inner_apply, Fin.sum_univ_two, w, Ψ]
    rw [hwΨ, mul_zero]
  have hw_mem : WithLp.toLp 2 (w, (0 : EuclideanSpace ℂ (Fin 2))) ∈ relativeTomitaGraph ⊤ Ψ Ψ :=
    haΨ ▸ hstaraΨ ▸ pair_mem_relativeTomitaGraph VonNeumannAlgebra.mem_top Ψ Ψ
  have hR₁w : relativeModularResolvent ⊤ Ψ Ψ w = w := by
    change (realOrthProj (relativeTomitaGraph ⊤ Ψ Ψ)
      (isClosed_relativeTomitaGraph ⊤ Ψ Ψ) (WithLp.toLp 2 (w, 0))).ofLp.1 = w
    rw [realOrthProj_eq_self (isClosed_relativeTomitaGraph ⊤ Ψ Ψ) hw_mem]
  have hinv := DFunLike.congr_fun (one_add_relativeModularOperator_mul_relativeModularResolvent
    VonNeumannAlgebra.diagVonNeumannAlgebra Ψ Ψ hcyc₂ hsep₂) w
  rw [hEq, mul_apply_eq_comp, hR₁w, add_apply, one_apply_eq_self] at hinv
  have hΔw : relativeModularOperator VonNeumannAlgebra.diagVonNeumannAlgebra Ψ Ψ hcyc₂ hsep₂ w =
      0 := by simpa using hinv
  have hSw0 : relativeTomitaS VonNeumannAlgebra.diagVonNeumannAlgebra Ψ Ψ hcyc₂ hsep₂ w = 0 :=
    inner_self_eq_zero.mp (by rw [← inner_relativeModularOperator_right, hΔw, inner_zero_right])
  have hdΨ : VonNeumannAlgebra.diagTwoStarAlgHom ![1, -1] Ψ = w := by
    ext i; fin_cases i <;> simp [Ψ, w]
  have hmem : VonNeumannAlgebra.diagTwoStarAlgHom ![1, -1] ∈
      VonNeumannAlgebra.diagVonNeumannAlgebra := ⟨![1, -1], rfl⟩
  rw [← hdΨ, relativeTomitaS_apply_mem hcyc₂ hsep₂ hmem, ← map_star] at hSw0
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hSw0
  simp [Ψ] at h0

end Papers.arxiv_2211_13372
