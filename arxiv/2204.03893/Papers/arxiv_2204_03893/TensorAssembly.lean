module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, "On the fast assemblage of
   finite element matrices with application to nonlinear heat transfer problems",
   arXiv:2204.03893, https://arxiv.org/abs/2204.03893, DOI:
   https://doi.org/10.1016/j.amc.2022.127516. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03893.ElementAssembly
public import Papers.arxiv_2204_03893.ElementExamples
public import Papers.arxiv_2204_03893.NonlinearNewton

import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Loop-Free Finite Element Third-Order Tangent Tensor Assembly

Formalization in Lean 4 under standard Lean axioms of global 3-tensor scatter-assembly, tensor-free
mode-2 contraction, local mass and conductivity tangent tensor pullbacks, polynomial quadrature
exactness, loop-free Khatri–Rao and Kronecker block tensor assembly, state-dependent coefficient
sampling `S(u)`, contracted mass tensor matrix assembly, and end-to-end Newton Jacobian exactness on
`(0, 1)^2` from Yannis Voet (*On the fast assemblage of finite element matrices with application to
nonlinear heat transfer problems*, `arXiv:2204.03893v2`, Subsections 5.1–5.2, Section 6.2, and
Section 7).

## Main declarations

- `assembleGlobalTensor`, `contractMode2_assembleGlobalTensor`,
  `contractMode2_assembleGlobalTensor_mulVec`.
- `exactLocalMassTensor`, `globalMassTensor_eq_sum_elem`,
  `globalMassTensor_eq_assembleGlobalTensor`, `quadLocalMassTensor`,
  `quadLocalMassTensor_eq_exactLocalMassTensor_of_poly_exact`, `massTensorQuadBasisMatrix`,
  `alternativeMassTensorCols`, `alternativeMassTensorAssemblage`, `vec3_quadLocalMassTensor`.
- `exactLocalConductivityTensor`, `globalConductivityTensor_eq_sum_elem`,
  `globalConductivityTensor_eq_assembleGlobalTensor`, `quadLocalConductivityTensor`,
  `quadLocalConductivityTensor_eq_exactLocalConductivityTensor_of_poly_exact`,
  `condTensorQuadBasisMatrix`, `alternativeCondTensorCols`, `alternativeCondTensorAssemblage`,
  `vec3_quadLocalConductivityTensor`.
- `nonlinearCoeffSampleMatrix`, `nonlinearCoeffSampleMatrix_eq_coeffSampleMatrix_galerkinFun`,
  `galerkinFun_eq_local_sum`, `contractedMassTensorCols`,
  `assembleGlobal_contractedMassTensorCols_eq`, `lipschitzWith_unitSqP1Basis`,
  `alternativeTangentAssemblage_unitSqP1_eq_coordJacobian`.

## Source correspondence

Corresponds to Y. Voet, *On the fast assemblage of finite element matrices with application to
nonlinear heat transfer problems*, `arXiv:2204.03893v2`, Subsections 5.1 & 5.2, Section 6.2, and
Section 7.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03893

open Function MeasureTheory
open scoped Kronecker Matrix NNReal

/-! ### 1. Global 3-Tensor Scatter-Assembly and Tensor-Free Mode-2 Contraction -/

section AssembleGlobalTensorAlgebra
variable {I loc elem R : Type*} [DecidableEq I] [Fintype elem] [Fintype loc]

/-- Global scatter-assembly of element third-order tensors `L : elem → loc → loc → loc → R`. -/
def assembleGlobalTensor [AddCommMonoid R] (ι : elem → loc → I)
    (L : elem → loc → loc → loc → R) : I → I → I → R := fun i j k ↦
  ∑ e : elem, ∑ p ∈ Finset.univ.filter (ι e · = i),
    ∑ q ∈ Finset.univ.filter (ι e · = j), ∑ r ∈ Finset.univ.filter (ι e · = k), L e p q r

/-- Definitional unfolding of `assembleGlobalTensor`. -/
theorem assembleGlobalTensor_def [AddCommMonoid R] (ι : elem → loc → I)
    (L : elem → loc → loc → loc → R) :
    assembleGlobalTensor ι L = fun i j k ↦ ∑ e : elem,
      ∑ p ∈ Finset.univ.filter (ι e · = i), ∑ q ∈ Finset.univ.filter (ι e · = j),
        ∑ r ∈ Finset.univ.filter (ι e · = k), L e p q r := by rfl

/-- Entrywise evaluation of `assembleGlobalTensor`. -/
@[simp, grind =] theorem assembleGlobalTensor_apply [AddCommMonoid R] (ι : elem → loc → I)
    (L : elem → loc → loc → loc → R) (i j k : I) :
    assembleGlobalTensor ι L i j k = ∑ e : elem,
      ∑ p ∈ Finset.univ.filter (ι e · = i), ∑ q ∈ Finset.univ.filter (ι e · = j),
        ∑ r ∈ Finset.univ.filter (ι e · = k), L e p q r := by rfl

/-- Additivity of `assembleGlobalTensor` in the element tensor family. -/
theorem assembleGlobalTensor_add [AddCommMonoid R] (ι : elem → loc → I)
    (L₁ L₂ : elem → loc → loc → loc → R) :
    assembleGlobalTensor ι (L₁ + L₂) =
      assembleGlobalTensor ι L₁ + assembleGlobalTensor ι L₂ := by
  ext; simp [Finset.sum_add_distrib]

/-- Scalar homogeneity of `assembleGlobalTensor`. -/
theorem assembleGlobalTensor_smul {S : Type*} [AddCommMonoid R] [DistribSMul S R]
    (ι : elem → loc → I) (c : S) (L : elem → loc → loc → loc → R) :
    assembleGlobalTensor ι (c • L) = c • assembleGlobalTensor ι L := by
  ext; simp [Finset.smul_sum]

/-- Mode-1/mode-2 symmetry preservation for `assembleGlobalTensor`. -/
theorem assembleGlobalTensor_symm12 [AddCommMonoid R] (ι : elem → loc → I)
    {L : elem → loc → loc → loc → R} (hL : ∀ e p q r, L e p q r = L e q p r) (i j k : I) :
    assembleGlobalTensor ι L i j k = assembleGlobalTensor ι L j i k := by
  simp only [assembleGlobalTensor_apply]
  exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun r _ ↦ hL e p q r)

/-- Mode-1/mode-3 symmetry preservation for `assembleGlobalTensor`. -/
theorem assembleGlobalTensor_symm13 [AddCommMonoid R] (ι : elem → loc → I)
    {L : elem → loc → loc → loc → R} (hL : ∀ e p q r, L e p q r = L e r q p) (i j k : I) :
    assembleGlobalTensor ι L i j k = assembleGlobalTensor ι L k j i := by
  simp only [assembleGlobalTensor_apply]
  exact Finset.sum_congr rfl fun e _ ↦
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans
      (Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ hL e p q r)))

/-- Mode-2/mode-3 symmetry preservation for `assembleGlobalTensor`. -/
theorem assembleGlobalTensor_symm23 [AddCommMonoid R] (ι : elem → loc → I)
    {L : elem → loc → loc → loc → R} (hL : ∀ e p q r, L e p q r = L e p r q) (i j k : I) :
    assembleGlobalTensor ι L i j k = assembleGlobalTensor ι L i k j := by
  simp only [assembleGlobalTensor_apply]
  exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ hL e p q r)

/-- **Local-to-global mode-2 contraction commutation** (without injectivity of `ι e`). -/
theorem contractMode2_assembleGlobalTensor [Fintype I] [Semiring R] (ι : elem → loc → I)
    (L : elem → loc → loc → loc → R) (v : I → R) :
    contractMode2 (assembleGlobalTensor ι L) v =
      assembleGlobal ι (fun e ↦ contractMode2 (L e) (v ∘ ι e)) := by
  ext i k
  simp only [contractMode2_apply, assembleGlobalTensor_apply, assembleGlobal_apply, Finset.sum_mul,
    Function.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  have hq (j : I) : (∑ q ∈ Finset.univ.filter (ι e · = j), ∑ r ∈ Finset.univ.filter (ι e · = k),
      L e p q r * v j) = ∑ q : loc, if ι e q = j then ∑ r ∈ Finset.univ.filter (ι e · = k),
        L e p q r * v (ι e q) else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun q _ ↦ by by_cases h : ι e q = j <;> simp [h]
  simp_rw [hq]; rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans Finset.sum_comm
  rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]

/-- **Tensor-free and matrix-free mode-2 action** (`arXiv:2204.03893v2`, Sections 6.2 & 7). -/
theorem contractMode2_assembleGlobalTensor_mulVec [Fintype I] [Semiring R] (ι : elem → loc → I)
    (L : elem → loc → loc → loc → R) (v w : I → R) :
    contractMode2 (assembleGlobalTensor ι L) v *ᵥ w =
      ∑ e : elem, (dofRestriction R (ι e))ᵀ *ᵥ (contractMode2 (L e) (v ∘ ι e) *ᵥ (w ∘ ι e)) := by
  rw [contractMode2_assembleGlobalTensor, assembleGlobal_mulVec]

end AssembleGlobalTensorAlgebra

/-! ### 2. Subsection 5.1 — Assemblage of the Mass Tensor -/

section MassTensorHelpers

private lemma setIntegral_eq_sum_elem3 {elem : Type*} [Fintype elem] {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : elem → Set (EuclideanSpace ℝ (Fin d))}
    (hT_meas : ∀ e, MeasurableSet (T e)) (hT_disj : Pairwise (AEDisjoint volume on T))
    (hT_union : (⋃ e, T e) =ᵐ[volume] Ω) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IntegrableOn g Ω) :
    (∫ x in Ω, g x) = ∑ e : elem, ∫ x in T e, g x := by
  rw [setIntegral_congr_set hT_union.symm, integral_iUnion_ae
    (fun e ↦ (hT_meas e).nullMeasurableSet) hT_disj (hg.congr_set_ae hT_union), tsum_fintype]

private lemma sum_filter_eq_or_zero {I loc : Type*} [DecidableEq I] [Fintype loc] {ι_e : loc → I}
    (hι : Injective ι_e) (F : I → ℝ) (h0 : ∀ m ∉ Set.range ι_e, F m = 0) (m : I) :
    F m = ∑ p ∈ Finset.univ.filter (ι_e · = m), F (ι_e p) := by
  by_cases hm : m ∈ Set.range ι_e
  · rcases hm with ⟨p₀, rfl⟩; symm; exact Finset.sum_eq_single p₀
      (fun p hp hne ↦ absurd (hι (Finset.mem_filter.mp hp).2) hne)
      (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, rfl⟩)))
  · rw [h0 m hm, Finset.filter_eq_empty_iff.mpr fun p _ hp ↦ hm ⟨p, hp⟩, Finset.sum_empty]

private lemma integral_eq_assembleGlobalTensor {I loc elem : Type*} [DecidableEq I] [Fintype loc]
    [Fintype elem] {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : elem → Set (EuclideanSpace ℝ (Fin d))} (hT_meas : ∀ e, MeasurableSet (T e))
    (hT_disj : Pairwise (AEDisjoint volume on T)) (hT_union : (⋃ e, T e) =ᵐ[volume] Ω)
    {ι : elem → loc → I} (hι : ∀ e, Injective (ι e))
    {K : I → I → I → EuclideanSpace ℝ (Fin d) → ℝ} (hK_int : ∀ i j k, IntegrableOn (K i j k) Ω)
    (h0i : ∀ e, ∀ i ∉ Set.range (ι e), ∀ j k, ∀ x ∈ T e, K i j k x = 0)
    (h0j : ∀ e, ∀ j ∉ Set.range (ι e), ∀ i k, ∀ x ∈ T e, K i j k x = 0)
    (h0k : ∀ e, ∀ k ∉ Set.range (ι e), ∀ i j, ∀ x ∈ T e, K i j k x = 0) (i j k : I) :
    (∫ x in Ω, K i j k x) = assembleGlobalTensor ι
      (fun e p q r ↦ ∫ x in T e, K (ι e p) (ι e q) (ι e r) x) i j k := by
  rw [setIntegral_eq_sum_elem3 hT_meas hT_disj hT_union (hK_int i j k), assembleGlobalTensor_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [sum_filter_eq_or_zero (hι e) (fun i' ↦ ∫ x in T e, K i' j k x)
    (fun i' hi' ↦ setIntegral_eq_zero_of_forall_eq_zero (h0i e i' hi' j k))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_filter_eq_or_zero (hι e) (fun j' ↦ ∫ x in T e, K (ι e p) j' k x)
    (fun j' hj' ↦ setIntegral_eq_zero_of_forall_eq_zero (h0j e j' hj' (ι e p) k))]
  exact Finset.sum_congr rfl fun q _ ↦ sum_filter_eq_or_zero (hι e)
    (fun k' ↦ ∫ x in T e, K (ι e p) (ι e q) k' x)
    (fun k' hk' ↦ setIntegral_eq_zero_of_forall_eq_zero (h0k e k' hk' (ι e p) (ι e q))) k

end MassTensorHelpers

section ExactMassTensor
variable {I loc elem : Type*} [Fintype I] {d : ℕ} (T : elem → Set (EuclideanSpace ℝ (Fin d)))
  (m' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (ι : elem → loc → I) (u : I → ℝ)

/-- Exact element third-order mass tensor `(𝓜_e)_{p,q,r} = ∫_{T_e} m'(u_h) φ_p φ_q φ_r dx`. -/
noncomputable def exactLocalMassTensor (e : elem) : loc → loc → loc → ℝ :=
  fun p q r ↦ ∫ x in T e, m' (galerkinFun φ u x) * φ (ι e p) x * φ (ι e q) x * φ (ι e r) x

/-- Definitional unfolding of `exactLocalMassTensor`. -/
theorem exactLocalMassTensor_def (e : elem) :
    exactLocalMassTensor T m' φ ι u e = fun p q r ↦
      ∫ x in T e, m' (galerkinFun φ u x) * φ (ι e p) x * φ (ι e q) x * φ (ι e r) x := by rfl

/-- Entrywise evaluation of `exactLocalMassTensor`. -/
@[simp, grind =] theorem exactLocalMassTensor_apply (e : elem) (p q r : loc) :
    exactLocalMassTensor T m' φ ι u e p q r =
      ∫ x in T e, m' (galerkinFun φ u x) * φ (ι e p) x * φ (ι e q) x * φ (ι e r) x := by rfl

/-- Reference-element affine pullback formula for `exactLocalMassTensor`. -/
theorem exactLocalMassTensor_affineElemMap {THat : Set (EuclideanSpace ℝ (Fin d))}
    (hTHat : MeasurableSet THat) (a : elem → EuclideanSpace ℝ (Fin d))
    (B : elem → Matrix (Fin d) (Fin d) ℝ) {e : elem} (hB : (B e).det ≠ 0)
    (hTe : T e = affineElemMap (a e) (B e) '' THat) :
    exactLocalMassTensor T m' φ ι u e = fun p q r ↦ ∫ xHat in THat,
      m' (galerkinFun φ u (affineElemMap (a e) (B e) xHat)) *
        outer3 (fun p' ↦ φ (ι e p') (affineElemMap (a e) (B e) xHat))
          (fun q' ↦ φ (ι e q') (affineElemMap (a e) (B e) xHat))
          (fun r' ↦ φ (ι e r') (affineElemMap (a e) (B e) xHat)) p q r * |(B e).det| := by
  ext p q r; rw [exactLocalMassTensor_apply, hTe, integral_image_affineElemMap (a e) hB hTHat]
  exact setIntegral_congr_fun hTHat fun _ _ ↦ by simp only [smul_eq_mul, outer3_apply]; ring

end ExactMassTensor

/-- Mass-tensor quadrature basis matrix `Q_M = Φ ⊙ Φ ⊙ Φ` (`arXiv:2204.03893v2`,
Subsection 5.1). -/
def massTensorQuadBasisMatrix {loc quad R : Type*} [Mul R] (φHat_q : quad → loc → R) :
    Matrix (loc × (loc × loc)) quad R :=
  khatriRao3 (refBasisEvalMatrix φHat_q) (refBasisEvalMatrix φHat_q) (refBasisEvalMatrix φHat_q)

/-- Definitional unfolding of `massTensorQuadBasisMatrix`. -/
theorem massTensorQuadBasisMatrix_def {loc quad R : Type*} [Mul R] (φHat_q : quad → loc → R) :
    massTensorQuadBasisMatrix φHat_q = khatriRao3 (refBasisEvalMatrix φHat_q)
      (refBasisEvalMatrix φHat_q) (refBasisEvalMatrix φHat_q) := by rfl

/-- Entrywise evaluation of `massTensorQuadBasisMatrix`. -/
@[simp, grind =] theorem massTensorQuadBasisMatrix_apply {loc quad R : Type*} [Mul R]
    (φHat_q : quad → loc → R) (rqp : loc × (loc × loc)) (q : quad) :
    massTensorQuadBasisMatrix φHat_q rqp q =
      φHat_q q rqp.1 * (φHat_q q rqp.2.1 * φHat_q q rqp.2.2) := by
  rw [massTensorQuadBasisMatrix_def, khatriRao3_apply, refBasisEvalMatrix_apply,
    refBasisEvalMatrix_apply, refBasisEvalMatrix_apply]

section QuadMassTensor
variable {loc quad : Type*} [Fintype quad] (w m'_e : quad → ℝ) (φHat_q : quad → loc → ℝ)
  (detB : ℝ)

/-- Numerical quadrature local mass tensor (`arXiv:2204.03893v2`, Subsection 5.1). -/
def quadLocalMassTensor : loc → loc → loc → ℝ :=
  ∑ q : quad, (w q * m'_e q * |detB|) • outer3 (φHat_q q) (φHat_q q) (φHat_q q)

/-- Definitional unfolding of `quadLocalMassTensor`. -/
theorem quadLocalMassTensor_def :
    quadLocalMassTensor w m'_e φHat_q detB =
      ∑ q : quad, (w q * m'_e q * |detB|) • outer3 (φHat_q q) (φHat_q q) (φHat_q q) := by rfl

/-- Entrywise evaluation of `quadLocalMassTensor`. -/
@[simp, grind =] theorem quadLocalMassTensor_apply (p₁ p₂ p₃ : loc) :
    quadLocalMassTensor w m'_e φHat_q detB p₁ p₂ p₃ =
      ∑ q : quad, w q * m'_e q * |detB| * (φHat_q q p₁ * φHat_q q p₂ * φHat_q q p₃) := by
  simp [quadLocalMassTensor, Finset.sum_apply, outer3_apply]

/-- Mode-1/mode-2 symmetry of `quadLocalMassTensor`. -/
theorem quadLocalMassTensor_symm12 (p₁ p₂ p₃ : loc) :
    quadLocalMassTensor w m'_e φHat_q detB p₁ p₂ p₃ =
      quadLocalMassTensor w m'_e φHat_q detB p₂ p₁ p₃ := by
  simp only [quadLocalMassTensor_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Mode-1/mode-3 symmetry of `quadLocalMassTensor`. -/
theorem quadLocalMassTensor_symm13 (p₁ p₂ p₃ : loc) :
    quadLocalMassTensor w m'_e φHat_q detB p₁ p₂ p₃ =
      quadLocalMassTensor w m'_e φHat_q detB p₃ p₂ p₁ := by
  simp only [quadLocalMassTensor_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Mode-2/mode-3 symmetry of `quadLocalMassTensor`. -/
theorem quadLocalMassTensor_symm23 (p₁ p₂ p₃ : loc) :
    quadLocalMassTensor w m'_e φHat_q detB p₁ p₂ p₃ =
      quadLocalMassTensor w m'_e φHat_q detB p₁ p₃ p₂ := by
  simp only [quadLocalMassTensor_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Single-element mass-tensor Khatri–Rao vectorization** (`arXiv:2204.03893v2`,
Subsection 5.1). -/
theorem vec3_quadLocalMassTensor :
    vec3 (quadLocalMassTensor w m'_e φHat_q detB) =
      massTensorQuadBasisMatrix φHat_q *ᵥ fun q ↦ w q * m'_e q * |detB| := by
  have h := vec3_sum_smul_outer3_eq_khatriRao3_mulVec (refBasisEvalMatrix φHat_q)
    (fun q ↦ w q * m'_e q * |detB|)
  simp_rw [col_refBasisEvalMatrix] at h
  rw [quadLocalMassTensor_def, massTensorQuadBasisMatrix_def]; exact h

end QuadMassTensor

section MassMeshPullback

/-- Mesh integral additivity for `globalMassTensor` over an a.e.-disjoint finite mesh. -/
theorem globalMassTensor_eq_sum_elem {I elem : Type*} [Fintype I] [Fintype elem] {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : elem → Set (EuclideanSpace ℝ (Fin d))}
    (hT_meas : ∀ e, MeasurableSet (T e)) (hT_disj : Pairwise (AEDisjoint volume on T))
    (hT_union : (⋃ e, T e) =ᵐ[volume] Ω) {m' : ℝ → ℝ} {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : I → ℝ}
    (hm'_int : ∀ i j k : I, IntegrableOn (fun x ↦ m' (galerkinFun φ u x) * φ i x * φ j x * φ k x) Ω)
    (i j k : I) :
    globalMassTensor Ω m' φ u i j k =
      ∑ e : elem, ∫ x in T e, m' (galerkinFun φ u x) * φ i x * φ j x * φ k x := by
  rw [globalMassTensor_apply]
  exact setIntegral_eq_sum_elem3 hT_meas hT_disj hT_union (hm'_int i j k)

/-- Exact global-to-local 3-tensor scatter-assembly reduction for `globalMassTensor`. -/
theorem globalMassTensor_eq_assembleGlobalTensor {I loc elem : Type*} [DecidableEq I] [Fintype I]
    [Fintype loc] [Fintype elem] {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : elem → Set (EuclideanSpace ℝ (Fin d))} (hT_meas : ∀ e, MeasurableSet (T e))
    (hT_disj : Pairwise (AEDisjoint volume on T)) (hT_union : (⋃ e, T e) =ᵐ[volume] Ω)
    {ι : elem → loc → I} (hι_inj : ∀ e, Injective (ι e))
    {m' : ℝ → ℝ} {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : ∀ e i, i ∉ Set.range (ι e) → ∀ x ∈ T e, φ i x = 0) {u : I → ℝ}
    (hm'_int : ∀ i j k, IntegrableOn (fun x ↦ m' (galerkinFun φ u x) * φ i x * φ j x * φ k x) Ω) :
    globalMassTensor Ω m' φ u = assembleGlobalTensor ι (exactLocalMassTensor T m' φ ι u) := by
  ext i j k; rw [globalMassTensor_apply]
  exact integral_eq_assembleGlobalTensor hT_meas hT_disj hT_union hι_inj hm'_int
    (fun e i' hi' _ _ x hx ↦ by simp [hsupp e i' hi' x hx])
    (fun e j' hj' _ _ x hx ↦ by simp [hsupp e j' hj' x hx])
    (fun e k' hk' _ _ x hx ↦ by simp [hsupp e k' hk' x hx]) i j k

/-- Polynomial quadrature exactness of degree `3 * k` for `quadLocalMassTensor`. -/
theorem quadLocalMassTensor_eq_exactLocalMassTensor_of_poly_exact {I loc elem quad : Type*}
    [Fintype I] [Fintype quad] {d k : ℕ} {THat : Set (EuclideanSpace ℝ (Fin d))}
    (hTHat : MeasurableSet THat) {T : elem → Set (EuclideanSpace ℝ (Fin d))} (m' : ℝ → ℝ)
    {m'₀ : ℝ} {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {ι : elem → loc → I} (u : I → ℝ)
    {a : elem → EuclideanSpace ℝ (Fin d)} {B : elem → Matrix (Fin d) (Fin d) ℝ} {e : elem}
    (hB : (B e).det ≠ 0) (hTe : T e = affineElemMap (a e) (B e) '' THat)
    (hm' : ∀ x ∈ T e, m' (galerkinFun φ u x) = m'₀) {P : loc → MvPolynomial (Fin d) ℝ}
    (hP_deg : ∀ p : loc, (P p).totalDegree ≤ k)
    (hP_eq : ∀ p : loc, ∀ y ∈ THat,
      φ (ι e p) (affineElemMap (a e) (B e) y) = MvPolynomial.eval y.ofLp (P p))
    {w : quad → ℝ} {xHat : quad → EuclideanSpace ℝ (Fin d)} (hxHat : ∀ q : quad, xHat q ∈ THat)
    (hquad : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ 3 * k →
      (∫ y in THat, MvPolynomial.eval y.ofLp Q) =
        ∑ q : quad, w q * MvPolynomial.eval (xHat q).ofLp Q) :
    quadLocalMassTensor w (fun q ↦ m' (galerkinFun φ u (affineElemMap (a e) (B e) (xHat q))))
        (fun q p ↦ φ (ι e p) (affineElemMap (a e) (B e) (xHat q))) (B e).det =
      exactLocalMassTensor T m' φ ι u e := by
  rw [exactLocalMassTensor_affineElemMap T m' φ ι u hTHat a B hB hTe]; ext p₁ p₂ p₃
  let Q : MvPolynomial (Fin d) ℝ := MvPolynomial.C (m'₀ * |(B e).det|) * P p₁ * P p₂ * P p₃
  have hdm {A C : MvPolynomial (Fin d) ℝ} {m n : ℕ} (hA : A.totalDegree ≤ m)
      (hC : C.totalDegree ≤ n) : (A * C).totalDegree ≤ m + n :=
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hA hC)
  have hQ_deg : Q.totalDegree ≤ 3 * k := (hdm (hdm (hdm (MvPolynomial.totalDegree_C _).le
    (hP_deg p₁)) (hP_deg p₂)) (hP_deg p₃)).trans (by omega)
  rw [setIntegral_congr_fun (g := fun y ↦ MvPolynomial.eval y.ofLp Q) hTHat fun y hy ↦ by
      simp only [Q, outer3_apply, hm' _ (by rw [hTe]; exact ⟨y, hy, rfl⟩), hP_eq _ y hy, map_mul,
        MvPolynomial.eval_C]; ring,
    hquad Q hQ_deg, quadLocalMassTensor_apply]
  exact Finset.sum_congr rfl fun q _ ↦ by
    simp only [Q, hm' _ (by rw [hTe]; exact ⟨_, hxHat q, rfl⟩), hP_eq _ _ (hxHat q), map_mul,
      MvPolynomial.eval_C]; ring

end MassMeshPullback

section AlternativeMassTensor

/-- Stacked vectorized element mass tensors `V_M = Q_M Λ_m'` (`arXiv:2204.03893v2`,
Subsection 5.1). -/
noncomputable def alternativeMassTensorCols {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m' : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) : Matrix (loc × (loc × loc)) elem ℝ :=
  massTensorQuadBasisMatrix φHat_q * quadWeightMatrix S_m' w (elemAbsDetVec B)

/-- Definitional unfolding of `alternativeMassTensorCols`. -/
theorem alternativeMassTensorCols_def {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m' : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    alternativeMassTensorCols w φHat_q S_m' B =
      massTensorQuadBasisMatrix φHat_q * quadWeightMatrix S_m' w (elemAbsDetVec B) := by rfl

/-- Loop-free Khatri–Rao assemblage of the global third-order mass tensor. -/
noncomputable def alternativeMassTensorAssemblage {I loc elem quad : Type*} [DecidableEq I]
    [Fintype elem] [Fintype loc] [Fintype quad] {d : ℕ} (ι : elem → loc → I)
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m' : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) : I → I → I → ℝ :=
  assembleGlobalTensor ι fun e ↦
    (vec3LinearEquiv ℝ loc loc loc).symm ((alternativeMassTensorCols w φHat_q S_m' B).col e)

/-- Definitional unfolding of `alternativeMassTensorAssemblage`. -/
theorem alternativeMassTensorAssemblage_def {I loc elem quad : Type*} [DecidableEq I]
    [Fintype elem] [Fintype loc] [Fintype quad] {d : ℕ} (ι : elem → loc → I)
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m' : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    alternativeMassTensorAssemblage ι w φHat_q S_m' B = assembleGlobalTensor ι fun e ↦
      (vec3LinearEquiv ℝ loc loc loc).symm
        ((alternativeMassTensorCols w φHat_q S_m' B).col e) := by rfl

/-- **Multi-element loop-free mass-tensor formation** (`arXiv:2204.03893v2`, Subsection 5.1). -/
theorem alternativeMassTensorCols_eq_colStack {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m' : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    alternativeMassTensorCols w φHat_q S_m' B =
      colStack fun e ↦ vec3 (quadLocalMassTensor w (fun q ↦ S_m' q e) φHat_q (B e).det) := by
  rw [alternativeMassTensorCols_def, massTensorQuadBasisMatrix_def,
    ← colStack_vec3_sum_smul_outer3, colStack_ext_iff]
  intro e; rw [quadLocalMassTensor_def]; congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [col_refBasisEvalMatrix, quadWeightMatrix_apply, elemAbsDetVec_apply]; congr 1; ring

/-- Column `e` of `alternativeMassTensorCols` equals `vec3 (quadLocalMassTensor ...)`. -/
theorem col_alternativeMassTensorCols_eq_vec3_quadLocalMassTensor {loc quad elem : Type*}
    [Fintype quad] {d : ℕ} (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m' : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) (e : elem) :
    (alternativeMassTensorCols w φHat_q S_m' B).col e =
      vec3 (quadLocalMassTensor w (fun q ↦ S_m' q e) φHat_q (B e).det) := by
  rw [alternativeMassTensorCols_eq_colStack, col_colStack]

/-- Reduction of `alternativeMassTensorAssemblage` to `assembleGlobalTensor` of
`quadLocalMassTensor`. -/
theorem alternativeMassTensorAssemblage_eq_assembleGlobalTensor {I loc elem quad : Type*}
    [DecidableEq I] [Fintype elem] [Fintype loc] [Fintype quad] {d : ℕ} (ι : elem → loc → I)
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m' : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    alternativeMassTensorAssemblage ι w φHat_q S_m' B = assembleGlobalTensor ι
      fun e ↦ quadLocalMassTensor w (fun q ↦ S_m' q e) φHat_q (B e).det := by
  rw [alternativeMassTensorAssemblage_def]
  simp_rw [col_alternativeMassTensorCols_eq_vec3_quadLocalMassTensor, vec3LinearEquiv_symm_vec3]

end AlternativeMassTensor

/-! ### 3. Subsection 5.2 — Assemblage of the Conductivity Tensor -/

section ExactConductivityTensor
variable {I loc elem : Type*} [Fintype I] {d : ℕ} (T : elem → Set (EuclideanSpace ℝ (Fin d)))
  (c' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (ι : elem → loc → I) (u : I → ℝ)

/-- Exact element third-order conductivity tensor `(𝓒_e)_{p,q,r}`. -/
noncomputable def exactLocalConductivityTensor (e : elem) : loc → loc → loc → ℝ := fun p q r ↦
  ∫ x in T e, c' (galerkinFun φ u x) * (basisJacobian (fun p' ↦ φ (ι e p')) x *
    (basisJacobian (fun p' ↦ φ (ι e p')) x)ᵀ) p q * φ (ι e r) x

/-- Definitional unfolding of `exactLocalConductivityTensor`. -/
theorem exactLocalConductivityTensor_def (e : elem) :
    exactLocalConductivityTensor T c' φ ι u e = fun p q r ↦ ∫ x in T e,
      c' (galerkinFun φ u x) * (basisJacobian (fun p' ↦ φ (ι e p')) x *
        (basisJacobian (fun p' ↦ φ (ι e p')) x)ᵀ) p q * φ (ι e r) x := by rfl

/-- Entrywise evaluation of `exactLocalConductivityTensor`. -/
@[simp, grind =] theorem exactLocalConductivityTensor_apply (e : elem) (p q r : loc) :
    exactLocalConductivityTensor T c' φ ι u e p q r = ∫ x in T e, c' (galerkinFun φ u x) *
      (basisJacobian (fun p' ↦ φ (ι e p')) x * (basisJacobian (fun p' ↦ φ (ι e p')) x)ᵀ) p q *
        φ (ι e r) x := by rfl

/-- Gradient inner-product representation of `exactLocalConductivityTensor`. -/
theorem exactLocalConductivityTensor_apply_eq_inner (e : elem) (p q r : loc) :
    exactLocalConductivityTensor T c' φ ι u e p q r = ∫ x in T e, c' (galerkinFun φ u x) *
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _
        (gradient (φ (ι e p)) x) (gradient (φ (ι e q)) x) * φ (ι e r) x := by
  simp only [exactLocalConductivityTensor_apply, basisJacobian_mul_transpose_apply_symm]

/-- Reference-element affine pullback formula for `exactLocalConductivityTensor`. -/
theorem exactLocalConductivityTensor_affineElemMap {THat : Set (EuclideanSpace ℝ (Fin d))}
    (hTHat : MeasurableSet THat) (a : elem → EuclideanSpace ℝ (Fin d))
    (B : elem → Matrix (Fin d) (Fin d) ℝ) {e : elem} (hB : (B e).det ≠ 0)
    (hTe : T e = affineElemMap (a e) (B e) '' THat)
    (hdiff : ∀ p : loc, ∀ x ∈ T e, DifferentiableAt ℝ (φ (ι e p)) x) :
    exactLocalConductivityTensor T c' φ ι u e = fun p q r ↦ ∫ xHat in THat,
      c' (galerkinFun φ u (affineElemMap (a e) (B e) xHat)) *
        matVecOuter (basisJacobian (fun p' ↦ φ (ι e p') ∘ affineElemMap (a e) (B e)) xHat *
          elemMetricMatrix (B e) *
          (basisJacobian (fun p' ↦ φ (ι e p') ∘ affineElemMap (a e) (B e)) xHat)ᵀ)
          (fun r' ↦ φ (ι e r') (affineElemMap (a e) (B e) xHat)) p q r * |(B e).det| := by
  ext p q r
  rw [exactLocalConductivityTensor_apply, hTe, integral_image_affineElemMap (a e) hB hTHat]
  refine setIntegral_congr_fun hTHat fun xHat hxHat ↦ ?_
  rw [basisJacobian_affineElemMap_eq_mul_inv (ψ := fun p' ↦ φ (ι e p')) (a e) hB xHat
    (fun p' ↦ hdiff p' _ (by rw [hTe]; exact ⟨xHat, hxHat, rfl⟩)), Matrix.transpose_mul,
    elemMetricMatrix_eq_inv_mul_inv_transpose hB]
  simp only [Matrix.mul_assoc, smul_eq_mul, matVecOuter_apply]; ring

end ExactConductivityTensor

/-- Conductivity-tensor quadrature basis matrix `Q_C = [φ̂_q ⊗ J_q ⊗ J_q]_q`
(`arXiv:2204.03893v2`, Subsection 5.2). -/
def condTensorQuadBasisMatrix {loc quad dim R : Type*} [Mul R] (φHat_q : quad → loc → R)
    (J_q : quad → Matrix loc dim R) : Matrix (loc × (loc × loc)) (quad × (dim × dim)) R :=
  blockRow fun q ↦ vecKroneckerMat (φHat_q q) (J_q q ⊗ₖ J_q q)

/-- Definitional unfolding of `condTensorQuadBasisMatrix`. -/
theorem condTensorQuadBasisMatrix_def {loc quad dim R : Type*} [Mul R] (φHat_q : quad → loc → R)
    (J_q : quad → Matrix loc dim R) :
    condTensorQuadBasisMatrix φHat_q J_q =
      blockRow fun q ↦ vecKroneckerMat (φHat_q q) (J_q q ⊗ₖ J_q q) := by rfl

/-- Entrywise evaluation of `condTensorQuadBasisMatrix`. -/
@[simp, grind =] theorem condTensorQuadBasisMatrix_apply {loc quad dim R : Type*} [Mul R]
    (φHat_q : quad → loc → R) (J_q : quad → Matrix loc dim R) (rqp : loc × (loc × loc))
    (qst : quad × (dim × dim)) :
    condTensorQuadBasisMatrix φHat_q J_q rqp qst =
      φHat_q qst.1 rqp.1 * (J_q qst.1 rqp.2.1 qst.2.1 * J_q qst.1 rqp.2.2 qst.2.2) := by
  rw [condTensorQuadBasisMatrix_def, blockRow_apply, vecKroneckerMat_apply,
    Matrix.kroneckerMap_apply]

section QuadConductivityTensor
variable {loc quad : Type*} [Fintype quad] {d : ℕ} (w c'_e : quad → ℝ)
  (φHat_q : quad → loc → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ)
  (B_e : Matrix (Fin d) (Fin d) ℝ)

/-- Numerical quadrature local conductivity tensor `𝓒_e` (`arXiv:2204.03893v2`,
Subsection 5.2). -/
noncomputable def quadLocalConductivityTensor : loc → loc → loc → ℝ := ∑ q : quad,
  (w q * c'_e q * |B_e.det|) • matVecOuter (J_q q * elemMetricMatrix B_e * (J_q q)ᵀ) (φHat_q q)

/-- Definitional unfolding of `quadLocalConductivityTensor`. -/
theorem quadLocalConductivityTensor_def :
    quadLocalConductivityTensor w c'_e φHat_q J_q B_e = ∑ q : quad,
      (w q * c'_e q * |B_e.det|) •
        matVecOuter (J_q q * elemMetricMatrix B_e * (J_q q)ᵀ) (φHat_q q) := by rfl

/-- Entrywise evaluation of `quadLocalConductivityTensor`. -/
@[simp, grind =] theorem quadLocalConductivityTensor_apply (p₁ p₂ p₃ : loc) :
    quadLocalConductivityTensor w c'_e φHat_q J_q B_e p₁ p₂ p₃ = ∑ q : quad,
      w q * c'_e q * |B_e.det| * ((J_q q * elemMetricMatrix B_e * (J_q q)ᵀ) p₁ p₂ * φHat_q q p₃) :=
  by simp [quadLocalConductivityTensor, Finset.sum_apply, matVecOuter_apply]

/-- Partial symmetry of `quadLocalConductivityTensor` in modes 1 and 2. -/
theorem quadLocalConductivityTensor_symm12 (p₁ p₂ p₃ : loc) :
    quadLocalConductivityTensor w c'_e φHat_q J_q B_e p₁ p₂ p₃ =
      quadLocalConductivityTensor w c'_e φHat_q J_q B_e p₂ p₁ p₃ := by
  simp only [quadLocalConductivityTensor_apply]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hA : (J_q q * elemMetricMatrix B_e * (J_q q)ᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (elemMetricMatrix_isSymm B_e).eq, Matrix.mul_assoc]
  rw [hA.apply p₁ p₂]

open PaperLib in
/-- **Single-element conductivity-tensor vectorization** (`arXiv:2204.03893v2`,
Subsection 5.2). -/
theorem vec3_quadLocalConductivityTensor :
    vec3 (quadLocalConductivityTensor w c'_e φHat_q J_q B_e) =
      condTensorQuadBasisMatrix φHat_q J_q *ᵥ
        Matrix.kroneckerVec (fun q ↦ w q * c'_e q * |B_e.det|) (elemMetricMatrix B_e).vec := by
  have h := vec3_sum_smul_matVecOuter_eq_blockRow_mulVec J_q (refBasisEvalMatrix φHat_q)
    (elemMetricMatrix B_e) (fun q ↦ w q * c'_e q * |B_e.det|)
  simp_rw [col_refBasisEvalMatrix] at h
  rw [quadLocalConductivityTensor_def, condTensorQuadBasisMatrix_def]; exact h

end QuadConductivityTensor

section CondMeshPullback

/-- Mesh integral additivity for `globalConductivityTensor` over an a.e.-disjoint finite mesh. -/
theorem globalConductivityTensor_eq_sum_elem {I elem : Type*} [Fintype I] [Fintype elem] {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : elem → Set (EuclideanSpace ℝ (Fin d))}
    (hT_meas : ∀ e, MeasurableSet (T e)) (hT_disj : Pairwise (AEDisjoint volume on T))
    (hT_union : (⋃ e, T e) =ᵐ[volume] Ω) {c' : ℝ → ℝ} {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : I → ℝ} (hc'_int : ∀ i j k : I, IntegrableOn (fun x ↦ c' (galerkinFun φ u x) *
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ i) x) (gradient (φ j) x) * φ k x) Ω)
    (i j k : I) :
    globalConductivityTensor Ω c' φ u i j k = ∑ e : elem, ∫ x in T e, c' (galerkinFun φ u x) *
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ i) x) (gradient (φ j) x) * φ k x := by
  rw [globalConductivityTensor_apply]
  exact setIntegral_eq_sum_elem3 hT_meas hT_disj hT_union (hc'_int i j k)

/-- Exact global-to-local 3-tensor scatter-assembly reduction for `globalConductivityTensor`. -/
theorem globalConductivityTensor_eq_assembleGlobalTensor {I loc elem : Type*} [DecidableEq I]
    [Fintype I] [Fintype loc] [Fintype elem] {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : elem → Set (EuclideanSpace ℝ (Fin d))} (hT_meas : ∀ e, MeasurableSet (T e))
    (hT_disj : Pairwise (AEDisjoint volume on T)) (hT_union : (⋃ e, T e) =ᵐ[volume] Ω)
    {ι : elem → loc → I} (hι_inj : ∀ e, Injective (ι e)) {c' : ℝ → ℝ}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : ∀ e i, i ∉ Set.range (ι e) → ∀ x ∈ T e, φ i x = 0)
    (hsupp_grad : ∀ e i, i ∉ Set.range (ι e) → ∀ x ∈ T e, gradient (φ i) x = 0) {u : I → ℝ}
    (hc'_int : ∀ i j k : I, IntegrableOn (fun x ↦ c' (galerkinFun φ u x) *
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ i) x) (gradient (φ j) x) * φ k x) Ω) :
    globalConductivityTensor Ω c' φ u =
      assembleGlobalTensor ι (exactLocalConductivityTensor T c' φ ι u) := by
  ext i j k; rw [globalConductivityTensor_apply]
  refine (integral_eq_assembleGlobalTensor hT_meas hT_disj hT_union hι_inj hc'_int
    (fun e i' hi' _ _ x hx ↦ by simp [hsupp_grad e i' hi' x hx])
    (fun e j' hj' _ _ x hx ↦ by simp [hsupp_grad e j' hj' x hx])
    (fun e k' hk' _ _ x hx ↦ by simp [hsupp e k' hk' x hx]) i j k).trans ?_
  simp_rw [← exactLocalConductivityTensor_apply_eq_inner]

/-- Polynomial quadrature exactness of degree `2 * (k - 1) + k` for conductivity tensor. -/
theorem quadLocalConductivityTensor_eq_exactLocalConductivityTensor_of_poly_exact
    {I loc elem quad : Type*} [Fintype I] [Fintype quad] {d k : ℕ} (hk : 1 ≤ k)
    {THat : Set (EuclideanSpace ℝ (Fin d))} (hTHat : IsOpen THat)
    {T : elem → Set (EuclideanSpace ℝ (Fin d))} (c' : ℝ → ℝ) {c'₀ : ℝ}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {ι : elem → loc → I} (u : I → ℝ)
    {a : elem → EuclideanSpace ℝ (Fin d)} {B : elem → Matrix (Fin d) (Fin d) ℝ} {e : elem}
    (hB : (B e).det ≠ 0) (hTe : T e = affineElemMap (a e) (B e) '' THat)
    (hc' : ∀ x ∈ T e, c' (galerkinFun φ u x) = c'₀) {P : loc → MvPolynomial (Fin d) ℝ}
    (hP_deg : ∀ p : loc, (P p).totalDegree ≤ k)
    (hP_eq : ∀ p : loc, ∀ y ∈ THat,
      φ (ι e p) (affineElemMap (a e) (B e) y) = MvPolynomial.eval y.ofLp (P p))
    {w : quad → ℝ} {xHat : quad → EuclideanSpace ℝ (Fin d)} (hxHat : ∀ q : quad, xHat q ∈ THat)
    (hquad : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ 2 * (k - 1) + k →
      (∫ y in THat, MvPolynomial.eval y.ofLp Q) =
        ∑ q : quad, w q * MvPolynomial.eval (xHat q).ofLp Q) :
    quadLocalConductivityTensor w
        (fun q ↦ c' (galerkinFun φ u (affineElemMap (a e) (B e) (xHat q))))
        (fun q p ↦ φ (ι e p) (affineElemMap (a e) (B e) (xHat q)))
        (fun q ↦ basisJacobian (fun p ↦ φ (ι e p) ∘ affineElemMap (a e) (B e)) (xHat q)) (B e) =
      exactLocalConductivityTensor T c' φ ι u e := by
  let invMap := affineElemMap (-WithLp.toLp 2 ((B e)⁻¹ *ᵥ (a e).ofLp)) (B e)⁻¹
  have hinv (y : EuclideanSpace ℝ (Fin d)) : invMap (affineElemMap (a e) (B e) y) = y := by
    have hmul : (B e)⁻¹ *ᵥ (affineElemMap (a e) (B e) y).ofLp = (B e)⁻¹ *ᵥ (a e).ofLp + y.ofLp := by
      rw [affineElemMap_def, WithLp.ofLp_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul (B e) (isUnit_iff_ne_zero.mpr hB), Matrix.one_mulVec]
    ext r; have hr := congrFun hmul r; simp only [Pi.add_apply] at hr
    simp only [invMap, affineElemMap_apply, PiLp.neg_apply]; linarith
  have hdiff (p : loc) (x) (hx : x ∈ T e) : DifferentiableAt ℝ (φ (ι e p)) x := by
    have hev : φ (ι e p) =ᶠ[nhds x] ((fun y ↦ MvPolynomial.eval y.ofLp (P p)) ∘ invMap) :=
      Filter.eventuallyEq_of_mem ((isOpen_image_affineElemMap (a e) hB hTHat).mem_nhds
        (by rw [← hTe]; exact hx)) fun _ ⟨y, hy, hz⟩ ↦ by subst hz; simp [hinv y, hP_eq p y hy]
    exact ((hasFDerivAt_mvPolynomial_eval (P p) _).1.comp x
      (hasFDerivAt_affineElemMap _ (B e)⁻¹ x).differentiableAt).congr_of_eventuallyEq hev
  rw [exactLocalConductivityTensor_affineElemMap T c' φ ι u hTHat.measurableSet a B hB hTe hdiff]
  ext p₁ p₂ p₃; obtain ⟨Q₀, hQ₀_deg, hQ₀_eq⟩ := exists_mvPolynomial_condIntegrand hk hTHat
    (φHat := fun p ↦ φ (ι e p) ∘ affineElemMap (a e) (B e)) hP_deg hP_eq c'₀ (B e) p₁ p₂
  let Q := Q₀ * P p₃; have hQ_deg : Q.totalDegree ≤ 2 * (k - 1) + k :=
    (MvPolynomial.totalDegree_mul Q₀ (P p₃)).trans (Nat.add_le_add hQ₀_deg (hP_deg p₃))
  rw [setIntegral_congr_fun (g := fun y ↦ MvPolynomial.eval y.ofLp Q) hTHat.measurableSet
      fun y hy ↦ by
        simp only [Q, matVecOuter_apply, hc' _ (by rw [hTe]; exact ⟨y, hy, rfl⟩), map_mul,
          ← hQ₀_eq y hy, ← hP_eq p₃ y hy]; ring, hquad Q hQ_deg, quadLocalConductivityTensor_apply]
  exact Finset.sum_congr rfl fun q _ ↦ by
    simp only [Q, hc' _ (by rw [hTe]; exact ⟨_, hxHat q, rfl⟩), map_mul, ← hQ₀_eq _ (hxHat q),
      ← hP_eq p₃ _ (hxHat q)]; ring

end CondMeshPullback

section AlternativeConductivityTensor

/-- Stacked vectorized element conductivity tensors `V_C = Q_C (Λ_c' ⊙ W)` (`arXiv:2204.03893v2`,
Subsection 5.2). -/
noncomputable def alternativeCondTensorCols {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ)
    (S_c' : Matrix quad elem ℝ) (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (loc × (loc × loc)) elem ℝ :=
  condTensorQuadBasisMatrix φHat_q J_q *
    ((quadWeightMatrix S_c' w (elemAbsDetVec B)).khatriRao (elemMetricStack B))

/-- Definitional unfolding of `alternativeCondTensorCols`. -/
theorem alternativeCondTensorCols_def {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ)
    (S_c' : Matrix quad elem ℝ) (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    alternativeCondTensorCols w φHat_q J_q S_c' B =
      condTensorQuadBasisMatrix φHat_q J_q *
        ((quadWeightMatrix S_c' w (elemAbsDetVec B)).khatriRao (elemMetricStack B)) := by rfl

/-- Loop-free Khatri–Rao assemblage of the global third-order conductivity tensor. -/
noncomputable def alternativeCondTensorAssemblage {I loc elem quad : Type*} [DecidableEq I]
    [Fintype elem] [Fintype loc] [Fintype quad] {d : ℕ} (ι : elem → loc → I)
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ)
    (S_c' : Matrix quad elem ℝ) (B : elem → Matrix (Fin d) (Fin d) ℝ) : I → I → I → ℝ :=
  assembleGlobalTensor ι fun e ↦
    (vec3LinearEquiv ℝ loc loc loc).symm ((alternativeCondTensorCols w φHat_q J_q S_c' B).col e)

/-- Definitional unfolding of `alternativeCondTensorAssemblage`. -/
theorem alternativeCondTensorAssemblage_def {I loc elem quad : Type*} [DecidableEq I]
    [Fintype elem] [Fintype loc] [Fintype quad] {d : ℕ} (ι : elem → loc → I)
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ)
    (S_c' : Matrix quad elem ℝ) (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    alternativeCondTensorAssemblage ι w φHat_q J_q S_c' B = assembleGlobalTensor ι fun e ↦
      (vec3LinearEquiv ℝ loc loc loc).symm
        ((alternativeCondTensorCols w φHat_q J_q S_c' B).col e) := by rfl

/-- **Multi-element loop-free conductivity-tensor formation** (`arXiv:2204.03893v2`,
Subsection 5.2). -/
theorem alternativeCondTensorCols_eq_colStack {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ)
    (S_c' : Matrix quad elem ℝ) (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    alternativeCondTensorCols w φHat_q J_q S_c' B =
      colStack fun e ↦ vec3 (quadLocalConductivityTensor w (fun q ↦ S_c' q e) φHat_q J_q (B e)) :=
  by
  have hB := colStack_vec3_sum_smul_matVecOuter J_q (refBasisEvalMatrix φHat_q)
    (fun e ↦ elemMetricMatrix (B e)) (quadWeightMatrix S_c' w (elemAbsDetVec B))
  simp_rw [col_refBasisEvalMatrix] at hB
  rw [alternativeCondTensorCols_def, condTensorQuadBasisMatrix_def, elemMetricStack_def, ← hB,
    colStack_ext_iff]
  intro e; rw [quadLocalConductivityTensor_def]; congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [quadWeightMatrix_apply, elemAbsDetVec_apply]; congr 1; ring

/-- Column `e` of `alternativeCondTensorCols` equals `vec3 (quadLocalConductivityTensor ...)`. -/
theorem col_alternativeCondTensorCols_eq_vec3_quadLocalConductivityTensor {loc quad elem : Type*}
    [Fintype quad] {d : ℕ} (w : quad → ℝ) (φHat_q : quad → loc → ℝ)
    (J_q : quad → Matrix loc (Fin d) ℝ) (S_c' : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) (e : elem) :
    (alternativeCondTensorCols w φHat_q J_q S_c' B).col e =
      vec3 (quadLocalConductivityTensor w (fun q ↦ S_c' q e) φHat_q J_q (B e)) := by
  rw [alternativeCondTensorCols_eq_colStack, col_colStack]

/-- Reduction of `alternativeCondTensorAssemblage` to `assembleGlobalTensor` of
`quadLocalConductivityTensor`. -/
theorem alternativeCondTensorAssemblage_eq_assembleGlobalTensor {I loc elem quad : Type*}
    [DecidableEq I] [Fintype elem] [Fintype loc] [Fintype quad] {d : ℕ} (ι : elem → loc → I)
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ)
    (S_c' : Matrix quad elem ℝ) (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    alternativeCondTensorAssemblage ι w φHat_q J_q S_c' B = assembleGlobalTensor ι
      fun e ↦ quadLocalConductivityTensor w (fun q ↦ S_c' q e) φHat_q J_q (B e) := by
  rw [alternativeCondTensorAssemblage_def]
  simp_rw [col_alternativeCondTensorCols_eq_vec3_quadLocalConductivityTensor,
    vec3LinearEquiv_symm_vec3]

end AlternativeConductivityTensor

/-! ### 4. State-Dependent Sampling, Contracted Mass Tensor, and End-to-End Newton Assembly -/

/-- State-dependent quadrature coefficient evaluation matrix `S_{q,e}(u)` (`arXiv:2204.03893v2`,
Section 5.2). -/
def nonlinearCoeffSampleMatrix {I loc elem quad : Type*} [Fintype loc] (coeff : ℝ → ℝ)
    (u : I → ℝ) (ι : elem → loc → I) (φHat_q : quad → loc → ℝ) : Matrix quad elem ℝ :=
  Matrix.of fun q e ↦ coeff (∑ p : loc, u (ι e p) * φHat_q q p)

/-- Definitional unfolding of `nonlinearCoeffSampleMatrix`. -/
theorem nonlinearCoeffSampleMatrix_def {I loc elem quad : Type*} [Fintype loc] (coeff : ℝ → ℝ)
    (u : I → ℝ) (ι : elem → loc → I) (φHat_q : quad → loc → ℝ) :
    nonlinearCoeffSampleMatrix coeff u ι φHat_q =
      Matrix.of fun q e ↦ coeff (∑ p : loc, u (ι e p) * φHat_q q p) := by rfl

/-- Entrywise evaluation of `nonlinearCoeffSampleMatrix`. -/
@[simp, grind =] theorem nonlinearCoeffSampleMatrix_apply {I loc elem quad : Type*} [Fintype loc]
    (coeff : ℝ → ℝ) (u : I → ℝ) (ι : elem → loc → I) (φHat_q : quad → loc → ℝ) (q : quad)
    (e : elem) :
    nonlinearCoeffSampleMatrix coeff u ι φHat_q q e =
      coeff (∑ p : loc, u (ι e p) * φHat_q q p) := by rfl

/-- Restriction of a Galerkin expansion `galerkinFun φ u` to an element `T e` using compact
element support. -/
theorem galerkinFun_eq_local_sum {I loc elem X : Type*} [Fintype I] [Fintype loc]
    {T : elem → Set X} {ι : elem → loc → I} (hι_inj : ∀ e, Injective (ι e)) {φ : I → X → ℝ}
    (hsupp : ∀ e i, i ∉ Set.range (ι e) → ∀ x ∈ T e, φ i x = 0) (u : I → ℝ) {e : elem} {x : X}
    (hx : x ∈ T e) : galerkinFun φ u x = ∑ p : loc, u (ι e p) * φ (ι e p) x := by
  classical
  rw [galerkinFun_apply,
    ← Finset.sum_image (f := fun i ↦ u i * φ i x) (g := ι e) (fun _ _ _ _ h ↦ hι_inj e h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
  rw [hsupp e i (fun ⟨p, hp⟩ ↦ hi (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩)) x hx, mul_zero]

/-- **Decoupling of state dependence into `S(u)`** (`arXiv:2204.03893v2`, Section 5.2). -/
theorem nonlinearCoeffSampleMatrix_eq_coeffSampleMatrix_galerkinFun {I loc elem quad : Type*}
    [Fintype I] [Fintype loc] {d : ℕ} {THat : Set (EuclideanSpace ℝ (Fin d))}
    {T : elem → Set (EuclideanSpace ℝ (Fin d))} {a : elem → EuclideanSpace ℝ (Fin d)}
    {B : elem → Matrix (Fin d) (Fin d) ℝ} (hTe : ∀ e, T e = affineElemMap (a e) (B e) '' THat)
    {ι : elem → loc → I} (hι_inj : ∀ e, Injective (ι e)) {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : ∀ e i, i ∉ Set.range (ι e) → ∀ x ∈ T e, φ i x = 0)
    {φHat : loc → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφHat_pull : ∀ e p, ∀ y ∈ THat, φ (ι e p) (affineElemMap (a e) (B e) y) = φHat p y)
    {xHat : quad → EuclideanSpace ℝ (Fin d)} (hxHat : ∀ q : quad, xHat q ∈ THat) (coeff : ℝ → ℝ)
    (u : I → ℝ) :
    nonlinearCoeffSampleMatrix coeff u ι (fun q p ↦ φHat p (xHat q)) =
      coeffSampleMatrix (fun x ↦ coeff (galerkinFun φ u x)) a B xHat := by
  ext q e; rw [nonlinearCoeffSampleMatrix_apply, coeffSampleMatrix_apply,
    galerkinFun_eq_local_sum hι_inj hsupp u (by rw [hTe e]; exact ⟨xHat q, hxHat q, rfl⟩)]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ by rw [hφHat_pull e p (xHat q) (hxHat q)]

section ContractedMassTensor

/-- Stacked vectorized element matrices for `𝓜 ∘₂ v` (`arXiv:2204.03893v2`, Section 7). -/
noncomputable def contractedMassTensorCols {I loc elem quad : Type*} [Fintype loc] [Fintype quad]
    {d : ℕ} (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m' : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) (ι : elem → loc → I) (v : I → ℝ) :
    Matrix (loc × loc) elem ℝ :=
  massQuadBasisMatrix φHat_q *
    (quadWeightMatrix S_m' w (elemAbsDetVec B) ⊙ Matrix.of fun q e ↦ φHat_q q ⬝ᵥ (v ∘ ι e))

/-- Definitional unfolding of `contractedMassTensorCols`. -/
theorem contractedMassTensorCols_def {I loc elem quad : Type*} [Fintype loc] [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m' : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) (ι : elem → loc → I) (v : I → ℝ) :
    contractedMassTensorCols w φHat_q S_m' B ι v = massQuadBasisMatrix φHat_q *
      (quadWeightMatrix S_m' w (elemAbsDetVec B) ⊙ Matrix.of fun q e ↦ φHat_q q ⬝ᵥ (v ∘ ι e)) :=
  by rfl

/-- **Decoupled matrix formation for `𝓜 ∘₂ v`** (`arXiv:2204.03893v2`, Section 7). -/
theorem contractedMassTensorCols_eq_colStack {I loc elem quad : Type*} [Fintype loc] [Fintype quad]
    {d : ℕ} (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m' : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) (ι : elem → loc → I) (v : I → ℝ) :
    contractedMassTensorCols w φHat_q S_m' B ι v = colStack fun e ↦ (contractMode2
      (quadLocalMassTensor w (fun q ↦ S_m' q e) φHat_q (B e).det) (v ∘ ι e)).vec := by
  rw [contractedMassTensorCols_def, ← colStack_col (_ ⊙ _), mul_colStack, colStack_ext_iff]
  intro e; rw [quadLocalMassTensor_def, massQuadBasisMatrix_def]
  have h := (vec_contractMode2_sum_smul_outer3_self (refBasisEvalMatrix φHat_q)
    (fun q ↦ w q * S_m' q e * |(B e).det|) (v ∘ ι e)).symm
  simp_rw [col_refBasisEvalMatrix] at h
  refine (congrArg _ ?_).trans h
  ext q; simp only [Matrix.col_apply, Matrix.hadamard_apply, quadWeightMatrix_apply,
    elemAbsDetVec_apply, Matrix.of_apply]; ring

end ContractedMassTensor

/-- Global scatter-assembly of `contractedMassTensorCols` equals `contractMode2` of
`alternativeMassTensorAssemblage`. -/
theorem assembleGlobal_contractedMassTensorCols_eq {I loc elem quad : Type*} [DecidableEq I]
    [Fintype I] [Fintype elem] [Fintype loc] [Fintype quad] {d : ℕ} (ι : elem → loc → I)
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m' : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) (v : I → ℝ) :
    assembleGlobal ι (fun e ↦ (Matrix.vecLinearEquiv ℝ loc loc).symm
        ((contractedMassTensorCols w φHat_q S_m' B ι v).col e)) =
      contractMode2 (alternativeMassTensorAssemblage ι w φHat_q S_m' B) v := by
  rw [contractedMassTensorCols_eq_colStack, alternativeMassTensorAssemblage_eq_assembleGlobalTensor,
    contractMode2_assembleGlobalTensor]
  simp_rw [col_colStack, Matrix.vecLinearEquiv_symm_vec]

/-- Every Courant $\mathbb{P}_1$ hat function in `unitSqP1Basis` is globally `2`-Lipschitz. -/
theorem lipschitzWith_unitSqP1Basis (l : Fin 4) : LipschitzWith 2 (unitSqP1Basis l) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  have h0 := abs_le.mp (show |x 0 - y 0| ≤ dist x y by
    simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0)
  have h1 := abs_le.mp (show |x 1 - y 1| ≤ dist x y by
    simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1)
  rw [Real.dist_eq, NNReal.coe_ofNat]
  obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  · rw [unitSqP1Basis_zero, unitSqP1Basis_zero]
    exact (abs_max_sub_max_le_abs _ _ 0).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [unitSqP1Basis_one, unitSqP1Basis_one]
    exact (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩))
  · rw [unitSqP1Basis_two, unitSqP1Basis_two]
    exact (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩))
  · rw [unitSqP1Basis_three, unitSqP1Basis_three]
    exact (abs_max_sub_max_le_abs _ _ 0).trans (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma norm_gradient_unitSqP1Basis_le (l : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient (unitSqP1Basis l) x‖ ≤ 2 := by
  set g := gradient (unitSqP1Basis l) x
  have hop : ‖g‖ ^ 2 ≤ 2 * ‖g‖ := by
    rw [← real_inner_self_eq_norm_sq, inner_gradient_left]
    exact (le_abs_self _).trans <| Real.norm_eq_abs _ ▸ ((fderiv ℝ (unitSqP1Basis l) x).le_opNorm
      g).trans (mul_le_mul_of_nonneg_right (by simpa using (norm_fderiv_le_of_lipschitz ℝ
        (x₀ := x) (lipschitzWith_unitSqP1Basis l))) (norm_nonneg g))
  nlinarith [norm_nonneg g]

/-- **Concrete End-to-End Nonlinear Newton Tangent Assembly on `(0, 1)^2`** reproducing
`AdjointSensitivity.coordJacobian (implicitEulerResidual ...)` with zero approximation error. -/
theorem alternativeTangentAssemblage_unitSqP1_eq_coordJacobian
    (m₀ c₀ c₁ dt : ℝ) (f_next : EuclideanSpace ℝ (Fin 2) → ℝ) (u_prev u : Fin 4 → ℝ) :
    let φHat_q : Fin 3 → Fin 3 → ℝ := fun q p ↦ p1RefTriBasis p (triQuadNode2 q)
    let J_q (q : Fin 3) := basisJacobian p1RefTriBasis (triQuadNode2 q)
    let MC := alternativeAssemblage unitSqDof triQuadWeight2 triQuadWeight2 φHat_q J_q
      (nonlinearCoeffSampleMatrix (fun _ ↦ m₀) u unitSqDof φHat_q)
      (nonlinearCoeffSampleMatrix (fun z ↦ c₀ + c₁ * z) u unitSqDof φHat_q) unitSqJac
    let 𝓒 := alternativeCondTensorAssemblage unitSqDof triQuadWeight2 φHat_q J_q
      (nonlinearCoeffSampleMatrix (deriv fun z ↦ c₀ + c₁ * z) u unitSqDof φHat_q) unitSqJac
    MC.1 + dt • (contractMode2 𝓒 u + MC.2) =
      AdjointSensitivity.coordJacobian (implicitEulerResidual (rect2D 0 1 0 1) 0 (fun _ ↦ m₀)
        (fun z ↦ c₀ + c₁ * z) (fun _ ↦ 0) f_next (fun _ ↦ 0) unitSqP1Basis dt u_prev) u := by
  intro φHat_q J_q MC 𝓒; let Ω := rect2D 0 1 0 1; let cFun (z : ℝ) := c₀ + c₁ * z
  have hΩ_meas : MeasurableSet Ω := measurableSet_rect2D 0 1 0 1
  have hrect_sub : Ω ⊆ Metric.closedBall 0 2 := fun x hx ↦ by
    rw [mem_rect2D_iff] at hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by
      have h0 : x 0 ^ 2 ≤ 1 := by nlinarith [hx.1.1, hx.1.2]
      have h1 : x 1 ^ 2 ≤ 1 := by nlinarith [hx.2.1, hx.2.2]
      simp only [Real.norm_eq_abs, sq_abs]; linarith⟩
  have hvol_lt : volume Ω < ⊤ :=
    (measure_mono hrect_sub).trans_lt (isCompact_closedBall 0 2).measure_lt_top
  have hsupp_grad (e : Fin 2) (i : Fin 4) (hi : i ∉ Set.range (unitSqDof e)) (x)
      (hx : x ∈ unitSqElem e) : gradient (unitSqP1Basis i) x = 0 := by
    have hev := Filter.eventuallyEq_of_mem ((isOpen_unitSqElem e).mem_nhds hx)
      (unitSqP1Basis_eq_zero_of_notMem_range e i hi)
    ext r; rw [gradient_eucl_apply, Filter.EventuallyEq.fderiv_eq hev, ← gradient_eucl_apply,
      gradient_fun_const, PiLp.zero_apply]
  have hgrad_meas (l : Fin 4) :
      AEStronglyMeasurable (gradient (unitSqP1Basis l)) (volume.restrict Ω) := by
    choose v0 hv0 using exists_gradient_unitSqP1Basis_const_on_elem 0 l
    choose v1 hv1 using exists_gradient_unitSqP1Basis_const_on_elem 1 l
    let G (x) := (unitSqElem 0).indicator (fun _ ↦ v0) x + (unitSqElem 1).indicator (fun _ ↦ v1) x
    have hG_sm : StronglyMeasurable G :=
      (stronglyMeasurable_const.indicator (measurableSet_unitSqElem 0)).add
        (stronglyMeasurable_const.indicator (measurableSet_unitSqElem 1))
    have hae_u : ∀ᵐ x ∂volume.restrict Ω, x ∈ ⋃ e : Fin 2, unitSqElem e := by
      rw [Filter.Eventually, mem_ae_iff, Measure.restrict_apply' hΩ_meas, Set.inter_comm]
      exact (ae_eq_set.mp unitSqElem_ae_eq_rect2D.symm).1
    refine hG_sm.aestronglyMeasurable.congr (hae_u.mono fun x hx ↦ ?_)
    rcases Set.mem_iUnion.mp hx with ⟨e, hxe⟩; fin_cases e <;> dsimp only [G]
    · have h0 : x ∈ unitSqElem 0 := hxe
      rw [Set.indicator_of_mem h0,
        Set.indicator_of_notMem (Set.disjoint_left.mp disjoint_unitSqElem h0), add_zero, hv0 x h0]
    · have h1 : x ∈ unitSqElem 1 := hxe
      rw [Set.indicator_of_notMem (Set.disjoint_right.mp disjoint_unitSqElem h1),
        Set.indicator_of_mem h1, zero_add, hv1 x h1]
  have hint_prod {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : Continuous q) (i j : Fin 4) :
      IntegrableOn (fun x ↦ q x * @inner ℝ (EuclideanSpace ℝ (Fin 2)) _
        (gradient (unitSqP1Basis i) x) (gradient (unitSqP1Basis j) x)) Ω := by
    have hq_int : IntegrableOn (fun x ↦ ‖q x‖) Ω :=
      ((continuous_norm.comp hq).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 2)).mono_set hrect_sub
    refine Integrable.mono' (hq_int.mul_const 4)
      (hq.aestronglyMeasurable.mul
        (continuous_inner.comp_aestronglyMeasurable ((hgrad_meas i).prodMk (hgrad_meas j))))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (@inner ℝ (EuclideanSpace ℝ (Fin 2)) _ _ _)]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (norm_nonneg _)
    nlinarith [norm_gradient_unitSqP1Basis_le i x, norm_gradient_unitSqP1Basis_le j x,
      norm_nonneg (gradient (unitSqP1Basis i) x), norm_nonneg (gradient (unitSqP1Basis j) x)]
  have hdc : deriv cFun = fun _ ↦ c₁ := by
    ext z; exact (((hasDerivAt_id' z).const_mul c₁).const_add c₀).deriv.trans (by ring)
  have hJ_eq := coordJacobian_implicitEulerResidual hΩ_meas hvol_lt.ne
    (fun l ↦ (continuous_unitSqP1Basis l).aestronglyMeasurable) ⟨1, abs_unitSqP1Basis_le_one⟩
    hgrad_meas ⟨2, fun l x _ ↦ norm_gradient_unitSqP1Basis_le l x⟩
    (σ := 0) (by simp) (fun _ ↦ aestronglyMeasurable_zero_measure _) ⟨0, fun _ ↦ by simp⟩
    (m := fun _ ↦ m₀) (c := cFun) (a := fun _ ↦ 0)
    contDiff_const (contDiff_const.add (contDiff_const.mul contDiff_id)) contDiff_const
    f_next (gN := fun _ ↦ 0) contDiff_const dt u_prev u
  have hJ_eval (e : Fin 2) : J_q = fun q ↦ basisJacobian
      (fun p ↦ unitSqP1Basis (unitSqDof e p) ∘ affineElemMap (unitSqAnchor e) (unitSqJac e))
      (triQuadNode2 q) := by
    ext q p r; simp only [J_q, basisJacobian_apply, gradient_eucl_apply]
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem
      (isOpen_refTri2D.mem_nhds (triQuadNode2_mem_refTri2D q))
      fun y hy ↦ (unitSqP1Basis_pullback e p y hy).symm)]; rfl
  have hc'_int (i j k : Fin 4) : IntegrableOn (fun x ↦ deriv cFun (galerkinFun unitSqP1Basis u x) *
      @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (gradient (unitSqP1Basis i) x)
        (gradient (unitSqP1Basis j) x) * unitSqP1Basis k x) Ω :=
    (hint_prod (q := fun x ↦ c₁ * unitSqP1Basis k x)
      (continuous_const.mul (continuous_unitSqP1Basis k)) i j).congr_fun
      (fun x _ ↦ by rw [hdc]; ring) hΩ_meas
  have h𝓒_eq : 𝓒 = globalConductivityTensor Ω (deriv cFun) unitSqP1Basis u := by
    dsimp only [𝓒, φHat_q]
    rw [nonlinearCoeffSampleMatrix_eq_coeffSampleMatrix_galerkinFun unitSqElem_def
        unitSqDof_injective unitSqP1Basis_eq_zero_of_notMem_range unitSqP1Basis_pullback
        triQuadNode2_mem_refTri2D (deriv cFun) u,
      alternativeCondTensorAssemblage_eq_assembleGlobalTensor,
      globalConductivityTensor_eq_assembleGlobalTensor measurableSet_unitSqElem
        pairwise_aedisjoint_unitSqElem unitSqElem_ae_eq_rect2D unitSqDof_injective
        unitSqP1Basis_eq_zero_of_notMem_range hsupp_grad hc'_int]
    refine congrArg (assembleGlobalTensor unitSqDof) (funext fun e ↦ ?_)
    have hp_eq (q p) := (unitSqP1Basis_pullback e p (triQuadNode2 q)
      (triQuadNode2_mem_refTri2D q)).symm
    simp_rw [coeffSampleMatrix_apply, hp_eq, hJ_eval e]
    exact quadLocalConductivityTensor_eq_exactLocalConductivityTensor_of_poly_exact
      (k := 1) le_rfl isOpen_refTri2D (deriv cFun) (c'₀ := c₁) u (unitSqJac_det_ne_zero e)
      (unitSqElem_def e) (fun _ _ ↦ by rw [hdc]) totalDegree_p1RefTriPoly_le
      (fun p y hy ↦ (unitSqP1Basis_pullback e p y hy).trans (p1RefTriBasis_eq_eval_poly p y))
      triQuadNode2_mem_refTri2D
      (fun Q hQ ↦ integral_refTri2D_mvPolynomial_of_totalDegree_le_two Q (hQ.trans (by omega)))
  have hpair := alternativeAssemblage_unitSqP1_eq_globalMatrices m₀ c₀
  rw [alternativeAssemblage_eq_assembleGlobal] at hpair
  have hMC1 : MC.1 = nonlinearMassMatrix Ω (fun _ ↦ m₀) unitSqP1Basis u := by
    dsimp only [MC]
    rw [nonlinearCoeffSampleMatrix_eq_coeffSampleMatrix_galerkinFun unitSqElem_def
        unitSqDof_injective unitSqP1Basis_eq_zero_of_notMem_range unitSqP1Basis_pullback
        triQuadNode2_mem_refTri2D (fun _ ↦ m₀) u,
      nonlinearMassMatrix_def, alternativeAssemblage_eq_assembleGlobal]
    exact congrArg Prod.fst hpair
  have hMC2 : MC.2 = nonlinearConductivityMatrix Ω cFun unitSqP1Basis u := by
    let Lf (e : Fin 2) (p₁ r p₂ : Fin 3) : ℝ :=
      quadLocalConductivityTensor triQuadWeight2 (fun _ ↦ c₁) φHat_q J_q (unitSqJac e) p₁ p₂ r
    have hsplit : (fun e ↦ quadLocalConductivityMatrix triQuadWeight2
        (fun q ↦ nonlinearCoeffSampleMatrix cFun u unitSqDof φHat_q q e) J_q (unitSqJac e)) =
        (fun e ↦ quadLocalConductivityMatrix triQuadWeight2 (fun _ ↦ c₀) J_q (unitSqJac e)) +
          fun e ↦ contractMode2 (Lf e) (u ∘ unitSqDof e) := by
      ext e p₁ p₂; simp only [Pi.add_apply, Matrix.add_apply, quadLocalConductivityMatrix_apply,
        nonlinearCoeffSampleMatrix_apply, contractMode2_apply, Lf, cFun,
        quadLocalConductivityTensor_apply, Function.comp_apply, mul_add, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]; congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hflip : assembleGlobalTensor unitSqDof Lf = fun i k j ↦ 𝓒 i j k := by
      dsimp only [𝓒]; rw [show nonlinearCoeffSampleMatrix (deriv cFun) u unitSqDof φHat_q =
        Matrix.of fun _ _ ↦ c₁ by ext; simp [hdc],
        alternativeCondTensorAssemblage_eq_assembleGlobalTensor]; ext i k j
      simp only [assembleGlobalTensor_apply, Lf, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hpair_snd := congrArg Prod.snd hpair
    dsimp only at hpair_snd; simp_rw [coeffSampleMatrix_apply] at hpair_snd
    dsimp only [MC]; rw [alternativeAssemblage_eq_assembleGlobal]; dsimp only
    rw [hsplit, assembleGlobal_add, hpair_snd,
      ← contractMode2_assembleGlobalTensor, hflip, h𝓒_eq]
    ext i j; simp only [Matrix.add_apply, globalConductivityMatrix_apply, contractMode2_apply,
      globalConductivityTensor_apply, nonlinearConductivityMatrix_apply]
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum Finset.univ fun k _ ↦ (hc'_int i j k).mul_const (u k),
      ← integral_add (integrableOn_unitSqP1Basis_cond c₀ i j)
        (integrable_finsetSum Finset.univ fun k _ ↦ (hc'_int i j k).mul_const (u k))]
    refine setIntegral_congr_fun hΩ_meas fun x _ ↦ ?_
    simp only [hdc, cFun, galerkinFun_apply, real_inner_comm (gradient (unitSqP1Basis j) x),
      Finset.mul_sum, add_mul, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hJ_eq, hMC1, hMC2, h𝓒_eq, nonlinearStiffnessMatrix_eq_add]; ext i j
  simp [contractMode2_apply, globalMassTensor_apply, globalStiffnessTensor_apply,
    globalConductivityTensor_apply, globalNeumannTangentMatrix_apply]

attribute [nolint defsWithUnderscore]
  assembleGlobalTensor exactLocalMassTensor massTensorQuadBasisMatrix quadLocalMassTensor
  alternativeMassTensorCols alternativeMassTensorAssemblage exactLocalConductivityTensor
  condTensorQuadBasisMatrix quadLocalConductivityTensor alternativeCondTensorCols
  alternativeCondTensorAssemblage nonlinearCoeffSampleMatrix contractedMassTensorCols

end Papers.arxiv_2204_03893
