module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ben Geloun, Sanjaye Ramgoolam,
   "Kronecker coefficients from algebras of bi-partite ribbon graphs", arXiv:2211.02544 (v1),
   https://arxiv.org/abs/2211.02544, DOI: https://doi.org/10.1140/epjs/s11734-023-00850-4.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Combinatorics.PermutationTriple.EulerCharacteristic
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.Moments.Isserlis
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.SigmaCongr
import TauCeti.LinearAlgebra.Matrix.Trace.Pow
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Complex Matrix Model Correlators and Belyi Maps

Formalization of Section 2 ("Bi-partite graphs and matrix model correlators") of Ben Geloun and
Ramgoolam, *Kronecker coefficients from algebras of bi-partite ribbon graphs*.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
on canonical upstream carriers:
- `TauCeti.Probability.properComplexGaussianMeasure` for the complex Gaussian matrix integral;
- `ProbabilityTheory.integral_prod_linear_multivariateGaussian_zero` for the Isserlis–Wick
  expansion;
- `TauCeti.orbitCount` and `TauCeti.PermutationTriple` for cycle counts, Euler characteristic, and
  worldsheet genus.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder BigOperators

namespace Papers.arxiv_2211_02544

/-! ### 1. Complex Matrix Gaussian Measure and Quadratic Propagator -/

/-- Standard centered complex Gaussian matrix measure on `Fin N × Fin N → ℂ`, with probability
density proportional to `exp (-tr(Z Z†))`. -/
def complexMatrixGaussianMeasure (N : ℕ) : Measure (Fin N × Fin N → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0
    (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)

/-- Definitional formula for `complexMatrixGaussianMeasure`. -/
theorem complexMatrixGaussianMeasure_def (N : ℕ) :
    complexMatrixGaussianMeasure N =
      TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) := by
  rfl

/-- `complexMatrixGaussianMeasure N` is a probability measure for every `N : ℕ`. -/
instance instIsProbabilityMeasureComplexMatrixGaussianMeasure (N : ℕ) :
    IsProbabilityMeasure (complexMatrixGaussianMeasure N) := by
  rw [complexMatrixGaussianMeasure_def]
  infer_instance

private lemma re_dotProduct_self_eq_trace_mul_conjTranspose {N : ℕ}
    (Z : Fin N × Fin N → ℂ) :
    (star Z ⬝ᵥ Z).re =
      (Matrix.of (Function.curry Z) * (Matrix.of (Function.curry Z))ᴴ).trace.re := by
  simp only [dotProduct, Pi.star_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Function.curry_apply, Complex.re_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (star (Z (i, j))) (Z (i, j))]

/-- Density representation `complexMatrixGaussianMeasure N = exp(-tr(Z Z†)) / π^{N²}` relative
to Lebesgue volume on `Fin N × Fin N → ℂ`. -/
theorem complexMatrixGaussianMeasure_eq_withDensity (N : ℕ) :
    complexMatrixGaussianMeasure N =
      volume.withDensity (fun Z : Fin N × Fin N → ℂ ↦
        ENNReal.ofReal
          (Real.exp (-(Matrix.of (Function.curry Z) *
            (Matrix.of (Function.curry Z))ᴴ).trace.re) / Real.pi ^ (N * N))) := by
  rw [complexMatrixGaussianMeasure_def,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0
      (Matrix.PosDef.one : (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ).PosDef)]
  refine withDensity_congr_ae (ae_of_all _ fun Z ↦ ?_)
  simp only [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal,
    TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 Z Matrix.PosDef.one,
    sub_zero, inv_one, Matrix.one_mulVec, Matrix.det_one, Complex.one_re, mul_one,
    Fintype.card_prod, Fintype.card_fin, re_dotProduct_self_eq_trace_mul_conjTranspose]

/-- Quadratic propagator in entry-conjugate form: `⟨Z^i_j \bar{Z}^l_k⟩ = δ^i_l δ^j_k`. -/
theorem integral_mul_conj_complexMatrixGaussianMeasure (N : ℕ) (i j l k : Fin N) :
    ∫ Z : Fin N × Fin N → ℂ, Z (i, j) * star (Z (l, k)) ∂(complexMatrixGaussianMeasure N) =
      if i = l ∧ j = k then (1 : ℂ) else 0 := by
  rw [complexMatrixGaussianMeasure_def]
  have h := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
    (0 : Fin N × Fin N → ℂ) (Matrix.PosDef.one.posSemidef) (i, j) (l, k)
  simpa only [Pi.zero_apply, sub_zero, Matrix.one_apply, Prod.mk.injEq] using h

/-- Quadratic propagator in conjugate-transpose matrix notation (eqs. 235–238):
`⟨Z^i_j (Z†)^k_l⟩ = δ^i_l δ^k_j`. -/
theorem integral_mul_conjTranspose_complexMatrixGaussianMeasure (N : ℕ) (i j k l : Fin N) :
    ∫ Z : Fin N × Fin N → ℂ, Z (i, j) * (Matrix.of (Function.curry Z))ᴴ k l
        ∂(complexMatrixGaussianMeasure N) =
      if i = l ∧ j = k then (1 : ℂ) else 0 := by
  simpa only [Matrix.conjTranspose_apply, Matrix.of_apply, Function.curry_apply] using
    integral_mul_conj_complexMatrixGaussianMeasure N i j l k

/-- Vanishing of holomorphic quadratic expectations: `⟨Z^i_j Z^k_l⟩ = 0`. -/
theorem integral_mul_complexMatrixGaussianMeasure (N : ℕ) (i j k l : Fin N) :
    ∫ Z : Fin N × Fin N → ℂ, Z (i, j) * Z (k, l) ∂(complexMatrixGaussianMeasure N) = 0 := by
  rw [complexMatrixGaussianMeasure_def]
  have h := TauCeti.Probability.integral_mul_sub_properComplexGaussianMeasure
    (0 : Fin N × Fin N → ℂ) (Matrix.PosDef.one.posSemidef) (i, j) (k, l)
  simpa only [Pi.zero_apply, sub_zero] using h

/-- Unitary `U(N) × U(N)` invariance of `complexMatrixGaussianMeasure N`: left and right
multiplication by unitary matrices preserves the matrix measure. -/
theorem map_unitary_mul_complexMatrixGaussianMeasure {N : ℕ}
    (U V : Matrix.unitaryGroup (Fin N) ℂ) :
    (complexMatrixGaussianMeasure N).map
        (fun Z : Fin N × Fin N → ℂ ↦ fun p : Fin N × Fin N ↦
          (U.1 * Matrix.of (Function.curry Z) * V.1) p.1 p.2) =
      complexMatrixGaussianMeasure N := by
  let L : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
    Matrix.of fun p q ↦ U.1 p.1 q.1 * V.1 q.2 p.2
  have hL_mulVec (Z : Fin N × Fin N → ℂ) :
      L *ᵥ Z = fun p : Fin N × Fin N ↦
        (U.1 * Matrix.of (Function.curry Z) * V.1) p.1 p.2 := by
    ext ⟨i, j⟩
    simp only [L, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.mul_apply,
      Function.curry_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hU_mul : U.1 * U.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.2.2
  have hV_mul : V.1ᴴ * V.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using V.2.1
  have hL_cov : L * (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) * Lᴴ = 1 := by
    rw [Matrix.mul_one]
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, star_mul, Matrix.one_apply, Prod.mk.injEq]
    calc
      ∑ x : Fin N, ∑ x_1 : Fin N,
          U.1 i x * V.1 x_1 j * (star (V.1 x_1 j') * star (U.1 i' x))
          = (∑ x : Fin N, U.1 i x * star (U.1 i' x)) *
              (∑ x_1 : Fin N, star (V.1 x_1 j') * V.1 x_1 j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x_1 _ ↦ by ring
      _ = (U.1 * U.1ᴴ) i i' * (V.1ᴴ * V.1) j' j := by
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = if i = i' ∧ j = j' then 1 else 0 := by
            rw [hU_mul, hV_mul, Matrix.one_apply, Matrix.one_apply]
            by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj, eq_comm]
  rw [complexMatrixGaussianMeasure_def]
  have h := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : Fin N × Fin N → ℂ) Matrix.PosDef.one.posSemidef L 0
  simp only [Matrix.mulVec_zero, add_zero, hL_cov] at h
  simpa only [hL_mulVec, add_zero] using h

/-! ### 2. Complex Gaussian Wick / Isserlis Contraction Theorem -/

private lemma complexGaussianRealCovariance_one_apply {ι₀ : Type*} [DecidableEq ι₀]
    (k₁ k₂ : ι₀ ⊕ ι₀) :
    TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι₀ ι₀ ℂ) k₁ k₂ =
      if k₁ = k₂ then (2⁻¹ : ℝ) else 0 := by
  cases k₁ <;> cases k₂ <;> simp [Matrix.one_apply] <;> split_ifs <;> simp

private def wickWeights {N n : ℕ} (a b : Fin n → Fin N × Fin N) :
    (Fin n ⊕ Fin n) → ((Fin N × Fin N) ⊕ (Fin N × Fin N)) → ℂ
  | Sum.inl u, Sum.inl p => if p = a u then 1 else 0
  | Sum.inl u, Sum.inr p => if p = a u then Complex.I else 0
  | Sum.inr v, Sum.inl p => if p = b v then 1 else 0
  | Sum.inr v, Sum.inr p => if p = b v then -Complex.I else 0

private lemma sum_wickWeights_inl {N n : ℕ} (a b : Fin n → Fin N × Fin N) (u : Fin n)
    (x : EuclideanSpace ℝ ((Fin N × Fin N) ⊕ (Fin N × Fin N))) :
    ∑ k : (Fin N × Fin N) ⊕ (Fin N × Fin N),
        wickWeights a b (Sum.inl u) k * (x k : ℂ) =
      (TauCeti.complexToRealEuclidean (Fin N × Fin N)).symm x (a u) := by
  rw [Fintype.sum_sum_type]
  simp [wickWeights, TauCeti.complexToRealEuclidean_symm_apply, mul_comm Complex.I]

private lemma sum_wickWeights_inr {N n : ℕ} (a b : Fin n → Fin N × Fin N) (v : Fin n)
    (x : EuclideanSpace ℝ ((Fin N × Fin N) ⊕ (Fin N × Fin N))) :
    ∑ k : (Fin N × Fin N) ⊕ (Fin N × Fin N),
        wickWeights a b (Sum.inr v) k * (x k : ℂ) =
      star ((TauCeti.complexToRealEuclidean (Fin N × Fin N)).symm x (b v)) := by
  rw [Fintype.sum_sum_type]
  simp [wickWeights, TauCeti.complexToRealEuclidean_symm_apply]
  ring

private def wickPairingKernel {N n : ℕ} (a b : Fin n → Fin N × Fin N)
    (e₁ e₂ : Fin n ⊕ Fin n) : ℂ :=
  ∑ k₁ : (Fin N × Fin N) ⊕ (Fin N × Fin N),
    ∑ k₂ : (Fin N × Fin N) ⊕ (Fin N × Fin N),
      wickWeights a b e₁ k₁ *
        ((TauCeti.Probability.complexGaussianRealCovariance
          (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) k₁ k₂ : ℝ) : ℂ) *
        wickWeights a b e₂ k₂

private lemma wickPairingKernel_eq_half_sum {N n : ℕ} (a b : Fin n → Fin N × Fin N)
    (e₁ e₂ : Fin n ⊕ Fin n) :
    wickPairingKernel a b e₁ e₂ =
      (2⁻¹ : ℂ) * ∑ k : (Fin N × Fin N) ⊕ (Fin N × Fin N),
        wickWeights a b e₁ k * wickWeights a b e₂ k := by
  simp only [wickPairingKernel, complexGaussianRealCovariance_one_apply, apply_ite Complex.ofReal,
    Complex.ofReal_zero, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  norm_num; ring

private lemma wickPairingKernel_inl_inl {N n : ℕ} (a b : Fin n → Fin N × Fin N)
    (u₁ u₂ : Fin n) : wickPairingKernel a b (Sum.inl u₁) (Sum.inl u₂) = 0 := by
  rw [wickPairingKernel_eq_half_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hzero : ∀ x : Fin N × Fin N,
      wickWeights a b (Sum.inl u₁) (Sum.inl x) * wickWeights a b (Sum.inl u₂) (Sum.inl x) +
        wickWeights a b (Sum.inl u₁) (Sum.inr x) *
          wickWeights a b (Sum.inl u₂) (Sum.inr x) = 0 := by
    intro x
    simp only [wickWeights]
    by_cases h1 : x = a u₁
    · subst h1
      by_cases h2 : a u₁ = a u₂ <;> simp [h2, Complex.I_mul_I]
    · simp [h1]
  rw [Finset.sum_eq_zero fun x _ ↦ hzero x, mul_zero]

private lemma wickPairingKernel_inr_inr {N n : ℕ} (a b : Fin n → Fin N × Fin N)
    (v₁ v₂ : Fin n) : wickPairingKernel a b (Sum.inr v₁) (Sum.inr v₂) = 0 := by
  rw [wickPairingKernel_eq_half_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hzero : ∀ x : Fin N × Fin N,
      wickWeights a b (Sum.inr v₁) (Sum.inl x) * wickWeights a b (Sum.inr v₂) (Sum.inl x) +
        wickWeights a b (Sum.inr v₁) (Sum.inr x) *
          wickWeights a b (Sum.inr v₂) (Sum.inr x) = 0 := by
    intro x
    simp only [wickWeights]
    by_cases h1 : x = b v₁
    · subst h1
      by_cases h2 : b v₁ = b v₂ <;> simp [h2, Complex.I_mul_I]
    · simp [h1]
  rw [Finset.sum_eq_zero fun x _ ↦ hzero x, mul_zero]

private lemma wickPairingKernel_inl_inr {N n : ℕ} (a b : Fin n → Fin N × Fin N)
    (u v : Fin n) :
    wickPairingKernel a b (Sum.inl u) (Sum.inr v) = if a u = b v then 1 else 0 := by
  rw [wickPairingKernel_eq_half_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hpt : ∀ x : Fin N × Fin N,
      wickWeights a b (Sum.inl u) (Sum.inl x) * wickWeights a b (Sum.inr v) (Sum.inl x) +
        wickWeights a b (Sum.inl u) (Sum.inr x) * wickWeights a b (Sum.inr v) (Sum.inr x) =
      if x = a u ∧ a u = b v then (2 : ℂ) else 0 := by
    intro x
    simp only [wickWeights]
    by_cases h1 : x = a u
    · subst h1
      by_cases h2 : a u = b v
      · simp [h2, Complex.I_mul_I]; norm_num
      · simp [h2]
    · by_cases h2 : x = b v
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp_rw [hpt]
  by_cases hab : a u = b v <;> simp [hab]

private lemma wickPairingKernel_comm {N n : ℕ} (a b : Fin n → Fin N × Fin N)
    (e₁ e₂ : Fin n ⊕ Fin n) :
    wickPairingKernel a b e₁ e₂ = wickPairingKernel a b e₂ e₁ := by
  simp only [wickPairingKernel_eq_half_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private def bipartitePairing {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    Finpartition (Finset.univ : Finset (Fin n ⊕ Fin n)) where
  parts := Finset.univ.image fun u : Fin n ↦ ({Sum.inl u, Sum.inr (γ u)} : Finset (Fin n ⊕ Fin n))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro B₁ hB₁ B₂ hB₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hB₁ hB₂
    obtain ⟨u₁, _, rfl⟩ := hB₁
    obtain ⟨u₂, _, rfl⟩ := hB₂
    have hu : u₁ ≠ u₂ := fun h ↦ hne (by rw [h])
    rw [Function.onFun, Finset.disjoint_iff_ne]
    intro x hx y hy
    simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp [hu]
    · simp
    · simp
    · simp [γ.injective.ne hu]
  sup_parts := by
    ext x
    simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, id_eq, iff_true]
    rcases x with u | v
    · exact ⟨{Sum.inl u, Sum.inr (γ u)}, ⟨u, rfl⟩, Finset.mem_insert_self _ _⟩
    · exact ⟨{Sum.inl (γ.symm v), Sum.inr v}, ⟨γ.symm v, by simp⟩,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro u h
    exact Finset.insert_ne_empty _ _ h

private def isBipartitePairing {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n ⊕ Fin n))) : Prop :=
  P.IsPairing ∧ ∀ B ∈ P.parts, (∃ u : Fin n, Sum.inl u ∈ B) ∧ (∃ v : Fin n, Sum.inr v ∈ B)

private lemma bipartitePairing_isBipartitePairing {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    isBipartitePairing (bipartitePairing γ) := by
  refine ⟨Finpartition.isPairing_iff.mpr fun B hB ↦ ?_, fun B hB ↦ ?_⟩
  · simp only [bipartitePairing, Finset.mem_image, Finset.mem_univ, true_and] at hB
    obtain ⟨u, rfl⟩ := hB
    exact Finset.card_pair (by simp)
  · simp only [bipartitePairing, Finset.mem_image, Finset.mem_univ, true_and] at hB
    obtain ⟨u, rfl⟩ := hB
    exact ⟨⟨u, Finset.mem_insert_self _ _⟩,
      ⟨γ u, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩

private lemma exists_perm_eq_bipartitePairing {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n ⊕ Fin n))} (hP : isBipartitePairing P) :
    ∃ γ : Equiv.Perm (Fin n), bipartitePairing γ = P := by
  have hpart_inl (u : Fin n) : ∃ v : Fin n, P.part (Sum.inl u) = {Sum.inl u, Sum.inr v} := by
    have hu_part : P.part (Sum.inl u) ∈ P.parts := P.part_mem.2 (Finset.mem_univ _)
    obtain ⟨_, ⟨v, hv⟩⟩ := hP.2 _ hu_part
    refine ⟨v, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact P.mem_part (Finset.mem_univ _)
      · exact hv
    · rw [Finpartition.isPairing_iff.mp hP.1 _ hu_part, Finset.card_pair (by simp)]
  let f : Fin n → Fin n := fun u ↦ (hpart_inl u).choose
  have hf (u : Fin n) : P.part (Sum.inl u) = {Sum.inl u, Sum.inr (f u)} :=
    (hpart_inl u).choose_spec
  have hfinj : Function.Injective f := by
    intro u₁ u₂ hu
    have hu_part : P.part (Sum.inl u₁) = P.part (Sum.inl u₂) := by
      apply P.eq_of_mem_parts (P.part_mem.2 (Finset.mem_univ _))
        (P.part_mem.2 (Finset.mem_univ _))
      · rw [hf u₁]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · rw [hf u₂, hu]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hin : Sum.inl u₁ ∈ ({Sum.inl u₂, Sum.inr (f u₂)} : Finset (Fin n ⊕ Fin n)) := by
      rw [← hf u₂, ← hu_part, hf u₁]
      exact Finset.mem_insert_self _ _
    simpa using hin
  let γ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  refine ⟨γ, Finpartition.ext ?_⟩
  ext B
  simp only [bipartitePairing, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, rfl⟩
    have hγu : γ u = f u := rfl
    rw [hγu, ← hf u]
    exact P.part_mem.2 (Finset.mem_univ _)
  · intro hB
    obtain ⟨⟨u, hu⟩, _⟩ := hP.2 B hB
    refine ⟨u, ?_⟩
    have hpartB : P.part (Sum.inl u) = B :=
      P.eq_of_mem_parts (P.part_mem.2 (Finset.mem_univ _)) hB (P.mem_part (Finset.mem_univ _)) hu
    have hγu : γ u = f u := rfl
    rw [hγu, ← hf u, hpartB]

private lemma prod_pairBlockWeight_eq_zero_of_not_isBipartite {N n : ℕ}
    (a b : Fin n → Fin N × Fin N)
    {P : Finpartition (Finset.univ : Finset (Fin n ⊕ Fin n))}
    (hP : P.IsPairing) (hnot : ¬ isBipartitePairing P) :
    ∏ B ∈ P.parts, pairBlockWeight (wickPairingKernel a b) B = 0 := by
  have hnot2 : ¬ ∀ B ∈ P.parts,
      (∃ u : Fin n, Sum.inl u ∈ B) ∧ (∃ v : Fin n, Sum.inr v ∈ B) :=
    fun h ↦ hnot ⟨hP, h⟩
  push Not at hnot2
  obtain ⟨B, hB, hfail⟩ := hnot2
  refine Finset.prod_eq_zero hB ?_
  have hcard : B.card = 2 := Finpartition.isPairing_iff.mp hP B hB
  obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  rw [pairBlockWeight_pair hne (wickPairingKernel_comm a b e₁ e₂)]
  by_cases hl : ∃ u : Fin n, Sum.inl u ∈ ({e₁, e₂} : Finset (Fin n ⊕ Fin n))
  · have hr := hfail hl
    rcases e₁ with u₁ | v₁ <;> rcases e₂ with u₂ | v₂
    · exact wickPairingKernel_inl_inl a b u₁ u₂
    · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (hr v₂)
    · exact absurd (Finset.mem_insert_self _ _) (hr v₁)
    · exact wickPairingKernel_inr_inr a b v₁ v₂
  · push Not at hl
    rcases e₁ with u₁ | v₁ <;> rcases e₂ with u₂ | v₂
    · exact absurd (Finset.mem_insert_self _ _) (hl u₁)
    · exact absurd (Finset.mem_insert_self _ _) (hl u₁)
    · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (hl u₂)
    · exact wickPairingKernel_inr_inr a b v₁ v₂

/-- Integrability of mixed holomorphic-antiholomorphic entry products under
`complexMatrixGaussianMeasure N`. -/
theorem integrable_prod_mul_prod_conj_complexMatrixGaussianMeasure (N : ℕ) {n : ℕ}
    (a b : Fin n → Fin N × Fin N) :
    Integrable (fun Z : Fin N × Fin N → ℂ ↦
        (∏ u : Fin n, Z (a u)) * (∏ v : Fin n, star (Z (b v))))
      (complexMatrixGaussianMeasure N) := by
  rw [complexMatrixGaussianMeasure_def, TauCeti.Probability.properComplexGaussianMeasure_def,
    integrable_map_measure]
  · have hint := integrable_prod_linear_multivariateGaussian_zero
      (TauCeti.Probability.complexGaussianRealCovariance
        (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ))
      (Finset.univ : Finset (Fin n ⊕ Fin n)) (wickWeights a b)
    rw [map_zero]
    refine hint.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Function.comp_apply, Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_congr rfl fun u _ ↦ sum_wickWeights_inl a b u x
    · exact Finset.prod_congr rfl fun v _ ↦ sum_wickWeights_inr a b v x
  · exact ((Finset.measurable_prod _ fun u _ ↦ (continuous_apply (a u)).measurable).mul
      (Finset.measurable_prod _ fun v _ ↦
        continuous_star.measurable.comp (continuous_apply (b v)).measurable)).aestronglyMeasurable
  · exact (TauCeti.complexToRealEuclidean (Fin N × Fin N)).symm.continuous.measurable.aemeasurable

/-- **Complex Gaussian Wick / Isserlis Contraction Theorem** for `complexMatrixGaussianMeasure N`:
derived from `ProbabilityTheory.integral_prod_linear_multivariateGaussian_zero`. -/
theorem integral_prod_mul_prod_conj_complexMatrixGaussianMeasure (N : ℕ) {n : ℕ}
    (a b : Fin n → Fin N × Fin N) :
    ∫ Z : Fin N × Fin N → ℂ, (∏ u : Fin n, Z (a u)) * (∏ v : Fin n, star (Z (b v)))
        ∂(complexMatrixGaussianMeasure N) =
      ∑ γ : Equiv.Perm (Fin n), ∏ u : Fin n, if a u = b (γ u) then (1 : ℂ) else 0 := by
  classical
  have hS : (TauCeti.Probability.complexGaussianRealCovariance
      (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)).PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff _).2
      Matrix.PosDef.one.posSemidef
  rw [complexMatrixGaussianMeasure_def, TauCeti.Probability.properComplexGaussianMeasure_def,
    integral_map
      (TauCeti.complexToRealEuclidean (Fin N × Fin N)).symm.continuous.measurable.aemeasurable
      (by fun_prop)]
  have hrew : (fun x : EuclideanSpace ℝ ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ↦
      (∏ u : Fin n, (TauCeti.complexToRealEuclidean (Fin N × Fin N)).symm x (a u)) *
        (∏ v : Fin n, star ((TauCeti.complexToRealEuclidean (Fin N × Fin N)).symm x (b v)))) =
      fun x ↦ ∏ e : Fin n ⊕ Fin n,
        ∑ k : (Fin N × Fin N) ⊕ (Fin N × Fin N), wickWeights a b e k * (x k : ℂ) := by
    ext x
    rw [Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_congr rfl fun u _ ↦ (sum_wickWeights_inl a b u x).symm
    · exact Finset.prod_congr rfl fun v _ ↦ (sum_wickWeights_inr a b v x).symm
  rw [map_zero, hrew,
    integral_prod_linear_multivariateGaussian_zero hS Finset.univ (wickWeights a b)]
  change (∑ P ∈ Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n ⊕ Fin n)) ↦
      P.IsPairing, ∏ B ∈ P.parts, pairBlockWeight (wickPairingKernel a b) B) = _
  have hfilt : (∑ P ∈ Finset.univ.filter
      fun P : Finpartition (Finset.univ : Finset (Fin n ⊕ Fin n)) ↦ P.IsPairing,
      ∏ B ∈ P.parts, pairBlockWeight (wickPairingKernel a b) B) =
      ∑ P ∈ Finset.univ.filter isBipartitePairing,
        ∏ B ∈ P.parts, pairBlockWeight (wickPairingKernel a b) B := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ.filter fun P ↦ P.IsPairing)
      (p := isBipartitePairing)]
    have hzero : ∑ P ∈ (Finset.univ.filter fun P ↦ P.IsPairing).filter
          (fun P ↦ ¬ isBipartitePairing P),
        ∏ B ∈ P.parts, pairBlockWeight (wickPairingKernel a b) B = 0 := by
      refine Finset.sum_eq_zero fun P hP ↦ ?_
      rw [Finset.mem_filter, Finset.mem_filter] at hP
      exact prod_pairBlockWeight_eq_zero_of_not_isBipartite a b hP.1.2 hP.2
    rw [hzero, add_zero, Finset.filter_filter]
    refine Finset.sum_congr (by ext P; simp [isBipartitePairing]) fun _ _ ↦ rfl
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun γ _ ↦ bipartitePairing γ) ?_ ?_ ?_ ?_
  · intro γ _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, bipartitePairing_isBipartitePairing γ⟩
  · intro γ₁ _ γ₂ _ h
    refine Equiv.ext fun u ↦ ?_
    have hmem : ({Sum.inl u, Sum.inr (γ₁ u)} : Finset (Fin n ⊕ Fin n)) ∈
        (bipartitePairing γ₂).parts := by
      rw [← h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
    simp only [bipartitePairing, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    obtain ⟨u', hu'⟩ := hmem
    have hu1 : Sum.inl u ∈ ({Sum.inl u', Sum.inr (γ₂ u')} : Finset (Fin n ⊕ Fin n)) := by
      rw [hu']; exact Finset.mem_insert_self _ _
    have hu1' : u = u' := by simpa using hu1
    subst hu1'
    have hu2 : Sum.inr (γ₁ u) ∈ ({Sum.inl u, Sum.inr (γ₂ u)} : Finset (Fin n ⊕ Fin n)) := by
      rw [hu']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simpa using hu2
  · intro P hP
    rw [Finset.mem_filter] at hP
    obtain ⟨γ, hγ⟩ := exists_perm_eq_bipartitePairing hP.2
    exact ⟨γ, Finset.mem_univ _, hγ⟩
  · intro γ _
    change (∏ u : Fin n, if a u = b (γ u) then (1 : ℂ) else 0) =
      ∏ B ∈ Finset.univ.image (fun u : Fin n ↦ ({Sum.inl u, Sum.inr (γ u)} : Finset _)),
        pairBlockWeight (wickPairingKernel a b) B
    rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [pairBlockWeight_pair (by simp) (wickPairingKernel_comm a b _ _),
        wickPairingKernel_inl_inr]
    · intro u₁ _ u₂ _ h
      dsimp only at h
      have hin : Sum.inl u₁ ∈ ({Sum.inl u₂, Sum.inr (γ u₂)} : Finset (Fin n ⊕ Fin n)) := by
        rw [← h]; exact Finset.mem_insert_self _ _
      simpa using hin

/-! ### 3. Holomorphic Gauge-Invariant Polynomial Observables -/

/-- Holomorphic gauge-invariant polynomial observable `𝒪_σ(Z)` (eq. 241):
`∑_{i₁,…,iₙ} Z^{i₁}_{i_{σ(1)}} ⋯ Z^{iₙ}_{i_{σ(n)}}`. -/
def matrixObservable {N n : ℕ} (σ : Equiv.Perm (Fin n)) (Z : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∑ f : Fin n → Fin N, ∏ a : Fin n, Z (f a) (f (σ a))

/-- Definitional formula for `matrixObservable`. -/
theorem matrixObservable_def {N n : ℕ} (σ : Equiv.Perm (Fin n)) :
    matrixObservable (N := N) σ = fun Z ↦
      ∑ f : Fin n → Fin N, ∏ a : Fin n, Z (f a) (f (σ a)) := by
  rfl

/-- Evaluation formula for `matrixObservable`. -/
@[simp]
theorem matrixObservable_apply {N n : ℕ} (σ : Equiv.Perm (Fin n))
    (Z : Matrix (Fin N) (Fin N) ℂ) :
    matrixObservable σ Z = ∑ f : Fin n → Fin N, ∏ a : Fin n, Z (f a) (f (σ a)) := by
  rfl

private def permMatrixProdSum {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (σ : Equiv.Perm α) (Z : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∑ f : α → Fin N, ∏ a : α, Z (f a) (f (σ a))

private lemma permMatrixProdSum_permCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {N : ℕ}
    (e : α ≃ β) (σ : Equiv.Perm α) (Z : Matrix (Fin N) (Fin N) ℂ) :
    permMatrixProdSum (e.permCongr σ) Z = permMatrixProdSum σ Z := by
  let φ : (α → Fin N) ≃ (β → Fin N) := Equiv.arrowCongr e (Equiv.refl (Fin N))
  symm
  refine Fintype.sum_equiv φ _ _ fun f ↦ ?_
  refine Fintype.prod_equiv e _ _ fun a ↦ ?_
  simp [φ, Equiv.arrowCongr_apply]

private lemma permMatrixProdSum_sigmaCongrRight {ι : Type*} {α : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {N : ℕ}
    (σ : ∀ i, Equiv.Perm (α i)) (Z : Matrix (Fin N) (Fin N) ℂ) :
    permMatrixProdSum (Equiv.Perm.sigmaCongrRight σ) Z =
      ∏ i : ι, permMatrixProdSum (σ i) Z := by
  let ψ : (∀ i : ι, α i → Fin N) ≃ ((Σ i : ι, α i) → Fin N) :=
    { toFun := fun F x ↦ F x.1 x.2
      invFun := fun f i a ↦ f ⟨i, a⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum : permMatrixProdSum (Equiv.Perm.sigmaCongrRight σ) Z =
      ∑ F : ∀ i : ι, α i → Fin N, ∏ i : ι, ∏ a : α i, Z (F i a) (F i (σ i a)) := by
    dsimp only [permMatrixProdSum]
    refine Fintype.sum_equiv ψ.symm _ _ fun f ↦ ?_
    rw [Fintype.prod_sigma]
    rfl
  rw [hsum]
  dsimp only [permMatrixProdSum]
  exact (Fintype.prod_sum fun i (g : α i → Fin N) ↦ ∏ a : α i, Z (g a) (g (σ i a))).symm

/-- Conjugation invariance of `matrixObservable` (line 244): `𝒪_{γ σ γ⁻¹}(Z) = 𝒪_σ(Z)`. -/
theorem matrixObservable_conj {N n : ℕ} (γ σ : Equiv.Perm (Fin n))
    (Z : Matrix (Fin N) (Fin N) ℂ) :
    matrixObservable (γ * σ * γ⁻¹) Z = matrixObservable σ Z := by
  have heq : γ.permCongr σ = γ * σ * γ⁻¹ := Equiv.ext fun _ ↦ rfl
  have h := permMatrixProdSum_permCongr γ σ Z
  rw [heq] at h
  simpa only [matrixObservable_apply, permMatrixProdSum] using h

/-- Product-over-partition-parts form of the trace-cycle identity for `matrixObservable`. -/
theorem matrixObservable_eq_prod_parts_partition {N n : ℕ} (σ : Equiv.Perm (Fin n))
    (Z : Matrix (Fin N) (Fin N) ℂ) :
    matrixObservable σ Z = (σ.partition.parts.map (fun a ↦ Matrix.trace (Z ^ a))).prod := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let α : Q → Type := fun q ↦ { a : Fin n // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a = q }
  have hpres (q : Q) (a : Fin n) :
      (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (σ a) = q) ↔
        (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a = q) := by
    have hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (σ a) =
        Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a :=
      Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)
    rw [hmk]
  let σq : ∀ q : Q, Equiv.Perm (α q) := fun q ↦ σ.subtypePerm (hpres q)
  let e₀ : (Σ q : Q, α q) ≃ Fin n := Equiv.sigmaFiberEquiv (Quotient.mk _)
  have he_perm : e₀.permCongr (Equiv.Perm.sigmaCongrRight σq) = σ := Equiv.ext fun _ ↦ rfl
  have horb (q : Q) : TauCeti.orbitCount (σq q) = 1 := by
    obtain ⟨x₀, hx₀⟩ := Quotient.mk_surjective q
    have : Nonempty (α q) := ⟨⟨x₀, hx₀⟩⟩
    refine TauCeti.orbitCount_eq_one_of_forall_sameCycle fun x y ↦ ?_
    rw [Equiv.Perm.sameCycle_subtypePerm]
    exact Quotient.exact (x.2.trans y.2.symm)
  have hparts_q (q : Q) : (σq q).partition.parts = {Fintype.card (α q)} := by
    obtain ⟨eq, heq⟩ := TauCeti.exists_equiv_permCongr_eq_finRotate (horb q)
    obtain ⟨x₀, hx₀⟩ := Quotient.mk_surjective q
    have : Nonempty (α q) := ⟨⟨x₀, hx₀⟩⟩
    have h1 := Equiv.Perm.parts_partition_permCongr eq (σq q)
    rw [heq, TauCeti.parts_partition_finRotate (Fintype.card_ne_zero (α := α q))] at h1
    exact h1.symm
  have hobs_q (q : Q) : permMatrixProdSum (σq q) Z = Matrix.trace (Z ^ Fintype.card (α q)) := by
    obtain ⟨eq, heq⟩ := TauCeti.exists_equiv_permCongr_eq_finRotate (horb q)
    obtain ⟨x₀, hx₀⟩ := Quotient.mk_surjective q
    have : Nonempty (α q) := ⟨⟨x₀, hx₀⟩⟩
    rw [← permMatrixProdSum_permCongr eq (σq q) Z, heq, permMatrixProdSum]
    exact (Matrix.trace_pow_eq_sum_prod Z (Fintype.card_ne_zero (α := α q))).symm
  have hparts_sigma : σ.partition.parts =
      (Finset.univ : Finset Q).val.map (fun q ↦ Fintype.card (α q)) := by
    have h1 := Equiv.Perm.parts_partition_permCongr e₀ (Equiv.Perm.sigmaCongrRight σq)
    rw [he_perm, Equiv.Perm.parts_partition_sigmaCongrRight] at h1
    rw [h1]
    simp only [hparts_q, Finset.sum_eq_multiset_sum]
    clear * -
    induction (Finset.univ : Finset Q).val using Multiset.induction_on with
    | empty => simp
    | cons q s ih => simp [ih]
  calc
    matrixObservable σ Z
        = permMatrixProdSum σ Z := by simp [matrixObservable_apply, permMatrixProdSum]
    _ = permMatrixProdSum (e₀.permCongr (Equiv.Perm.sigmaCongrRight σq)) Z := by rw [he_perm]
    _ = ∏ q : Q, permMatrixProdSum (σq q) Z := by
          rw [permMatrixProdSum_permCongr, permMatrixProdSum_sigmaCongrRight]
    _ = ∏ q : Q, Matrix.trace (Z ^ Fintype.card (α q)) :=
          Finset.prod_congr rfl fun q _ ↦ hobs_q q
    _ = (σ.partition.parts.map (fun a ↦ Matrix.trace (Z ^ a))).prod := by
          rw [hparts_sigma, Multiset.map_map]
          rfl

/-- Trace-cycle product identity (eq. 242):
`𝒪_σ(Z) = ∏_{a = 1}^n (tr Z^a)^{C_a(σ)}`, where `C_a(σ) = σ.partition.parts.count a`. -/
theorem matrixObservable_eq_prod_Icc {N n : ℕ} (σ : Equiv.Perm (Fin n))
    (Z : Matrix (Fin N) (Fin N) ℂ) :
    matrixObservable σ Z =
      ∏ a ∈ Finset.Icc 1 n, (Matrix.trace (Z ^ a)) ^ (σ.partition.parts.count a) := by
  rw [matrixObservable_eq_prod_parts_partition]
  have hsub : σ.partition.parts.toFinset ⊆ Finset.Icc 1 n := by
    intro a ha
    rw [Multiset.mem_toFinset] at ha
    have hsum : σ.partition.parts.sum = n := by simpa using σ.partition.parts_sum
    exact Finset.mem_Icc.mpr ⟨σ.partition.parts_pos ha, hsum ▸ Multiset.le_sum_of_mem ha⟩
  have hprod_parts : (σ.partition.parts.map (fun a ↦ Matrix.trace (Z ^ a))).prod =
      ∏ a ∈ σ.partition.parts.toFinset,
        (Matrix.trace (Z ^ a)) ^ (σ.partition.parts.count a) := by
    clear * -
    induction σ.partition.parts using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.toFinset_cons]
      by_cases ha : a ∈ s
      · have hmem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
        rw [Finset.insert_eq_of_mem hmem, ← Finset.mul_prod_erase s.toFinset _ hmem,
          ← Finset.mul_prod_erase s.toFinset _ hmem, Multiset.count_cons_self, pow_succ']
        have hcongr : ∏ x ∈ s.toFinset.erase a,
            (Matrix.trace (Z ^ x)) ^ (a ::ₘ s).count x =
            ∏ x ∈ s.toFinset.erase a, (Matrix.trace (Z ^ x)) ^ s.count x :=
          Finset.prod_congr rfl fun x hx ↦
            by rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
        rw [hcongr]
        ring
      · have hnot : a ∉ s.toFinset := by simpa using ha
        rw [Finset.prod_insert hnot, Multiset.count_cons_self,
          Multiset.count_eq_zero_of_notMem ha, pow_one]
        congr 1
        exact Finset.prod_congr rfl fun x hx ↦
          by rw [Multiset.count_cons_of_ne (fun (h : x = a) ↦ hnot (h ▸ hx))]
  rw [hprod_parts]
  refine Finset.prod_subset hsub fun a _ ha ↦ ?_
  rw [Multiset.count_eq_zero_of_notMem (by simpa using ha), pow_zero]

/-- Cycle-factor and fixed-point product identity for `matrixObservable`:
`𝒪_σ(Z) = (∏ c ∈ σ.cycleFactorsFinset, tr(Z ^ c.support.card)) *`
`(tr Z) ^ (n - σ.support.card)`. -/
theorem matrixObservable_eq_prod_cycleFactorsFinset {N n : ℕ} (σ : Equiv.Perm (Fin n))
    (Z : Matrix (Fin N) (Fin N) ℂ) :
    matrixObservable σ Z =
      (∏ c ∈ σ.cycleFactorsFinset, Matrix.trace (Z ^ c.support.card)) *
        (Matrix.trace Z) ^ (n - σ.support.card) := by
  rw [matrixObservable_eq_prod_parts_partition, Equiv.Perm.parts_partition, Multiset.map_add,
    Multiset.prod_add, Equiv.Perm.cycleType_def, Multiset.map_map,
    ← Finset.prod_eq_multiset_prod]
  congr 1
  simp [Fintype.card_fin]

/-- Gauge invariance under similarity `Z ↦ U * Z * V` whenever `V * U = 1` (in particular
for `U ∈ U(N)` and `V = Uᴴ`). -/
theorem matrixObservable_conj_of_mul_eq_one {N n : ℕ} (σ : Equiv.Perm (Fin n))
    (Z U V : Matrix (Fin N) (Fin N) ℂ) (hVU : V * U = 1) :
    matrixObservable σ (U * Z * V) = matrixObservable σ Z := by
  rw [matrixObservable_eq_prod_Icc, matrixObservable_eq_prod_Icc]
  refine Finset.prod_congr rfl fun a ha ↦ ?_
  cases a with
  | zero => simp at ha
  | succ k =>
    have hpow : ∀ m : ℕ, (U * Z * V) ^ (m + 1) = U * Z ^ (m + 1) * V := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih]
        calc
          U * Z ^ (m + 1) * V * (U * Z * V)
              = U * Z ^ (m + 1) * (V * U) * Z * V := by simp [Matrix.mul_assoc]
          _ = U * (Z ^ (m + 1) * Z) * V := by simp [hVU, Matrix.mul_assoc]
          _ = U * Z ^ (m + 1 + 1) * V := by rw [← pow_succ]
    rw [hpow k, Matrix.trace_mul_cycle, hVU, Matrix.one_mul]

/-- Unitary gauge invariance (line 239): `𝒪_σ(U Z U†) = 𝒪_σ(Z)` for `U ∈ U(N)`. -/
theorem matrixObservable_conj_unitary {N n : ℕ} (σ : Equiv.Perm (Fin n))
    (Z : Matrix (Fin N) (Fin N) ℂ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    matrixObservable σ (U.1 * Z * U.1ᴴ) = matrixObservable σ Z := by
  refine matrixObservable_conj_of_mul_eq_one σ Z U.1 U.1ᴴ ?_
  simpa [Matrix.star_eq_conjTranspose] using U.2.1

/-! ### 4. Two-Point Correlator, Conjugacy-Class and Worldsheet Expansions -/

/-- Number of cycles (including fixed points) of any permutation in conjugacy class `C`. -/
def conjClassOrbitCount {n : ℕ} (C : ConjClasses (Equiv.Perm (Fin n))) : ℕ :=
  Quotient.lift TauCeti.orbitCount
    (fun _ _ h ↦ by obtain ⟨g, rfl⟩ := isConj_iff.mp h; exact (TauCeti.orbitCount_conj g _).symm)
    C

/-- Definitional formula for `conjClassOrbitCount`. -/
theorem conjClassOrbitCount_def {n : ℕ} (C : ConjClasses (Equiv.Perm (Fin n))) :
    conjClassOrbitCount C =
      Quotient.lift TauCeti.orbitCount
        (fun x _ h ↦ by
          obtain ⟨g, rfl⟩ := isConj_iff.mp h
          exact (TauCeti.orbitCount_conj g x).symm)
        C := by
  rfl

/-- On a represented conjugacy class `ConjClasses.mk σ`, `conjClassOrbitCount` equals
`TauCeti.orbitCount σ`. -/
@[simp]
theorem conjClassOrbitCount_mk {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    conjClassOrbitCount (ConjClasses.mk σ) = TauCeti.orbitCount σ := by
  rfl

/-- The finite set of permutations in a conjugacy class `C` of `Equiv.Perm (Fin n)`. -/
def conjClassFinset {n : ℕ} (C : ConjClasses (Equiv.Perm (Fin n))) :
    Finset (Equiv.Perm (Fin n)) :=
  Quotient.lift
    (fun σ : Equiv.Perm (Fin n) ↦ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦
      τ.partition = σ.partition))
    (fun _ _ h ↦ by
      ext τ
      simp [Equiv.Perm.partition_eq_of_isConj.mp h])
    C

/-- Definitional formula for `conjClassFinset`. -/
theorem conjClassFinset_def {n : ℕ} (C : ConjClasses (Equiv.Perm (Fin n))) :
    conjClassFinset C =
      Quotient.lift
        (fun σ : Equiv.Perm (Fin n) ↦ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦
          τ.partition = σ.partition))
        (fun _ _ h ↦ by
          ext τ
          simp [Equiv.Perm.partition_eq_of_isConj.mp h])
        C := by
  rfl

/-- Membership in `conjClassFinset C` coincides with membership in `C.carrier`. -/
@[simp]
theorem mem_conjClassFinset {n : ℕ} {C : ConjClasses (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ conjClassFinset C ↔ σ ∈ C.carrier := by
  obtain ⟨τ, rfl⟩ := ConjClasses.exists_rep C
  change σ ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π.partition = τ.partition) ↔
    σ ∈ (ConjClasses.mk τ).carrier
  rw [Finset.mem_filter, ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
    Equiv.Perm.partition_eq_of_isConj]
  simp

/-- Cardinality of `conjClassFinset C` equals `Nat.card C.carrier`. -/
theorem card_conjClassFinset {n : ℕ} (C : ConjClasses (Equiv.Perm (Fin n))) :
    (conjClassFinset C).card = Nat.card C.carrier := by
  classical
  rw [← Fintype.card_coe (conjClassFinset C), Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_conjClassFinset)

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma matrixObservable_mul_conjTranspose_eq_sum {N n : ℕ}
    (σ₁ σ₂ : Equiv.Perm (Fin n)) (Z : Fin N × Fin N → ℂ) :
    matrixObservable σ₁ (Matrix.of (Function.curry Z)) *
        matrixObservable σ₂ (Matrix.of (Function.curry Z))ᴴ =
      ∑ f : Fin n → Fin N, ∑ g : Fin n → Fin N,
        (∏ u : Fin n, Z (f u, f (σ₁ u))) * (∏ v : Fin n, star (Z (g (σ₂ v), g v))) := by
  simp only [matrixObservable_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Function.curry_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.mul_sum _ _ _

/-- Integrability of the two-point product `𝒪_{σ₁}(Z) 𝒪_{σ₂}(Z†)` under
`complexMatrixGaussianMeasure N`. -/
theorem integrable_matrixObservable_mul_conjTranspose (N : ℕ) {n : ℕ}
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    Integrable (fun Z : Fin N × Fin N → ℂ ↦
        matrixObservable σ₁ (Matrix.of (Function.curry Z)) *
          matrixObservable σ₂ (Matrix.of (Function.curry Z))ᴴ)
      (complexMatrixGaussianMeasure N) := by
  simp_rw [matrixObservable_mul_conjTranspose_eq_sum]
  refine integrable_finset_sum' _ fun f _ ↦ integrable_finset_sum' _ fun g _ ↦ ?_
  exact integrable_prod_mul_prod_conj_complexMatrixGaussianMeasure N
    (fun u ↦ (f u, f (σ₁ u))) (fun v ↦ (g (σ₂ v), g v))

private lemma card_fixed_perm_eq_pow_orbitCount {N n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun f : Fin n → Fin N ↦ ∀ u : Fin n, f u = f (τ u)).card =
      N ^ TauCeti.orbitCount τ := by
  classical
  have heq : (Finset.univ.filter fun f : Fin n → Fin N ↦ ∀ u : Fin n, f u = f (τ u)).card =
      Fintype.card { f : Fin n → Fin N // f ∘ τ = f } := by
    rw [Fintype.card_subtype]
    congr 1
    ext f
    simp [funext_iff, eq_comm]
  rw [heq, ← Fintype.card_congr (TauCeti.invariantColouringEquiv (σ := Fin N) τ),
    Fintype.card_fun, Fintype.card_fin,
    ← Nat.card_eq_fintype_card (α := Quotient (Equiv.Perm.SameCycle.setoid τ)),
    ← TauCeti.orbitCount_def]

private lemma sum_prod_eq_pow_orbitCount {N n : ℕ} (σ₁ σ₂ γ : Equiv.Perm (Fin n)) :
    ∑ f : Fin n → Fin N, ∑ g : Fin n → Fin N,
      (∏ u : Fin n,
        if (f u, f (σ₁ u)) = (g (σ₂ (γ u)), g (γ u)) then (1 : ℂ) else 0) =
      (N : ℂ) ^ TauCeti.orbitCount (σ₁ * γ⁻¹ * σ₂ * γ) := by
  classical
  have hprod (f g : Fin n → Fin N) :
      (∏ u : Fin n, if (f u, f (σ₁ u)) = (g (σ₂ (γ u)), g (γ u)) then (1 : ℂ) else 0) =
        if ∀ u : Fin n, f u = g (σ₂ (γ u)) ∧ f (σ₁ u) = g (γ u) then (1 : ℂ) else 0 := by
    by_cases h : ∀ u : Fin n, f u = g (σ₂ (γ u)) ∧ f (σ₁ u) = g (γ u)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
      refine Finset.prod_eq_one fun u _ ↦ ?_
      exact ite_eq_left_iff.mpr fun hn ↦ absurd (Prod.ext (h u).1 (h u).2) hn
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
      push Not at h
      obtain ⟨u, hu⟩ := h
      refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
      refine ite_eq_right_iff.mpr fun hpair ↦ ?_
      rw [Prod.mk.injEq] at hpair
      exact absurd hpair.2 (hu hpair.1)
  simp_rw [hprod]
  have hfg (f : Fin n → Fin N) :
      (∑ g : Fin n → Fin N,
        if ∀ u : Fin n, f u = g (σ₂ (γ u)) ∧ f (σ₁ u) = g (γ u) then (1 : ℂ) else 0) =
        if ∀ u : Fin n, f u = f ((σ₁ * γ⁻¹ * σ₂ * γ) u) then (1 : ℂ) else 0 := by
    by_cases hf : ∀ u : Fin n, f u = f ((σ₁ * γ⁻¹ * σ₂ * γ) u)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hf hn)]
      have huniq : ∃! g : Fin n → Fin N,
          ∀ u : Fin n, f u = g (σ₂ (γ u)) ∧ f (σ₁ u) = g (γ u) := by
        refine ⟨fun w ↦ f (σ₁ (γ⁻¹ w)), fun u ↦ ⟨?_, ?_⟩, fun g hg ↦ ?_⟩
        · simpa [Equiv.Perm.mul_apply] using hf u
        · simp
        · refine funext fun w ↦ ?_
          have hw := (hg (γ⁻¹ w)).2
          have hγ : γ (γ⁻¹ w) = w := Equiv.apply_symm_apply γ w
          rw [hγ] at hw
          exact hw.symm
      obtain ⟨g₀, hg₀, huniq_g⟩ := huniq
      rw [Finset.sum_eq_single g₀]
      · exact ite_eq_left_iff.mpr fun hn ↦ absurd hg₀ hn
      · intro g _ hne
        exact ite_eq_right_iff.mpr fun hg ↦ absurd (huniq_g g hg) hne
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hf)]
      refine Finset.sum_eq_zero fun g _ ↦ ite_eq_right_iff.mpr fun hg ↦ False.elim (hf fun u ↦ ?_)
      have h1 := (hg u).1
      have h2 := (hg (γ⁻¹ (σ₂ (γ u)))).2
      have hγ : γ (γ⁻¹ (σ₂ (γ u))) = σ₂ (γ u) := Equiv.apply_symm_apply γ _
      rw [hγ] at h2
      simpa [Equiv.Perm.mul_apply] using h1.trans h2.symm
  simp_rw [hfg, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_fixed_perm_eq_pow_orbitCount, Nat.cast_pow]

/-- Two-point correlator formula:
`⟨𝒪_{σ₁}(Z) 𝒪_{σ₂}(Z†)⟩ = ∑_{γ ∈ Sₙ} N^{C(σ₁ γ σ₂ γ⁻¹)}`. -/
theorem integral_matrixObservable_mul_conjTranspose (N : ℕ) {n : ℕ}
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    ∫ Z : Fin N × Fin N → ℂ,
        matrixObservable σ₁ (Matrix.of (Function.curry Z)) *
          matrixObservable σ₂ (Matrix.of (Function.curry Z))ᴴ
        ∂(complexMatrixGaussianMeasure N) =
      ∑ γ : Equiv.Perm (Fin n), (N : ℂ) ^ (TauCeti.orbitCount (σ₁ * γ * σ₂ * γ⁻¹)) := by
  simp_rw [matrixObservable_mul_conjTranspose_eq_sum]
  rw [integral_finset_sum' _ fun f _ ↦ integrable_finset_sum' _ fun g _ ↦
    integrable_prod_mul_prod_conj_complexMatrixGaussianMeasure N _ _]
  simp_rw [integral_finset_sum' _ fun g _ ↦
    integrable_prod_mul_prod_conj_complexMatrixGaussianMeasure N _ _]
  simp_rw [integral_prod_mul_prod_conj_complexMatrixGaussianMeasure]
  have hswap1 (f : Fin n → Fin N) :
      (∑ g : Fin n → Fin N, ∑ γ : Equiv.Perm (Fin n),
          ∏ u : Fin n, if (f u, f (σ₁ u)) = (g (σ₂ (γ u)), g (γ u)) then (1 : ℂ) else 0) =
        ∑ γ : Equiv.Perm (Fin n), ∑ g : Fin n → Fin N,
          ∏ u : Fin n, if (f u, f (σ₁ u)) = (g (σ₂ (γ u)), g (γ u)) then (1 : ℂ) else 0 :=
    Finset.sum_comm
  calc
    ∑ f : Fin n → Fin N, ∑ g : Fin n → Fin N, ∑ γ : Equiv.Perm (Fin n),
        ∏ u : Fin n, (if (f u, f (σ₁ u)) = (g (σ₂ (γ u)), g (γ u)) then (1 : ℂ) else 0)
        = ∑ f : Fin n → Fin N, ∑ γ : Equiv.Perm (Fin n), ∑ g : Fin n → Fin N,
            ∏ u : Fin n,
              (if (f u, f (σ₁ u)) = (g (σ₂ (γ u)), g (γ u)) then (1 : ℂ) else 0) :=
          Finset.sum_congr rfl fun f _ ↦ hswap1 f
    _ = ∑ γ : Equiv.Perm (Fin n), ∑ f : Fin n → Fin N, ∑ g : Fin n → Fin N,
          ∏ u : Fin n,
            (if (f u, f (σ₁ u)) = (g (σ₂ (γ u)), g (γ u)) then (1 : ℂ) else 0) :=
          Finset.sum_comm
    _ = ∑ γ : Equiv.Perm (Fin n), (N : ℂ) ^ TauCeti.orbitCount (σ₁ * γ⁻¹ * σ₂ * γ) :=
          Finset.sum_congr rfl fun γ _ ↦ sum_prod_eq_pow_orbitCount σ₁ σ₂ γ
    _ = ∑ γ : Equiv.Perm (Fin n), (N : ℂ) ^ TauCeti.orbitCount (σ₁ * γ * σ₂ * γ⁻¹) := by
          refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun γ ↦ ?_
          simp

/-- Delta-constraint triple-sum form (eq. 254):
`⟨𝒪_{σ₁}(Z) 𝒪_{σ₂}(Z†)⟩ = ∑_{σ₃, γ ∈ Sₙ} δ(σ₁ γ σ₂ γ⁻¹ σ₃) N^{C(σ₃)}`. -/
theorem integral_matrixObservable_mul_conjTranspose_eq_triple_sum (N : ℕ) {n : ℕ}
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    ∫ Z : Fin N × Fin N → ℂ,
        matrixObservable σ₁ (Matrix.of (Function.curry Z)) *
          matrixObservable σ₂ (Matrix.of (Function.curry Z))ᴴ
        ∂(complexMatrixGaussianMeasure N) =
      ∑ σ₃ : Equiv.Perm (Fin n), ∑ γ : Equiv.Perm (Fin n),
        (if σ₁ * γ * σ₂ * γ⁻¹ * σ₃ = 1 then (1 : ℂ) else 0) *
          (N : ℂ) ^ (TauCeti.orbitCount σ₃) := by
  rw [integral_matrixObservable_mul_conjTranspose, Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.sum_eq_single (σ₁ * γ * σ₂ * γ⁻¹)⁻¹]
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (mul_inv_cancel _) hn), one_mul,
      Equiv.Perm.orbitCount_inv]
  · intro σ₃ _ hne
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (eq_inv_of_mul_eq_one_right hp) hne), zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma sum_conj_eq_factorial_div_card_mul_sum {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (g : Equiv.Perm (Fin n) → ℂ) :
    (Nat.card (ConjClasses.mk σ).carrier : ℂ) * ∑ γ : Equiv.Perm (Fin n), g (γ * σ * γ⁻¹) =
      (n.factorial : ℂ) * ∑ σ' ∈ conjClassFinset (ConjClasses.mk σ), g σ' := by
  have hfib_card : ∀ σ' ∈ conjClassFinset (ConjClasses.mk σ),
      (Finset.univ.filter fun γ : Equiv.Perm (Fin n) ↦ γ * σ * γ⁻¹ = σ').card =
        (Finset.univ.filter fun α : Equiv.Perm (Fin n) ↦ α * σ * α⁻¹ = σ).card := by
    intro σ' hσ'
    rw [mem_conjClassFinset, ConjClasses.mem_carrier_iff_mk_eq,
      ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff] at hσ'
    obtain ⟨τ, hτ⟩ := hσ'
    refine Finset.card_bij (fun γ _ ↦ τ⁻¹ * γ) ?_ ?_ ?_
    · intro γ hγ
      rw [Finset.mem_filter] at hγ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      calc
        τ⁻¹ * γ * σ * (τ⁻¹ * γ)⁻¹ = τ⁻¹ * (γ * σ * γ⁻¹) * τ := by group
        _ = τ⁻¹ * σ' * τ := by rw [hγ.2]
        _ = σ := by rw [← hτ]; group
    · intro γ₁ _ γ₂ _ h; exact mul_left_cancel h
    · intro α hα
      rw [Finset.mem_filter] at hα
      refine ⟨τ * α, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by group⟩
      calc
        τ * α * σ * (τ * α)⁻¹ = τ * (α * σ * α⁻¹) * τ⁻¹ := by group
        _ = τ * σ * τ⁻¹ := by rw [hα.2]
        _ = σ' := hτ
  let k₀ := (Finset.univ.filter fun α : Equiv.Perm (Fin n) ↦ α * σ * α⁻¹ = σ).card
  have hsum_eq (h : Equiv.Perm (Fin n) → ℂ) :
      ∑ γ : Equiv.Perm (Fin n), h (γ * σ * γ⁻¹) =
        (k₀ : ℂ) * ∑ σ' ∈ conjClassFinset (ConjClasses.mk σ), h σ' := by
    have hsplit := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := conjClassFinset (ConjClasses.mk σ)) (g := fun γ ↦ γ * σ * γ⁻¹)
      (fun γ _ ↦ by
        rw [mem_conjClassFinset, ConjClasses.mem_carrier_iff_mk_eq,
          ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff]
        exact ⟨γ, rfl⟩) (fun γ ↦ h (γ * σ * γ⁻¹))
    rw [← hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ' hσ' ↦ ?_
    rw [Finset.sum_congr rfl fun γ hγ ↦ by rw [(Finset.mem_filter.mp hγ).2],
      Finset.sum_const, nsmul_eq_mul, hfib_card σ' hσ']
  have hk0 : (k₀ : ℂ) * (Nat.card (ConjClasses.mk σ).carrier : ℂ) = (n.factorial : ℂ) := by
    have h1 := hsum_eq (fun _ ↦ 1)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_one, card_conjClassFinset] at h1
    exact h1.symm
  calc
    (Nat.card (ConjClasses.mk σ).carrier : ℂ) * ∑ γ : Equiv.Perm (Fin n), g (γ * σ * γ⁻¹)
        = ((k₀ : ℂ) * (Nat.card (ConjClasses.mk σ).carrier : ℂ)) *
            ∑ σ' ∈ conjClassFinset (ConjClasses.mk σ), g σ' := by
          rw [hsum_eq g]; ring
    _ = (n.factorial : ℂ) * ∑ σ' ∈ conjClassFinset (ConjClasses.mk σ), g σ' := by rw [hk0]

/-- Conjugacy-class form of the two-point correlator (eqs. 255–256). -/
theorem integral_matrixObservable_mul_conjTranspose_eq_conjClasses (N : ℕ) {n : ℕ}
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    ∫ Z : Fin N × Fin N → ℂ,
        matrixObservable σ₁ (Matrix.of (Function.curry Z)) *
          matrixObservable σ₂ (Matrix.of (Function.curry Z))ᴴ
        ∂(complexMatrixGaussianMeasure N) =
      ((n.factorial : ℂ) /
          ((Nat.card (ConjClasses.mk σ₁).carrier : ℂ) *
            (Nat.card (ConjClasses.mk σ₂).carrier : ℂ))) *
        ∑ σ₁' ∈ conjClassFinset (ConjClasses.mk σ₁),
          ∑ σ₂' ∈ conjClassFinset (ConjClasses.mk σ₂),
            ∑ σ₃ : Equiv.Perm (Fin n),
              (if σ₁' * σ₂' * σ₃ = 1 then (1 : ℂ) else 0) *
                (N : ℂ) ^ (TauCeti.orbitCount σ₃) := by
  classical
  have hc1 : (Nat.card (ConjClasses.mk σ₁).carrier : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨σ₁, ConjClasses.mem_carrier_mk⟩⟩).ne'
  have hc2 : (Nat.card (ConjClasses.mk σ₂).carrier : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨σ₂, ConjClasses.mem_carrier_mk⟩⟩).ne'
  have hsum_const : ∀ σ₁' ∈ conjClassFinset (ConjClasses.mk σ₁),
      (∑ σ₂' ∈ conjClassFinset (ConjClasses.mk σ₂),
          (N : ℂ) ^ TauCeti.orbitCount (σ₁' * σ₂')) =
        ∑ σ₂' ∈ conjClassFinset (ConjClasses.mk σ₂),
          (N : ℂ) ^ TauCeti.orbitCount (σ₁ * σ₂') := by
    intro σ₁' hσ₁'
    rw [mem_conjClassFinset, ConjClasses.mem_carrier_iff_mk_eq,
      ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff] at hσ₁'
    obtain ⟨μ, rfl⟩ := hσ₁'
    refine Finset.sum_bij (fun σ₂' _ ↦ μ⁻¹ * σ₂' * μ) ?_ ?_ ?_ ?_
    · intro σ₂' hσ₂'
      rw [mem_conjClassFinset, ConjClasses.mem_carrier_iff_mk_eq,
        ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff] at hσ₂' ⊢
      obtain ⟨τ, rfl⟩ := hσ₂'
      exact ⟨μ⁻¹ * τ, by group⟩
    · intro x _ y _ h
      have h' := congrArg (fun z ↦ μ * z * μ⁻¹) h
      simpa using h'
    · intro σ₂'' hσ₂''
      rw [mem_conjClassFinset, ConjClasses.mem_carrier_iff_mk_eq,
        ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff] at hσ₂''
      obtain ⟨τ, rfl⟩ := hσ₂''
      refine ⟨μ * (τ * σ₂ * τ⁻¹) * μ⁻¹, ?_, by group⟩
      rw [mem_conjClassFinset, ConjClasses.mem_carrier_iff_mk_eq,
        ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff]
      exact ⟨μ * τ, by group⟩
    · intro σ₂' _
      have hconj : μ⁻¹ * (μ * σ₁ * μ⁻¹ * σ₂') * (μ⁻¹)⁻¹ = σ₁ * (μ⁻¹ * σ₂' * μ) := by group
      rw [← TauCeti.orbitCount_conj μ⁻¹ (μ * σ₁ * μ⁻¹ * σ₂'), hconj]
  have htriple (σ₁' σ₂' : Equiv.Perm (Fin n)) :
      (∑ σ₃ : Equiv.Perm (Fin n),
        (if σ₁' * σ₂' * σ₃ = 1 then (1 : ℂ) else 0) * (N : ℂ) ^ TauCeti.orbitCount σ₃) =
        (N : ℂ) ^ TauCeti.orbitCount (σ₁' * σ₂') := by
    rw [Finset.sum_eq_single (σ₁' * σ₂')⁻¹]
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (mul_inv_cancel _) hn), one_mul,
        Equiv.Perm.orbitCount_inv]
    · intro σ₃ _ hne
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (eq_inv_of_mul_eq_one_right hp) hne), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [htriple]
  rw [integral_matrixObservable_mul_conjTranspose, Finset.sum_congr rfl hsum_const,
    Finset.sum_const, nsmul_eq_mul, card_conjClassFinset,
    div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hc1 hc2)]
  have h2 := sum_conj_eq_factorial_div_card_mul_sum σ₂
    (fun σ₂' ↦ (N : ℂ) ^ TauCeti.orbitCount (σ₁ * σ₂'))
  calc
    (∑ γ : Equiv.Perm (Fin n), (N : ℂ) ^ TauCeti.orbitCount (σ₁ * γ * σ₂ * γ⁻¹)) *
        ((Nat.card (ConjClasses.mk σ₁).carrier : ℂ) *
          (Nat.card (ConjClasses.mk σ₂).carrier : ℂ))
        = (Nat.card (ConjClasses.mk σ₁).carrier : ℂ) *
            ((Nat.card (ConjClasses.mk σ₂).carrier : ℂ) *
              ∑ γ : Equiv.Perm (Fin n), (N : ℂ) ^ TauCeti.orbitCount (σ₁ * (γ * σ₂ * γ⁻¹))) := by
          simp_rw [mul_assoc]; ring
    _ = (n.factorial : ℂ) * ((Nat.card (ConjClasses.mk σ₁).carrier : ℂ) *
          ∑ σ₂' ∈ conjClassFinset (ConjClasses.mk σ₂),
            (N : ℂ) ^ TauCeti.orbitCount (σ₁ * σ₂')) := by
          rw [h2]; ring

/-- Partitioned conjugacy-class form of the two-point correlator (eqs. 260–263). -/
theorem integral_matrixObservable_mul_conjTranspose_eq_sum_conjClass (N : ℕ) {n : ℕ}
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    ∫ Z : Fin N × Fin N → ℂ,
        matrixObservable σ₁ (Matrix.of (Function.curry Z)) *
          matrixObservable σ₂ (Matrix.of (Function.curry Z))ᴴ
        ∂(complexMatrixGaussianMeasure N) =
      ((n.factorial : ℂ) /
          ((Nat.card (ConjClasses.mk σ₁).carrier : ℂ) *
            (Nat.card (ConjClasses.mk σ₂).carrier : ℂ))) *
        ∑ σ₁' ∈ conjClassFinset (ConjClasses.mk σ₁),
          ∑ σ₂' ∈ conjClassFinset (ConjClasses.mk σ₂),
            ∑ C₃ : ConjClasses (Equiv.Perm (Fin n)),
              ∑ σ₃ ∈ conjClassFinset C₃,
                (if σ₁' * σ₂' * σ₃ = 1 then (1 : ℂ) else 0) *
                  (N : ℂ) ^ (conjClassOrbitCount C₃) := by
  classical
  rw [integral_matrixObservable_mul_conjTranspose_eq_conjClasses]
  congr 1
  refine Finset.sum_congr rfl fun σ₁' _ ↦ Finset.sum_congr rfl fun σ₂' _ ↦ ?_
  symm
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin n))) ConjClasses.mk
    (fun σ₃ ↦ (if σ₁' * σ₂' * σ₃ = 1 then (1 : ℂ) else 0) * (N : ℂ) ^ (TauCeti.orbitCount σ₃))]
  refine Finset.sum_congr rfl fun C₃ _ ↦ ?_
  have hfib : Finset.univ.filter (fun σ₃ : Equiv.Perm (Fin n) ↦ ConjClasses.mk σ₃ = C₃) =
      conjClassFinset C₃ := by
    ext σ₃
    simp [ConjClasses.mem_carrier_iff_mk_eq]
  rw [hfib]
  refine Finset.sum_congr rfl fun σ₃ hσ₃ ↦ ?_
  rw [mem_conjClassFinset, ConjClasses.mem_carrier_iff_mk_eq] at hσ₃
  rw [← hσ₃, conjClassOrbitCount_mk]

/-- Normalized worldsheet / Belyi correlator `corrWS` (eqs. 267–269). -/
def normalizedWorldsheetCorrelator (N : ℕ) {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) : ℂ :=
  (N : ℂ) ^ (-(n : ℤ)) *
    ((N : ℂ) ^ (TauCeti.orbitCount σ₁ + TauCeti.orbitCount σ₂) *
      (Nat.card (ConjClasses.mk σ₁).carrier : ℂ) *
      (Nat.card (ConjClasses.mk σ₂).carrier : ℂ) /
        ((n.factorial : ℂ) * (n.factorial : ℂ))) *
    ∫ Z : Fin N × Fin N → ℂ,
      matrixObservable σ₁ (Matrix.of (Function.curry Z)) *
        matrixObservable σ₂ (Matrix.of (Function.curry Z))ᴴ
      ∂(complexMatrixGaussianMeasure N)

/-- Definitional formula for `normalizedWorldsheetCorrelator`. -/
theorem normalizedWorldsheetCorrelator_def (N : ℕ) {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    normalizedWorldsheetCorrelator N σ₁ σ₂ =
      (N : ℂ) ^ (-(n : ℤ)) *
        ((N : ℂ) ^ (TauCeti.orbitCount σ₁ + TauCeti.orbitCount σ₂) *
          (Nat.card (ConjClasses.mk σ₁).carrier : ℂ) *
          (Nat.card (ConjClasses.mk σ₂).carrier : ℂ) /
            ((n.factorial : ℂ) * (n.factorial : ℂ))) *
        ∫ Z : Fin N × Fin N → ℂ,
          matrixObservable σ₁ (Matrix.of (Function.curry Z)) *
            matrixObservable σ₂ (Matrix.of (Function.curry Z))ᴴ
          ∂(complexMatrixGaussianMeasure N) := by
  rfl

/-- Normalized worldsheet / Belyi map sum expansion (eqs. 267–273) for `N ≠ 0`. -/
theorem normalizedWorldsheetCorrelator_eq_belyi_sum {N n : ℕ} (hN : N ≠ 0)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    normalizedWorldsheetCorrelator N σ₁ σ₂ =
      ∑ C₃ : ConjClasses (Equiv.Perm (Fin n)), (1 / (n.factorial : ℂ)) *
        ∑ σ₁' ∈ conjClassFinset (ConjClasses.mk σ₁),
          ∑ σ₂' ∈ conjClassFinset (ConjClasses.mk σ₂),
            ∑ σ₃ ∈ conjClassFinset C₃,
              (if σ₁' * σ₂' * σ₃ = 1 then (1 : ℂ) else 0) *
                (N : ℂ) ^ ((conjClassOrbitCount (ConjClasses.mk σ₁) : ℤ) +
                  conjClassOrbitCount (ConjClasses.mk σ₂) + conjClassOrbitCount C₃ - n) := by
  classical
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hc1 : (Nat.card (ConjClasses.mk σ₁).carrier : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨σ₁, ConjClasses.mem_carrier_mk⟩⟩).ne'
  have hc2 : (Nat.card (ConjClasses.mk σ₂).carrier : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨σ₂, ConjClasses.mem_carrier_mk⟩⟩).ne'
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [normalizedWorldsheetCorrelator_def,
    integral_matrixObservable_mul_conjTranspose_eq_sum_conjClass]
  have hpref : (N : ℂ) ^ (-(n : ℤ)) *
      ((N : ℂ) ^ (TauCeti.orbitCount σ₁ + TauCeti.orbitCount σ₂) *
        (Nat.card (ConjClasses.mk σ₁).carrier : ℂ) *
        (Nat.card (ConjClasses.mk σ₂).carrier : ℂ) /
          ((n.factorial : ℂ) * (n.factorial : ℂ))) *
      ((n.factorial : ℂ) /
        ((Nat.card (ConjClasses.mk σ₁).carrier : ℂ) *
          (Nat.card (ConjClasses.mk σ₂).carrier : ℂ))) =
      (1 / (n.factorial : ℂ)) *
        (N : ℂ) ^ ((TauCeti.orbitCount σ₁ : ℤ) + TauCeti.orbitCount σ₂ - n) := by
    have hzpow : (N : ℂ) ^ (-(n : ℤ)) *
        (N : ℂ) ^ (TauCeti.orbitCount σ₁ + TauCeti.orbitCount σ₂) =
        (N : ℂ) ^ ((TauCeti.orbitCount σ₁ : ℤ) + TauCeti.orbitCount σ₂ - n) := by
      rw [← zpow_natCast (N : ℂ), ← zpow_add₀ hNC]
      congr 1; omega
    rw [← hzpow]
    field_simp [hc1, hc2, hfac]
  rw [← mul_assoc, hpref]
  have hswap : ∀ σ₁' ∈ conjClassFinset (ConjClasses.mk σ₁),
      (∑ σ₂' ∈ conjClassFinset (ConjClasses.mk σ₂),
          ∑ C₃ : ConjClasses (Equiv.Perm (Fin n)),
            ∑ σ₃ ∈ conjClassFinset C₃,
              (if σ₁' * σ₂' * σ₃ = 1 then (1 : ℂ) else 0) *
                (N : ℂ) ^ conjClassOrbitCount C₃) =
        ∑ C₃ : ConjClasses (Equiv.Perm (Fin n)),
          ∑ σ₂' ∈ conjClassFinset (ConjClasses.mk σ₂),
            ∑ σ₃ ∈ conjClassFinset C₃,
              (if σ₁' * σ₂' * σ₃ = 1 then (1 : ℂ) else 0) *
                (N : ℂ) ^ conjClassOrbitCount C₃ :=
    fun _ _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl hswap, Finset.sum_comm, mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₃ _ ↦ ?_
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ₁' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ₂' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ₃ _ ↦ ?_
  simp only [conjClassOrbitCount_mk]
  have hzpow3 : (N : ℂ) ^ ((TauCeti.orbitCount σ₁ : ℤ) + TauCeti.orbitCount σ₂ - n) *
      (N : ℂ) ^ conjClassOrbitCount C₃ =
      (N : ℂ) ^ ((TauCeti.orbitCount σ₁ : ℤ) + TauCeti.orbitCount σ₂ +
        conjClassOrbitCount C₃ - n) := by
    rw [← zpow_natCast (N : ℂ), ← zpow_add₀ hNC]
    congr 1; omega
  rw [← hzpow3]; ring

/-- Riemann–Hurwitz / Euler characteristic relation matching `TauCeti.PermutationTriple.eulerChar`
for `TauCeti.PermutationTriple.ofTwo σ₁' σ₂'`. -/
theorem permutationTriple_eulerChar_eq_conjClassOrbitCount {n : ℕ}
    {C₁ C₂ C₃ : ConjClasses (Equiv.Perm (Fin n))} {σ₁' σ₂' σ₃ : Equiv.Perm (Fin n)}
    (h1 : σ₁' ∈ C₁.carrier) (h2 : σ₂' ∈ C₂.carrier) (h3 : σ₃ ∈ C₃.carrier)
    (hprod : σ₁' * σ₂' * σ₃ = 1) :
    (TauCeti.PermutationTriple.ofTwo σ₁' σ₂').eulerChar =
      (conjClassOrbitCount C₁ : ℤ) + conjClassOrbitCount C₂ + conjClassOrbitCount C₃ - n := by
  rw [ConjClasses.mem_carrier_iff_mk_eq] at h1 h2 h3
  subst h1 h2 h3
  rw [TauCeti.PermutationTriple.eulerChar_def, TauCeti.PermutationTriple.ofTwo_σ0,
    TauCeti.PermutationTriple.ofTwo_σ1, TauCeti.PermutationTriple.ofTwo_σinf,
    Equiv.Perm.orbitCount_inv, TauCeti.orbitCount_mul_comm σ₂' σ₁']
  have hσ₃ : σ₃ = (σ₁' * σ₂')⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hprod)
  rw [conjClassOrbitCount_mk, conjClassOrbitCount_mk, conjClassOrbitCount_mk, hσ₃,
    Equiv.Perm.orbitCount_inv]

/-- Worldsheet genus relation (eq. 276) `2 - 2h = C(𝒞₁) + C(𝒞₂) + C(𝒞₃) - n` for a
connected triple `TauCeti.PermutationTriple.ofTwo σ₁' σ₂'`. -/
theorem two_sub_two_mul_genus_eq_conjClassOrbitCount {n : ℕ}
    {C₁ C₂ C₃ : ConjClasses (Equiv.Perm (Fin n))} {σ₁' σ₂' σ₃ : Equiv.Perm (Fin n)}
    (h1 : σ₁' ∈ C₁.carrier) (h2 : σ₂' ∈ C₂.carrier) (h3 : σ₃ ∈ C₃.carrier)
    (hprod : σ₁' * σ₂' * σ₃ = 1)
    (hconn : (TauCeti.PermutationTriple.ofTwo σ₁' σ₂').IsConnected) :
    2 - 2 * ((TauCeti.PermutationTriple.ofTwo σ₁' σ₂').genus : ℤ) =
      (conjClassOrbitCount C₁ : ℤ) + conjClassOrbitCount C₂ + conjClassOrbitCount C₃ - n := by
  rw [hconn.two_sub_two_mul_genus,
    permutationTriple_eulerChar_eq_conjClassOrbitCount h1 h2 h3 hprod]

/-- Worldsheet Belyi expansion written directly with `TauCeti.PermutationTriple.eulerChar`. -/
theorem normalizedWorldsheetCorrelator_eq_eulerChar_sum {N n : ℕ} (hN : N ≠ 0)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    normalizedWorldsheetCorrelator N σ₁ σ₂ =
      ∑ C₃ : ConjClasses (Equiv.Perm (Fin n)), (1 / (n.factorial : ℂ)) *
        ∑ σ₁' ∈ conjClassFinset (ConjClasses.mk σ₁),
          ∑ σ₂' ∈ conjClassFinset (ConjClasses.mk σ₂),
            ∑ σ₃ ∈ conjClassFinset C₃,
              (if σ₁' * σ₂' * σ₃ = 1 then (1 : ℂ) else 0) *
                (N : ℂ) ^ (TauCeti.PermutationTriple.ofTwo σ₁' σ₂').eulerChar := by
  classical
  rw [normalizedWorldsheetCorrelator_eq_belyi_sum hN]
  refine Finset.sum_congr rfl fun C₃ _ ↦ congrArg _ ?_
  refine Finset.sum_congr rfl fun σ₁' h1 ↦ Finset.sum_congr rfl fun σ₂' h2 ↦
    Finset.sum_congr rfl fun σ₃ h3 ↦ ?_
  by_cases hprod : σ₁' * σ₂' * σ₃ = 1
  · simp only [hprod, ↓reduceIte, one_mul]
    rw [permutationTriple_eulerChar_eq_conjClassOrbitCount
      (mem_conjClassFinset.mp h1) (mem_conjClassFinset.mp h2) (mem_conjClassFinset.mp h3) hprod]
  · simp [hprod]

/-! ### 5. Erratum 1 Counterexample: `e^{-(1/2) tr(Z Z†)}` Gives Variance `2 ≠ 1` -/

/-- Complex Gaussian matrix measure with covariance `2 • 1`, whose density is proportional to
`exp (-(1/2) tr(Z Z†))` (eq. 230 of the paper). -/
def halfActionComplexGaussianMeasure (N : ℕ) : Measure (Fin N × Fin N → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0
    ((2 : ℂ) • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ))

/-- Definitional formula for `halfActionComplexGaussianMeasure`. -/
theorem halfActionComplexGaussianMeasure_def (N : ℕ) :
    halfActionComplexGaussianMeasure N =
      TauCeti.Probability.properComplexGaussianMeasure 0
        ((2 : ℂ) • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)) := by
  rfl

/-- `halfActionComplexGaussianMeasure N` is a probability measure for every `N : ℕ`. -/
instance instIsProbabilityMeasureHalfActionComplexGaussianMeasure (N : ℕ) :
    IsProbabilityMeasure (halfActionComplexGaussianMeasure N) := by
  rw [halfActionComplexGaussianMeasure_def]
  infer_instance

private lemma posDef_two_smul_one {ι : Type*} [DecidableEq ι] :
    ((2 : ℂ) • (1 : Matrix ι ι ℂ)).PosDef :=
  Matrix.PosDef.one.smul (by norm_num : (0 : ℂ) < 2)

/-- Density representation showing `halfActionComplexGaussianMeasure N` has weight proportional to
`exp (-(1/2) tr(Z Z†))` (eq. 230). -/
theorem halfActionComplexGaussianMeasure_eq_withDensity (N : ℕ) :
    halfActionComplexGaussianMeasure N =
      volume.withDensity (fun Z : Fin N × Fin N → ℂ ↦
        ENNReal.ofReal
          (Real.exp (-(1 / 2 : ℝ) *
            (Matrix.of (Function.curry Z) * (Matrix.of (Function.curry Z))ᴴ).trace.re) /
            (Real.pi ^ (N * N) * 2 ^ (N * N)))) := by
  rw [halfActionComplexGaussianMeasure_def,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 posDef_two_smul_one]
  refine withDensity_congr_ae (ae_of_all _ fun Z ↦ ?_)
  simp only [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal,
    TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 Z posDef_two_smul_one,
    sub_zero, Fintype.card_prod, Fintype.card_fin]
  have hinv : ((2 : ℂ) • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ))⁻¹ =
      ((2 : ℂ)⁻¹ • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hdet : (((2 : ℂ) • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)).det).re =
      (2 : ℝ) ^ (N * N) := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_prod, Fintype.card_fin]
    norm_cast
  rw [hinv, hdet, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.mul_re]
  have hre : (2⁻¹ : ℂ).re = 1 / 2 := by norm_num
  have him : (2⁻¹ : ℂ).im = 0 := by norm_num
  rw [hre, him, zero_mul, sub_zero, re_dotProduct_self_eq_trace_mul_conjTranspose]
  ring_nf

/-- Under `halfActionComplexGaussianMeasure N`, the quadratic expectation is `2 δ^i_l δ^k_j`,
contradicting eqs. (235–238) (`δ^i_l δ^k_j`). -/
theorem integral_mul_conjTranspose_halfActionComplexGaussianMeasure (N : ℕ) (i j k l : Fin N) :
    ∫ Z : Fin N × Fin N → ℂ, Z (i, j) * (Matrix.of (Function.curry Z))ᴴ k l
        ∂(halfActionComplexGaussianMeasure N) =
      if i = l ∧ j = k then (2 : ℂ) else 0 := by
  rw [halfActionComplexGaussianMeasure_def]
  have h := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
    (0 : Fin N × Fin N → ℂ) posDef_two_smul_one.posSemidef (i, j) (l, k)
  simpa only [Pi.zero_apply, sub_zero, Matrix.conjTranspose_apply, Matrix.of_apply,
    Function.curry_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq,
    mul_ite, mul_one, mul_zero] using h

/-- Explicit counterexample to eq. (237) for every `N ≥ 1` (including `N = 1`): at diagonal
entry `(0, 0)`, the expectation under `e^{-(1/2) tr(Z Z†)}` equals `2 ≠ 1`. -/
theorem integral_mul_conjTranspose_halfActionComplexGaussianMeasure_ne_one {N : ℕ} (hN : 0 < N) :
    ∫ Z : Fin N × Fin N → ℂ, Z (⟨0, hN⟩, ⟨0, hN⟩) *
        (Matrix.of (Function.curry Z))ᴴ ⟨0, hN⟩ ⟨0, hN⟩
        ∂(halfActionComplexGaussianMeasure N) = 2 ∧
    ∫ Z : Fin N × Fin N → ℂ, Z (⟨0, hN⟩, ⟨0, hN⟩) *
        (Matrix.of (Function.curry Z))ᴴ ⟨0, hN⟩ ⟨0, hN⟩
        ∂(halfActionComplexGaussianMeasure N) ≠ 1 := by
  have heq : ∫ Z : Fin N × Fin N → ℂ, Z (⟨0, hN⟩, ⟨0, hN⟩) *
      (Matrix.of (Function.curry Z))ᴴ ⟨0, hN⟩ ⟨0, hN⟩
      ∂(halfActionComplexGaussianMeasure N) = 2 := by
    rw [integral_mul_conjTranspose_halfActionComplexGaussianMeasure]
    simp
  exact ⟨heq, by rw [heq]; norm_num⟩

private lemma properComplexGaussianPDFReal_two_one (z : Fin 1 → ℂ) :
    TauCeti.Probability.properComplexGaussianPDFReal 0 ((2 : ℂ) • 1) z =
      Real.exp (-(1 / 2 : ℝ) * ‖z 0‖ ^ 2) * (2 * Real.pi)⁻¹ := by
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 z posDef_two_smul_one]
  have hinv : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ = (2⁻¹ : ℂ) • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hdet : (((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det).re = 2 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, pow_one]
    norm_num
  have hdot : star z ⬝ᵥ z = ((‖z 0‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      Complex.ofReal_pow]
  rw [hinv, hdet, sub_zero, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    hdot]
  have hre : ((2⁻¹ : ℂ) * ((‖z 0‖ ^ 2 : ℝ) : ℂ)).re = (1 / 2 : ℝ) * ‖z 0‖ ^ 2 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  rw [hre, Fintype.card_fin, pow_one, mul_comm Real.pi 2, div_eq_mul_inv, neg_mul]

/-- Unnormalized 1-complex-variable partition integral `∫ z : ℂ, exp(-(1/2) ‖z‖²) = 2π`. -/
theorem integral_exp_neg_half_norm_sq_eq_two_mul_pi :
    ∫ z : ℂ, Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) = 2 * Real.pi := by
  have h1 : ∫ z : Fin 1 → ℂ,
      TauCeti.Probability.properComplexGaussianPDFReal 0 ((2 : ℂ) • 1) z = 1 :=
    TauCeti.Probability.integral_properComplexGaussianPDFReal_eq_one 0 posDef_two_smul_one
  simp_rw [properComplexGaussianPDFReal_two_one, integral_mul_const] at h1
  have hfin : ∫ z : Fin 1 → ℂ, Real.exp (-(1 / 2 : ℝ) * ‖z 0‖ ^ 2) = 2 * Real.pi :=
    (eq_inv_of_mul_eq_one_left h1).trans (inv_inv _)
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℂ
  rw [← hmp.integral_comp' (fun z : ℂ ↦ Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2))]
  simp only [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
  convert hfin

/-- Unnormalized second moment `∫ z : ℂ, exp(-(1/2) ‖z‖²) * ‖z‖² = 4π`. -/
theorem integral_exp_neg_half_norm_sq_mul_norm_sq_eq_four_mul_pi :
    ∫ z : ℂ, Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) * ‖z‖ ^ 2 = 4 * Real.pi := by
  have hm := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) (posDef_two_smul_one.posSemidef) 0
  simp only [Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
    smul_eq_mul, mul_one, Complex.re_ofNat] at hm
  rw [TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 posDef_two_smul_one,
    TauCeti.Probability.properComplexGaussianPDF_eq_ofReal,
    TauCeti.Probability.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_properComplexGaussianPDFReal 0 _).aemeasurable
      (ae_of_all _ fun z ↦
        TauCeti.Probability.properComplexGaussianPDFReal_nonneg 0 _ z)] at hm
  simp_rw [properComplexGaussianPDFReal_two_one, smul_eq_mul] at hm
  have hpull : (fun x : Fin 1 → ℂ ↦
      Real.exp (-(1 / 2 : ℝ) * ‖x 0‖ ^ 2) * (2 * Real.pi)⁻¹ * ‖x 0‖ ^ 2) =
      fun x ↦ (Real.exp (-(1 / 2 : ℝ) * ‖x 0‖ ^ 2) * ‖x 0‖ ^ 2) * (2 * Real.pi)⁻¹ := by
    ext x; ring
  rw [hpull, integral_mul_const] at hm
  have hfin : ∫ z : Fin 1 → ℂ, Real.exp (-(1 / 2 : ℝ) * ‖z 0‖ ^ 2) * ‖z 0‖ ^ 2 =
      4 * Real.pi := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    calc
      ∫ z : Fin 1 → ℂ, Real.exp (-(1 / 2 : ℝ) * ‖z 0‖ ^ 2) * ‖z 0‖ ^ 2
          = (∫ z : Fin 1 → ℂ, Real.exp (-(1 / 2 : ℝ) * ‖z 0‖ ^ 2) * ‖z 0‖ ^ 2) *
              (2 * Real.pi)⁻¹ * (2 * Real.pi) := by field_simp
      _ = 2 * (2 * Real.pi) := by rw [hm]
      _ = 4 * Real.pi := by ring
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℂ
  rw [← hmp.integral_comp' (fun z : ℂ ↦ Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) * ‖z‖ ^ 2)]
  simp only [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
  convert hfin

/-- Direct Lebesgue ratio counterexample for Erratum 1:
`(∫ z : ℂ, exp(-(1/2) ‖z‖²) ‖z‖²) / (∫ z : ℂ, exp(-(1/2) ‖z‖²)) = 2 ≠ 1`. -/
theorem integral_exp_neg_half_norm_sq_ratio :
    (∫ z : ℂ, Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) * ‖z‖ ^ 2) /
        (∫ z : ℂ, Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) = 2 ∧
      (∫ z : ℂ, Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) * ‖z‖ ^ 2) /
        (∫ z : ℂ, Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) ≠ 1 := by
  rw [integral_exp_neg_half_norm_sq_mul_norm_sq_eq_four_mul_pi,
    integral_exp_neg_half_norm_sq_eq_two_mul_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr : (4 * Real.pi) / (2 * Real.pi) = 2 := by field_simp; norm_num
  exact ⟨hr, by rw [hr]; norm_num⟩

end Papers.arxiv_2211_02544
