module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Kassel, Thierry Lévy, "On the mean
   projection theorem for determinantal point processes", arXiv:2203.04628,
   https://arxiv.org/abs/2203.04628, DOI: https://doi.org/10.30757/ALEA.v20-17. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.CircularMorris
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.Matrix

/-! # Slater Determinant Wedge Product, Andréief–Heine Identity, and $L^2$ Decomposition

Formalization of the Slater determinant wedge product, the complex Andréief–Heine identity on
product spaces, the orthonormality of wedge products of an orthonormal family, and the orthogonal
decomposition of $L^2(S^m, \frac{1}{m!}\mu^{\otimes m})$ induced by a finite-dimensional
orthonormal system.

## Main declarations
* Slater wedge product (`\eqref{eq:defwedge}`): `slaterWedge`, `slaterWedge_def`,
  `slaterWedge_apply`, `slaterWedge_zero`, `slaterWedge_comp_perm`, `slaterWedge_perm_cols`,
  `slaterWedge_eq_zero_of_eq`, `slaterWedge_update_add`, `slaterWedge_update_smul`,
  `slaterWedge_eq_zero_of_span_finrank_lt`, `slaterWedgeCont`.
* Andréief–Heine identity (`\eqref{eq:AH}`): `piMeas`, `slaterWedge_memLp`,
  `slaterWedge_memLp_normalized`, `integral_conj_slaterWedge_mul`, `andreief_heine_integral`,
  `orthonormal_slaterWedge_emb`, `orthonormal_slaterWedge_emb_eq_zero_of_image_ne`.
* Orthogonal decomposition (`\eqref{eq:decL2}`) and dilation $\mathsf{D}_t$:
  `projHOfOrthonormal`, `projHPerpOfOrthonormal`, `dilationOfOrthonormal`, `piKOfOrthonormal`,
  `slaterWedge_dilation_eq_sum_piK`, `piKOfOrthonormal_memLp`, `piKOfOrthonormal_orthogonal`,
  `norm_sq_slaterWedge_eq_sum_piK`.

## Source correspondence
Corresponds to `mean-projection-fevrier-2023.tex`
(`arXiv:2203.04628`), Section 2, equations `\eqref{eq:defwedge}`, `\eqref{eq:AH}`,
`\eqref{eq:decL2}` (lines 157–174), and the wedge-orthonormality observation in the proof of
Theorem `\ref{thm:projection-continuous}` (line 255).

## Formalization Notes
None.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2203_04628

/-! ### Section 1: Slater Determinant / Wedge Product (`\eqref{eq:defwedge}`) -/

/-- The Slater determinant (wedge product) `(g_0 ∧ ... ∧ g_{m-1})(y_0, ..., y_{m-1}) =
`det(g_j(y_i))_{i,j}` for `m` complex-valued functions on `S` (paper `\eqref{eq:defwedge}`). -/
@[expose] def slaterWedge {S : Type*} {m : ℕ} (g : Fin m → S → ℂ) (y : Fin m → S) : ℂ :=
  Matrix.det (Matrix.of fun i j : Fin m ↦ g j (y i))

/-- Function-level unfolding of `slaterWedge`. -/
theorem slaterWedge_def {S : Type*} {m : ℕ} (g : Fin m → S → ℂ) :
    slaterWedge g = fun y : Fin m → S ↦ Matrix.det (Matrix.of fun i j : Fin m ↦ g j (y i)) :=
  rfl

/-- Pointwise evaluation of `slaterWedge` as a determinant. -/
theorem slaterWedge_apply {S : Type*} {m : ℕ} (g : Fin m → S → ℂ) (y : Fin m → S) :
    slaterWedge g y = Matrix.det (Matrix.of fun i j : Fin m ↦ g j (y i)) :=
  rfl

/-- The empty Slater wedge (`m = 0`) equals `1`. -/
@[simp]
theorem slaterWedge_zero {S : Type*} (g : Fin 0 → S → ℂ) (y : Fin 0 → S) :
    slaterWedge g y = 1 := by
  simp [slaterWedge_apply]

/-- Permuting the evaluation points `y` by `σ : Equiv.Perm (Fin m)` multiplies `slaterWedge g y`
by `Equiv.Perm.sign σ`. -/
theorem slaterWedge_comp_perm {S : Type*} {m : ℕ} (g : Fin m → S → ℂ) (y : Fin m → S)
    (σ : Equiv.Perm (Fin m)) :
    slaterWedge g (y ∘ σ) = Equiv.Perm.sign σ * slaterWedge g y := by
  have hsub : (Matrix.of fun i j : Fin m ↦ g j ((y ∘ σ) i)) =
      (Matrix.of fun i j : Fin m ↦ g j (y i)).submatrix σ id := by
    ext i j
    rfl
  rw [slaterWedge_apply, slaterWedge_apply, hsub, Matrix.det_permute]

/-- Permuting the function family `g` by `σ : Equiv.Perm (Fin m)` multiplies `slaterWedge g y`
by `Equiv.Perm.sign σ`. -/
theorem slaterWedge_perm_cols {S : Type*} {m : ℕ} (g : Fin m → S → ℂ) (y : Fin m → S)
    (σ : Equiv.Perm (Fin m)) :
    slaterWedge (g ∘ σ) y = Equiv.Perm.sign σ * slaterWedge g y := by
  have hsub : (Matrix.of fun i j : Fin m ↦ (g ∘ σ) j (y i)) =
      (Matrix.of fun i j : Fin m ↦ g j (y i)).submatrix id σ := by
    ext i j
    rfl
  rw [slaterWedge_apply, slaterWedge_apply, hsub, Matrix.det_permute']

/-- `slaterWedge g y` vanishes whenever `y` has two equal coordinates `y i = y j` with `i ≠ j`. -/
theorem slaterWedge_eq_zero_of_eq {S : Type*} {m : ℕ} (g : Fin m → S → ℂ) (y : Fin m → S)
    {i j : Fin m} (hij : i ≠ j) (hy : y i = y j) :
    slaterWedge g y = 0 := by
  refine Matrix.det_zero_of_row_eq hij ?_
  ext k
  simp [hy]

/-- Additivity of `slaterWedge` in the `k`-th function slot. -/
theorem slaterWedge_update_add {S : Type*} {m : ℕ} (g : Fin m → S → ℂ) (k : Fin m)
    (u v : S → ℂ) (y : Fin m → S) :
    slaterWedge (Function.update g k (u + v)) y =
      slaterWedge (Function.update g k u) y + slaterWedge (Function.update g k v) y := by
  classical
  simp only [slaterWedge_apply]
  rw [← Matrix.det_transpose (Matrix.of fun i j : Fin m ↦ Function.update g k (u + v) j (y i)),
    ← Matrix.det_transpose (Matrix.of fun i j : Fin m ↦ Function.update g k u j (y i)),
    ← Matrix.det_transpose (Matrix.of fun i j : Fin m ↦ Function.update g k v j (y i))]
  let M : Matrix (Fin m) (Fin m) ℂ := (Matrix.of fun i j : Fin m ↦ g j (y i))ᵀ
  have h1 : (Matrix.of fun i j : Fin m ↦ Function.update g k (u + v) j (y i))ᵀ =
      M.updateRow k ((fun i ↦ u (y i)) + (fun i ↦ v (y i))) := by
    ext j i
    by_cases hj : j = k <;> simp [M, hj]
  have h2 : (Matrix.of fun i j : Fin m ↦ Function.update g k u j (y i))ᵀ =
      M.updateRow k (fun i ↦ u (y i)) := by
    ext j i
    by_cases hj : j = k <;> simp [M, hj]
  have h3 : (Matrix.of fun i j : Fin m ↦ Function.update g k v j (y i))ᵀ =
      M.updateRow k (fun i ↦ v (y i)) := by
    ext j i
    by_cases hj : j = k <;> simp [M, hj]
  rw [h1, h2, h3, Matrix.det_updateRow_add]

/-- Scalar homogeneity of `slaterWedge` in the `k`-th function slot. -/
theorem slaterWedge_update_smul {S : Type*} {m : ℕ} (g : Fin m → S → ℂ) (k : Fin m)
    (c : ℂ) (u : S → ℂ) (y : Fin m → S) :
    slaterWedge (Function.update g k (c • u)) y =
      c * slaterWedge (Function.update g k u) y := by
  classical
  simp only [slaterWedge_apply]
  rw [← Matrix.det_transpose (Matrix.of fun i j : Fin m ↦ Function.update g k (c • u) j (y i)),
    ← Matrix.det_transpose (Matrix.of fun i j : Fin m ↦ Function.update g k u j (y i))]
  let M : Matrix (Fin m) (Fin m) ℂ := (Matrix.of fun i j : Fin m ↦ g j (y i))ᵀ
  have h1 : (Matrix.of fun i j : Fin m ↦ Function.update g k (c • u) j (y i))ᵀ =
      M.updateRow k (c • fun i ↦ u (y i)) := by
    ext j i
    by_cases hj : j = k <;> simp [M, hj]
  have h2 : (Matrix.of fun i j : Fin m ↦ Function.update g k u j (y i))ᵀ =
      M.updateRow k (fun i ↦ u (y i)) := by
    ext j i
    by_cases hj : j = k <;> simp [M, hj]
  rw [h1, h2, Matrix.det_updateRow_smul]

/-- If `g_0, ..., g_{m-1}` all lie in a finite-dimensional subspace `H` of dimension `< m`, then
`slaterWedge g = 0` identically (crucial for vanishing when `m > n`). -/
theorem slaterWedge_eq_zero_of_span_finrank_lt {S : Type*} {m : ℕ} (g : Fin m → S → ℂ)
    (H : Submodule ℂ (S → ℂ)) [FiniteDimensional ℂ H]
    (hdim : Module.finrank ℂ H < m) (hg : ∀ i : Fin m, g i ∈ H) :
    slaterWedge g = 0 := by
  let v : Fin m → H := fun i ↦ ⟨g i, hg i⟩
  have hnotli : ¬LinearIndependent ℂ v := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨c, hc_sum, k, hck⟩ := Fintype.not_linearIndependent_iff.mp hnotli
  ext y
  simp only [Pi.zero_apply, slaterWedge_apply]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨c, ?_, ?_⟩
  · intro hc0
    exact hck (congrFun hc0 k)
  · ext i
    have hval := congrFun (congrArg Subtype.val hc_sum) (y i)
    simpa [v, Matrix.mulVec, dotProduct, mul_comm] using hval

/-- Continuous Slater wedge product `slaterWedgeCont g ∈ C(Fin m → S, ℂ)` for continuous functions
`g : Fin m → C(S, ℂ)`. -/
@[expose] def slaterWedgeCont {S : Type*} [TopologicalSpace S] {m : ℕ} (g : Fin m → C(S, ℂ)) :
    C(Fin m → S, ℂ) where
  toFun y := slaterWedge (fun j ↦ g j) y
  continuous_toFun := by
    rw [slaterWedge_def]
    exact Continuous.matrix_det
      (continuous_pi fun i ↦ continuous_pi fun j ↦ (g j).continuous.comp (continuous_apply i))

/-- Pointwise evaluation of `slaterWedgeCont`. -/
@[simp]
theorem slaterWedgeCont_apply {S : Type*} [TopologicalSpace S] {m : ℕ}
    (g : Fin m → C(S, ℂ)) (y : Fin m → S) :
    slaterWedgeCont g y = slaterWedge (fun j ↦ g j) y :=
  rfl

/-! ### Section 2: Andréief–Heine Identity (`\eqref{eq:AH}`) -/

/-- Product measure `μ^{⊗ m}` on `Fin m → S`. -/
@[expose] noncomputable def piMeas {S : Type*} [MeasurableSpace S] (m : ℕ) (μ : Measure S) :
    Measure (Fin m → S) :=
  Measure.pi fun _ : Fin m ↦ μ

/-- Unfolding of `piMeas`. -/
theorem piMeas_def {S : Type*} [MeasurableSpace S] (m : ℕ) (μ : Measure S) :
    piMeas m μ = Measure.pi fun _ : Fin m ↦ μ :=
  rfl

private lemma memLp_finset_sum {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, MemLp (f i) 2 ν) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have h1 : MemLp (f a) 2 ν := hf a (Finset.mem_insert_self a s)
    have h2 : MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 ν :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [hadd]
    exact h1.add h2

private lemma memLp_fintype_prod_perm_piMeas {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [SigmaFinite μ] {m : ℕ} {f : Fin m → S → ℂ} (hf : ∀ i : Fin m, MemLp (f i) 2 μ)
    (σ : Equiv.Perm (Fin m)) :
    MemLp (fun y : Fin m → S ↦ ∏ i : Fin m, f i (y (σ i))) 2 (piMeas m μ) := by
  have heq : (fun y : Fin m → S ↦ ∏ i : Fin m, f i (y (σ i))) =
      fun y : Fin m → S ↦ ∏ i : Fin m, f (σ.symm i) (y i) := by
    ext y
    exact Fintype.prod_equiv σ (fun i ↦ f i (y (σ i))) (fun i ↦ f (σ.symm i) (y i))
      fun i ↦ by rw [Equiv.symm_apply_apply]
  rw [heq]
  have haesm : AEStronglyMeasurable
      (fun y : Fin m → S ↦ ∏ i : Fin m, f (σ.symm i) (y i)) (piMeas m μ) := by
    refine Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦ ?_
    exact (hf (σ.symm i)).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin m ↦ μ) i)
  rw [memLp_two_iff_integrable_sq_norm haesm]
  have hint : Integrable (fun y : Fin m → S ↦ ∏ i : Fin m, ‖f (σ.symm i) (y i)‖ ^ 2)
      (piMeas m μ) :=
    Integrable.fintype_prod (μ := fun _ : Fin m ↦ μ) fun i ↦
      (memLp_two_iff_integrable_sq_norm (hf (σ.symm i)).aestronglyMeasurable).mp (hf (σ.symm i))
  refine hint.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [norm_prod, Finset.prod_pow]

/-- If every `g j` belongs to `L²(S, μ)`, then `slaterWedge g` belongs to `L²(S^m, μ^{⊗ m})`. -/
theorem slaterWedge_memLp {S : Type*} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]
    {m : ℕ} {g : Fin m → S → ℂ} (hg : ∀ j : Fin m, MemLp (g j) 2 μ) :
    MemLp (slaterWedge g) 2 (piMeas m μ) := by
  have heq : slaterWedge g = fun y : Fin m → S ↦
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) • ∏ i : Fin m, g i (y (σ i)) := by
    ext y
    rw [slaterWedge_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine memLp_finset_sum Finset.univ fun σ _ ↦ ?_
  exact (memLp_fintype_prod_perm_piMeas hg σ).const_smul (Equiv.Perm.sign σ : ℂ)

/-- If every `g j` belongs to `L²(S, μ)`, then `slaterWedge g` belongs to
`L²(S^m, (m!)⁻¹ μ^{⊗ m})`. -/
theorem slaterWedge_memLp_normalized {S : Type*} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]
    {m : ℕ} {g : Fin m → S → ℂ} (hg : ∀ j : Fin m, MemLp (g j) 2 μ) :
    MemLp (slaterWedge g) 2 (((↑(m.factorial) : ℝ≥0∞)⁻¹) • piMeas m μ) := by
  refine (slaterWedge_memLp hg).smul_measure ?_
  exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

private lemma memLp_conj_complex {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f : S → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun x : S ↦ starRingEnd ℂ (f x)) 2 μ := by
  have haesm : AEStronglyMeasurable (fun x : S ↦ starRingEnd ℂ (f x)) μ :=
    Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm haesm]
  simpa using (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma integrable_conj_mul_of_memLp {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f g : S → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x : S ↦ starRingEnd ℂ (f x) * g x) μ :=
  (memLp_conj_complex hf).integrable_mul hg

private lemma starRingEnd_slaterWedge {S : Type*} {m : ℕ} (g : Fin m → S → ℂ) (y : Fin m → S) :
    starRingEnd ℂ (slaterWedge g y) =
      (Matrix.of fun i j : Fin m ↦ starRingEnd ℂ (g j (y i))).det := by
  rw [slaterWedge_apply, RingHom.map_det]
  congr 1

/-- Unnormalized complex **Andréief–Heine identity**:
`∫ conj(slaterWedge g y) * slaterWedge h y dμ^{⊗ m} = m! * det(∫ conj(g_i) h_j dμ)`. -/
theorem integral_conj_slaterWedge_mul {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [SigmaFinite μ] {m : ℕ} {g h : Fin m → S → ℂ}
    (hg : ∀ j : Fin m, MemLp (g j) 2 μ) (hh : ∀ j : Fin m, MemLp (h j) 2 μ) :
    ∫ y : Fin m → S, starRingEnd ℂ (slaterWedge g y) * slaterWedge h y ∂(piMeas m μ) =
      (m.factorial : ℂ) *
        Matrix.det (Matrix.of fun i j : Fin m ↦ ∫ x : S, starRingEnd ℂ (g i x) * h j x ∂μ) := by
  have heq : (fun y : Fin m → S ↦ starRingEnd ℂ (slaterWedge g y) * slaterWedge h y) =
      fun y : Fin m → S ↦
        (Matrix.of fun i j : Fin m ↦ starRingEnd ℂ (g j (y i))).det *
          (Matrix.of fun i j : Fin m ↦ h j (y i)).det := by
    ext y
    rw [starRingEnd_slaterWedge, slaterWedge_apply]
  rw [piMeas_def, heq]
  exact ProbabilityTheory.integral_det_mul_det_measure_complex
    (f := fun i x ↦ starRingEnd ℂ (g i x)) (g := h)
    fun i j ↦ integrable_conj_mul_of_memLp (hg i) (hh j)

/-- Normalized **Andréief–Heine identity** (paper `\eqref{eq:AH}`):
`(m!)⁻¹ ∫ conj(slaterWedge g y) * slaterWedge h y dμ^{⊗ m} = det(∫ conj(g_i) h_j dμ)`. -/
theorem andreief_heine_integral {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [SigmaFinite μ] {m : ℕ} {g h : Fin m → S → ℂ}
    (hg : ∀ j : Fin m, MemLp (g j) 2 μ) (hh : ∀ j : Fin m, MemLp (h j) 2 μ) :
    ((m.factorial : ℂ))⁻¹ *
        ∫ y : Fin m → S, starRingEnd ℂ (slaterWedge g y) * slaterWedge h y ∂(piMeas m μ) =
      Matrix.det (Matrix.of fun i j : Fin m ↦ ∫ x : S, starRingEnd ℂ (g i x) * h j x ∂μ) := by
  rw [integral_conj_slaterWedge_mul hg hh, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]

/-- Orthonormality of ordered wedge products `{φ_{i_1} ∧ ... ∧ φ_{i_m} : i_1 < ... < i_m}` in
`L²(S^m, (m!)⁻¹ μ^{⊗ m})` (paper line 255). -/
theorem orthonormal_slaterWedge_emb {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [SigmaFinite μ] {n m : ℕ} {φ : Fin n → S → ℂ}
    (hφ : ∀ j : Fin n, MemLp (φ j) 2 μ)
    (horth : ∀ a b : Fin n, ∫ x : S, starRingEnd ℂ (φ a x) * φ b x ∂μ = if a = b then 1 else 0)
    (I J : Fin m ↪o Fin n) :
    ((m.factorial : ℂ))⁻¹ *
        ∫ y : Fin m → S, starRingEnd ℂ (slaterWedge (φ ∘ I) y) * slaterWedge (φ ∘ J) y
          ∂(piMeas m μ) =
      let _ := (DFunLike.coe_injective (F := Fin m ↪o Fin n)).decidableEq
      if I = J then 1 else 0 := by
  let _ := (DFunLike.coe_injective (F := Fin m ↪o Fin n)).decidableEq
  dsimp only
  rw [andreief_heine_integral (g := φ ∘ I) (h := φ ∘ J)
    (fun j ↦ hφ (I j)) (fun j ↦ hφ (J j))]
  have hmat : (Matrix.of fun i j : Fin m ↦ ∫ x : S, starRingEnd ℂ ((φ ∘ I) i x) * (φ ∘ J) j x ∂μ) =
      Matrix.of fun i j : Fin m ↦ if I i = J j then (1 : ℂ) else 0 := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, horth]
  rw [hmat]
  by_cases hIJ : I = J
  · subst hIJ
    simp only [↓reduceIte]
    have hone : (Matrix.of fun i j : Fin m ↦ if I i = I j then (1 : ℂ) else 0) = 1 := by
      ext i j
      simp [I.injective.eq_iff, Matrix.one_apply]
    rw [hone, Matrix.det_one]
  · simp only [hIJ, ↓reduceIte]
    have hrange_ne : Set.range I ≠ Set.range J := fun h ↦ hIJ (OrderEmbedding.eq_of_range_eq h)
    have hex : ∃ i₀ : Fin m, ∀ j : Fin m, I i₀ ≠ J j := by
      by_contra hall
      push Not at hall
      have hfin_sub : Finset.univ.image I ⊆ Finset.univ.image J := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        obtain ⟨j, hj⟩ := hall i
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
      have hcard : (Finset.univ.image J).card ≤ (Finset.univ.image I).card := by
        rw [Finset.card_image_of_injective _ I.injective,
          Finset.card_image_of_injective _ J.injective]
      have hfin_eq := Finset.eq_of_subset_of_card_le hfin_sub hcard
      apply hrange_ne
      ext x
      simpa using Finset.ext_iff.mp hfin_eq x
    obtain ⟨i₀, hi₀⟩ := hex
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hzero : ∏ i : Fin m, (Matrix.of fun a b : Fin m ↦
        if I a = J b then (1 : ℂ) else 0) (σ i) i = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ i₀)) ?_
      simp [hi₀]
    simp only [Matrix.of_apply] at hzero
    simp [hzero]

/-- For arbitrary injective tuples `I, J : Fin m ↪ Fin n` with distinct images, the corresponding
Slater wedges of an orthonormal family `φ` are orthogonal in `L²(S^m, (m!)⁻¹ μ^{⊗ m})`. -/
theorem orthonormal_slaterWedge_emb_eq_zero_of_image_ne {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [SigmaFinite μ] {n m : ℕ} {φ : Fin n → S → ℂ}
    (hφ : ∀ j : Fin n, MemLp (φ j) 2 μ)
    (horth : ∀ a b : Fin n, ∫ x : S, starRingEnd ℂ (φ a x) * φ b x ∂μ = if a = b then 1 else 0)
    {I J : Fin m ↪ Fin n} (hIJ : Finset.univ.image I ≠ Finset.univ.image J) :
    ((m.factorial : ℂ))⁻¹ *
        ∫ y : Fin m → S, starRingEnd ℂ (slaterWedge (φ ∘ I) y) * slaterWedge (φ ∘ J) y
          ∂(piMeas m μ) = 0 := by
  classical
  rw [andreief_heine_integral (g := φ ∘ I) (h := φ ∘ J)
    (fun j ↦ hφ (I j)) (fun j ↦ hφ (J j))]
  have hmat : (Matrix.of fun i j : Fin m ↦ ∫ x : S, starRingEnd ℂ ((φ ∘ I) i x) * (φ ∘ J) j x ∂μ) =
      Matrix.of fun i j : Fin m ↦ if I i = J j then (1 : ℂ) else 0 := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, horth]
  rw [hmat]
  have hex : ∃ i₀ : Fin m, ∀ j : Fin m, I i₀ ≠ J j := by
    by_contra hall
    push Not at hall
    have hfin_sub : Finset.univ.image I ⊆ Finset.univ.image J := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      obtain ⟨j, hj⟩ := hall i
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
    have hcard : (Finset.univ.image J).card ≤ (Finset.univ.image I).card := by
      rw [Finset.card_image_of_injective _ I.injective,
        Finset.card_image_of_injective _ J.injective]
    exact hIJ (Finset.eq_of_subset_of_card_le hfin_sub hcard)
  obtain ⟨i₀, hi₀⟩ := hex
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hzero : ∏ i : Fin m, (Matrix.of fun a b : Fin m ↦
      if I a = J b then (1 : ℂ) else 0) (σ i) i = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ i₀)) ?_
    simp [hi₀]
  simp only [Matrix.of_apply] at hzero
  simp [hzero]

/-! ### Section 3: Orthogonal Decomposition (`\eqref{eq:decL2}`) & Dilation $\mathsf{D}_t$ -/

/-- Orthogonal projection `Π^H g` onto `H = span {φ_0, ..., φ_{n-1}}` in `L²(S, μ)` with respect
to an `L²(S, μ)`-orthonormal family `φ : Fin n → S → ℂ`. -/
@[expose] noncomputable def projHOfOrthonormal {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {n : ℕ} (φ : Fin n → S → ℂ) (g : S → ℂ) (x : S) : ℂ :=
  ∑ j : Fin n, (∫ s : S, starRingEnd ℂ (φ j s) * g s ∂μ) * φ j x

/-- Unfolding of `projHOfOrthonormal`. -/
theorem projHOfOrthonormal_def {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {n : ℕ} (φ : Fin n → S → ℂ) (g : S → ℂ) (x : S) :
    projHOfOrthonormal μ φ g x =
      ∑ j : Fin n, (∫ s : S, starRingEnd ℂ (φ j s) * g s ∂μ) * φ j x :=
  rfl

/-- Orthogonal projection `Π^{H^⊥} g = g - Π^H g` onto `H^⊥` in `L²(S, μ)`. -/
@[expose] noncomputable def projHPerpOfOrthonormal {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {n : ℕ} (φ : Fin n → S → ℂ) (g : S → ℂ) (x : S) : ℂ :=
  g x - projHOfOrthonormal μ φ g x

/-- Unfolding of `projHPerpOfOrthonormal`. -/
theorem projHPerpOfOrthonormal_def {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {n : ℕ} (φ : Fin n → S → ℂ) (g : S → ℂ) (x : S) :
    projHPerpOfOrthonormal μ φ g x = g x - projHOfOrthonormal μ φ g x :=
  rfl

/-- Dilation operator `D_t = Π^H + t Π^{H^⊥}` on `L²(S, μ)` (paper line 171). -/
@[expose] noncomputable def dilationOfOrthonormal {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {n : ℕ} (φ : Fin n → S → ℂ) (t : ℂ) (g : S → ℂ) (x : S) : ℂ :=
  projHOfOrthonormal μ φ g x + t * projHPerpOfOrthonormal μ φ g x

/-- Unfolding of `dilationOfOrthonormal`. -/
theorem dilationOfOrthonormal_def {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {n : ℕ} (φ : Fin n → S → ℂ) (t : ℂ) (g : S → ℂ) (x : S) :
    dilationOfOrthonormal μ φ t g x =
      projHOfOrthonormal μ φ g x + t * projHPerpOfOrthonormal μ φ g x :=
  rfl

/-- At `t = 1`, the dilation operator `D_1 = Π^H + Π^{H^⊥}` is the identity. -/
@[simp]
theorem dilationOfOrthonormal_one {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {n : ℕ} (φ : Fin n → S → ℂ) (g : S → ℂ) :
    dilationOfOrthonormal μ φ 1 g = g := by
  ext x
  simp [dilationOfOrthonormal_def, projHPerpOfOrthonormal_def]

/-- `k`-th orthogonal component `Π_k(g_0 ∧ ... ∧ g_{m-1})` in the decomposition of
`L²(S^m, (m!)⁻¹ μ^{⊗ m})` (paper `\eqref{eq:decL2}`, lines 169–173). -/
@[expose] noncomputable def piKOfOrthonormal {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {n m : ℕ} (φ : Fin n → S → ℂ) (k : ℕ) (g : Fin m → S → ℂ) (y : Fin m → S) : ℂ :=
  ∑ B ∈ Finset.univ.powersetCard k,
    slaterWedge (fun i : Fin m ↦
      if i ∈ B then projHPerpOfOrthonormal μ φ (g i) else projHOfOrthonormal μ φ (g i)) y

/-- Unfolding of `piKOfOrthonormal`. -/
theorem piKOfOrthonormal_def {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {n m : ℕ} (φ : Fin n → S → ℂ) (k : ℕ) (g : Fin m → S → ℂ) (y : Fin m → S) :
    piKOfOrthonormal μ φ k g y =
      ∑ B ∈ Finset.univ.powersetCard k,
        slaterWedge (fun i : Fin m ↦
          if i ∈ B then projHPerpOfOrthonormal μ φ (g i) else projHOfOrthonormal μ φ (g i)) y :=
  rfl

/-- `projHOfOrthonormal μ φ g` belongs to `L²(S, μ)` whenever `φ` is in `L²(S, μ)`. -/
theorem projHOfOrthonormal_memLp {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {n : ℕ} {φ : Fin n → S → ℂ} (hφ : ∀ j : Fin n, MemLp (φ j) 2 μ) (g : S → ℂ) :
    MemLp (projHOfOrthonormal μ φ g) 2 μ := by
  have heq : projHOfOrthonormal μ φ g = fun x : S ↦
      ∑ j : Fin n, ((∫ s : S, starRingEnd ℂ (φ j s) * g s ∂μ) • φ j) x := by
    ext x
    simp [projHOfOrthonormal_def, smul_eq_mul]
  rw [heq]
  exact memLp_finset_sum Finset.univ fun j _ ↦ (hφ j).const_smul _

/-- `projHPerpOfOrthonormal μ φ g` belongs to `L²(S, μ)` whenever `g` and `φ` are in `L²(S, μ)`. -/
theorem projHPerpOfOrthonormal_memLp {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {n : ℕ} {φ : Fin n → S → ℂ} (hφ : ∀ j : Fin n, MemLp (φ j) 2 μ)
    {g : S → ℂ} (hg : MemLp g 2 μ) :
    MemLp (projHPerpOfOrthonormal μ φ g) 2 μ :=
  hg.sub (projHOfOrthonormal_memLp hφ g)

private lemma integral_conj_basis_mul_projHPerp {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {n : ℕ} {φ : Fin n → S → ℂ} (hφ : ∀ j : Fin n, MemLp (φ j) 2 μ)
    (horth : ∀ a b : Fin n, ∫ x : S, starRingEnd ℂ (φ a x) * φ b x ∂μ = if a = b then 1 else 0)
    {h : S → ℂ} (hh : MemLp h 2 μ) (j : Fin n) :
    ∫ x : S, starRingEnd ℂ (φ j x) * projHPerpOfOrthonormal μ φ h x ∂μ = 0 := by
  have h1 : Integrable (fun x : S ↦ starRingEnd ℂ (φ j x) * h x) μ :=
    integrable_conj_mul_of_memLp (hφ j) hh
  have h2 : Integrable (fun x : S ↦ starRingEnd ℂ (φ j x) * projHOfOrthonormal μ φ h x) μ :=
    integrable_conj_mul_of_memLp (hφ j) (projHOfOrthonormal_memLp hφ h)
  have hsub : (fun x : S ↦ starRingEnd ℂ (φ j x) * projHPerpOfOrthonormal μ φ h x) =
      fun x : S ↦ starRingEnd ℂ (φ j x) * h x -
        starRingEnd ℂ (φ j x) * projHOfOrthonormal μ φ h x := by
    ext x
    simp [projHPerpOfOrthonormal_def, mul_sub]
  rw [hsub, integral_sub h1 h2]
  have hsum_eq : (fun x : S ↦ starRingEnd ℂ (φ j x) * projHOfOrthonormal μ φ h x) =
      fun x : S ↦ ∑ a : Fin n,
        (∫ s : S, starRingEnd ℂ (φ a s) * h s ∂μ) * (starRingEnd ℂ (φ j x) * φ a x) := by
    ext x
    simp only [projHOfOrthonormal_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsum_eq, integral_finsetSum Finset.univ fun a _ ↦
    (integrable_conj_mul_of_memLp (hφ j) (hφ a)).const_mul _]
  simp only [integral_const_mul, horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, sub_self]

/-- Orthogonality of `projHOfOrthonormal μ φ g` and `projHPerpOfOrthonormal μ φ h` in `L²(S, μ)`. -/
theorem integral_conj_projH_mul_projHPerp {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {n : ℕ} {φ : Fin n → S → ℂ} (hφ : ∀ j : Fin n, MemLp (φ j) 2 μ)
    (horth : ∀ a b : Fin n, ∫ x : S, starRingEnd ℂ (φ a x) * φ b x ∂μ = if a = b then 1 else 0)
    (g : S → ℂ) {h : S → ℂ} (hh : MemLp h 2 μ) :
    ∫ x : S, starRingEnd ℂ (projHOfOrthonormal μ φ g x) *
      projHPerpOfOrthonormal μ φ h x ∂μ = 0 := by
  have heq : (fun x : S ↦ starRingEnd ℂ (projHOfOrthonormal μ φ g x) *
      projHPerpOfOrthonormal μ φ h x) =
      fun x : S ↦ ∑ j : Fin n,
        starRingEnd ℂ (∫ s : S, starRingEnd ℂ (φ j s) * g s ∂μ) *
          (starRingEnd ℂ (φ j x) * projHPerpOfOrthonormal μ φ h x) := by
    ext x
    simp only [projHOfOrthonormal_def, map_sum, map_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, integral_finsetSum Finset.univ fun j _ ↦
    (integrable_conj_mul_of_memLp (hφ j) (projHPerpOfOrthonormal_memLp hφ hh)).const_mul _]
  simp [integral_const_mul, integral_conj_basis_mul_projHPerp hφ horth hh]

/-- Conjugate-symmetric orthogonality of `projHPerpOfOrthonormal μ φ g` and
`projHOfOrthonormal μ φ h` in `L²(S, μ)`. -/
theorem integral_conj_projHPerp_mul_projH {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {n : ℕ} {φ : Fin n → S → ℂ} (hφ : ∀ j : Fin n, MemLp (φ j) 2 μ)
    (horth : ∀ a b : Fin n, ∫ x : S, starRingEnd ℂ (φ a x) * φ b x ∂μ = if a = b then 1 else 0)
    {g : S → ℂ} (hg : MemLp g 2 μ) (h : S → ℂ) :
    ∫ x : S, starRingEnd ℂ (projHPerpOfOrthonormal μ φ g x) *
      projHOfOrthonormal μ φ h x ∂μ = 0 := by
  have hconj : starRingEnd ℂ (∫ x : S, starRingEnd ℂ (projHOfOrthonormal μ φ h x) *
      projHPerpOfOrthonormal μ φ g x ∂μ) =
      ∫ x : S, starRingEnd ℂ (projHPerpOfOrthonormal μ φ g x) *
        projHOfOrthonormal μ φ h x ∂μ := by
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [mul_comm]
  rw [← hconj, integral_conj_projH_mul_projHPerp hφ horth h hg, map_zero]

/-- Polynomial expansion of the dilated Slater wedge product (paper line 172):
`D_t g_0 ∧ ... ∧ D_t g_{m-1} = ∑_{k=0}^m t^k Π_k(g_0 ∧ ... ∧ g_{m-1})`. -/
theorem slaterWedge_dilation_eq_sum_piK {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {n m : ℕ} (φ : Fin n → S → ℂ) (t : ℂ) (g : Fin m → S → ℂ) (y : Fin m → S) :
    slaterWedge (fun i : Fin m ↦ dilationOfOrthonormal μ φ t (g i)) y =
      ∑ k ∈ Finset.range (m + 1), t ^ k * piKOfOrthonormal μ φ k g y := by
  classical
  let P0 : Fin m → S → ℂ := fun j ↦ projHOfOrthonormal μ φ (g j)
  let P1 : Fin m → S → ℂ := fun j ↦ projHPerpOfOrthonormal μ φ (g j)
  have hprod_perm (σ : Equiv.Perm (Fin m)) :
      ∏ i : Fin m, (P0 i (y (σ i)) + t * P1 i (y (σ i))) =
        ∑ B ∈ (Finset.univ : Finset (Fin m)).powerset,
          t ^ B.card * ∏ i : Fin m, (if i ∈ B then P1 i else P0 i) (y (σ i)) := by
    have hadd : ∏ i : Fin m, (P0 i (y (σ i)) + t * P1 i (y (σ i))) =
        ∑ B ∈ (Finset.univ : Finset (Fin m)).powerset,
          (∏ i ∈ B, (t * P1 i (y (σ i)))) *
            (∏ i ∈ Finset.univ \ B, P0 i (y (σ i))) := by
      rw [← Finset.prod_add (fun i ↦ t * P1 i (y (σ i))) (fun i ↦ P0 i (y (σ i))) Finset.univ]
      refine Finset.prod_congr rfl fun i _ ↦ add_comm _ _
    rw [hadd]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    congr 1
    symm
    simp only [ite_apply]
    rw [Finset.prod_ite]
    refine congrArg₂ (· * ·)
      (Finset.prod_congr (by ext i; simp) fun i hi ↦ by simp)
      (Finset.prod_congr (by ext i; simp) fun i hi ↦ by simp)
  calc
    slaterWedge (fun i : Fin m ↦ dilationOfOrthonormal μ φ t (g i)) y
        = ∑ σ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin m, (P0 i (y (σ i)) + t * P1 i (y (σ i))) := by
          rw [slaterWedge_apply, Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp [P0, P1, dilationOfOrthonormal_def, Units.smul_def, zsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm (Fin m),
          ∑ B ∈ (Finset.univ : Finset (Fin m)).powerset,
            t ^ B.card * ((Equiv.Perm.sign σ : ℂ) *
              ∏ i : Fin m, (if i ∈ B then P1 i else P0 i) (y (σ i))) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [hprod_perm σ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ ↦ by ring
    _ = ∑ B ∈ (Finset.univ : Finset (Fin m)).powerset,
          t ^ B.card * slaterWedge (fun j : Fin m ↦ if j ∈ B then P1 j else P0 j) y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [← Finset.mul_sum, slaterWedge_apply, Matrix.det_apply]
          congr 1
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp [Units.smul_def, zsmul_eq_mul]
    _ = ∑ k ∈ Finset.range (m + 1), t ^ k * piKOfOrthonormal μ φ k g y := by
          have hpow : (Finset.univ : Finset (Fin m)).powerset =
              (Finset.range (m + 1)).biUnion (fun k ↦ Finset.univ.powersetCard k) := by
            ext B
            rw [Finset.mem_powerset, Finset.mem_biUnion]
            refine ⟨fun _ ↦ ⟨B.card,
              Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ B)),
              Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, rfl⟩⟩,
              fun _ ↦ Finset.subset_univ B⟩
          rw [hpow, Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [piKOfOrthonormal_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun B hB ↦ ?_
            rw [(Finset.mem_powersetCard.mp hB).2]
          · intro k _ k' _ hne
            refine Finset.disjoint_left.mpr fun B hBk hBk' ↦ ?_
            rw [Finset.mem_powersetCard] at hBk hBk'
            exact hne (hBk.2.symm.trans hBk'.2)

/-- Each orthogonal component `piKOfOrthonormal μ φ k g` belongs to `L²(S^m, μ^{⊗ m})` whenever
`φ` and `g` belong to `L²(S, μ)`. -/
theorem piKOfOrthonormal_memLp {S : Type*} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]
    {n m : ℕ} {φ : Fin n → S → ℂ} (hφ : ∀ j : Fin n, MemLp (φ j) 2 μ)
    {g : Fin m → S → ℂ} (hg : ∀ i : Fin m, MemLp (g i) 2 μ) (k : ℕ) :
    MemLp (piKOfOrthonormal μ φ k g) 2 (piMeas m μ) := by
  rw [show piKOfOrthonormal μ φ k g = fun y : Fin m → S ↦
      ∑ B ∈ Finset.univ.powersetCard k,
        slaterWedge (fun i : Fin m ↦
          if i ∈ B then projHPerpOfOrthonormal μ φ (g i) else projHOfOrthonormal μ φ (g i)) y by
    ext y; rfl]
  refine memLp_finset_sum _ fun B _ ↦ slaterWedge_memLp fun i ↦ ?_
  split_ifs
  · exact projHPerpOfOrthonormal_memLp hφ (hg i)
  · exact projHOfOrthonormal_memLp hφ (g i)

/-- Mutual orthogonality of `piKOfOrthonormal μ φ k g` and `piKOfOrthonormal μ φ k' h` in
`L²(S^m, μ^{⊗ m})` for `k ≠ k'` (paper `\eqref{eq:decL2}`). -/
theorem piKOfOrthonormal_orthogonal {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [SigmaFinite μ] {n m : ℕ} {φ : Fin n → S → ℂ}
    (hφ : ∀ j : Fin n, MemLp (φ j) 2 μ)
    (horth : ∀ a b : Fin n, ∫ x : S, starRingEnd ℂ (φ a x) * φ b x ∂μ = if a = b then 1 else 0)
    {g h : Fin m → S → ℂ} (hg : ∀ i : Fin m, MemLp (g i) 2 μ)
    (hh : ∀ i : Fin m, MemLp (h i) 2 μ)
    {k k' : ℕ} (hkk' : k ≠ k') :
    ∫ y : Fin m → S, starRingEnd ℂ (piKOfOrthonormal μ φ k g y) * piKOfOrthonormal μ φ k' h y
      ∂(piMeas m μ) = 0 := by
  classical
  let u (B : Finset (Fin m)) (i : Fin m) : S → ℂ :=
    if i ∈ B then projHPerpOfOrthonormal μ φ (g i) else projHOfOrthonormal μ φ (g i)
  let v (B' : Finset (Fin m)) (i : Fin m) : S → ℂ :=
    if i ∈ B' then projHPerpOfOrthonormal μ φ (h i) else projHOfOrthonormal μ φ (h i)
  have hu_mem (B : Finset (Fin m)) (i : Fin m) : MemLp (u B i) 2 μ := by
    dsimp [u]; split_ifs
    · exact projHPerpOfOrthonormal_memLp hφ (hg i)
    · exact projHOfOrthonormal_memLp hφ (g i)
  have hv_mem (B' : Finset (Fin m)) (i : Fin m) : MemLp (v B' i) 2 μ := by
    dsimp [v]; split_ifs
    · exact projHPerpOfOrthonormal_memLp hφ (hh i)
    · exact projHOfOrthonormal_memLp hφ (h i)
  have heq : (fun y : Fin m → S ↦
      starRingEnd ℂ (piKOfOrthonormal μ φ k g y) * piKOfOrthonormal μ φ k' h y) =
      fun y : Fin m → S ↦
        ∑ B ∈ Finset.univ.powersetCard k, ∑ B' ∈ Finset.univ.powersetCard k',
          starRingEnd ℂ (slaterWedge (u B) y) * slaterWedge (v B') y := by
    ext y
    rw [piKOfOrthonormal_def, piKOfOrthonormal_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [Finset.mul_sum]
  rw [heq, integral_finsetSum _ fun B _ ↦ integrable_finsetSum _ fun B' _ ↦
    integrable_conj_mul_of_memLp (slaterWedge_memLp (hu_mem B)) (slaterWedge_memLp (hv_mem B'))]
  refine Finset.sum_eq_zero fun B hB ↦ ?_
  rw [integral_finsetSum _ fun B' _ ↦
    integrable_conj_mul_of_memLp (slaterWedge_memLp (hu_mem B)) (slaterWedge_memLp (hv_mem B'))]
  refine Finset.sum_eq_zero fun B' hB' ↦ ?_
  rw [integral_conj_slaterWedge_mul (hu_mem B) (hv_mem B')]
  suffices hdet : Matrix.det (Matrix.of fun i j : Fin m ↦
      ∫ x : S, starRingEnd ℂ (u B i x) * v B' j x ∂μ) = 0 by
    rw [hdet, mul_zero]
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun ρ _ ↦ ?_
  have hcard_ne : (B.map ρ.symm.toEmbedding).card ≠ B'.card := by
    rw [Finset.card_map, (Finset.mem_powersetCard.mp hB).2, (Finset.mem_powersetCard.mp hB').2]
    exact hkk'
  have hset_ne : B.map ρ.symm.toEmbedding ≠ B' := fun h ↦ hcard_ne (congrArg Finset.card h)
  have hex : ∃ a : Fin m, (ρ a ∈ B) ↔ ¬(a ∈ B') := by
    by_contra hall
    push Not at hall
    apply hset_ne
    ext a
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rcases hall (ρ.symm b) with ⟨_, h⟩ | ⟨hnot, _⟩
      · exact h
      · rw [Equiv.apply_symm_apply] at hnot
        exact absurd hb hnot
    · intro haB'
      rcases hall a with ⟨h, _⟩ | ⟨_, hnot⟩
      · exact ⟨ρ a, h, Equiv.symm_apply_apply ρ a⟩
      · exact absurd haB' hnot
  obtain ⟨a, ha⟩ := hex
  have hzero : ∏ i : Fin m, (Matrix.of fun r c : Fin m ↦
      ∫ x : S, starRingEnd ℂ (u B r x) * v B' c x ∂μ) (ρ i) i = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp only [Matrix.of_apply, u, v]
    by_cases hρa : ρ a ∈ B
    · have haB' : a ∉ B' := ha.mp hρa
      simp only [hρa, ↓reduceIte, haB']
      exact integral_conj_projHPerp_mul_projH hφ horth (hg (ρ a)) (h a)
    · have haB' : a ∈ B' := Classical.not_not.mp (fun hnot ↦ hρa (ha.mpr hnot))
      simp only [hρa, ↓reduceIte, haB']
      exact integral_conj_projH_mul_projHPerp hφ horth (g (ρ a)) (hh a)
  simp only [Matrix.of_apply] at hzero
  simp [hzero]

/-- Pythagorean norm-squared decomposition of `slaterWedge g` into its orthogonal components
`piKOfOrthonormal μ φ k g` in `L²(S^m, (m!)⁻¹ μ^{⊗ m})` (paper `\eqref{eq:decL2}`). -/
theorem norm_sq_slaterWedge_eq_sum_piK {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [SigmaFinite μ] {n m : ℕ} {φ : Fin n → S → ℂ}
    (hφ : ∀ j : Fin n, MemLp (φ j) 2 μ)
    (horth : ∀ a b : Fin n, ∫ x : S, starRingEnd ℂ (φ a x) * φ b x ∂μ = if a = b then 1 else 0)
    {g : Fin m → S → ℂ} (hg : ∀ i : Fin m, MemLp (g i) 2 μ) :
    ((m.factorial : ℝ))⁻¹ * ∫ y : Fin m → S, ‖slaterWedge g y‖ ^ 2 ∂(piMeas m μ) =
      ∑ k ∈ Finset.range (m + 1),
        ((m.factorial : ℝ))⁻¹ * ∫ y : Fin m → S,
          ‖piKOfOrthonormal μ φ k g y‖ ^ 2 ∂(piMeas m μ) := by
  let s := Finset.range (m + 1)
  let F : ℕ → (Fin m → S) → ℂ := fun k ↦ piKOfOrthonormal μ φ k g
  have hF_mem (k : ℕ) : MemLp (F k) 2 (piMeas m μ) := piKOfOrthonormal_memLp hφ hg k
  have hg_sum : slaterWedge g = fun y : Fin m → S ↦ ∑ k ∈ s, F k y := by
    ext y
    have h1 := slaterWedge_dilation_eq_sum_piK μ φ 1 g y
    simpa [s, F] using h1
  have hnorm_eq (f : (Fin m → S) → ℂ) (hf : MemLp f 2 (piMeas m μ)) :
      (∫ y : Fin m → S, ‖f y‖ ^ 2 ∂(piMeas m μ) : ℝ) =
        (∫ y : Fin m → S, starRingEnd ℂ (f y) * f y ∂(piMeas m μ)).re := by
    have hint : Integrable (fun y : Fin m → S ↦ starRingEnd ℂ (f y) * f y) (piMeas m μ) :=
      integrable_conj_mul_of_memLp hf hf
    have hre : (fun y : Fin m → S ↦ ‖f y‖ ^ 2) =
        fun y : Fin m → S ↦ (starRingEnd ℂ (f y) * f y).re := by
      ext y
      have hcm := Complex.conj_mul' (f y)
      exact_mod_cast (congrArg Complex.re hcm).symm
    rw [hre]
    exact integral_re hint
  have hcx : ∫ y : Fin m → S, starRingEnd ℂ (slaterWedge g y) * slaterWedge g y ∂(piMeas m μ) =
      ∑ k ∈ s, ∫ y : Fin m → S, starRingEnd ℂ (F k y) * F k y ∂(piMeas m μ) := by
    have hexpand : (fun y : Fin m → S ↦
        starRingEnd ℂ (slaterWedge g y) * slaterWedge g y) =
        fun y : Fin m → S ↦ ∑ k ∈ s, ∑ k' ∈ s, starRingEnd ℂ (F k y) * F k' y := by
      ext y
      rw [hg_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hexpand, integral_finsetSum s fun k _ ↦ integrable_finsetSum s fun k' _ ↦
      integrable_conj_mul_of_memLp (hF_mem k) (hF_mem k')]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_finsetSum s fun k' _ ↦ integrable_conj_mul_of_memLp (hF_mem k) (hF_mem k'),
      Finset.sum_eq_single k]
    · intro k' _ hne
      exact piKOfOrthonormal_orthogonal hφ horth hg hg hne.symm
    · intro hnot
      exact absurd hk hnot
  rw [hnorm_eq (slaterWedge g) (slaterWedge_memLp hg), hcx, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hnorm_eq (F k) (hF_mem k)]

end Papers.arxiv_2203_04628
