module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhan Yu, Xuanqiang Zhao, Benchi Zhao, Xin
   Wang, "Optimal quantum dataset for learning a unitary transformation", arXiv:2203.00546,
   https://arxiv.org/abs/2203.00546, DOI: https://doi.org/10.1103/PhysRevApplied.19.034017.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00546.OptimalMixedDataset
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Algebra.MvPolynomial.Basic
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# The Hilbert–Schmidt measure on mixed quantum states

This module defines the Hilbert–Schmidt probability measure on `ι × ι` density matrices via
partial tracing of Haar-random bipartite pure states (Życzkowski and Sommers 2001, cited at
`main.tex:905` of Yu, Zhao, Zhao, and Wang, `arXiv:2203.00546`), establishes its equivalence with
normalized complex Ginibre Wishart matrices `X X† / Tr(X X†)`, proves unitary conjugation
invariance for every finite Hilbert space `ℂ^ι`, and provides the complex polynomial zero-locus
lemma on the complex Ginibre law.

## Main definitions

* `hilbertSchmidtMeasure`: pushforward of the uniform sphere law on `ℂ^(ι × ι)` under
  `ψ ↦ Tr_B |ψ⟩⟨ψ|`.
* `complexGinibreLaw`: the standard complex Ginibre law on `N × N` matrices, defined as the
  matrix reshape of `TauCeti.Probability.properComplexGaussianMeasure 0 1`.

## Main results

* `isProbabilityMeasure_hilbertSchmidtMeasure` and `ae_isDensityMatrix_hilbertSchmidtMeasure`:
  `hilbertSchmidtMeasure ι` is a probability measure supported on density matrices.
* `map_unitary_conj_hilbertSchmidtMeasure`: unitary conjugation invariance of the Hilbert–Schmidt
  measure on every finite index type `ι`.
* `hilbertSchmidtMeasure_fin_eq_map_complexGinibreLaw`: Życzkowski–Sommers equivalence with
  normalized complex Ginibre Wishart matrices (`main.tex:905`).
-/

public section

noncomputable section

open Matrix MeasureTheory Metric Cslib.Quantum TauCeti TauCeti.Probability
open scoped ComplexOrder InnerProductSpace ENNReal

namespace Papers.arxiv_2203_00546

section HilbertSchmidtDefinition

/-- The Hilbert–Schmidt measure on `ι × ι` quantum states, defined as the pushforward of the
Haar-uniform measure on bipartite unit vectors `ψ ∈ S(ℂ^(ι × ι))` under the partial trace
`ψ ↦ Tr_B |ψ⟩⟨ψ|` (`main.tex:905`, Życzkowski–Sommers 2001). -/
def hilbertSchmidtMeasure (ι : Type*) [Fintype ι] :
    Measure (Matrix ι ι ℂ) :=
  (uniformSphereMeasure (EuclideanSpace ℂ (ι × ι))).map
    (fun ψ ↦ partialTraceRight (pureState ψ.val))

/-- Characterization of `hilbertSchmidtMeasure` as a pushforward of the bipartite uniform sphere
measure. -/
theorem hilbertSchmidtMeasure_eq_map (ι : Type*) [Fintype ι] :
    hilbertSchmidtMeasure ι =
      (uniformSphereMeasure (EuclideanSpace ℂ (ι × ι))).map
        (fun ψ ↦ partialTraceRight (pureState ψ.val)) := by
  rw [hilbertSchmidtMeasure]

private theorem continuous_partialTraceRight_pureState (ι : Type*) [Fintype ι] :
    Continuous (fun ψ : sphere (0 : EuclideanSpace ℂ (ι × ι)) 1 ↦
      partialTraceRight (pureState ψ.val)) := by
  change Continuous fun ψ : sphere (0 : EuclideanSpace ℂ (ι × ι)) 1 ↦
    fun i j : ι ↦ partialTraceRight (pureState ψ.val) i j
  rw [continuous_pi_iff]
  intro i
  rw [continuous_pi_iff]
  intro j
  simp only [partialTraceRight_apply, pureState_apply]
  refine continuous_finsetSum _ fun k _ ↦ Continuous.mul ?_ ?_
  · exact (EuclideanSpace.proj (i, k)).continuous.comp continuous_subtype_val
  · exact continuous_star.comp ((EuclideanSpace.proj (j, k)).continuous.comp continuous_subtype_val)

private theorem measurable_partialTraceRight_pureState (ι : Type*) [Fintype ι] :
    Measurable (fun ψ : sphere (0 : EuclideanSpace ℂ (ι × ι)) 1 ↦
      partialTraceRight (pureState ψ.val)) :=
  (continuous_partialTraceRight_pureState ι).measurable

/-- `hilbertSchmidtMeasure ι` is a probability measure for every nonempty finite index type `ι`. -/
theorem isProbabilityMeasure_hilbertSchmidtMeasure {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsProbabilityMeasure (hilbertSchmidtMeasure ι) := by
  classical
  have hnt : Nontrivial (EuclideanSpace ℂ (ι × ι)) := by
    let i₀ : ι := Classical.arbitrary ι
    refine ⟨⟨EuclideanSpace.single (i₀, i₀) 1, 0, ?_⟩⟩
    intro h0
    have := congrArg (fun v : EuclideanSpace ℂ (ι × ι) ↦ v.ofLp (i₀, i₀)) h0
    simp [EuclideanSpace.single] at this
  have : Nontrivial (EuclideanSpace ℂ (ι × ι)) := hnt
  rw [hilbertSchmidtMeasure_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_partialTraceRight_pureState ι).aemeasurable).mpr inferInstance

/-- The set of density matrices is closed (hence measurable). -/
theorem isClosed_isDensityMatrix (ι : Type*) [Fintype ι] :
    IsClosed {ρ : Matrix ι ι ℂ | IsDensityMatrix ρ} := by
  have hset : {ρ : Matrix ι ι ℂ | IsDensityMatrix ρ} =
      ({ρ : Matrix ι ι ℂ | ρᴴ = ρ} ∩
        ⋂ (x : ι → ℂ), {ρ : Matrix ι ι ℂ | 0 ≤ (star x ⬝ᵥ ρ *ᵥ x).re ∧
          (star x ⬝ᵥ ρ *ᵥ x).im = 0}) ∩
      {ρ : Matrix ι ι ℂ | ρ.trace = 1} := by
    ext ρ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hpsd, htr⟩
      refine ⟨⟨hpsd.isHermitian.eq, fun x ↦ ?_⟩, htr⟩
      have h0 : (0 : ℂ) ≤ star x ⬝ᵥ ρ *ᵥ x :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
      rw [Complex.le_def] at h0
      exact ⟨h0.1, h0.2.symm⟩
    · rintro ⟨⟨hherm, hquad⟩, htr⟩
      refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm, fun x ↦ ?_⟩, htr⟩
      rw [Complex.le_def]
      exact ⟨(hquad x).1, (hquad x).2.symm⟩
  rw [hset]
  refine (IsClosed.inter ?_ ?_).inter ?_
  · exact isClosed_eq (Continuous.matrix_conjTranspose continuous_id) continuous_id
  · refine isClosed_iInter fun x ↦ ?_
    have hcont : Continuous fun ρ : Matrix ι ι ℂ ↦ star x ⬝ᵥ ρ *ᵥ x := by
      simp only [dotProduct, mulVec]
      refine continuous_finsetSum _ fun i _ ↦ Continuous.mul continuous_const ?_
      refine continuous_finsetSum _ fun j _ ↦ Continuous.mul ?_ continuous_const
      exact (continuous_apply j).comp (continuous_apply i)
    exact IsClosed.inter
      (isClosed_le continuous_const (Complex.continuous_re.comp hcont))
      (isClosed_eq (Complex.continuous_im.comp hcont) continuous_const)
  · exact isClosed_eq (Continuous.matrix_trace continuous_id) continuous_const

/-- A random matrix drawn from `hilbertSchmidtMeasure ι` is almost surely a density matrix. -/
theorem ae_isDensityMatrix_hilbertSchmidtMeasure {ι : Type*} [Fintype ι] :
    ∀ᵐ ρ ∂hilbertSchmidtMeasure ι, IsDensityMatrix ρ := by
  rw [hilbertSchmidtMeasure_eq_map,
    ae_map_iff (measurable_partialTraceRight_pureState ι).aemeasurable
      (isClosed_isDensityMatrix ι).measurableSet]
  exact Filter.Eventually.of_forall fun ψ ↦
    (isDensityMatrix_pureState (mem_sphere_zero_iff_norm.mp ψ.2)).partialTraceRight

/-- Reindexing a bipartite Hilbert–Schmidt state by a bijection `e : ι ≃ κ` preserves the
Hilbert–Schmidt measure. -/
theorem map_submatrix_hilbertSchmidtMeasure {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    (hilbertSchmidtMeasure κ).map (fun M ↦ M.submatrix e e) = hilbertSchmidtMeasure ι := by
  let Φ : EuclideanSpace ℂ (κ × κ) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (ι × ι) :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun p ↦ ψ.ofLp (e p.1, e p.2))
      invFun := fun φ ↦ WithLp.toLp 2 (fun q ↦ φ.ofLp (e.symm q.1, e.symm q.2))
      left_inv := fun ψ ↦ by ext ⟨a, b⟩; simp
      right_inv := fun φ ↦ by ext ⟨a, b⟩; simp
      map_add' := fun ψ₁ ψ₂ ↦ by ext ⟨a, b⟩; rfl
      map_smul' := fun r ψ ↦ by ext ⟨a, b⟩; rfl
      norm_map' := fun ψ ↦ by
        change ‖WithLp.toLp 2 (fun p : ι × ι ↦ ψ.ofLp (e p.1, e p.2))‖ = ‖ψ‖
        have hsq : ‖WithLp.toLp 2 (fun p : ι × ι ↦ ψ.ofLp (e p.1, e p.2))‖ ^ 2 = ‖ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Equiv.sum_comp (Equiv.prodCongr e e) (fun q : κ × κ ↦ ‖ψ.ofLp q‖ ^ 2)
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun p : ι × ι ↦ ψ.ofLp (e p.1, e p.2))),
          norm_nonneg ψ] }
  have hsub_meas : Measurable (fun M : Matrix κ κ ℂ ↦ M.submatrix e e) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simpa [Matrix.submatrix_apply] using
      (Matrix.measurable_apply (i := e i) (j := e j) (α := ℂ) (m := κ) (n := κ))
  rw [hilbertSchmidtMeasure_eq_map, hilbertSchmidtMeasure_eq_map,
    ← LinearIsometryEquiv.map_uniformSphereMeasure Φ,
    Measure.map_map hsub_meas (measurable_partialTraceRight_pureState κ),
    Measure.map_map (measurable_partialTraceRight_pureState ι)
      (Φ.continuous.measurable.subtype_map _)]
  congr 1
  funext ψ
  ext i j
  simp only [Function.comp_apply, Matrix.submatrix_apply, partialTraceRight_apply,
    pureState_apply, Subtype.map_coe]
  exact (Equiv.sum_comp e (fun k : κ ↦ ψ.val.ofLp (e i, k) * star (ψ.val.ofLp (e j, k)))).symm

/-- Unitary conjugation invariance of the Hilbert–Schmidt measure on every finite index type `ι`. -/
theorem map_unitary_conj_hilbertSchmidtMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    (hilbertSchmidtMeasure ι).map (fun ρ ↦ U * ρ * Uᴴ) = hilbertSchmidtMeasure ι := by
  have hU1 : Uᴴ * U = 1 := (Matrix.star_eq_conjTranspose U) ▸ mem_unitaryGroup_iff'.mp hU
  have hU2 : U * Uᴴ = 1 := (Matrix.star_eq_conjTranspose U) ▸ mem_unitaryGroup_iff.mp hU
  let act : Matrix ι ι ℂ → EuclideanSpace ℂ (ι × ι) → EuclideanSpace ℂ (ι × ι) :=
    fun M ψ ↦ WithLp.toLp 2 fun p ↦ ∑ j : ι, M p.1 j * ψ.ofLp (j, p.2)
  have hact_mul : ∀ M₁ M₂ ψ, act M₁ (act M₂ ψ) = act (M₁ * M₂) ψ := by
    intro M₁ M₂ ψ
    ext ⟨i, k⟩
    simp only [act, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hact_one : ∀ ψ, act 1 ψ = ψ := by
    intro ψ
    ext ⟨i, k⟩
    simp [act, Matrix.one_apply]
  let Φ : EuclideanSpace ℂ (ι × ι) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (ι × ι) :=
    { toFun := act U
      invFun := act Uᴴ
      left_inv := fun ψ ↦ by rw [hact_mul, hU1, hact_one]
      right_inv := fun ψ ↦ by rw [hact_mul, hU2, hact_one]
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext ⟨i, k⟩
        simp [act, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r ψ ↦ by
        ext ⟨i, k⟩
        simp [act, Complex.real_smul, Finset.mul_sum, mul_left_comm]
      norm_map' := fun ψ ↦ by
        change ‖act U ψ‖ = ‖ψ‖
        have hsq : ‖act U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
            Fintype.sum_prod_type]
          rw [Finset.sum_comm, Finset.sum_comm (f := fun i k ↦ ‖ψ.ofLp (i, k)‖ ^ 2)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          let col : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ ψ.ofLp (i, k)
          have hnorm_col : ‖applyUnitary ⟨U, hU⟩ col‖ ^ 2 = ‖col‖ ^ 2 := by
            rw [norm_applyUnitary]
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hnorm_col
          simpa [act, col, applyUnitary_ofLp, mulVec, dotProduct] using hnorm_col
        nlinarith [norm_nonneg (act U ψ), norm_nonneg ψ] }
  have hconj_meas : Measurable (fun ρ : Matrix ι ι ℂ ↦ U * ρ * Uᴴ) := by fun_prop
  rw [hilbertSchmidtMeasure_eq_map,
    Measure.map_map hconj_meas (measurable_partialTraceRight_pureState ι)]
  conv_rhs => rw [← LinearIsometryEquiv.map_uniformSphereMeasure Φ]
  rw [Measure.map_map (measurable_partialTraceRight_pureState ι)
    (Φ.continuous.measurable.subtype_map _)]
  congr 1
  funext ψ
  ext i j
  have hΦ : ∀ p : ι × ι, (Φ ψ.val).ofLp p = ∑ a : ι, U p.1 a * ψ.val.ofLp (a, p.2) := fun _ ↦ rfl
  simp only [Function.comp_apply, Matrix.mul_apply, conjTranspose_apply, partialTraceRight_apply,
    pureState_apply, Subtype.map_coe, hΦ, map_sum, map_mul, RCLike.star_def]
  calc ∑ b : ι, (∑ a : ι, U i a * ∑ k : ι, ψ.val.ofLp (a, k) *
          (starRingEnd ℂ) (ψ.val.ofLp (b, k))) * (starRingEnd ℂ) (U j b)
      = ∑ b : ι, ∑ a : ι, ∑ k : ι,
          U i a * ψ.val.ofLp (a, k) * ((starRingEnd ℂ) (U j b) *
            (starRingEnd ℂ) (ψ.val.ofLp (b, k))) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ a : ι, ∑ b : ι, ∑ k : ι,
          U i a * ψ.val.ofLp (a, k) * ((starRingEnd ℂ) (U j b) *
            (starRingEnd ℂ) (ψ.val.ofLp (b, k))) := Finset.sum_comm
    _ = ∑ a : ι, ∑ k : ι, ∑ b : ι,
          U i a * ψ.val.ofLp (a, k) * ((starRingEnd ℂ) (U j b) *
            (starRingEnd ℂ) (ψ.val.ofLp (b, k))) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : ι, ∑ a : ι, ∑ b : ι,
          U i a * ψ.val.ofLp (a, k) * ((starRingEnd ℂ) (U j b) *
            (starRingEnd ℂ) (ψ.val.ofLp (b, k))) := Finset.sum_comm
    _ = ∑ k : ι, (∑ a : ι, U i a * ψ.val.ofLp (a, k)) *
          ∑ b : ι, (starRingEnd ℂ) (U j b) * (starRingEnd ℂ) (ψ.val.ofLp (b, k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]

end HilbertSchmidtDefinition

section ZyczkowskiSommers

/-- Standard complex Ginibre law on `N × N` matrices: independent standard proper complex
Gaussian entries, realized as the reshape of
`TauCeti.Probability.properComplexGaussianMeasure 0 1`. -/
def complexGinibreLaw (N : ℕ) : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  (properComplexGaussianMeasure (0 : Fin N × Fin N → ℂ) 1).map
    (fun z ↦ Matrix.of fun i j ↦ z (i, j))

/-- Characterization of `complexGinibreLaw` as a pushforward of
`TauCeti.Probability.properComplexGaussianMeasure 0 1`. -/
theorem complexGinibreLaw_eq_map (N : ℕ) :
    complexGinibreLaw N =
      (properComplexGaussianMeasure (0 : Fin N × Fin N → ℂ) 1).map
        (fun z ↦ Matrix.of fun i j ↦ z (i, j)) := by
  rw [complexGinibreLaw]

/-- Real linear isometric equivalence identifying `EuclideanSpace ℂ κ` with
`EuclideanSpace ℝ (κ ⊕ κ)` via real and imaginary parts. -/
private def complexEuclideanToReal (κ : Type*) [Fintype κ] :
    EuclideanSpace ℂ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (κ ⊕ κ) where
  toFun ψ := complexToRealEuclidean κ ψ.ofLp
  invFun x := WithLp.toLp 2 ((complexToRealEuclidean κ).symm x)
  left_inv ψ := by
    ext i
    exact congrFun ((complexToRealEuclidean κ).symm_apply_apply ψ.ofLp) i
  right_inv x := (complexToRealEuclidean κ).apply_symm_apply x
  map_add' ψ φ := map_add (complexToRealEuclidean κ) ψ.ofLp φ.ofLp
  map_smul' r ψ := map_smul (complexToRealEuclidean κ) r ψ.ofLp
  norm_map' ψ := by
    change ‖complexToRealEuclidean κ ψ.ofLp‖ = ‖ψ‖
    have hsq : ‖complexToRealEuclidean κ ψ.ofLp‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp only [complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr,
        Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (complexToRealEuclidean κ ψ.ofLp), norm_nonneg ψ]

/-- Trace normalization `A ↦ (Tr A)⁻¹ • A` is measurable on complex matrices. -/
theorem measurable_normalizeGram (N : ℕ) :
    Measurable (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A.trace⁻¹ • A) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  have htr : Measurable (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A.trace) :=
    (Continuous.matrix_trace continuous_id).measurable
  exact (htr.inv).mul Matrix.measurable_apply

/-- Normalized Wishart map `X ↦ (Tr (X X†))⁻¹ • (X X†)` is measurable on complex matrices. -/
theorem measurable_normalizeWishart (N : ℕ) :
    Measurable (fun X : Matrix (Fin N) (Fin N) ℂ ↦ ((X * Xᴴ).trace)⁻¹ • (X * Xᴴ)) :=
  (measurable_normalizeGram N).comp (measurable_matrix_mul_conjTranspose continuous_star.measurable)

/-- **Życzkowski–Sommers equivalence (`main.tex:905`)**: for every `N ≥ 1`, the Hilbert–Schmidt
measure on `N × N` density matrices equals the distribution of normalized complex Ginibre Wishart
matrices `X X† / Tr(X X†)` with `X ~ complexGinibreLaw N`. -/
theorem hilbertSchmidtMeasure_fin_eq_map_complexGinibreLaw (N : ℕ) [NeZero N] :
    hilbertSchmidtMeasure (Fin N) =
      (complexGinibreLaw N).map (fun X ↦ ((X * Xᴴ).trace)⁻¹ • (X * Xᴴ)) := by
  let κ := Fin N × Fin N
  let Eℂ := EuclideanSpace ℂ κ
  let Eℝ := EuclideanSpace ℝ (κ ⊕ κ)
  let eℂ : sphere (0 : Eℂ) 1 :=
    ⟨EuclideanSpace.single ((0 : Fin N), (0 : Fin N)) 1, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖EuclideanSpace.single ((0 : Fin N), (0 : Fin N)) (1 : ℂ)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ((0 : Fin N), (0 : Fin N))]
        · simp [EuclideanSpace.single]
        · intro x _ hx; simp [EuclideanSpace.single, hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      nlinarith [norm_nonneg (EuclideanSpace.single ((0 : Fin N), (0 : Fin N)) (1 : ℂ))]⟩
  let iso : Eℂ ≃ₗᵢ[ℝ] Eℝ := complexEuclideanToReal κ
  let eℝ : sphere (0 : Eℝ) 1 := ⟨iso eℂ.val, by simp⟩
  let φ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (Real.exp (-r ^ 2) / Real.pi ^ (N * N))
  have hφ : Measurable φ := by fun_prop
  have hgauss_Eℝ :
      (properComplexGaussianMeasure (0 : κ → ℂ) 1).map (complexToRealEuclidean κ) =
        (volume : Measure Eℝ).withDensity (fun x ↦ φ ‖x‖) := by
    rw [properComplexGaussianMeasure_eq_withDensity _ Matrix.PosDef.one]
    let e_meas : (κ → ℂ) ≃ᵐ Eℝ := (complexToRealEuclidean κ).toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving e_meas volume volume :=
      volume_preserving_complexToRealEuclidean
    change (volume.withDensity (properComplexGaussianPDF 0 1)).map e_meas = _
    rw [e_meas.map_withDensity, hmp.map_eq]
    congr 1
    funext x
    rw [properComplexGaussianPDF_one]
    simp only [φ, Pi.zero_apply, sub_zero, Fintype.card_prod, Fintype.card_fin, κ]
    congr 2
    have hnorm : ‖x‖ ^ 2 = ∑ p : κ, ‖(complexToRealEuclidean κ).symm x p‖ ^ 2 := by
      have h1 : ‖(iso.symm x : Eℂ)‖ = ‖x‖ := iso.symm.norm_map x
      rw [← h1, EuclideanSpace.norm_sq_eq]
      rfl
    rw [hnorm]
    rfl
  have hdir_Eℝ :
      ((properComplexGaussianMeasure (0 : κ → ℂ) 1).map (complexToRealEuclidean κ)).map
        (sphereDirection eℝ) = uniformSphereMeasure Eℝ := by
    have hfin : IsFiniteMeasure ((volume : Measure Eℝ).withDensity fun x ↦ φ ‖x‖) := by
      rw [← hgauss_Eℝ]
      exact Measure.isFiniteMeasure_map _ _
    have hprob_Eℝ : IsProbabilityMeasure
        ((properComplexGaussianMeasure (0 : κ → ℂ) 1).map (complexToRealEuclidean κ)) :=
      (Measure.isProbabilityMeasure_map_iff
        (complexToRealEuclidean κ).continuous.measurable.aemeasurable).mpr inferInstance
    have hprob_rad :
        IsProbabilityMeasure (((volume : Measure Eℝ).withDensity fun x ↦ φ ‖x‖).map (‖·‖)) := by
      rw [← hgauss_Eℝ]
      exact (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).mpr
        hprob_Eℝ
    have hpolar := map_sphereDirection_prod_norm_withDensity eℝ hφ
    have hfst := congrArg (Measure.map Prod.fst) hpolar
    rw [Measure.map_map measurable_fst ((measurable_sphereDirection eℝ).prodMk measurable_norm),
      Measure.map_fst_prod, measure_univ, one_smul] at hfst
    rw [hgauss_Eℝ]
    exact hfst
  have hdir_Eℂ :
      (properComplexGaussianMeasure (0 : κ → ℂ) 1).map
        (fun z ↦ sphereDirection eℂ (WithLp.toLp 2 z)) = uniformSphereMeasure Eℂ := by
    let isoMap : sphere (0 : Eℝ) 1 → sphere (0 : Eℂ) 1 :=
      Subtype.map iso.symm fun x (hx : x ∈ sphere (0 : Eℝ) 1) ↦ by
        simpa [mem_sphere_zero_iff_norm] using hx
    have h1 := congrArg (Measure.map isoMap) hdir_Eℝ
    have hmap_sph : (uniformSphereMeasure Eℝ).map isoMap = uniformSphereMeasure Eℂ :=
      LinearIsometryEquiv.map_uniformSphereMeasure iso.symm
    rw [hmap_sph,
      Measure.map_map (iso.symm.continuous.measurable.subtype_map _)
        (measurable_sphereDirection eℝ),
      Measure.map_map ((iso.symm.continuous.measurable.subtype_map _).comp
        (measurable_sphereDirection eℝ)) (complexToRealEuclidean κ).continuous.measurable] at h1
    rw [← h1]
    congr 1
    funext z
    ext p
    by_cases hz : WithLp.toLp 2 z = (0 : Eℂ)
    · have hcz : complexToRealEuclidean κ z = 0 := by
        have : iso (WithLp.toLp 2 z) = 0 := by rw [hz, map_zero]
        exact this
      simp only [Function.comp_apply, Subtype.map_coe, hz, hcz, sphereDirection_zero]
      change eℂ.val.ofLp p = (iso.symm (iso eℂ.val)).ofLp p
      rw [iso.symm_apply_apply]
    · have hcz : complexToRealEuclidean κ z ≠ 0 := by
        intro h0
        apply hz
        have : iso (WithLp.toLp 2 z) = 0 := h0
        exact iso.injective (by simpa using this)
      have hnorm : ‖complexToRealEuclidean κ z‖ = ‖WithLp.toLp 2 z‖ :=
        iso.norm_map (WithLp.toLp 2 z)
      simp only [Function.comp_apply, Subtype.map_coe,
        coe_sphereDirection_of_ne_zero eℝ hcz, coe_sphereDirection_of_ne_zero eℂ hz,
        NormedSpace.normalize, hnorm, map_smul]
      have hsymm : iso.symm (complexToRealEuclidean κ z) = WithLp.toLp 2 z :=
        iso.symm_apply_apply (WithLp.toLp 2 z)
      rw [hsymm]
  have hcomp_meas : Measurable (fun z : κ → ℂ ↦ sphereDirection eℂ (WithLp.toLp 2 z)) :=
    (measurable_sphereDirection eℂ).comp (WithLp.measurable_toLp 2 _)
  have hreshape_meas : Measurable (fun z : Fin N × Fin N → ℂ ↦ Matrix.of fun i j ↦ z (i, j)) :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (i, j)
  rw [hilbertSchmidtMeasure_eq_map, ← hdir_Eℂ,
    Measure.map_map (measurable_partialTraceRight_pureState (Fin N)) hcomp_meas,
    complexGinibreLaw_eq_map,
    Measure.map_map (measurable_normalizeWishart N) hreshape_meas]
  refine Measure.map_congr ?_
  have hne_ae : ∀ᵐ z ∂properComplexGaussianMeasure (0 : κ → ℂ) 1,
      WithLp.toLp 2 z ≠ (0 : Eℂ) := by
    have hvol0 : (volume : Measure (κ → ℂ)) {0} = 0 := measure_singleton 0
    have hpc0 : properComplexGaussianMeasure (0 : κ → ℂ) 1 {0} = 0 := by
      rw [properComplexGaussianMeasure_eq_withDensity _ Matrix.PosDef.one]
      exact withDensity_absolutelyContinuous _ _ hvol0
    have hae0 : ∀ᵐ z ∂properComplexGaussianMeasure (0 : κ → ℂ) 1, z ≠ 0 := by
      rw [ae_iff]
      simpa using hpc0
    filter_upwards [hae0] with z hz hto
    apply hz
    funext p
    have := congrArg (fun v : Eℂ ↦ v.ofLp p) hto
    simpa using this
  filter_upwards [hne_ae] with z hz
  let X : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ z (i, j)
  have htr : (X * Xᴴ).trace = ((‖WithLp.toLp 2 z‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ p : κ, ‖(WithLp.toLp 2 z).ofLp p‖ ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, ‖z (i, j)‖ ^ 2 := by
      simpa [κ] using Fintype.sum_prod_type (fun p : Fin N × Fin N ↦ ‖z p‖ ^ 2)
    rw [hsum]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, X,
      of_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  ext i j
  simp only [Function.comp_apply, coe_sphereDirection_of_ne_zero eℂ hz, NormedSpace.normalize,
    partialTraceRight_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    conjTranspose_apply, htr, X, of_apply, Complex.star_def, Finset.mul_sum]
  have hcoord : ∀ p : κ, (‖WithLp.toLp 2 z‖⁻¹ • WithLp.toLp 2 z).ofLp p =
      ((‖WithLp.toLp 2 z‖⁻¹ : ℝ) : ℂ) * z p := fun p ↦ by
    simp [Complex.real_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hcoord (i, k), hcoord (j, k), map_mul, Complex.conj_ofReal]
  push_cast
  ring

end ZyczkowskiSommers

section ComplexPolynomialNull

/-- Extract the real-part multivariate polynomial in `ℝ[X]` from a complex polynomial `P ∈ ℂ[X]`. -/
private def rePoly {σ : Type*} (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  P.support.sum fun m ↦ MvPolynomial.monomial m (P.coeff m).re

private theorem eval_rePoly {σ : Type*} [Finite σ] (P : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval x (rePoly P) = (MvPolynomial.eval (fun k ↦ (x k : ℂ)) P).re := by
  let : Fintype σ := Fintype.ofFinite σ
  rw [rePoly, map_sum, MvPolynomial.eval_eq', Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.eval_monomial]
  have hfin : (m.prod fun i e ↦ x i ^ e) = ∏ i : σ, x i ^ m i :=
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)
  have hprod : (∏ i : σ, (x i : ℂ) ^ m i) = ((∏ i : σ, x i ^ m i : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hfin, hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Split a complex `N × N` matrix into its `2 N^2` real coordinates. -/
def matrixToRealPi (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ ≃ᵐ ((Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ) :=
  (Matrix.ofMeasurableEquiv (Fin N) (Fin N) ℂ).symm.trans <|
    (MeasurableEquiv.curry (Fin N) (Fin N) ℂ).symm.trans <|
      (complexToRealEuclidean (Fin N × Fin N)).toHomeomorph.toMeasurableEquiv.trans
        (MeasurableEquiv.toLp 2 ((Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ)).symm

/-- Entrywise description of `matrixToRealPi`. -/
theorem matrixToRealPi_apply (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) :
    matrixToRealPi N X =
      Sum.elim (fun p : Fin N × Fin N ↦ (X p.1 p.2).re)
        (fun p : Fin N × Fin N ↦ (X p.1 p.2).im) := by
  funext k
  cases k <;>
    (simp [matrixToRealPi, MeasurableEquiv.curry, complexToRealEuclidean_apply]; rfl)

/-- If a complex multivariate polynomial `P` in the real and imaginary parts of an `N × N` complex
matrix has nonzero real part at some real point `x₀`, then `P` is nonzero almost surely under
`complexGinibreLaw N`. -/
theorem complexGinibreLaw_ae_eval_ne_zero (N : ℕ)
    (P : MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℂ)
    (x₀ : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ)
    (hx₀ : (MvPolynomial.eval (fun k ↦ (x₀ k : ℂ)) P).re ≠ 0) :
    ∀ᵐ X ∂complexGinibreLaw N,
      MvPolynomial.eval (fun k ↦ (matrixToRealPi N X k : ℂ)) P ≠ 0 := by
  have hre_ne : rePoly P ≠ 0 := by
    intro h0
    apply hx₀
    rw [← eval_rePoly, h0, map_zero]
  have hnull_real : (volume : Measure ((Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ))
      {x | MvPolynomial.eval x (rePoly P) = 0} = 0 :=
    MvPolynomial.volume_setOfPred_eval_eq_zero (rePoly P) hre_ne
  let vecToRealPi : (Fin N × Fin N → ℂ) ≃ᵐ ((Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ) :=
    (complexToRealEuclidean (Fin N × Fin N)).toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.toLp 2 ((Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ)).symm
  have hmp_vec : MeasurePreserving vecToRealPi volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (ι := (Fin N × Fin N) ⊕ (Fin N × Fin N))).comp volume_preserving_complexToRealEuclidean
  have hreshape_meas : Measurable (fun z : Fin N × Fin N → ℂ ↦ Matrix.of fun i j ↦ z (i, j)) :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (i, j)
  have hmeas_zero : MeasurableSet
      {X : Matrix (Fin N) (Fin N) ℂ |
        MvPolynomial.eval (fun k ↦ (matrixToRealPi N X k : ℂ)) P ≠ 0} := by
    have heval : Measurable (fun X : Matrix (Fin N) (Fin N) ℂ ↦
        MvPolynomial.eval (fun k ↦ (matrixToRealPi N X k : ℂ)) P) :=
      (MvPolynomial.measurable_eval P).comp
        (Measurable.of_eval fun k ↦
          Complex.continuous_ofReal.measurable.comp
            ((measurable_pi_apply k).comp (matrixToRealPi N).measurable))
    exact (heval (measurableSet_singleton 0)).compl
  rw [complexGinibreLaw_eq_map, ae_map_iff hreshape_meas.aemeasurable hmeas_zero]
  have hpc_ac : properComplexGaussianMeasure (0 : Fin N × Fin N → ℂ) 1 ≪ volume := by
    rw [properComplexGaussianMeasure_eq_withDensity _ Matrix.PosDef.one]
    exact withDensity_absolutelyContinuous _ _
  rw [ae_iff]
  have hsub : {z : Fin N × Fin N → ℂ |
      ¬MvPolynomial.eval (fun k ↦ (matrixToRealPi N (Matrix.of fun i j ↦ z (i, j)) k : ℂ)) P ≠ 0} ⊆
      vecToRealPi ⁻¹' {x | MvPolynomial.eval x (rePoly P) = 0} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, not_not] at hz
    have hcomp : matrixToRealPi N (Matrix.of fun i j ↦ z (i, j)) = vecToRealPi z := by
      funext k
      cases k <;> simp [matrixToRealPi_apply, vecToRealPi, complexToRealEuclidean_apply]
    change MvPolynomial.eval (vecToRealPi z) (rePoly P) = 0
    rw [eval_rePoly, ← hcomp, hz, Complex.zero_re]
  refine hpc_ac (measure_mono_null hsub ?_)
  rw [hmp_vec.measure_preimage
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero (rePoly P)).nullMeasurableSet]
  exact hnull_real

/-- Symbolic complex matrix `A_poly` over `MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℂ`. -/
private def symbolicMatrix (N : ℕ) :
    Matrix (Fin N) (Fin N) (MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℂ) :=
  Matrix.of fun i j ↦
    MvPolynomial.X (Sum.inl (i, j)) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr (i, j))

private def symbolicConjTranspose (N : ℕ) :
    Matrix (Fin N) (Fin N) (MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℂ) :=
  Matrix.of fun i j ↦
    MvPolynomial.X (Sum.inl (j, i)) - MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr (j, i))

/-- Symbolic Gram matrix `X * Xᴴ` in the real and imaginary parts of `X`. -/
def symbolicGram (N : ℕ) :
    Matrix (Fin N) (Fin N) (MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℂ) :=
  symbolicMatrix N * symbolicConjTranspose N

/-- Evaluating `symbolicGram N` at the real/imaginary parts of `X` yields `X * Xᴴ`. -/
theorem eval_symbolicGram (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) :
    (symbolicGram N).map (MvPolynomial.eval (fun k ↦ (matrixToRealPi N X k : ℂ))) = X * Xᴴ := by
  let φ := MvPolynomial.eval (fun k ↦ (matrixToRealPi N X k : ℂ))
  have hA : (symbolicMatrix N).map φ = X := by
    ext i j
    simp only [Matrix.map_apply, symbolicMatrix, of_apply, φ, map_add, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C, matrixToRealPi_apply, Sum.elim_inl, Sum.elim_inr]
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hAc : (symbolicConjTranspose N).map φ = Xᴴ := by
    ext i j
    simp only [Matrix.map_apply, symbolicConjTranspose, of_apply, φ, map_sub, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C, matrixToRealPi_apply, Sum.elim_inl, Sum.elim_inr,
      conjTranspose_apply, RCLike.star_def]
    apply Complex.ext <;> simp
  change φ.mapMatrix (symbolicMatrix N * symbolicConjTranspose N) = X * Xᴴ
  rw [map_mul]
  exact congrArg₂ (· * ·) hA hAc

/-- Evaluating `symbolicGram N` at a real matrix `B` (zero imaginary parts) yields `(B * Bᵀ)`. -/
theorem eval_symbolicGram_real (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ) :
    (symbolicGram N).map
      (MvPolynomial.eval (fun k ↦
        ((Sum.elim (fun p : Fin N × Fin N ↦ B p.1 p.2) (fun _ ↦ (0 : ℝ)) k : ℝ) : ℂ))) =
      (B * Bᵀ).map Complex.ofReal := by
  let x : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ :=
    Sum.elim (fun p : Fin N × Fin N ↦ B p.1 p.2) (fun _ ↦ 0)
  let φ := MvPolynomial.eval (fun k ↦ (x k : ℂ))
  have hA : (symbolicMatrix N).map φ = B.map Complex.ofReal := by
    ext i j
    simp [Matrix.map_apply, symbolicMatrix, φ, x]
  have hAc : (symbolicConjTranspose N).map φ = Bᵀ.map Complex.ofReal := by
    ext i j
    simp [Matrix.map_apply, symbolicConjTranspose, φ, x]
  change φ.mapMatrix (symbolicMatrix N * symbolicConjTranspose N) = (B * Bᵀ).map Complex.ofReal
  rw [map_mul]
  change (symbolicMatrix N).map φ * (symbolicConjTranspose N).map φ = _
  rw [hA, hAc]
  ext i j
  simp [Matrix.mul_apply, Matrix.map_apply]

end ComplexPolynomialNull

end Papers.arxiv_2203_00546
