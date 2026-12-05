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

public import Papers.arxiv_2203_00546.HilbertSchmidtMeasure
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Almost-sure spectral properties and Appendix Corollary S2

This module completes the formalization of Appendix Corollary S2 (`main.tex:901-910`) of Yu,
Zhao, Zhao, and Wang (`arXiv:2203.00546`), proving that two independent random mixed states drawn
from the Hilbert–Schmidt measure almost surely satisfy all hypotheses of Proposition 3 and hence
yield zero expected quantum risk: `𝔼_U[𝔼_𝒟[R_U(V)]] = 0`.

## Main results

* `ae_posDef_hilbertSchmidtMeasure_fin`: a Hilbert–Schmidt random mixed state is almost surely
  full-rank (`PosDef`).
* `ae_hasNondegenerateEigenvalues_hilbertSchmidtMeasure_fin`: a Hilbert–Schmidt random mixed
  state almost surely has nondegenerate (simple) eigenvalues (`main.tex:909`).
* `ae_eigenvectorsNonorthogonal_hilbertSchmidtMeasure_fin`: two independent Hilbert–Schmidt
  random mixed states almost surely have mutually nonorthogonal eigenvectors (`main.tex:909`).
* `corollary_random_hilbert_schmidt_ae_sufficient`,
  `corollary_random_hilbert_schmidt_ae_risk_zero`, and
  `corollary_random_hilbert_schmidt_expected_risk_zero` (Appendix Corollary S2,
  `main.tex:901-910`).
-/

public section

noncomputable section

open Matrix MeasureTheory Metric Cslib.Quantum TauCeti TauCeti.Probability
open scoped ComplexOrder InnerProductSpace ENNReal

namespace Papers.arxiv_2203_00546

section AlmostSureSpectralProperties

private theorem single_one_ne_zero {ι : Type*} [DecidableEq ι] (i : ι) :
    (Pi.single i (1 : ℂ) : ι → ℂ) ≠ 0 := by
  intro h
  have h1 := congrFun h i
  simp at h1

private theorem posDef_trace_re_pos {N : ℕ} [NeZero N] {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosDef) : 0 < A.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hlt := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 (single_one_ne_zero i)
  have hdiag : star (Pi.single i (1 : ℂ)) ⬝ᵥ A *ᵥ Pi.single i (1 : ℂ) = A i i := by
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [hdiag, Complex.lt_def, Complex.zero_re] at hlt
  exact hlt.1

private theorem natDegree_derivative_charpoly {K : Type*} [Field K] [CharZero K]
    {N : ℕ} [NeZero N] (M : Matrix (Fin N) (Fin N) K) :
    M.charpoly.derivative.natDegree = N - 1 := by
  set f := M.charpoly
  have hdeg : f.natDegree = N := by simp [f]
  have hmonic : f.Monic := M.charpoly_monic
  have hpos : 0 < f.natDegree := by rw [hdeg]; exact NeZero.pos N
  have hcoeff : f.derivative.coeff (f.natDegree - 1) = (f.natDegree : K) := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos,
      Polynomial.coeff_natDegree, hmonic.leadingCoeff, one_mul]
    exact_mod_cast Nat.sub_add_cancel hpos
  have hge : f.natDegree - 1 ≤ f.derivative.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hcoeff]
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hle : f.derivative.natDegree ≤ f.natDegree - 1 :=
    Polynomial.natDegree_derivative_le f
  rw [← hdeg]
  exact le_antisymm hle hge

private theorem measurableSet_posDef (N : ℕ) :
    MeasurableSet {ρ : Matrix (Fin N) (Fin N) ℂ | ρ.PosDef} := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let S_bad : Set (Matrix (Fin N) (Fin N) ℂ × sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :=
    {p | (star p.2.val.ofLp ⬝ᵥ p.1 *ᵥ p.2.val.ofLp).re ≤ 0}
  have hcont : Continuous
      (fun p : Matrix (Fin N) (Fin N) ℂ × sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
        (star p.2.val.ofLp ⬝ᵥ p.1 *ᵥ p.2.val.ofLp).re) := by
    refine Complex.continuous_re.comp ?_
    simp only [dotProduct, mulVec]
    refine continuous_finsetSum _ fun i _ ↦ Continuous.mul ?_ ?_
    · exact continuous_star.comp ((EuclideanSpace.proj i).continuous.comp
        (continuous_subtype_val.comp continuous_snd))
    · refine continuous_finsetSum _ fun j _ ↦ Continuous.mul ?_ ?_
      · exact (continuous_apply j : Continuous fun r : Fin N → ℂ ↦ r j).comp
          ((continuous_apply i : Continuous fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i).comp
            continuous_fst)
      · exact (EuclideanSpace.proj j).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hS_bad : IsClosed S_bad := isClosed_le hcont continuous_const
  have hproj_closed : IsClosed (Prod.fst '' S_bad) :=
    isClosedMap_fst_of_compactSpace S_bad hS_bad
  have hherm_closed : IsClosed {ρ : Matrix (Fin N) (Fin N) ℂ | ρᴴ = ρ} :=
    isClosed_eq (Continuous.matrix_conjTranspose continuous_id) continuous_id
  have hset : {ρ : Matrix (Fin N) (Fin N) ℂ | ρ.PosDef} =
      {ρ : Matrix (Fin N) (Fin N) ℂ | ρᴴ = ρ} \ (Prod.fst '' S_bad) := by
    ext ρ
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_image, Prod.exists, S_bad]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨hherm, hpos⟩
      refine ⟨hherm.eq, ?_⟩
      rintro ⟨w, v, hv, hw⟩
      subst hw
      have hv_ne : v.val.ofLp ≠ 0 := by
        intro h0
        have h1 : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
        have h2 : v.val = 0 := by ext i; exact congrFun h0 i
        rw [h2, norm_zero] at h1
        norm_num at h1
      have hlt : (0 : ℂ) < star v.val.ofLp ⬝ᵥ w *ᵥ v.val.ofLp := hpos hv_ne
      rw [Complex.lt_def, Complex.zero_re] at hlt
      linarith [hlt.1, hv]
    · rintro ⟨hherm, hnot⟩
      refine ⟨hherm, fun x hx ↦ ?_⟩
      let u : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 x
      have hu_ne : u ≠ 0 := by
        intro h0
        apply hx
        funext i
        exact congrArg (fun v : EuclideanSpace ℂ (Fin N) ↦ v.ofLp i) h0
      have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      let v : sphere (0 : EuclideanSpace ℂ (Fin N)) 1 :=
        ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hnu.le), inv_mul_cancel₀ hnu.ne']⟩
      have hv_pos : 0 < (star v.val.ofLp ⬝ᵥ ρ *ᵥ v.val.ofLp).re := by
        by_contra hle
        push Not at hle
        exact hnot ⟨ρ, v, hle, rfl⟩
      have hquad_eq : star x ⬝ᵥ ρ *ᵥ x =
          ((‖u‖ ^ 2 : ℝ) : ℂ) * (star v.val.ofLp ⬝ᵥ ρ *ᵥ v.val.ofLp) := by
        have hv_ofLp : v.val.ofLp = ((‖u‖⁻¹ : ℝ) : ℂ) • x := by
          ext i; simp [v, u]
        rw [hv_ofLp, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul, RCLike.star_def, Complex.conj_ofReal]
        have hnu_c : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnu.ne'
        push_cast
        field_simp [hnu_c]
      have him0 : (star x ⬝ᵥ ρ *ᵥ x).im = 0 := by
        have hstar : star (star x ⬝ᵥ ρ *ᵥ x) = star x ⬝ᵥ ρ *ᵥ x := by
          simp only [dotProduct, mulVec, star_sum, star_mul', Pi.star_apply, star_star,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hji : star (ρ j i) = ρ i j := by
            have := congrFun (congrFun hherm i) j
            simpa [conjTranspose_apply] using this
          rw [hji]
          ring
        have hconj := congrArg Complex.im hstar
        simp only [RCLike.star_def, Complex.conj_im] at hconj
        linarith
      rw [Complex.lt_def]
      refine ⟨?_, him0.symm⟩
      rw [hquad_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos (sq_pos_of_pos hnu) hv_pos
  rw [hset]
  exact hherm_closed.measurableSet.diff hproj_closed.measurableSet

private theorem ae_posDef_mul_conjTranspose_ginibre (N : ℕ) :
    ∀ᵐ X ∂complexGinibreLaw N, (X * Xᴴ).PosDef := by
  let P : MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℂ := (symbolicGram N).det
  let B₀ : Matrix (Fin N) (Fin N) ℝ := 1
  let x₀ : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ :=
    Sum.elim (fun p : Fin N × Fin N ↦ B₀ p.1 p.2) (fun _ ↦ 0)
  have hx₀ : (MvPolynomial.eval (fun k ↦ (x₀ k : ℂ)) P).re ≠ 0 := by
    let φ := MvPolynomial.eval (fun k ↦ (x₀ k : ℂ))
    have hval : φ P = 1 := by
      change φ (symbolicGram N).det = 1
      rw [RingHom.map_det]
      change ((symbolicGram N).map φ).det = 1
      rw [eval_symbolicGram_real N B₀]
      simp [B₀]
    change (φ P).re ≠ 0
    rw [hval]
    norm_num
  filter_upwards [complexGinibreLaw_ae_eval_ne_zero N P x₀ hx₀] with X hX
  let φ := MvPolynomial.eval (fun k ↦ (matrixToRealPi N X k : ℂ))
  have hdet : (X * Xᴴ).det ≠ 0 := by
    have hval : φ P = (X * Xᴴ).det := by
      change φ (symbolicGram N).det = _
      rw [RingHom.map_det]
      change ((symbolicGram N).map φ).det = _
      rw [eval_symbolicGram]
    rw [← hval]
    exact hX
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_mul_conjTranspose_self X, fun x hx ↦ ?_⟩
  have hXhx_ne : Xᴴ *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    have h1 : (X * Xᴴ) *ᵥ x = 0 := by rw [← mulVec_mulVec, h0, mulVec_zero]
    have hunit : IsUnit (X * Xᴴ).det := isUnit_iff_ne_zero.mpr hdet
    have h2 := congrArg ((X * Xᴴ)⁻¹ *ᵥ ·) h1
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, one_mulVec, mulVec_zero] at h2
    exact h2
  have hquad : star x ⬝ᵥ (X * Xᴴ) *ᵥ x = star (Xᴴ *ᵥ x) ⬝ᵥ (Xᴴ *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec]
    congr 1
    ext j
    simp [vecMul, mulVec, dotProduct, conjTranspose_apply, star_sum, mul_comm]
  have hsum : star (Xᴴ *ᵥ x) ⬝ᵥ (Xᴴ *ᵥ x) =
      ((∑ j : Fin N, ‖(Xᴴ *ᵥ x) j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hquad, hsum, Complex.zero_lt_real]
  have hex : ∃ j : Fin N, (Xᴴ *ᵥ x) j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hXhx_ne (funext hall)
  obtain ⟨j, hj⟩ := hex
  exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _)
    ⟨j, Finset.mem_univ j, sq_pos_of_pos (norm_pos_iff.mpr hj)⟩

/-- A Hilbert–Schmidt random mixed state on `Fin N` (`N ≥ 1`) is almost surely full-rank
(`PosDef`). -/
theorem ae_posDef_hilbertSchmidtMeasure_fin (N : ℕ) [NeZero N] :
    ∀ᵐ ρ ∂hilbertSchmidtMeasure (Fin N), ρ.PosDef := by
  rw [hilbertSchmidtMeasure_fin_eq_map_complexGinibreLaw,
    ae_map_iff (measurable_normalizeWishart N).aemeasurable (measurableSet_posDef N)]
  filter_upwards [ae_posDef_mul_conjTranspose_ginibre N] with X hApd
  set A := X * Xᴴ
  have htr_pos : 0 < A.trace.re := posDef_trace_re_pos hApd
  have htr_im : A.trace.im = 0 := by
    have hstar : star A.trace = A.trace := by
      rw [← Matrix.trace_conjTranspose, hApd.isHermitian.eq]
    have him := congrArg Complex.im hstar
    simp only [RCLike.star_def, Complex.conj_im] at him
    linarith
  have htr_eq : A.trace = (A.trace.re : ℂ) := Complex.ext rfl htr_im
  rw [htr_eq, ← Complex.ofReal_inv]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      hApd.isHermitian.eq]
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hlt := (Matrix.posDef_iff_dotProduct_mulVec.mp hApd).2 hx
    rw [Complex.lt_def] at hlt ⊢
    refine ⟨?_, ?_⟩
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos (inv_pos.mpr htr_pos) hlt.1
    · simp [← hlt.2]

/-- Spectral factorization of the characteristic polynomial of a Hermitian matrix. -/
private theorem isHermitian_charpoly_eq_prod {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) :
    H.charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ)) := by
  let U : Matrix (Fin N) (Fin N) ℂ := hH.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 :=
    (Matrix.star_eq_conjTranspose U) ▸ mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : H = U * (diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ) := by
    rw [← Matrix.mul_assoc]
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hH.spectral_theorem
  calc H.charpoly
      = (U * (diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ)).charpoly :=
          congrArg Matrix.charpoly hspec
    _ = ((diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ) * U).charpoly :=
          Matrix.charpoly_mul_comm _ _
    _ = (diagonal (fun i ↦ (hH.eigenvalues i : ℂ))).charpoly := by
          rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
    _ = ∏ i : Fin N, (Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ)) :=
          Matrix.charpoly_diagonal _

/-- If the resultant of `H.charpoly` and `H.charpoly.derivative` (with degrees `N` and `N - 1`)
is nonzero for a Hermitian `N × N` matrix `H` (`N ≥ 1`), then `H` has nondegenerate eigenvalues. -/
private theorem hasNondegenerateEigenvalues_of_resultant_ne_zero {N : ℕ} [NeZero N]
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (hres : Polynomial.resultant H.charpoly H.charpoly.derivative N (N - 1) ≠ 0) :
    HasNondegenerateEigenvalues H := by
  have hdeg : H.charpoly.natDegree = N := by simp
  have hdeg_deriv : H.charpoly.derivative.natDegree = N - 1 := natDegree_derivative_charpoly H
  have hres' : Polynomial.resultant H.charpoly H.charpoly.derivative ≠ 0 := by
    simpa [hdeg, hdeg_deriv] using hres
  have hsep : H.charpoly.Separable := by
    rw [Polynomial.separable_def, ← Polynomial.isUnit_resultant_iff_isCoprime H.charpoly_monic]
    exact isUnit_iff_ne_zero.mpr hres'
  have hnodup : H.charpoly.roots.Nodup := Polynomial.nodup_roots hsep
  rw [isHermitian_charpoly_eq_prod hH] at hnodup
  have hroots : (∏ i : Fin N, (Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ))).roots =
      Finset.univ.val.map (fun i : Fin N ↦ (hH.eigenvalues i : ℂ)) := by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C]
  rw [hroots] at hnodup
  refine (hasNondegenerateEigenvalues_iff H).mpr ⟨hH, ?_⟩
  intro a b hab
  have hmap := Multiset.nodup_map_iff_inj_on Finset.univ.nodup |>.mp hnodup
  exact hmap a (Finset.mem_univ a) b (Finset.mem_univ b) (congrArg Complex.ofReal hab)

private theorem measurable_resultant_charpoly (N : ℕ) :
    Measurable (fun H : Matrix (Fin N) (Fin N) ℂ ↦
      Polynomial.resultant H.charpoly H.charpoly.derivative N (N - 1)) := by
  let M_poly : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℂ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (i, j)
  let P_res : MvPolynomial (Fin N × Fin N) ℂ :=
    Polynomial.resultant M_poly.charpoly M_poly.charpoly.derivative N (N - 1)
  have heq : (fun H : Matrix (Fin N) (Fin N) ℂ ↦
      Polynomial.resultant H.charpoly H.charpoly.derivative N (N - 1)) =
      fun H ↦ MvPolynomial.eval (fun p : Fin N × Fin N ↦ H p.1 p.2) P_res := by
    funext H
    let φ := MvPolynomial.eval (fun p : Fin N × Fin N ↦ H p.1 p.2)
    have hM : M_poly.map φ = H := by
      ext i j; simp [M_poly, φ]
    calc Polynomial.resultant H.charpoly H.charpoly.derivative N (N - 1)
        = Polynomial.resultant (M_poly.map φ).charpoly (M_poly.map φ).charpoly.derivative
            N (N - 1) := by rw [hM]
      _ = Polynomial.resultant (M_poly.charpoly.map φ)
            (M_poly.charpoly.derivative.map φ) N (N - 1) := by
          rw [Matrix.charpoly_map, Polynomial.derivative_map]
      _ = φ P_res := Polynomial.resultant_map_map _ _ N (N - 1) φ
  rw [heq]
  have hcur : Measurable (fun H : Matrix (Fin N) (Fin N) ℂ ↦
      (fun p : Fin N × Fin N ↦ H p.1 p.2)) :=
    Measurable.of_eval fun _ ↦ Matrix.measurable_apply
  exact (MvPolynomial.measurable_eval P_res).comp hcur

private theorem ae_resultant_charpoly_ne_zero_ginibre (N : ℕ) [NeZero N] :
    ∀ᵐ X ∂complexGinibreLaw N,
      Polynomial.resultant (X * Xᴴ).charpoly (X * Xᴴ).charpoly.derivative N (N - 1) ≠ 0 := by
  let P : MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℂ :=
    Polynomial.resultant (symbolicGram N).charpoly (symbolicGram N).charpoly.derivative N (N - 1)
  let B₀ : Matrix (Fin N) (Fin N) ℝ :=
    diagonal fun k : Fin N ↦ Real.sqrt ((k.1 : ℝ) + 1)
  let x₀ : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ :=
    Sum.elim (fun p : Fin N × Fin N ↦ B₀ p.1 p.2) (fun _ ↦ 0)
  have hBB : B₀ * B₀ᵀ = diagonal (fun k : Fin N ↦ ((k.1 : ℝ) + 1)) := by
    ext i j
    simp only [B₀, diagonal_transpose, diagonal_mul_diagonal, diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact Real.mul_self_sqrt (by positivity)
    · simp [hij]
  let fℝ : Polynomial ℝ := ∏ k : Fin N, (Polynomial.X - Polynomial.C ((k.1 : ℝ) + 1))
  have hchar_real : (B₀ * B₀ᵀ).charpoly = fℝ := by
    rw [hBB, Matrix.charpoly_diagonal]
  have hfℝ_monic : fℝ.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _
  have hfℝ_deg : fℝ.natDegree = N := by
    rw [← hchar_real]
    simp
  have hfℝ_deriv_deg : fℝ.derivative.natDegree = N - 1 := by
    rw [← hchar_real]
    exact natDegree_derivative_charpoly (B₀ * B₀ᵀ)
  have hfℝ_sep : fℝ.Separable := by
    refine Polynomial.separable_prod_X_sub_C_iff'.mpr ?_
    intro a _ b _ hab
    have h1 : (a.1 : ℝ) = (b.1 : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h1)
  have hresℝ_ne : Polynomial.resultant fℝ fℝ.derivative N (N - 1) ≠ 0 := by
    have hunit : IsUnit (Polynomial.resultant fℝ fℝ.derivative) :=
      (Polynomial.isUnit_resultant_iff_isCoprime hfℝ_monic).mpr
        ((Polynomial.separable_def fℝ).mp hfℝ_sep)
    simpa [hfℝ_deg, hfℝ_deriv_deg] using hunit.ne_zero
  have heval_x₀ : MvPolynomial.eval (fun k ↦ (x₀ k : ℂ)) P =
      ((Polynomial.resultant fℝ fℝ.derivative N (N - 1) : ℝ) : ℂ) := by
    let φ := MvPolynomial.eval (fun k ↦ (x₀ k : ℂ))
    have hgram : (symbolicGram N).map φ = (B₀ * B₀ᵀ).map Complex.ofRealHom :=
      eval_symbolicGram_real N B₀
    calc φ P
        = Polynomial.resultant ((symbolicGram N).charpoly.map φ)
            ((symbolicGram N).charpoly.derivative.map φ) N (N - 1) :=
          (Polynomial.resultant_map_map _ _ N (N - 1) φ).symm
      _ = Polynomial.resultant (((symbolicGram N).map φ).charpoly)
            (((symbolicGram N).map φ).charpoly.derivative) N (N - 1) := by
          rw [← Polynomial.derivative_map, ← Matrix.charpoly_map]
      _ = Polynomial.resultant (fℝ.map Complex.ofRealHom)
            (fℝ.derivative.map Complex.ofRealHom) N (N - 1) := by
          rw [hgram, Matrix.charpoly_map, hchar_real, Polynomial.derivative_map]
      _ = ((Polynomial.resultant fℝ fℝ.derivative N (N - 1) : ℝ) : ℂ) :=
          Polynomial.resultant_map_map fℝ fℝ.derivative N (N - 1) Complex.ofRealHom
  have hx₀ : (MvPolynomial.eval (fun k ↦ (x₀ k : ℂ)) P).re ≠ 0 := by
    rw [heval_x₀, Complex.ofReal_re]
    exact hresℝ_ne
  filter_upwards [complexGinibreLaw_ae_eval_ne_zero N P x₀ hx₀] with X hX
  let φ := MvPolynomial.eval (fun k ↦ (matrixToRealPi N X k : ℂ))
  have hval : φ P =
      Polynomial.resultant (X * Xᴴ).charpoly (X * Xᴴ).charpoly.derivative N (N - 1) := by
    rw [← Polynomial.resultant_map_map _ _ N (N - 1) φ, ← Polynomial.derivative_map,
      ← Matrix.charpoly_map, eval_symbolicGram]
  rw [← hval]
  exact hX

private theorem hasNondegenerateEigenvalues_smul_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c) (hA : HasNondegenerateEigenvalues A) :
    HasNondegenerateEigenvalues ((c : ℂ) • A) := by
  obtain ⟨hA_herm, hA_inj⟩ := (hasNondegenerateEigenvalues_iff A).mp hA
  have hB_herm : ((c : ℂ) • A).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hA_herm.eq]
  refine (hasNondegenerateEigenvalues_iff ((c : ℂ) • A)).mpr ⟨hB_herm, ?_⟩
  intro a b hab
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hAeig : ∀ k : ι, A.toEuclideanLin (hB_herm.eigenvectorBasis k) =
      ((c⁻¹ * hB_herm.eigenvalues k : ℝ) : ℂ) • hB_herm.eigenvectorBasis k := by
    intro k
    have h1 := isHermitian_toEuclideanLin_eigenvectorBasis hB_herm k
    have h2 : ((c : ℂ) • A).toEuclideanLin (hB_herm.eigenvectorBasis k) =
        (c : ℂ) • A.toEuclideanLin (hB_herm.eigenvectorBasis k) := by
      ext i
      simp only [toEuclideanLin_ofLp, smul_mulVec, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
    rw [h2] at h1
    have h3 := congrArg ((c⁻¹ : ℂ) • ·) h1
    simp only [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at h3
    simpa [Complex.ofReal_mul, Complex.ofReal_inv] using h3
  obtain ⟨ja, ca, hca, ha_eq⟩ := eq_smul_eigenvectorBasis_of_injective hA_herm hA_inj
    (hB_herm.eigenvectorBasis.orthonormal.ne_zero a) (hAeig a)
  obtain ⟨jb, cb, hcb, hb_eq⟩ := eq_smul_eigenvectorBasis_of_injective hA_herm hA_inj
    (hB_herm.eigenvectorBasis.orthonormal.ne_zero b) (hAeig b)
  have hja_val : hA_herm.eigenvalues ja = c⁻¹ * hB_herm.eigenvalues a := by
    have h1 := hAeig a
    rw [ha_eq, map_smul, isHermitian_toEuclideanLin_eigenvectorBasis hA_herm ja,
      smul_smul, smul_smul] at h1
    have hcoeff := smul_left_injective ℂ (hA_herm.eigenvectorBasis.orthonormal.ne_zero ja) h1
    have h0 :
        ca * ((hA_herm.eigenvalues ja : ℂ) - ((c⁻¹ * hB_herm.eigenvalues a : ℝ) : ℂ)) = 0 := by
      linear_combination hcoeff
    exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hca))
  have hjb_val : hA_herm.eigenvalues jb = c⁻¹ * hB_herm.eigenvalues b := by
    have h1 := hAeig b
    rw [hb_eq, map_smul, isHermitian_toEuclideanLin_eigenvectorBasis hA_herm jb,
      smul_smul, smul_smul] at h1
    have hcoeff := smul_left_injective ℂ (hA_herm.eigenvectorBasis.orthonormal.ne_zero jb) h1
    have h0 :
        cb * ((hA_herm.eigenvalues jb : ℂ) - ((c⁻¹ * hB_herm.eigenvalues b : ℝ) : ℂ)) = 0 := by
      linear_combination hcoeff
    exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hcb))
  have hjj : ja = jb := hA_inj (by rw [hja_val, hjb_val, hab])
  by_contra hne_ab
  have horth : inner ℂ (hB_herm.eigenvectorBasis a) (hB_herm.eigenvectorBasis b) = 0 :=
    hB_herm.eigenvectorBasis.orthonormal.2 hne_ab
  rw [ha_eq, hb_eq, hjj, inner_smul_left, inner_smul_right,
    orthonormal_iff_ite.mp hA_herm.eigenvectorBasis.orthonormal] at horth
  simp only [↓reduceIte, mul_one] at horth
  exact mul_ne_zero (star_ne_zero.mpr hca) hcb horth

private theorem resultant_ne_zero_of_hasNondegenerateEigenvalues {N : ℕ} [NeZero N]
    {B : Matrix (Fin N) (Fin N) ℂ} (hnd : HasNondegenerateEigenvalues B) :
    Polynomial.resultant B.charpoly B.charpoly.derivative N (N - 1) ≠ 0 := by
  obtain ⟨hB_herm, hB_inj⟩ := (hasNondegenerateEigenvalues_iff B).mp hnd
  have hB_sep : B.charpoly.Separable := by
    rw [isHermitian_charpoly_eq_prod hB_herm]
    exact Polynomial.separable_prod_X_sub_C_iff'.mpr fun a _ b _ hab ↦
      hB_inj (Complex.ofReal_injective hab)
  have hB_deg : B.charpoly.natDegree = N := by simp
  have hB_deriv_deg : B.charpoly.derivative.natDegree = N - 1 := natDegree_derivative_charpoly B
  have hunit : IsUnit (Polynomial.resultant B.charpoly B.charpoly.derivative) :=
    (Polynomial.isUnit_resultant_iff_isCoprime B.charpoly_monic).mpr
      ((Polynomial.separable_def B.charpoly).mp hB_sep)
  simpa [hB_deg, hB_deriv_deg] using hunit.ne_zero

/-- A Hilbert–Schmidt random mixed state on `Fin N` (`N ≥ 1`) almost surely has nondegenerate
(simple) eigenvalues (`main.tex:909`). -/
theorem ae_hasNondegenerateEigenvalues_hilbertSchmidtMeasure_fin (N : ℕ) [NeZero N] :
    ∀ᵐ ρ ∂hilbertSchmidtMeasure (Fin N), HasNondegenerateEigenvalues ρ := by
  have hmeas_res : MeasurableSet
      {ρ : Matrix (Fin N) (Fin N) ℂ |
        Polynomial.resultant ρ.charpoly ρ.charpoly.derivative N (N - 1) ≠ 0} :=
    (measurable_resultant_charpoly N (measurableSet_singleton 0)).compl
  have hae_res : ∀ᵐ ρ ∂hilbertSchmidtMeasure (Fin N),
      Polynomial.resultant ρ.charpoly ρ.charpoly.derivative N (N - 1) ≠ 0 := by
    rw [hilbertSchmidtMeasure_fin_eq_map_complexGinibreLaw,
      ae_map_iff (measurable_normalizeWishart N).aemeasurable hmeas_res]
    filter_upwards [ae_resultant_charpoly_ne_zero_ginibre N,
      ae_posDef_mul_conjTranspose_ginibre N] with X hres hpd
    set A := X * Xᴴ
    have htr_pos : 0 < A.trace.re := posDef_trace_re_pos hpd
    have htr_im : A.trace.im = 0 := by
      have hstar : star A.trace = A.trace := by
        rw [← Matrix.trace_conjTranspose, hpd.isHermitian.eq]
      have him := congrArg Complex.im hstar
      simp only [RCLike.star_def, Complex.conj_im] at him
      linarith
    have htr_eq : A.trace = (A.trace.re : ℂ) := Complex.ext rfl htr_im
    have hA_nondeg : HasNondegenerateEigenvalues A :=
      hasNondegenerateEigenvalues_of_resultant_ne_zero hpd.isHermitian hres
    have hnorm_nondeg : HasNondegenerateEigenvalues (A.trace⁻¹ • A) := by
      rw [htr_eq, ← Complex.ofReal_inv]
      exact hasNondegenerateEigenvalues_smul_pos (inv_pos.mpr htr_pos) hA_nondeg
    exact resultant_ne_zero_of_hasNondegenerateEigenvalues hnorm_nondeg
  filter_upwards [ae_posDef_hilbertSchmidtMeasure_fin N, hae_res] with ρ hpd hres
  exact hasNondegenerateEigenvalues_of_resultant_ne_zero hpd.isHermitian hres

/-- The Krylov matrix `K₀(H)` whose `j`-th column is `H^j e_0`. -/
private def krylov0 {R : Type*} [CommRing R] (N : ℕ) [NeZero N]
    (H : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ (H ^ j.1) i 0

private theorem map_krylov0 {R S : Type*} [CommRing R] [CommRing S] (N : ℕ) [NeZero N]
    (φ : R →+* S) (H : Matrix (Fin N) (Fin N) R) :
    (krylov0 N H).map φ = krylov0 N (H.map φ) := by
  ext i j
  simp only [Matrix.map_apply, krylov0, of_apply]
  change (φ.mapMatrix (H ^ j.1)) i 0 = ((φ.mapMatrix H) ^ j.1) i 0
  rw [map_pow]

/-- If a Hermitian matrix `H` has a nonzero eigenvector `v` orthogonal to `e_0`, then
`det K₀(H) = 0`. -/
private theorem det_krylov0_eq_zero_of_orth_eigenvector {N : ℕ} [NeZero N]
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    {v : EuclideanSpace ℂ (Fin N)} (hv : v ≠ 0) {μ : ℂ}
    (heig : H.toEuclideanLin v = μ • v)
    (horth : inner ℂ (EuclideanSpace.single (0 : Fin N) 1) v = 0) :
    (krylov0 N H).det = 0 := by
  have hv_mul : H *ᵥ v.ofLp = μ • v.ofLp := by
    ext i
    have := congrArg (fun u : EuclideanSpace ℂ (Fin N) ↦ u.ofLp i) heig
    rwa [toEuclideanLin_ofLp] at this
  have hpow : ∀ k : ℕ, (H ^ k) *ᵥ v.ofLp = μ ^ k • v.ofLp := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv_mul, smul_smul, pow_succ']
      rw [mul_comm]
  have hv0 : v.ofLp 0 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
    rw [Finset.sum_eq_single (0 : Fin N)] at horth
    · simpa [EuclideanSpace.single] using horth
    · intro i _ hi; simp [EuclideanSpace.single, hi]
    · intro h; exact absurd (Finset.mem_univ (0 : Fin N)) h
  have hker : (krylov0 N H)ᴴ *ᵥ v.ofLp = 0 := by
    ext j
    simp only [mulVec, dotProduct, conjTranspose_apply, krylov0, of_apply, Pi.zero_apply]
    have hpow_herm : (H ^ j.1)ᴴ = H ^ j.1 := by
      induction j.1 with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', conjTranspose_mul, ih, hH.eq, ← pow_succ, ← pow_succ']
    have hrow : ∀ i : Fin N, star ((H ^ j.1) i 0) = (H ^ j.1) 0 i := fun i ↦ by
      have := congrFun (congrFun hpow_herm 0) i
      simpa [conjTranspose_apply] using this
    simp_rw [hrow]
    have hdot : ∑ i : Fin N, (H ^ j.1) 0 i * v.ofLp i = ((H ^ j.1) *ᵥ v.ofLp) 0 := rfl
    rw [hdot, hpow j.1, Pi.smul_apply, smul_eq_mul, hv0, mul_zero]
  have hv_ne : v.ofLp ≠ 0 := by
    intro h0
    apply hv
    ext i
    exact congrFun h0 i
  have hdet_conj : (krylov0 N H)ᴴ.det = 0 := by
    by_contra hne
    have hunit : IsUnit (krylov0 N H)ᴴ.det := isUnit_iff_ne_zero.mpr hne
    have hv' : v.ofLp = 0 := by
      have := congrArg ((krylov0 N H)ᴴ⁻¹ *ᵥ ·) hker
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, one_mulVec, mulVec_zero] at this
      exact this
    exact hv_ne hv'
  rw [Matrix.det_conjTranspose] at hdet_conj
  exact star_eq_zero.mp hdet_conj

private theorem ae_det_krylov0_ne_zero_ginibre (N : ℕ) [NeZero N] :
    ∀ᵐ X ∂complexGinibreLaw N, (krylov0 N (X * Xᴴ)).det ≠ 0 := by
  let P : MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) ℂ :=
    (krylov0 N (symbolicGram N)).det
  let B₀ : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun a b ↦ if a = b then 2 else if a.1 = b.1 + 1 then 1 else 0
  let x₀ : (Fin N × Fin N) ⊕ (Fin N × Fin N) → ℝ :=
    Sum.elim (fun p : Fin N × Fin N ↦ B₀ p.1 p.2) (fun _ ↦ 0)
  let H₀ : Matrix (Fin N) (Fin N) ℝ := B₀ * B₀ᵀ
  have hH₀_zero : ∀ i j : Fin N, j.1 + 1 < i.1 → H₀ i j = 0 := by
    intro i j hij
    simp only [H₀, Matrix.mul_apply, transpose_apply, B₀, of_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik
      have hjk1 : j ≠ i := fun h ↦ by omega
      have hjk2 : j.1 ≠ i.1 + 1 := by omega
      simp [hjk1, hjk2]
    · by_cases hik1 : i.1 = k.1 + 1
      · have hjk1 : j ≠ k := fun h ↦ by subst h; omega
        have hjk2 : j.1 ≠ k.1 + 1 := by omega
        simp [hik, hik1, hjk1, hjk2]
      · simp [hik, hik1]
  have hH₀_sub : ∀ (j : Fin N) (hj : j.1 + 1 < N), H₀ ⟨j.1 + 1, hj⟩ j = 2 := by
    intro j hj
    simp only [H₀, Matrix.mul_apply, transpose_apply]
    rw [Finset.sum_eq_single j]
    · have hne : (⟨j.1 + 1, hj⟩ : Fin N) ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [B₀, hne]
    · intro k _ hkj
      have hjk : j ≠ k := hkj.symm
      by_cases hjk1 : j.1 = k.1 + 1
      · have h1 : (⟨j.1 + 1, hj⟩ : Fin N) ≠ k := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hjk_val : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
        have hB0 : B₀ ⟨j.1 + 1, hj⟩ k = 0 := by simp [B₀, h1, hjk_val]
        rw [hB0, zero_mul]
      · have hB0 : B₀ j k = 0 := by simp [B₀, hjk, hjk1]
        rw [hB0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hpow_col0 : ∀ (k : ℕ) (hk : k < N),
      (∀ i : Fin N, k < i.1 → (H₀ ^ k) i 0 = 0) ∧
      (H₀ ^ k) ⟨k, hk⟩ 0 = (2 : ℝ) ^ k := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun i hi ↦ ?_, by simp⟩
      have hne : i ≠ 0 := fun h ↦ by subst h; simp at hi
      simp [hne]
    | succ k ih =>
      obtain ⟨ih_zero, ih_diag⟩ := ih (Nat.lt_of_succ_lt hk)
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · rw [pow_succ', Matrix.mul_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr : k < r.1
        · rw [ih_zero r hr, mul_zero]
        · rw [hH₀_zero i r (by omega), zero_mul]
      · rw [pow_succ', Matrix.mul_apply]
        rw [Finset.sum_eq_single ⟨k, Nat.lt_of_succ_lt hk⟩]
        · rw [hH₀_sub ⟨k, Nat.lt_of_succ_lt hk⟩ hk, ih_diag, pow_succ']
        · intro r _ hrne
          by_cases hr : k < r.1
          · rw [ih_zero r hr, mul_zero]
          · have hrlt : r.1 < k := by
              have hne : r.1 ≠ k := fun h ↦ hrne (Fin.ext h)
              omega
            have hgt : r.1 + 1 < (⟨k + 1, hk⟩ : Fin N).1 := by
              change r.1 + 1 < k + 1; omega
            rw [hH₀_zero ⟨k + 1, hk⟩ r hgt, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hupper : (krylov0 N H₀).IsUpperTriangular := by
    intro i j hji
    exact (hpow_col0 j.1 j.2).1 i hji
  have hdetℝ : (krylov0 N H₀).det = ∏ j : Fin N, (2 : ℝ) ^ j.1 := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact (hpow_col0 j.1 j.2).2
  have hdetℝ_pos : 0 < (krylov0 N H₀).det := by
    rw [hdetℝ]
    exact Finset.prod_pos fun j _ ↦ by positivity
  have heval_x₀ : MvPolynomial.eval (fun k ↦ (x₀ k : ℂ)) P = (((krylov0 N H₀).det : ℝ) : ℂ) := by
    let φ := MvPolynomial.eval (fun k ↦ (x₀ k : ℂ))
    change φ (krylov0 N (symbolicGram N)).det = _
    rw [RingHom.map_det]
    change ((krylov0 N (symbolicGram N)).map φ).det = _
    rw [map_krylov0, eval_symbolicGram_real N B₀]
    change (krylov0 N (H₀.map Complex.ofRealHom)).det = _
    rw [← map_krylov0 N Complex.ofRealHom H₀]
    exact (RingHom.map_det Complex.ofRealHom (krylov0 N H₀)).symm
  have hx₀ : (MvPolynomial.eval (fun k ↦ (x₀ k : ℂ)) P).re ≠ 0 := by
    rw [heval_x₀, Complex.ofReal_re]
    exact hdetℝ_pos.ne'
  filter_upwards [complexGinibreLaw_ae_eval_ne_zero N P x₀ hx₀] with X hX
  let φ := MvPolynomial.eval (fun k ↦ (matrixToRealPi N X k : ℂ))
  have hval : φ P = (krylov0 N (X * Xᴴ)).det := by
    change φ (krylov0 N (symbolicGram N)).det = _
    rw [RingHom.map_det]
    change ((krylov0 N (symbolicGram N)).map φ).det = _
    rw [map_krylov0, eval_symbolicGram]
  rw [← hval]
  exact hX

/-- Every unit vector `u ∈ ℂ^N` (`N ≥ 1`) is the image of `e_0` under some unitary matrix `U`. -/
private theorem exists_unitary_mulVec_e0 {N : ℕ} [NeZero N]
    (u : EuclideanSpace ℂ (Fin N)) (hu : ‖u‖ = 1) :
    ∃ U : Matrix (Fin N) (Fin N) ℂ,
      U ∈ unitaryGroup (Fin N) ℂ ∧
      U *ᵥ (EuclideanSpace.single (0 : Fin N) 1).ofLp = u.ofLp := by
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin N)) := Submodule.span ℂ {u}
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu; norm_num at hu
  have hdim_S : Module.finrank ℂ S = 1 := finrank_span_singleton hu_ne
  have hdim_total : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N := by
    simp [finrank_euclideanSpace]
  have hdim_orth : Module.finrank ℂ Sᗮ = N - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    omega
  let b : OrthonormalBasis (Fin (N - 1)) ℂ Sᗮ :=
    (stdOrthonormalBasis ℂ Sᗮ).reindex (finCongr hdim_orth)
  let v : Fin N → EuclideanSpace ℂ (Fin N) := fun j ↦
    if h : j.1 = 0 then u else (b ⟨j.1 - 1, by omega⟩ : EuclideanSpace ℂ (Fin N))
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      simp only [v, hi, ↓reduceDIte, ↓reduceIte, inner_self_eq_norm_sq_to_K, hu]
      norm_num
    · have hij : i ≠ j := fun h ↦ hj (by subst h; exact hi)
      simp only [v, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      have hmem : (b ⟨j.1 - 1, by omega⟩ : EuclideanSpace ℂ (Fin N)) ∈ Sᗮ :=
        (b ⟨j.1 - 1, by omega⟩).2
      exact (Submodule.mem_orthogonal S _).mp hmem u (Submodule.subset_span (Set.mem_singleton u))
    · have hij : i ≠ j := fun h ↦ hi (by subst h; exact hj)
      simp only [v, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      have hmem : (b ⟨i.1 - 1, by omega⟩ : EuclideanSpace ℂ (Fin N)) ∈ Sᗮ :=
        (b ⟨i.1 - 1, by omega⟩).2
      have hsymm := (Submodule.mem_orthogonal S _).mp hmem u
        (Submodule.subset_span (Set.mem_singleton u))
      rw [← inner_conj_symm, hsymm, map_zero]
    · simp only [v, hi, hj, ↓reduceDIte]
      have hinner := orthonormal_iff_ite.mp b.orthonormal
        ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
      have heq_iff : (⟨i.1 - 1, by omega⟩ : Fin (N - 1)) = ⟨j.1 - 1, by omega⟩ ↔ i = j := by
        constructor
        · intro h
          have hv1 := congrArg Fin.val h
          dsimp at hv1
          exact Fin.ext (by omega)
        · intro h; subst h; rfl
      simpa [heq_iff] using hinner
  let U : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ (v j).ofLp i
  refine ⟨U, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff']
    ext j k
    change ∑ i : Fin N, star ((v j).ofLp i) * (v k).ofLp i = (1 : Matrix (Fin N) (Fin N) ℂ) j k
    have hinner : inner ℂ (v j) (v k) = ∑ i : Fin N, star ((v j).ofLp i) * (v k).ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [← hinner, orthonormal_iff_ite.mp hv_orth, Matrix.one_apply]
  · ext i
    simp only [mulVec, dotProduct, U, of_apply]
    rw [Finset.sum_eq_single (0 : Fin N)]
    · simp [EuclideanSpace.single, v]
    · intro k _ hk; simp [EuclideanSpace.single, hk]
    · intro h; exact absurd (Finset.mem_univ (0 : Fin N)) h

private theorem ae_inner_eigenvector_ne_zero_hilbertSchmidtMeasure_fin (N : ℕ) [NeZero N]
    (u : EuclideanSpace ℂ (Fin N)) (hu : ‖u‖ = 1) :
    ∀ᵐ σ ∂hilbertSchmidtMeasure (Fin N),
      ∀ v : EuclideanSpace ℂ (Fin N), v ≠ 0 →
        (∃ μ : ℂ, σ.toEuclideanLin v = μ • v) → inner ℂ u v ≠ 0 := by
  obtain ⟨U, hU, hUe0⟩ := exists_unitary_mulVec_e0 u hu
  have hU_conj : Uᴴ ∈ unitaryGroup (Fin N) ℂ := by
    have := Unitary.star_mem hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have hmeas_krylov : MeasurableSet
      {H : Matrix (Fin N) (Fin N) ℂ | (krylov0 N H).det ≠ 0} := by
    have hcont : Continuous (fun H : Matrix (Fin N) (Fin N) ℂ ↦ (krylov0 N H).det) := by
      refine Continuous.matrix_det ?_
      change Continuous (fun H : Matrix (Fin N) (Fin N) ℂ ↦ fun i j : Fin N ↦ (H ^ j.1) i 0)
      rw [continuous_pi_iff]
      intro i
      rw [continuous_pi_iff]
      intro j
      exact ((continuous_apply (0 : Fin N) : Continuous fun r : Fin N → ℂ ↦ r 0).comp
        (continuous_apply i : Continuous fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i)).comp
        (continuous_pow j.1)
    exact (hcont.measurable (measurableSet_singleton 0)).compl
  have hae_hs_krylov : ∀ᵐ ρ ∂hilbertSchmidtMeasure (Fin N), (krylov0 N ρ).det ≠ 0 := by
    rw [hilbertSchmidtMeasure_fin_eq_map_complexGinibreLaw,
      ae_map_iff (measurable_normalizeWishart N).aemeasurable hmeas_krylov]
    filter_upwards [ae_det_krylov0_ne_zero_ginibre N,
      ae_posDef_mul_conjTranspose_ginibre N] with X hdet hpd
    set A := X * Xᴴ
    have htr_ne : A.trace ≠ 0 := by
      intro h0
      have hpos : 0 < A.trace.re := posDef_trace_re_pos hpd
      rw [h0, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos
    have hkrylov_smul : krylov0 N (A.trace⁻¹ • A) =
        krylov0 N A * diagonal (fun j : Fin N ↦ (A.trace⁻¹) ^ j.1) := by
      ext i j
      simp only [krylov0, of_apply, Matrix.mul_diagonal, smul_pow, Matrix.smul_apply, smul_eq_mul,
        mul_comm]
    rw [hkrylov_smul, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero hdet ?_
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero j.1 (inv_ne_zero htr_ne)
  have hae_conj : ∀ᵐ σ ∂hilbertSchmidtMeasure (Fin N),
      (krylov0 N (Uᴴ * σ * U)).det ≠ 0 := by
    have h := map_unitary_conj_hilbertSchmidtMeasure Uᴴ hU_conj
    have hinv_conj : (Uᴴ)ᴴ = U := conjTranspose_conjTranspose U
    rw [hinv_conj] at h
    have hconj_meas : Measurable (fun ρ : Matrix (Fin N) (Fin N) ℂ ↦ Uᴴ * ρ * U) := by
      refine Measurable.of_eval_matrix _ fun i j ↦ ?_
      simp only [Matrix.mul_apply]
      refine Finset.measurable_sum _ fun k _ ↦ Measurable.mul ?_ measurable_const
      refine Finset.measurable_sum _ fun m _ ↦
        Measurable.mul measurable_const Matrix.measurable_apply
    rw [← h, ae_map_iff hconj_meas.aemeasurable hmeas_krylov] at hae_hs_krylov
    exact hae_hs_krylov
  filter_upwards [ae_posDef_hilbertSchmidtMeasure_fin N, hae_conj] with σ hσ_pd hdet
  intro v hv ⟨μ, heig⟩ horth
  apply hdet
  let A : Matrix (Fin N) (Fin N) ℂ := Uᴴ * σ * U
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hσ_pd.isHermitian.eq, ← Matrix.mul_assoc]
  have hUU : U * Uᴴ = 1 := (Matrix.star_eq_conjTranspose U) ▸ mem_unitaryGroup_iff.mp hU
  let w : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (Uᴴ *ᵥ v.ofLp)
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hv
    have h1 : Uᴴ *ᵥ v.ofLp = 0 := by
      funext i; exact congrArg (fun x : EuclideanSpace ℂ (Fin N) ↦ x.ofLp i) h0
    ext i
    have h2 : v.ofLp = U *ᵥ (Uᴴ *ᵥ v.ofLp) := by
      rw [mulVec_mulVec, hUU, one_mulVec]
    rw [h2, h1, mulVec_zero]
    rfl
  have hw_eig : A.toEuclideanLin w = μ • w := by
    ext i
    have hv_mul : σ *ᵥ v.ofLp = μ • v.ofLp := by
      ext j
      have := congrArg (fun x : EuclideanSpace ℂ (Fin N) ↦ x.ofLp j) heig
      rwa [toEuclideanLin_ofLp] at this
    simp only [toEuclideanLin_ofLp, w, A, PiLp.smul_apply, smul_eq_mul]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec v.ofLp U Uᴴ, hUU,
      one_mulVec, hv_mul, mulVec_smul]
    rfl
  have hw_orth : inner ℂ (EuclideanSpace.single (0 : Fin N) 1) w = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hdot : w.ofLp ⬝ᵥ star (EuclideanSpace.single (0 : Fin N) (1 : ℂ)).ofLp =
        v.ofLp ⬝ᵥ star (U *ᵥ (EuclideanSpace.single (0 : Fin N) (1 : ℂ)).ofLp) := by
      simp only [w, dotProduct, mulVec, Pi.star_apply, conjTranspose_apply, star_sum, star_mul',
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdot, hUe0]
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using horth
  exact det_krylov0_eq_zero_of_orth_eigenvector hA_herm hw_ne hw_eig hw_orth

/-- On pairs of Hermitian matrices, `EigenvectorsNonorthogonal` is a measurable (open-in-Hermitian)
condition, proved by projecting a closed subset along the compact product `S × S`. -/
private theorem measurableSet_hermitian_eigenvectorsNonorthogonal (N : ℕ) :
    MeasurableSet {p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ |
      p.1.IsHermitian ∧ p.2.IsHermitian ∧ EigenvectorsNonorthogonal p.1 p.2} := by
  have : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  let S := sphere (0 : EuclideanSpace ℂ (Fin N)) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let E_bad : Set ((Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) × (S × S)) :=
    {q | q.1.1ᴴ = q.1.1} ∩ ({q | q.1.2ᴴ = q.1.2} ∩
      ({q | q.1.1.toEuclideanLin q.2.1.val =
          inner ℂ q.2.1.val (q.1.1.toEuclideanLin q.2.1.val) • q.2.1.val} ∩
        ({q | q.1.2.toEuclideanLin q.2.2.val =
            inner ℂ q.2.2.val (q.1.2.toEuclideanLin q.2.2.val) • q.2.2.val} ∩
          {q | inner ℂ q.2.1.val q.2.2.val = 0})))
  have hcont_act : ∀ (getM : (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) × (S × S) →
        Matrix (Fin N) (Fin N) ℂ)
      (getV : (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) × (S × S) →
        EuclideanSpace ℂ (Fin N)),
      Continuous getM → Continuous getV →
      Continuous (fun q ↦ (getM q).toEuclideanLin (getV q)) := by
    intro getM getV hM hV
    have hfn : (fun q ↦ (getM q).toEuclideanLin (getV q)) =
        WithLp.toLp 2 ∘ fun q i ↦ ∑ j : Fin N, getM q i j * (getV q).ofLp j := by
      funext q
      ext i
      rw [Function.comp_apply, toEuclideanLin_ofLp]
      rfl
    rw [hfn]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    refine continuous_finsetSum _ fun j _ ↦ Continuous.mul ?_ ?_
    · exact ((continuous_apply j).comp (continuous_apply i)).comp hM
    · exact (EuclideanSpace.proj j).continuous.comp hV
  have hM1 : Continuous (fun q : (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) × (S × S) ↦
      q.1.1) := continuous_fst.comp continuous_fst
  have hM2 : Continuous (fun q : (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) × (S × S) ↦
      q.1.2) := continuous_snd.comp continuous_fst
  have hV1 : Continuous (fun q : (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) × (S × S) ↦
      q.2.1.val) := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hV2 : Continuous (fun q : (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) × (S × S) ↦
      q.2.2.val) := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hact1 := hcont_act _ _ hM1 hV1
  have hact2 := hcont_act _ _ hM2 hV2
  have hE_closed : IsClosed E_bad :=
    (isClosed_eq (Continuous.matrix_conjTranspose hM1) hM1).inter <|
      (isClosed_eq (Continuous.matrix_conjTranspose hM2) hM2).inter <|
        (isClosed_eq hact1 ((Continuous.inner (𝕜 := ℂ) hV1 hact1).smul hV1)).inter <|
          (isClosed_eq hact2 ((Continuous.inner (𝕜 := ℂ) hV2 hact2).smul hV2)).inter
            (isClosed_eq (Continuous.inner (𝕜 := ℂ) hV1 hV2) continuous_const)
  have hB_closed : IsClosed (Prod.fst '' E_bad) :=
    isClosedMap_fst_of_compactSpace E_bad hE_closed
  have hH_closed : IsClosed
      ({p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ | p.1ᴴ = p.1} ∩
        {p | p.2ᴴ = p.2}) :=
    IsClosed.inter
      (isClosed_eq (Continuous.matrix_conjTranspose continuous_fst) continuous_fst)
      (isClosed_eq (Continuous.matrix_conjTranspose continuous_snd) continuous_snd)
  have hset : {p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ |
      p.1.IsHermitian ∧ p.2.IsHermitian ∧ EigenvectorsNonorthogonal p.1 p.2} =
      ({p | p.1ᴴ = p.1} ∩ {p | p.2ᴴ = p.2}) \ (Prod.fst '' E_bad) := by
    ext ⟨ρ, σ⟩
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_image, Prod.exists,
      E_bad]
    rw [eigenvectorsNonorthogonal_iff]
    constructor
    · rintro ⟨hρ, hσ, hno⟩
      refine ⟨⟨hρ.eq, hσ.eq⟩, ?_⟩
      rintro ⟨_, _, u, v, ⟨_, _, heu, hev, horth⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hu_ne : u.val ≠ 0 := by
        intro h0
        have := mem_sphere_zero_iff_norm.mp u.2
        rw [h0, norm_zero] at this
        norm_num at this
      have hv_ne : v.val ≠ 0 := by
        intro h0
        have := mem_sphere_zero_iff_norm.mp v.2
        rw [h0, norm_zero] at this
        norm_num at this
      exact hno u.val v.val hu_ne hv_ne ⟨_, heu⟩ ⟨_, hev⟩ horth
    · rintro ⟨⟨hρ, hσ⟩, hnot⟩
      refine ⟨hρ, hσ, ?_⟩
      intro u v hu hv ⟨a, ha⟩ ⟨b, hb⟩ horth
      have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u' : S := ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hnu.le), inv_mul_cancel₀ hnu.ne']⟩
      let v' : S := ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne']⟩
      have hu'_eig : ρ.toEuclideanLin u'.val = a • u'.val := by
        change ρ.toEuclideanLin (((‖u‖⁻¹ : ℝ) : ℂ) • u) = a • (((‖u‖⁻¹ : ℝ) : ℂ) • u)
        rw [map_smul, ha, smul_comm]
      have hv'_eig : σ.toEuclideanLin v'.val = b • v'.val := by
        change σ.toEuclideanLin (((‖v‖⁻¹ : ℝ) : ℂ) • v) = b • (((‖v‖⁻¹ : ℝ) : ℂ) • v)
        rw [map_smul, hb, smul_comm]
      have hu'_inner : inner ℂ u'.val (ρ.toEuclideanLin u'.val) = a := by
        rw [hu'_eig, inner_smul_right, inner_self_eq_norm_sq_to_K,
          mem_sphere_zero_iff_norm.mp u'.2]
        simp
      have hv'_inner : inner ℂ v'.val (σ.toEuclideanLin v'.val) = b := by
        rw [hv'_eig, inner_smul_right, inner_self_eq_norm_sq_to_K,
          mem_sphere_zero_iff_norm.mp v'.2]
        simp
      have horth' : inner ℂ u'.val v'.val = 0 := by
        change inner ℂ (((‖u‖⁻¹ : ℝ) : ℂ) • u) (((‖v‖⁻¹ : ℝ) : ℂ) • v) = 0
        rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
      exact hnot ⟨ρ, σ, u', v', ⟨hρ, hσ, by rw [hu'_inner]; exact hu'_eig,
        by rw [hv'_inner]; exact hv'_eig, horth'⟩, rfl⟩
  rw [hset]
  exact hH_closed.measurableSet.diff hB_closed.measurableSet

/-- Two independent Hilbert–Schmidt random mixed states on `Fin N` (`N ≥ 1`) almost surely have
mutually nonorthogonal eigenvectors (`main.tex:909`). -/
theorem ae_eigenvectorsNonorthogonal_hilbertSchmidtMeasure_fin (N : ℕ) [NeZero N] :
    ∀ᵐ p ∂((hilbertSchmidtMeasure (Fin N)).prod (hilbertSchmidtMeasure (Fin N))),
      EigenvectorsNonorthogonal p.1 p.2 := by
  have : IsProbabilityMeasure (hilbertSchmidtMeasure (Fin N)) :=
    isProbabilityMeasure_hilbertSchmidtMeasure
  have hae_both :
      ∀ᵐ p ∂((hilbertSchmidtMeasure (Fin N)).prod (hilbertSchmidtMeasure (Fin N))),
        p.1.IsHermitian ∧ p.2.IsHermitian ∧ EigenvectorsNonorthogonal p.1 p.2 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_hermitian_eigenvectorsNonorthogonal N)]
    filter_upwards [ae_posDef_hilbertSchmidtMeasure_fin N,
      ae_hasNondegenerateEigenvalues_hilbertSchmidtMeasure_fin N] with ρ hρ_pd hρ_nondeg
    obtain ⟨hρ_herm, hρ_inj⟩ := (hasNondegenerateEigenvalues_iff ρ).mp hρ_nondeg
    have hall : ∀ᵐ σ ∂hilbertSchmidtMeasure (Fin N),
        ∀ j : Fin N, ∀ v : EuclideanSpace ℂ (Fin N), v ≠ 0 →
          (∃ μ : ℂ, σ.toEuclideanLin v = μ • v) →
          inner ℂ (hρ_herm.eigenvectorBasis j) v ≠ 0 := by
      rw [ae_all_iff]
      intro j
      exact ae_inner_eigenvector_ne_zero_hilbertSchmidtMeasure_fin N
        (hρ_herm.eigenvectorBasis j) (hρ_herm.eigenvectorBasis.orthonormal.1 j)
    filter_upwards [ae_posDef_hilbertSchmidtMeasure_fin N, hall] with σ hσ_pd hno
    refine ⟨hρ_herm, hσ_pd.isHermitian, ?_⟩
    rw [eigenvectorsNonorthogonal_iff]
    intro u v hu hv ⟨a, ha⟩ hev
    obtain ⟨j, c, hc, rfl⟩ := eq_smul_eigenvectorBasis_of_injective hρ_herm hρ_inj hu ha
    rw [inner_smul_left]
    exact mul_ne_zero (star_ne_zero.mpr hc) (hno j v hv hev)
  filter_upwards [hae_both] with p hp
  exact hp.2.2

end AlmostSureSpectralProperties

section CorollaryS2

private theorem submatrix_preserves_posDef {ι κ : Type*} [Finite ι] [Finite κ]
    (e : ι ≃ κ) {A : Matrix κ κ ℂ} (hA : A.PosDef) :
    (A.submatrix e e).PosDef := by
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simpa [Matrix.IsHermitian, Matrix.submatrix_apply, conjTranspose_apply] using
      congrFun (congrFun hA.1.eq (e i)) (e j)
  · let y : κ → ℂ := fun k ↦ x (e.symm k)
    have hy : y ≠ 0 := by
      intro h0
      apply hx
      funext i
      have := congrFun h0 (e i)
      simpa [y] using this
    have hquad : star x ⬝ᵥ (A.submatrix e e) *ᵥ x = star y ⬝ᵥ A *ᵥ y := by
      simp only [dotProduct, mulVec, Matrix.submatrix_apply, y]
      refine Eq.symm <| (Equiv.sum_comp e (fun a : κ ↦
        star (x (e.symm a)) * ∑ b : κ, A a b * x (e.symm b))).symm.trans ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Equiv.symm_apply_apply]
      congr 1
      exact (Equiv.sum_comp e (fun b : κ ↦ A (e i) b * x (e.symm b))).symm.trans
        (Finset.sum_congr rfl fun j _ ↦ by simp)
    rw [hquad]
    exact hA.2 hy

private theorem submatrix_preserves_eigenvector {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix κ κ ℂ)
    (u : EuclideanSpace ℂ ι) (μ : ℂ) :
    (A.submatrix e e).toEuclideanLin u = μ • u ↔
      A.toEuclideanLin (WithLp.toLp 2 (fun k ↦ u.ofLp (e.symm k))) =
        μ • WithLp.toLp 2 (fun k ↦ u.ofLp (e.symm k)) := by
  constructor
  · intro h
    ext k
    have h1 := congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp (e.symm k)) h
    simp only [toEuclideanLin_ofLp, PiLp.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Matrix.submatrix_apply] at h1 ⊢
    rw [← h1]
    calc ∑ x : κ, A k x * u.ofLp (e.symm x)
        = ∑ j : ι, A k (e j) * u.ofLp (e.symm (e j)) :=
            (Equiv.sum_comp e (fun x : κ ↦ A k x * u.ofLp (e.symm x))).symm
      _ = ∑ j : ι, A (e (e.symm k)) (e j) * u.ofLp j :=
            Finset.sum_congr rfl fun j _ ↦ by simp
  · intro h
    ext i
    have h1 := congrArg (fun v : EuclideanSpace ℂ κ ↦ v.ofLp (e i)) h
    simp only [toEuclideanLin_ofLp, PiLp.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Matrix.submatrix_apply, Equiv.symm_apply_apply] at h1 ⊢
    rw [← h1]
    calc ∑ j : ι, A (e i) (e j) * u.ofLp j
        = ∑ j : ι, A (e i) (e j) * u.ofLp (e.symm (e j)) :=
            Finset.sum_congr rfl fun j _ ↦ by simp
      _ = ∑ x : κ, A (e i) x * u.ofLp (e.symm x) :=
            Equiv.sum_comp e (fun x : κ ↦ A (e i) x * u.ofLp (e.symm x))

private theorem submatrix_preserves_hasNondegenerateEigenvalues {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    {A : Matrix κ κ ℂ} (hA : HasNondegenerateEigenvalues A) :
    HasNondegenerateEigenvalues (A.submatrix e e) := by
  obtain ⟨hA_herm, hA_inj⟩ := (hasNondegenerateEigenvalues_iff A).mp hA
  have hB_herm : (A.submatrix e e).IsHermitian := by
    ext i j
    simpa [Matrix.IsHermitian, Matrix.submatrix_apply, conjTranspose_apply] using
      congrFun (congrFun hA_herm.eq (e i)) (e j)
  refine (hasNondegenerateEigenvalues_iff (A.submatrix e e)).mpr ⟨hB_herm, ?_⟩
  let Φ : EuclideanSpace ℂ ι → EuclideanSpace ℂ κ :=
    fun u ↦ WithLp.toLp 2 (fun k ↦ u.ofLp (e.symm k))
  have hΦ_inner : ∀ u v : EuclideanSpace ℂ ι, inner ℂ (Φ u) (Φ v) = inner ℂ u v := by
    intro u v
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Φ, Pi.star_apply]
    calc ∑ x : κ, v.ofLp (e.symm x) * star (u.ofLp (e.symm x))
        = ∑ i : ι, v.ofLp (e.symm (e i)) * star (u.ofLp (e.symm (e i))) :=
            (Equiv.sum_comp e (fun x : κ ↦ v.ofLp (e.symm x) * star (u.ofLp (e.symm x)))).symm
      _ = ∑ i : ι, v.ofLp i * star (u.ofLp i) :=
            Finset.sum_congr rfl fun i _ ↦ by simp
  intro a b hab
  have hΦa_ne : Φ (hB_herm.eigenvectorBasis a) ≠ 0 := by
    intro h0
    have := hΦ_inner (hB_herm.eigenvectorBasis a) (hB_herm.eigenvectorBasis a)
    rw [h0, inner_zero_right, orthonormal_iff_ite.mp hB_herm.eigenvectorBasis.orthonormal] at this
    simp only [↓reduceIte] at this
    exact one_ne_zero this.symm
  have hΦb_ne : Φ (hB_herm.eigenvectorBasis b) ≠ 0 := by
    intro h0
    have := hΦ_inner (hB_herm.eigenvectorBasis b) (hB_herm.eigenvectorBasis b)
    rw [h0, inner_zero_right, orthonormal_iff_ite.mp hB_herm.eigenvectorBasis.orthonormal] at this
    simp only [↓reduceIte] at this
    exact one_ne_zero this.symm
  have hΦa_eig : A.toEuclideanLin (Φ (hB_herm.eigenvectorBasis a)) =
      (hB_herm.eigenvalues a : ℂ) • Φ (hB_herm.eigenvectorBasis a) :=
    (submatrix_preserves_eigenvector e A _ _).mp
      (isHermitian_toEuclideanLin_eigenvectorBasis hB_herm a)
  have hΦb_eig : A.toEuclideanLin (Φ (hB_herm.eigenvectorBasis b)) =
      (hB_herm.eigenvalues b : ℂ) • Φ (hB_herm.eigenvectorBasis b) :=
    (submatrix_preserves_eigenvector e A _ _).mp
      (isHermitian_toEuclideanLin_eigenvectorBasis hB_herm b)
  obtain ⟨ja, ca, hca, ha_eq⟩ := eq_smul_eigenvectorBasis_of_injective hA_herm hA_inj hΦa_ne hΦa_eig
  obtain ⟨jb, cb, hcb, hb_eq⟩ := eq_smul_eigenvectorBasis_of_injective hA_herm hA_inj hΦb_ne hΦb_eig
  have hja_val : hA_herm.eigenvalues ja = hB_herm.eigenvalues a := by
    have h1 := hΦa_eig
    rw [ha_eq, map_smul, isHermitian_toEuclideanLin_eigenvectorBasis hA_herm ja,
      smul_smul, smul_smul] at h1
    have hcoeff := smul_left_injective ℂ (hA_herm.eigenvectorBasis.orthonormal.ne_zero ja) h1
    have h0 : ca * ((hA_herm.eigenvalues ja : ℂ) - (hB_herm.eigenvalues a : ℂ)) = 0 := by
      linear_combination hcoeff
    exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hca))
  have hjb_val : hA_herm.eigenvalues jb = hB_herm.eigenvalues b := by
    have h1 := hΦb_eig
    rw [hb_eq, map_smul, isHermitian_toEuclideanLin_eigenvectorBasis hA_herm jb,
      smul_smul, smul_smul] at h1
    have hcoeff := smul_left_injective ℂ (hA_herm.eigenvectorBasis.orthonormal.ne_zero jb) h1
    have h0 : cb * ((hA_herm.eigenvalues jb : ℂ) - (hB_herm.eigenvalues b : ℂ)) = 0 := by
      linear_combination hcoeff
    exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hcb))
  have hjj : ja = jb := hA_inj (by rw [hja_val, hjb_val, hab])
  by_contra hne_ab
  have horth : inner ℂ (Φ (hB_herm.eigenvectorBasis a)) (Φ (hB_herm.eigenvectorBasis b)) = 0 := by
    rw [hΦ_inner]
    exact hB_herm.eigenvectorBasis.orthonormal.2 hne_ab
  rw [ha_eq, hb_eq, hjj, inner_smul_left, inner_smul_right,
    orthonormal_iff_ite.mp hA_herm.eigenvectorBasis.orthonormal] at horth
  simp only [↓reduceIte, mul_one] at horth
  exact mul_ne_zero (star_ne_zero.mpr hca) hcb horth

private theorem submatrix_preserves_eigenvectorsNonorthogonal {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    {ρ σ : Matrix κ κ ℂ} (h : EigenvectorsNonorthogonal ρ σ) :
    EigenvectorsNonorthogonal (ρ.submatrix e e) (σ.submatrix e e) := by
  rw [eigenvectorsNonorthogonal_iff] at h ⊢
  intro u v hu hv ⟨a, ha⟩ ⟨b, hb⟩
  let u' : EuclideanSpace ℂ κ := WithLp.toLp 2 (fun k ↦ u.ofLp (e.symm k))
  let v' : EuclideanSpace ℂ κ := WithLp.toLp 2 (fun k ↦ v.ofLp (e.symm k))
  have hu' : u' ≠ 0 := by
    intro h0; apply hu; ext i
    have := congrArg (fun x : EuclideanSpace ℂ κ ↦ x.ofLp (e i)) h0
    simpa [u'] using this
  have hv' : v' ≠ 0 := by
    intro h0; apply hv; ext i
    have := congrArg (fun x : EuclideanSpace ℂ κ ↦ x.ofLp (e i)) h0
    simpa [v'] using this
  have hinner : inner ℂ u v = inner ℂ u' v' := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, u', v', Pi.star_apply]
    calc ∑ i : ι, v.ofLp i * star (u.ofLp i)
        = ∑ i : ι, v.ofLp (e.symm (e i)) * star (u.ofLp (e.symm (e i))) :=
            Finset.sum_congr rfl fun i _ ↦ by simp
      _ = ∑ x : κ, v.ofLp (e.symm x) * star (u.ofLp (e.symm x)) :=
            Equiv.sum_comp e (fun x : κ ↦ v.ofLp (e.symm x) * star (u.ofLp (e.symm x)))
  rw [hinner]
  exact h u' v' hu' hv'
    ⟨a, (submatrix_preserves_eigenvector e ρ u a).mp ha⟩
    ⟨b, (submatrix_preserves_eigenvector e σ v b).mp hb⟩

private theorem submatrix_preserves_isDensityMatrix {ι κ : Type*}
    [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {ρ : Matrix κ κ ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (ρ.submatrix e e) := by
  refine ⟨hρ.posSemidef.submatrix e, ?_⟩
  rw [Matrix.trace, ← hρ.trace_eq_one, Matrix.trace]
  exact Equiv.sum_comp e (fun k : κ ↦ ρ k k)

/-- **Appendix Corollary S2 (almost-sure sufficiency, `main.tex:901-910`)**: for every nonempty
finite Hilbert space `ℂ^ι` (in particular every `n`-qubit space `QubitBasis n`), two independent
random mixed states `ρ_r, σ_r` drawn from the Hilbert–Schmidt measure almost surely satisfy all
hypotheses of Proposition 3 and form a sufficient training dataset. -/
theorem corollary_random_hilbert_schmidt_ae_sufficient
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∀ᵐ p ∂((hilbertSchmidtMeasure ι).prod (hilbertSchmidtMeasure ι)),
      IsDensityMatrix p.1 ∧ p.1.PosDef ∧ HasNondegenerateEigenvalues p.1 ∧
      IsDensityMatrix p.2 ∧ p.2.PosDef ∧ HasNondegenerateEigenvalues p.2 ∧
      EigenvectorsNonorthogonal p.1 p.2 ∧ IsSufficientDataset ![p.1, p.2] := by
  let N := Fintype.card ι
  have : NeZero N := ⟨Fintype.card_ne_zero⟩
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let f : Matrix (Fin N) (Fin N) ℂ ≃ᵐ Matrix ι ι ℂ :=
    { toFun := fun M ↦ M.submatrix e e
      invFun := fun M ↦ M.submatrix e.symm e.symm
      left_inv := fun M ↦ by ext i j; simp [Matrix.submatrix_apply]
      right_inv := fun M ↦ by ext i j; simp [Matrix.submatrix_apply]
      measurable_toFun := Measurable.of_eval_matrix _ fun i j ↦ by
        simpa [Matrix.submatrix_apply] using
          (Matrix.measurable_apply (i := e i) (j := e j) (α := ℂ) (m := Fin N) (n := Fin N))
      measurable_invFun := Measurable.of_eval_matrix _ fun i j ↦ by
        simpa [Matrix.submatrix_apply] using
          (Matrix.measurable_apply (i := e.symm i) (j := e.symm j) (α := ℂ) (m := ι) (n := ι)) }
  have : IsProbabilityMeasure (hilbertSchmidtMeasure (Fin N)) :=
    isProbabilityMeasure_hilbertSchmidtMeasure
  have hmap_prod :
      ((hilbertSchmidtMeasure (Fin N)).prod (hilbertSchmidtMeasure (Fin N))).map (Prod.map f f) =
        (hilbertSchmidtMeasure ι).prod (hilbertSchmidtMeasure ι) := by
    rw [← Measure.map_prod_map _ _ f.measurable f.measurable]
    change (Measure.map (fun M ↦ M.submatrix e e) (hilbertSchmidtMeasure (Fin N))).prod
        (Measure.map (fun M ↦ M.submatrix e e) (hilbertSchmidtMeasure (Fin N))) = _
    rw [map_submatrix_hilbertSchmidtMeasure e]
  let S_fin : Set (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) :=
    {p | IsDensityMatrix p.1 ∧ p.1.PosDef ∧
      Polynomial.resultant p.1.charpoly p.1.charpoly.derivative N (N - 1) ≠ 0 ∧
      IsDensityMatrix p.2 ∧ p.2.PosDef ∧
      Polynomial.resultant p.2.charpoly p.2.charpoly.derivative N (N - 1) ≠ 0 ∧
      p.1.IsHermitian ∧ p.2.IsHermitian ∧ EigenvectorsNonorthogonal p.1 p.2}
  have hS_meas : MeasurableSet S_fin := by
    have hdm : MeasurableSet {ρ : Matrix (Fin N) (Fin N) ℂ | IsDensityMatrix ρ} :=
      (isClosed_isDensityMatrix (Fin N)).measurableSet
    have hpd : MeasurableSet {ρ : Matrix (Fin N) (Fin N) ℂ | ρ.PosDef} :=
      measurableSet_posDef N
    have hres : MeasurableSet {ρ : Matrix (Fin N) (Fin N) ℂ |
        Polynomial.resultant ρ.charpoly ρ.charpoly.derivative N (N - 1) ≠ 0} :=
      (measurable_resultant_charpoly N (measurableSet_singleton 0)).compl
    have hno : MeasurableSet {p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ |
        p.1.IsHermitian ∧ p.2.IsHermitian ∧ EigenvectorsNonorthogonal p.1 p.2} :=
      measurableSet_hermitian_eigenvectorsNonorthogonal N
    let ResSet : Set (Matrix (Fin N) (Fin N) ℂ) :=
      {ρ | Polynomial.resultant ρ.charpoly ρ.charpoly.derivative N (N - 1) ≠ 0}
    let NoSet : Set (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) :=
      {p | p.1.IsHermitian ∧ p.2.IsHermitian ∧ EigenvectorsNonorthogonal p.1 p.2}
    have hS_eq : S_fin =
        (Prod.fst ⁻¹' {ρ | IsDensityMatrix ρ}) ∩
          ((Prod.fst ⁻¹' {ρ | ρ.PosDef}) ∩
            ((Prod.fst ⁻¹' ResSet) ∩
              ((Prod.snd ⁻¹' {ρ | IsDensityMatrix ρ}) ∩
                ((Prod.snd ⁻¹' {ρ | ρ.PosDef}) ∩
                  ((Prod.snd ⁻¹' ResSet) ∩ NoSet))))) := by
      ext p
      rfl
    rw [hS_eq]
    exact (hdm.preimage measurable_fst).inter <|
      (hpd.preimage measurable_fst).inter <|
        (hres.preimage measurable_fst).inter <|
          (hdm.preimage measurable_snd).inter <|
            (hpd.preimage measurable_snd).inter <|
              (hres.preimage measurable_snd).inter hno
  have hae_fin_single : ∀ᵐ ρ ∂hilbertSchmidtMeasure (Fin N),
      IsDensityMatrix ρ ∧ ρ.PosDef ∧
        Polynomial.resultant ρ.charpoly ρ.charpoly.derivative N (N - 1) ≠ 0 := by
    filter_upwards [ae_isDensityMatrix_hilbertSchmidtMeasure,
      ae_posDef_hilbertSchmidtMeasure_fin N,
      ae_hasNondegenerateEigenvalues_hilbertSchmidtMeasure_fin N] with ρ hdm hpd hnd
    exact ⟨hdm, hpd, resultant_ne_zero_of_hasNondegenerateEigenvalues hnd⟩
  have hae_fin_S :
      ∀ᵐ p ∂((hilbertSchmidtMeasure (Fin N)).prod (hilbertSchmidtMeasure (Fin N))), p ∈ S_fin := by
    have h1 := (Measure.quasiMeasurePreserving_fst
      (μ := hilbertSchmidtMeasure (Fin N)) (ν := hilbertSchmidtMeasure (Fin N))).ae hae_fin_single
    have h2 := (Measure.quasiMeasurePreserving_snd
      (μ := hilbertSchmidtMeasure (Fin N)) (ν := hilbertSchmidtMeasure (Fin N))).ae hae_fin_single
    filter_upwards [h1, h2, ae_eigenvectorsNonorthogonal_hilbertSchmidtMeasure_fin N]
      with p hp1 hp2 hno
    exact ⟨hp1.1, hp1.2.1, hp1.2.2, hp2.1, hp2.2.1, hp2.2.2,
      hp1.2.1.isHermitian, hp2.2.1.isHermitian, hno⟩
  let S_ι : Set (Matrix ι ι ℂ × Matrix ι ι ℂ) := (Prod.map f.symm f.symm) ⁻¹' S_fin
  have hS_ι_meas : MeasurableSet S_ι :=
    (f.symm.measurable.prodMap f.symm.measurable) hS_meas
  have hae_ι_S :
      ∀ᵐ p ∂((hilbertSchmidtMeasure ι).prod (hilbertSchmidtMeasure ι)), p ∈ S_ι := by
    rw [← hmap_prod]
    refine (ae_map_iff (f.measurable.prodMap f.measurable).aemeasurable hS_ι_meas).mpr ?_
    filter_upwards [hae_fin_S] with p hp
    simpa [S_ι, Prod.map] using hp
  filter_upwards [hae_ι_S] with p hp
  have hp_eq : p = (f (f.symm p.1), f (f.symm p.2)) := by
    ext1 <;> simp
  rw [hp_eq]
  obtain ⟨hdm1, hpd1, hres1, hdm2, hpd2, hres2, _, _, hno⟩ := hp
  have hnd1 := hasNondegenerateEigenvalues_of_resultant_ne_zero hpd1.isHermitian hres1
  have hnd2 := hasNondegenerateEigenvalues_of_resultant_ne_zero hpd2.isHermitian hres2
  have hdm1' := submatrix_preserves_isDensityMatrix e hdm1
  have hpd1' := submatrix_preserves_posDef e hpd1
  have hnd1' := submatrix_preserves_hasNondegenerateEigenvalues e hnd1
  have hdm2' := submatrix_preserves_isDensityMatrix e hdm2
  have hpd2' := submatrix_preserves_posDef e hpd2
  have hnd2' := submatrix_preserves_hasNondegenerateEigenvalues e hnd2
  have hno' := submatrix_preserves_eigenvectorsNonorthogonal e hno
  exact ⟨hdm1', hpd1', hnd1', hdm2', hpd2', hnd2', hno',
    isSufficientDataset_two_mixed_states _ _ hnd1' hnd2' hno'⟩

/-- **Appendix Corollary S2 (almost-sure zero quantum risk, `main.tex:901-910`)**: for two
independent `n`-qubit random mixed states drawn from the Hilbert–Schmidt measure, almost surely
every target unitary `U` and perfectly trained model `V` satisfy `R_U(V) = 0`. -/
theorem corollary_random_hilbert_schmidt_ae_risk_zero (n : ℕ) :
    ∀ᵐ p ∂((hilbertSchmidtMeasure (QubitBasis n)).prod (hilbertSchmidtMeasure (QubitBasis n))),
      ∀ U V : unitaryGroup (QubitBasis n) ℂ,
        PerfectTraining U V ![p.1, p.2] → quantumRisk U V = 0 := by
  filter_upwards [corollary_random_hilbert_schmidt_ae_sufficient (ι := QubitBasis n)] with p hp
  exact (isSufficientDataset_iff ![p.1, p.2]).mp hp.2.2.2.2.2.2.2

/-- **Appendix Corollary S2 (expected risk identity, `main.tex:901-910`)**: for any QML training
procedure `V(U, ρ_r, σ_r)` achieving zero empirical risk on the two-state dataset
`𝒟_2 = {(ρ_r, U ρ_r U†), (σ_r, U σ_r U†)}` drawn independently from the Hilbert–Schmidt measure,
the expected quantum risk over the Haar-random target unitary `U` and the random dataset `𝒟_2`
vanishes: `𝔼_U[𝔼_𝒟[R_U(V)]] = 0`. -/
theorem corollary_random_hilbert_schmidt_expected_risk_zero (n : ℕ)
    (V : unitaryGroup (QubitBasis n) ℂ →
      Matrix (QubitBasis n) (QubitBasis n) ℂ →
      Matrix (QubitBasis n) (QubitBasis n) ℂ →
      unitaryGroup (QubitBasis n) ℂ)
    (hV : ∀ U ρ σ, IsDensityMatrix ρ → IsDensityMatrix σ →
      PerfectTraining U (V U ρ σ) ![ρ, σ]) :
    ∫ U, (∫ p, quantumRisk U (V U p.1 p.2)
        ∂((hilbertSchmidtMeasure (QubitBasis n)).prod (hilbertSchmidtMeasure (QubitBasis n))))
      ∂TauCeti.haarProb (unitaryGroup (QubitBasis n) ℂ) = 0 := by
  have hinner : ∀ U : unitaryGroup (QubitBasis n) ℂ,
      ∫ p, quantumRisk U (V U p.1 p.2)
        ∂((hilbertSchmidtMeasure (QubitBasis n)).prod (hilbertSchmidtMeasure (QubitBasis n))) =
        0 := by
    intro U
    refine integral_eq_zero_of_ae ?_
    filter_upwards [corollary_random_hilbert_schmidt_ae_sufficient (ι := QubitBasis n)] with p hp
    exact (isSufficientDataset_iff ![p.1, p.2]).mp hp.2.2.2.2.2.2.2 U (V U p.1 p.2)
      (hV U p.1 p.2 hp.1 hp.2.2.2.1)
  simp_rw [hinner]
  exact integral_zero _ _

end CorollaryS2

end Papers.arxiv_2203_00546
