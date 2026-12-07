module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengnan Gao, Tengyao Wang, "Sparse change
   detection in high-dimensional linear regression", arXiv:2208.06326,
   https://arxiv.org/abs/2208.06326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06326.GaussianGramTail

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Sketched Gram Quadratic Form and Sparse Bilinear Concentration

This module proves non-asymptotic concentration of `(4 n)⁻¹ W_z^\top W_z` around `κ₁ I_p` for single
deterministic unit vectors and polarized `ℓ`-sparse bilinear forms uniformly over `B_0(ℓ)`
(`cpreg.tex:906-914` in Gao and Wang, `arXiv:2208.06326v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_06326.quadForm_sketchedDesign_eq_four_mul`,
  `Papers.arxiv_2208_06326.hasLaw_topRatio_stdGaussian`,
  `Papers.arxiv_2208_06326.norm_transpose_toEuclideanLin_sq`: quadratic-form identity for `W_z`
  and Beta projection law of partial Euclidean squared-norm ratios.
* `Papers.arxiv_2208_06326.measureReal_abs_quadForm_sketchedDesign_gram_sub_ge_le`,
  `Papers.arxiv_2208_06326.measureReal_sup_sparseUnitBall_sketchedDesign_gram_bilinear_ge_le`:
  one-vector quadratic and polarized `ℓ`-sparse bilinear concentration of
  `(4 n)⁻¹ W_z^\top W_z - κ₁ I_p` (`cpreg.tex:906-914`).

## Source correspondence

* `cpreg.tex`:
  * Lines 906–914:
    `measureReal_abs_quadForm_sketchedDesign_gram_sub_ge_le`,
    `measureReal_sup_sparseUnitBall_sketchedDesign_gram_bilinear_ge_le`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix

/-! ### 3. Sketched Gram Quadratic Form and Sparse Bilinear Concentration -/

/-- Quadratic-form identity `u^\top W_z^\top W_z u = 4 ‖A^\top (X u)_{(0,z]}‖_2^2` for any
complementary sketch `A` of `X`. -/
theorem quadForm_sketchedDesign_eq_four_mul {n p m : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} (hA : IsComplementarySketch X A) (z : ℕ)
    (u : EuclideanSpace ℝ (Fin p)) :
    ⟪u, ((sketchedDesign A X z)ᵀ * sketchedDesign A X z).toEuclideanLin u⟫_ℝ =
      4 * ‖Aᵀ.toEuclideanLin
        (WithLp.toLp 2 fun i : Fin n ↦ if i.val < z then (X.toEuclideanLin u) i else 0)‖ ^ 2 := by
  let yTop : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ if i.val < z then (X.toEuclideanLin u) i else 0
  have hW_eq : (sketchedDesign A X z).toEuclideanLin u = (2 : ℝ) • Aᵀ.toEuclideanLin yTop := by
    rw [sketchedDesign_eq_two_sum (isComplementarySketch_iff.mp hA).2 z]; ext k
    change (((2 : ℝ) • ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < z),
      Matrix.vecMulVec (A i) (X i)) *ᵥ u.ofLp) k = 2 * (Aᵀ *ᵥ yTop.ofLp) k
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, Matrix.transpose_apply,
      yTop]
    rw [Finset.sum_comm, Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.val < z
    · simp only [hi, ↓reduceIte]
      change ∑ j : Fin p, 2 * (A i k * X i j) * u.ofLp j = 2 * (A i k * (X *ᵥ u.ofLp) i)
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · simp [hi]
  have hmul : ((sketchedDesign A X z)ᵀ * sketchedDesign A X z).toEuclideanLin u =
      (sketchedDesign A X z)ᵀ.toEuclideanLin ((sketchedDesign A X z).toEuclideanLin u) := by
    ext j; exact (congrFun (Matrix.mulVec_mulVec u.ofLp _ _) j).symm
  rw [hmul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, hW_eq, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two,
    mul_pow]
  change (2 : ℝ) ^ 2 * ‖Aᵀ.toEuclideanLin yTop‖ ^ 2 = 4 * ‖Aᵀ.toEuclideanLin yTop‖ ^ 2
  ring

private theorem exists_orth_colZero {p : ℕ} (hp : 1 ≤ p) {u : EuclideanSpace ℝ (Fin p)}
    (hu : ‖u‖ = 1) :
    ∃ V : Matrix.orthogonalGroup (Fin p) ℝ,
      V.1.toEuclideanLin (EuclideanSpace.single ⟨0, hp⟩ 1) = u := by
  let uMat : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun i _ ↦ u i
  have hu_orth : uMat.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a; fin_cases b
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [uMat, Matrix.mul_apply, Real.norm_eq_abs, sq] using h1
  obtain ⟨Q_perp, _, _, hsum⟩ := Matrix.exists_isOrthonormalCols_compl_of_fintype hu_orth
  let M : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦
    if hj : j.val < 1 then u i
    else Q_perp i ⟨j.val - 1, by simp [Fintype.card_fin]; omega⟩
  have hMMt : M * Mᵀ = 1 := by
    rw [← hsum]; ext i₁ i₂
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.add_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin p ↦ j.val < 1)]
    congr 1
    · exact Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ by simpa [Fin.ext_iff] using heq)
        (fun l _ ↦ ⟨⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_one⟩,
          by fin_cases l; rfl⟩)
        fun j hj ↦ by simp [uMat, (Finset.mem_filter.mp hj).2]
    · exact Finset.sum_bij
        (fun j hj ↦ ⟨j.val - 1, by
          have := (Finset.mem_filter.mp hj).2; simp [Fintype.card_fin]; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
          have hv : j₁.val - 1 = j₂.val - 1 := by simpa [Fin.ext_iff] using heq
          ext; omega)
        (fun l _ ↦ ⟨⟨1 + l.val, by have := l.isLt; simp [Fintype.card_fin] at this; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; dsimp; omega⟩)
        fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  refine ⟨⟨M, Unitary.mem_iff.mpr
    ⟨by simpa [Matrix.star_eq_conjTranspose] using mul_eq_one_comm.mp hMMt,
      by simpa [Matrix.star_eq_conjTranspose] using hMMt⟩⟩, ?_⟩
  ext i; change (M *ᵥ (EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ)).ofLp) i = u i
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ⟨0, hp⟩ (fun j _ hj ↦ by simp [hj])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp [M]


/-- For `x ~ N(0, I_n)` and `1 ≤ z < n`, `(∑_{i < z} x_i^2) / ‖x‖_2^2 ~ Beta(z/2, (n-z)/2)`. -/
theorem hasLaw_topRatio_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n z : ℕ} (hz1 : 1 ≤ z) (hzn : z < n) {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (stdGaussian (EuclideanSpace ℝ (Fin n))) μ) :
    HasLaw (fun ω ↦ (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < z), (x ω i) ^ 2) /
        ‖x ω‖ ^ 2)
      (betaMeasure ((z : ℝ) / 2) (((n - z : ℕ) : ℝ) / 2)) μ := by
  have hn1 : 1 ≤ n := by omega
  let j₀ : Fin (min n 1) := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin (min n 1)) := EuclideanSpace.single j₀ 1
  have colM_meas :
      Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ Matrix.of fun i (_ : Fin 1) ↦ v i) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun _ ↦
      (continuous_apply i).measurable.comp (PiLp.continuous_ofLp 2 _).measurable
  let colM : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin 1) ℝ := fun v ↦ Matrix.of fun i _ ↦ v i
  have hcolM_law : HasLaw (fun ω ↦ colM (x ω)) (stdGaussianMatrix n 1) μ := by
    let col0 : Matrix (Fin n) (Fin 1) ℝ → EuclideanSpace ℝ (Fin n) :=
      fun M ↦ WithLp.toLp 2 fun i ↦ M i 0
    have hcol0_meas : Measurable col0 := (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun i ↦ Matrix.measurable_apply (i := i) (j := 0))
    have hcol0_map : (stdGaussianMatrix n 1).map col0 = stdGaussian (EuclideanSpace ℝ (Fin n)) := by
      simpa [col0, stdGaussianMatrix_def, Matrix.one_apply,
        show (WithLp.toLp 2 fun _ : Fin n ↦ (0 : ℝ)) = 0 from rfl,
        multivariateGaussian_zero_one] using map_col_matrixNormalMeasure 0
          (Matrix.PosSemidef.one (n := Fin n)) (Matrix.PosSemidef.one (n := Fin 1)) (0 : Fin 1)
    refine ⟨colM_meas.comp_aemeasurable hx.aemeasurable, ?_⟩
    change μ.map (colM ∘ x) = _
    rw [← AEMeasurable.map_map_of_aemeasurable colM_meas.aemeasurable hx.aemeasurable, hx.map_eq,
      ← hcol0_map, Measure.map_map colM_meas hcol0_meas,
      show colM ∘ col0 = id by funext M; ext i j; fin_cases j; rfl, Measure.map_id]
  have hB_law := hasLaw_quadForm_matrixBetaMeasure (by omega) (Nat.min_le_left n 1) hz1 hzn
    (hasLaw_rowSliceTop_qrQ_stdGaussianMatrix hzn.le hcolM_law) (by simp [e₀] : ‖e₀‖ = 1)
  refine hB_law.congr ?_
  refine ((ae_posDef_gram_stdGaussianMatrix hn1 hcolM_law).and
    (ae_qr_exists_unique hcolM_law)).mono fun ω ⟨hpos, hqr⟩ ↦ ?_
  obtain ⟨hQ_orth, _, _, _, hrec, _⟩ := hqr
  let r₀ : ℝ := qrR (colM (x ω)) j₀ 0
  have hxi : ∀ i : Fin n, x ω i = qrQ (colM (x ω)) i j₀ * r₀ := fun i ↦ by
    have h := congr_fun (congr_fun hrec i) 0
    rw [Matrix.mul_apply, Finset.sum_eq_single j₀
      (fun l _ hl ↦ False.elim (hl (by ext; omega)))
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ j₀)))] at h
    simpa [colM, r₀] using h
  have hnorm_Q : ∑ i : Fin n, (qrQ (colM (x ω)) i j₀) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, sq] using
      congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hQ_orth) j₀) j₀
  have hnorm_x : ‖x ω‖ ^ 2 = r₀ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖x ω i‖ ^ 2 = (∑ i : Fin n, (qrQ (colM (x ω)) i j₀) ^ 2) * r₀ ^ 2 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Real.norm_eq_abs, sq_abs, hxi i, mul_pow]
      _ = r₀ ^ 2 := by rw [hnorm_Q, one_mul]
  have hr₀_ne : r₀ ^ 2 ≠ 0 := by
    rw [← hnorm_x]; intro h0
    have hv0 : x ω = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hx0 : colM (x ω) = 0 := by ext i j; simp [colM, hv0]
    have hd := hpos.det_pos; simp [hx0] at hd
  have hquad_eq : ⟪e₀, (rowSliceTop z (qrQ (colM (x ω)))).toEuclideanLin e₀⟫_ℝ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < z), (qrQ (colM (x ω)) i j₀) ^ 2 := by
    have h1 : ∀ a : Fin (min n 1), a = j₀ := fun a ↦ by ext; omega
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_single j₀ (fun a _ ha ↦ False.elim (ha (h1 a)))
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ j₀)))]
    change ((rowSliceTop z (qrQ (colM (x ω)))) *ᵥ e₀.ofLp) j₀ * e₀.ofLp j₀ = _
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j₀ (fun a _ ha ↦ False.elim (ha (h1 a)))
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ j₀)))]
    simp [e₀, partialGram_def, Matrix.sum_apply, Matrix.vecMulVec_apply, sq]
  have htop_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < z), (x ω i) ^ 2) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < z), (qrQ (colM (x ω)) i j₀) ^ 2) *
        r₀ ^ 2 := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hxi i, mul_pow]
  dsimp only
  rw [hquad_eq, htop_eq, hnorm_x, mul_div_cancel_right₀ _ hr₀_ne]

/-- Squared norm identity `‖M^\top v‖_2^2 = ⟪v, M M^\top v⟫_ℝ`. -/
theorem norm_transpose_toEuclideanLin_sq {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖Mᵀ.toEuclideanLin v‖ ^ 2 = ⟪v, (M * Mᵀ).toEuclideanLin v⟫_ℝ := by
  have hmul : (M * Mᵀ).toEuclideanLin v = M.toEuclideanLin (Mᵀ.toEuclideanLin v) := by
    ext i; exact (congrFun (Matrix.mulVec_mulVec v.ofLp M Mᵀ) i).symm
  let N := Mᵀ
  have hMN : M = Nᴴ := by
    dsimp [N]; rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rw [hmul]
  change ‖N.toEuclideanLin v‖ ^ 2 = ⟪v, M.toEuclideanLin (N.toEuclideanLin v)⟫_ℝ
  rw [hMN, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

private theorem measurable_submatrix_real {m₁ n₁ m₂ n₂ : Type*} (r : m₂ → m₁) (c : n₂ → n₁) :
    Measurable (fun M : Matrix m₁ n₁ ℝ ↦ M.submatrix r c) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  exact Matrix.measurable_apply (i := r i) (j := c j)

private theorem measurable_matrix_mul_real {α m l k : Type*} [MeasurableSpace α] [Fintype l]
    {A : α → Matrix m l ℝ} {B : α → Matrix l k ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun a ↦ A a * B a) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun s _ ↦
    ((Matrix.measurable_apply (i := i) (j := s)).comp hA).mul
      ((Matrix.measurable_apply (i := s) (j := j)).comp hB)

private theorem hasLaw_complProj_norm_sq_beta {n q : ℕ} (hq : 1 ≤ q) (hqn : q < n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    HasLaw (fun Y : Matrix (Fin n) (Fin q) ℝ ↦ ‖(canonicalSketch Y)ᵀ.toEuclideanLin v‖ ^ 2)
      (betaMeasure (((n - q : ℕ) : ℝ) / 2) ((q : ℝ) / 2)) (stdGaussianMatrix n q) := by
  have hqn_le : q ≤ n := hqn.le
  let c : Fin q ≃ Fin (min n q) := finCongr (Nat.min_eq_right hqn_le).symm
  let Q_re : Matrix (Fin n) (Fin q) ℝ → Matrix (Fin n) (Fin q) ℝ := fun Y ↦ (qrQ Y).submatrix id c
  have hsub_c : Measurable (fun Q : Matrix (Fin n) (Fin (min n q)) ℝ ↦ Q.submatrix id c) :=
    measurable_submatrix_real id c
  have hQ_re_meas : Measurable Q_re := hsub_c.comp (measurable_qrQ n q)
  have hQ_re_law : (stdGaussianMatrix n q).map Q_re = uniformStiefelMeasure n q := by
    have h1 := (hasLaw_qrQ_stdGaussianMatrix (HasLaw.id (μ := stdGaussianMatrix n q))).map_eq
    dsimp only [id_eq] at h1
    have hst : Measurable (fun H : Matrix.orthogonalGroup (Fin n) ℝ ↦
        H.1.submatrix id (Fin.castLE (Nat.min_le_left n q))) :=
      (measurable_submatrix_real id (Fin.castLE (Nat.min_le_left n q))).comp measurable_subtype_coe
    change (stdGaussianMatrix n q).map ((fun Q ↦ Q.submatrix id c) ∘ qrQ) = _
    rw [← Measure.map_map hsub_c (measurable_qrQ n q), h1,
      uniformStiefelMeasure_of_le (Nat.min_le_left n q), uniformStiefelMeasure_of_le hqn_le,
      Measure.map_map hsub_c hst]
    congr 1
  have hnorm_Q : HasLaw (fun Q : Matrix (Fin n) (Fin q) ℝ ↦ ‖Qᵀ.toEuclideanLin v‖ ^ 2)
      (betaMeasure ((q : ℝ) / 2) (((n - q : ℕ) : ℝ) / 2)) (uniformStiefelMeasure n q) := by
    have hfn_meas : Measurable (fun Q : Matrix (Fin n) (Fin q) ℝ ↦ ‖Qᵀ.toEuclideanLin v‖ ^ 2) := by
      have heq : (fun Q : Matrix (Fin n) (Fin q) ℝ ↦ ‖Qᵀ.toEuclideanLin v‖ ^ 2) =
          fun Q ↦ ∑ j : Fin q, (∑ i : Fin n, Q i j * v i) ^ 2 := by
        funext Q; rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
      rw [heq]; fun_prop
    refine ⟨hfn_meas.aemeasurable, ?_⟩
    let G := Matrix.orthogonalGroup (Fin n) ℝ
    have hproj_meas : Measurable (fun H : G ↦ H.1.submatrix id (Fin.castLE hqn_le)) :=
      (measurable_submatrix_real id (Fin.castLE hqn_le)).comp measurable_subtype_coe
    rw [uniformStiefelMeasure_of_le hqn_le, Measure.map_map hfn_meas hproj_meas]
    let toB : G → Matrix (Fin n) (Fin n) ℝ := fun H ↦ rowSliceTop q H.1
    have htoB_meas : Measurable toB := (measurable_rowSliceTop n n q).comp measurable_subtype_coe
    have hB_law : (haarProb G).map toB = matrixBetaMeasure n q (n - q) := by
      have hU : (haarProb G).map (fun H : G ↦ H.1) = uniformStiefelMeasure n n := by
        rw [uniformStiefelMeasure_of_le le_rfl]; congr 1
      change (haarProb G).map (rowSliceTop q ∘ fun H : G ↦ H.1) = _
      rw [← Measure.map_map (measurable_rowSliceTop n n q) measurable_subtype_coe, hU,
        map_rowSliceTop_uniformStiefelMeasure hqn_le]
    have hcomp_inv : ((fun Q : Matrix (Fin n) (Fin q) ℝ ↦ ‖Qᵀ.toEuclideanLin v‖ ^ 2) ∘
          fun H : G ↦ H.1.submatrix id (Fin.castLE hqn_le)) =
        ((fun B : Matrix (Fin n) (Fin n) ℝ ↦ ⟪v, B.toEuclideanLin v⟫_ℝ) ∘ toB) ∘ Inv.inv := by
      funext H
      have hHinv : (H⁻¹ : G).1 = H.1ᵀ := by
        have h1 : H.1ᵀ * H.1 = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp H.2
        have h2 : H.1 * (H⁻¹ : G).1 = 1 := congrArg Subtype.val (mul_inv_cancel H)
        calc (H⁻¹ : G).1 = (H.1ᵀ * H.1) * (H⁻¹ : G).1 := by rw [h1, Matrix.one_mul]
          _ = H.1ᵀ * (H.1 * (H⁻¹ : G).1) := Matrix.mul_assoc _ _ _
          _ = H.1ᵀ := by rw [h2, Matrix.mul_one]
      have hlhs : ‖((H.1.submatrix id (Fin.castLE hqn_le))ᵀ).toEuclideanLin v‖ ^ 2 =
          ∑ j : Fin q, (∑ i : Fin n, H.1 i (Fin.castLE hqn_le j) * v.ofLp i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [Real.norm_eq_abs, sq_abs]
          congr 1
      have hrhs : ⟪v, (toB H⁻¹).toEuclideanLin v⟫_ℝ =
          ∑ i₁ : Fin n, (∑ i₂ : Fin n,
            (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < q), H.1 i₁ k * H.1 i₂ k) *
              v.ofLp i₂) * v.ofLp i₁ := by
        simp only [toB, hHinv, rowSliceTop_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        congr 1
        change ((∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < q),
          Matrix.vecMulVec (H.1ᵀ k) (H.1ᵀ k)) *ᵥ v.ofLp) i₁ = _
        simp [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply]
      simp only [Function.comp_apply, hlhs, hrhs]
      trans ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < q),
        (∑ i : Fin n, H.1 i k * v.ofLp i) ^ 2
      · exact Finset.sum_bij (fun j _ ↦ Fin.castLE hqn_le j)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.castLE_injective hqn_le h)
          (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      · simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hquad_meas :
        Measurable (fun B : Matrix (Fin n) (Fin n) ℝ ↦ ⟪v, B.toEuclideanLin v⟫_ℝ) := by
      have heq : (fun B : Matrix (Fin n) (Fin n) ℝ ↦ ⟪v, B.toEuclideanLin v⟫_ℝ) =
          fun B ↦ ∑ j₁ : Fin n, (∑ j₂ : Fin n, B j₁ j₂ * v.ofLp j₂) * v.ofLp j₁ := by
        funext B; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; rfl
      rw [heq]; fun_prop
    rw [hcomp_inv, ← Measure.map_map (hquad_meas.comp htoB_meas) measurable_inv,
      (Measure.measurePreserving_inv (haarProb G)).map_eq,
      ← Measure.map_map hquad_meas htoB_meas, hB_law]
    exact (hasLaw_quadForm_matrixBetaMeasure (by omega) le_rfl hq hqn
      (HasLaw.id (μ := matrixBetaMeasure n q (n - q))) hv).map_eq
  have h1_sub : HasLaw (fun Y : Matrix (Fin n) (Fin q) ℝ ↦ 1 - ‖(Q_re Y)ᵀ.toEuclideanLin v‖ ^ 2)
      (betaMeasure (((n - q : ℕ) : ℝ) / 2) ((q : ℝ) / 2)) (stdGaussianMatrix n q) := by
    have hQ : HasLaw (fun Y ↦ ‖(Q_re Y)ᵀ.toEuclideanLin v‖ ^ 2)
        (betaMeasure ((q : ℝ) / 2) (((n - q : ℕ) : ℝ) / 2)) (stdGaussianMatrix n q) :=
      hnorm_Q.comp ⟨hQ_re_meas.aemeasurable, hQ_re_law⟩
    have hsub1 : Measurable (fun x : ℝ ↦ 1 - x) := (continuous_const.sub continuous_id).measurable
    refine ⟨hsub1.comp_aemeasurable hQ.aemeasurable, ?_⟩
    change (stdGaussianMatrix n q).map ((fun x : ℝ ↦ 1 - x) ∘
      fun Y ↦ ‖(Q_re Y)ᵀ.toEuclideanLin v‖ ^ 2) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hsub1.aemeasurable
      hQ.aemeasurable, hQ.map_eq, TauCeti.Probability.betaMeasure_map_one_sub]
  refine h1_sub.congr ?_
  refine ((ae_posDef_gram_stdGaussianMatrix hqn_le (HasLaw.id (μ := stdGaussianMatrix n q))).and
    (ae_qr_exists_unique (HasLaw.id (μ := stdGaussianMatrix n q)))).mono fun Y ⟨hYpos, hqr⟩ ↦ ?_
  obtain ⟨hQ_orth, _, _, _, hrec, _⟩ := hqr
  dsimp only [id_eq] at hYpos hQ_orth hrec ⊢
  have hAA := (isComplementarySketch_canonicalSketch hYpos).mul_transpose_eq_one_sub hYpos
  have hQre_orth : (Q_re Y).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext j₁ j₂
    simpa [Q_re, Matrix.mul_apply, Matrix.one_apply, c.injective.eq_iff] using
      congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hQ_orth) (c j₁)) (c j₂)
  have hQQ_proj : Q_re Y * (Q_re Y)ᵀ = Y * (Yᵀ * Y)⁻¹ * Yᵀ := by
    let R_sq : Matrix (Fin q) (Fin q) ℝ := (qrR Y).submatrix c id
    have hYeq : Y = Q_re Y * R_sq := by
      ext i j; simpa [Q_re, R_sq, Matrix.mul_apply] using (congr_fun (congr_fun hrec i) j).trans
        (Equiv.sum_comp c (fun l ↦ qrQ Y i l * qrR Y l j)).symm
    have hYtY : Yᵀ * Y = R_sqᵀ * R_sq := by rw [hYeq, hQre_orth.transpose_mul_self_mul]
    have hRdet : IsUnit R_sq.det := by
      rw [isUnit_iff_ne_zero]; intro h0
      have hd := hYpos.det_pos; rw [hYtY, Matrix.det_mul, h0, mul_zero] at hd; exact lt_irrefl 0 hd
    have hRinv : R_sq * R_sq⁻¹ = 1 := Matrix.mul_nonsing_inv R_sq hRdet
    have hinv_YtY : (Yᵀ * Y)⁻¹ = R_sq⁻¹ * (R_sq⁻¹)ᵀ := by
      rw [hYtY, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
    have hstep1 : Y * (Yᵀ * Y)⁻¹ * Yᵀ =
        (Q_re Y * R_sq) * (R_sq⁻¹ * (R_sq⁻¹)ᵀ) * (R_sqᵀ * (Q_re Y)ᵀ) := by
      conv_lhs => rw [hinv_YtY, hYeq, Matrix.transpose_mul]
    exact (calc Y * (Yᵀ * Y)⁻¹ * Yᵀ
        = (Q_re Y * R_sq) * (R_sq⁻¹ * (R_sq⁻¹)ᵀ) * (R_sqᵀ * (Q_re Y)ᵀ) := hstep1
      _ = Q_re Y * (R_sq * R_sq⁻¹) * (R_sq * R_sq⁻¹)ᵀ * (Q_re Y)ᵀ := by simp [Matrix.mul_assoc]
      _ = Q_re Y * (Q_re Y)ᵀ := by
            rw [hRinv, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one]).symm
  rw [norm_transpose_toEuclideanLin_sq (canonicalSketch Y) v, hAA, ← hQQ_proj,
    show ((1 : Matrix (Fin n) (Fin n) ℝ) - Q_re Y * (Q_re Y)ᵀ).toEuclideanLin v =
      v - (Q_re Y * (Q_re Y)ᵀ).toEuclideanLin v by ext i; simp,
    inner_sub_right, real_inner_self_eq_norm_sq, hv, one_pow,
    ← norm_transpose_toEuclideanLin_sq (Q_re Y) v]

private theorem measureReal_three_factor_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n z p : ℕ} (hz1 : 1 ≤ z) (hzn : z < n)
    {R B₁ B₂ : Ω → ℝ} {y : ℝ} (hy0 : 0 ≤ y)
    (hR : μ.real {ω | y ≤ |R ω - 1|} ≤ 2 * Real.exp (-(n : ℝ) * y ^ 2 / 8))
    (hB₁ : HasLaw B₁ (betaMeasure ((z : ℝ) / 2) (((n - z : ℕ) : ℝ) / 2)) μ)
    (hB₂_ae : ∀ᵐ ω ∂μ, 0 ≤ B₂ ω ∧ B₂ ω ≤ 1)
    (hB₂_tail : μ.real {ω | y / 3 ≤ |B₂ ω - ((n - p : ℕ) : ℝ) / (n : ℝ)|} ≤
      2 * Real.exp (-(n : ℝ) * y ^ 2 / 144)) :
    μ.real {ω | y ≤ |R ω * (B₁ ω * (1 - B₁ ω)) * B₂ ω -
      (z : ℝ) * ((n - z : ℕ) : ℝ) * ((n - p : ℕ) : ℝ) / (n : ℝ) ^ 3|} ≤
      6 * Real.exp (-(n : ℝ) * y ^ 2 / 144) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set α : ℝ := (z : ℝ) / (n : ℝ)
  set β : ℝ := ((n - p : ℕ) : ℝ) / (n : ℝ)
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hzn.le)
  have hκ : (z : ℝ) * ((n - z : ℕ) : ℝ) * ((n - p : ℕ) : ℝ) / (n : ℝ) ^ 3 = α * (1 - α) * β := by
    dsimp [α, β]; rw [Nat.cast_sub hzn.le]; field_simp [hn_pos.ne']
  have hB₁_ae : ∀ᵐ ω ∂μ, 0 ≤ B₁ ω ∧ B₁ ω ≤ 1 := by
    have hmem : ∀ᵐ x ∂μ.map B₁, x ∈ Icc (0 : ℝ) 1 :=
      hB₁.map_eq.symm ▸ ae_mem_Icc_betaMeasure ((z : ℝ) / 2) (((n - z : ℕ) : ℝ) / 2)
    exact (ae_map_iff hB₁.aemeasurable
      (show MeasurableSet {x : ℝ | x ∈ Icc (0 : ℝ) 1} from measurableSet_Icc)).mp hmem
  let E₁ : Set Ω := {ω | y ≤ |R ω - 1|}
  let E₂ : Set Ω := {ω | y / 3 ≤ |B₁ ω - α|}
  let E₃ : Set Ω := {ω | y / 3 ≤ |B₂ ω - β|}
  let N₀ : Set Ω := {ω | ¬ (0 ≤ B₁ ω ∧ B₁ ω ≤ 1 ∧ 0 ≤ B₂ ω ∧ B₂ ω ≤ 1)}
  have hN₀_zero : μ N₀ = 0 := by
    rw [← ae_iff]; exact (hB₁_ae.and hB₂_ae).mono fun _ ⟨h1, h2⟩ ↦ ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hsub : {ω | y ≤ |R ω * (B₁ ω * (1 - B₁ ω)) * B₂ ω -
      (z : ℝ) * ((n - z : ℕ) : ℝ) * ((n - p : ℕ) : ℝ) / (n : ℝ) ^ 3|} ⊆
      (E₁ ∪ E₂) ∪ (E₃ ∪ N₀) := by
    intro ω hω; by_contra hgood
    simp only [Set.mem_union, not_or] at hgood
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hgood
    have h1' : |R ω - 1| < y := lt_of_not_ge h1
    have h2' : |B₁ ω - α| < y / 3 := lt_of_not_ge h2
    have h3' : |B₂ ω - β| < y / 3 := lt_of_not_ge h3
    obtain ⟨hb10, hb11, hb20, hb21⟩ := not_not.mp h4
    have ht1 : |(R ω - 1) * (B₁ ω * (1 - B₁ ω) * B₂ ω)| ≤ y / 4 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hb10 (by linarith)) hb20)]
      have hq1 : B₁ ω * (1 - B₁ ω) ≤ 1 / 4 := by nlinarith [sq_nonneg (B₁ ω - 1 / 2)]
      have hprod1 : B₁ ω * (1 - B₁ ω) * B₂ ω ≤ 1 / 4 := by
        nlinarith [mul_nonneg hb10 (show 0 ≤ 1 - B₁ ω by linarith)]
      nlinarith [mul_le_mul h1'.le hprod1 (by positivity) hy0]
    have ht2 : |(B₁ ω * (1 - B₁ ω) - α * (1 - α)) * B₂ ω| ≤ y / 3 := by
      rw [abs_mul, abs_of_nonneg hb20,
        show B₁ ω * (1 - B₁ ω) - α * (1 - α) = (B₁ ω - α) * (1 - B₁ ω - α) by ring, abs_mul,
        mul_assoc]
      have hmid : |1 - B₁ ω - α| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hprod2 : |1 - B₁ ω - α| * B₂ ω ≤ 1 := by nlinarith [abs_nonneg (1 - B₁ ω - α)]
      have hle2 := mul_le_mul h2'.le hprod2 (by positivity) (by positivity)
      linarith
    have ht3 : |α * (1 - α) * (B₂ ω - β)| ≤ y / 12 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hα0 (by linarith))]
      have hq3 : α * (1 - α) ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2)]
      have hle3 := mul_le_mul hq3 h3'.le (abs_nonneg _) (by positivity)
      linarith
    have hypos : 0 < y := lt_of_le_of_lt (abs_nonneg _) h1'
    have hsplit : R ω * (B₁ ω * (1 - B₁ ω)) * B₂ ω - α * (1 - α) * β =
        (R ω - 1) * (B₁ ω * (1 - B₁ ω) * B₂ ω) + (B₁ ω * (1 - B₁ ω) - α * (1 - α)) * B₂ ω +
          α * (1 - α) * (B₂ ω - β) := by ring
    have hstrict : |R ω * (B₁ ω * (1 - B₁ ω)) * B₂ ω - α * (1 - α) * β| < y := by
      rw [hsplit]
      have htr1 := abs_add_le
        ((R ω - 1) * (B₁ ω * (1 - B₁ ω) * B₂ ω) + (B₁ ω * (1 - B₁ ω) - α * (1 - α)) * B₂ ω)
        (α * (1 - α) * (B₂ ω - β))
      have htr2 := abs_add_le
        ((R ω - 1) * (B₁ ω * (1 - B₁ ω) * B₂ ω))
        ((B₁ ω * (1 - B₁ ω) - α * (1 - α)) * B₂ ω)
      linarith
    exact not_lt_of_ge (hκ ▸ hω) hstrict
  have hE₁ : μ.real E₁ ≤ 2 * Real.exp (-(n : ℝ) * y ^ 2 / 144) :=
    hR.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y]))
      zero_le_two)
  have hE₂ : μ.real E₂ ≤ 2 * Real.exp (-(n : ℝ) * y ^ 2 / 144) := by
    have hz_pos : (0 : ℝ) < (z : ℝ) / 2 := by positivity
    have hnz_pos : (0 : ℝ) < ((n - z : ℕ) : ℝ) / 2 := by
      have : 1 ≤ n - z := by omega
      positivity
    have hab : (z : ℝ) / 2 + ((n - z : ℕ) : ℝ) / 2 = (n : ℝ) / 2 := by
      have : (z : ℝ) + ((n - z : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hzn.le
      linarith
    have hmean : ((z : ℝ) / 2) / ((z : ℝ) / 2 + ((n - z : ℕ) : ℝ) / 2) = α := by
      rw [hab]; dsimp [α]; field_simp [hn_pos.ne']
    have htail := hB₁.measureReal_abs_sub_mean_ge_le_of_betaMeasure hz_pos hnz_pos (t := y / 3)
      (by positivity)
    rw [hmean, hab] at htail
    exact htail.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])) zero_le_two)
  have hN : μ.real N₀ = 0 := by simp [Measure.real, hN₀_zero]
  refine (measureReal_mono hsub).trans (((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))).trans ?_)
  linarith [hE₁, hE₂, hB₂_tail, hN]

/-- One-vector quadratic-form concentration of `(4 n)⁻¹ W_z^\top W_z` around `κ₁ I_p`
(`cpreg.tex:906-914`). -/
theorem measureReal_abs_quadForm_sketchedDesign_gram_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n p z : ℕ} (hp : 1 ≤ p) (hpn : p < n) (hz1 : 1 ≤ z) (hzn : z < n)
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} (hX : HasLaw X (stdGaussianMatrix n p) μ)
    {u : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) {y : ℝ} (hy_lo : 6 / (n : ℝ) ≤ y)
    (hy1 : y ≤ 1) :
    μ.real {ω | y ≤ |⟪u, (((4 * (n : ℝ))⁻¹ •
      ((sketchedDesign (canonicalSketch (X ω)) (X ω) z)ᵀ *
        sketchedDesign (canonicalSketch (X ω)) (X ω) z)) -
      (((z : ℝ) * ((n - z : ℕ) : ℝ) * ((n - p : ℕ) : ℝ) / (n : ℝ) ^ 3) •
        (1 : Matrix (Fin p) (Fin p) ℝ))).toEuclideanLin u⟫_ℝ|} ≤
      8 * Real.exp (-(n : ℝ) * y ^ 2 / 144) := by
  classical
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hy0 : 0 ≤ y := le_trans (by positivity) hy_lo
  obtain ⟨V, hV⟩ := exists_orth_colZero hp hu
  let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, hp⟩ 1
  have hVV : V.1ᵀ * V.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using V.2.1
  have hVVt : V.1 * V.1ᵀ = 1 := by simpa [Matrix.star_eq_conjTranspose] using V.2.2
  let Y : Ω → Matrix (Fin n) (Fin p) ℝ := fun ω ↦ X ω * V.1
  have hY : HasLaw Y (stdGaussianMatrix n p) μ :=
    (measurePreserving_mul_right_stdGaussianMatrix (m := n) hVV).hasLaw.comp hX
  set κ₁ : ℝ := (z : ℝ) * ((n - z : ℕ) : ℝ) * ((n - p : ℕ) : ℝ) / (n : ℝ) ^ 3
  have hae_pos : ∀ᵐ ω ∂μ, ((Y ω)ᵀ * Y ω).PosDef := ae_posDef_gram_stdGaussianMatrix hpn.le hY
  let xCol : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 fun i ↦ Y ω i ⟨0, hp⟩
  let xTop : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ WithLp.toLp 2 fun i ↦ if i.val < z then xCol ω i else 0
  have hxCol_law : HasLaw xCol (stdGaussian (EuclideanSpace ℝ (Fin n))) μ := by
    have heq : xCol = fun ω ↦ (Y ω).toEuclideanLin e₀ := by
      funext ω; ext i; change Y ω i ⟨0, hp⟩ = (Y ω *ᵥ e₀.ofLp) i
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single ⟨0, hp⟩ (fun j _ hj ↦ by simp [e₀, hj])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [e₀]
    rw [heq]; exact hasLaw_toEuclideanLin_stdGaussianMatrix hY (by simp [e₀])
  let colMat : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin 1) ℝ :=
    fun v ↦ Matrix.of fun i _ ↦ v i
  let Ux : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (n - 1)) ℝ :=
    fun v ↦ canonicalSketch (colMat v)
  have hUx_meas : Measurable Ux := (measurable_canonicalSketch n 1).comp
    (Measurable.of_eval fun i ↦ Measurable.of_eval fun _ ↦
      (continuous_apply i).measurable.comp (PiLp.continuous_ofLp 2 _).measurable)
  let vx : Ω → EuclideanSpace ℝ (Fin (n - 1)) := fun ω ↦ (Ux (xCol ω))ᵀ.toEuclideanLin (xTop ω)
  let R : Ω → ℝ := fun ω ↦ ‖xCol ω‖ ^ 2 / (n : ℝ)
  let B₁ : Ω → ℝ := fun ω ↦ ‖xTop ω‖ ^ 2 / ‖xCol ω‖ ^ 2
  have hB₁_law : HasLaw B₁ (betaMeasure ((z : ℝ) / 2) (((n - z : ℕ) : ℝ) / 2)) μ := by
    refine (hasLaw_topRatio_stdGaussian hz1 hzn hxCol_law).congr (Filter.Eventually.of_forall
      fun ω ↦ ?_)
    dsimp only [B₁]; congr 1
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i.val < z <;> simp [xTop, hi]
  have hcol_pos : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → ((colMat v)ᵀ * colMat v).PosDef :=
    fun v hv0 ↦ by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial],
        fun w hw ↦ ?_⟩
      have hw0 : w 0 ≠ 0 := fun h0 ↦ hw (by ext j; fin_cases j; exact h0)
      have hnx : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
      have hval : star w ⬝ᵥ ((colMat v)ᵀ * colMat v) *ᵥ w = (w 0) ^ 2 * ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        simp only [colMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          star_trivial, sq]
        ring
      rw [hval]; positivity
  have hvx_sq : ∀ ω, xCol ω ≠ 0 → ‖vx ω‖ ^ 2 = ‖xCol ω‖ ^ 2 * (B₁ ω * (1 - B₁ ω)) := fun ω hx0 ↦ by
    have hpos1 := hcol_pos (xCol ω) hx0
    have hP := (isComplementarySketch_canonicalSketch hpos1).mul_transpose_eq_one_sub hpos1
    have hcol_gram : (colMat (xCol ω))ᵀ * colMat (xCol ω) =
        Matrix.of fun _ _ : Fin 1 ↦ ‖xCol ω‖ ^ 2 := by
      ext a b; fin_cases a; fin_cases b; rw [EuclideanSpace.norm_sq_eq]
      simp [colMat, Matrix.mul_apply, Real.norm_eq_abs, sq]
    have hnx0 : ‖xCol ω‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hx0)).ne'
    have hinv_gram : ((colMat (xCol ω))ᵀ * colMat (xCol ω))⁻¹ =
        Matrix.of fun _ _ : Fin 1 ↦ (‖xCol ω‖ ^ 2)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hcol_gram]; ext a b; fin_cases a; fin_cases b
      simp [Matrix.mul_apply, mul_inv_cancel₀ hnx0]
    have hinner_top : ∑ i : Fin n, xTop ω i * xCol ω i = ‖xTop ω‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.val < z <;> simp [xTop, hi, Real.norm_eq_abs, sq]
    have hproj_val : ⟪xTop ω, (colMat (xCol ω) * ((colMat (xCol ω))ᵀ * colMat (xCol ω))⁻¹ *
        (colMat (xCol ω))ᵀ).toEuclideanLin (xTop ω)⟫_ℝ = ‖xTop ω‖ ^ 4 / ‖xCol ω‖ ^ 2 := by
      let C₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (‖xCol ω‖ ^ 2)⁻¹
      rw [hinv_gram]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change ∑ i : Fin n, ((colMat (xCol ω) * C₁ *
        (colMat (xCol ω))ᵀ) *ᵥ (xTop ω).ofLp) i * (xTop ω) i = _
      have hent : ∀ i j : Fin n,
          (colMat (xCol ω) * C₁ * (colMat (xCol ω))ᵀ) i j =
            xCol ω i * (‖xCol ω‖ ^ 2)⁻¹ * xCol ω j := fun i j ↦ by
        simp [colMat, C₁, Matrix.mul_apply]
      calc ∑ i : Fin n, ((colMat (xCol ω) * C₁ *
            (colMat (xCol ω))ᵀ) *ᵥ (xTop ω).ofLp) i * (xTop ω) i
          = (‖xCol ω‖ ^ 2)⁻¹ * (∑ i : Fin n, xTop ω i * xCol ω i) ^ 2 := by
              simp_rw [Matrix.mulVec, dotProduct, hent, sq, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ‖xTop ω‖ ^ 4 / ‖xCol ω‖ ^ 2 := by rw [hinner_top, div_eq_inv_mul]; ring
    rw [show ‖vx ω‖ ^ 2 = ⟪xTop ω, (Ux (xCol ω) * (Ux (xCol ω))ᵀ).toEuclideanLin (xTop ω)⟫_ℝ from
      norm_transpose_toEuclideanLin_sq (Ux (xCol ω)) (xTop ω), hP,
      show ((1 : Matrix (Fin n) (Fin n) ℝ) - colMat (xCol ω) *
        ((colMat (xCol ω))ᵀ * colMat (xCol ω))⁻¹ * (colMat (xCol ω))ᵀ).toEuclideanLin (xTop ω) =
        xTop ω - (colMat (xCol ω) * ((colMat (xCol ω))ᵀ * colMat (xCol ω))⁻¹ *
          (colMat (xCol ω))ᵀ).toEuclideanLin (xTop ω) by ext i; simp,
      inner_sub_right, real_inner_self_eq_norm_sq, hproj_val]
    dsimp [B₁]; field_simp [hnx0]
  have hR_tail : μ.real {ω | y ≤ |R ω - 1|} ≤ 2 * Real.exp (-(n : ℝ) * y ^ 2 / 8) := by
    have hset : {ω | y ≤ |R ω - 1|} = {ω | (n : ℝ) * y ≤ |‖xCol ω‖ ^ 2 - (n : ℝ)|} := by
      ext ω; simp only [Set.mem_ofPred_eq, R]
      rw [show ‖xCol ω‖ ^ 2 / (n : ℝ) - 1 = (‖xCol ω‖ ^ 2 - (n : ℝ)) / (n : ℝ) by
        field_simp [hn_pos.ne'], abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos, mul_comm]
    rw [hset]
    exact measureReal_abs_norm_sq_sub_stdGaussian_ge_le (by omega) hxCol_law hy0 hy1
  have hXpos_and_proj : ∀ ω, ((Y ω)ᵀ * Y ω).PosDef →
      ((X ω)ᵀ * X ω).PosDef ∧
        canonicalSketch (X ω) * (canonicalSketch (X ω))ᵀ =
          canonicalSketch (Y ω) * (canonicalSketch (Y ω))ᵀ ∧
        (WithLp.toLp 2 fun i : Fin n ↦ if i.val < z then ((X ω).toEuclideanLin u) i else 0) =
          xTop ω ∧ xCol ω ≠ 0 := fun ω hYpos ↦ by
    have hVdet : IsUnit V.1.det := by
      have h := congrArg Matrix.det hVVt; rw [Matrix.det_mul, Matrix.det_one] at h
      exact IsUnit.of_mul_eq_one _ h
    have hXpos : ((X ω)ᵀ * X ω).PosDef := by
      have hrel : (X ω)ᵀ * X ω = V.1 * ((Y ω)ᵀ * Y ω) * V.1ᵀ := by
        dsimp [Y]; rw [Matrix.transpose_mul]
        calc (X ω)ᵀ * X ω = (V.1 * V.1ᵀ) * ((X ω)ᵀ * X ω) * (V.1 * V.1ᵀ) := by
              rw [hVVt, Matrix.one_mul, Matrix.mul_one]
          _ = V.1 * (V.1ᵀ * (X ω)ᵀ * (X ω * V.1)) * V.1ᵀ := by simp [Matrix.mul_assoc]
      rw [hrel]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hYpos.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit
          ((Matrix.isUnit_iff_isUnit_det _).mpr hVdet))
    have hP_eq : canonicalSketch (X ω) * (canonicalSketch (X ω))ᵀ =
        canonicalSketch (Y ω) * (canonicalSketch (Y ω))ᵀ := by
      rw [(isComplementarySketch_canonicalSketch hXpos).mul_transpose_eq_one_sub hXpos,
        (isComplementarySketch_canonicalSketch hYpos).mul_transpose_eq_one_sub hYpos]
      congr 1; dsimp [Y]
      have hYtY : (X ω * V.1)ᵀ * (X ω * V.1) = V.1ᵀ * ((X ω)ᵀ * X ω) * V.1 := by
        rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      rw [hYtY, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hVVt,
        Matrix.inv_eq_right_inv hVV]
      calc X ω * ((X ω)ᵀ * X ω)⁻¹ * (X ω)ᵀ
          = X ω * (V.1 * V.1ᵀ) * ((X ω)ᵀ * X ω)⁻¹ * (V.1 * V.1ᵀ) * (X ω)ᵀ := by
              rw [hVVt]; simp [Matrix.mul_assoc]
        _ = X ω * V.1 * (V.1ᵀ * (((X ω)ᵀ * X ω)⁻¹ * V.1)) * (X ω * V.1)ᵀ := by
              rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
    have hXu : (X ω).toEuclideanLin u = xCol ω := by
      rw [← hV]; ext i; change (X ω *ᵥ (V.1 *ᵥ e₀.ofLp)) i = Y ω i ⟨0, hp⟩
      rw [Matrix.mulVec_mulVec]; simp only [Y, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single ⟨0, hp⟩ (fun j _ hj ↦ by simp [e₀, hj])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp [e₀]
    have hx0 : xCol ω ≠ 0 := fun h0 ↦ by
      have hYe0 : (Y ω) *ᵥ e₀.ofLp = 0 := by
        ext i; change (Y ω *ᵥ e₀.ofLp) i = 0; simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single ⟨0, hp⟩ (fun j _ hj ↦ by simp [e₀, hj])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simpa [e₀] using congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) h0
      have he0_ne : e₀.ofLp ≠ 0 := fun he ↦ by
        have := congrFun he ⟨0, hp⟩; simp [e₀] at this
      have hpos_e0 := (Matrix.posDef_iff_dotProduct_mulVec.mp hYpos).2 he0_ne
      rw [← Matrix.mulVec_mulVec, hYe0, Matrix.mulVec_zero, dotProduct_zero] at hpos_e0
      exact lt_irrefl 0 hpos_e0
    exact ⟨hXpos, hP_eq, by ext i; simp [xTop, hXu], hx0⟩
  by_cases hp1 : p = 1
  · subst hp1
    have hmain := measureReal_three_factor_tail hz1 hzn hy0 hR_tail hB₁_law
      (B₂ := fun _ ↦ (1 : ℝ)) (Filter.Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
      (by
        have hlt : |(1 : ℝ) - ((n - 1 : ℕ) : ℝ) / (n : ℝ)| < y / 3 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_div, div_self hn_pos.ne',
            sub_sub_cancel, abs_of_pos (by positivity)]
          have hstep : 1 / (n : ℝ) < (6 / (n : ℝ)) / 3 := by
            field_simp [hn_pos.ne']; norm_num
          linarith
        have hemp : {ω : Ω | y / 3 ≤ |(1 : ℝ) - ((n - 1 : ℕ) : ℝ) / (n : ℝ)|} = ∅ := by
          ext ω; simp [not_le.mpr hlt]
        rw [hemp, measureReal_empty]; positivity)
    have hset_eq : ∀ᵐ ω ∂μ,
        (y ≤ |⟪u, (((4 * (n : ℝ))⁻¹ •
          ((sketchedDesign (canonicalSketch (X ω)) (X ω) z)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z)) - κ₁ • 1).toEuclideanLin u⟫_ℝ|) ↔
        (y ≤ |R ω * (B₁ ω * (1 - B₁ ω)) * 1 - κ₁|) := by
      refine hae_pos.mono fun ω hYpos ↦ ?_
      obtain ⟨hXpos, hP_eq, htop_eq, hx0⟩ := hXpos_and_proj ω hYpos
      have hY_eq_col : Y ω = colMat (xCol ω) := by ext i j; fin_cases j; rfl
      have hsame : ‖(canonicalSketch (X ω))ᵀ.toEuclideanLin (xTop ω)‖ ^ 2 = ‖vx ω‖ ^ 2 := by
        rw [norm_transpose_toEuclideanLin_sq, hP_eq, ← norm_transpose_toEuclideanLin_sq]
        simp [vx, Ux, hY_eq_col]
      have hlin : (((4 * (n : ℝ))⁻¹ •
          ((sketchedDesign (canonicalSketch (X ω)) (X ω) z)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z)) - κ₁ • 1).toEuclideanLin u =
          (4 * (n : ℝ))⁻¹ • ((sketchedDesign (canonicalSketch (X ω)) (X ω) z)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin u - κ₁ • u := by
        ext i; simp
      have hval : ⟪u, (((4 * (n : ℝ))⁻¹ •
          ((sketchedDesign (canonicalSketch (X ω)) (X ω) z)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z)) - κ₁ • 1).toEuclideanLin u⟫_ℝ =
          R ω * (B₁ ω * (1 - B₁ ω)) * 1 - κ₁ := by
        rw [hlin, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
          hu, one_pow, mul_one, quadForm_sketchedDesign_eq_four_mul
            (isComplementarySketch_canonicalSketch hXpos) z u, htop_eq, hsame, hvx_sq ω hx0]
        dsimp [R]; field_simp [hn_pos.ne']
      rw [hval]
    have hmeas_eq : μ.real {ω | y ≤ |⟪u, (((4 * (n : ℝ))⁻¹ •
          ((sketchedDesign (canonicalSketch (X ω)) (X ω) z)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z)) - κ₁ • 1).toEuclideanLin u⟫_ℝ|} =
        μ.real {ω | y ≤ |R ω * (B₁ ω * (1 - B₁ ω)) * 1 - κ₁|} := by
      simp only [Measure.real]; congr 1
      exact measure_congr (Filter.eventuallyEqSet_iff.mpr hset_eq)
    rw [hmeas_eq]
    exact hmain.trans (by nlinarith [Real.exp_pos (-(n : ℝ) * y ^ 2 / 144)])
  · set q : ℕ := p - 1
    have hq1 : 1 ≤ q := by omega
    have hqn1 : q < n - 1 := by omega
    let shiftIdx : Fin q → Fin p := fun j ↦ ⟨j.val + 1, by omega⟩
    let X' : Ω → Matrix (Fin n) (Fin q) ℝ := fun ω ↦ (Y ω).submatrix id shiftIdx
    let Y' : Ω → Matrix (Fin (n - 1)) (Fin q) ℝ := fun ω ↦ (Ux (xCol ω))ᵀ * X' ω
    let unitV : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) :=
      fun w ↦ if w = 0 then EuclideanSpace.single ⟨0, by omega⟩ 1 else ‖w‖⁻¹ • w
    let gB : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin q) ℝ → ℝ := fun p_xX ↦
      let w := (Ux p_xX.1)ᵀ.toEuclideanLin
        (WithLp.toLp 2 fun i ↦ if i.val < z then p_xX.1.ofLp i else 0)
      ‖(canonicalSketch ((Ux p_xX.1)ᵀ * p_xX.2))ᵀ.toEuclideanLin (unitV w)‖ ^ 2
    let B₂ : Ω → ℝ := fun ω ↦ gB (xCol ω, X' ω)
    have hpair_law : μ.map (fun ω ↦ (xCol ω, X' ω)) =
        (stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussianMatrix n q) := by
      have hsp := measurePreserving_splitRows_stdGaussianMatrix 1 q n
      let f_tr : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin q) ℝ :=
        fun M ↦ (WithLp.toLp 2 fun i ↦ M i ⟨0, hp⟩, M.submatrix id shiftIdx)
      have hf_meas : Measurable f_tr :=
        ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
          Matrix.measurable_apply (i := i) (j := ⟨0, hp⟩))).prodMk
          (measurable_submatrix_real id shiftIdx)
      change μ.map (f_tr ∘ Y) = _
      rw [← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hY.aemeasurable, hY.map_eq]
      let e_p : Fin (1 + q) ≃ Fin p := finCongr (by omega)
      have hcast_mp : MeasurePreserving (fun M : Matrix (Fin p) (Fin n) ℝ ↦ M.submatrix e_p id)
          (stdGaussianMatrix p n) (stdGaussianMatrix (1 + q) n) := by
        let Q : Matrix (Fin p) (Fin (1 + q)) ℝ := (1 : Matrix (Fin p) (Fin p) ℝ).submatrix id e_p
        have hQQ : Qᵀ * Q = 1 := by
          ext a b; simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
            id_eq, Matrix.one_apply]
          rw [Finset.sum_eq_single (e_p a) (fun x _ hx ↦ by simp [hx])
            (fun h ↦ False.elim (h (Finset.mem_univ _)))]
          simp [e_p.injective.eq_iff]
        convert measurePreserving_transpose_mul_stdGaussianMatrix (n := n) hQQ using 1
        funext M; ext i j; simp [Q, Matrix.mul_apply, Matrix.one_apply]
      let col0' : Matrix (Fin 1) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) :=
        fun M ↦ WithLp.toLp 2 fun i ↦ M 0 i
      have hcol0'_mp : MeasurePreserving col0' (stdGaussianMatrix 1 n)
          (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
        refine ⟨(WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
          Matrix.measurable_apply (i := 0) (j := i)), ?_⟩
        let f0 : Matrix (Fin n) (Fin 1) ℝ → EuclideanSpace ℝ (Fin n) :=
          fun M ↦ WithLp.toLp 2 fun i ↦ M i 0
        have hf0 : Measurable f0 := (WithLp.measurable_toLp 2 _).comp
          (measurable_pi_iff.mpr fun i ↦ Matrix.measurable_apply (i := i) (j := 0))
        let tr1 : Matrix (Fin 1) (Fin n) ℝ → Matrix (Fin n) (Fin 1) ℝ := Matrix.transpose
        have htr1 : Measurable tr1 := continuous_id.matrix_transpose.measurable
        change (stdGaussianMatrix 1 n).map (f0 ∘ tr1) = _
        rw [← Measure.map_map hf0 htr1, show (stdGaussianMatrix 1 n).map tr1 =
          stdGaussianMatrix n 1 from map_transpose_stdGaussianMatrix 1 n]
        simpa [f0, stdGaussianMatrix_def, Matrix.one_apply,
          show (WithLp.toLp 2 fun _ : Fin n ↦ (0 : ℝ)) = 0 from rfl,
          multivariateGaussian_zero_one] using map_col_matrixNormalMeasure 0
            (Matrix.PosSemidef.one (n := Fin n)) (Matrix.PosSemidef.one (n := Fin 1)) (0 : Fin 1)
      have htr_mp : MeasurePreserving (Matrix.transpose : Matrix (Fin n) (Fin p) ℝ → _)
          (stdGaussianMatrix n p) (stdGaussianMatrix p n) :=
        ⟨continuous_id.matrix_transpose.measurable, map_transpose_stdGaussianMatrix n p⟩
      have htr2_mp : MeasurePreserving (Matrix.transpose : Matrix (Fin q) (Fin n) ℝ → _)
          (stdGaussianMatrix q n) (stdGaussianMatrix n q) :=
        ⟨continuous_id.matrix_transpose.measurable, map_transpose_stdGaussianMatrix q n⟩
      convert ((hcol0'_mp.prod htr2_mp).comp (hsp.comp (hcast_mp.comp htr_mp))).map_eq using 2
      funext M; refine Prod.ext (by ext i; rfl) ?_
      ext i j; simp [f_tr, shiftIdx, e_p, Fin.natAdd]; congr 2; omega
    have hB₂_law : HasLaw B₂ (betaMeasure (((n - p : ℕ) : ℝ) / 2) ((q : ℝ) / 2)) μ := by
      have hunitV_meas : Measurable unitV :=
        Measurable.ite isClosed_singleton.measurableSet measurable_const
          ((measurable_inv.comp continuous_norm.measurable).smul measurable_id)
      have hgB_meas : Measurable gB := by
        have hY'_meas : Measurable
            (fun p_xX : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin q) ℝ ↦
              (Ux p_xX.1)ᵀ * p_xX.2) :=
          measurable_matrix_mul_real
            (continuous_id.matrix_transpose.measurable.comp (hUx_meas.comp measurable_fst))
            measurable_snd
        have hw_meas : Measurable
            (fun p_xX : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin q) ℝ ↦
              (Ux p_xX.1)ᵀ.toEuclideanLin
                (WithLp.toLp 2 fun i ↦ if i.val < z then p_xX.1.ofLp i else 0)) := by
          refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun k ↦ ?_)
          change Measurable fun p_xX : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin q) ℝ ↦
            ∑ i : Fin n, Ux p_xX.1 i k * (if i.val < z then p_xX.1.ofLp i else 0)
          refine Finset.measurable_sum _ fun i _ ↦
            ((Matrix.measurable_apply (i := i) (j := k)).comp (hUx_meas.comp measurable_fst)).mul ?_
          by_cases hi : i.val < z
          · simp only [hi, ↓reduceIte]
            exact (continuous_apply i).measurable.comp
              ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp measurable_fst)
          · simp only [hi, ↓reduceIte]; exact measurable_const
        have hcs_meas := (measurable_canonicalSketch (n - 1) q).comp hY'_meas
        have heq_gB : gB = fun p_xX ↦ ∑ k : Fin (n - 1 - q),
            (∑ i : Fin (n - 1), canonicalSketch ((Ux p_xX.1)ᵀ * p_xX.2) i k *
              unitV ((Ux p_xX.1)ᵀ.toEuclideanLin
                (WithLp.toLp 2 fun j ↦ if j.val < z then p_xX.1.ofLp j else 0)) i) ^ 2 := by
          funext p_xX; dsimp only [gB]; rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
        rw [heq_gB]
        exact Finset.measurable_sum _ fun k _ ↦ (continuous_pow 2).measurable.comp
          (Finset.measurable_sum _ fun i _ ↦
            ((Matrix.measurable_apply (i := i) (j := k)).comp hcs_meas).mul
              ((continuous_apply i).measurable.comp
                ((PiLp.continuous_ofLp 2 _).measurable.comp (hunitV_meas.comp hw_meas))))
      have hpair_aem : AEMeasurable (fun ω ↦ (xCol ω, X' ω)) μ :=
        hxCol_law.aemeasurable.prodMk
          ((measurable_submatrix_real id shiftIdx).comp_aemeasurable hY.aemeasurable)
      change HasLaw (gB ∘ fun ω ↦ (xCol ω, X' ω)) _ μ
      refine ⟨hgB_meas.comp_aemeasurable hpair_aem, ?_⟩
      rw [← AEMeasurable.map_map_of_aemeasurable hgB_meas.aemeasurable hpair_aem, hpair_law]
      ext s hs
      rw [Measure.map_apply hgB_meas hs, ← lintegral_indicator_one (hgB_meas hs),
        lintegral_prod _ (measurable_one.indicator (hgB_meas hs)).aemeasurable]
      have hae_x0 : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)), x ≠ 0 := by
        have hlaw_sq : (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x ↦ ‖x‖ ^ 2) =
            chiSquaredMeasure (n : ℝ) := by
          simp
        have hzero : chiSquaredMeasure (n : ℝ) {0} = 0 := chiSquaredMeasure_singleton hn_pos 0
        rw [← hlaw_sq, Measure.map_apply (by fun_prop) isClosed_singleton.measurableSet] at hzero
        rw [ae_iff]; exact measure_mono_null (fun x hx ↦ by simp [not_not.mp hx]) hzero
      have hslice : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)),
          (∫⁻ M, (gB ⁻¹' s).indicator 1 (x, M) ∂stdGaussianMatrix n q) =
            betaMeasure (((n - p : ℕ) : ℝ) / 2) ((q : ℝ) / 2) s :=
        hae_x0.mono fun x hx0 ↦ by
          have hUx_orth : (Ux x)ᵀ * Ux x = 1 :=
            Matrix.isOrthonormalCols_iff.mp
              (isComplementarySketch_iff.mp (isComplementarySketch_canonicalSketch
                (hcol_pos x hx0))).1
          have hmp := measurePreserving_transpose_mul_stdGaussianMatrix (n := q) hUx_orth
          let w := (Ux x)ᵀ.toEuclideanLin (WithLp.toLp 2 fun i ↦ if i.val < z then x.ofLp i else 0)
          have hunit_w : ‖unitV w‖ = 1 := by
            dsimp [unitV]; split_ifs with hw0
            · simp
            · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
              rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwn, inv_mul_cancel₀ hwn.ne']
          have hlaw_w := hasLaw_complProj_norm_sq_beta (n := n - 1) (q := q) hq1 hqn1 hunit_w
          have hfn_w : Measurable (fun Y₀ : Matrix (Fin (n - 1)) (Fin q) ℝ ↦
              ‖(canonicalSketch Y₀)ᵀ.toEuclideanLin (unitV w)‖ ^ 2) := by
            have heq : (fun Y₀ : Matrix (Fin (n - 1)) (Fin q) ℝ ↦
                ‖(canonicalSketch Y₀)ᵀ.toEuclideanLin (unitV w)‖ ^ 2) =
                fun Y₀ ↦ ∑ k : Fin (n - 1 - q),
                  (∑ i : Fin (n - 1), canonicalSketch Y₀ i k * unitV w i) ^ 2 := by
              funext Y₀; rw [EuclideanSpace.norm_sq_eq]
              exact Finset.sum_congr rfl fun _ _ ↦ by
                simp [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
            rw [heq]; exact Finset.measurable_sum _ fun k _ ↦ (continuous_pow 2).measurable.comp
              (Finset.measurable_sum _ fun i _ ↦ ((Matrix.measurable_apply (i := i) (j := k)).comp
                (measurable_canonicalSketch (n - 1) q)).mul measurable_const)
          change ∫⁻ M, (((fun Y₀ ↦ ‖(canonicalSketch Y₀)ᵀ.toEuclideanLin (unitV w)‖ ^ 2) ∘
            fun M ↦ (Ux x)ᵀ * M) ⁻¹' s).indicator 1 M ∂stdGaussianMatrix n q = _
          rw [lintegral_indicator_one ((hfn_w.comp hmp.measurable) hs), Set.preimage_comp,
            ← Measure.map_apply hmp.measurable (hfn_w hs), hmp.map_eq,
            ← Measure.map_apply hfn_w hs, hlaw_w.map_eq, show n - 1 - q = n - p by omega]
      rw [lintegral_congr_ae hslice]; simp
    have hB₂_ae : ∀ᵐ ω ∂μ, 0 ≤ B₂ ω ∧ B₂ ω ≤ 1 := by
      have hmem : ∀ᵐ x ∂μ.map B₂, x ∈ Icc (0 : ℝ) 1 :=
        hB₂_law.map_eq.symm ▸ ae_mem_Icc_betaMeasure (((n - p : ℕ) : ℝ) / 2) ((q : ℝ) / 2)
      exact (ae_map_iff hB₂_law.aemeasurable
        (show MeasurableSet {x : ℝ | x ∈ Icc (0 : ℝ) 1} from measurableSet_Icc)).mp hmem
    have hB₂_tail : μ.real {ω | y / 3 ≤ |B₂ ω - ((n - p : ℕ) : ℝ) / (n : ℝ)|} ≤
        2 * Real.exp (-(n : ℝ) * y ^ 2 / 144) := by
      have ha : (0 : ℝ) < ((n - p : ℕ) : ℝ) / 2 := by
        have : 1 ≤ n - p := by omega
        positivity
      have hb : (0 : ℝ) < (q : ℝ) / 2 := by positivity
      have hab : ((n - p : ℕ) : ℝ) / 2 + (q : ℝ) / 2 = ((n : ℝ) - 1) / 2 := by
        have h1 : ((n - p : ℕ) : ℝ) = (n : ℝ) - (p : ℝ) := Nat.cast_sub hpn.le
        have h2 : (q : ℝ) = (p : ℝ) - 1 := by dsimp only [q]; rw [Nat.cast_sub hp, Nat.cast_one]
        linarith
      have hmean_diff : |(((n - p : ℕ) : ℝ) / 2) / (((n - p : ℕ) : ℝ) / 2 + (q : ℝ) / 2) -
          ((n - p : ℕ) : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
        rw [hab]
        have hn1_pos : 0 < (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
          linarith
        rw [show (((n - p : ℕ) : ℝ) / 2) / (((n : ℝ) - 1) / 2) - ((n - p : ℕ) : ℝ) / (n : ℝ) =
            ((n - p : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) by
              field_simp [hn_pos.ne', hn1_pos.ne']; ring,
          abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hn_pos]
        have : ((n - p : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
          rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ n)]
          exact_mod_cast (by omega : n - p ≤ n - 1)
        nlinarith
      have h1n_le : 1 / (n : ℝ) ≤ y / 6 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        have := (div_le_iff₀ hn_pos).mp hy_lo
        linarith
      have hsub_m : {ω | y / 3 ≤ |B₂ ω - ((n - p : ℕ) : ℝ) / (n : ℝ)|} ⊆
          {ω | y / 6 ≤ |B₂ ω - (((n - p : ℕ) : ℝ) / 2) /
            (((n - p : ℕ) : ℝ) / 2 + (q : ℝ) / 2)|} := fun ω hω ↦ by
        change y / 6 ≤ _
        have htri := abs_sub_le (B₂ ω)
          ((((n - p : ℕ) : ℝ) / 2) / (((n - p : ℕ) : ℝ) / 2 + (q : ℝ) / 2))
          (((n - p : ℕ) : ℝ) / (n : ℝ))
        linarith [show y / 3 ≤ |B₂ ω - ((n - p : ℕ) : ℝ) / (n : ℝ)| from hω]
      have htail := hB₂_law.measureReal_abs_sub_mean_ge_le_of_betaMeasure ha hb (t := y / 6)
        (by positivity)
      rw [hab] at hsub_m htail
      exact (measureReal_mono hsub_m (measure_ne_top μ _)).trans (htail.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])) zero_le_two))
    have hmain := measureReal_three_factor_tail hz1 hzn hy0 hR_tail hB₁_law hB₂_ae hB₂_tail
    have hset_eq : ∀ᵐ ω ∂μ,
        (y ≤ |⟪u, (((4 * (n : ℝ))⁻¹ •
          ((sketchedDesign (canonicalSketch (X ω)) (X ω) z)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z)) - κ₁ • 1).toEuclideanLin u⟫_ℝ|) ↔
        (y ≤ |R ω * (B₁ ω * (1 - B₁ ω)) * B₂ ω - κ₁|) := by
      refine hae_pos.mono fun ω hYpos ↦ ?_
      obtain ⟨hXpos, hP_eq, htop_eq, hx0⟩ := hXpos_and_proj ω hYpos
      have hUx_comp := isComplementarySketch_canonicalSketch (hcol_pos (xCol ω) hx0)
      have hUx_orth : (Ux (xCol ω)).IsOrthonormalCols := (isComplementarySketch_iff.mp hUx_comp).1
      have hUx_zero : (Ux (xCol ω))ᵀ * colMat (xCol ω) = 0 :=
        (isComplementarySketch_iff.mp hUx_comp).2
      have hY'_pos : ((Y' ω)ᵀ * Y' ω).PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial],
          fun w hw ↦ ?_⟩
        have hP1 := hUx_comp.mul_transpose_eq_one_sub (hcol_pos (xCol ω) hx0)
        have hcol_gram : (colMat (xCol ω))ᵀ * colMat (xCol ω) =
            Matrix.of fun _ _ : Fin 1 ↦ ‖xCol ω‖ ^ 2 := by
          ext a b; fin_cases a; fin_cases b; rw [EuclideanSpace.norm_sq_eq]
          simp [colMat, Matrix.mul_apply, Real.norm_eq_abs, sq]
        have hnx0 : ‖xCol ω‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hx0)).ne'
        have hinv1 : ((colMat (xCol ω))ᵀ * colMat (xCol ω))⁻¹ =
            Matrix.of fun _ _ : Fin 1 ↦ (‖xCol ω‖ ^ 2)⁻¹ := by
          refine Matrix.inv_eq_right_inv ?_
          rw [hcol_gram]; ext a b; fin_cases a; fin_cases b
          simp [Matrix.mul_apply, mul_inv_cancel₀ hnx0]
        by_contra hnp
        have hY'w0 : Y' ω *ᵥ w = 0 := by
          have hle0 : dotProduct w (((Y' ω)ᵀ * Y' ω) *ᵥ w) ≤ 0 := by simpa using not_lt.mp hnp
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hle0
          have hsum0 : ∑ i : Fin (n - 1), (Y' ω *ᵥ w) i ^ 2 = 0 :=
            le_antisymm (by simpa [dotProduct, sq] using hle0)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          ext i; exact sq_eq_zero_iff.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i
              (Finset.mem_univ i))
        have hX'w : Ux (xCol ω) *ᵥ (Y' ω *ᵥ w) = 0 := by rw [hY'w0, Matrix.mulVec_zero]
        dsimp only [Y'] at hX'w
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hP1, Matrix.sub_mul, Matrix.one_mul] at hX'w
        let α_c : ℝ := ((‖xCol ω‖ ^ 2)⁻¹ * ∑ i : Fin n, xCol ω i * (X' ω *ᵥ w) i)
        have hX'w_col : X' ω *ᵥ w = α_c • fun i ↦ xCol ω i := by
          have hsub0 : X' ω *ᵥ w -
              (colMat (xCol ω) * ((colMat (xCol ω))ᵀ * colMat (xCol ω))⁻¹ *
                (colMat (xCol ω))ᵀ * X' ω) *ᵥ w = 0 := by rwa [Matrix.sub_mulVec] at hX'w
          rw [sub_eq_zero.mp hsub0, hinv1]; ext i
          simp only [α_c, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.mul_apply,
            Matrix.of_apply, Matrix.transpose_apply, colMat, Fintype.sum_unique]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        let v_full : Fin p → ℝ := fun j ↦
          if hj : j.val = 0 then -α_c else w ⟨j.val - 1, by omega⟩
        have hv_ne : v_full ≠ 0 := fun hv0 ↦ hw (by
          ext j; simpa [v_full, Nat.succ_ne_zero] using congrFun hv0 ⟨j.val + 1, by omega⟩)
        have hYv0 : Y ω *ᵥ v_full = 0 := by
          ext i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin p ↦ j.val = 0)]
          have hs0 : ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val = 0), Y ω i j * v_full j =
              -(α_c * xCol ω i) := by
            rw [Finset.sum_eq_single ⟨0, hp⟩
              (fun j hj hne ↦ False.elim (hne (Fin.ext (Finset.mem_filter.mp hj).2)))
              (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)))]
            simp [v_full, xCol]; ring
          have hs1 : ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ ¬ j.val = 0), Y ω i j * v_full j =
              (X' ω *ᵥ w) i := by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_bij (fun j hj ↦ ⟨j.val - 1, by
                have := (Finset.mem_filter.mp hj).2; omega⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun j₁ hj₁ j₂ hj₂ heq ↦ by
                have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
                have hv : j₁.val - 1 = j₂.val - 1 := by simpa [Fin.ext_iff] using heq
                ext; omega)
              (fun l _ ↦ ⟨⟨l.val + 1, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_ne_zero _⟩, by ext; simp⟩)
              (fun j hj ↦ by
                have hnz := (Finset.mem_filter.mp hj).2
                have hidx : shiftIdx ⟨j.val - 1, by omega⟩ = j := by ext; dsimp [shiftIdx]; omega
                simp [v_full, hnz, X', hidx])
          rw [hs0, hs1, congrFun hX'w_col i]; simp
        have hpos_v := (Matrix.posDef_iff_dotProduct_mulVec.mp hYpos).2 hv_ne
        rw [← Matrix.mulVec_mulVec, hYv0, Matrix.mulVec_zero, dotProduct_zero] at hpos_v
        exact lt_irrefl 0 hpos_v
      let A₂ : Matrix (Fin (n - 1)) (Fin (n - 1 - q)) ℝ := canonicalSketch (Y' ω)
      have hA₂_comp := isComplementarySketch_canonicalSketch hY'_pos
      have hsub_idx : n - 1 - q = n - p := by omega
      let A_prod : Matrix (Fin n) (Fin (n - p)) ℝ :=
        (Ux (xCol ω) * A₂).submatrix id (finCongr hsub_idx.symm)
      have hA_prod_comp : IsComplementarySketch (Y ω) A_prod := by
        rw [isComplementarySketch_iff]
        have h1_orth : (Ux (xCol ω) * A₂).IsOrthonormalCols := by
          rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc (Ux (xCol ω))ᵀ, Matrix.isOrthonormalCols_iff.mp hUx_orth,
            Matrix.one_mul,
            Matrix.isOrthonormalCols_iff.mp (isComplementarySketch_iff.mp hA₂_comp).1]
        refine ⟨by
          rw [Matrix.isOrthonormalCols_iff]; ext a b
          simpa [A_prod, Matrix.mul_apply, Matrix.one_apply] using
            congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp h1_orth)
              (finCongr hsub_idx.symm a)) (finCongr hsub_idx.symm b), ?_⟩
        have hmul0 : (Ux (xCol ω) * A₂)ᵀ * Y ω = 0 := by
          ext k j; rw [Matrix.transpose_mul, Matrix.mul_assoc]
          by_cases hj0 : j.val = 0
          · have hj_eq : j = ⟨0, hp⟩ := Fin.ext hj0
            subst hj_eq
            have hcol0 : ∀ l : Fin (n - 1), ((Ux (xCol ω))ᵀ * Y ω) l ⟨0, hp⟩ = 0 := fun l ↦ by
              simpa [colMat, xCol, Matrix.mul_apply] using congr_fun (congr_fun hUx_zero l) 0
            simp [Matrix.mul_apply, hcol0]
          · let j' : Fin q := ⟨j.val - 1, by omega⟩
            have hj_eq : j = shiftIdx j' := by ext; dsimp [shiftIdx, j']; omega
            have hcol_j : ∀ l : Fin (n - 1), ((Ux (xCol ω))ᵀ * Y ω) l j = Y' ω l j' := fun l ↦ by
              simp [Y', X', hj_eq, Matrix.mul_apply]
            have hA20 := congr_fun (congr_fun (isComplementarySketch_iff.mp hA₂_comp).2 k) j'
            simpa [Matrix.mul_apply, hcol_j] using hA20
        ext k j; simpa [A_prod, Matrix.mul_apply] using
          congr_fun (congr_fun hmul0 (finCongr hsub_idx.symm k)) j
      have hP_prod : A_prod * A_prodᵀ = Ux (xCol ω) * A₂ * (Ux (xCol ω) * A₂)ᵀ := by
        ext i₁ i₂; simp only [A_prod, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.submatrix_apply, id_eq]
        exact Equiv.sum_comp (finCongr hsub_idx.symm)
          fun k ↦ (Ux (xCol ω) * A₂) i₁ k * (Ux (xCol ω) * A₂) i₂ k
      have hnorm_prod : ‖(canonicalSketch (X ω))ᵀ.toEuclideanLin (xTop ω)‖ ^ 2 =
          ‖vx ω‖ ^ 2 * B₂ ω := by
        rw [norm_transpose_toEuclideanLin_sq, hP_eq,
          (isComplementarySketch_canonicalSketch hYpos).mul_transpose_eq_one_sub hYpos,
          ← hA_prod_comp.mul_transpose_eq_one_sub hYpos, hP_prod,
          ← norm_transpose_toEuclideanLin_sq (Ux (xCol ω) * A₂) (xTop ω)]
        have hAt_vx : (Ux (xCol ω) * A₂)ᵀ.toEuclideanLin (xTop ω) = A₂ᵀ.toEuclideanLin (vx ω) := by
          ext k; rw [Matrix.transpose_mul]
          exact (congrFun (Matrix.mulVec_mulVec (xTop ω).ofLp A₂ᵀ (Ux (xCol ω))ᵀ) k).symm
        rw [hAt_vx]
        by_cases hvx0 : vx ω = 0
        · simp [hvx0]
        · have hvxn : 0 < ‖vx ω‖ := norm_pos_iff.mpr hvx0
          have hscale : vx ω = ‖vx ω‖ • unitV (vx ω) := by
            simp only [unitV, hvx0, ↓reduceIte, smul_smul, mul_inv_cancel₀ hvxn.ne', one_smul]
          conv_lhs => rw [hscale, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hvxn, mul_pow]
      have hlin : (((4 * (n : ℝ))⁻¹ •
          ((sketchedDesign (canonicalSketch (X ω)) (X ω) z)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z)) - κ₁ • 1).toEuclideanLin u =
          (4 * (n : ℝ))⁻¹ • ((sketchedDesign (canonicalSketch (X ω)) (X ω) z)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin u - κ₁ • u := by
        ext i; simp
      have hval : ⟪u, (((4 * (n : ℝ))⁻¹ •
          ((sketchedDesign (canonicalSketch (X ω)) (X ω) z)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z)) - κ₁ • 1).toEuclideanLin u⟫_ℝ =
          R ω * (B₁ ω * (1 - B₁ ω)) * B₂ ω - κ₁ := by
        rw [hlin, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
          hu, one_pow, mul_one, quadForm_sketchedDesign_eq_four_mul
            (isComplementarySketch_canonicalSketch hXpos) z u, htop_eq, hnorm_prod, hvx_sq ω hx0]
        dsimp [R]; field_simp [hn_pos.ne']
      rw [hval]
    have hmeas_eq : μ.real {ω | y ≤ |⟪u, (((4 * (n : ℝ))⁻¹ •
          ((sketchedDesign (canonicalSketch (X ω)) (X ω) z)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z)) - κ₁ • 1).toEuclideanLin u⟫_ℝ|} =
        μ.real {ω | y ≤ |R ω * (B₁ ω * (1 - B₁ ω)) * B₂ ω - κ₁|} := by
      simp only [Measure.real]; congr 1
      exact measure_congr (Filter.eventuallyEqSet_iff.mpr hset_eq)
    rw [hmeas_eq]
    exact hmain.trans (by nlinarith [Real.exp_pos (-(n : ℝ) * y ^ 2 / 144)])

/-- Polarized `ℓ`-sparse bilinear concentration of `(4 n)⁻¹ W_z^\top W_z - κ₁ I_p` uniformly over
`u ∈ sparseUnitBall p ℓ` against any deterministic unit vector `v ∈ ℝ^p` (`cpreg.tex:908-914`). -/
theorem measureReal_sup_sparseUnitBall_sketchedDesign_gram_bilinear_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z ℓ : ℕ}
    (hp : 1 ≤ p) (hpn : p < n) (hz1 : 1 ≤ z) (hzn : z < n) (hℓ1 : 1 ≤ ℓ) (hℓp : ℓ ≤ p)
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} (hX : HasLaw X (stdGaussianMatrix n p) μ)
    {v : EuclideanSpace ℝ (Fin p)} (hv : ‖v‖ = 1) {y : ℝ} (hy_lo : 6 / (n : ℝ) ≤ y)
    (hy1 : y ≤ 1) :
    μ.real {ω | ∃ u ∈ sparseUnitBall p ℓ,
      2 * y ≤ |⟪u, (((4 * (n : ℝ))⁻¹ •
        ((sketchedDesign (canonicalSketch (X ω)) (X ω) z)ᵀ *
          sketchedDesign (canonicalSketch (X ω)) (X ω) z)) -
        (((z : ℝ) * ((n - z : ℕ) : ℝ) * ((n - p : ℕ) : ℝ) / (n : ℝ) ^ 3) •
          (1 : Matrix (Fin p) (Fin p) ℝ))).toEuclideanLin v⟫_ℝ|} ≤
      16 * (5 * Real.exp 1 * (p : ℝ) / (ℓ : ℝ)) ^ ℓ * Real.exp (-(n : ℝ) * y ^ 2 / 144) := by
  classical
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hy_pos : 0 < y := lt_of_lt_of_le (by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity) hy_lo
  obtain ⟨N, hN_sub, hN_card, _, _, hN_abs⟩ :=
    exists_sparseUnitBall_net hℓ1 hℓp (ε := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 + 2 / (1 / 2 : ℝ)) = 5 by norm_num] at hN_card
  let D : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω ↦
    (4 * (n : ℝ))⁻¹ • ((sketchedDesign (canonicalSketch (X ω)) (X ω) z)ᵀ *
      sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
      (((z : ℝ) * ((n - z : ℕ) : ℝ) * ((n - p : ℕ) : ℝ) / (n : ℝ) ^ 3) •
        (1 : Matrix (Fin p) (Fin p) ℝ))
  have hD_sym : ∀ ω, (D ω)ᵀ = D ω := fun ω ↦ by simp [D]
  let normU : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun w ↦ if w = 0 then v else ‖w‖⁻¹ • w
  have hnormU : ∀ w : EuclideanSpace ℝ (Fin p), ‖normU w‖ = 1 ∧
      ∀ M : Matrix (Fin p) (Fin p) ℝ,
        ⟪w, M.toEuclideanLin w⟫_ℝ = ‖w‖ ^ 2 * ⟪normU w, M.toEuclideanLin (normU w)⟫_ℝ :=
    fun w ↦ by
      dsimp only [normU]; split_ifs with h0
      · exact ⟨hv, fun M ↦ by simp [h0]⟩
      · have hn0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr h0
        refine ⟨by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn0],
          fun M ↦ ?_⟩
        rw [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
        field_simp [hn0]
  have hpt_bilin : ∀ u ∈ N,
      μ.real {ω | y ≤ |⟪u, (D ω).toEuclideanLin v⟫_ℝ|} ≤
        16 * Real.exp (-(n : ℝ) * y ^ 2 / 144) := fun u huN ↦ by
    by_cases hu0 : u = 0
    · subst hu0
      have hemp : {ω : Ω | y ≤ |⟪(0 : EuclideanSpace ℝ (Fin p)), (D ω).toEuclideanLin v⟫_ℝ|} =
          ∅ := by ext ω; simp [not_le.mpr hy_pos]
      rw [hemp, measureReal_empty]; positivity
    · have hun_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hun_le1 : ‖u‖ ≤ 1 := (mem_sparseUnitBall_iff.mp (hN_sub (Finset.mem_coe.mpr huN))).1
      let u₀ : EuclideanSpace ℝ (Fin p) := normU u
      let w_p := normU (u₀ + v)
      let w_m := normU (u₀ - v)
      have hpara : ‖u₀ + v‖ ^ 2 + ‖u₀ - v‖ ^ 2 = 4 := by
        have h := parallelogram_law_with_norm ℝ u₀ v; nlinarith [(hnormU u).1, hv]
      have hsub_u : {ω | y ≤ |⟪u, (D ω).toEuclideanLin v⟫_ℝ|} ⊆
          {ω | y ≤ |⟪w_p, (D ω).toEuclideanLin w_p⟫_ℝ|} ∪
            {ω | y ≤ |⟪w_m, (D ω).toEuclideanLin w_m⟫_ℝ|} := fun ω hω ↦ by
        have hu_le_u0 : |⟪u, (D ω).toEuclideanLin v⟫_ℝ| ≤ |⟪u₀, (D ω).toEuclideanLin v⟫_ℝ| := by
          have heq : u = ‖u‖ • u₀ := by
            simp only [u₀, normU, hu0, ↓reduceIte, smul_smul, mul_inv_cancel₀ hun_pos.ne',
              one_smul]
          conv_lhs => rw [heq, real_inner_smul_left, abs_mul, abs_of_pos hun_pos]
          exact mul_le_of_le_one_left (abs_nonneg _) hun_le1
        have hy_u0 : y ≤ |⟪u₀, (D ω).toEuclideanLin v⟫_ℝ| := le_trans hω hu_le_u0
        have hlin_sym : ⟪v, (D ω).toEuclideanLin u₀⟫_ℝ = ⟪u₀, (D ω).toEuclideanLin v⟫_ℝ := by
          have hconj : (D ω)ᴴ = D ω := by
            rw [Matrix.conjTranspose_eq_transpose_of_trivial, hD_sym ω]
          rw [real_inner_comm, ← LinearMap.adjoint_inner_left,
            ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj]
        have hpol : ⟪u₀ + v, (D ω).toEuclideanLin (u₀ + v)⟫_ℝ -
            ⟪u₀ - v, (D ω).toEuclideanLin (u₀ - v)⟫_ℝ = 4 * ⟪u₀, (D ω).toEuclideanLin v⟫_ℝ := by
          simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
            inner_sub_right, hlin_sym]; ring
        let qp := |⟪w_p, (D ω).toEuclideanLin w_p⟫_ℝ|
        let qm := |⟪w_m, (D ω).toEuclideanLin w_m⟫_ℝ|
        have h4 : 4 * y ≤ 4 * max qp qm := by
          calc 4 * y ≤ 4 * |⟪u₀, (D ω).toEuclideanLin v⟫_ℝ| := by linarith
            _ = |‖u₀ + v‖ ^ 2 * ⟪w_p, (D ω).toEuclideanLin w_p⟫_ℝ -
                  ‖u₀ - v‖ ^ 2 * ⟪w_m, (D ω).toEuclideanLin w_m⟫_ℝ| := by
                rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul, ← hpol,
                  (hnormU (u₀ + v)).2 (D ω), (hnormU (u₀ - v)).2 (D ω)]
            _ ≤ ‖u₀ + v‖ ^ 2 * qp + ‖u₀ - v‖ ^ 2 * qm := by
                refine (abs_sub _ _).trans_eq ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖u₀ + v‖),
                  abs_of_nonneg (sq_nonneg ‖u₀ - v‖)]
            _ ≤ 4 * max qp qm := by
                rw [← hpara, add_mul]
                exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
                  (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
        have hymax : y ≤ max qp qm := by linarith
        exact le_max_iff.mp hymax
      have hp_tail := measureReal_abs_quadForm_sketchedDesign_gram_sub_ge_le hp hpn hz1 hzn hX
        (hnormU (u₀ + v)).1 hy_lo hy1
      have hm_tail := measureReal_abs_quadForm_sketchedDesign_gram_sub_ge_le hp hpn hz1 hzn hX
        (hnormU (u₀ - v)).1 hy_lo hy1
      exact (measureReal_mono hsub_u (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans
        (by linarith [hp_tail, hm_tail]))
  have hsub_net : {ω | ∃ u ∈ sparseUnitBall p ℓ, 2 * y ≤ |⟪u, (D ω).toEuclideanLin v⟫_ℝ|} ⊆
      ⋃ u ∈ N, {ω | y ≤ |⟪u, (D ω).toEuclideanLin v⟫_ℝ|} := fun ω ⟨u₀, hu₀_mem, hu₀_ge⟩ ↦ by
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hsup_net : (⨆ u ∈ (↑N : Set (EuclideanSpace ℝ (Fin p))), |⟪u, (D ω).toEuclideanLin v⟫_ℝ|) <
        y := by
      by_cases hN_emp : N = ∅
      · subst hN_emp; simp [hy_pos]
      · have hN_ne : N.Nonempty := Finset.nonempty_iff_ne_empty.mpr hN_emp
        obtain ⟨u₁, hu₁N, hu₁_eq⟩ :=
          Finset.exists_mem_eq_sup' hN_ne fun u ↦ |⟪u, (D ω).toEuclideanLin v⟫_ℝ|
        have hci : (⨆ u ∈ (↑N : Set (EuclideanSpace ℝ (Fin p))),
            |⟪u, (D ω).toEuclideanLin v⟫_ℝ|) ≤ N.sup' hN_ne
              (fun u ↦ |⟪u, (D ω).toEuclideanLin v⟫_ℝ|) := by
          refine ciSup_le fun u ↦ ?_
          by_cases hu : u ∈ (↑N : Set (EuclideanSpace ℝ (Fin p)))
          · simp only [ciSup_pos hu]
            exact Finset.le_sup' (f := fun w ↦ |⟪w, (D ω).toEuclideanLin v⟫_ℝ|)
              (Finset.mem_coe.mp hu)
          · simp only [ciSup_neg hu, Real.sSup_empty]
            exact hu₁_eq.symm ▸ abs_nonneg _
        exact lt_of_le_of_lt hci (hu₁_eq.symm ▸ hnot u₁ hu₁N)
    have hu₀_le : |⟪u₀, (D ω).toEuclideanLin v⟫_ℝ| ≤
        ⨆ u ∈ sparseUnitBall p ℓ, |⟪u, (D ω).toEuclideanLin v⟫_ℝ| := by
      have hub : BddAbove (Set.range fun u : EuclideanSpace ℝ (Fin p) ↦
          ⨆ (_ : u ∈ sparseUnitBall p ℓ), |⟪u, (D ω).toEuclideanLin v⟫_ℝ|) := by
        refine ⟨‖(D ω).toEuclideanLin v‖, ?_⟩
        rintro _ ⟨u, rfl⟩
        dsimp only
        by_cases hu : u ∈ sparseUnitBall p ℓ
        · simp only [ciSup_pos hu]
          exact (abs_real_inner_le_norm u _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (mem_sparseUnitBall_iff.mp hu).1)
        · simp only [ciSup_neg hu, Real.sSup_empty]; exact norm_nonneg _
      have heq_u₀ : (⨆ (_ : u₀ ∈ sparseUnitBall p ℓ), |⟪u₀, (D ω).toEuclideanLin v⟫_ℝ|) =
          |⟪u₀, (D ω).toEuclideanLin v⟫_ℝ| := by simp only [ciSup_pos hu₀_mem]
      exact heq_u₀.symm.trans_le (le_ciSup hub u₀)
    have hdisc := hN_abs (D ω) v
    rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hdisc
    linarith
  calc μ.real {ω | ∃ u ∈ sparseUnitBall p ℓ, 2 * y ≤ |⟪u, (D ω).toEuclideanLin v⟫_ℝ|}
      ≤ ∑ u ∈ N, μ.real {ω | y ≤ |⟪u, (D ω).toEuclideanLin v⟫_ℝ|} :=
        (measureReal_mono hsub_net (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le N _)
    _ ≤ (N.card : ℝ) * (16 * Real.exp (-(n : ℝ) * y ^ 2 / 144)) :=
        (Finset.sum_le_sum hpt_bilin).trans_eq (by simp)
    _ ≤ 16 * (5 * Real.exp 1 * (p : ℝ) / (ℓ : ℝ)) ^ ℓ * Real.exp (-(n : ℝ) * y ^ 2 / 144) := by
        have := mul_le_mul_of_nonneg_right hN_card
          (by positivity : 0 ≤ 16 * Real.exp (-(n : ℝ) * y ^ 2 / 144))
        linarith


end Papers.arxiv_2208_06326

end
