module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Varre, Nicolas Flammarion,
   "Accelerated SGD for Non-Strongly-Convex Least Squares", arXiv:2203.01744 (v1),
   https://arxiv.org/abs/2203.01744. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01744.Setup
public import Papers.arxiv_2203_01744.TechnicalLemmas
public import Papers.arxiv_2203_01744.Operators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix

/-!
# Operator Inverses, Almost-Eigenvectors, and Duhamel Contractions for AcSGD

Neumann-series inverses of $\widetilde{\mathcal{T}}$, $\widetilde{\mathcal{T}}^\top$,
$\mathcal{T}$, and $\mathcal{T}_{mb}$, spectral series bounds, fourth-moment/kurtosis bounds,
almost-eigenvector inequalities, and errata counterexamples from Appendix A.3–A.4 and Appendix D
of Varre and Flammarion (`arXiv:2203.01744v1`), proved under standard Lean axioms.

## Main declarations

* `outer_mul_mat_mul_outer`, `expectMat_centered_outer_mul`, `expectMat_centered_outer_mul_le`,
  `opM_fromBlocks`, `opM_eq_kron2_sumBlocks`, `opM_kurtosis_bound`: Property 1 and Lemmas 31–32.
* `invOneSubOpTil`, `invOneSubOpTilAdj`, `invOneSubOpT`, `invOneSubOpTMinibatch`: Neumann-series
  inverses with summability, two-sided inverse, linearity, positivity, partial-sum, and
  Frobenius-adjointness APIs.
* `xiInvBound`, `invOneSubOpTil_xiMat_eq`, `invOneSubOpTil_xiMat_le`,
  `frobInner_upsilonMat_invOneSubOpTil_xiMat_le`: Lemma 29 and Frobenius trace corollary.
* `opM_invOneSubOpTil_xiMat_le`, `opMAdj_invOneSubOpTilAdj_upsilonMat_le`,
  `invOneSubOpT_xiMat_le_three_mul`, `invOneSubOpT_xiMat_le_xiInvBound`,
  `almost_eigen_operators`, `almost_eigen_operators_minibatch`: Lemmas 33–34, 30, 12, and
  repaired Lemma 15.
* `errata_lemma30_eq_counterexample`, `errata_lemma15_minibatch_counterexample`: counterexamples
  to literal equality in Lemma 30 (`asgd.tex:1192`) and to literal Lemma 15 (`asgd.tex:329-341`).
-/

public section
noncomputable section
namespace Papers.arxiv_2203_01744

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ### Private Helpers: Quadratic Forms, Matrix Series & PSD Convergence -/

private lemma quadForm_add_left (M N : Mat d) (x : Vec d) :
    quadForm (M + N) x = quadForm M x + quadForm N x := by
  rw [quadForm_def, matVec_add_left, inner_add_right, ← quadForm_def, ← quadForm_def]
private lemma quadForm_smul_left (c : ℝ) (M : Mat d) (x : Vec d) :
    quadForm (c • M) x = c * quadForm M x := by
  rw [quadForm_def, matVec_smul_left, real_inner_smul_right, ← quadForm_def]
private lemma quadForm_sum_left {ι : Type*} (s : Finset ι) (M : ι → Mat d) (x : Vec d) :
    quadForm (∑ i ∈ s, M i) x = ∑ i ∈ s, quadForm (M i) x := by
  induction s using Finset.cons_induction with
  | empty => simp [quadForm_def, show matVec (0 : Mat d) x = 0 by ext i; simp [matVec_apply]]
  | cons i s _ ih => rw [Finset.sum_cons, Finset.sum_cons, quadForm_add_left, ih]

private lemma onesMat2_posSemidef : onesMat2.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (by ext i j; simp)) fun x ↦ by
    rw [show star x ⬝ᵥ onesMat2 *ᵥ x = (x 0 + x 1) ^ 2 by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, onesMat2_apply]; ring]
    exact sq_nonneg _
private lemma alephMat_posSemidef (a b : ℝ) : (alephMat a b).PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp)) fun x ↦ by
    rw [show star x ⬝ᵥ alephMat a b *ᵥ x = (b * x 0 + a * x 1) ^ 2 by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, alephMat_apply_zero_zero,
        alephMat_apply_zero_one, alephMat_apply_one_zero, alephMat_apply_one_one]; ring]
    exact sq_nonneg _

private lemma smul_eigenvalue_le_one {H : Mat d} (hH : H.PosDef) {c : ℝ}
    (hL : LoewnerLE (c • H) 1) (i : Fin d) : c * hH.isHermitian.eigenvalues i ≤ 1 := by
  let e := hH.isHermitian.eigenvectorBasis i
  have hMv : matVec H e = hH.isHermitian.eigenvalues i • e := by
    ext j; simpa [matVec_apply] using congr_fun (hH.isHermitian.mulVec_eigenvectorBasis i) j
  have hNn := quadForm_nonneg_of_posSemidef ((loewnerLE_iff _ _).mp hL) e
  rw [quadForm_def, matVec_sub_left, matVec_one, matVec_smul_left, hMv, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    show ‖e‖ = 1 by simp [e]] at hNn
  linarith
private lemma alpha_beta_eigenvalue_lt_one {H : Mat d} (hH : H.PosDef) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • H) 1) (i : Fin d) :
    α * hH.isHermitian.eigenvalues i < 1 ∧ β * hH.isHermitian.eigenvalues i < 1 := by
  have := posDef_eigenvalues_pos hH i; have := smul_eigenvalue_le_one hH hL i
  exact ⟨by nlinarith, by nlinarith⟩

private lemma matrix_hasSum_iff {n : Type*} {F : ℕ → Matrix n n ℝ} {S : Matrix n n ℝ} :
    HasSum F S ↔ ∀ i j, HasSum (fun t ↦ F t i j) (S i j) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds.trans (by
    simp only [Matrix.sum_apply, HasSum]))
private lemma matrix_summable_iff {n : Type*} {F : ℕ → Matrix n n ℝ} :
    Summable F ↔ ∀ i j, Summable (fun t ↦ F t i j) :=
  ⟨fun h i j ↦ (matrix_hasSum_iff.mp h.hasSum i j).summable,
    fun h ↦ ⟨Matrix.of fun i j ↦ ∑' t, F t i j, matrix_hasSum_iff.mpr fun i j ↦ (h i j).hasSum⟩⟩
private lemma matrix_tsum_apply {n : Type*} {F : ℕ → Matrix n n ℝ} (hF : Summable F) (i j : n) :
    (∑' t, F t) i j = ∑' t, F t i j := ((matrix_hasSum_iff.mp hF.hasSum) i j).tsum_eq.symm

private lemma linear_map_tsum {n : Type*} [Finite n] (L : Matrix n n ℝ → Matrix n n ℝ)
    (hAdd : ∀ A B, L (A + B) = L A + L B) (hSmul : ∀ (c : ℝ) A, L (c • A) = c • L A)
    {F : ℕ → Matrix n n ℝ} (hF : Summable F) :
    Summable (fun t ↦ L (F t)) ∧ L (∑' t, F t) = ∑' t, L (F t) := by
  let f : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ := ⟨⟨L, hAdd⟩, hSmul⟩
  have hHs := hF.hasSum.map f.toAddMonoidHom (LinearMap.continuous_of_finiteDimensional f)
  exact ⟨hHs.summable, hHs.tsum_eq.symm⟩
private lemma frobInner_tsum_right {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    {F : ℕ → Matrix n n ℝ} (hF : Summable F) :
    Summable (fun t ↦ frobInner A (F t)) ∧ frobInner A (∑' t, F t) = ∑' t, frobInner A (F t) := by
  let f : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    ⟨⟨fun X ↦ frobInner A X, fun _ _ ↦ frobInner_add_right _ _ _⟩,
      fun c X ↦ by simp [frobInner_smul_right]⟩
  have hHs := hF.hasSum.map f.toAddMonoidHom (LinearMap.continuous_of_finiteDimensional f)
  exact ⟨hHs.summable, hHs.tsum_eq.symm⟩
private lemma quadForm_linear_continuous {n : Type*} [Fintype n] (x : n → ℝ) :
    Continuous (fun M : Matrix n n ℝ ↦ star x ⬝ᵥ M *ᵥ x) :=
  LinearMap.continuous_of_finiteDimensional (⟨⟨fun M ↦ star x ⬝ᵥ M *ᵥ x,
    fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]⟩,
    fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]⟩ : Matrix n n ℝ →ₗ[ℝ] ℝ)

private lemma posSemidef_tsum {n : Type*} [Finite n] {F : ℕ → Matrix n n ℝ}
    (hF : Summable F) (hPsd : ∀ t, (F t).PosSemidef) : (∑' t, F t).PosSemidef := by
  let _ := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (Matrix.ext fun i j ↦ by
      rw [Matrix.transpose_apply, matrix_tsum_apply hF, matrix_tsum_apply hF]
      exact tsum_congr fun t ↦
        congr_fun (congr_fun (isHermitian_iff_isSymm.mp (hPsd t).isHermitian) i) j)) fun x ↦
    ge_of_tendsto'
      ((quadForm_linear_continuous x).continuousAt.tendsto.comp hF.hasSum.tendsto_sum_nat)
      fun N ↦ (by
        induction N with
        | zero => simp [PosSemidef.zero]
        | succ k ih => rw [Finset.sum_range_succ]; exact ih.add (hPsd k) :
        (∑ t ∈ Finset.range N, F t).PosSemidef).dotProduct_mulVec_nonneg x

private lemma sum_range_loewnerLE_tsum {n : Type*} [Finite n] {F : ℕ → Matrix n n ℝ}
    (hF : Summable F) (hPsd : ∀ t, (F t).PosSemidef) (N : ℕ) :
    LoewnerLE (∑ t ∈ Finset.range N, F t) (∑' t, F t) := by
  rw [loewnerLE_iff, (hF.sum_add_tsum_nat_add N).symm, add_sub_cancel_left]
  exact posSemidef_tsum (matrix_summable_iff.mpr fun i j ↦
    ((matrix_summable_iff.mp hF) i j).comp_injective (add_left_injective N)) fun t ↦ hPsd (t + N)

private lemma posSemidef_abs_entry_le_half_diag {n : Type*} [Finite n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (i j : n) : |A i j| ≤ (A i i + A j j) / 2 := by
  classical
  let _ := Fintype.ofFinite n
  have hSym : A j i = A i j :=
    congr_fun (congr_fun (isHermitian_iff_isSymm.mp hA.isHermitian) i) j
  have hEval : ∀ s : ℝ, 0 ≤ A i i + 2 * s * A i j + s ^ 2 * A j j := fun s ↦ by
    let v : n → ℝ := fun k ↦ (if k = i then (1 : ℝ) else 0) + (if k = j then s else 0)
    have hV : star v ⬝ᵥ A *ᵥ v = A i i + 2 * s * A i j + s ^ 2 * A j j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, v, add_mul, mul_add, ite_mul, zero_mul,
        one_mul, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hSym]; ring
    linarith [hV ▸ hA.dotProduct_mulVec_nonneg v]
  have := hEval 1; have := hEval (-1); rw [abs_le]; constructor <;> linarith

private lemma summable_and_tsum_loewnerLE_of_sum_range_loewnerLE {n : Type*} [Finite n]
    {F : ℕ → Matrix n n ℝ} (hPsd : ∀ t, (F t).PosSemidef) {B : Matrix n n ℝ}
    (hB : ∀ N, LoewnerLE (∑ t ∈ Finset.range N, F t) B) :
    Summable F ∧ LoewnerLE (∑' t, F t) B := by
  let _ := Fintype.ofFinite n
  have hDiag : ∀ i : n, Summable (fun t ↦ F t i i) := fun i ↦
    summable_of_sum_range_le (c := B i i) (fun t ↦ (hPsd t).diag_nonneg) fun N ↦ by
      simpa [Matrix.sum_apply] using (hB N).diag_mono i
  have hF : Summable F := matrix_summable_iff.mpr fun i j ↦
    Summable.of_norm_bounded (((hDiag i).add (hDiag j)).mul_right (1 / 2)) fun t ↦ by
      rw [Real.norm_eq_abs]; change |F t i j| ≤ (F t i i + F t j j) * (1 / 2)
      linarith [posSemidef_abs_entry_le_half_diag (hPsd t) i j]
  refine ⟨hF, (loewnerLE_iff _ _).mpr (PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦
    ge_of_tendsto'
      (((quadForm_linear_continuous x).comp (continuous_const.sub continuous_id)).continuousAt
        |>.tendsto.comp hF.hasSum.tendsto_sum_nat)
      fun N ↦ ((loewnerLE_iff _ _).mp (hB N)).dotProduct_mulVec_nonneg x)⟩
  have hBH : B.IsSymm := by
    simpa [isHermitian_iff_isSymm] using ((loewnerLE_iff _ _).mp (hB 0)).isHermitian
  rw [isHermitian_iff_isSymm, IsSymm, Matrix.transpose_sub, hBH.eq,
    (isHermitian_iff_isSymm.mp (posSemidef_tsum hF hPsd).isHermitian).eq]

private lemma sum_loewnerLE {n ι : Type*} (s : Finset ι) (A B : ι → Matrix n n ℝ)
    (h : ∀ i ∈ s, LoewnerLE (A i) (B i)) : LoewnerLE (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact LoewnerLE.rfl
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h i (Finset.mem_cons_self i s)).add (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

/-! ### Section 1: Property 1, Lemma 31 (`lem:pqrs`), and Lemma 32 (`lem:kurtosis-ut`) -/

/-- Rank-one quadratic product $(a a^\top) M (a a^\top) = \langle a, M a \rangle a a^\top$. -/
theorem outer_mul_mat_mul_outer (a : Vec d) (M : Mat d) :
    outer a a * M * outer a a = quadForm M a • outer a a := outer_mul_mul_outer a M

section
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma matIntegrable_outer_mul_outer {μ : Measure Ω} {a₀ : Ω → Vec d} (M : Mat d)
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω))) :
    MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω) * M * outer (a₀ ω) (a₀ ω)) := fun i j ↦ by
  simp only [Matrix.mul_apply, outer_apply]; refine integrable_finsetSum _ fun l _ ↦ ?_
  simp_rw [Finset.sum_mul, mul_assoc]; refine integrable_finsetSum _ fun k _ ↦ ?_
  exact ((integrable_entry_mul_four_of_matIntegrable hFourth i k l j).const_mul (M k l)).congr
    (Filter.Eventually.of_forall fun ω ↦ by ring)

private lemma centered_mul_expand (H A M : Mat d) :
    (H - A) * M * (H - A) = ((H * M * H - H * M * A) - A * M * H) + A * M * A := by
  simp only [Matrix.sub_mul, Matrix.mul_sub]; abel

private lemma matIntegrable_centered_mul {μ : Measure Ω} [IsFiniteMeasure μ] {a₀ : Ω → Vec d}
    (M : Mat d) (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω))) :
    MatIntegrable μ (fun ω ↦ (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω)) * M *
      (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω))) := by
  let H := covMatrix μ a₀
  have h1 : MatIntegrable μ (fun _ : Ω ↦ H * M * H) := fun _ _ ↦ integrable_const _
  simp_rw [centered_mul_expand]
  exact ((h1.sub (hCov.mul_left (H * M))).sub
    ((hCov.mul_right M).mul_right H)).add (matIntegrable_outer_mul_outer M hFourth)

/-- Centered-outer-product second-moment equality. -/
theorem expectMat_centered_outer_mul (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a₀ : Ω → Vec d) (M : Mat d)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω))) :
    expectMat μ (fun ω ↦ (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω)) * M *
        (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω))) =
      expectMat μ (fun ω ↦ outer (a₀ ω) (a₀ ω) * M * outer (a₀ ω) (a₀ ω)) -
        covMatrix μ a₀ * M * covMatrix μ a₀ := by
  let H := covMatrix μ a₀
  have h1 : MatIntegrable μ (fun _ : Ω ↦ H * M * H) := fun _ _ ↦ integrable_const _
  have h2 := hCov.mul_left (H * M); have h3 := (hCov.mul_right M).mul_right H
  simp_rw [centered_mul_expand]
  rw [expectMat_add μ ((h1.sub h2).sub h3) (matIntegrable_outer_mul_outer M hFourth),
    expectMat_sub μ (h1.sub h2) h3, expectMat_sub μ h1 h2, expectMat_const μ (H * M * H),
    expectMat_mul_left μ (H * M) hCov, expectMat_mul_right μ (hCov.mul_right M) H,
    expectMat_mul_right μ hCov M, ← covMatrix_def]; abel

/-- Centered-outer-product second-moment Loewner inequality. -/
theorem expectMat_centered_outer_mul_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a₀ : Ω → Vec d) {M : Mat d} (hM : M.PosSemidef)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω))) :
    LoewnerLE
      (expectMat μ (fun ω ↦ (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω)) * M *
        (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω))))
      (expectMat μ (fun ω ↦ quadForm M (a₀ ω) • outer (a₀ ω) (a₀ ω))) := by
  rw [expectMat_centered_outer_mul μ a₀ M hCov hFourth]; simp_rw [← outer_mul_mat_mul_outer]
  rw [loewnerLE_iff, sub_sub_cancel]
  have hSym : (covMatrix μ a₀)ᴴ = covMatrix μ a₀ := isHermitian_covMatrix μ a₀
  simpa only [hSym] using hM.mul_mul_conjTranspose_same (covMatrix μ a₀)

private lemma randJ_sub_meanA_eq_kron2 (α β : ℝ) (H : Mat d) (a : Vec d) :
    randJ α β a - meanA α β H = kron2 (stepWeightMat α β)ᵀ (H - outer a a) := by
  ext (i | i) (j | j) <;>
    simp [randJ_def, meanA_def, kron2_def, sub_eq_add_neg, smul_add] <;> ring

/-- Action of $\mathcal{M}$ on a $2 \times 2$ block matrix. -/
theorem opM_fromBlocks (μ : Measure Ω) (a₀ : Ω → Vec d) (α β : ℝ) (P Q R S : Mat d) :
    opM μ a₀ α β (Matrix.fromBlocks P Q R S) =
      kron2 (alephMat α β)
        (expectMat μ (fun ω ↦ (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω)) *
          (P + Q + R + S) * (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω)))) := by
  rw [opM_def]
  have hPt : ∀ ω, (randJ α β (a₀ ω) - meanA α β (covMatrix μ a₀)) *
        Matrix.fromBlocks P Q R S * (randJ α β (a₀ ω) - meanA α β (covMatrix μ a₀))ᵀ =
      kron2 (alephMat α β) ((covMatrix μ a₀ - outer (a₀ ω) (a₀ ω)) * (P + Q + R + S) *
        (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω))) := fun ω ↦ by
    let D := covMatrix μ a₀ - outer (a₀ ω) (a₀ ω)
    have hDsym : Dᵀ = D := by
      dsimp only [D]; rw [Matrix.transpose_sub, (isSymm_covMatrix μ a₀).eq, outer_transpose]
    rw [randJ_sub_meanA_eq_kron2, kron2_transpose, transpose_transpose, hDsym, kron2_def,
      kron2_def, kron2_def]
    simp only [Matrix.transpose_apply, stepWeightMat_apply_zero_zero,
      stepWeightMat_apply_zero_one, stepWeightMat_apply_one_zero, stepWeightMat_apply_one_one,
      alephMat_apply_zero_zero, alephMat_apply_zero_one, alephMat_apply_one_zero,
      alephMat_apply_one_one, fromBlocks_multiply]
    have hB : ∀ c₁ c₂ : ℝ,
        (c₁ • D * P + c₁ • D * R) * (c₂ • D) + (c₁ • D * Q + c₁ • D * S) * (c₂ • D) =
          (c₁ * c₂) • (D * (P + Q + R + S) * D) := fun c₁ c₂ ↦ by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, smul_add,
        smul_smul]; rw [mul_comm c₂ c₁]; abel
    rw [hB β β, hB β α, hB α β, hB α α, ← sq, ← sq, mul_comm α β]
  simp_rw [hPt]; ext (i | i) (j | j) <;> simp [expectMat_apply, kron2_def, integral_const_mul]

/-- Representation of $\mathcal{M} \circ \Theta$ via the sum of the four $d \times d$ blocks. -/
theorem opM_eq_kron2_sumBlocks (μ : Measure Ω) (a₀ : Ω → Vec d) (α β : ℝ) (Θ : BlockMat d) :
    opM μ a₀ α β Θ =
      kron2 (alephMat α β)
        (expectMat μ (fun ω ↦ (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω)) *
          (Θ.toBlocks₁₁ + Θ.toBlocks₁₂ + Θ.toBlocks₂₁ + Θ.toBlocks₂₂) *
          (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω)))) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks Θ]
  exact opM_fromBlocks μ a₀ α β Θ.toBlocks₁₁ Θ.toBlocks₁₂ Θ.toBlocks₂₁ Θ.toBlocks₂₂

/-- Under uniform kurtosis $\kappa$,
$\mathcal{M} \circ \Theta \preccurlyeq \kappa \langle \Upsilon(\mathbf{H}), \Theta \rangle \Xi$.
-/
theorem opM_kurtosis_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (a₀ : Ω → Vec d)
    (α β κ : ℝ) {Θ : BlockMat d} (hΘ : Θ.PosSemidef)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
    (hKurt : HasUniformKurtosis μ a₀ κ) :
    LoewnerLE (opM μ a₀ α β Θ)
      ((κ * frobInner (upsilonMat (covMatrix μ a₀)) Θ) • xiMat α β (covMatrix μ a₀)) := by
  let S : Mat d := Θ.toBlocks₁₁ + Θ.toBlocks₁₂ + Θ.toBlocks₂₁ + Θ.toBlocks₂₂
  have hS_psd : S.PosSemidef := by
    let P : Matrix (Fin d) (BlockIdx d) ℝ := Matrix.of fun i j ↦
      match j with | Sum.inl k => if i = k then 1 else 0 | Sum.inr k => if i = k then 1 else 0
    rw [show S = P * Θ * Pᴴ by
      ext i j; simp [S, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply,
        Fintype.sum_sum_type, P, ite_mul, mul_ite]; ring]
    exact hΘ.mul_mul_conjTranspose_same P
  have hTr : (S * covMatrix μ a₀).trace = frobInner (upsilonMat (covMatrix μ a₀)) Θ := by
    conv_rhs => rw [← Matrix.fromBlocks_toBlocks Θ]
    rw [frobInner_upsilonMat_fromBlocks, frobInner_def,
      (isSymm_covMatrix μ a₀).eq, Matrix.trace_mul_comm]
  have h2 := (hasUniformKurtosis_iff μ a₀ κ).mp hKurt S hS_psd
  rw [hTr] at h2; rw [opM_eq_kron2_sumBlocks, xiMat_def, ← kron2_smul_right]
  exact kron2_loewnerLE_right (alephMat_posSemidef α β)
    ((expectMat_centered_outer_mul_le μ a₀ hS_psd hCov hFourth).trans h2)

end

/-! ### Section 2: Neumann-Series Inverse Operators `(I - opTil)^{-1}`, `(I - opTilAdj)^{-1}` -/

/-- Neumann-series inverse $(I - \widetilde{\mathcal{T}})^{-1} \circ \Theta$. -/
def invOneSubOpTil (H : Mat d) (α β : ℝ) (Θ : BlockMat d) : BlockMat d :=
  ∑' t : ℕ, (opTil H α β)^[t] Θ
theorem invOneSubOpTil_def (H : Mat d) (α β : ℝ) (Θ : BlockMat d) :
    invOneSubOpTil H α β Θ = ∑' t : ℕ, (opTil H α β)^[t] Θ := by rfl
/-- Neumann-series inverse $(I - \widetilde{\mathcal{T}}^\top)^{-1} \circ \Theta$. -/
def invOneSubOpTilAdj (H : Mat d) (α β : ℝ) (Θ : BlockMat d) : BlockMat d :=
  ∑' t : ℕ, (opTilAdj H α β)^[t] Θ
theorem invOneSubOpTilAdj_def (H : Mat d) (α β : ℝ) (Θ : BlockMat d) :
    invOneSubOpTilAdj H α β Θ = ∑' t : ℕ, (opTilAdj H α β)^[t] Θ := by rfl
/-- Neumann-series inverse $(I - \mathcal{T})^{-1} \circ \Theta$. -/
def invOneSubOpT {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a₀ : Ω → Vec d)
    (α β : ℝ) (Θ : BlockMat d) : BlockMat d := ∑' t : ℕ, (opT μ a₀ α β)^[t] Θ
theorem invOneSubOpT_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a₀ : Ω → Vec d)
    (α β : ℝ) (Θ : BlockMat d) :
    invOneSubOpT μ a₀ α β Θ = ∑' t : ℕ, (opT μ a₀ α β)^[t] Θ := by rfl
/-- Neumann-series inverse $(I - \mathcal{T}_{mb})^{-1} \circ \Theta$. -/
def invOneSubOpTMinibatch {m : ℕ} {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω')
    (a : Fin m → Ω' → Vec d) (α β : ℝ) (Θ : BlockMat d) : BlockMat d :=
  ∑' t : ℕ, (opTMinibatch P a α β)^[t] Θ
theorem invOneSubOpTMinibatch_def {m : ℕ} {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω')
    (a : Fin m → Ω' → Vec d) (α β : ℝ) (Θ : BlockMat d) :
    invOneSubOpTMinibatch P a α β Θ = ∑' t : ℕ, (opTMinibatch P a α β)^[t] Θ := by rfl

private lemma summable_gammaMat_pow_sq {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (i j : Fin 2) :
    Summable (fun t : ℕ ↦ ((gammaMat a b ^ t) i j) ^ 2) := by
  have h0 : Summable (fun t : ℕ ↦ ((gammaMat a b ^ t).mulVec ![b, a] i) ^ 2) :=
    (hasSum_gammaMat_pow_alephMat ha0 ha1 hb0 hb1 i i).summable.congr fun t ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.isValue, alephMat_apply_zero_zero, alephMat_apply_zero_one,
        alephMat_apply_one_zero, alephMat_apply_one_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
  have hStep : ∀ t : ℕ, (gammaMat a b ^ (t + 1)).mulVec ![b, a] i =
      (gammaMat a b ^ t) i 0 * (b * (1 - b) + a * (1 - b)) +
        (gammaMat a b ^ t) i 1 * (-(a * b) + a * (1 - a)) := fun t ↦ by
    rw [pow_succ, ← Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      gammaMat_apply_zero_zero, gammaMat_apply_zero_one, gammaMat_apply_one_zero,
      gammaMat_apply_one_one]; ring
  have hComb : ∀ (c₁ c₂ : ℝ) (g : ℕ → ℝ), (∀ t, g t = c₁ * (gammaMat a b ^ (t + 1)).mulVec
        ![b, a] i + c₂ * (gammaMat a b ^ t).mulVec ![b, a] i) →
      Summable (fun t ↦ (g t) ^ 2) := fun c₁ c₂ g h ↦
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun t ↦ by
        rw [h t]; dsimp only [Function.comp_apply, Nat.succ_eq_add_one]
        nlinarith [sq_nonneg (c₁ * (gammaMat a b ^ (t + 1)).mulVec ![b, a] i -
          c₂ * (gammaMat a b ^ t).mulVec ![b, a] i)])
      (((h0.comp_injective Nat.succ_injective).mul_left (2 * c₁ ^ 2)).add
        (h0.mul_left (2 * c₂ ^ 2)))
  fin_cases j
  · exact hComb (1 / a) (-((1 - a - b) / a)) _ fun t ↦ by
      rw [hStep t]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [ha0.ne']; ring
  · exact hComb (-(b / a ^ 2)) ((1 - b) * (a + b) / a ^ 2) _ fun t ↦ by
      rw [hStep t]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [ha0.ne']; ring

private lemma summable_meanA_pow_sq {H : Mat d} (hH : H.PosDef) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hαL : ∀ i, α * hH.isHermitian.eigenvalues i < 1)
    (hβL : ∀ i, β * hH.isHermitian.eigenvalues i < 1) (p q : BlockIdx d) :
    Summable (fun t : ℕ ↦ ((meanA α β H ^ t) p q) ^ 2) := by
  let e := hH.isHermitian.eigenvectorBasis; let lam := hH.isHermitian.eigenvalues
  let r : Fin 2 := p.elim (fun _ ↦ 0) (fun _ ↦ 1); let c : Fin 2 := q.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let p' : Fin d := p.elim id id; let q' : Fin d := q.elim id id
  have hDom : Summable (fun t : ℕ ↦ (d : ℝ) * ∑ i : Fin d,
      ((gammaMat (α * lam i) (β * lam i) ^ t) r c) ^ 2 * (e i p' * e i q') ^ 2) :=
    (summable_sum fun i _ ↦ (summable_gammaMat_pow_sq (mul_pos hα (posDef_eigenvalues_pos hH i))
      (hαL i) (mul_pos hβ (posDef_eigenvalues_pos hH i)) (hβL i) r c).mul_right _).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun t ↦ ?_) hDom
  rw [show (meanA α β H ^ t) p q =
      ∑ i : Fin d, (gammaMat (α * lam i) (β * lam i) ^ t) r c * (e i p' * e i q') by
    rw [meanA_pow_eq_sum_kron2 α β hH.isHermitian t, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases p with p | p <;> rcases q with q | q <;>
      simp [e, lam, r, c, p', q', kron2_def, outer_apply]]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ (gammaMat (α * lam i) (β * lam i) ^ t) r c * (e i p' * e i q'))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hCS; simpa only [mul_pow] using hCS

private lemma summable_meanA_pow_mul {H : Mat d} (hH : H.PosDef) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hαL : ∀ i, α * hH.isHermitian.eigenvalues i < 1)
    (hβL : ∀ i, β * hH.isHermitian.eigenvalues i < 1) (p₁ q₁ p₂ q₂ : BlockIdx d) :
    Summable (fun t : ℕ ↦ (meanA α β H ^ t) p₁ q₁ * (meanA α β H ^ t) p₂ q₂) :=
  Summable.of_norm_bounded (((summable_meanA_pow_sq hH hα hβ hαL hβL p₁ q₁).add
    (summable_meanA_pow_sq hH hα hβ hαL hβL p₂ q₂)).mul_left (1 / 2)) fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|(meanA α β H ^ t) p₁ q₁| - |(meanA α β H ^ t) p₂ q₂|),
      sq_abs ((meanA α β H ^ t) p₁ q₁), sq_abs ((meanA α β H ^ t) p₂ q₂)]

/-- Summability of $\sum_{t=0}^\infty \widetilde{\mathcal{T}}^t \circ \Theta$. -/
theorem summable_opTil_iterate {H : Mat d} (hH : H.PosDef) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hαL : ∀ i, α * hH.isHermitian.eigenvalues i < 1)
    (hβL : ∀ i, β * hH.isHermitian.eigenvalues i < 1) (Θ : BlockMat d) :
    Summable (fun t : ℕ ↦ (opTil H α β)^[t] Θ) :=
  matrix_summable_iff.mpr fun i j ↦ by
    simp_rw [opTil_iterate_eq, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact summable_sum fun l _ ↦ summable_sum fun k _ ↦
      ((summable_meanA_pow_mul hH hα hβ hαL hβL i k j l).mul_left (Θ k l)).congr fun t ↦ by ring

/-- Summability of $\sum_{t=0}^\infty (\widetilde{\mathcal{T}}^\top)^t \circ \Theta$. -/
theorem summable_opTilAdj_iterate {H : Mat d} (hH : H.PosDef) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hαL : ∀ i, α * hH.isHermitian.eigenvalues i < 1)
    (hβL : ∀ i, β * hH.isHermitian.eigenvalues i < 1) (Θ : BlockMat d) :
    Summable (fun t : ℕ ↦ (opTilAdj H α β)^[t] Θ) :=
  matrix_summable_iff.mpr fun i j ↦ by
    simp_rw [opTilAdj_iterate_eq, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact summable_sum fun l _ ↦ summable_sum fun k _ ↦
      ((summable_meanA_pow_mul hH hα hβ hαL hβL k i l j).mul_left (Θ k l)).congr fun t ↦ by ring

/-- Spectral summability from $\mathbf{H} \preccurlyeq L I$ and $0 < \alpha, \beta < 1/L$. -/
theorem summable_opTil_iterate_of_loewnerLE {H : Mat d} (hH : H.PosDef) {L α β : ℝ}
    (hL : LoewnerLE H (L • 1)) (hα : 0 < α) (hβ : 0 < β) (hαL : α * L < 1) (hβL : β * L < 1)
    (Θ : BlockMat d) : Summable (fun t : ℕ ↦ (opTil H α β)^[t] Θ) :=
  summable_opTil_iterate hH hα hβ
    (fun i ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (eigenvalue_le_of_loewnerLE_smul_one hH hL i) hα.le) hαL)
    (fun i ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (eigenvalue_le_of_loewnerLE_smul_one hH hL i) hβ.le) hβL) Θ

/-- Spectral summability helper from $(\alpha + 2\beta)\mathbf{H} \preccurlyeq I$. -/
theorem summable_opTil_iterate_of_step_bound {H : Mat d} (hH : H.PosDef) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • H) 1) (Θ : BlockMat d) :
    Summable (fun t : ℕ ↦ (opTil H α β)^[t] Θ) :=
  summable_opTil_iterate hH hα hβ (fun i ↦ (alpha_beta_eigenvalue_lt_one hH hα hβ hL i).1)
    (fun i ↦ (alpha_beta_eigenvalue_lt_one hH hα hβ hL i).2) Θ

/-- Adjoint spectral summability helper from $(\alpha + 2\beta)\mathbf{H} \preccurlyeq I$. -/
theorem summable_opTilAdj_iterate_of_step_bound {H : Mat d} (hH : H.PosDef) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • H) 1) (Θ : BlockMat d) :
    Summable (fun t : ℕ ↦ (opTilAdj H α β)^[t] Θ) :=
  summable_opTilAdj_iterate hH hα hβ (fun i ↦ (alpha_beta_eigenvalue_lt_one hH hα hβ hL i).1)
    (fun i ↦ (alpha_beta_eigenvalue_lt_one hH hα hβ hL i).2) Θ

section OpTilInvAPI
variable {H : Mat d} (hH : H.PosDef) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
  (hαL : ∀ i, α * hH.isHermitian.eigenvalues i < 1)
  (hβL : ∀ i, β * hH.isHermitian.eigenvalues i < 1)

private lemma tsum_iterate_sub_self (L : BlockMat d → BlockMat d)
    (hAdd : ∀ A B, L (A + B) = L A + L B) (hSmul : ∀ (c : ℝ) A, L (c • A) = c • L A)
    {Θ : BlockMat d} (hS : Summable (fun t : ℕ ↦ L^[t] Θ)) :
    (∑' t : ℕ, L^[t] Θ) - L (∑' t : ℕ, L^[t] Θ) = Θ := by
  rw [(linear_map_tsum L hAdd hSmul hS).2, hS.tsum_eq_zero_add]
  simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply', add_sub_cancel_right]

private lemma tsum_iterate_of_sub_self (L : BlockMat d → BlockMat d)
    (hSub : ∀ t (X : BlockMat d), L^[t] (X - L X) = L^[t] X - L^[t + 1] X)
    {Θ : BlockMat d} (hS : Summable (fun t : ℕ ↦ L^[t] Θ))
    (hS1 : Summable (fun t : ℕ ↦ L^[t] (L Θ))) :
    (∑' t : ℕ, L^[t] (Θ - L Θ)) = Θ := by
  simp_rw [hSub]
  rw [Summable.tsum_sub hS (by simpa only [Function.iterate_succ_apply] using hS1),
    hS.tsum_eq_zero_add]; simp only [Function.iterate_zero, id_eq, add_sub_cancel_right]

include hH hα hβ hαL hβL

private lemma opTil_iter_s (A : BlockMat d) :
    Summable (fun t : ℕ ↦ meanA α β H ^ t * A * (meanA α β H ^ t)ᵀ) := by
  simpa only [opTil_iterate_eq] using summable_opTil_iterate hH hα hβ hαL hβL A
private lemma opTilAdj_iter_s (A : BlockMat d) :
    Summable (fun t : ℕ ↦ (meanA α β H ^ t)ᵀ * A * meanA α β H ^ t) := by
  simpa only [opTilAdj_iterate_eq] using summable_opTilAdj_iterate hH hα hβ hαL hβL A

/-- Right-inverse identity $(I - \widetilde{\mathcal{T}}) \circ (I - \widetilde{\mathcal{T}})^{-1}
\circ \Theta = \Theta$. -/
theorem invOneSubOpTil_sub_opTil (Θ : BlockMat d) :
    invOneSubOpTil H α β Θ - opTil H α β (invOneSubOpTil H α β Θ) = Θ :=
  tsum_iterate_sub_self _ (opTil_add H α β) (opTil_smul H α β)
    (summable_opTil_iterate hH hα hβ hαL hβL Θ)
/-- Left-inverse identity $(I - \widetilde{\mathcal{T}})^{-1} \circ (I - \widetilde{\mathcal{T}})
\circ \Theta = \Theta$. -/
theorem invOneSubOpTil_of_sub_opTil (Θ : BlockMat d) :
    invOneSubOpTil H α β (Θ - opTil H α β Θ) = Θ :=
  tsum_iterate_of_sub_self _ (fun t X ↦ by
    rw [opTil_iterate_eq, opTil_iterate_eq, opTil_iterate_eq, opTil_def, Matrix.mul_sub,
      Matrix.sub_mul, pow_succ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc])
    (summable_opTil_iterate hH hα hβ hαL hβL Θ)
    (summable_opTil_iterate hH hα hβ hαL hβL (opTil H α β Θ))
/-- Adjoint right-inverse identity $(I - \widetilde{\mathcal{T}}^\top) \circ
(I - \widetilde{\mathcal{T}}^\top)^{-1} \circ \Theta = \Theta$. -/
theorem invOneSubOpTilAdj_sub_opTilAdj (Θ : BlockMat d) :
    invOneSubOpTilAdj H α β Θ - opTilAdj H α β (invOneSubOpTilAdj H α β Θ) = Θ :=
  tsum_iterate_sub_self _ (opTilAdj_add H α β) (opTilAdj_smul H α β)
    (summable_opTilAdj_iterate hH hα hβ hαL hβL Θ)
/-- Adjoint left-inverse identity $(I - \widetilde{\mathcal{T}}^\top)^{-1} \circ
(I - \widetilde{\mathcal{T}}^\top) \circ \Theta = \Theta$. -/
theorem invOneSubOpTilAdj_of_sub_opTilAdj (Θ : BlockMat d) :
    invOneSubOpTilAdj H α β (Θ - opTilAdj H α β Θ) = Θ :=
  tsum_iterate_of_sub_self _ (fun t X ↦ by
    rw [opTilAdj_iterate_eq, opTilAdj_iterate_eq, opTilAdj_iterate_eq, opTilAdj_def,
      Matrix.mul_sub, Matrix.sub_mul, pow_succ', Matrix.transpose_mul]
    simp only [Matrix.mul_assoc])
    (summable_opTilAdj_iterate hH hα hβ hαL hβL Θ)
    (summable_opTilAdj_iterate hH hα hβ hαL hβL (opTilAdj H α β Θ))
theorem invOneSubOpTil_add (A B : BlockMat d) :
    invOneSubOpTil H α β (A + B) = invOneSubOpTil H α β A + invOneSubOpTil H α β B := by
  simp only [invOneSubOpTil_def, opTil_iterate_eq, Matrix.mul_add, Matrix.add_mul]
  exact (opTil_iter_s hH hα hβ hαL hβL A).tsum_add (opTil_iter_s hH hα hβ hαL hβL B)
theorem invOneSubOpTil_sub (A B : BlockMat d) :
    invOneSubOpTil H α β (A - B) = invOneSubOpTil H α β A - invOneSubOpTil H α β B := by
  simp only [invOneSubOpTil_def, opTil_iterate_eq, Matrix.mul_sub, Matrix.sub_mul]
  exact (opTil_iter_s hH hα hβ hαL hβL A).tsum_sub (opTil_iter_s hH hα hβ hαL hβL B)
theorem invOneSubOpTil_smul (c : ℝ) (A : BlockMat d) :
    invOneSubOpTil H α β (c • A) = c • invOneSubOpTil H α β A := by
  simp only [invOneSubOpTil_def, opTil_iterate_eq, Matrix.mul_smul, Matrix.smul_mul]
  exact (opTil_iter_s hH hα hβ hαL hβL A).tsum_const_smul c
theorem invOneSubOpTil_sum {ι : Type*} (s : Finset ι) (f : ι → BlockMat d) :
    invOneSubOpTil H α β (∑ i ∈ s, f i) = ∑ i ∈ s, invOneSubOpTil H α β (f i) := by
  simp only [invOneSubOpTil_def, opTil_iterate_eq, Finset.mul_sum, Finset.sum_mul]
  exact Summable.tsum_finsetSum (s := s) fun i _ ↦ opTil_iter_s hH hα hβ hαL hβL (f i)
theorem invOneSubOpTilAdj_add (A B : BlockMat d) :
    invOneSubOpTilAdj H α β (A + B) = invOneSubOpTilAdj H α β A + invOneSubOpTilAdj H α β B := by
  simp only [invOneSubOpTilAdj_def, opTilAdj_iterate_eq, Matrix.mul_add, Matrix.add_mul]
  exact (opTilAdj_iter_s hH hα hβ hαL hβL A).tsum_add (opTilAdj_iter_s hH hα hβ hαL hβL B)
theorem invOneSubOpTilAdj_sub (A B : BlockMat d) :
    invOneSubOpTilAdj H α β (A - B) = invOneSubOpTilAdj H α β A - invOneSubOpTilAdj H α β B := by
  simp only [invOneSubOpTilAdj_def, opTilAdj_iterate_eq, Matrix.mul_sub, Matrix.sub_mul]
  exact (opTilAdj_iter_s hH hα hβ hαL hβL A).tsum_sub (opTilAdj_iter_s hH hα hβ hαL hβL B)
theorem invOneSubOpTilAdj_smul (c : ℝ) (A : BlockMat d) :
    invOneSubOpTilAdj H α β (c • A) = c • invOneSubOpTilAdj H α β A := by
  simp only [invOneSubOpTilAdj_def, opTilAdj_iterate_eq, Matrix.mul_smul, Matrix.smul_mul]
  exact (opTilAdj_iter_s hH hα hβ hαL hβL A).tsum_const_smul c
theorem invOneSubOpTilAdj_sum {ι : Type*} (s : Finset ι) (f : ι → BlockMat d) :
    invOneSubOpTilAdj H α β (∑ i ∈ s, f i) = ∑ i ∈ s, invOneSubOpTilAdj H α β (f i) := by
  simp only [invOneSubOpTilAdj_def, opTilAdj_iterate_eq, Finset.mul_sum, Finset.sum_mul]
  exact Summable.tsum_finsetSum (s := s) fun i _ ↦ opTilAdj_iter_s hH hα hβ hαL hβL (f i)
theorem invOneSubOpTil_posSemidef {Θ : BlockMat d} (hΘ : Θ.PosSemidef) :
    (invOneSubOpTil H α β Θ).PosSemidef :=
  posSemidef_tsum (summable_opTil_iterate hH hα hβ hαL hβL Θ) fun t ↦ by
    rw [opTil_iterate_eq]; simpa [conjTranspose_eq_transpose_of_trivial] using
      hΘ.mul_mul_conjTranspose_same (meanA α β H ^ t)
theorem invOneSubOpTilAdj_posSemidef {Θ : BlockMat d} (hΘ : Θ.PosSemidef) :
    (invOneSubOpTilAdj H α β Θ).PosSemidef :=
  posSemidef_tsum (summable_opTilAdj_iterate hH hα hβ hαL hβL Θ) fun t ↦ by
    rw [opTilAdj_iterate_eq]; simpa [conjTranspose_eq_transpose_of_trivial] using
      hΘ.conjTranspose_mul_mul_same (meanA α β H ^ t)
theorem invOneSubOpTil_mono {A B : BlockMat d} (hAB : LoewnerLE A B) :
    LoewnerLE (invOneSubOpTil H α β A) (invOneSubOpTil H α β B) := by
  rw [loewnerLE_iff, ← invOneSubOpTil_sub hH hα hβ hαL hβL]
  exact invOneSubOpTil_posSemidef hH hα hβ hαL hβL ((loewnerLE_iff _ _).mp hAB)
theorem invOneSubOpTilAdj_mono {A B : BlockMat d} (hAB : LoewnerLE A B) :
    LoewnerLE (invOneSubOpTilAdj H α β A) (invOneSubOpTilAdj H α β B) := by
  rw [loewnerLE_iff, ← invOneSubOpTilAdj_sub hH hα hβ hαL hβL]
  exact invOneSubOpTilAdj_posSemidef hH hα hβ hαL hβL ((loewnerLE_iff _ _).mp hAB)
theorem sum_range_opTil_iterate_le_invOneSubOpTil {Θ : BlockMat d} (hΘ : Θ.PosSemidef) (n : ℕ) :
    LoewnerLE (∑ t ∈ Finset.range n, (opTil H α β)^[t] Θ) (invOneSubOpTil H α β Θ) :=
  sum_range_loewnerLE_tsum (summable_opTil_iterate hH hα hβ hαL hβL Θ) (fun t ↦ by
    rw [opTil_iterate_eq]; simpa [conjTranspose_eq_transpose_of_trivial] using
      hΘ.mul_mul_conjTranspose_same (meanA α β H ^ t)) n
theorem sum_range_opTilAdj_iterate_le_invOneSubOpTilAdj {Θ : BlockMat d} (hΘ : Θ.PosSemidef)
    (n : ℕ) :
    LoewnerLE (∑ t ∈ Finset.range n, (opTilAdj H α β)^[t] Θ) (invOneSubOpTilAdj H α β Θ) :=
  sum_range_loewnerLE_tsum (summable_opTilAdj_iterate hH hα hβ hαL hβL Θ) (fun t ↦ by
    rw [opTilAdj_iterate_eq]; simpa [conjTranspose_eq_transpose_of_trivial] using
      hΘ.conjTranspose_mul_mul_same (meanA α β H ^ t)) n
/-- Adjointness $\langle A, (I - \widetilde{\mathcal{T}})^{-1} \circ B \rangle =
\langle (I - \widetilde{\mathcal{T}}^\top)^{-1} \circ A, B \rangle$. -/
theorem frobInner_invOneSubOpTil (A B : BlockMat d) :
    frobInner A (invOneSubOpTil H α β B) = frobInner (invOneSubOpTilAdj H α β A) B := by
  rw [invOneSubOpTil_def, invOneSubOpTilAdj_def,
    (frobInner_tsum_right A (summable_opTil_iterate hH hα hβ hαL hβL B)).2,
    frobInner_comm _ B,
    (frobInner_tsum_right B (summable_opTilAdj_iterate hH hα hβ hαL hβL A)).2]
  exact tsum_congr fun t ↦ by rw [frobInner_comm B, frobInner_opTil_iterate H α β A B t]
end OpTilInvAPI

/-! ### Section 3: Closed-Form Upper Bound Matrix & Lemma 29 (`eq:lem:optil`) -/

/-- Closed-form upper-bound block matrix for inverse operator inequalities. -/
def xiInvBound (H : Mat d) (α β : ℝ) : BlockMat d :=
  Matrix.fromBlocks ((2 * α / β) • H⁻¹ + (2 * β - 3 * α) • 1)
    ((α / β * (2 * β - α)) • 1) ((α / β * (2 * β - α)) • 1) ((2 * α ^ 2 / β) • 1)
theorem xiInvBound_def (H : Mat d) (α β : ℝ) :
    xiInvBound H α β =
      Matrix.fromBlocks ((2 * α / β) • H⁻¹ + (2 * β - 3 * α) • 1)
        ((α / β * (2 * β - α)) • 1) ((α / β * (2 * β - α)) • 1) ((2 * α ^ 2 / β) • 1) := by rfl
/-- Sum of the four $d \times d$ blocks of `xiInvBound`. -/
theorem xiInvBound_sum_blocks (H : Mat d) (α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    (xiInvBound H α β).toBlocks₁₁ + (xiInvBound H α β).toBlocks₁₂ +
        (xiInvBound H α β).toBlocks₂₁ + (xiInvBound H α β).toBlocks₂₂ =
      (2 * α / β) • H⁻¹ + (α + 2 * β) • (1 : Mat d) := by
  rw [xiInvBound_def, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, add_assoc, add_assoc, add_assoc, ← add_smul, ← add_smul, ← add_smul,
    ← add_assoc, ← add_assoc, show (2 * β - 3 * α) + α / β * (2 * β - α) +
      α / β * (2 * β - α) + 2 * α ^ 2 / β = α + 2 * β by field_simp [hβ]; ring]
/-- Exact Frobenius pairing $\langle \Upsilon(\mathbf{H}), \mathrm{xiInvBound}(\mathbf{H}, \alpha,
\beta) \rangle = (\alpha + 2\beta)\mathrm{Tr}(\mathbf{H}) + \frac{2\alpha d}{\beta}$. -/
theorem frobInner_upsilonMat_xiInvBound {H : Mat d} (hH : H.PosDef) (α : ℝ) {β : ℝ}
    (hβ : β ≠ 0) :
    frobInner (upsilonMat H) (xiInvBound H α β) =
      (α + 2 * β) * H.trace + 2 * α * (d : ℝ) / β := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks (xiInvBound H α β)]
  rw [frobInner_upsilonMat_fromBlocks, xiInvBound_sum_blocks H α hβ, frobInner_add_right,
    frobInner_smul_right, frobInner_smul_right, frobInner_def, frobInner_def,
    (isHermitian_iff_isSymm.mp hH.isHermitian).eq,
    mul_nonsing_inv H ((isUnit_iff_isUnit_det H).mp hH.isUnit), Matrix.mul_one]
  simp only [trace_one, Fintype.card_fin]; ring
private lemma hasSum_kron2_outer_series {F : ℕ → BlockMat d}
    {A : Fin d → ℕ → Matrix (Fin 2) (Fin 2) ℝ} {L : Fin d → Matrix (Fin 2) (Fin 2) ℝ}
    (c : Fin d → ℝ) (v : Fin d → Vec d)
    (hTerm : ∀ t : ℕ, F t = ∑ i : Fin d, kron2 (c i • A i t) (outer (v i) (v i)))
    (hHS : ∀ i : Fin d, HasSum (A i) (L i)) :
    HasSum F (∑ i : Fin d, kron2 (c i • L i) (outer (v i) (v i))) := by
  refine matrix_hasSum_iff.mpr fun p q ↦ ?_
  simp_rw [hTerm, Matrix.sum_apply]; refine hasSum_sum fun i _ ↦ ?_
  rcases p with p | p <;> rcases q with q | q <;>
    simpa only [kron2_def, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, mul_assoc] using
      ((matrix_hasSum_iff.mp (hHS i) _ _).mul_left (c i)).mul_right (outer (v i) (v i) p q)
/-- Exact spectral series formula for $(I - \widetilde{\mathcal{T}})^{-1} \circ \Xi$. -/
theorem invOneSubOpTil_xiMat_eq {H : Mat d} (hH : H.PosDef) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hαL : ∀ i, α * hH.isHermitian.eigenvalues i < 1)
    (hβL : ∀ i, β * hH.isHermitian.eigenvalues i < 1) :
    invOneSubOpTil H α β (xiMat α β H) =
      ∑ i : Fin d, kron2 ((hH.isHermitian.eigenvalues i)⁻¹ •
        seriesLimitAleph (α * hH.isHermitian.eigenvalues i) (β * hH.isHermitian.eigenvalues i))
        (outer (hH.isHermitian.eigenvectorBasis i) (hH.isHermitian.eigenvectorBasis i)) := by
  let e := hH.isHermitian.eigenvectorBasis; let lam := hH.isHermitian.eigenvalues
  let G := fun i t ↦ gammaMat (α * lam i) (β * lam i) ^ t *
    alephMat (α * lam i) (β * lam i) * (gammaMat (α * lam i) (β * lam i) ^ t)ᵀ
  have hAl : ∀ c : ℝ, alephMat (α * c) (β * c) = c ^ 2 • alephMat α β := fun c ↦ by
    ext r c'; fin_cases r <;> fin_cases c' <;> simp [alephMat_def] <;> ring
  rw [invOneSubOpTil_def]
  refine (hasSum_kron2_outer_series (A := G) (fun i ↦ (lam i)⁻¹) e (fun t ↦ ?_) fun i ↦
    matrix_hasSum_iff.mpr (hasSum_gammaMat_pow_alephMat (mul_pos hα (posDef_eigenvalues_pos hH i))
      (hαL i) (mul_pos hβ (posDef_eigenvalues_pos hH i)) (hβL i))).tsum_eq
  rw [opTil_iterate_eq, meanA_pow_eq_sum_kron2 α β hH.isHermitian t,
    xiMat_eq_sum_kron2 α β hH.isHermitian, transpose_sum]
  simp_rw [kron2_transpose, outer_transpose]
  rw [sum_kron2_mul_sum_kron2, sum_kron2_mul_sum_kron2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hLP : lam i ≠ 0 := (posDef_eigenvalues_pos hH i).ne'
  congr 1; dsimp only [G, lam]
  rw [hAl (lam i), Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul]; congr 1; change lam i = (lam i)⁻¹ * lam i ^ 2; field_simp [hLP]
private lemma seriesLimitAleph_posSemidef {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : (seriesLimitAleph a b).PosSemidef := by
  have hd : 0 < 4 - (a + 2 * b) := by linarith
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [seriesLimitAleph_def])) fun x ↦ ?_
  rw [show star x ⬝ᵥ seriesLimitAleph a b *ᵥ x = (1 / (b * (4 - (a + 2 * b)))) *
      ((a * (4 - (a + 2 * b)) / 2) * (x 0) ^ 2 +
        (1 / 2) * ((2 * b - a) * x 0 + 2 * a * x 1) ^ 2) by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, seriesLimitAleph_def]; ring]
  positivity
private lemma xiInvBound_eq_sum_kron2 {H : Mat d} (hH : H.PosDef) (α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    xiInvBound H α β =
      ∑ i : Fin d, kron2
        (Matrix.of fun r c : Fin 2 ↦ match r, c with
          | 0, 0 => 2 * α / (β * hH.isHermitian.eigenvalues i) + (2 * β - 3 * α)
          | 0, 1 => α / β * (2 * β - α) | 1, 0 => α / β * (2 * β - α)
          | _, _ => 2 * α ^ 2 / β)
        (outer (hH.isHermitian.eigenvectorBasis i) (hH.isHermitian.eigenvectorBasis i)) := by
  let e := hH.isHermitian.eigenvectorBasis; let lam := hH.isHermitian.eigenvalues
  have hI : (1 : Mat d) = ∑ i : Fin d, outer (e i) (e i) := (sum_outer_orthonormalBasis e).symm
  have hInv : H⁻¹ = ∑ i : Fin d, (lam i)⁻¹ • outer (e i) (e i) := posDef_inv_eq_sum_outer hH
  ext (p | p) (q | q) <;>
    simp only [e, lam, xiInvBound_def, kron2_def, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, hInv, hI, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hβ, (posDef_eigenvalues_pos hH i).ne']
/-- Loewner upper bound for $(I - \widetilde{\mathcal{T}})^{-1} \circ \Xi$: when
$(\alpha + 2\beta)\mathbf{H} \preccurlyeq I$, $(I - \widetilde{\mathcal{T}})^{-1} \circ \Xi
\preccurlyeq \frac{1}{3} \mathrm{xiInvBound}(\mathbf{H}, \alpha, \beta)$. -/
theorem invOneSubOpTil_xiMat_le {H : Mat d} (hH : H.PosDef) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • H) 1) :
    LoewnerLE (invOneSubOpTil H α β (xiMat α β H)) ((1 / 3 : ℝ) • xiInvBound H α β) := by
  let e := hH.isHermitian.eigenvectorBasis; let lam := hH.isHermitian.eigenvalues
  have hAB := alpha_beta_eigenvalue_lt_one hH hα hβ hL
  rw [invOneSubOpTil_xiMat_eq hH hα hβ (fun i ↦ (hAB i).1) (fun i ↦ (hAB i).2),
    xiInvBound_eq_sum_kron2 hH α hβ.ne', Finset.smul_sum]; simp_rw [← kron2_smul_left]
  refine sum_loewnerLE Finset.univ _ _ fun i _ ↦
    kron2_loewnerLE_left ?_ (outer_self_posSemidef (e i))
  have hLP : 0 < lam i := posDef_eigenvalues_pos hH i
  have hD : 3 ≤ 4 - (α * lam i + 2 * (β * lam i)) := by linarith [smul_eigenvalue_le_one hH hL i]
  have hD0 : 0 < 4 - (α * lam i + 2 * (β * lam i)) := by linarith
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r c ↦ match r, c with
    | 0, 0 => 2 * α / (β * lam i) + (2 * β - 3 * α)
    | 0, 1 => α / β * (2 * β - α) | 1, 0 => α / β * (2 * β - α)
    | _, _ => 2 * α ^ 2 / β
  have hRel : (lam i)⁻¹ • seriesLimitAleph (α * lam i) (β * lam i) =
      (1 / (4 - (α * lam i + 2 * (β * lam i)))) • M := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [seriesLimitAleph_def, M] <;> field_simp [hLP.ne', hβ.ne', hD0.ne']
  have hM_psd : M.PosSemidef := by
    have h1 := ((seriesLimitAleph_posSemidef (mul_pos hα hLP) (hAB i).1 (mul_pos hβ hLP)
      (hAB i).2).smul (inv_nonneg.mpr hLP.le))
    rw [hRel] at h1; have h2 := h1.smul hD0.le
    rwa [smul_smul, mul_one_div_cancel hD0.ne', one_smul] at h2
  rw [hRel, loewnerLE_iff, ← sub_smul]
  exact hM_psd.smul (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hD))
/-- Loewner upper bound for $(I - \widetilde{\mathcal{T}})^{-1} \circ \Xi$ under
$\mathbf{H} \preccurlyeq L I$ and $(\alpha + 2\beta) L < 1$. -/
theorem invOneSubOpTil_xiMat_le_of_L {H : Mat d} (hH : H.PosDef) {L α β : ℝ}
    (hHL : LoewnerLE H (L • 1)) (hα : 0 < α) (hβ : 0 < β) (hS : (α + 2 * β) * L < 1) :
    LoewnerLE (invOneSubOpTil H α β (xiMat α β H)) ((1 / 3 : ℝ) • xiInvBound H α β) := by
  refine invOneSubOpTil_xiMat_le hH hα hβ
    (((mul_smul (α + 2 * β) L (1 : Mat d)).symm ▸ hHL.smul_of_nonneg (by linarith)).trans ?_)
  rw [loewnerLE_iff]; nth_rw 1 [← one_smul ℝ (1 : Mat d)]; rw [← sub_smul]
  exact PosSemidef.one.smul (by linarith)
/-- Frobenius trace upper bound for $\Upsilon(\mathbf{H})$ against
$(I - \widetilde{\mathcal{T}})^{-1} \circ \Xi$. -/
theorem frobInner_upsilonMat_invOneSubOpTil_xiMat_le {H : Mat d} (hH : H.PosDef) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • H) 1) :
    frobInner (upsilonMat H) (invOneSubOpTil H α β (xiMat α β H)) ≤
      (1 / 3 : ℝ) * ((α + 2 * β) * H.trace + 2 * α * (d : ℝ) / β) := by
  have hMono := LoewnerLE.frobInner_mono_right (posSemidef_upsilonMat hH.posSemidef)
    (invOneSubOpTil_xiMat_le hH hα hβ hL)
  rwa [frobInner_smul_right, frobInner_upsilonMat_xiInvBound hH α hβ.ne'] at hMono

/-! ### Section 4: Lemmas 33, 34, 30, Lemma 12, and Repaired Lemma 15 -/

section
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma step_ratio_le_two_thirds {R κTil α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m)
    (hStepR : (α + 2 * β) * R ^ 2 ≤ m) (hStepK : α ≤ β * m / (2 * κTil)) :
    (1 / m) * (2 * α * κTil / (3 * β) + (α + 2 * β) * R ^ 2 / 3) ≤ 2 / 3 := by
  have hKpos : 0 < κTil := by
    by_contra hLe; push Not at hLe
    linarith [div_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ.le hm.le)
      (by linarith : 2 * κTil ≤ 0)]
  have h2K : 2 * α * κTil ≤ β * m := by
    linarith [(le_div_iff₀ (by linarith : (0 : ℝ) < 2 * κTil)).mp hStepK]
  rw [show (1 / m) * (2 * α * κTil / (3 * β) + (α + 2 * β) * R ^ 2 / 3) =
    2 * α * κTil / (3 * β * m) + (α + 2 * β) * R ^ 2 / (3 * m) by field_simp [hm.ne', hβ.ne']]
  linarith [(div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith :
      2 * α * κTil * 3 ≤ 1 * (3 * β * m)),
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith :
      (α + 2 * β) * R ^ 2 * 3 ≤ 1 * (3 * m))]
private lemma step_bounds_of_fourthMoment {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a₀ : Ω → Vec d} {R κTil α β : ℝ} (hH : (covMatrix μ a₀).PosDef)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
    (hFourthM : HasFourthMoment μ a₀ R) (hα : 0 < α) (hβ : 0 < β)
    (hStepR : (α + 2 * β) * R ^ 2 ≤ 1) (hStepK : α ≤ β / (2 * κTil)) :
    LoewnerLE ((α + 2 * β) • covMatrix μ a₀) 1 ∧
      2 * α * κTil / (3 * β) + (α + 2 * β) * R ^ 2 / 3 ≤ 2 / 3 := by
  have hHL := loewnerLE_covMatrix_of_hasFourthMoment hCov hFourth hFourthM hH
  refine ⟨(((mul_smul (α + 2 * β) (R ^ 2) (1 : Mat d)).symm ▸
    hHL.smul_of_nonneg (by linarith)).trans (by
      rw [loewnerLE_iff]; nth_rw 1 [← one_smul ℝ (1 : Mat d)]; rw [← sub_smul]
      exact PosSemidef.one.smul (by linarith))),
    by simpa using step_ratio_le_two_thirds hα hβ zero_lt_one hStepR (by simpa using hStepK)⟩
private lemma expectMat_quadForm_M_le {μ : Measure Ω} (a₀ : Ω → Vec d)
    {R κTil α β : ℝ} (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
    (hFourthM : HasFourthMoment μ a₀ R) (hStat : HasStatConditionNumber μ a₀ κTil)
    (hα : 0 < α) (hβ : 0 < β) :
    LoewnerLE
      (expectMat μ (fun ω ↦ quadForm ((2 * α / β) • (covMatrix μ a₀)⁻¹ +
        (α + 2 * β) • (1 : Mat d)) (a₀ ω) • outer (a₀ ω) (a₀ ω)))
      ((2 * α / β * κTil + (α + 2 * β) * R ^ 2) • covMatrix μ a₀) := by
  let H := covMatrix μ a₀
  have hIntStat : MatIntegrable μ (fun ω ↦ quadForm H⁻¹ (a₀ ω) • outer (a₀ ω) (a₀ ω)) := by
    simpa only [← outer_mul_mat_mul_outer] using matIntegrable_outer_mul_outer H⁻¹ hFourth
  rw [show (fun ω ↦ quadForm ((2 * α / β) • H⁻¹ + (α + 2 * β) • (1 : Mat d)) (a₀ ω) •
        outer (a₀ ω) (a₀ ω)) =
      fun ω ↦ (2 * α / β) • (quadForm H⁻¹ (a₀ ω) • outer (a₀ ω) (a₀ ω)) +
        (α + 2 * β) • (‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)) from funext fun ω ↦ by
      rw [quadForm_add_left, quadForm_smul_left, quadForm_smul_left, quadForm_one,
        add_smul, smul_smul, smul_smul],
    expectMat_add μ (hIntStat.smul _) (hFourth.smul _), expectMat_smul, expectMat_smul]
  simpa only [smul_smul, ← add_smul] using
    (((hasStatConditionNumber_iff μ a₀ κTil).mp hStat).smul_of_nonneg (by positivity)).add
      (((hasFourthMoment_iff μ a₀ R).mp hFourthM).smul_of_nonneg (by linarith : 0 ≤ α + 2 * β))

/-- Exact spectral series formula for $(I - \widetilde{\mathcal{T}}^\top)^{-1} \circ \Upsilon$. -/
theorem invOneSubOpTilAdj_upsilonMat_eq {H : Mat d} (hH : H.PosDef) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hαL : ∀ i, α * hH.isHermitian.eigenvalues i < 1)
    (hβL : ∀ i, β * hH.isHermitian.eigenvalues i < 1) :
    invOneSubOpTilAdj H α β (upsilonMat H) =
      ∑ i : Fin d, kron2 (hH.isHermitian.eigenvalues i •
        seriesLimitOnes (α * hH.isHermitian.eigenvalues i) (β * hH.isHermitian.eigenvalues i))
        (outer (hH.isHermitian.eigenvectorBasis i) (hH.isHermitian.eigenvectorBasis i)) := by
  let e := hH.isHermitian.eigenvectorBasis; let lam := hH.isHermitian.eigenvalues
  let G := fun i t ↦ (gammaMat (α * lam i) (β * lam i) ^ t)ᵀ *
    onesMat2 * gammaMat (α * lam i) (β * lam i) ^ t
  rw [invOneSubOpTilAdj_def]
  refine (hasSum_kron2_outer_series (A := G) lam e (fun t ↦ ?_) fun i ↦
    matrix_hasSum_iff.mpr (hasSum_gammaMat_pow_onesMat2 (mul_pos hα (posDef_eigenvalues_pos hH i))
      (hαL i) (mul_pos hβ (posDef_eigenvalues_pos hH i)) (hβL i))).tsum_eq
  rw [opTilAdj_iterate_eq, meanA_pow_eq_sum_kron2 α β hH.isHermitian t,
    upsilonMat_eq_sum_kron2 hH.isHermitian, transpose_sum]
  simp_rw [kron2_transpose, outer_transpose]
  rw [sum_kron2_mul_sum_kron2, sum_kron2_mul_sum_kron2]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]
/-- Exact evaluation of $\mathcal{M}^\top$ on a Kronecker product $P \otimes_k Q$. -/
theorem opMAdj_kron2 (μ : Measure Ω) (a₀ : Ω → Vec d) (α β : ℝ)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Mat d) :
    opMAdj μ a₀ α β (kron2 P Q) =
      kron2 (stepWeightMat α β * P * (stepWeightMat α β)ᵀ)
        (expectMat μ (fun ω ↦ (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω)) * Q *
          (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω)))) := by
  rw [opMAdj_def]
  simp_rw [show ∀ ω, (randJ α β (a₀ ω) - meanA α β (covMatrix μ a₀))ᵀ * kron2 P Q *
        (randJ α β (a₀ ω) - meanA α β (covMatrix μ a₀)) =
      kron2 (stepWeightMat α β * P * (stepWeightMat α β)ᵀ)
        ((covMatrix μ a₀ - outer (a₀ ω) (a₀ ω)) * Q *
          (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω))) from fun ω ↦ by
    have hDsym : (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω))ᵀ =
        covMatrix μ a₀ - outer (a₀ ω) (a₀ ω) := by
      rw [Matrix.transpose_sub, (isSymm_covMatrix μ a₀).eq, outer_transpose]
    rw [randJ_sub_meanA_eq_kron2, kron2_transpose, transpose_transpose, hDsym, kron2_mul,
      kron2_mul]]
  ext (i | i) (j | j) <;> simp [expectMat_apply, kron2_def, integral_const_mul]
/-- Exact spectral formula for
$\mathcal{M}^\top \circ (I - \widetilde{\mathcal{T}}^\top)^{-1} \circ \Upsilon(\mathbf{H})$. -/
theorem opMAdj_invOneSubOpTilAdj_upsilonMat_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a₀ : Ω → Vec d) {α β : ℝ} (hH : (covMatrix μ a₀).PosDef)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
    (hα : 0 < α) (hβ : 0 < β)
    (hαL : ∀ i, α * hH.isHermitian.eigenvalues i < 1)
    (hβL : ∀ i, β * hH.isHermitian.eigenvalues i < 1) :
    opMAdj μ a₀ α β (invOneSubOpTilAdj (covMatrix μ a₀) α β (upsilonMat (covMatrix μ a₀))) =
      ∑ i : Fin d, kron2
        ((2 * α / (β * hH.isHermitian.eigenvalues i *
            (4 - (α + 2 * β) * hH.isHermitian.eigenvalues i)) +
          (α + 2 * β) / (4 - (α + 2 * β) * hH.isHermitian.eigenvalues i)) • onesMat2)
        (expectMat μ (fun ω ↦ (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω)) *
          outer (hH.isHermitian.eigenvectorBasis i) (hH.isHermitian.eigenvectorBasis i) *
          (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω)))) := by
  rw [invOneSubOpTilAdj_upsilonMat_eq hH hα hβ hαL hβL, opMAdj_sum μ α β hCov hFourth]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [opMAdj_kron2]; congr 1
  have hLP := posDef_eigenvalues_pos hH i; have hAlphaL := hαL i; have hBetaL := hβL i
  generalize hH.isHermitian.eigenvalues i = l at hLP hAlphaL hBetaL ⊢
  have hSW := stepWeightMat_mul_tsum_gammaMat_pow_onesMat2
    (mul_pos hα hLP) hAlphaL (mul_pos hβ hLP) hBetaL
  rw [show Matrix.of (fun r c ↦ ∑' t : ℕ, ((gammaMat (α * l) (β * l) ^ t)ᵀ *
        onesMat2 * gammaMat (α * l) (β * l) ^ t) r c) = seriesLimitOnes (α * l) (β * l) from
      Matrix.ext fun r c ↦ tsum_gammaMat_pow_onesMat2 (mul_pos hα hLP) hAlphaL (mul_pos hβ hLP)
        hBetaL r c,
    show stepWeightMat (α * l) (β * l) = l • stepWeightMat α β by
      ext r c; fin_cases r <;> fin_cases c <;> simp [stepWeightMat_def] <;> ring,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul] at hSW
  rw [show stepWeightMat α β * (l • seriesLimitOnes (α * l) (β * l)) * (stepWeightMat α β)ᵀ =
      l⁻¹ • ((l * l) • (stepWeightMat α β * seriesLimitOnes (α * l) (β * l) *
        (stepWeightMat α β)ᵀ)) by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]; congr 1; field_simp [hLP.ne'],
    hSW, smul_smul]; congr 1
  have hd : 4 - (α + 2 * β) * l ≠ 0 := by linarith
  have hd' : 4 - (α * l + 2 * (β * l)) ≠ 0 := by linarith
  have hd2 : -(α * l ^ 2) + l * 4 - l ^ 2 * β * 2 ≠ 0 :=
    (show -(α * l ^ 2) + l * 4 - l ^ 2 * β * 2 = l * (4 - (α + 2 * β) * l) by ring) ▸
      mul_ne_zero hLP.ne' hd
  field_simp [hLP.ne', hβ.ne', hd, hd', hd2]

section MomentBounds
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (a₀ : Ω → Vec d)
  {R κTil α β : ℝ} (hH : (covMatrix μ a₀).PosDef)
  (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
  (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
  (hFourthM : HasFourthMoment μ a₀ R) (hStat : HasStatConditionNumber μ a₀ κTil)
  (hα : 0 < α) (hβ : 0 < β)
include μ a₀ hH hCov hFourth hFourthM hStat hα hβ

/-- Quantitative contraction bound for
$\mathcal{M} \circ (I - \widetilde{\mathcal{T}})^{-1} \circ \Xi$. -/
theorem opM_invOneSubOpTil_xiMat_le_general (hL : LoewnerLE ((α + 2 * β) • covMatrix μ a₀) 1) :
    LoewnerLE
      (opM μ a₀ α β (invOneSubOpTil (covMatrix μ a₀) α β (xiMat α β (covMatrix μ a₀))))
      ((2 * α * κTil / (3 * β) + (α + 2 * β) * R ^ 2 / 3) • xiMat α β (covMatrix μ a₀)) := by
  have h1 := opM_mono μ α β hCov hFourth (invOneSubOpTil_xiMat_le hH hα hβ hL)
  rw [opM_smul] at h1
  conv_rhs at h1 => rw [opM_eq_kron2_sumBlocks, xiInvBound_sum_blocks _ α hβ.ne']
  have hM_psd : ((2 * α / β) • (covMatrix μ a₀)⁻¹ + (α + 2 * β) • (1 : Mat d)).PosSemidef :=
    (hH.posSemidef.inv.smul (by positivity)).add (PosSemidef.one.smul (by linarith))
  have h4 := (kron2_loewnerLE_right (alephMat_posSemidef α β)
    ((expectMat_centered_outer_mul_le μ a₀ hM_psd hCov hFourth).trans
      (expectMat_quadForm_M_le a₀ hFourth hFourthM hStat hα hβ))).smul_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [kron2_smul_right, smul_smul] at h4; conv_rhs at h4 => rw [← xiMat_def]
  exact h1.trans ((show (1 / 3 : ℝ) * (2 * α / β * κTil + (α + 2 * β) * R ^ 2) =
    2 * α * κTil / (3 * β) + (α + 2 * β) * R ^ 2 / 3 by ring) ▸ h4)
/-- Almost-eigenvector $2/3$ contraction:
$\mathcal{M} \circ (I - \widetilde{\mathcal{T}})^{-1} \circ \Xi \preccurlyeq \frac{2}{3} \Xi$. -/
theorem opM_invOneSubOpTil_xiMat_le (hStepR : (α + 2 * β) * R ^ 2 ≤ 1)
    (hStepK : α ≤ β / (2 * κTil)) :
    LoewnerLE
      (opM μ a₀ α β (invOneSubOpTil (covMatrix μ a₀) α β (xiMat α β (covMatrix μ a₀))))
      ((2 / 3 : ℝ) • xiMat α β (covMatrix μ a₀)) := by
  obtain ⟨hL, hC⟩ := step_bounds_of_fourthMoment hH hCov hFourth hFourthM hα hβ hStepR hStepK
  refine (opM_invOneSubOpTil_xiMat_le_general μ a₀ hH hCov hFourth hFourthM hStat
    hα hβ hL).trans ?_
  rw [loewnerLE_iff, ← sub_smul]
  exact (posSemidef_xiMat α β hH.posSemidef).smul (sub_nonneg.mpr hC)
/-- Quantitative adjoint contraction bound for
$\mathcal{M}^\top \circ (I - \widetilde{\mathcal{T}}^\top)^{-1} \circ \Upsilon$. -/
theorem opMAdj_invOneSubOpTilAdj_upsilonMat_le_general
    (hL : LoewnerLE ((α + 2 * β) • covMatrix μ a₀) 1) :
    LoewnerLE
      (opMAdj μ a₀ α β (invOneSubOpTilAdj (covMatrix μ a₀) α β (upsilonMat (covMatrix μ a₀))))
      ((2 * α * κTil / (3 * β) + (α + 2 * β) * R ^ 2 / 3) • upsilonMat (covMatrix μ a₀)) := by
  let H := covMatrix μ a₀; let e := hH.isHermitian.eigenvectorBasis
  let lam := hH.isHermitian.eigenvalues; have hAB := alpha_beta_eigenvalue_lt_one hH hα hβ hL
  let c : Fin d → ℝ := fun i ↦ 2 * α / (β * lam i) + (α + 2 * β)
  rw [opMAdj_invOneSubOpTilAdj_upsilonMat_eq μ a₀ hH hCov hFourth hα hβ
    (fun i ↦ (hAB i).1) (fun i ↦ (hAB i).2)]
  refine LoewnerLE.trans (B := ∑ i : Fin d, kron2 (((1 / 3 : ℝ) * c i) • onesMat2)
      (expectMat μ (fun ω ↦ quadForm (outer (e i) (e i)) (a₀ ω) • outer (a₀ ω) (a₀ ω)))) ?_ ?_
  · refine sum_loewnerLE Finset.univ _ _ fun i _ ↦ ?_
    have hLP := posDef_eigenvalues_pos hH i
    have hD : 3 ≤ 4 - (α + 2 * β) * lam i := by linarith [smul_eigenvalue_le_one hH hL i]
    have hD0 : 0 < 4 - (α + 2 * β) * lam i := by linarith
    refine kron2_loewnerLE (onesMat2_posSemidef.smul (by positivity))
      (expectMat_posSemidef μ (fun ω ↦ by
        have hSym : (H - outer (a₀ ω) (a₀ ω))ᴴ = H - outer (a₀ ω) (a₀ ω) := by
          rw [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
            (isSymm_covMatrix μ a₀).eq, outer_transpose]
        simpa only [hSym] using
          (outer_self_posSemidef (e i)).mul_mul_conjTranspose_same (H - outer (a₀ ω) (a₀ ω)))
        (matIntegrable_centered_mul (μ := μ) (a₀ := a₀) (outer (e i) (e i)) hCov hFourth)) ?_
      (expectMat_centered_outer_mul_le μ a₀ (outer_self_posSemidef (e i)) hCov hFourth)
    rw [loewnerLE_iff, ← sub_smul]; refine onesMat2_posSemidef.smul (sub_nonneg.mpr ?_)
    rw [show 2 * α / (β * lam i * (4 - (α + 2 * β) * lam i)) +
        (α + 2 * β) / (4 - (α + 2 * β) * lam i) = (1 / (4 - (α + 2 * β) * lam i)) * c i by
      dsimp only [c]; field_simp [hβ.ne', hLP.ne', hD0.ne']]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hD) (by positivity)
  · rw [show ∑ i : Fin d, kron2 (((1 / 3 : ℝ) * c i) • onesMat2)
        (expectMat μ (fun ω ↦ quadForm (outer (e i) (e i)) (a₀ ω) • outer (a₀ ω) (a₀ ω))) =
      kron2 ((1 / 3 : ℝ) • onesMat2) (expectMat μ (fun ω ↦
        quadForm ((2 * α / β) • H⁻¹ + (α + 2 * β) • (1 : Mat d)) (a₀ ω) •
          outer (a₀ ω) (a₀ ω))) by
      have hM : (2 * α / β) • H⁻¹ + (α + 2 * β) • (1 : Mat d) =
          ∑ i : Fin d, c i • outer (e i) (e i) := by
        rw [posDef_inv_eq_sum_outer hH, ← sum_outer_orthonormalBasis e, Finset.smul_sum,
          Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, ← add_smul]; congr 1; dsimp only [c, lam]
        field_simp [hβ.ne', (posDef_eigenvalues_pos hH i).ne']
      symm
      rw [show expectMat μ (fun ω ↦ quadForm ((2 * α / β) • H⁻¹ + (α + 2 * β) • (1 : Mat d))
            (a₀ ω) • outer (a₀ ω) (a₀ ω)) = ∑ i : Fin d, c i • expectMat μ (fun ω ↦
              quadForm (outer (e i) (e i)) (a₀ ω) • outer (a₀ ω) (a₀ ω)) by
        rw [show (fun ω ↦ quadForm ((2 * α / β) • H⁻¹ + (α + 2 * β) • (1 : Mat d)) (a₀ ω) •
              outer (a₀ ω) (a₀ ω)) = fun ω ↦ ∑ i : Fin d, c i •
                (quadForm (outer (e i) (e i)) (a₀ ω) • outer (a₀ ω) (a₀ ω)) from funext fun ω ↦ by
          rw [hM, quadForm_sum_left, Finset.sum_smul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [quadForm_smul_left, smul_smul]]
        refine Matrix.ext fun p q ↦ ?_
        simp only [Matrix.sum_apply, expectMat_apply, ← expectMat_smul]
        exact integral_finsetSum Finset.univ fun i _ ↦ (MatIntegrable.smul (c i)
          (by simpa only [← outer_mul_mat_mul_outer] using
            matIntegrable_outer_mul_outer (outer (e i) (e i)) hFourth)) p q, kron2_sum_right]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [kron2_smul_right, kron2_smul_left, smul_smul, mul_comm, ← kron2_smul_left],
      upsilonMat_def, kron2_smul_left, ← kron2_smul_right, ← kron2_smul_right]
    refine kron2_loewnerLE_right onesMat2_posSemidef ?_
    have hB := (expectMat_quadForm_M_le a₀ hFourth hFourthM hStat hα hβ).smul_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [smul_smul] at hB
    exact (show (1 / 3 : ℝ) * (2 * α / β * κTil + (α + 2 * β) * R ^ 2) =
      2 * α * κTil / (3 * β) + (α + 2 * β) * R ^ 2 / 3 by ring) ▸ hB
/-- Adjoint almost-eigenvector $2/3$ contraction:
$\mathcal{M}^\top \circ (I - \widetilde{\mathcal{T}}^\top)^{-1} \circ \Upsilon \preccurlyeq
\frac{2}{3} \Upsilon$. -/
theorem opMAdj_invOneSubOpTilAdj_upsilonMat_le (hStepR : (α + 2 * β) * R ^ 2 ≤ 1)
    (hStepK : α ≤ β / (2 * κTil)) :
    LoewnerLE
      (opMAdj μ a₀ α β (invOneSubOpTilAdj (covMatrix μ a₀) α β (upsilonMat (covMatrix μ a₀))))
      ((2 / 3 : ℝ) • upsilonMat (covMatrix μ a₀)) := by
  obtain ⟨hL, hC⟩ := step_bounds_of_fourthMoment hH hCov hFourth hFourthM hα hβ hStepR hStepK
  refine (opMAdj_invOneSubOpTilAdj_upsilonMat_le_general μ a₀ hH hCov hFourth hFourthM hStat
    hα hβ hL).trans ?_
  rw [loewnerLE_iff, ← sub_smul]
  exact (posSemidef_upsilonMat hH.posSemidef).smul (sub_nonneg.mpr hC)
end MomentBounds

/-! ### Duhamel Contraction, `(I - opT)^{-1} Ξ` Existence & Lemma 30 (`eq:lem:inv:opt`) -/

/-- Abstract Duhamel contraction lemma for $T = \widetilde{T} + M$ with
$M((I - \widetilde{T})^{-1} \Xi) \preccurlyeq \rho \Xi$ ($\rho < 1$). -/
theorem summable_iterate_of_duhamel_contraction {H : Mat d} (hH : H.PosDef) {α β ρ : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hαL : ∀ i, α * hH.isHermitian.eigenvalues i < 1)
    (hβL : ∀ i, β * hH.isHermitian.eigenvalues i < 1)
    (opT' opM' : BlockMat d → BlockMat d)
    (hSplit : ∀ A, opT' A = opTil H α β A + opM' A)
    (hTAdd : ∀ A B, opT' (A + B) = opT' A + opT' B)
    (hTSmul : ∀ (c : ℝ) A, opT' (c • A) = c • opT' A)
    (hM0 : opM' 0 = 0) (hMAdd : ∀ A B, opM' (A + B) = opM' A + opM' B)
    (hMSmul : ∀ (c : ℝ) A, opM' (c • A) = c • opM' A)
    (hTPsd : ∀ {A}, A.PosSemidef → (opT' A).PosSemidef)
    (hMMono : ∀ {A B}, LoewnerLE A B → LoewnerLE (opM' A) (opM' B))
    {Ξ : BlockMat d} (hΞ : Ξ.PosSemidef) (hρ1 : ρ < 1)
    (hContr : LoewnerLE (opM' (invOneSubOpTil H α β Ξ)) (ρ • Ξ)) :
    Summable (fun t : ℕ ↦ opT'^[t] Ξ) ∧
      (∑' t : ℕ, opT'^[t] Ξ) - opT' (∑' t : ℕ, opT'^[t] Ξ) = Ξ ∧
      LoewnerLE (∑' t : ℕ, opT'^[t] Ξ) ((1 - ρ)⁻¹ • invOneSubOpTil H α β Ξ) := by
  have hMSum : ∀ (N : ℕ) (f : ℕ → BlockMat d),
      opM' (∑ k ∈ Finset.range N, f k) = ∑ k ∈ Finset.range N, opM' (f k) := fun N f ↦ by
    induction N with | zero => simp [hM0] | succ N ih => simp [Finset.sum_range_succ, hMAdd, ih]
  have hIterPsd : ∀ t : ℕ, (opT'^[t] Ξ).PosSemidef := fun t ↦ by
    induction t with
    | zero => exact hΞ | succ t ih => rw [Function.iterate_succ_apply']; exact hTPsd ih
  have hDuhamel : ∀ t : ℕ, opT'^[t] Ξ = (opTil H α β)^[t] Ξ +
      ∑ k ∈ Finset.range t, (opTil H α β)^[t - 1 - k] (opM' (opT'^[k] Ξ)) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', hSplit]; conv_lhs => arg 1; rw [ih]
      rw [opTil_add, opTil_sum, Finset.sum_range_succ,
        (Function.iterate_succ_apply' (opTil H α β) t Ξ).symm, Finset.sum_congr rfl fun x hx ↦ by
          rw [← Function.iterate_succ_apply' (opTil H α β), Nat.succ_eq_add_one,
            show t - 1 - x + 1 = t - x by have := Finset.mem_range.mp hx; omega]]
      simp only [Nat.add_sub_cancel, Nat.sub_self, Function.iterate_zero, id_eq]; abel
  have hStep : ∀ N : ℕ, LoewnerLE (∑ t ∈ Finset.range (N + 1), opT'^[t] Ξ)
      (invOneSubOpTil H α β Ξ +
        invOneSubOpTil H α β (opM' (∑ k ∈ Finset.range N, opT'^[k] Ξ))) := fun N ↦ by
    rw [show ∑ t ∈ Finset.range (N + 1), opT'^[t] Ξ =
        (∑ t ∈ Finset.range (N + 1), (opTil H α β)^[t] Ξ) +
          ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (N - k),
            (opTil H α β)^[j] (opM' (opT'^[k] Ξ)) by
      rw [Finset.sum_congr rfl fun t _ ↦ hDuhamel t, Finset.sum_add_distrib]; congr 1
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ,
          show ∑ k ∈ Finset.range n,
                ∑ j ∈ Finset.range (n + 1 - k), (opTil H α β)^[j] (opM' (opT'^[k] Ξ)) =
              (∑ k ∈ Finset.range n,
                ∑ j ∈ Finset.range (n - k), (opTil H α β)^[j] (opM' (opT'^[k] Ξ))) +
                ∑ k ∈ Finset.range n, (opTil H α β)^[n - k] (opM' (opT'^[k] Ξ)) by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
            have := Finset.mem_range.mp hk
            rw [show n + 1 - k = (n - k) + 1 by omega, Finset.sum_range_succ]]
        simp only [Nat.sub_self, Finset.sum_range_one, Function.iterate_zero, id_eq,
          Nat.add_sub_cancel, Nat.add_sub_cancel_left]; abel,
      hMSum, invOneSubOpTil_sum hH hα hβ hαL hβL]
    refine (sum_range_opTil_iterate_le_invOneSubOpTil hH hα hβ hαL hβL hΞ (N + 1)).add
      (sum_loewnerLE (Finset.range N) _ _ fun k _ ↦
        sum_range_opTil_iterate_le_invOneSubOpTil hH hα hβ hαL hβL (by
          have h0 := hMMono (LoewnerLE.of_posSemidef (hIterPsd k))
          rwa [hM0, loewnerLE_iff, sub_zero] at h0) (N - k))
  have hBound : ∀ N : ℕ, LoewnerLE (∑ t ∈ Finset.range N, opT'^[t] Ξ)
      ((1 - ρ)⁻¹ • invOneSubOpTil H α β Ξ) := fun N ↦ by
    induction N with
    | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty] using
        LoewnerLE.of_posSemidef ((invOneSubOpTil_posSemidef hH hα hβ hαL hβL hΞ).smul
          (inv_nonneg.mpr (by linarith)))
    | succ N ih =>
      refine (hStep N).trans ?_
      have h1 := invOneSubOpTil_mono hH hα hβ hαL hβL (hMMono ih)
      rw [hMSmul, invOneSubOpTil_smul hH hα hβ hαL hβL] at h1
      have h2 := (invOneSubOpTil_mono hH hα hβ hαL hβL hContr).smul_of_nonneg
        (inv_nonneg.mpr (by linarith : 0 ≤ 1 - ρ))
      rw [invOneSubOpTil_smul hH hα hβ hαL hβL, smul_smul] at h2
      refine (LoewnerLE.rfl.add (h1.trans h2)).trans ?_
      nth_rw 1 [← one_smul ℝ (invOneSubOpTil H α β Ξ)]
      rw [← add_smul, show (1 : ℝ) + (1 - ρ)⁻¹ * ρ = (1 - ρ)⁻¹ by
        field_simp [sub_ne_zero.mpr hρ1.ne']; ring]
  obtain ⟨hSum, hLe⟩ := summable_and_tsum_loewnerLE_of_sum_range_loewnerLE hIterPsd hBound
  exact ⟨hSum, tsum_iterate_sub_self opT' hTAdd hTSmul hSum, hLe⟩

section StepBounds
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (a₀ : Ω → Vec d)
  {R κTil α β : ℝ} (hH : (covMatrix μ a₀).PosDef)
  (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
  (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
  (hFourthM : HasFourthMoment μ a₀ R) (hStat : HasStatConditionNumber μ a₀ κTil)
  (hα : 0 < α) (hβ : 0 < β)
  (hStepR : (α + 2 * β) * R ^ 2 ≤ 1) (hStepK : α ≤ β / (2 * κTil))
include μ a₀ hH hCov hFourth hFourthM hStat hα hβ hStepR hStepK

private lemma invOneSubOpT_xiMat_package :
    Summable (fun t : ℕ ↦ (opT μ a₀ α β)^[t] (xiMat α β (covMatrix μ a₀))) ∧
      invOneSubOpT μ a₀ α β (xiMat α β (covMatrix μ a₀)) -
        opT μ a₀ α β (invOneSubOpT μ a₀ α β (xiMat α β (covMatrix μ a₀))) =
        xiMat α β (covMatrix μ a₀) ∧
      LoewnerLE (invOneSubOpT μ a₀ α β (xiMat α β (covMatrix μ a₀)))
        ((3 : ℝ) • invOneSubOpTil (covMatrix μ a₀) α β (xiMat α β (covMatrix μ a₀))) := by
  obtain ⟨hL, _⟩ := step_bounds_of_fourthMoment hH hCov hFourth hFourthM hα hβ hStepR hStepK
  have hAB := alpha_beta_eigenvalue_lt_one hH hα hβ hL
  simpa only [invOneSubOpT_def, show (1 - (2 / 3 : ℝ))⁻¹ = (3 : ℝ) by norm_num] using
    summable_iterate_of_duhamel_contraction hH hα hβ (fun i ↦ (hAB i).1) (fun i ↦ (hAB i).2)
      (opT μ a₀ α β) (opM μ a₀ α β) (opT_eq_opTil_add_opM μ α β hCov hFourth)
      (opT_add μ α β hCov hFourth) (opT_smul μ a₀ α β)
      (opM_zero μ a₀ α β) (opM_add μ α β hCov hFourth) (opM_smul μ a₀ α β)
      (opT_posSemidef μ α β hCov hFourth) (opM_mono μ α β hCov hFourth)
      (posSemidef_xiMat α β hH.posSemidef) (by norm_num : (2 / 3 : ℝ) < 1)
      (opM_invOneSubOpTil_xiMat_le μ a₀ hH hCov hFourth hFourthM hStat hα hβ hStepR hStepK)
/-- Summability of $\sum_{t=0}^\infty \mathcal{T}^t \circ \Xi$. -/
theorem summable_opT_iterate_xiMat :
    Summable (fun t : ℕ ↦ (opT μ a₀ α β)^[t] (xiMat α β (covMatrix μ a₀))) :=
  (invOneSubOpT_xiMat_package μ a₀ hH hCov hFourth hFourthM hStat hα hβ hStepR hStepK).1
/-- Fixed-point equation $(I - \mathcal{T}) \circ (I - \mathcal{T})^{-1} \circ \Xi = \Xi$. -/
theorem invOneSubOpT_xiMat_spec :
    invOneSubOpT μ a₀ α β (xiMat α β (covMatrix μ a₀)) -
      opT μ a₀ α β (invOneSubOpT μ a₀ α β (xiMat α β (covMatrix μ a₀))) =
      xiMat α β (covMatrix μ a₀) :=
  (invOneSubOpT_xiMat_package μ a₀ hH hCov hFourth hFourthM hStat hα hβ hStepR hStepK).2.1
/-- Comparison $(I - \mathcal{T})^{-1} \circ \Xi \preccurlyeq
3 (I - \widetilde{\mathcal{T}})^{-1} \circ \Xi$. -/
theorem invOneSubOpT_xiMat_le_three_mul :
    LoewnerLE (invOneSubOpT μ a₀ α β (xiMat α β (covMatrix μ a₀)))
      ((3 : ℝ) • invOneSubOpTil (covMatrix μ a₀) α β (xiMat α β (covMatrix μ a₀))) :=
  (invOneSubOpT_xiMat_package μ a₀ hH hCov hFourth hFourthM hStat hα hβ hStepR hStepK).2.2
/-- Closed-form Loewner upper bound
$(I - \mathcal{T})^{-1} \circ \Xi \preccurlyeq \mathrm{xiInvBound}(\mathbf{H}, \alpha, \beta)$. -/
theorem invOneSubOpT_xiMat_le_xiInvBound :
    LoewnerLE (invOneSubOpT μ a₀ α β (xiMat α β (covMatrix μ a₀)))
      (xiInvBound (covMatrix μ a₀) α β) := by
  obtain ⟨hL, _⟩ := step_bounds_of_fourthMoment hH hCov hFourth hFourthM hα hβ hStepR hStepK
  have h2 := (invOneSubOpTil_xiMat_le hH hα hβ hL).smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)
  rw [smul_smul, show (3 : ℝ) * (1 / 3) = 1 by norm_num, one_smul] at h2
  exact (invOneSubOpT_xiMat_le_three_mul μ a₀ hH hCov hFourth hFourthM hStat
    hα hβ hStepR hStepK).trans h2
/-- Partial-sum bound $\sum_{k=0}^{t-1} \mathcal{T}^k \circ \Xi \preccurlyeq
(I - \mathcal{T})^{-1} \circ \Xi$. -/
theorem sum_range_opT_iterate_xiMat_le (t : ℕ) :
    LoewnerLE (∑ k ∈ Finset.range t, (opT μ a₀ α β)^[k] (xiMat α β (covMatrix μ a₀)))
      (invOneSubOpT μ a₀ α β (xiMat α β (covMatrix μ a₀))) := by
  rw [invOneSubOpT_def]
  refine sum_range_loewnerLE_tsum
    (summable_opT_iterate_xiMat μ a₀ hH hCov hFourth hFourthM hStat hα hβ hStepR hStepK)
    (fun k ↦ by
      induction k with
      | zero => exact posSemidef_xiMat α β hH.posSemidef
      | succ k ih =>
        rw [Function.iterate_succ_apply']; exact opT_posSemidef μ α β hCov hFourth ih) t
/-- Existence of $(I - \widetilde{\mathcal{T}})^{-1}$ and $(I - \mathcal{T})^{-1} \circ \Xi$,
together with the $2/3$ contraction bounds on $\Xi$ and $\Upsilon$. -/
theorem almost_eigen_operators :
    (∀ Θ : BlockMat d,
      Summable (fun t : ℕ ↦ (opTil (covMatrix μ a₀) α β)^[t] Θ) ∧
      invOneSubOpTil (covMatrix μ a₀) α β Θ -
        opTil (covMatrix μ a₀) α β (invOneSubOpTil (covMatrix μ a₀) α β Θ) = Θ ∧
      invOneSubOpTil (covMatrix μ a₀) α β (Θ - opTil (covMatrix μ a₀) α β Θ) = Θ) ∧
    (Summable (fun t : ℕ ↦ (opT μ a₀ α β)^[t] (xiMat α β (covMatrix μ a₀))) ∧
      invOneSubOpT μ a₀ α β (xiMat α β (covMatrix μ a₀)) -
        opT μ a₀ α β (invOneSubOpT μ a₀ α β (xiMat α β (covMatrix μ a₀))) =
        xiMat α β (covMatrix μ a₀) ∧
      LoewnerLE
        (opM μ a₀ α β (invOneSubOpTil (covMatrix μ a₀) α β (xiMat α β (covMatrix μ a₀))))
        ((2 / 3 : ℝ) • xiMat α β (covMatrix μ a₀))) ∧
    LoewnerLE
      (opMAdj μ a₀ α β (invOneSubOpTilAdj (covMatrix μ a₀) α β (upsilonMat (covMatrix μ a₀))))
      ((2 / 3 : ℝ) • upsilonMat (covMatrix μ a₀)) := by
  obtain ⟨hL, _⟩ := step_bounds_of_fourthMoment hH hCov hFourth hFourthM hα hβ hStepR hStepK
  have hAB := alpha_beta_eigenvalue_lt_one hH hα hβ hL
  refine ⟨fun Θ ↦ ⟨summable_opTil_iterate hH hα hβ (fun i ↦ (hAB i).1) (fun i ↦ (hAB i).2) Θ,
    invOneSubOpTil_sub_opTil hH hα hβ (fun i ↦ (hAB i).1) (fun i ↦ (hAB i).2) Θ,
    invOneSubOpTil_of_sub_opTil hH hα hβ (fun i ↦ (hAB i).1) (fun i ↦ (hAB i).2) Θ⟩,
    ⟨summable_opT_iterate_xiMat μ a₀ hH hCov hFourth hFourthM hStat hα hβ hStepR hStepK,
      invOneSubOpT_xiMat_spec μ a₀ hH hCov hFourth hFourthM hStat hα hβ hStepR hStepK,
      opM_invOneSubOpTil_xiMat_le μ a₀ hH hCov hFourth hFourthM hStat hα hβ hStepR hStepK⟩,
    opMAdj_invOneSubOpTilAdj_upsilonMat_le μ a₀ hH hCov hFourth hFourthM hStat
      hα hβ hStepR hStepK⟩
end StepBounds

section MinibatchBounds
variable {m : ℕ} {Ω' : Type*} [MeasurableSpace Ω']
  (P : Measure Ω') (μ : Measure Ω) [IsProbabilityMeasure μ]
  (hm : 0 < m) (a : Fin m → Ω' → Vec d) (a₀ : Ω → Vec d) {R κTil α β : ℝ}
  (hIndep : ProbabilityTheory.iIndepFun a P)
  (hIdent : ∀ k, ProbabilityTheory.IdentDistrib (a k) a₀ P μ)
  (hH : (covMatrix μ a₀).PosDef) (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
  (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
  (hFourthM : HasFourthMoment μ a₀ R) (hStat : HasStatConditionNumber μ a₀ κTil)
  (hα : 0 < α) (hβ : 0 < β) (hL : LoewnerLE ((α + 2 * β) • covMatrix μ a₀) 1)
  (hStepR : (α + 2 * β) * R ^ 2 ≤ (m : ℝ)) (hStepK : α ≤ β * (m : ℝ) / (2 * κTil))
include P μ hm a a₀ hIndep hIdent hH hCov hFourth hFourthM hStat hα hβ hL hStepR hStepK

/-- Repaired mini-batch $2/3$ contraction bounds under
$(\alpha + 2\beta)\mathbf{H} \preccurlyeq I$. -/
theorem almost_eigen_operators_minibatch :
    LoewnerLE
      (opMMinibatch P a (covMatrix μ a₀) α β
        (invOneSubOpTil (covMatrix μ a₀) α β (xiMat α β (covMatrix μ a₀))))
      ((2 / 3 : ℝ) • xiMat α β (covMatrix μ a₀)) ∧
    LoewnerLE
      (opMMinibatchAdj P a (covMatrix μ a₀) α β
        (invOneSubOpTilAdj (covMatrix μ a₀) α β (upsilonMat (covMatrix μ a₀))))
      ((2 / 3 : ℝ) • upsilonMat (covMatrix μ a₀)) := by
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hC := step_ratio_le_two_thirds hα hβ hmPos hStepR hStepK
  refine ⟨?_, ?_⟩
  · rw [opMMinibatch_eq_smul_opM P μ hm a a₀ α β hIndep hIdent hCov hFourth]
    refine ((opM_invOneSubOpTil_xiMat_le_general μ a₀ hH hCov hFourth hFourthM hStat hα hβ
      hL).smul_of_nonneg (one_div_nonneg.mpr hmPos.le)).trans ?_
    rw [smul_smul, loewnerLE_iff, ← sub_smul]
    exact (posSemidef_xiMat α β hH.posSemidef).smul (sub_nonneg.mpr hC)
  · rw [opMMinibatchAdj_eq_smul_opMAdj P μ hm a a₀ α β hIndep hIdent hCov hFourth]
    refine ((opMAdj_invOneSubOpTilAdj_upsilonMat_le_general μ a₀ hH hCov hFourth hFourthM hStat
      hα hβ hL).smul_of_nonneg (one_div_nonneg.mpr hmPos.le)).trans ?_
    rw [smul_smul, loewnerLE_iff, ← sub_smul]
    exact (posSemidef_upsilonMat hH.posSemidef).smul (sub_nonneg.mpr hC)
/-- Mini-batch Neumann-series package for $(I - \mathcal{T}_{mb})^{-1} \circ \Xi$. -/
theorem invOneSubOpTMinibatch_xiMat_bounds [IsProbabilityMeasure P] :
    Summable (fun t : ℕ ↦ (opTMinibatch P a α β)^[t] (xiMat α β (covMatrix μ a₀))) ∧
      invOneSubOpTMinibatch P a α β (xiMat α β (covMatrix μ a₀)) -
        opTMinibatch P a α β (invOneSubOpTMinibatch P a α β (xiMat α β (covMatrix μ a₀))) =
        xiMat α β (covMatrix μ a₀) ∧
      LoewnerLE (invOneSubOpTMinibatch P a α β (xiMat α β (covMatrix μ a₀)))
        ((3 : ℝ) • invOneSubOpTil (covMatrix μ a₀) α β (xiMat α β (covMatrix μ a₀))) ∧
      LoewnerLE (invOneSubOpTMinibatch P a α β (xiMat α β (covMatrix μ a₀)))
        (xiInvBound (covMatrix μ a₀) α β) := by
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hAB := alpha_beta_eigenvalue_lt_one hH hα hβ hL
  have hSplit := opTMinibatch_eq_opTil_add_opMMinibatch P μ hm a a₀ α β hIdent hCov hFourth
  have hMScale := opMMinibatch_eq_smul_opM P μ hm a a₀ α β hIndep hIdent hCov hFourth
  have hMAdd : ∀ A B, opMMinibatch P a (covMatrix μ a₀) α β (A + B) =
      opMMinibatch P a (covMatrix μ a₀) α β A + opMMinibatch P a (covMatrix μ a₀) α β B :=
    fun A B ↦ by rw [hMScale, hMScale, hMScale, opM_add μ α β hCov hFourth, smul_add]
  have hMSmul : ∀ (c : ℝ) A, opMMinibatch P a (covMatrix μ a₀) α β (c • A) =
      c • opMMinibatch P a (covMatrix μ a₀) α β A :=
    fun c A ↦ by rw [hMScale, hMScale, opM_smul, smul_comm]
  obtain ⟨hSum, hSpec, h3⟩ := summable_iterate_of_duhamel_contraction hH hα hβ
    (fun i ↦ (hAB i).1) (fun i ↦ (hAB i).2) _ _ hSplit
    (fun A B ↦ by rw [hSplit, hSplit, hSplit, opTil_add, hMAdd]; abel)
    (fun c A ↦ by rw [hSplit, hSplit, opTil_smul, hMSmul, smul_add])
    (by rw [hMScale, opM_zero, smul_zero]) hMAdd hMSmul
    (fun hA ↦ by
      rw [hSplit, hMScale]; exact (opTil_posSemidef _ _ _ hA).add
        ((opM_posSemidef μ α β hCov hFourth hA).smul (by positivity)))
    (fun hAB' ↦ by
      rw [hMScale, hMScale]
      exact (opM_mono μ α β hCov hFourth hAB').smul_of_nonneg (one_div_nonneg.mpr hmPos.le))
    (posSemidef_xiMat α β hH.posSemidef) (by norm_num : (2 / 3 : ℝ) < 1)
    (almost_eigen_operators_minibatch P μ hm a a₀ hIndep hIdent hH hCov hFourth
      hFourthM hStat hα hβ hL hStepR hStepK).1
  rw [show (1 - (2 / 3 : ℝ))⁻¹ = (3 : ℝ) by norm_num] at h3
  have h4 := (invOneSubOpTil_xiMat_le hH hα hβ hL).smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)
  rw [smul_smul, show (3 : ℝ) * (1 / 3) = 1 by norm_num, one_smul] at h4
  exact ⟨hSum, by rwa [invOneSubOpTMinibatch_def], by rwa [invOneSubOpTMinibatch_def],
    by rw [invOneSubOpTMinibatch_def]; exact h3.trans h4⟩
end MinibatchBounds
end

/-! ### Section 5: Compiling Errata Counterexamples -/

private lemma eig1_one_and_outer_one {H : Mat 1} (hPos : H.PosDef) (hH1 : H = 1) :
    (∀ i : Fin 1, hPos.isHermitian.eigenvalues i = 1) ∧
      outer (hPos.isHermitian.eigenvectorBasis 0)
        (hPos.isHermitian.eigenvectorBasis 0) = (1 : Mat 1) := by
  refine ⟨fun i ↦ by
    fin_cases i; simpa [hH1] using hPos.isHermitian.trace_eq_sum_eigenvalues.symm, ?_⟩
  have hN : ‖hPos.isHermitian.eigenvectorBasis 0‖ ^ 2 = 1 := by simp
  rw [norm_sq_eq_sum] at hN; ext i j; fin_cases i; fin_cases j; simpa [outer_apply, sq] using hN
/-- Counterexample refuting the literal equality
$3 (I - \widetilde{\mathcal{T}})^{-1} \circ \Xi =
\mathrm{xiInvBound}(\mathbf{H}, \alpha, \beta)$ under all standing assumptions of Lemma 30. -/
theorem errata_lemma30_eq_counterexample :
    let μ : Measure PUnit := Measure.dirac PUnit.unit
    let a₀ : PUnit → Vec 1 := fun _ ↦ WithLp.toLp 2 ![1]
    let b₀ : PUnit → ℝ := fun _ ↦ 0
    let xStar : Vec 1 := 0
    let α : ℝ := 1 / 8; let β : ℝ := 1 / 4; let R : ℝ := 1; let κTil : ℝ := 1; let σ : ℝ := 0
    IsProbabilityMeasure μ ∧ (covMatrix μ a₀).PosDef ∧
      MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)) ∧
      MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)) ∧
      MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)) ∧
      Integrable (fun ω ↦ (b₀ ω) ^ 2) μ ∧
      (∀ x : Vec 1, popRisk μ a₀ b₀ xStar ≤ popRisk μ a₀ b₀ x) ∧
      HasFourthMoment μ a₀ R ∧ HasNoiseCovariance μ a₀ b₀ xStar σ ∧
      HasStatConditionNumber μ a₀ κTil ∧
      0 < α ∧ 0 < β ∧ (α + 2 * β) * R ^ 2 ≤ 1 ∧ α ≤ β / (2 * κTil) ∧
      (3 : ℝ) • invOneSubOpTil (covMatrix μ a₀) α β (xiMat α β (covMatrix μ a₀)) ≠
        xiInvBound (covMatrix μ a₀) α β := by
  intro μ a₀ b₀ xStar α β R κTil σ
  have _ : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hH1 : covMatrix μ a₀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [covMatrix_apply, μ, a₀]
  have hPos : (covMatrix μ a₀).PosDef := hH1 ▸ PosDef.one
  have hDiracOne : ∀ f : PUnit → ℝ, f PUnit.unit = 1 →
      expectMat μ (fun ω ↦ f ω • outer (a₀ ω) (a₀ ω)) = 1 := fun f hf ↦ by
    ext i j; fin_cases i; fin_cases j; simp [expectMat_apply, outer_apply, a₀, μ, hf]
  obtain ⟨hEig1, hOuter1⟩ := eig1_one_and_outer_one hPos hH1
  refine ⟨inferInstance, hPos,
    (fun _ _ ↦ Integrable.of_finite), (fun _ _ ↦ Integrable.of_finite),
    (fun _ _ ↦ Integrable.of_finite), Integrable.of_finite,
    fun x ↦ by
      simp only [popRisk_def, xStar, b₀, inner_zero_left, sub_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, mul_zero]
      exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _),
    by rw [hasFourthMoment_iff, hH1, hDiracOne _ (by simp [norm_sq_eq_sum, a₀]),
      show R ^ 2 • (1 : Mat 1) = 1 by norm_num [R]],
    by rw [hasNoiseCovariance_iff]
       have hZ : (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)) =
           fun _ ↦ 0 := by ext ω i j; simp [noiseEta_def, xStar, b₀]
       rw [hZ, expectMat_zero, show σ ^ 2 • covMatrix μ a₀ = 0 by simp [σ]],
    by rw [hasStatConditionNumber_iff, hH1,
      hDiracOne _ (by simp [quadForm_one, norm_sq_eq_sum, a₀]),
      show κTil • (1 : Mat 1) = 1 by norm_num [κTil]],
    by norm_num [α], by norm_num [β], by norm_num [α, β, R],
    by norm_num [α, β, κTil], fun hEq ↦ ?_⟩
  have hEntry := congr_fun (congr_fun hEq (Sum.inr 0)) (Sum.inr 0)
  rw [invOneSubOpTil_xiMat_eq (α := α) (β := β) hPos (by norm_num [α]) (by norm_num [β])
    (fun i ↦ by rw [hEig1 i]; norm_num [α]) (fun i ↦ by rw [hEig1 i]; norm_num [β])] at hEntry
  simp [kron2_def, xiInvBound_def, hEig1 0, hOuter1, seriesLimitAleph_def] at hEntry
  norm_num [α, β] at hEntry
/-- Counterexample refuting the mini-batch $2/3$ contraction inequalities without
$(\alpha + 2\beta)\mathbf{H} \preccurlyeq I$ under all standing assumptions of Lemma 15. -/
theorem errata_lemma15_minibatch_counterexample :
    let μ : Measure (Fin 4) := ((1 / 4 : ENNReal)) • Measure.count
    let P : Measure (Fin 9 → Fin 4) := Measure.pi (fun _ : Fin 9 ↦ μ)
    let a₀ : Fin 4 → Vec 1 := fun k ↦ if k = 0 then WithLp.toLp 2 ![2] else 0
    let b₀ : Fin 4 → ℝ := fun _ ↦ 0
    let a : Fin 9 → (Fin 9 → Fin 4) → Vec 1 := fun k ω ↦ a₀ (ω k)
    let xStar : Vec 1 := 0
    let α : ℝ := 3 / 4; let β : ℝ := 3 / 4; let L : ℝ := 1; let R : ℝ := 2
    let κTil : ℝ := 4; let σ : ℝ := 0
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ ProbabilityTheory.iIndepFun a P ∧
      (∀ k, ProbabilityTheory.IdentDistrib (a k) a₀ P μ) ∧
      (covMatrix μ a₀).PosDef ∧ LoewnerLE (covMatrix μ a₀) (L • 1) ∧
      MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)) ∧
      MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)) ∧
      MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)) ∧
      Integrable (fun ω ↦ (b₀ ω) ^ 2) μ ∧
      (∀ x : Vec 1, popRisk μ a₀ b₀ xStar ≤ popRisk μ a₀ b₀ x) ∧
      HasFourthMoment μ a₀ R ∧ HasNoiseCovariance μ a₀ b₀ xStar σ ∧
      HasStatConditionNumber μ a₀ κTil ∧
      0 < α ∧ α < 1 / L ∧ 0 < β ∧ β < 1 / L ∧
      (α + 2 * β) * R ^ 2 ≤ (9 : ℝ) ∧ α ≤ β * (9 : ℝ) / (2 * κTil) ∧
      ¬ LoewnerLE (opMMinibatch P a (covMatrix μ a₀) α β
          (invOneSubOpTil (covMatrix μ a₀) α β (xiMat α β (covMatrix μ a₀))))
        ((2 / 3 : ℝ) • xiMat α β (covMatrix μ a₀)) ∧
      ¬ LoewnerLE (opMMinibatchAdj P a (covMatrix μ a₀) α β
          (invOneSubOpTilAdj (covMatrix μ a₀) α β (upsilonMat (covMatrix μ a₀))))
        ((2 / 3 : ℝ) • upsilonMat (covMatrix μ a₀)) := by
  intro μ P a₀ b₀ a xStar α β L R κTil σ
  have hμProb : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, Nat.cast_ofNat]
    rw [one_div]; exact ENNReal.inv_mul_cancel (a := (4 : ENNReal)) (by norm_num) (by norm_num)⟩
  have _ : IsProbabilityMeasure μ := hμProb
  have _ : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have hMeasA₀ : Measurable a₀ := measurable_of_finite a₀
  have hMeasA : ∀ k, Measurable (a k) := fun k ↦ hMeasA₀.comp (measurable_pi_apply k)
  have hIndep : ProbabilityTheory.iIndepFun a P :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 9 ↦ μ)
      (X := fun (_ : Fin 9) (x : Fin 4) ↦ a₀ x) fun _ ↦ hMeasA₀.aemeasurable
  have hIdent : ∀ k, ProbabilityTheory.IdentDistrib (a k) a₀ P μ := fun k ↦
    { aemeasurable_fst := (hMeasA k).aemeasurable, aemeasurable_snd := hMeasA₀.aemeasurable
      map_eq := by
        change P.map (a₀ ∘ fun ω : Fin 9 → Fin 4 ↦ ω k) = μ.map a₀
        rw [← Measure.map_map hMeasA₀ (measurable_pi_apply k),
          (MeasureTheory.measurePreserving_eval (fun _ : Fin 9 ↦ μ) k).map_eq] }
  have hIntFin : ∀ f : Fin 4 → ℝ, ∫ x, f x ∂μ = (1 / 4 : ℝ) * ∑ x : Fin 4, f x := fun f ↦ by
    rw [show μ = (1 / 4 : ENNReal) • Measure.count from rfl, integral_smul_measure,
      MeasureTheory.integral_count]; simp [ENNReal.toReal_inv]
  have hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)) := fun _ _ ↦ Integrable.of_finite
  have hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)) :=
    fun _ _ ↦ Integrable.of_finite
  have hH1 : covMatrix μ a₀ = 1 := by
    ext i j; fin_cases i; fin_cases j; rw [covMatrix_apply, hIntFin, Fin.sum_univ_four]
    norm_num [a₀]
  have hPos : (covMatrix μ a₀).PosDef := hH1 ▸ PosDef.one
  have hExpFour : ∀ f : Fin 4 → ℝ, f 0 = 4 →
      expectMat μ (fun ω ↦ f ω • outer (a₀ ω) (a₀ ω)) = (4 : ℝ) • 1 := fun f hf ↦ by
    ext i j; fin_cases i; fin_cases j; rw [expectMat_apply, hIntFin, Fin.sum_univ_four]
    norm_num [a₀, hf]
  obtain ⟨hEig1, hOuter1⟩ := eig1_one_and_outer_one hPos hH1
  have hVar1 : expectMat μ (fun ω ↦ (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω)) * (1 : Mat 1) *
      (covMatrix μ a₀ - outer (a₀ ω) (a₀ ω))) = (3 : ℝ) • 1 := by
    rw [expectMat_centered_outer_mul μ a₀ 1 hCov hFourth, hH1, Matrix.mul_one, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.sub_apply, expectMat_apply, outer_mul_mat_mul_outer, quadForm_one,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
    rw [hIntFin, Fin.sum_univ_four]; simp [norm_sq_eq_sum, a₀]; norm_num
  have hAL : ∀ i, α * hPos.isHermitian.eigenvalues i < 1 := fun i ↦ by rw [hEig1 i]; norm_num [α]
  have hBL : ∀ i, β * hPos.isHermitian.eigenvalues i < 1 := fun i ↦ by rw [hEig1 i]; norm_num [β]
  refine ⟨hμProb, inferInstance, hIndep, hIdent, hPos,
    by rw [hH1, show L • (1 : Mat 1) = 1 by norm_num [L]],
    hCov, hFourth, (fun _ _ ↦ Integrable.of_finite), Integrable.of_finite,
    fun x ↦ by
      simp only [popRisk_def, xStar, b₀, inner_zero_left, sub_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, mul_zero]
      exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _),
    by rw [hasFourthMoment_iff, hH1, hExpFour _ (by simp [norm_sq_eq_sum, a₀]; norm_num),
      show R ^ 2 = 4 by norm_num [R]],
    by rw [hasNoiseCovariance_iff]
       have hZ : (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)) =
           fun _ ↦ 0 := by ext ω i j; simp [noiseEta_def, xStar, b₀]
       rw [hZ, expectMat_zero, show σ ^ 2 • covMatrix μ a₀ = 0 by simp [σ]],
    by rw [hasStatConditionNumber_iff, hH1,
      hExpFour _ (by simp [quadForm_one, norm_sq_eq_sum, a₀]; norm_num),
      show κTil = 4 by norm_num [κTil]],
    by norm_num [α], by norm_num [α, L], by norm_num [β], by norm_num [β, L],
    by norm_num [α, β, R], by norm_num [α, β, κTil], fun hLe ↦ ?_, fun hLe ↦ ?_⟩
  · rw [opMMinibatch_eq_smul_opM P μ (by norm_num) a a₀ α β hIndep hIdent hCov hFourth]
      at hLe
    have hDiag := hLe.diag_mono (Sum.inr 0)
    rw [invOneSubOpTil_xiMat_eq (α := α) (β := β) hPos (by norm_num [α]) (by norm_num [β]) hAL hBL,
      opM_eq_kron2_sumBlocks] at hDiag
    rw [show (∑ i : Fin 1, kron2 ((hPos.isHermitian.eigenvalues i)⁻¹ •
          seriesLimitAleph (α * hPos.isHermitian.eigenvalues i)
            (β * hPos.isHermitian.eigenvalues i))
          (outer (hPos.isHermitian.eigenvectorBasis i)
            (hPos.isHermitian.eigenvectorBasis i))).toBlocks₁₁ + _ + _ + _ =
        (17 / 7 : ℝ) • (1 : Mat 1) by
      ext i j; fin_cases i; fin_cases j
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hEig1 0, hOuter1]
      simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, kron2_def, seriesLimitAleph_def]
      norm_num [α, β]] at hDiag
    simp_rw [Matrix.mul_smul, Matrix.smul_mul] at hDiag; rw [expectMat_smul, hVar1] at hDiag
    simp [xiMat_def, kron2_def, alephMat_apply_one_one, hH1] at hDiag; norm_num [α, β] at hDiag
  · rw [opMMinibatchAdj_eq_smul_opMAdj P μ (by norm_num) a a₀ α β hIndep hIdent hCov
      hFourth] at hLe
    have hDiag := hLe.diag_mono (Sum.inl 0)
    rw [opMAdj_invOneSubOpTilAdj_upsilonMat_eq (α := α) (β := β) μ a₀ hPos hCov hFourth
      (by norm_num [α]) (by norm_num [β]) hAL hBL] at hDiag
    simp only [Matrix.smul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hOuter1, hEig1 0, upsilonMat_def, kron2_def, fromBlocks_apply₁₁, smul_eq_mul,
      onesMat2_apply] at hDiag
    have hVar1' := hVar1; rw [hH1] at hVar1'; rw [hH1, hVar1'] at hDiag
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] at hDiag
    norm_num [α, β] at hDiag
end Papers.arxiv_2203_01744
end
