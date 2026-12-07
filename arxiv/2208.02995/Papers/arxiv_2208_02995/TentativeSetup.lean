module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Janna, Andrea Franceschini,
   Jacob B. Schroder, and Luke Olson, "Parallel Energy-Minimization Prolongation for Algebraic
   Multigrid", arXiv:2208.02995v1, https://arxiv.org/abs/2208.02995v1 (SIAM J. Sci. Comput.,
   2023-09-26, DOI: https://doi.org/10.1137/22m1513794). Original paper copyright (c) 2022-2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspacePreconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Functional
public import Papers.arxiv_2208_02995.ConstrainedMinimization

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Tentative Prolongation Setup, Repaired Thin-QR/SVD Null-Space Projectors, and Erratum 2

Formalizes Section 3.2 of Janna, Franceschini, Schroder, and
Olson (`arXiv:2208.02995v1`): local residuals, `maxvol`, `PTENT_setup`, repaired thin-QR/SVD
branches of `EMIN-SetUp`, global assembly of $\Pi_B$ and $P_0$, and Erratum 2 counterexamples.

## Main declarations

- **Local residual & `maxvol`**: `localConstraintBlock_transpose_mulVec_add_eq_iff`,
  `weightedMinNormSolPinv_one_eq_pinv_mulVec`, `weightedMinNormSol_one_eq_pinv_mulVec`,
  `maxvolSparseSol`, `support_maxvolSparseSol_subset`,
  `localConstraintBlock_transpose_mulVec_maxvolSparseSol`, `maxvol_localConstraintBlock_iff`,
  `exists_maxvol_selection_of_injective` (in `Papers.«arxiv-2208.02995»`).
- **`PTENT_setup` & thin-QR/SVD branches**: `ptentSetupLoop`, `ptentSetupDist`, `ptentSetupRow`,
  `ptentSetupWeights`, `ptentSetupDist_le`, `ptentSetupRow_correct_of_mem_range`,
  `ptentSetupRow_correct_of_maxvol`, `ptentSetupWeights_mul_eq`, `localConstraintBlockFin`,
  `thinQRFactorQ`, `thinQRFactorR`, `thinQRProj`, `thinQRCorr`, `isUnit_thinQRFactorR`,
  `thinQRProj_eq_nullSpaceProj`, `thinQRProj_isSymm`, `thinQRProj_mul_self`,
  `range_mulVecLin_thinQRProj`, `thinQRCorr_eq_weightedMinNormSol`, `thinQRCorr_eq_pinv_mulVec`,
  `transpose_mulVec_thinQRCorr`, `existsUnique_minNorm_of_thinQRCorr`,
  `transpose_mulVec_add_thinQRCorr`, `svdRangeCols`, `svdSigmaPinvTranspose`, `svdProj`, `svdCorr`,
  `isUnitaryCols_svdRangeCols`, `range_mulVecLin_svdRangeCols`, `svdProj_eq_nullSpaceProj`,
  `svdCorr_eq_pinv_mulVec`, `isLeastSquaresSol_svdCorr`, `minNorm_svdCorr_of_isLeastSquaresSol`,
  `transpose_mulVec_svdCorr_eq_iff`, `isLeastSquaresSol_add_svdCorr`.
- **Global assembly, Erratum 2, & witness**: `eminSetupLocalProj`, `eminSetupLocalCorr`,
  `globalSetupProj`, `eminSetupWeights`, `globalSetupProj_eq_nullSpaceProj`,
  `globalSetupProj_eq_one_sub_gram`, `globalSetupProj_isSymm`, `globalSetupProj_mul_self`,
  `transpose_constraintMatrix_mul_globalSetupProj`, `range_mulVecLin_globalSetupProj`,
  `eminSetupWeights_mul_eq_of_feasible`, `eminSetupWeights_unconditional_leastSquares`,
  `erratum_qr_transpose_mismatch_fin_two`, `erratum_svd_branch_and_formula_mismatch`,
  `tentative_and_emin_setup_fin_three_witness`.

## Source correspondence & formalization notes

- `EMIN.tex`, Section 3.2: (3.24)/`maxvol` (`314-341`),
  Algorithm 1 `PTENT_setup` (`356-381`), (3.25)–(3.26) (`400-427`), thin-QR
  (`428-450, 495-502`), SVD (`455-476, 503-508`), global assembly (`400-403, 478-515`).
- **Local QR/SVD orientation note** (`EMIN.tex:413-515`): for `n_l × m_l` `B_i = Q R` (`n_l ≥ m_l`),
  solving `B_i^T δ = r` requires `δ = Q R^{-T} r` (not `R^{-1} Q^T r`); transposing to
  `V_c(\mathcal{J}_i,:)^T` breaks `n_l ≥ m_l` and gives an `m_l × m_l` SVD projector,
  while for `n_l < m_l`, `(B_i^T)^+ r = U (Σ^T)^† V^T r` (not `V Σ^† U^T r`).
-/

public section
namespace Papers.arxiv_2208_02995
open Matrix

/-! ### 1. Local near-kernel residual, `maxvol` sparse selection, and `PTENT_setup` -/

section LocalResidualAndMaxvol
variable {F C K : Type*}

/-- **Local residual equivalence**:
`B_iᵀ *ᵥ (w₀ + δ) = v_i ↔ B_iᵀ *ᵥ δ = v_i - B_iᵀ *ᵥ w₀`. -/
theorem localConstraintBlock_transpose_mulVec_add_eq_iff [Fintype C] [DecidableEq F]
    [DecidableEq C] (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F)
    (w₀ δ : {c : C // (i, c) ∈ pat} → ℝ) (v_i : K → ℝ) :
    (localConstraintBlock V_c pat i)ᵀ *ᵥ (w₀ + δ) = v_i ↔
      (localConstraintBlock V_c pat i)ᵀ *ᵥ δ = v_i - (localConstraintBlock V_c pat i)ᵀ *ᵥ w₀ := by
  rw [Matrix.mulVec_add, add_comm, eq_sub_iff_add_eq]
/-- For unit weight `W = 1`, `Matrix.weightedMinNormSolPinv 1 C d` equals `C.pinv *ᵥ d`. -/
theorem weightedMinNormSolPinv_one_eq_pinv_mulVec {k n : Type*} [Fintype k] [Fintype n]
    [DecidableEq n] (C : Matrix k n ℝ) (d : k → ℝ) :
    Matrix.weightedMinNormSolPinv (1 : Matrix n n ℝ) C d = C.pinv *ᵥ d := by
  rw [Matrix.weightedMinNormSolPinv_def, Matrix.mul_one, Matrix.one_mul]
  have h1 : (Cᵀ * (C * Cᵀ).pinv)ᵀ = Cᵀ.pinv := by
    rw [Matrix.transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.pinv_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    exact Matrix.pinv_transpose_mul_self_mul_transpose Cᵀ
  have h2 : Cᵀ.pinvᵀ = C.pinv := by
    have hp := Matrix.pinv_conjTranspose Cᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose] at hp; exact hp.symm
  rw [← Matrix.transpose_transpose (Cᵀ * (C * Cᵀ).pinv), h1, h2]
/-- When `C.vecMul` is injective, `Matrix.weightedMinNormSol 1 C d` equals `C.pinv *ᵥ d`. -/
theorem weightedMinNormSol_one_eq_pinv_mulVec {k n : Type*} [Fintype k] [DecidableEq k]
    [Fintype n] [DecidableEq n] {C : Matrix k n ℝ} (hC : Function.Injective C.vecMul) (d : k → ℝ) :
    Matrix.weightedMinNormSol (1 : Matrix n n ℝ) C d = C.pinv *ᵥ d := by
  have hCW : IsUnit (C * (1 : Matrix n n ℝ) * Cᵀ) := by
    rw [Matrix.mul_one]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective C).mpr hC
  rw [← Matrix.weightedMinNormSolPinv_eq_weightedMinNormSol hCW,
    weightedMinNormSolPinv_one_eq_pinv_mulVec]
/-- Sparse weight vector on `{c : C // (i, c) ∈ pat}` solving
`((localConstraintBlock V_c pat i).submatrix I id)ᵀ *ᵥ u = v_i` and extending by `0`. -/
noncomputable def maxvolSparseSol [Fintype K] [DecidableEq K] [DecidableEq C]
    (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F)
    (I : K → {c : C // (i, c) ∈ pat}) (v_i : K → ℝ) : {c : C // (i, c) ∈ pat} → ℝ :=
  let u := (((localConstraintBlock V_c pat i).submatrix I id)ᵀ)⁻¹ *ᵥ v_i
  fun c ↦ ∑ k : K, if I k = c then u k else 0
theorem maxvolSparseSol_def [Fintype K] [DecidableEq K] [DecidableEq C] (V_c : Matrix C K ℝ)
    (pat : Finset (F × C)) (i : F) (I : K → {c : C // (i, c) ∈ pat}) (v_i : K → ℝ) :
    maxvolSparseSol V_c pat i I v_i =
      let u := (((localConstraintBlock V_c pat i).submatrix I id)ᵀ)⁻¹ *ᵥ v_i
      fun c ↦ ∑ k : K, if I k = c then u k else 0 := by rfl
@[simp, grind =] theorem maxvolSparseSol_apply_of_notMem_range [Fintype K] [DecidableEq K]
    [DecidableEq C] (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F)
    (I : K → {c : C // (i, c) ∈ pat}) (v_i : K → ℝ) {c : {c : C // (i, c) ∈ pat}}
    (hc : c ∉ Set.range I) : maxvolSparseSol V_c pat i I v_i c = 0 := by
  rw [maxvolSparseSol_def]
  exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun hk ↦ absurd ⟨k, hk⟩ hc)
/-- The support of `maxvolSparseSol V_c pat i I v_i` is contained in `Set.range I`. -/
theorem support_maxvolSparseSol_subset [Fintype K] [DecidableEq K] [DecidableEq C]
    (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F)
    (I : K → {c : C // (i, c) ∈ pat}) (v_i : K → ℝ) :
    Function.support (maxvolSparseSol V_c pat i I v_i) ⊆ Set.range I := fun _ hc ↦ by
  by_contra hc_not; exact hc (maxvolSparseSol_apply_of_notMem_range V_c pat i I v_i hc_not)
private lemma injective_of_isUnit_det_submatrix {J K : Type*} [Fintype K] [DecidableEq K]
    {H : Matrix J K ℝ} {I : K → J} (hI : IsUnit (H.submatrix I id).det) : Function.Injective I := by
  classical
  intro k₁ k₂ hk; by_contra hne
  have hunitT : IsUnit (H.submatrix I id)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]; exact hI
  let x : K → ℝ := Pi.single k₁ 1 - Pi.single k₂ 1
  have hx0 : (H.submatrix I id)ᵀ *ᵥ x = 0 := by
    ext l; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
      id_eq, Pi.sub_apply, x, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]; simp [hk]
  have hx_eq : x = 0 := Matrix.mulVec_injective_of_isUnit hunitT (by simpa using hx0)
  have hx1 := congr_fun hx_eq k₁; simp [x, hne] at hx1
/-- On indices `I k` of a nonsingular submatrix, `maxvolSparseSol` evaluates to
`((B_i.submatrix I id)ᵀ)⁻¹ *ᵥ v_i` at `k`. -/
theorem maxvolSparseSol_apply_self [Fintype K] [DecidableEq K] [DecidableEq C]
    (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F) {I : K → {c : C // (i, c) ∈ pat}}
    (hI : IsUnit ((localConstraintBlock V_c pat i).submatrix I id).det) (v_i : K → ℝ) (k : K) :
    maxvolSparseSol V_c pat i I v_i (I k) =
      ((((localConstraintBlock V_c pat i).submatrix I id)ᵀ)⁻¹ *ᵥ v_i) k := by
  have hinj := injective_of_isUnit_det_submatrix hI; rw [maxvolSparseSol_def]
  exact (Finset.sum_eq_single k (fun _ _ hk' ↦ ite_eq_right fun heq ↦ hk' (hinj heq))
    (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans (ite_eq_left rfl)
/-- **Exact local near-kernel solve from a nonsingular / `maxvol` submatrix**:
`maxvolSparseSol` solves `B_iᵀ *ᵥ w = v_i` with zero residual norm. -/
theorem localConstraintBlock_transpose_mulVec_maxvolSparseSol [Fintype C] [Fintype K]
    [DecidableEq F] [DecidableEq C] [DecidableEq K] (V_c : Matrix C K ℝ) (pat : Finset (F × C))
    (i : F) {I : K → {c : C // (i, c) ∈ pat}}
    (hI : IsUnit ((localConstraintBlock V_c pat i).submatrix I id).det) (v_i : K → ℝ) :
    let B_i := localConstraintBlock V_c pat i; let w := maxvolSparseSol V_c pat i I v_i
    B_iᵀ *ᵥ w = v_i ∧ ‖WithLp.toLp 2 (v_i - B_iᵀ *ᵥ w)‖ = 0 ∧
      v_i ∈ LinearMap.range B_iᵀ.mulVecLin := by
  intro B_i w; let u := ((B_i.submatrix I id)ᵀ)⁻¹ *ᵥ v_i
  have hmul : B_iᵀ *ᵥ w = (B_i.submatrix I id)ᵀ *ᵥ u := by
    ext l; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
      id_eq, w, maxvolSparseSol_def]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single (I k) (fun _ _ hc ↦ by simp [Ne.symm hc])
      (fun h ↦ absurd (Finset.mem_univ (I k)) h)]; simp only [↓reduceIte]; rfl
  have hdetT : IsUnit ((B_i.submatrix I id)ᵀ).det := by simpa only [Matrix.det_transpose] using hI
  have hw_eq : B_iᵀ *ᵥ w = v_i := by
    rw [hmul, show u = ((B_i.submatrix I id)ᵀ)⁻¹ *ᵥ v_i from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
  exact ⟨hw_eq, by rw [hw_eq, sub_self]; simp, ⟨w, hw_eq⟩⟩
/-- **`maxvol` characterization bridge** for `B_i = localConstraintBlock V_c pat i`. -/
theorem maxvol_localConstraintBlock_iff [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C]
    [DecidableEq K] (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F)
    (I : K → {c : C // (i, c) ∈ pat})
    (hdet : ((localConstraintBlock V_c pat i).submatrix I id).det ≠ 0) :
    let B_i := localConstraintBlock V_c pat i
    ((∀ c' k, |(B_i.submatrix (Function.update I k c') id).det| ≤ |(B_i.submatrix I id).det|) ↔
        ∀ c' k, |Matrix.maxvolCoeff B_i I c' k| ≤ 1) ∧
      Matrix.maxvolCoeff B_i I * B_i.submatrix I id = B_i ∧
      (∀ v_i : K → ℝ, Function.support (maxvolSparseSol V_c pat i I v_i) ⊆ Set.range I ∧
        B_iᵀ *ᵥ maxvolSparseSol V_c pat i I v_i = v_i) :=
  ⟨Matrix.forall_abs_det_submatrix_update_le_iff _ I hdet,
    Matrix.maxvolCoeff_mul_submatrix _ I hdet.isUnit,
    fun v_i ↦ ⟨support_maxvolSparseSol_subset V_c pat i I v_i,
      (localConstraintBlock_transpose_mulVec_maxvolSparseSol V_c pat i hdet.isUnit v_i).1⟩⟩
/-- **Existence of a `maxvol`-optimal sparse basis** whenever `B_i.mulVec` is injective. -/
theorem exists_maxvol_selection_of_injective [Fintype K] [DecidableEq K]
    (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F)
    (hinj : Function.Injective (localConstraintBlock V_c pat i).mulVec) :
    let B_i := localConstraintBlock V_c pat i
    ∃ I : K → {c : C // (i, c) ∈ pat}, Function.Injective I ∧ IsUnit (B_i.submatrix I id).det ∧
      ∀ c' k, |Matrix.maxvolCoeff B_i I c' k| ≤ 1 := by
  classical
  intro B_i
  have hFin : Finite {c : C // (i, c) ∈ pat} := Finite.of_injective
    (fun c : {c : C // (i, c) ∈ pat} ↦ (⟨(i, c.1), c.2⟩ : pat))
    fun _ _ h ↦ Subtype.ext (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).2
  have := Fintype.ofFinite {c : C // (i, c) ∈ pat}
  have hli : LinearIndependent ℝ B_iᵀ.row := by
    rw [Matrix.row_transpose]; exact Matrix.mulVec_injective_iff.mp hinj
  obtain ⟨e₀, he₀⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hli
  have he₀' : (B_i.submatrix e₀ id).det ≠ 0 := by
    rwa [← Matrix.det_transpose, Matrix.transpose_submatrix]
  obtain ⟨I, _, hI_max⟩ := Finset.exists_max_image
    (Finset.univ : Finset (K → {c : C // (i, c) ∈ pat}))
    (fun J ↦ |(B_i.submatrix J id).det|) ⟨e₀, Finset.mem_univ _⟩
  have hdetI : (B_i.submatrix I id).det ≠ 0 := fun h0 ↦
    (abs_pos.mpr he₀').not_ge (by simpa [h0] using hI_max (e₀ : K → _) (Finset.mem_univ _))
  refine ⟨I, injective_of_isUnit_det_submatrix hdetI.isUnit, hdetI.isUnit, ?_⟩
  rw [← Matrix.forall_abs_det_submatrix_update_le_iff B_i I hdetI]
  exact fun c' k ↦ hI_max (Function.update I k c') (Finset.mem_univ _)
end LocalResidualAndMaxvol

section PtentSetup
variable {F C K : Type*} [Fintype F] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C]

/-- Recursive neighborhood-expansion search step for `PTENT_setup`. -/
noncomputable def ptentSetupLoop (V_c : Matrix C K ℝ) (pat₀ : Finset (F × C))
    (S : Matrix F F ℝ) (l_max : ℕ) (i : F) (v_i : K → ℝ) (l : ℕ) : ℕ × (C → ℝ) :=
  let pat_l := expandedPattern pat₀ S l; let B_l := localConstraintBlock V_c pat_l i
  let w_l := Matrix.weightedMinNormSolPinv (1 : Matrix _ _ ℝ) B_lᵀ v_i
  let row_l : C → ℝ := fun c ↦ if h : (i, c) ∈ pat_l then w_l ⟨c, h⟩ else 0
  if ‖WithLp.toLp 2 (v_i - B_lᵀ *ᵥ w_l)‖ = 0 ∨ l_max ≤ l then (l, row_l)
  else ptentSetupLoop V_c pat₀ S l_max i v_i (l + 1)
termination_by l_max - l
decreasing_by exact Nat.sub_lt_sub_left (not_le.mp fun h ↦ by simp_all) (Nat.lt_succ_self l)

theorem ptentSetupLoop_def (V_c : Matrix C K ℝ) (pat₀ : Finset (F × C))
    (S : Matrix F F ℝ) (l_max : ℕ) (i : F) (v_i : K → ℝ) (l : ℕ) :
    ptentSetupLoop V_c pat₀ S l_max i v_i l =
      let pat_l := expandedPattern pat₀ S l; let B_l := localConstraintBlock V_c pat_l i
      let w_l := Matrix.weightedMinNormSolPinv (1 : Matrix _ _ ℝ) B_lᵀ v_i
      let row_l : C → ℝ := fun c ↦ if h : (i, c) ∈ pat_l then w_l ⟨c, h⟩ else 0
      if ‖WithLp.toLp 2 (v_i - B_lᵀ *ᵥ w_l)‖ = 0 ∨ l_max ≤ l then (l, row_l)
      else ptentSetupLoop V_c pat₀ S l_max i v_i (l + 1) := by
  conv_lhs => rw [ptentSetupLoop]

/-- Expansion distance `l*` selected for fine row `i` by `PTENT_setup`. -/
noncomputable def ptentSetupDist (V_c : Matrix C K ℝ) (pat₀ : Finset (F × C))
    (S : Matrix F F ℝ) (l_max : ℕ) (i : F) (v_i : K → ℝ) : ℕ :=
  if l_max = 0 then 0 else (ptentSetupLoop V_c pat₀ S l_max i v_i 1).1
theorem ptentSetupDist_def (V_c : Matrix C K ℝ) (pat₀ : Finset (F × C)) (S : Matrix F F ℝ)
    (l_max : ℕ) (i : F) (v_i : K → ℝ) : ptentSetupDist V_c pat₀ S l_max i v_i =
      if l_max = 0 then 0 else (ptentSetupLoop V_c pat₀ S l_max i v_i 1).1 := by rfl

/-- Tentative prolongation row `w^T` produced for fine row `i` by `PTENT_setup`. -/
noncomputable def ptentSetupRow (V_c : Matrix C K ℝ) (pat₀ : Finset (F × C))
    (S : Matrix F F ℝ) (l_max : ℕ) (i : F) (v_i : K → ℝ) : C → ℝ :=
  if l_max = 0 then 0 else (ptentSetupLoop V_c pat₀ S l_max i v_i 1).2
theorem ptentSetupRow_def (V_c : Matrix C K ℝ) (pat₀ : Finset (F × C)) (S : Matrix F F ℝ)
    (l_max : ℕ) (i : F) (v_i : K → ℝ) : ptentSetupRow V_c pat₀ S l_max i v_i =
      if l_max = 0 then 0 else (ptentSetupLoop V_c pat₀ S l_max i v_i 1).2 := by rfl

/-- Initial tentative prolongation weight matrix $\widehat{W}_0$ assembled by `PTENT_setup`. -/
noncomputable def ptentSetupWeights (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ)
    (pat₀ : Finset (F × C)) (S : Matrix F F ℝ) (l_max : ℕ) : Matrix F C ℝ :=
  Matrix.of fun i ↦ ptentSetupRow V_c pat₀ S l_max i (fun k ↦ V_f i k)
theorem ptentSetupWeights_def (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) (pat₀ : Finset (F × C))
    (S : Matrix F F ℝ) (l_max : ℕ) : ptentSetupWeights V_c V_f pat₀ S l_max =
      Matrix.of fun i ↦ ptentSetupRow V_c pat₀ S l_max i (fun k ↦ V_f i k) := by rfl
@[simp, grind =] theorem ptentSetupWeights_apply (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ)
    (pat₀ : Finset (F × C)) (S : Matrix F F ℝ) (l_max : ℕ) (i : F) (c : C) :
    ptentSetupWeights V_c V_f pat₀ S l_max i c =
      ptentSetupRow V_c pat₀ S l_max i (fun k ↦ V_f i k) c := by rfl

private lemma ptentSetupLoop_bounds (V_c : Matrix C K ℝ) (pat₀ : Finset (F × C))
    (S : Matrix F F ℝ) (l_max : ℕ) (i : F) (v_i : K → ℝ) {k : ℕ} (hk : k ≤ l_max) :
    ∃ lStar : ℕ, k ≤ lStar ∧ lStar ≤ l_max ∧
      ptentSetupLoop V_c pat₀ S l_max i v_i k = (lStar, fun c ↦
        if h : (i, c) ∈ expandedPattern pat₀ S lStar then
          Matrix.weightedMinNormSolPinv (1 : Matrix _ _ ℝ)
            (localConstraintBlock V_c (expandedPattern pat₀ S lStar) i)ᵀ v_i ⟨c, h⟩
        else 0) := by
  generalize hd : l_max - k = d; induction d generalizing k with
  | zero =>
    have hkl : k = l_max := by omega
    subst hkl; refine ⟨k, le_rfl, le_rfl, ?_⟩; rw [ptentSetupLoop]; simp
  | succ d ih =>
    rw [ptentSetupLoop]; split_ifs with hstop
    · exact ⟨k, le_rfl, hk, rfl⟩
    · have hlt : k < l_max := not_le.mp fun h ↦ hstop (Or.inr h)
      obtain ⟨lStar, h1, h2, h3⟩ := ih (k := k + 1) (by omega) (by omega)
      exact ⟨lStar, Nat.le_of_succ_le h1, h2, h3⟩

/-- Bounds on `ptentSetupDist` and zero-extension outside `expandedPattern pat₀ S l*`. -/
theorem ptentSetupDist_le (V_c : Matrix C K ℝ) (pat₀ : Finset (F × C)) (S : Matrix F F ℝ)
    (l_max : ℕ) (i : F) (v_i : K → ℝ) : ptentSetupDist V_c pat₀ S l_max i v_i ≤ l_max ∧
      (1 ≤ l_max → 1 ≤ ptentSetupDist V_c pat₀ S l_max i v_i) ∧
      (∀ c : C, (i, c) ∉ expandedPattern pat₀ S (ptentSetupDist V_c pat₀ S l_max i v_i) →
        ptentSetupRow V_c pat₀ S l_max i v_i c = 0) := by
  rw [ptentSetupDist_def, ptentSetupRow_def]; by_cases h0 : l_max = 0
  · subst h0; simp
  · obtain ⟨lStar, h1, h2, h3⟩ :=
      ptentSetupLoop_bounds V_c pat₀ S l_max i v_i (Nat.pos_of_ne_zero h0)
    simp only [h0, ↓reduceIte, h3]; exact ⟨h2, fun _ ↦ h1, fun c hc ↦ dite_eq_right hc⟩

private lemma ptentSetupLoop_correct (V_c : Matrix C K ℝ) (pat₀ : Finset (F × C))
    (S : Matrix F F ℝ) (l_max : ℕ) (i : F) (v_i : K → ℝ) {k l : ℕ} (hkl : k ≤ l)
    (hl : l ≤ l_max) (hrange : v_i ∈
      LinearMap.range (localConstraintBlock V_c (expandedPattern pat₀ S l) i)ᵀ.mulVecLin) :
    ∃ lStar : ℕ, k ≤ lStar ∧ lStar ≤ l ∧ ‖WithLp.toLp 2 (v_i -
        (localConstraintBlock V_c (expandedPattern pat₀ S lStar) i)ᵀ *ᵥ
          Matrix.weightedMinNormSolPinv (1 : Matrix _ _ ℝ)
            (localConstraintBlock V_c (expandedPattern pat₀ S lStar) i)ᵀ v_i)‖ = 0 ∧
      ptentSetupLoop V_c pat₀ S l_max i v_i k = (lStar, fun c ↦
        if h : (i, c) ∈ expandedPattern pat₀ S lStar then
          Matrix.weightedMinNormSolPinv (1 : Matrix _ _ ℝ)
            (localConstraintBlock V_c (expandedPattern pat₀ S lStar) i)ᵀ v_i ⟨c, h⟩
        else 0) := by
  generalize hd : l - k = d; induction d generalizing k with
  | zero =>
    have hkeq : k = l := by omega
    subst hkeq
    have hmul := Matrix.mulVec_weightedMinNormSolPinv
      (W := (1 : Matrix _ _ ℝ)) Matrix.PosDef.one hrange
    have hres0 : ‖WithLp.toLp 2 (v_i - (localConstraintBlock V_c (expandedPattern pat₀ S k) i)ᵀ *ᵥ
        Matrix.weightedMinNormSolPinv (1 : Matrix _ _ ℝ)
          (localConstraintBlock V_c (expandedPattern pat₀ S k) i)ᵀ v_i)‖ = 0 := by
      rw [hmul, sub_self]; simp
    refine ⟨k, le_rfl, le_rfl, hres0, ?_⟩; rw [ptentSetupLoop]; exact ite_eq_left (Or.inl hres0)
  | succ d ih =>
    rw [ptentSetupLoop]; split_ifs with hstop
    · rcases hstop with hres0 | hle
      · exact ⟨k, le_rfl, hkl, hres0, rfl⟩
      · omega
    · obtain ⟨lStar, h1, h2, h3, h4⟩ := ih (k := k + 1) (by omega) (by omega)
      exact ⟨lStar, Nat.le_of_succ_le h1, h2, h3, h4⟩

/-- **Rowwise loop correctness of `PTENT_setup`**: if
`v_i ∈ range (localConstraintBlock V_c (expandedPattern pat₀ S l) i)ᵀ.mulVecLin` for some
`1 ≤ l ≤ l_max`, `ptentSetupRow` stops at `1 ≤ l* ≤ l` with residual `0` and `V_cᵀ *ᵥ row = v_i`. -/
theorem ptentSetupRow_correct_of_mem_range (V_c : Matrix C K ℝ) (pat₀ : Finset (F × C))
    (S : Matrix F F ℝ) {l l_max : ℕ} (hl1 : 1 ≤ l) (hlmax : l ≤ l_max) (i : F) (v_i : K → ℝ)
    (hrange : v_i ∈
      LinearMap.range (localConstraintBlock V_c (expandedPattern pat₀ S l) i)ᵀ.mulVecLin) :
    let lStar := ptentSetupDist V_c pat₀ S l_max i v_i; let patStar := expandedPattern pat₀ S lStar
    let BStar := localConstraintBlock V_c patStar i; let row := ptentSetupRow V_c pat₀ S l_max i v_i
    1 ≤ lStar ∧ lStar ≤ l ∧
      ‖WithLp.toLp 2 (v_i - BStarᵀ *ᵥ (fun c : {c : C // (i, c) ∈ patStar} ↦ row c.1))‖ = 0 ∧
      (∀ c : C, (i, c) ∉ patStar → row c = 0) ∧ V_cᵀ *ᵥ row = v_i := by
  intro lStar patStar BStar row; have h0 : l_max ≠ 0 := by omega
  obtain ⟨kStar, h1, h2, h3, h4⟩ := ptentSetupLoop_correct V_c pat₀ S l_max i v_i hl1 hlmax hrange
  have hlStar_eq : lStar = kStar := by simp only [lStar, ptentSetupDist_def, h0, ↓reduceIte, h4]
  rw [← hlStar_eq] at h1 h2 h3 h4
  have hrow_eq : row = fun c ↦ if h : (i, c) ∈ patStar then
      Matrix.weightedMinNormSolPinv (1 : Matrix _ _ ℝ) BStarᵀ v_i ⟨c, h⟩ else 0 := by
    simp only [row, ptentSetupRow_def, h0, ↓reduceIte, h4]; rfl
  have hsub_eq : (fun c : {c : C // (i, c) ∈ patStar} ↦ row c.1) =
      Matrix.weightedMinNormSolPinv (1 : Matrix _ _ ℝ) BStarᵀ v_i := by
    ext ⟨c, hc⟩; rw [hrow_eq]; exact dite_eq_left hc
  have hmul_sub : BStarᵀ *ᵥ (fun c : {c : C // (i, c) ∈ patStar} ↦ row c.1) = v_i := by
    rw [hsub_eq]
    exact (sub_eq_zero.mp (by simpa using congrArg WithLp.ofLp (norm_eq_zero.mp h3))).symm
  have hzero : ∀ c : C, (i, c) ∉ patStar → row c = 0 := fun c hc ↦ hrow_eq ▸ dite_eq_right hc
  have hfull : V_cᵀ *ᵥ row = v_i := by
    rw [← hmul_sub]; ext k; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hsum := Fintype.sum_subtype_add_sum_subtype (fun c : C ↦ (i, c) ∈ patStar)
      (fun c ↦ V_c c k * row c)
    have hcomp0 : (∑ c : {c : C // ¬ (i, c) ∈ patStar}, V_c c.1 k * row c.1) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by rw [hzero c.1 c.2, mul_zero]
    have hsub_lcb : (∑ c : {c : C // (i, c) ∈ patStar}, BStar c k * row c.1) =
        ∑ c : {c : C // (i, c) ∈ patStar}, V_c c.1 k * row c.1 :=
      Finset.sum_congr rfl fun c _ ↦ by dsimp only [BStar]; rw [localConstraintBlock_apply]
    linarith
  exact ⟨h1, h2, by rwa [hsub_eq], hzero, hfull⟩

/-- `maxvol` specialization of `ptentSetupRow_correct_of_mem_range`. -/
theorem ptentSetupRow_correct_of_maxvol [DecidableEq K] (V_c : Matrix C K ℝ)
    (pat₀ : Finset (F × C)) (S : Matrix F F ℝ) {l l_max : ℕ} (hl1 : 1 ≤ l) (hlmax : l ≤ l_max)
    (i : F) (v_i : K → ℝ) {I : K → {c : C // (i, c) ∈ expandedPattern pat₀ S l}}
    (hI : IsUnit ((localConstraintBlock V_c (expandedPattern pat₀ S l) i).submatrix I id).det) :
    let lStar := ptentSetupDist V_c pat₀ S l_max i v_i
    let row := ptentSetupRow V_c pat₀ S l_max i v_i
    1 ≤ lStar ∧ lStar ≤ l ∧ V_cᵀ *ᵥ row = v_i := by
  have hrange := (localConstraintBlock_transpose_mulVec_maxvolSparseSol V_c
    (expandedPattern pat₀ S l) i hI v_i).2.2
  obtain ⟨h1, h2, _, _, h5⟩ := ptentSetupRow_correct_of_mem_range V_c pat₀ S hl1 hlmax i v_i hrange
  exact ⟨h1, h2, h5⟩

/-- **Global `PTENT_setup` feasibility theorem**: `ptentSetupWeights` lies in
`sparsitySubmodule ℝ (expandedPattern pat₀ S l_max)` and satisfies `W₀_hat * V_c = V_f`. -/
theorem ptentSetupWeights_mul_eq (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ)
    (pat₀ : Finset (F × C)) {S : Matrix F F ℝ} (hS : ∀ i j : F, 0 ≤ S i j)
    (hdiag : ∀ i : F, 0 < S i i) {l_max : ℕ}
    (hfeas : ∀ i : F, ∃ l : ℕ, 1 ≤ l ∧ l ≤ l_max ∧ (fun k ↦ V_f i k) ∈
      LinearMap.range (localConstraintBlock V_c (expandedPattern pat₀ S l) i)ᵀ.mulVecLin) :
    let W₀_hat := ptentSetupWeights V_c V_f pat₀ S l_max
    W₀_hat ∈ Matrix.sparsitySubmodule ℝ (expandedPattern pat₀ S l_max : Set (F × C)) ∧
      W₀_hat * V_c = V_f ∧ LinearMap.range (nearKernelMat V_f V_c).mulVecLin ≤
        LinearMap.range (prolongationMat W₀_hat).mulVecLin := by
  intro W₀_hat
  have hmem : W₀_hat ∈ Matrix.sparsitySubmodule ℝ (expandedPattern pat₀ S l_max : Set (F × C)) := by
    rw [Matrix.mem_sparsitySubmodule_iff]; intro i c hic; rw [Finset.mem_coe] at hic
    have hdist := ptentSetupDist_le V_c pat₀ S l_max i (fun k ↦ V_f i k)
    dsimp only [W₀_hat]; rw [ptentSetupWeights_apply]
    exact hdist.2.2 c fun hmem_dist ↦ hic (expandedPattern_mono pat₀ hS hdiag hdist.1 hmem_dist)
  have hmul : W₀_hat * V_c = V_f := by
    rw [mul_eq_iff_forall_row]; intro i; obtain ⟨l, hl1, hlmax, hrange⟩ := hfeas i
    exact (ptentSetupRow_correct_of_mem_range V_c pat₀ S hl1 hlmax i _ hrange).2.2.2.2
  exact ⟨hmem, hmul, range_nearKernelMat_le_range_prolongationMat_of_mul_eq hmul⟩
end PtentSetup

/-! ### 2. Repaired thin-QR branch of `EMIN_SetUp` -/

section ThinQRBranch

/-- Finite-indexed matrix representative of `localConstraintBlock V_c pat i`. -/
def localConstraintBlockFin {F C K : Type*}
    (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F) {n_l m_l : ℕ}
    (eRow : Fin n_l ≃ {c : C // (i, c) ∈ pat}) (eCol : Fin m_l ≃ K) :
    Matrix (Fin n_l) (Fin m_l) ℝ := (localConstraintBlock V_c pat i).submatrix eRow eCol
theorem localConstraintBlockFin_def {F C K : Type*}
    (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F) {n_l m_l : ℕ}
    (eRow : Fin n_l ≃ {c : C // (i, c) ∈ pat}) (eCol : Fin m_l ≃ K) :
    localConstraintBlockFin V_c pat i eRow eCol =
      (localConstraintBlock V_c pat i).submatrix eRow eCol := by rfl
@[simp, grind =] theorem localConstraintBlockFin_apply {F C K : Type*}
    (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F) {n_l m_l : ℕ}
    (eRow : Fin n_l ≃ {c : C // (i, c) ∈ pat}) (eCol : Fin m_l ≃ K) (a : Fin n_l) (b : Fin m_l) :
    localConstraintBlockFin V_c pat i eRow eCol a b = V_c (eRow a).1 (eCol b) := by
  simp [localConstraintBlockFin_def, localConstraintBlock_apply]

/-- Given thin QR `B_fin = Q * R` with `Q.IsUnitaryCols` and `IsUnit R`, `B_finᵀ.pinv = Q * Rᵀ⁻¹`.
-/
theorem thinQR_pinv_transpose_eq {n_l m_l : ℕ} {B_fin Q : Matrix (Fin n_l) (Fin m_l) ℝ}
    {R : Matrix (Fin m_l) (Fin m_l) ℝ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R)
    (hB : B_fin = Q * R) : B_finᵀ.pinv = Q * Rᵀ⁻¹ := by
  have hQTQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isUnitaryCols_iff.mp hQ)
  have hRT_det : IsUnit Rᵀ.det := by
    rw [Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]; exact hR
  have hBT : B_finᵀ = Rᵀ * Qᵀ := by rw [hB, Matrix.transpose_mul]
  have hAG : B_finᵀ * (Q * Rᵀ⁻¹) = 1 := by
    calc B_finᵀ * (Q * Rᵀ⁻¹) = Rᵀ * (Qᵀ * Q) * Rᵀ⁻¹ := by rw [hBT]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQTQ, Matrix.mul_one, Matrix.mul_nonsing_inv _ hRT_det]
  have hGA : (Q * Rᵀ⁻¹) * B_finᵀ = Q * Qᵀ := by
    calc (Q * Rᵀ⁻¹) * B_finᵀ = Q * (Rᵀ⁻¹ * Rᵀ) * Qᵀ := by rw [hBT]; simp only [Matrix.mul_assoc]
      _ = Q * Qᵀ := by rw [Matrix.nonsing_inv_mul _ hRT_det, Matrix.mul_one]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨by rw [hAG, Matrix.one_mul],
    by rw [Matrix.mul_assoc, hAG, Matrix.mul_one], by rw [hAG]; exact Matrix.isHermitian_one,
    by rw [hGA, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]⟩

/-- Given `B_fin = Q * R` with `Q.IsUnitaryCols` and `IsUnit R`,
`1 - Q * Qᵀ = B_finᵀ.nullSpaceProj`. -/
theorem thinQR_one_sub_mul_transpose_eq {n_l m_l : ℕ} {B_fin Q : Matrix (Fin n_l) (Fin m_l) ℝ}
    {R : Matrix (Fin m_l) (Fin m_l) ℝ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R)
    (hB : B_fin = Q * R) : 1 - Q * Qᵀ = B_finᵀ.nullSpaceProj := by
  have hRT_det : IsUnit Rᵀ.det := by
    rw [Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]; exact hR
  rw [Matrix.nullSpaceProj_def, thinQR_pinv_transpose_eq hQ hR hB, hB, Matrix.transpose_mul]
  congr 1; calc Q * Qᵀ = Q * (Rᵀ⁻¹ * Rᵀ) * Qᵀ := by rw [Matrix.nonsing_inv_mul _ hRT_det,
      Matrix.mul_one]
    _ = Q * Rᵀ⁻¹ * (Rᵀ * Qᵀ) := by simp only [Matrix.mul_assoc]

/-- Canonical thin-QR left orthogonal factor `Q` from `Matrix.exists_thin_qr_factorization`. -/
noncomputable def thinQRFactorQ {n_l m_l : ℕ} (B_fin : Matrix (Fin n_l) (Fin m_l) ℝ)
    (hmn : m_l ≤ n_l) : Matrix (Fin n_l) (Fin m_l) ℝ :=
  (Matrix.exists_thin_qr_factorization hmn B_fin).choose
theorem thinQRFactorQ_def {n_l m_l : ℕ} (B_fin : Matrix (Fin n_l) (Fin m_l) ℝ) (hmn : m_l ≤ n_l) :
    thinQRFactorQ B_fin hmn = (Matrix.exists_thin_qr_factorization hmn B_fin).choose := by rfl

/-- Canonical thin-QR upper-triangular factor `R` from `Matrix.exists_thin_qr_factorization`. -/
noncomputable def thinQRFactorR {n_l m_l : ℕ} (B_fin : Matrix (Fin n_l) (Fin m_l) ℝ)
    (hmn : m_l ≤ n_l) : Matrix (Fin m_l) (Fin m_l) ℝ :=
  (Matrix.exists_thin_qr_factorization hmn B_fin).choose_spec.choose
theorem thinQRFactorR_def {n_l m_l : ℕ} (B_fin : Matrix (Fin n_l) (Fin m_l) ℝ) (hmn : m_l ≤ n_l) :
    thinQRFactorR B_fin hmn =
      (Matrix.exists_thin_qr_factorization hmn B_fin).choose_spec.choose := by rfl

private lemma thinQRFactors_spec {n_l m_l : ℕ} (B_fin : Matrix (Fin n_l) (Fin m_l) ℝ)
    (hmn : m_l ≤ n_l) : (thinQRFactorQ B_fin hmn).IsUnitaryCols ∧
      (thinQRFactorR B_fin hmn).IsUpperTriangular ∧
      (∀ j : Fin m_l, 0 ≤ thinQRFactorR B_fin hmn j j) ∧
      B_fin = thinQRFactorQ B_fin hmn * thinQRFactorR B_fin hmn ∧
      (B_fin.rank = m_l → ∀ j : Fin m_l, 0 < thinQRFactorR B_fin hmn j j) :=
  (Matrix.exists_thin_qr_factorization hmn B_fin).choose_spec.choose_spec

/-- Repaired local null-space projector `Π_loc := 1 - Q * Qᵀ` from thin QR factorization. -/
noncomputable def thinQRProj {n_l m_l : ℕ} (B_fin : Matrix (Fin n_l) (Fin m_l) ℝ)
    (hmn : m_l ≤ n_l) : Matrix (Fin n_l) (Fin n_l) ℝ :=
  1 - thinQRFactorQ B_fin hmn * (thinQRFactorQ B_fin hmn)ᵀ
theorem thinQRProj_def {n_l m_l : ℕ} (B_fin : Matrix (Fin n_l) (Fin m_l) ℝ) (hmn : m_l ≤ n_l) :
    thinQRProj B_fin hmn = 1 - thinQRFactorQ B_fin hmn * (thinQRFactorQ B_fin hmn)ᵀ := by rfl

/-- Repaired minimum-norm thin-QR correction `δ_qr := Q *ᵥ (Rᵀ⁻¹ *ᵥ r)`. -/
noncomputable def thinQRCorr {n_l m_l : ℕ} (B_fin : Matrix (Fin n_l) (Fin m_l) ℝ)
    (hmn : m_l ≤ n_l) (r : Fin m_l → ℝ) : Fin n_l → ℝ :=
  thinQRFactorQ B_fin hmn *ᵥ ((thinQRFactorR B_fin hmn)ᵀ⁻¹ *ᵥ r)
theorem thinQRCorr_def {n_l m_l : ℕ} (B_fin : Matrix (Fin n_l) (Fin m_l) ℝ) (hmn : m_l ≤ n_l)
    (r : Fin m_l → ℝ) : thinQRCorr B_fin hmn r =
      thinQRFactorQ B_fin hmn *ᵥ ((thinQRFactorR B_fin hmn)ᵀ⁻¹ *ᵥ r) := by rfl

/-- Under `m_l ≤ n_l` and `B_fin.rank = m_l`, `R` is invertible (`IsUnit R`) with `0 < R j j`. -/
theorem isUnit_thinQRFactorR {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    (hmn : m_l ≤ n_l) (hrank : B_fin.rank = m_l) :
    IsUnit (thinQRFactorR B_fin hmn) ∧ ∀ j : Fin m_l, 0 < thinQRFactorR B_fin hmn j j := by
  have hspec := thinQRFactors_spec B_fin hmn
  have hR_rank : (thinQRFactorR B_fin hmn).rank = m_l := by
    have hle1 : B_fin.rank ≤ (thinQRFactorR B_fin hmn).rank := by
      conv_lhs => rw [hspec.2.2.2.1]
      exact Matrix.rank_mul_le_right _ _
    have hle2 : (thinQRFactorR B_fin hmn).rank ≤ m_l := (thinQRFactorR B_fin hmn).rank_le_width
    omega
  exact ⟨Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    (hR_rank.trans (Fintype.card_fin m_l).symm)), hspec.2.2.2.2 hrank⟩

/-- Under `m_l ≤ n_l` and `B_fin.rank = m_l`, `thinQRProj B_fin hmn = B_finᵀ.nullSpaceProj`. -/
theorem thinQRProj_eq_nullSpaceProj {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    (hmn : m_l ≤ n_l) (hrank : B_fin.rank = m_l) : thinQRProj B_fin hmn = B_finᵀ.nullSpaceProj :=
  thinQR_one_sub_mul_transpose_eq (thinQRFactors_spec B_fin hmn).1
    (isUnit_thinQRFactorR hmn hrank).1 (thinQRFactors_spec B_fin hmn).2.2.2.1

/-- `thinQRProj B_fin hmn` is symmetric (`Π_locᵀ = Π_loc`). -/
theorem thinQRProj_isSymm {n_l m_l : ℕ} (B_fin : Matrix (Fin n_l) (Fin m_l) ℝ) (hmn : m_l ≤ n_l) :
    (thinQRProj B_fin hmn).IsSymm := by
  rw [Matrix.IsSymm, thinQRProj_def, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Under `m_l ≤ n_l` and `B_fin.rank = m_l`, `thinQRProj B_fin hmn` is idempotent. -/
theorem thinQRProj_mul_self {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    (hmn : m_l ≤ n_l) (hrank : B_fin.rank = m_l) :
    thinQRProj B_fin hmn * thinQRProj B_fin hmn = thinQRProj B_fin hmn := by
  rw [thinQRProj_eq_nullSpaceProj hmn hrank, Matrix.nullSpaceProj_mul_self]
/-- Under `m_l ≤ n_l` and `B_fin.rank = m_l`, `range Π_loc = ker B_finᵀ`. -/
theorem range_mulVecLin_thinQRProj {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    (hmn : m_l ≤ n_l) (hrank : B_fin.rank = m_l) :
    LinearMap.range (thinQRProj B_fin hmn).mulVecLin = LinearMap.ker B_finᵀ.mulVecLin := by
  rw [thinQRProj_eq_nullSpaceProj hmn hrank, Matrix.range_mulVecLin_nullSpaceProj]

/-- Under `m_l ≤ n_l` and `B_fin.rank = m_l`, `thinQRCorr B_fin hmn r = B_finᵀ.pinv *ᵥ r`. -/
theorem thinQRCorr_eq_pinv_mulVec {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    (hmn : m_l ≤ n_l) (hrank : B_fin.rank = m_l) (r : Fin m_l → ℝ) :
    thinQRCorr B_fin hmn r = B_finᵀ.pinv *ᵥ r := by
  have hspec := thinQRFactors_spec B_fin hmn
  rw [thinQRCorr_def, Matrix.mulVec_mulVec,
    ← thinQR_pinv_transpose_eq hspec.1 (isUnit_thinQRFactorR hmn hrank).1 hspec.2.2.2.1]

/-- Under `m_l ≤ n_l` and `B_fin.rank = m_l`,
`thinQRCorr B_fin hmn r = Matrix.weightedMinNormSol 1 B_finᵀ r`. -/
theorem thinQRCorr_eq_weightedMinNormSol {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    (hmn : m_l ≤ n_l) (hrank : B_fin.rank = m_l) (r : Fin m_l → ℝ) :
    thinQRCorr B_fin hmn r = Matrix.weightedMinNormSol (1 : Matrix _ _ ℝ) B_finᵀ r := by
  have hvec : Function.Injective B_finᵀ.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective B_finᵀ).mp
      (by rw [Matrix.rank_transpose, hrank, Fintype.card_fin])
  rw [thinQRCorr_eq_pinv_mulVec hmn hrank, weightedMinNormSol_one_eq_pinv_mulVec hvec]

/-- Under `m_l ≤ n_l` and `B_fin.rank = m_l`, `B_finᵀ *ᵥ thinQRCorr B_fin hmn r = r`. -/
theorem transpose_mulVec_thinQRCorr {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    (hmn : m_l ≤ n_l) (hrank : B_fin.rank = m_l) (r : Fin m_l → ℝ) :
    B_finᵀ *ᵥ thinQRCorr B_fin hmn r = r := by
  have hvec : Function.Injective B_finᵀ.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective B_finᵀ).mp
      (by rw [Matrix.rank_transpose, hrank, Fintype.card_fin])
  have hCW : IsUnit (B_finᵀ * (1 : Matrix _ _ ℝ) * B_finᵀᵀ) := by
    rw [Matrix.mul_one]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective B_finᵀ).mpr hvec
  rw [thinQRCorr_eq_weightedMinNormSol hmn hrank, Matrix.mulVec_weightedMinNormSol hCW]

/-- Under `m_l ≤ n_l` and `B_fin.rank = m_l`, `δ_qr := thinQRCorr B_fin hmn r` is the unique
Euclidean minimum-norm solution to `B_finᵀ *ᵥ δ = r`. -/
theorem existsUnique_minNorm_of_thinQRCorr {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    (hmn : m_l ≤ n_l) (hrank : B_fin.rank = m_l) (r : Fin m_l → ℝ) :
    B_finᵀ *ᵥ thinQRCorr B_fin hmn r = r ∧
      (∀ δ : Fin n_l → ℝ, B_finᵀ *ᵥ δ = r →
        ‖WithLp.toLp 2 (thinQRCorr B_fin hmn r)‖ ≤ ‖WithLp.toLp 2 δ‖ ∧
          (‖WithLp.toLp 2 δ‖ = ‖WithLp.toLp 2 (thinQRCorr B_fin hmn r)‖ →
            δ = thinQRCorr B_fin hmn r)) ∧
      (∃! δ : EuclideanSpace ℝ (Fin n_l), B_finᵀ.toEuclideanLin δ = WithLp.toLp 2 r ∧
        ∀ δ' : EuclideanSpace ℝ (Fin n_l), B_finᵀ.toEuclideanLin δ' = WithLp.toLp 2 r →
          ‖δ‖ ≤ ‖δ'‖) := by
  have hsol := transpose_mulVec_thinQRCorr hmn hrank r
  have htoLp : WithLp.toLp 2 (thinQRCorr B_fin hmn r) =
      B_finᵀ.pinv.toEuclideanLin (WithLp.toLp 2 r) := by
    rw [thinQRCorr_eq_pinv_mulVec hmn hrank r, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp]
  refine ⟨hsol, fun δ hδ ↦ ?_, ?_⟩
  · have hls := Matrix.isLeastSquaresSol_of_toEuclideanLin_eq (show B_finᵀ.toEuclideanLin
        (WithLp.toLp 2 δ) = WithLp.toLp 2 r by change WithLp.toLp 2 (B_finᵀ *ᵥ δ) = _; rw [hδ])
    rw [htoLp]; exact ⟨Matrix.norm_pinv_toEuclideanLin_le hls, fun heq ↦
      congrArg WithLp.ofLp (((Matrix.norm_eq_norm_pinv_iff_eq hls).mp heq).trans htoLp.symm)⟩
  · have hpinv_sol : B_finᵀ.toEuclideanLin (WithLp.toLp 2 (thinQRCorr B_fin hmn r)) =
        WithLp.toLp 2 r := by
      change WithLp.toLp 2 (B_finᵀ *ᵥ thinQRCorr B_fin hmn r) = WithLp.toLp 2 r; rw [hsol]
    refine ⟨WithLp.toLp 2 (thinQRCorr B_fin hmn r), ⟨hpinv_sol, fun δ' hδ' ↦
      htoLp ▸ Matrix.norm_pinv_toEuclideanLin_le
        (Matrix.isLeastSquaresSol_of_toEuclideanLin_eq hδ')⟩, fun δ ⟨hδ, hmin⟩ ↦ ?_⟩
    have hls := Matrix.isLeastSquaresSol_of_toEuclideanLin_eq hδ
    have hle1 := hmin (WithLp.toLp 2 (thinQRCorr B_fin hmn r)) hpinv_sol; rw [htoLp] at hle1 ⊢
    exact (Matrix.norm_eq_norm_pinv_iff_eq hls).mp
      (le_antisymm hle1 (Matrix.norm_pinv_toEuclideanLin_le hls))

/-- Residual repair in the thin-QR branch: `B_finᵀ *ᵥ (w₀ + δ_qr) = v_i`. -/
theorem transpose_mulVec_add_thinQRCorr {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    (hmn : m_l ≤ n_l) (hrank : B_fin.rank = m_l) (w₀ : Fin n_l → ℝ) (v_i : Fin m_l → ℝ) :
    B_finᵀ *ᵥ (w₀ + thinQRCorr B_fin hmn (v_i - B_finᵀ *ᵥ w₀)) = v_i := by
  rw [Matrix.mulVec_add, transpose_mulVec_thinQRCorr hmn hrank, add_sub_cancel]
end ThinQRBranch

/-! ### 3. Repaired SVD branch of `EMIN_SetUp` -/

section SVDBranch
/-- First `k` left singular vector columns `U(:, 1:k)` of `D : Matrix.FullSVD n_l m_l`. -/
def svdRangeCols {n_l m_l : ℕ} (D : Matrix.FullSVD n_l m_l) (k : ℕ) (hk : k ≤ n_l) :
    Matrix (Fin n_l) (Fin k) ℝ := D.U.submatrix id (Fin.castLE hk)
theorem svdRangeCols_def {n_l m_l : ℕ} (D : Matrix.FullSVD n_l m_l) (k : ℕ) (hk : k ≤ n_l) :
    svdRangeCols D k hk = D.U.submatrix id (Fin.castLE hk) := by rfl
@[simp, grind =] theorem svdRangeCols_apply {n_l m_l : ℕ} (D : Matrix.FullSVD n_l m_l)
    (k : ℕ) (hk : k ≤ n_l) (i : Fin n_l) (j : Fin k) :
    svdRangeCols D k hk i j = D.U i (Fin.castLE hk j) := by rfl
/-- Truncated pseudoinverse transpose singular-value matrix `(Σᵀ)† ∈ ℝ^{n_l × m_l}`. -/
noncomputable def svdSigmaPinvTranspose {n_l m_l : ℕ} (D : Matrix.FullSVD n_l m_l) (k : ℕ) :
    Matrix (Fin n_l) (Fin m_l) ℝ :=
  Matrix.of fun i j ↦ if h : i.1 = j.1 then
    if i.1 < k then (D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩)⁻¹ else 0 else 0
theorem svdSigmaPinvTranspose_def {n_l m_l : ℕ} (D : Matrix.FullSVD n_l m_l) (k : ℕ) :
    svdSigmaPinvTranspose D k = Matrix.of fun i j ↦ if h : i.1 = j.1 then
      if i.1 < k then (D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩)⁻¹ else 0 else 0 := by rfl
@[simp, grind =] theorem svdSigmaPinvTranspose_apply {n_l m_l : ℕ} (D : Matrix.FullSVD n_l m_l)
    (k : ℕ) (i : Fin n_l) (j : Fin m_l) : svdSigmaPinvTranspose D k i j = if h : i.1 = j.1 then
      if i.1 < k then (D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩)⁻¹ else 0 else 0 := by rfl
/-- Repaired local null-space projector `1 - Q_svd * Q_svdᵀ` from full SVD factorization. -/
noncomputable def svdProj {n_l m_l : ℕ} (B_fin : Matrix (Fin n_l) (Fin m_l) ℝ)
    (D : Matrix.FullSVD n_l m_l) : Matrix (Fin n_l) (Fin n_l) ℝ :=
  let Q_svd := svdRangeCols D B_fin.rank B_fin.rank_le_height; 1 - Q_svd * Q_svdᵀ
theorem svdProj_def {n_l m_l : ℕ} (B_fin : Matrix (Fin n_l) (Fin m_l) ℝ)
    (D : Matrix.FullSVD n_l m_l) : svdProj B_fin D =
      let Q_svd := svdRangeCols D B_fin.rank B_fin.rank_le_height; 1 - Q_svd * Q_svdᵀ := by rfl
/-- Repaired SVD minimum-norm least-squares correction `δ_svd = (D.U * (Σᵀ)† * D.Vᵀ) *ᵥ r`. -/
noncomputable def svdCorr {n_l m_l : ℕ} (B_fin : Matrix (Fin n_l) (Fin m_l) ℝ)
    (D : Matrix.FullSVD n_l m_l) (r : Fin m_l → ℝ) : Fin n_l → ℝ :=
  (D.U * svdSigmaPinvTranspose D B_fin.rank * D.Vᵀ) *ᵥ r
theorem svdCorr_def {n_l m_l : ℕ} (B_fin : Matrix (Fin n_l) (Fin m_l) ℝ)
    (D : Matrix.FullSVD n_l m_l) (r : Fin m_l → ℝ) :
    svdCorr B_fin D r = (D.U * svdSigmaPinvTranspose D B_fin.rank * D.Vᵀ) *ᵥ r := by rfl

private lemma submatrix_orthogonal_isUnitaryCols {p q : ℕ} {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hq : q ≤ p) :
    (U.submatrix id (Fin.castLE hq)).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hU
  ext a b; have hab := congrFun (congrFun hUU (Fin.castLE hq a)) (Fin.castLE hq b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hq).eq_iff] using hab

private lemma fullSVD_factored_through_rank {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    {D : Matrix.FullSVD n_l m_l} (hD : D.IsFullSVD B_fin) :
    let k := B_fin.rank; let Q_svd := svdRangeCols D k B_fin.rank_le_height
    let V_svd := D.V.submatrix id (Fin.castLE B_fin.rank_le_width)
    let s_pos : Fin k → ℝ := fun j ↦
      D.s (Fin.castLE (le_min B_fin.rank_le_height B_fin.rank_le_width) j)
    (∀ j : Fin k, 0 < s_pos j) ∧ B_fin = Q_svd * Matrix.diagonal s_pos * V_svdᵀ ∧
      D.U * svdSigmaPinvTranspose D k * D.Vᵀ =
        Q_svd * Matrix.diagonal (fun j ↦ (s_pos j)⁻¹) * V_svdᵀ := by
  intro k Q_svd V_svd s_pos
  have hk_n := B_fin.rank_le_height; have hk_m := B_fin.rank_le_width
  have hk_min : k ≤ min n_l m_l := le_min hk_n hk_m; have hthin := hD.toOrderedThinSVD
  have hs_pos : ∀ j : Fin k, 0 < s_pos j := fun j ↦
    (hthin.singularValues_pos_iff_lt_rank (Fin.castLE hk_min j)).mpr j.2
  have hs_zero : ∀ j : Fin (min n_l m_l), k ≤ j.1 → D.s j = 0 := fun j hj ↦ by
    have hnot : ¬ 0 < D.s j := by
      have hpos := hthin.singularValues_pos_iff_lt_rank j
      change 0 < D.s j ↔ j.1 < k at hpos; rw [hpos]; omega
    exact le_antisymm (not_lt.mp hnot) (hD.2.2.1 j)
  have hB_eq : B_fin = Q_svd * Matrix.diagonal s_pos * V_svdᵀ := by
    have hB_thin : B_fin = D.toThin.eval := (Matrix.FullSVD.toThin_eval D).symm ▸ hD.2.2.2.2
    ext a b; rw [congrFun (congrFun hB_thin a) b, Matrix.CompactSVD.eval_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_s, Matrix.FullSVD.toThin_V, s_pos]; symm
    calc (∑ j : Fin k, Q_svd a j * D.s (Fin.castLE hk_min j) * V_svd b j)
        = ∑ j ∈ Finset.univ.filter (fun j : Fin (min n_l m_l) ↦ j.1 < k),
            D.U a (Fin.castLE (min_le_left _ _) j) * D.s j *
              D.V b (Fin.castLE (min_le_right _ _) j) :=
          Finset.sum_bij (fun j _ ↦ Fin.castLE hk_min j) (fun j _ ↦ by simp [j.2])
            (fun _ _ _ _ h ↦ Fin.castLE_injective hk_min h)
            (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            fun _ _ ↦ rfl
      _ = ∑ j : Fin (min n_l m_l), D.U a (Fin.castLE (min_le_left _ _) j) * D.s j *
            D.V b (Fin.castLE (min_le_right _ _) j) :=
          Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
            rw [hs_zero j (not_lt.mp (by simpa using hj)), mul_zero, zero_mul]
  have hpinv_eq : D.U * svdSigmaPinvTranspose D k * D.Vᵀ =
      Q_svd * Matrix.diagonal (fun j ↦ (s_pos j)⁻¹) * V_svdᵀ := by
    ext a b; rw [Matrix.mul_apply, Matrix.mul_apply]
    let f : Fin m_l → ℝ := fun c ↦ if hc : c.1 < k then
      D.U a ⟨c.1, lt_of_lt_of_le hc hk_n⟩ * (D.s ⟨c.1, lt_of_lt_of_le hc hk_min⟩)⁻¹ * D.V b c else 0
    have hinner : ∀ c : Fin m_l, (D.U * svdSigmaPinvTranspose D k) a c = if hc : c.1 < k then
        D.U a ⟨c.1, lt_of_lt_of_le hc hk_n⟩ * (D.s ⟨c.1, lt_of_lt_of_le hc hk_min⟩)⁻¹ else 0 := by
      intro c; rw [Matrix.mul_apply]; split_ifs with hc
      · rw [Finset.sum_eq_single ⟨c.1, lt_of_lt_of_le hc hk_n⟩]
        · simp [svdSigmaPinvTranspose_apply, hc]
        · intro x _ hx; simp [svdSigmaPinvTranspose_apply,
            show x.1 ≠ c.1 from fun h ↦ hx (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hxc : x.1 = c.1
        · rw [svdSigmaPinvTranspose_apply, dite_eq_left hxc,
            ite_eq_right (fun h ↦ hc (hxc ▸ h)), mul_zero]
        · simp [svdSigmaPinvTranspose_apply, hxc]
    have hterm : (∑ c : Fin m_l, (D.U * svdSigmaPinvTranspose D k) a c * D.Vᵀ c b) =
        ∑ c : Fin m_l, f c := Finset.sum_congr rfl fun c _ ↦ by
      rw [hinner c, Matrix.transpose_apply]; dsimp only [f]; split_ifs <;> simp
    have hf : (∑ c : Fin m_l, f c) = ∑ c ∈ Finset.univ.filter (fun c : Fin m_l ↦ c.1 < k), f c := by
      symm; exact Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦
        dite_eq_right fun h ↦ absurd h (by simpa using hc)
    rw [hterm, hf]; symm
    refine Finset.sum_bij (fun j _ ↦ Fin.castLE hk_m j) (fun j _ ↦ by simp [j.2])
      (fun _ _ _ _ h ↦ Fin.castLE_injective hk_m h)
      (fun c hc ↦ ⟨⟨c.1, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun j _ ↦ ?_
    dsimp only [f]; split_ifs with hlt
    · simp only [Matrix.mul_diagonal, Matrix.transpose_apply, s_pos, Q_svd, V_svd,
        svdRangeCols_apply, Matrix.submatrix_apply, id_eq]; rfl
    · exact absurd (j.2 : (Fin.castLE hk_m j).1 < k) hlt
  exact ⟨hs_pos, hB_eq, hpinv_eq⟩

private lemma diag_inv_mul_diag_eq_one {k : ℕ} {s : Fin k → ℝ} (hs : ∀ j, 0 < s j) :
    Matrix.diagonal s * Matrix.diagonal (fun j ↦ (s j)⁻¹) = 1 ∧
      Matrix.diagonal (fun j ↦ (s j)⁻¹) * Matrix.diagonal s = 1 := by
  refine ⟨?_, ?_⟩ <;>
    · rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one (n := Fin k) (α := ℝ) with j
      first | exact mul_inv_cancel₀ (hs j).ne' | exact inv_mul_cancel₀ (hs j).ne'

/-- The first `B_fin.rank` left singular vectors `Q_svd = svdRangeCols D B_fin.rank ...` have
unitary columns (`Q_svdᵀ * Q_svd = 1`). -/
theorem isUnitaryCols_svdRangeCols {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    {D : Matrix.FullSVD n_l m_l} (hD : D.IsFullSVD B_fin) :
    (svdRangeCols D B_fin.rank B_fin.rank_le_height).IsUnitaryCols :=
  submatrix_orthogonal_isUnitaryCols hD.1 B_fin.rank_le_height

/-- The range of `Q_svd = svdRangeCols D B_fin.rank ...` coincides with `range B_fin`. -/
theorem range_mulVecLin_svdRangeCols {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    {D : Matrix.FullSVD n_l m_l} (hD : D.IsFullSVD B_fin) :
    LinearMap.range (svdRangeCols D B_fin.rank B_fin.rank_le_height).mulVecLin =
      LinearMap.range B_fin.mulVecLin := by
  obtain ⟨hs_pos, hB_eq, _⟩ := fullSVD_factored_through_rank hD
  let k := B_fin.rank; let Q_svd := svdRangeCols D k B_fin.rank_le_height
  let V_svd := D.V.submatrix id (Fin.castLE B_fin.rank_le_width)
  let s_pos : Fin k → ℝ :=
    fun j ↦ D.s (Fin.castLE (le_min B_fin.rank_le_height B_fin.rank_le_width) j)
  have hVTV : V_svdᵀ * V_svd = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnitaryCols_iff.mp (submatrix_orthogonal_isUnitaryCols hD.2.1 B_fin.rank_le_width))
  have hQ_eq : Q_svd = B_fin * (V_svd * Matrix.diagonal (fun j ↦ (s_pos j)⁻¹)) := by
    have hrhs : B_fin * (V_svd * Matrix.diagonal (fun j ↦ (s_pos j)⁻¹)) =
        (Q_svd * Matrix.diagonal s_pos * V_svdᵀ) *
          (V_svd * Matrix.diagonal (fun j ↦ (s_pos j)⁻¹)) :=
      congrArg (· * (V_svd * Matrix.diagonal (fun j ↦ (s_pos j)⁻¹))) hB_eq
    calc Q_svd = Q_svd * 1 := (Matrix.mul_one Q_svd).symm
      _ = Q_svd * (Matrix.diagonal s_pos * Matrix.diagonal (fun j ↦ (s_pos j)⁻¹)) := by
          rw [(diag_inv_mul_diag_eq_one hs_pos).1]
      _ = Q_svd * (Matrix.diagonal s_pos * (V_svdᵀ * V_svd) *
            Matrix.diagonal (fun j ↦ (s_pos j)⁻¹)) := by rw [hVTV, Matrix.mul_one]
      _ = B_fin * (V_svd * Matrix.diagonal (fun j ↦ (s_pos j)⁻¹)) := by
          rw [hrhs]; simp only [Matrix.mul_assoc]
  have hB_eq' : B_fin = Q_svd * (Matrix.diagonal s_pos * V_svdᵀ) := by
    conv_lhs => rw [hB_eq, Matrix.mul_assoc]
  refine le_antisymm ?_ ?_
  · change LinearMap.range Q_svd.mulVecLin ≤ LinearMap.range B_fin.mulVecLin
    rw [hQ_eq, Matrix.mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _
  · change LinearMap.range B_fin.mulVecLin ≤ LinearMap.range Q_svd.mulVecLin
    conv_lhs => rw [hB_eq', Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

private lemma svd_pinv_and_proj_aux {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    {D : Matrix.FullSVD n_l m_l} (hD : D.IsFullSVD B_fin) :
    D.U * svdSigmaPinvTranspose D B_fin.rank * D.Vᵀ = B_finᵀ.pinv ∧
      svdProj B_fin D = B_finᵀ.nullSpaceProj := by
  obtain ⟨hs_pos, hB_eq, hpinv_eq⟩ := fullSVD_factored_through_rank hD
  let k := B_fin.rank; let Q_svd := svdRangeCols D k B_fin.rank_le_height
  let V_svd := D.V.submatrix id (Fin.castLE B_fin.rank_le_width)
  let s_pos : Fin k → ℝ :=
    fun j ↦ D.s (Fin.castLE (le_min B_fin.rank_le_height B_fin.rank_le_width) j)
  have hQTQ : Q_svdᵀ * Q_svd = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnitaryCols_iff.mp (isUnitaryCols_svdRangeCols hD))
  have hVTV : V_svdᵀ * V_svd = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnitaryCols_iff.mp (submatrix_orthogonal_isUnitaryCols hD.2.1 B_fin.rank_le_width))
  obtain ⟨hdiag1, hdiag2⟩ := diag_inv_mul_diag_eq_one hs_pos
  have hBT : B_finᵀ = V_svd * Matrix.diagonal s_pos * Q_svdᵀ := by
    conv_lhs => rw [hB_eq]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  let G := Q_svd * Matrix.diagonal (fun j ↦ (s_pos j)⁻¹) * V_svdᵀ
  have hAG : B_finᵀ * G = V_svd * V_svdᵀ := by
    calc B_finᵀ * G = V_svd * Matrix.diagonal s_pos * (Q_svdᵀ * Q_svd) *
          Matrix.diagonal (fun j ↦ (s_pos j)⁻¹) * V_svdᵀ := by
          dsimp only [G]; rw [hBT]; simp only [Matrix.mul_assoc]
      _ = V_svd * V_svdᵀ := by rw [hQTQ, Matrix.mul_one, Matrix.mul_assoc V_svd, hdiag1,
          Matrix.mul_one]
  have hGA : G * B_finᵀ = Q_svd * Q_svdᵀ := by
    calc G * B_finᵀ = Q_svd * Matrix.diagonal (fun j ↦ (s_pos j)⁻¹) * (V_svdᵀ * V_svd) *
          Matrix.diagonal s_pos * Q_svdᵀ := by
          dsimp only [G]; rw [hBT]; simp only [Matrix.mul_assoc]
      _ = Q_svd * Q_svdᵀ := by rw [hVTV, Matrix.mul_one, Matrix.mul_assoc Q_svd, hdiag2,
          Matrix.mul_one]
  have hG_pinv : G = B_finᵀ.pinv := Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr
    ⟨by calc B_finᵀ * G * B_finᵀ = V_svd * (V_svdᵀ * V_svd) * Matrix.diagonal s_pos * Q_svdᵀ := by
              rw [hAG, hBT]; simp only [Matrix.mul_assoc]
          _ = B_finᵀ := by rw [hVTV, Matrix.mul_one, hBT],
      by calc G * B_finᵀ * G = Q_svd * (Q_svdᵀ * Q_svd) * Matrix.diagonal (fun j ↦ (s_pos j)⁻¹) *
              V_svdᵀ := by rw [hGA]; dsimp only [G]; simp only [Matrix.mul_assoc]
          _ = G := by rw [hQTQ, Matrix.mul_one],
      by rw [hAG, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul, Matrix.transpose_transpose],
      by rw [hGA, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul, Matrix.transpose_transpose]⟩
  refine ⟨hpinv_eq.trans hG_pinv, ?_⟩; rw [svdProj_def, Matrix.nullSpaceProj_def, ← hG_pinv, hGA]

/-- Unconditionally for any full SVD `D.IsFullSVD B_fin`, `svdProj B_fin D = B_finᵀ.nullSpaceProj`.
-/
theorem svdProj_eq_nullSpaceProj {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    {D : Matrix.FullSVD n_l m_l} (hD : D.IsFullSVD B_fin) :
    svdProj B_fin D = B_finᵀ.nullSpaceProj := (svd_pinv_and_proj_aux hD).2

/-- Unconditionally for any full SVD `D.IsFullSVD B_fin`, `svdCorr B_fin D r = B_finᵀ.pinv *ᵥ r`.
-/
theorem svdCorr_eq_pinv_mulVec {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    {D : Matrix.FullSVD n_l m_l} (hD : D.IsFullSVD B_fin) (r : Fin m_l → ℝ) :
    svdCorr B_fin D r = B_finᵀ.pinv *ᵥ r := by rw [svdCorr_def, (svd_pinv_and_proj_aux hD).1]

/-- `svdCorr B_fin D r` is a Euclidean least-squares minimizer of `‖B_finᵀ *ᵥ δ - r‖₂`. -/
theorem isLeastSquaresSol_svdCorr {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    {D : Matrix.FullSVD n_l m_l} (hD : D.IsFullSVD B_fin) (r : Fin m_l → ℝ) :
    B_finᵀ.IsLeastSquaresSol (WithLp.toLp 2 r) (WithLp.toLp 2 (svdCorr B_fin D r)) ∧
      ∀ δ : Fin n_l → ℝ,
        ‖WithLp.toLp 2 (B_finᵀ *ᵥ svdCorr B_fin D r - r)‖ ≤ ‖WithLp.toLp 2 (B_finᵀ *ᵥ δ - r)‖ := by
  have hcorr : WithLp.toLp 2 (svdCorr B_fin D r) =
      B_finᵀ.pinv.toEuclideanLin (WithLp.toLp 2 r) := by
    rw [svdCorr_eq_pinv_mulVec hD, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  have hls := hcorr ▸ Matrix.isLeastSquaresSol_pinv B_finᵀ (WithLp.toLp 2 r)
  exact ⟨hls, fun δ ↦ hls (WithLp.toLp 2 δ)⟩

/-- Among all Euclidean least-squares minimizers of `‖B_finᵀ *ᵥ δ - r‖₂`, `svdCorr B_fin D r` has
the unique minimum Euclidean norm. -/
theorem minNorm_svdCorr_of_isLeastSquaresSol {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    {D : Matrix.FullSVD n_l m_l} (hD : D.IsFullSVD B_fin) (r : Fin m_l → ℝ) :
    (∀ δ : Fin n_l → ℝ, B_finᵀ.IsLeastSquaresSol (WithLp.toLp 2 r) (WithLp.toLp 2 δ) →
      ‖WithLp.toLp 2 (svdCorr B_fin D r)‖ ≤ ‖WithLp.toLp 2 δ‖ ∧
        (‖WithLp.toLp 2 δ‖ = ‖WithLp.toLp 2 (svdCorr B_fin D r)‖ → δ = svdCorr B_fin D r)) ∧
      (∃! δ : EuclideanSpace ℝ (Fin n_l), B_finᵀ.IsLeastSquaresSol (WithLp.toLp 2 r) δ ∧
        ∀ δ' : EuclideanSpace ℝ (Fin n_l),
          B_finᵀ.IsLeastSquaresSol (WithLp.toLp 2 r) δ' → ‖δ‖ ≤ ‖δ'‖) := by
  have hcorr : WithLp.toLp 2 (svdCorr B_fin D r) =
      B_finᵀ.pinv.toEuclideanLin (WithLp.toLp 2 r) := by
    rw [svdCorr_eq_pinv_mulVec hD, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  refine ⟨fun δ hδ ↦ ?_, Matrix.existsUnique_isLeastSquaresSol_norm_eq B_finᵀ (WithLp.toLp 2 r)⟩
  rw [hcorr]; exact ⟨Matrix.norm_pinv_toEuclideanLin_le hδ, fun heq ↦
    congrArg WithLp.ofLp (((Matrix.norm_eq_norm_pinv_iff_eq hδ).mp heq).trans hcorr.symm)⟩

/-- `B_finᵀ *ᵥ svdCorr B_fin D r = r` holds iff `r ∈ LinearMap.range B_finᵀ.mulVecLin`. -/
theorem transpose_mulVec_svdCorr_eq_iff {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    {D : Matrix.FullSVD n_l m_l} (hD : D.IsFullSVD B_fin) (r : Fin m_l → ℝ) :
    B_finᵀ *ᵥ svdCorr B_fin D r = r ↔ r ∈ LinearMap.range B_finᵀ.mulVecLin := by
  rw [svdCorr_eq_pinv_mulVec hD]; refine ⟨fun h ↦ ⟨B_finᵀ.pinv *ᵥ r, h⟩, ?_⟩
  rintro ⟨x, rfl⟩; change B_finᵀ *ᵥ (B_finᵀ.pinv *ᵥ (B_finᵀ *ᵥ x)) = B_finᵀ *ᵥ x
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]

private lemma isLeastSquaresSol_shift_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (w₀ u : n → ℝ) (v : m → ℝ) :
    M.IsLeastSquaresSol (WithLp.toLp 2 v) (WithLp.toLp 2 u) ↔
      M.IsLeastSquaresSol (WithLp.toLp 2 (v - M *ᵥ w₀)) (WithLp.toLp 2 (u - w₀)) := by
  classical
  have hshift : ∀ z : n → ℝ, M.toEuclideanLin (WithLp.toLp 2 z) - WithLp.toLp 2 v =
      M.toEuclideanLin (WithLp.toLp 2 (z - w₀)) - WithLp.toLp 2 (v - M *ᵥ w₀) := fun z ↦ by
    ext k; simp [Matrix.mulVec, dotProduct, sub_eq_add_neg]
  simp only [Matrix.isLeastSquaresSol_iff, hshift]
  exact ⟨fun h y ↦ by simpa [WithLp.toLp_add] using h (WithLp.toLp 2 (y.ofLp + w₀)),
    fun h y ↦ by simpa [WithLp.toLp_sub, sub_add_cancel] using h (WithLp.toLp 2 (y.ofLp - w₀))⟩

/-- Affine residual least-squares repair in the SVD branch:
`w₀ + svdCorr B_fin D (v_i - B_finᵀ *ᵥ w₀)` is the minimum-increment least-squares solution of
`B_finᵀ *ᵥ w ≈ v_i`. -/
theorem isLeastSquaresSol_add_svdCorr {n_l m_l : ℕ} {B_fin : Matrix (Fin n_l) (Fin m_l) ℝ}
    {D : Matrix.FullSVD n_l m_l} (hD : D.IsFullSVD B_fin) (w₀ : Fin n_l → ℝ) (v_i : Fin m_l → ℝ) :
    let w := w₀ + svdCorr B_fin D (v_i - B_finᵀ *ᵥ w₀)
    B_finᵀ.IsLeastSquaresSol (WithLp.toLp 2 v_i) (WithLp.toLp 2 w) ∧
      (∀ w' : Fin n_l → ℝ, B_finᵀ.IsLeastSquaresSol (WithLp.toLp 2 v_i) (WithLp.toLp 2 w') →
        ‖WithLp.toLp 2 (w - w₀)‖ ≤ ‖WithLp.toLp 2 (w' - w₀)‖) ∧
      (B_finᵀ *ᵥ w = v_i ↔ v_i ∈ LinearMap.range B_finᵀ.mulVecLin) := by
  intro w; let r := v_i - B_finᵀ *ᵥ w₀
  have hw_sub : w - w₀ = svdCorr B_fin D r := add_sub_cancel_left w₀ _
  refine ⟨(isLeastSquaresSol_shift_iff B_finᵀ w₀ w v_i).mpr (by
      rw [hw_sub]; exact (isLeastSquaresSol_svdCorr hD r).1),
    fun w' hw' ↦ by rw [hw_sub]; exact ((minNorm_svdCorr_of_isLeastSquaresSol hD r).1 (w' - w₀)
      ((isLeastSquaresSol_shift_iff B_finᵀ w₀ w' v_i).mp hw')).1, ?_⟩
  have hadd : B_finᵀ *ᵥ w = v_i ↔ B_finᵀ *ᵥ svdCorr B_fin D r = r := by
    dsimp only [w, r]; rw [Matrix.mulVec_add, add_comm, eq_sub_iff_add_eq]
  rw [hadd, transpose_mulVec_svdCorr_eq_iff hD r]
  refine ⟨fun ⟨δ, hδ⟩ ↦ ⟨w₀ + δ, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u - w₀, ?_⟩⟩
  · change B_finᵀ *ᵥ (w₀ + δ) = v_i
    rw [Matrix.mulVec_add, show B_finᵀ *ᵥ δ = r from hδ]; dsimp [r]; abel
  · change B_finᵀ *ᵥ (u - w₀) = r; rw [Matrix.mulVec_sub, show B_finᵀ *ᵥ u = v_i from hu]
end SVDBranch

section GlobalAssembly
private lemma pinv_submatrix_equiv {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m']
    [Fintype n'] (M : Matrix m n ℝ) (em : m' ≃ m) (en : n' ≃ n) :
    (M.submatrix em en).pinv = M.pinv.submatrix en em :=
  Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨by simp [Matrix.submatrix_mul_equiv],
    by simp [Matrix.submatrix_mul_equiv],
    by rw [Matrix.submatrix_mul_equiv, Matrix.IsHermitian, Matrix.conjTranspose_submatrix,
        (Matrix.isHermitian_mul_pinv M).eq],
    by rw [Matrix.submatrix_mul_equiv, Matrix.IsHermitian, Matrix.conjTranspose_submatrix,
        (Matrix.isHermitian_pinv_mul M).eq]⟩

private lemma nullSpaceProj_submatrix_equiv {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (M : Matrix m n ℝ) (em : m' ≃ m) (en : n' ≃ n) :
    (M.submatrix em en).nullSpaceProj = M.nullSpaceProj.submatrix en en := by
  ext a b; simp [Matrix.nullSpaceProj_def, pinv_submatrix_equiv, Matrix.submatrix_mul_equiv,
    Matrix.one_apply]

private lemma pinv_blockDiagonal' {ι : Type*} {m n : ι → Type*} [DecidableEq ι] [Fintype ι]
    [∀ i, Fintype (m i)] [∀ i, Fintype (n i)] (B : ∀ i, Matrix (m i) (n i) ℝ) :
    (Matrix.blockDiagonal' B).pinv = Matrix.blockDiagonal' (fun i ↦ (B i).pinv) :=
  Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨by simp only [← Matrix.blockDiagonal'_mul, Matrix.mul_pinv_mul_self],
      by simp only [← Matrix.blockDiagonal'_mul, Matrix.pinv_mul_self_mul_pinv],
      by rw [← Matrix.blockDiagonal'_mul, Matrix.isHermitian_blockDiagonal'_iff]
         exact fun i ↦ Matrix.isHermitian_mul_pinv (B i),
      by rw [← Matrix.blockDiagonal'_mul, Matrix.isHermitian_blockDiagonal'_iff]
         exact fun i ↦ Matrix.isHermitian_pinv_mul (B i)⟩

private lemma nullSpaceProj_blockDiagonal' {ι : Type*} {m n : ι → Type*} [DecidableEq ι] [Fintype ι]
    [∀ i, Fintype (m i)] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (B : ∀ i, Matrix (m i) (n i) ℝ) : (Matrix.blockDiagonal' B).nullSpaceProj =
      Matrix.blockDiagonal' (fun i ↦ (B i).nullSpaceProj) := by
  rw [Matrix.nullSpaceProj_def, pinv_blockDiagonal', ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_one, ← Matrix.blockDiagonal'_sub]; rfl

variable {F C K : Type*} [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C]

/-- Local `EMIN_SetUp` orthogonal null-space projector block $\Pi_{\mathbb{B}}$ at fine row `i`. -/
noncomputable def eminSetupLocalProj (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F) :
    Matrix {c : C // (i, c) ∈ pat} {c : C // (i, c) ∈ pat} ℝ :=
  let eRow := (Fintype.equivFin {c : C // (i, c) ∈ pat}).symm; let eCol := (Fintype.equivFin K).symm
  let B_fin := localConstraintBlockFin V_c pat i eRow eCol
  (if h : Fintype.card K ≤ Fintype.card {c : C // (i, c) ∈ pat} ∧
      B_fin.rank = Fintype.card K then thinQRProj B_fin h.1
    else svdProj B_fin (Matrix.canonicalFullSVD B_fin)).submatrix eRow.symm eRow.symm
theorem eminSetupLocalProj_def (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F) :
    eminSetupLocalProj V_c pat i =
      let eRow := (Fintype.equivFin {c : C // (i, c) ∈ pat}).symm
      let eCol := (Fintype.equivFin K).symm
      let B_fin := localConstraintBlockFin V_c pat i eRow eCol
      (if h : Fintype.card K ≤ Fintype.card {c : C // (i, c) ∈ pat} ∧
          B_fin.rank = Fintype.card K then thinQRProj B_fin h.1
        else svdProj B_fin (Matrix.canonicalFullSVD B_fin)).submatrix eRow.symm eRow.symm := by rfl

/-- Local `EMIN_SetUp` minimum-norm constraint correction `δ` at fine row `i`. -/
noncomputable def eminSetupLocalCorr (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F)
    (r : K → ℝ) : {c : C // (i, c) ∈ pat} → ℝ :=
  let eRow := (Fintype.equivFin {c : C // (i, c) ∈ pat}).symm; let eCol := (Fintype.equivFin K).symm
  let B_fin := localConstraintBlockFin V_c pat i eRow eCol; let r_fin := r ∘ eCol
  (if h : Fintype.card K ≤ Fintype.card {c : C // (i, c) ∈ pat} ∧
      B_fin.rank = Fintype.card K then thinQRCorr B_fin h.1 r_fin
    else svdCorr B_fin (Matrix.canonicalFullSVD B_fin) r_fin) ∘ eRow.symm
theorem eminSetupLocalCorr_def (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F) (r : K → ℝ) :
    eminSetupLocalCorr V_c pat i r =
      let eRow := (Fintype.equivFin {c : C // (i, c) ∈ pat}).symm
      let eCol := (Fintype.equivFin K).symm
      let B_fin := localConstraintBlockFin V_c pat i eRow eCol; let r_fin := r ∘ eCol
      (if h : Fintype.card K ≤ Fintype.card {c : C // (i, c) ∈ pat} ∧
          B_fin.rank = Fintype.card K then thinQRCorr B_fin h.1 r_fin
        else svdCorr B_fin (Matrix.canonicalFullSVD B_fin) r_fin) ∘ eRow.symm := by rfl

/-- `eminSetupLocalProj V_c pat i = (localConstraintBlock V_c pat i)ᵀ.nullSpaceProj`. -/
theorem eminSetupLocalProj_eq_nullSpaceProj (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F) :
    eminSetupLocalProj V_c pat i = (localConstraintBlock V_c pat i)ᵀ.nullSpaceProj := by
  let eRow := (Fintype.equivFin {c : C // (i, c) ∈ pat}).symm; let eCol := (Fintype.equivFin K).symm
  let B_fin := localConstraintBlockFin V_c pat i eRow eCol
  have hB_fin : B_finᵀ = (localConstraintBlock V_c pat i)ᵀ.submatrix eCol eRow := by
    dsimp only [B_fin]; rw [localConstraintBlockFin_def, Matrix.transpose_submatrix]
  have hproj_fin : (if h : Fintype.card K ≤ Fintype.card {c : C // (i, c) ∈ pat} ∧
      B_fin.rank = Fintype.card K then thinQRProj B_fin h.1
    else svdProj B_fin (Matrix.canonicalFullSVD B_fin)) = B_finᵀ.nullSpaceProj := by
    split_ifs with h
    · exact thinQRProj_eq_nullSpaceProj h.1 h.2
    · exact svdProj_eq_nullSpaceProj (Matrix.isFullSVD_canonicalFullSVD B_fin)
  rw [eminSetupLocalProj_def]; dsimp only
  rw [hproj_fin, hB_fin, nullSpaceProj_submatrix_equiv, Matrix.submatrix_submatrix]
  ext a b; simp [eRow]

/-- `eminSetupLocalCorr V_c pat i r = (localConstraintBlock V_c pat i)ᵀ.pinv *ᵥ r`. -/
theorem eminSetupLocalCorr_eq_pinv_mulVec (V_c : Matrix C K ℝ) (pat : Finset (F × C)) (i : F)
    (r : K → ℝ) : eminSetupLocalCorr V_c pat i r = (localConstraintBlock V_c pat i)ᵀ.pinv *ᵥ r := by
  let eRow := (Fintype.equivFin {c : C // (i, c) ∈ pat}).symm; let eCol := (Fintype.equivFin K).symm
  let B_fin := localConstraintBlockFin V_c pat i eRow eCol; let r_fin := r ∘ eCol
  have hB_fin : B_finᵀ = (localConstraintBlock V_c pat i)ᵀ.submatrix eCol eRow := by
    dsimp only [B_fin]; rw [localConstraintBlockFin_def, Matrix.transpose_submatrix]
  have hcorr_fin : (if h : Fintype.card K ≤ Fintype.card {c : C // (i, c) ∈ pat} ∧
      B_fin.rank = Fintype.card K then thinQRCorr B_fin h.1 r_fin
    else svdCorr B_fin (Matrix.canonicalFullSVD B_fin) r_fin) = B_finᵀ.pinv *ᵥ r_fin := by
    split_ifs with h
    · exact thinQRCorr_eq_pinv_mulVec h.1 h.2 r_fin
    · exact svdCorr_eq_pinv_mulVec (Matrix.isFullSVD_canonicalFullSVD B_fin) r_fin
  rw [eminSetupLocalCorr_def]; dsimp only
  rw [hcorr_fin, hB_fin, pinv_submatrix_equiv, Matrix.submatrix_mulVec_equiv]
  have hr : r_fin ∘ eCol.symm = r := by ext k; simp [r_fin, eCol]
  rw [hr]; ext c; simp [eRow]
/-- Global block-assembled null-space projector $\Pi_B$ over `PatternIdx pat`. -/
noncomputable def globalSetupProj (V_c : Matrix C K ℝ) (pat : Finset (F × C)) :
    Matrix (PatternIdx pat) (PatternIdx pat) ℝ :=
  (Matrix.blockDiagonal' (eminSetupLocalProj V_c pat)).submatrix
    (rowPartitionEquiv pat) (rowPartitionEquiv pat)
theorem globalSetupProj_def (V_c : Matrix C K ℝ) (pat : Finset (F × C)) :
    globalSetupProj V_c pat = (Matrix.blockDiagonal' (eminSetupLocalProj V_c pat)).submatrix
      (rowPartitionEquiv pat) (rowPartitionEquiv pat) := by rfl
/-- Repaired tentative prolongation weight matrix $W_0$ assembled by `EMIN_SetUp`. -/
noncomputable def eminSetupWeights (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ)
    (pat : Finset (F × C)) (W₀_start : Matrix F C ℝ) : Matrix F C ℝ :=
  weightOfVec pat fun e ↦
    let i := e.1.1; let w₀_i : {c : C // (i, c) ∈ pat} → ℝ := fun c ↦ W₀_start i c.1
    let r_i : K → ℝ := (fun k ↦ V_f i k) - (localConstraintBlock V_c pat i)ᵀ *ᵥ w₀_i
    W₀_start i e.1.2 + eminSetupLocalCorr V_c pat i r_i ⟨e.1.2, e.2⟩
theorem eminSetupWeights_def (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ) (pat : Finset (F × C))
    (W₀_start : Matrix F C ℝ) : eminSetupWeights V_c V_f pat W₀_start =
      weightOfVec pat fun e ↦
        let i := e.1.1; let w₀_i : {c : C // (i, c) ∈ pat} → ℝ := fun c ↦ W₀_start i c.1
        let r_i : K → ℝ := (fun k ↦ V_f i k) - (localConstraintBlock V_c pat i)ᵀ *ᵥ w₀_i
        W₀_start i e.1.2 + eminSetupLocalCorr V_c pat i r_i ⟨e.1.2, e.2⟩ := by rfl
@[simp, grind =] theorem eminSetupWeights_apply (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ)
    (pat : Finset (F × C)) (W₀_start : Matrix F C ℝ) (i : F) (c : C) :
    eminSetupWeights V_c V_f pat W₀_start i c =
      if h : (i, c) ∈ pat then W₀_start i c + eminSetupLocalCorr V_c pat i
        ((fun k ↦ V_f i k) - (localConstraintBlock V_c pat i)ᵀ *ᵥ fun c' ↦ W₀_start i c'.1) ⟨c, h⟩
      else 0 := by rw [eminSetupWeights_def, weightOfVec_apply]
/-- `eminSetupWeights` always lies in `Matrix.sparsitySubmodule ℝ (pat : Set (F × C))`. -/
theorem eminSetupWeights_mem_sparsitySubmodule (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ)
    (pat : Finset (F × C)) (W₀_start : Matrix F C ℝ) :
    eminSetupWeights V_c V_f pat W₀_start ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C)) := by
  rw [eminSetupWeights_def]; exact weightOfVec_mem_sparsitySubmodule pat _
/-- **Global projector identification**:
`globalSetupProj V_c pat = (constraintMatrix V_c pat)ᵀ.nullSpaceProj`. -/
theorem globalSetupProj_eq_nullSpaceProj [Fintype F] (V_c : Matrix C K ℝ) (pat : Finset (F × C)) :
    globalSetupProj V_c pat = (constraintMatrix V_c pat)ᵀ.nullSpaceProj := by
  have hB_blk : (constraintMatrix V_c pat)ᵀ =
      (Matrix.blockDiagonal' fun i ↦ (localConstraintBlock V_c pat i)ᵀ).submatrix
        (Equiv.sigmaEquivProd F K).symm (rowPartitionEquiv pat) := by
    have h := constraintMatrix_transpose_submatrix_rowPartitionEquiv V_c pat; ext ik e
    have heq := congrFun (congrFun h ((Equiv.sigmaEquivProd F K).symm ik)) (rowPartitionEquiv pat e)
    rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at heq; exact heq
  have hloc : eminSetupLocalProj V_c pat =
      fun i ↦ (localConstraintBlock V_c pat i)ᵀ.nullSpaceProj :=
    funext (eminSetupLocalProj_eq_nullSpaceProj V_c pat)
  rw [hB_blk, nullSpaceProj_submatrix_equiv, nullSpaceProj_blockDiagonal', ← hloc,
    ← globalSetupProj_def]

/-- When all local blocks have full column rank,
`globalSetupProj V_c pat = 1 - B * (Bᵀ * B)⁻¹ * Bᵀ`. -/
theorem globalSetupProj_eq_one_sub_gram [Fintype F] [DecidableEq K] (V_c : Matrix C K ℝ)
    (pat : Finset (F × C))
    (hloc : ∀ i : F, Function.Injective (localConstraintBlock V_c pat i).mulVec) :
    let B := constraintMatrix V_c pat; globalSetupProj V_c pat = 1 - B * (Bᵀ * B)⁻¹ * Bᵀ := by
  intro B; have hB := (constraintMatrix_mulVec_injective_iff V_c pat).mpr hloc
  have hBT_vec : Function.Injective Bᵀ.vecMul := fun _ _ hxy ↦
    hB (by simpa only [← Matrix.vecMul_transpose] using hxy)
  rw [globalSetupProj_eq_nullSpaceProj, Matrix.nullSpaceProj_def,
    Matrix.pinv_eq_of_vecMul_injective hBT_vec, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose]

/-- `globalSetupProj V_c pat` is symmetric (`Π_Bᵀ = Π_B`). -/
theorem globalSetupProj_isSymm [Finite F] (V_c : Matrix C K ℝ) (pat : Finset (F × C)) :
    (globalSetupProj V_c pat).IsSymm := by
  have := Fintype.ofFinite F; rw [Matrix.IsSymm, globalSetupProj_eq_nullSpaceProj,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_nullSpaceProj]

/-- `globalSetupProj V_c pat` is idempotent (`Π_B * Π_B = Π_B`). -/
theorem globalSetupProj_mul_self [Finite F] (V_c : Matrix C K ℝ) (pat : Finset (F × C)) :
    globalSetupProj V_c pat * globalSetupProj V_c pat = globalSetupProj V_c pat := by
  have := Fintype.ofFinite F; rw [globalSetupProj_eq_nullSpaceProj, Matrix.nullSpaceProj_mul_self]

/-- `(constraintMatrix V_c pat)ᵀ * globalSetupProj V_c pat = 0`. -/
theorem transpose_constraintMatrix_mul_globalSetupProj [Finite F] (V_c : Matrix C K ℝ)
    (pat : Finset (F × C)) : (constraintMatrix V_c pat)ᵀ * globalSetupProj V_c pat = 0 := by
  have := Fintype.ofFinite F; rw [globalSetupProj_eq_nullSpaceProj,
    Matrix.mul_nullSpaceProj_eq_zero]

/-- `range (globalSetupProj V_c pat).mulVecLin = ker (constraintMatrix V_c pat)ᵀ.mulVecLin`. -/
theorem range_mulVecLin_globalSetupProj [Finite F] (V_c : Matrix C K ℝ) (pat : Finset (F × C)) :
    LinearMap.range (globalSetupProj V_c pat).mulVecLin =
      LinearMap.ker (constraintMatrix V_c pat)ᵀ.mulVecLin := by
  have := Fintype.ofFinite F
  rw [globalSetupProj_eq_nullSpaceProj, Matrix.range_mulVecLin_nullSpaceProj]

/-- **Global `EMIN_SetUp` feasibility theorem**: whenever every fine row target lies in the local
row-constraint range, `eminSetupWeights` satisfies `W₀ * V_c = V_f` on `pat`. -/
theorem eminSetupWeights_mul_eq_of_feasible (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ)
    (pat : Finset (F × C)) (W₀_start : Matrix F C ℝ) (hfeas : ∀ i : F, (fun k ↦ V_f i k) ∈
      LinearMap.range (localConstraintBlock V_c pat i)ᵀ.mulVecLin) :
    let W₀ := eminSetupWeights V_c V_f pat W₀_start
    W₀ ∈ Matrix.sparsitySubmodule ℝ (pat : Set (F × C)) ∧ W₀ * V_c = V_f ∧
      (constraintMatrix V_c pat)ᵀ *ᵥ vecOfWeight pat W₀ = constraintRhs V_f ∧
      LinearMap.range (nearKernelMat V_f V_c).mulVecLin ≤
        LinearMap.range (prolongationMat W₀).mulVecLin := by
  intro W₀; have hmem := eminSetupWeights_mem_sparsitySubmodule V_c V_f pat W₀_start
  have hloc : ∀ i : F, (localConstraintBlock V_c pat i)ᵀ *ᵥ
      (fun c : {c : C // (i, c) ∈ pat} ↦ W₀ i c.1) = fun k ↦ V_f i k := by
    intro i; let B_i := localConstraintBlock V_c pat i
    let w₀_i : {c : C // (i, c) ∈ pat} → ℝ := fun c ↦ W₀_start i c.1
    let v_i : K → ℝ := fun k ↦ V_f i k; let r_i : K → ℝ := v_i - B_iᵀ *ᵥ w₀_i
    have hrow : (fun c : {c : C // (i, c) ∈ pat} ↦ W₀ i c.1) = w₀_i + B_iᵀ.pinv *ᵥ r_i := by
      ext ⟨c, hc⟩; dsimp only [W₀]; rw [eminSetupWeights_apply, dite_eq_left hc]
      simp only [Pi.add_apply, w₀_i, r_i, B_i, v_i, eminSetupLocalCorr_eq_pinv_mulVec]
    obtain ⟨u, hu⟩ := hfeas i; change B_iᵀ *ᵥ u = v_i at hu
    have hd : B_iᵀ *ᵥ (u - w₀_i) = r_i := by rw [Matrix.mulVec_sub, hu]
    change B_iᵀ *ᵥ (fun c : {c : C // (i, c) ∈ pat} ↦ W₀ i c.1) = v_i
    rw [hrow, Matrix.mulVec_add, ← hd, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_pinv_mul_self, hd, add_comm, sub_add_cancel]
  have hmul := (mul_eq_iff_forall_row W₀ V_f V_c).mpr
    ((forall_row_iff_forall_localConstraintBlock V_c V_f hmem).mpr hloc)
  exact ⟨hmem, hmul, (transpose_constraintMatrix_mulVec_eq_iff V_c V_f hmem).mpr hmul,
    range_nearKernelMat_le_range_prolongationMat_of_mul_eq hmul⟩

/-- **Unconditional rowwise least-squares optimality of `eminSetupWeights`**. -/
theorem eminSetupWeights_unconditional_leastSquares (V_c : Matrix C K ℝ) (V_f : Matrix F K ℝ)
    (pat : Finset (F × C)) (W₀_start : Matrix F C ℝ) (i : F) :
    let B_i := localConstraintBlock V_c pat i
    let w₀_i : {c : C // (i, c) ∈ pat} → ℝ := fun c ↦ W₀_start i c.1
    let v_i : K → ℝ := fun k ↦ V_f i k
    let w_i : {c : C // (i, c) ∈ pat} → ℝ :=
      fun c ↦ eminSetupWeights V_c V_f pat W₀_start i c.1
    B_iᵀ.IsLeastSquaresSol (WithLp.toLp 2 v_i) (WithLp.toLp 2 w_i) ∧
      ∀ w' : {c : C // (i, c) ∈ pat} → ℝ,
        B_iᵀ.IsLeastSquaresSol (WithLp.toLp 2 v_i) (WithLp.toLp 2 w') →
          ‖WithLp.toLp 2 (w_i - w₀_i)‖ ≤ ‖WithLp.toLp 2 (w' - w₀_i)‖ := by
  classical
  intro B_i w₀_i v_i w_i; let r_i : K → ℝ := v_i - B_iᵀ *ᵥ w₀_i
  have hw_sub : w_i - w₀_i = B_iᵀ.pinv *ᵥ r_i := by
    ext ⟨c, hc⟩; dsimp only [Pi.sub_apply, w_i, w₀_i]
    rw [eminSetupWeights_apply, dite_eq_left hc, eminSetupLocalCorr_eq_pinv_mulVec]
    exact add_sub_cancel_left _ _
  have hcorr : WithLp.toLp 2 (w_i - w₀_i) = B_iᵀ.pinv.toEuclideanLin (WithLp.toLp 2 r_i) := by
    rw [hw_sub, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  refine ⟨(isLeastSquaresSol_shift_iff B_iᵀ w₀_i w_i v_i).mpr
      (hcorr ▸ Matrix.isLeastSquaresSol_pinv B_iᵀ (WithLp.toLp 2 r_i)), fun w' hw' ↦ ?_⟩
  rw [hcorr]
  exact Matrix.norm_pinv_toEuclideanLin_le ((isLeastSquaresSol_shift_iff B_iᵀ w₀_i w' v_i).mp hw')
end GlobalAssembly

/-! ### 5. Explicit Counterexamples for Erratum 2 -/
section ErratumCounterexamples
/-- **Counterexample to the transposed `R⁻¹ * Qᵀ` QR correction formula**: for
`B_i = ![![1], ![1]] : Matrix (Fin 2) (Fin 1) ℝ`, `R⁻¹ * Qᵀ` maps `Fin 2 → ℝ` to `Fin 1 → ℝ`,
whereas `Q *ᵥ (Rᵀ⁻¹ *ᵥ r) = ![1, 1] = B_iᵀ.pinv *ᵥ r` solves `B_iᵀ *ᵥ δ = r`. -/
theorem erratum_qr_transpose_mismatch_fin_two :
    let B_i : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let Q : Matrix (Fin 2) (Fin 1) ℝ := (1 / Real.sqrt 2) • Matrix.of ![![1], ![1]]
    let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![Real.sqrt 2]]
    let r : Fin 1 → ℝ := ![2]
    Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j : Fin 1, 0 < R j j) ∧ B_i = Q * R ∧
      B_i.rank = 1 ∧ 1 ≤ 2 ∧ R⁻¹ *ᵥ r = ![Real.sqrt 2] ∧ (R⁻¹ * Qᵀ) *ᵥ ![2, 0] = ![1] ∧
      Fintype.card (Fin 1) ≠ Fintype.card (Fin 2) ∧ Q *ᵥ (Rᵀ⁻¹ *ᵥ r) = ![1, 1] ∧
      Q *ᵥ (Rᵀ⁻¹ *ᵥ r) = B_iᵀ.pinv *ᵥ r ∧ B_iᵀ *ᵥ (Q *ᵥ (Rᵀ⁻¹ *ᵥ r)) = r ∧
      1 - Q * Qᵀ = B_iᵀ.nullSpaceProj := by
  intro B_i Q R r
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := hsqrt_pos.ne'
  have hsqrt_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hQ : Q.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i; fin_cases j
    simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Fin.sum_univ_two, Matrix.one_apply_eq]
    field_simp [hsqrt_ne]; norm_num [hsqrt_sq]
  have hR_tri : R.IsUpperTriangular := fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij
  have hR_pos : ∀ j : Fin 1, 0 < R j j := fun j ↦ by fin_cases j; simp [R, hsqrt_pos]
  have hB_eq : B_i = Q * R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B_i, Q, R, Matrix.mul_apply, hsqrt_ne]
  have hR_unit : IsUnit R := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by simp [R, Matrix.det_unique, hsqrt_ne])
  have hB_rank : B_i.rank = 1 := by
    have hinj : Function.Injective B_i.mulVec := fun x y hxy ↦ by
      ext j; fin_cases j; simpa [B_i, Matrix.mulVec, dotProduct] using congr_fun hxy 0
    exact ((Matrix.rank_eq_card_iff_mulVec_injective B_i).mpr hinj).trans (Fintype.card_fin 1)
  have hR_inv : R⁻¹ = Matrix.of ![![1 / Real.sqrt 2]] := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i; fin_cases j; simp [R, Matrix.mul_apply, hsqrt_ne])
  have hRT_eq : Rᵀ = R := by ext i j; fin_cases i; fin_cases j; rfl
  have hRinv_r : R⁻¹ *ᵥ r = ![Real.sqrt 2] := by
    ext i; fin_cases i; simp [hR_inv, r, Matrix.mulVec, dotProduct]
    field_simp [hsqrt_ne]; nlinarith [hsqrt_sq]
  have hRQ_20 : (R⁻¹ * Qᵀ) *ᵥ ![2, 0] = ![1] := by
    ext i; fin_cases i; simp [hR_inv, Q, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_two]; field_simp [hsqrt_ne]; nlinarith [hsqrt_sq]
  have hrep : Q *ᵥ (Rᵀ⁻¹ *ᵥ r) = ![1, 1] := by
    rw [hRT_eq, hRinv_r]; ext i; fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct]
  have hpinv : Q *ᵥ (Rᵀ⁻¹ *ᵥ r) = B_iᵀ.pinv *ᵥ r := by
    rw [thinQR_pinv_transpose_eq hQ hR_unit hB_eq, Matrix.mulVec_mulVec]
  have hsol : B_iᵀ *ᵥ (Q *ᵥ (Rᵀ⁻¹ *ᵥ r)) = r := by
    rw [hrep]; ext j; fin_cases j
    norm_num [B_i, r, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨hQ, hR_tri, hR_pos, hB_eq, hB_rank, by decide, hRinv_r, hRQ_20, by decide, hrep, hpinv,
    hsol, thinQR_one_sub_mul_transpose_eq hQ hR_unit hB_eq⟩

/-- **Counterexample to the transposed SVD branch condition and `V * Σ† * Uᵀ` formula** on
`1 × 2` blocks `B_trans = ![![1, 1]]` and `B_under = ![![1, 0]]`. -/
theorem erratum_svd_branch_and_formula_mismatch :
    let B_trans : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let B_under : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let D_under : Matrix.FullSVD 1 2 := ⟨1, ![1], 1⟩
    let Sigma_pinv_wrong : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let r : Fin 2 → ℝ := ![3, 4]
    B_trans.rank = 1 ∧ Function.Surjective B_trans.mulVec ∧ ¬ (2 ≤ (1 : ℕ)) ∧
      (∀ D : Matrix.FullSVD 1 2, D.IsFullSVD B_trans →
        (1 : Matrix (Fin 1) (Fin 1) ℝ) -
            svdRangeCols D B_trans.rank B_trans.rank_le_height *
              (svdRangeCols D B_trans.rank B_trans.rank_le_height)ᵀ = 0 ∧
          B_trans.nullSpaceProj = Matrix.of ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]] ∧
          B_trans.nullSpaceProj.rank = 1 ∧ Fintype.card (Fin 1) ≠ Fintype.card (Fin 2)) ∧
      D_under.IsFullSVD B_under ∧ B_under.rank = 1 ∧
      (D_under.V * Sigma_pinv_wrong * D_under.Uᵀ) *ᵥ ![3] = ![3, 0] ∧
      svdCorr B_under D_under r = ![3] ∧ svdCorr B_under D_under r = B_underᵀ.pinv *ᵥ r ∧
      B_underᵀ.IsLeastSquaresSol (WithLp.toLp 2 r) (WithLp.toLp 2 (svdCorr B_under D_under r)) := by
  intro B_trans B_under D_under Sigma_pinv_wrong r
  have hBt_surj : Function.Surjective B_trans.mulVec := fun y ↦ ⟨![y 0, 0], by
    ext i; fin_cases i; simp [B_trans, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hBt_rank : B_trans.rank = 1 :=
    (Matrix.mulVec_surjective_iff_rank_eq_card.mp hBt_surj).trans (Fintype.card_fin 1)
  have hBt_proj : B_trans.nullSpaceProj = Matrix.of ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]] := by
    have hvec : Function.Injective B_trans.vecMul := (Matrix.rank_eq_card_iff_vecMul_injective
      B_trans).mp (hBt_rank.trans (Fintype.card_fin 1).symm)
    have hGram_inv : (B_trans * B_transᵀ)⁻¹ = Matrix.of ![![1 / 2]] := Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i; fin_cases j
      simp [B_trans, Matrix.mul_apply, Matrix.vecHead, Matrix.vecTail, Function.swap]; norm_num)
    have hBt_pinv : B_trans.pinv = Matrix.of ![![1 / 2], ![1 / 2]] := by
      rw [Matrix.pinv_eq_of_vecMul_injective hvec, Matrix.conjTranspose_eq_transpose_of_trivial,
        hGram_inv]; ext i j; fin_cases i <;> fin_cases j <;> simp [B_trans, Matrix.mul_apply]
    rw [Matrix.nullSpaceProj_def, hBt_pinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B_trans] <;> norm_num
  have hBt_proj_rank : B_trans.nullSpaceProj.rank = 1 := by
    rw [Matrix.rank_nullSpaceProj, Fintype.card_fin, hBt_rank]
  have hSVD_trans : ∀ D : Matrix.FullSVD 1 2, D.IsFullSVD B_trans →
      (1 : Matrix (Fin 1) (Fin 1) ℝ) - svdRangeCols D B_trans.rank B_trans.rank_le_height *
        (svdRangeCols D B_trans.rank B_trans.rank_le_height)ᵀ = 0 := by
    intro D hD; have hU : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 1) ℝ).mp hD.1
    have hQ : svdRangeCols D B_trans.rank B_trans.rank_le_height *
        (svdRangeCols D B_trans.rank B_trans.rank_le_height)ᵀ = D.U * D.Uᵀ := by
      ext i j; fin_cases i; fin_cases j; simp only [svdRangeCols_apply, Matrix.mul_apply]
      have h0 : Fin.castLE B_trans.rank_le_height
          ⟨0, by rw [hBt_rank]; exact Nat.zero_lt_one⟩ = 0 := Fin.ext rfl
      rw [Finset.sum_eq_single ⟨0, by rw [hBt_rank]; exact Nat.zero_lt_one⟩ (fun a _ ha ↦
        False.elim (ha (Fin.ext (by omega)))) (fun h ↦ absurd (Finset.mem_univ _) h), h0]; simp
    rw [hQ, hU, sub_self]
  have hDu : D_under.IsFullSVD B_under := ⟨OneMemClass.one_mem _, OneMemClass.one_mem _,
    fun i ↦ by fin_cases i; simp [D_under], fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl,
    by rw [Matrix.FullSVD.eval_def]; ext i j; fin_cases i; fin_cases j <;>
         simp [D_under, Matrix.FullSVD.sigmaMatrix_apply, B_under]⟩
  have hBu_rank : B_under.rank = 1 :=
    (Matrix.mulVec_surjective_iff_rank_eq_card.mp fun y ↦ ⟨![y 0, 0], by
      ext i; fin_cases i; simp [B_under, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩).trans
      (Fintype.card_fin 1)
  have hwrong : (D_under.V * Sigma_pinv_wrong * D_under.Uᵀ) *ᵥ ![3] = ![3, 0] := by
    ext i; fin_cases i <;> simp [D_under, Sigma_pinv_wrong, Matrix.mulVec, dotProduct]
  have hcorr : svdCorr B_under D_under r = ![3] := by
    rw [svdCorr_def]; ext i; fin_cases i
    simp [D_under, r, svdSigmaPinvTranspose_apply, hBu_rank, Matrix.mulVec, dotProduct,
      Matrix.mul_apply]
  exact ⟨hBt_rank, hBt_surj, by decide,
    fun D hD ↦ ⟨hSVD_trans D hD, hBt_proj, hBt_proj_rank, by decide⟩,
    hDu, hBu_rank, hwrong, hcorr, svdCorr_eq_pinv_mulVec hDu r, (isLeastSquaresSol_svdCorr hDu r).1⟩
end ErratumCounterexamples

section ConcreteWitness
private lemma finThree_localBlock_rank_two (pat : Finset (Fin 3 × Fin 3))
    (hpat : pat = Finset.univ) (i : Fin 3) :
    let V_c : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0], ![0, 1]]
    Function.Injective (localConstraintBlock V_c pat i).mulVec ∧
      (localConstraintBlock V_c pat i).rank = 2 := by
  intro V_c
  have hinj : Function.Injective (localConstraintBlock V_c pat i).mulVec := fun x y hxy ↦ by
    have hx0 := congr_fun hxy ⟨0, hpat ▸ Finset.mem_univ _⟩
    have hx2 := congr_fun hxy ⟨2, hpat ▸ Finset.mem_univ _⟩
    simp only [Matrix.mulVec, dotProduct, localConstraintBlock_apply, V_c, Matrix.of_apply,
      Fin.sum_univ_two] at hx0 hx2
    ext k; fin_cases k <;> [simpa using hx0; simpa using hx2]
  exact ⟨hinj, ((Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj).trans (Fintype.card_fin 2)⟩

private lemma finThree_witness_patterns :
    let pat₀ : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}
    let S : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, 1 / 2, 0], ![1 / 2, 1, 1 / 2], ![0, 1 / 2, 1]]
    (∀ i j, 0 ≤ S i j) ∧ (∀ i, 0 < S i i) ∧
      expandedPattern pat₀ S 1 = {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)} ∧
      expandedPattern pat₀ S 2 = Finset.univ := by
  intro pat₀ S; refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [S],
    fun i ↦ by fin_cases i <;> norm_num [S], ?_, ?_⟩
  · ext ⟨a, b⟩; rw [mem_expandedPattern_iff, pow_one]
    fin_cases a <;> fin_cases b <;> simp [S, pat₀, Matrix.mul_apply]
  · rw [Finset.eq_univ_iff_forall]; rintro ⟨a, b⟩; rw [mem_expandedPattern_iff, sq]
    fin_cases a <;> fin_cases b <;> simp [S, pat₀, Matrix.mul_apply] <;> norm_num

private lemma sum_subtype_eq_univ_fin3 {p : Fin 3 → Prop} [DecidablePred p]
    (hp : ∀ c : Fin 3, p c) (f : Fin 3 → ℝ) :
    (∑ c : {c : Fin 3 // p c}, f c.1) = ∑ c : Fin 3, f c :=
  Fintype.sum_equiv (Equiv.subtypeUnivEquiv hp) _ f fun _ ↦ rfl

private lemma finThree_witness_not_feas_zero (V_c V_f : Matrix (Fin 3) (Fin 2) ℝ)
    (pat : Finset (Fin 3 × Fin 3)) (hVc : V_c = Matrix.of ![![1, 0], ![1, 0], ![0, 1]])
    (hVf : V_f = Matrix.of ![![1, 1], ![2, 1], ![1, 1]])
    (hpat : ∀ c : Fin 3, (0, c) ∈ pat → c = 0 ∨ c = 1) :
    (fun k ↦ V_f 0 k) ∉ LinearMap.range (localConstraintBlock V_c pat 0)ᵀ.mulVecLin := by
  rintro ⟨w, hw⟩; have h1 := congr_fun hw 1
  have hzero : (∑ c : {c : Fin 3 // (0, c) ∈ pat}, V_c c.1 1 * w c) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by rcases hpat c.1 c.2 with h | h <;> simp [hVc, h]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    localConstraintBlock_apply] at h1
  rw [hzero, hVf] at h1; norm_num at h1

private lemma finThree_witness_feas_one (V_c V_f : Matrix (Fin 3) (Fin 2) ℝ)
    (pat : Finset (Fin 3 × Fin 3)) (hVc : V_c = Matrix.of ![![1, 0], ![1, 0], ![0, 1]])
    (h1 : pat = {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)}) :
    ∀ i : Fin 3, i = 1 ∨ i = 2 →
      (fun k ↦ V_f i k) ∈ LinearMap.range (localConstraintBlock V_c pat i)ᵀ.mulVecLin := by
  intro i hi
  have h1m : (i, (1 : Fin 3)) ∈ pat := by rw [h1]; rcases hi with rfl | rfl <;> decide
  have h2m : (i, (2 : Fin 3)) ∈ pat := by rw [h1]; rcases hi with rfl | rfl <;> decide
  refine ⟨fun c ↦ if c.1 = 1 then V_f i 0 else if c.1 = 2 then V_f i 1 else 0, ?_⟩
  ext k; change ((localConstraintBlock V_c pat i)ᵀ *ᵥ fun c : {c : Fin 3 // (i, c) ∈ pat} ↦
    if c.1 = 1 then V_f i 0 else if c.1 = 2 then V_f i 1 else 0) k = V_f i k
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, localConstraintBlock_apply]
  have ht := Fintype.sum_subtype_add_sum_subtype (fun c : Fin 3 ↦ (i, c) ∈ pat)
    (fun c ↦ V_c c k * (if c = 1 then V_f i 0 else if c = 2 then V_f i 1 else 0))
  have hother : (∑ c : {c : Fin 3 // ¬ (i, c) ∈ pat},
      V_c c.1 k * (if c.1 = 1 then V_f i 0 else if c.1 = 2 then V_f i 1 else 0)) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      simp [show c.1 ≠ 1 from fun h ↦ c.2 (h ▸ h1m), show c.1 ≠ 2 from fun h ↦ c.2 (h ▸ h2m)]
  have hall : (∑ c : Fin 3, V_c c k * (if c = 1 then V_f i 0 else if c = 2 then V_f i 1 else 0)) =
      V_c 1 k * V_f i 0 + V_c 2 k * V_f i 1 := by rw [Fin.sum_univ_three]; simp [hVc]
  have hsub : (∑ c : {c : Fin 3 // (i, c) ∈ pat}, V_c c.1 k *
      (if c.1 = 1 then V_f i 0 else if c.1 = 2 then V_f i 1 else 0)) =
      V_c 1 k * V_f i 0 + V_c 2 k * V_f i 1 := by linarith
  rw [hsub]; fin_cases k <;> simp [hVc]

/-- **Concrete multi-node witness for `PTENT_setup`, `maxvol`, and QR-branch `EMIN_SetUp`**. -/
theorem tentative_and_emin_setup_fin_three_witness :
    let pat₀ : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}
    let S : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, 1 / 2, 0], ![1 / 2, 1, 1 / 2], ![0, 1 / 2, 1]]
    let pat₁ := expandedPattern pat₀ S 1; let pat₂ := expandedPattern pat₀ S 2
    let V_c : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0], ![0, 1]]
    let V_f : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 1], ![2, 1], ![1, 1]]
    let W₀_start : Matrix (Fin 3) (Fin 3) ℝ := 1; let W₀_hat := ptentSetupWeights V_c V_f pat₀ S 2
    let W₀ := eminSetupWeights V_c V_f pat₂ W₀_start
    let PiB := globalSetupProj V_c pat₂; let B := constraintMatrix V_c pat₂
    (∀ i j, 0 ≤ S i j) ∧ (∀ i, 0 < S i i) ∧
      pat₀ ⊂ pat₁ ∧ pat₁ ⊂ pat₂ ∧ pat₂ = Finset.univ ∧
      (fun k ↦ V_f 0 k) ∉ LinearMap.range (localConstraintBlock V_c pat₀ 0)ᵀ.mulVecLin ∧
      (fun k ↦ V_f 0 k) ∉ LinearMap.range (localConstraintBlock V_c pat₁ 0)ᵀ.mulVecLin ∧
      ptentSetupDist V_c pat₀ S 2 0 (fun k ↦ V_f 0 k) = 2 ∧
      ptentSetupDist V_c pat₀ S 2 1 (fun k ↦ V_f 1 k) = 1 ∧
      ptentSetupDist V_c pat₀ S 2 2 (fun k ↦ V_f 2 k) = 1 ∧
      W₀_hat ∈ Matrix.sparsitySubmodule ℝ (pat₂ : Set (Fin 3 × Fin 3)) ∧ W₀_hat * V_c = V_f ∧
      (∃ I : Fin 2 → {c : Fin 3 // (0, c) ∈ pat₂},
        IsUnit ((localConstraintBlock V_c pat₂ 0).submatrix I id).det ∧
        (∀ c' k, |Matrix.maxvolCoeff (localConstraintBlock V_c pat₂ 0) I c' k| ≤ 1) ∧
        (∀ c1 : {c : Fin 3 // (0, c) ∈ pat₂}, c1.1 = 1 →
          maxvolSparseSol V_c pat₂ 0 I (fun k ↦ V_f 0 k) c1 = 0) ∧
        (localConstraintBlock V_c pat₂ 0)ᵀ *ᵥ
          maxvolSparseSol V_c pat₂ 0 I (fun k ↦ V_f 0 k) = fun k ↦ V_f 0 k) ∧
      W₀_start * V_c ≠ V_f ∧ (∀ i : Fin 3, (localConstraintBlock V_c pat₂ i).rank = 2) ∧
      W₀ ∈ Matrix.sparsitySubmodule ℝ (pat₂ : Set (Fin 3 × Fin 3)) ∧ W₀ * V_c = V_f ∧
      LinearMap.range (nearKernelMat V_f V_c).mulVecLin ≤
        LinearMap.range (prolongationMat W₀).mulVecLin ∧
      PiB = Bᵀ.nullSpaceProj ∧ PiB = 1 - B * (Bᵀ * B)⁻¹ * Bᵀ ∧
      PiB.IsSymm ∧ PiB * PiB = PiB ∧ Bᵀ * PiB = 0 ∧ PiB ≠ 0 ∧ PiB ≠ 1 := by
  intro pat₀ S pat₁ pat₂ V_c V_f W₀_start W₀_hat W₀ PiB B
  obtain ⟨hS_nn, hS_diag, hpat₁_univ, hpat₂_univ⟩ := finThree_witness_patterns
  have hpat₁_eq : pat₁ = {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)} := hpat₁_univ
  have hpat₂_eq : pat₂ = Finset.univ := hpat₂_univ
  have hpat_mem : ∀ e : Fin 3 × Fin 3, e ∈ pat₂ := fun _ ↦ hpat₂_eq ▸ Finset.mem_univ _
  have hpat_01 : pat₀ ⊂ pat₁ := by
    rw [Finset.ssubset_iff_of_subset (subset_expandedPattern pat₀ hS_nn hS_diag 1)]
    exact ⟨(0, 1), by change (0, 1) ∈ pat₁; rw [hpat₁_eq]; decide, by decide⟩
  have hpat_12 : pat₁ ⊂ pat₂ := by
    rw [hpat₂_eq, Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    exact ⟨(0, 2), Finset.mem_univ _, by rw [hpat₁_eq]; decide⟩
  have hnot_feas₀ := finThree_witness_not_feas_zero V_c V_f pat₀ rfl rfl fun c hc ↦ by
    simp only [pat₀, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hc
    rcases hc with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact Or.inl rfl; exact absurd h1 (by decide);
      exact absurd h2 (by decide)]
  have hnot_feas₁ := finThree_witness_not_feas_zero V_c V_f pat₁ rfl rfl fun c hc ↦ by
    rw [hpat₁_eq] at hc; fin_cases c <;> simp_all
  have hfeas₁_12 := finThree_witness_feas_one V_c V_f pat₁ rfl hpat₁_eq
  have hfeas₂ : ∀ i : Fin 3, (fun k ↦ V_f i k) ∈
      LinearMap.range (localConstraintBlock V_c pat₂ i)ᵀ.mulVecLin := fun i ↦ by
    refine ⟨fun c ↦ if c.1 = 0 then V_f i 0 else if c.1 = 2 then V_f i 1 else 0, ?_⟩
    ext k; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      localConstraintBlock_apply]
    rw [sum_subtype_eq_univ_fin3 (fun c ↦ hpat_mem (i, c))
      (fun c ↦ V_c c k * (if c = 0 then V_f i 0 else if c = 2 then V_f i 1 else 0)),
      Fin.sum_univ_three]
    fin_cases k <;> simp [V_c, V_f]
  have hdist0 : ptentSetupDist V_c pat₀ S 2 0 (fun k ↦ V_f 0 k) = 2 := by
    have hcorr := ptentSetupRow_correct_of_mem_range V_c pat₀ S (by decide : 1 ≤ 2) le_rfl 0
      (fun k ↦ V_f 0 k) (hfeas₂ 0)
    have hne1 : ptentSetupDist V_c pat₀ S 2 0 (fun k ↦ V_f 0 k) ≠ 1 := fun heq ↦ by
      apply hnot_feas₁; refine ⟨fun c ↦ ptentSetupRow V_c pat₀ S 2 0 (fun k ↦ V_f 0 k) c.1, ?_⟩
      ext k; have hfull_k := congr_fun hcorr.2.2.2.2 k
      have ht := Fintype.sum_subtype_add_sum_subtype (fun c : Fin 3 ↦ (0, c) ∈ pat₁)
        (fun c ↦ V_c c k * ptentSetupRow V_c pat₀ S 2 0 (fun k ↦ V_f 0 k) c)
      have hzero : (∑ c : {c : Fin 3 // ¬ (0, c) ∈ pat₁},
          V_c c.1 k * ptentSetupRow V_c pat₀ S 2 0 (fun k ↦ V_f 0 k) c.1) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by
          have hnm : (0, c.1) ∉ expandedPattern pat₀ S
              (ptentSetupDist V_c pat₀ S 2 0 fun k ↦ V_f 0 k) := by rw [heq]; exact c.2
          rw [hcorr.2.2.2.1 c.1 hnm, mul_zero]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        localConstraintBlock_apply]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hfull_k
      linarith
    omega
  have hdist1 : ptentSetupDist V_c pat₀ S 2 1 (fun k ↦ V_f 1 k) = 1 := by
    have h := ptentSetupRow_correct_of_mem_range V_c pat₀ S le_rfl (by decide : 1 ≤ 2) 1 _
      (hfeas₁_12 1 (Or.inl rfl)); omega
  have hdist2 : ptentSetupDist V_c pat₀ S 2 2 (fun k ↦ V_f 2 k) = 1 := by
    have h := ptentSetupRow_correct_of_mem_range V_c pat₀ S le_rfl (by decide : 1 ≤ 2) 2 _
      (hfeas₁_12 2 (Or.inr rfl)); omega
  have hptent := ptentSetupWeights_mul_eq V_c V_f pat₀ hS_nn hS_diag
    (fun i ↦ ⟨2, by decide, le_rfl, hfeas₂ i⟩)
  have hmaxvol : ∃ I : Fin 2 → {c : Fin 3 // (0, c) ∈ pat₂},
      IsUnit ((localConstraintBlock V_c pat₂ 0).submatrix I id).det ∧
      (∀ c' k, |Matrix.maxvolCoeff (localConstraintBlock V_c pat₂ 0) I c' k| ≤ 1) ∧
      (∀ c1 : {c : Fin 3 // (0, c) ∈ pat₂}, c1.1 = 1 →
        maxvolSparseSol V_c pat₂ 0 I (fun k ↦ V_f 0 k) c1 = 0) ∧
      (localConstraintBlock V_c pat₂ 0)ᵀ *ᵥ
        maxvolSparseSol V_c pat₂ 0 I (fun k ↦ V_f 0 k) = fun k ↦ V_f 0 k := by
    let I : Fin 2 → {c : Fin 3 // (0, c) ∈ pat₂} := ![⟨0, hpat_mem (0, 0)⟩, ⟨2, hpat_mem (0, 2)⟩]
    have hsub1 : (localConstraintBlock V_c pat₂ 0).submatrix I id = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [I, V_c]
    have hdet : ((localConstraintBlock V_c pat₂ 0).submatrix I id).det = 1 :=
      hsub1 ▸ Matrix.det_one
    have hcoeff : Matrix.maxvolCoeff (localConstraintBlock V_c pat₂ 0) I =
        localConstraintBlock V_c pat₂ 0 := by
      rw [Matrix.maxvolCoeff_def, hsub1, inv_one, Matrix.mul_one]
    have hle : ∀ c' k, |Matrix.maxvolCoeff (localConstraintBlock V_c pat₂ 0) I c' k| ≤ 1 := by
      intro ⟨c', _⟩ k; rw [hcoeff]; fin_cases c' <;> fin_cases k <;> norm_num [V_c]
    refine ⟨I, hdet ▸ isUnit_one, hle, fun c1 hc1 ↦ maxvolSparseSol_apply_of_notMem_range
        V_c pat₂ 0 I _ fun ⟨k, hk⟩ ↦ ?_,
      (localConstraintBlock_transpose_mulVec_maxvolSparseSol V_c pat₂ 0 (hdet ▸ isUnit_one) _).1⟩
    have hkv := congrArg Subtype.val hk; fin_cases k <;> simp [I] at hkv <;> omega
  have hstart_ne : W₀_start * V_c ≠ V_f := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; simp [W₀_start, V_c, V_f] at h01
  have hloc_inj := fun i ↦ (finThree_localBlock_rank_two pat₂ hpat₂_eq i).1
  have hloc_rank := fun i ↦ (finThree_localBlock_rank_two pat₂ hpat₂_eq i).2
  have hemin := eminSetupWeights_mul_eq_of_feasible V_c V_f pat₂ W₀_start hfeas₂
  have hPi_ne0 : PiB ≠ 0 := by
    let x : PatternIdx pat₂ → ℝ := fun e ↦
      if e.1 = (0, 0) then 1 else if e.1 = (0, 1) then -1 else 0
    have hx_ker : Bᵀ *ᵥ x = 0 := by
      ext ⟨i, k⟩; have hrow := transpose_constraintMatrix_mulVec_apply V_c pat₂
        (weightOfVec pat₂ x) i k; rw [vecOfWeight_weightOfVec] at hrow
      change ((constraintMatrix V_c pat₂)ᵀ *ᵥ x) (i, k) = 0; rw [hrow]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        localConstraintBlock_apply, weightOfVec_apply]
      have hid : ∀ c : {c : Fin 3 // (i, c) ∈ pat₂}, V_c c.1 k * (if h : (i, c.1) ∈ pat₂ then
          x ⟨(i, c.1), h⟩ else 0) = V_c c.1 k * x ⟨(i, c.1), hpat_mem (i, c.1)⟩ :=
        fun c ↦ by rw [dite_eq_left c.2]
      simp_rw [hid, sum_subtype_eq_univ_fin3 (fun c ↦ hpat_mem (i, c))
        (fun c ↦ V_c c k * x ⟨(i, c), hpat_mem (i, c)⟩), Fin.sum_univ_three]
      fin_cases i <;> fin_cases k <;> simp [x, V_c]
    have hx_ne : x ≠ 0 := fun h ↦ by
      have h00 := congr_fun h ⟨(0, 0), hpat_mem (0, 0)⟩; norm_num [x] at h00
    have hPix : PiB *ᵥ x = x := by
      dsimp only [PiB]
      rwa [globalSetupProj_eq_nullSpaceProj, Matrix.nullSpaceProj_mulVec_eq_self_iff]
    intro h0; rw [h0, Matrix.zero_mulVec] at hPix; exact hx_ne hPix.symm
  have hPi_ne1 : PiB ≠ 1 := by
    let y : PatternIdx pat₂ → ℝ := fun e ↦ if e.1 = (0, 0) then 1 else 0
    have hBy : (Bᵀ *ᵥ y) (0, 0) = 1 := by
      change ((constraintMatrix V_c pat₂)ᵀ *ᵥ y) (0, 0) = 1
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, constraintMatrix_apply]
      rw [Fintype.sum_equiv (Equiv.subtypeUnivEquiv hpat_mem) _ (fun e : Fin 3 × Fin 3 ↦
        (if e.1 = 0 then V_c e.2 0 else 0) * (if e = (0, 0) then 1 else 0))
        fun _ ↦ by dsimp [y]; rfl, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [V_c]
    have hBPiy : (Bᵀ *ᵥ (PiB *ᵥ y)) (0, 0) = 0 := by
      rw [Matrix.mulVec_mulVec, transpose_constraintMatrix_mul_globalSetupProj, Matrix.zero_mulVec]
      rfl
    intro h1; rw [h1, Matrix.one_mulVec] at hBPiy; linarith [hBy, hBPiy]
  exact ⟨hS_nn, hS_diag, hpat_01, hpat_12, hpat₂_eq, hnot_feas₀, hnot_feas₁, hdist0, hdist1,
    hdist2, hptent.1, hptent.2.1, hmaxvol, hstart_ne, hloc_rank, hemin.1, hemin.2.1,
    hemin.2.2.2, globalSetupProj_eq_nullSpaceProj V_c pat₂,
    globalSetupProj_eq_one_sub_gram V_c pat₂ hloc_inj, globalSetupProj_isSymm V_c pat₂,
    globalSetupProj_mul_self V_c pat₂, transpose_constraintMatrix_mul_globalSetupProj V_c pat₂,
    hPi_ne0, hPi_ne1⟩
end ConcreteWitness
end Papers.arxiv_2208_02995
