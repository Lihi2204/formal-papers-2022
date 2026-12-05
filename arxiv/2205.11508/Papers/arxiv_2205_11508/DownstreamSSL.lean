module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randall Balestriero, Yann LeCun,
   "Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral
   Embedding Methods", arXiv:2205.11508 (v1), https://arxiv.org/abs/2205.11508. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11508.BarlowTwins
public import Papers.arxiv_2205_11508.Downstream
public import Papers.arxiv_2205_11508.SimCLRMDS
public import Papers.arxiv_2205_11508.VICReg
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# SSL Downstream Optimality for SimCLR, BarlowTwins, and Affine Probes

This module formalizes SSL downstream linear/affine-probe optimality (including constructive
SimCLR / MDS and BarlowTwins `PosDef` and ridge-CCA range recovery) from Randall Balestriero and
Yann LeCun, *Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local
Spectral Embedding Methods* (`arXiv:2205.11508v1`). All declarations in this module are proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2205.11508».ssl_downstream_optimal_iff_of_range_eq`: subspace zero-error
  equivalence when `range Zstar = range G`.
* `Papers.«arxiv-2205.11508».exists_simclr_factor_range_eq`,
  `Papers.«arxiv-2205.11508».exists_simclr_downstream_optimal_iff`: constructive optimal SimCLR /
  MDS factor range recovery and downstream zero-error equivalence.
* `Papers.«arxiv-2205.11508».exists_barlowTwins_posDef_range_eq`,
  `Papers.«arxiv-2205.11508».exists_barlowTwins_ridge_range_eq`: BarlowTwins `PosDef` and
  ridge-CCA optimal projection range recovery.
* `Papers.«arxiv-2205.11508».exists_affineProbeLoss_eq_zero_iff`: centered affine-probe
  zero-error characterization.

## Source correspondence

* `content/downstream.tex`: `\label{sec:conditions}`, `\label{sec:same_coin}`,
  `\label{thm:optimal}`.
* `content/proof.tex`: `\label{proof:optimal_vicreg}`, `\label{proof:BT}`.
-/

public section

namespace Papers.arxiv_2205_11508

open Matrix BigOperators
open scoped Matrix.Norms.Frobenius InnerProductSpace MatrixOrder

/-- Any orthogonal matrix `Q ∈ orthogonalGroup (Fin m) ℝ` satisfies `Q * Qᵀ = 1`. -/
theorem orth_mul_transpose {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) : Q * Qᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hQ

/-- A matrix with at least one nonzero entry has strictly positive rank. -/
theorem rank_pos_of_entry_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {i : Fin m} {j : Fin n} (h : A i j ≠ 0) : 0 < A.rank := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Nat.pos_iff_ne_zero]
  intro hzero; rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hzero
  have hvi := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i)
    (LinearMap.congr_fun hzero (WithLp.toLp 2 (Pi.single j (1 : ℝ))))
  simp only [LinearMap.zero_apply, PiLp.zero_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct] at hvi
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
    (fun hk ↦ absurd (Finset.mem_univ j) hk), Pi.single_eq_same, mul_one] at hvi
  exact h hvi

private theorem affineProbeLoss_eq_zero_iff_sub {N K C : ℕ} (Y : Matrix (Fin N) (Fin C) ℝ)
    (Z : Matrix (Fin N) (Fin K) ℝ) (W : Matrix (Fin K) (Fin C) ℝ) (b : Fin C → ℝ) :
    affineProbeLoss Y Z W b = 0 ↔ Y = Z * W + rowConstMatrix N b := by
  rw [affineProbeLoss_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, add_sub_cancel_left, sub_self]; simp⟩
  have hsub : Y - Z * W - rowConstMatrix N b = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  ext i c; have hic := congrFun (congrFun hsub i) c
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply] at hic ⊢; linarith

/-- Matrix factorization `A * B = Y` implies `range Y ≤ range A` in Euclidean space. -/
theorem range_le_of_mul_eq {m n c : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin c) ℝ} {Y : Matrix (Fin m) (Fin c) ℝ} (h : A * B = Y) :
    LinearMap.range Y.toEuclideanLin ≤ LinearMap.range A.toEuclideanLin := by
  rintro _ ⟨v, rfl⟩
  exact ⟨B.toEuclideanLin v, by rw [← h]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]⟩

/-- A matrix `U : Matrix (Fin m) (Fin n) ℝ` with orthonormal columns has rank `n`. -/
theorem rank_eq_of_isOrthonormalCols {m n : ℕ} {U : Matrix (Fin m) (Fin n) ℝ}
    (hU : U.IsOrthonormalCols) : U.rank = n := by
  simpa using (Matrix.rank_eq_card_iff_mulVec_injective U).mpr fun x y hxy ↦ by
    simpa [Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp hU] using congrArg Uᵀ.mulVec hxy

/-- Extracting columns of an orthogonal matrix via an injective index map yields orthonormal
columns. -/
theorem submatrix_orth_isOrthonormalCols {m n : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) {f : Fin n → Fin m} (hf : Function.Injective f) :
    (Q.submatrix id f).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext i j
  have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M (f i) (f j)) (orth_transpose_mul hQ)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at h ⊢
  simpa only [hf.eq_iff] using h

/-- Singular values at indices `r ≥ A.rank` vanish in a full SVD of `A`. -/
theorem fullSVD_s_eq_zero_of_rank_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A) {r : ℕ} (hr : r < min m n)
    (hle : A.rank ≤ r) : D.s ⟨r, hr⟩ = 0 := by
  have hnn := ((Matrix.FullSVD.isFullSVD_iff D A).mp hD).2.2.1 ⟨r, hr⟩
  have hnp : ¬(0 < D.toThin.s ⟨r, hr⟩) := by
    rw [hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank]; exact not_lt.mpr hle
  exact le_antisymm (not_lt.mp hnp) hnn

/-- The range of `A * Aᵀ` equals the range of `A`. -/
theorem range_mul_transpose_self_eq_range {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.range (A * Aᵀ).toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  apply Submodule.eq_of_le_of_finrank_le (range_le_of_mul_eq rfl)
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hct : A * Aᵀ = Aᴴᴴ * Aᴴ := by simp
  rw [hct, Matrix.rank_conjTranspose_mul_self, Matrix.rank_conjTranspose]

/-- A square matrix `A` with unit determinant has surjective Euclidean linear map. -/
theorem range_toEuclideanLin_eq_top_of_isUnit_det {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUnit A.det) :
    LinearMap.range A.toEuclideanLin = ⊤ :=
  eq_top_iff.mpr fun v _ ↦ ⟨A⁻¹.toEuclideanLin v, by
    calc A.toEuclideanLin (A⁻¹.toEuclideanLin v) = (A * A⁻¹).toEuclideanLin v := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = v := by rw [Matrix.mul_nonsing_inv A hA]; simp⟩

/-! ### 1. SSL Downstream Optimality for SimCLR, BarlowTwins, and Affine Probes -/

/-- **SSL Downstream Zero-Error Optimality**: for any representation `Zstar` whose column space
coincides with the column space of the relation matrix `G`, zero linear-probe error is achievable
on task `Y` iff `LinearMap.range Y.toEuclideanLin ≤ LinearMap.range G.toEuclideanLin`. -/
theorem ssl_downstream_optimal_iff_of_range_eq {N K C : ℕ}
    (Y : Matrix (Fin N) (Fin C) ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    {Zstar : Matrix (Fin N) (Fin K) ℝ}
    (hrange : LinearMap.range Zstar.toEuclideanLin = LinearMap.range G.toEuclideanLin) :
    (∃ W : Matrix (Fin K) (Fin C) ℝ, ‖Y - Zstar * W‖ ^ 2 = 0) ↔
      LinearMap.range Y.toEuclideanLin ≤ LinearMap.range G.toEuclideanLin := by
  have hequiv : (∃ W : Matrix (Fin K) (Fin C) ℝ, ‖Y - Zstar * W‖ ^ 2 = 0) ↔
      ∃ W : Matrix (Fin K) (Fin C) ℝ, linearProbeLoss Y Zstar W = 0 :=
    exists_congr fun W ↦ by
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, linearProbeLoss_eq_zero_iff_sub]
  rw [hequiv, exists_linearProbeLoss_eq_zero_iff, hrange]

/-- Whenever `G` is symmetric positive semidefinite with `G.rank ≤ K` and `K ≤ N`, there exists an
`N × K` factor `Zstar` achieving `mdsLoss G Zstar = 0` (`Zstar * Zstarᵀ = G`, optimal SimCLR / MDS
embedding) whose column space equals `LinearMap.range G.toEuclideanLin`. -/
theorem exists_simclr_factor_range_eq {N K : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosSemidef) (hrank : G.rank ≤ K) (hKN : K ≤ N) :
    ∃ Zstar : Matrix (Fin N) (Fin K) ℝ,
      mdsLoss G Zstar = 0 ∧
        LinearMap.range Zstar.toEuclideanLin = LinearMap.range G.toEuclideanLin := by
  let S := CFC.sqrt G; have hS_rank : S.rank ≤ K := hG.rank_sqrt.symm ▸ hrank
  let D_S := Matrix.canonicalFullSVD S
  have hDS : D_S.IsFullSVD S := Matrix.isFullSVD_canonicalFullSVD S
  rcases (Matrix.FullSVD.isFullSVD_iff D_S S).mp hDS with ⟨_, hVS, _, _, hSeq⟩
  have hKmin : K ≤ min N N := by simpa using hKN
  let Z0 : Matrix (Fin N) (Fin K) ℝ :=
    D_S.U.submatrix id (Fin.castLE hKN) *
      Matrix.diagonal (fun k : Fin K ↦ D_S.s (Fin.castLE hKmin k))
  have hZ0 : Z0 * Z0ᵀ = G := by
    let d : Fin N → ℝ := fun r ↦ D_S.s ⟨r.1, Nat.lt_min.2 ⟨r.2, r.2⟩⟩
    have hsig_eq : D_S.sigmaMatrix = Matrix.diagonal d := by
      ext r m; rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
      by_cases hrm : r = m
      · subst hrm; simp [d]
      · simp [hrm, show r.1 ≠ m.1 from fun h ↦ hrm (Fin.ext h)]
    have hS_GGT : S * Sᵀ = D_S.U * Matrix.diagonal (fun r ↦ d r ^ 2) * D_S.Uᵀ := by
      rw [hSeq, Matrix.FullSVD.eval_def]
      calc D_S.U * D_S.sigmaMatrix * D_S.Vᵀ * (D_S.U * D_S.sigmaMatrix * D_S.Vᵀ)ᵀ
          = D_S.U * (D_S.sigmaMatrix * (D_S.Vᵀ * D_S.V) * D_S.sigmaMatrixᵀ) * D_S.Uᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = D_S.U * Matrix.diagonal (fun r ↦ d r ^ 2) * D_S.Uᵀ := by
            rw [orth_transpose_mul hVS, Matrix.mul_one, hsig_eq, Matrix.diagonal_transpose,
              Matrix.diagonal_mul_diagonal]; congr 2; ext r; ring_nf
    rw [← hG.sqrt_mul_transpose_sqrt, hS_GGT]; dsimp only [Z0]
    ext i j
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      id_eq]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin N ↦ (r : ℕ) < K)]
    have htail : ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ ¬(r : ℕ) < K),
        D_S.U i r * d r ^ 2 * D_S.U j r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [show d r = 0 from fullSVD_s_eq_zero_of_rank_le hDS _
          (hS_rank.trans (not_lt.mp (Finset.mem_filter.mp hr).2)),
          zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
    rw [Finset.sum_congr rfl (fun r _ ↦ show (D_S.U i r * d r ^ 2) * D_S.U j r =
      D_S.U i r * d r ^ 2 * D_S.U j r from rfl), htail, add_zero]
    exact Finset.sum_bij (fun (k : Fin K) _ ↦ Fin.castLE hKN k) (fun k _ ↦ by simp [k.2])
      (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)
      (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
      fun k _ ↦ by dsimp [d, Fin.castLE]; ring
  exact ⟨Z0, by rw [mdsLoss_def, hZ0, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)],
    by rw [← hZ0, (range_mul_transpose_self_eq_range Z0).symm]⟩

/-- **SimCLR Downstream Zero-Error Equivalence**: when `G.PosSemidef`, `G.rank ≤ K`, and `K ≤ N`,
there exists an optimal SimCLR / MDS factor `Zstar` (`mdsLoss G Zstar = 0`) that solves every task
`Y` with zero linear-probe error if and only if `range Y ≤ range G`. -/
theorem exists_simclr_downstream_optimal_iff {N K : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosSemidef) (hrank : G.rank ≤ K) (hKN : K ≤ N) :
    ∃ Zstar : Matrix (Fin N) (Fin K) ℝ,
      mdsLoss G Zstar = 0 ∧
        ∀ (C : ℕ) (Y : Matrix (Fin N) (Fin C) ℝ),
          (∃ W : Matrix (Fin K) (Fin C) ℝ, ‖Y - Zstar * W‖ ^ 2 = 0) ↔
            LinearMap.range Y.toEuclideanLin ≤ LinearMap.range G.toEuclideanLin := by
  obtain ⟨Zstar, hmds, hrange⟩ := exists_simclr_factor_range_eq hG hrank hKN
  exact ⟨Zstar, hmds, fun _ Y ↦ ssl_downstream_optimal_iff_of_range_eq Y hrange⟩

/-- **BarlowTwins Downstream Range Recovery (`PosDef` Full-Rank Case)**: when `0 < N`, `G` is
positive definite, and `1 ≤ α`, taking `Xa = 1` and `Xb = G` (`K = N`), the CCA-optimal pair
`(Wa, Wb)` satisfies `IsCCADiagFeasible`, globally minimizes `barlowTwinsLoss α` over all
`IsCCAWhitened` projections, and yields `LinearMap.range (Xa * Wa).toEuclideanLin =
LinearMap.range G.toEuclideanLin`. -/
theorem exists_barlowTwins_posDef_range_eq {N : ℕ} (hN : 0 < N)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef) {α : ℝ} (hα : 1 ≤ α) :
    let Xa : Matrix (Fin N) (Fin N) ℝ := 1
    let Xb : Matrix (Fin N) (Fin N) ℝ := G
    let Wa := ccaOptimalWa Xa Xb (le_min le_rfl le_rfl)
    let Wb := ccaOptimalWb Xa Xb (le_min le_rfl le_rfl)
    (Xaᵀ * Xa).PosDef ∧ (Xbᵀ * Xb).PosDef ∧ IsCCADiagFeasible Xa Xb Wa Wb ∧
      (∀ (Wa' Wb' : Matrix (Fin N) (Fin N) ℝ), IsCCAWhitened Xa Xb Wa' Wb' →
        barlowTwinsLoss α (whitenedCrossCorr (Xa * Wa) (Xb * Wb)) ≤
          barlowTwinsLoss α (whitenedCrossCorr (Xa * Wa') (Xb * Wb'))) ∧
      LinearMap.range (Xa * Wa).toEuclideanLin = LinearMap.range G.toEuclideanLin := by
  intro Xa Xb Wa Wb
  have hCa : (Xaᵀ * Xa).PosDef := by simpa [Xa] using Matrix.PosDef.one
  have hCb : (Xbᵀ * Xb).PosDef := by
    have hct : Xbᵀ * Xb = Gᴴ * G := by ext i j; rfl
    rw [hct]; exact (Matrix.posSemidef_conjTranspose_mul_self G).posDef_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (by simp [Matrix.det_mul, hG.det_pos.ne'])))
  have hFeas := (isCCADiagFeasible_ccaOptimal hN hCa hCb (le_min le_rfl le_rfl)).1
  have hWa_whiten :=
    ((isCCAWhitened_iff _ _ _ _).mp ((isCCADiagFeasible_iff _ _ _ _).mp hFeas).1).1
  simp only [Xa, Matrix.transpose_one, Matrix.mul_one] at hWa_whiten
  have hWa_unit : IsUnit Wa.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hdet := congrArg Matrix.det hWa_whiten
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, h0] at hdet
    simp at hdet
  refine ⟨hCa, hCb, hFeas, fun Wa' Wb' hW ↦
    barlowTwinsLoss_ccaOptimal_le_of_one_le hN hCa hCb (le_min le_rfl le_rfl) hα hW, ?_⟩
  rw [Matrix.one_mul, range_toEuclideanLin_eq_top_of_isUnit_det hWa_unit,
    range_toEuclideanLin_eq_top_of_isUnit_det (isUnit_iff_ne_zero.mpr hG.det_pos.ne')]

/-- **BarlowTwins Ridge-CCA Downstream Range Recovery**: for `0 < N`, any `N × N` matrix `G` with
`G.rank ≤ K` and `K ≤ N`, ridge `ε > 0`, and trade-off `1 ≤ α`, augmenting `Xa = 1` and `Xb = G`
with ridge block `(0, √ε • 1)` makes `Φaᵀ * Φa = 1` and `Φbᵀ * Φb = Gᵀ * G + ε • 1` positive
definite with `Φaᵀ * Φb = G`. The CCA-optimal pair `(Wa, Wb)` minimizes `barlowTwinsLoss α` over
all `IsCCAWhitened Φa Φb`, collapses cross-correlation rank to `G.rank`, satisfies
`range G ≤ range (1 * Wa)`, and gives exact equality `range (1 * Wa) = range G` when
`G.rank = K`. -/
theorem exists_barlowTwins_ridge_range_eq {N K : ℕ} (hN : 0 < N)
    (G : Matrix (Fin N) (Fin N) ℝ) (hrank : G.rank ≤ K) (hKN : K ≤ N)
    {ε α : ℝ} (hε : 0 < ε) (hα : 1 ≤ α) :
    let e := finSumFinEquiv (m := N) (n := N)
    let Φa : Matrix (Fin (N + N)) (Fin N) ℝ := Matrix.of fun p j ↦ match e.symm p with
      | Sum.inl i => if i = j then 1 else 0
      | Sum.inr _ => 0
    let Φb : Matrix (Fin (N + N)) (Fin N) ℝ :=
      Matrix.of fun p j ↦ match e.symm p with
        | Sum.inl i => G i j
        | Sum.inr i => if i = j then Real.sqrt ε else 0
    let Wa := ccaOptimalWa Φa Φb (le_min hKN hKN)
    let Wb := ccaOptimalWb Φa Φb (le_min hKN hKN)
    (Φaᵀ * Φa).PosDef ∧ (Φbᵀ * Φb).PosDef ∧ Φaᵀ * Φb = G ∧ Φbᵀ * Φb = Gᵀ * G + ε • 1 ∧
      IsCCADiagFeasible Φa Φb Wa Wb ∧
      (∀ (Wa' Wb' : Matrix (Fin N) (Fin K) ℝ), IsCCAWhitened Φa Φb Wa' Wb' →
        barlowTwinsLoss α (whitenedCrossCorr (Φa * Wa) (Φb * Wb)) ≤
          barlowTwinsLoss α (whitenedCrossCorr (Φa * Wa') (Φb * Wb'))) ∧
      (whitenedCrossCorr (Φa * Wa) (Φb * Wb)).rank = G.rank ∧
      LinearMap.range G.toEuclideanLin ≤
        LinearMap.range ((1 : Matrix (Fin N) (Fin N) ℝ) * Wa).toEuclideanLin ∧
      (G.rank = K →
        LinearMap.range ((1 : Matrix (Fin N) (Fin N) ℝ) * Wa).toEuclideanLin =
          LinearMap.range G.toEuclideanLin) := by
  intro e Φa Φb Wa Wb
  have hCa_eq : Φaᵀ * Φa = 1 := by
    ext a b; rw [Matrix.mul_apply, ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
    simp [Φa, e.symm_apply_apply, Matrix.one_apply, eq_comm]
  have hCb_eq : Φbᵀ * Φb = Gᵀ * G + ε • 1 := by
    ext a b; rw [Matrix.mul_apply, ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
    simp only [Φb, Matrix.transpose_apply, Matrix.of_apply, e.symm_apply_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    congr 1; by_cases hab : a = b
    · subst hab; simp [Real.mul_self_sqrt hε.le]
    · simp only [hab, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by by_cases hia : i = a <;> simp [hia, hab]
  have hCab_eq : Φaᵀ * Φb = G := by
    ext a b; rw [Matrix.mul_apply, ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
    simp [Φa, Φb, e.symm_apply_apply]
  have hCa : (Φaᵀ * Φa).PosDef := hCa_eq ▸ Matrix.PosDef.one
  have hCb : (Φbᵀ * Φb).PosDef := by
    have hct : Gᵀ * G = Gᴴ * G := by ext i j; rfl
    rw [hCb_eq, hct]
    exact (Matrix.PosDef.one.smul hε).posSemidef_add (Matrix.posSemidef_conjTranspose_mul_self G)
  have hNN : 0 < N + N := Nat.add_pos_left hN N
  have hFeas := (isCCADiagFeasible_ccaOptimal hNN hCa hCb (le_min hKN hKN)).1
  have hRank := rank_whitenedCrossCorr_ccaOptimal hNN hCa hCb (le_min hKN hKN)
  rw [hCab_eq, min_eq_right hrank] at hRank
  let T := ccaWhitenedOp Φa Φb; let S := CFC.sqrt (Φbᵀ * Φb)
  have hA1 : (CFC.sqrt (Φaᵀ * Φa))⁻¹ = 1 := by rw [hCa_eq, CFC.sqrt_one, inv_one]
  have hT_eq : T = G * S⁻¹ := by
    dsimp only [T]; rw [ccaWhitenedOp_def, hA1, hCab_eq, Matrix.one_mul]
  have hS_det : S.det ≠ 0 := fun h ↦ lt_irrefl (0 : ℝ) <| by
    have hp := hCb.det_pos; rwa [← hCb.posSemidef.sqrt_mul_transpose_sqrt, Matrix.det_mul, h,
      zero_mul] at hp
  have hTS_eq_G : T * S = G := by
    rw [hT_eq, Matrix.mul_assoc, Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS_det),
      Matrix.mul_one]
  have hT_rank : T.rank ≤ K := (hT_eq ▸ Matrix.rank_mul_le_left G S⁻¹).trans hrank
  let D_T := Matrix.canonicalFullSVD T
  have hDT : D_T.IsFullSVD T := Matrix.isFullSVD_canonicalFullSVD T
  rcases (Matrix.FullSVD.isFullSVD_iff D_T T).mp hDT with ⟨hUT, _, _, _, hTeq⟩
  let U_K : Matrix (Fin N) (Fin K) ℝ := D_T.U.submatrix id (Fin.castLE hKN)
  let M_K : Matrix (Fin K) (Fin N) ℝ :=
    Matrix.of fun k j ↦ (D_T.sigmaMatrix * D_T.Vᵀ) (Fin.castLE hKN k) j
  have hT_fac : T = U_K * M_K := by
    rw [hTeq, Matrix.FullSVD.eval_def, Matrix.mul_assoc]; ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin N ↦ (r : ℕ) < K)]
    have htail : ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ ¬(r : ℕ) < K),
        D_T.U i r * (D_T.sigmaMatrix * D_T.Vᵀ) r j = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hge : K ≤ (r : ℕ) := not_lt.mp (Finset.mem_filter.mp hr).2
        have hsig0 : ∀ c : Fin N, D_T.sigmaMatrix r c = 0 := fun c ↦ by
          rw [Matrix.FullSVD.sigmaMatrix_apply]; split_ifs with hrc
          · exact fullSVD_s_eq_zero_of_rank_le hDT _ (hT_rank.trans hge)
          · rfl
        have hrow0 : (D_T.sigmaMatrix * D_T.Vᵀ) r j = 0 := by
          rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun c _ ↦ by rw [hsig0 c, zero_mul]
        rw [hrow0, mul_zero]
    rw [htail, add_zero]; symm
    exact Finset.sum_bij (fun (k : Fin K) _ ↦ Fin.castLE hKN k) (fun k _ ↦ by simp [k.2])
      (fun _ _ _ _ h ↦ Fin.castLE_injective hKN h)
      (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
      fun k _ ↦ by simp [U_K, M_K]
  have hWa_eq : (1 : Matrix (Fin N) (Fin N) ℝ) * Wa = Real.sqrt (N + N) • U_K := by
    rw [Matrix.one_mul]; dsimp only [Wa, U_K, D_T, T]
    rw [ccaOptimalWa_def, hA1, Matrix.one_mul, Nat.cast_add]
  have hWa_range_eq : LinearMap.range ((1 : Matrix (Fin N) (Fin N) ℝ) * Wa).toEuclideanLin =
      LinearMap.range U_K.toEuclideanLin := by
    rw [hWa_eq]; have hsqrt_ne : Real.sqrt (N + N) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    exact le_antisymm
      (fun _ ⟨x, hx⟩ ↦ ⟨Real.sqrt (N + N) • x, by simp [← hx, Matrix.toEuclideanLin, map_smul]⟩)
      fun _ ⟨x, hx⟩ ↦ ⟨(Real.sqrt (N + N))⁻¹ • x,
        by simp [← hx, Matrix.toEuclideanLin, map_smul, smul_smul, hsqrt_ne]⟩
  have hG_le : LinearMap.range G.toEuclideanLin ≤
      LinearMap.range ((1 : Matrix (Fin N) (Fin N) ℝ) * Wa).toEuclideanLin := by
    rw [hWa_range_eq]; exact range_le_of_mul_eq (by rw [← hTS_eq_G, hT_fac, Matrix.mul_assoc])
  have hEq_range : G.rank = K →
      LinearMap.range ((1 : Matrix (Fin N) (Fin N) ℝ) * Wa).toEuclideanLin =
        LinearMap.range G.toEuclideanLin := fun hGrank ↦ by
    have hUK_rank : U_K.rank = K :=
      rank_eq_of_isOrthonormalCols (submatrix_orth_isOrthonormalCols hUT (Fin.castLE_injective hKN))
    refine (Submodule.eq_of_le_of_finrank_le hG_le ?_).symm
    rw [hWa_range_eq, ← Matrix.rank_eq_finrank_range_toEuclideanLin,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin, hUK_rank, hGrank]
  exact ⟨hCa, hCb, hCab_eq, hCb_eq, hFeas, fun Wa' Wb' hW ↦
    barlowTwinsLoss_ccaOptimal_le_of_one_le hNN hCa hCb (le_min hKN hKN) hα hW,
    hRank, hG_le, hEq_range⟩

/-- **Centered Affine-Probe Zero-Error Characterization**: for `0 < N` and any column-centered
representation `Zstar` (`IsColumnCentered Zstar`), an affine probe `(W, b)` achieves zero loss on
`Y` if and only if the centered target `centeringMatrix N * Y` lies in the column space of
`Zstar`. -/
theorem exists_affineProbeLoss_eq_zero_iff {N K C : ℕ} (hN : 0 < N)
    (Y : Matrix (Fin N) (Fin C) ℝ) {Zstar : Matrix (Fin N) (Fin K) ℝ}
    (hZ : IsColumnCentered Zstar) :
    (∃ (W : Matrix (Fin K) (Fin C) ℝ) (b : Fin C → ℝ), affineProbeLoss Y Zstar W b = 0) ↔
      LinearMap.range (centeringMatrix N * Y).toEuclideanLin ≤
        LinearMap.range Zstar.toEuclideanLin := by
  rw [← exists_linearProbeLoss_eq_zero_iff]
  constructor
  · rintro ⟨W, b, h0⟩; rw [affineProbeLoss_eq_zero_iff_sub] at h0
    refine ⟨W, (linearProbeLoss_eq_zero_iff_sub _ _ _).mpr ?_⟩
    rw [h0, Matrix.mul_add, ← Matrix.mul_assoc,
      centeringMatrix_mul_eq_self_of_isColumnCentered hZ,
      centeringMatrix_mul_rowConstMatrix hN, add_zero]
  · rintro ⟨W, hW⟩; rw [linearProbeLoss_eq_zero_iff_sub] at hW
    let b : Fin C → ℝ := fun c ↦ (N : ℝ)⁻¹ * ∑ m : Fin N, Y m c
    refine ⟨W, b, (affineProbeLoss_eq_zero_iff_sub _ _ _ _).mpr ?_⟩
    have hrow : Y - centeringMatrix N * Y = rowConstMatrix N b := by
      rw [centeringMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
      ext i c; simp [b, Matrix.mul_apply]
    rw [← hW, ← hrow]; abel

end Papers.arxiv_2205_11508
