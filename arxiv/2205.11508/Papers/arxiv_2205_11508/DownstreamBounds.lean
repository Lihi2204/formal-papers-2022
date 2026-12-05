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

public import Papers.arxiv_2205_11508.DownstreamVICReg
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Eckart–Young Downstream Rank Bounds, Tightness, and VICReg–SimCLR Gap

This module formalizes the sharp Eckart–Young rank-`R` downstream error bounds and tightness,
VICReg–SimCLR downstream gap bounds, and the `cor:rank` lower-bound counterexample from Randall
Balestriero and Yann LeCun, *Contrastive and Non-Contrastive Self-Supervised Learning Recover
Global and Local Spectral Embedding Methods* (`arXiv:2205.11508v1`). All declarations in this
module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2205.11508».downstream_rank_bounds`,
  `Papers.«arxiv-2205.11508».downstream_rank_lower_bound_tight`,
  `Papers.«arxiv-2205.11508».downstream_rank_upper_bound_tight`: Eckart–Young rank-`R` bounds and
  exact constructive tightness.
* `Papers.«arxiv-2205.11508».downstream_vicreg_simclr_gap_bounds`,
  `Papers.«arxiv-2205.11508».downstream_vicreg_simclr_gap_ge_tail_of_range_le`,
  `Papers.«arxiv-2205.11508».downstream_vicreg_simclr_gap_eq_tail_sum`,
  `Papers.«arxiv-2205.11508».downstream_cor_rank_gap_lower_bound_counterexample`: VICReg–SimCLR
  gap bounds and sharp `cor:rank` counterexample (`N = 4, K = 2, R = 1, C = 2`).

## Source correspondence

* `content/downstream.tex`: `\label{sec:not_equal}`, `\label{cor:rank}`.

## Formalization notes

See `Papers/arxiv-2205.11508/README.md` (`## Formalization Notes`) for verified notes on the
`1/2` normalization factor in `\label{cor:rank}` and the counterexample on `N = 4, K = 2, R = 1,
C = 2` where `Z_vic` fails to cover `range Y` while the tail lower bound holds whenever `range Y ≤
range Z_vic`.
-/

public section

namespace Papers.arxiv_2205_11508

open Matrix BigOperators
open scoped Matrix.Norms.Frobenius InnerProductSpace MatrixOrder

/-! ### 1. Best and Worst Downstream Error Bounds & Tightness -/

/-- **Eckart–Young Best and Worst Downstream Error Bounds**: for every target `Y : Matrix (Fin N)
(Fin C) ℝ`, rank cap `R`, and representation `Z_sim : Matrix (Fin N) (Fin K) ℝ` of rank `≤ R`,
the optimal downstream linear-probe loss lies between `(1 / 2) ∑_{j ≥ R} σ_j(Y)^2` and
`(1 / 2) ‖Y‖ ^ 2`. -/
theorem downstream_rank_bounds {N K C : ℕ} (Y : Matrix (Fin N) (Fin C) ℝ) (R : ℕ)
    {Z_sim : Matrix (Fin N) (Fin K) ℝ} (hrank : Z_sim.rank ≤ R) :
    (2 : ℝ)⁻¹ *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (min C N) ↦ R ≤ (j : ℕ)),
          ((toEuclideanLin Y).singularValues j) ^ 2 ≤
      linearProbeLoss Y Z_sim (Z_sim.pinv * Y) ∧
    linearProbeLoss Y Z_sim (Z_sim.pinv * Y) ≤ (2 : ℝ)⁻¹ * ‖Y‖ ^ 2 := by
  refine ⟨?_, (linearProbeLoss_pinv_le Y Z_sim 0).trans (by simp [linearProbeLoss_def])⟩
  rw [linearProbeLoss_def]
  have hB_rank : (Z_sim * (Z_sim.pinv * Y)).rank ≤ R := (Matrix.rank_mul_le_left _ _).trans hrank
  have hey := Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le Y hB_rank
  have hc : min C N = min (Fintype.card (Fin C)) (Fintype.card (Fin N)) := by simp
  have hcast : ∑ j ∈ Finset.univ.filter (fun j : Fin (min C N) ↦ R ≤ (j : ℕ)),
        ((toEuclideanLin Y).singularValues j) ^ 2 =
      ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin C)) (Fintype.card (Fin N))) ↦ R ≤ (j : ℕ)),
        ((toEuclideanLin Y).singularValues j) ^ 2 :=
    Finset.sum_bij (fun j _ ↦ Fin.cast hc j) (fun j hj ↦ by simpa using hj)
      (fun _ _ _ _ h ↦ (Fin.cast_injective hc) h)
      (fun j hj ↦ ⟨Fin.cast hc.symm j, by simpa using hj, by simp⟩) (fun _ _ ↦ rfl)
  rw [hcast]; exact mul_le_mul_of_nonneg_left hey (by positivity)

private lemma orthonormal_mds_factor {N K R : ℕ} (hRK : R ≤ K)
    {U_sub : Matrix (Fin N) (Fin R) ℝ} (hU : U_sub.IsOrthonormalCols) :
    let E_RK : Matrix (Fin R) (Fin K) ℝ := Matrix.of fun r k ↦ if r.1 = k.1 then 1 else 0
    let G : Matrix (Fin N) (Fin N) ℝ := U_sub * U_subᵀ
    let Z_sim : Matrix (Fin N) (Fin K) ℝ := U_sub * E_RK
    E_RK * E_RKᵀ = 1 ∧ G.PosSemidef ∧ G.rank = R ∧ mdsLoss G Z_sim = 0 ∧ Z_sim.rank = R := by
  intro E_RK G Z_sim
  have hE : E_RK * E_RKᵀ = 1 := by
    ext r1 r2; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hr : r1 = r2
    · subst hr; simp only [↓reduceIte]
      rw [Finset.sum_eq_single (Fin.castLE hRK r1)
        (fun k _ hk ↦ by simp [E_RK, show r1.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [E_RK]
    · simp only [hr, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : r1.1 = k.1
      · simp [E_RK, show r2.1 ≠ k.1 from fun h ↦ hr (Fin.ext (h1.trans h.symm))]
      · simp [E_RK, h1]
  have hGpsd : G.PosSemidef := by
    have hct : U_subᵀ = U_subᴴ := by ext i j; rfl
    dsimp [G]; rw [hct]; exact Matrix.posSemidef_self_mul_conjTranspose U_sub
  have hU_rank : U_sub.rank = R := rank_eq_of_isOrthonormalCols hU
  have hZ_GGT : Z_sim * Z_simᵀ = G := by
    dsimp [Z_sim, G]
    calc U_sub * E_RK * (U_sub * E_RK)ᵀ
        = U_sub * (E_RK * E_RKᵀ) * U_subᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U_sub * U_subᵀ := by rw [hE, Matrix.mul_one]
  have hGrank : G.rank = R := by
    dsimp [G]; have hct : U_sub * U_subᵀ = U_subᴴᴴ * U_subᴴ := by simp
    rw [hct, Matrix.rank_conjTranspose_mul_self, Matrix.rank_conjTranspose, hU_rank]
  exact ⟨hE, hGpsd, hGrank,
    by rw [mdsLoss_def, hZ_GGT, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)],
    le_antisymm ((Matrix.rank_mul_le_left _ _).trans hU_rank.le)
      (hGrank.symm ▸ hZ_GGT ▸ Matrix.rank_mul_le_left _ _)⟩

/-- **Tightness of the Lower Bound**: when `R ≤ K` and `R ≤ N`, there exist an explicit PSD
relation matrix `G` of rank `R` and its SimCLR / MDS factor `Z_sim` (`mdsLoss G Z_sim = 0`,
`Z_sim.rank = R`) attaining the exact Eckart–Young lower bound. -/
theorem downstream_rank_lower_bound_tight {N K C R : ℕ}
    (Y : Matrix (Fin N) (Fin C) ℝ) (hRK : R ≤ K) (hRN : R ≤ N) :
    ∃ (G : Matrix (Fin N) (Fin N) ℝ) (Z_sim : Matrix (Fin N) (Fin K) ℝ),
      G.PosSemidef ∧ G.rank = R ∧ mdsLoss G Z_sim = 0 ∧ Z_sim.rank = R ∧
        linearProbeLoss Y Z_sim (Z_sim.pinv * Y) =
          (2 : ℝ)⁻¹ *
            ∑ j ∈ Finset.univ.filter (fun j : Fin (min C N) ↦ R ≤ (j : ℕ)),
              ((toEuclideanLin Y).singularValues j) ^ 2 := by
  let D_Y := Matrix.canonicalFullSVD Y
  have hDY : D_Y.IsFullSVD Y := Matrix.isFullSVD_canonicalFullSVD Y
  rcases (Matrix.FullSVD.isFullSVD_iff D_Y Y).mp hDY with ⟨hUY, hVY, _, _, hYeq⟩
  let U_R : Matrix (Fin N) (Fin R) ℝ := D_Y.U.submatrix id (Fin.castLE hRN)
  let E_RK : Matrix (Fin R) (Fin K) ℝ := Matrix.of fun r k ↦ if r.1 = k.1 then 1 else 0
  let Z_sim : Matrix (Fin N) (Fin K) ℝ := U_R * E_RK
  rcases orthonormal_mds_factor hRK
    (submatrix_orth_isOrthonormalCols hUY (Fin.castLE_injective hRN))
    with ⟨hE_ET, hGpsd, hGrank, hmds, hZrank⟩
  refine ⟨U_R * U_Rᵀ, Z_sim, hGpsd, hGrank, hmds, hZrank, le_antisymm ?_
    (downstream_rank_bounds Y R hZrank.le).1⟩
  let W0 : Matrix (Fin K) (Fin C) ℝ := E_RKᵀ * U_Rᵀ * Y
  have hZW0 : Z_sim * W0 = U_R * U_Rᵀ * Y := by
    calc U_R * E_RK * (E_RKᵀ * U_Rᵀ * Y)
        = U_R * (E_RK * E_RKᵀ) * U_Rᵀ * Y := by simp only [Matrix.mul_assoc]
      _ = U_R * U_Rᵀ * Y := by rw [hE_ET, Matrix.mul_one]
  calc linearProbeLoss Y Z_sim (Z_sim.pinv * Y)
      ≤ linearProbeLoss Y Z_sim W0 := linearProbeLoss_pinv_le Y Z_sim W0
    _ = (2 : ℝ)⁻¹ * ‖(1 - U_R * U_Rᵀ) * Y‖ ^ 2 := by
        rw [linearProbeLoss_def, hZW0, Matrix.sub_mul, Matrix.one_mul]
    _ = (2 : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin (min C N) ↦ R ≤ (j : ℕ)),
          ((toEuclideanLin Y).singularValues j) ^ 2 := by
        congr 1
        have hUY_T_orth : D_Y.Uᵀ.IsOrthonormalCols := by
          rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
          exact orth_mul_transpose hUY
        conv_lhs => rw [hYeq, Matrix.FullSVD.eval_def]
        rw [show (1 - U_R * U_Rᵀ) * (D_Y.U * D_Y.sigmaMatrix * D_Y.Vᵀ) =
          ((1 - U_R * U_Rᵀ) * D_Y.U * D_Y.sigmaMatrix) * D_Y.Vᵀ by simp only [Matrix.mul_assoc],
          (orth_isOrthonormalCols hVY).frobenius_norm_mul_transpose_right]
        have hUT_proj : D_Y.Uᵀ * ((1 - U_R * U_Rᵀ) * D_Y.U * D_Y.sigmaMatrix) =
            Matrix.diagonal (fun i : Fin N ↦ if R ≤ (i : ℕ) then (1 : ℝ) else 0) *
              D_Y.sigmaMatrix := by
          rw [← Matrix.mul_assoc D_Y.Uᵀ _ D_Y.sigmaMatrix]; congr 1
          have hUTU : D_Y.Uᵀ * D_Y.U = 1 := orth_transpose_mul hUY
          have hUT_UR : D_Y.Uᵀ * U_R =
              Matrix.of fun (i : Fin N) (r : Fin R) ↦ if i.1 = r.1 then 1 else 0 := by
            ext i r; simpa [U_R, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
              congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i (Fin.castLE hRN r)) hUTU
          rw [show D_Y.Uᵀ * ((1 - U_R * U_Rᵀ) * D_Y.U) = D_Y.Uᵀ * D_Y.U - (D_Y.Uᵀ * U_R) *
            (D_Y.Uᵀ * U_R)ᵀ by simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul,
              Matrix.mul_assoc], hUTU, hUT_UR]
          ext i1 i2; rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
            Matrix.diagonal_apply]
          by_cases hi : i1 = i2
          · subst hi; simp only [↓reduceIte, Matrix.transpose_apply, Matrix.of_apply]
            by_cases hR : R ≤ (i1 : ℕ)
            · simp only [hR, ↓reduceIte]
              rw [Finset.sum_eq_zero fun r _ ↦ by simp [show i1.1 ≠ r.1 by omega], sub_zero]
            · simp only [hR, ↓reduceIte]; push Not at hR
              rw [Finset.sum_eq_single ⟨i1.1, hR⟩
                (fun r _ hr ↦ by simp [show i1.1 ≠ r.1 from fun h ↦ hr (Fin.ext h.symm)])
                (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
          · simp only [hi, ↓reduceIte]
            rw [Finset.sum_eq_zero (fun r _ ↦ by
              simp only [Matrix.transpose_apply, Matrix.of_apply]
              by_cases h1 : i1.1 = r.1
              · simp [show i2.1 ≠ r.1 from fun h ↦ hi (Fin.ext (h1.trans h.symm))]
              · simp [h1]), sub_zero]
        rw [← hUY_T_orth.frobenius_norm_mul_left_eq, hUT_proj, frobenius_norm_sq_entries]
        have hrow_sq : ∀ i : Fin N,
            (∑ c : Fin C, (Matrix.diagonal (fun i : Fin N ↦
                if R ≤ (i : ℕ) then (1 : ℝ) else 0) * D_Y.sigmaMatrix) i c ^ 2) =
              if hi : i.1 < min N C ∧ R ≤ (i : ℕ) then (D_Y.s ⟨i.1, hi.1⟩) ^ 2 else 0 := fun i ↦ by
          by_cases hi : i.1 < min N C ∧ R ≤ (i : ℕ)
          · split_ifs
            rw [Finset.sum_eq_single ⟨i.1, (Nat.lt_min.mp hi.1).2⟩ (fun c _ hc ↦ by
              rw [Matrix.diagonal_mul, Matrix.FullSVD.sigmaMatrix_apply]
              simp [show i.1 ≠ c.1 from fun h ↦ hc (Fin.ext h.symm)])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp [Matrix.diagonal_mul, hi.2, Matrix.FullSVD.sigmaMatrix_apply]
          · split_ifs; refine Finset.sum_eq_zero fun c _ ↦ ?_
            rw [Matrix.diagonal_mul, Matrix.FullSVD.sigmaMatrix_apply]
            by_cases hic : i.1 = c.1
            · simp only [show ¬(R ≤ (i : ℕ)) from fun hR ↦ hi ⟨Nat.lt_min.2 ⟨i.2, hic ▸ c.2⟩, hR⟩,
                ↓reduceIte, zero_mul, zero_pow (by decide : 2 ≠ 0)]
            · simp only [hic, ↓reduceDIte, mul_zero, zero_pow (by decide : 2 ≠ 0)]
        simp_rw [hrow_sq]
        let embJ : Fin (min C N) ↪ Fin N :=
          ⟨fun j ↦ ⟨j.1, (Nat.lt_min.mp j.2).2⟩,
            fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
        rw [← Finset.sum_subset (Finset.subset_univ
          ((Finset.univ.filter (fun j : Fin (min C N) ↦ R ≤ (j : ℕ))).map embJ))]
        · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjlt : (embJ j).1 < min N C :=
            Nat.lt_min.2 ⟨(Nat.lt_min.mp j.2).2, (Nat.lt_min.mp j.2).1⟩
          split_ifs with h'
          · exact congrArg (· ^ 2) (hDY.singularValues_eq ⟨j.1, hjlt⟩)
          · exact False.elim (h' ⟨hjlt, (Finset.mem_filter.mp hj).2⟩)
        · intro i _ hi_not
          have hnot : ¬(i.1 < min N C ∧ R ≤ (i : ℕ)) := fun ⟨hilt, hiR⟩ ↦
            hi_not (Finset.mem_map.mpr
              ⟨⟨i.1, Nat.lt_min.2 ⟨(Nat.lt_min.mp hilt).2, i.2⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiR⟩, Fin.ext rfl⟩)
          split_ifs; rfl

/-- **Tightness of the Upper Bound**: when `R ≤ K` and `R + Y.rank ≤ N`, there exist an explicit
PSD relation matrix `G` of rank `R` orthogonal to `Y` and its SimCLR / MDS factor `Z_sim`
(`mdsLoss G Z_sim = 0`, `Z_sim.rank = R`) incurring the worst-case downstream loss
`(1 / 2) ‖Y‖ ^ 2`. -/
theorem downstream_rank_upper_bound_tight {N K C R : ℕ}
    (Y : Matrix (Fin N) (Fin C) ℝ) (hRK : R ≤ K) (hRY : R + Y.rank ≤ N) :
    ∃ (G : Matrix (Fin N) (Fin N) ℝ) (Z_sim : Matrix (Fin N) (Fin K) ℝ),
      G.PosSemidef ∧ G.rank = R ∧ mdsLoss G Z_sim = 0 ∧ Z_sim.rank = R ∧
        linearProbeLoss Y Z_sim (Z_sim.pinv * Y) = (2 : ℝ)⁻¹ * ‖Y‖ ^ 2 := by
  let D_Y := Matrix.canonicalFullSVD Y
  have hDY : D_Y.IsFullSVD Y := Matrix.isFullSVD_canonicalFullSVD Y
  rcases (Matrix.FullSVD.isFullSVD_iff D_Y Y).mp hDY with ⟨hUY, _, _, _, hYeq⟩
  let emb : Fin R ↪ Fin N :=
    ⟨fun r ↦ ⟨N - R + r.1, by omega⟩, fun _ _ h ↦
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let U_orth : Matrix (Fin N) (Fin R) ℝ := D_Y.U.submatrix id emb
  have hUO_Y : U_orthᵀ * Y = 0 := by
    have hUO_sig : U_orthᵀ * D_Y.U * D_Y.sigmaMatrix = 0 := by
      have hUO_U : U_orthᵀ * D_Y.U =
          Matrix.of fun (r : Fin R) (i : Fin N) ↦ if emb r = i then 1 else 0 := by
        ext r i; simpa [U_orth, Matrix.mul_apply, Matrix.one_apply] using
          congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M (emb r) i) (orth_transpose_mul hUY)
      rw [hUO_U]; ext r c
      rw [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_eq_single (emb r)
        (fun i _ hi ↦ by simp [hi.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [Matrix.of_apply, ↓reduceIte, one_mul, Matrix.FullSVD.sigmaMatrix_apply]
      split_ifs with hrc
      · exact fullSVD_s_eq_zero_of_rank_le hDY (Nat.lt_min.2 ⟨(emb r).2, hrc ▸ c.2⟩)
          (by have := r.isLt; change Y.rank ≤ N - R + r.1; omega)
      · rfl
    rw [hYeq, Matrix.FullSVD.eval_def]
    calc U_orthᵀ * (D_Y.U * D_Y.sigmaMatrix * D_Y.Vᵀ)
        = (U_orthᵀ * D_Y.U * D_Y.sigmaMatrix) * D_Y.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hUO_sig, Matrix.zero_mul]
  let E_RK : Matrix (Fin R) (Fin K) ℝ := Matrix.of fun r k ↦ if r.1 = k.1 then 1 else 0
  let Z_sim : Matrix (Fin N) (Fin K) ℝ := U_orth * E_RK
  rcases orthonormal_mds_factor hRK (submatrix_orth_isOrthonormalCols hUY emb.injective)
    with ⟨_, hGpsd, hGrank, hmds, hZrank⟩
  refine ⟨U_orth * U_orthᵀ, Z_sim, hGpsd, hGrank, hmds, hZrank, ?_⟩
  have hZTY : Z_simᵀ * Y = 0 := by
    dsimp [Z_sim]; rw [Matrix.transpose_mul, Matrix.mul_assoc, hUO_Y, Matrix.mul_zero]
  have h0_min := (linearProbeLoss_isMin_iff_normal_eq Y Z_sim 0).mpr (by rw [Matrix.mul_zero, hZTY])
  simpa [linearProbeLoss_def] using le_antisymm (linearProbeLoss_pinv_le Y Z_sim 0) (h0_min _)

/-- **VICReg vs SimCLR Downstream Gap Bounds**: whenever `Z_sim`'s column space is contained in
`Z_vic`'s column space, the optimal downstream loss gap is nonnegative and at most
`(1 / 2) ‖Y‖ ^ 2`. -/
theorem downstream_vicreg_simclr_gap_bounds {N K1 K2 C : ℕ} (Y : Matrix (Fin N) (Fin C) ℝ)
    {Z_sim : Matrix (Fin N) (Fin K1) ℝ} {Z_vic : Matrix (Fin N) (Fin K2) ℝ}
    (hsub : LinearMap.range Z_sim.toEuclideanLin ≤ LinearMap.range Z_vic.toEuclideanLin) :
    0 ≤ linearProbeLoss Y Z_sim (Z_sim.pinv * Y) -
        linearProbeLoss Y Z_vic (Z_vic.pinv * Y) ∧
      linearProbeLoss Y Z_sim (Z_sim.pinv * Y) -
          linearProbeLoss Y Z_vic (Z_vic.pinv * Y) ≤ (2 : ℝ)⁻¹ * ‖Y‖ ^ 2 := by
  have hfactor : Z_vic * (Z_vic.pinv * Z_sim) = Z_sim :=
    ((linearProbeLoss_eq_zero_iff_sub Z_sim Z_vic _).mp
      ((linearProbeLoss_pinv_eq_zero_iff Z_sim Z_vic).mpr hsub)).symm
  have hle : linearProbeLoss Y Z_vic (Z_vic.pinv * Y) ≤ linearProbeLoss Y Z_sim (Z_sim.pinv * Y) :=
    (linearProbeLoss_pinv_le Y Z_vic (Z_vic.pinv * Z_sim * (Z_sim.pinv * Y))).trans_eq (by
      rw [linearProbeLoss_def, linearProbeLoss_def, ← Matrix.mul_assoc, hfactor])
  have hsim_ub : linearProbeLoss Y Z_sim (Z_sim.pinv * Y) ≤ (2 : ℝ)⁻¹ * ‖Y‖ ^ 2 :=
    (linearProbeLoss_pinv_le Y Z_sim 0).trans (by simp [linearProbeLoss_def])
  have hvic_nn : 0 ≤ linearProbeLoss Y Z_vic (Z_vic.pinv * Y) := by
    rw [linearProbeLoss_def]; positivity
  exact ⟨by linarith, by linarith⟩

/-- When `Z_vic` spans `LinearMap.range Y.toEuclideanLin` and `Z_sim` has rank `≤ R`, the
VICReg–SimCLR downstream loss gap is at least `(1 / 2) ∑_{j ≥ R} σ_j(Y)^2`. -/
theorem downstream_vicreg_simclr_gap_ge_tail_of_range_le {N K1 K2 C : ℕ}
    (Y : Matrix (Fin N) (Fin C) ℝ) (R : ℕ)
    {Z_sim : Matrix (Fin N) (Fin K1) ℝ} {Z_vic : Matrix (Fin N) (Fin K2) ℝ}
    (hrank : Z_sim.rank ≤ R)
    (hY_vic : LinearMap.range Y.toEuclideanLin ≤ LinearMap.range Z_vic.toEuclideanLin) :
    (2 : ℝ)⁻¹ *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (min C N) ↦ R ≤ (j : ℕ)),
          ((toEuclideanLin Y).singularValues j) ^ 2 ≤
      linearProbeLoss Y Z_sim (Z_sim.pinv * Y) -
        linearProbeLoss Y Z_vic (Z_vic.pinv * Y) := by
  rw [(linearProbeLoss_pinv_eq_zero_iff Y Z_vic).mpr hY_vic, sub_zero]
  exact (downstream_rank_bounds Y R hrank).1

/-- When `Z_vic` spans `LinearMap.range Y.toEuclideanLin` and `Z_sim` attains the Eckart–Young
rank-`R` lower bound, the VICReg–SimCLR gap equals `(1 / 2) ∑_{j ≥ R} σ_j(Y)^2`. -/
theorem downstream_vicreg_simclr_gap_eq_tail_sum {N K1 K2 C : ℕ}
    (Y : Matrix (Fin N) (Fin C) ℝ) (R : ℕ)
    {Z_sim : Matrix (Fin N) (Fin K1) ℝ} {Z_vic : Matrix (Fin N) (Fin K2) ℝ}
    (hsim : linearProbeLoss Y Z_sim (Z_sim.pinv * Y) =
      (2 : ℝ)⁻¹ *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (min C N) ↦ R ≤ (j : ℕ)),
          ((toEuclideanLin Y).singularValues j) ^ 2)
    (hY_vic : LinearMap.range Y.toEuclideanLin ≤ LinearMap.range Z_vic.toEuclideanLin) :
    linearProbeLoss Y Z_sim (Z_sim.pinv * Y) -
        linearProbeLoss Y Z_vic (Z_vic.pinv * Y) =
      (2 : ℝ)⁻¹ *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (min C N) ↦ R ≤ (j : ℕ)),
          ((toEuclideanLin Y).singularValues j) ^ 2 := by
  rw [(linearProbeLoss_pinv_eq_zero_iff Y Z_vic).mpr hY_vic, sub_zero, hsim]

/-! ### 2. `cor:rank` Lower-Bound Counterexample (`N = 4, K = 2, R = 1, C = 2`) -/

private noncomputable def corRankY : Matrix (Fin 4) (Fin 2) ℝ :=
  !![(1 : ℝ), 2⁻¹; 1, 2⁻¹; -1, 2⁻¹; -1, 2⁻¹]

private noncomputable def corRankG : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(4 : ℝ)⁻¹, 4⁻¹, -4⁻¹, -4⁻¹; 4⁻¹, 4⁻¹, -4⁻¹, -4⁻¹;
     -4⁻¹, -4⁻¹, 4⁻¹, 4⁻¹; -4⁻¹, -4⁻¹, 4⁻¹, 4⁻¹]

private noncomputable def corRankZsim : Matrix (Fin 4) (Fin 2) ℝ :=
  !![(2 : ℝ)⁻¹, 0; 2⁻¹, 0; -2⁻¹, 0; -2⁻¹, 0]

private def corRankZvicC : Matrix (Fin 4) (Fin 2) ℝ :=
  !![(1 : ℝ), 1; 1, -1; -1, 1; -1, -1]

private noncomputable def corRankU1 : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ ![(2 : ℝ)⁻¹, 2⁻¹, -2⁻¹, -2⁻¹] i

private lemma corRankU1_mul_conj : corRankU1 * corRankU1ᴴ = corRankG := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [corRankU1, corRankG, Matrix.mul_apply, Function.swap] <;> norm_num

private lemma corRankG_posSemidef : corRankG.PosSemidef :=
  corRankU1_mul_conj ▸ Matrix.posSemidef_self_mul_conjTranspose corRankU1

private lemma corRankG_isSymm : corRankG.IsSymm := corRankG_posSemidef.isHermitian.isSymm

private lemma corRankG_isColumnCentered : IsColumnCentered corRankG := by
  rw [isColumnCentered_iff]; intro j; fin_cases j <;>
    simp [corRankG, Fin.sum_univ_four]

private lemma linearProbeLoss_rank1_plus_const_eq {K : ℕ}
    {Z : Matrix (Fin 4) (Fin K) ℝ} (hZc : IsColumnCentered Z)
    (hZ0 : LinearMap.range corRankZsim.toEuclideanLin ≤ LinearMap.range Z.toEuclideanLin) :
    linearProbeLoss corRankY Z (Z.pinv * corRankY) = 2⁻¹ := by
  let Y₀ : Matrix (Fin 4) (Fin 2) ℝ := !![(1 : ℝ), 0; 1, 0; -1, 0; -1, 0]
  let Y₁ : Matrix (Fin 4) (Fin 2) ℝ := !![(0 : ℝ), 2⁻¹; 0, 2⁻¹; 0, 2⁻¹; 0, 2⁻¹]
  have hYeq : corRankY = Y₀ + Y₁ := by
    ext i c; fin_cases i <;> fin_cases c <;> simp [corRankY, Y₀, Y₁]
  have hY₀_mem : LinearMap.range Y₀.toEuclideanLin ≤ LinearMap.range Z.toEuclideanLin :=
    (range_le_of_mul_eq (A := corRankZsim) (B := !![(2 : ℝ), 0; 0, 0])
      (by ext i c; fin_cases i <;> fin_cases c <;> simp [corRankZsim, Y₀, Matrix.mul_apply,
        Fin.sum_univ_two])).trans hZ0
  obtain ⟨W₀, hW₀⟩ := (exists_linearProbeLoss_eq_zero_iff Y₀ Z).mpr hY₀_mem
  rw [linearProbeLoss_eq_zero_iff_sub] at hW₀
  have horth : ∀ W : Matrix (Fin K) (Fin 2) ℝ, 1 ≤ ‖corRankY - Z * W‖ ^ 2 := fun W ↦ by
    have hsumZW1 : ∑ i : Fin 4, (Z * W) i 1 = 0 := by
      simp only [Matrix.mul_apply, Finset.sum_comm (s := Finset.univ), ← Finset.sum_mul]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [(isColumnCentered_iff Z).mp hZc k, zero_mul]
    rw [frobenius_norm_sq_entries, Fin.sum_univ_four]
    simp only [Fin.sum_univ_two, Matrix.sub_apply]
    change (corRankY 0 0 - (Z * W) 0 0) ^ 2 + (2⁻¹ - (Z * W) 0 1) ^ 2 +
      ((corRankY 1 0 - (Z * W) 1 0) ^ 2 + (2⁻¹ - (Z * W) 1 1) ^ 2) +
      ((corRankY 2 0 - (Z * W) 2 0) ^ 2 + (2⁻¹ - (Z * W) 2 1) ^ 2) +
      ((corRankY 3 0 - (Z * W) 3 0) ^ 2 + (2⁻¹ - (Z * W) 3 1) ^ 2) ≥ 1
    rw [Fin.sum_univ_four] at hsumZW1
    nlinarith [sq_nonneg (corRankY 0 0 - (Z * W) 0 0),
      sq_nonneg (corRankY 1 0 - (Z * W) 1 0),
      sq_nonneg (corRankY 2 0 - (Z * W) 2 0),
      sq_nonneg (corRankY 3 0 - (Z * W) 3 0),
      sq_nonneg ((Z * W) 0 1), sq_nonneg ((Z * W) 1 1),
      sq_nonneg ((Z * W) 2 1), sq_nonneg ((Z * W) 3 1)]
  have hW₀_val : linearProbeLoss corRankY Z W₀ = 2⁻¹ := by
    rw [linearProbeLoss_def, hYeq, hW₀, add_sub_cancel_left, frobenius_norm_sq_entries,
      Fin.sum_univ_four]
    simp [Y₁, Fin.sum_univ_two]; norm_num
  have hlb : 1 ≤ ‖corRankY - Z * (Z.pinv * corRankY)‖ ^ 2 := horth (Z.pinv * corRankY)
  exact le_antisymm ((linearProbeLoss_pinv_le corRankY Z W₀).trans hW₀_val.le)
    (by rw [linearProbeLoss_def]; linarith)

private lemma cor_rank_Y_singularValue_one :
    ((toEuclideanLin corRankY).singularValues 1) = 1 := by
  let UY : Matrix (Fin 4) (Fin 4) ℝ :=
    !![(2 : ℝ)⁻¹, 2⁻¹, 2⁻¹, 2⁻¹; 2⁻¹, 2⁻¹, -2⁻¹, -2⁻¹;
       -2⁻¹, 2⁻¹, 2⁻¹, -2⁻¹; -2⁻¹, 2⁻¹, -2⁻¹, 2⁻¹]
  let D_Y : Matrix.FullSVD 4 2 := ⟨UY, ![(2 : ℝ), 1], 1⟩
  have hDY : D_Y.IsFullSVD corRankY := by
    rw [Matrix.FullSVD.isFullSVD_iff]
    refine ⟨?_, by simp [D_Y], fun i ↦ by fin_cases i <;> norm_num [D_Y],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | simp [D_Y], ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [D_Y, UY, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    · rw [Matrix.FullSVD.eval_def]; simp only [D_Y, Matrix.transpose_one, Matrix.mul_one]
      ext i c; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases c <;>
        simp [corRankY, UY, Fin.sum_univ_four, Matrix.FullSVD.sigmaMatrix_apply]
  have hs1 := hDY.singularValues_eq ⟨1, by decide⟩
  simpa [D_Y] using hs1.symm

private lemma cor_rank_vicregOptimal_part :
    ∃ hGsymm : corRankG.IsSymm,
      let Z_vic := vicregOptimalRepr 1 1 hGsymm (by decide : 2 ≤ 4)
      IsColumnCentered Z_vic ∧
      (∀ Z : Matrix (Fin 4) (Fin 2) ℝ,
        vicregQuadLoss 1 1 1 corRankG Z_vic ≤ vicregQuadLoss 1 1 1 corRankG Z) ∧
      Z_vic.rank = 2 ∧
      LinearMap.range corRankZsim.toEuclideanLin ≤ LinearMap.range Z_vic.toEuclideanLin ∧
      linearProbeLoss corRankY corRankZsim (corRankZsim.pinv * corRankY) -
        linearProbeLoss corRankY Z_vic (Z_vic.pinv * corRankY) = 0 := by
  have hGpsd := corRankG_posSemidef
  have hGsymm := corRankG_isSymm
  have hGcent := corRankG_isColumnCentered
  let A := vicregSpectralMatrix 1 1 corRankG
  have hAeq : A = centeringMatrix 4 + corRankG := by
    dsimp [A]; rw [vicregSpectralMatrix_def, graphLaplacian_def,
      degreeMatrix_eq_zero_of_isColumnCentered hGsymm hGcent, zero_sub, div_one, one_smul,
      sub_neg_eq_add]
  have hApsd : A.PosSemidef := by
    have hMM : centeringMatrix 4 * (centeringMatrix 4)ᴴ = centeringMatrix 4 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, centeringMatrix_transpose,
        centeringMatrix_mul_self (by norm_num)]
    exact hAeq ▸ (hMM ▸ Matrix.posSemidef_self_mul_conjTranspose (centeringMatrix 4)).add hGpsd
  let b : Fin 3 → EuclideanSpace ℝ (Fin 4) :=
    ![WithLp.toLp 2 ![(2 : ℝ)⁻¹, 2⁻¹, -2⁻¹, -2⁻¹],
      WithLp.toLp 2 ![(2 : ℝ)⁻¹, -2⁻¹, 2⁻¹, -2⁻¹],
      WithLp.toLp 2 ![(2 : ℝ)⁻¹, -2⁻¹, -2⁻¹, 2⁻¹]]
  have hb_orth : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]; intro i j; rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;> simp [b, dotProduct, Fin.sum_univ_four] <;> norm_num
  have hAb : A.toEuclideanLin (b 0) = (2 : ℝ) • b 0 ∧ A.toEuclideanLin (b 1) = b 1 ∧
      A.toEuclideanLin (b 2) = b 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [b, hAeq, centeringMatrix_def, corRankG, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  have hV3 : 3 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range b)) := by
    rw [finrank_span_eq_card hb_orth.linearIndependent, Fintype.card_fin]
  have hlam_ge1 : ∀ k : Fin 3,
      1 ≤ vicregEigenvalues 1 1 hGsymm (Fin.castLE (by decide : 3 ≤ 4) k) :=
    vicregEigenvalues_le_of_subspace 1 1 hGsymm (by decide) (Submodule.span ℝ (Set.range b)) hV3
      fun _ hx hx1 ↦ by
        rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx with ⟨c, rfl⟩
        have hsum_sq : ∑ j : Fin 3, c j ^ 2 = 1 := by
          have h1 : ‖∑ j : Fin 3, c j • b j‖ ^ 2 = 1 := by rw [hx1, one_pow]
          rw [← real_inner_self_eq_norm_sq, hb_orth.inner_sum] at h1
          simpa only [starRingEnd_apply, star_trivial, ← sq] using h1
        let w : Fin 3 → ℝ := fun j ↦ if j = 0 then 2 * c j else c j
        have hAx : A.toEuclideanLin (∑ j : Fin 3, c j • b j) = ∑ j : Fin 3, w j • b j := by
          rw [Fin.sum_univ_three, Fin.sum_univ_three]
          simp only [w, map_add, map_smul, hAb.1, hAb.2.1, hAb.2.2, smul_smul, mul_comm (c 0) 2]
          simp
        rw [hAx, hb_orth.inner_sum]
        simp only [starRingEnd_apply, star_trivial, Fin.sum_univ_three, w, ↓reduceIte,
          Fin.reduceEq]
        rw [Fin.sum_univ_three] at hsum_sq; nlinarith [sq_nonneg (c 0)]
  have hlam3_nn : 0 ≤ vicregEigenvalues 1 1 hGsymm 3 := by
    rw [vicregEigenvalues_eq_eigenvalues₀]; exact hApsd.eigenvalues₀_nonneg _
  have htr : ∑ i : Fin 4, vicregEigenvalues 1 1 hGsymm i = 4 := by
    have hAtr : A.trace = 4 := by
      rw [Matrix.trace, Fin.sum_univ_four]
      simp [hAeq, centeringMatrix_def, corRankG]; norm_num
    have hH := Matrix.isHermitian_iff_isSymm.mpr (vicregSpectralMatrix_isSymm 1 1 hGsymm)
    have hsum := hH.trace_eq_sum_eigenvalues
    have hsum1 : ∑ i : Fin 4, vicregEigenvalues 1 1 hGsymm i =
        ∑ j : Fin (Fintype.card (Fin 4)), hH.eigenvalues₀ j := by
      simp_rw [vicregEigenvalues_eq_eigenvalues₀]
      exact Equiv.sum_comp (Fin.castOrderIso (Fintype.card_fin 4).symm).toEquiv hH.eigenvalues₀
    have hsum2 : ∑ j : Fin 4, hH.eigenvalues j =
        ∑ j : Fin (Fintype.card (Fin 4)), hH.eigenvalues₀ j := by
      let f : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := Fintype.equivOfCardEq (Fintype.card_fin 4)
      rw [← Equiv.sum_comp f hH.eigenvalues]
      exact Finset.sum_congr rfl fun j _ ↦ hH.eigenvalues_apply_equivOfCardEq j
    exact hsum1.trans (hsum2.symm.trans (hsum.symm.trans hAtr))
  have hlam0_ge : 2 ≤ vicregEigenvalues 1 1 hGsymm 0 :=
    vicregEigenvalues_le_of_subspace 1 1 hGsymm (by decide : 1 ≤ 4) (Submodule.span ℝ {b 0})
      (by rw [finrank_span_singleton (hb_orth.ne_zero 0)]) (fun _ hx hx1 ↦ by
        rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
        rw [norm_smul, hb_orth.norm_eq_one 0, mul_one, Real.norm_eq_abs] at hx1
        have hc2 : c ^ 2 = 1 := by simpa [hx1] using (sq_abs c).symm
        have h00 : ⟪b 0, b 0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb_orth.1 0, one_pow]
        rw [map_smul, inner_smul_left, inner_smul_right, hAb.1, inner_smul_left, h00,
          starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial]
        nlinarith [hc2])
      0
  have hlam0_eq : vicregEigenvalues 1 1 hGsymm 0 = 2 := by
    rw [Fin.sum_univ_four] at htr
    have h1 : 1 ≤ vicregEigenvalues 1 1 hGsymm 1 := hlam_ge1 1
    have h2 : 1 ≤ vicregEigenvalues 1 1 hGsymm 2 := hlam_ge1 2
    linarith
  let Z_vic := vicregOptimalRepr 1 1 hGsymm (by decide : 2 ≤ 4)
  have hZvic_pos : ∀ i : Fin 2,
      0 < vicregEigenvalues 1 1 hGsymm (Fin.castLE (by decide : 2 ≤ 4) i) := fun i ↦ by
    fin_cases i
    · change 0 < vicregEigenvalues 1 1 hGsymm 0; linarith
    · exact lt_of_lt_of_le zero_lt_one (hlam_ge1 1)
  have hZvic_fin := finrank_le_range_vicregOptimalRepr_of_pos (by norm_num : 0 < 4) 1 1 hGsymm
    le_rfl (by decide : 2 ≤ 4) hZvic_pos
  have hZvic_rank : Z_vic.rank = 2 := le_antisymm ((Matrix.rank_le_width Z_vic).trans (by simp))
    (by rw [Matrix.rank_eq_finrank_range_toEuclideanLin]; exact hZvic_fin.2)
  have hZvic_cent : IsColumnCentered Z_vic :=
    isColumnCentered_vicregOptimalRepr (by norm_num) 1 1 hGsymm (by decide : 2 ≤ 4)
  have hZsim_le_Zvic : LinearMap.range corRankZsim.toEuclideanLin ≤
      LinearMap.range Z_vic.toEuclideanLin := by
    let e0 := vicregEigenvectorBasis 1 1 hGsymm 0
    have he0_mem : e0 ∈ LinearMap.range Z_vic.toEuclideanLin :=
      hZvic_fin.1 (Submodule.subset_span ⟨0, rfl⟩)
    have hMe0 :=
      centeringMatrix_mulVec_eigenvector (by norm_num) 1 1 hGsymm 0 (by rw [hlam0_eq]; norm_num)
    have hGe0 : corRankG *ᵥ e0.ofLp = e0.ofLp := by
      have he0' := vicregSpectralMatrix_mulVec_eigenvectorBasis 1 1 hGsymm 0
      rw [hlam0_eq] at he0'; change A *ᵥ e0.ofLp = (2 : ℝ) • e0.ofLp at he0'
      rw [hAeq, Matrix.add_mulVec, hMe0] at he0'
      ext i; have hi := congrFun he0' i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
    have hdot_eq : e0.ofLp = (dotProduct (b 0).ofLp e0.ofLp) • (b 0).ofLp := by
      rw [← hGe0, ← corRankU1_mul_conj, ← Matrix.mulVec_mulVec]; ext i
      simp [corRankU1, b, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    have hdot_ne : dotProduct (b 0).ofLp e0.ofLp ≠ 0 := fun hd ↦ by
      rw [hd, zero_smul] at hdot_eq
      have hn : ‖e0‖ = 1 := (vicregEigenvectorBasis 1 1 hGsymm).orthonormal.norm_eq_one 0
      rw [show e0 = 0 from by ext i; exact congrFun hdot_eq i, norm_zero] at hn
      exact zero_ne_one hn
    have hb0_mem : b 0 ∈ LinearMap.range Z_vic.toEuclideanLin :=
      (show b 0 = (dotProduct (b 0).ofLp e0.ofLp)⁻¹ • e0 by
        ext i; have hi := congrFun hdot_eq i; simp only [Pi.smul_apply, smul_eq_mul] at hi
        rw [PiLp.smul_apply, smul_eq_mul, hi, ← mul_assoc, inv_mul_cancel₀ hdot_ne, one_mul]) ▸
        Submodule.smul_mem _ _ he0_mem
    rintro _ ⟨x, rfl⟩
    rw [show corRankZsim.toEuclideanLin x = x.ofLp 0 • b 0 by
      ext i; fin_cases i <;> simp [corRankZsim, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_two] <;> ring]
    exact Submodule.smul_mem _ _ hb0_mem
  have hZsim_cent : IsColumnCentered corRankZsim := by
    rw [isColumnCentered_iff]; intro k; fin_cases k <;> simp [corRankZsim, Fin.sum_univ_four]
  exact ⟨hGsymm, hZvic_cent,
    isGlobalMin_vicregOptimalRepr (by norm_num) zero_lt_one 1 hGsymm (by decide),
    hZvic_rank, hZsim_le_Zvic, by
      rw [linearProbeLoss_rank1_plus_const_eq hZsim_cent le_rfl,
        linearProbeLoss_rank1_plus_const_eq hZvic_cent hZsim_le_Zvic, sub_self]⟩

private lemma cor_rank_constrained_part :
    IsColumnCentered corRankZvicC ∧ empiricalCov corRankZvicC = 1 ∧
      vicregVarHinge corRankZvicC = 0 ∧ vicregVarSq corRankZvicC = 0 ∧
      vicregCovLoss corRankZvicC = 0 ∧
      (∀ Z : Matrix (Fin 4) (Fin 2) ℝ, vicregVarSq Z = 0 → vicregCovLoss Z = 0 →
        vicregInvLoss corRankG corRankZvicC ≤ vicregInvLoss corRankG Z) ∧
      corRankZvicC.rank = 2 ∧
      LinearMap.range corRankZsim.toEuclideanLin ≤ LinearMap.range corRankZvicC.toEuclideanLin ∧
      linearProbeLoss corRankY corRankZsim (corRankZsim.pinv * corRankY) -
        linearProbeLoss corRankY corRankZvicC (corRankZvicC.pinv * corRankY) = 0 := by
  let b0 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(2 : ℝ)⁻¹, 2⁻¹, -2⁻¹, -2⁻¹]
  have hdeg0 :=
    degreeMatrix_eq_zero_of_isColumnCentered corRankG_isSymm corRankG_isColumnCentered
  have hZc_cent : IsColumnCentered corRankZvicC := by
    rw [isColumnCentered_iff]; intro k; fin_cases k <;> simp [corRankZvicC, Fin.sum_univ_four]
  have hZc_cov : empiricalCov corRankZvicC = 1 := by
    rw [empiricalCov_def, Matrix.mul_assoc,
      centeringMatrix_mul_eq_self_of_isColumnCentered hZc_cent]
    ext k1 k2; fin_cases k1 <;> fin_cases k2 <;>
      simp [corRankZvicC, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hinv_eq : ∀ Z : Matrix (Fin 4) (Fin 2) ℝ,
      vicregInvLoss corRankG Z =
        -(2 : ℝ)⁻¹ * ∑ k : Fin 2, (dotProduct b0.ofLp (fun i ↦ Z i k)) ^ 2 :=
    fun Z ↦ by
      rw [vicregInvLoss_eq_two_div_mul_trace_graphLaplacian corRankG_isSymm, graphLaplacian_def,
        hdeg0, zero_sub, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg,
        trace_transpose_mul_mul_self]
      have hcol : ∀ k : Fin 2, dotProduct (fun i ↦ Z i k) (corRankG *ᵥ fun i ↦ Z i k) =
          (dotProduct b0.ofLp (fun i ↦ Z i k)) ^ 2 := fun k ↦ by
        simp [corRankG, b0, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      simp_rw [hcol]; ring
  have hZc_min : ∀ Z : Matrix (Fin 4) (Fin 2) ℝ,
      vicregVarSq Z = 0 → vicregCovLoss Z = 0 →
        vicregInvLoss corRankG corRankZvicC ≤ vicregInvLoss corRankG Z :=
    fun Z hvs hvc ↦ by
    have hcovZ : empiricalCov Z = 1 := by
      rw [vicregVarSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hvs
      rw [vicregCovLoss_def] at hvc
      have hvc' : ∀ j ∈ Finset.univ, ∑ k ∈ Finset.univ.erase j, empiricalCov Z j k ^ 2 = 0 :=
        fun j hj ↦ (Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hvc j hj
      ext j k; rw [Matrix.one_apply]; by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte]; linarith [sq_eq_zero_iff.mp (hvs j (Finset.mem_univ j))]
      · simp only [hjk, ↓reduceIte]
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
          (hvc' j (Finset.mem_univ j)) k (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩))
    let W : Matrix (Fin 4) (Fin 2) ℝ := (2 : ℝ)⁻¹ • (centeringMatrix 4 * Z)
    have hWTW : Wᵀ * W = 1 := by
      have he := empiricalCov_eq_centered_gram (by norm_num : 0 < 4) Z; rw [hcovZ] at he
      simpa [W, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show (2⁻¹ : ℝ) * 2⁻¹ = 4⁻¹ by norm_num] using he.symm
    let w : Fin 2 → EuclideanSpace ℝ (Fin 4) := fun k ↦ WithLp.toLp 2 (fun i ↦ W i k)
    have hw_orth : Orthonormal ℝ w := by
      rw [orthonormal_iff_ite]; intro j k
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      have hjk := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M j k) hWTW
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hjk
      simpa [w, dotProduct, mul_comm] using hjk
    have hbb : ⟪b0, b0⟫_ℝ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_four]
      norm_num [b0]
    have hbessel : ⟪b0, w 0⟫_ℝ ^ 2 + ⟪b0, w 1⟫_ℝ ^ 2 ≤ 1 := by
      have hnn : 0 ≤ ‖b0 - (⟪b0, w 0⟫_ℝ • w 0 + ⟪b0, w 1⟫_ℝ • w 1)‖ ^ 2 := sq_nonneg _
      have h01 : ⟪w 0, w 1⟫_ℝ = 0 := hw_orth.2 (by decide : (0 : Fin 2) ≠ 1)
      have h10 : ⟪w 1, w 0⟫_ℝ = 0 := hw_orth.2 (by decide : (1 : Fin 2) ≠ 0)
      have h00 : ⟪w 0, w 0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw_orth.1 0, one_pow]
      have h11 : ⟪w 1, w 1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw_orth.1 1, one_pow]
      rw [← real_inner_self_eq_norm_sq] at hnn
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        h00, h11, h01, h10, hbb] at hnn
      have hc0 : ⟪w 0, b0⟫_ℝ = ⟪b0, w 0⟫_ℝ := real_inner_comm b0 (w 0)
      have hc1 : ⟪w 1, b0⟫_ℝ = ⟪b0, w 1⟫_ℝ := real_inner_comm b0 (w 1)
      rw [hc0, hc1] at hnn
      ring_nf at hnn
      linarith [hnn]
    have hdot_eq : ∀ k : Fin 2, dotProduct b0.ofLp (fun i ↦ Z i k) = 2 * ⟪b0, w k⟫_ℝ := fun k ↦ by
      simp only [w, W, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, centeringMatrix_def, Matrix.sub_apply,
        Matrix.one_apply, onesMatrix_apply, Fin.sum_univ_four]
      dsimp [b0]; ring
    rw [hinv_eq corRankZvicC, hinv_eq Z, Fin.sum_univ_two, Fin.sum_univ_two, hdot_eq 0, hdot_eq 1,
      show (dotProduct b0.ofLp (fun i ↦ corRankZvicC i 0)) ^ 2 +
        (dotProduct b0.ofLp (fun i ↦ corRankZvicC i 1)) ^ 2 = 4 by
        simp [b0, corRankZvicC, dotProduct, Fin.sum_univ_four]; norm_num]
    nlinarith
  have hZc_rank : corRankZvicC.rank = 2 := (Matrix.rank_eq_card_iff_mulVec_injective
    corRankZvicC).mpr fun u v huv ↦ by
      have h0 := congrFun huv 0; have h1 := congrFun huv 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, corRankZvicC, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      ext k; fin_cases k <;> simp <;> linarith
  have hZsim_le_Zc : LinearMap.range corRankZsim.toEuclideanLin ≤
      LinearMap.range corRankZvicC.toEuclideanLin :=
    range_le_of_mul_eq (B := !![(2 : ℝ)⁻¹, 0; 0, 0]) (by
      ext i k; fin_cases i <;> fin_cases k <;>
        simp [corRankZsim, corRankZvicC, Matrix.mul_apply])
  have hZsim_cent : IsColumnCentered corRankZsim := by
    rw [isColumnCentered_iff]; intro k; fin_cases k <;> simp [corRankZsim, Fin.sum_univ_four]
  refine ⟨hZc_cent, hZc_cov, by rw [vicregVarHinge_def, hZc_cov]; simp [Real.sqrt_one],
    by rw [vicregVarSq_def, hZc_cov]; simp,
    by rw [vicregCovLoss_def, hZc_cov, Fin.sum_univ_two]; simp [Finset.sum_erase_eq_sub],
    hZc_min, hZc_rank, hZsim_le_Zc, ?_⟩
  rw [linearProbeLoss_rank1_plus_const_eq hZsim_cent le_rfl,
    linearProbeLoss_rank1_plus_const_eq hZc_cent hZsim_le_Zc, sub_self]

/-- **Counterexample to Universal Lower Bound on the VICReg–SimCLR Difference
(`N = 4, K = 2, R = 1, C = 2`)**: for `Y = !![1, 2⁻¹; 1, 2⁻¹; -1, 2⁻¹; -1, 2⁻¹]` (`Y.rank = 2`,
`σ_0(Y) = 2, σ_1(Y) = 1`), rank-`1` centered PSD `G = u₁ * u₁ᵀ` (`u₁ = ![2⁻¹, 2⁻¹, -2⁻¹, -2⁻¹]`),
rank-`1` SimCLR factor `Z_sim` (`mdsLoss G Z_sim = 0`), canonical unconstrained VICReg minimizer
`Z_vic = vicregOptimalRepr 1 1 hGsymm` (`rank = 2`), and constrained unit-covariance VICReg
minimizer `Z_vic_c = !![1, 1; 1, -1; -1, 1; -1, -1]`, both `Z_vic` and `Z_vic_c` contain
`range Z_sim` and have `linearProbeLoss Y Z_sim (Z_sim.pinv * Y) - linearProbeLoss Y Z (Z.pinv * Y)
= 0 < 2⁻¹ = (2 : ℝ)⁻¹ * ∑_{j ≥ 1} σ_j(Y)^2`. -/
theorem downstream_cor_rank_gap_lower_bound_counterexample :
    let Y : Matrix (Fin 4) (Fin 2) ℝ := !![(1 : ℝ), 2⁻¹; 1, 2⁻¹; -1, 2⁻¹; -1, 2⁻¹]
    let G : Matrix (Fin 4) (Fin 4) ℝ :=
      !![(4 : ℝ)⁻¹, 4⁻¹, -4⁻¹, -4⁻¹; 4⁻¹, 4⁻¹, -4⁻¹, -4⁻¹;
         -4⁻¹, -4⁻¹, 4⁻¹, 4⁻¹; -4⁻¹, -4⁻¹, 4⁻¹, 4⁻¹]
    let Z_sim : Matrix (Fin 4) (Fin 2) ℝ := !![(2 : ℝ)⁻¹, 0; 2⁻¹, 0; -2⁻¹, 0; -2⁻¹, 0]
    let Z_vic_c : Matrix (Fin 4) (Fin 2) ℝ := !![(1 : ℝ), 1; 1, -1; -1, 1; -1, -1]
    Y.rank = 2 ∧ G.PosSemidef ∧ G.rank = 1 ∧ mdsLoss G Z_sim = 0 ∧ Z_sim.rank = 1 ∧
      (∃ hGsymm : G.IsSymm,
        let Z_vic := vicregOptimalRepr 1 1 hGsymm (by decide : 2 ≤ 4)
        IsColumnCentered Z_vic ∧
        (∀ Z : Matrix (Fin 4) (Fin 2) ℝ,
          vicregQuadLoss 1 1 1 G Z_vic ≤ vicregQuadLoss 1 1 1 G Z) ∧
        Z_vic.rank = 2 ∧
        LinearMap.range Z_sim.toEuclideanLin ≤ LinearMap.range Z_vic.toEuclideanLin ∧
        linearProbeLoss Y Z_sim (Z_sim.pinv * Y) -
          linearProbeLoss Y Z_vic (Z_vic.pinv * Y) = 0) ∧
      (IsColumnCentered Z_vic_c ∧ empiricalCov Z_vic_c = 1 ∧
        vicregVarHinge Z_vic_c = 0 ∧ vicregVarSq Z_vic_c = 0 ∧ vicregCovLoss Z_vic_c = 0 ∧
        (∀ Z : Matrix (Fin 4) (Fin 2) ℝ,
          vicregVarSq Z = 0 → vicregCovLoss Z = 0 → vicregInvLoss G Z_vic_c ≤ vicregInvLoss G Z) ∧
        Z_vic_c.rank = 2 ∧
        LinearMap.range Z_sim.toEuclideanLin ≤ LinearMap.range Z_vic_c.toEuclideanLin ∧
        linearProbeLoss Y Z_sim (Z_sim.pinv * Y) -
          linearProbeLoss Y Z_vic_c (Z_vic_c.pinv * Y) = 0) ∧
      (2 : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin (min 2 4) ↦ 1 ≤ (j : ℕ)),
        ((toEuclideanLin Y).singularValues j) ^ 2 = 2⁻¹ := by
  change corRankY.rank = 2 ∧ corRankG.PosSemidef ∧ corRankG.rank = 1 ∧
      mdsLoss corRankG corRankZsim = 0 ∧ corRankZsim.rank = 1 ∧ _ ∧ _ ∧ _
  have hYrank : corRankY.rank = 2 := (Matrix.rank_eq_card_iff_mulVec_injective corRankY).mpr
    fun u v huv ↦ by
      have h0 := congrFun huv 0; have h2 := congrFun huv 2
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, corRankY] at h0 h2
      ext c; fin_cases c <;> simp <;> linarith
  have hGrank : corRankG.rank = 1 := le_antisymm
    (corRankU1_mul_conj ▸ (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_width corRankU1).trans (by simp)))
    (rank_pos_of_entry_ne_zero (i := 0) (j := 0) (by norm_num [corRankG]))
  have hZZ : corRankZsim * corRankZsimᵀ = corRankG := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [corRankZsim, corRankG, Matrix.mul_apply] <;> norm_num
  have hmds : mdsLoss corRankG corRankZsim = 0 := by
    rw [mdsLoss_def, hZZ, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hZsim_rank : corRankZsim.rank = 1 := by
    have hfac : corRankZsim = corRankU1 * !![(1 : ℝ), 0] := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [corRankZsim, corRankU1, Matrix.mul_apply]
    exact le_antisymm
      (hfac ▸ (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_width _).trans (by simp)))
      (hGrank.symm ▸ hZZ ▸ Matrix.rank_mul_le_left _ _)
  have htail : (2 : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin (min 2 4) ↦ 1 ≤ (j : ℕ)),
      ((toEuclideanLin corRankY).singularValues j) ^ 2 = 2⁻¹ := by
    rw [show Finset.univ.filter (fun j : Fin (min 2 4) ↦ 1 ≤ (j : ℕ)) = {⟨1, by decide⟩} by
      ext j; fin_cases j <;> simp, Finset.sum_singleton]
    have h1 := cor_rank_Y_singularValue_one
    change (2 : ℝ)⁻¹ * ((toEuclideanLin corRankY).singularValues 1) ^ 2 = 2⁻¹
    rw [h1]; norm_num
  exact ⟨hYrank, corRankG_posSemidef, hGrank, hmds, hZsim_rank,
    cor_rank_vicregOptimal_part, cor_rank_constrained_part, htail⟩

end Papers.arxiv_2205_11508
