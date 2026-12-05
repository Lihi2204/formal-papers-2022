module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weidong Li, Haifan Yin, Ziao Qin, Yandi
   Cao, Merouane Debbah, "A Multi-Dimensional Matrix Pencil-Based Channel Prediction Method for
   Massive MIMO with Mobility", arXiv:2208.01935 (v1), https://arxiv.org/abs/2208.01935.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01935.MatrixPencil
public import PaperLib.LinearAlgebra.Matrix.KhatriRao
public import PaperLib.LinearAlgebra.Matrix.VandermondeKhatriRao
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.Ring

/-!
# Multi-Dimensional Matrix Pencil Rank Theory and Necessary Pencil Bounds

This module proves full column/row rank `P` of the 2-D and 3-D angle-delay and angle-Doppler
matrix pencil factorizations (`rank_mp3dAngleDelay_eq`, `rank_mp3dAngleDoppler_eq`) and the
necessary pencil-size bounds (`NC_3D-MP` and `NC_3D-MP_angular_frequency`).
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2208_01935

/-- Rectangular Vandermonde matrix with `(i, p)` entry `z p ^ i`. -/
abbrev rectVandermonde {P : ℕ} (M : ℕ) (z : Fin P → ℂ) : Matrix (Fin M) (Fin P) ℂ :=
  PaperLib.Matrix.colVandermonde M z

/-- Entrywise evaluation of `rectVandermonde`. -/
theorem rectVandermonde_apply {P : ℕ} (M : ℕ) (z : Fin P → ℂ) (i : Fin M) (p : Fin P) :
    rectVandermonde M z i p = z p ^ (i : ℕ) :=
  PaperLib.Matrix.colVandermonde_apply M z i p

/-- Column-wise Khatri-Rao product of two rectangular Vandermonde matrices, with entry
`((i, j), p) ↦ a p ^ i * b p ^ j`. -/
@[expose] def khatriRaoVandermonde {P : ℕ} (m n : ℕ) (a b : Fin P → ℂ) :
    Matrix (Fin m × Fin n) (Fin P) ℂ :=
  Matrix.khatriRao (PaperLib.Matrix.colVandermonde m a) (PaperLib.Matrix.colVandermonde n b)

/-- Entrywise evaluation of `khatriRaoVandermonde`. -/
@[simp, grind =]
theorem khatriRaoVandermonde_apply {P : ℕ} (m n : ℕ) (a b : Fin P → ℂ)
    (i : Fin m) (j : Fin n) (p : Fin P) :
    khatriRaoVandermonde m n a b (i, j) p = a p ^ (i : ℕ) * b p ^ (j : ℕ) := by
  simp [khatriRaoVandermonde, Matrix.khatriRao_apply, PaperLib.Matrix.colVandermonde_apply]

/-- A rectangular Vandermonde matrix with `P ≤ M` and pairwise distinct generators has injective
`mulVec` (recalled from `PaperLib.Matrix.mulVec_colVandermonde_injective`). -/
theorem mulVec_rectVandermonde_injective {P M : ℕ} {z : Fin P → ℂ}
    (hM : P ≤ M) (hz : Function.Injective z) :
    Function.Injective (rectVandermonde M z).mulVec :=
  PaperLib.Matrix.mulVec_colVandermonde_injective hM hz

/-- A rectangular Vandermonde matrix with `P ≤ M` and pairwise distinct generators has rank `P`
(recalled from `PaperLib.Matrix.rank_colVandermonde_of_injective`). -/
theorem rank_rectVandermonde_of_injective {P M : ℕ} {z : Fin P → ℂ}
    (hM : P ≤ M) (hz : Function.Injective z) :
    (rectVandermonde M z).rank = P :=
  PaperLib.Matrix.rank_colVandermonde_of_injective hM hz

/-- A Khatri-Rao Vandermonde matrix with `P ≤ m, n` and pairwise distinct `(a p, b p)` has
injective `mulVec` (recalled from `PaperLib.Matrix.mulVec_khatriRao_colVandermonde_injective`). -/
theorem mulVec_khatriRaoVandermonde_injective {P m n : ℕ} {a b : Fin P → ℂ}
    (hm : P ≤ m) (hn : P ≤ n) (hab : Function.Injective fun p ↦ (a p, b p)) :
    Function.Injective (khatriRaoVandermonde m n a b).mulVec :=
  PaperLib.Matrix.mulVec_khatriRao_colVandermonde_injective hm hn hab

/-- A Khatri-Rao Vandermonde matrix with `P ≤ m, n` and pairwise distinct `(a p, b p)` has rank
`P` (recalled from `PaperLib.Matrix.rank_khatriRao_colVandermonde_of_injective`). -/
theorem rank_khatriRao_vandermonde {P m n : ℕ} {a b : Fin P → ℂ}
    (hm : P ≤ m) (hn : P ≤ n) (hab : Function.Injective fun p ↦ (a p, b p)) :
    (khatriRaoVandermonde m n a b).rank = P :=
  PaperLib.Matrix.rank_khatriRao_colVandermonde_of_injective hm hn hab

/-- The 2-D left angular factor `Ě_1` has full column rank `P` whenever `P ≤ L, R` and
spatial signature pairs `(a_h, a_v)` are pairwise distinct. -/
theorem rank_mp2dLeftFactor_eq {P L R : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (hL : P ≤ L) (hR : P ≤ R)
    (hinj : Function.Injective fun p ↦
      (horizSignature arr (paths p), vertSignature arr (paths p))) :
    (mp2dLeftFactor L R arr paths).rank = P := by
  have heq : mp2dLeftFactor L R arr paths =
      khatriRaoVandermonde R L (fun p ↦ vertSignature arr (paths p))
        (fun p ↦ horizSignature arr (paths p)) := by
    ext ⟨r_1, l⟩ p; rw [mp2dLeftFactor_apply, khatriRaoVandermonde_apply, mul_comm]
  rw [heq]
  exact rank_khatriRao_vandermonde hR hL
    fun _ _ h ↦ hinj (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h))

/-- The 2-D right angular factor `F̌_1` has full row rank `P` whenever `P ≤ N_h - L + 1`,
`P ≤ N_v - R + 1`, and spatial signature pairs `(a_h, a_v)` are pairwise distinct. -/
theorem rank_mp2dRightFactor_eq {P L R : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath)
    (hL : P ≤ arr.numHoriz - L + 1) (hR : P ≤ arr.numVert - R + 1)
    (hinj : Function.Injective fun p ↦
      (horizSignature arr (paths p), vertSignature arr (paths p))) :
    (mp2dRightFactor L R arr paths).rank = P := by
  rw [← Matrix.rank_transpose]
  have heq : (mp2dRightFactor L R arr paths)ᵀ =
      khatriRaoVandermonde (arr.numVert - R + 1) (arr.numHoriz - L + 1)
        (fun p ↦ vertSignature arr (paths p)) (fun p ↦ horizSignature arr (paths p)) := by
    ext ⟨r_2, c⟩ p; rw [Matrix.transpose_apply, mp2dRightFactor_apply, khatriRaoVandermonde_apply]
  rw [heq]
  exact rank_khatriRao_vandermonde hR hL
    fun _ _ h ↦ hinj (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h))

private theorem rank_stacked_left_eq {P K : ℕ} {α : Type*}
    (A : Matrix (Fin K × α) (Fin P) ℂ) (A₀ : Matrix α (Fin P) ℂ)
    (hK : 1 ≤ K) (hslice : A.submatrix (fun i ↦ (⟨0, hK⟩, i)) id = A₀) (hr : A₀.rank = P) :
    A.rank = P := by
  have hle : A.rank ≤ P := by simpa using Matrix.rank_le_card_width A
  have hge : P ≤ A.rank := by
    calc P = A₀.rank := hr.symm
      _ = (A.submatrix (fun i ↦ (⟨0, hK⟩, i)) id).rank := by rw [hslice]
      _ ≤ A.rank := Matrix.rank_submatrix_le A _ id
  exact le_antisymm hle hge

/-- If `Ě_1` has rank `P` and `1 ≤ K`, then the 3-D angle-delay left factor `Ě_2` has rank `P`. -/
theorem rank_mp3dLeftFactor_eq_of_left {P L R K : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ)
    (hK : 1 ≤ K) (hleft : (mp2dLeftFactor L R arr paths).rank = P) :
    (mp3dLeftFactor L R K arr paths t).rank = P :=
  rank_stacked_left_eq _ _ hK (by ext rl p; simp [mp3dLeftFactor_apply]) hleft

/-- If `F̌_1` has rank `P`, then the 3-D angle-delay right factor `F̌_2` has rank `P`. -/
theorem rank_mp3dRightFactor_eq_of_right {P L R K : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ)
    (hright : (mp2dRightFactor L R arr paths).rank = P) :
    (mp3dRightFactor L R K arr paths t).rank = P := by
  rw [← Matrix.rank_transpose]
  refine rank_stacked_left_eq (mp3dRightFactor L R K arr paths t)ᵀ
    (mp2dRightFactor L R arr paths)ᵀ (Nat.succ_pos _) ?_ (by rwa [Matrix.rank_transpose])
  ext rc p; simp [Matrix.transpose_apply, mp3dRightFactor_apply]

/-- If `Ě_1` has rank `P` and `1 ≤ Q`, then `Ě_{ω,2}` has rank `P`. -/
theorem rank_mp3dDopplerLeftFactor_eq_of_left {P L R Q : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath)
    (hQ : 1 ≤ Q) (hleft : (mp2dLeftFactor L R arr paths).rank = P) :
    (mp3dDopplerLeftFactor L R Q arr paths).rank = P :=
  rank_stacked_left_eq _ _ hQ (by ext rl p; simp [mp3dDopplerLeftFactor_apply]) hleft

/-- If `F̌_1` has rank `P`, then `F̌_{ω,2}` has rank `P`. -/
theorem rank_mp3dDopplerRightFactor_eq_of_right {P L R Q N_s : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath)
    (hright : (mp2dRightFactor L R arr paths).rank = P) :
    (mp3dDopplerRightFactor L R Q N_s arr paths).rank = P := by
  rw [← Matrix.rank_transpose]
  refine rank_stacked_left_eq (mp3dDopplerRightFactor L R Q N_s arr paths)ᵀ
    (mp2dRightFactor L R arr paths)ᵀ (Nat.succ_pos _) ?_ (by rwa [Matrix.rank_transpose])
  ext rc p; simp [Matrix.transpose_apply, mp3dDopplerRightFactor_apply]

private theorem rank_triple_mul_eq {P : ℕ} {α β : Type*} [Fintype β]
    (A : Matrix α (Fin P) ℂ) (D : Matrix (Fin P) (Fin P) ℂ) (B : Matrix (Fin P) β ℂ)
    (hA : A.rank = P) (hD : D.rank = P) (hB : B.rank = P) :
    (A * D * B).rank = P := by
  have hAD_le : (A * D).rank ≤ P := le_trans (Matrix.rank_mul_le_left A D) hA.le
  have hAD_ge : P ≤ (A * D).rank := by
    have hsyl := Matrix.rank_mul_ge A D; simp only [Fintype.card_fin] at hsyl; omega
  have hAD : (A * D).rank = P := le_antisymm hAD_le hAD_ge
  have hADB_le : (A * D * B).rank ≤ P := le_trans (Matrix.rank_mul_le_left (A * D) B) hAD.le
  have hADB_ge : P ≤ (A * D * B).rank := by
    have hsyl := Matrix.rank_mul_ge (A * D) B; simp only [Fintype.card_fin] at hsyl; omega
  exact le_antisymm hADB_le hADB_ge

/-- The 3-D angle-delay MP matrix `G_u(t)` has rank `P` whenever its left and right factors have
rank `P` and every path has nonzero amplitude. -/
theorem rank_mp3dAngleDelay_eq_of_factors {P L R K : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ)
    (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert) (hK : K ≤ arr.numSubcarriers)
    (hleft : (mp3dLeftFactor L R K arr paths t).rank = P)
    (hright : (mp3dRightFactor L R K arr paths t).rank = P)
    (hamp : ∀ p, (paths p).amplitude ≠ 0) :
    (mp3dAngleDelay arr paths t L R K hL hR hK).rank = P := by
  classical
  rw [mp3dAngleDelay_eq_factorization]
  refine rank_triple_mul_eq _ _ _ hleft ?_ hright
  rw [angleDelayGainDiag_def, Matrix.rank_diagonal]
  simp [hamp, Complex.exp_ne_zero]

/-- The 3-D angle-Doppler MP matrix `𝒢_u(f_1)` has rank `P` whenever its left and right factors
have rank `P` and every path has nonzero amplitude. -/
theorem rank_mp3dAngleDoppler_eq_of_factors {P L R Q N_s : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath)
    (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert)
    (hleft : (mp3dDopplerLeftFactor L R Q arr paths).rank = P)
    (hright : (mp3dDopplerRightFactor L R Q N_s arr paths).rank = P)
    (hamp : ∀ p, (paths p).amplitude ≠ 0) :
    (mp3dAngleDoppler arr paths L R Q N_s hL hR).rank = P := by
  classical
  rw [mp3dAngleDoppler_eq_factorization]
  refine rank_triple_mul_eq _ _ _ hleft ?_ hright
  rw [angleDopplerGainDiag_def, Matrix.rank_diagonal]
  simp [hamp, Complex.exp_ne_zero]

/-- End-to-end rank theorem for `G_u(t)`. -/
theorem rank_mp3dAngleDelay_eq {P L R K : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ)
    (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert) (hK : K ≤ arr.numSubcarriers)
    (hPL : P ≤ L) (hPR : P ≤ R)
    (hPL' : P ≤ arr.numHoriz - L + 1) (hPR' : P ≤ arr.numVert - R + 1) (hKpos : 1 ≤ K)
    (hinj : Function.Injective fun p ↦
      (horizSignature arr (paths p), vertSignature arr (paths p)))
    (hamp : ∀ p, (paths p).amplitude ≠ 0) :
    (mp3dAngleDelay arr paths t L R K hL hR hK).rank = P :=
  rank_mp3dAngleDelay_eq_of_factors arr paths t hL hR hK
    (rank_mp3dLeftFactor_eq_of_left arr paths t hKpos
      (rank_mp2dLeftFactor_eq arr paths hPL hPR hinj))
    (rank_mp3dRightFactor_eq_of_right arr paths t
      (rank_mp2dRightFactor_eq arr paths hPL' hPR' hinj))
    hamp

/-- End-to-end rank theorem for `𝒢_u(f_1)`. -/
theorem rank_mp3dAngleDoppler_eq {P L R Q N_s : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert)
    (hPL : P ≤ L) (hPR : P ≤ R)
    (hPL' : P ≤ arr.numHoriz - L + 1) (hPR' : P ≤ arr.numVert - R + 1) (hQpos : 1 ≤ Q)
    (hinj : Function.Injective fun p ↦
      (horizSignature arr (paths p), vertSignature arr (paths p)))
    (hamp : ∀ p, (paths p).amplitude ≠ 0) :
    (mp3dAngleDoppler arr paths L R Q N_s hL hR).rank = P :=
  rank_mp3dAngleDoppler_eq_of_factors arr paths hL hR
    (rank_mp3dDopplerLeftFactor_eq_of_left arr paths hQpos
      (rank_mp2dLeftFactor_eq arr paths hPL hPR hinj))
    (rank_mp3dDopplerRightFactor_eq_of_right arr paths
      (rank_mp2dRightFactor_eq arr paths hPL' hPR' hinj))
    hamp

/-- Submatrix retaining the first `K - 1` slices along the outer axis of a 3-D factor. -/
@[expose] def shiftAxis1 {K R L P : ℕ} (A : Matrix (Fin K × (Fin R × Fin L)) (Fin P) ℂ) :
    Matrix (Fin (K - 1) × (Fin R × Fin L)) (Fin P) ℂ :=
  A.submatrix (fun krl ↦ (⟨krl.1.1, by omega⟩, krl.2)) id

/-- Entrywise evaluation of `shiftAxis1`. -/
@[simp, grind =]
theorem shiftAxis1_apply {K R L P : ℕ} (A : Matrix (Fin K × (Fin R × Fin L)) (Fin P) ℂ)
    (k : Fin (K - 1)) (rl : Fin R × Fin L) (p : Fin P) :
    shiftAxis1 A (k, rl) p = A (⟨k.1, by omega⟩, rl) p :=
  rfl

/-- Submatrix retaining the first `R - 1` slices along the middle axis of a 3-D factor. -/
@[expose] def shiftAxis2 {K R L P : ℕ} (A : Matrix (Fin K × (Fin R × Fin L)) (Fin P) ℂ) :
    Matrix (Fin (R - 1) × (Fin K × Fin L)) (Fin P) ℂ :=
  A.submatrix (fun rkl ↦ (rkl.2.1, (⟨rkl.1.1, by omega⟩, rkl.2.2))) id

/-- Entrywise evaluation of `shiftAxis2`. -/
@[simp, grind =]
theorem shiftAxis2_apply {K R L P : ℕ} (A : Matrix (Fin K × (Fin R × Fin L)) (Fin P) ℂ)
    (r : Fin (R - 1)) (k : Fin K) (l : Fin L) (p : Fin P) :
    shiftAxis2 A (r, (k, l)) p = A (k, (⟨r.1, by omega⟩, l)) p :=
  rfl

/-- Submatrix retaining the first `L - 1` slices along the inner axis of a 3-D factor. -/
@[expose] def shiftAxis3 {K R L P : ℕ} (A : Matrix (Fin K × (Fin R × Fin L)) (Fin P) ℂ) :
    Matrix (Fin (L - 1) × (Fin K × Fin R)) (Fin P) ℂ :=
  A.submatrix (fun lkr ↦ (lkr.2.1, (lkr.2.2, ⟨lkr.1.1, by omega⟩))) id

/-- Entrywise evaluation of `shiftAxis3`. -/
@[simp, grind =]
theorem shiftAxis3_apply {K R L P : ℕ} (A : Matrix (Fin K × (Fin R × Fin L)) (Fin P) ℂ)
    (l : Fin (L - 1)) (k : Fin K) (r : Fin R) (p : Fin P) :
    shiftAxis3 A (l, (k, r)) p = A (k, (r, ⟨l.1, by omega⟩)) p :=
  rfl

private theorem shift_bounds_of_ranks {K R L P : ℕ}
    (A : Matrix (Fin K × (Fin R × Fin L)) (Fin P) ℂ)
    (h1 : (shiftAxis1 A).rank = P) (h2 : (shiftAxis2 A).rank = P)
    (h3 : (shiftAxis3 A).rank = P) :
    L * R * (K - 1) ≥ P ∧ L * K * (R - 1) ≥ P ∧ R * K * (L - 1) ≥ P := by
  refine ⟨?_, ?_, ?_⟩
  · have h := Matrix.rank_le_card_height (shiftAxis1 A)
    rw [h1] at h; simp only [Fintype.card_prod, Fintype.card_fin] at h
    calc P ≤ (K - 1) * (R * L) := h
      _ = L * R * (K - 1) := by ring
  · have h := Matrix.rank_le_card_height (shiftAxis2 A)
    rw [h2] at h; simp only [Fintype.card_prod, Fintype.card_fin] at h
    calc P ≤ (R - 1) * (K * L) := h
      _ = L * K * (R - 1) := by ring
  · have h := Matrix.rank_le_card_height (shiftAxis3 A)
    rw [h3] at h; simp only [Fintype.card_prod, Fintype.card_fin] at h
    calc P ≤ (L - 1) * (K * R) := h
      _ = R * K * (L - 1) := by ring

/-- Necessary pencil-size inequalities `NC_3D-MP` (Eq. `NC_3D-MP`) for `G_u(t)`. -/
theorem necessary_pencil_bounds_of_shift_ranks {P L R K : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ)
    (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert) (hK : K ≤ arr.numSubcarriers)
    (hrG : (mp3dAngleDelay arr paths t L R K hL hR hK).rank = P)
    (hrDelay : (shiftAxis1 (mp3dLeftFactor L R K arr paths t)).rank = P)
    (hrVert : (shiftAxis2 (mp3dLeftFactor L R K arr paths t)).rank = P)
    (hrHoriz : (shiftAxis3 (mp3dLeftFactor L R K arr paths t)).rank = P) :
    L * R * (K - 1) ≥ P ∧ L * K * (R - 1) ≥ P ∧ R * K * (L - 1) ≥ P ∧
      (arr.numHoriz - L + 1) * (arr.numVert - R + 1) * (arr.numSubcarriers - K + 1) ≥ P := by
  obtain ⟨h1, h2, h3⟩ := shift_bounds_of_ranks _ hrDelay hrVert hrHoriz
  have hcol := Matrix.rank_le_card_width (mp3dAngleDelay arr paths t L R K hL hR hK)
  rw [hrG] at hcol; simp only [Fintype.card_prod, Fintype.card_fin] at hcol
  exact ⟨h1, h2, h3, by calc
    P ≤ (arr.numSubcarriers - K + 1) * ((arr.numVert - R + 1) * (arr.numHoriz - L + 1)) := hcol
    _ = (arr.numHoriz - L + 1) * (arr.numVert - R + 1) * (arr.numSubcarriers - K + 1) := by ring⟩

/-- Necessary pencil-size inequalities `NC_3D-MP_angular_frequency` for `𝒢_u(f_1)`. -/
theorem necessary_doppler_pencil_bounds_of_shift_ranks {P L R Q N_s : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath)
    (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert)
    (hrG : (mp3dAngleDoppler arr paths L R Q N_s hL hR).rank = P)
    (hrDoppler : (shiftAxis1 (mp3dDopplerLeftFactor L R Q arr paths)).rank = P)
    (hrVert : (shiftAxis2 (mp3dDopplerLeftFactor L R Q arr paths)).rank = P)
    (hrHoriz : (shiftAxis3 (mp3dDopplerLeftFactor L R Q arr paths)).rank = P) :
    L * R * (Q - 1) ≥ P ∧ L * Q * (R - 1) ≥ P ∧ R * Q * (L - 1) ≥ P ∧
      (arr.numHoriz - L + 1) * (arr.numVert - R + 1) * (N_s - Q + 1) ≥ P := by
  obtain ⟨h1, h2, h3⟩ := shift_bounds_of_ranks _ hrDoppler hrVert hrHoriz
  have hcol := Matrix.rank_le_card_width (mp3dAngleDoppler arr paths L R Q N_s hL hR)
  rw [hrG] at hcol; simp only [Fintype.card_prod, Fintype.card_fin] at hcol
  exact ⟨h1, h2, h3, by calc
    P ≤ (N_s - Q + 1) * ((arr.numVert - R + 1) * (arr.numHoriz - L + 1)) := hcol
    _ = (arr.numHoriz - L + 1) * (arr.numVert - R + 1) * (N_s - Q + 1) := by ring⟩

end Papers.arxiv_2208_01935
