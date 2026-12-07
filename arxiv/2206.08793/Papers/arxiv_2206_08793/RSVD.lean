module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Youssef Diouane, Selime Gürol, Alexandre Scotto Di Perrotolo, Xavier Vasseur,
"A general error analysis for randomized low-rank approximation methods",
arXiv:2206.08793 (2022-06-17 source), https://arxiv.org/abs/2206.08793v2.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_08793.Defs
public import Papers.arxiv_2206_08793.ExpectationBounds
public import Papers.arxiv_2206_08793.ImprovedSpectralBounds
public import Papers.arxiv_2206_08793.RSVDPrep

/-!
# Randomized SVD Expectation Error Bounds (Corollaries 3-RSVD, 4-RSVD, and 5-RSVD)

Formalizes Corollaries `\label{thm:3:rsvd}`, and `\label{thm:5:rsvd}` of
Section `\label{sec:3}` of Diouane, Gürol, Scotto di Perrotolo, and Vasseur (`arXiv:2206.08793v2`),
the single-pass comparison remark (`main.tex:902`), and a concrete `q = 1` power-iteration
non-vacuity witness activating the interior unimodal branch of `\label{eq:index:l}`.

## Main declarations

* `Papers.arxiv_2206_08793.cor_3_rsvd`: Corollary 3-RSVD Frobenius-norm
  expectation bound for power-iteration RSVD (`Z = A_q G`).
* `Papers.arxiv_2206_08793.cor_3_rsvd_zero_le_hmt`: Remark (`main.tex:902`) showing that at
  `q = 0`, the `cor_3_rsvd` bound is at most `√(k / (p - k - 1)) ‖A_⊥‖_F` (the classical
  Halko–Martinsson–Tropp / unpreconditioned Boullé–Townsend Frobenius bound).
* `Papers.arxiv_2206_08793.cor_4_rsvd`: Corollary 4-RSVD spectral-norm
  expectation bound for power-iteration RSVD.
* `Papers.arxiv_2206_08793.cor_5_rsvd`: Corollary 5-RSVD improved
  spectral-norm expectation bound via the unimodal index `rsvdOptIdx`.
* `Papers.arxiv_2206_08793.exists_rsvd_q1_intended_witness`: intended-domain `4 × 4` rank-4
  power-iteration witness (`k = 2, p = 4, q = 1`) whose threshold `σ_3 √(1 + 1/(2q))` lies
  strictly inside `(σ_2, σ_1)`.

## Source correspondence

* `main.tex`, Section `\label{sec:3}`:
  `\label{thm:3:rsvd}`, Remark after `\label{thm:3:rsvd}`, and
  `\label{thm:5:rsvd}`.

## Formalization Notes

* In `\label{thm:5:rsvd}`, the optimal index `\label{eq:index:l}` (`main.tex:951`) is formalized
  via `rsvdOptIdx` in `RSVDPrep.lean` with the corrected interval order `σ_{i+1} ≤ thresh ≤ σ_i`
  (0-indexed). See `README.md#formalization-notes` and `Errata.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2206_08793

/-! ### 1. Diagonal Covariance & Gram Reduction Lemmas for RSVD -/

section RSVDHelpers

private lemma frobNorm_cfcSqrt_diagonal_sq {k : ℕ} (d : Fin k → ℝ) :
    frobNorm (CFC.sqrt (Matrix.diagonal fun i ↦ d i ^ 2)) =
      Real.sqrt (∑ i : Fin k, d i ^ 2) := by
  have hpsd : (Matrix.diagonal fun i : Fin k ↦ d i ^ 2).PosSemidef :=
    Matrix.PosSemidef.diagonal fun _ ↦ sq_nonneg _
  have hsymm : (CFC.sqrt (Matrix.diagonal fun i : Fin k ↦ d i ^ 2))ᵀ =
      CFC.sqrt (Matrix.diagonal fun i : Fin k ↦ d i ^ 2) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hsq : frobNorm (CFC.sqrt (Matrix.diagonal fun i : Fin k ↦ d i ^ 2)) ^ 2 =
      ∑ i : Fin k, d i ^ 2 := by
    rw [frobNorm_sq_eq_trace_mul_transpose, hsymm, CFC.sqrt_mul_sqrt_self _ hpsd.nonneg,
      Matrix.trace]
    simp
  exact (sq_eq_sq₀ (frobNorm_nonneg _) (Real.sqrt_nonneg _)).mp
    (hsq.trans (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm)

private lemma spectralNorm_cfcSqrt_diagonal_sq_of_max {k : ℕ} (d : Fin k → ℝ)
    (hd : ∀ i, 0 ≤ d i) (l : Fin k) (hmax : ∀ i, d i ≤ d l) :
    Matrix.spectralNorm (CFC.sqrt (Matrix.diagonal fun i ↦ d i ^ 2)) = d l := by
  set M := Matrix.diagonal fun i : Fin k ↦ d i ^ 2
  have hpsd : M.PosSemidef := Matrix.PosSemidef.diagonal fun _ ↦ sq_nonneg _
  have hsymm : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hM_norm : Matrix.spectralNorm M = d l ^ 2 := by
    refine le_antisymm ?_ ?_
    · refine (Matrix.spectralNorm_le_iff (sq_nonneg (d l))).mpr fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have happ : (M.toEuclideanLin x).ofLp i = d i ^ 2 * x.ofLp i := by
        change (M *ᵥ x.ofLp) i = _; rw [Matrix.mulVec_diagonal]
      have hnorm_i : ‖(M.toEuclideanLin x).ofLp i‖ ^ 2 = (d i ^ 2) ^ 2 * ‖x.ofLp i‖ ^ 2 := by
        rw [happ, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, mul_pow]
      rw [hnorm_i]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ (sq_nonneg _)
        (pow_le_pow_left₀ (hd i) (hmax i) 2) 2
    · let el : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single l 1
      have hel : ‖el‖ = 1 := by simp [el]
      have hnorm := Matrix.norm_toEuclideanLin_le_spectralNorm M el
      rw [hel, mul_one] at hnorm
      have happ : (M.toEuclideanLin el).ofLp l = d l ^ 2 := by
        change (M *ᵥ el.ofLp) l = _; rw [Matrix.mulVec_diagonal]; simp [el]
      have hge := PiLp.norm_apply_le (M.toEuclideanLin el) l
      change |(M.toEuclideanLin el).ofLp l| ≤ _ at hge
      rw [happ, abs_of_nonneg (sq_nonneg _)] at hge
      exact hge.trans hnorm
  have hsq : Matrix.spectralNorm (CFC.sqrt M) ^ 2 = d l ^ 2 := by
    rw [← Matrix.spectralNorm_mul_transpose_self, hsymm, CFC.sqrt_mul_sqrt_self _ hpsd.nonneg,
      hM_norm]
  exact (sq_eq_sq₀ (Matrix.spectralNorm_nonneg _) (hd l)).mp hsq

private lemma condCov_rsvd_eq_diagonal {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (q : ℕ) :
    let hkn := hkm.trans hnm
    let CovZ := powerIterMat q A * (powerIterMat q A)ᵀ
    condCov D k hkn CovZ =
      Matrix.diagonal fun i : Fin (n - k) ↦
        (if k + i.1 < A.rank then A.singularValue (k + i.1) ^ (2 * q + 1) else 0) ^ 2 := by
  intro hkn CovZ
  have hcond := condCov_rsvd hD hnm hkm q
  have hbot : svdSigmaBot D k hkn hkm * (svdSigmaBot D k hkn hkm)ᵀ =
      Matrix.diagonal fun r : Fin (n - k) ↦
        if r.1 < A.rank - k then A.singularValue (k + r.1) ^ 2 else 0 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hrc : r = c
    · subst hrc
      rw [ite_eq_left rfl]
      by_cases hrr : r.1 < A.rank - k
      · have hrm : r.1 < m - k := by
          have := A.rank_le_card_width; simp at this; omega
        rw [ite_eq_left hrr, Finset.sum_eq_single ⟨r.1, hrm⟩]
        · rw [Matrix.transpose_apply, svdSigmaBot_apply, dite_eq_left rfl,
            hD.singularValues_eq ⟨k + r.1, Nat.lt_min.2 ⟨by omega, by omega⟩⟩,
            ← Matrix.singularValue_def, ← sq]
        · intro l _ hl
          have hne : r.1 ≠ l.1 := fun h ↦ hl (Fin.ext h.symm)
          simp [svdSigmaBot_apply, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [ite_eq_right hrr]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hrl : r.1 = l.1
        · have hge : A.rank ≤ k + r.1 := by omega
          have h0 : A.singularValue (k + r.1) = 0 :=
            Matrix.singularValue_eq_zero_of_rank_le hge
          have hlt : k + r.1 < min n m := Nat.lt_min.2 ⟨by omega, by omega⟩
          have hs0 : D.s ⟨k + r.1, hlt⟩ = 0 := by
            rw [hD.singularValues_eq ⟨k + r.1, hlt⟩, ← Matrix.singularValue_def, h0]
          simp only [Matrix.transpose_apply, svdSigmaBot_apply, dite_eq_left hrl, hs0, zero_mul]
        · simp [svdSigmaBot_apply, hrl]
    · rw [ite_eq_right hrc]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hrl : r.1 = l.1
      · have hcl : c.1 ≠ l.1 := fun h ↦ hrc (Fin.ext (hrl.trans h.symm))
        simp [svdSigmaBot_apply, hcl]
      · simp [svdSigmaBot_apply, hrl]
  rw [hcond, hbot, Matrix.diagonal_pow]
  congr 1; funext i
  rw [Pi.pow_apply]
  by_cases hir : k + i.1 < A.rank
  · rw [ite_eq_left (by omega), ite_eq_left hir, ← pow_mul, ← pow_mul]
    congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right hir, zero_pow (by omega), zero_pow two_ne_zero]

private lemma condCov_rsvd_frob_sq {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (q : ℕ) :
    let hkn := hkm.trans hnm
    let CovZ := powerIterMat q A * (powerIterMat q A)ᵀ
    frobNorm (CFC.sqrt (condCov D k hkn CovZ)) ^ 2 =
      ∑ i ∈ Finset.Ico k A.rank, A.singularValue i ^ (4 * q + 2) := by
  intro hkn CovZ
  rw [condCov_rsvd_eq_diagonal hD hnm hkm q, frobNorm_cfcSqrt_diagonal_sq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hdiag : ∀ i : Fin (n - k),
      (if k + i.1 < A.rank then A.singularValue (k + i.1) ^ (2 * q + 1) else 0) ^ 2 =
        if k + i.1 < A.rank then A.singularValue (k + i.1) ^ (4 * q + 2) else 0 := by
    intro i
    by_cases hir : k + i.1 < A.rank
    · rw [ite_eq_left hir, ite_eq_left hir, ← pow_mul]
      congr 1; omega
    · rw [ite_eq_right hir, ite_eq_right hir, zero_pow two_ne_zero]
  simp_rw [hdiag]
  have hr_n : A.rank ≤ n := by
    have := A.rank_le_card_height; simpa using this
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ k + i.1)
    (fun i hi ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right k i.1, (Finset.mem_filter.mp hi).2⟩)
    (fun a _ b _ h ↦ Fin.ext (by omega))
    (fun r hr ↦ ⟨⟨r - k, by
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hr
        omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hr
        omega⟩,
      by dsimp only; obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hr; omega⟩)
    (fun _ _ ↦ rfl)

private lemma condCov_rsvd_frob_div {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (q : ℕ) {s : ℝ} (hs : 0 < s) :
    let hkn := hkm.trans hnm
    let CovZ := powerIterMat q A * (powerIterMat q A)ᵀ
    frobNorm (CFC.sqrt (condCov D k hkn CovZ)) =
      s ^ (2 * q + 1) *
        Real.sqrt (∑ i ∈ Finset.Ico k A.rank, (A.singularValue i / s) ^ (4 * q + 2)) := by
  intro hkn CovZ
  have hnonneg : 0 ≤ ∑ i ∈ Finset.Ico k A.rank, (A.singularValue i / s) ^ (4 * q + 2) :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (div_nonneg (Matrix.singularValue_nonneg _ _) hs.le) _
  have hsq : frobNorm (CFC.sqrt (condCov D k hkn CovZ)) ^ 2 =
      (s ^ (2 * q + 1) *
        Real.sqrt (∑ i ∈ Finset.Ico k A.rank, (A.singularValue i / s) ^ (4 * q + 2))) ^ 2 := by
    rw [condCov_rsvd_frob_sq hD hnm hkm q, mul_pow, Real.sq_sqrt hnonneg, ← pow_mul,
      show (2 * q + 1) * 2 = 4 * q + 2 by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_pow]
    field_simp [hs.ne']
  exact (sq_eq_sq₀ (frobNorm_nonneg _)
    (mul_nonneg (pow_nonneg hs.le _) (Real.sqrt_nonneg _))).mp hsq

private lemma condCov_rsvd_spectralNorm {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (q : ℕ) :
    let hkn := hkm.trans hnm
    let CovZ := powerIterMat q A * (powerIterMat q A)ᵀ
    Matrix.spectralNorm (CFC.sqrt (condCov D k hkn CovZ)) =
      A.singularValue k ^ (2 * q + 1) := by
  intro hkn CovZ
  rw [condCov_rsvd_eq_diagonal hD hnm hkm q]
  by_cases hkr : k < A.rank
  · have hr_n : A.rank ≤ n := by
      have := A.rank_le_card_height; simpa using this
    have hnk : 0 < n - k := by omega
    have h0_eq : (if k + (⟨0, hnk⟩ : Fin (n - k)).1 < A.rank then
        A.singularValue (k + (⟨0, hnk⟩ : Fin (n - k)).1) ^ (2 * q + 1) else 0) =
        A.singularValue k ^ (2 * q + 1) := by
      simp [hkr]
    rw [← h0_eq]
    refine spectralNorm_cfcSqrt_diagonal_sq_of_max _
      (fun i ↦ by
        split_ifs
        · exact pow_nonneg (Matrix.singularValue_nonneg A _) _
        · exact le_rfl)
      ⟨0, hnk⟩ fun i ↦ ?_
    rw [h0_eq]
    by_cases hir : k + i.1 < A.rank
    · rw [ite_eq_left hir]
      exact pow_le_pow_left₀ (Matrix.singularValue_nonneg A _)
        (Matrix.singularValue_antitone A (Nat.le_add_right k i.1)) _
    · rw [ite_eq_right hir]
      exact pow_nonneg (Matrix.singularValue_nonneg A _) _
  · have hsk0 : A.singularValue k = 0 :=
      Matrix.singularValue_eq_zero_of_rank_le (by omega)
    have hzero : (Matrix.diagonal fun i : Fin (n - k) ↦
        (if k + i.1 < A.rank then A.singularValue (k + i.1) ^ (2 * q + 1) else 0) ^ 2) = 0 := by
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.zero_apply]
      split_ifs with h1 h2
      · exact absurd h2 (by omega)
      · simp
      · rfl
    rw [hzero, CFC.sqrt_zero, Matrix.spectralNorm_zero, hsk0, zero_pow (by omega)]

private lemma topGram_rsvd_eq_diagonal {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (hkr : k ≤ A.rank) (q : ℕ)
    (d : Fin k → ℝ) :
    let hkn := hkm.trans hnm
    let CovZ := powerIterMat q A * (powerIterMat q A)ᵀ
    let N := Matrix.diagonal d
    Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N =
      Matrix.diagonal fun i : Fin k ↦ d i ^ 2 / A.singularValue i.1 ^ (4 * q + 2) := by
  intro hkn CovZ N
  have htop := projCovTop_rsvd hD hnm hkm q
  have hpos : ∀ i : Fin k, 0 < A.singularValue i.1 := fun i ↦
    (singularValue_pos_iff_lt_rank A i.1).mpr (i.2.trans_le hkr)
  have htop_diag : projCovTop D k hkn CovZ =
      Matrix.diagonal fun i : Fin k ↦ A.singularValue i.1 ^ (4 * q + 2) := by
    rw [htop, svdSigmaTop_def, Matrix.diagonal_pow]
    congr 1; funext i
    rw [Pi.pow_apply, hD.singularValues_eq (Fin.castLE (le_min hkn hkm) i),
      ← Matrix.singularValue_def, Fin.val_castLE]
  have hinv : (projCovTop D k hkn CovZ)⁻¹ =
      Matrix.diagonal fun i : Fin k ↦ (A.singularValue i.1 ^ (4 * q + 2))⁻¹ := by
    rw [htop_diag]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    rw [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_inv_cancel₀ (pow_ne_zero _ (hpos i).ne')]
    · rw [ite_eq_right hij, ite_eq_right hij]
  dsimp only [N]
  rw [Matrix.diagonal_transpose, hinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  rw [div_eq_mul_inv]; ring

private lemma svdSigmaTop_gram_rsvd {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (hkr : k ≤ A.rank) (q : ℕ) :
    let hkn := hkm.trans hnm
    let hkmin := le_min hkn hkm
    let CovZ := powerIterMat q A * (powerIterMat q A)ᵀ
    (svdSigmaTop D k hkmin)ᵀ * (projCovTop D k hkn CovZ)⁻¹ * svdSigmaTop D k hkmin =
      Matrix.diagonal fun i : Fin k ↦ (1 / A.singularValue i.1 ^ (2 * q)) ^ 2 := by
  intro hkn hkmin CovZ
  have h1 := topGram_rsvd_eq_diagonal hD hnm hkm hkr q (fun i ↦ D.s (Fin.castLE hkmin i))
  rw [svdSigmaTop_def]
  refine h1.trans (congrArg Matrix.diagonal (funext fun i ↦ ?_))
  rw [hD.singularValues_eq (Fin.castLE hkmin i), ← Matrix.singularValue_def, Fin.val_castLE,
    div_pow, one_pow, ← pow_mul, show 2 * q * 2 = 4 * q by omega,
    show 4 * q + 2 = 2 + 4 * q by omega, pow_add]
  have hpos_i : 0 < A.singularValue i.1 :=
    (singularValue_pos_iff_lt_rank A i.1).mpr (i.2.trans_le hkr)
  field_simp [hpos_i.ne']

private lemma one_gram_rsvd {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (hkr : k ≤ A.rank) (q : ℕ) :
    let hkn := hkm.trans hnm
    let CovZ := powerIterMat q A * (powerIterMat q A)ᵀ
    (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ * (projCovTop D k hkn CovZ)⁻¹ * 1 =
      Matrix.diagonal fun i : Fin k ↦ (1 / A.singularValue i.1 ^ (2 * q + 1)) ^ 2 := by
  intro hkn CovZ
  have h1 := topGram_rsvd_eq_diagonal hD hnm hkm hkr q (fun _ ↦ 1)
  rw [← Matrix.diagonal_one]
  refine h1.trans (congrArg Matrix.diagonal (funext fun i ↦ ?_))
  rw [one_pow, div_pow, one_pow, ← pow_mul, show (2 * q + 1) * 2 = 4 * q + 2 by omega]

private lemma rsvd_cov_setup {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkp : k ≤ p) (hpr : p ≤ A.rank) (q : ℕ) :
    let hkm : k ≤ m := hkp.trans (hpr.trans (by simpa using A.rank_le_card_width))
    let hkn := hkm.trans hnm
    let CovZ := powerIterMat q A * (powerIterMat q A)ᵀ
    CovZ.PosSemidef ∧
      rsvdSketchMeasure q A p = matrixNormalMeasure 0 CovZ 1 ∧
      projCovCross D k hkn CovZ = 0 ∧
      IsUnit (projCovTop D k hkn CovZ) := by
  intro hkm hkn CovZ
  have hCov_psd : CovZ.PosSemidef := by
    simpa only [CovZ, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (powerIterMat q A)
  obtain ⟨hμ, -, hcross, -, hunit, -, -, -⟩ := lem_3_rsvd hD hnm hkp hpr q
  exact ⟨hCov_psd, hμ, hcross, hunit⟩

private lemma cTotSp_one_rsvd_eq {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hk1 : 1 ≤ k) (hkp : k + 1 < p) (hpr : p ≤ A.rank)
    (q : ℕ) :
    let hkm : k ≤ m := (by omega : k ≤ p).trans (hpr.trans (by simpa using A.rank_le_card_width))
    let hkn := hkm.trans hnm
    let CovZ := powerIterMat q A * (powerIterMat q A)ᵀ
    cTotSp D hkn p CovZ 1 =
      (1 / Real.sqrt ((p : ℝ) - k - 1)) *
          Real.sqrt (∑ i : Fin k, svRatio A k i.1 ^ (4 * q + 2)) +
        Real.sqrt (∑ i ∈ Finset.Ico k A.rank,
          (A.singularValue i / A.singularValue (k - 1)) ^ (4 * q + 2)) *
          (Real.exp 1 * Real.sqrt p / ((p : ℝ) - k)) := by
  intro hkm hkn CovZ
  have hkp' : k ≤ p := by omega
  have hkr : k ≤ A.rank := hkp'.trans hpr
  obtain ⟨-, -, hcross, -⟩ := rsvd_cov_setup hD hnm hkp' hpr q
  have hpos_i : ∀ i : Fin k, 0 < A.singularValue i.1 := fun i ↦
    (singularValue_pos_iff_lt_rank A i.1).mpr (i.2.trans_le hkr)
  have hpos_k1 : 0 < A.singularValue (k - 1) := hpos_i ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩
  have hOne_gram := one_gram_rsvd hD hnm hkm hkr q
  have hOne_spec : Matrix.spectralNorm (CFC.sqrt ((1 : Matrix (Fin k) (Fin k) ℝ)ᵀ *
      (projCovTop D k hkn CovZ)⁻¹ * 1)) =
      1 / A.singularValue (k - 1) ^ (2 * q + 1) := by
    rw [hOne_gram]
    refine spectralNorm_cfcSqrt_diagonal_sq_of_max _
      (fun _ ↦ one_div_nonneg.mpr (pow_nonneg (Matrix.singularValue_nonneg _ _) _))
      ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩ fun i ↦ ?_
    exact one_div_le_one_div_of_le (pow_pos hpos_k1 _)
      (pow_le_pow_left₀ hpos_k1.le (Matrix.singularValue_antitone A (by omega)) _)
  rw [cTotSp_def, cDepSp_def, hcross, Matrix.zero_mul, Matrix.zero_mul, Matrix.spectralNorm_zero,
    zero_add, cSp_def, condCov_rsvd_spectralNorm hD hnm hkm q,
    condCov_rsvd_frob_div hD hnm hkm q hpos_k1, hOne_spec, hOne_gram,
    frobNorm_cfcSqrt_diagonal_sq]
  have hprod1 : A.singularValue k ^ (2 * q + 1) *
      Real.sqrt (∑ i : Fin k, (1 / A.singularValue i.1 ^ (2 * q + 1)) ^ 2) =
      Real.sqrt (∑ i : Fin k, svRatio A k i.1 ^ (4 * q + 2)) := by
    have hnonneg_rhs : 0 ≤ ∑ i : Fin k, svRatio A k i.1 ^ (4 * q + 2) :=
      Finset.sum_nonneg fun _ _ ↦ by
        rw [svRatio_def]
        exact pow_nonneg
          (div_nonneg (Matrix.singularValue_nonneg _ _) (Matrix.singularValue_nonneg _ _)) _
    have hsq : (A.singularValue k ^ (2 * q + 1) *
        Real.sqrt (∑ i : Fin k, (1 / A.singularValue i.1 ^ (2 * q + 1)) ^ 2)) ^ 2 =
        (Real.sqrt (∑ i : Fin k, svRatio A k i.1 ^ (4 * q + 2))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt hnonneg_rhs, ← pow_mul, show (2 * q + 1) * 2 = 4 * q + 2 by omega,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [svRatio_def, div_pow, div_pow, one_pow, ← pow_mul,
        show (2 * q + 1) * 2 = 4 * q + 2 by omega]
      field_simp [(hpos_i i).ne']
    exact (sq_eq_sq₀
      (mul_nonneg (pow_nonneg (Matrix.singularValue_nonneg _ _) _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)).mp hsq
  have hprod2 : A.singularValue (k - 1) ^ (2 * q + 1) *
      (1 / A.singularValue (k - 1) ^ (2 * q + 1)) = 1 := by
    field_simp [hpos_k1.ne']
  calc A.singularValue k ^ (2 * q + 1) *
          Real.sqrt (∑ i : Fin k, (1 / A.singularValue i.1 ^ (2 * q + 1)) ^ 2) /
          Real.sqrt ((p : ℝ) - k - 1) +
        Real.exp 1 * Real.sqrt p / ((p : ℝ) - k) *
          (A.singularValue (k - 1) ^ (2 * q + 1) *
            Real.sqrt (∑ i ∈ Finset.Ico k A.rank,
              (A.singularValue i / A.singularValue (k - 1)) ^ (4 * q + 2))) *
          (1 / A.singularValue (k - 1) ^ (2 * q + 1))
      = (A.singularValue k ^ (2 * q + 1) *
          Real.sqrt (∑ i : Fin k, (1 / A.singularValue i.1 ^ (2 * q + 1)) ^ 2)) /
          Real.sqrt ((p : ℝ) - k - 1) +
        (A.singularValue (k - 1) ^ (2 * q + 1) *
          (1 / A.singularValue (k - 1) ^ (2 * q + 1))) *
          Real.sqrt (∑ i ∈ Finset.Ico k A.rank,
            (A.singularValue i / A.singularValue (k - 1)) ^ (4 * q + 2)) *
          (Real.exp 1 * Real.sqrt p / ((p : ℝ) - k)) := by ring
    _ = _ := by rw [hprod1, hprod2]; ring

end RSVDHelpers

/-! ### 2. Main RSVD Expectation Corollaries (Corollaries 3-RSVD, 4-RSVD, and 5-RSVD) -/

section RSVDCorollaries

/-- **Corollary 3-RSVD**:
Frobenius-norm error bound in expectation for RSVD (`Z = A_q G`, `1 ≤ k`, `k + 1 < p ≤ rank(A)`):
`𝔼[‖(I - π(Z)) A‖_F - ‖(I - π(Z)) A_⊥‖_F] ≤ min √a_k (√k · φ(√b_k / √k) σ_1)`. -/
theorem cor_3_rsvd {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hk1 : 1 ≤ k) (hkp : k + 1 < p) (hpr : p ≤ A.rank)
    (q : ℕ) :
    let μ := rsvdSketchMeasure q A p
    let hkm : k ≤ m := (by omega : k ≤ p).trans (hpr.trans (by simpa using A.rank_le_card_width))
    let A_perp := svdResidual D k hkm hnm
    let a_k := (A.singularValue k ^ 2 / ((p : ℝ) - k - 1)) *
      (∑ i ∈ Finset.Ico k A.rank, 1 / svRatio A k i ^ (4 * q + 2)) *
      (∑ i : Fin k, svRatio A k i.1 ^ (4 * q))
    let b_k := (1 / ((p : ℝ) - k - 1)) *
      (∑ i ∈ Finset.Ico k A.rank, 1 / svRatio A k i ^ (4 * q + 2)) *
      (∑ i : Fin k, svRatio A k i.1 ^ (4 * q + 2))
    ∫ Z, (frobNorm (Z.complRangeProjector * A) - frobNorm (Z.complRangeProjector * A_perp)) ∂μ ≤
      min (Real.sqrt a_k)
        (Real.sqrt k * phi (Real.sqrt b_k / Real.sqrt k) * A.singularValue 0) := by
  intro μ hkm A_perp a_k b_k
  have hkp' : k ≤ p := by omega
  have hkr : k ≤ A.rank := hkp'.trans hpr
  have hkn := hkm.trans hnm
  have hkmin := le_min hkn hkm
  set CovZ := powerIterMat q A * (powerIterMat q A)ᵀ
  obtain ⟨hCov_psd, hμ, hcross, hunit⟩ := rsvd_cov_setup hD hnm hkp' hpr q
  have hthm := (thm_3_centered hD hnm hkm hk1 hkp hCov_psd hunit).2.2
  rw [← hμ] at hthm
  have hp_sub : 0 ≤ (p : ℝ) - k - 1 := by
    have : (k : ℝ) + 1 < p := by exact_mod_cast hkp
    linarith
  have ha_eq : cTotF D hkn p CovZ (svdSigmaTop D k hkmin) = a_k := by
    rw [cTotF_def, cDepF_def, hcross, Matrix.zero_mul, Matrix.zero_mul, frobNorm_zero,
      zero_pow two_ne_zero, zero_add, cF_def, div_pow, mul_pow, Real.sq_sqrt hp_sub,
      condCov_rsvd_frob_sq hD hnm hkm q]
    have hSig_frob : frobNorm (CFC.sqrt ((svdSigmaTop D k hkmin)ᵀ *
        (projCovTop D k hkn CovZ)⁻¹ * svdSigmaTop D k hkmin)) ^ 2 =
        ∑ i : Fin k, 1 / A.singularValue i.1 ^ (4 * q) := by
      rw [svdSigmaTop_gram_rsvd hD hnm hkm hkr q, frobNorm_cfcSqrt_diagonal_sq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_pow, one_pow, ← pow_mul, show 2 * q * 2 = 4 * q by omega]
    rw [hSig_frob]
    by_cases hsk : A.singularValue k = 0
    · have hico : Finset.Ico k A.rank = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun i hi ↦ ?_
        have hir := (Finset.mem_Ico.mp hi).2
        have hik := (Finset.mem_Ico.mp hi).1
        have hpos_i : 0 < A.singularValue i :=
          (singularValue_pos_iff_lt_rank A i).mpr hir
        have hle_i : A.singularValue i ≤ A.singularValue k :=
          Matrix.singularValue_antitone A hik
        linarith
      simp [a_k, hsk, hico]
    · have hsum1 : (∑ i ∈ Finset.Ico k A.rank, A.singularValue i ^ (4 * q + 2)) =
          A.singularValue k ^ (4 * q + 2) *
            ∑ i ∈ Finset.Ico k A.rank, 1 / svRatio A k i ^ (4 * q + 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hir := (Finset.mem_Ico.mp hi).2
        have hpos_i : 0 < A.singularValue i :=
          (singularValue_pos_iff_lt_rank A i).mpr hir
        rw [svRatio_def, div_pow, one_div_div]
        field_simp [hsk, hpos_i.ne']
      have hsum2 : (∑ i : Fin k, 1 / A.singularValue i.1 ^ (4 * q)) =
          (1 / A.singularValue k ^ (4 * q)) * ∑ i : Fin k, svRatio A k i.1 ^ (4 * q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpos_i : 0 < A.singularValue i.1 :=
          (singularValue_pos_iff_lt_rank A i.1).mpr (i.2.trans_le hkr)
        rw [svRatio_def, div_pow]
        field_simp [hsk, hpos_i.ne']
      rw [hsum1, hsum2]
      dsimp only [a_k]
      have hpow_cancel : A.singularValue k ^ (4 * q + 2) * (1 / A.singularValue k ^ (4 * q)) =
          A.singularValue k ^ 2 := by
        rw [show 4 * q + 2 = (4 * q) + 2 by omega, pow_add]
        field_simp [hsk]
      calc (A.singularValue k ^ (4 * q + 2) *
              ∑ i ∈ Finset.Ico k A.rank, 1 / svRatio A k i ^ (4 * q + 2)) *
            ((1 / A.singularValue k ^ (4 * q)) * ∑ i : Fin k, svRatio A k i.1 ^ (4 * q)) /
            ((p : ℝ) - k - 1)
          = (A.singularValue k ^ (4 * q + 2) * (1 / A.singularValue k ^ (4 * q))) *
              (∑ i ∈ Finset.Ico k A.rank, 1 / svRatio A k i ^ (4 * q + 2)) *
              (∑ i : Fin k, svRatio A k i.1 ^ (4 * q)) / ((p : ℝ) - k - 1) := by ring
        _ = _ := by rw [hpow_cancel]; ring
  have hb_eq : cTotF D hkn p CovZ 1 = b_k := by
    rw [cTotF_def, cDepF_def, hcross, Matrix.zero_mul, Matrix.zero_mul, frobNorm_zero,
      zero_pow two_ne_zero, zero_add, cF_def, div_pow, mul_pow, Real.sq_sqrt hp_sub,
      condCov_rsvd_frob_sq hD hnm hkm q]
    have hOne_frob : frobNorm (CFC.sqrt ((1 : Matrix (Fin k) (Fin k) ℝ)ᵀ *
        (projCovTop D k hkn CovZ)⁻¹ * 1)) ^ 2 =
        ∑ i : Fin k, 1 / A.singularValue i.1 ^ (4 * q + 2) := by
      rw [one_gram_rsvd hD hnm hkm hkr q, frobNorm_cfcSqrt_diagonal_sq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_pow, one_pow, ← pow_mul, show (2 * q + 1) * 2 = 4 * q + 2 by omega]
    rw [hOne_frob]
    by_cases hsk : A.singularValue k = 0
    · have hico : Finset.Ico k A.rank = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun i hi ↦ ?_
        have hir := (Finset.mem_Ico.mp hi).2
        have hik := (Finset.mem_Ico.mp hi).1
        have hpos_i : 0 < A.singularValue i :=
          (singularValue_pos_iff_lt_rank A i).mpr hir
        have hle_i : A.singularValue i ≤ A.singularValue k :=
          Matrix.singularValue_antitone A hik
        linarith
      simp [b_k, hico]
    · have hsum1 : (∑ i ∈ Finset.Ico k A.rank, A.singularValue i ^ (4 * q + 2)) =
          A.singularValue k ^ (4 * q + 2) *
            ∑ i ∈ Finset.Ico k A.rank, 1 / svRatio A k i ^ (4 * q + 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hir := (Finset.mem_Ico.mp hi).2
        have hpos_i : 0 < A.singularValue i :=
          (singularValue_pos_iff_lt_rank A i).mpr hir
        rw [svRatio_def, div_pow, one_div_div]
        field_simp [hsk, hpos_i.ne']
      have hsum2 : (∑ i : Fin k, 1 / A.singularValue i.1 ^ (4 * q + 2)) =
          (1 / A.singularValue k ^ (4 * q + 2)) * ∑ i : Fin k, svRatio A k i.1 ^ (4 * q + 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpos_i : 0 < A.singularValue i.1 :=
          (singularValue_pos_iff_lt_rank A i.1).mpr (i.2.trans_le hkr)
        rw [svRatio_def, div_pow]
        field_simp [hsk, hpos_i.ne']
      rw [hsum1, hsum2]
      dsimp only [b_k]
      field_simp [hsk]
  rwa [ha_eq, hb_eq, spectralNorm_svdSigmaTop hD hk1 hkm hnm] at hthm

/-- **Remark after Corollary 3-RSVD** (`main.tex:902`,
Section `\label{sec:numerical:expect_comparison}`):
In the single-pass setting `q = 0`, the `cor_3_rsvd` Frobenius bound satisfies
`min √a_k (√k · φ(√b_k / √k) σ_1) ≤ √(k / (p - k - 1)) ‖A_⊥‖_F` (the classical
Halko–Martinsson–Tropp Theorem 10.5 / unpreconditioned Boullé–Townsend Frobenius bound). -/
theorem cor_3_rsvd_zero_le_hmt {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkp : k + 1 < p) (hpr : p ≤ A.rank) :
    let hkm : k ≤ m := (by omega : k ≤ p).trans (hpr.trans (by simpa using A.rank_le_card_width))
    let A_perp := svdResidual D k hkm hnm
    let a_k := (A.singularValue k ^ 2 / ((p : ℝ) - k - 1)) *
      (∑ i ∈ Finset.Ico k A.rank, 1 / svRatio A k i ^ 2) *
      (∑ _i : Fin k, (1 : ℝ))
    let b_k := (1 / ((p : ℝ) - k - 1)) *
      (∑ i ∈ Finset.Ico k A.rank, 1 / svRatio A k i ^ 2) *
      (∑ i : Fin k, svRatio A k i.1 ^ 2)
    min (Real.sqrt a_k)
      (Real.sqrt k * phi (Real.sqrt b_k / Real.sqrt k) * A.singularValue 0) ≤
      Real.sqrt ((k : ℝ) / ((p : ℝ) - k - 1)) * frobNorm A_perp := by
  intro hkm A_perp a_k b_k
  refine (min_le_left _ _).trans ?_
  have hkn := hkm.trans hnm
  have hp_pos : 0 < (p : ℝ) - k - 1 := by
    have : (k : ℝ) + 1 < p := by exact_mod_cast hkp
    linarith
  have hAp_sq : frobNorm A_perp ^ 2 = ∑ i ∈ Finset.Ico k A.rank, A.singularValue i ^ 2 := by
    have hV_orth : (svdRightBot D k hkm)ᵀ * svdRightBot D k hkm = 1 :=
      Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_svdRightBot hD hkm)
    have hU_orth : (svdLeftBot D k hkn)ᵀ * svdLeftBot D k hkn = 1 :=
      Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_svdLeftBot hD hkn)
    have hgram : A_perp * A_perpᵀ =
        svdLeftBot D k hkn * (svdSigmaBot D k hkn hkm * (svdSigmaBot D k hkn hkm)ᵀ) *
          (svdLeftBot D k hkn)ᵀ := by
      dsimp only [A_perp]
      rw [svdResidual_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc svdLeftBot D k hkn * svdSigmaBot D k hkn hkm * (svdRightBot D k hkm)ᵀ *
            (svdRightBot D k hkm * ((svdSigmaBot D k hkn hkm)ᵀ * (svdLeftBot D k hkn)ᵀ))
          = svdLeftBot D k hkn * svdSigmaBot D k hkn hkm *
              ((svdRightBot D k hkm)ᵀ * svdRightBot D k hkm) *
              (svdSigmaBot D k hkn hkm)ᵀ * (svdLeftBot D k hkn)ᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have htr : (A_perp * A_perpᵀ).trace =
        (svdSigmaBot D k hkn hkm * (svdSigmaBot D k hkn hkm)ᵀ).trace := by
      rw [hgram, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_orth, Matrix.one_mul]
    have hcond0 := condCov_rsvd hD hnm hkm 0
    simp only [Nat.mul_zero, zero_add, pow_one] at hcond0
    have hpsd_bot : (svdSigmaBot D k hkn hkm * (svdSigmaBot D k hkn hkm)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose (svdSigmaBot D k hkn hkm)
    have hsymm_c : (CFC.sqrt (condCov D k hkn (powerIterMat 0 A * (powerIterMat 0 A)ᵀ)))ᵀ =
        CFC.sqrt (condCov D k hkn (powerIterMat 0 A * (powerIterMat 0 A)ᵀ)) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
    have hf0 := condCov_rsvd_frob_sq hD hnm hkm 0
    simp only [Nat.mul_zero, zero_add] at hf0
    rw [frobNorm_sq_eq_trace_mul_transpose, hsymm_c,
      CFC.sqrt_mul_sqrt_self _ (by rw [hcond0]; exact hpsd_bot.nonneg), hcond0] at hf0
    rw [frobNorm_sq_eq_trace_mul_transpose, htr, hf0]
  have ha_val : a_k = ((k : ℝ) / ((p : ℝ) - k - 1)) * frobNorm A_perp ^ 2 := by
    rw [hAp_sq]
    dsimp only [a_k]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    by_cases hsk : A.singularValue k = 0
    · have hico : Finset.Ico k A.rank = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun i hi ↦ ?_
        have hir := (Finset.mem_Ico.mp hi).2
        have hik := (Finset.mem_Ico.mp hi).1
        have hpos_i : 0 < A.singularValue i := (singularValue_pos_iff_lt_rank A i).mpr hir
        have hle_i : A.singularValue i ≤ A.singularValue k := Matrix.singularValue_antitone A hik
        linarith
      simp [hsk, hico]
    · have hsum : A.singularValue k ^ 2 *
          (∑ i ∈ Finset.Ico k A.rank, 1 / svRatio A k i ^ 2) =
          ∑ i ∈ Finset.Ico k A.rank, A.singularValue i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hpos_i : 0 < A.singularValue i :=
          (singularValue_pos_iff_lt_rank A i).mpr (Finset.mem_Ico.mp hi).2
        rw [svRatio_def, div_pow, one_div_div]
        field_simp [hsk, hpos_i.ne']
      calc A.singularValue k ^ 2 / ((p : ℝ) - k - 1) *
              (∑ i ∈ Finset.Ico k A.rank, 1 / svRatio A k i ^ 2) * (k : ℝ)
          = ((k : ℝ) / ((p : ℝ) - k - 1)) *
              (A.singularValue k ^ 2 * ∑ i ∈ Finset.Ico k A.rank, 1 / svRatio A k i ^ 2) := by ring
        _ = _ := by rw [hsum]
  rw [ha_val, Real.sqrt_mul (div_nonneg (Nat.cast_nonneg k) hp_pos.le),
    Real.sqrt_sq (frobNorm_nonneg _)]

/-- **Corollary 4-RSVD**:
Spectral-norm error bound in expectation for RSVD (`Z = A_q G`, `1 ≤ k`, `k + 1 < p ≤ rank(A)`):
`𝔼[‖(I - π(Z)) A‖₂ - ‖(I - π(Z)) A_⊥‖₂] ≤ min c_k (φ(d_k) σ_1)`. -/
theorem cor_4_rsvd {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hk1 : 1 ≤ k) (hkp : k + 1 < p) (hpr : p ≤ A.rank)
    (q : ℕ) :
    let μ := rsvdSketchMeasure q A p
    let hkm : k ≤ m := (by omega : k ≤ p).trans (hpr.trans (by simpa using A.rank_le_card_width))
    let A_perp := svdResidual D k hkm hnm
    let c_k := (A.singularValue k / Real.sqrt ((p : ℝ) - k - 1)) *
        Real.sqrt (∑ i : Fin k, svRatio A k i.1 ^ (4 * q)) +
      A.singularValue (k - 1) *
        Real.sqrt (∑ i ∈ Finset.Ico k A.rank,
          (A.singularValue i / A.singularValue (k - 1)) ^ (4 * q + 2)) *
        (Real.exp 1 * Real.sqrt p / ((p : ℝ) - k))
    let d_k := (1 / Real.sqrt ((p : ℝ) - k - 1)) *
        Real.sqrt (∑ i : Fin k, svRatio A k i.1 ^ (4 * q + 2)) +
      Real.sqrt (∑ i ∈ Finset.Ico k A.rank,
        (A.singularValue i / A.singularValue (k - 1)) ^ (4 * q + 2)) *
        (Real.exp 1 * Real.sqrt p / ((p : ℝ) - k))
    ∫ Z, (Matrix.spectralNorm (Z.complRangeProjector * A) -
        Matrix.spectralNorm (Z.complRangeProjector * A_perp)) ∂μ ≤
      min c_k (phi d_k * A.singularValue 0) := by
  intro μ hkm A_perp c_k d_k
  have hkp' : k ≤ p := by omega
  have hkr : k ≤ A.rank := hkp'.trans hpr
  have hkn := hkm.trans hnm
  have hkmin := le_min hkn hkm
  set CovZ := powerIterMat q A * (powerIterMat q A)ᵀ
  obtain ⟨hCov_psd, hμ, hcross, hunit⟩ := rsvd_cov_setup hD hnm hkp' hpr q
  have hthm := (thm_4_centered hD hnm hkm hk1 hkp hCov_psd hunit).2
  rw [← hμ] at hthm
  have hpos_k1 : 0 < A.singularValue (k - 1) :=
    (singularValue_pos_iff_lt_rank A (k - 1)).mpr
      ((Nat.sub_lt hk1 zero_lt_one).trans_le hkr)
  have hSig_gram := svdSigmaTop_gram_rsvd hD hnm hkm hkr q
  have hSig_spec : Matrix.spectralNorm (CFC.sqrt ((svdSigmaTop D k hkmin)ᵀ *
      (projCovTop D k hkn CovZ)⁻¹ * svdSigmaTop D k hkmin)) =
      1 / A.singularValue (k - 1) ^ (2 * q) := by
    rw [hSig_gram]
    refine spectralNorm_cfcSqrt_diagonal_sq_of_max _
      (fun _ ↦ one_div_nonneg.mpr (pow_nonneg (Matrix.singularValue_nonneg _ _) _))
      ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩ fun i ↦ ?_
    exact one_div_le_one_div_of_le (pow_pos hpos_k1 _)
      (pow_le_pow_left₀ hpos_k1.le (Matrix.singularValue_antitone A (by omega)) _)
  have hc_eq : cTotSp D hkn p CovZ (svdSigmaTop D k hkmin) = c_k := by
    rw [cTotSp_def, cDepSp_def, hcross, Matrix.zero_mul, Matrix.zero_mul, Matrix.spectralNorm_zero,
      zero_add, cSp_def, condCov_rsvd_spectralNorm hD hnm hkm q,
      condCov_rsvd_frob_div hD hnm hkm q hpos_k1, hSig_spec, hSig_gram,
      frobNorm_cfcSqrt_diagonal_sq]
    have hprod1 : A.singularValue k ^ (2 * q + 1) *
        Real.sqrt (∑ i : Fin k, (1 / A.singularValue i.1 ^ (2 * q)) ^ 2) =
        A.singularValue k * Real.sqrt (∑ i : Fin k, svRatio A k i.1 ^ (4 * q)) := by
      have hnonneg_rhs : 0 ≤ ∑ i : Fin k, svRatio A k i.1 ^ (4 * q) :=
        Finset.sum_nonneg fun _ _ ↦ by
          rw [svRatio_def]
          exact pow_nonneg
            (div_nonneg (Matrix.singularValue_nonneg _ _) (Matrix.singularValue_nonneg _ _)) _
      have hsq : (A.singularValue k ^ (2 * q + 1) *
          Real.sqrt (∑ i : Fin k, (1 / A.singularValue i.1 ^ (2 * q)) ^ 2)) ^ 2 =
          (A.singularValue k * Real.sqrt (∑ i : Fin k, svRatio A k i.1 ^ (4 * q))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt hnonneg_rhs,
          ← pow_mul, show (2 * q + 1) * 2 = 4 * q + 2 by omega,
          show 4 * q + 2 = 2 + 4 * q by omega, pow_add, mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpos_i : 0 < A.singularValue i.1 :=
          (singularValue_pos_iff_lt_rank A i.1).mpr (i.2.trans_le hkr)
        rw [svRatio_def, div_pow, div_pow, one_pow, ← pow_mul, show 2 * q * 2 = 4 * q by omega]
        field_simp [hpos_i.ne']
      exact (sq_eq_sq₀
        (mul_nonneg (pow_nonneg (Matrix.singularValue_nonneg _ _) _) (Real.sqrt_nonneg _))
        (mul_nonneg (Matrix.singularValue_nonneg A k) (Real.sqrt_nonneg _))).mp hsq
    have hprod2 : A.singularValue (k - 1) ^ (2 * q + 1) *
        (1 / A.singularValue (k - 1) ^ (2 * q)) = A.singularValue (k - 1) := by
      rw [show 2 * q + 1 = (2 * q) + 1 by omega, pow_add]
      field_simp [hpos_k1.ne']
    dsimp only [c_k]
    calc A.singularValue k ^ (2 * q + 1) *
            Real.sqrt (∑ i : Fin k, (1 / A.singularValue i.1 ^ (2 * q)) ^ 2) /
            Real.sqrt ((p : ℝ) - k - 1) +
          Real.exp 1 * Real.sqrt p / ((p : ℝ) - k) *
            (A.singularValue (k - 1) ^ (2 * q + 1) *
              Real.sqrt (∑ i ∈ Finset.Ico k A.rank,
                (A.singularValue i / A.singularValue (k - 1)) ^ (4 * q + 2))) *
            (1 / A.singularValue (k - 1) ^ (2 * q))
        = (A.singularValue k ^ (2 * q + 1) *
            Real.sqrt (∑ i : Fin k, (1 / A.singularValue i.1 ^ (2 * q)) ^ 2)) /
            Real.sqrt ((p : ℝ) - k - 1) +
          (A.singularValue (k - 1) ^ (2 * q + 1) *
            (1 / A.singularValue (k - 1) ^ (2 * q))) *
            Real.sqrt (∑ i ∈ Finset.Ico k A.rank,
              (A.singularValue i / A.singularValue (k - 1)) ^ (4 * q + 2)) *
            (Real.exp 1 * Real.sqrt p / ((p : ℝ) - k)) := by ring
      _ = _ := by rw [hprod1, hprod2]; ring
  have hd_eq : cTotSp D hkn p CovZ 1 = d_k := cTotSp_one_rsvd_eq hD hnm hk1 hkp hpr q
  rwa [hc_eq, hd_eq, spectralNorm_svdSigmaTop hD hk1 hkm hnm] at hthm

/-- **Corollary 5-RSVD**:
Improved spectral-norm error bound in expectation for RSVD (`Z = A_q G`, `1 ≤ k`,
`k + 1 < p ≤ rank(A)`):
`𝔼[‖(I - π(Z)) A‖₂ - σ_{k+1}] ≤ min ĉ_k (φ(d̂_k) √(σ_1² - σ_{k+1}²))`. -/
theorem cor_5_rsvd {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hnm : m ≤ n) (hk1 : 1 ≤ k) (hkp : k + 1 < p) (hpr : p ≤ A.rank) (q : ℕ) :
    let μ := rsvdSketchMeasure q A p
    let l := rsvdOptIdx A k q hk1
    let cHat_k := (A.singularValue k / Real.sqrt ((p : ℝ) - k - 1)) *
        Real.sqrt (∑ i : Fin k, svRatio A k i.1 ^ (4 * q) * (1 - svRatio A k i.1 ^ 2)) +
      Real.sqrt (1 - svRatio A k l.1 ^ 2) * A.singularValue l.1 *
        Real.sqrt (∑ i ∈ Finset.Ico k A.rank,
          (A.singularValue i / A.singularValue l.1) ^ (4 * q + 2)) *
        (Real.exp 1 * Real.sqrt p / ((p : ℝ) - k))
    let dHat_k := (1 / Real.sqrt ((p : ℝ) - k - 1)) *
        Real.sqrt (∑ i : Fin k, svRatio A k i.1 ^ (4 * q + 2)) +
      Real.sqrt (∑ i ∈ Finset.Ico k A.rank,
        (A.singularValue i / A.singularValue (k - 1)) ^ (4 * q + 2)) *
        (Real.exp 1 * Real.sqrt p / ((p : ℝ) - k))
    ∫ Z, (Matrix.spectralNorm (Z.complRangeProjector * A) - A.singularValue k) ∂μ ≤
      min cHat_k (phi dHat_k * Real.sqrt (A.singularValue 0 ^ 2 - A.singularValue k ^ 2)) := by
  intro μ l cHat_k dHat_k
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD A
  have hkp' : k ≤ p := by omega
  have hkr : k ≤ A.rank := hkp'.trans hpr
  have hkm : k ≤ m := hkp'.trans (hpr.trans (by simpa using A.rank_le_card_width))
  have hkn := hkm.trans hnm
  have hkmin := le_min hkn hkm
  set CovZ := powerIterMat q A * (powerIterMat q A)ᵀ
  obtain ⟨hCov_psd, hμ, hcross, hunit⟩ := rsvd_cov_setup hD hnm hkp' hpr q
  have hthm := (thm_5_centered hD hnm hkm hk1 hkp hCov_psd hunit).2
  rw [← hμ] at hthm
  have hpos_i : ∀ i : Fin k, 0 < A.singularValue i.1 := fun i ↦
    (singularValue_pos_iff_lt_rank A i.1).mpr (i.2.trans_le hkr)
  have hpos_l : 0 < A.singularValue l.1 := hpos_i l
  have h1_sub : ∀ i : Fin k, 0 ≤ 1 - svRatio A k i.1 ^ 2 := fun i ↦ by
    rw [svRatio_def, div_pow, sub_nonneg, div_le_one (sq_pos_of_pos (hpos_i i))]
    exact pow_le_pow_left₀ (Matrix.singularValue_nonneg A k)
      (Matrix.singularValue_antitone A i.2.le) 2
  have hSigHat_gram : (svdSigmaHat D k hkmin)ᵀ * (projCovTop D k hkn CovZ)⁻¹ *
      svdSigmaHat D k hkmin =
      Matrix.diagonal fun i : Fin k ↦ rsvdSpecObjective A k q i.1 ^ 2 := by
    have h1 := topGram_rsvd_eq_diagonal hD hnm hkm hkr q
      (fun i ↦ Real.sqrt (D.s (Fin.castLE hkmin i) ^ 2 -
        (if h : k < min n m then D.s ⟨k, h⟩ else 0) ^ 2))
    rw [svdSigmaHat_def]
    refine h1.trans (congrArg Matrix.diagonal (funext fun i ↦ ?_))
    have hsub_s : 0 ≤ A.singularValue i.1 ^ 2 - A.singularValue k ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (Matrix.singularValue_nonneg A k)
        (Matrix.singularValue_antitone A i.2.le) 2)
    rw [singularValue_eq_svdNext hD hnm, hD.singularValues_eq (Fin.castLE hkmin i),
      ← Matrix.singularValue_def, Fin.val_castLE, Real.sq_sqrt hsub_s, rsvdSpecObjective_def,
      div_pow, Real.sq_sqrt (h1_sub i), svRatio_def, div_pow,
      one_sub_div (sq_pos_of_pos (hpos_i i)).ne', div_div, ← pow_mul, ← pow_add,
      show 2 + 2 * q * 2 = 4 * q + 2 by omega]
  have hSigHat_spec : Matrix.spectralNorm (CFC.sqrt ((svdSigmaHat D k hkmin)ᵀ *
      (projCovTop D k hkn CovZ)⁻¹ * svdSigmaHat D k hkmin)) =
      Real.sqrt (1 - svRatio A k l.1 ^ 2) / A.singularValue l.1 ^ (2 * q) := by
    rw [hSigHat_gram, ← rsvdSpecObjective_def]
    exact spectralNorm_cfcSqrt_diagonal_sq_of_max _
      (fun i ↦ by
        rw [rsvdSpecObjective_def]
        exact div_nonneg (Real.sqrt_nonneg _) (pow_nonneg (hpos_i i).le _))
      l (fun i ↦ rsvdSpecObjective_le_rsvdOptIdx A k q hk1 hkr i)
  have hcHat_eq : cTotSp D hkn p CovZ (svdSigmaHat D k hkmin) = cHat_k := by
    rw [cTotSp_def, cDepSp_def, hcross, Matrix.zero_mul, Matrix.zero_mul, Matrix.spectralNorm_zero,
      zero_add, cSp_def, condCov_rsvd_spectralNorm hD hnm hkm q,
      condCov_rsvd_frob_div hD hnm hkm q hpos_l,
      hSigHat_spec, hSigHat_gram, frobNorm_cfcSqrt_diagonal_sq]
    have hprod1 : A.singularValue k ^ (2 * q + 1) *
        Real.sqrt (∑ i : Fin k, rsvdSpecObjective A k q i.1 ^ 2) =
        A.singularValue k *
          Real.sqrt (∑ i : Fin k, svRatio A k i.1 ^ (4 * q) * (1 - svRatio A k i.1 ^ 2)) := by
      have hnonneg_rhs : 0 ≤ ∑ i : Fin k, svRatio A k i.1 ^ (4 * q) * (1 - svRatio A k i.1 ^ 2) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (by
          rw [svRatio_def]
          exact pow_nonneg
            (div_nonneg (Matrix.singularValue_nonneg _ _) (Matrix.singularValue_nonneg _ _)) _)
          (h1_sub i)
      have hsq : (A.singularValue k ^ (2 * q + 1) *
          Real.sqrt (∑ i : Fin k, rsvdSpecObjective A k q i.1 ^ 2)) ^ 2 =
          (A.singularValue k * Real.sqrt
            (∑ i : Fin k, svRatio A k i.1 ^ (4 * q) * (1 - svRatio A k i.1 ^ 2))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt hnonneg_rhs,
          ← pow_mul, show (2 * q + 1) * 2 = 4 * q + 2 by omega,
          show 4 * q + 2 = 2 + 4 * q by omega, pow_add, mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [rsvdSpecObjective_def, div_pow, Real.sq_sqrt (h1_sub i), ← pow_mul,
          show 2 * q * 2 = 4 * q by omega, svRatio_def, div_pow, div_pow]
        field_simp [(hpos_i i).ne']
      exact (sq_eq_sq₀
        (mul_nonneg (pow_nonneg (Matrix.singularValue_nonneg _ _) _) (Real.sqrt_nonneg _))
        (mul_nonneg (Matrix.singularValue_nonneg A k) (Real.sqrt_nonneg _))).mp hsq
    have hprod2 : A.singularValue l.1 ^ (2 * q + 1) *
        (Real.sqrt (1 - svRatio A k l.1 ^ 2) / A.singularValue l.1 ^ (2 * q)) =
        Real.sqrt (1 - svRatio A k l.1 ^ 2) * A.singularValue l.1 := by
      rw [show 2 * q + 1 = (2 * q) + 1 by omega, pow_add]
      field_simp [hpos_l.ne']
    dsimp only [cHat_k]
    calc A.singularValue k ^ (2 * q + 1) *
            Real.sqrt (∑ i : Fin k, rsvdSpecObjective A k q i.1 ^ 2) /
            Real.sqrt ((p : ℝ) - k - 1) +
          Real.exp 1 * Real.sqrt p / ((p : ℝ) - k) *
            (A.singularValue l.1 ^ (2 * q + 1) *
              Real.sqrt (∑ i ∈ Finset.Ico k A.rank,
                (A.singularValue i / A.singularValue l.1) ^ (4 * q + 2))) *
            (Real.sqrt (1 - svRatio A k l.1 ^ 2) / A.singularValue l.1 ^ (2 * q))
        = (A.singularValue k ^ (2 * q + 1) *
            Real.sqrt (∑ i : Fin k, rsvdSpecObjective A k q i.1 ^ 2)) /
            Real.sqrt ((p : ℝ) - k - 1) +
          (A.singularValue l.1 ^ (2 * q + 1) *
            (Real.sqrt (1 - svRatio A k l.1 ^ 2) / A.singularValue l.1 ^ (2 * q))) *
            Real.sqrt (∑ i ∈ Finset.Ico k A.rank,
              (A.singularValue i / A.singularValue l.1) ^ (4 * q + 2)) *
            (Real.exp 1 * Real.sqrt p / ((p : ℝ) - k)) := by ring
      _ = _ := by rw [hprod1, hprod2]; ring
  have hdHat_eq : cTotSp D hkn p CovZ 1 = dHat_k := cTotSp_one_rsvd_eq hD hnm hk1 hkp hpr q
  have hSigHat_norm : Matrix.spectralNorm (svdSigmaHat D k hkmin) =
      Real.sqrt (A.singularValue 0 ^ 2 - A.singularValue k ^ 2) := by
    have hsub0 : 0 ≤ A.singularValue 0 ^ 2 - A.singularValue k ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (Matrix.singularValue_nonneg A k)
        (Matrix.singularValue_antitone A (Nat.zero_le k)) 2)
    have hsq : Matrix.spectralNorm (svdSigmaHat D k hkmin) ^ 2 =
        (Real.sqrt (A.singularValue 0 ^ 2 - A.singularValue k ^ 2)) ^ 2 := by
      rw [← Matrix.spectralNorm_mul_transpose_self, svdSigmaHat_transpose,
        svdSigmaHat_mul_self hD hkm hnm, svdSigmaTop_def, Matrix.diagonal_mul_diagonal,
        Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub, Real.sq_sqrt hsub0]
      refine le_antisymm ?_ ?_
      · refine (Matrix.spectralNorm_le_iff hsub0).mpr fun x ↦ ?_
        refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hsub0 (norm_nonneg _))).mp ?_
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have happ : ((Matrix.diagonal fun r : Fin k ↦
            D.s (Fin.castLE hkmin r) * D.s (Fin.castLE hkmin r) -
              A.singularValue k ^ 2).toEuclideanLin x).ofLp i =
            (A.singularValue i.1 ^ 2 - A.singularValue k ^ 2) * x.ofLp i := by
          change ((Matrix.diagonal _) *ᵥ x.ofLp) i = _
          rw [Matrix.mulVec_diagonal, hD.singularValues_eq (Fin.castLE hkmin i),
            ← Matrix.singularValue_def, Fin.val_castLE, ← sq]
        have hnorm_i : ‖((Matrix.diagonal fun r : Fin k ↦
            D.s (Fin.castLE hkmin r) * D.s (Fin.castLE hkmin r) -
              A.singularValue k ^ 2).toEuclideanLin x).ofLp i‖ ^ 2 =
            (A.singularValue i.1 ^ 2 - A.singularValue k ^ 2) ^ 2 * ‖x.ofLp i‖ ^ 2 := by
          rw [happ, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, mul_pow]
        rw [hnorm_i]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hsub_i : 0 ≤ A.singularValue i.1 ^ 2 - A.singularValue k ^ 2 :=
          sub_nonneg.mpr (pow_le_pow_left₀ (Matrix.singularValue_nonneg A k)
            (Matrix.singularValue_antitone A i.2.le) 2)
        have hle_i : A.singularValue i.1 ^ 2 - A.singularValue k ^ 2 ≤
            A.singularValue 0 ^ 2 - A.singularValue k ^ 2 := by
          have := pow_le_pow_left₀ (Matrix.singularValue_nonneg A i.1)
            (Matrix.singularValue_antitone A (Nat.zero_le i.1)) 2
          linarith
        exact pow_le_pow_left₀ hsub_i hle_i 2
      · let e0 : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hk1⟩ 1
        have he0 : ‖e0‖ = 1 := by simp [e0]
        have hnorm := Matrix.norm_toEuclideanLin_le_spectralNorm
          (Matrix.diagonal fun r : Fin k ↦
            D.s (Fin.castLE hkmin r) * D.s (Fin.castLE hkmin r) - A.singularValue k ^ 2) e0
        rw [he0, mul_one] at hnorm
        have happ : ((Matrix.diagonal fun r : Fin k ↦
            D.s (Fin.castLE hkmin r) * D.s (Fin.castLE hkmin r) -
              A.singularValue k ^ 2).toEuclideanLin e0).ofLp ⟨0, hk1⟩ =
            A.singularValue 0 ^ 2 - A.singularValue k ^ 2 := by
          change ((Matrix.diagonal _) *ᵥ e0.ofLp) ⟨0, hk1⟩ = _
          rw [Matrix.mulVec_diagonal, hD.singularValues_eq (Fin.castLE hkmin ⟨0, hk1⟩),
            ← Matrix.singularValue_def, ← sq]
          simp [e0]
        have hge := PiLp.norm_apply_le ((Matrix.diagonal fun r : Fin k ↦
            D.s (Fin.castLE hkmin r) * D.s (Fin.castLE hkmin r) -
              A.singularValue k ^ 2).toEuclideanLin e0) ⟨0, hk1⟩
        change |((Matrix.diagonal _).toEuclideanLin e0).ofLp ⟨0, hk1⟩| ≤ _ at hge
        rw [happ, abs_of_nonneg hsub0] at hge
        exact hge.trans hnorm
    exact (sq_eq_sq₀ (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _)).mp hsq
  have hint_sA : Integrable (fun Z : Matrix (Fin n) (Fin p) ℝ ↦
      Matrix.spectralNorm (Z.complRangeProjector * A)) μ := by
    dsimp only [μ]
    rw [hμ]
    simpa only [sub_zero] using
      integrable_complRangeProjector_spectral (matrixNormalMeasure 0 CovZ 1) 0 A
  rw [integral_sub hint_sA (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [spectralNorm_svdResidual hD hkm hnm] at hthm
  rwa [hcHat_eq, hdHat_eq, hSigHat_norm] at hthm

end RSVDCorollaries

/-! ### 3. Intended-Domain Power-Iteration (`q = 1`) Non-Vacuity Witness -/

section RSVDWitness

/-- Joint intended-domain non-vacuity witness for Corollaries 3-RSVD, 4-RSVD, and 5-RSVD with
power iteration `q = 1`, `n = m = 4`, `k = 2`, `p = 4`: `A = diag(4, 11/10, 1, 1/2)` has full
rank `4`, strictly decreasing positive singular values, and unimodal threshold
`σ_3 √(1 + 1/(2q)) = √(3/2)` strictly inside `(σ_2, σ_1) = (11/10, 4)`, activating the interior
bracketing branch of `rsvdOptIdx`. -/
theorem exists_rsvd_q1_intended_witness :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (D : FullSVD 4 4),
      D.IsFullSVD A ∧ A.rank = 4 ∧
      A.singularValue 1 < A.singularValue 2 * Real.sqrt (1 + 1 / (2 * (1 : ℝ))) ∧
      A.singularValue 2 * Real.sqrt (1 + 1 / (2 * (1 : ℝ))) < A.singularValue 0 ∧
      (∫ Z, (Matrix.spectralNorm (Z.complRangeProjector * A) - A.singularValue 2)
          ∂(rsvdSketchMeasure 1 A 4) ≤
        let l := rsvdOptIdx A 2 1 (by decide)
        let cHat_2 := (A.singularValue 2 / Real.sqrt ((4 : ℝ) - 2 - 1)) *
            Real.sqrt (∑ i : Fin 2, svRatio A 2 i.1 ^ 4 * (1 - svRatio A 2 i.1 ^ 2)) +
          Real.sqrt (1 - svRatio A 2 l.1 ^ 2) * A.singularValue l.1 *
            Real.sqrt (∑ i ∈ Finset.Ico 2 A.rank,
              (A.singularValue i / A.singularValue l.1) ^ 6) *
            (Real.exp 1 * Real.sqrt 4 / ((4 : ℝ) - 2))
        let dHat_2 := (1 / Real.sqrt ((4 : ℝ) - 2 - 1)) *
            Real.sqrt (∑ i : Fin 2, svRatio A 2 i.1 ^ 6) +
          Real.sqrt (∑ i ∈ Finset.Ico 2 A.rank,
            (A.singularValue i / A.singularValue 1) ^ 6) *
            (Real.exp 1 * Real.sqrt 4 / ((4 : ℝ) - 2))
        min cHat_2 (phi dHat_2 * Real.sqrt (A.singularValue 0 ^ 2 - A.singularValue 2 ^ 2))) := by
  let s : Fin 4 → ℝ := ![4, 11 / 10, 1, 1 / 2]
  let D : FullSVD 4 4 := ⟨1, s, 1⟩
  let A : Matrix (Fin 4) (Fin 4) ℝ := D.eval
  have hD : D.IsFullSVD A := by
    refine ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, ?_, ?_, rfl⟩
    · intro i; fin_cases i <;> dsimp [D, s] <;> norm_num
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | (dsimp [D, s]; norm_num)
  have hA_diag : A = Matrix.diagonal s := by
    ext i j
    simp [A, D, FullSVD.eval_def, FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply, Fin.ext_iff]
  have hrk : A.rank = 4 := by
    rw [hA_diag, Matrix.rank_diagonal, Fintype.card_subtype]
    have hcard : (Finset.univ.filter fun i : Fin 4 ↦ s i ≠ 0) = Finset.univ := by
      ext i; fin_cases i <;> simp [s]
    rw [hcard]; simp
  have hs0 : A.singularValue 0 = 4 := by
    rw [Matrix.singularValue_def, ← hD.singularValues_eq ⟨0, by decide⟩]
    rfl
  have hs1 : A.singularValue 1 = 11 / 10 := by
    rw [Matrix.singularValue_def, ← hD.singularValues_eq ⟨1, by decide⟩]
    rfl
  have hs2 : A.singularValue 2 = 1 := by
    rw [Matrix.singularValue_def, ← hD.singularValues_eq ⟨2, by decide⟩]
    rfl
  have hlo : A.singularValue 1 < A.singularValue 2 * Real.sqrt (1 + 1 / (2 * (1 : ℝ))) := by
    rw [hs1, hs2, one_mul]
    have hsq : (11 / 10 : ℝ) ^ 2 < Real.sqrt (1 + 1 / (2 * (1 : ℝ))) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (1 + 1 / (2 * (1 : ℝ)))]
  have hhi : A.singularValue 2 * Real.sqrt (1 + 1 / (2 * (1 : ℝ))) < A.singularValue 0 := by
    rw [hs0, hs2, one_mul]
    have hsq : Real.sqrt (1 + 1 / (2 * (1 : ℝ))) ^ 2 < (4 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (1 + 1 / (2 * (1 : ℝ)))]
  have hcor := cor_5_rsvd (A := A) (p := 4) (k := 2) le_rfl (by decide) (by decide)
    (by omega : 4 ≤ A.rank) 1
  exact ⟨A, D, hD, hrk, hlo, hhi, hcor⟩

end RSVDWitness

end Papers.arxiv_2206_08793
