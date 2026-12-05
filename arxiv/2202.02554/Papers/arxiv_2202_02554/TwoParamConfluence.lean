module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Confluences of
   exceptional points and a systematic classification of quantum catastrophes", arXiv:2202.02554
   (v1), https://arxiv.org/abs/2202.02554, DOI: https://doi.org/10.1038/s41598-022-07345-7.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Papers.arxiv_2202_02554.LatticeTridiagonal

/-!
# Two-Parameter Tridiagonal Hamiltonians and Chebyshev Eigenvector Ansatz

Formalization of Section 4 and the constructive eigenvector ansatz of Section 5.1 of Miloslav
Znojil, *Confluences of exceptional points and a systematic classification of quantum catastrophes*
(`arXiv:2202.02554v1`):

1. **Two-parameter $2K \times 2K$ tridiagonal Hamiltonian `twoParamHam K ρ w` (`Eq. \ref{latti}`)**:
   definition, $\mathcal{PT}$-symmetry and anti-diagonal pseudo-Hermiticity for real $(\varrho, w)$,
   block-antidiagonal unitary conjugation $\mathcal{U}^{(2K)} = \mathcal{I}^{(K)} \oplus
   \mathcal{I}^{(K)}$ with explicit inter-block seam correction (`Proposition 2`, ),
   and formal statements of `Conjecture 1` and `Conjecture 2`.
2. **Exact $\varrho = 0$ Chebyshev eigenvector ansatz (`Section 5.1`,
   `Eqs. \ref{mytoy}, \ref{former}, \ref{secueq}`)**: explicit construction of the ansatz vector
   $\psi_{k+1} = (\alpha + i\beta)U_k(x)$, $\psi_{N-k} = (\alpha - i\beta)U_k(x)$ with
   $F = -2x$, $\alpha = \cos\tau$, $\beta = \sin\tau$, $w = \sin(2\tau)$, and proof that it solves
   $(H^{(2J+2)}(w) - F I)\psi = 0$ whenever $U_{J+1}(x) = (\cos^2\tau - \sin^2\tau) U_J(x)$.

## Main declarations

* `twoParamDiag`, `twoParamHam`, `twoParamHam_def`, `isPTSymmetric_twoParamHam`,
  `twoParamHam_isPseudoHermitianWith`.
* `blockAntiDiagUnit`, `blockAntiDiagUnit_mul_self`, `blockAntiDiagUnit_isHermitian`,
  `blockAntiDiagUnit_isUnitary`, `seamCorrection`, `blockAntiDiagUnit_conj_twoParamHam`,
  `not_isSimilar_twoParamHam_two_swap`.
* `Conjecture1`, `conjecture1_def`, `Conjecture2`, `conjecture2_def`.
* `centralToyHam`, `centralToyHam_def`, `chebyshevAnsatzVec`,
  `centralToyHam_sub_mulVec_chebyshevAnsatzVec`.

## Source correspondence

* `parlme.tex` (`arXiv:2202.02554v1`):
  * Eq.  (Section 4): `twoParamDiag`, `twoParamHam`, `isPTSymmetric_twoParamHam`,
    `twoParamHam_isPseudoHermitianWith`.
  * Conjecture  (Section 4.1): `Conjecture1`, `conjecture1_def`.
  * Conjecture  (Section 4.2): `Conjecture2`, `conjecture2_def`.
  * Proposition  (Section 4.2): `blockAntiDiagUnit`, `blockAntiDiagUnit_mul_self`,
    `blockAntiDiagUnit_isUnitary`, `seamCorrection`, `blockAntiDiagUnit_conj_twoParamHam`,
    `not_isSimilar_twoParamHam_two_swap`.
  * Eqs. , ,  (Section 5.1): `centralToyHam`,
    `chebyshevAnsatzVec`, `centralToyHam_sub_mulVec_chebyshevAnsatzVec`.

## Formalization Notes

* Proof of Proposition 2 (, `parlme.tex` lines 1705–1714): states that
  $\mathcal{U}^{(2K)} = \mathcal{I}^{(K)} \oplus \mathcal{I}^{(K)}$ conjugates
  $H^{(2K)}(\varrho, w)$ into $H^{(2K)}(w, \varrho)$ (and prints
  $\mathcal{I}^{(K)}_{i,j} = \delta_{i, K+1-i}$ instead of $\delta_{i, K+1-j}$). While
  $\mathcal{U}^{(2K)}$ swaps the diagonal entries to those of $H^{(2K)}(w, \varrho)$ and
  preserves intra-block off-diagonal entries, it moves the inter-block coupling $-1$ from
  $(K-1, K)/(K, K-1)$ to $(0, 2K-1)/(2K-1, 0)$ (`blockAntiDiagUnit_conj_twoParamHam`), so
  $H^{(2K)}(\varrho, w)$ and $H^{(2K)}(w, \varrho)$ are not similar for general $(\varrho, w)$
  (`not_isSimilar_twoParamHam_two_swap`).
-/

@[expose] public section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2202_02554

/-! ### Part 1: Two-Parameter $2K \times 2K$ Hamiltonian and Block-Antidiagonal Symmetry -/

/-- Diagonal potential vector $v \in \mathbb{C}^{2K}$ of the two-parameter Hamiltonian
$H^{(2K)}(\varrho, w)$ (`Eq. \ref{latti}`), placing $-i\varrho, -iw, iw, i\varrho$ at indices
$0, K-1, K, 2K-1$ and $0$ elsewhere. -/
def twoParamDiag (K : ℕ) (ρ w : ℂ) (i : Fin (2 * K)) : ℂ :=
  (if i.1 = 0 then -Complex.I * ρ else 0) +
    (if i.1 + 1 = K then -Complex.I * w else 0) +
    (if i.1 = K then Complex.I * w else 0) +
    (if i.1 + 1 = 2 * K then Complex.I * ρ else 0)

/-- Definitional expansion of `twoParamDiag`. -/
theorem twoParamDiag_def (K : ℕ) (ρ w : ℂ) (i : Fin (2 * K)) :
    twoParamDiag K ρ w i =
      (if i.1 = 0 then -Complex.I * ρ else 0) +
        (if i.1 + 1 = K then -Complex.I * w else 0) +
        (if i.1 = K then Complex.I * w else 0) +
        (if i.1 + 1 = 2 * K then Complex.I * ρ else 0) :=
  rfl

/-- The two-parameter $2K \times 2K$ tridiagonal Hamiltonian $H^{(2K)}(\varrho, w)$
(`Eq. \ref{latti}`) with remote coupling $\varrho$ and central coupling $w$. -/
def twoParamHam (K : ℕ) (ρ w : ℂ) : Matrix (Fin (2 * K)) (Fin (2 * K)) ℂ :=
  tridiagHam (twoParamDiag K ρ w)

/-- Definitional expansion of `twoParamHam`. -/
theorem twoParamHam_def (K : ℕ) (ρ w : ℂ) :
    twoParamHam K ρ w = tridiagHam (twoParamDiag K ρ w) :=
  rfl

@[simp]
theorem twoParamDiag_zero_of_two_le {K : ℕ} (hK : 2 ≤ K) (ρ w : ℂ) :
    twoParamDiag K ρ w ⟨0, by omega⟩ = -Complex.I * ρ := by
  simp only [twoParamDiag]
  split_ifs <;> first | omega | ring

@[simp]
theorem twoParamDiag_pred_of_two_le {K : ℕ} (hK : 2 ≤ K) (ρ w : ℂ) :
    twoParamDiag K ρ w ⟨K - 1, by omega⟩ = -Complex.I * w := by
  simp only [twoParamDiag]
  split_ifs <;> first | omega | ring

@[simp]
theorem twoParamDiag_mid_of_two_le {K : ℕ} (hK : 2 ≤ K) (ρ w : ℂ) :
    twoParamDiag K ρ w ⟨K, by omega⟩ = Complex.I * w := by
  simp only [twoParamDiag]
  split_ifs <;> first | omega | ring

@[simp]
theorem twoParamDiag_last_of_two_le {K : ℕ} (hK : 2 ≤ K) (ρ w : ℂ) :
    twoParamDiag K ρ w ⟨2 * K - 1, by omega⟩ = Complex.I * ρ := by
  simp only [twoParamDiag]
  split_ifs <;> first | omega | ring

/-- For real couplings $\varrho, w \in \mathbb{R}$, `twoParamHam K ρ w` is $\mathcal{PT}$-symmetric.
-/
theorem isPTSymmetric_twoParamHam (K : ℕ) (ρ w : ℝ) :
    IsPTSymmetric (twoParamHam K ρ w) := by
  rw [twoParamHam_def, isPTSymmetric_tridiagHam_iff]
  intro i
  have hi := i.isLt
  have h1 : (Fin.rev i).1 = 0 ↔ i.1 + 1 = 2 * K := by simp [Fin.val_rev]; omega
  have h2 : (Fin.rev i).1 + 1 = K ↔ i.1 = K := by simp [Fin.val_rev]; omega
  have h3 : (Fin.rev i).1 = K ↔ i.1 + 1 = K := by simp [Fin.val_rev]; omega
  have h4 : (Fin.rev i).1 + 1 = 2 * K ↔ i.1 = 0 := by simp [Fin.val_rev]; omega
  simp only [twoParamDiag, h1, h2, h3, h4]
  split_ifs <;> simp <;> ring

/-- For all real couplings $\varrho, w \in \mathbb{R}$, `twoParamHam K ρ w` is pseudo-Hermitian with
respect to `antiDiagUnit (2 * K)`. -/
theorem twoParamHam_isPseudoHermitianWith (K : ℕ) (ρ w : ℝ) :
    (twoParamHam K ρ w).IsPseudoHermitianWith (antiDiagUnit (2 * K)) :=
  IsPTSymmetric.isPseudoHermitianWith_of_transpose_eq
    (isPTSymmetric_twoParamHam K ρ w) (tridiagHam_transpose _)

/-- The block-diagonal unitary matrix $\mathcal{U}^{(2K)} = \mathcal{I}^{(K)} \oplus
\mathcal{I}^{(K)}$ formed by two $K \times K$ anti-diagonal unit blocks (`Proposition 2`). -/
def blockAntiDiagUnit (K : ℕ) : Matrix (Fin (2 * K)) (Fin (2 * K)) ℂ :=
  Matrix.of fun i j ↦
    if (i.1 < K ∧ j.1 < K ∧ i.1 + j.1 + 1 = K) ∨
        (K ≤ i.1 ∧ K ≤ j.1 ∧ i.1 + j.1 + 1 = 3 * K) then 1 else 0

private def blockRev (K : ℕ) (i : Fin (2 * K)) : Fin (2 * K) :=
  if h : i.1 < K then ⟨K - 1 - i.1, by omega⟩ else ⟨3 * K - 1 - i.1, by have := i.isLt; omega⟩

@[simp]
private lemma val_blockRev (K : ℕ) (i : Fin (2 * K)) :
    (blockRev K i).1 = if i.1 < K then K - 1 - i.1 else 3 * K - 1 - i.1 := by
  dsimp [blockRev]
  split_ifs <;> rfl

private lemma blockRev_blockRev (K : ℕ) (i : Fin (2 * K)) :
    blockRev K (blockRev K i) = i := by
  have hi := i.isLt
  ext
  simp only [val_blockRev]
  split_ifs <;> omega

private lemma blockAntiDiagUnit_apply_iff (K : ℕ) (i j : Fin (2 * K)) :
    ((i.1 < K ∧ j.1 < K ∧ i.1 + j.1 + 1 = K) ∨
      (K ≤ i.1 ∧ K ≤ j.1 ∧ i.1 + j.1 + 1 = 3 * K)) ↔ j = blockRev K i := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.ext_iff, val_blockRev]
  split_ifs <;> omega

private lemma sum_blockAntiDiagUnit_left (K : ℕ) (i : Fin (2 * K)) (f : Fin (2 * K) → ℂ) :
    (∑ k : Fin (2 * K), blockAntiDiagUnit K i k * f k) = f (blockRev K i) := by
  rw [Finset.sum_eq_single (blockRev K i)
    (fun k _ hk ↦ by
      have h0 : ¬ ((i.1 < K ∧ k.1 < K ∧ i.1 + k.1 + 1 = K) ∨
          (K ≤ i.1 ∧ K ≤ k.1 ∧ i.1 + k.1 + 1 = 3 * K)) := by
        rwa [blockAntiDiagUnit_apply_iff]
      simp only [blockAntiDiagUnit, Matrix.of_apply, h0, ↓reduceIte, zero_mul])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  have h1 : (i.1 < K ∧ (blockRev K i).1 < K ∧ i.1 + (blockRev K i).1 + 1 = K) ∨
      (K ≤ i.1 ∧ K ≤ (blockRev K i).1 ∧ i.1 + (blockRev K i).1 + 1 = 3 * K) :=
    (blockAntiDiagUnit_apply_iff K i (blockRev K i)).mpr rfl
  simp only [blockAntiDiagUnit, Matrix.of_apply, h1, ↓reduceIte, one_mul]

@[simp]
theorem blockAntiDiagUnit_mul_self (K : ℕ) :
    blockAntiDiagUnit K * blockAntiDiagUnit K = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_blockAntiDiagUnit_left, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have h1 : ((blockRev K i).1 < K ∧ i.1 < K ∧ (blockRev K i).1 + i.1 + 1 = K) ∨
        (K ≤ (blockRev K i).1 ∧ K ≤ i.1 ∧ (blockRev K i).1 + i.1 + 1 = 3 * K) :=
      (blockAntiDiagUnit_apply_iff K (blockRev K i) i).mpr (blockRev_blockRev K i).symm
    simp only [blockAntiDiagUnit, Matrix.of_apply, h1, ↓reduceIte]
  · have h0 : ¬ (((blockRev K i).1 < K ∧ j.1 < K ∧ (blockRev K i).1 + j.1 + 1 = K) ∨
        (K ≤ (blockRev K i).1 ∧ K ≤ j.1 ∧ (blockRev K i).1 + j.1 + 1 = 3 * K)) := by
      rw [blockAntiDiagUnit_apply_iff, blockRev_blockRev]
      exact Ne.symm hij
    simp only [blockAntiDiagUnit, Matrix.of_apply, hij, h0, ↓reduceIte]

/-- $\mathcal{U}^{(2K)}$ is Hermitian. -/
theorem blockAntiDiagUnit_isHermitian (K : ℕ) :
    (blockAntiDiagUnit K).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, blockAntiDiagUnit, Matrix.of_apply]
  have hcomm : ((j.1 < K ∧ i.1 < K ∧ j.1 + i.1 + 1 = K) ∨
      (K ≤ j.1 ∧ K ≤ i.1 ∧ j.1 + i.1 + 1 = 3 * K)) ↔
      ((i.1 < K ∧ j.1 < K ∧ i.1 + j.1 + 1 = K) ∨
        (K ≤ i.1 ∧ K ≤ j.1 ∧ i.1 + j.1 + 1 = 3 * K)) := by omega
  simp only [hcomm]
  split_ifs <;> simp

/-- $\mathcal{U}^{(2K)}$ belongs to the unitary group $\mathrm{U}(2K)$. -/
theorem blockAntiDiagUnit_isUnitary (K : ℕ) :
    blockAntiDiagUnit K ∈ Matrix.unitaryGroup (Fin (2 * K)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    blockAntiDiagUnit_isHermitian K, blockAntiDiagUnit_mul_self]

/-- Rank-2 seam correction matrix accounting for the displacement of the inter-block coupling $-1$
between $(K-1, K)/(K, K-1)$ and $(0, 2K-1)/(2K-1, 0)$ under conjugation by $\mathcal{U}^{(2K)}$
for $K \ge 2$ (and $0$ for $K \le 1$). -/
def seamCorrection (K : ℕ) : Matrix (Fin (2 * K)) (Fin (2 * K)) ℂ :=
  Matrix.of fun i j ↦
    if 2 ≤ K then
      (if (i.1 + 1 = K ∧ j.1 = K) ∨ (i.1 = K ∧ j.1 + 1 = K) then 1 else 0) -
        (if (i.1 = 0 ∧ j.1 + 1 = 2 * K) ∨ (i.1 + 1 = 2 * K ∧ j.1 = 0) then 1 else 0)
    else 0

private lemma blockAntiDiagUnit_conj_apply (K : ℕ) (M : Matrix (Fin (2 * K)) (Fin (2 * K)) ℂ)
    (i j : Fin (2 * K)) :
    (blockAntiDiagUnit K * M * blockAntiDiagUnit K) i j = M (blockRev K i) (blockRev K j) := by
  rw [Matrix.mul_apply]
  have hrow : (∑ k : Fin (2 * K), (blockAntiDiagUnit K * M) i k * blockAntiDiagUnit K k j) =
      (blockAntiDiagUnit K * M) i (blockRev K j) := by
    have hcomm :
        (∑ k : Fin (2 * K), (blockAntiDiagUnit K * M) i k * blockAntiDiagUnit K k j) =
          ∑ k : Fin (2 * K), blockAntiDiagUnit K j k * (blockAntiDiagUnit K * M) i k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm]
      congr 1
      simp only [blockAntiDiagUnit, Matrix.of_apply]
      split_ifs with h1 h2 <;> first | rfl | exfalso; omega
    rw [hcomm, sum_blockAntiDiagUnit_left]
  rw [hrow, Matrix.mul_apply, sum_blockAntiDiagUnit_left]

/-- Exact conjugation law for $\mathcal{U}^{(2K)}$: it swaps the parameters $(\varrho, w) \mapsto
(w, \varrho)$ on the diagonal and intra-block off-diagonals of $H^{(2K)}(\varrho, w)$, up to the
explicit seam correction `seamCorrection K`. -/
theorem blockAntiDiagUnit_conj_twoParamHam (K : ℕ) (ρ w : ℂ) :
    blockAntiDiagUnit K * twoParamHam K ρ w * blockAntiDiagUnit K =
      twoParamHam K w ρ + seamCorrection K := by
  ext i j
  rw [blockAntiDiagUnit_conj_apply, Matrix.add_apply]
  have hi := i.isLt
  have hj := j.isLt
  have hrev_eq : blockRev K i = blockRev K j ↔ i = j :=
    ⟨fun h ↦ by simpa [blockRev_blockRev] using congrArg (blockRev K) h, congrArg _⟩
  by_cases hij : i = j
  · subst hij
    have h0 : (blockRev K i).1 = 0 ↔ i.1 + 1 = K := by
      simp only [val_blockRev]; split_ifs <;> omega
    have hK1 : (blockRev K i).1 + 1 = K ↔ i.1 = 0 := by
      simp only [val_blockRev]; split_ifs <;> omega
    have hK2 : (blockRev K i).1 = K ↔ i.1 + 1 = 2 * K := by
      simp only [val_blockRev]; split_ifs <;> omega
    have h2K : (blockRev K i).1 + 1 = 2 * K ↔ i.1 = K := by
      simp only [val_blockRev]; split_ifs <;> omega
    simp only [twoParamHam, tridiagHam_apply, seamCorrection, Matrix.of_apply, ↓reduceIte,
      twoParamDiag, h0, hK1, hK2, h2K]
    split_ifs <;> first | omega | ring
  · have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    have hrev_ne : blockRev K i ≠ blockRev K j := fun h ↦ hij (hrev_eq.mp h)
    have hrev_ne' : (blockRev K i).1 ≠ (blockRev K j).1 := Fin.val_ne_of_ne hrev_ne
    simp only [twoParamHam, tridiagHam_apply, seamCorrection, Matrix.of_apply, hij, hrev_ne,
      ↓reduceIte, val_blockRev]
    split_ifs <;> first | omega | ring

/-- Explicit $4 \times 4$ ($K = 2$) witness that $H^{(2K)}(\varrho, w)$ and $H^{(2K)}(w, \varrho)$
are not similar for general $(\varrho, w)$: $H^{(4)}(0, 1)$ has characteristic polynomial
$(F^2 - 1)^2$ whereas $H^{(4)}(1, 0)$ has characteristic polynomial $F^2(F^2 - 1)$. -/
theorem not_isSimilar_twoParamHam_two_swap :
    ¬ Matrix.IsSimilar (twoParamHam 2 0 1) (twoParamHam 2 1 0) := by
  intro hsim
  have hcp := congrArg (fun p : ℂ[X] ↦ p.eval 0) hsim.charpoly_eq
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly] at hcp
  have h01 : (Matrix.scalar (Fin 4) (0 : ℂ) - twoParamHam 2 0 1).det = 1 := by
    rw [Matrix.det_succ_column_zero]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      one_mul, neg_one_mul]
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp [twoParamHam, twoParamDiag, Matrix.scalar_apply, Fin.succAbove]
  have h10 : (Matrix.scalar (Fin 4) (0 : ℂ) - twoParamHam 2 1 0).det = 0 := by
    rw [Matrix.det_succ_column_zero]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      one_mul, neg_one_mul]
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp [twoParamHam, twoParamDiag, Matrix.scalar_apply, Fin.succAbove]
  rw [h01, h10] at hcp
  exact one_ne_zero hcp

/-- **Conjecture 1** (, `arXiv:2202.02554v1` Section 4.1): at $N = 10$ ($K = 5$), for
sufficiently small real $\varrho$, the five $\mathrm{EP2}$ merger curves $w^{(EP2)}_j(\varrho)$
($j = 0, \dots, 4$) of pairwise neighboring levels are strictly decreasing in $\varrho$ with
$w^{(EP2)}_j(0) = 1$, satisfy
$w^{(EP2)}_2(\varrho) \le w^{(EP2)}_1(\varrho) = w^{(EP2)}_3(\varrho) \le w^{(EP2)}_0(\varrho) =
w^{(EP2)}_4(\varrho)$ (strict for $\varrho \neq 0$), and mark the local complexification boundary
$w = w^{(EP2)}_2(\varrho)$ of the physical real-spectrum domain near $w = 1$. -/
def Conjecture1 : Prop :=
  ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ wEP : Fin 5 → ℝ → ℝ,
    (∀ j : Fin 5, wEP j 0 = 1) ∧
    (∀ ρ ∈ Set.Ioo (-δ) δ,
      Polynomial.X ^ 2 ∣ (twoParamHam 5 ρ (wEP 2 ρ)).charpoly ∧
      ∀ j : Fin 5, j ≠ 2 → ∃ u > (0 : ℝ),
        (Polynomial.X ^ 2 - Polynomial.C (u : ℂ)) ^ 2 ∣ (twoParamHam 5 ρ (wEP j ρ)).charpoly) ∧
    (∀ j : Fin 5, StrictAntiOn (wEP j) (Set.Ioo (-δ) δ)) ∧
    (∀ ρ ∈ Set.Ioo (-δ) δ,
      wEP 2 ρ ≤ wEP 1 ρ ∧ wEP 1 ρ = wEP 3 ρ ∧ wEP 3 ρ ≤ wEP 0 ρ ∧ wEP 0 ρ = wEP 4 ρ) ∧
    (∀ ρ ∈ Set.Ioo (-δ) δ, ρ ≠ 0 → wEP 2 ρ < wEP 1 ρ ∧ wEP 3 ρ < wEP 0 ρ) ∧
    (∀ ρ ∈ Set.Ioo (-δ) δ, ∀ w ∈ Set.Ioo (wEP 2 ρ - ε) (wEP 2 ρ),
      ∃ r : Fin 10 → ℝ, StrictMono r ∧
        ∀ k : Fin 10, Polynomial.IsRoot (twoParamHam 5 ρ w).charpoly (r k : ℂ)) ∧
    (∀ ρ ∈ Set.Ioo (-δ) δ, ∀ w ∈ Set.Ioo (wEP 2 ρ) (wEP 2 ρ + ε),
      ¬ ∃ r : Fin 10 → ℝ, Function.Injective r ∧
        ∀ k : Fin 10, Polynomial.IsRoot (twoParamHam 5 ρ w).charpoly (r k : ℂ))

/-- Definitional expansion of `Conjecture1`. -/
theorem conjecture1_def :
    Conjecture1 ↔
      ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ wEP : Fin 5 → ℝ → ℝ,
        (∀ j : Fin 5, wEP j 0 = 1) ∧
        (∀ ρ ∈ Set.Ioo (-δ) δ,
          Polynomial.X ^ 2 ∣ (twoParamHam 5 ρ (wEP 2 ρ)).charpoly ∧
          ∀ j : Fin 5, j ≠ 2 → ∃ u > (0 : ℝ),
            (Polynomial.X ^ 2 - Polynomial.C (u : ℂ)) ^ 2 ∣
              (twoParamHam 5 ρ (wEP j ρ)).charpoly) ∧
        (∀ j : Fin 5, StrictAntiOn (wEP j) (Set.Ioo (-δ) δ)) ∧
        (∀ ρ ∈ Set.Ioo (-δ) δ,
          wEP 2 ρ ≤ wEP 1 ρ ∧ wEP 1 ρ = wEP 3 ρ ∧ wEP 3 ρ ≤ wEP 0 ρ ∧ wEP 0 ρ = wEP 4 ρ) ∧
        (∀ ρ ∈ Set.Ioo (-δ) δ, ρ ≠ 0 → wEP 2 ρ < wEP 1 ρ ∧ wEP 3 ρ < wEP 0 ρ) ∧
        (∀ ρ ∈ Set.Ioo (-δ) δ, ∀ w ∈ Set.Ioo (wEP 2 ρ - ε) (wEP 2 ρ),
          ∃ r : Fin 10 → ℝ, StrictMono r ∧
            ∀ k : Fin 10, Polynomial.IsRoot (twoParamHam 5 ρ w).charpoly (r k : ℂ)) ∧
        (∀ ρ ∈ Set.Ioo (-δ) δ, ∀ w ∈ Set.Ioo (wEP 2 ρ) (wEP 2 ρ + ε),
          ¬ ∃ r : Fin 10 → ℝ, Function.Injective r ∧
            ∀ k : Fin 10, Polynomial.IsRoot (twoParamHam 5 ρ w).charpoly (r k : ℂ)) :=
  Iff.rfl

/-- **Conjecture 2** (, `arXiv:2202.02554v1` Section 4.2): at $N = 10$ ($K = 5$),
near $w = 1$, the five $\mathrm{EP2}$ merger curves $\varrho^{(EP2)}_j(w)$
($j = 0, \dots, 4$) of pairwise neighboring levels are strictly decreasing in $w$ with
$\varrho^{(EP2)}_j(1) = 0$, satisfy
$\varrho^{(EP2)}_2(w) \le \varrho^{(EP2)}_1(w) = \varrho^{(EP2)}_3(w) \le
\varrho^{(EP2)}_0(w) = \varrho^{(EP2)}_4(w)$ (strict for $w \neq 1$), and mark the local
complexification boundary $\varrho = \varrho^{(EP2)}_2(w)$ of the physical real-spectrum
domain near $\varrho = 0$. -/
def Conjecture2 : Prop :=
  ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ ρEP : Fin 5 → ℝ → ℝ,
    (∀ j : Fin 5, ρEP j 1 = 0) ∧
    (∀ w ∈ Set.Ioo (1 - δ) (1 + δ),
      Polynomial.X ^ 2 ∣ (twoParamHam 5 (ρEP 2 w) w).charpoly ∧
      ∀ j : Fin 5, j ≠ 2 → ∃ u > (0 : ℝ),
        (Polynomial.X ^ 2 - Polynomial.C (u : ℂ)) ^ 2 ∣ (twoParamHam 5 (ρEP j w) w).charpoly) ∧
    (∀ j : Fin 5, StrictAntiOn (ρEP j) (Set.Ioo (1 - δ) (1 + δ))) ∧
    (∀ w ∈ Set.Ioo (1 - δ) (1 + δ),
      ρEP 2 w ≤ ρEP 1 w ∧ ρEP 1 w = ρEP 3 w ∧ ρEP 3 w ≤ ρEP 0 w ∧ ρEP 0 w = ρEP 4 w) ∧
    (∀ w ∈ Set.Ioo (1 - δ) (1 + δ), w ≠ 1 → ρEP 2 w < ρEP 1 w ∧ ρEP 3 w < ρEP 0 w) ∧
    (∀ w ∈ Set.Ioo (1 - δ) (1 + δ), ∀ ρ ∈ Set.Ioo (ρEP 2 w - ε) (ρEP 2 w),
      ∃ r : Fin 10 → ℝ, StrictMono r ∧
        ∀ k : Fin 10, Polynomial.IsRoot (twoParamHam 5 ρ w).charpoly (r k : ℂ)) ∧
    (∀ w ∈ Set.Ioo (1 - δ) (1 + δ), ∀ ρ ∈ Set.Ioo (ρEP 2 w) (ρEP 2 w + ε),
      ¬ ∃ r : Fin 10 → ℝ, Function.Injective r ∧
        ∀ k : Fin 10, Polynomial.IsRoot (twoParamHam 5 ρ w).charpoly (r k : ℂ))

/-- Definitional expansion of `Conjecture2`. -/
theorem conjecture2_def :
    Conjecture2 ↔
      ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ ρEP : Fin 5 → ℝ → ℝ,
        (∀ j : Fin 5, ρEP j 1 = 0) ∧
        (∀ w ∈ Set.Ioo (1 - δ) (1 + δ),
          Polynomial.X ^ 2 ∣ (twoParamHam 5 (ρEP 2 w) w).charpoly ∧
          ∀ j : Fin 5, j ≠ 2 → ∃ u > (0 : ℝ),
            (Polynomial.X ^ 2 - Polynomial.C (u : ℂ)) ^ 2 ∣
              (twoParamHam 5 (ρEP j w) w).charpoly) ∧
        (∀ j : Fin 5, StrictAntiOn (ρEP j) (Set.Ioo (1 - δ) (1 + δ))) ∧
        (∀ w ∈ Set.Ioo (1 - δ) (1 + δ),
          ρEP 2 w ≤ ρEP 1 w ∧ ρEP 1 w = ρEP 3 w ∧ ρEP 3 w ≤ ρEP 0 w ∧ ρEP 0 w = ρEP 4 w) ∧
        (∀ w ∈ Set.Ioo (1 - δ) (1 + δ), w ≠ 1 → ρEP 2 w < ρEP 1 w ∧ ρEP 3 w < ρEP 0 w) ∧
        (∀ w ∈ Set.Ioo (1 - δ) (1 + δ), ∀ ρ ∈ Set.Ioo (ρEP 2 w - ε) (ρEP 2 w),
          ∃ r : Fin 10 → ℝ, StrictMono r ∧
            ∀ k : Fin 10, Polynomial.IsRoot (twoParamHam 5 ρ w).charpoly (r k : ℂ)) ∧
        (∀ w ∈ Set.Ioo (1 - δ) (1 + δ), ∀ ρ ∈ Set.Ioo (ρEP 2 w) (ρEP 2 w + ε),
          ¬ ∃ r : Fin 10 → ℝ, Function.Injective r ∧
            ∀ k : Fin 10, Polynomial.IsRoot (twoParamHam 5 ρ w).charpoly (r k : ℂ)) :=
  Iff.rfl

/-! ### Part 2: Exact $\varrho = 0$ Chebyshev Eigenvector Ansatz (`Section 5.1`) -/

/-- The $\varrho = 0$ central-gain-and-loss $(2J + 2) \times (2J + 2)$ Hamiltonian
$H^{(2J+2)}(w) = H^{(2J+2)}(0, w)$ (`Eq. \ref{mytoy}`). -/
def centralToyHam (J : ℕ) (w : ℂ) : Matrix (Fin (2 * J + 2)) (Fin (2 * J + 2)) ℂ :=
  twoParamHam (J + 1) 0 w

/-- Definitional expansion of `centralToyHam`. -/
theorem centralToyHam_def (J : ℕ) (w : ℂ) :
    centralToyHam J w = twoParamHam (J + 1) 0 w :=
  rfl

@[simp]
theorem twoParamDiag_zero_left (J : ℕ) (w : ℂ) (i : Fin (2 * (J + 1))) :
    twoParamDiag (J + 1) 0 w i =
      if i.1 = J then -Complex.I * w else if i.1 = J + 1 then Complex.I * w else 0 := by
  have hi := i.isLt
  simp only [twoParamDiag]
  split_ifs <;> first | omega | ring

/-- Chebyshev eigenvector ansatz (`Section 5.1`) with components
$\psi_{k+1} = (\alpha + i\beta) U_k(x)$ and $\psi_{N-k} = (\alpha - i\beta) U_k(x)$ for
$k = 0, \dots, J$. -/
noncomputable def chebyshevAnsatzVec (J : ℕ) (x α β : ℂ) : Fin (2 * J + 2) → ℂ :=
  fun i ↦
    if i.1 ≤ J then
      (α + Complex.I * β) * (Polynomial.Chebyshev.U ℂ i.1).eval x
    else
      (α - Complex.I * β) * (Polynomial.Chebyshev.U ℂ (2 * J + 1 - i.1)).eval x

private lemma chebyshevU_nat_rec (k : ℕ) (x : ℂ) :
    (Polynomial.Chebyshev.U ℂ (k + 2)).eval x =
      2 * x * (Polynomial.Chebyshev.U ℂ (k + 1)).eval x -
        (Polynomial.Chebyshev.U ℂ k).eval x := by
  have h := congrArg (fun p : ℂ[X] ↦ p.eval x) (Polynomial.Chebyshev.U_add_two ℂ k)
  simp

private lemma tridiagHam_mulVec_apply_general {N : ℕ} (v : Fin N → ℂ) (ψ : Fin N → ℂ)
    (k : Fin N) :
    ((tridiagHam v).mulVec ψ) k =
      v k * ψ k -
        (if hk : 0 < k.1 then ψ ⟨k.1 - 1, by omega⟩ else 0) -
        (if hk : k.1 + 1 < N then ψ ⟨k.1 + 1, hk⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  let S : Finset (Fin N) :=
    {k} ∪ (if hk : 0 < k.1 then {(⟨k.1 - 1, by omega⟩ : Fin N)} else ∅) ∪
      (if hk : k.1 + 1 < N then {(⟨k.1 + 1, hk⟩ : Fin N)} else ∅)
  rw [← Finset.sum_subset (s₁ := S) (s₂ := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  · have hdisj1 : Disjoint ({k} : Finset (Fin N))
        (if hk : 0 < k.1 then {(⟨k.1 - 1, by omega⟩ : Fin N)} else ∅) := by
      split_ifs with hk <;> simp [Fin.ext_iff]; omega
    have hdisj2 : Disjoint
        ({k} ∪ (if hk : 0 < k.1 then {(⟨k.1 - 1, by omega⟩ : Fin N)} else (∅ : Finset (Fin N))))
        (if hk : k.1 + 1 < N then {(⟨k.1 + 1, hk⟩ : Fin N)} else ∅) := by
      split_ifs with hk1 hk2 <;> simp [Fin.ext_iff]; omega
    simp only [S, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton,
      tridiagHam_apply_diag]
    have hleft :
        (∑ j ∈ (if hk : 0 < k.1 then {(⟨k.1 - 1, by omega⟩ : Fin N)} else ∅),
          tridiagHam v k j * ψ j) =
        -(if hk : 0 < k.1 then ψ ⟨k.1 - 1, by omega⟩ else 0) := by
      split_ifs with hk
      · simp only [Finset.sum_singleton]
        rw [tridiagHam_apply_subdiag v (by dsimp; omega)]; ring
      · simp
    have hright :
        (∑ j ∈ (if hk : k.1 + 1 < N then {(⟨k.1 + 1, hk⟩ : Fin N)} else ∅),
          tridiagHam v k j * ψ j) =
        -(if hk : k.1 + 1 < N then ψ ⟨k.1 + 1, hk⟩ else 0) := by
      split_ifs with hk
      · simp only [Finset.sum_singleton]
        rw [tridiagHam_apply_superdiag v rfl]; ring
      · simp
    rw [hleft, hright]; ring
  · intro j _ hjS
    have hdist : k.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ k.1 := by
      simp only [S, Finset.mem_union, Finset.mem_singleton] at hjS
      push Not at hjS
      obtain ⟨⟨hjk, hleft_ne⟩, hright_ne⟩ := hjS
      have h1 : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      have h2 : ¬ (0 < k.1 ∧ j.1 = k.1 - 1) := by
        rintro ⟨hk, h⟩; rw [show j = ⟨k.1 - 1, by omega⟩ from Fin.ext h] at hleft_ne
        simp [hk] at hleft_ne
      have h3 : ¬ (k.1 + 1 < N ∧ j.1 = k.1 + 1) := by
        rintro ⟨hk, h⟩; rw [show j = ⟨k.1 + 1, hk⟩ from Fin.ext h] at hright_ne
        simp [hk] at hright_ne
      have hjlt := j.isLt; omega
    rw [tridiagHam_apply_of_two_le_dist v hdist, zero_mul]

/-- **Constructive Chebyshev eigenvector theorem (`Eqs. \ref{former}--\ref{secueq}`)**: with
$F = -2x$, $\alpha = \cos\tau$, $\beta = \sin\tau$, and $w = \sin(2\tau)$, the first $J$ and last
$J$ components of $(H^{(2J+2)}(w) - F I)\psi$ vanish identically, and the middle two components
vanish whenever the secular equation $U_{J+1}(x) = (\alpha^2 - \beta^2) U_J(x)$ holds. -/
theorem centralToyHam_sub_mulVec_chebyshevAnsatzVec (J : ℕ) (x τ : ℂ)
    (hsec : (Polynomial.Chebyshev.U ℂ (J + 1)).eval x =
      (Complex.cos τ ^ 2 - Complex.sin τ ^ 2) * (Polynomial.Chebyshev.U ℂ J).eval x) :
    (centralToyHam J (Complex.sin (2 * τ)) -
      Matrix.scalar (Fin (2 * J + 2)) (-2 * x)).mulVec
        (chebyshevAnsatzVec J x (Complex.cos τ) (Complex.sin τ)) = 0 := by
  ext i
  rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero,
    Matrix.scalar_apply, Matrix.mulVec_diagonal]
  change ((tridiagHam (twoParamDiag (J + 1) 0 (Complex.sin (2 * τ)))).mulVec
    (chebyshevAnsatzVec J x (Complex.cos τ) (Complex.sin τ))) i =
    (-2 * x) * chebyshevAnsatzVec J x (Complex.cos τ) (Complex.sin τ) i
  rw [tridiagHam_mulVec_apply_general]
  have hi := i.isLt
  have hw : Complex.sin (2 * τ) = 2 * Complex.cos τ * Complex.sin τ := by
    rw [Complex.sin_two_mul]; ring
  have hI2 : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
  have hcs : Complex.cos τ ^ 2 + Complex.sin τ ^ 2 - 1 = 0 := by
    rw [Complex.cos_sq_add_sin_sq]; ring
  by_cases hiJ : i.1 < J
  · simp only [twoParamDiag_zero_left, chebyshevAnsatzVec]
    split_ifs <;> try (exfalso; omega)
    · have hrec := chebyshevU_nat_rec (i.1 - 1) x
      have hu2 : (Polynomial.Chebyshev.U ℂ (↑(i.1 - 1) + 2)).eval x =
          (Polynomial.Chebyshev.U ℂ ↑(i.1 + 1)).eval x :=
        congrArg (fun n : ℤ ↦ (Polynomial.Chebyshev.U ℂ n).eval x) (by omega)
      have hu1 : (Polynomial.Chebyshev.U ℂ (↑(i.1 - 1) + 1)).eval x =
          (Polynomial.Chebyshev.U ℂ ↑i.1).eval x :=
        congrArg (fun n : ℤ ↦ (Polynomial.Chebyshev.U ℂ n).eval x) (by omega)
      rw [hu2, hu1] at hrec
      linear_combination -(Complex.cos τ + Complex.I * Complex.sin τ) * hrec
    · have hi0 : i.1 = 0 := by omega
      simp [hi0]
      ring
  · by_cases hiEqJ : i.1 = J
    · simp only [twoParamDiag_zero_left, chebyshevAnsatzVec]
      split_ifs <;> try (exfalso; omega)
      · have hu_sub : (Polynomial.Chebyshev.U ℂ (2 * ↑J + 1 - ↑(i.1 + 1))).eval x =
            (Polynomial.Chebyshev.U ℂ ↑J).eval x :=
          congrArg (fun n : ℤ ↦ (Polynomial.Chebyshev.U ℂ n).eval x) (by omega)
        rw [hu_sub, hiEqJ]
        have hrec := chebyshevU_nat_rec (J - 1) x
        have hu2 : (Polynomial.Chebyshev.U ℂ (↑(J - 1) + 2)).eval x =
            (Polynomial.Chebyshev.U ℂ (↑J + 1)).eval x :=
          congrArg (fun n : ℤ ↦ (Polynomial.Chebyshev.U ℂ n).eval x) (by omega)
        have hu1 : (Polynomial.Chebyshev.U ℂ (↑(J - 1) + 1)).eval x =
            (Polynomial.Chebyshev.U ℂ ↑J).eval x :=
          congrArg (fun n : ℤ ↦ (Polynomial.Chebyshev.U ℂ n).eval x) (by omega)
        rw [hu2, hu1] at hrec
        linear_combination -(Complex.cos τ + Complex.I * Complex.sin τ) * hrec +
          (Complex.cos τ + Complex.I * Complex.sin τ) * hsec -
          Complex.I * (Complex.cos τ + Complex.I * Complex.sin τ) *
            ((Polynomial.Chebyshev.U ℂ J).eval x) * hw +
          (Complex.cos τ - Complex.I * Complex.sin τ) *
            ((Polynomial.Chebyshev.U ℂ J).eval x) * hcs -
          2 * Complex.cos τ * Complex.sin τ ^ 2 *
            ((Polynomial.Chebyshev.U ℂ J).eval x) * hI2
      · have hJ0 : J = 0 := by omega
        have hi0 : i.1 = 0 := by omega
        subst hJ0
        simp [hi0] at hsec ⊢
        linear_combination (Complex.cos τ + Complex.I * Complex.sin τ) * hsec -
          Complex.I * (Complex.cos τ + Complex.I * Complex.sin τ) * hw +
          (Complex.cos τ - Complex.I * Complex.sin τ) * hcs -
          2 * Complex.cos τ * Complex.sin τ ^ 2 * hI2
    · by_cases hiEqJ1 : i.1 = J + 1
      · simp only [twoParamDiag_zero_left, chebyshevAnsatzVec]
        split_ifs <;> try (exfalso; omega)
        · have hu_s0 : (Polynomial.Chebyshev.U ℂ (2 * ↑J + 1 - ↑i.1)).eval x =
              (Polynomial.Chebyshev.U ℂ ↑J).eval x :=
            congrArg (fun n : ℤ ↦ (Polynomial.Chebyshev.U ℂ n).eval x) (by omega)
          have hu_s1 : (Polynomial.Chebyshev.U ℂ (2 * ↑J + 1 - ↑(i.1 + 1))).eval x =
              (Polynomial.Chebyshev.U ℂ ↑(J - 1)).eval x :=
            congrArg (fun n : ℤ ↦ (Polynomial.Chebyshev.U ℂ n).eval x) (by omega)
          have hu_s2 : (Polynomial.Chebyshev.U ℂ ↑(i.1 - 1)).eval x =
              (Polynomial.Chebyshev.U ℂ ↑J).eval x :=
            congrArg (fun n : ℤ ↦ (Polynomial.Chebyshev.U ℂ n).eval x) (by omega)
          rw [hu_s0, hu_s1, hu_s2]
          have hrec := chebyshevU_nat_rec (J - 1) x
          have hu2 : (Polynomial.Chebyshev.U ℂ (↑(J - 1) + 2)).eval x =
              (Polynomial.Chebyshev.U ℂ (↑J + 1)).eval x :=
            congrArg (fun n : ℤ ↦ (Polynomial.Chebyshev.U ℂ n).eval x) (by omega)
          have hu1 : (Polynomial.Chebyshev.U ℂ (↑(J - 1) + 1)).eval x =
              (Polynomial.Chebyshev.U ℂ ↑J).eval x :=
            congrArg (fun n : ℤ ↦ (Polynomial.Chebyshev.U ℂ n).eval x) (by omega)
          rw [hu2, hu1] at hrec
          linear_combination -(Complex.cos τ - Complex.I * Complex.sin τ) * hrec +
            (Complex.cos τ - Complex.I * Complex.sin τ) * hsec +
            Complex.I * (Complex.cos τ - Complex.I * Complex.sin τ) *
              ((Polynomial.Chebyshev.U ℂ J).eval x) * hw +
            (Complex.cos τ + Complex.I * Complex.sin τ) *
              ((Polynomial.Chebyshev.U ℂ J).eval x) * hcs -
            2 * Complex.cos τ * Complex.sin τ ^ 2 *
              ((Polynomial.Chebyshev.U ℂ J).eval x) * hI2
        · have hJ0 : J = 0 := by omega
          have hi1 : i.1 = 1 := by omega
          subst hJ0
          simp [hi1] at hsec ⊢
          linear_combination (Complex.cos τ - Complex.I * Complex.sin τ) * hsec +
            Complex.I * (Complex.cos τ - Complex.I * Complex.sin τ) * hw +
            (Complex.cos τ + Complex.I * Complex.sin τ) * hcs -
            2 * Complex.cos τ * Complex.sin τ ^ 2 * hI2
      · simp only [twoParamDiag_zero_left, chebyshevAnsatzVec]
        split_ifs <;> try (exfalso; omega)
        · set k := 2 * J + 1 - (i.1 + 1)
          have hu0 : (Polynomial.Chebyshev.U ℂ (2 * ↑J + 1 - ↑(i.1 + 1))).eval x =
              (Polynomial.Chebyshev.U ℂ ↑k).eval x :=
            congrArg (fun n : ℤ ↦ (Polynomial.Chebyshev.U ℂ n).eval x) (by omega)
          have hu1 : (Polynomial.Chebyshev.U ℂ (2 * ↑J + 1 - ↑i.1)).eval x =
              (Polynomial.Chebyshev.U ℂ (↑k + 1)).eval x :=
            congrArg (fun n : ℤ ↦ (Polynomial.Chebyshev.U ℂ n).eval x) (by omega)
          have hu2 : (Polynomial.Chebyshev.U ℂ (2 * ↑J + 1 - ↑(i.1 - 1))).eval x =
              (Polynomial.Chebyshev.U ℂ (↑k + 2)).eval x :=
            congrArg (fun n : ℤ ↦ (Polynomial.Chebyshev.U ℂ n).eval x) (by omega)
          rw [hu0, hu1, hu2]
          have hrec := chebyshevU_nat_rec k x
          linear_combination -(Complex.cos τ - Complex.I * Complex.sin τ) * hrec
        · have hiLast : i.1 = 2 * J + 1 := by omega
          have hu1 : (Polynomial.Chebyshev.U ℂ (2 * ↑J + 1 - ↑i.1)).eval x =
              (Polynomial.Chebyshev.U ℂ 0).eval x :=
            congrArg (fun n : ℤ ↦ (Polynomial.Chebyshev.U ℂ n).eval x) (by omega)
          have hu2 : (Polynomial.Chebyshev.U ℂ (2 * ↑J + 1 - ↑(i.1 - 1))).eval x =
              (Polynomial.Chebyshev.U ℂ 1).eval x :=
            congrArg (fun n : ℤ ↦ (Polynomial.Chebyshev.U ℂ n).eval x) (by omega)
          rw [hu1, hu2]
          simp
          ring

end Papers.arxiv_2202_02554
