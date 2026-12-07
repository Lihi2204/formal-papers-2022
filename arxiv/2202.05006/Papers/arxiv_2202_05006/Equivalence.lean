module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hörnedal, Nicoletta Carabba,
   Apollonas S. Matsoukas-Roubeas, Adolfo del Campo, "Ultimate Speed Limits to the Growth of
   Operator Complexity", arXiv:2202.05006 (v2), https://arxiv.org/abs/2202.05006, DOI:
   https://doi.org/10.1038/s42005-022-00985-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2202_05006.ComplexityAlgebra
public import Papers.arxiv_2202_05006.DispersionBound
public import Papers.arxiv_2202_05006.KrylovDefs
public import Papers.arxiv_2202_05006.KrylovInfDefs

import PaperLib.LinearAlgebra.QuantumInformation.RobertsonSchrodinger
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Equivalence of Dispersion-Bound Saturation and Closed Complexity Algebra

Formalization of Supplementary Note 2 (`KCbound.tex:803–939`) of *Ultimate Speed Limits to the
Growth of Operator Complexity* (`arXiv:2202.05006v2`):
1. Iterated adjoint action $\mathbb{L}^k(A) = \mathrm{ad}_{\mathcal{L}}^k(A)$ (`adPow`, `adKFin`),
   explicit formulas for $k = 1, 2, 3$ (repairing the sign of $(\mathbb{L}^3)_{n+1, n}$ in
   `KCbound.tex:815`), and band-width vanishing for $|i - j| > n + 1$ in $\mathbb{L}^{n+3}$.
2. The discrete sequence $g(m) = f(m) - f(m+1)$ (`gSeq`), the recurrence $L(n, m)$ (`LRec`)
   matching matrix entries $(\mathbb{L}^{n+4})_{n+m+2, m}$, its closed binomial formula (on the
   sharp domain $n + m + 3 \le D$, repairing `KCbound.tex:824`), Corollary 1, Proposition 2 under
   strict nondegeneracy (repairing `KCbound.tex:863`), Proposition 1 (`prop1_fin`) via collinearity
   and higher derivatives of back-evolved $\mathcal{K}$, finite-dimensional necessity
   (`prop_nec_fin`), and the infinite-dimensional `prop2` + $g = 0$ bridge
   (`isQuadraticLanczos_of_LRec_zero_inf`).
3. Sufficiency and equivalence: Lemma 2 (`lemma_2_even`, repaired for $n \ge 1$, `lemma_2_odd`,
   and `lemma_2_alpha_zero`), exact back-evolved formula `backEvolved_closed_fin` (repairing Eqs.
   921 and 928), Proposition `prop suff` (`prop_suff_fin`), the 3-way equivalence theorem
   (`equivalence_theorem_fin`), and Remarks 1–2 (`KCbound.tex:934–939`).

The infinite-dimensional counterparts (`prop1_inf`, `prop_nec_inf`, `lemma_2_even_inf`,
`lemma_2_odd_inf`, `lemma_2_alpha_zero_inf`, and `equivalence_theorem_inf`) are formalized in
`EquivalenceInf.lean`.
-/

noncomputable section

open scoped ComplexConjugate InnerProductSpace
open QuantumInformation

namespace Papers.arxiv_2202_05006

public section

/-! ### 1. Iterated Adjoint Action $\mathbb{L}^k(A) = \mathrm{ad}_{\mathcal{L}}^k(A)$ -/

/-- Iterated ring commutator $\mathrm{ad}_L^k(A)$ defined recursively by $\mathrm{ad}_L^0(A) = A$
and $\mathrm{ad}_L^{k+1}(A) = [L, \mathrm{ad}_L^k(A)] = L\,\mathrm{ad}_L^k(A) -
\mathrm{ad}_L^k(A)\,L$. -/
def adPow {V : Type*} [Ring V] (L : V) : ℕ → V → V
  | 0, A => A
  | k + 1, A => L * adPow L k A - adPow L k A * L

@[simp]
lemma adPow_zero {V : Type*} [Ring V] (L A : V) : adPow L 0 A = A := by
  conv_lhs => unfold adPow

@[simp]
lemma adPow_succ {V : Type*} [Ring V] (L : V) (k : ℕ) (A : V) :
    adPow L (k + 1) A = L * adPow L k A - adPow L k A * L := by
  conv_lhs => unfold adPow

private lemma adPow_succ_linearMap {H : Type*} [AddCommGroup H] [Module ℂ H]
    (L T : H →ₗ[ℂ] H) (k : ℕ) :
    adPow L (k + 1) T = QuantumInformation.commutatorOp L (adPow L k T) := by
  rw [adPow_succ]
  ext x
  simp [QuantumInformation.commutatorOp_apply, mul_apply_eq_comp]

/-- Iterated Liouvillian adjoint $\mathbb{L}^k(\mathcal{K}) = \mathrm{ad}_{\mathcal{L}}^k
(\mathcal{K})$ on `KrylovSpaceFin D` (`KCbound.tex:811`). -/
def adKFin (D : ℕ) (b : ℕ → ℝ) (k : ℕ) : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D :=
  adPow (liouvillianFin D b) k (complexityOpFin D)

lemma adKFin_def (D : ℕ) (b : ℕ → ℝ) (k : ℕ) :
    adKFin D b k = adPow (liouvillianFin D b) k (complexityOpFin D) := by
  unfold adKFin
  rfl

@[simp]
lemma adKFin_zero (D : ℕ) (b : ℕ → ℝ) : adKFin D b 0 = complexityOpFin D := by
  rw [adKFin_def, adPow_zero]

lemma adKFin_succ (D : ℕ) (b : ℕ → ℝ) (k : ℕ) :
    adKFin D b (k + 1) = QuantumInformation.commutatorOp (liouvillianFin D b) (adKFin D b k) := by
  rw [adKFin_def, adKFin_def, adPow_succ_linearMap]

/-- $\mathbb{L}^1(\mathcal{K}) = [\mathcal{L}, \mathcal{K}] = -\mathcal{B}$
(`KCbound.tex:815`). -/
theorem adKFin_one_eq_neg_conjugateOpFin (D : ℕ) (b : ℕ → ℝ) :
    adKFin D b 1 = -conjugateOpFin D b := by
  rw [adKFin_succ, adKFin_zero, QuantumInformation.commutatorOp_skew,
    commutatorOp_complexityOpFin_liouvillianFin]

/-- $\mathbb{L}^2(\mathcal{K}) = [\mathcal{L}, -\mathcal{B}] = -\tilde{\mathcal{K}}$
(`KCbound.tex:815`). -/
theorem adKFin_two_eq_neg_tildeKFin (D : ℕ) (b : ℕ → ℝ) :
    adKFin D b 2 = -tildeKFin D b := by
  rw [adKFin_succ, adKFin_one_eq_neg_conjugateOpFin,
    QuantumInformation.commutatorOp_neg_right, tildeKFin_def]

/-- $\mathbb{L}^3(\mathcal{K}) = -[\mathcal{L}, \tilde{\mathcal{K}}]$. -/
theorem adKFin_three_eq_neg_commutator (D : ℕ) (b : ℕ → ℝ) :
    adKFin D b 3 = -QuantumInformation.commutatorOp (liouvillianFin D b) (tildeKFin D b) := by
  rw [adKFin_succ, adKFin_two_eq_neg_tildeKFin, QuantumInformation.commutatorOp_neg_right]

/-- Action of $\mathbb{L}^3(\mathcal{K})$ on Krylov basis kets (with the repaired `+` sign on the
subdiagonal term, `KCbound.tex:815`). -/
theorem adKFin_three_ketFin {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b) (n : Fin D) :
    adKFin D b 3 (ketFin D n) =
      (if h : (n : ℕ) + 1 < D then
        ((2 * b ((n : ℕ) + 1) * lanczosSecondDiff b n : ℝ) : ℂ) • ketFin D ⟨n + 1, h⟩
      else 0) +
      (if h : 0 < (n : ℕ) then
        ((-2 * b n * lanczosSecondDiff b ((n : ℕ) - 1) : ℝ) : ℂ) •
          ketFin D ⟨(n : ℕ) - 1, by omega⟩ else 0) := by
  rw [adKFin_three_eq_neg_commutator, LinearMap.neg_apply,
    commutator_liouvillian_tildeK_ketFin hb n, neg_add]
  congr 1
  · split_ifs with h1
    · rw [← neg_smul]; congr 1; push_cast; ring
    · simp
  · split_ifs with h0
    · rw [← neg_smul]; congr 1; push_cast; ring
    · simp

/-- Repaired subdiagonal matrix element of $\mathbb{L}^3(\mathcal{K})$ (`KCbound.tex:815`):
$\langle \mathcal{O}_{n+1} | \mathbb{L}^3(\mathcal{K}) | \mathcal{O}_n \rangle =
+2 b_{n+1} f(n)$. -/
theorem adKFin_three_inner {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b)
    {n : ℕ} (hn1 : n + 1 < D) :
    ⟪ketFin D ⟨n + 1, hn1⟩, adKFin D b 3 (ketFin D ⟨n, by omega⟩)⟫_ℂ =
      ((2 * b (n + 1) * lanczosSecondDiff b n : ℝ) : ℂ) := by
  rw [adKFin_three_ketFin hb ⟨n, by omega⟩, inner_add_right]
  have h1 : (if h : n + 1 < D then
        ((2 * b (n + 1) * lanczosSecondDiff b n : ℝ) : ℂ) • ketFin D ⟨n + 1, h⟩
      else 0) =
      ((2 * b (n + 1) * lanczosSecondDiff b n : ℝ) : ℂ) • ketFin D ⟨n + 1, hn1⟩ :=
    dite_eq_left hn1
  have h2 : ⟪ketFin D ⟨n + 1, hn1⟩, if h : 0 < n then
        ((-2 * b n * lanczosSecondDiff b (n - 1) : ℝ) : ℂ) •
          ketFin D ⟨n - 1, by omega⟩ else 0⟫_ℂ = 0 := by
    split_ifs with h0
    · rw [inner_smul_right, inner_ketFin, ite_eq_right_iff.mpr (by simp [Fin.ext_iff]; omega),
        mul_zero]
    · exact inner_zero_right _
  dsimp only at h1 h2 ⊢
  rw [h1, h2, add_zero, inner_smul_right, inner_ketFin, ite_eq_left rfl, mul_one]

/-- Repaired superdiagonal matrix element of $\mathbb{L}^3(\mathcal{K})$ (`KCbound.tex:815`):
$\langle \mathcal{O}_n | \mathbb{L}^3(\mathcal{K}) | \mathcal{O}_{n+1} \rangle =
-2 b_{n+1} f(n)$. -/
theorem adKFin_three_inner_super {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b)
    {n : ℕ} (hn1 : n + 1 < D) :
    ⟪ketFin D ⟨n, by omega⟩, adKFin D b 3 (ketFin D ⟨n + 1, hn1⟩)⟫_ℂ =
      -((2 * b (n + 1) * lanczosSecondDiff b n : ℝ) : ℂ) := by
  rw [adKFin_three_ketFin hb ⟨n + 1, hn1⟩, inner_add_right]
  have h1 : ⟪ketFin D ⟨n, by omega⟩, if h : n + 1 + 1 < D then
        ((2 * b (n + 1 + 1) * lanczosSecondDiff b (n + 1) : ℝ) : ℂ) •
          ketFin D ⟨n + 1 + 1, h⟩ else 0⟫_ℂ = 0 := by
    split_ifs with h
    · rw [inner_smul_right, inner_ketFin, ite_eq_right_iff.mpr (by simp [Fin.ext_iff]; omega),
        mul_zero]
    · exact inner_zero_right _
  have h2 : (if h : 0 < n + 1 then
        ((-2 * b (n + 1) * lanczosSecondDiff b (n + 1 - 1) : ℝ) : ℂ) •
          ketFin D ⟨n + 1 - 1, by omega⟩ else 0) =
      ((-2 * b (n + 1) * lanczosSecondDiff b n : ℝ) : ℂ) • ketFin D ⟨n, by omega⟩ := by
    rw [dite_eq_left (Nat.zero_lt_succ n)]; rfl
  dsimp only at h1 h2 ⊢
  rw [h1, h2, zero_add, inner_smul_right, inner_ketFin, ite_eq_left rfl, mul_one]
  push_cast; ring

/-- Diagonal matrix elements of $\mathbb{L}^3(\mathcal{K})$ vanish (`KCbound.tex:815`). -/
theorem adKFin_three_inner_diag {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b)
    (i : Fin D) :
    ⟪ketFin D i, adKFin D b 3 (ketFin D i)⟫_ℂ = 0 := by
  rw [adKFin_three_ketFin hb i, inner_add_right]
  have h1 : ⟪ketFin D i, if h : (i : ℕ) + 1 < D then
        ((2 * b ((i : ℕ) + 1) * lanczosSecondDiff b i : ℝ) : ℂ) • ketFin D ⟨i + 1, h⟩
      else 0⟫_ℂ = 0 := by
    split_ifs with h
    · rw [inner_smul_right, inner_ketFin, ite_eq_right_iff.mpr (by simp [Fin.ext_iff]),
        mul_zero]
    · exact inner_zero_right _
  have h2 : ⟪ketFin D i, if h : 0 < (i : ℕ) then
        ((-2 * b i * lanczosSecondDiff b ((i : ℕ) - 1) : ℝ) : ℂ) •
          ketFin D ⟨(i : ℕ) - 1, by omega⟩ else 0⟫_ℂ = 0 := by
    split_ifs with h
    · rw [inner_smul_right, inner_ketFin, ite_eq_right_iff.mpr (by simp [Fin.ext_iff]; omega),
        mul_zero]
    · exact inner_zero_right _
  rw [h1, h2, add_zero]

private lemma inner_commutator_liouvillian_ketFin (D : ℕ) (b : ℕ → ℝ)
    (T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D) (i j : Fin D) :
    ⟪ketFin D i, QuantumInformation.commutatorOp (liouvillianFin D b) T (ketFin D j)⟫_ℂ =
      ((if h : (i : ℕ) + 1 < D then
          (b ((i : ℕ) + 1) : ℂ) * ⟪ketFin D ⟨(i : ℕ) + 1, h⟩, T (ketFin D j)⟫_ℂ else 0) +
        (if h : 0 < (i : ℕ) then
          (b i : ℂ) * ⟪ketFin D ⟨(i : ℕ) - 1, by omega⟩, T (ketFin D j)⟫_ℂ else 0)) -
      ((if h : (j : ℕ) + 1 < D then
          (b ((j : ℕ) + 1) : ℂ) * ⟪ketFin D i, T (ketFin D ⟨(j : ℕ) + 1, h⟩)⟫_ℂ else 0) +
        (if h : 0 < (j : ℕ) then
          (b j : ℂ) * ⟪ketFin D i, T (ketFin D ⟨(j : ℕ) - 1, by omega⟩)⟫_ℂ else 0)) := by
  rw [QuantumInformation.commutatorOp_apply, inner_sub_right,
    ← isSymmetric_liouvillianFin D b (ketFin D i) (T (ketFin D j)), liouvillianFin_ketFin,
    liouvillianFin_ketFin]
  congr 1
  · rw [inner_add_left]; congr 1
    · split_ifs with h
      · rw [inner_smul_left, Complex.conj_ofReal]
      · exact inner_zero_left _
    · split_ifs with h
      · rw [inner_smul_left, Complex.conj_ofReal]
      · exact inner_zero_left _
  · rw [map_add, inner_add_right]; congr 1
    · split_ifs with h
      · rw [map_smul, inner_smul_right]
      · simp
    · split_ifs with h
      · rw [map_smul, inner_smul_right]
      · simp

private lemma int_abs_sub_succ_lt {m a b : ℤ} (h : m + 2 < |a - b|) :
    m + 1 < |(a + 1) - b| ∧ m + 1 < |(a - 1) - b| ∧
      m + 1 < |a - (b + 1)| ∧ m + 1 < |a - (b - 1)| := by
  rcases lt_abs.mp h with hlt | hlt
  · refine ⟨lt_abs.mpr (Or.inl (by omega)), lt_abs.mpr (Or.inl (by omega)),
      lt_abs.mpr (Or.inl (by omega)), lt_abs.mpr (Or.inl (by omega))⟩
  · refine ⟨lt_abs.mpr (Or.inr (by omega)), lt_abs.mpr (Or.inr (by omega)),
      lt_abs.mpr (Or.inr (by omega)), lt_abs.mpr (Or.inr (by omega))⟩

/-- Band-width bound (`KCbound.tex:815`): matrix entries of $\mathbb{L}^{n+3}(\mathcal{K})$
vanish whenever $|i - j| > n + 1$. -/
theorem adKFin_band_zero {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b) :
    ∀ (n : ℕ) (i j : Fin D), ((n : ℤ) + 1) < |(i : ℤ) - (j : ℤ)| →
      ⟪ketFin D i, adKFin D b (n + 3) (ketFin D j)⟫_ℂ = 0 := by
  intro n
  induction n with
  | zero =>
    intro i j hij
    have hij' := lt_abs.mp (by simpa using hij)
    rw [zero_add, adKFin_three_ketFin hb j, inner_add_right]
    have h1 : ⟪ketFin D i, if h : (j : ℕ) + 1 < D then
          ((2 * b ((j : ℕ) + 1) * lanczosSecondDiff b j : ℝ) : ℂ) • ketFin D ⟨j + 1, h⟩
        else 0⟫_ℂ = 0 := by
      split_ifs with h
      · rw [inner_smul_right, inner_ketFin, ite_eq_right_iff.mpr (by
            intro heq; simp only [Fin.ext_iff] at heq
            rcases hij' with hlt | hlt <;> omega), mul_zero]
      · exact inner_zero_right _
    have h2 : ⟪ketFin D i, if h : 0 < (j : ℕ) then
          ((-2 * b j * lanczosSecondDiff b ((j : ℕ) - 1) : ℝ) : ℂ) •
            ketFin D ⟨(j : ℕ) - 1, by omega⟩ else 0⟫_ℂ = 0 := by
      split_ifs with h
      · rw [inner_smul_right, inner_ketFin, ite_eq_right_iff.mpr (by
            intro heq; simp only [Fin.ext_iff] at heq
            rcases hij' with hlt | hlt <;> omega), mul_zero]
      · exact inner_zero_right _
    rw [h1, h2, add_zero]
  | succ m ih =>
    intro i j hij
    have hstep := int_abs_sub_succ_lt (m := (m : ℤ)) (by push_cast at hij; rwa [add_assoc] at hij)
    rw [show m + 1 + 3 = (m + 3) + 1 by omega, adKFin_succ,
      inner_commutator_liouvillian_ketFin]
    have h1 : (if h : (i : ℕ) + 1 < D then
        (b ((i : ℕ) + 1) : ℂ) * ⟪ketFin D ⟨(i : ℕ) + 1, h⟩, adKFin D b (m + 3) (ketFin D j)⟫_ℂ
        else 0) = 0 := by
      split_ifs with h
      · have hij' : ((m : ℤ) + 1) < |((⟨(i : ℕ) + 1, h⟩ : Fin D) : ℤ) - (j : ℤ)| := by
          change ((m : ℤ) + 1) < |(((i : ℕ) + 1 : ℕ) : ℤ) - (j : ℤ)|
          push_cast; exact hstep.1
        rw [ih ⟨(i : ℕ) + 1, h⟩ j hij', mul_zero]
      · rfl
    have h2 : (if h : 0 < (i : ℕ) then
        (b i : ℂ) * ⟪ketFin D ⟨(i : ℕ) - 1, by omega⟩, adKFin D b (m + 3) (ketFin D j)⟫_ℂ
        else 0) = 0 := by
      split_ifs with h
      · have hij' : ((m : ℤ) + 1) < |((⟨(i : ℕ) - 1, by omega⟩ : Fin D) : ℤ) - (j : ℤ)| := by
          change ((m : ℤ) + 1) < |(((i : ℕ) - 1 : ℕ) : ℤ) - (j : ℤ)|
          rw [Nat.cast_sub h]; push_cast; exact hstep.2.1
        rw [ih ⟨(i : ℕ) - 1, by omega⟩ j hij', mul_zero]
      · rfl
    have h3 : (if h : (j : ℕ) + 1 < D then
        (b ((j : ℕ) + 1) : ℂ) * ⟪ketFin D i, adKFin D b (m + 3) (ketFin D ⟨(j : ℕ) + 1, h⟩)⟫_ℂ
        else 0) = 0 := by
      split_ifs with h
      · have hij' : ((m : ℤ) + 1) < |(i : ℤ) - ((⟨(j : ℕ) + 1, h⟩ : Fin D) : ℤ)| := by
          change ((m : ℤ) + 1) < |(i : ℤ) - (((j : ℕ) + 1 : ℕ) : ℤ)|
          push_cast; exact hstep.2.2.1
        rw [ih i ⟨(j : ℕ) + 1, h⟩ hij', mul_zero]
      · rfl
    have h4 : (if h : 0 < (j : ℕ) then
        (b j : ℂ) * ⟪ketFin D i, adKFin D b (m + 3) (ketFin D ⟨(j : ℕ) - 1, by omega⟩)⟫_ℂ
        else 0) = 0 := by
      split_ifs with h
      · have hij' : ((m : ℤ) + 1) < |(i : ℤ) - ((⟨(j : ℕ) - 1, by omega⟩ : Fin D) : ℤ)| := by
          change ((m : ℤ) + 1) < |(i : ℤ) - (((j : ℕ) - 1 : ℕ) : ℤ)|
          rw [Nat.cast_sub h]; push_cast; exact hstep.2.2.2
        rw [ih i ⟨(j : ℕ) - 1, by omega⟩ hij', mul_zero]
      · rfl
    rw [h1, h2, h3, h4, add_zero, sub_self]

/-! ### 2. Discrete Function $L(n, m)$ and Necessity (`KCbound.tex:815–878`) -/

/-- Third discrete difference $g(m) = f(m) - f(m + 1)$ (`KCbound.tex:822`). -/
def gSeq (b : ℕ → ℝ) (m : ℕ) : ℝ :=
  lanczosSecondDiff b m - lanczosSecondDiff b (m + 1)

lemma gSeq_def (b : ℕ → ℝ) :
    gSeq b = fun m ↦ lanczosSecondDiff b m - lanczosSecondDiff b (m + 1) := by
  unfold gSeq
  rfl

@[simp]
lemma gSeq_apply (b : ℕ → ℝ) (m : ℕ) :
    gSeq b m = lanczosSecondDiff b m - lanczosSecondDiff b (m + 1) := by
  unfold gSeq
  rfl

/-- Discrete recurrence $L(n, m)$ modeling $(\mathbb{L}^{n+4})_{n+m+2, m}$
(`KCbound.tex:815, 822, 825`):
$L(0, m) = 2 b_{m+1} b_{m+2} g(m)$,
$L(n+1, m) = b_{n+m+3} L(n, m) - b_{m+1} L(n, m+1)$. -/
def LRec (b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, m => 2 * b (m + 1) * b (m + 2) * gSeq b m
  | n + 1, m => b (n + m + 3) * LRec b n m - b (m + 1) * LRec b n (m + 1)

@[simp]
lemma LRec_zero (b : ℕ → ℝ) (m : ℕ) :
    LRec b 0 m = 2 * b (m + 1) * b (m + 2) * gSeq b m := by
  conv_lhs => unfold LRec

@[simp]
lemma LRec_succ (b : ℕ → ℝ) (n m : ℕ) :
    LRec b (n + 1) m = b (n + m + 3) * LRec b n m - b (m + 1) * LRec b n (m + 1) := by
  conv_lhs => unfold LRec

/-- Identification of $L(n, m)$ with the matrix entry
$\langle \mathcal{O}_{n+m+2} | \mathbb{L}^{n+4}(\mathcal{K}) | \mathcal{O}_m \rangle$
(`KCbound.tex:815, 822`). -/
theorem adKFin_eq_LRec {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b) :
    ∀ (n m : ℕ) (hn : n + m + 2 < D),
      ⟪ketFin D ⟨n + m + 2, hn⟩, adKFin D b (n + 4) (ketFin D ⟨m, by omega⟩)⟫_ℂ =
        (LRec b n m : ℂ) := by
  intro n
  induction n with
  | zero =>
    intro m hm
    have hm' : m + 2 < D := by omega
    have heq_ket : (⟨0 + m + 2, hm⟩ : Fin D) = ⟨m + 2, hm'⟩ := by ext; simp
    rw [heq_ket, show (0 + 4 : ℕ) = 3 + 1 by rfl, adKFin_succ,
      inner_commutator_liouvillian_ketFin]
    have h1 : (if h : m + 2 + 1 < D then
        (b (m + 2 + 1) : ℂ) * ⟪ketFin D ⟨m + 2 + 1, h⟩, adKFin D b 3 (ketFin D ⟨m, by omega⟩)⟫_ℂ
        else 0) = 0 := by
      split_ifs with h
      · have hij : ((0 : ℕ) : ℤ) + 1 <
            |((⟨m + 2 + 1, h⟩ : Fin D) : ℤ) - ((⟨m, by omega⟩ : Fin D) : ℤ)| := by
          change ((0 : ℕ) : ℤ) + 1 < |((m + 2 + 1 : ℕ) : ℤ) - (m : ℤ)|
          rw [lt_abs]; left; push_cast; omega
        rw [adKFin_band_zero hb 0 ⟨m + 2 + 1, h⟩ ⟨m, by omega⟩ hij, mul_zero]
      · rfl
    have h2 : (if h : 0 < m + 2 then
        (b (m + 2) : ℂ) * ⟪ketFin D ⟨m + 2 - 1, by omega⟩, adKFin D b 3 (ketFin D ⟨m, by omega⟩)⟫_ℂ
        else 0) =
        (b (m + 2) : ℂ) * ((2 * b (m + 1) * lanczosSecondDiff b m : ℝ) : ℂ) := by
      rw [dite_eq_left (by omega)]
      have hm1 : m + 1 < D := by omega
      have hket : (⟨m + 2 - 1, by omega⟩ : Fin D) = ⟨m + 1, hm1⟩ := Fin.ext (by dsimp)
      rw [hket, adKFin_three_inner hb hm1]
    have h3 : (if h : m + 1 < D then
        (b (m + 1) : ℂ) * ⟪ketFin D ⟨m + 2, hm'⟩, adKFin D b 3 (ketFin D ⟨m + 1, h⟩)⟫_ℂ
        else 0) =
        (b (m + 1) : ℂ) * ((2 * b (m + 2) * lanczosSecondDiff b (m + 1) : ℝ) : ℂ) := by
      rw [dite_eq_left (by omega)]
      have hm'' : (m + 1) + 1 < D := by omega
      have hket : (⟨m + 2, hm'⟩ : Fin D) = ⟨(m + 1) + 1, hm''⟩ := Fin.ext (by dsimp)
      rw [hket, adKFin_three_inner hb hm'', show m + 1 + 1 = m + 2 by omega]
    have h4 : (if h : 0 < m then
        (b m : ℂ) * ⟪ketFin D ⟨m + 2, hm'⟩, adKFin D b 3 (ketFin D ⟨m - 1, by omega⟩)⟫_ℂ
        else 0) = 0 := by
      split_ifs with h
      · have hij : ((0 : ℕ) : ℤ) + 1 <
            |((⟨m + 2, hm'⟩ : Fin D) : ℤ) - ((⟨m - 1, by omega⟩ : Fin D) : ℤ)| := by
          change ((0 : ℕ) : ℤ) + 1 < |((m + 2 : ℕ) : ℤ) - ((m - 1 : ℕ) : ℤ)|
          rw [lt_abs]; left; rw [Nat.cast_sub h]; push_cast; omega
        rw [adKFin_band_zero hb 0 ⟨m + 2, hm'⟩ ⟨m - 1, by omega⟩ hij, mul_zero]
      · rfl
    dsimp only at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4, zero_add, add_zero, LRec_zero, gSeq_apply]
    push_cast; ring
  | succ k ih =>
    intro m hm
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, adKFin_succ, inner_commutator_liouvillian_ketFin]
    have h1 : (if h : (k + 1 + m + 2) + 1 < D then
        (b (k + 1 + m + 2 + 1) : ℂ) *
          ⟪ketFin D ⟨k + 1 + m + 2 + 1, h⟩, adKFin D b (k + 4) (ketFin D ⟨m, by omega⟩)⟫_ℂ
        else 0) = 0 := by
      split_ifs with h
      · have hij : ((k + 1 : ℕ) : ℤ) + 1 <
            |((⟨k + 1 + m + 2 + 1, h⟩ : Fin D) : ℤ) - ((⟨m, by omega⟩ : Fin D) : ℤ)| := by
          change ((k + 1 : ℕ) : ℤ) + 1 < |((k + 1 + m + 2 + 1 : ℕ) : ℤ) - (m : ℤ)|
          rw [lt_abs]; left; push_cast; omega
        rw [show k + 4 = (k + 1) + 3 by omega,
          adKFin_band_zero hb (k + 1) ⟨k + 1 + m + 2 + 1, h⟩ ⟨m, by omega⟩ hij, mul_zero]
      · rfl
    have h2 : (if h : 0 < k + 1 + m + 2 then
        (b (k + 1 + m + 2) : ℂ) *
          ⟪ketFin D ⟨k + 1 + m + 2 - 1, by omega⟩, adKFin D b (k + 4) (ketFin D ⟨m, by omega⟩)⟫_ℂ
        else 0) = (b (k + m + 3) : ℂ) * (LRec b k m : ℂ) := by
      rw [dite_eq_left (by omega)]
      have ih1 := ih m (by omega)
      have heq : (⟨k + 1 + m + 2 - 1, by omega⟩ : Fin D) = ⟨k + m + 2, by omega⟩ := by
        ext; dsimp; omega
      rw [heq, ih1, show k + 1 + m + 2 = k + m + 3 by omega]
    have h3 : (if h : m + 1 < D then
        (b (m + 1) : ℂ) *
          ⟪ketFin D ⟨k + 1 + m + 2, hm⟩, adKFin D b (k + 4) (ketFin D ⟨m + 1, h⟩)⟫_ℂ
        else 0) = (b (m + 1) : ℂ) * (LRec b k (m + 1) : ℂ) := by
      rw [dite_eq_left (by omega)]
      have ih2 := ih (m + 1) (by omega)
      have heq : (⟨k + 1 + m + 2, hm⟩ : Fin D) = ⟨k + (m + 1) + 2, by omega⟩ := by
        ext; dsimp; omega
      rw [heq, ih2]
    have h4 : (if h : 0 < m then
        (b m : ℂ) *
          ⟪ketFin D ⟨k + 1 + m + 2, hm⟩, adKFin D b (k + 4) (ketFin D ⟨m - 1, by omega⟩)⟫_ℂ
        else 0) = 0 := by
      split_ifs with h
      · have hij : ((k + 1 : ℕ) : ℤ) + 1 <
            |((⟨k + 1 + m + 2, hm⟩ : Fin D) : ℤ) - ((⟨m - 1, by omega⟩ : Fin D) : ℤ)| := by
          change ((k + 1 : ℕ) : ℤ) + 1 < |((k + 1 + m + 2 : ℕ) : ℤ) - ((m - 1 : ℕ) : ℤ)|
          rw [lt_abs]; left; rw [Nat.cast_sub h]; push_cast; omega
        rw [show k + 4 = (k + 1) + 3 by omega,
          adKFin_band_zero hb (k + 1) ⟨k + 1 + m + 2, hm⟩ ⟨m - 1, by omega⟩ hij, mul_zero]
      · rfl
    dsimp only at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4, zero_add, add_zero, LRec_succ]
    push_cast; ring

private lemma prod_Icc_succ_left_mul (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∏ j ∈ Finset.Icc a b, f j = f a * ∏ j ∈ Finset.Icc (a + 1) b, f j := by
  have ha : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
  have hdiff : Finset.Icc a b \ {a} = Finset.Icc (a + 1) b := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [← Finset.mul_prod_erase _ _ ha, ← Finset.sdiff_singleton_eq_erase, hdiff]

private lemma alt_choose_sum_step (n : ℕ) (u : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * u k) -
      (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * u (k + 1)) =
      ∑ k ∈ Finset.range (n + 2), (-1 : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ) * u k := by
  rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n]
  have hR : ∑ k ∈ Finset.range (n + 2), (-1 : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ) * u k =
      (∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ (k + 1) * (Nat.choose (n + 1) (k + 1) : ℝ) * u (k + 1)) +
        (-1 : ℝ) ^ (n + 1) * (Nat.choose (n + 1) (n + 1) : ℝ) * u (n + 1) + u 0 := by
    rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
  rw [hR]
  have hmid :
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) * (Nat.choose n (k + 1) : ℝ) * u (k + 1)) -
        (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * u (k + 1)) =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) * (Nat.choose (n + 1) (k + 1) : ℝ) * u (k + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ' n k, Nat.cast_add, pow_succ]
    ring
  simp only [pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one, one_mul]
  rw [pow_succ]
  linear_combination hmid

/-- Explicit formula for $L(n, m)$ (`KCbound.tex:824`, Lemma, valid for all $n, m \in \mathbb{N}$
and matching $(\mathbb{L}^{n+4})_{n+m+2, m}$ on the sharp domain $n + m + 3 \le D$):
$L(n, m) = 2 \left(\prod_{j=1+m}^{2+n+m} b_j\right)
\sum_{k=0}^n (-1)^k \binom{n}{k} g(m + k)$. -/
theorem LRec_formula (b : ℕ → ℝ) (n m : ℕ) :
    LRec b n m =
      2 * (∏ j ∈ Finset.Icc (1 + m) (2 + n + m), b j) *
        ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * gSeq b (m + k) := by
  induction n generalizing m with
  | zero =>
    have hprod : ∏ j ∈ Finset.Icc (1 + m) (2 + 0 + m), b j = b (m + 1) * b (m + 2) := by
      rw [show 1 + m = m + 1 by omega, show 2 + 0 + m = (m + 1) + 1 by omega,
        Finset.prod_Icc_succ_top (by omega), Finset.Icc_self, Finset.prod_singleton]
    rw [LRec_zero, hprod, Finset.range_one, Finset.sum_singleton]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, add_zero, one_mul]
    ring
  | succ k ih =>
    rw [LRec_succ, ih m, ih (m + 1)]
    have hprod1 : ∏ j ∈ Finset.Icc (1 + m) (2 + (k + 1) + m), b j =
        (∏ j ∈ Finset.Icc (1 + m) (2 + k + m), b j) * b (k + m + 3) := by
      rw [show 2 + (k + 1) + m = (2 + k + m) + 1 by omega,
        Finset.prod_Icc_succ_top (by omega), show 2 + k + m + 1 = k + m + 3 by omega]
    have hprod2 : ∏ j ∈ Finset.Icc (1 + m) (2 + (k + 1) + m), b j =
        b (m + 1) * ∏ j ∈ Finset.Icc (1 + (m + 1)) (2 + k + (m + 1)), b j := by
      rw [show 1 + m = m + 1 by omega, show 1 + (m + 1) = (m + 1) + 1 by omega,
        show 2 + k + (m + 1) = 2 + (k + 1) + m by omega]
      exact prod_Icc_succ_left_mul (m + 1) (2 + (k + 1) + m) (by omega) b
    have hsum := alt_choose_sum_step k (fun r ↦ gSeq b (m + r))
    have hshift :
        (∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * (k.choose r : ℝ) * gSeq b (m + 1 + r)) =
        ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * (k.choose r : ℝ) * gSeq b (m + (r + 1)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show m + 1 + r = m + (r + 1) by omega]
    rw [hshift]
    calc b (k + m + 3) * (2 * (∏ j ∈ Finset.Icc (1 + m) (2 + k + m), b j) *
            ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * (k.choose r : ℝ) * gSeq b (m + r)) -
          b (m + 1) * (2 * (∏ j ∈ Finset.Icc (1 + (m + 1)) (2 + k + (m + 1)), b j) *
            ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * (k.choose r : ℝ) * gSeq b (m + (r + 1)))
        = 2 * ((∏ j ∈ Finset.Icc (1 + m) (2 + k + m), b j) * b (k + m + 3)) *
            (∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * (k.choose r : ℝ) * gSeq b (m + r)) -
          2 * (b (m + 1) * ∏ j ∈ Finset.Icc (1 + (m + 1)) (2 + k + (m + 1)), b j) *
            (∑ r ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ r * (k.choose r : ℝ) * gSeq b (m + (r + 1))) := by ring
      _ = 2 * (∏ j ∈ Finset.Icc (1 + m) (2 + (k + 1) + m), b j) *
            ((∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * (k.choose r : ℝ) * gSeq b (m + r)) -
              ∑ r ∈ Finset.range (k + 1),
                (-1 : ℝ) ^ r * (k.choose r : ℝ) * gSeq b (m + (r + 1))) := by
          rw [← hprod1, ← hprod2]; ring
      _ = 2 * (∏ j ∈ Finset.Icc (1 + m) (2 + (k + 1) + m), b j) *
            ∑ r ∈ Finset.range (k + 2), (-1 : ℝ) ^ r * ((k + 1).choose r : ℝ) * gSeq b (m + r) := by
          rw [hsum]

/-- Corollary 1 (`KCbound.tex:858`): specialization of `LRec_formula` to $m = 0$. -/
theorem LRec_zero_cor (b : ℕ → ℝ) (n : ℕ) :
    LRec b n 0 =
      2 * (∏ j ∈ Finset.Icc 1 (2 + n), b j) *
        ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * gSeq b k := by
  simpa using LRec_formula b n 0

/-- Proposition 2 (`KCbound.tex:863`, repaired with nondegeneracy $b_j \ne 0$ for $1 \le j < D$):
$L(n, 0) = 0$ for all $n + 3 \le D$ if and only if $g(n) = 0$ for all $n + 3 \le D$. -/
theorem LRec_zero_iff_gSeq_zero (D : ℕ∞) (b : ℕ → ℝ)
    (hb : ∀ j : ℕ, 1 ≤ j → (j : ℕ∞) < D → b j ≠ 0) :
    (∀ n : ℕ, (n : ℕ∞) + 3 ≤ D → LRec b n 0 = 0) ↔
      (∀ n : ℕ, (n : ℕ∞) + 3 ≤ D → gSeq b n = 0) := by
  constructor
  · intro hL n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hprod_ne : ∏ j ∈ Finset.Icc 1 (2 + n), b j ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hjD : (j : ℕ∞) < D := by
          cases D with
          | top => exact WithTop.coe_lt_top j
          | coe d =>
            have hn' : n + 3 ≤ d := by exact_mod_cast hn
            exact_mod_cast (by omega : j < d)
        exact hb j hj.1 hjD
      have hcor := LRec_zero_cor b n
      rw [hL n hn] at hcor
      have hsum_zero : ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * gSeq b k = 0 := by
        have hnz : 2 * (∏ j ∈ Finset.Icc 1 (2 + n), b j) ≠ 0 :=
          mul_ne_zero two_ne_zero hprod_ne
        exact (mul_eq_zero.mp hcor.symm).resolve_left hnz
      rw [Finset.sum_range_succ] at hsum_zero
      have hprev : ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * gSeq b k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hkn3 : (k : ℕ∞) + 3 ≤ (n : ℕ∞) + 3 := by exact_mod_cast (by omega : k + 3 ≤ n + 3)
        have hkD : (k : ℕ∞) + 3 ≤ D := le_trans hkn3 hn
        rw [ih k hkn hkD, mul_zero]
      rw [hprev, zero_add, Nat.choose_self, Nat.cast_one, mul_one] at hsum_zero
      exact (mul_eq_zero.mp hsum_zero).resolve_left (pow_ne_zero n (by norm_num))
  · intro hg n hn
    rw [LRec_zero_cor]
    have hsum_zero : ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * gSeq b k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkn3 : (k : ℕ∞) + 3 ≤ (n : ℕ∞) + 3 := by exact_mod_cast (by omega : k + 3 ≤ n + 3)
      have hkD : (k : ℕ∞) + 3 ≤ D := le_trans hkn3 hn
      rw [hg k hkD, mul_zero]
    rw [hsum_zero, mul_zero]

private lemma cauchy_schwarz_eq_exists_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v : H} (hv : v ≠ 0) (heq : ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖) :
    ∃ c : ℂ, u = c • v := by
  have hvnorm : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  have hv2 : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by push_cast; exact pow_ne_zero 2 hvnorm
  let c : ℂ := ⟪v, u⟫_ℂ / ((‖v‖ ^ 2 : ℝ) : ℂ)
  refine ⟨c, sub_eq_zero.mp ?_⟩
  have hc_mul : c * ⟪v, v⟫_ℂ = ⟪v, u⟫_ℂ := by
    have hvv : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hvv]; exact div_mul_cancel₀ _ hv2
  have hin : ⟪u - c • v, u - c • v⟫_ℂ = 0 := by
    calc ⟪u - c • v, u - c • v⟫_ℂ
        = ⟪u, u⟫_ℂ - c * ⟪u, v⟫_ℂ - starRingEnd ℂ c * (⟪v, u⟫_ℂ - c * ⟪v, v⟫_ℂ) := by
          simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]; ring
      _ = ⟪u, u⟫_ℂ - c * ⟪u, v⟫_ℂ := by rw [hc_mul, sub_self, mul_zero, sub_zero]
      _ = ((‖u‖ ^ 2 : ℝ) : ℂ) - ((‖⟪u, v⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; congr 1
          · push_cast; rfl
          · dsimp [c]
            rw [div_mul_eq_mul_div, ← inner_conj_symm v u, mul_comm ((starRingEnd ℂ) ⟪u, v⟫_ℂ),
              Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; rfl
      _ = 0 := by
          rw [heq, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)),
            sub_self]
  have hsq : ‖u - c • v‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re hin
    rw [inner_self_eq_norm_sq_to_K] at hre
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma hasDerivAt_backEvolveFin (D : ℕ) (b : ℕ → ℝ)
    (T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D) (ψ : KrylovSpaceFin D) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ evolveFin D b (-s) (T (evolveFin D b s ψ)))
      ((-Complex.I) • evolveFin D b (-t)
        (QuantumInformation.commutatorOp (liouvillianFin D b) T (evolveFin D b t ψ))) t := by
  let resCLM : (KrylovSpaceFin D →L[ℂ] KrylovSpaceFin D) →L[ℝ]
      (KrylovSpaceFin D →L[ℝ] KrylovSpaceFin D) :=
    LinearMap.mkContinuous
      { toFun := ContinuousLinearMap.restrictScalars ℝ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun f ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ f.le_opNorm x
  have he_neg : HasDerivAt (fun s : ℝ ↦ evolveFin D b (-s))
      (-(evolveFin D b (-t) * (Complex.I • (liouvillianFin D b).toContinuousLinearMap))) t := by
    simpa [Function.comp_def] using (hasDerivAt_evolveFin_clm D b (-t)).scomp t (hasDerivAt_neg t)
  have he_op : HasDerivAt (fun s : ℝ ↦ (evolveFin D b (-s)).restrictScalars ℝ)
      ((-(evolveFin D b (-t) *
        (Complex.I • (liouvillianFin D b).toContinuousLinearMap))).restrictScalars ℝ) t :=
    resCLM.hasFDerivAt.comp_hasDerivAt t he_neg
  have he_vec : HasDerivAt (fun s : ℝ ↦ T (evolveFin D b s ψ))
      (T (Complex.I • liouvillianFin D b (evolveFin D b t ψ))) t :=
    (T.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_evolveFin D b ψ t)
  refine (he_op.clm_apply he_vec).congr_deriv ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', neg_apply, mul_apply_eq_comp, smul_apply,
    LinearMap.coe_toContinuousLinearMap', map_smul, QuantumInformation.commutatorOp_apply,
    map_sub]
  rw [smul_sub, neg_smul, neg_smul, sub_neg_eq_add]

private lemma iteratedDeriv_inner_backEvolveFin (D : ℕ) (b : ℕ → ℝ) (w ψ : KrylovSpaceFin D) :
    ∀ (m : ℕ) (T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D) (t : ℝ),
      iteratedDeriv m (fun s : ℝ ↦ ⟪w, evolveFin D b (-s) (T (evolveFin D b s ψ))⟫_ℂ) t =
        (-Complex.I) ^ m *
          ⟪w, evolveFin D b (-t) (adPow (liouvillianFin D b) m T (evolveFin D b t ψ))⟫_ℂ := by
  intro m
  induction m with
  | zero =>
    intro T t
    rw [iteratedDeriv_zero, pow_zero, one_mul, adPow_zero]
  | succ k ih =>
    intro T t
    rw [iteratedDeriv_succ, funext (ih T)]
    have hinner : HasDerivAt
        (fun s : ℝ ↦ ⟪w, evolveFin D b (-s)
          (adPow (liouvillianFin D b) k T (evolveFin D b s ψ))⟫_ℂ)
        ((-Complex.I) * ⟪w, evolveFin D b (-t)
          (QuantumInformation.commutatorOp (liouvillianFin D b)
            (adPow (liouvillianFin D b) k T) (evolveFin D b t ψ))⟫_ℂ) t := by
      have hd := (hasDerivAt_const t w).inner ℂ
        (hasDerivAt_backEvolveFin D b (adPow (liouvillianFin D b) k T) ψ t)
      convert hd using 1
      rw [inner_zero_left, add_zero, inner_smul_right]
    rw [(hinner.const_mul ((-Complex.I) ^ k)).deriv, adPow_succ_linearMap]
    change ((-Complex.I) ^ k * ((-Complex.I) * _)) = (-Complex.I) ^ (k + 1) * _
    rw [pow_succ]; ring

/-- Proposition 1 (`KCbound.tex:818`): under strict Lanczos nondegeneracy on finite dimension
$D \ge 2$, saturation of the dispersion bound at all times implies $L(n, 0) = 0$ for all
$n + 2 < D$. Its infinite-dimensional counterpart `prop1_inf` is formalized in
`EquivalenceInf.lean`. -/
theorem prop1_fin {D : ℕ} (hD : 2 ≤ D) {b : ℕ → ℝ} (hb : IsStrictLanczosSeq (D : ℕ∞) b)
    (hsat : ∀ t : ℝ, |deriv (krylovComplexityFin D b (by omega)) t| =
      2 * b 1 * QuantumInformation.stdDev (complexityOpFin D) (krylovStateFin D b (by omega) t)) :
    ∀ n : ℕ, n + 2 < D → LRec b n 0 = 0 := by
  have hD0 : 0 < D := by omega
  have hD1 : 1 < D := by omega
  have hb1 : 0 < b 1 := hb.b_pos le_rfl (by exact_mod_cast hD1)
  have hcol : ∀ t : ℝ, ∃ c : ℂ,
      QuantumInformation.deviationOp (complexityOpFin D)
        (krylovStateFin D b hD0 t) (krylovStateFin D b hD0 t) =
      c • liouvillianFin D b (krylovStateFin D b hD0 t) := fun t ↦ by
    let ψ := krylovStateFin D b hD0 t
    let u := QuantumInformation.deviationOp (complexityOpFin D) ψ ψ
    let v := liouvillianFin D b ψ
    have hnorm_v : ‖v‖ = b 1 := norm_liouvillianFin_krylovStateFin D b hb.toIsLanczosSeq hD0 t
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_v]; exact hb1.ne')
    have hdev_L : QuantumInformation.deviationOp (liouvillianFin D b) ψ ψ = v := by
      rw [QuantumInformation.deviationOp_apply, expectationValue_liouvillianFin_eq_zero,
        Complex.ofReal_zero, zero_smul, sub_zero]
    have hnsq := QuantumInformation.norm_sq_inner_deviationOp_eq
      (isNormalizedState_krylovStateFin D b hD0 t)
      (isSymmetric_complexityOpFin D) (isSymmetric_liouvillianFin D b)
    rw [hdev_L, covariance_complexity_liouvillian_fin_eq_zero, zero_pow two_ne_zero, zero_add,
      inner_commutator_complexity_liouvillian_fin_eq, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, hsat t] at hnsq
    have hnorm_eq : ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ := by
      have hsq : ‖⟪u, v⟫_ℂ‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
        rw [hnsq, mul_pow, hnorm_v, ← QuantumInformation.stdDev_apply (complexityOpFin D) ψ]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
    exact cauchy_schwarz_eq_exists_smul hv_ne hnorm_eq
  intro n hn
  let k : Fin D := ⟨n + 2, hn⟩
  have hvan : (fun s : ℝ ↦
      ⟪ketFin D k, evolveFin D b (-s)
        (complexityOpFin D (evolveFin D b s (ketFin D ⟨0, hD0⟩)))⟫_ℂ) = 0 := by
    ext t
    obtain ⟨c, hc⟩ := hcol t
    have hback := congrArg (evolveFin D b (-t)) hc
    rw [QuantumInformation.deviationOp_apply, map_sub, map_smul, map_smul,
      ← krylovComplexityFin_eq_expectationValue, krylovStateFin_def,
      ← evolveFin_comm_liouvillianFin] at hback
    have hinv : ∀ z : KrylovSpaceFin D, evolveFin D b (-t) (evolveFin D b t z) = z := fun z ↦ by
      have := congrArg (fun g : KrylovSpaceFin D →L[ℂ] KrylovSpaceFin D ↦ g z)
        (evolveFin_neg_mul D b t)
      simpa [mul_apply_eq_comp] using this
    rw [hinv, hinv] at hback
    have hback' := congrArg (fun z : KrylovSpaceFin D ↦ ⟪ketFin D k, z⟫_ℂ) hback
    have h0k : ⟪ketFin D k, ketFin D ⟨0, hD0⟩⟫_ℂ = 0 := by
      rw [inner_ketFin, ite_eq_right_iff.mpr (by simp [k, Fin.ext_iff])]
    have hLk : ⟪ketFin D k, liouvillianFin D b (ketFin D ⟨0, hD0⟩)⟫_ℂ = 0 := by
      rw [liouvillianFin_ketFin, dite_eq_left hD1, dite_eq_right (lt_irrefl 0), add_zero,
        inner_smul_right, inner_ketFin, ite_eq_right_iff.mpr (by simp [k, Fin.ext_iff]), mul_zero]
    rw [inner_sub_right, inner_smul_right, h0k, mul_zero, sub_zero, inner_smul_right, hLk,
      mul_zero] at hback'
    exact hback'
  have hid := iteratedDeriv_inner_backEvolveFin D b (ketFin D k) (ketFin D ⟨0, hD0⟩)
    (n + 4) (complexityOpFin D) 0
  have hvan' : (fun s : ℝ ↦ ⟪ketFin D k, evolveFin D b (-s)
      (complexityOpFin D (evolveFin D b s (ketFin D ⟨0, hD0⟩)))⟫_ℂ) = fun _ ↦ (0 : ℂ) := hvan
  rw [hvan', iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero _)] at hid
  simp only [neg_zero, evolveFin_zero, one_apply_eq_self] at hid
  have hinner0 : ⟪ketFin D k, adKFin D b (n + 4) (ketFin D ⟨0, hD0⟩)⟫_ℂ = 0 := by
    have hnz : (-Complex.I) ^ (n + 4) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
    exact (mul_eq_zero.mp hid.symm).resolve_left hnz
  have hL := adKFin_eq_LRec hb.toIsLanczosSeq n 0 (by omega)
  simp only [add_zero] at hL
  rw [hL] at hinner0
  exact Complex.ofReal_eq_zero.mp hinner0

private lemma exists_isQuadraticLanczos_of_gSeq_zero (D : ℕ∞) (hD : 0 < D) (b : ℕ → ℝ)
    (hg : ∀ n : ℕ, (n : ℕ∞) + 3 ≤ D → gSeq b n = 0) :
    ∃ α γ : ℝ, IsQuadraticLanczos D b α γ := by
  let α : ℝ := 2 * lanczosSecondDiff b 0
  have hconst : ∀ n : ℕ, (n + 1 : ℕ∞) < D → lanczosSecondDiff b n = α / 2 := fun n hn1 ↦ by
    induction n with
    | zero => dsimp [α]; ring
    | succ m ih =>
      have hm1 : (m + 1 : ℕ∞) < D := lt_trans (by norm_cast; omega) hn1
      have hm3 : (m : ℕ∞) + 3 ≤ D := by
        cases D with
        | top => exact le_top
        | coe d =>
          have hn' : m + 1 + 1 < d := by exact_mod_cast hn1
          exact_mod_cast (by omega : m + 3 ≤ d)
      have hgm := hg m hm3
      rw [gSeq_apply] at hgm
      linarith [ih hm1]
  exact ⟨α, (exists_isQuadraticLanczos_iff_lanczosSecondDiff_eq D b α).mpr hconst⟩

/-- Necessity (`KCbound.tex:871`, `prop nec`): saturation of the dispersion bound on finite
dimension $D \ge 2$ under strict Lanczos nondegeneracy implies complexity algebra closure and
quadratic Lanczos growth. -/
theorem prop_nec_fin {D : ℕ} (hD : 2 ≤ D) {b : ℕ → ℝ} (hb : IsStrictLanczosSeq (D : ℕ∞) b)
    (hsat : ∀ t : ℝ, |deriv (krylovComplexityFin D b (by omega)) t| =
      2 * b 1 * QuantumInformation.stdDev (complexityOpFin D) (krylovStateFin D b (by omega) t)) :
    ∃ α γ : ℝ, IsComplexityAlgebraClosedFin D b α γ ∧ IsQuadraticLanczos (D : ℕ∞) b α γ := by
  have hL : ∀ n : ℕ, (n : ℕ∞) + 3 ≤ (D : ℕ∞) → LRec b n 0 = 0 := fun n hn ↦
    prop1_fin hD hb hsat n (by exact_mod_cast hn)
  have hg : ∀ n : ℕ, (n : ℕ∞) + 3 ≤ (D : ℕ∞) → gSeq b n = 0 :=
    (LRec_zero_iff_gSeq_zero (D : ℕ∞) b (fun j hj1 hjD ↦ hb.b_ne_zero hj1 hjD)).mp hL
  obtain ⟨α, γ, hq⟩ :=
    exists_isQuadraticLanczos_of_gSeq_zero (D : ℕ∞) (by exact_mod_cast (by omega : 0 < D)) b hg
  exact ⟨α, γ, (isComplexityAlgebraClosedFin_iff_isQuadraticLanczos hb.toIsLanczosSeq α γ).mpr hq,
    hq⟩

/-- Under `IsStrictLanczosSeq ⊤ b`, vanishing of `LRec b n 0` for all `n` implies
`∀ n, gSeq b n = 0` and `∃ α γ, IsQuadraticLanczos ⊤ b α γ` (`prop2` + `g = 0` in `D = ∞`;
for necessity directly from dispersion-bound saturation, see `EquivalenceInf.prop_nec_inf`). -/
theorem isQuadraticLanczos_of_LRec_zero_inf {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b)
    (hL : ∀ n : ℕ, LRec b n 0 = 0) :
    (∀ n : ℕ, gSeq b n = 0) ∧ ∃ α γ : ℝ, IsQuadraticLanczos ⊤ b α γ := by
  have hg : ∀ n : ℕ, gSeq b n = 0 := fun n ↦
    (LRec_zero_iff_gSeq_zero ⊤ b (fun j hj1 hjD ↦ hb.b_ne_zero hj1 hjD)).mp
      (fun m _ ↦ hL m) n le_top
  exact ⟨hg, exists_isQuadraticLanczos_of_gSeq_zero ⊤ (by norm_num) b (fun n _ ↦ hg n)⟩

/-! ### 3. Sufficiency, Full Equivalence, and Remarks (`KCbound.tex:880–939`) -/

private lemma lemma_2_pair {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) :
    ∀ n : ℕ,
      (1 ≤ n → adKFin D b (2 * n) = (((-1 : ℝ) ^ n * α ^ (n - 1) : ℝ) : ℂ) • tildeKFin D b) ∧
      adKFin D b (2 * n + 1) = (((-1 : ℝ) ^ (n + 1) * α ^ n : ℝ) : ℂ) • conjugateOpFin D b := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun h ↦ absurd h (by norm_num), ?_⟩
    rw [mul_zero, zero_add, adKFin_one_eq_neg_conjugateOpFin]
    simp
  | succ k ih =>
    have heven : adKFin D b (2 * (k + 1)) =
        (((-1 : ℝ) ^ (k + 1) * α ^ k : ℝ) : ℂ) • tildeKFin D b := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, adKFin_succ, ih.2,
        QuantumInformation.commutatorOp_smul_right, ← tildeKFin_def]
    refine ⟨fun _ ↦ heven, ?_⟩
    rw [show 2 * (k + 1) + 1 = 2 * (k + 1) + 1 by rfl, adKFin_succ, heven,
      QuantumInformation.commutatorOp_smul_right, QuantumInformation.commutatorOp_skew,
      commutatorOp_tildeKFin_liouvillianFin hclosed, smul_neg, smul_smul, ← neg_smul]
    congr 1; push_cast; rw [pow_succ (-1 : ℂ), pow_succ (α : ℂ)]; ring

/-- Lemma 2 (`KCbound.tex:896`, even powers, repaired for $n \ge 1$): under closed complexity
algebra, $\mathbb{L}^{2n}(\mathcal{K}) = (-1)^n \alpha^{n-1} \tilde{\mathcal{K}}$ for $n \ge 1$. -/
theorem lemma_2_even {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) {n : ℕ} (hn : 1 ≤ n) :
    adKFin D b (2 * n) = (((-1 : ℝ) ^ n * α ^ (n - 1) : ℝ) : ℂ) • tildeKFin D b :=
  (lemma_2_pair hclosed n).1 hn

/-- Lemma 2 (`KCbound.tex:896`, odd powers): under closed complexity algebra,
$\mathbb{L}^{2n+1}(\mathcal{K}) = (-1)^{n+1} \alpha^n \mathcal{B}$ for all $n \in \mathbb{N}$. -/
theorem lemma_2_odd {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) (n : ℕ) :
    adKFin D b (2 * n + 1) = (((-1 : ℝ) ^ (n + 1) * α ^ n : ℝ) : ℂ) • conjugateOpFin D b :=
  (lemma_2_pair hclosed n).2

/-- Lemma 2 (`KCbound.tex:896`, $\alpha = 0$ specialization):
$\mathbb{L}^1(\mathcal{K}) = -\mathcal{B}$, $\mathbb{L}^2(\mathcal{K}) = -\gamma\mathbb{1}$, and
$\mathbb{L}^n(\mathcal{K}) = 0$ for all $n \ge 3$. Note that finite $D > 0$ forces $\gamma = 0$,
whereas its infinite-dimensional counterpart `lemma_2_alpha_zero_inf` (formalized in
`EquivalenceInf.lean`, alongside `lemma_2_even_inf` and `lemma_2_odd_inf`) covers nontrivial
$\gamma > 0$. -/
theorem lemma_2_alpha_zero {D : ℕ} {b : ℕ → ℝ} {γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedFin D b 0 γ) :
    adKFin D b 1 = -conjugateOpFin D b ∧
    adKFin D b 2 = -((γ : ℂ) • LinearMap.id) ∧
    ∀ n : ℕ, 3 ≤ n → adKFin D b n = 0 := by
  have h2 : adKFin D b 2 = -((γ : ℂ) • LinearMap.id) := by
    rw [adKFin_two_eq_neg_tildeKFin, (isComplexityAlgebraClosedFin_iff D b 0 γ).mp hclosed]
    simp
  refine ⟨adKFin_one_eq_neg_conjugateOpFin D b, h2, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    rw [zero_add, adKFin_succ, h2, QuantumInformation.commutatorOp_neg_right,
      QuantumInformation.commutatorOp_smul_right, QuantumInformation.commutatorOp_id_right,
      smul_zero, neg_zero]
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, adKFin_succ, ih (by omega),
      QuantumInformation.commutatorOp_zero_right]

/-- Unified scalar kernel $s_\alpha(t)$ solving $s_\alpha'' = \alpha s_\alpha$ with
$s_\alpha(0) = 0$ and $s_\alpha'(0) = 1$:
$\sin(\sqrt{-\alpha}\,t)/\sqrt{-\alpha}$ for $\alpha < 0$,
$\sinh(\sqrt{\alpha}\,t)/\sqrt{\alpha}$ for $\alpha > 0$, and $t$ for $\alpha = 0$. -/
def closedKernelScalar (α t : ℝ) : ℝ :=
  if α < 0 then Real.sin (Real.sqrt (-α) * t) / Real.sqrt (-α)
  else if 0 < α then Real.sinh (Real.sqrt α * t) / Real.sqrt α
  else t

lemma closedKernelScalar_def (α t : ℝ) :
    closedKernelScalar α t =
      if α < 0 then Real.sin (Real.sqrt (-α) * t) / Real.sqrt (-α)
      else if 0 < α then Real.sinh (Real.sqrt α * t) / Real.sqrt α
      else t := by
  unfold closedKernelScalar
  rfl

@[simp]
lemma closedKernelScalar_zero (α : ℝ) : closedKernelScalar α 0 = 0 := by
  rw [closedKernelScalar_def]
  split_ifs <;> simp

private lemma closedKernelScalar_ode (α : ℝ) :
    ∃ s' : ℝ → ℝ, s' 0 = 1 ∧
      (∀ t : ℝ, HasDerivAt (closedKernelScalar α) (s' t) t) ∧
      (∀ t : ℝ, HasDerivAt s' (α * closedKernelScalar α t) t) := by
  rcases lt_trichotomy α 0 with hlt | rfl | hgt
  · let r := Real.sqrt (-α)
    have hrpos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr2 : r ^ 2 = -α := Real.sq_sqrt (by linarith)
    have hfun : closedKernelScalar α = fun u ↦ Real.sin (r * u) / r := by
      ext u; rw [closedKernelScalar_def, ite_eq_left hlt]
    refine ⟨fun t ↦ Real.cos (r * t), by simp, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [hfun]
      refine (((Real.hasDerivAt_sin (r * t)).comp t
        ((hasDerivAt_id t).const_mul r)).div_const r).congr_deriv ?_
      rw [mul_one, mul_div_cancel_right₀ _ hrpos.ne']
    · refine ((Real.hasDerivAt_cos (r * t)).comp t
        ((hasDerivAt_id t).const_mul r)).congr_deriv ?_
      rw [hfun, mul_one]; dsimp only; rw [← mul_div_assoc, eq_div_iff hrpos.ne']
      calc -Real.sin (r * t) * r * r = -(Real.sin (r * t) * r ^ 2) := by ring
        _ = α * Real.sin (r * t) := by rw [hr2]; ring
  · refine ⟨fun _ ↦ 1, rfl, fun t ↦ ?_, fun t ↦ ?_⟩
    · have hfun : closedKernelScalar 0 = fun u ↦ u := by
        ext u; simp [closedKernelScalar_def]
      rw [hfun]; exact hasDerivAt_id t
    · simpa using hasDerivAt_const t (1 : ℝ)
  · let r := Real.sqrt α
    have hrpos : 0 < r := Real.sqrt_pos.mpr hgt
    have hr2 : r ^ 2 = α := Real.sq_sqrt hgt.le
    have hfun : closedKernelScalar α = fun u ↦ Real.sinh (r * u) / r := by
      ext u; rw [closedKernelScalar_def, ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt]
    refine ⟨fun t ↦ Real.cosh (r * t), by simp, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [hfun]
      refine (((Real.hasDerivAt_sinh (r * t)).comp t
        ((hasDerivAt_id t).const_mul r)).div_const r).congr_deriv ?_
      rw [mul_one, mul_div_cancel_right₀ _ hrpos.ne']
    · refine ((Real.hasDerivAt_cosh (r * t)).comp t
        ((hasDerivAt_id t).const_mul r)).congr_deriv ?_
      rw [hfun, mul_one]; dsimp only; rw [← mul_div_assoc, eq_div_iff hrpos.ne']
      calc Real.sinh (r * t) * r * r = Real.sinh (r * t) * r ^ 2 := by ring
        _ = α * Real.sinh (r * t) := by rw [hr2]; ring

private lemma hasDerivAt_complex_of_real {f : ℝ → ℝ} {a t : ℝ} (hf : HasDerivAt f a t) :
    HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) (a : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf

/-- Repaired back-evolved deviation identity (`KCbound.tex:921, 928`): under
`IsComplexityAlgebraClosedFin D b α γ`,
$e^{-it\mathcal{L}}(\mathcal{K} - K(t))e^{it\mathcal{L}}|\mathcal{O}_0\rangle =
i\,s_\alpha(t)\,\mathcal{B}|\mathcal{O}_0\rangle$ (equal to
$i s_\alpha(t) b_1 |\mathcal{O}_1\rangle$ when $D \ge 2$). -/
theorem backEvolved_closed_fin {D : ℕ} (hD : 0 < D) {b : ℕ → ℝ} {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) (t : ℝ) :
    evolveFin D b (-t)
        (complexityOpFin D (krylovStateFin D b hD t) -
          (krylovComplexityFin D b hD t : ℂ) • krylovStateFin D b hD t) =
      (Complex.I * (closedKernelScalar α t : ℂ)) • conjugateOpFin D b (ketFin D ⟨0, hD⟩) := by
  let ψ₀ := ketFin D ⟨0, hD⟩
  let Bψ₀ := conjugateOpFin D b ψ₀
  let w : ℝ → KrylovSpaceFin D := fun u ↦
    evolveFin D b (-u) (complexityOpFin D (evolveFin D b u ψ₀))
  let w' : ℝ → KrylovSpaceFin D := fun u ↦
    Complex.I • evolveFin D b (-u) (conjugateOpFin D b (evolveFin D b u ψ₀))
  obtain ⟨hK0, hKd0, hK, hKd⟩ := complexity_ode_fin hclosed hD
  obtain ⟨s', hs'0, hs, hsd⟩ := closedKernelScalar_ode α
  let W : ℝ → KrylovSpaceFin D := fun u ↦
    (krylovComplexityFin D b hD u : ℂ) • ψ₀ + (Complex.I * (closedKernelScalar α u : ℂ)) • Bψ₀
  let W' : ℝ → KrylovSpaceFin D := fun u ↦
    ((deriv (krylovComplexityFin D b hD) u : ℝ) : ℂ) • ψ₀ + (Complex.I * (s' u : ℂ)) • Bψ₀
  have hw_deriv : ∀ u : ℝ, HasDerivAt w (w' u) u := fun u ↦ by
    refine (hasDerivAt_backEvolveFin D b (complexityOpFin D) ψ₀ u).congr_deriv ?_
    rw [QuantumInformation.commutatorOp_skew, commutatorOp_complexityOpFin_liouvillianFin,
      LinearMap.neg_apply, map_neg, smul_neg, neg_smul, neg_neg]
  have hw'_deriv : ∀ u : ℝ, HasDerivAt w' ((α : ℂ) • w u + (γ : ℂ) • ψ₀) u := fun u ↦ by
    refine ((hasDerivAt_backEvolveFin D b (conjugateOpFin D b) ψ₀ u).const_smul
      Complex.I).congr_deriv ?_
    rw [smul_smul, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg],
      one_smul, ← tildeKFin_def, (isComplexityAlgebraClosedFin_iff D b α γ).mp hclosed]
    have hinv : evolveFin D b (-u) (evolveFin D b u ψ₀) = ψ₀ := by
      have := congrArg (fun g : KrylovSpaceFin D →L[ℂ] KrylovSpaceFin D ↦ g ψ₀)
        (evolveFin_neg_mul D b u)
      simpa [mul_apply_eq_comp] using this
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
      hinv, w]
  have hW_deriv : ∀ u : ℝ, HasDerivAt W (W' u) u := fun u ↦ by
    have h1 := ((hasDerivAt_complex_of_real (hK u)).smul_const ψ₀)
    have h2 := (((hasDerivAt_complex_of_real (hs u)).const_mul Complex.I).smul_const Bψ₀)
    exact h1.add h2
  have hW'_deriv : ∀ u : ℝ, HasDerivAt W' ((α : ℂ) • W u + (γ : ℂ) • ψ₀) u := fun u ↦ by
    have h1 := ((hasDerivAt_complex_of_real (hKd u)).smul_const ψ₀)
    have h2 := (((hasDerivAt_complex_of_real (hsd u)).const_mul Complex.I).smul_const Bψ₀)
    refine (h1.add h2).congr_deriv ?_
    dsimp [W]
    calc ((α * krylovComplexityFin D b hD u + γ : ℝ) : ℂ) • ψ₀ +
          (Complex.I * ((α * closedKernelScalar α u : ℝ) : ℂ)) • Bψ₀
        = ((α : ℂ) * (krylovComplexityFin D b hD u : ℂ) + (γ : ℂ)) • ψ₀ +
            ((α : ℂ) * (Complex.I * (closedKernelScalar α u : ℂ))) • Bψ₀ := by
          congr 1
          · congr 1; push_cast; rfl
          · congr 1; push_cast; ring
      _ = (α : ℂ) • ((krylovComplexityFin D b hD u : ℂ) • ψ₀ +
            (Complex.I * (closedKernelScalar α u : ℂ)) • Bψ₀) + (γ : ℂ) • ψ₀ := by
          rw [add_smul, smul_add, smul_smul, smul_smul]; abel
  have hdiff_eq : w t = W t := by
    refine PiLp.ext fun j ↦ ?_
    let proj : KrylovSpaceFin D →L[ℝ] ℂ :=
      (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin D) j).restrictScalars ℝ
    let φRe : KrylovSpaceFin D →L[ℝ] ℝ := Complex.reCLM.comp proj
    let φIm : KrylovSpaceFin D →L[ℝ] ℝ := Complex.imCLM.comp proj
    have hre0 : φRe (w 0 - W 0) = 0 := by
      simp [w, W, hK0, ψ₀, complexityOpFin_ketFin]
    have hre'0 : φRe (w' 0 - W' 0) = 0 := by
      simp [w', W', hKd0, hs'0, ψ₀, Bψ₀]
    have hre_ode1 : ∀ u : ℝ, HasDerivAt (fun s ↦ φRe (w s - W s)) (φRe (w' u - W' u)) u :=
      fun u ↦ by
        have hd := φRe.hasFDerivAt.comp_hasDerivAt u ((hw_deriv u).sub (hW_deriv u))
        simpa [Function.comp_def, map_sub] using hd
    have hre_ode2 : ∀ u : ℝ,
        HasDerivAt (fun s ↦ φRe (w' s - W' s)) (α * φRe (w u - W u)) u := fun u ↦ by
      refine (φRe.hasFDerivAt.comp_hasDerivAt u ((hw'_deriv u).sub (hW'_deriv u))).congr_deriv ?_
      rw [show (α : ℂ) • w u + (γ : ℂ) • ψ₀ - ((α : ℂ) • W u + (γ : ℂ) • ψ₀) =
          α • (w u - W u) by
          rw [← Complex.coe_smul, add_sub_add_right_eq_sub, ← smul_sub, Complex.coe_smul],
        map_smul, smul_eq_mul]
    have him0 : φIm (w 0 - W 0) = 0 := by
      simp [w, W, hK0, ψ₀, complexityOpFin_ketFin]
    have him'0 : φIm (w' 0 - W' 0) = 0 := by
      simp [w', W', hKd0, hs'0, ψ₀, Bψ₀]
    have him_ode1 : ∀ u : ℝ, HasDerivAt (fun s ↦ φIm (w s - W s)) (φIm (w' u - W' u)) u :=
      fun u ↦ by
        have hd := φIm.hasFDerivAt.comp_hasDerivAt u ((hw_deriv u).sub (hW_deriv u))
        simpa [Function.comp_def, map_sub] using hd
    have him_ode2 : ∀ u : ℝ,
        HasDerivAt (fun s ↦ φIm (w' s - W' s)) (α * φIm (w u - W u)) u := fun u ↦ by
      refine (φIm.hasFDerivAt.comp_hasDerivAt u ((hw'_deriv u).sub (hW'_deriv u))).congr_deriv ?_
      rw [show (α : ℂ) • w u + (γ : ℂ) • ψ₀ - ((α : ℂ) • W u + (γ : ℂ) • ψ₀) =
          α • (w u - W u) by
          rw [← Complex.coe_smul, add_sub_add_right_eq_sub, ← smul_sub, Complex.coe_smul],
        map_smul, smul_eq_mul]
    have hRe := second_order_ode_unique_zero hre_ode1 hre_ode2 hre0 hre'0 t
    have hIm := second_order_ode_unique_zero him_ode1 him_ode2 him0 him'0 t
    have hre_sub : ((w t).ofLp j).re = ((W t).ofLp j).re := sub_eq_zero.mp hRe
    have him_sub : ((w t).ofLp j).im = ((W t).ofLp j).im := sub_eq_zero.mp hIm
    exact Complex.ext hre_sub him_sub
  have hinvK : evolveFin D b (-t) ((krylovComplexityFin D b hD t : ℂ) • krylovStateFin D b hD t) =
      (krylovComplexityFin D b hD t : ℂ) • ψ₀ := by
    rw [map_smul, krylovStateFin_def]
    have := congrArg (fun g : KrylovSpaceFin D →L[ℂ] KrylovSpaceFin D ↦ g ψ₀)
      (evolveFin_neg_mul D b t)
    simpa [mul_apply_eq_comp] using
      congrArg ((krylovComplexityFin D b hD t : ℂ) • ·) this
  rw [map_sub, hinvK, krylovStateFin_def]
  change w t - (krylovComplexityFin D b hD t : ℂ) • ψ₀ =
    (Complex.I * (closedKernelScalar α t : ℂ)) • Bψ₀
  rw [hdiff_eq]; dsimp [W]; abel

/-- Sufficiency (`KCbound.tex:904`, `prop suff`): closed complexity algebra implies saturation of
the dispersion bound at all times $t \in \mathbb{R}$. -/
theorem prop_suff_fin {D : ℕ} (hD : 0 < D) {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b)
    {α γ : ℝ} (hclosed : IsComplexityAlgebraClosedFin D b α γ) (t : ℝ) :
    |deriv (krylovComplexityFin D b hD) t| =
      2 * b 1 * QuantumInformation.stdDev (complexityOpFin D) (krylovStateFin D b hD t) := by
  let ψ := krylovStateFin D b hD t
  let u := QuantumInformation.deviationOp (complexityOpFin D) ψ ψ
  let v := liouvillianFin D b ψ
  let c : ℂ := Complex.I * (closedKernelScalar α t : ℂ)
  have hBC : conjugateOpFin D b (ketFin D ⟨0, hD⟩) = liouvillianFin D b (ketFin D ⟨0, hD⟩) := by
    rw [conjugateOpFin_ketFin, liouvillianFin_ketFin]
    simp only [Nat.lt_irrefl, ↓reduceDIte, sub_zero, add_zero]
  have hu_eq : u = c • v := by
    have hback := backEvolved_closed_fin hD hclosed t
    rw [hBC, krylovComplexityFin_eq_expectationValue,
      ← QuantumInformation.deviationOp_apply] at hback
    have hfwd := congrArg (evolveFin D b t) hback
    have hinv : evolveFin D b t (evolveFin D b (-t) u) = u := by
      have := congrArg (fun g : KrylovSpaceFin D →L[ℂ] KrylovSpaceFin D ↦ g u)
        (evolveFin_mul_neg D b t)
      simpa [mul_apply_eq_comp] using this
    rw [hinv, map_smul, evolveFin_comm_liouvillianFin, ← krylovStateFin_def] at hfwd
    exact hfwd
  have hdev_L : QuantumInformation.deviationOp (liouvillianFin D b) ψ ψ = v := by
    rw [QuantumInformation.deviationOp_apply, expectationValue_liouvillianFin_eq_zero,
      Complex.ofReal_zero, zero_smul, sub_zero]
  have hnsq := QuantumInformation.norm_sq_inner_deviationOp_eq
    (isNormalizedState_krylovStateFin D b hD t)
    (isSymmetric_complexityOpFin D) (isSymmetric_liouvillianFin D b)
  rw [hdev_L, covariance_complexity_liouvillian_fin_eq_zero, zero_pow two_ne_zero, zero_add,
    inner_commutator_complexity_liouvillian_fin_eq, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs] at hnsq
  have hcs : ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ := by
    rw [hu_eq, inner_smul_left, norm_mul, RCLike.norm_conj, norm_smul,
      inner_self_eq_norm_sq_to_K, norm_pow]
    simp only [Complex.coe_algebraMap, Complex.norm_real, norm_norm]
    ring
  have hnorm_v : ‖v‖ = b 1 := norm_liouvillianFin_krylovStateFin D b hb hD t
  have hsq : |deriv (krylovComplexityFin D b hD) t| ^ 2 =
      (2 * b 1 * QuantumInformation.stdDev (complexityOpFin D) ψ) ^ 2 := by
    have h1 : (1 / 4 : ℝ) * |deriv (krylovComplexityFin D b hD) t| ^ 2 =
        (‖u‖ * ‖v‖) ^ 2 := by
      rw [← hnsq, hcs]
    rw [hnorm_v, ← QuantumInformation.stdDev_apply (complexityOpFin D) ψ] at h1
    linarith
  exact (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (hb.b_nonneg 1))
    (QuantumInformation.stdDev_nonneg _ _))).mp hsq

/-- Saturation of the dispersion bound on finite dimension $D \ge 2$ is equivalent to complexity
algebra closure (`KCbound.tex:805, 933`). -/
theorem saturation_iff_exists_isComplexityAlgebraClosedFin {D : ℕ} (hD : 2 ≤ D)
    {b : ℕ → ℝ} (hb : IsStrictLanczosSeq (D : ℕ∞) b) :
    (∀ t : ℝ, |deriv (krylovComplexityFin D b (by omega)) t| =
      2 * b 1 * QuantumInformation.stdDev (complexityOpFin D) (krylovStateFin D b (by omega) t)) ↔
      ∃ α γ : ℝ, IsComplexityAlgebraClosedFin D b α γ :=
  ⟨fun hsat ↦ let ⟨α, γ, hcl, _⟩ := prop_nec_fin hD hb hsat; ⟨α, γ, hcl⟩,
   fun ⟨_, _, hcl⟩ t ↦ prop_suff_fin (by omega) hb.toIsLanczosSeq hcl t⟩

/-- Saturation of the dispersion bound on finite dimension $D \ge 2$ is equivalent to quadratic
Lanczos growth (`KCbound.tex:805, 933`). -/
theorem saturation_iff_exists_isQuadraticLanczos {D : ℕ} (hD : 2 ≤ D)
    {b : ℕ → ℝ} (hb : IsStrictLanczosSeq (D : ℕ∞) b) :
    (∀ t : ℝ, |deriv (krylovComplexityFin D b (by omega)) t| =
      2 * b 1 * QuantumInformation.stdDev (complexityOpFin D) (krylovStateFin D b (by omega) t)) ↔
      ∃ α γ : ℝ, IsQuadraticLanczos (D : ℕ∞) b α γ := by
  rw [saturation_iff_exists_isComplexityAlgebraClosedFin hD hb]
  exact exists_congr fun α ↦ exists_congr fun γ ↦
    isComplexityAlgebraClosedFin_iff_isQuadraticLanczos hb.toIsLanczosSeq α γ

/-- Three-way equivalence (`KCbound.tex:933`): for strict finite-dimensional Lanczos sequences
with $D \ge 2$, dispersion-bound saturation, complexity algebra closure, and quadratic Lanczos
growth are equivalent. Its infinite-dimensional counterpart `equivalence_theorem_inf` is
formalized in `EquivalenceInf.lean`. -/
theorem equivalence_theorem_fin {D : ℕ} (hD : 2 ≤ D) {b : ℕ → ℝ}
    (hb : IsStrictLanczosSeq (D : ℕ∞) b) :
    List.TFAE
      [∀ t : ℝ, |deriv (krylovComplexityFin D b (by omega)) t| =
        2 * b 1 * QuantumInformation.stdDev (complexityOpFin D) (krylovStateFin D b (by omega) t),
       ∃ α γ : ℝ, IsComplexityAlgebraClosedFin D b α γ,
       ∃ α γ : ℝ, IsQuadraticLanczos (D : ℕ∞) b α γ] := by
  tfae_have 1 ↔ 2 := saturation_iff_exists_isComplexityAlgebraClosedFin hD hb
  tfae_have 1 ↔ 3 := saturation_iff_exists_isQuadraticLanczos hD hb
  tfae_finish

/-- Remark 1 (`KCbound.tex:935, 938`): under saturation on strict finite dimension $D \ge 2$,
with $\gamma = 2 b_1^2 > 0$, $\alpha = -\frac{2\gamma}{D - 1}$, and
$\omega = \sqrt{\frac{\gamma}{2(D - 1)}}$, we have $K(t) = (D - 1)\sin^2(\omega t)$ and
$b_n = \omega\sqrt{n(D - n)}$ for all $n \le D$ ($\mathrm{SU}(2)$ representation of spin
$j = \frac{D - 1}{2}$). -/
theorem remark1_complexity_of_saturated_fin {D : ℕ} (hD : 2 ≤ D) {b : ℕ → ℝ}
    (hb : IsStrictLanczosSeq (D : ℕ∞) b)
    (hsat : ∀ t : ℝ, |deriv (krylovComplexityFin D b (by omega)) t| =
      2 * b 1 * QuantumInformation.stdDev (complexityOpFin D) (krylovStateFin D b (by omega) t)) :
    let γ : ℝ := 2 * b 1 ^ 2
    let ω : ℝ := Real.sqrt (γ / (2 * ((D : ℝ) - 1)))
    0 < γ ∧
      (∀ t : ℝ, krylovComplexityFin D b (by omega) t = ((D : ℝ) - 1) * Real.sin (ω * t) ^ 2) ∧
      (∀ n : ℕ, n ≤ D → b n = ω * Real.sqrt ((n : ℝ) * ((D : ℝ) - n))) := by
  obtain ⟨α, γ', hclosed, hq⟩ := prop_nec_fin hD hb hsat
  have hγ_eq : γ' = 2 * b 1 ^ 2 :=
    gamma_eq_two_mul_b_one_sq (by exact_mod_cast (by omega : 0 < D)) hb.toIsLanczosSeq.b_zero hq
  subst hγ_eq
  have hγpos : 0 < 2 * b 1 ^ 2 := gamma_pos_of_isStrictLanczosSeq (by exact_mod_cast hD) hb hq
  have hα : α = -(2 * (2 * b 1 ^ 2)) / ((D : ℝ) - 1) :=
    alpha_eq_neg_two_gamma_div hD hb.toIsLanczosSeq hq
  refine ⟨hγpos, fun t ↦ krylovComplexityFin_neg_of_isComplexityAlgebraClosedFin hD hb hclosed t,
    fun n hn ↦ ?_⟩
  rw [b_eq_sqrt_of_isQuadraticLanczos hb.toIsLanczosSeq hq (by exact_mod_cast hn), hα]
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (D : ℝ) - 1 ≠ 0 := by linarith
  have hident : (1 / 4 : ℝ) * (-(2 * (2 * b 1 ^ 2)) / ((D : ℝ) - 1)) * (n : ℝ) * ((n : ℝ) - 1) +
      (1 / 2 : ℝ) * (2 * b 1 ^ 2) * (n : ℝ) =
      (2 * b 1 ^ 2 / (2 * ((D : ℝ) - 1))) * ((n : ℝ) * ((D : ℝ) - n)) := by
    field_simp [hD1]; ring
  have hn_le : (n : ℝ) ≤ D := by exact_mod_cast hn
  rw [hident, Real.sqrt_mul (div_nonneg (by positivity) (by linarith))]

/-- Remark 2 (`KCbound.tex:938`): Lanczos nonnegativity ($b_n \ge 0$ and $b_D = 0$ when finite)
implies $\gamma \ge 0$, $\alpha \ge -\frac{2\gamma}{n - 1}$ for all $2 \le n \le D$, and
$\alpha \ge 0$ when $D = \infty$. -/
theorem remark2_bounds_of_isQuadraticLanczos {D : ℕ∞} (hD : 0 < D) {b : ℕ → ℝ}
    (hb : IsLanczosSeq D b) {α γ : ℝ} (hq : IsQuadraticLanczos D b α γ) :
    0 ≤ γ ∧
      (∀ n : ℕ, 2 ≤ n → (n : ℕ∞) ≤ D → -(2 * γ) / ((n : ℝ) - 1) ≤ α) ∧
      (D = ⊤ → 0 ≤ α) := by
  have hγ : 0 ≤ γ := by
    rw [gamma_eq_two_mul_b_one_sq hD hb.b_zero hq]
    positivity
  refine ⟨hγ, fun n hn2 hnD ↦ ?_, fun htop ↦ ?_⟩
  · have hsq := (isQuadraticLanczos_iff_sq_eq hb α γ).mp hq n hnD
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hb2 : 0 ≤ b n ^ 2 := sq_nonneg (b n)
    rw [hsq] at hb2
    have hlin : 0 ≤ α * ((n : ℝ) - 1) + 2 * γ := by
      have hmul : 0 ≤ (n : ℝ) * (α * ((n : ℝ) - 1) + 2 * γ) := by linarith
      exact nonneg_of_mul_nonneg_right hmul hn0
    rw [div_le_iff₀ hn1]; linarith
  · subst htop
    exact alpha_nonneg_of_isQuadraticLanczos_top hb hq

end

end Papers.arxiv_2202_05006
