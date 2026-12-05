module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "Non-Archimedean Welch Bounds and Non-Archimedean Zauner Conjecture",
   arXiv:2210.07062 (v1), https://arxiv.org/abs/2210.07062. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07062.ClassicalBukhCoxBound
public import Papers.arxiv_2210_07062.ClassicalExponentialBound
public import Papers.arxiv_2210_07062.ClassicalWelch
public import Papers.arxiv_2210_07062.NonArchWelch

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Non-Archimedean Zauner Conjecture and Equiangular Line Problem (`arXiv:2210.07062v1`, Section 3)

This module formalizes the non-Archimedean questions and conjectures in Section 3 of
K. Mahesh Krishna, *"Non-Archimedean Welch Bounds and Non-Archimedean Zauner Conjecture"*
(`arXiv:2210.07062v1`):

1. **Equality case of the first-order non-Archimedean Welch bound (Question 3.1, `\label{Q1}`)**:
   `IsNonArchWelchEqualityPair` characterizes pairs $(d, n)$ admitting unit vectors
   $\tau_1, \dots, \tau_n \in \mathbb{K}^d$ with diagonalizable frame operator $S_\tau$ and
   equality in Theorem 2.1. We prove realization for all $1 \le n \le d$
   (`isNonArchWelchEqualityPair_of_le`) and for $d = 1$ and all $n \ge 1$
   (`isNonArchWelchEqualityPair_one`).
2. **Non-Archimedean Zauner Conjecture (Conjecture 3.2, `\label{NZ}`)**:
   We formalize `NonArchimedeanZaunerConjectureFor` and `NonArchimedeanZaunerConjecture` with
   $n = d^2$ from Question 3.1 (and prove in `norm_natCast_eq_sq_norm_of_hasSumSqNormEqMax`
   that under `\eqref{FU}`, $|n| = |d^2| = 1$ for all $d, n \ge 1$), show that it implies
   `IsNonArchWelchEqualityPair K d (d ^ 2)`, and prove it unconditionally for $d = 1$
   (`nonArchimedeanZaunerConjectureFor_one`) and for $d = 2$ over $\mathbb{R}(\!(X)\!)$
   (`nonArchimedeanZaunerConjectureFor_two_laurentSeries_real`).
3. **Classical frame bounds and non-Archimedean higher-distance / equiangular problems
   (Theorem 3.4, Questions 3.5 & 3.6, `\label{LEVENSTEINBOUND}`, `\label{EQUI}`)**:
   `classical_frame_bounds` packages all four classical lower bounds of Theorem 3.4
   (Bukh–Cox, Orthoplex/Rankin, Levenstein, and Exponential) proved in `ClassicalFrameBounds`,
   `ClassicalBukhCoxBound`, and `ClassicalExponentialBound`.
   Using a residue-field Gram-matrix argument over any ultrametric field satisfying `\eqref{FU}`,
   we prove that unit vectors $\tau_1, \dots, \tau_n \in \mathbb{K}^d$ with
   $\|\langle \tau_j, \tau_k \rangle\| < 1$ for all $j \neq k$ must satisfy $n \le d$
   (`card_le_dim_of_norm_inner_lt_one`). Consequently, whenever $n > d \ge 1$, the maximum
   off-diagonal inner-product norm equals $1$ (`max_offDiag_norm_eq_one_of_gt_dim`,
   `offDiagMax_norm_eq_one_of_gt_dim`), resolving Question 3.5 in the affirmative for any
   real-valued lower bound in $[0, 1]$ (`offDiagMax_norm_ge_of_le_one`), and specifically for all
   four bounds (`offDiagMax_norm_ge_bukhCox_and_levenstein`,
   `offDiagMax_norm_ge_orthoplex_and_exponential`). For Question 3.6 (`IsNonArchEquiangular`), we
   prove both unboundedness at $a = 1, \gamma = 1$ (`exists_isNonArchEquiangular_one_one`) and the
   sharp dimension bound $n \le d$ whenever $a = 1$ and $\gamma < 1$
   (`card_le_dim_of_isNonArchEquiangular_one_lt_one`).

## Main declarations

- `Papers.arxiv_2210_07062.IsNonArchWelchEqualityPair`
- `Papers.arxiv_2210_07062.isNonArchWelchEqualityPair_iff`
- `Papers.arxiv_2210_07062.isNonArchWelchEqualityPair_of_le`
- `Papers.arxiv_2210_07062.isNonArchWelchEqualityPair_one`
- `Papers.arxiv_2210_07062.norm_natCast_eq_sq_norm_of_hasSumSqNormEqMax`
- `Papers.arxiv_2210_07062.NonArchimedeanZaunerConjectureFor`
- `Papers.arxiv_2210_07062.NonArchimedeanZaunerConjecture`
- `Papers.arxiv_2210_07062.nonArchimedeanZaunerConjectureFor_imp_equalityPair`
- `Papers.arxiv_2210_07062.nonArchimedeanZaunerConjectureFor_one`
- `Papers.arxiv_2210_07062.nonArchimedeanZaunerConjectureFor_two_laurentSeries_real`
- `Papers.arxiv_2210_07062.card_le_dim_of_norm_inner_lt_one`
- `Papers.arxiv_2210_07062.max_offDiag_norm_eq_one_of_gt_dim`
- `Papers.arxiv_2210_07062.offDiagMax_norm_eq_one_of_gt_dim`
- `Papers.arxiv_2210_07062.offDiagMax_norm_ge_of_le_one`
- `Papers.arxiv_2210_07062.offDiagMax_norm_ge_orthoplex_and_exponential`
- `Papers.arxiv_2210_07062.offDiagMax_norm_ge_bukhCox_and_levenstein`
- `Papers.arxiv_2210_07062.classical_frame_bounds`
- `Papers.arxiv_2210_07062.IsNonArchEquiangular`
- `Papers.arxiv_2210_07062.isNonArchEquiangular_iff`
- `Papers.arxiv_2210_07062.exists_isNonArchEquiangular_one_one`
- `Papers.arxiv_2210_07062.card_le_dim_of_isNonArchEquiangular_one_lt_one`

## Source correspondence

- Question 3.1 (`\label{Q1}`, `WELCH.tex:222-232`):
  `Papers.arxiv_2210_07062.IsNonArchWelchEqualityPair`,
  `Papers.arxiv_2210_07062.isNonArchWelchEqualityPair_of_le`,
  `Papers.arxiv_2210_07062.isNonArchWelchEqualityPair_one`.
- Conjecture 3.2 (`\label{NZ}`, `WELCH.tex:234-244`):
  `Papers.arxiv_2210_07062.norm_natCast_eq_sq_norm_of_hasSumSqNormEqMax`,
  `Papers.arxiv_2210_07062.NonArchimedeanZaunerConjectureFor`,
  `Papers.arxiv_2210_07062.NonArchimedeanZaunerConjecture`,
  `Papers.arxiv_2210_07062.nonArchimedeanZaunerConjectureFor_imp_equalityPair`,
  `Papers.arxiv_2210_07062.nonArchimedeanZaunerConjectureFor_one`,
  `Papers.arxiv_2210_07062.nonArchimedeanZaunerConjectureFor_two_laurentSeries_real`.
- Theorem 3.4 (`\label{LEVENSTEINBOUND}`, `WELCH.tex:256-276`):
  `Papers.arxiv_2210_07062.classical_frame_bounds`.
- Question 3.5 (`WELCH.tex:278-286`):
  `Papers.arxiv_2210_07062.card_le_dim_of_norm_inner_lt_one`,
  `Papers.arxiv_2210_07062.max_offDiag_norm_eq_one_of_gt_dim`,
  `Papers.arxiv_2210_07062.offDiagMax_norm_eq_one_of_gt_dim`,
  `Papers.arxiv_2210_07062.offDiagMax_norm_ge_of_le_one`,
  `Papers.arxiv_2210_07062.offDiagMax_norm_ge_orthoplex_and_exponential`,
  `Papers.arxiv_2210_07062.offDiagMax_norm_ge_bukhCox_and_levenstein`.
- Question 3.6 (`\label{EQUI}`, `WELCH.tex:288-295`):
  `Papers.arxiv_2210_07062.IsNonArchEquiangular`,
  `Papers.arxiv_2210_07062.exists_isNonArchEquiangular_one_one`,
  `Papers.arxiv_2210_07062.card_le_dim_of_isNonArchEquiangular_one_lt_one`.
-/

@[expose] public section

open scoped Valued

namespace Papers.arxiv_2210_07062

/-! ### 1. Question 3.1: Equality Case of the First-Order Non-Archimedean Welch Bound -/

section Question31

/-- **First-Order Non-Archimedean Welch Bound Equality Condition**: pair $(d, n)$ admits vectors
$\tau_1, \dots, \tau_n \in \mathbb{K}^d$ with $\langle \tau_j, \tau_j \rangle = 1$,
diagonalizable frame operator $S_\tau$, and equality in the first-order non-Archimedean Welch
bound:
$\max_{1 \le j, k \le n, j \neq k} \{|n|, |\langle \tau_j, \tau_k \rangle|^2\} = |n|^2 / |d|$. -/
def IsNonArchWelchEqualityPair (K : Type*) [NormedField K] (d n : ℕ) : Prop :=
  ∃ τ : Fin n → (Fin d → K),
    (∀ j : Fin n, stdNonArchInner K d (τ j) (τ j) = 1) ∧
    (⨆ μ : K, Module.End.eigenspace (stdFrameOperator K d τ) μ) = ⊤ ∧
    nonArchWelchMax ‖(n : K)‖ (fun j k ↦ ‖stdNonArchInner K d (τ j) (τ k)‖ ^ 2) =
      ‖(n : K)‖ ^ 2 / ‖(d : K)‖

/-- Definitional unfolding of `IsNonArchWelchEqualityPair`. -/
theorem isNonArchWelchEqualityPair_iff (K : Type*) [NormedField K] (d n : ℕ) :
    IsNonArchWelchEqualityPair K d n ↔
      ∃ τ : Fin n → (Fin d → K),
        (∀ j : Fin n, stdNonArchInner K d (τ j) (τ j) = 1) ∧
        (⨆ μ : K, Module.End.eigenspace (stdFrameOperator K d τ) μ) = ⊤ ∧
        nonArchWelchMax ‖(n : K)‖ (fun j k ↦ ‖stdNonArchInner K d (τ j) (τ k)‖ ^ 2) =
          ‖(n : K)‖ ^ 2 / ‖(d : K)‖ :=
  Iff.rfl

/-- Realization of `IsNonArchWelchEqualityPair` for all $1 \le n \le d$ via the first $n$
standard basis vectors of $\mathbb{K}^d$. -/
theorem isNonArchWelchEqualityPair_of_le {K : Type*} [NormedField K]
    (hFU : HasSumSqNormEqMax K) {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) :
    IsNonArchWelchEqualityPair K d n := by
  classical
  let τ : Fin n → (Fin d → K) :=
    fun j ↦ Pi.single (M := fun _ : Fin d ↦ K) ⟨j.1, by omega⟩ (1 : K)
  have hinner : ∀ j k : Fin n, stdNonArchInner K d (τ j) (τ k) = if j = k then 1 else 0 := by
    intro j k
    simp only [stdNonArchInner_apply, τ]
    rw [Finset.sum_eq_single ⟨j.1, by omega⟩]
    · simp only [Pi.single_eq_same, one_mul]
      by_cases hjk : j = k
      · subst hjk
        simp
      · have hne : (⟨j.1, by omega⟩ : Fin d) ≠ ⟨k.1, by omega⟩ :=
          fun h ↦ hjk (Fin.ext (Fin.mk.inj h))
        simp [Pi.single_eq_of_ne hne, hjk]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  refine ⟨τ, fun j ↦ by simp [hinner j j], ?_, ?_⟩
  · rw [iSup_eigenspace_eq_top_iff_exists_eigenbasis (d := d) (by simp)]
    refine ⟨Pi.basisFun K (Fin d), fun i : Fin d ↦ if i.1 < n then (1 : K) else 0, fun i ↦ ?_⟩
    funext m
    simp only [Pi.basisFun_apply, frameOperator_apply, stdNonArchInner_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ j : Fin n,
        (∑ l : Fin d, Pi.single (M := fun _ : Fin d ↦ K) i (1 : K) l * τ j l) * τ j m =
          if j.1 = i.1 then (if m = i then (1 : K) else 0) else 0 := by
      intro j
      rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp [Pi.single_eq_of_ne hl])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      simp only [Pi.single_eq_same, one_mul, τ]
      by_cases hji : j.1 = i.1
      · have hij : (⟨j.1, by omega⟩ : Fin d) = i := Fin.ext hji
        rw [hij, ite_eq_left hji]
        by_cases hmi : m = i
        · subst hmi
          simp
        · simp [hmi]
      · have hij : (⟨j.1, by omega⟩ : Fin d) ≠ i := Fin.ne_of_val_ne hji
        rw [ite_eq_right hji, Pi.single_eq_of_ne hij.symm, zero_mul]
    simp_rw [hterm]
    by_cases hin : i.1 < n
    · rw [ite_eq_left hin, Finset.sum_eq_single ⟨i.1, hin⟩]
      · simp [Pi.single_apply]
      · intro j _ hj
        have hji : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h)
        simp [hji]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right hin]
      have hzero : ∀ j : Fin n,
          (if j.1 = i.1 then (if m = i then (1 : K) else 0) else 0) = 0 := by
        intro j
        have hji : j.1 ≠ i.1 := by omega
        simp [hji]
      simp_rw [hzero]
      simp
  · have hn_norm : ‖(n : K)‖ = 1 := norm_natCast_eq_one_of_hasSumSqNormEqMax hFU hn
    have hd_norm : ‖(d : K)‖ = 1 := norm_natCast_eq_one_of_hasSumSqNormEqMax hFU (hn.trans hnd)
    rw [hn_norm, hd_norm]
    refine le_antisymm ?_ ?_
    · rw [nonArchWelchMax_le_iff]
      refine ⟨by norm_num, fun j k hjk ↦ ?_⟩
      simp [hinner j k, hjk]
    · exact (by norm_num : (1 : ℝ) ^ 2 / 1 ≤ 1).trans (le_nonArchWelchMax_diag _ _)

/-- Realization of `IsNonArchWelchEqualityPair` for $d = 1$ and all $n \ge 1$ via constant unit
vectors $\tau_j = (1) \in \mathbb{K}^1$. -/
theorem isNonArchWelchEqualityPair_one {K : Type*} [NormedField K]
    (hFU : HasSumSqNormEqMax K) {n : ℕ} (hn : 1 ≤ n) :
    IsNonArchWelchEqualityPair K 1 n := by
  let τ : Fin n → (Fin 1 → K) := fun _ _ ↦ 1
  have hinner : ∀ j k : Fin n, stdNonArchInner K 1 (τ j) (τ k) = 1 := by
    intro j k
    simp [stdNonArchInner_apply, τ]
  refine ⟨τ, fun j ↦ hinner j j, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    refine Submodule.mem_iSup_of_mem (n : K) (Module.End.mem_eigenspace_iff.mpr ?_)
    funext i
    fin_cases i
    simp [frameOperator_apply, stdNonArchInner_apply, τ]
  · have hn_norm : ‖(n : K)‖ = 1 := norm_natCast_eq_one_of_hasSumSqNormEqMax hFU hn
    rw [hn_norm]
    simp only [Nat.cast_one, norm_one, one_pow, div_one]
    refine le_antisymm ?_ ?_
    · rw [nonArchWelchMax_le_iff]
      refine ⟨by norm_num, fun j k _ ↦ ?_⟩
      simp [hinner j k]
    · exact le_nonArchWelchMax_diag _ _

end Question31

/-! ### 2. Non-Archimedean Zauner Conjecture -/

section ZaunerConjecture

/-- Under Equation `\eqref{FU}`, every pair of positive natural numbers $d, n \ge 1$
satisfies $|n| = |d^2| = 1$, so taking $n = d^2$ in item (iii) of Conjecture 3.2 agrees
with any $n \in \mathbb{N} = \{1, 2, \dots\}$. -/
theorem norm_natCast_eq_sq_norm_of_hasSumSqNormEqMax {K : Type*} [NormedField K]
    (hFU : HasSumSqNormEqMax K) {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ‖(n : K)‖ = ‖((d ^ 2 : ℕ) : K)‖ := by
  rw [norm_natCast_eq_one_of_hasSumSqNormEqMax hFU hn,
    norm_natCast_eq_one_of_hasSumSqNormEqMax hFU (Nat.one_le_pow 2 d hd)]

/-- **Non-Archimedean Zauner Conjecture** for dimension $d$ (with $n = d^2$ matching
Question 3.1): there exist $\tau_1, \dots, \tau_{d^2} \in \mathbb{K}^d$ with
$\langle \tau_j, \tau_j \rangle = 1$, diagonalizable frame operator $S_\tau$, and
$|\langle \tau_j, \tau_k \rangle|^2 = |d^2|$ for all $j \neq k$. -/
def NonArchimedeanZaunerConjectureFor (K : Type*) [NormedField K] (d : ℕ) : Prop :=
  ∃ τ : Fin (d ^ 2) → (Fin d → K),
    (∀ j : Fin (d ^ 2), stdNonArchInner K d (τ j) (τ j) = 1) ∧
    (⨆ μ : K, Module.End.eigenspace (stdFrameOperator K d τ) μ) = ⊤ ∧
    ∀ j k : Fin (d ^ 2), j ≠ k →
      ‖stdNonArchInner K d (τ j) (τ k)‖ ^ 2 = ‖((d ^ 2 : ℕ) : K)‖

/-- **Non-Archimedean Zauner Conjecture** across all dimensions $d \ge 1$. -/
def NonArchimedeanZaunerConjecture (K : Type*) [NormedField K] : Prop :=
  ∀ d : ℕ, 1 ≤ d → NonArchimedeanZaunerConjectureFor K d

/-- Under `HasSumSqNormEqMax K`, `NonArchimedeanZaunerConjectureFor K d` ($d \ge 1$) implies
`IsNonArchWelchEqualityPair K d (d ^ 2)`. -/
theorem nonArchimedeanZaunerConjectureFor_imp_equalityPair {K : Type*} [NormedField K]
    (hFU : HasSumSqNormEqMax K) {d : ℕ} (hd : 1 ≤ d)
    (hZ : NonArchimedeanZaunerConjectureFor K d) :
    IsNonArchWelchEqualityPair K d (d ^ 2) := by
  obtain ⟨τ, hunit, hdiag, hoff⟩ := hZ
  refine ⟨τ, hunit, hdiag, ?_⟩
  have hd_norm : ‖(d : K)‖ = 1 := norm_natCast_eq_one_of_hasSumSqNormEqMax hFU hd
  have hd2_norm : ‖((d ^ 2 : ℕ) : K)‖ = 1 :=
    norm_natCast_eq_one_of_hasSumSqNormEqMax hFU (Nat.one_le_pow 2 d hd)
  rw [hd_norm, hd2_norm]
  refine le_antisymm ?_ ?_
  · rw [nonArchWelchMax_le_iff]
    refine ⟨by norm_num, fun j k hjk ↦ ?_⟩
    rw [hoff j k hjk, hd2_norm]
    norm_num
  · exact (by norm_num : (1 : ℝ) ^ 2 / 1 ≤ 1).trans (le_nonArchWelchMax_diag _ _)

/-- Unconditional proof of the Non-Archimedean Zauner Conjecture in dimension $d = 1$
over any normed field. -/
theorem nonArchimedeanZaunerConjectureFor_one {K : Type*} [NormedField K] :
    NonArchimedeanZaunerConjectureFor K 1 := by
  let τ : Fin (1 ^ 2) → (Fin 1 → K) := fun _ _ ↦ 1
  refine ⟨τ, fun j ↦ by simp [stdNonArchInner_apply, τ], ?_, fun j k _ ↦ ?_⟩
  · rw [eq_top_iff]
    intro x _
    refine Submodule.mem_iSup_of_mem ((1 ^ 2 : ℕ) : K) (Module.End.mem_eigenspace_iff.mpr ?_)
    funext i
    fin_cases i
    simp [frameOperator_apply, stdNonArchInner_apply, τ]
  · simp [stdNonArchInner_apply, τ]

private noncomputable def constLaurent (r : ℝ) : LaurentSeries ℝ :=
  HahnSeries.single 0 r

private lemma constLaurent_zero : constLaurent 0 = 0 := by
  ext
  simp [constLaurent]

private lemma constLaurent_one : constLaurent 1 = 1 := rfl

private lemma constLaurent_add (a b : ℝ) :
    constLaurent (a + b) = constLaurent a + constLaurent b :=
  HahnSeries.single_add 0 a b

private lemma constLaurent_mul (a b : ℝ) :
    constLaurent (a * b) = constLaurent a * constLaurent b := by
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [constLaurent]
  · simp [constLaurent, hm]

private lemma norm_constLaurent_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    ‖constLaurent r‖ = 1 := by
  rw [Valued.toNormedField.norm_eq_one_iff]
  have hle0 : Valued.v (constLaurent r) ≤ WithZero.exp (-(0 : ℤ)) := by
    rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    intro m hm
    have hm0 : m ≠ 0 := by omega
    simp [constLaurent, hm0]
  have hnot_le1 : ¬ (Valued.v (constLaurent r) ≤ WithZero.exp (-(1 : ℤ))) := by
    intro hle
    have h0 := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ℝ).mp hle 0 (by omega)
    simp [constLaurent, hr] at h0
  have hgt : WithZero.exp (-(1 : ℤ)) < Valued.v (constLaurent r) := lt_of_not_ge hnot_le1
  have hnz : Valued.v (constLaurent r) ≠ 0 := by
    intro h0
    rw [h0] at hgt
    exact not_lt_zero hgt
  set k : ℤ := WithZero.log (Valued.v (constLaurent r))
  have hk : Valued.v (constLaurent r) = WithZero.exp k := (WithZero.exp_log hnz).symm
  rw [hk, WithZero.exp_le_exp] at hle0
  rw [hk, WithZero.exp_lt_exp] at hgt
  have hk0 : k = 0 := by omega
  rw [hk, hk0]
  rfl

private noncomputable def zaunerRealVec (j : Fin 4) : Fin 2 → ℝ :=
  match j with
  | 0 => ![1, 0]
  | 1 => ![3 / 5, 4 / 5]
  | 2 => ![5 / 13, 12 / 13]
  | 3 => ![8 / 17, 15 / 17]

/-- Realization of the repaired Non-Archimedean Zauner Conjecture in dimension $d = 2$ over
$\mathbb{R}(\!(X)\!)$ (`LaurentSeries ℝ`), constructed from four rational-slope unit vectors
embedded as constant Laurent series. -/
theorem nonArchimedeanZaunerConjectureFor_two_laurentSeries_real :
    NonArchimedeanZaunerConjectureFor (LaurentSeries ℝ) 2 := by
  let τ : Fin (2 ^ 2) → (Fin 2 → LaurentSeries ℝ) := fun j i ↦ constLaurent (zaunerRealVec j i)
  have hinner_real : ∀ j k : Fin 4,
      stdNonArchInner (LaurentSeries ℝ) 2 (τ j) (τ k) =
        constLaurent (∑ i : Fin 2, zaunerRealVec j i * zaunerRealVec k i) := by
    intro j k
    simp only [stdNonArchInner_apply, τ, Fin.sum_univ_two, constLaurent_add, constLaurent_mul]
  have hunit_real : ∀ j : Fin 4, (∑ i : Fin 2, zaunerRealVec j i * zaunerRealVec j i) = 1 := by
    intro j
    fin_cases j <;> simp [zaunerRealVec, Fin.sum_univ_two] <;> norm_num
  have hoff_real : ∀ j k : Fin 4, j ≠ k →
      (∑ i : Fin 2, zaunerRealVec j i * zaunerRealVec k i) ≠ 0 := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;>
      first
      | exact absurd rfl hjk
      | (simp only [zaunerRealVec, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one]; norm_num)
  have h4_norm : ‖((2 ^ 2 : ℕ) : LaurentSeries ℝ)‖ = 1 :=
    norm_natCast_eq_one_of_hasSumSqNormEqMax hasSumSqNormEqMax_laurentSeries_real (by omega)
  refine ⟨τ, fun j ↦ ?_, ?_, fun j k hjk ↦ ?_⟩
  · rw [hinner_real j j, hunit_real j, constLaurent_one]
  · set a₀ : ℝ := ∑ j : Fin 4, zaunerRealVec j 0 * zaunerRealVec j 0
    set b₀ : ℝ := ∑ j : Fin 4, zaunerRealVec j 0 * zaunerRealVec j 1
    set c₀ : ℝ := ∑ j : Fin 4, zaunerRealVec j 1 * zaunerRealVec j 1
    have hb₀_pos : 0 < b₀ := by
      dsimp only [b₀]
      simp [Fin.sum_univ_four, zaunerRealVec]
      norm_num
    set disc : ℝ := (a₀ - c₀) ^ 2 + 4 * b₀ ^ 2
    have hdisc_pos : 0 < disc := by positivity
    set s : ℝ := Real.sqrt disc
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
    have hs_sq : s ^ 2 = (a₀ - c₀) ^ 2 + 4 * b₀ ^ 2 := Real.sq_sqrt hdisc_pos.le
    set lam₁ : ℝ := (a₀ + c₀ + s) / 2
    set lam₂ : ℝ := (a₀ + c₀ - s) / 2
    have hchar₁ : b₀ ^ 2 + c₀ * (lam₁ - a₀) = lam₁ * (lam₁ - a₀) := by
      dsimp only [lam₁]
      linear_combination -(1 / 4 : ℝ) * hs_sq
    have hchar₂ : b₀ ^ 2 + c₀ * (lam₂ - a₀) = lam₂ * (lam₂ - a₀) := by
      dsimp only [lam₂]
      linear_combination -(1 / 4 : ℝ) * hs_sq
    have hframe_eval : ∀ x : Fin 2 → LaurentSeries ℝ,
        stdFrameOperator (LaurentSeries ℝ) 2 τ x 0 =
          constLaurent a₀ * x 0 + constLaurent b₀ * x 1 ∧
        stdFrameOperator (LaurentSeries ℝ) 2 τ x 1 =
          constLaurent b₀ * x 0 + constLaurent c₀ * x 1 := by
      intro x
      constructor
      · dsimp only [a₀, b₀]
        simp only [frameOperator_apply, stdNonArchInner_apply, τ, Fin.sum_univ_two,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        erw [Fin.sum_univ_four]
        rw [Fin.sum_univ_four, Fin.sum_univ_four]
        simp only [constLaurent_add, constLaurent_mul]
        ring
      · dsimp only [b₀, c₀]
        simp only [frameOperator_apply, stdNonArchInner_apply, τ, Fin.sum_univ_two,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        erw [Fin.sum_univ_four]
        rw [Fin.sum_univ_four, Fin.sum_univ_four]
        simp only [constLaurent_add, constLaurent_mul]
        ring
    let w₁ : Fin 2 → LaurentSeries ℝ := ![constLaurent b₀, constLaurent (lam₁ - a₀)]
    let w₂ : Fin 2 → LaurentSeries ℝ := ![constLaurent b₀, constLaurent (lam₂ - a₀)]
    have hw₁_eig : w₁ ∈ Module.End.eigenspace (stdFrameOperator (LaurentSeries ℝ) 2 τ)
        (constLaurent lam₁) := by
      rw [Module.End.mem_eigenspace_iff]
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]
        rw [(hframe_eval w₁).1]
        simp only [w₁, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
          smul_eq_mul, ← constLaurent_mul, ← constLaurent_add]
        congr 1; ring
      · simp only [Fin.mk_one, Fin.isValue]
        rw [(hframe_eval w₁).2]
        simp only [w₁, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
          smul_eq_mul, ← constLaurent_mul, ← constLaurent_add]
        exact congrArg constLaurent (by simpa only [sq] using hchar₁)
    have hw₂_eig : w₂ ∈ Module.End.eigenspace (stdFrameOperator (LaurentSeries ℝ) 2 τ)
        (constLaurent lam₂) := by
      rw [Module.End.mem_eigenspace_iff]
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]
        rw [(hframe_eval w₂).1]
        simp only [w₂, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
          smul_eq_mul, ← constLaurent_mul, ← constLaurent_add]
        congr 1; ring
      · simp only [Fin.mk_one, Fin.isValue]
        rw [(hframe_eval w₂).2]
        simp only [w₂, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
          smul_eq_mul, ← constLaurent_mul, ← constLaurent_add]
        exact congrArg constLaurent (by simpa only [sq] using hchar₂)
    have hb_nz : constLaurent b₀ ≠ 0 := by
      intro h0
      have := congrArg (fun f : LaurentSeries ℝ ↦ f.coeff 0) h0
      simp [constLaurent, hb₀_pos.ne'] at this
    have hs_nz : constLaurent s ≠ 0 := by
      intro h0
      have := congrArg (fun f : LaurentSeries ℝ ↦ f.coeff 0) h0
      simp [constLaurent, hs_pos.ne'] at this
    rw [eq_top_iff]
    intro x _
    let c₂ : LaurentSeries ℝ :=
      (constLaurent (lam₁ - a₀) * x 0 - constLaurent b₀ * x 1) / (constLaurent b₀ * constLaurent s)
    let c₁ : LaurentSeries ℝ := x 0 / constLaurent b₀ - c₂
    have hx_eq : x = c₁ • w₁ + c₂ • w₂ := by
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w₁, w₂,
          Matrix.cons_val_zero, c₁]
        have hmul : (x 0 / constLaurent b₀ - c₂) * constLaurent b₀ + c₂ * constLaurent b₀ =
            (x 0 / constLaurent b₀) * constLaurent b₀ := by ring
        rw [hmul, div_mul_cancel₀ _ hb_nz]
      · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w₁, w₂,
          Matrix.cons_val_one, Matrix.cons_val_zero, c₁, c₂]
        have hdiff : constLaurent (lam₁ - a₀) - constLaurent (lam₂ - a₀) = constLaurent s := by
          have hlam : lam₁ - a₀ = (lam₂ - a₀) + s := by dsimp only [lam₁, lam₂]; ring
          rw [hlam, constLaurent_add, add_sub_cancel_left]
        have h1 : (x 0 / constLaurent b₀ -
              (constLaurent (lam₁ - a₀) * x 0 - constLaurent b₀ * x 1) /
                (constLaurent b₀ * constLaurent s)) * constLaurent (lam₁ - a₀) +
            (constLaurent (lam₁ - a₀) * x 0 - constLaurent b₀ * x 1) /
              (constLaurent b₀ * constLaurent s) * constLaurent (lam₂ - a₀) =
            (x 0 / constLaurent b₀) * constLaurent (lam₁ - a₀) -
              ((constLaurent (lam₁ - a₀) * x 0 - constLaurent b₀ * x 1) /
                (constLaurent b₀ * constLaurent s)) *
                (constLaurent (lam₁ - a₀) - constLaurent (lam₂ - a₀)) := by ring
        rw [h1, hdiff]
        field_simp [hb_nz, hs_nz]
        ring
    rw [hx_eq]
    exact Submodule.add_mem _
      (Submodule.mem_iSup_of_mem (constLaurent lam₁) (Submodule.smul_mem _ c₁ hw₁_eig))
      (Submodule.mem_iSup_of_mem (constLaurent lam₂) (Submodule.smul_mem _ c₂ hw₂_eig))
  · rw [h4_norm, hinner_real j k, norm_constLaurent_of_ne_zero (hoff_real j k hjk), one_pow]

end ZaunerConjecture

/-! ### 3. Questions 3.5 and 3.6: Residue-Field Bound and Non-Archimedean Equiangular Lines -/

section EquiangularAndBounds

private def unitBallSubring (K : Type*) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x : K | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [norm_mul]
    nlinarith [norm_nonneg a, norm_nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

private def nonUnitIdeal (K : Type*) [NormedField K] [IsUltrametricDist K] :
    Ideal (unitBallSubring K) where
  carrier := {x : unitBallSubring K | ‖(x : K)‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact (IsUltrametricDist.norm_add_le_max (a : K) (b : K)).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [smul_eq_mul, Subring.coe_mul, norm_mul]
    have hc : ‖(c : K)‖ ≤ 1 := c.2
    nlinarith [norm_nonneg (c : K), norm_nonneg (x : K)]

private instance instIsMaximalNonUnitIdeal (K : Type*) [NormedField K] [IsUltrametricDist K] :
    (nonUnitIdeal K).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ ?_, fun J x _ hx hxJ ↦ ?_⟩
  · change ‖((1 : unitBallSubring K) : K)‖ < 1 at h1
    simp at h1
  · have hx_ge : 1 ≤ ‖(x : K)‖ := not_lt.mp hx
    have hx_eq : ‖(x : K)‖ = 1 := le_antisymm x.2 hx_ge
    have hx_nz : (x : K) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx_eq
      exact zero_ne_one hx_eq
    have hinv_le : ‖(x : K)⁻¹‖ ≤ 1 := by
      rw [norm_inv, hx_eq, inv_one]
    have hyx : (⟨(x : K)⁻¹, hinv_le⟩ : unitBallSubring K) * x = 1 := by
      ext
      simp [inv_mul_cancel₀ hx_nz]
    rw [← hyx]
    exact J.mul_mem_left _ hxJ

private noncomputable instance instFieldResidueField (K : Type*) [NormedField K]
    [IsUltrametricDist K] :
    Field (unitBallSubring K ⧸ nonUnitIdeal K) :=
  Ideal.Quotient.field (nonUnitIdeal K)

private lemma norm_coord_le_one_of_unit {K : Type*} [NormedField K]
    (hFU : HasSumSqNormEqMax K) {d n : ℕ} (hd : 1 ≤ d) (τ : Fin n → (Fin d → K))
    (hunit : ∀ j : Fin n, stdNonArchInner K d (τ j) (τ j) = 1) (j : Fin n) (i : Fin d) :
    ‖τ j i‖ ≤ 1 := by
  have hfu := hFU hd (τ j)
  have hsum : (∑ l : Fin d, τ j l ^ 2) = 1 := by
    simpa [stdNonArchInner_apply, sq] using hunit j
  rw [hsum, norm_one] at hfu
  have hle_max : ‖τ j i‖ ^ 2 ≤
      (Finset.univ.image fun l : Fin d ↦ ‖τ j l‖ ^ 2).max'
        ((Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)).image _) :=
    Finset.le_max' (Finset.univ.image fun l : Fin d ↦ ‖τ j l‖ ^ 2) (‖τ j i‖ ^ 2)
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  rw [← hfu] at hle_max
  nlinarith [norm_nonneg (τ j i)]

/-- **Residue-Field Orthogonality Bound**: over any ultrametric field $\mathbb{K}$ satisfying
Equation `\eqref{FU}`, if $\tau_1, \dots, \tau_n \in \mathbb{K}^d$ satisfy
$\langle \tau_j, \tau_j \rangle = 1$ for all $j$ and $\|\langle \tau_j, \tau_k \rangle\| < 1$ for
all $j \neq k$, then $n \le d$. -/
theorem card_le_dim_of_norm_inner_lt_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    (hFU : HasSumSqNormEqMax K) {d n : ℕ} (τ : Fin n → (Fin d → K))
    (hunit : ∀ j : Fin n, stdNonArchInner K d (τ j) (τ j) = 1)
    (hoff : ∀ j k : Fin n, j ≠ k → ‖stdNonArchInner K d (τ j) (τ k)‖ < 1) :
    n ≤ d := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Nat.zero_le d
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rcases eq_or_ne d 0 with rfl | hd0
    · exfalso
      have h0 := hunit ⟨0, hn⟩
      simp [stdNonArchInner_apply] at h0
    · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hcoord_le : ∀ (j : Fin n) (i : Fin d), ‖τ j i‖ ≤ 1 :=
        norm_coord_le_one_of_unit hFU hd τ hunit
      let 𝕜 := unitBallSubring K ⧸ nonUnitIdeal K
      let π : unitBallSubring K →+* 𝕜 := Ideal.Quotient.mk (nonUnitIdeal K)
      let τ₀ : Fin n → Fin d → unitBallSubring K := fun j i ↦ ⟨τ j i, hcoord_le j i⟩
      let w : Fin n → (Fin d → 𝕜) := fun j i ↦ π (τ₀ j i)
      have hw_gram : ∀ j l : Fin n, (∑ i : Fin d, w j i * w l i) = if j = l then 1 else 0 := by
        intro j l
        have hsum_coe : (∑ i : Fin d, τ₀ j i * τ₀ l i : unitBallSubring K).1 =
            stdNonArchInner K d (τ j) (τ l) := by
          simp [stdNonArchInner_apply, τ₀]
        have hπ_sum : (∑ i : Fin d, w j i * w l i) = π (∑ i : Fin d, τ₀ j i * τ₀ l i) := by
          simp [w, map_sum, map_mul]
        rw [hπ_sum]
        by_cases hjl : j = l
        · subst hjl
          rw [ite_eq_left rfl]
          have h1 : (∑ i : Fin d, τ₀ j i * τ₀ j i) = 1 := by
            ext
            rw [hsum_coe, hunit j]
            rfl
          rw [h1, map_one]
        · rw [ite_eq_right hjl]
          rw [← map_zero π]
          refine Ideal.Quotient.eq.mpr ?_
          rw [sub_zero]
          change ‖(∑ i : Fin d, τ₀ j i * τ₀ l i : unitBallSubring K).1‖ < 1
          rw [hsum_coe]
          exact hoff j l hjl
      have hw_li : LinearIndependent 𝕜 w := by
        rw [Fintype.linearIndependent_iff]
        intro c hc l
        have hdot : (∑ i : Fin d, (∑ j : Fin n, c j • w j) i * w l i) = 0 := by
          rw [hc]
          simp
        have hswap : (∑ i : Fin d, (∑ j : Fin n, c j • w j) i * w l i) =
            ∑ j : Fin n, c j * (∑ i : Fin d, w j i * w l i) := by
          simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hswap] at hdot
        simp_rw [hw_gram] at hdot
        simpa using hdot
      have hcard := hw_li.fintype_card_le_finrank
      rwa [Fintype.card_fin, Module.finrank_pi, Fintype.card_fin] at hcard

private lemma norm_sum_le_of_nonneg' {K ι : Type*} [SeminormedAddCommGroup K]
    [IsUltrametricDist K] {s : Finset ι} {f : ι → K} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- **Ultrametric Off-Diagonal Norm Saturation**: over any ultrametric field $\mathbb{K}$
satisfying `HasSumSqNormEqMax K`, whenever $n > d \ge 1$ and
$\tau_1, \dots, \tau_n \in \mathbb{K}^d$ satisfy $\langle \tau_j, \tau_j \rangle = 1$, every
off-diagonal inner product has norm $\le 1$ and there exists $j \neq k$ with
$\|\langle \tau_j, \tau_k \rangle\| = 1$. -/
theorem max_offDiag_norm_eq_one_of_gt_dim {K : Type*} [NormedField K] [IsUltrametricDist K]
    (hFU : HasSumSqNormEqMax K) {d n : ℕ} (hd : 1 ≤ d) (hdn : d < n)
    (τ : Fin n → (Fin d → K))
    (hunit : ∀ j : Fin n, stdNonArchInner K d (τ j) (τ j) = 1) :
    (∀ j k : Fin n, j ≠ k → ‖stdNonArchInner K d (τ j) (τ k)‖ ≤ 1) ∧
      ∃ j k : Fin n, j ≠ k ∧ ‖stdNonArchInner K d (τ j) (τ k)‖ = 1 := by
  have hcoord_le : ∀ (j : Fin n) (i : Fin d), ‖τ j i‖ ≤ 1 :=
    norm_coord_le_one_of_unit hFU hd τ hunit
  have hle1 : ∀ j k : Fin n, j ≠ k → ‖stdNonArchInner K d (τ j) (τ k)‖ ≤ 1 := by
    intro j k _
    rw [stdNonArchInner_apply]
    refine norm_sum_le_of_nonneg' zero_le_one fun i _ ↦ ?_
    rw [norm_mul]
    nlinarith [norm_nonneg (τ j i), norm_nonneg (τ k i), hcoord_le j i, hcoord_le k i]
  refine ⟨hle1, ?_⟩
  by_contra hno
  push Not at hno
  have hlt1 : ∀ j k : Fin n, j ≠ k → ‖stdNonArchInner K d (τ j) (τ k)‖ < 1 :=
    fun j k hjk ↦ lt_of_le_of_ne (hle1 j k hjk) (hno j k hjk)
  have hle := card_le_dim_of_norm_inner_lt_one hFU τ hunit hlt1
  omega

/-- Exact `offDiagMax` form of ultrametric off-diagonal norm saturation for $n > d \ge 1$:
$\max_{1 \le j, k \le n, j \neq k} \|\langle \tau_j, \tau_k \rangle\| = 1$. -/
theorem offDiagMax_norm_eq_one_of_gt_dim {K : Type*} [NormedField K] [IsUltrametricDist K]
    (hFU : HasSumSqNormEqMax K) {d n : ℕ} (hd : 1 ≤ d) (hdn : d < n)
    (τ : Fin n → (Fin d → K))
    (hunit : ∀ j : Fin n, stdNonArchInner K d (τ j) (τ j) = 1) :
    offDiagMax (by omega : 2 ≤ n) (fun j k ↦ ‖stdNonArchInner K d (τ j) (τ k)‖) = 1 := by
  obtain ⟨hle1, j₀, k₀, hjk₀, heq1⟩ := max_offDiag_norm_eq_one_of_gt_dim hFU hd hdn τ hunit
  refine le_antisymm ?_ ?_
  · exact (offDiagMax_le_iff (by omega : 2 ≤ n) _).mpr hle1
  · exact heq1 ▸ le_offDiagMax (by omega : 2 ≤ n)
      (fun j k ↦ ‖stdNonArchInner K d (τ j) (τ k)‖) hjk₀

/-- Affirmative resolution of Question 3.5 for every real lower bound $b \le 1$: when $n > d \ge 1$
and $\langle \tau_j, \tau_j \rangle = 1$,
$\max_{j \neq k} \|\langle \tau_j, \tau_k \rangle\| \ge b$. -/
theorem offDiagMax_norm_ge_of_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    (hFU : HasSumSqNormEqMax K) {d n : ℕ} (hd : 1 ≤ d) (hdn : d < n)
    (τ : Fin n → (Fin d → K))
    (hunit : ∀ j : Fin n, stdNonArchInner K d (τ j) (τ j) = 1)
    {b : ℝ} (hb : b ≤ 1) :
    b ≤ offDiagMax (by omega : 2 ≤ n) (fun j k ↦ ‖stdNonArchInner K d (τ j) (τ k)‖) := by
  rw [offDiagMax_norm_eq_one_of_gt_dim hFU hd hdn τ hunit]
  exact hb

/-- Concrete non-Archimedean counterparts of the Orthoplex/Rankin and Exponential lower bounds of
Theorem 3.4 (`\label{LEVENSTEINBOUND}`, Question 3.5(ii),(iv)) for $n > d \ge 2$. -/
theorem offDiagMax_norm_ge_orthoplex_and_exponential {K : Type*} [NormedField K]
    [IsUltrametricDist K] (hFU : HasSumSqNormEqMax K) {d n : ℕ} (hd : 2 ≤ d) (hdn : d < n)
    (τ : Fin n → (Fin d → K))
    (hunit : ∀ j : Fin n, stdNonArchInner K d (τ j) (τ j) = 1) :
    1 / Real.sqrt (d : ℝ) ≤
        offDiagMax (by omega : 2 ≤ n) (fun j k ↦ ‖stdNonArchInner K d (τ j) (τ k)‖) ∧
      exponentialLowerBound d n ≤
        offDiagMax (by omega : 2 ≤ n) (fun j k ↦ ‖stdNonArchInner K d (τ j) (τ k)‖) := by
  refine ⟨offDiagMax_norm_ge_of_le_one hFU (by omega) hdn τ hunit ?_,
    offDiagMax_norm_ge_of_le_one hFU (by omega) hdn τ hunit ?_⟩
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hd1
    exact div_le_one_of_le₀ hsqrt (Real.sqrt_nonneg _)
  · rw [exponentialLowerBound_def]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hrpow : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := Real.rpow_nonneg hn_pos.le _
    linarith

/-- Concrete non-Archimedean counterparts of the Bukh–Cox and Levenstein lower bounds of
Theorem 3.4 (`\label{LEVENSTEINBOUND}`, Question 3.5(i),(iii)) for $n > d \ge 1$, over any
reference classical scalar field `K₀` with `[RCLike K₀]`. -/
theorem offDiagMax_norm_ge_bukhCox_and_levenstein (K₀ : Type*) [RCLike K₀]
    {K : Type*} [NormedField K] [IsUltrametricDist K] (hFU : HasSumSqNormEqMax K)
    {d n : ℕ} (hd : 1 ≤ d) (hdn : d < n) (τ : Fin n → (Fin d → K))
    (hunit : ∀ j : Fin n, stdNonArchInner K d (τ j) (τ j) = 1) :
    bukhCoxLowerBound ((Module.finrank ℝ K₀ : ℝ) / 2) d n (gerzonBound K₀ (n - d)) ≤
        offDiagMax (by omega : 2 ≤ n) (fun j k ↦ ‖stdNonArchInner K d (τ j) (τ k)‖) ∧
      levensteinLowerBound ((Module.finrank ℝ K₀ : ℝ) / 2) d n ≤
        offDiagMax (by omega : 2 ≤ n) (fun j k ↦ ‖stdNonArchInner K d (τ j) (τ k)‖) :=
  ⟨offDiagMax_norm_ge_of_le_one hFU hd hdn τ hunit (bukhCoxLowerBound_le_one K₀ hd hdn),
   offDiagMax_norm_ge_of_le_one hFU hd hdn τ hunit
     (levensteinLowerBound_le_one (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hd hdn)⟩

/-- **Classical Frame Lower Bounds (Theorem 3.4, `\label{LEVENSTEINBOUND}`,
`WELCH.tex:256-276`)**: over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike K]`), with
$m = \dim_{\mathbb{R}}(\mathbb{K})/2$, any collection of $n \ge 2$ unit vectors
$\tau_1, \dots, \tau_n \in \mathbb{K}^d$ satisfies:
(i) the Bukh–Cox bound when $n > d$;
(ii) the Orthoplex/Rankin bound when $n > \mathcal{Z}(d, \mathbb{K})$;
(iii) the Levenstein bound when $n > \mathcal{Z}(d, \mathbb{K})$; and
(iv) the Exponential bound when $d \ge 2$. -/
theorem classical_frame_bounds {K : Type*} [RCLike K] {d n : ℕ} (hn2 : 2 ≤ n)
    (τ : Fin n → EuclideanSpace K (Fin d)) (hτ : ∀ j, ‖τ j‖ = 1) :
    (d < n →
      bukhCoxLowerBound ((Module.finrank ℝ K : ℝ) / 2) d n (gerzonBound K (n - d)) ≤
        offDiagMax hn2 (fun j k ↦ ‖inner K (τ j) (τ k)‖)) ∧
    (gerzonBound K d < n →
      1 / Real.sqrt (d : ℝ) ≤ offDiagMax hn2 (fun j k ↦ ‖inner K (τ j) (τ k)‖)) ∧
    (gerzonBound K d < n →
      levensteinLowerBound ((Module.finrank ℝ K : ℝ) / 2) d n ≤
        offDiagMax hn2 (fun j k ↦ ‖inner K (τ j) (τ k)‖)) ∧
    (2 ≤ d →
      exponentialLowerBound d n ≤ offDiagMax hn2 (fun j k ↦ ‖inner K (τ j) (τ k)‖)) :=
  ⟨fun hdn ↦ bukhCox_frame_bound hdn τ hτ,
   fun hn ↦ orthoplex_frame_bound hn τ hτ,
   fun hn ↦ levenstein_frame_bound hn τ hτ,
   fun hd ↦ exponential_frame_bound hd hn2 τ hτ⟩

/-- **Non-Archimedean Equiangular Line Problem**:
given $a \in \mathbb{K}$, $d \in \mathbb{N}$, $\gamma \in \mathbb{R}$, and $n \in \mathbb{N}$,
there exist vectors $\tau_1, \dots, \tau_n \in \mathbb{K}^d$ such that
$\langle \tau_j, \tau_j \rangle = a$ for all $1 \le j \le n$ and
$|\langle \tau_j, \tau_k \rangle|^2 = \gamma$ for all $1 \le j, k \le n$ with $j \neq k$. -/
def IsNonArchEquiangular (K : Type*) [NormedField K] (a : K) (d : ℕ) (γ : ℝ) (n : ℕ) : Prop :=
  ∃ τ : Fin n → (Fin d → K),
    (∀ j : Fin n, stdNonArchInner K d (τ j) (τ j) = a) ∧
    (∀ j k : Fin n, j ≠ k → ‖stdNonArchInner K d (τ j) (τ k)‖ ^ 2 = γ)

/-- Definitional unfolding of `IsNonArchEquiangular`. -/
theorem isNonArchEquiangular_iff (K : Type*) [NormedField K] (a : K) (d : ℕ) (γ : ℝ) (n : ℕ) :
    IsNonArchEquiangular K a d γ n ↔
      ∃ τ : Fin n → (Fin d → K),
        (∀ j : Fin n, stdNonArchInner K d (τ j) (τ j) = a) ∧
        (∀ j k : Fin n, j ≠ k → ‖stdNonArchInner K d (τ j) (τ k)‖ ^ 2 = γ) :=
  Iff.rfl

/-- Unboundedness of the non-Archimedean equiangular line count at $a = 1, \gamma = 1$:
for every $d \ge 1$ and every $n \in \mathbb{N}$, repeating the first standard basis vector yields
$n$ vectors in $\mathbb{K}^d$ with $\langle \tau_j, \tau_j \rangle = 1$ and
$|\langle \tau_j, \tau_k \rangle|^2 = 1$ for all $j \neq k$. -/
theorem exists_isNonArchEquiangular_one_one {K : Type*} [NormedField K]
    {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    IsNonArchEquiangular K 1 d 1 n := by
  classical
  let τ : Fin n → (Fin d → K) := fun _ ↦ Pi.single ⟨0, hd⟩ (1 : K)
  have hinner : ∀ j k : Fin n, stdNonArchInner K d (τ j) (τ k) = 1 := by
    intro j k
    simp only [stdNonArchInner_apply, τ]
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  exact ⟨τ, fun j ↦ hinner j j, fun j k _ ↦ by simp [hinner j k]⟩

/-- Sharp dimension bound for non-Archimedean equiangular lines with $a = 1$ and $\gamma < 1$:
over any ultrametric field satisfying `\eqref{FU}`, any family of $n$ vectors in $\mathbb{K}^d$
with $\langle \tau_j, \tau_j \rangle = 1$ and $|\langle \tau_j, \tau_k \rangle|^2 = \gamma < 1$
($j \neq k$) satisfies $n \le d$. -/
theorem card_le_dim_of_isNonArchEquiangular_one_lt_one {K : Type*} [NormedField K]
    [IsUltrametricDist K] (hFU : HasSumSqNormEqMax K) {d n : ℕ} {γ : ℝ} (hγ : γ < 1)
    (heq : IsNonArchEquiangular K 1 d γ n) :
    n ≤ d := by
  obtain ⟨τ, hunit, hoff⟩ := heq
  refine card_le_dim_of_norm_inner_lt_one hFU τ hunit fun j k hjk ↦ ?_
  have hsq := hoff j k hjk
  nlinarith [norm_nonneg (stdNonArchInner K d (τ j) (τ k))]

end EquiangularAndBounds

end Papers.arxiv_2210_07062
