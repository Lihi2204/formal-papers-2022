module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard von Stengel, "Zero-Sum Games and
   Linear Programming Duality", arXiv:2205.11196, https://arxiv.org/abs/2205.11196, DOI:
   https://doi.org/10.1287/moor.2022.0149. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11196.FarkasGordanVille
public import PaperLib.Optimization.LinearProgramming.BasicFeasible

/-!
# Minimally Infeasible Sets of Inequalities

This module formalizes Section 10 of Bernhard von Stengel, *Zero-Sum Games
and Linear Programming Duality* (`arXiv:2205.11196`), proved under standard Lean axioms:

- **Theorem 10 (Conforti, Di Summa, and Zambelli)**:
  `conforti_di_summa_zambelli_mixed` (`(\ref{minfeas})`) and `conforti_di_summa_zambelli`
  (parts (i) `IsMinimallyInfeasibleEq A b` and (ii) single-row strict reversal `(\ref{xi})`).
- **Adler's strictly positive Farkas certificate** (`\myproofof{$(\ref{farkine})$ using
  Theorem~\ref{t-minfeas}}`): `exists_pos_farkas_of_isMinimallyInfeasibleIneq`, proved via
  Theorem 10(i), Lemma 1 (`linear_alternative`), and Theorem 10(ii).
- **Unconstrained Farkas's lemma `(\ref{farkine})` from Theorem 10**:
  `exists_isMinimallyInfeasibleIneq_submatrix` (row-dropping induction to extract a minimally
  infeasible subsystem) and `farkasIneqUnconstrained_via_minfeas` (zero-padding Adler's strictly
  positive certificate).
- **Concrete `Fin 3` witness**: `minfeas_fin3_example`.

## Main declarations

- `Papers.arxiv_2205_11196.conforti_di_summa_zambelli_mixed`,
  `Papers.arxiv_2205_11196.conforti_di_summa_zambelli`.
- `Papers.arxiv_2205_11196.exists_pos_farkas_of_isMinimallyInfeasibleIneq`.
- `Papers.arxiv_2205_11196.exists_isMinimallyInfeasibleIneq_submatrix`,
  `Papers.arxiv_2205_11196.farkasIneqUnconstrained_via_minfeas`.
- `Papers.arxiv_2205_11196.minfeas_fin3_example`.

## Source correspondence

- `9bsum.tex` (`\label{s-minfeas}`, Theorem `\ref{t-minfeas}`,
  equations `(\ref{xi})`, `(\ref{minfeas})`, `(\ref{indfeas})`, `(\ref{jk})`, and
  `\myproofof{$(\ref{farkine})$ using Theorem~\ref{t-minfeas}}`).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_11196

section Helpers

private lemma linear_alternative_aux {m n K : Type*} [Fintype m] [Fintype n] [Field K]
    (A : Matrix m n K) (b : m → K) :
    (¬ ∃ x : n → K, A *ᵥ x = b) ↔ ∃ y : m → K, y ᵥ* A = 0 ∧ y ⬝ᵥ b ≠ 0 := by
  refine ⟨fun hno ↦ ?_, fun ⟨y, hyA, hyb⟩ ⟨x, hx⟩ ↦ hyb ?_⟩
  · obtain ⟨y, hyA, hyb⟩ := (Matrix.not_exists_mulVec_eq_iff A b).mp hno
    exact ⟨y, hyA, by rw [hyb]; exact neg_ne_zero.mpr one_ne_zero⟩
  · rw [← hx, Matrix.dotProduct_mulVec, hyA, zero_dotProduct]

private lemma mul_sub_eq_one_of_forall_ne_eq {m n K : Type*} [Fintype m] [Fintype n] [Field K]
    {A : Matrix m n K} {b y : m → K} {x : n → K} {i : m}
    (hyA : y ᵥ* A = 0) (hyb : y ⬝ᵥ b = -1) (hx : ∀ k : m, k ≠ i → (A *ᵥ x) k = b k) :
    y i * ((A *ᵥ x) i - b i) = 1 := by
  have h1 : y ⬝ᵥ (A *ᵥ x - b) = 1 := by
    rw [dotProduct_sub, Matrix.dotProduct_mulVec, hyA, zero_dotProduct, hyb, sub_neg_eq_add,
      zero_add]
  have h2 : y ⬝ᵥ (A *ᵥ x - b) = y i * ((A *ᵥ x) i - b i) := by
    rw [dotProduct, Finset.sum_eq_single i]
    · rfl
    · intro k _ hki; simp [hx k hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  exact h2.symm.trans h1

end Helpers

/-! ### Theorem 10: Conforti, Di Summa, and Zambelli -/

section Theorem10

/-- **Theorem 10, mixed-system induction invariant (`(\ref{minfeas})`)**: over any linearly
ordered field `K` and finite row index type `m`, if `A *ᵥ x ≤ b` is minimally infeasible, then
for every `R : Set m`, the mixed system `(A *ᵥ x) i = b i` (`i ∈ R`) and `(A *ᵥ x) i ≤ b i`
(`i ∉ R`) is minimally infeasible. -/
theorem conforti_di_summa_zambelli_mixed {m n K : Type*} [Finite m] [Fintype n]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix m n K} {b : m → K}
    (hmin : A.IsMinimallyInfeasibleIneq b) (R : Set m) :
    A.IsMinimallyInfeasibleMixed R b :=
  hmin.isMinimallyInfeasibleMixed R

/-- **Theorem 10 (Conforti, Di Summa, and Zambelli)**: if `A *ᵥ x ≤ b` is
minimally infeasible over a linearly ordered field `K` and finite row index type `m`, then:
(i) `A *ᵥ x = b` is minimally infeasible (`IsMinimallyInfeasibleEq A b`), and
(ii) reversing any single inequality `i` produces a feasible system (`(\ref{xi})`):
`∃ x : n → K, b i < (A *ᵥ x) i ∧ ∀ k : m, k ≠ i → (A *ᵥ x) k = b k`. -/
theorem conforti_di_summa_zambelli {m n K : Type*} [Finite m] [Fintype n]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix m n K} {b : m → K}
    (hmin : A.IsMinimallyInfeasibleIneq b) :
    A.IsMinimallyInfeasibleEq b ∧
      ∀ i : m, ∃ x : n → K, b i < (A *ᵥ x) i ∧ ∀ k : m, k ≠ i → (A *ᵥ x) k = b k :=
  ⟨hmin.isMinimallyInfeasibleEq, fun i ↦ hmin.exists_gt_and_forall_ne_eq i⟩

end Theorem10

/-! ### Adler's strictly positive certificate and Farkas's lemma `(\ref{farkine})` -/

section AdlerFarkas

/-- **Adler's strictly positive Farkas certificate** (`\myproofof{$(\ref{farkine})$ using
Theorem~\ref{t-minfeas}}`, lines 2569–2581): if `A *ᵥ x ≤ b` is minimally infeasible over a
linearly ordered field `K`, then there exists a strictly positive vector `y : m → K` with
`y ᵥ* A = 0` and `y ⬝ᵥ b = -1`.

The proof follows von Stengel's two-step argument via `conforti_di_summa_zambelli` (Theorem 10),
`linear_alternative` (Lemma 1), and the identity `1 = y i * ((A *ᵥ x^{(i)}) i - b i)`. -/
theorem exists_pos_farkas_of_isMinimallyInfeasibleIneq {m n K : Type*} [Fintype m] [Fintype n]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix m n K} {b : m → K}
    (hmin : A.IsMinimallyInfeasibleIneq b) :
    ∃ y : m → K, (∀ i, 0 < y i) ∧ y ᵥ* A = 0 ∧ y ⬝ᵥ b = -1 := by
  obtain ⟨heq, hrev⟩ := conforti_di_summa_zambelli hmin
  obtain ⟨y₀, hy₀A, hy₀b⟩ := (linear_alternative_aux A b).mp heq.not_exists_mulVec_eq
  let c : K := -(y₀ ⬝ᵥ b)⁻¹
  let y : m → K := c • y₀
  have hyA : y ᵥ* A = 0 := by
    rw [Matrix.smul_vecMul, hy₀A, smul_zero]
  have hyb : y ⬝ᵥ b = -1 := by
    rw [smul_dotProduct]
    dsimp [c]
    rw [neg_mul, inv_mul_cancel₀ hy₀b]
  refine ⟨y, fun i ↦ ?_, hyA, hyb⟩
  obtain ⟨x, hgt, hx⟩ := hrev i
  have hprod : 0 < y i * ((A *ᵥ x) i - b i) := by
    rw [mul_sub_eq_one_of_forall_ne_eq hyA hyb hx]
    exact zero_lt_one
  exact pos_of_mul_pos_left hprod (sub_nonneg.mpr hgt.le)

/-- **Extraction of a minimally infeasible row subsystem** (`\myproofof{$(\ref{farkine})$ using
Theorem~\ref{t-minfeas}}`, lines 2563–2568): if `A *ᵥ x ≤ b` has no solution `x : n → K`, then
dropping redundant rows by induction on cardinality produces a subset `S : Finset m` whose
restricted system `(A.submatrix (Subtype.val : S → m) id) *ᵥ x ≤ (fun i : S ↦ b i.1)` is
minimally infeasible. -/
theorem exists_isMinimallyInfeasibleIneq_submatrix {m n K : Type*} [Finite m] [Fintype n]
    [Semiring K] [LE K]
    {A : Matrix m n K} {b : m → K}
    (hno : ¬ ∃ x : n → K, A *ᵥ x ≤ b) :
    ∃ S : Finset m,
      (A.submatrix (Subtype.val : S → m) id).IsMinimallyInfeasibleIneq (fun i : S ↦ b i.1) := by
  classical
  cases nonempty_fintype m
  have hall : ∀ (c : ℕ) (S : Finset m), S.card = c →
      (¬ ∃ x : n → K, (A.submatrix (Subtype.val : S → m) id) *ᵥ x ≤ fun i : S ↦ b i.1) →
      ∃ S' : Finset m,
        (A.submatrix (Subtype.val : S' → m) id).IsMinimallyInfeasibleIneq
          (fun i : S' ↦ b i.1) := by
    intro c
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro S hScard hSinfeas
      by_cases hdrop : ∀ i : S, ∃ x : n → K, ∀ k : S, k ≠ i →
          ((A.submatrix (Subtype.val : S → m) id) *ᵥ x) k ≤ b k.1
      · exact ⟨S, hSinfeas, hdrop⟩
      · push Not at hdrop
        obtain ⟨i₀, hi₀⟩ := hdrop
        let S' : Finset m := S.erase i₀.1
        have hS'lt : S'.card < c := hScard ▸ Finset.card_erase_lt_of_mem i₀.2
        have hS'infeas :
            ¬ ∃ x : n → K,
              (A.submatrix (Subtype.val : S' → m) id) *ᵥ x ≤ fun i : S' ↦ b i.1 := by
          rintro ⟨x, hx⟩
          obtain ⟨k, hki, hknot⟩ := hi₀ x
          have hk_ne : k.1 ≠ i₀.1 := fun h_eq ↦ hki (Subtype.ext h_eq)
          have hkS' : k.1 ∈ S' := Finset.mem_erase.mpr ⟨hk_ne, k.2⟩
          exact hknot (hx ⟨k.1, hkS'⟩)
        exact ih S'.card hS'lt S' rfl hS'infeas
  refine hall (Finset.univ : Finset m).card Finset.univ rfl ?_
  rintro ⟨x, hx⟩
  exact hno ⟨x, fun r ↦ hx ⟨r, Finset.mem_univ r⟩⟩

/-- **Unconstrained Farkas's lemma (`\ref{farkine}`) via Theorem 10**
(`\myproofof{$(\ref{farkine})$ using Theorem~\ref{t-minfeas}}`, lines 2559–2582):
over any linearly ordered field `K`, `A *ᵥ x ≤ b` has no solution `x : n → K` if and only if
there exists `y : m → K` with `0 ≤ y`, `y ᵥ* A = 0`, and `y ⬝ᵥ b < 0`.

In the forward direction, `exists_isMinimallyInfeasibleIneq_submatrix` extracts a minimally
infeasible row subset `S : Finset m`, `exists_pos_farkas_of_isMinimallyInfeasibleIneq` produces a
strictly positive certificate `y_S : S → K` on `S`, and extending `y_S` by `0` outside `S` gives
the required vector `y : m → K`. -/
theorem farkasIneqUnconstrained_via_minfeas {m n K : Type*} [Fintype m] [Fintype n]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix m n K) (b : m → K) :
    FarkasIneqUnconstrained A b := by
  classical
  rw [farkasIneqUnconstrained_def]
  refine ⟨fun hno ↦ ?_, fun ⟨y, hy, hyA, hyb⟩ ⟨x, hAx⟩ ↦ ?_⟩
  · obtain ⟨S, hmin⟩ := exists_isMinimallyInfeasibleIneq_submatrix hno
    obtain ⟨yS, hyS_pos, hySA, hySb⟩ := exists_pos_farkas_of_isMinimallyInfeasibleIneq hmin
    let y : m → K := fun i ↦ if hi : i ∈ S then yS ⟨i, hi⟩ else 0
    have hy_nonneg : 0 ≤ y := fun i ↦ by
      dsimp only [y]
      split_ifs with hi
      · exact (hyS_pos ⟨i, hi⟩).le
      · exact le_rfl
    have hsum_lift : ∀ f : m → K,
        (∑ i : m, y i * f i) = ∑ i : S, yS i * f i.1 := fun f ↦ by
      have h1 : (∑ i : m, y i * f i) = ∑ i ∈ S, y i * f i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
        simp [y, hiS]
      rw [h1, ← Finset.sum_coe_sort S (fun i ↦ y i * f i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [y, i.2]
    have hyA : y ᵥ* A = 0 := by
      ext j
      have hj : (y ᵥ* A) j =
          (yS ᵥ* (A.submatrix (Subtype.val : S → m) id)) j := by
        simpa [Matrix.vecMul, dotProduct] using hsum_lift (fun i ↦ A i j)
      rw [hj, hySA, Pi.zero_apply]
    have hyb : y ⬝ᵥ b < 0 := by
      have hb : y ⬝ᵥ b = yS ⬝ᵥ (fun i : S ↦ b i.1) := hsum_lift b
      rw [hb, hySb]
      exact neg_one_lt_zero
    exact ⟨y, hy_nonneg, hyA, hyb⟩
  · have hle : y ⬝ᵥ (A *ᵥ x) ≤ y ⬝ᵥ b :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hAx i) (hy i)
    rw [Matrix.dotProduct_mulVec, hyA, zero_dotProduct] at hle
    exact not_lt_of_ge hle hyb

end AdlerFarkas

/-! ### Concrete `Fin 3` minimally infeasible witness -/

section Examples

/-- **Concrete `Fin 3` minimally infeasible witness**: the system of three inequalities in `ℝ²`
given by `x 0 ≤ 0`, `x 1 ≤ 0`, and `-x 0 - x 1 ≤ -1` is minimally infeasible
(`IsMinimallyInfeasibleIneq` and hence `IsMinimallyInfeasibleEq` by Theorem 10(i)), with explicit
strictly positive Farkas certificate `y = ![1, 1, 1]` satisfying `y ᵥ* A = 0` and
`y ⬝ᵥ b = -1`. -/
theorem minfeas_fin3_example :
    let A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; -1, -1]
    let b : Fin 3 → ℝ := ![0, 0, -1]
    let y : Fin 3 → ℝ := ![1, 1, 1]
    A.IsMinimallyInfeasibleIneq b ∧
      A.IsMinimallyInfeasibleEq b ∧
      (∀ i, 0 < y i) ∧
      y ᵥ* A = 0 ∧
      y ⬝ᵥ b = -1 := by
  intro A b y
  have hmin : A.IsMinimallyInfeasibleIneq b := by
    rw [Matrix.isMinimallyInfeasibleIneq_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rintro ⟨x, hx⟩
      have h0 : x 0 ≤ 0 := by
        simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx 0
      have h1 : x 1 ≤ 0 := by
        simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx 1
      have h2 : -x 0 - x 1 ≤ -1 := by
        simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using hx 2
      linarith
    · fin_cases i
      · refine ⟨![1, 0], fun k hk ↦ ?_⟩
        fin_cases k
        · exact False.elim (hk rfl)
        · norm_num [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · norm_num [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · refine ⟨![0, 1], fun k hk ↦ ?_⟩
        fin_cases k
        · norm_num [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · exact False.elim (hk rfl)
        · norm_num [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · refine ⟨![0, 0], fun k hk ↦ ?_⟩
        fin_cases k
        · norm_num [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · norm_num [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · exact False.elim (hk rfl)
  refine ⟨hmin, (conforti_di_summa_zambelli hmin).1, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [y]
  · ext j
    fin_cases j <;> norm_num [A, y, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  · norm_num [b, y, dotProduct, Fin.sum_univ_three]

end Examples

end Papers.arxiv_2205_11196
