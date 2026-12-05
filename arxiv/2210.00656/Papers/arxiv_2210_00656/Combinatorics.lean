module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Perfect partitions of a
   random set of integers", arXiv:2210.00656, https://arxiv.org/abs/2210.00656, DOI:
   https://doi.org/10.1017/jpr.2026.10086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Combinatorial Line-Segment Enumeration for First and Second Moments

Self-contained combinatorial enumeration under standard Lean axioms of the line segments inside the
cube $[-\pi, \pi]^\nu$ that carry the dominant first-moment and second-moment contributions in
Boris Pittel, *Perfect partitions of a random set of integers* (`arXiv:2210.00656`,
`main.tex`).

For $\nu \ge 1$, an even zero-sum tuple $k : \mathrm{Fin}\,\nu \to \mathbb{Z}$ determines a line
$\mathcal{L}_k = \{x \in \mathbb{R}^\nu \mid \nu x_a - \sum_b x_b = k_a \pi\}$ whose open
cube intersection $(-\pi, \pi)^\nu \cap \mathcal{L}_k$ is nonempty iff
$d(k) := 2\nu - (\max_a k_a - \min_a k_a) > 0$, in which case the in-cube segment has length
$L(k) = \pi d(k) \nu^{-1/2}$. Shifting $s_a = (k_a - \min_b k_b)/2$ identifies admissible
tuples with $\{s : \mathrm{Fin}\,\nu \to \mathbb{N} \mid (\forall a,\, s_a < \nu) \land
(\exists a,\, s_a = 0) \land (\nu \mid \sum_a s_a)\}$, and pairing $(s, m)$ for
$\max_a s_a \le m < \nu$ via $a_i = s_i + (\nu - 1 - m)$ gives a bijection onto
$\{a : \mathrm{Fin}\,\nu \to \mathrm{Fin}\,\nu \mid \nu \mid \sum_i a_i\}$ of size
$\nu^{\nu - 1}$, proving $\sum_k d(k) = 2\nu^{\nu - 1}$ and $\sum_k L(k) = 2\pi \nu^{\nu - 3/2}$.
For the second moment, replacing the even-shift step by multiples of $2\nu$ removes the
divisibility constraint on $\sum_a s_a$, giving $\nu^\nu - (\nu - 1)^\nu$ tuples,
$\sum_k d^*(k) = 2\nu^\nu$, and $L^* = \sum_k L^*(k) = 2\pi \nu^{\nu - 1/2}$.

## Main declarations

- **Tuple extrema, spread, and first-moment admissibility**:
  - `tupleMin`, `tupleMax`, `tupleRange`, `firstMomentGap`, `IsAdmissibleEvenTuple`,
    `admissibleEvenTuples`, `admissibleLineLength`.
- **First-moment enumeration (`lem1.6`)**:
  - `sum_firstMomentGap_admissibleEvenTuples`: $\sum_k d(k) = 2\nu^{\nu - 1}$.
  - `sum_admissibleLineLength`: $\sum_k L(k) = 2\pi \nu^{\nu - 3/2}$.
  - `mul_card_admissibleEvenTuples`, `card_admissibleEvenTuples_ne_zero`,
    `sum_tupleRange_admissibleEvenTuples`, `card_admissibleEvenTuples_ne_zero_eq_sum_range`,
    `sum_tupleRange_eq_sum_range_decomp`: exact counts, spread sums, and fiberwise range
    decompositions.
- **Second-moment enumeration ($L^* = 2\pi \nu^{\nu - 1/2}$)**:
  - `IsSecondMomentTuple`, `secondMomentGap`, `secondMomentLineLength`, `secondMomentTuples`.
  - `card_secondMomentTuples`, `card_secondMomentTuples_ne_zero`: exact count $\mathcal{M}_1^*$.
  - `sum_tupleRange_secondMomentTuples`: exact spread sum $\mathcal{M}_2^*$.
  - `sum_secondMomentGap`: $\sum_k d^*(k) = 2\nu^\nu$.
  - `sum_secondMomentLineLength`: $\sum_k L^*(k) = 2\pi \nu^{\nu - 1/2}$.
- **Concrete checks and non-vacuity witnesses**:
  - Exact evaluations for $\nu = 2, 3$, positive/negative tuple witnesses, and the concrete
    evaluation witness `sum_tupleRange_admissibleEvenTuples_ne_coeff2_display_three` for
    `\eqref{coeff2}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.00656`):
- Lines 285–320 (`\eqref{3.016}`): `tupleMin`, `tupleMax`, `tupleRange`, `firstMomentGap`,
  `IsAdmissibleEvenTuple`, `admissibleLineLength`, `exists_param_in_open_cube_iff`.
- Lines 321–434 (`\eqref{3.03}`, `\eqref{3.04}`, `\eqref{coeff1}`, `\eqref{coeff2}`, `\eqref{M=}`,
  ): `card_admissibleEvenTuples_ne_zero`, `sum_tupleRange_admissibleEvenTuples`,
  `sum_firstMomentGap_admissibleEvenTuples`, `sum_admissibleLineLength`,
  `card_admissibleEvenTuples_ne_zero_eq_sum_range`, `sum_tupleRange_eq_sum_range_decomp`.
- Lines 1228–1277 (`\mathcal{M}_1^*`, `\mathcal{M}_2^*`, `L^* = 2\pi \nu^{\nu - 1/2}`):
  `IsSecondMomentTuple`, `secondMomentGap`, `secondMomentLineLength`, `secondMomentTuples`,
  `card_secondMomentTuples`, `card_secondMomentTuples_ne_zero`,
  `sum_tupleRange_secondMomentTuples`, `sum_secondMomentGap`, `sum_secondMomentLineLength`.

## Formalization Notes

- **Line 417 (`\eqref{coeff2}`)**: The intermediate display writes
  $2(1 - 1/\nu) - 2(\nu - 1)^\nu - 2(\nu - 1)(-1)^\nu$, omitting a factor $\nu^\nu$ on the
  first term; the true value is $2(\nu - 1)\nu^{\nu - 1} - 2(\nu - 1)^\nu - 2(\nu - 1)(-1)^\nu$
  (proved in `sum_tupleRange_admissibleEvenTuples`, with $\nu = 3$ witness
  `sum_tupleRange_admissibleEvenTuples_ne_coeff2_display_three`). Line 422 (`\eqref{M=}`) uses the
  intended value $2(\nu - 1)\nu^{\nu - 1}$ and cancels cleanly to $2\nu^{\nu - 1}$.
-/

@[expose] public section

namespace Papers.arxiv_2210_00656

/-! ### Tuple Extrema and Spread -/

/-- Minimum entry of an integer tuple `k : Fin ν → ℤ`, totalized to `0` when `ν = 0`. -/
def tupleMin {ν : ℕ} (k : Fin ν → ℤ) : ℤ :=
  if h : 0 < ν then Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) k else 0

/-- Maximum entry of an integer tuple `k : Fin ν → ℤ`, totalized to `0` when `ν = 0`. -/
def tupleMax {ν : ℕ} (k : Fin ν → ℤ) : ℤ :=
  if h : 0 < ν then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) k else 0

/-- Spread `tupleMax k - tupleMin k` of an integer tuple `k : Fin ν → ℤ`. -/
def tupleRange {ν : ℕ} (k : Fin ν → ℤ) : ℤ :=
  tupleMax k - tupleMin k

lemma tupleMin_def {ν : ℕ} (k : Fin ν → ℤ) :
    tupleMin k =
      if h : 0 < ν then Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) k else 0 := rfl

lemma tupleMax_def {ν : ℕ} (k : Fin ν → ℤ) :
    tupleMax k =
      if h : 0 < ν then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) k else 0 := rfl

lemma tupleRange_def {ν : ℕ} (k : Fin ν → ℤ) : tupleRange k = tupleMax k - tupleMin k := rfl

@[simp, grind =]
lemma tupleMin_zero_dim (k : Fin 0 → ℤ) : tupleMin k = 0 := by simp [tupleMin_def]

@[simp, grind =]
lemma tupleMax_zero_dim (k : Fin 0 → ℤ) : tupleMax k = 0 := by simp [tupleMax_def]

@[simp, grind =]
lemma tupleRange_zero_dim (k : Fin 0 → ℤ) : tupleRange k = 0 := by simp [tupleRange_def]

lemma tupleMin_le {ν : ℕ} (k : Fin ν → ℤ) (a : Fin ν) : tupleMin k ≤ k a := by
  simp only [tupleMin_def, a.pos, ↓reduceDIte]
  exact Finset.inf'_le k (Finset.mem_univ a)

lemma le_tupleMax {ν : ℕ} (k : Fin ν → ℤ) (a : Fin ν) : k a ≤ tupleMax k := by
  simp only [tupleMax_def, a.pos, ↓reduceDIte]
  exact Finset.le_sup' k (Finset.mem_univ a)

lemma le_tupleMin_iff {ν : ℕ} (hν : 0 < ν) (k : Fin ν → ℤ) (c : ℤ) :
    c ≤ tupleMin k ↔ ∀ a, c ≤ k a := by
  simp only [tupleMin_def, hν, ↓reduceDIte, Finset.le_inf'_iff, Finset.mem_univ, forall_const]

lemma tupleMax_le_iff {ν : ℕ} (hν : 0 < ν) (k : Fin ν → ℤ) (c : ℤ) :
    tupleMax k ≤ c ↔ ∀ a, k a ≤ c := by
  simp only [tupleMax_def, hν, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

lemma exists_eq_tupleMin {ν : ℕ} (hν : 0 < ν) (k : Fin ν → ℤ) : ∃ a, k a = tupleMin k := by
  simp only [tupleMin_def, hν, ↓reduceDIte]
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hν⟩⟩) k
  exact ⟨a, ha.symm⟩

lemma exists_eq_tupleMax {ν : ℕ} (hν : 0 < ν) (k : Fin ν → ℤ) : ∃ a, k a = tupleMax k := by
  simp only [tupleMax_def, hν, ↓reduceDIte]
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hν⟩⟩) k
  exact ⟨a, ha.symm⟩

lemma tupleMin_le_tupleMax {ν : ℕ} (k : Fin ν → ℤ) : tupleMin k ≤ tupleMax k := by
  by_cases hν : 0 < ν
  · exact (tupleMin_le k ⟨0, hν⟩).trans (le_tupleMax k ⟨0, hν⟩)
  · obtain rfl : ν = 0 := Nat.eq_zero_of_not_pos hν; simp

lemma tupleRange_nonneg {ν : ℕ} (k : Fin ν → ℤ) : 0 ≤ tupleRange k :=
  sub_nonneg.mpr (tupleMin_le_tupleMax k)

lemma sub_le_tupleRange {ν : ℕ} (k : Fin ν → ℤ) (a b : Fin ν) : k a - k b ≤ tupleRange k :=
  sub_le_sub (le_tupleMax k a) (tupleMin_le k b)

@[simp]
lemma tupleMin_const {ν : ℕ} (hν : 0 < ν) (c : ℤ) : tupleMin (fun _ : Fin ν ↦ c) = c := by
  simp only [tupleMin_def, hν, ↓reduceDIte]; exact Finset.inf'_const _ c

@[simp]
lemma tupleMax_const {ν : ℕ} (hν : 0 < ν) (c : ℤ) : tupleMax (fun _ : Fin ν ↦ c) = c := by
  simp only [tupleMax_def, hν, ↓reduceDIte]; exact Finset.sup'_const _ c

@[simp]
lemma tupleRange_const {ν : ℕ} (c : ℤ) : tupleRange (fun _ : Fin ν ↦ c) = 0 := by
  by_cases hν : 0 < ν
  · simp [tupleRange_def, hν]
  · obtain rfl : ν = 0 := Nat.eq_zero_of_not_pos hν; simp

@[simp, grind =]
lemma tupleMin_zero {ν : ℕ} : tupleMin (0 : Fin ν → ℤ) = 0 := by
  by_cases hν : 0 < ν
  · exact tupleMin_const hν 0
  · obtain rfl : ν = 0 := Nat.eq_zero_of_not_pos hν; simp

@[simp, grind =]
lemma tupleMax_zero {ν : ℕ} : tupleMax (0 : Fin ν → ℤ) = 0 := by
  by_cases hν : 0 < ν
  · exact tupleMax_const hν 0
  · obtain rfl : ν = 0 := Nat.eq_zero_of_not_pos hν; simp

@[simp, grind =]
lemma tupleRange_zero {ν : ℕ} : tupleRange (0 : Fin ν → ℤ) = 0 := tupleRange_const 0

lemma tupleMin_neg {ν : ℕ} (k : Fin ν → ℤ) : tupleMin (-k) = -tupleMax k := by
  by_cases hν : 0 < ν
  · obtain ⟨a, ha⟩ := exists_eq_tupleMax hν k
    exact le_antisymm ((tupleMin_le (-k) a).trans_eq (by simp [ha]))
      ((le_tupleMin_iff hν (-k) (-tupleMax k)).mpr fun b ↦ neg_le_neg (le_tupleMax k b))
  · obtain rfl : ν = 0 := Nat.eq_zero_of_not_pos hν; simp

lemma tupleMax_neg {ν : ℕ} (k : Fin ν → ℤ) : tupleMax (-k) = -tupleMin k := by
  by_cases hν : 0 < ν
  · obtain ⟨a, ha⟩ := exists_eq_tupleMin hν k
    exact le_antisymm ((tupleMax_le_iff hν (-k) (-tupleMin k)).mpr fun b ↦
      neg_le_neg (tupleMin_le k b)) ((le_tupleMax (-k) a).trans_eq' (by simp [ha]))
  · obtain rfl : ν = 0 := Nat.eq_zero_of_not_pos hν; simp

@[simp, grind =]
lemma tupleRange_neg {ν : ℕ} (k : Fin ν → ℤ) : tupleRange (-k) = tupleRange k := by
  rw [tupleRange_def, tupleMax_neg, tupleMin_neg, tupleRange_def]; ring

/-- If a tuple on a nonempty index set sums to `0`, its minimum entry is nonpositive. -/
lemma tupleMin_le_zero_of_sum_eq_zero {ν : ℕ} (hν : 0 < ν) {k : Fin ν → ℤ}
    (hsum : ∑ a, k a = 0) : tupleMin k ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hlt : 0 < ∑ a : Fin ν, k a :=
    Finset.sum_pos (fun a _ ↦ lt_of_lt_of_le hpos (tupleMin_le k a)) ⟨⟨0, hν⟩, Finset.mem_univ _⟩
  omega

/-- If a tuple on a nonempty index set sums to `0`, its maximum entry is nonnegative. -/
lemma zero_le_tupleMax_of_sum_eq_zero {ν : ℕ} (hν : 0 < ν) {k : Fin ν → ℤ}
    (hsum : ∑ a, k a = 0) : 0 ≤ tupleMax k := by
  have h := tupleMin_le_zero_of_sum_eq_zero hν (k := -k) (by simp [Finset.sum_neg_distrib, hsum])
  rw [tupleMin_neg] at h; linarith

lemma even_tupleMin_of_forall_even {ν : ℕ} {k : Fin ν → ℤ} (heven : ∀ a, Even (k a)) :
    Even (tupleMin k) := by
  by_cases hν : 0 < ν
  · obtain ⟨a, ha⟩ := exists_eq_tupleMin hν k; exact ha ▸ heven a
  · obtain rfl : ν = 0 := Nat.eq_zero_of_not_pos hν; simp

lemma even_tupleMax_of_forall_even {ν : ℕ} {k : Fin ν → ℤ} (heven : ∀ a, Even (k a)) :
    Even (tupleMax k) := by
  by_cases hν : 0 < ν
  · obtain ⟨a, ha⟩ := exists_eq_tupleMax hν k; exact ha ▸ heven a
  · obtain rfl : ν = 0 := Nat.eq_zero_of_not_pos hν; simp

lemma even_tupleRange_of_forall_even {ν : ℕ} {k : Fin ν → ℤ} (heven : ∀ a, Even (k a)) :
    Even (tupleRange k) :=
  (even_tupleMax_of_forall_even heven).sub (even_tupleMin_of_forall_even heven)

lemma tupleRange_eq_zero_iff {ν : ℕ} {k : Fin ν → ℤ} : tupleRange k = 0 ↔ ∀ a b, k a = k b := by
  refine ⟨fun hr a b ↦ ?_, fun hconst ↦ ?_⟩
  · have := sub_le_tupleRange k a b; have := sub_le_tupleRange k b a; omega
  · by_cases hν : 0 < ν
    · rw [show k = fun _ ↦ k ⟨0, hν⟩ from funext fun a ↦ hconst a ⟨0, hν⟩, tupleRange_const]
    · obtain rfl : ν = 0 := Nat.eq_zero_of_not_pos hν; simp

lemma eq_zero_of_sum_eq_zero_of_tupleRange_eq_zero {ν : ℕ} (hν : 0 < ν) {k : Fin ν → ℤ}
    (hsum : ∑ a, k a = 0) (hr : tupleRange k = 0) : k = 0 := by
  have hconst := tupleRange_eq_zero_iff.mp hr
  have hk : k = fun _ ↦ k ⟨0, hν⟩ := funext fun a ↦ hconst a ⟨0, hν⟩
  rw [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hc : k ⟨0, hν⟩ = 0 := (mul_eq_zero.mp hsum).resolve_left (by positivity)
  ext a; simp [hconst a ⟨0, hν⟩, hc]

/-! ### First-Moment Admissible Tuples and Line Lengths -/

/-- Normalized parameter-interval width `2 * ν - tupleRange k`. -/
def firstMomentGap (ν : ℕ) (k : Fin ν → ℤ) : ℤ := 2 * (ν : ℤ) - tupleRange k

lemma firstMomentGap_def (ν : ℕ) (k : Fin ν → ℤ) :
    firstMomentGap ν k = 2 * (ν : ℤ) - tupleRange k := rfl

@[simp, grind =]
lemma firstMomentGap_zero_dim (k : Fin 0 → ℤ) : firstMomentGap 0 k = 0 := by
  simp [firstMomentGap_def]

@[simp, grind =]
lemma firstMomentGap_zero (ν : ℕ) : firstMomentGap ν 0 = 2 * (ν : ℤ) := by
  simp [firstMomentGap_def]

lemma firstMomentGap_eq_sub (ν : ℕ) (k : Fin ν → ℤ) :
    firstMomentGap ν k = 2 * (ν : ℤ) + tupleMin k - tupleMax k := by
  rw [firstMomentGap_def, tupleRange_def]; ring

lemma firstMomentGap_le_two_mul (ν : ℕ) (k : Fin ν → ℤ) : firstMomentGap ν k ≤ 2 * (ν : ℤ) := by
  rw [firstMomentGap_def]; linarith [tupleRange_nonneg k]

/-- Predicate characterizing admissible even zero-sum integer tuples `k : Fin ν → ℤ`
whose associated affine line meets the open cube `(-π, π)^ν`. -/
def IsAdmissibleEvenTuple (ν : ℕ) (k : Fin ν → ℤ) : Prop :=
  (∀ a, Even (k a)) ∧ ∑ a, k a = 0 ∧ 0 < firstMomentGap ν k

lemma isAdmissibleEvenTuple_def (ν : ℕ) (k : Fin ν → ℤ) :
    IsAdmissibleEvenTuple ν k = ((∀ a, Even (k a)) ∧ ∑ a, k a = 0 ∧ 0 < firstMomentGap ν k) :=
  rfl

@[simp, grind =]
lemma isAdmissibleEvenTuple_iff (ν : ℕ) (k : Fin ν → ℤ) :
    IsAdmissibleEvenTuple ν k ↔ (∀ a, Even (k a)) ∧ ∑ a, k a = 0 ∧ 0 < firstMomentGap ν k :=
  Iff.rfl

namespace IsAdmissibleEvenTuple

lemma even {ν : ℕ} {k : Fin ν → ℤ} (hk : IsAdmissibleEvenTuple ν k) (a : Fin ν) :
    Even (k a) := hk.1 a

lemma sum_eq_zero {ν : ℕ} {k : Fin ν → ℤ} (hk : IsAdmissibleEvenTuple ν k) :
    ∑ a, k a = 0 := hk.2.1

lemma firstMomentGap_pos {ν : ℕ} {k : Fin ν → ℤ} (hk : IsAdmissibleEvenTuple ν k) :
    0 < firstMomentGap ν k := hk.2.2

lemma pos {ν : ℕ} {k : Fin ν → ℤ} (hk : IsAdmissibleEvenTuple ν k) : 0 < ν := by
  by_contra h; obtain rfl : ν = 0 := Nat.eq_zero_of_not_pos h
  have := hk.firstMomentGap_pos; simp at this

lemma tupleRange_lt {ν : ℕ} {k : Fin ν → ℤ} (hk : IsAdmissibleEvenTuple ν k) :
    tupleRange k < 2 * (ν : ℤ) := by
  have := hk.firstMomentGap_pos; rw [firstMomentGap_def] at this; linarith

lemma two_le_firstMomentGap {ν : ℕ} {k : Fin ν → ℤ} (hk : IsAdmissibleEvenTuple ν k) :
    2 ≤ firstMomentGap ν k := by
  have hev : Even (firstMomentGap ν k) := by
    rw [firstMomentGap_def]; exact (even_two_mul _).sub (even_tupleRange_of_forall_even hk.even)
  obtain ⟨m, hm⟩ := hev; have := hk.firstMomentGap_pos; omega

lemma tupleRange_le_two_mul_sub_two {ν : ℕ} {k : Fin ν → ℤ}
    (hk : IsAdmissibleEvenTuple ν k) : tupleRange k ≤ 2 * (ν : ℤ) - 2 := by
  have := hk.two_le_firstMomentGap; rw [firstMomentGap_def] at this; linarith

lemma abs_le_two_mul_sub_two {ν : ℕ} {k : Fin ν → ℤ}
    (hk : IsAdmissibleEvenTuple ν k) (a : Fin ν) : |k a| ≤ 2 * (ν : ℤ) - 2 := by
  have hmin := tupleMin_le_zero_of_sum_eq_zero hk.pos hk.sum_eq_zero
  have hmax := zero_le_tupleMax_of_sum_eq_zero hk.pos hk.sum_eq_zero
  have hr := hk.tupleRange_le_two_mul_sub_two; rw [tupleRange_def] at hr; rw [abs_le]
  constructor <;> linarith [tupleMin_le k a, le_tupleMax k a]

lemma neg_iff {ν : ℕ} {k : Fin ν → ℤ} :
    IsAdmissibleEvenTuple ν (-k) ↔ IsAdmissibleEvenTuple ν k := by
  simp [isAdmissibleEvenTuple_iff, firstMomentGap_def, Finset.sum_neg_distrib]

lemma tupleRange_eq_zero_iff {ν : ℕ} {k : Fin ν → ℤ} (hk : IsAdmissibleEvenTuple ν k) :
    tupleRange k = 0 ↔ k = 0 :=
  ⟨eq_zero_of_sum_eq_zero_of_tupleRange_eq_zero hk.pos hk.sum_eq_zero, by rintro rfl; simp⟩

lemma four_le_tupleRange_of_ne_zero {ν : ℕ} {k : Fin ν → ℤ}
    (hk : IsAdmissibleEvenTuple ν k) (hne : k ≠ 0) : 4 ≤ tupleRange k := by
  have hmin_lt : tupleMin k < 0 := by
    by_contra hle; push Not at hle
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ hle.trans (tupleMin_le k a))).mp
      hk.sum_eq_zero
    exact hne (funext fun a ↦ hz a (Finset.mem_univ a))
  have hmax_gt : 0 < tupleMax k := by
    by_contra hge; push Not at hge
    have hsum : ∑ a : Fin ν, (-k a) = 0 := by simp [Finset.sum_neg_distrib, hk.sum_eq_zero]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun a _ ↦ neg_nonneg.mpr ((le_tupleMax k a).trans hge))).mp hsum
    exact hne (funext fun a ↦ neg_eq_zero.mp (hz a (Finset.mem_univ a)))
  obtain ⟨m₁, hm₁⟩ := even_tupleMin_of_forall_even hk.even
  obtain ⟨m₂, hm₂⟩ := even_tupleMax_of_forall_even hk.even
  rw [tupleRange_def]; omega

end IsAdmissibleEvenTuple

lemma isAdmissibleEvenTuple_zero_dim (k : Fin 0 → ℤ) : ¬ IsAdmissibleEvenTuple 0 k :=
  fun hk ↦ absurd hk.pos (Nat.lt_irrefl 0)

lemma isAdmissibleEvenTuple_zero {ν : ℕ} (hν : 1 ≤ ν) : IsAdmissibleEvenTuple ν 0 := by
  simp [isAdmissibleEvenTuple_iff]; omega

/-- Finite set of all admissible even zero-sum tuples `k : Fin ν → ℤ`. -/
noncomputable def admissibleEvenTuples (ν : ℕ) : Finset (Fin ν → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin ν ↦ Finset.Icc (-2 * (ν : ℤ)) (2 * (ν : ℤ))).filter
    (IsAdmissibleEvenTuple ν)

lemma admissibleEvenTuples_def (ν : ℕ) :
    admissibleEvenTuples ν = by
      classical
      exact (Fintype.piFinset fun _ : Fin ν ↦ Finset.Icc (-2 * (ν : ℤ)) (2 * (ν : ℤ))).filter
        (IsAdmissibleEvenTuple ν) := rfl

@[simp, grind =]
lemma mem_admissibleEvenTuples_iff {ν : ℕ} {k : Fin ν → ℤ} :
    k ∈ admissibleEvenTuples ν ↔ IsAdmissibleEvenTuple ν k := by
  classical
  rw [admissibleEvenTuples_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun hk ↦ ⟨fun a ↦ Finset.mem_Icc.mpr ?_, hk⟩⟩
  have habs := hk.abs_le_two_mul_sub_two a; rw [abs_le] at habs; constructor <;> linarith

@[simp, grind =]
lemma admissibleEvenTuples_zero_dim : admissibleEvenTuples 0 = ∅ := by ext; simp

lemma zero_mem_admissibleEvenTuples {ν : ℕ} (hν : 1 ≤ ν) :
    (0 : Fin ν → ℤ) ∈ admissibleEvenTuples ν :=
  mem_admissibleEvenTuples_iff.mpr (isAdmissibleEvenTuple_zero hν)

/-- Length `π * d(k) / √ν` of the in-cube line segment associated to `k`. -/
noncomputable def admissibleLineLength (ν : ℕ) (k : Fin ν → ℤ) : ℝ :=
  Real.pi * (firstMomentGap ν k : ℝ) / Real.sqrt ν

lemma admissibleLineLength_def (ν : ℕ) (k : Fin ν → ℤ) :
    admissibleLineLength ν k = Real.pi * (firstMomentGap ν k : ℝ) / Real.sqrt ν := rfl

@[simp, grind =]
lemma admissibleLineLength_zero_dim (k : Fin 0 → ℤ) : admissibleLineLength 0 k = 0 := by
  simp [admissibleLineLength_def]

lemma admissibleLineLength_pos_of_isAdmissibleEvenTuple {ν : ℕ} {k : Fin ν → ℤ}
    (hk : IsAdmissibleEvenTuple ν k) : 0 < admissibleLineLength ν k := by
  rw [admissibleLineLength_def]
  exact div_pos (mul_pos Real.pi_pos (Int.cast_pos.mpr hk.firstMomentGap_pos))
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk.pos))

/-- Characterization of when the parametric line `x_a(t) = (t + k_a * π) / ν` meets the open
cube `(-π, π)^ν` for `1 ≤ ν`: this holds if and only if `0 < firstMomentGap ν k`. -/
theorem exists_param_in_open_cube_iff {ν : ℕ} (hν : 1 ≤ ν) (k : Fin ν → ℤ) :
    (∃ t : ℝ, ∀ a : Fin ν,
        -Real.pi < (t + (k a : ℝ) * Real.pi) / ν ∧
          (t + (k a : ℝ) * Real.pi) / ν < Real.pi) ↔ 0 < firstMomentGap ν k := by
  have hν_real : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  have hpi := Real.pi_pos
  have hbounds : ∀ t : ℝ, (∀ a : Fin ν, -Real.pi < (t + (k a : ℝ) * Real.pi) / ν ∧
        (t + (k a : ℝ) * Real.pi) / ν < Real.pi) ↔
      -Real.pi * ((ν : ℝ) + (tupleMin k : ℝ)) < t ∧
        t < Real.pi * ((ν : ℝ) - (tupleMax k : ℝ)) := by
    intro t; constructor
    · intro ht
      obtain ⟨a₁, ha₁⟩ := exists_eq_tupleMin hν k
      obtain ⟨a₂, ha₂⟩ := exists_eq_tupleMax hν k
      have h1 := (lt_div_iff₀ hν_real).mp (ht a₁).1
      have h2 := (div_lt_iff₀ hν_real).mp (ht a₂).2
      rw [ha₁] at h1; rw [ha₂] at h2; constructor <;> linarith
    · rintro ⟨hlo, hhi⟩ a
      have hmin : (tupleMin k : ℝ) ≤ k a := Int.cast_le.mpr (tupleMin_le k a)
      have hmax : (k a : ℝ) ≤ tupleMax k := Int.cast_le.mpr (le_tupleMax k a)
      exact ⟨(lt_div_iff₀ hν_real).mpr (by nlinarith), (div_lt_iff₀ hν_real).mpr (by nlinarith)⟩
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hlo, hhi⟩ := (hbounds t).mp ht
    have hlt : 0 < Real.pi * ((firstMomentGap ν k : ℤ) : ℝ) := by
      rw [firstMomentGap_eq_sub]; push_cast; linarith [hlo.trans hhi]
    exact Int.cast_pos.mp ((mul_pos_iff_of_pos_left hpi).mp hlt)
  · intro hgap
    have hgapR : (0 : ℝ) < (firstMomentGap ν k : ℝ) := Int.cast_pos.mpr hgap
    rw [firstMomentGap_eq_sub] at hgapR; push_cast at hgapR
    obtain ⟨t, ht1, ht2⟩ := exists_between (show -Real.pi * ((ν : ℝ) + (tupleMin k : ℝ)) <
        Real.pi * ((ν : ℝ) - (tupleMax k : ℝ)) by nlinarith)
    exact ⟨t, (hbounds t).mpr ⟨ht1, ht2⟩⟩

/-! ### Second-Moment Tuples and Line Lengths -/

/-- Predicate characterizing second-moment even zero-sum tuples `k : Fin ν → ℤ`, whose coordinate
differences are divisible by `2 * ν` and whose spread satisfies `tupleRange k < 2 * ν^2`. -/
def IsSecondMomentTuple (ν : ℕ) (k : Fin ν → ℤ) : Prop :=
  (∀ a, Even (k a)) ∧ ∑ a, k a = 0 ∧ (∀ a b, (2 * (ν : ℤ)) ∣ (k a - k b)) ∧
    0 < 2 * (ν : ℤ) ^ 2 - tupleRange k

lemma isSecondMomentTuple_def (ν : ℕ) (k : Fin ν → ℤ) :
    IsSecondMomentTuple ν k = ((∀ a, Even (k a)) ∧ ∑ a, k a = 0 ∧
      (∀ a b, (2 * (ν : ℤ)) ∣ (k a - k b)) ∧ 0 < 2 * (ν : ℤ) ^ 2 - tupleRange k) := rfl

@[simp, grind =]
lemma isSecondMomentTuple_iff (ν : ℕ) (k : Fin ν → ℤ) :
    IsSecondMomentTuple ν k ↔ (∀ a, Even (k a)) ∧ ∑ a, k a = 0 ∧
      (∀ a b, (2 * (ν : ℤ)) ∣ (k a - k b)) ∧ 0 < 2 * (ν : ℤ) ^ 2 - tupleRange k := Iff.rfl

namespace IsSecondMomentTuple

lemma even {ν : ℕ} {k : Fin ν → ℤ} (hk : IsSecondMomentTuple ν k) (a : Fin ν) :
    Even (k a) := hk.1 a

lemma sum_eq_zero {ν : ℕ} {k : Fin ν → ℤ} (hk : IsSecondMomentTuple ν k) :
    ∑ a, k a = 0 := hk.2.1

lemma two_mul_dvd_sub {ν : ℕ} {k : Fin ν → ℤ} (hk : IsSecondMomentTuple ν k) (a b : Fin ν) :
    (2 * (ν : ℤ)) ∣ (k a - k b) := hk.2.2.1 a b

lemma range_gap_pos {ν : ℕ} {k : Fin ν → ℤ} (hk : IsSecondMomentTuple ν k) :
    0 < 2 * (ν : ℤ) ^ 2 - tupleRange k := hk.2.2.2

lemma pos {ν : ℕ} {k : Fin ν → ℤ} (hk : IsSecondMomentTuple ν k) : 0 < ν := by
  by_contra h; obtain rfl : ν = 0 := Nat.eq_zero_of_not_pos h
  have := hk.range_gap_pos; simp at this

lemma tupleRange_lt {ν : ℕ} {k : Fin ν → ℤ} (hk : IsSecondMomentTuple ν k) :
    tupleRange k < 2 * (ν : ℤ) ^ 2 := by have := hk.range_gap_pos; linarith

lemma abs_le_two_mul_sq {ν : ℕ} {k : Fin ν → ℤ} (hk : IsSecondMomentTuple ν k) (a : Fin ν) :
    |k a| ≤ 2 * (ν : ℤ) ^ 2 := by
  have hmin := tupleMin_le_zero_of_sum_eq_zero hk.pos hk.sum_eq_zero
  have hmax := zero_le_tupleMax_of_sum_eq_zero hk.pos hk.sum_eq_zero
  have hlt := hk.tupleRange_lt; rw [tupleRange_def] at hlt; rw [abs_le]
  constructor <;> linarith [tupleMin_le k a, le_tupleMax k a]

lemma two_mul_dvd_tupleRange {ν : ℕ} {k : Fin ν → ℤ} (hk : IsSecondMomentTuple ν k) :
    (2 * (ν : ℤ)) ∣ tupleRange k := by
  obtain ⟨a₁, ha₁⟩ := exists_eq_tupleMax hk.pos k
  obtain ⟨a₂, ha₂⟩ := exists_eq_tupleMin hk.pos k
  rw [tupleRange_def, ← ha₁, ← ha₂]; exact hk.two_mul_dvd_sub a₁ a₂

end IsSecondMomentTuple

lemma isSecondMomentTuple_zero_dim (k : Fin 0 → ℤ) : ¬ IsSecondMomentTuple 0 k :=
  fun hk ↦ absurd hk.pos (Nat.lt_irrefl 0)

lemma isSecondMomentTuple_zero {ν : ℕ} (hν : 1 ≤ ν) : IsSecondMomentTuple ν 0 := by
  refine ⟨fun _ ↦ ⟨0, rfl⟩, by simp, fun _ _ ↦ by simp, ?_⟩
  simp only [tupleRange_zero, sub_zero]; positivity

/-- Second-moment parameter-interval width `2 * ν - tupleRange k / ν`. -/
def secondMomentGap (ν : ℕ) (k : Fin ν → ℤ) : ℤ := 2 * (ν : ℤ) - tupleRange k / (ν : ℤ)

lemma secondMomentGap_def (ν : ℕ) (k : Fin ν → ℤ) :
    secondMomentGap ν k = 2 * (ν : ℤ) - tupleRange k / (ν : ℤ) := rfl

@[simp, grind =]
lemma secondMomentGap_zero_dim (k : Fin 0 → ℤ) : secondMomentGap 0 k = 0 := by
  simp [secondMomentGap_def]

@[simp, grind =]
lemma secondMomentGap_zero (ν : ℕ) : secondMomentGap ν 0 = 2 * (ν : ℤ) := by
  simp [secondMomentGap_def]

lemma secondMomentGap_pos_of_isSecondMomentTuple {ν : ℕ} {k : Fin ν → ℤ}
    (hk : IsSecondMomentTuple ν k) : 0 < secondMomentGap ν k := by
  have hν : (0 : ℤ) < ν := Int.natCast_pos.mpr hk.pos
  obtain ⟨m, hm⟩ := hk.two_mul_dvd_tupleRange
  have hm_lt : m < ν := by have hlt := hk.tupleRange_lt; rw [hm] at hlt; nlinarith
  rw [secondMomentGap_def, hm, show 2 * (ν : ℤ) * m = (ν : ℤ) * (2 * m) by ring,
    Int.mul_ediv_cancel_left _ hν.ne']
  omega

/-- Length `π * d^*(k) / √ν` of the second-moment line segment inside `[-π, π]^ν`. -/
noncomputable def secondMomentLineLength (ν : ℕ) (k : Fin ν → ℤ) : ℝ :=
  Real.pi * (secondMomentGap ν k : ℝ) / Real.sqrt ν

lemma secondMomentLineLength_def (ν : ℕ) (k : Fin ν → ℤ) :
    secondMomentLineLength ν k = Real.pi * (secondMomentGap ν k : ℝ) / Real.sqrt ν := rfl

@[simp, grind =]
lemma secondMomentLineLength_zero_dim (k : Fin 0 → ℤ) : secondMomentLineLength 0 k = 0 := by
  simp [secondMomentLineLength_def]

lemma secondMomentLineLength_pos_of_isSecondMomentTuple {ν : ℕ} {k : Fin ν → ℤ}
    (hk : IsSecondMomentTuple ν k) : 0 < secondMomentLineLength ν k := by
  rw [secondMomentLineLength_def]
  have hgap : (0 : ℝ) < (secondMomentGap ν k : ℝ) :=
    Int.cast_pos.mpr (secondMomentGap_pos_of_isSecondMomentTuple hk)
  exact div_pos (mul_pos Real.pi_pos hgap) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk.pos))

/-- Finite set of all second-moment even zero-sum tuples `k : Fin ν → ℤ`. -/
noncomputable def secondMomentTuples (ν : ℕ) : Finset (Fin ν → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin ν ↦
    Finset.Icc (-2 * (ν : ℤ) ^ 2) (2 * (ν : ℤ) ^ 2)).filter (IsSecondMomentTuple ν)

lemma secondMomentTuples_def (ν : ℕ) :
    secondMomentTuples ν = by
      classical
      exact (Fintype.piFinset fun _ : Fin ν ↦
        Finset.Icc (-2 * (ν : ℤ) ^ 2) (2 * (ν : ℤ) ^ 2)).filter (IsSecondMomentTuple ν) := rfl

@[simp, grind =]
lemma mem_secondMomentTuples_iff {ν : ℕ} {k : Fin ν → ℤ} :
    k ∈ secondMomentTuples ν ↔ IsSecondMomentTuple ν k := by
  classical
  rw [secondMomentTuples_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun hk ↦ ⟨fun a ↦ Finset.mem_Icc.mpr ?_, hk⟩⟩
  have habs := hk.abs_le_two_mul_sq a; rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩

@[simp, grind =]
lemma secondMomentTuples_zero_dim : secondMomentTuples 0 = ∅ := by ext; simp

lemma zero_mem_secondMomentTuples {ν : ℕ} (hν : 1 ≤ ν) :
    (0 : Fin ν → ℤ) ∈ secondMomentTuples ν :=
  mem_secondMomentTuples_iff.mpr (isSecondMomentTuple_zero hν)

/-! ### Private Combinatorial Bijections and Modular Zero-Sum Counts -/

private def natSup {ν : ℕ} (s : Fin ν → ℕ) : ℕ :=
  if h : 0 < ν then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) s else 0

private lemma le_natSup {ν : ℕ} (s : Fin ν → ℕ) (a : Fin ν) : s a ≤ natSup s := by
  simp only [natSup, a.pos, ↓reduceDIte]
  exact Finset.le_sup' s (Finset.mem_univ a)

private lemma natSup_le_iff {ν : ℕ} (hν : 0 < ν) (s : Fin ν → ℕ) (c : ℕ) :
    natSup s ≤ c ↔ ∀ a, s a ≤ c := by
  simp only [natSup, hν, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

private lemma exists_eq_natSup {ν : ℕ} (hν : 0 < ν) (s : Fin ν → ℕ) : ∃ a, s a = natSup s := by
  simp only [natSup, hν, ↓reduceDIte]
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hν⟩⟩) s
  exact ⟨a, ha.symm⟩

private lemma tupleMin_affine {ν : ℕ} (hν : 0 < ν) {c : ℤ} (hc : 0 ≤ c) (d : ℤ)
    {s : Fin ν → ℕ} (hs : ∃ a, s a = 0) :
    tupleMin (fun a ↦ c * (s a : ℤ) - d) = -d := by
  obtain ⟨a₀, ha₀⟩ := hs
  refine le_antisymm ((tupleMin_le _ a₀).trans_eq (by simp [ha₀]))
    ((le_tupleMin_iff hν _ (-d)).mpr fun a ↦ ?_)
  linarith [mul_nonneg hc (Int.natCast_nonneg (s a))]

private lemma tupleRange_affine {ν : ℕ} (hν : 0 < ν) {c : ℤ} (hc : 0 ≤ c) (d : ℤ)
    {s : Fin ν → ℕ} (hs : ∃ a, s a = 0) :
    tupleRange (fun a ↦ c * (s a : ℤ) - d) = c * (natSup s : ℤ) := by
  obtain ⟨a₁, ha₁⟩ := exists_eq_natSup hν s
  have hmax : tupleMax (fun a ↦ c * (s a : ℤ) - d) = c * (natSup s : ℤ) - d := by
    refine le_antisymm ((tupleMax_le_iff hν _ _).mpr fun a ↦ ?_)
      ((le_tupleMax (fun a ↦ c * (s a : ℤ) - d) a₁).trans_eq' (by simp [ha₁]))
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_natSup s a) : (s a : ℤ) ≤ natSup s) hc]
  rw [tupleRange_def, hmax, tupleMin_affine hν hc d hs]; ring

private lemma tupleRange_eq_of_scaled {ν : ℕ} (hν : 0 < ν) {k : Fin ν → ℤ} {c : ℤ} (hc : 0 ≤ c)
    (s : Fin ν → ℕ) (hdiff : ∀ a, k a = tupleMin k + c * (s a : ℤ)) :
    tupleRange k = c * (natSup s : ℤ) := by
  obtain ⟨a₁, ha₁⟩ := exists_eq_natSup hν s
  have hmax : tupleMax k = tupleMin k + c * (natSup s : ℤ) := by
    refine le_antisymm ((tupleMax_le_iff hν k _).mpr fun a ↦ ?_)
      ((le_tupleMax k a₁).trans_eq' (by rw [hdiff a₁, ha₁]))
    linarith [hdiff a, mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (le_natSup s a) : (s a : ℤ) ≤ natSup s) hc]
  rw [tupleRange_def, hmax]; ring

private noncomputable def rangeBox (ν : ℕ) : Finset (Fin ν → ℕ) :=
  Fintype.piFinset fun _ : Fin ν ↦ Finset.range ν

private noncomputable def shiftedTupleFinset (ν : ℕ) : Finset (Fin ν → ℕ) :=
  (rangeBox ν).filter (fun s ↦ ∃ a, s a = 0)

private noncomputable def firstMomentShiftedFinset (ν : ℕ) : Finset (Fin ν → ℕ) :=
  (shiftedTupleFinset ν).filter (fun s ↦ ν ∣ ∑ a, s a)

private lemma mem_rangeBox_iff {ν : ℕ} {s : Fin ν → ℕ} : s ∈ rangeBox ν ↔ ∀ a, s a < ν := by
  simp [rangeBox, Fintype.mem_piFinset, Finset.mem_range]

private lemma mem_shiftedTupleFinset_iff {ν : ℕ} {s : Fin ν → ℕ} :
    s ∈ shiftedTupleFinset ν ↔ (∀ a, s a < ν) ∧ ∃ a, s a = 0 := by
  simp [shiftedTupleFinset, mem_rangeBox_iff]

private lemma mem_firstMomentShiftedFinset_iff {ν : ℕ} {s : Fin ν → ℕ} :
    s ∈ firstMomentShiftedFinset ν ↔ (∀ a, s a < ν) ∧ (∃ a, s a = 0) ∧ ν ∣ ∑ a, s a := by
  simp [firstMomentShiftedFinset, mem_shiftedTupleFinset_iff, and_assoc]

private lemma card_shiftedTupleFinset {ν : ℕ} (hν : 1 ≤ ν) :
    (shiftedTupleFinset ν).card = ν ^ ν - (ν - 1) ^ ν := by
  have hcomp : rangeBox ν \ shiftedTupleFinset ν =
      Fintype.piFinset fun _ : Fin ν ↦ (Finset.range ν).erase 0 := by
    ext s
    simp only [Finset.mem_sdiff, mem_rangeBox_iff, mem_shiftedTupleFinset_iff, not_and,
      not_exists, Fintype.mem_piFinset, Finset.mem_erase, Finset.mem_range]
    exact ⟨fun ⟨hs, hne⟩ a ↦ ⟨hne hs a, hs a⟩, fun h ↦ ⟨fun a ↦ (h a).2, fun _ a ↦ (h a).1⟩⟩
  have hcard_comp : (rangeBox ν \ shiftedTupleFinset ν).card = (ν - 1) ^ ν := by
    rw [hcomp, Fintype.card_piFinset]
    simp [Finset.card_erase_of_mem (Finset.mem_range.mpr hν)]
  have hsub : shiftedTupleFinset ν ⊆ rangeBox ν := Finset.filter_subset _ _
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  have hbox : (rangeBox ν).card = ν ^ ν := by simp [rangeBox]
  rw [hcard_comp, hbox] at hsum; omega

private lemma natSup_lt_of_mem_shifted {ν : ℕ} (hν : 1 ≤ ν) {s : Fin ν → ℕ}
    (hs : s ∈ shiftedTupleFinset ν) : natSup s < ν := by
  obtain ⟨a, ha⟩ := exists_eq_natSup hν s; exact ha ▸ (mem_shiftedTupleFinset_iff.mp hs).1 a

private def shiftMin (ν : ℕ) (hν : 1 ≤ ν) (a : Fin ν → ℕ) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hν⟩⟩) a

private lemma shiftMin_le {ν : ℕ} (hν : 1 ≤ ν) (a : Fin ν → ℕ) (i : Fin ν) :
    shiftMin ν hν a ≤ a i := Finset.inf'_le a (Finset.mem_univ i)

private lemma exists_eq_shiftMin {ν : ℕ} (hν : 1 ≤ ν) (a : Fin ν → ℕ) :
    ∃ i, a i = shiftMin ν hν a := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hν⟩⟩) a
  exact ⟨i, hi.symm⟩

private lemma shiftMin_add_const {ν : ℕ} (hν : 1 ≤ ν) (s : Fin ν → ℕ)
    (hs : ∃ i, s i = 0) (d : ℕ) : shiftMin ν hν (fun i ↦ s i + d) = d := by
  obtain ⟨i₀, hi₀⟩ := hs
  refine le_antisymm ((shiftMin_le hν _ i₀).trans_eq (by simp [hi₀])) ?_
  rw [shiftMin, Finset.le_inf'_iff]; exact fun i _ ↦ Nat.le_add_left d (s i)

private lemma sum_nat_sub_gap_eq_card_pair {ν : ℕ} (hν : 1 ≤ ν)
    (F : Finset (Fin ν → ℕ)) (hF : F ⊆ shiftedTupleFinset ν)
    (T : Finset (Fin ν → ℕ)) (hT : T ⊆ rangeBox ν)
    (hTF : ∀ s ∈ F, ∀ m ∈ Finset.Ico (natSup s) ν, (fun i ↦ s i + (ν - 1 - m)) ∈ T)
    (hFT : ∀ a ∈ T, (fun i ↦ a i - shiftMin ν hν a) ∈ F ∧
      ν - 1 - shiftMin ν hν a ∈ Finset.Ico (natSup (fun i ↦ a i - shiftMin ν hν a)) ν) :
    ∑ s ∈ F, (ν - natSup s) = T.card := by
  have hsigma :
      (F.sigma (fun s ↦ Finset.Ico (natSup s) ν)).card = ∑ s ∈ F, (ν - natSup s) := by
    rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun s _ ↦ Nat.card_Ico _ _
  rw [← hsigma]
  refine Finset.card_nbij' (fun p i ↦ p.1 i + (ν - 1 - p.2))
    (fun a ↦ ⟨fun i ↦ a i - shiftMin ν hν a, ν - 1 - shiftMin ν hν a⟩) ?_ ?_ ?_ ?_
  · rintro ⟨s, m⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma] at hp
    exact hTF s hp.1 m hp.2
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_sigma]
    exact hFT a ha
  · rintro ⟨s, m⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ico] at hp
    have hs_mem := mem_shiftedTupleFinset_iff.mp (hF hp.1)
    have hmin := shiftMin_add_const hν s hs_mem.2 (ν - 1 - m)
    refine Sigma.ext (funext fun i ↦ ?_) (heq_of_eq ?_)
    · dsimp only; rw [hmin]; omega
    · dsimp only; rw [hmin]; omega
  · intro a ha
    have ha_box := mem_rangeBox_iff.mp (hT ha)
    obtain ⟨i₀, hi₀⟩ := exists_eq_shiftMin hν a
    have hmin_lt : shiftMin ν hν a < ν := hi₀ ▸ ha_box i₀
    ext i; dsimp only; have hle := shiftMin_le hν a i; omega

private lemma sum_gap_shiftedTupleFinset {ν : ℕ} (hν : 1 ≤ ν) :
    ∑ s ∈ shiftedTupleFinset ν, (ν - natSup s) = ν ^ ν := by
  have hbox : (rangeBox ν).card = ν ^ ν := by simp [rangeBox]
  rw [← hbox]
  refine sum_nat_sub_gap_eq_card_pair hν (shiftedTupleFinset ν) Finset.Subset.rfl
    (rangeBox ν) Finset.Subset.rfl ?_ ?_
  · intro s _ m hm; rw [mem_rangeBox_iff]; intro i
    have hsi := le_natSup s i; have hm' := Finset.mem_Ico.mp hm; omega
  · intro a ha
    have ha' := mem_rangeBox_iff.mp ha
    obtain ⟨i₀, hi₀⟩ := exists_eq_shiftMin hν a
    have hmin_lt : shiftMin ν hν a < ν := hi₀ ▸ ha' i₀
    refine ⟨mem_shiftedTupleFinset_iff.mpr
      ⟨fun i ↦ lt_of_le_of_lt (Nat.sub_le _ _) (ha' i), i₀, by rw [hi₀, Nat.sub_self]⟩,
      Finset.mem_Ico.mpr ⟨(natSup_le_iff hν _ _).mpr fun i ↦ ?_, by omega⟩⟩
    have hai := ha' i; have hle := shiftMin_le hν a i; omega

private noncomputable def zeroSumModFinset (ν : ℕ) [NeZero ν] : Finset (Fin ν → ZMod ν) :=
  Finset.univ.filter fun a ↦ ∑ i, a i = 0

private lemma card_zeroSumModFinset {ν : ℕ} [NeZero ν] :
    (zeroSumModFinset ν).card = ν ^ (ν - 1) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne ν)
  subst hn
  have hcard : (Finset.univ : Finset (Fin n → ZMod (n + 1))).card = (n + 1) ^ n := by
    simp [ZMod.card]
  rw [Nat.succ_sub_one, ← hcard]
  refine Finset.card_nbij' (fun a ↦ Fin.tail a) (fun b ↦ Fin.cons (-∑ i, b i) b) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro b _; rw [Finset.mem_coe, zeroSumModFinset, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [Fin.sum_univ_succ]; simp⟩
  · intro a ha
    rw [Finset.mem_coe, zeroSumModFinset, Finset.mem_filter] at ha
    have hsum : a 0 + ∑ i, Fin.tail a i = 0 := by simpa [Fin.sum_univ_succ, Fin.tail] using ha.2
    have ha0 : -∑ i, Fin.tail a i = a 0 := neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hsum)
    ext i; refine Fin.cases ?_ (fun j ↦ by simp [Fin.tail]) i; simpa using ha0
  · intro b _; ext i; simp [Fin.tail]

private lemma sum_gap_firstMomentShiftedFinset {ν : ℕ} (hν : 1 ≤ ν) :
    ∑ s ∈ firstMomentShiftedFinset ν, (ν - natSup s) = ν ^ (ν - 1) := by
  have : NeZero ν := ⟨by omega⟩
  let T : Finset (Fin ν → ℕ) := (rangeBox ν).filter (fun a ↦ ν ∣ ∑ i, a i)
  have hsum : ∑ s ∈ firstMomentShiftedFinset ν, (ν - natSup s) = T.card := by
    refine sum_nat_sub_gap_eq_card_pair hν (firstMomentShiftedFinset ν)
      (Finset.filter_subset _ _) T (Finset.filter_subset _ _) ?_ ?_
    · intro s hs m hm
      have hs' := mem_firstMomentShiftedFinset_iff.mp hs
      have hm' := Finset.mem_Ico.mp hm
      rw [Finset.mem_filter, mem_rangeBox_iff]
      refine ⟨fun i ↦ by have hsi := le_natSup s i; omega, ?_⟩
      have hadd : ∑ i : Fin ν, (s i + (ν - 1 - m)) = (∑ i, s i) + ν * (ν - 1 - m) := by
        simp [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      exact hadd ▸ dvd_add hs'.2.2 (dvd_mul_right ν _)
    · intro a ha
      rw [Finset.mem_filter, mem_rangeBox_iff] at ha
      obtain ⟨i₀, hi₀⟩ := exists_eq_shiftMin hν a
      have hmin_lt : shiftMin ν hν a < ν := hi₀ ▸ ha.1 i₀
      have hsum_a : ∑ i : Fin ν, a i =
          (∑ i : Fin ν, (a i - shiftMin ν hν a)) + ν * shiftMin ν hν a := by
        calc
          ∑ i : Fin ν, a i = ∑ i : Fin ν, ((a i - shiftMin ν hν a) + shiftMin ν hν a) :=
            Finset.sum_congr rfl fun i _ ↦ (Nat.sub_add_cancel (shiftMin_le hν a i)).symm
          _ = (∑ i : Fin ν, (a i - shiftMin ν hν a)) + ν * shiftMin ν hν a := by
            simp [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hdvd : ν ∣ ∑ i : Fin ν, (a i - shiftMin ν hν a) :=
        (Nat.dvd_add_left (dvd_mul_right ν _)).mp (hsum_a ▸ ha.2)
      refine ⟨mem_firstMomentShiftedFinset_iff.mpr
        ⟨fun i ↦ lt_of_le_of_lt (Nat.sub_le _ _) (ha.1 i), ⟨i₀, by rw [hi₀, Nat.sub_self]⟩, hdvd⟩,
        Finset.mem_Ico.mpr ⟨(natSup_le_iff hν _ _).mpr fun i ↦ ?_, by omega⟩⟩
      have hai := ha.1 i; have hle := shiftMin_le hν a i; omega
  rw [hsum, ← card_zeroSumModFinset (ν := ν)]
  refine Finset.card_nbij' (fun a i ↦ (a i : ZMod ν)) (fun z i ↦ (z i).val) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter, mem_rangeBox_iff] at ha
    rw [Finset.mem_coe, zeroSumModFinset, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff]; exact ha.2⟩
  · intro z hz
    rw [Finset.mem_coe, zeroSumModFinset, Finset.mem_filter] at hz
    rw [Finset.mem_coe, Finset.mem_filter, mem_rangeBox_iff]
    refine ⟨fun i ↦ ZMod.val_lt (z i), ?_⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]; simpa [ZMod.natCast_zmod_val] using hz.2
  · intro a ha; rw [Finset.mem_coe, Finset.mem_filter, mem_rangeBox_iff] at ha
    ext i; exact ZMod.val_natCast_of_lt (ha.1 i)
  · intro z _; ext i; exact ZMod.natCast_zmod_val (z i)

private noncomputable def nonzeroModPi (ν : ℕ) [NeZero ν] (m : ℕ) : Finset (Fin m → ZMod ν) :=
  Fintype.piFinset fun _ : Fin m ↦ Finset.univ.erase (0 : ZMod ν)

private noncomputable def nonzeroModSumCount (ν : ℕ) [NeZero ν] (m : ℕ) (x : ZMod ν) : ℕ :=
  ((nonzeroModPi ν m).filter (fun f ↦ ∑ i, f i = x)).card

private lemma nonzeroModSumCount_zero {ν : ℕ} [NeZero ν] : nonzeroModSumCount ν 0 0 = 1 := by
  have huniv : (nonzeroModPi ν 0).filter (fun f ↦ ∑ i, f i = (0 : ZMod ν)) = Finset.univ := by
    ext f; simp [nonzeroModPi]
  rw [nonzeroModSumCount, huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]

private lemma nonzeroModSumCount_succ {ν : ℕ} [NeZero ν] (m : ℕ) (x : ZMod ν) :
    nonzeroModSumCount ν (m + 1) x + nonzeroModSumCount ν m x = (ν - 1) ^ m := by
  have hcard_pi : (nonzeroModPi ν m).card = (ν - 1) ^ m := by
    simp [nonzeroModPi, Finset.card_erase_of_mem, ZMod.card]
  have hsum_all : ∑ z : ZMod ν, nonzeroModSumCount ν m z = (ν - 1) ^ m := by
    have hfib_sum := Finset.card_eq_sum_card_fiberwise (s := nonzeroModPi ν m)
      (t := (Finset.univ : Finset (ZMod ν))) (f := fun f ↦ ∑ i, f i)
      (fun _ _ ↦ Finset.mem_univ _)
    rw [hcard_pi] at hfib_sum
    simpa only [nonzeroModSumCount] using hfib_sum.symm
  have hfib : nonzeroModSumCount ν (m + 1) x =
      ∑ z ∈ Finset.univ.erase x, nonzeroModSumCount ν m z := by
    have hsplit :
        ((nonzeroModPi ν (m + 1)).filter (fun f ↦ ∑ i, f i = x)).card =
          ((Finset.univ.erase x).sigma
            (fun z ↦ (nonzeroModPi ν m).filter (fun g ↦ ∑ i, g i = z))).card := by
      refine Finset.card_nbij' (fun f ↦ ⟨∑ i, Fin.tail f i, Fin.tail f⟩)
        (fun p ↦ Fin.cons (α := fun _ ↦ ZMod ν) (x - p.1) p.2) ?_ ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_coe, Finset.mem_filter] at hf
        have hmem := Fintype.mem_piFinset.mp hf.1
        have hsum : f 0 + ∑ i, Fin.tail f i = x := by
          simpa [Fin.sum_univ_succ, Fin.tail] using hf.2
        have hne : ∑ i, Fin.tail f i ≠ x := fun heq ↦ by
          rw [heq] at hsum
          have hf0 : f 0 = 0 := by rw [← add_sub_cancel_right (f 0) x, hsum, sub_self]
          exact (Finset.mem_erase.mp (hmem 0)).1 hf0
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter,
          nonzeroModPi, Fintype.mem_piFinset]
        exact ⟨⟨hne, Finset.mem_univ _⟩,
          ⟨fun i ↦ ⟨(Finset.mem_erase.mp (hmem i.succ)).1, Finset.mem_univ _⟩, by simp⟩⟩
      · rintro ⟨z, g⟩ hp
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter,
          nonzeroModPi, Fintype.mem_piFinset] at hp ⊢
        refine ⟨fun i ↦ ?_, ?_⟩
        · refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp [sub_eq_zero, hp.1.1.symm]
          · exact hp.2.1 j
        · rw [Fin.sum_univ_succ]; simp [hp.2.2]
      · intro f hf
        rw [Finset.mem_coe, Finset.mem_filter] at hf
        have hsum : f 0 + ∑ i, Fin.tail f i = x := by
          simpa [Fin.sum_univ_succ, Fin.tail] using hf.2
        have hf0 : x - ∑ i, Fin.tail f i = f 0 := sub_eq_iff_eq_add.mpr hsum.symm
        dsimp only
        ext i; refine Fin.cases ?_ (fun j ↦ by simp [Fin.tail]) i; simpa using hf0
      · rintro ⟨z, g⟩ hp
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hp
        dsimp only
        have h1 : ∑ i, Fin.tail (Fin.cons (α := fun _ ↦ ZMod ν) (x - z) g) i = z := by
          rw [Fin.tail_cons]; exact hp.2.2
        refine Sigma.ext h1 ?_
        dsimp only
        exact heq_of_eq (Fin.tail_cons _ _)
    rw [nonzeroModSumCount, hsplit, Finset.card_sigma]; rfl
  rw [hfib, add_comm, Finset.add_sum_erase Finset.univ (nonzeroModSumCount ν m) (Finset.mem_univ x)]
  exact hsum_all

private lemma mul_nonzeroModSumCount_zero {ν : ℕ} [NeZero ν] (m : ℕ) :
    (ν : ℤ) * (nonzeroModSumCount ν m 0 : ℤ) =
      ((ν : ℤ) - 1) ^ m + ((ν : ℤ) - 1) * (-1 : ℤ) ^ m := by
  have hν : 1 ≤ ν := NeZero.pos ν
  induction m with
  | zero => rw [nonzeroModSumCount_zero]; simp
  | succ m ih =>
    have hrec : (nonzeroModSumCount ν (m + 1) 0 : ℤ) =
        ((ν : ℤ) - 1) ^ m - (nonzeroModSumCount ν m 0 : ℤ) := by
      have hz : ((nonzeroModSumCount ν (m + 1) 0 + nonzeroModSumCount ν m 0 : ℕ) : ℤ) =
          (((ν - 1) ^ m : ℕ) : ℤ) := congrArg Nat.cast (nonzeroModSumCount_succ m 0)
      push_cast [hν] at hz; linarith
    calc
      (ν : ℤ) * (nonzeroModSumCount ν (m + 1) 0 : ℤ)
          = (ν : ℤ) * (((ν : ℤ) - 1) ^ m - (nonzeroModSumCount ν m 0 : ℤ)) := by rw [hrec]
      _ = (ν : ℤ) * ((ν : ℤ) - 1) ^ m -
            (((ν : ℤ) - 1) ^ m + ((ν : ℤ) - 1) * (-1 : ℤ) ^ m) := by rw [← ih]; ring
      _ = ((ν : ℤ) - 1) ^ (m + 1) + ((ν : ℤ) - 1) * (-1 : ℤ) ^ (m + 1) := by ring

private lemma mul_card_firstMomentShiftedFinset {ν : ℕ} (hν : 1 ≤ ν) :
    (ν : ℤ) * ((firstMomentShiftedFinset ν).card : ℤ) =
      (ν : ℤ) ^ ν - ((ν : ℤ) - 1) ^ ν - ((ν : ℤ) - 1) * (-1 : ℤ) ^ ν := by
  have : NeZero ν := ⟨by omega⟩
  have hsplit : zeroSumModFinset ν =
      (zeroSumModFinset ν).filter (fun z ↦ ∃ i, z i = 0) ∪
        (nonzeroModPi ν ν).filter (fun z ↦ ∑ i, z i = 0) := by
    ext z
    simp only [zeroSumModFinset, nonzeroModPi, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Fintype.mem_piFinset, Finset.mem_erase, and_true]
    by_cases hex : ∃ i, z i = 0
    · exact ⟨fun hz ↦ Or.inl ⟨hz, hex⟩, by rintro (⟨hz, _⟩ | ⟨_, hz⟩) <;> exact hz⟩
    · have hne : ∀ i, z i ≠ 0 := by push Not at hex; exact hex
      exact ⟨fun hz ↦ Or.inr ⟨hne, hz⟩, by rintro (⟨hz, _⟩ | ⟨_, hz⟩) <;> exact hz⟩
  have hdisj : Disjoint ((zeroSumModFinset ν).filter (fun z ↦ ∃ i, z i = 0))
      ((nonzeroModPi ν ν).filter (fun z ↦ ∑ i, z i = 0)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rw [Finset.mem_filter] at hz1 hz2
    obtain ⟨i, hi⟩ := hz1.2
    exact (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hz2.1 i)).1 hi
  have hmatch : (firstMomentShiftedFinset ν).card =
      ((zeroSumModFinset ν).filter (fun z ↦ ∃ i, z i = 0)).card := by
    refine Finset.card_nbij' (fun s i ↦ (s i : ZMod ν)) (fun z i ↦ (z i).val) ?_ ?_ ?_ ?_
    · intro s hs
      have hs' := mem_firstMomentShiftedFinset_iff.mp (Finset.mem_coe.mp hs)
      rw [Finset.mem_coe, Finset.mem_filter, zeroSumModFinset, Finset.mem_filter]
      obtain ⟨i, hi⟩ := hs'.2.1
      exact ⟨⟨Finset.mem_univ _, by rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff]; exact hs'.2.2⟩,
        i, by simp [hi]⟩
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_filter, zeroSumModFinset, Finset.mem_filter] at hz
      rw [Finset.mem_coe, mem_firstMomentShiftedFinset_iff]
      obtain ⟨i, hi⟩ := hz.2
      refine ⟨fun j ↦ ZMod.val_lt (z j), ⟨i, by simp [hi]⟩, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]; simpa [ZMod.natCast_zmod_val] using hz.1.2
    · intro s hs; have hs' := mem_firstMomentShiftedFinset_iff.mp (Finset.mem_coe.mp hs)
      ext i; exact ZMod.val_natCast_of_lt (hs'.1 i)
    · intro z _; ext i; exact ZMod.natCast_zmod_val (z i)
  have hadd_nat : (firstMomentShiftedFinset ν).card + nonzeroModSumCount ν ν 0 = ν ^ (ν - 1) := by
    rw [← card_zeroSumModFinset (ν := ν), hsplit, Finset.card_union_of_disjoint hdisj, hmatch,
      nonzeroModSumCount]
  have hadd : ((firstMomentShiftedFinset ν).card : ℤ) + (nonzeroModSumCount ν ν 0 : ℤ) =
      (ν : ℤ) ^ (ν - 1) := by exact_mod_cast hadd_nat
  have hpow : (ν : ℤ) * (ν : ℤ) ^ (ν - 1) = (ν : ℤ) ^ ν := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hν]
  calc
    (ν : ℤ) * ((firstMomentShiftedFinset ν).card : ℤ)
        = (ν : ℤ) * ((ν : ℤ) ^ (ν - 1) - (nonzeroModSumCount ν ν 0 : ℤ)) := by rw [← hadd]; ring
    _ = (ν : ℤ) * (ν : ℤ) ^ (ν - 1) - (ν : ℤ) * (nonzeroModSumCount ν ν 0 : ℤ) := by ring
    _ = (ν : ℤ) ^ ν - (((ν : ℤ) - 1) ^ ν + ((ν : ℤ) - 1) * (-1 : ℤ) ^ ν) := by
          rw [hpow, mul_nonzeroModSumCount_zero ν]
    _ = (ν : ℤ) ^ ν - ((ν : ℤ) - 1) ^ ν - ((ν : ℤ) - 1) * (-1 : ℤ) ^ ν := by ring

private def toShifted1 {ν : ℕ} (k : Fin ν → ℤ) (a : Fin ν) : ℕ :=
  ((k a - tupleMin k) / 2).toNat

private def ofShifted1 (ν : ℕ) (s : Fin ν → ℕ) (a : Fin ν) : ℤ :=
  2 * (s a : ℤ) - 2 * ((∑ b, (s b : ℤ)) / (ν : ℤ))

private lemma two_mul_toShifted1_eq {ν : ℕ} {k : Fin ν → ℤ}
    (hk : IsAdmissibleEvenTuple ν k) (a : Fin ν) :
    2 * (toShifted1 k a : ℤ) = k a - tupleMin k := by
  obtain ⟨q, hq⟩ := even_tupleMin_of_forall_even hk.even
  obtain ⟨r, hr⟩ := hk.even a
  have hnonneg : 0 ≤ (k a - tupleMin k) / 2 :=
    Int.ediv_nonneg (sub_nonneg.mpr (tupleMin_le k a)) (by norm_num)
  have hev : k a - tupleMin k = 2 * (r - q) := by rw [hr, hq]; ring
  rw [toShifted1, Int.toNat_of_nonneg hnonneg, hev, Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma toShifted1_mem {ν : ℕ} {k : Fin ν → ℤ} (hk : IsAdmissibleEvenTuple ν k) :
    toShifted1 k ∈ firstMomentShiftedFinset ν := by
  obtain ⟨a₀, ha₀⟩ := exists_eq_tupleMin hk.pos k
  obtain ⟨q, hq⟩ := even_tupleMin_of_forall_even hk.even
  rw [mem_firstMomentShiftedFinset_iff]
  refine ⟨fun a ↦ ?_, ⟨a₀, by simp [toShifted1, ha₀]⟩, ?_⟩
  · have hlt : (2 : ℤ) * (toShifted1 k a : ℤ) < 2 * (ν : ℤ) := by
      calc
        2 * (toShifted1 k a : ℤ) = k a - tupleMin k := two_mul_toShifted1_eq hk a
        _ ≤ tupleMax k - tupleMin k := sub_le_sub_right (le_tupleMax k a) _
        _ < 2 * (ν : ℤ) := hk.tupleRange_lt
    exact Int.ofNat_lt.mp (by linarith)
  · have h0 : 2 * ∑ a, (toShifted1 k a : ℤ) = ∑ a, (k a - tupleMin k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ two_mul_toShifted1_eq hk a
    rw [Finset.sum_sub_distrib, hk.sum_eq_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hq] at h0
    rw [← Int.natCast_dvd_natCast, Nat.cast_sum]; exact ⟨-q, by linarith⟩

private lemma ofShifted1_mem {ν : ℕ} (hν : 1 ≤ ν) {s : Fin ν → ℕ}
    (hs : s ∈ firstMomentShiftedFinset ν) : ofShifted1 ν s ∈ admissibleEvenTuples ν := by
  have hs' := mem_firstMomentShiftedFinset_iff.mp hs
  obtain ⟨m, hm⟩ := hs'.2.2
  have hdiv : (∑ b, (s b : ℤ)) / (ν : ℤ) = (m : ℤ) := by
    rw [← Nat.cast_sum, hm, Nat.cast_mul, Int.mul_ediv_cancel_left _ (Int.natCast_pos.mpr hν).ne']
  have hk_eq : ofShifted1 ν s = fun a ↦ 2 * (s a : ℤ) - 2 * (m : ℤ) := by
    ext a; rw [ofShifted1, hdiv]
  rw [mem_admissibleEvenTuples_iff, isAdmissibleEvenTuple_iff, hk_eq]
  refine ⟨fun a ↦ ⟨(s a : ℤ) - m, by ring⟩, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum, hm, Nat.cast_mul]; ring
  · rw [firstMomentGap_def, tupleRange_affine hν (by norm_num) (2 * (m : ℤ)) hs'.2.1]
    have hsup_z : (natSup s : ℤ) < ν :=
      Int.ofNat_lt.mpr (natSup_lt_of_mem_shifted hν (Finset.filter_subset _ _ hs))
    linarith

private lemma firstMoment_left_inv {ν : ℕ} {k : Fin ν → ℤ} (hk : IsAdmissibleEvenTuple ν k) :
    ofShifted1 ν (toShifted1 k) = k := by
  obtain ⟨q, hq⟩ := even_tupleMin_of_forall_even hk.even
  have h0 : 2 * ∑ b, (toShifted1 k b : ℤ) = ∑ b, (k b - tupleMin k) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ two_mul_toShifted1_eq hk b
  rw [Finset.sum_sub_distrib, hk.sum_eq_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hq] at h0
  have hdiv : (∑ b, (toShifted1 k b : ℤ)) / (ν : ℤ) = -q := by
    rw [show ∑ b, (toShifted1 k b : ℤ) = (ν : ℤ) * (-q) by linarith,
      Int.mul_ediv_cancel_left _ (Int.natCast_pos.mpr hk.pos).ne']
  ext a; rw [ofShifted1, hdiv]; linarith [two_mul_toShifted1_eq hk a]

private lemma firstMoment_right_inv {ν : ℕ} (hν : 1 ≤ ν) {s : Fin ν → ℕ}
    (hs : s ∈ firstMomentShiftedFinset ν) : toShifted1 (ofShifted1 ν s) = s := by
  have hs' := mem_firstMomentShiftedFinset_iff.mp hs
  obtain ⟨m, hm⟩ := hs'.2.2
  have hdiv : (∑ b, (s b : ℤ)) / (ν : ℤ) = (m : ℤ) := by
    rw [← Nat.cast_sum, hm, Nat.cast_mul, Int.mul_ediv_cancel_left _ (Int.natCast_pos.mpr hν).ne']
  have hk_eq : ofShifted1 ν s = fun a ↦ 2 * (s a : ℤ) - 2 * (m : ℤ) := by
    ext a; rw [ofShifted1, hdiv]
  have hmin := tupleMin_affine hν (c := 2) (by norm_num) (2 * (m : ℤ)) hs'.2.1
  ext a; rw [toShifted1, hk_eq, hmin]
  rw [show 2 * (s a : ℤ) - 2 * (m : ℤ) - -(2 * (m : ℤ)) = 2 * (s a : ℤ) by ring,
    Int.mul_ediv_cancel_left _ (by norm_num)]
  simp

private lemma firstMomentGap_eq_two_mul_sub_natSup {ν : ℕ} {k : Fin ν → ℤ}
    (hk : IsAdmissibleEvenTuple ν k) :
    firstMomentGap ν k = 2 * ((ν : ℤ) - (natSup (toShifted1 k) : ℤ)) := by
  have hr := tupleRange_eq_of_scaled hk.pos (k := k) (c := 2) (by norm_num) (toShifted1 k)
    (fun a ↦ by linarith [two_mul_toShifted1_eq hk a])
  rw [firstMomentGap_def, hr]; ring

/-! ### First-Moment Enumeration Theorems (`\eqref{M=}`, Lemma 1.6, `\eqref{coeff1}`,
`\eqref{coeff2}`, `\eqref{3.04}`) -/

/-- Exact total normalized parameter-interval width `2 * ν ^ (ν - 1)` over all admissible
even zero-sum tuples `k : Fin ν → ℤ` for `1 ≤ ν`. -/
theorem sum_firstMomentGap_admissibleEvenTuples {ν : ℕ} (hν : 1 ≤ ν) :
    ∑ k ∈ admissibleEvenTuples ν, firstMomentGap ν k = 2 * (ν : ℤ) ^ (ν - 1) := by
  have hbij :
      ∑ k ∈ admissibleEvenTuples ν, firstMomentGap ν k =
        ∑ s ∈ firstMomentShiftedFinset ν, 2 * ((ν : ℤ) - (natSup s : ℤ)) :=
    Finset.sum_nbij' toShifted1 (ofShifted1 ν)
      (fun k hk ↦ toShifted1_mem (mem_admissibleEvenTuples_iff.mp hk))
      (fun s hs ↦ ofShifted1_mem hν hs)
      (fun k hk ↦ firstMoment_left_inv (mem_admissibleEvenTuples_iff.mp hk))
      (fun s hs ↦ firstMoment_right_inv hν hs)
      (fun k hk ↦ firstMomentGap_eq_two_mul_sub_natSup (mem_admissibleEvenTuples_iff.mp hk))
  rw [hbij, ← Finset.mul_sum]
  have hsub : ∀ s ∈ firstMomentShiftedFinset ν,
      ((ν : ℤ) - (natSup s : ℤ)) = ((ν - natSup s : ℕ) : ℤ) := fun s hs ↦
    (Int.ofNat_sub (natSup_lt_of_mem_shifted hν (Finset.filter_subset _ _ hs)).le).symm
  rw [Finset.sum_congr rfl hsub, ← Nat.cast_sum, sum_gap_firstMomentShiftedFinset hν]
  norm_cast

/-- Total length `2 * π * ν ^ (ν - 3 / 2)` of all in-cube segments of lines associated to
admissible even zero-sum tuples `k : Fin ν → ℤ` for `1 ≤ ν`. -/
theorem sum_admissibleLineLength {ν : ℕ} (hν : 1 ≤ ν) :
    ∑ k ∈ admissibleEvenTuples ν, admissibleLineLength ν k =
      2 * Real.pi * (ν : ℝ) ^ ((ν : ℝ) - 3 / 2) := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hsum :
      ∑ k ∈ admissibleEvenTuples ν, admissibleLineLength ν k =
        Real.pi * ((∑ k ∈ admissibleEvenTuples ν, firstMomentGap ν k : ℤ) : ℝ) /
          Real.sqrt ν := by
    simp only [admissibleLineLength_def, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum,
      Int.cast_sum]
  rw [hsum, sum_firstMomentGap_admissibleEvenTuples hν]; push_cast; rw [Real.sqrt_eq_rpow]
  have hpow : ((ν : ℝ) ^ (ν - 1)) / (ν : ℝ) ^ (1 / (2 : ℝ)) = (ν : ℝ) ^ ((ν : ℝ) - 3 / 2) := by
    rw [← Real.rpow_natCast (ν : ℝ) (ν - 1), ← Real.rpow_sub hν_pos, Nat.cast_sub hν, Nat.cast_one]
    congr 1; ring
  calc
    Real.pi * (2 * (ν : ℝ) ^ (ν - 1)) / (ν : ℝ) ^ (1 / (2 : ℝ))
        = 2 * Real.pi * ((ν : ℝ) ^ (ν - 1) / (ν : ℝ) ^ (1 / (2 : ℝ))) := by ring
    _ = 2 * Real.pi * (ν : ℝ) ^ ((ν : ℝ) - 3 / 2) := by rw [hpow]

/-- Exact relation `ν * card (admissibleEvenTuples ν) = ν ^ ν - (ν - 1) ^ ν - (ν - 1) * (-1) ^ ν`
for `1 ≤ ν`. -/
theorem mul_card_admissibleEvenTuples {ν : ℕ} (hν : 1 ≤ ν) :
    (ν : ℤ) * ((admissibleEvenTuples ν).card : ℤ) =
      (ν : ℤ) ^ ν - ((ν : ℤ) - 1) ^ ν - ((ν : ℤ) - 1) * (-1 : ℤ) ^ ν := by
  have hcard : (admissibleEvenTuples ν).card = (firstMomentShiftedFinset ν).card :=
    Finset.card_nbij' toShifted1 (ofShifted1 ν)
      (fun k hk ↦ toShifted1_mem (mem_admissibleEvenTuples_iff.mp hk))
      (fun s hs ↦ ofShifted1_mem hν hs)
      (fun k hk ↦ firstMoment_left_inv (mem_admissibleEvenTuples_iff.mp hk))
      (fun s hs ↦ firstMoment_right_inv hν hs)
  rw [hcard]; exact mul_card_firstMomentShiftedFinset hν

/-- Exact count of non-diagonal admissible even zero-sum tuples `k ≠ 0` for `1 ≤ ν`:
`((ν ^ ν - (ν - 1) ^ ν) - (ν - 1) * (-1) ^ ν) / ν - 1`. -/
theorem card_admissibleEvenTuples_ne_zero {ν : ℕ} (hν : 1 ≤ ν) :
    ((admissibleEvenTuples ν).card : ℤ) - 1 =
      (((ν : ℤ) ^ ν - ((ν : ℤ) - 1) ^ ν) - ((ν : ℤ) - 1) * (-1 : ℤ) ^ ν) / (ν : ℤ) - 1 := by
  rw [← mul_card_admissibleEvenTuples hν, Int.mul_ediv_cancel_left _ (Int.natCast_pos.mpr hν).ne']

/-- Exact sum of spreads `tupleRange k` over all admissible even zero-sum tuples `k : Fin ν → ℤ`
for `1 ≤ ν`. -/
theorem sum_tupleRange_admissibleEvenTuples {ν : ℕ} (hν : 1 ≤ ν) :
    ∑ k ∈ admissibleEvenTuples ν, tupleRange k =
      2 * ((ν : ℤ) - 1) * (ν : ℤ) ^ (ν - 1) - 2 * ((ν : ℤ) - 1) ^ ν -
        2 * ((ν : ℤ) - 1) * (-1 : ℤ) ^ ν := by
  have hsum_gap :
      ∑ k ∈ admissibleEvenTuples ν, firstMomentGap ν k =
        2 * (ν : ℤ) * ((admissibleEvenTuples ν).card : ℤ) -
          ∑ k ∈ admissibleEvenTuples ν, tupleRange k := by
    simp only [firstMomentGap_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have hmul := mul_card_admissibleEvenTuples hν
  have hgap := sum_firstMomentGap_admissibleEvenTuples hν
  have hpow : (ν : ℤ) ^ ν = (ν : ℤ) * (ν : ℤ) ^ (ν - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hν]
  linarith

private lemma admissible_erase_zero_maps_to {ν : ℕ} {k : Fin ν → ℤ}
    (hk : k ∈ (admissibleEvenTuples ν).erase 0) :
    (tupleRange k / 2).toNat ∈ Finset.Ico 2 ν := by
  rw [Finset.mem_erase, mem_admissibleEvenTuples_iff] at hk
  have := hk.2.four_le_tupleRange_of_ne_zero hk.1
  have := hk.2.tupleRange_le_two_mul_sub_two
  rw [Finset.mem_Ico]; omega

private lemma admissible_erase_zero_filter_eq {ν : ℕ} {j : ℕ} (hj : j ∈ Finset.Ico 2 ν) :
    ((admissibleEvenTuples ν).erase 0).filter (fun k ↦ (tupleRange k / 2).toNat = j) =
      (admissibleEvenTuples ν).filter (fun k ↦ tupleRange k = 2 * (j : ℤ)) := by
  classical
  ext k
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase, mem_admissibleEvenTuples_iff]
  constructor
  · rintro ⟨⟨_, hk⟩, hdiv⟩
    obtain ⟨m, hm⟩ := even_tupleRange_of_forall_even hk.even
    have hm_eq : tupleRange k = 2 * m := by rw [hm]; ring
    rw [hm_eq, Int.mul_ediv_cancel_left _ (by norm_num)] at hdiv
    have hm_nonneg : 0 ≤ m := by have := tupleRange_nonneg k; omega
    exact ⟨hk, by rw [hm_eq]; omega⟩
  · rintro ⟨hk, hr⟩
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    have hne : k ≠ 0 := by rintro rfl; simp at hr; omega
    refine ⟨⟨hne, hk⟩, ?_⟩
    rw [hr, Int.mul_ediv_cancel_left _ (by norm_num)]; simp

/-- Decomposition of the non-diagonal admissible tuple count by spread `r = 2 * j` (`2 ≤ j < ν`). -/
theorem card_admissibleEvenTuples_ne_zero_eq_sum_range {ν : ℕ} (hν : 1 ≤ ν) :
    ((admissibleEvenTuples ν).card : ℤ) - 1 =
      ∑ j ∈ Finset.Ico 2 ν,
        (((admissibleEvenTuples ν).filter (fun k ↦ tupleRange k = 2 * (j : ℤ))).card : ℤ) := by
  classical
  have h0 := zero_mem_admissibleEvenTuples hν
  have hpos : 1 ≤ (admissibleEvenTuples ν).card := Finset.one_le_card.mpr ⟨0, h0⟩
  have hcard_nat : ((admissibleEvenTuples ν).erase 0).card =
      ∑ j ∈ Finset.Ico 2 ν,
        ((admissibleEvenTuples ν).filter (fun k ↦ tupleRange k = 2 * (j : ℤ))).card := by
    rw [Finset.card_eq_sum_card_fiberwise (fun _ hk ↦ admissible_erase_zero_maps_to hk)]
    exact Finset.sum_congr rfl fun j hj ↦ congrArg Finset.card (admissible_erase_zero_filter_eq hj)
  have hcard_z : (((admissibleEvenTuples ν).erase 0).card : ℤ) =
      ∑ j ∈ Finset.Ico 2 ν,
        (((admissibleEvenTuples ν).filter (fun k ↦ tupleRange k = 2 * (j : ℤ))).card : ℤ) := by
    exact_mod_cast hcard_nat
  rw [← hcard_z, Finset.card_erase_of_mem h0]; omega

/-- Decomposition of `∑ k ∈ admissibleEvenTuples ν, tupleRange k` by spread `r = 2 * j`. -/
theorem sum_tupleRange_eq_sum_range_decomp {ν : ℕ} (hν : 1 ≤ ν) :
    ∑ k ∈ admissibleEvenTuples ν, tupleRange k =
      ∑ j ∈ Finset.Ico 2 ν,
        (2 * (j : ℤ)) *
          (((admissibleEvenTuples ν).filter (fun k ↦ tupleRange k = 2 * (j : ℤ))).card : ℤ) := by
  classical
  have h0 := zero_mem_admissibleEvenTuples hν
  have herase : ∑ k ∈ admissibleEvenTuples ν, tupleRange k =
      ∑ k ∈ (admissibleEvenTuples ν).erase 0, tupleRange k := by
    rw [← Finset.add_sum_erase (admissibleEvenTuples ν) tupleRange h0]; simp
  rw [herase, ← Finset.sum_fiberwise_of_maps_to (f := tupleRange)
    (fun _ hk ↦ admissible_erase_zero_maps_to hk)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [admissible_erase_zero_filter_eq hj]
  have hconst :
      ∑ k ∈ (admissibleEvenTuples ν).filter (fun k ↦ tupleRange k = 2 * (j : ℤ)), tupleRange k =
        ∑ _k ∈ (admissibleEvenTuples ν).filter (fun k ↦ tupleRange k = 2 * (j : ℤ)),
          (2 * (j : ℤ)) :=
    Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Second-Moment Bijection and Enumeration Theorems (`L^* = 2π ν^(ν - 1/2)`) -/

private def toShifted2 (ν : ℕ) (k : Fin ν → ℤ) (a : Fin ν) : ℕ :=
  ((k a - tupleMin k) / (2 * (ν : ℤ))).toNat

private def ofShifted2 (ν : ℕ) (s : Fin ν → ℕ) (a : Fin ν) : ℤ :=
  2 * (ν : ℤ) * (s a : ℤ) - 2 * ∑ b, (s b : ℤ)

private lemma two_mul_nu_mul_toShifted2_eq {ν : ℕ} {k : Fin ν → ℤ}
    (hk : IsSecondMomentTuple ν k) (a : Fin ν) :
    2 * (ν : ℤ) * (toShifted2 ν k a : ℤ) = k a - tupleMin k := by
  have h2ν_pos : (0 : ℤ) < 2 * (ν : ℤ) := by have := hk.pos; positivity
  obtain ⟨a₀, ha₀⟩ := exists_eq_tupleMin hk.pos k
  obtain ⟨q, hq⟩ := ha₀ ▸ hk.two_mul_dvd_sub a a₀
  have hnonneg : 0 ≤ (k a - tupleMin k) / (2 * (ν : ℤ)) :=
    Int.ediv_nonneg (sub_nonneg.mpr (tupleMin_le k a)) h2ν_pos.le
  rw [toShifted2, Int.toNat_of_nonneg hnonneg, hq, Int.mul_ediv_cancel_left _ h2ν_pos.ne']

private lemma toShifted2_mem {ν : ℕ} {k : Fin ν → ℤ} (hk : IsSecondMomentTuple ν k) :
    toShifted2 ν k ∈ shiftedTupleFinset ν := by
  have h2ν_pos : (0 : ℤ) < 2 * (ν : ℤ) := by have := hk.pos; positivity
  obtain ⟨a₀, ha₀⟩ := exists_eq_tupleMin hk.pos k
  rw [mem_shiftedTupleFinset_iff]
  refine ⟨fun a ↦ ?_, a₀, by simp [toShifted2, ha₀]⟩
  have hlt : (2 * (ν : ℤ)) * (toShifted2 ν k a : ℤ) < (2 * (ν : ℤ)) * (ν : ℤ) := by
    calc
      2 * (ν : ℤ) * (toShifted2 ν k a : ℤ) = k a - tupleMin k := two_mul_nu_mul_toShifted2_eq hk a
      _ ≤ tupleMax k - tupleMin k := sub_le_sub_right (le_tupleMax k a) _
      _ < 2 * (ν : ℤ) ^ 2 := hk.tupleRange_lt
      _ = 2 * (ν : ℤ) * (ν : ℤ) := by ring
  exact Int.ofNat_lt.mp ((mul_lt_mul_iff_right₀ h2ν_pos).mp hlt)

private lemma ofShifted2_mem {ν : ℕ} (hν : 1 ≤ ν) {s : Fin ν → ℕ}
    (hs : s ∈ shiftedTupleFinset ν) : ofShifted2 ν s ∈ secondMomentTuples ν := by
  have hs' := mem_shiftedTupleFinset_iff.mp hs
  rw [mem_secondMomentTuples_iff, isSecondMomentTuple_iff]
  refine ⟨fun a ↦ ⟨(ν : ℤ) * (s a : ℤ) - ∑ b, (s b : ℤ), by rw [ofShifted2]; ring⟩,
    ?_, fun a b ↦ ⟨(s a : ℤ) - (s b : ℤ), by simp [ofShifted2]; ring⟩, ?_⟩
  · simp only [ofShifted2, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · have hrange := tupleRange_affine hν (c := 2 * (ν : ℤ)) (by positivity)
      (2 * ∑ b, (s b : ℤ)) hs'.2
    rw [show ofShifted2 ν s = fun a ↦ 2 * (ν : ℤ) * (s a : ℤ) - 2 * ∑ b, (s b : ℤ) from rfl,
      hrange]
    have hsup_lt : (natSup s : ℤ) < ν := Int.ofNat_lt.mpr (natSup_lt_of_mem_shifted hν hs)
    have h2ν_pos : (0 : ℤ) < 2 * (ν : ℤ) := by positivity
    nlinarith

private lemma secondMoment_left_inv {ν : ℕ} {k : Fin ν → ℤ} (hk : IsSecondMomentTuple ν k) :
    ofShifted2 ν (toShifted2 ν k) = k := by
  have hsum : (2 * (ν : ℤ)) * ∑ b, (toShifted2 ν k b : ℤ) = ∑ b, (k b - tupleMin k) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ two_mul_nu_mul_toShifted2_eq hk b
  rw [Finset.sum_sub_distrib, hk.sum_eq_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmin_eq : 2 * ∑ b, (toShifted2 ν k b : ℤ) = -tupleMin k :=
    mul_left_cancel₀ (Int.natCast_pos.mpr hk.pos).ne' (by linarith)
  ext a; rw [ofShifted2, hmin_eq]; linarith [two_mul_nu_mul_toShifted2_eq hk a]

private lemma secondMoment_right_inv {ν : ℕ} (hν : 1 ≤ ν) {s : Fin ν → ℕ}
    (hs : s ∈ shiftedTupleFinset ν) : toShifted2 ν (ofShifted2 ν s) = s := by
  have hs' := mem_shiftedTupleFinset_iff.mp hs
  have h2ν_pos : (0 : ℤ) < 2 * (ν : ℤ) := by positivity
  have hmin := tupleMin_affine hν (c := 2 * (ν : ℤ)) h2ν_pos.le (2 * ∑ b, (s b : ℤ)) hs'.2
  ext a
  rw [toShifted2, show ofShifted2 ν s = fun b ↦ 2 * (ν : ℤ) * (s b : ℤ) - 2 * ∑ b, (s b : ℤ)
    from rfl, hmin, show (2 * (ν : ℤ) * (s a : ℤ) - 2 * ∑ b, (s b : ℤ)) -
      -(2 * ∑ b, (s b : ℤ)) = (2 * (ν : ℤ)) * (s a : ℤ) by ring,
    Int.mul_ediv_cancel_left _ h2ν_pos.ne']
  simp

private lemma secondMomentGap_eq_two_mul_sub_natSup {ν : ℕ} {k : Fin ν → ℤ}
    (hk : IsSecondMomentTuple ν k) :
    secondMomentGap ν k = 2 * ((ν : ℤ) - (natSup (toShifted2 ν k) : ℤ)) := by
  have hr := tupleRange_eq_of_scaled hk.pos (k := k) (c := 2 * (ν : ℤ))
    (by have := hk.pos; positivity) (toShifted2 ν k)
    (fun a ↦ by linarith [two_mul_nu_mul_toShifted2_eq hk a])
  have hν_ne : (ν : ℤ) ≠ 0 := (Int.natCast_pos.mpr hk.pos).ne'
  rw [secondMomentGap_def, hr, show 2 * (ν : ℤ) * (natSup (toShifted2 ν k) : ℤ) =
    (ν : ℤ) * (2 * (natSup (toShifted2 ν k) : ℤ)) by ring, Int.mul_ediv_cancel_left _ hν_ne]
  ring

/-- Exact cardinality `ν ^ ν - (ν - 1) ^ ν` of second-moment tuples for `1 ≤ ν`. -/
theorem card_secondMomentTuples {ν : ℕ} (hν : 1 ≤ ν) :
    ((secondMomentTuples ν).card : ℤ) = (ν : ℤ) ^ ν - ((ν : ℤ) - 1) ^ ν := by
  have hcard : (secondMomentTuples ν).card = (shiftedTupleFinset ν).card :=
    Finset.card_nbij' (toShifted2 ν) (ofShifted2 ν)
      (fun k hk ↦ toShifted2_mem (mem_secondMomentTuples_iff.mp hk))
      (fun s hs ↦ ofShifted2_mem hν hs)
      (fun k hk ↦ secondMoment_left_inv (mem_secondMomentTuples_iff.mp hk))
      (fun s hs ↦ secondMoment_right_inv hν hs)
  rw [hcard, card_shiftedTupleFinset hν, Int.ofNat_sub (Nat.pow_le_pow_left (Nat.sub_le ν 1) ν)]
  push_cast [hν]; rfl

/-- Exact count `ν ^ ν - (ν - 1) ^ ν - 1` of non-diagonal second-moment tuples `k ≠ 0`
for `1 ≤ ν`. -/
theorem card_secondMomentTuples_ne_zero {ν : ℕ} (hν : 1 ≤ ν) :
    ((secondMomentTuples ν).card : ℤ) - 1 = (ν : ℤ) ^ ν - ((ν : ℤ) - 1) ^ ν - 1 := by
  rw [card_secondMomentTuples hν]

/-- Exact sum `2 * ν ^ ν` of second-moment gaps over `secondMomentTuples ν` for `1 ≤ ν`. -/
theorem sum_secondMomentGap {ν : ℕ} (hν : 1 ≤ ν) :
    ∑ k ∈ secondMomentTuples ν, secondMomentGap ν k = 2 * (ν : ℤ) ^ ν := by
  have hbij :
      ∑ k ∈ secondMomentTuples ν, secondMomentGap ν k =
        ∑ s ∈ shiftedTupleFinset ν, 2 * ((ν : ℤ) - (natSup s : ℤ)) :=
    Finset.sum_nbij' (toShifted2 ν) (ofShifted2 ν)
      (fun k hk ↦ toShifted2_mem (mem_secondMomentTuples_iff.mp hk))
      (fun s hs ↦ ofShifted2_mem hν hs)
      (fun k hk ↦ secondMoment_left_inv (mem_secondMomentTuples_iff.mp hk))
      (fun s hs ↦ secondMoment_right_inv hν hs)
      (fun k hk ↦ secondMomentGap_eq_two_mul_sub_natSup (mem_secondMomentTuples_iff.mp hk))
  rw [hbij, ← Finset.mul_sum]
  have hsub : ∀ s ∈ shiftedTupleFinset ν,
      ((ν : ℤ) - (natSup s : ℤ)) = ((ν - natSup s : ℕ) : ℤ) := fun s hs ↦
    (Int.ofNat_sub (natSup_lt_of_mem_shifted hν hs).le).symm
  rw [Finset.sum_congr rfl hsub, ← Nat.cast_sum, sum_gap_shiftedTupleFinset hν]
  norm_cast

/-- Exact sum `2 * ν * (ν - 1) * ν ^ ν - 2 * ν ^ 2 * (ν - 1) ^ ν` of spreads `tupleRange k`
over all second-moment tuples `k : Fin ν → ℤ` for `1 ≤ ν`. -/
theorem sum_tupleRange_secondMomentTuples {ν : ℕ} (hν : 1 ≤ ν) :
    ∑ k ∈ secondMomentTuples ν, tupleRange k =
      2 * (ν : ℤ) * ((ν : ℤ) - 1) * (ν : ℤ) ^ ν - 2 * (ν : ℤ) ^ 2 * ((ν : ℤ) - 1) ^ ν := by
  have hterm : ∀ k ∈ secondMomentTuples ν,
      tupleRange k = (ν : ℤ) * (2 * (ν : ℤ) - secondMomentGap ν k) := by
    intro k hk
    have hk' := mem_secondMomentTuples_iff.mp hk
    obtain ⟨m, hm⟩ := hk'.two_mul_dvd_tupleRange
    rw [secondMomentGap_def, hm, show 2 * (ν : ℤ) * m = (ν : ℤ) * (2 * m) by ring,
      Int.mul_ediv_cancel_left _ (Int.natCast_pos.mpr hν).ne']
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, card_secondMomentTuples hν, sum_secondMomentGap hν]
  ring

/-- Exact total second-moment line length `2 * π * ν ^ (ν - 1 / 2)` for `1 ≤ ν`. -/
theorem sum_secondMomentLineLength {ν : ℕ} (hν : 1 ≤ ν) :
    ∑ k ∈ secondMomentTuples ν, secondMomentLineLength ν k =
      2 * Real.pi * (ν : ℝ) ^ ((ν : ℝ) - 1 / 2) := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hsum :
      ∑ k ∈ secondMomentTuples ν, secondMomentLineLength ν k =
        Real.pi * ((∑ k ∈ secondMomentTuples ν, secondMomentGap ν k : ℤ) : ℝ) /
          Real.sqrt ν := by
    simp only [secondMomentLineLength_def, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum,
      Int.cast_sum]
  rw [hsum, sum_secondMomentGap hν]; push_cast; rw [Real.sqrt_eq_rpow]
  have hpow : ((ν : ℝ) ^ ν) / (ν : ℝ) ^ (1 / (2 : ℝ)) = (ν : ℝ) ^ ((ν : ℝ) - 1 / 2) := by
    rw [← Real.rpow_natCast (ν : ℝ) ν, ← Real.rpow_sub hν_pos]
  calc
    Real.pi * (2 * (ν : ℝ) ^ ν) / (ν : ℝ) ^ (1 / (2 : ℝ))
        = 2 * Real.pi * ((ν : ℝ) ^ ν / (ν : ℝ) ^ (1 / (2 : ℝ))) := by ring
    _ = 2 * Real.pi * (ν : ℝ) ^ ((ν : ℝ) - 1 / 2) := by rw [hpow]

/-! ### Concrete Checks for `ν = 2, 3` and `[Nontrivial]` Witnesses -/

/-- Positive witness of a non-diagonal admissible even tuple at `ν = 3`: `(-2, 0, 2)`. -/
theorem isAdmissibleEvenTuple_three_witness : IsAdmissibleEvenTuple 3 ![(-2 : ℤ), 0, 2] := by
  refine ⟨fun a ↦ ?_, by simp [Fin.sum_univ_three], ?_⟩
  · fin_cases a <;> [exact ⟨-1, rfl⟩; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  · have hmin : tupleMin ![(-2 : ℤ), 0, 2] = -2 := le_antisymm (tupleMin_le _ 0)
      ((le_tupleMin_iff (by decide) _ _).mpr fun a ↦ by fin_cases a <;> norm_num)
    have hmax : tupleMax ![(-2 : ℤ), 0, 2] = 2 := le_antisymm
      ((tupleMax_le_iff (by decide) _ _).mpr fun a ↦ by fin_cases a <;> norm_num) (le_tupleMax _ 2)
    rw [firstMomentGap_def, tupleRange_def, hmin, hmax]; norm_num

/-- Negative boundary witness at `ν = 2`: `(-2, 2)` is even and sums to `0`, but has gap `0`. -/
theorem not_isAdmissibleEvenTuple_two_witness : ¬ IsAdmissibleEvenTuple 2 ![(-2 : ℤ), 2] := by
  intro hk
  have hmin : tupleMin ![(-2 : ℤ), 2] ≤ -2 := tupleMin_le _ 0
  have hmax : 2 ≤ tupleMax ![(-2 : ℤ), 2] := le_tupleMax _ 1
  have hgap := hk.firstMomentGap_pos; rw [firstMomentGap_def, tupleRange_def] at hgap; omega

/-- Positive witness of a non-diagonal second-moment tuple at `ν = 2`: `(-2, 2)`. -/
theorem isSecondMomentTuple_two_witness : IsSecondMomentTuple 2 ![(-2 : ℤ), 2] := by
  refine ⟨fun a ↦ ?_, by simp [Fin.sum_univ_two], fun a b ↦ ?_, ?_⟩
  · fin_cases a <;> [exact ⟨-1, rfl⟩; exact ⟨1, rfl⟩]
  · fin_cases a <;> fin_cases b <;> norm_num
  · have hmin : tupleMin ![(-2 : ℤ), 2] = -2 := le_antisymm (tupleMin_le _ 0)
      ((le_tupleMin_iff (by decide) _ _).mpr fun a ↦ by fin_cases a <;> norm_num)
    have hmax : tupleMax ![(-2 : ℤ), 2] = 2 := le_antisymm
      ((tupleMax_le_iff (by decide) _ _).mpr fun a ↦ by fin_cases a <;> norm_num) (le_tupleMax _ 1)
    rw [tupleRange_def, hmin, hmax]; norm_num

/-- Negative witness separating first and second moments at `ν = 3`: `(-2, 0, 2)` is admissible
for the first moment, but fails `6 ∣ k a - k b` for the second moment. -/
theorem not_isSecondMomentTuple_three_witness : ¬ IsSecondMomentTuple 3 ![(-2 : ℤ), 0, 2] := by
  intro hk; have hdvd := hk.two_mul_dvd_sub 2 1; norm_num at hdvd

/-- Concrete check at `ν = 2`: `0` non-diagonal admissible even zero-sum tuples. -/
theorem card_admissibleEvenTuples_ne_zero_two : ((admissibleEvenTuples 2).card : ℤ) - 1 = 0 := by
  have h := card_admissibleEvenTuples_ne_zero (ν := 2) (by decide); norm_num at h; exact h

/-- Concrete check at `ν = 3`: `6 = 3!` non-diagonal admissible even zero-sum tuples. -/
theorem card_admissibleEvenTuples_ne_zero_three : ((admissibleEvenTuples 3).card : ℤ) - 1 = 6 := by
  have h := card_admissibleEvenTuples_ne_zero (ν := 3) (by decide); norm_num at h; exact h

/-- Concrete check at `ν = 2`: total admissible spread equals `0`. -/
theorem sum_tupleRange_admissibleEvenTuples_two :
    ∑ k ∈ admissibleEvenTuples 2, tupleRange k = 0 := by
  have h := sum_tupleRange_admissibleEvenTuples (ν := 2) (by decide); norm_num at h; exact h

/-- Concrete check at `ν = 3`: total admissible spread equals `24`. -/
theorem sum_tupleRange_admissibleEvenTuples_three :
    ∑ k ∈ admissibleEvenTuples 3, tupleRange k = 24 := by
  have h := sum_tupleRange_admissibleEvenTuples (ν := 3) (by decide); norm_num at h; exact h

/-- Concrete check at `ν = 2`: total first-moment gap equals `4`. -/
theorem sum_firstMomentGap_admissibleEvenTuples_two :
    ∑ k ∈ admissibleEvenTuples 2, firstMomentGap 2 k = 4 := by
  have h := sum_firstMomentGap_admissibleEvenTuples (ν := 2) (by decide); norm_num at h; exact h

/-- Concrete check at `ν = 3`: total first-moment gap equals `18`. -/
theorem sum_firstMomentGap_admissibleEvenTuples_three :
    ∑ k ∈ admissibleEvenTuples 3, firstMomentGap 3 k = 18 := by
  have h := sum_firstMomentGap_admissibleEvenTuples (ν := 3) (by decide); norm_num at h; exact h

/-- Concrete check at `ν = 2`: total first-moment in-cube segment length equals `2π √2`. -/
theorem sum_admissibleLineLength_two :
    ∑ k ∈ admissibleEvenTuples 2, admissibleLineLength 2 k = 2 * Real.pi * Real.sqrt 2 := by
  rw [sum_admissibleLineLength (by decide), Real.sqrt_eq_rpow]; norm_num

/-- Concrete check at `ν = 3`: total first-moment in-cube segment length equals `6π √3`. -/
theorem sum_admissibleLineLength_three :
    ∑ k ∈ admissibleEvenTuples 3, admissibleLineLength 3 k = 6 * Real.pi * Real.sqrt 3 := by
  rw [sum_admissibleLineLength (by decide), Real.sqrt_eq_rpow, Nat.cast_ofNat,
    show (3 : ℝ) - 3 / 2 = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num)]
  norm_num; ring

/-- Concrete check at `ν = 2`: `2` non-diagonal second-moment tuples. -/
theorem card_secondMomentTuples_ne_zero_two : ((secondMomentTuples 2).card : ℤ) - 1 = 2 := by
  have h := card_secondMomentTuples_ne_zero (ν := 2) (by decide); norm_num at h; exact h

/-- Concrete check at `ν = 3`: `18` non-diagonal second-moment tuples. -/
theorem card_secondMomentTuples_ne_zero_three : ((secondMomentTuples 3).card : ℤ) - 1 = 18 := by
  have h := card_secondMomentTuples_ne_zero (ν := 3) (by decide); norm_num at h; exact h

/-- Concrete check at `ν = 2`: total second-moment spread equals `8`. -/
theorem sum_tupleRange_secondMomentTuples_two :
    ∑ k ∈ secondMomentTuples 2, tupleRange k = 8 := by
  have h := sum_tupleRange_secondMomentTuples (ν := 2) (by decide); norm_num at h; exact h

/-- Concrete check at `ν = 3`: total second-moment spread equals `180`. -/
theorem sum_tupleRange_secondMomentTuples_three :
    ∑ k ∈ secondMomentTuples 3, tupleRange k = 180 := by
  have h := sum_tupleRange_secondMomentTuples (ν := 3) (by decide); norm_num at h; exact h

/-- Concrete check at `ν = 2`: total second-moment gap equals `8`. -/
theorem sum_secondMomentGap_two :
    ∑ k ∈ secondMomentTuples 2, secondMomentGap 2 k = 8 := by
  have h := sum_secondMomentGap (ν := 2) (by decide); norm_num at h; exact h

/-- Concrete check at `ν = 3`: total second-moment gap equals `54`. -/
theorem sum_secondMomentGap_three :
    ∑ k ∈ secondMomentTuples 3, secondMomentGap 3 k = 54 := by
  have h := sum_secondMomentGap (ν := 3) (by decide); norm_num at h; exact h

/-- Concrete check at `ν = 2`: total second-moment line length equals `4π √2`. -/
theorem sum_secondMomentLineLength_two :
    ∑ k ∈ secondMomentTuples 2, secondMomentLineLength 2 k = 4 * Real.pi * Real.sqrt 2 := by
  rw [sum_secondMomentLineLength (by decide), Real.sqrt_eq_rpow, Nat.cast_ofNat,
    show (2 : ℝ) - 1 / 2 = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num)]
  norm_num; ring

/-- Concrete check at `ν = 3`: total second-moment line length equals `18π √3`. -/
theorem sum_secondMomentLineLength_three :
    ∑ k ∈ secondMomentTuples 3, secondMomentLineLength 3 k = 18 * Real.pi * Real.sqrt 3 := by
  rw [sum_secondMomentLineLength (by decide), Real.sqrt_eq_rpow, Nat.cast_ofNat,
    show (3 : ℝ) - 1 / 2 = (2 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num)]
  norm_num; ring

/-- Concrete evaluation at `ν = 3` witnessing that the intermediate display `\eqref{coeff2}` on
line 417 of `main.tex` (`2(1 - 1/ν) - 2(ν - 1)^ν - 2(ν - 1)(-1)^ν = -32/3`) omits the factor `ν^ν`
on its first term (`24` vs `-32/3`), whereas line 422 (`\eqref{M=}`) substitutes the true value
`24 = 2(3 - 1) 3^2 - 16 + 4`. -/
theorem sum_tupleRange_admissibleEvenTuples_ne_coeff2_display_three :
    ((∑ k ∈ admissibleEvenTuples 3, tupleRange k : ℤ) : ℝ) ≠
      2 * (1 - 1 / (3 : ℝ)) - 2 * ((3 : ℝ) - 1) ^ 3 - 2 * ((3 : ℝ) - 1) * (-1 : ℝ) ^ 3 := by
  rw [sum_tupleRange_admissibleEvenTuples_three]
  norm_num

end Papers.arxiv_2210_00656
