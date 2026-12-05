module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Spahn, Doron Zeilberger, "Counting
   Permutations Where The Difference Between Entries Located $r$ Places Apart Can never be $s$
   (For any given positive integers $r$ and $s$)", arXiv:2211.02550,
   https://arxiv.org/abs/2211.02550. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02550.Defs

/-!
# Rintaro Matsuo's Bijection and Restricted-Exemption Permutation Counts

This module formalizes Rintaro Matsuo's residue-class reordering bijection from the Postscript
of `arXiv:2211.02550` (`main.tex:501-565`) and its natural generalization to arbitrary positive
lags `r, s ≥ 1`:

- **Residue-class reordering** (`matsuoEquiv`): for `1 ≤ r`, orders `{0, ..., n - 1}` by residue
  class `x % r = 0, 1, ..., r - 1` and within each residue class by quotient `x / r`.
- **Boundary exemption sets** (`matsuoBoundarySet`): the 1-based positions `j + 1` where
  `matsuoEquiv r n hr` transitions between residue classes modulo `r`, specializing for `r = 2`
  and `2 ≤ n` to `{(n + 1) / 2}` (`matsuoBoundarySet_two_of_two_le`), and characterizing step-`r`
  pairs `(i, i + r)` as consecutive pairs `(j, j + 1)` outside `matsuoBoundarySet r n`.
- **Directed Matsuo bijection** (`countAvoidDiff_eq_countMatsuoAllowed`,
  `countAvoidDiff_two_two_eq_matsuo`): conjugation `π ↦ (matsuoEquiv s n hs).symm * π *
  matsuoEquiv r n hr` proves `a_{r,s}(n) = R_{A_{n,r}, B_{n,s}}(n)` and
  `a_{2,2}(n) = R_{ {⌊(n+1)/2⌋}, {⌊(n+1)/2⌋} }(n)` for all `n`.
- **Repaired undirected Matsuo bijection** (`countAvoidAbsDiff_eq_countMatsuoAbsAllowed`,
  `countAvoidAbsDiff_two_two_eq_matsuo`): establishes `b_{r,s}(n) = R^{abs}_{A_{n,r}, B_{n,s}}(n)`
  and `b_{2,2}(n) = R^{abs}_{ {⌊(n+1)/2⌋}, {⌊(n+1)/2⌋} }(n)` under the `min`-indexed exemption
  condition (`AvoidsMatsuoAbsDiff`).
- **Counterexample to the literal Postscript absolute-value condition**
  (`matsuoAbsLiteral_counterexample`): proves that the literal `π_i ∈ B` condition printed in
  `main.tex:557` yields `12 ≠ 16 = b_{2,2}(4)` at `n = 4`.

## Source correspondence

- `main.tex:508-518`: Matsuo's bijection for `r = s = 2` (`matsuoEquiv`,
  `matsuoBoundarySet_two_of_two_le`, `countAvoidDiff_two_two_eq_matsuo`).
- `main.tex:551-558`: General exemption sequences `R_{A,B}(n)`
  (`countAvoidDiff_eq_countMatsuoAllowed`), repaired undirected version
  (`countAvoidAbsDiff_eq_countMatsuoAbsAllowed`), and counterexample to the literal Postscript
  absolute-value formulation (`matsuoAbsLiteral_counterexample`; see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2211_02550

/-! ### Residue-class counts `classCount` and `prefixClassCount` -/

/-- The number of integers `x < n` satisfying `x % r = q` (when `1 ≤ r` and `q < r`). -/
def classCount (r n q : ℕ) : ℕ :=
  (n + r - 1 - q) / r

theorem classCount_def (r n q : ℕ) : classCount r n q = (n + r - 1 - q) / r := by rfl

/-- Cumulative count of elements `< n` in residue classes `0, 1, ..., m - 1` modulo `r`. -/
def prefixClassCount (r n m : ℕ) : ℕ :=
  ∑ q ∈ Finset.range m, classCount r n q

theorem prefixClassCount_def (r n m : ℕ) :
    prefixClassCount r n m = ∑ q ∈ Finset.range m, classCount r n q := by rfl

@[simp]
theorem prefixClassCount_zero (r n : ℕ) : prefixClassCount r n 0 = 0 := by
  simp [prefixClassCount_def]

@[simp]
theorem prefixClassCount_succ (r n m : ℕ) :
    prefixClassCount r n (m + 1) = prefixClassCount r n m + classCount r n m := by
  simp [prefixClassCount_def, Finset.sum_range_succ]

theorem prefixClassCount_mono {r n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    prefixClassCount r n m₁ ≤ prefixClassCount r n m₂ := by
  rw [prefixClassCount_def, prefixClassCount_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private theorem classCount_zero_of_lt {r q : ℕ} (hq : q < r) : classCount r 0 q = 0 := by
  rw [classCount_def]
  exact Nat.div_eq_of_lt (by omega)

private theorem classCount_succ_n {r n q : ℕ} (hr : 1 ≤ r) (hq : q < r) :
    classCount r (n + 1) q = classCount r n q + if q = n % r then 1 else 0 := by
  rw [classCount_def, classCount_def]
  set a := n + r - 1 - q
  have ha : n + 1 + r - 1 - q = a + 1 := by omega
  rw [ha]
  have hlt_a : a % r < r := Nat.mod_lt a hr
  have hdec_a := Nat.div_add_mod a r
  have hdiv : (a + 1) / r = a / r + if a % r = r - 1 then 1 else 0 := by
    split_ifs with hrem
    · have h1 : a + 1 = r * (a / r + 1) := by rw [mul_add, mul_one]; omega
      rw [h1, Nat.mul_div_right _ hr]
    · have h1 : a + 1 = r * (a / r) + (a % r + 1) := by omega
      rw [h1, Nat.mul_add_div hr, Nat.div_eq_of_lt (show a % r + 1 < r by omega), add_zero]
  have hmod_iff : a % r = r - 1 ↔ (a + 1) % r = 0 := by
    constructor
    · intro hrem
      have h1 : a + 1 = r * (a / r + 1) := by rw [mul_add, mul_one]; omega
      rw [h1, Nat.mul_mod_right]
    · intro h0
      by_contra hne
      have h1 : a + 1 = r * (a / r) + (a % r + 1) := by omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (show a % r + 1 < r by omega)] at h0
      omega
  have hmod_n : (a + 1) % r = 0 ↔ q = n % r := by
    have hlt_n : n % r < r := Nat.mod_lt n hr
    have hdec_n := Nat.div_add_mod n r
    rcases lt_trichotomy q (n % r) with hlt | rfl | hgt
    · have h1 : a + 1 = r * (n / r + 1) + (n % r - q) := by rw [mul_add, mul_one]; omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (show n % r - q < r by omega)]
      constructor <;> omega
    · have h1 : a + 1 = r * (n / r + 1) := by rw [mul_add, mul_one]; omega
      rw [h1, Nat.mul_mod_right]
      exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · have h1 : a + 1 = r * (n / r) + (n % r + r - q) := by omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (show n % r + r - q < r by omega)]
      constructor <;> omega
  simp only [hdiv, hmod_iff, hmod_n]

@[simp]
theorem prefixClassCount_self (r n : ℕ) (hr : 1 ≤ r) : prefixClassCount r n r = n := by
  induction n with
  | zero =>
    rw [prefixClassCount_def]
    exact Finset.sum_eq_zero fun q hq ↦ classCount_zero_of_lt (Finset.mem_range.mp hq)
  | succ n ih =>
    rw [prefixClassCount_def]
    have hcongr : ∀ q ∈ Finset.range r,
        classCount r (n + 1) q = classCount r n q + if q = n % r then 1 else 0 := fun q hq ↦
      classCount_succ_n hr (Finset.mem_range.mp hq)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← prefixClassCount_def, ih]
    simp [Finset.sum_ite_eq', Nat.mod_lt n hr]

theorem lt_classCount_iff {r n q k : ℕ} (hr : 1 ≤ r) (hq : q < r) :
    k < classCount r n q ↔ q + k * r < n := by
  rw [classCount_def, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hr, Nat.add_one_mul]
  omega

private theorem classCount_pos_of_prefixClassCount_lt {r n q : ℕ} (hr : 1 ≤ r) (hq : q < r)
    (hlt : prefixClassCount r n (q + 1) < n) : 0 < classCount r n q := by
  by_contra hzero
  have hz : classCount r n q = 0 := by omega
  have hle : n ≤ q := by
    rw [classCount_def] at hz
    by_contra hgt
    have hpos : 0 < (n + r - 1 - q) / r := Nat.div_pos (by omega) hr
    omega
  have hsum : ∑ i ∈ Finset.range r, classCount r n i =
      ∑ i ∈ Finset.range (q + 1), classCount r n i := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : q + 1 ≤ r)]
    have htail : ∑ i ∈ Finset.Ico (q + 1) r, classCount r n i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_mem := Finset.mem_Ico.mp hi
      rw [classCount_def]
      exact Nat.div_eq_of_lt (by omega)
    rw [htail, add_zero]
  have hfull : prefixClassCount r n r = prefixClassCount r n (q + 1) := by
    rw [prefixClassCount_def, prefixClassCount_def, hsum]
  rw [prefixClassCount_self r n hr] at hfull
  omega

/-! ### Matsuo's residue-class permutation `matsuoEquiv` -/

private def matsuoClassSet (r n j : ℕ) : Finset ℕ :=
  (Finset.range r).filter fun q ↦ prefixClassCount r n q ≤ j

private theorem matsuoClassSet_nonempty {r n : ℕ} (hr : 1 ≤ r) (j : ℕ) :
    (matsuoClassSet r n j).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, by simp⟩⟩

private def matsuoClass (r n : ℕ) (hr : 1 ≤ r) (j : Fin n) : ℕ :=
  (matsuoClassSet r n j.1).max' (matsuoClassSet_nonempty hr j.1)

private theorem matsuoClass_lt (r n : ℕ) (hr : 1 ≤ r) (j : Fin n) :
    matsuoClass r n hr j < r := by
  have hmem : matsuoClass r n hr j ∈ matsuoClassSet r n j.1 :=
    Finset.max'_mem (matsuoClassSet r n j.1) (matsuoClassSet_nonempty hr j.1)
  exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1

private theorem prefixClassCount_matsuoClass_le (r n : ℕ) (hr : 1 ≤ r) (j : Fin n) :
    prefixClassCount r n (matsuoClass r n hr j) ≤ j.1 := by
  have hmem : matsuoClass r n hr j ∈ matsuoClassSet r n j.1 :=
    Finset.max'_mem (matsuoClassSet r n j.1) (matsuoClassSet_nonempty hr j.1)
  exact (Finset.mem_filter.mp hmem).2

private theorem lt_prefixClassCount_matsuoClass_succ (r n : ℕ) (hr : 1 ≤ r) (j : Fin n) :
    j.1 < prefixClassCount r n (matsuoClass r n hr j + 1) := by
  set q := matsuoClass r n hr j
  have hq : q < r := matsuoClass_lt r n hr j
  by_cases htop : q + 1 = r
  · rw [htop, prefixClassCount_self r n hr]; exact j.isLt
  · by_contra hle
    have hmem : q + 1 ∈ matsuoClassSet r n j.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    have hmax := Finset.le_max' _ _ hmem
    change q + 1 ≤ q at hmax
    omega

private theorem eq_of_prefixClassCount_bounds {r n j q₁ q₂ : ℕ}
    (h1a : prefixClassCount r n q₁ ≤ j) (h1b : j < prefixClassCount r n (q₁ + 1))
    (h2a : prefixClassCount r n q₂ ≤ j) (h2b : j < prefixClassCount r n (q₂ + 1)) :
    q₁ = q₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := prefixClassCount_mono (r := r) (n := n) (show q₁ + 1 ≤ q₂ by omega); omega
  · have := prefixClassCount_mono (r := r) (n := n) (show q₂ + 1 ≤ q₁ by omega); omega

/-- Matsuo's residue-class permutation on `Fin n` (for `1 ≤ r`), listing `{0, ..., n - 1}`
in order `0, r, 2r, ..., 1, 1 + r, ..., r - 1, ...` by residue class modulo `r`. -/
def matsuoEquiv (r n : ℕ) (hr : 1 ≤ r) : Fin n ≃ Fin n where
  toFun j :=
    ⟨matsuoClass r n hr j + (j.1 - prefixClassCount r n (matsuoClass r n hr j)) * r, by
      have hq := matsuoClass_lt r n hr j
      have hlo := prefixClassCount_matsuoClass_le r n hr j
      have hhi := lt_prefixClassCount_matsuoClass_succ r n hr j
      rw [prefixClassCount_succ] at hhi
      exact (lt_classCount_iff hr hq).mp (by omega)⟩
  invFun x :=
    ⟨prefixClassCount r n (x.1 % r) + x.1 / r, by
      have hq : x.1 % r < r := Nat.mod_lt x.1 hr
      have hk : x.1 / r < classCount r n (x.1 % r) := by
        rw [lt_classCount_iff hr hq, Nat.mul_comm, Nat.mod_add_div]; exact x.isLt
      calc prefixClassCount r n (x.1 % r) + x.1 / r
        _ < prefixClassCount r n (x.1 % r) + classCount r n (x.1 % r) := by omega
        _ = prefixClassCount r n (x.1 % r + 1) := (prefixClassCount_succ r n _).symm
        _ ≤ prefixClassCount r n r := prefixClassCount_mono (by omega)
        _ = n := prefixClassCount_self r n hr⟩
  left_inv j := by
    ext; dsimp only
    set q := matsuoClass r n hr j
    have hq : q < r := matsuoClass_lt r n hr j
    have hlo : prefixClassCount r n q ≤ j.1 := prefixClassCount_matsuoClass_le r n hr j
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq,
      Nat.add_mul_div_right q _ hr, Nat.div_eq_of_lt hq, zero_add]
    omega
  right_inv x := by
    ext; dsimp only
    set jVal := prefixClassCount r n (x.1 % r) + x.1 / r
    have hq : x.1 % r < r := Nat.mod_lt x.1 hr
    have hk : x.1 / r < classCount r n (x.1 % r) := by
      rw [lt_classCount_iff hr hq, Nat.mul_comm, Nat.mod_add_div]; exact x.isLt
    have hj_lt : jVal < n := by
      calc jVal
        _ < prefixClassCount r n (x.1 % r) + classCount r n (x.1 % r) := by omega
        _ = prefixClassCount r n (x.1 % r + 1) := (prefixClassCount_succ r n _).symm
        _ ≤ prefixClassCount r n r := prefixClassCount_mono (by omega)
        _ = n := prefixClassCount_self r n hr
    let j : Fin n := ⟨jVal, hj_lt⟩
    have hclass : matsuoClass r n hr j = x.1 % r := by
      refine eq_of_prefixClassCount_bounds
        (prefixClassCount_matsuoClass_le r n hr j)
        (lt_prefixClassCount_matsuoClass_succ r n hr j) (Nat.le_add_right _ _) ?_
      rw [prefixClassCount_succ]
      change prefixClassCount r n (x.1 % r) + x.1 / r < _
      omega
    change matsuoClass r n hr j + (jVal - prefixClassCount r n (matsuoClass r n hr j)) * r = x.1
    rw [hclass, Nat.add_sub_cancel_left, Nat.mul_comm]
    exact Nat.mod_add_div x.1 r

theorem matsuoEquiv_symm_val (r n : ℕ) (hr : 1 ≤ r) (x : Fin n) :
    ((matsuoEquiv r n hr).symm x : ℕ) = prefixClassCount r n (x.1 % r) + x.1 / r := by rfl

theorem matsuoEquiv_mk_class (r n : ℕ) (hr : 1 ≤ r) {q k : ℕ} (hq : q < r)
    (hk : q + k * r < n) (hj : prefixClassCount r n q + k < n) :
    matsuoEquiv r n hr ⟨prefixClassCount r n q + k, hj⟩ = ⟨q + k * r, hk⟩ := by
  refine (Equiv.eq_symm_apply _).mp ?_
  ext; rw [matsuoEquiv_symm_val]; dsimp only
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq,
    Nat.add_mul_div_right q k hr, Nat.div_eq_of_lt hq, zero_add]

private theorem matsuoEquiv_val_mod (r n : ℕ) (hr : 1 ≤ r) (j : Fin n) :
    (matsuoEquiv r n hr j : ℕ) % r = matsuoClass r n hr j := by
  change (matsuoClass r n hr j + (j.1 - prefixClassCount r n (matsuoClass r n hr j)) * r) % r = _
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (matsuoClass_lt r n hr j)]

/-! ### Boundary exemption sets `matsuoBoundarySet` and step characterization -/

/-- The 1-based boundary set `A_{n,r} ⊆ {1, ..., n - 1}` consisting of positions `j + 1` where
`matsuoEquiv r n hr` transitions between residue classes modulo `r` (empty when `r = 0`). -/
def matsuoBoundarySet (r n : ℕ) : Finset ℕ :=
  if hr : 1 ≤ r then
    (Finset.univ.filter fun j : Fin (n - 1) ↦
      (matsuoEquiv r n hr ⟨j.1, by omega⟩ : ℕ) % r ≠
        (matsuoEquiv r n hr ⟨j.1 + 1, by omega⟩ : ℕ) % r).image (fun j ↦ j.1 + 1)
  else ∅

theorem matsuoBoundarySet_def (r n : ℕ) :
    matsuoBoundarySet r n =
      if hr : 1 ≤ r then
        (Finset.univ.filter fun j : Fin (n - 1) ↦
          (matsuoEquiv r n hr ⟨j.1, by omega⟩ : ℕ) % r ≠
            (matsuoEquiv r n hr ⟨j.1 + 1, by omega⟩ : ℕ) % r).image (fun j ↦ j.1 + 1)
      else ∅ := by rfl

theorem mem_matsuoBoundarySet {r n k : ℕ} (hr : 1 ≤ r) :
    k ∈ matsuoBoundarySet r n ↔
      ∃ (j : ℕ) (hj : j + 1 < n), k = j + 1 ∧
        (matsuoEquiv r n hr ⟨j, by omega⟩ : ℕ) % r ≠
          (matsuoEquiv r n hr ⟨j + 1, hj⟩ : ℕ) % r := by
  simp only [matsuoBoundarySet_def, hr, ↓reduceDIte, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hjne, rfl⟩; exact ⟨j.1, by omega, rfl, hjne⟩
  · rintro ⟨j, hj, rfl, hjne⟩; exact ⟨⟨j, by omega⟩, hjne, rfl⟩

@[simp]
theorem succ_mem_matsuoBoundarySet_iff {r n j : ℕ} (hr : 1 ≤ r) (hj : j + 1 < n) :
    j + 1 ∈ matsuoBoundarySet r n ↔
      (matsuoEquiv r n hr ⟨j, by omega⟩ : ℕ) % r ≠
        (matsuoEquiv r n hr ⟨j + 1, hj⟩ : ℕ) % r := by
  rw [mem_matsuoBoundarySet hr]
  constructor
  · rintro ⟨j', hj', hjeq, hjne⟩; have hjj' : j = j' := by omega
    subst hjj'; exact hjne
  · intro hjne; exact ⟨j, hj, rfl, hjne⟩

private theorem matsuoEquiv_succ_cases {r n j : ℕ} (hr : 1 ≤ r) (hj : j + 1 < n) :
    (j + 1 < prefixClassCount r n (matsuoClass r n hr ⟨j, by omega⟩ + 1) ∧
      (matsuoEquiv r n hr ⟨j + 1, hj⟩ : ℕ) =
        (matsuoEquiv r n hr ⟨j, by omega⟩ : ℕ) + r ∧
      (matsuoEquiv r n hr ⟨j + 1, hj⟩ : ℕ) % r =
        (matsuoEquiv r n hr ⟨j, by omega⟩ : ℕ) % r) ∨
    (j + 1 = prefixClassCount r n (matsuoClass r n hr ⟨j, by omega⟩ + 1) ∧
      (matsuoEquiv r n hr ⟨j + 1, hj⟩ : ℕ) % r ≠
        (matsuoEquiv r n hr ⟨j, by omega⟩ : ℕ) % r) := by
  set j₀ : Fin n := ⟨j, by omega⟩
  set q := matsuoClass r n hr j₀
  have hq : q < r := matsuoClass_lt r n hr j₀
  have hlo : prefixClassCount r n q ≤ j := prefixClassCount_matsuoClass_le r n hr j₀
  have hhi : j < prefixClassCount r n (q + 1) := lt_prefixClassCount_matsuoClass_succ r n hr j₀
  rcases Nat.lt_or_eq_of_le (show j + 1 ≤ prefixClassCount r n (q + 1) by omega) with hlt | heq
  · left
    refine ⟨hlt, ?_, ?_⟩
    · set k := j - prefixClassCount r n q
      have hk0 : q + k * r < n := by
        rw [← lt_classCount_iff hr hq]; rw [prefixClassCount_succ] at hlt; omega
      have hk1 : q + (k + 1) * r < n := by
        rw [← lt_classCount_iff hr hq]; rw [prefixClassCount_succ] at hlt; omega
      have hj1 : prefixClassCount r n q + (k + 1) = j + 1 := by omega
      have h1 : matsuoEquiv r n hr ⟨j + 1, hj⟩ = ⟨q + (k + 1) * r, hk1⟩ := by
        simpa [hj1] using matsuoEquiv_mk_class r n hr hq hk1 (by rw [hj1]; exact hj)
      have h0 : matsuoEquiv r n hr j₀ = ⟨q + k * r, hk0⟩ := rfl
      rw [h1, h0]; dsimp only; ring
    · rw [matsuoEquiv_val_mod, matsuoEquiv_val_mod]
      exact eq_of_prefixClassCount_bounds
        (prefixClassCount_matsuoClass_le r n hr ⟨j + 1, hj⟩)
        (lt_prefixClassCount_matsuoClass_succ r n hr ⟨j + 1, hj⟩)
        (Nat.le_trans hlo (Nat.le_succ j)) hlt
  · right
    refine ⟨heq, ?_⟩
    rw [matsuoEquiv_val_mod, matsuoEquiv_val_mod]
    set q' := matsuoClass r n hr ⟨j + 1, hj⟩
    have hhi' : j + 1 < prefixClassCount r n (q' + 1) :=
      lt_prefixClassCount_matsuoClass_succ r n hr ⟨j + 1, hj⟩
    intro hqq'
    change q' = q at hqq'
    rw [hqq', heq] at hhi'
    exact lt_irrefl _ hhi'

/-- Step characterization: for `1 ≤ r` and `j + 1 < n`, `(j + 1) ∉ matsuoBoundarySet r n` holds
if and only if `matsuoEquiv r n hr` advances by `+r` from position `j` to `j + 1`. -/
theorem not_mem_matsuoBoundarySet_iff {r n j : ℕ} (hr : 1 ≤ r) (hj : j + 1 < n) :
    (j + 1) ∉ matsuoBoundarySet r n ↔
      (matsuoEquiv r n hr ⟨j + 1, hj⟩ : ℕ) =
        (matsuoEquiv r n hr ⟨j, by omega⟩ : ℕ) + r := by
  rw [succ_mem_matsuoBoundarySet_iff hr hj, not_not]
  constructor
  · intro hmod
    rcases matsuoEquiv_succ_cases hr hj with ⟨_, hstep, _⟩ | ⟨_, hne⟩
    · exact hstep
    · exact (hne hmod.symm).elim
  · intro hstep
    rw [hstep, Nat.add_mod_right]

/-- Every lag-`r` pair `(i, i + r)` with `i + r < n` arises uniquely from position
`j = ((matsuoEquiv r n hr).symm ⟨i, _⟩ : ℕ)` with `(j + 1) ∉ matsuoBoundarySet r n`. -/
theorem matsuoEquiv_pair_of_add_lt {r n i : ℕ} (hr : 1 ≤ r) (hi : i + r < n) :
    ∃! (j : ℕ), ∃ (hj : j + 1 < n),
      (j + 1) ∉ matsuoBoundarySet r n ∧
        matsuoEquiv r n hr ⟨j, by omega⟩ = ⟨i, by omega⟩ ∧
        matsuoEquiv r n hr ⟨j + 1, hj⟩ = ⟨i + r, hi⟩ := by
  set x : Fin n := ⟨i, by omega⟩
  set y : Fin n := ⟨i + r, hi⟩
  set j : ℕ := ((matsuoEquiv r n hr).symm x : ℕ)
  have hj_eq : ((matsuoEquiv r n hr).symm y : ℕ) = j + 1 := by
    dsimp only [j]; rw [matsuoEquiv_symm_val, matsuoEquiv_symm_val]; dsimp only [x, y]
    rw [Nat.add_mod_right, Nat.add_div_right _ hr]; omega
  have hj_lt : j + 1 < n := by rw [← hj_eq]; exact ((matsuoEquiv r n hr).symm y).isLt
  have h0 : matsuoEquiv r n hr ⟨j, by omega⟩ = x := (matsuoEquiv r n hr).apply_symm_apply x
  have h1 : matsuoEquiv r n hr ⟨j + 1, hj_lt⟩ = y := by
    rw [show (⟨j + 1, hj_lt⟩ : Fin n) = (matsuoEquiv r n hr).symm y from Fin.ext hj_eq.symm]
    exact (matsuoEquiv r n hr).apply_symm_apply y
  have hnot : (j + 1) ∉ matsuoBoundarySet r n := by
    rw [not_mem_matsuoBoundarySet_iff hr hj_lt, h0, h1]
  refine ⟨j, ⟨hj_lt, hnot, h0, h1⟩, ?_⟩
  rintro j' ⟨hj', _, h0', _⟩
  exact congrArg Fin.val ((matsuoEquiv r n hr).eq_symm_apply.mpr h0')

private theorem mem_matsuoBoundarySet_iff_prefix {r n k : ℕ} (hr : 1 ≤ r) :
    k ∈ matsuoBoundarySet r n ↔
      ∃ q : ℕ, q + 1 < r ∧ 0 < prefixClassCount r n (q + 1) ∧
        prefixClassCount r n (q + 1) < n ∧ k = prefixClassCount r n (q + 1) := by
  constructor
  · intro hk
    rcases (mem_matsuoBoundarySet hr).mp hk with ⟨j, hj, rfl, hne⟩
    rcases matsuoEquiv_succ_cases hr hj with ⟨_, _, heq⟩ | ⟨hpref, _⟩
    · exact (hne heq.symm).elim
    · set q := matsuoClass r n hr ⟨j, by omega⟩
      have hqr : q + 1 < r := by
        have hq : q < r := matsuoClass_lt r n hr ⟨j, by omega⟩
        by_contra hge
        have htop : q + 1 = r := by omega
        rw [htop, prefixClassCount_self r n hr] at hpref
        omega
      exact ⟨q, hqr, by omega, by omega, hpref⟩
  · rintro ⟨q, hqr, hpos, hlt, rfl⟩
    set j := prefixClassCount r n (q + 1) - 1
    have hj_lt : j + 1 < n := by omega
    have hj_eq : j + 1 = prefixClassCount r n (q + 1) := by omega
    have hcpos : 0 < classCount r n q := classCount_pos_of_prefixClassCount_lt hr (by omega) hlt
    have hq_eq : matsuoClass r n hr ⟨j, by omega⟩ = q := by
      refine eq_of_prefixClassCount_bounds
        (prefixClassCount_matsuoClass_le r n hr ⟨j, by omega⟩)
        (lt_prefixClassCount_matsuoClass_succ r n hr ⟨j, by omega⟩) ?_ ?_
      · dsimp only; rw [prefixClassCount_succ] at hj_eq; omega
      · dsimp only; omega
    rw [← hj_eq, succ_mem_matsuoBoundarySet_iff hr hj_lt]
    rcases matsuoEquiv_succ_cases hr hj_lt with ⟨hlt', _, _⟩ | ⟨_, hne⟩
    · rw [hq_eq, hj_eq] at hlt'; exact (lt_irrefl _ hlt').elim
    · exact hne.symm

/-- For `n < 2`, `matsuoBoundarySet 2 n` is empty. -/
theorem matsuoBoundarySet_two_of_lt_two {n : ℕ} (hn : n < 2) :
    matsuoBoundarySet 2 n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  rcases (mem_matsuoBoundarySet (by omega : 1 ≤ 2)).mp hk with ⟨j, hj, _⟩
  omega

/-- For `2 ≤ n`, `matsuoBoundarySet 2 n = {(n + 1) / 2}`. -/
theorem matsuoBoundarySet_two_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    matsuoBoundarySet 2 n = {(n + 1) / 2} := by
  have h1 : prefixClassCount 2 n 1 = (n + 1) / 2 := by
    rw [prefixClassCount_succ, prefixClassCount_zero, zero_add, classCount_def,
      show n + 2 - 1 - 0 = n + 1 by omega]
  ext k
  rw [mem_matsuoBoundarySet_iff_prefix (by omega : 1 ≤ 2), Finset.mem_singleton]
  constructor
  · rintro ⟨q, hq2, _, _, rfl⟩; have hq0 : q = 0 := by omega
    subst hq0; exact h1
  · intro hk; subst hk; refine ⟨0, by omega, ?_, ?_, h1.symm⟩ <;> rw [h1] <;> omega

/-- Complete formula for `matsuoBoundarySet 2 n` across all `n : ℕ`. -/
theorem matsuoBoundarySet_two (n : ℕ) :
    matsuoBoundarySet 2 n = if 2 ≤ n then {(n + 1) / 2} else ∅ := by
  split_ifs with hn
  · exact matsuoBoundarySet_two_of_two_le hn
  · exact matsuoBoundarySet_two_of_lt_two (by omega)

/-! ### Conjugation equivalence and directed / undirected Matsuo bijections -/

/-- Matsuo's conjugation map `π ↦ (matsuoEquiv s n hs).symm * π * matsuoEquiv r n hr` on `S_n`.
-/
def matsuoConj (r s n : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun π := (matsuoEquiv s n hs).symm * π * matsuoEquiv r n hr
  invFun σ := matsuoEquiv s n hs * σ * (matsuoEquiv r n hr).symm
  left_inv π := by ext x; simp [Equiv.Perm.mul_apply]
  right_inv σ := by ext x; simp [Equiv.Perm.mul_apply]

theorem matsuoConj_apply (r s n : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (π : Equiv.Perm (Fin n)) :
    matsuoConj r s n hr hs π = (matsuoEquiv s n hs).symm * π * matsuoEquiv r n hr := by rfl

/-- A permutation `π ∈ S_n` avoids directed lag-`r` difference `s` if and only if its Matsuo
conjugate satisfies the directed exemption condition for `matsuoBoundarySet r n` and
`matsuoBoundarySet s n`. -/
theorem avoidsDiff_iff_avoidsMatsuoDiff (r s n : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (π : Equiv.Perm (Fin n)) :
    AvoidsDiff r s n π ↔
      AvoidsMatsuoDiff n (matsuoBoundarySet r n) (matsuoBoundarySet s n)
        (matsuoConj r s n hr hs π) := by
  set σ := matsuoConj r s n hr hs π
  have hσ_def : ∀ x : Fin n, σ x = (matsuoEquiv s n hs).symm (π (matsuoEquiv r n hr x)) := by
    intro x; simp [σ, matsuoConj_apply, Equiv.Perm.mul_apply]
  constructor
  · intro hπ
    rw [avoidsMatsuoDiff_iff]
    intro j hj hdiff
    by_contra hneither
    rw [not_or] at hneither
    rcases hneither with ⟨hj_not, hk_not⟩
    have hr_step := (not_mem_matsuoBoundarySet_iff hr hj).mp hj_not
    set i : ℕ := (matsuoEquiv r n hr ⟨j, by omega⟩ : ℕ)
    have hi : i + r < n := by rw [← hr_step]; exact (matsuoEquiv r n hr ⟨j + 1, hj⟩).isLt
    set k : ℕ := (σ ⟨j, by omega⟩ : ℕ)
    have hk_step : (σ ⟨j + 1, hj⟩ : ℕ) = k + 1 := by omega
    have hk : k + 1 < n := by rw [← hk_step]; exact (σ ⟨j + 1, hj⟩).isLt
    have hs_step := (not_mem_matsuoBoundarySet_iff hs hk).mp hk_not
    have hpi0 : π ⟨i, by omega⟩ = matsuoEquiv s n hs ⟨k, by omega⟩ := by
      have h0 : σ ⟨j, by omega⟩ = ⟨k, by omega⟩ := rfl
      rw [← h0, hσ_def, Equiv.apply_symm_apply]
    have hpi1 : π ⟨i + r, hi⟩ = matsuoEquiv s n hs ⟨k + 1, hk⟩ := by
      rw [← (show σ ⟨j + 1, hj⟩ = ⟨k + 1, hk⟩ from Fin.ext hk_step), hσ_def,
        Equiv.apply_symm_apply, (show matsuoEquiv r n hr ⟨j + 1, hj⟩ = ⟨i + r, hi⟩ from
          Fin.ext hr_step)]
    exact avoidsDiff_iff.mp hπ i hi (by rw [hpi1, hpi0, hs_step]; omega)
  · intro hσ
    rw [avoidsDiff_iff]
    intro i hi hbad
    rcases matsuoEquiv_pair_of_add_lt hr hi with ⟨j, ⟨hj, hj_not, hr0, hr1⟩, _⟩
    have hpi_nat : (π ⟨i + r, hi⟩ : ℕ) = (π ⟨i, by omega⟩ : ℕ) + s := by omega
    set y : ℕ := (π ⟨i, by omega⟩ : ℕ)
    have hy : y + s < n := by rw [← hpi_nat]; exact (π ⟨i + r, hi⟩).isLt
    rcases matsuoEquiv_pair_of_add_lt hs hy with ⟨k, ⟨hk, hk_not, hs0, hs1⟩, _⟩
    have hσ0 : σ ⟨j, by omega⟩ = ⟨k, by omega⟩ := by
      rw [hσ_def, hr0, show π ⟨i, by omega⟩ = ⟨y, by omega⟩ from rfl, Equiv.symm_apply_eq, hs0]
    have hσ1 : σ ⟨j + 1, hj⟩ = ⟨k + 1, hk⟩ := by
      rw [hσ_def, hr1, show π ⟨i + r, hi⟩ = ⟨y + s, hy⟩ from Fin.ext hpi_nat,
        Equiv.symm_apply_eq, hs1]
    have hdiff : (σ ⟨j + 1, hj⟩ : ℤ) - (σ ⟨j, by omega⟩ : ℤ) = 1 := by
      rw [hσ1, hσ0]; dsimp only; omega
    rcases avoidsMatsuoDiff_iff.mp hσ j hj hdiff with hj_mem | hk_mem
    · exact hj_not hj_mem
    · rw [hσ0] at hk_mem; exact hk_not hk_mem

/-- General directed Matsuo bijection (`main.tex:551-555`): for all `1 ≤ r`, `1 ≤ s`, and `n`,
`a_{r,s}(n) = R_{A_{n,r}, B_{n,s}}(n)`. -/
theorem countAvoidDiff_eq_countMatsuoAllowed (r s n : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    countAvoidDiff r s n =
      countMatsuoAllowed n (matsuoBoundarySet r n) (matsuoBoundarySet s n) := by
  rw [countAvoidDiff_def, avoidDiffPerms_def, countMatsuoAllowed_def]
  refine Finset.card_bij (fun π _ ↦ matsuoConj r s n hr hs π) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact (avoidsDiff_iff_avoidsMatsuoDiff r s n hr hs π).mp hπ
  · intro π₁ _ π₂ _ h
    exact (matsuoConj r s n hr hs).injective h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨(matsuoConj r s n hr hs).symm σ, ?_, (matsuoConj r s n hr hs).apply_symm_apply σ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [avoidsDiff_iff_avoidsMatsuoDiff r s n hr hs, (matsuoConj r s n hr hs).apply_symm_apply]
    exact hσ

private theorem countMatsuoAllowed_of_le_one {n : ℕ} (hn : n ≤ 1) (A B : Finset ℕ) :
    countMatsuoAllowed n A B = n.factorial := by
  rw [countMatsuoAllowed_def]
  have hfilt : Finset.univ.filter (AvoidsMatsuoDiff n A B) = Finset.univ := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, avoidsMatsuoDiff_iff, iff_true]
    intro i hi; omega
  rw [hfilt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Directed Matsuo bijection for `r = s = 2` (`main.tex:508-518`):
`a_{2,2}(n) = R_{ {⌊(n+1)/2⌋}, {⌊(n+1)/2⌋} }(n)` for every `n : ℕ`. -/
theorem countAvoidDiff_two_two_eq_matsuo (n : ℕ) :
    countAvoidDiff 2 2 n = countMatsuoAllowed n {(n + 1) / 2} {(n + 1) / 2} := by
  by_cases hn : 2 ≤ n
  · simpa [matsuoBoundarySet_two_of_two_le hn] using
      countAvoidDiff_eq_countMatsuoAllowed 2 2 n (by omega) (by omega)
  · rw [countAvoidDiff_of_le 2 2 n (by omega), countMatsuoAllowed_of_le_one (by omega)]

/-- A permutation `π ∈ S_n` avoids undirected lag-`r` difference `s` if and only if its Matsuo
conjugate satisfies the repaired `min`-indexed undirected exemption condition
(`AvoidsMatsuoAbsDiff`) for `matsuoBoundarySet r n` and `matsuoBoundarySet s n`. -/
theorem avoidsAbsDiff_iff_avoidsMatsuoAbsDiff (r s n : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (π : Equiv.Perm (Fin n)) :
    AvoidsAbsDiff r s n π ↔
      AvoidsMatsuoAbsDiff n (matsuoBoundarySet r n) (matsuoBoundarySet s n)
        (matsuoConj r s n hr hs π) := by
  set σ := matsuoConj r s n hr hs π
  have hσ_def : ∀ x : Fin n, σ x = (matsuoEquiv s n hs).symm (π (matsuoEquiv r n hr x)) := by
    intro x; simp [σ, matsuoConj_apply, Equiv.Perm.mul_apply]
  constructor
  · intro hπ
    rw [avoidsMatsuoAbsDiff_iff]
    intro j hj habs
    by_contra hneither
    rw [not_or] at hneither
    rcases hneither with ⟨hj_not, hm_not⟩
    have hr_step := (not_mem_matsuoBoundarySet_iff hr hj).mp hj_not
    set i : ℕ := (matsuoEquiv r n hr ⟨j, by omega⟩ : ℕ)
    have hi : i + r < n := by rw [← hr_step]; exact (matsuoEquiv r n hr ⟨j + 1, hj⟩).isLt
    have hr0 : matsuoEquiv r n hr ⟨j, by omega⟩ = ⟨i, by omega⟩ := rfl
    have hr1 : matsuoEquiv r n hr ⟨j + 1, hj⟩ = ⟨i + r, hi⟩ := Fin.ext hr_step
    set m : ℕ := min (σ ⟨j, by omega⟩ : ℕ) (σ ⟨j + 1, hj⟩ : ℕ)
    have hcases := (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp habs
    have hm1 : m + 1 < n := by
      rcases hcases with hup | hdn
      · rw [show m + 1 = (σ ⟨j + 1, hj⟩ : ℕ) by omega]; exact (σ ⟨j + 1, hj⟩).isLt
      · rw [show m + 1 = (σ ⟨j, by omega⟩ : ℕ) by omega]; exact (σ ⟨j, by omega⟩).isLt
    have hm_step := (not_mem_matsuoBoundarySet_iff hs hm1).mp hm_not
    rcases hcases with hup | hdn
    · have hpi0 : π ⟨i, by omega⟩ = matsuoEquiv s n hs ⟨m, by omega⟩ := by
        rw [← (Fin.ext (by dsimp only [m]; omega) : σ ⟨j, by omega⟩ = ⟨m, by omega⟩),
          hσ_def, Equiv.apply_symm_apply, hr0]
      have hpi1 : π ⟨i + r, hi⟩ = matsuoEquiv s n hs ⟨m + 1, hm1⟩ := by
        rw [← (Fin.ext (by dsimp only [m]; omega) : σ ⟨j + 1, hj⟩ = ⟨m + 1, hm1⟩),
          hσ_def, Equiv.apply_symm_apply, hr1]
      exact avoidsAbsDiff_iff.mp hπ i hi (by rw [hpi1, hpi0, hm_step]; simp [abs_of_nonneg])
    · have hpi0 : π ⟨i, by omega⟩ = matsuoEquiv s n hs ⟨m + 1, hm1⟩ := by
        rw [← (Fin.ext (by dsimp only [m]; omega) : σ ⟨j, by omega⟩ = ⟨m + 1, hm1⟩),
          hσ_def, Equiv.apply_symm_apply, hr0]
      have hpi1 : π ⟨i + r, hi⟩ = matsuoEquiv s n hs ⟨m, by omega⟩ := by
        rw [← (Fin.ext (by dsimp only [m]; omega) : σ ⟨j + 1, hj⟩ = ⟨m, by omega⟩),
          hσ_def, Equiv.apply_symm_apply, hr1]
      have hbad : |(π ⟨i + r, hi⟩ : ℤ) - (π ⟨i, by omega⟩ : ℤ)| = (s : ℤ) := by
        rw [hpi1, hpi0, hm_step]
        have hsub : ((matsuoEquiv s n hs ⟨m, by omega⟩ : ℕ) : ℤ) -
            (((matsuoEquiv s n hs ⟨m, by omega⟩ : ℕ) + s : ℕ) : ℤ) = -(s : ℤ) := by
          push_cast; ring
        rw [hsub, abs_neg, abs_of_nonneg (Int.natCast_nonneg s)]
      exact avoidsAbsDiff_iff.mp hπ i hi hbad
  · intro hσ
    rw [avoidsAbsDiff_iff]
    intro i hi habs
    rcases matsuoEquiv_pair_of_add_lt hr hi with ⟨j, ⟨hj, hj_not, hr0, hr1⟩, _⟩
    rcases (abs_eq (Int.natCast_nonneg s)).mp habs with hup | hdn
    · have hpi_nat : (π ⟨i + r, hi⟩ : ℕ) = (π ⟨i, by omega⟩ : ℕ) + s := by omega
      set y : ℕ := (π ⟨i, by omega⟩ : ℕ)
      have hy : y + s < n := by rw [← hpi_nat]; exact (π ⟨i + r, hi⟩).isLt
      rcases matsuoEquiv_pair_of_add_lt hs hy with ⟨k, ⟨hk, hk_not, hs0, hs1⟩, _⟩
      have hσ0 : σ ⟨j, by omega⟩ = ⟨k, by omega⟩ := by
        rw [hσ_def, hr0, show π ⟨i, by omega⟩ = ⟨y, by omega⟩ from rfl, Equiv.symm_apply_eq, hs0]
      have hσ1 : σ ⟨j + 1, hj⟩ = ⟨k + 1, hk⟩ := by
        rw [hσ_def, hr1, show π ⟨i + r, hi⟩ = ⟨y + s, hy⟩ from Fin.ext hpi_nat,
          Equiv.symm_apply_eq, hs1]
      have hdiff : |(σ ⟨j + 1, hj⟩ : ℤ) - (σ ⟨j, by omega⟩ : ℤ)| = 1 := by
        rw [hσ1, hσ0]; simp
      have hmin : min (σ ⟨j, by omega⟩ : ℕ) (σ ⟨j + 1, hj⟩ : ℕ) = k := by
        rw [hσ0, hσ1]; dsimp only; omega
      rcases avoidsMatsuoAbsDiff_iff.mp hσ j hj hdiff with hj_mem | hk_mem
      · exact hj_not hj_mem
      · rw [hmin] at hk_mem; exact hk_not hk_mem
    · have hpi_nat : (π ⟨i, by omega⟩ : ℕ) = (π ⟨i + r, hi⟩ : ℕ) + s := by omega
      set y : ℕ := (π ⟨i + r, hi⟩ : ℕ)
      have hy : y + s < n := by rw [← hpi_nat]; exact (π ⟨i, by omega⟩).isLt
      rcases matsuoEquiv_pair_of_add_lt hs hy with ⟨k, ⟨hk, hk_not, hs0, hs1⟩, _⟩
      have hσ0 : σ ⟨j, by omega⟩ = ⟨k + 1, hk⟩ := by
        rw [hσ_def, hr0, show π ⟨i, by omega⟩ = ⟨y + s, hy⟩ from Fin.ext hpi_nat,
          Equiv.symm_apply_eq, hs1]
      have hσ1 : σ ⟨j + 1, hj⟩ = ⟨k, by omega⟩ := by
        rw [hσ_def, hr1, show π ⟨i + r, hi⟩ = ⟨y, by omega⟩ from rfl, Equiv.symm_apply_eq, hs0]
      have hdiff : |(σ ⟨j + 1, hj⟩ : ℤ) - (σ ⟨j, by omega⟩ : ℤ)| = 1 := by
        rw [hσ1, hσ0]; dsimp only
        have hsub : (k : ℤ) - ((k + 1 : ℕ) : ℤ) = -1 := by push_cast; ring
        rw [hsub, abs_neg, abs_one]
      have hmin : min (σ ⟨j, by omega⟩ : ℕ) (σ ⟨j + 1, hj⟩ : ℕ) = k := by
        rw [hσ0, hσ1]; dsimp only; omega
      rcases avoidsMatsuoAbsDiff_iff.mp hσ j hj hdiff with hj_mem | hk_mem
      · exact hj_not hj_mem
      · rw [hmin] at hk_mem; exact hk_not hk_mem

/-- General repaired undirected Matsuo bijection: for all `1 ≤ r`, `1 ≤ s`, and `n`,
`b_{r,s}(n) = R^{abs}_{A_{n,r}, B_{n,s}}(n)`. -/
theorem countAvoidAbsDiff_eq_countMatsuoAbsAllowed (r s n : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    countAvoidAbsDiff r s n =
      countMatsuoAbsAllowed n (matsuoBoundarySet r n) (matsuoBoundarySet s n) := by
  rw [countAvoidAbsDiff_def, avoidAbsDiffPerms_def, countMatsuoAbsAllowed_def]
  refine Finset.card_bij (fun π _ ↦ matsuoConj r s n hr hs π) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact (avoidsAbsDiff_iff_avoidsMatsuoAbsDiff r s n hr hs π).mp hπ
  · intro π₁ _ π₂ _ h
    exact (matsuoConj r s n hr hs).injective h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨(matsuoConj r s n hr hs).symm σ, ?_, (matsuoConj r s n hr hs).apply_symm_apply σ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [avoidsAbsDiff_iff_avoidsMatsuoAbsDiff r s n hr hs,
      (matsuoConj r s n hr hs).apply_symm_apply]
    exact hσ

private theorem countMatsuoAbsAllowed_of_le_one {n : ℕ} (hn : n ≤ 1) (A B : Finset ℕ) :
    countMatsuoAbsAllowed n A B = n.factorial := by
  rw [countMatsuoAbsAllowed_def]
  have hfilt : Finset.univ.filter (AvoidsMatsuoAbsDiff n A B) = Finset.univ := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, avoidsMatsuoAbsDiff_iff, iff_true]
    intro i hi; omega
  rw [hfilt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Repaired undirected Matsuo bijection for `r = s = 2`:
`b_{2,2}(n) = R^{abs}_{ {⌊(n+1)/2⌋}, {⌊(n+1)/2⌋} }(n)` for every `n : ℕ`. -/
theorem countAvoidAbsDiff_two_two_eq_matsuo (n : ℕ) :
    countAvoidAbsDiff 2 2 n = countMatsuoAbsAllowed n {(n + 1) / 2} {(n + 1) / 2} := by
  by_cases hn : 2 ≤ n
  · simpa [matsuoBoundarySet_two_of_two_le hn] using
      countAvoidAbsDiff_eq_countMatsuoAbsAllowed 2 2 n (by omega) (by omega)
  · rw [countAvoidAbsDiff_of_le 2 2 n (by omega), countMatsuoAbsAllowed_of_le_one (by omega)]

/-! ### Counterexample to the literal Postscript absolute-value formulation -/

/-- Counterexample showing that the literal Postscript absolute-value condition (`main.tex:557`)
allowing `|π(i + 1) - π(i)| = 1` when `(i + 1) ∈ A` or `π(i) + 1 ∈ B` differs from
`b_{2,2}(n)` already at `n = 4` (`12 ≠ 16`). -/
theorem matsuoAbsLiteral_counterexample :
    countMatsuoAbsLiteral 4 {(4 + 1) / 2} {(4 + 1) / 2} = 12 ∧
      countAvoidAbsDiff 2 2 4 = 16 ∧
      countMatsuoAbsLiteral 4 {(4 + 1) / 2} {(4 + 1) / 2} ≠ countAvoidAbsDiff 2 2 4 := by
  have hlit : countMatsuoAbsLiteral 4 {(4 + 1) / 2} {(4 + 1) / 2} = 12 := by
    rw [countMatsuoAbsLiteral_def]
    have hfilt :
        Finset.univ.filter (AvoidsMatsuoAbsLiteral 4 {(4 + 1) / 2} {(4 + 1) / 2}) =
          Finset.univ.filter (fun π : Equiv.Perm (Fin 4) ↦
            ∀ i : Fin 3, |(π ⟨i.1 + 1, by omega⟩ : ℤ) - (π ⟨i.1, by omega⟩ : ℤ)| = 1 →
              i.1 + 1 = 2 ∨ (π ⟨i.1, by omega⟩ : ℕ) + 1 = 2) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, avoidsMatsuoAbsLiteral_iff,
        Finset.mem_singleton]
      exact ⟨fun h i ↦ h i.1 (by omega), fun h i hi ↦ h ⟨i, by omega⟩⟩
    rw [hfilt]; decide
  have hb : countAvoidAbsDiff 2 2 4 = 16 := by
    rw [countAvoidAbsDiff_def, avoidAbsDiffPerms_def]
    have hfilt :
        Finset.univ.filter (AvoidsAbsDiff 2 2 4) =
          Finset.univ.filter (fun π : Equiv.Perm (Fin 4) ↦
            ∀ i : Fin 2, |(π ⟨i.1 + 2, by omega⟩ : ℤ) - (π ⟨i.1, by omega⟩ : ℤ)| ≠ 2) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, avoidsAbsDiff_iff]
      exact ⟨fun h i ↦ h i.1 (by omega), fun h i hi ↦ h ⟨i, by omega⟩⟩
    rw [hfilt]; decide
  exact ⟨hlit, hb, by omega⟩

end Papers.arxiv_2211_02550
