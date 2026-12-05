module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Levin, "The near exact bin covering
   problem", arXiv:2202.10904, https://arxiv.org/abs/2202.10904, DOI:
   https://doi.org/10.1007/s00453-024-01224-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10904.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Grouping for the Near Exact Bin Covering Problem (`arXiv:2202.10904v1`)

Formalizes balanced $K$-bucket linear grouping of finite ordered item lists (for
$K = 1 / (\varepsilon^2 \delta)$), rounded-up and rounded-down item sizes, group-size balance
bounds, distinct rounded-size bounds, and the subsequence index-shift replacement lemmas used in
approximating subproblems $I_1$ and $I_2$. All results are proved under standard Lean axioms.

## Main declarations

- `listMax`, `listMin`: maximum and minimum item size over a nonempty list.
- `groupSize`, `groupOffset`, `bucketPosNat`, `bucketOfPos`, `linearGroupBuckets`:
  balanced $K$-bucket partition of an ordered list of length $m$.
- `roundUpSizeList`, `roundDownSizeList`, `roundUpGrouped`, `roundDownGrouped`:
  rounded-up and rounded-down size functions with distinct-size bounds `≤ K` per class.
- `sublist_exists_strictMono_getElem`, `roundUpSizeList_le_of_sublist_antitone`,
  `le_roundDownSizeList_of_sublist_antitone`, `shiftLeftItem`, `shiftRightItem`:
  subsequence index-shift replacement lemmas for free-item repacking.
- `linearGroupCount`, `groupSize_zero_le_ceil_two_mul_eps_sq_delta`:
  AFPTAS group count $K = (1/\varepsilon)^2 \cdot \lceil 4/\Delta \rceil$ and shift bounds.

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 4.1 (linear grouping and Lemma 3 / `lingroup1` index-shift replacement),
  Section 5.1 (linear grouping and Lemma 8 / `lingroup2` index-shift replacement).

## Formalization Notes

In `GRBC_arxiv.tex` lines 241 and 344, the informal direction of index replacement swaps the roles
of the replaced item $i - G$ and replacing item $i$ relative to the size inequalities actually
used in lines 242 and 347. Sorting classes non-increasingly (as required by Section 3, Lemma 1)
and shifting along the free-item subsequence yields both `roundUpSizeList K s L (L_sub[i]) ≤ s
(L_sub[j])` (for $I_1$) and `s (L_sub[i]) ≤ roundDownSizeList K s L (L_sub[j])` (for $I_2$)
whenever $j + G \le i$; the non-decreasing variants are also provided.
-/

public section

namespace Papers.arxiv_2202_10904

section ListExtrema

/-- Maximum of `s` over a nonempty list `l`, returning `d` on `[]`. -/
noncomputable def listMax {α : Type*} (s : α → ℝ) (d : ℝ) : List α → ℝ
  | [] => d
  | [a] => s a
  | a :: b :: t => max (s a) (listMax s d (b :: t))

@[simp]
theorem listMax_nil {α : Type*} (s : α → ℝ) (d : ℝ) : listMax s d [] = d := by rfl

@[simp]
theorem listMax_singleton {α : Type*} (s : α → ℝ) (d : ℝ) (a : α) :
    listMax s d [a] = s a := by rfl

theorem listMax_cons_of_ne_nil {α : Type*} (s : α → ℝ) (d : ℝ) (a : α) {l : List α}
    (hl : l ≠ []) :
    listMax s d (a :: l) = max (s a) (listMax s d l) := by
  cases l with
  | nil => contradiction
  | cons b t => rfl

theorem le_listMax {α : Type*} {s : α → ℝ} {d : ℝ} {a : α} {l : List α} (ha : a ∈ l) :
    s a ≤ listMax s d l := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at ha
      subst ha
      simp
    | cons y u =>
      rw [listMax_cons_of_ne_nil s d x (List.cons_ne_nil y u)]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_max_left _ _
      · exact (ih ha).trans (le_max_right _ _)

theorem listMax_le {α : Type*} {s : α → ℝ} {d : ℝ} {l : List α} (hl : l ≠ []) {c : ℝ}
    (hc : ∀ a ∈ l, s a ≤ c) :
    listMax s d l ≤ c := by
  induction l with
  | nil => contradiction
  | cons x t ih =>
    cases t with
    | nil =>
      rw [listMax_singleton]
      exact hc x (List.mem_singleton_self x)
    | cons y u =>
      rw [listMax_cons_of_ne_nil s d x (List.cons_ne_nil y u)]
      exact max_le (hc x List.mem_cons_self)
        (ih (List.cons_ne_nil y u) fun a ha ↦ hc a (List.mem_cons_of_mem x ha))

theorem exists_eq_listMax {α : Type*} (s : α → ℝ) (d : ℝ) {l : List α} (hl : l ≠ []) :
    ∃ a ∈ l, listMax s d l = s a := by
  induction l with
  | nil => contradiction
  | cons x t ih =>
    cases t with
    | nil => exact ⟨x, List.mem_singleton_self x, rfl⟩
    | cons y u =>
      rw [listMax_cons_of_ne_nil s d x (List.cons_ne_nil y u)]
      obtain ⟨a, ha, hmax⟩ := ih (List.cons_ne_nil y u)
      rcases max_cases (s x) (listMax s d (y :: u)) with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨x, List.mem_cons_self, h⟩
      · exact ⟨a, List.mem_cons_of_mem x ha, h.trans hmax⟩

theorem listMax_eq_of_ne_nil {α : Type*} (s : α → ℝ) {l : List α} (hl : l ≠ []) (d₁ d₂ : ℝ) :
    listMax s d₁ l = listMax s d₂ l := by
  induction l with
  | nil => contradiction
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y u =>
      rw [listMax_cons_of_ne_nil s d₁ x (List.cons_ne_nil y u),
        listMax_cons_of_ne_nil s d₂ x (List.cons_ne_nil y u), ih (List.cons_ne_nil y u)]

/-- Minimum of `s` over a nonempty list `l`, returning `d` on `[]`. -/
noncomputable def listMin {α : Type*} (s : α → ℝ) (d : ℝ) : List α → ℝ
  | [] => d
  | [a] => s a
  | a :: b :: t => min (s a) (listMin s d (b :: t))

@[simp]
theorem listMin_nil {α : Type*} (s : α → ℝ) (d : ℝ) : listMin s d [] = d := by rfl

@[simp]
theorem listMin_singleton {α : Type*} (s : α → ℝ) (d : ℝ) (a : α) :
    listMin s d [a] = s a := by rfl

theorem listMin_cons_of_ne_nil {α : Type*} (s : α → ℝ) (d : ℝ) (a : α) {l : List α}
    (hl : l ≠ []) :
    listMin s d (a :: l) = min (s a) (listMin s d l) := by
  cases l with
  | nil => contradiction
  | cons b t => rfl

theorem listMin_le {α : Type*} {s : α → ℝ} {d : ℝ} {a : α} {l : List α} (ha : a ∈ l) :
    listMin s d l ≤ s a := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at ha
      subst ha
      simp
    | cons y u =>
      rw [listMin_cons_of_ne_nil s d x (List.cons_ne_nil y u)]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih ha)

theorem le_listMin {α : Type*} {s : α → ℝ} {d : ℝ} {l : List α} (hl : l ≠ []) {c : ℝ}
    (hc : ∀ a ∈ l, c ≤ s a) :
    c ≤ listMin s d l := by
  induction l with
  | nil => contradiction
  | cons x t ih =>
    cases t with
    | nil =>
      rw [listMin_singleton]
      exact hc x (List.mem_singleton_self x)
    | cons y u =>
      rw [listMin_cons_of_ne_nil s d x (List.cons_ne_nil y u)]
      exact le_min (hc x List.mem_cons_self)
        (ih (List.cons_ne_nil y u) fun a ha ↦ hc a (List.mem_cons_of_mem x ha))

theorem exists_eq_listMin {α : Type*} (s : α → ℝ) (d : ℝ) {l : List α} (hl : l ≠ []) :
    ∃ a ∈ l, listMin s d l = s a := by
  induction l with
  | nil => contradiction
  | cons x t ih =>
    cases t with
    | nil => exact ⟨x, List.mem_singleton_self x, rfl⟩
    | cons y u =>
      rw [listMin_cons_of_ne_nil s d x (List.cons_ne_nil y u)]
      obtain ⟨a, ha, hmin⟩ := ih (List.cons_ne_nil y u)
      rcases min_cases (s x) (listMin s d (y :: u)) with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨x, List.mem_cons_self, h⟩
      · exact ⟨a, List.mem_cons_of_mem x ha, h.trans hmin⟩

theorem listMin_eq_of_ne_nil {α : Type*} (s : α → ℝ) {l : List α} (hl : l ≠ []) (d₁ d₂ : ℝ) :
    listMin s d₁ l = listMin s d₂ l := by
  induction l with
  | nil => contradiction
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y u =>
      rw [listMin_cons_of_ne_nil s d₁ x (List.cons_ne_nil y u),
        listMin_cons_of_ne_nil s d₂ x (List.cons_ne_nil y u), ih (List.cons_ne_nil y u)]

end ListExtrema

section BalancedPartition

/-- Balanced bucket size for splitting `m` items into `K` buckets:
the first `m % K` buckets have size `m / K + 1` and the remaining buckets have size `m / K`. -/
def groupSize (m K : ℕ) (α : Fin K) : ℕ :=
  m / K + if α.1 < m % K then 1 else 0

theorem groupSize_def (m K : ℕ) (α : Fin K) :
    groupSize m K α = m / K + if α.1 < m % K then 1 else 0 := by rfl

theorem sum_groupSize (m K : ℕ) (hK : 0 < K) : ∑ α : Fin K, groupSize m K α = m := by
  simp only [groupSize_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, ← Finset.card_filter]
  have hmod : m % K < K := Nat.mod_lt m hK
  have hcard : (Finset.univ.filter fun α : Fin K ↦ α.1 < m % K).card = m % K := by
    refine Finset.card_eq_of_bijective (fun i hi ↦ ⟨i, lt_trans hi hmod⟩) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ⟨a.1, ha, rfl⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi
    · intro i _ j _ h
      exact Fin.mk.inj h
  rw [hcard]
  exact Nat.div_add_mod m K

theorem groupSize_antitone {m K : ℕ} {α₁ α₂ : Fin K} (h : α₁ ≤ α₂) :
    groupSize m K α₂ ≤ groupSize m K α₁ := by
  simp only [groupSize_def]
  have h1 : α₁.1 ≤ α₂.1 := h
  split_ifs <;> omega

theorem groupSize_le_zero {m K : ℕ} (hK : 0 < K) (α : Fin K) :
    groupSize m K α ≤ groupSize m K ⟨0, hK⟩ :=
  groupSize_antitone (Nat.zero_le α.1)

theorem groupSize_zero_sub_one_le {m K : ℕ} (hK : 0 < K) (α : Fin K) :
    groupSize m K ⟨0, hK⟩ - 1 ≤ groupSize m K α := by
  simp only [groupSize_def]
  generalize m / K = q
  split_ifs <;> omega

theorem groupSize_pos {m K : ℕ} (hK : 0 < K) (hm : K ≤ m) (α : Fin K) :
    0 < groupSize m K α := by
  have hdiv : 1 ≤ m / K := (Nat.le_div_iff_mul_le hK).mpr (by simpa using hm)
  rw [groupSize_def]
  exact Nat.lt_of_lt_of_le (Nat.zero_lt_one.trans_le hdiv) (Nat.le_add_right _ _)

theorem groupSize_zero_eq_ceil_div {m K : ℕ} (hK : 0 < K) :
    groupSize m K ⟨0, hK⟩ = (m + K - 1) / K := by
  rw [groupSize_def]
  by_cases hm : m = 0
  · subst hm
    have hdiv : (K - 1) / K = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hmod := Nat.mod_lt m hK
    have hdm : K * (m / K) + m % K = m := Nat.div_add_mod m K
    dsimp only
    split_ifs with h0
    · have hnum : m + K - 1 = K * (m / K + 1) + (m % K - 1) := by
        rw [Nat.mul_add, mul_one]; omega
      have hdiv : (m % K - 1) / K = 0 := Nat.div_eq_of_lt (by omega)
      rw [hnum, Nat.mul_add_div hK, hdiv, add_zero]
    · have h0' : m % K = 0 := by omega
      rw [h0', add_zero] at hdm
      have hnum : m + K - 1 = K * (m / K) + (K - 1) := by omega
      have hdiv : (K - 1) / K = 0 := Nat.div_eq_of_lt (by omega)
      rw [hnum, Nat.mul_add_div hK, hdiv, add_zero]

theorem groupSize_zero_le_div_add_one {m K : ℕ} (hK : 0 < K) :
    groupSize m K ⟨0, hK⟩ ≤ m / K + 1 := by
  rw [groupSize_def]
  split_ifs <;> omega

theorem groupSize_zero_cast_le {m K : ℕ} (hK : 0 < K) (hm : K ≤ m) :
    (groupSize m K ⟨0, hK⟩ : ℝ) ≤ 2 * (m : ℝ) / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hKm : (K : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (groupSize m K ⟨0, hK⟩ : ℝ) ≤ (m / K : ℕ) + 1 := by
    exact_mod_cast groupSize_zero_le_div_add_one hK
  have hdiv : ((m / K : ℕ) : ℝ) ≤ (m : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hKpos]
    exact_mod_cast Nat.div_mul_le_self m K
  have hone : (1 : ℝ) ≤ (m : ℝ) / (K : ℝ) := (one_le_div hKpos).mpr hKm
  calc (groupSize m K ⟨0, hK⟩ : ℝ)
      ≤ (m / K : ℕ) + 1 := h1
    _ ≤ (m : ℝ) / (K : ℝ) + (m : ℝ) / (K : ℝ) := by linarith
    _ = 2 * (m : ℝ) / (K : ℝ) := by ring

/-- Cumulative starting index of bucket `α` in a balanced `K`-bucket partition of `m` items. -/
def groupOffset (m K α : ℕ) : ℕ :=
  α * (m / K) + min α (m % K)

theorem groupOffset_def (m K α : ℕ) :
    groupOffset m K α = α * (m / K) + min α (m % K) := by rfl

@[simp]
theorem groupOffset_zero (m K : ℕ) : groupOffset m K 0 = 0 := by
  simp [groupOffset_def]

theorem groupOffset_succ (m K α : ℕ) :
    groupOffset m K (α + 1) = groupOffset m K α + (m / K + if α < m % K then 1 else 0) := by
  simp only [groupOffset_def]
  split_ifs <;> ring_nf <;> omega

theorem groupOffset_succ_fin {m K : ℕ} (α : Fin K) :
    groupOffset m K (α.1 + 1) = groupOffset m K α.1 + groupSize m K α := by
  rw [groupOffset_succ, groupSize_def]

theorem groupOffset_self {m K : ℕ} (hK : 0 < K) : groupOffset m K K = m := by
  rw [groupOffset_def, min_eq_right (Nat.mod_lt m hK).le]
  exact Nat.div_add_mod m K

theorem groupOffset_mono {m K : ℕ} {α β : ℕ} (h : α ≤ β) :
    groupOffset m K α ≤ groupOffset m K β := by
  simp only [groupOffset_def]
  have h1 : α * (m / K) ≤ β * (m / K) := Nat.mul_le_mul_right _ h
  have h2 : min α (m % K) ≤ min β (m % K) := min_le_min h le_rfl
  omega

theorem groupOffset_le_self {m K α : ℕ} (hK : 0 < K) (hα : α ≤ K) :
    groupOffset m K α ≤ m :=
  (groupOffset_mono hα).trans_eq (groupOffset_self hK)

theorem groupOffset_strictMono {m K : ℕ} (hK : 0 < K) (hm : K ≤ m) {α β : ℕ} (h : α < β) :
    groupOffset m K α < groupOffset m K β := by
  have hdiv : 1 ≤ m / K := (Nat.le_div_iff_mul_le hK).mpr (by simpa using hm)
  simp only [groupOffset_def]
  have h1 : α * (m / K) + (m / K) ≤ β * (m / K) := by
    calc α * (m / K) + (m / K) = (α + 1) * (m / K) := by ring
      _ ≤ β * (m / K) := Nat.mul_le_mul_right _ h
  have h2 : min α (m % K) ≤ min β (m % K) := min_le_min h.le le_rfl
  omega

/-- Closed-form bucket index (`< K`) containing position `i < m` when `K ≤ m`. -/
def bucketPosNat (m K i : ℕ) : ℕ :=
  if i < (m % K) * (m / K + 1) then
    i / (m / K + 1)
  else
    m % K + (i - (m % K) * (m / K + 1)) / (m / K)

theorem bucketPosNat_def (m K i : ℕ) :
    bucketPosNat m K i =
      if i < (m % K) * (m / K + 1) then i / (m / K + 1)
      else m % K + (i - (m % K) * (m / K + 1)) / (m / K) := by rfl

theorem bucketPosNat_lt {m K i : ℕ} (hK : 0 < K) (hm : K ≤ m) (hi : i < m) :
    bucketPosNat m K i < K := by
  have hdiv : 0 < m / K := (Nat.le_div_iff_mul_le hK).mpr (by simpa using hm)
  have hmod : m % K < K := Nat.mod_lt m hK
  rw [bucketPosNat_def]
  split_ifs with hlt
  · exact (Nat.div_lt_of_lt_mul (by nlinarith)).trans hmod
  · have hm_eq : m = (m % K) * (m / K + 1) + (K - m % K) * (m / K) := by
      have hdm : K * (m / K) + m % K = m := Nat.div_add_mod m K
      have hsub : m % K ≤ K := hmod.le
      zify [hsub] at hdm ⊢
      linarith
    have hdiff : i - (m % K) * (m / K + 1) < (K - m % K) * (m / K) := by omega
    have hq : (i - (m % K) * (m / K + 1)) / (m / K) < K - m % K :=
      Nat.div_lt_of_lt_mul (by linarith)
    omega

theorem groupOffset_bucketPosNat_le {m K i : ℕ} (hK : 0 < K) (hm : K ≤ m) :
    groupOffset m K (bucketPosNat m K i) ≤ i := by
  have hdiv : 0 < m / K := (Nat.le_div_iff_mul_le hK).mpr (by simpa using hm)
  rw [bucketPosNat_def]
  split_ifs with hlt
  · have hq : i / (m / K + 1) < m % K := Nat.div_lt_of_lt_mul (by nlinarith)
    rw [groupOffset_def, min_eq_left hq.le]
    have hmul := Nat.div_mul_le_self i (m / K + 1)
    nlinarith
  · set b := (i - (m % K) * (m / K + 1)) / (m / K)
    rw [groupOffset_def, min_eq_right (Nat.le_add_right _ _)]
    have hmul : b * (m / K) ≤ i - (m % K) * (m / K + 1) := Nat.div_mul_le_self _ _
    have hexp : (m % K + b) * (m / K) + m % K = (m % K) * (m / K + 1) + b * (m / K) := by ring
    omega

theorem lt_groupOffset_bucketPosNat_succ {m K i : ℕ} (hK : 0 < K) (hm : K ≤ m) :
    i < groupOffset m K (bucketPosNat m K i + 1) := by
  have hdiv : 0 < m / K := (Nat.le_div_iff_mul_le hK).mpr (by simpa using hm)
  rw [bucketPosNat_def]
  split_ifs with hlt
  · have hq : i / (m / K + 1) < m % K := Nat.div_lt_of_lt_mul (by nlinarith)
    rw [groupOffset_def, min_eq_left hq]
    have hlt_mul : i < (i / (m / K + 1) + 1) * (m / K + 1) := by
      linarith [Nat.lt_mul_div_succ i (Nat.succ_pos (m / K))]
    nlinarith
  · rw [groupOffset_def, min_eq_right ((Nat.le_add_right _ _).trans (Nat.le_succ _))]
    have hlt_mul : i - (m % K) * (m / K + 1) <
        ((i - (m % K) * (m / K + 1)) / (m / K) + 1) * (m / K) := by
      simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (i - (m % K) * (m / K + 1)) hdiv
    set b := (i - (m % K) * (m / K + 1)) / (m / K)
    have hexp : (m % K + b + 1) * (m / K) + m % K =
        (m % K) * (m / K + 1) + (b + 1) * (m / K) := by ring
    omega

theorem bucketPosNat_eq_iff {m K i α : ℕ} (hK : 0 < K) (hm : K ≤ m) :
    bucketPosNat m K i = α ↔ groupOffset m K α ≤ i ∧ i < groupOffset m K (α + 1) := by
  constructor
  · rintro rfl
    exact ⟨groupOffset_bucketPosNat_le hK hm, lt_groupOffset_bucketPosNat_succ hK hm⟩
  · rintro ⟨hlo, hhi⟩
    set b := bucketPosNat m K i
    have hb_lo : groupOffset m K b ≤ i := groupOffset_bucketPosNat_le hK hm
    have hb_hi : i < groupOffset m K (b + 1) := lt_groupOffset_bucketPosNat_succ hK hm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : groupOffset m K (b + 1) ≤ groupOffset m K α := groupOffset_mono hlt
      omega
    · have h1 : groupOffset m K (α + 1) ≤ groupOffset m K b := groupOffset_mono hgt
      omega

/-- Bucket index `Fin K` of position `i : Fin m`: in `K ≤ m` the balanced offset bucket, and
in `m < K` bucket `i + 1` (leaving bucket `0` empty). -/
def bucketOfPos (m K : ℕ) (hK : 0 < K) (i : Fin m) : Fin K :=
  if hm : K ≤ m then
    ⟨bucketPosNat m K i.1, bucketPosNat_lt hK hm i.2⟩
  else
    ⟨i.1 + 1, by omega⟩

theorem bucketOfPos_of_le {m K : ℕ} (hK : 0 < K) (hm : K ≤ m) (i : Fin m) :
    (bucketOfPos m K hK i).1 = bucketPosNat m K i.1 := by
  simp [bucketOfPos, hm]

theorem bucketOfPos_of_lt {m K : ℕ} (hK : 0 < K) (hm : m < K) (i : Fin m) :
    (bucketOfPos m K hK i).1 = i.1 + 1 := by
  simp [bucketOfPos, not_le.mpr hm]

theorem bucketOfPos_lt_of_add_groupSize_le {m K : ℕ} (hK : 0 < K) (hm : K ≤ m)
    {j i : Fin m} (hji : j.1 + groupSize m K ⟨0, hK⟩ ≤ i.1) :
    bucketOfPos m K hK j < bucketOfPos m K hK i := by
  change (bucketOfPos m K hK j).1 < (bucketOfPos m K hK i).1
  rw [bucketOfPos_of_le hK hm j, bucketOfPos_of_le hK hm i]
  set β := bucketPosNat m K j.1
  set α := bucketPosNat m K i.1
  have hα_lt : α < K := bucketPosNat_lt hK hm i.2
  have hj_lo : groupOffset m K β ≤ j.1 := groupOffset_bucketPosNat_le hK hm
  have hi_hi : i.1 < groupOffset m K α + groupSize m K ⟨α, hα_lt⟩ := by
    rw [← groupOffset_succ_fin ⟨α, hα_lt⟩]
    exact lt_groupOffset_bucketPosNat_succ hK hm
  have hsize : groupSize m K ⟨α, hα_lt⟩ ≤ groupSize m K ⟨0, hK⟩ :=
    groupSize_le_zero hK ⟨α, hα_lt⟩
  by_contra hnot
  rw [not_lt] at hnot
  have hmono : groupOffset m K α ≤ groupOffset m K β := groupOffset_mono hnot
  omega

/-- Balanced `K`-bucket partition of an ordered list `L : List α`.
When `L.length < K`, bucket `0` is `[]` and bucket `α + 1` holds at most one singleton `[L[α]]`.
When `K ≤ L.length`, bucket `α` holds the contiguous slice of size `groupSize L.length K α`. -/
def linearGroupBuckets {α : Type*} (K : ℕ) (L : List α) (αi : Fin K) : List α :=
  if L.length < K then
    if αi.1 = 0 then [] else (L.drop (αi.1 - 1)).take 1
  else
    (L.drop (groupOffset L.length K αi.1)).take (groupSize L.length K αi)

theorem linearGroupBuckets_def {α : Type*} (K : ℕ) (L : List α) (αi : Fin K) :
    linearGroupBuckets K L αi =
      if L.length < K then
        if αi.1 = 0 then [] else (L.drop (αi.1 - 1)).take 1
      else
        (L.drop (groupOffset L.length K αi.1)).take (groupSize L.length K αi) := by rfl

theorem linearGroupBuckets_length_of_ge {α : Type*} {K : ℕ} (hK : 0 < K) {L : List α}
    (hKL : K ≤ L.length) (αi : Fin K) :
    (linearGroupBuckets K L αi).length = groupSize L.length K αi := by
  rw [linearGroupBuckets_def, ite_eq_right (not_lt.mpr hKL), List.length_take, List.length_drop]
  have hle : groupOffset L.length K αi.1 + groupSize L.length K αi ≤ L.length := by
    rw [← groupOffset_succ_fin αi]
    exact groupOffset_le_self hK αi.2
  omega

theorem linearGroupBuckets_ne_nil {α : Type*} {K : ℕ} (hK : 0 < K) {L : List α}
    (hKL : K ≤ L.length) (αi : Fin K) :
    linearGroupBuckets K L αi ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, linearGroupBuckets_length_of_ge hK hKL αi]
  exact groupSize_pos hK hKL αi

theorem linearGroupBuckets_zero_length_le {α : Type*} {K : ℕ} (hK : 0 < K) (L : List α) :
    (linearGroupBuckets K L ⟨0, hK⟩).length ≤ groupSize L.length K ⟨0, hK⟩ := by
  rw [linearGroupBuckets_def]
  split_ifs with hlt h0
  · simp
  · exact absurd rfl h0
  · rw [List.length_take]
    exact Nat.min_le_left _ _

theorem linearGroupBuckets_zero_length_cast_le {α : Type*} {K : ℕ} (hK : 0 < K) (L : List α) :
    ((linearGroupBuckets K L ⟨0, hK⟩).length : ℝ) ≤ 2 * (L.length : ℝ) / (K : ℝ) := by
  by_cases hKL : K ≤ L.length
  · rw [linearGroupBuckets_length_of_ge hK hKL]
    exact groupSize_zero_cast_le hK hKL
  · have hlt : L.length < K := not_le.mp hKL
    rw [linearGroupBuckets_def, ite_eq_left hlt, ite_eq_left rfl]
    simp only [List.length_nil, Nat.cast_zero]
    positivity

theorem flatMap_linearGroupBuckets {α : Type*} {K : ℕ} (hK : 0 < K) (L : List α) :
    (List.finRange K).flatMap (linearGroupBuckets K L) = L := by
  let f : ℕ → List α := fun a ↦ if h : a < K then linearGroupBuckets K L ⟨a, h⟩ else []
  have hfin : (List.finRange K).flatMap (linearGroupBuckets K L) = (List.range K).flatMap f := by
    have hmap : (List.finRange K).map (linearGroupBuckets K L) = (List.range K).map f := by
      apply List.ext_getElem (by simp)
      intro i hi1 _
      simp [f, List.getElem_finRange, show i < K by simpa using hi1]
    simp only [List.flatMap_def, hmap]
  rw [hfin]
  by_cases hlt : L.length < K
  · have haux : ∀ n ≤ K, (List.range n).flatMap f = L.take (n - 1) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, ih (Nat.le_of_succ_le hn),
          List.flatMap_singleton]
        dsimp [f]
        rw [dite_eq_left (Nat.lt_of_succ_le hn), linearGroupBuckets_def, ite_eq_left hlt]
        cases n with
        | zero => simp
        | succ m =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          rw [← List.take_add]
    simpa [List.take_of_length_le (by omega : L.length ≤ K - 1)] using haux K le_rfl
  · have haux : ∀ n ≤ K, (List.range n).flatMap f = L.take (groupOffset L.length K n) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, ih (Nat.le_of_succ_le hn),
          List.flatMap_singleton]
        dsimp [f]
        rw [dite_eq_left (Nat.lt_of_succ_le hn), linearGroupBuckets_def, ite_eq_right hlt,
          groupOffset_succ_fin ⟨n, hn⟩, ← List.take_add]
    simpa [groupOffset_self hK] using haux K le_rfl

theorem sum_linearGroupBuckets_length {α : Type*} {K : ℕ} (hK : 0 < K) (L : List α) :
    ∑ αi : Fin K, (linearGroupBuckets K L αi).length = L.length := by
  have hflat := congrArg List.length (flatMap_linearGroupBuckets hK L)
  rw [List.length_flatMap] at hflat
  have huniv : (List.finRange K).toFinset = (Finset.univ : Finset (Fin K)) := by
    ext αi; simp
  have hsum := List.sum_toFinset (fun αi : Fin K ↦ (linearGroupBuckets K L αi).length)
    (List.nodup_finRange K)
  rw [huniv] at hsum
  exact hsum.symm.trans hflat

theorem getElem_mem_linearGroupBuckets_of_ge {α : Type*} {K : ℕ} {L : List α}
    (hKL : K ≤ L.length) {p : Fin L.length} {αi : Fin K}
    (hlo : groupOffset L.length K αi.1 ≤ p.1)
    (hhi : p.1 < groupOffset L.length K (αi.1 + 1)) :
    L[p.1] ∈ linearGroupBuckets K L αi := by
  rw [linearGroupBuckets_def, ite_eq_right (not_lt.mpr hKL)]
  let sub := (L.drop (groupOffset L.length K αi.1)).take (groupSize L.length K αi)
  have hlen : p.1 - groupOffset L.length K αi.1 < groupSize L.length K αi := by
    rw [groupOffset_succ_fin] at hhi
    omega
  have hlen2 : p.1 - groupOffset L.length K αi.1 < sub.length := by
    dsimp [sub]
    rw [List.length_take, List.length_drop]
    omega
  have hget : sub[p.1 - groupOffset L.length K αi.1]'hlen2 = L[p.1] := by
    dsimp [sub]
    rw [List.getElem_take, List.getElem_drop]
    congr 1
    omega
  rw [← hget]
  exact List.getElem_mem hlen2

theorem mem_linearGroupBuckets_exists_pos_of_ge {α : Type*} {K : ℕ} {L : List α}
    (hKL : K ≤ L.length) {αi : Fin K} {y : α} (hy : y ∈ linearGroupBuckets K L αi) :
    ∃ p : Fin L.length, groupOffset L.length K αi.1 ≤ p.1 ∧
      p.1 < groupOffset L.length K (αi.1 + 1) ∧ L[p.1] = y := by
  rw [linearGroupBuckets_def, ite_eq_right (not_lt.mpr hKL)] at hy
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hy
  rw [List.length_take, List.length_drop] at hk
  have h1 : k < groupSize L.length K αi := Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
  have h2 : k < L.length - groupOffset L.length K αi.1 :=
    Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _)
  have hp : groupOffset L.length K αi.1 + k < L.length := by omega
  refine ⟨⟨groupOffset L.length K αi.1 + k, hp⟩, Nat.le_add_right _ _, ?_, ?_⟩
  · dsimp
    rw [groupOffset_succ_fin]
    omega
  · simpa [List.getElem_take, List.getElem_drop] using hget

theorem getElem_mem_linearGroupBuckets_bucketOfPos {α : Type*} {K : ℕ} (hK : 0 < K)
    (L : List α) (i : Fin L.length) :
    L[i.1] ∈ linearGroupBuckets K L (bucketOfPos L.length K hK i) := by
  by_cases hKL : K ≤ L.length
  · refine getElem_mem_linearGroupBuckets_of_ge hKL ?_ ?_
    · rw [bucketOfPos_of_le hK hKL]
      exact groupOffset_bucketPosNat_le hK hKL
    · rw [bucketOfPos_of_le hK hKL]
      exact lt_groupOffset_bucketPosNat_succ hK hKL
  · have hlt : L.length < K := not_le.mp hKL
    rw [linearGroupBuckets_def, ite_eq_left hlt, bucketOfPos_of_lt hK hlt]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have htake : (L.drop i.1).take 1 = [L[i.1]] := by
      rw [List.drop_eq_getElem_cons i.2, List.take_succ_cons, List.take_zero]
    rw [htake]
    exact List.mem_singleton_self _

theorem mem_iff_exists_mem_linearGroupBuckets {α : Type*} {K : ℕ} (hK : 0 < K) (L : List α)
    (x : α) :
    x ∈ L ↔ ∃ αi : Fin K, x ∈ linearGroupBuckets K L αi := by
  have hflat := flatMap_linearGroupBuckets hK L
  constructor
  · intro hx
    rw [← hflat, List.mem_flatMap] at hx
    obtain ⟨αi, _, hmem⟩ := hx
    exact ⟨αi, hmem⟩
  · rintro ⟨αi, hmem⟩
    rw [← hflat, List.mem_flatMap]
    exact ⟨αi, List.mem_finRange αi, hmem⟩

theorem linearGroupBuckets_pairwise_disjoint {α : Type*} {K : ℕ} (hK : 0 < K) {L : List α}
    (hnd : L.Nodup) {α₁ α₂ : Fin K} (hne : α₁ ≠ α₂) :
    List.Disjoint (linearGroupBuckets K L α₁) (linearGroupBuckets K L α₂) := by
  have hflat := flatMap_linearGroupBuckets hK L
  rw [← hflat] at hnd
  have hp := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hnd).2
  have hne' : α₁.1 ≠ α₂.1 := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hd := hp α₁.1 α₂.1 (by simp) (by simp) hlt
    simpa [List.getElem_finRange] using hd
  · have hd := hp α₂.1 α₁.1 (by simp) (by simp) hgt
    have hd' : List.Disjoint (linearGroupBuckets K L α₂) (linearGroupBuckets K L α₁) := by
      simpa [List.getElem_finRange] using hd
    exact hd'.symm

theorem linearGroupBuckets_nodup {α : Type*} {K : ℕ} (hK : 0 < K) {L : List α} (hnd : L.Nodup)
    (αi : Fin K) :
    (linearGroupBuckets K L αi).Nodup := by
  have hflat := flatMap_linearGroupBuckets hK L
  rw [← hflat] at hnd
  exact (List.nodup_flatMap.mp hnd).1 αi (List.mem_finRange αi)

theorem mem_linearGroupBuckets_getElem_iff {α : Type*} {K : ℕ} (hK : 0 < K) {L : List α}
    (hnd : L.Nodup) (i : Fin L.length) (αi : Fin K) :
    L[i.1] ∈ linearGroupBuckets K L αi ↔ αi = bucketOfPos L.length K hK i := by
  constructor
  · intro hmem
    by_contra hne
    exact linearGroupBuckets_pairwise_disjoint hK hnd hne hmem
      (getElem_mem_linearGroupBuckets_bucketOfPos hK L i)
  · rintro rfl
    exact getElem_mem_linearGroupBuckets_bucketOfPos hK L i

end BalancedPartition

section RoundedSizes

/-- Rounded-up size of `x` in the balanced `K`-grouping of `L`.
Returns `s x` if `K = 0`, `L.length < K`, or `x ∉ L`, and otherwise returns the maximum size in
`x`'s bucket. -/
noncomputable def roundUpSizeList {α : Type*} [DecidableEq α] (K : ℕ) (s : α → ℝ)
    (L : List α) (x : α) : ℝ :=
  if h : 0 < K ∧ K ≤ L.length ∧ x ∈ L then
    listMax s 0 (linearGroupBuckets K L
      (bucketOfPos L.length K h.1 ⟨L.idxOf x, List.idxOf_lt_length_of_mem h.2.2⟩))
  else s x

theorem roundUpSizeList_def {α : Type*} [DecidableEq α] (K : ℕ) (s : α → ℝ)
    (L : List α) (x : α) :
    roundUpSizeList K s L x =
      if h : 0 < K ∧ K ≤ L.length ∧ x ∈ L then
        listMax s 0 (linearGroupBuckets K L
          (bucketOfPos L.length K h.1 ⟨L.idxOf x, List.idxOf_lt_length_of_mem h.2.2⟩))
      else s x := by rfl

/-- Rounded-down size of `x` in the balanced `K`-grouping of `L`.
Returns `s x` if `K = 0`, `L.length < K`, or `x ∉ L`, and otherwise returns the minimum size in
`x`'s bucket. -/
noncomputable def roundDownSizeList {α : Type*} [DecidableEq α] (K : ℕ) (s : α → ℝ)
    (L : List α) (x : α) : ℝ :=
  if h : 0 < K ∧ K ≤ L.length ∧ x ∈ L then
    listMin s 0 (linearGroupBuckets K L
      (bucketOfPos L.length K h.1 ⟨L.idxOf x, List.idxOf_lt_length_of_mem h.2.2⟩))
  else s x

theorem roundDownSizeList_def {α : Type*} [DecidableEq α] (K : ℕ) (s : α → ℝ)
    (L : List α) (x : α) :
    roundDownSizeList K s L x =
      if h : 0 < K ∧ K ≤ L.length ∧ x ∈ L then
        listMin s 0 (linearGroupBuckets K L
          (bucketOfPos L.length K h.1 ⟨L.idxOf x, List.idxOf_lt_length_of_mem h.2.2⟩))
      else s x := by rfl

@[simp]
theorem roundUpSizeList_eq_self_of_lt {α : Type*} [DecidableEq α] {K : ℕ} (s : α → ℝ)
    {L : List α} (h : L.length < K) (x : α) :
    roundUpSizeList K s L x = s x := by
  rw [roundUpSizeList_def, dite_eq_right]
  intro ⟨_, hKL, _⟩
  omega

@[simp]
theorem roundDownSizeList_eq_self_of_lt {α : Type*} [DecidableEq α] {K : ℕ} (s : α → ℝ)
    {L : List α} (h : L.length < K) (x : α) :
    roundDownSizeList K s L x = s x := by
  rw [roundDownSizeList_def, dite_eq_right]
  intro ⟨_, hKL, _⟩
  omega

theorem roundUpSizeList_eq_self_of_not_mem {α : Type*} [DecidableEq α] (K : ℕ) (s : α → ℝ)
    {L : List α} {x : α} (hx : x ∉ L) :
    roundUpSizeList K s L x = s x := by
  rw [roundUpSizeList_def, dite_eq_right]
  intro ⟨_, _, hmem⟩
  exact hx hmem

theorem roundDownSizeList_eq_self_of_not_mem {α : Type*} [DecidableEq α] (K : ℕ) (s : α → ℝ)
    {L : List α} {x : α} (hx : x ∉ L) :
    roundDownSizeList K s L x = s x := by
  rw [roundDownSizeList_def, dite_eq_right]
  intro ⟨_, _, hmem⟩
  exact hx hmem

theorem le_roundUpSizeList {α : Type*} [DecidableEq α] (K : ℕ) (s : α → ℝ) (L : List α)
    (x : α) :
    s x ≤ roundUpSizeList K s L x := by
  rw [roundUpSizeList_def]
  split_ifs with h
  · have hx := getElem_mem_linearGroupBuckets_bucketOfPos h.1 L
      ⟨L.idxOf x, List.idxOf_lt_length_of_mem h.2.2⟩
    rw [List.getElem_idxOf] at hx
    exact le_listMax hx
  · exact le_rfl

theorem roundDownSizeList_le {α : Type*} [DecidableEq α] (K : ℕ) (s : α → ℝ) (L : List α)
    (x : α) :
    roundDownSizeList K s L x ≤ s x := by
  rw [roundDownSizeList_def]
  split_ifs with h
  · have hx := getElem_mem_linearGroupBuckets_bucketOfPos h.1 L
      ⟨L.idxOf x, List.idxOf_lt_length_of_mem h.2.2⟩
    rw [List.getElem_idxOf] at hx
    exact listMin_le hx
  · exact le_rfl

theorem exists_mem_eq_roundUpSizeList {α : Type*} [DecidableEq α] (K : ℕ) (s : α → ℝ)
    {L : List α} {x : α} (hx : x ∈ L) :
    ∃ y ∈ L, roundUpSizeList K s L x = s y := by
  rw [roundUpSizeList_def]
  split_ifs with h
  · set b := linearGroupBuckets K L
      (bucketOfPos L.length K h.1 ⟨L.idxOf x, List.idxOf_lt_length_of_mem h.2.2⟩)
    have hne : b ≠ [] := linearGroupBuckets_ne_nil h.1 h.2.1 _
    obtain ⟨y, hyb, hy⟩ := exists_eq_listMax s 0 hne
    have hyL : y ∈ L := (mem_iff_exists_mem_linearGroupBuckets h.1 L y).mpr ⟨_, hyb⟩
    exact ⟨y, hyL, hy⟩
  · exact ⟨x, hx, rfl⟩

theorem exists_mem_eq_roundDownSizeList {α : Type*} [DecidableEq α] (K : ℕ) (s : α → ℝ)
    {L : List α} {x : α} (hx : x ∈ L) :
    ∃ y ∈ L, roundDownSizeList K s L x = s y := by
  rw [roundDownSizeList_def]
  split_ifs with h
  · set b := linearGroupBuckets K L
      (bucketOfPos L.length K h.1 ⟨L.idxOf x, List.idxOf_lt_length_of_mem h.2.2⟩)
    have hne : b ≠ [] := linearGroupBuckets_ne_nil h.1 h.2.1 _
    obtain ⟨y, hyb, hy⟩ := exists_eq_listMin s 0 hne
    have hyL : y ∈ L := (mem_iff_exists_mem_linearGroupBuckets h.1 L y).mpr ⟨_, hyb⟩
    exact ⟨y, hyL, hy⟩
  · exact ⟨x, hx, rfl⟩

theorem roundUpSizeList_sub_le {α : Type*} [DecidableEq α] (K : ℕ) {s : α → ℝ} {L : List α}
    {x : α} (hx : x ∈ L) {d : ℝ} (hd : ∀ a ∈ L, ∀ b ∈ L, s a - s b ≤ d) :
    roundUpSizeList K s L x - s x ≤ d := by
  obtain ⟨y, hy, hy_eq⟩ := exists_mem_eq_roundUpSizeList K s hx
  rw [hy_eq]
  exact hd y hy x hx

theorem sub_roundDownSizeList_le {α : Type*} [DecidableEq α] (K : ℕ) {s : α → ℝ} {L : List α}
    {x : α} (hx : x ∈ L) {d : ℝ} (hd : ∀ a ∈ L, ∀ b ∈ L, s a - s b ≤ d) :
    s x - roundDownSizeList K s L x ≤ d := by
  obtain ⟨y, hy, hy_eq⟩ := exists_mem_eq_roundDownSizeList K s hx
  rw [hy_eq]
  exact hd x hx y hy

theorem card_image_roundUpSizeList_le {α : Type*} [DecidableEq α] {K : ℕ} (hK : 0 < K)
    (s : α → ℝ) (L : List α) :
    (L.toFinset.image (roundUpSizeList K s L)).card ≤ K := by
  by_cases hKL : K ≤ L.length
  · have hsub : L.toFinset.image (roundUpSizeList K s L) ⊆
        Finset.univ.image (fun αi : Fin K ↦ listMax s 0 (linearGroupBuckets K L αi)) := by
      intro r hr
      rw [Finset.mem_image] at hr ⊢
      obtain ⟨x, hx, rfl⟩ := hr
      rw [List.mem_toFinset] at hx
      refine ⟨bucketOfPos L.length K hK ⟨L.idxOf x, List.idxOf_lt_length_of_mem hx⟩,
        Finset.mem_univ _, ?_⟩
      rw [roundUpSizeList_def, dite_eq_left ⟨hK, hKL, hx⟩]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · have hlt : L.length < K := not_le.mp hKL
    exact Finset.card_image_le.trans (L.toFinset_card_le.trans hlt.le)

theorem card_image_roundDownSizeList_le {α : Type*} [DecidableEq α] {K : ℕ} (hK : 0 < K)
    (s : α → ℝ) (L : List α) :
    (L.toFinset.image (roundDownSizeList K s L)).card ≤ K := by
  by_cases hKL : K ≤ L.length
  · have hsub : L.toFinset.image (roundDownSizeList K s L) ⊆
        Finset.univ.image (fun αi : Fin K ↦ listMin s 0 (linearGroupBuckets K L αi)) := by
      intro r hr
      rw [Finset.mem_image] at hr ⊢
      obtain ⟨x, hx, rfl⟩ := hr
      rw [List.mem_toFinset] at hx
      refine ⟨bucketOfPos L.length K hK ⟨L.idxOf x, List.idxOf_lt_length_of_mem hx⟩,
        Finset.mem_univ _, ?_⟩
      rw [roundDownSizeList_def, dite_eq_left ⟨hK, hKL, hx⟩]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · have hlt : L.length < K := not_le.mp hKL
    exact Finset.card_image_le.trans (L.toFinset_card_le.trans hlt.le)

theorem card_image_roundUpSizeList_le_min {α : Type*} [DecidableEq α] {K : ℕ} (hK : 0 < K)
    (s : α → ℝ) (L : List α) :
    (L.toFinset.image (roundUpSizeList K s L)).card ≤ min L.length K :=
  le_min (Finset.card_image_le.trans L.toFinset_card_le) (card_image_roundUpSizeList_le hK s L)

theorem card_image_roundDownSizeList_le_min {α : Type*} [DecidableEq α] {K : ℕ} (hK : 0 < K)
    (s : α → ℝ) (L : List α) :
    (L.toFinset.image (roundDownSizeList K s L)).card ≤ min L.length K :=
  le_min (Finset.card_image_le.trans L.toFinset_card_le) (card_image_roundDownSizeList_le hK s L)

/-- Class-indexed rounded-up size of `x`: rounds within class `i` when `cls x = some i`, and
leaves `s x` unchanged when `cls x = none`. -/
noncomputable def roundUpGrouped {α ι : Type*} [DecidableEq α] (K : ℕ) (s : α → ℝ)
    (L : ι → List α) (cls : α → Option ι) (x : α) : ℝ :=
  match cls x with
  | none => s x
  | some i => roundUpSizeList K s (L i) x

theorem roundUpGrouped_def {α ι : Type*} [DecidableEq α] (K : ℕ) (s : α → ℝ)
    (L : ι → List α) (cls : α → Option ι) (x : α) :
    roundUpGrouped K s L cls x =
      match cls x with
      | none => s x
      | some i => roundUpSizeList K s (L i) x := by rfl

/-- Class-indexed rounded-down size of `x`: rounds within class `i` when `cls x = some i`, and
leaves `s x` unchanged when `cls x = none`. -/
noncomputable def roundDownGrouped {α ι : Type*} [DecidableEq α] (K : ℕ) (s : α → ℝ)
    (L : ι → List α) (cls : α → Option ι) (x : α) : ℝ :=
  match cls x with
  | none => s x
  | some i => roundDownSizeList K s (L i) x

theorem roundDownGrouped_def {α ι : Type*} [DecidableEq α] (K : ℕ) (s : α → ℝ)
    (L : ι → List α) (cls : α → Option ι) (x : α) :
    roundDownGrouped K s L cls x =
      match cls x with
      | none => s x
      | some i => roundDownSizeList K s (L i) x := by rfl

theorem le_roundUpGrouped {α ι : Type*} [DecidableEq α] (K : ℕ) (s : α → ℝ)
    (L : ι → List α) (cls : α → Option ι) (x : α) :
    s x ≤ roundUpGrouped K s L cls x := by
  rw [roundUpGrouped_def]
  cases cls x with
  | none => exact le_rfl
  | some i => exact le_roundUpSizeList K s (L i) x

theorem roundDownGrouped_le {α ι : Type*} [DecidableEq α] (K : ℕ) (s : α → ℝ)
    (L : ι → List α) (cls : α → Option ι) (x : α) :
    roundDownGrouped K s L cls x ≤ s x := by
  rw [roundDownGrouped_def]
  cases cls x with
  | none => exact le_rfl
  | some i => exact roundDownSizeList_le K s (L i) x

theorem card_image_roundUpGrouped_le {α ι : Type*} [DecidableEq α]
    {K : ℕ} (hK : 0 < K) (s : α → ℝ) (L : ι → List α) (cls : α → Option ι)
    (I : Finset ι) (U : Finset α)
    (hcov : ∀ x ∈ U, ∃ i ∈ I, cls x = some i ∧ x ∈ L i) :
    (U.image (roundUpGrouped K s L cls)).card ≤ I.card * K := by
  classical
  have hsub : U.image (roundUpGrouped K s L cls) ⊆
      I.biUnion (fun i ↦ (L i).toFinset.image (roundUpSizeList K s (L i))) := by
    intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨x, hxU, rfl⟩ := hr
    obtain ⟨i, hiI, hcls, hxL⟩ := hcov x hxU
    rw [Finset.mem_biUnion]
    refine ⟨i, hiI, Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hxL, ?_⟩⟩
    rw [roundUpGrouped_def, hcls]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ i ∈ I, ((L i).toFinset.image (roundUpSizeList K s (L i))).card
      ≤ ∑ _i ∈ I, K := Finset.sum_le_sum fun i _ ↦ card_image_roundUpSizeList_le hK s (L i)
    _ = I.card * K := by simp

theorem card_image_roundDownGrouped_le {α ι : Type*} [DecidableEq α]
    {K : ℕ} (hK : 0 < K) (s : α → ℝ) (L : ι → List α) (cls : α → Option ι)
    (I : Finset ι) (U : Finset α)
    (hcov : ∀ x ∈ U, ∃ i ∈ I, cls x = some i ∧ x ∈ L i) :
    (U.image (roundDownGrouped K s L cls)).card ≤ I.card * K := by
  classical
  have hsub : U.image (roundDownGrouped K s L cls) ⊆
      I.biUnion (fun i ↦ (L i).toFinset.image (roundDownSizeList K s (L i))) := by
    intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨x, hxU, rfl⟩ := hr
    obtain ⟨i, hiI, hcls, hxL⟩ := hcov x hxU
    rw [Finset.mem_biUnion]
    refine ⟨i, hiI, Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hxL, ?_⟩⟩
    rw [roundDownGrouped_def, hcls]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ i ∈ I, ((L i).toFinset.image (roundDownSizeList K s (L i))).card
      ≤ ∑ _i ∈ I, K := Finset.sum_le_sum fun i _ ↦ card_image_roundDownSizeList_le hK s (L i)
    _ = I.card * K := by simp

end RoundedSizes

section SublistShiftReplacement

/-- Any `List.Sublist L₁ L₂` induces a strictly increasing index embedding
`Fin L₁.length → Fin L₂.length` preserving element access. -/
theorem sublist_exists_strictMono_getElem {α : Type*} {L₁ L₂ : List α} (hsub : L₁.Sublist L₂) :
    ∃ φ : Fin L₁.length → Fin L₂.length,
      StrictMono φ ∧ ∀ k : Fin L₁.length, L₁[k.1] = L₂[(φ k).1] := by
  induction hsub with
  | slnil =>
    refine ⟨fun k ↦ Fin.elim0 k, fun a ↦ Fin.elim0 a, fun k ↦ Fin.elim0 k⟩
  | @cons l₁ l₂ a _ ih =>
    obtain ⟨φ, hmono, hget⟩ := ih
    refine ⟨fun k ↦ (φ k).succ, fun i j hij ↦ Fin.succ_lt_succ_iff.mpr (hmono hij),
      fun k ↦ hget k⟩
  | @cons_cons l₁ l₂ a _ ih =>
    obtain ⟨φ, hmono, hget⟩ := ih
    refine ⟨Fin.cases 0 (fun k ↦ (φ k).succ), ?_, ?_⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j' => exact Fin.succ_pos _
      | succ i' =>
        induction j using Fin.cases with
        | zero => exact absurd hij (Nat.not_lt_zero _)
        | succ j' =>
          simpa using Fin.succ_lt_succ_iff.mpr (hmono (Fin.succ_lt_succ_iff.mp hij))
    · intro k
      induction k using Fin.cases with
      | zero => rfl
      | succ k' => simpa using hget k'

theorem strictMono_fin_add_le {m n : ℕ} {φ : Fin m → Fin n} (hmono : StrictMono φ)
    {j i : Fin m} {d : ℕ} (hji : j.1 + d ≤ i.1) :
    (φ j).1 + d ≤ (φ i).1 := by
  induction d generalizing i with
  | zero =>
    have hle : j ≤ i := Fin.le_def.mpr (by simpa using hji)
    exact Fin.le_def.mp (hmono.monotone hle)
  | succ d ih =>
    have hi_pos : 0 < i.1 := by omega
    let i' : Fin m := ⟨i.1 - 1, by omega⟩
    have hi'_lt : i' < i := Fin.lt_def.mpr (by simp [i']; omega)
    have hji' : j.1 + d ≤ i'.1 := by simp [i']; omega
    have h1 := ih hji'
    have h2 : (φ i').1 < (φ i).1 := hmono hi'_lt
    omega

theorem sublist_bucket_pos_lt_of_add_groupSize_le {α : Type*} [DecidableEq α] {K : ℕ}
    (hK : 0 < K) {L L_sub : List α} (hnd : L.Nodup) (hKL : K ≤ L.length)
    (hsub : L_sub.Sublist L) {j i : Fin L_sub.length}
    (hji : j.1 + groupSize L.length K ⟨0, hK⟩ ≤ i.1) :
    let hj : L.idxOf L_sub[j.1] < L.length :=
      List.idxOf_lt_length_of_mem (hsub.subset (List.getElem_mem j.2))
    let hi : L.idxOf L_sub[i.1] < L.length :=
      List.idxOf_lt_length_of_mem (hsub.subset (List.getElem_mem i.2))
    L[L.idxOf L_sub[j.1]]'hj = L_sub[j.1] ∧ L[L.idxOf L_sub[i.1]]'hi = L_sub[i.1] ∧
      (∀ z ∈ linearGroupBuckets K L (bucketOfPos L.length K hK ⟨L.idxOf L_sub[j.1], hj⟩),
        ∃ p : Fin L.length, p.1 < L.idxOf L_sub[i.1] ∧ L[p.1] = z) ∧
      (∀ w ∈ linearGroupBuckets K L (bucketOfPos L.length K hK ⟨L.idxOf L_sub[i.1], hi⟩),
        ∃ q : Fin L.length, L.idxOf L_sub[j.1] < q.1 ∧ L[q.1] = w) := by
  intro hj hi
  obtain ⟨φ, hmono, hget⟩ := sublist_exists_strictMono_getElem hsub
  have hφ := strictMono_fin_add_le hmono hji
  have hj_idx : L.idxOf L_sub[j.1] = (φ j).1 := by
    rw [hget j]; exact List.Nodup.idxOf_getElem hnd (φ j).1 (φ j).2
  have hi_idx : L.idxOf L_sub[i.1] = (φ i).1 := by
    rw [hget i]; exact List.Nodup.idxOf_getElem hnd (φ i).1 (φ i).2
  have hlt := bucketOfPos_lt_of_add_groupSize_le hK hKL hφ
  have hbj : bucketOfPos L.length K hK ⟨L.idxOf L_sub[j.1], hj⟩ =
      bucketOfPos L.length K hK (φ j) := congrArg _ (Fin.ext hj_idx)
  have hbi : bucketOfPos L.length K hK ⟨L.idxOf L_sub[i.1], hi⟩ =
      bucketOfPos L.length K hK (φ i) := congrArg _ (Fin.ext hi_idx)
  refine ⟨List.getElem_idxOf hj, List.getElem_idxOf hi, ?_, ?_⟩
  · intro z hz
    rw [hbj] at hz
    obtain ⟨p, _, hp_hi, rfl⟩ := mem_linearGroupBuckets_exists_pos_of_ge hKL hz
    have hoff_le : groupOffset L.length K ((bucketOfPos L.length K hK (φ j)).1 + 1) ≤
        groupOffset L.length K (bucketOfPos L.length K hK (φ i)).1 := groupOffset_mono hlt
    have hi_ge : groupOffset L.length K (bucketOfPos L.length K hK (φ i)).1 ≤ (φ i).1 := by
      rw [bucketOfPos_of_le hK hKL]
      exact groupOffset_bucketPosNat_le hK hKL
    exact ⟨p, by rw [hi_idx]; exact lt_of_lt_of_le hp_hi (hoff_le.trans hi_ge), rfl⟩
  · intro w hw
    rw [hbi] at hw
    obtain ⟨q, hq_lo, _, rfl⟩ := mem_linearGroupBuckets_exists_pos_of_ge hKL hw
    have hoff_le : groupOffset L.length K ((bucketOfPos L.length K hK (φ j)).1 + 1) ≤
        groupOffset L.length K (bucketOfPos L.length K hK (φ i)).1 := groupOffset_mono hlt
    have hj_lt : (φ j).1 < groupOffset L.length K ((bucketOfPos L.length K hK (φ j)).1 + 1) := by
      rw [bucketOfPos_of_le hK hKL]
      exact lt_groupOffset_bucketPosNat_succ hK hKL
    exact ⟨q, by rw [hj_idx]; exact lt_of_lt_of_le hj_lt (hoff_le.trans hq_lo), rfl⟩

/-- On a non-increasing list `L`, for any sublist `L_sub` and indices `j, i` with
`j + groupSize L.length K 0 ≤ i`, the rounded-up size of `L_sub[i]` is at most `s (L_sub[j])`. -/
theorem roundUpSizeList_le_of_sublist_antitone {α : Type*} [DecidableEq α] {K : ℕ} (hK : 0 < K)
    (s : α → ℝ) {L L_sub : List α} (hnd : L.Nodup) (hKL : K ≤ L.length)
    (hanti : L.Pairwise (fun a b ↦ s b ≤ s a)) (hsub : L_sub.Sublist L)
    {j i : Fin L_sub.length} (hji : j.1 + groupSize L.length K ⟨0, hK⟩ ≤ i.1) :
    roundUpSizeList K s L L_sub[i.1] ≤ s L_sub[j.1] := by
  obtain ⟨hj_eq, _, _, hw_all⟩ :=
    sublist_bucket_pos_lt_of_add_groupSize_le hK hnd hKL hsub hji
  have hi_mem : L_sub[i.1] ∈ L := hsub.subset (List.getElem_mem i.2)
  rw [roundUpSizeList_def, dite_eq_left ⟨hK, hKL, hi_mem⟩]
  refine listMax_le (linearGroupBuckets_ne_nil hK hKL _) fun w hw ↦ ?_
  obtain ⟨q, hj_lt_q, rfl⟩ := hw_all w hw
  rw [← hj_eq]
  exact (List.pairwise_iff_getElem.mp hanti) _ q.1 _ q.2 hj_lt_q

/-- On a non-increasing list `L`, for any sublist `L_sub` and indices `j, i` with
`j + groupSize L.length K 0 ≤ i`, `s (L_sub[i])` is at most the rounded-down size of
`L_sub[j]`. -/
theorem le_roundDownSizeList_of_sublist_antitone {α : Type*} [DecidableEq α] {K : ℕ} (hK : 0 < K)
    (s : α → ℝ) {L L_sub : List α} (hnd : L.Nodup) (hKL : K ≤ L.length)
    (hanti : L.Pairwise (fun a b ↦ s b ≤ s a)) (hsub : L_sub.Sublist L)
    {j i : Fin L_sub.length} (hji : j.1 + groupSize L.length K ⟨0, hK⟩ ≤ i.1) :
    s L_sub[i.1] ≤ roundDownSizeList K s L L_sub[j.1] := by
  obtain ⟨_, hi_eq, hz_all, _⟩ :=
    sublist_bucket_pos_lt_of_add_groupSize_le hK hnd hKL hsub hji
  have hj_mem : L_sub[j.1] ∈ L := hsub.subset (List.getElem_mem j.2)
  rw [roundDownSizeList_def, dite_eq_left ⟨hK, hKL, hj_mem⟩]
  refine le_listMin (linearGroupBuckets_ne_nil hK hKL _) fun z hz ↦ ?_
  obtain ⟨p, hp_lt_i, rfl⟩ := hz_all z hz
  rw [← hi_eq]
  exact (List.pairwise_iff_getElem.mp hanti) p.1 _ p.2 _ hp_lt_i

/-- On a non-decreasing list `L`, for any sublist `L_sub` and indices `j, i` with
`j + groupSize L.length K 0 ≤ i`, the rounded-up size of `L_sub[j]` is at most `s (L_sub[i])`. -/
theorem roundUpSizeList_le_of_sublist_monotone {α : Type*} [DecidableEq α] {K : ℕ} (hK : 0 < K)
    (s : α → ℝ) {L L_sub : List α} (hnd : L.Nodup) (hKL : K ≤ L.length)
    (hmonoL : L.Pairwise (fun a b ↦ s a ≤ s b)) (hsub : L_sub.Sublist L)
    {j i : Fin L_sub.length} (hji : j.1 + groupSize L.length K ⟨0, hK⟩ ≤ i.1) :
    roundUpSizeList K s L L_sub[j.1] ≤ s L_sub[i.1] := by
  obtain ⟨_, hi_eq, hz_all, _⟩ :=
    sublist_bucket_pos_lt_of_add_groupSize_le hK hnd hKL hsub hji
  have hj_mem : L_sub[j.1] ∈ L := hsub.subset (List.getElem_mem j.2)
  rw [roundUpSizeList_def, dite_eq_left ⟨hK, hKL, hj_mem⟩]
  refine listMax_le (linearGroupBuckets_ne_nil hK hKL _) fun z hz ↦ ?_
  obtain ⟨p, hp_lt_i, rfl⟩ := hz_all z hz
  rw [← hi_eq]
  exact (List.pairwise_iff_getElem.mp hmonoL) p.1 _ p.2 _ hp_lt_i

/-- On a non-decreasing list `L`, for any sublist `L_sub` and indices `j, i` with
`j + groupSize L.length K 0 ≤ i`, `s (L_sub[j])` is at most the rounded-down size of
`L_sub[i]`. -/
theorem le_roundDownSizeList_of_sublist_monotone {α : Type*} [DecidableEq α] {K : ℕ} (hK : 0 < K)
    (s : α → ℝ) {L L_sub : List α} (hnd : L.Nodup) (hKL : K ≤ L.length)
    (hmonoL : L.Pairwise (fun a b ↦ s a ≤ s b)) (hsub : L_sub.Sublist L)
    {j i : Fin L_sub.length} (hji : j.1 + groupSize L.length K ⟨0, hK⟩ ≤ i.1) :
    s L_sub[j.1] ≤ roundDownSizeList K s L L_sub[i.1] := by
  obtain ⟨hj_eq, _, _, hw_all⟩ :=
    sublist_bucket_pos_lt_of_add_groupSize_le hK hnd hKL hsub hji
  have hi_mem : L_sub[i.1] ∈ L := hsub.subset (List.getElem_mem i.2)
  rw [roundDownSizeList_def, dite_eq_left ⟨hK, hKL, hi_mem⟩]
  refine le_listMin (linearGroupBuckets_ne_nil hK hKL _) fun w hw ↦ ?_
  obtain ⟨q, hj_lt_q, rfl⟩ := hw_all w hw
  rw [← hj_eq]
  exact (List.pairwise_iff_getElem.mp hmonoL) _ q.1 _ q.2 hj_lt_q

/-- Shift item `y ∈ L_sub` left by `G` positions in `L_sub` (returning `none` for the first
`min G L_sub.length` items or items not in `L_sub`). -/
def shiftLeftItem {α : Type*} [DecidableEq α] (L_sub : List α) (G : ℕ) (y : α) : Option α :=
  if hy : y ∈ L_sub then
    if _ : G ≤ L_sub.idxOf y then
      some (L_sub[L_sub.idxOf y - G]'(by
        have := List.idxOf_lt_length_of_mem hy; omega))
    else none
  else none

theorem shiftLeftItem_def {α : Type*} [DecidableEq α] (L_sub : List α) (G : ℕ) (y : α) :
    shiftLeftItem L_sub G y =
      if hy : y ∈ L_sub then
        if _ : G ≤ L_sub.idxOf y then
          some (L_sub[L_sub.idxOf y - G]'(by
            have := List.idxOf_lt_length_of_mem hy; omega))
        else none
      else none := by rfl

/-- Shift item `x ∈ L_sub` right by `G` positions in `L_sub` (returning `none` for the last
`min G L_sub.length` items or items not in `L_sub`). -/
def shiftRightItem {α : Type*} [DecidableEq α] (L_sub : List α) (G : ℕ) (x : α) : Option α :=
  if _ : x ∈ L_sub then
    if hG : L_sub.idxOf x + G < L_sub.length then
      some (L_sub[L_sub.idxOf x + G]'hG)
    else none
  else none

theorem shiftRightItem_def {α : Type*} [DecidableEq α] (L_sub : List α) (G : ℕ) (x : α) :
    shiftRightItem L_sub G x =
      if _ : x ∈ L_sub then
        if hG : L_sub.idxOf x + G < L_sub.length then
          some (L_sub[L_sub.idxOf x + G]'hG)
        else none
      else none := by rfl

theorem shiftLeftItem_eq_some_iff {α : Type*} [DecidableEq α] {L_sub : List α} (hnd : L_sub.Nodup)
    (G : ℕ) (y x : α) :
    shiftLeftItem L_sub G y = some x ↔
      ∃ j i : Fin L_sub.length, L_sub[j.1] = x ∧ L_sub[i.1] = y ∧ j.1 + G = i.1 := by
  constructor
  · intro h
    rw [shiftLeftItem_def] at h
    by_cases hy : y ∈ L_sub
    · rw [dite_eq_left hy] at h
      by_cases hG : G ≤ L_sub.idxOf y
      · rw [dite_eq_left hG, Option.some.injEq] at h
        have hi : L_sub.idxOf y < L_sub.length := List.idxOf_lt_length_of_mem hy
        refine ⟨⟨L_sub.idxOf y - G, by omega⟩, ⟨L_sub.idxOf y, hi⟩, h,
          List.getElem_idxOf hi, ?_⟩
        dsimp
        omega
      · rw [dite_eq_right hG] at h
        cases h
    · rw [dite_eq_right hy] at h
      cases h
  · rintro ⟨j, i, rfl, rfl, hji⟩
    have hi_idx : L_sub.idxOf L_sub[i.1] = i.1 := List.Nodup.idxOf_getElem hnd i.1 i.2
    rw [shiftLeftItem_def, dite_eq_left (List.getElem_mem i.2), dite_eq_left (by omega)]
    congr 2
    simp only [hi_idx]
    omega

theorem shiftRightItem_eq_some_iff {α : Type*} [DecidableEq α] {L_sub : List α}
    (hnd : L_sub.Nodup) (G : ℕ) (x y : α) :
    shiftRightItem L_sub G x = some y ↔
      ∃ j i : Fin L_sub.length, L_sub[j.1] = x ∧ L_sub[i.1] = y ∧ j.1 + G = i.1 := by
  constructor
  · intro h
    rw [shiftRightItem_def] at h
    by_cases hx : x ∈ L_sub
    · rw [dite_eq_left hx] at h
      by_cases hG : L_sub.idxOf x + G < L_sub.length
      · rw [dite_eq_left hG, Option.some.injEq] at h
        have hj : L_sub.idxOf x < L_sub.length := List.idxOf_lt_length_of_mem hx
        exact ⟨⟨L_sub.idxOf x, hj⟩, ⟨L_sub.idxOf x + G, hG⟩, List.getElem_idxOf hj, h, rfl⟩
      · rw [dite_eq_right hG] at h
        cases h
    · rw [dite_eq_right hx] at h
      cases h
  · rintro ⟨j, i, rfl, rfl, hji⟩
    have hj_idx : L_sub.idxOf L_sub[j.1] = j.1 := List.Nodup.idxOf_getElem hnd j.1 j.2
    rw [shiftRightItem_def, dite_eq_left (List.getElem_mem j.2), dite_eq_left (by omega)]
    congr 2
    simp only [hj_idx]
    omega

theorem shiftLeftItem_eq_some_iff_shiftRightItem {α : Type*} [DecidableEq α] {L_sub : List α}
    (hnd : L_sub.Nodup) (G : ℕ) (x y : α) :
    shiftLeftItem L_sub G y = some x ↔ shiftRightItem L_sub G x = some y :=
  (shiftLeftItem_eq_some_iff hnd G y x).trans (shiftRightItem_eq_some_iff hnd G x y).symm

theorem shiftLeftItem_inj {α : Type*} [DecidableEq α] {L_sub : List α} (hnd : L_sub.Nodup)
    (G : ℕ) {y₁ y₂ x : α} (h₁ : shiftLeftItem L_sub G y₁ = some x)
    (h₂ : shiftLeftItem L_sub G y₂ = some x) :
    y₁ = y₂ := by
  rw [shiftLeftItem_eq_some_iff_shiftRightItem hnd] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

theorem shiftRightItem_inj {α : Type*} [DecidableEq α] {L_sub : List α} (hnd : L_sub.Nodup)
    (G : ℕ) {x₁ x₂ y : α} (h₁ : shiftRightItem L_sub G x₁ = some y)
    (h₂ : shiftRightItem L_sub G x₂ = some y) :
    x₁ = x₂ := by
  rw [← shiftLeftItem_eq_some_iff_shiftRightItem hnd] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

theorem card_filter_shiftLeftItem_none_le {α : Type*} [DecidableEq α] (L_sub : List α) (G : ℕ) :
    (L_sub.toFinset.filter (fun y ↦ shiftLeftItem L_sub G y = none)).card ≤ G := by
  have hsub : L_sub.toFinset.filter (fun y ↦ shiftLeftItem L_sub G y = none) ⊆
      (L_sub.take G).toFinset := by
    intro y hy
    rw [Finset.mem_filter, List.mem_toFinset] at hy
    rw [List.mem_toFinset]
    have hlt : L_sub.idxOf y < G := by
      by_contra hge
      rw [not_lt] at hge
      have hne : shiftLeftItem L_sub G y ≠ none := by
        rw [shiftLeftItem_def, dite_eq_left hy.1, dite_eq_left hge]
        simp
      exact hne hy.2
    have hidx : L_sub.idxOf y < L_sub.length := List.idxOf_lt_length_of_mem hy.1
    have htake_len : L_sub.idxOf y < (L_sub.take G).length := by
      rw [List.length_take]
      exact lt_min hlt hidx
    have hget : (L_sub.take G)[L_sub.idxOf y]'htake_len = y := by
      rw [List.getElem_take, List.getElem_idxOf]
    rw [← hget]
    exact List.getElem_mem htake_len
  refine (Finset.card_le_card hsub).trans (L_sub.take G).toFinset_card_le |>.trans ?_
  rw [List.length_take]
  exact Nat.min_le_left _ _

theorem card_filter_shiftRightItem_none_le {α : Type*} [DecidableEq α] (L_sub : List α)
    (G : ℕ) :
    (L_sub.toFinset.filter (fun x ↦ shiftRightItem L_sub G x = none)).card ≤ G := by
  have hsub : L_sub.toFinset.filter (fun x ↦ shiftRightItem L_sub G x = none) ⊆
      (L_sub.drop (L_sub.length - G)).toFinset := by
    intro x hx
    rw [Finset.mem_filter, List.mem_toFinset] at hx
    rw [List.mem_toFinset]
    have hidx : L_sub.idxOf x < L_sub.length := List.idxOf_lt_length_of_mem hx.1
    have hge : L_sub.length ≤ L_sub.idxOf x + G := by
      by_contra hlt
      rw [not_le] at hlt
      have hne : shiftRightItem L_sub G x ≠ none := by
        rw [shiftRightItem_def, dite_eq_left hx.1, dite_eq_left hlt]
        simp
      exact hne hx.2
    have hdrop_len : L_sub.idxOf x - (L_sub.length - G) <
        (L_sub.drop (L_sub.length - G)).length := by
      rw [List.length_drop]
      omega
    have hget : (L_sub.drop (L_sub.length - G))[L_sub.idxOf x - (L_sub.length - G)]'hdrop_len =
        x := by
      rw [List.getElem_drop]
      have hsum : L_sub.length - G + (L_sub.idxOf x - (L_sub.length - G)) = L_sub.idxOf x := by
        omega
      simp only [hsum]
      exact List.getElem_idxOf hidx
    rw [← hget]
    exact List.getElem_mem hdrop_len
  refine (Finset.card_le_card hsub).trans
    ((L_sub.drop (L_sub.length - G)).toFinset_card_le.trans ?_)
  rw [List.length_drop]
  omega

theorem roundUpSizeList_le_of_shiftLeftItem_antitone {α : Type*} [DecidableEq α] {K : ℕ}
    (hK : 0 < K) (s : α → ℝ) {L L_sub : List α} (hnd : L.Nodup) (hKL : K ≤ L.length)
    (hanti : L.Pairwise (fun a b ↦ s b ≤ s a)) (hsub : L_sub.Sublist L) {G : ℕ}
    (hG : groupSize L.length K ⟨0, hK⟩ ≤ G) {y x : α}
    (hshift : shiftLeftItem L_sub G y = some x) :
    roundUpSizeList K s L y ≤ s x := by
  obtain ⟨j, i, rfl, rfl, hji⟩ := (shiftLeftItem_eq_some_iff (hnd.sublist hsub) G y x).mp hshift
  exact roundUpSizeList_le_of_sublist_antitone hK s hnd hKL hanti hsub (by omega)

theorem le_roundDownSizeList_of_shiftLeftItem_antitone {α : Type*} [DecidableEq α] {K : ℕ}
    (hK : 0 < K) (s : α → ℝ) {L L_sub : List α} (hnd : L.Nodup) (hKL : K ≤ L.length)
    (hanti : L.Pairwise (fun a b ↦ s b ≤ s a)) (hsub : L_sub.Sublist L) {G : ℕ}
    (hG : groupSize L.length K ⟨0, hK⟩ ≤ G) {y x : α}
    (hshift : shiftLeftItem L_sub G y = some x) :
    s y ≤ roundDownSizeList K s L x := by
  obtain ⟨j, i, rfl, rfl, hji⟩ := (shiftLeftItem_eq_some_iff (hnd.sublist hsub) G y x).mp hshift
  exact le_roundDownSizeList_of_sublist_antitone hK s hnd hKL hanti hsub (by omega)

theorem roundUpSizeList_le_of_shiftRightItem_antitone {α : Type*} [DecidableEq α] {K : ℕ}
    (hK : 0 < K) (s : α → ℝ) {L L_sub : List α} (hnd : L.Nodup) (hKL : K ≤ L.length)
    (hanti : L.Pairwise (fun a b ↦ s b ≤ s a)) (hsub : L_sub.Sublist L) {G : ℕ}
    (hG : groupSize L.length K ⟨0, hK⟩ ≤ G) {x y : α}
    (hshift : shiftRightItem L_sub G x = some y) :
    roundUpSizeList K s L y ≤ s x :=
  roundUpSizeList_le_of_shiftLeftItem_antitone hK s hnd hKL hanti hsub hG
    ((shiftLeftItem_eq_some_iff_shiftRightItem (hnd.sublist hsub) G x y).mpr hshift)

theorem le_roundDownSizeList_of_shiftRightItem_antitone {α : Type*} [DecidableEq α] {K : ℕ}
    (hK : 0 < K) (s : α → ℝ) {L L_sub : List α} (hnd : L.Nodup) (hKL : K ≤ L.length)
    (hanti : L.Pairwise (fun a b ↦ s b ≤ s a)) (hsub : L_sub.Sublist L) {G : ℕ}
    (hG : groupSize L.length K ⟨0, hK⟩ ≤ G) {x y : α}
    (hshift : shiftRightItem L_sub G x = some y) :
    s y ≤ roundDownSizeList K s L x :=
  le_roundDownSizeList_of_shiftLeftItem_antitone hK s hnd hKL hanti hsub hG
    ((shiftLeftItem_eq_some_iff_shiftRightItem (hnd.sublist hsub) G x y).mpr hshift)

theorem roundUpSizeList_le_of_shiftLeftItem_monotone {α : Type*} [DecidableEq α] {K : ℕ}
    (hK : 0 < K) (s : α → ℝ) {L L_sub : List α} (hnd : L.Nodup) (hKL : K ≤ L.length)
    (hmono : L.Pairwise (fun a b ↦ s a ≤ s b)) (hsub : L_sub.Sublist L) {G : ℕ}
    (hG : groupSize L.length K ⟨0, hK⟩ ≤ G) {y x : α}
    (hshift : shiftLeftItem L_sub G y = some x) :
    roundUpSizeList K s L x ≤ s y := by
  obtain ⟨j, i, rfl, rfl, hji⟩ := (shiftLeftItem_eq_some_iff (hnd.sublist hsub) G y x).mp hshift
  exact roundUpSizeList_le_of_sublist_monotone hK s hnd hKL hmono hsub (by omega)

theorem le_roundDownSizeList_of_shiftLeftItem_monotone {α : Type*} [DecidableEq α] {K : ℕ}
    (hK : 0 < K) (s : α → ℝ) {L L_sub : List α} (hnd : L.Nodup) (hKL : K ≤ L.length)
    (hmono : L.Pairwise (fun a b ↦ s a ≤ s b)) (hsub : L_sub.Sublist L) {G : ℕ}
    (hG : groupSize L.length K ⟨0, hK⟩ ≤ G) {y x : α}
    (hshift : shiftLeftItem L_sub G y = some x) :
    s x ≤ roundDownSizeList K s L y := by
  obtain ⟨j, i, rfl, rfl, hji⟩ := (shiftLeftItem_eq_some_iff (hnd.sublist hsub) G y x).mp hshift
  exact le_roundDownSizeList_of_sublist_monotone hK s hnd hKL hmono hsub (by omega)

end SublistShiftReplacement

section AFPTASGroupCount

/-- Exact integer bucket count `K = (1/ε)^2 * (1/δ)` for AFPTAS linear grouping when `1/ε` and
`1/δ` are positive integers `invEps` and `k`. -/
def linearGroupCount (invEps k : ℕ) : ℕ :=
  invEps ^ 2 * k

theorem linearGroupCount_def (invEps k : ℕ) :
    linearGroupCount invEps k = invEps ^ 2 * k := by rfl

theorem linearGroupCount_pos {invEps k : ℕ} (he : 0 < invEps) (hk : 0 < k) :
    0 < linearGroupCount invEps k := by
  rw [linearGroupCount_def]
  exact Nat.mul_pos (Nat.pow_pos he) hk

theorem linearGroupCount_eq_inv_eps_sq_delta {invEps k : ℕ} (he : 0 < invEps) (hk : 0 < k) :
    (linearGroupCount invEps k : ℝ) =
      1 / ((1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ))) := by
  have he' : (invEps : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [linearGroupCount_def]
  push_cast
  field_simp

theorem hugeClassCount_mul_linearGroupCount_le {invEps k : ℕ} (hk : 1 ≤ k) :
    hugeClassCount k * linearGroupCount invEps k ≤ k ^ 3 * linearGroupCount invEps k := by
  refine Nat.mul_le_mul_right _ ?_
  rw [hugeClassCount_def]
  have h1 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
  have h2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by omega)
  omega

theorem hugeClassCount_add_one_mul_linearGroupCount_le {invEps k : ℕ} (hk : 2 ≤ k) :
    (hugeClassCount k + 1) * linearGroupCount invEps k ≤ k ^ 3 * linearGroupCount invEps k := by
  refine Nat.mul_le_mul_right _ ?_
  rw [hugeClassCount_def]
  have h1 : 2 ≤ k ^ 2 := by
    calc 2 ≤ 2 ^ 2 := by norm_num
      _ ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
  have h2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem groupSize_zero_le_two_mul_eps_sq_delta {invEps k m : ℕ} (he : 0 < invEps) (hk : 0 < k)
    (hm : linearGroupCount invEps k ≤ m) :
    (groupSize m (linearGroupCount invEps k) ⟨0, linearGroupCount_pos he hk⟩ : ℝ) ≤
      2 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (m : ℝ) := by
  have hKpos := linearGroupCount_pos he hk
  have h1 := groupSize_zero_cast_le hKpos hm
  have he' : (invEps : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  calc (groupSize m (linearGroupCount invEps k) ⟨0, hKpos⟩ : ℝ)
      ≤ 2 * (m : ℝ) / (linearGroupCount invEps k : ℝ) := h1
    _ = 2 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (m : ℝ) := by
        rw [linearGroupCount_def]; push_cast; field_simp

theorem groupSize_zero_le_ceil_two_mul_eps_sq_delta {invEps k m : ℕ} (he : 0 < invEps)
    (hk : 0 < k) (hm : linearGroupCount invEps k ≤ m) :
    groupSize m (linearGroupCount invEps k) ⟨0, linearGroupCount_pos he hk⟩ ≤
      Nat.ceil (2 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (m : ℝ)) := by
  rw [← Nat.cast_le (α := ℝ)]
  exact (groupSize_zero_le_two_mul_eps_sq_delta he hk hm).trans (Nat.le_ceil _)

theorem ceil_two_mul_eps_sq_delta_le_three_mul {invEps k m : ℕ} (he : 0 < invEps) (hk : 0 < k)
    (hm : linearGroupCount invEps k ≤ m) :
    (Nat.ceil (2 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (m : ℝ)) : ℝ) ≤
      3 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (m : ℝ) := by
  have he_pos : (0 : ℝ) < invEps := by exact_mod_cast he
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hm_ge : (invEps : ℝ) ^ 2 * (k : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (linearGroupCount_def invEps k ▸ hm)
  have hnonneg : 0 ≤ 2 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (m : ℝ) := by positivity
  have hceil : (Nat.ceil (2 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (m : ℝ)) : ℝ) <
      2 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (m : ℝ) + 1 := Nat.ceil_lt_add_one hnonneg
  have hone : (1 : ℝ) ≤ (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (m : ℝ) := by
    rw [show (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (m : ℝ) =
        (m : ℝ) / ((invEps : ℝ) ^ 2 * (k : ℝ)) by ring]
    exact (one_le_div (by positivity)).mpr hm_ge
  linarith

theorem linearGroupBuckets_zero_length_le_two_mul_eps_sq_delta {α : Type*} {invEps k : ℕ}
    (he : 0 < invEps) (hk : 0 < k) (L : List α) :
    ((linearGroupBuckets (linearGroupCount invEps k) L
        ⟨0, linearGroupCount_pos he hk⟩).length : ℝ) ≤
      2 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (L.length : ℝ) := by
  have hKpos := linearGroupCount_pos he hk
  have h1 := linearGroupBuckets_zero_length_cast_le hKpos L
  have he' : (invEps : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  calc ((linearGroupBuckets (linearGroupCount invEps k) L ⟨0, hKpos⟩).length : ℝ)
      ≤ 2 * (L.length : ℝ) / (linearGroupCount invEps k : ℝ) := h1
    _ = 2 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (L.length : ℝ) := by
        rw [linearGroupCount_def]; push_cast; field_simp

private lemma mul_sum_real {ι : Type*} (c : ℝ) (I : Finset ι) (f : ι → ℝ) :
    c * ∑ i ∈ I, f i = ∑ i ∈ I, c * f i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, mul_add, ih]

private lemma sum_three_mul_eps_sq_delta_le {ι : Type*} {invEps k : ℕ} (he : 12 ≤ invEps)
    (I : Finset ι) (v : ι → ℕ) {opt : ℝ} (hopt0 : 0 ≤ opt)
    (hopt : (1 / (k : ℝ)) / 4 * (∑ ψ ∈ I, (v ψ : ℝ)) ≤ opt) :
    ∑ ψ ∈ I, 3 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (v ψ : ℝ) ≤
      (1 / (invEps : ℝ)) * opt := by
  have he_r : (12 : ℝ) ≤ invEps := by exact_mod_cast he
  have hsum : ∑ ψ ∈ I, 3 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (v ψ : ℝ) =
      12 * (1 / (invEps : ℝ)) ^ 2 * ((1 / (k : ℝ)) / 4 * ∑ ψ ∈ I, (v ψ : ℝ)) := by
    rw [mul_sum_real ((1 / (k : ℝ)) / 4) I, mul_sum_real (12 * (1 / (invEps : ℝ)) ^ 2) I]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    ring
  have heps_le : 12 * (1 / (invEps : ℝ)) ^ 2 ≤ 1 / (invEps : ℝ) := by
    have h1 : 1 / (invEps : ℝ) ≤ 1 / 12 := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      exact he_r
    nlinarith [show (0 : ℝ) ≤ 1 / (invEps : ℝ) by positivity]
  calc ∑ ψ ∈ I, 3 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (v ψ : ℝ)
      = 12 * (1 / (invEps : ℝ)) ^ 2 * ((1 / (k : ℝ)) / 4 * ∑ ψ ∈ I, (v ψ : ℝ)) := hsum
    _ ≤ 12 * (1 / (invEps : ℝ)) ^ 2 * opt := mul_le_mul_of_nonneg_left hopt (by positivity)
    _ ≤ (1 / (invEps : ℝ)) * opt := mul_le_mul_of_nonneg_right heps_le hopt0

theorem sum_groupSize_zero_le_eps_mul {ι : Type*} {invEps k : ℕ} (he : 12 ≤ invEps) (hk : 0 < k)
    (I : Finset ι) (v : ι → ℕ) {opt : ℝ} (hopt0 : 0 ≤ opt)
    (hopt : (1 / (k : ℝ)) / 4 * (∑ ψ ∈ I, (v ψ : ℝ)) ≤ opt) :
    ∑ ψ ∈ I, (if linearGroupCount invEps k ≤ v ψ then
        (groupSize (v ψ) (linearGroupCount invEps k)
          ⟨0, linearGroupCount_pos (by omega) hk⟩ : ℝ)
      else 0) ≤ (1 / (invEps : ℝ)) * opt := by
  have he_pos : (0 : ℕ) < invEps := by omega
  have hterm : ∑ ψ ∈ I, (if linearGroupCount invEps k ≤ v ψ then
        (groupSize (v ψ) (linearGroupCount invEps k)
          ⟨0, linearGroupCount_pos he_pos hk⟩ : ℝ)
      else 0) ≤ ∑ ψ ∈ I, 3 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (v ψ : ℝ) := by
    refine Finset.sum_le_sum fun ψ _ ↦ ?_
    split_ifs with hm
    · exact (groupSize_zero_le_two_mul_eps_sq_delta he_pos hk hm).trans (by
        have hnn : 0 ≤ (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (v ψ : ℝ) := by positivity
        linarith)
    · positivity
  exact hterm.trans (sum_three_mul_eps_sq_delta_le he I v hopt0 hopt)

theorem sum_ceil_two_mul_eps_sq_delta_le_eps_mul {ι : Type*} {invEps k : ℕ} (he : 12 ≤ invEps)
    (hk : 0 < k) (I : Finset ι) (v : ι → ℕ) {opt : ℝ} (hopt0 : 0 ≤ opt)
    (hopt : (1 / (k : ℝ)) / 4 * (∑ ψ ∈ I, (v ψ : ℝ)) ≤ opt) :
    ∑ ψ ∈ I, (if linearGroupCount invEps k ≤ v ψ then
        (Nat.ceil (2 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (v ψ : ℝ)) : ℝ)
      else 0) ≤ (1 / (invEps : ℝ)) * opt := by
  have he_pos : (0 : ℕ) < invEps := by omega
  have hterm : ∑ ψ ∈ I, (if linearGroupCount invEps k ≤ v ψ then
        (Nat.ceil (2 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (v ψ : ℝ)) : ℝ)
      else 0) ≤ ∑ ψ ∈ I, 3 * (1 / (invEps : ℝ)) ^ 2 * (1 / (k : ℝ)) * (v ψ : ℝ) := by
    refine Finset.sum_le_sum fun ψ _ ↦ ?_
    split_ifs with hm
    · exact ceil_two_mul_eps_sq_delta_le_three_mul he_pos hk hm
    · positivity
  exact hterm.trans (sum_three_mul_eps_sq_delta_le he I v hopt0 hopt)

end AFPTASGroupCount

end Papers.arxiv_2202_10904
