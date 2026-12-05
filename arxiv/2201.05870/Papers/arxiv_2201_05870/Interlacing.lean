module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Meleşteu, Mihai N. Pascu, Nicolae R.
   Pascu, "Convex ordering of P\'{o}lya random variables and monotonicity of the error estimate
   of Bernstein-Stancu operators", arXiv:2201.05870, https://arxiv.org/abs/2201.05870. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Diana Meleşteu, Mihai N. Pascu, and
Nicolae R. Pascu, "Convex ordering of Pólya random variables and monotonicity of the error
estimate of Bernstein-Stancu operators", arXiv:2201.05870 (v1),
https://arxiv.org/abs/2201.05870. Original paper copyright (c) 2022 Diana Meleşteu,
Mihai N. Pascu, and Nicolae R. Pascu, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Interlacing Partition and Rational-Sum Inequality for Pólya Monotonicity

This module formalizes the Beatty-type interlacing partition of `{1, ..., n - 1}` and the
resulting strict rational-sum inequality from Section 3 of Diana Meleşteu, Mihai N. Pascu, and
Nicolae R. Pascu, *Convex ordering of Pólya random variables and monotonicity of the error
estimate of Bernstein-Stancu operators* (`main.tex`,
`arXiv:2201.05870v1`), proved under standard Lean axioms.

For `x ∈ (0, 1)`, `n ≥ 3`, and `1 ≤ k ≤ n - 2`, the initial sequences `n'_i = ⌈i / x⌉₊ - 1`
(`1 ≤ i ≤ k`) and `m'_i = ⌊i / (1 - x)⌋₊` (`1 ≤ i ≤ n - k - 1`) are strictly increasing and have
disjoint images because the half-open intervals `(j, j + 1]` and `[j, j + 1)` cannot simultaneously
contain `i / x` and `l / (1 - x)` without forcing `j < i + l < j + 1`. Compressing any overflow
values exceeding `n - 1` bijectively into the unused elements of `{1, ..., n - 1}` produces a
disjoint partition satisfying `n_i ≤ i / x` and `m_i ≤ i / (1 - x)`. Applying the strict
monotonicity of `u ↦ u / (1 + u * c)` on `[1, (n - 1) / min x (1 - x)]` then yields the strict
rational-sum inequality for all `n ≥ 2`, `k ≤ n - 1`, and `c > -min x (1 - x) / (n - 1)`.

## Main declarations

- `Papers.arxiv_2201_05870.exists_interlacing_partition`: existence of injective sequences
  `ns, ms` partitioning `Finset.Icc 1 (n - 1)` into images of `Finset.Icc 1 k` and
  `Finset.Icc 1 (n - k - 1)` with `(ns i : ℝ) ≤ i / x` and `(ms i : ℝ) ≤ i / (1 - x)`.
- `Papers.arxiv_2201_05870.exists_interlacing_finset_partition`: bundled `Finset` partition
  formulation of `Papers.arxiv_2201_05870.exists_interlacing_partition` with explicit
  cardinalities `k` and `n - k - 1` and `Set.BijOn` witnesses.
- `Papers.arxiv_2201_05870.sum_div_polya_step_gt`: strict rational-sum inequality
  `∑ i < n, i / (1 + i * c) < ∑ i < k + 1, i / (x + i * c) + ∑ i < n - k, i / (1 - x + i * c)`
  for `0 < x < 1`, `2 ≤ n`, `k ≤ n - 1`, and `-min x (1 - x) / (n - 1) < c`.
- `Papers.arxiv_2201_05870.exists_interlacing_partition_four_two`: concrete non-vacuity check
  for both the interlacing partition and the strict rational-sum bound at `n = 4`, `k = 2`,
  `x = 2 / 5`, and `c = -1 / 10`.
- `Papers.arxiv_2201_05870.not_exists_interlacing_partition_of_one_lt`: sharpness of `x < 1` in
  `Papers.arxiv_2201_05870.exists_interlacing_partition`, showing no valid partition exists when
  `1 < x`.
- `Papers.arxiv_2201_05870.not_sum_div_polya_step_gt_counterexample`: sharpness of the
  replacement-bound hypothesis `-min x (1 - x) / (n - 1) < c` in
  `Papers.arxiv_2201_05870.sum_div_polya_step_gt` at `n = 2`, `k = 1`, `x = 2 / 5`, and
  `c = -1 / 2` with all denominators nonzero.

## Source correspondence

- `main.tex`: formalized as
  `Papers.arxiv_2201_05870.exists_interlacing_partition` and
  `Papers.arxiv_2201_05870.exists_interlacing_finset_partition`.
- `main.tex`: formalized as
  `Papers.arxiv_2201_05870.sum_div_polya_step_gt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_05870

/-! ### Beatty-type raw sequences and disjointness -/

private noncomputable def rawLeft (x : ℝ) (i : ℕ) : ℕ :=
  ⌈(i : ℝ) / x⌉₊ - 1

private noncomputable def rawRight (x : ℝ) (i : ℕ) : ℕ :=
  ⌊(i : ℝ) / (1 - x)⌋₊

private lemma one_lt_div_of_one_le {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {i : ℕ} (hi : 1 ≤ i) :
    1 < (i : ℝ) / y := by
  have hi_real : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  rw [lt_div_iff₀ hy0]
  linarith

private lemma one_le_rawLeft {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ rawLeft x i := by
  have hgt : 1 < (i : ℝ) / x := one_lt_div_of_one_le hx0 hx1 hi
  have hceil : 1 < ⌈(i : ℝ) / x⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hgt)
  dsimp [rawLeft]
  omega

private lemma rawLeft_lt_div {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {i : ℕ} (hi : 1 ≤ i) :
    (rawLeft x i : ℝ) < (i : ℝ) / x := by
  have hgt : 1 < (i : ℝ) / x := one_lt_div_of_one_le hx0 hx1 hi
  have hceil : 1 < ⌈(i : ℝ) / x⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hgt)
  have hsub : rawLeft x i < ⌈(i : ℝ) / x⌉₊ := by
    dsimp [rawLeft]
    omega
  exact Nat.lt_ceil.mp hsub

private lemma div_le_rawLeft_add_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {i : ℕ} (hi : 1 ≤ i) :
    (i : ℝ) / x ≤ (rawLeft x i : ℝ) + 1 := by
  have hgt : 1 < (i : ℝ) / x := one_lt_div_of_one_le hx0 hx1 hi
  have hceil : 1 < ⌈(i : ℝ) / x⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hgt)
  have hle : (i : ℝ) / x ≤ (⌈(i : ℝ) / x⌉₊ : ℝ) := Nat.le_ceil ((i : ℝ) / x)
  have heq : ⌈(i : ℝ) / x⌉₊ = rawLeft x i + 1 := by
    dsimp [rawLeft]
    omega
  rw [heq, Nat.cast_add, Nat.cast_one] at hle
  exact hle

private lemma one_le_rawRight {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ rawRight x i := by
  have hgt : 1 < (i : ℝ) / (1 - x) :=
    one_lt_div_of_one_le (sub_pos.mpr hx1) (sub_lt_self 1 hx0) hi
  exact Nat.le_floor (by linarith)

private lemma rawRight_le_div {x : ℝ} (hx1 : x < 1) (i : ℕ) :
    (rawRight x i : ℝ) ≤ (i : ℝ) / (1 - x) := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  exact Nat.floor_le (by positivity)

private lemma div_lt_rawRight_add_one (x : ℝ) (i : ℕ) :
    (i : ℝ) / (1 - x) < (rawRight x i : ℝ) + 1 :=
  Nat.lt_floor_add_one ((i : ℝ) / (1 - x))

private lemma rawLeft_lt_rawLeft {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {i₁ i₂ : ℕ}
    (hi₁ : 1 ≤ i₁) (hlt : i₁ < i₂) : rawLeft x i₁ < rawLeft x i₂ := by
  have hi₂ : 1 ≤ i₂ := by omega
  have h1 : (rawLeft x i₁ : ℝ) < (i₁ : ℝ) / x := rawLeft_lt_div hx0 hx1 hi₁
  have h2 : (i₂ : ℝ) / x ≤ (rawLeft x i₂ : ℝ) + 1 := div_le_rawLeft_add_one hx0 hx1 hi₂
  have hd : 1 ≤ i₂ - i₁ := by omega
  have hdiff : 1 < ((i₂ - i₁ : ℕ) : ℝ) / x := one_lt_div_of_one_le hx0 hx1 hd
  rw [Nat.cast_sub (le_of_lt hlt), sub_div] at hdiff
  have hcast : (rawLeft x i₁ : ℝ) < (rawLeft x i₂ : ℝ) := by linarith
  exact_mod_cast hcast

private lemma injOn_rawLeft {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (k : ℕ) :
    Set.InjOn (rawLeft x) (Set.Icc 1 k) := by
  intro a ha b hb hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd hab (ne_of_lt (rawLeft_lt_rawLeft hx0 hx1 ha.1 hlt))
  · rfl
  · exact absurd hab.symm (ne_of_lt (rawLeft_lt_rawLeft hx0 hx1 hb.1 hgt))

private lemma rawRight_lt_rawRight {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {i₁ i₂ : ℕ}
    (hlt : i₁ < i₂) : rawRight x i₁ < rawRight x i₂ := by
  have h1 : (rawRight x i₁ : ℝ) ≤ (i₁ : ℝ) / (1 - x) := rawRight_le_div hx1 i₁
  have h2 : (i₂ : ℝ) / (1 - x) < (rawRight x i₂ : ℝ) + 1 := div_lt_rawRight_add_one x i₂
  have hd : 1 ≤ i₂ - i₁ := by omega
  have hdiff : 1 < ((i₂ - i₁ : ℕ) : ℝ) / (1 - x) :=
    one_lt_div_of_one_le (sub_pos.mpr hx1) (sub_lt_self 1 hx0) hd
  rw [Nat.cast_sub (le_of_lt hlt), sub_div] at hdiff
  have hcast : (rawRight x i₁ : ℝ) < (rawRight x i₂ : ℝ) := by linarith
  exact_mod_cast hcast

private lemma injOn_rawRight {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (m : ℕ) :
    Set.InjOn (rawRight x) (Set.Icc 1 m) := by
  intro a _ b _ hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd hab (ne_of_lt (rawRight_lt_rawRight hx0 hx1 hlt))
  · rfl
  · exact absurd hab.symm (ne_of_lt (rawRight_lt_rawRight hx0 hx1 hgt))

private lemma rawLeft_ne_rawRight {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {i l : ℕ}
    (hi : 1 ≤ i) : rawLeft x i ≠ rawRight x l := by
  intro heq
  set j := rawLeft x i
  have hy0 : 0 < 1 - x := sub_pos.mpr hx1
  have hL1 : (j : ℝ) * x < (i : ℝ) := (lt_div_iff₀ hx0).mp (rawLeft_lt_div hx0 hx1 hi)
  have hL2 : (i : ℝ) ≤ ((j : ℝ) + 1) * x :=
    (div_le_iff₀ hx0).mp (div_le_rawLeft_add_one hx0 hx1 hi)
  have hR1 : (j : ℝ) * (1 - x) ≤ (l : ℝ) := by
    have hle := rawRight_le_div hx1 l
    rw [← heq] at hle
    exact (le_div_iff₀ hy0).mp hle
  have hR2 : (l : ℝ) < ((j : ℝ) + 1) * (1 - x) := by
    have hlt := div_lt_rawRight_add_one x l
    rw [← heq] at hlt
    exact (div_lt_iff₀ hy0).mp hlt
  have hid1 : (j : ℝ) * x + (j : ℝ) * (1 - x) = (j : ℝ) := by ring
  have hid2 : ((j : ℝ) + 1) * x + ((j : ℝ) + 1) * (1 - x) = (j : ℝ) + 1 := by ring
  have hlow_real : (j : ℝ) < ((i + l : ℕ) : ℝ) := by
    push_cast
    linarith
  have hhigh_real : ((i + l : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hlow : j < i + l := by exact_mod_cast hlow_real
  have hhigh : i + l < j + 1 := by exact_mod_cast hhigh_real
  omega

/-! ### Overflow compression into `{1, ..., m}` -/

private lemma exists_le_bijOn_Icc {N : Finset ℕ} {m : ℕ}
    (hcard : N.card = m) (hpos : ∀ u ∈ N, 1 ≤ u) :
    ∃ g : ℕ → ℕ,
      Set.InjOn g (N : Set ℕ) ∧
      N.image g = Finset.Icc 1 m ∧
      ∀ u ∈ N, g u ≤ u := by
  classical
  let T := Finset.Icc 1 m
  have hT_card : T.card = m := by simp [T]
  have hNT : (N \ T).card + (N ∩ T).card = N.card := Finset.card_sdiff_add_card_inter N T
  have hTN : (T \ N).card + (T ∩ N).card = T.card := Finset.card_sdiff_add_card_inter T N
  rw [Finset.inter_comm] at hTN
  have hcard_sdiff : (N \ T).card = (T \ N).card := by omega
  let e : ↑(N \ T) ≃ ↑(T \ N) := Fintype.equivOfCardEq (by simpa using hcard_sdiff)
  let g : ℕ → ℕ := fun u ↦ if hu : u ∈ N \ T then (e ⟨u, hu⟩ : ℕ) else u
  have hg_pos : ∀ {u : ℕ} (hu : u ∈ N \ T), g u = (e ⟨u, hu⟩ : ℕ) :=
    fun hu ↦ dite_eq_left_of_eq_true (eq_true hu)
  have hg_neg : ∀ {u : ℕ} (hu : u ∉ N \ T), g u = u :=
    fun hu ↦ dite_eq_right_of_eq_false (eq_false hu)
  have hg_maps : ∀ u ∈ N, g u ∈ T := by
    intro u huN
    by_cases hu : u ∈ N \ T
    · rw [hg_pos hu]
      exact (Finset.mem_sdiff.mp (e ⟨u, hu⟩).prop).1
    · rw [hg_neg hu]
      by_contra huT
      exact hu (Finset.mem_sdiff.mpr ⟨huN, huT⟩)
  have hg_inj : Set.InjOn g (N : Set ℕ) := by
    intro u₁ hu₁N u₂ hu₂N heq
    rw [Finset.mem_coe] at hu₁N hu₂N
    by_cases hu₁ : u₁ ∈ N \ T <;> by_cases hu₂ : u₂ ∈ N \ T
    · rw [hg_pos hu₁, hg_pos hu₂] at heq
      have hsub : e ⟨u₁, hu₁⟩ = e ⟨u₂, hu₂⟩ := Subtype.ext heq
      exact congrArg Subtype.val (e.injective hsub)
    · rw [hg_pos hu₁, hg_neg hu₂] at heq
      have hnotN : (e ⟨u₁, hu₁⟩ : ℕ) ∉ N := (Finset.mem_sdiff.mp (e ⟨u₁, hu₁⟩).prop).2
      rw [heq] at hnotN
      exact absurd hu₂N hnotN
    · rw [hg_neg hu₁, hg_pos hu₂] at heq
      have hnotN : (e ⟨u₂, hu₂⟩ : ℕ) ∉ N := (Finset.mem_sdiff.mp (e ⟨u₂, hu₂⟩).prop).2
      rw [← heq] at hnotN
      exact absurd hu₁N hnotN
    · rwa [hg_neg hu₁, hg_neg hu₂] at heq
  have hg_img : N.image g = T := by
    apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hg_maps)
    rw [Finset.card_image_of_injOn hg_inj, hcard, hT_card]
  have hg_le : ∀ u ∈ N, g u ≤ u := by
    intro u huN
    by_cases hu : u ∈ N \ T
    · rw [hg_pos hu]
      have hle_m : (e ⟨u, hu⟩ : ℕ) ≤ m :=
        (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (e ⟨u, hu⟩).prop).1).2
      have hnotT : u ∉ T := (Finset.mem_sdiff.mp hu).2
      have hu_ge1 : 1 ≤ u := hpos u huN
      have hm_lt_u : m < u := by
        simp only [T, Finset.mem_Icc, not_and] at hnotT
        have hnot_le := hnotT hu_ge1
        omega
      omega
    · rw [hg_neg hu]
  exact ⟨g, hg_inj, hg_img, hg_le⟩

/-! ### Main interlacing partition theorems -/

/-- For any `x ∈ (0, 1)`, `n ≥ 3`, and `1 ≤ k ≤ n - 2`, there exist sequences `ns` and `ms`
that are injective on `{1, ..., k}` and `{1, ..., n - k - 1}` respectively, whose images form a
disjoint partition of `{1, ..., n - 1}`, and which satisfy `ns i ≤ i / x` on `{1, ..., k}` and
`ms i ≤ i / (1 - x)` on `{1, ..., n - k - 1}`. -/
theorem exists_interlacing_partition {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) :
    ∃ (ns ms : ℕ → ℕ),
      Set.InjOn ns (Set.Icc 1 k) ∧
      Set.InjOn ms (Set.Icc 1 (n - k - 1)) ∧
      Disjoint ((Finset.Icc 1 k).image ns) ((Finset.Icc 1 (n - k - 1)).image ms) ∧
      (Finset.Icc 1 k).image ns ∪ (Finset.Icc 1 (n - k - 1)).image ms =
        Finset.Icc 1 (n - 1) ∧
      (∀ i ∈ Finset.Icc 1 k, (ns i : ℝ) ≤ (i : ℝ) / x) ∧
      (∀ i ∈ Finset.Icc 1 (n - k - 1), (ms i : ℝ) ≤ (i : ℝ) / (1 - x)) := by
  let Ik := Finset.Icc 1 k
  let Im := Finset.Icc 1 (n - k - 1)
  let A' := Ik.image (rawLeft x)
  let B' := Im.image (rawRight x)
  let N := A' ∪ B'
  have hL_inj : Set.InjOn (rawLeft x) (Ik : Set ℕ) := by
    simpa [Ik] using injOn_rawLeft hx0 hx1 k
  have hR_inj : Set.InjOn (rawRight x) (Im : Set ℕ) := by
    simpa [Im] using injOn_rawRight hx0 hx1 (n - k - 1)
  have hdisj' : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro u huA huB
    rcases Finset.mem_image.mp huA with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp huB with ⟨l, _, h_eq⟩
    exact rawLeft_ne_rawRight hx0 hx1 (Finset.mem_Icc.mp hi).1 h_eq.symm
  have hcard_N : N.card = n - 1 := by
    rw [Finset.card_union_of_disjoint hdisj', Finset.card_image_of_injOn hL_inj,
      Finset.card_image_of_injOn hR_inj]
    simp only [Ik, Im, Nat.card_Icc]
    omega
  have hpos_N : ∀ u ∈ N, 1 ≤ u := by
    intro u hu
    rcases Finset.mem_union.mp hu with huA | huB
    · rcases Finset.mem_image.mp huA with ⟨i, hi, rfl⟩
      exact one_le_rawLeft hx0 hx1 (Finset.mem_Icc.mp hi).1
    · rcases Finset.mem_image.mp huB with ⟨l, hl, rfl⟩
      exact one_le_rawRight hx0 hx1 (Finset.mem_Icc.mp hl).1
  obtain ⟨g, hg_inj, hg_img, hg_le⟩ := exists_le_bijOn_Icc hcard_N hpos_N
  refine ⟨g ∘ rawLeft x, g ∘ rawRight x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hmaps : Set.MapsTo (rawLeft x) (Set.Icc 1 k) (N : Set ℕ) := by
      intro i hi
      have hi' : i ∈ Ik := by simpa [Ik] using hi
      exact Finset.mem_coe.mpr (Finset.mem_union_left B' (Finset.mem_image_of_mem _ hi'))
    exact hg_inj.comp (injOn_rawLeft hx0 hx1 k) hmaps
  · have hmaps : Set.MapsTo (rawRight x) (Set.Icc 1 (n - k - 1)) (N : Set ℕ) := by
      intro l hl
      have hl' : l ∈ Im := by simpa [Im] using hl
      exact Finset.mem_coe.mpr (Finset.mem_union_right A' (Finset.mem_image_of_mem _ hl'))
    exact hg_inj.comp (injOn_rawRight hx0 hx1 (n - k - 1)) hmaps
  · rw [← Finset.image_image, ← Finset.image_image]
    rw [Finset.disjoint_left]
    intro v hvA hvB
    rcases Finset.mem_image.mp hvA with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hvB with ⟨u₂, hu₂, hv_eq⟩
    have hu₁N : u₁ ∈ (N : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_union_left B' hu₁)
    have hu₂N : u₂ ∈ (N : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_union_right A' hu₂)
    have hu_eq : u₁ = u₂ := hg_inj hu₁N hu₂N hv_eq.symm
    subst hu_eq
    exact Finset.disjoint_left.mp hdisj' hu₁ hu₂
  · rw [← Finset.image_image, ← Finset.image_image, ← Finset.image_union]
    exact hg_img
  · intro i hi
    have hmem : rawLeft x i ∈ N :=
      Finset.mem_union_left B' (Finset.mem_image_of_mem _ hi)
    have hle_nat : (g ∘ rawLeft x) i ≤ rawLeft x i := hg_le (rawLeft x i) hmem
    have hle_real : ((g ∘ rawLeft x) i : ℝ) ≤ (rawLeft x i : ℝ) := by exact_mod_cast hle_nat
    have hlt_div : (rawLeft x i : ℝ) < (i : ℝ) / x :=
      rawLeft_lt_div hx0 hx1 (Finset.mem_Icc.mp hi).1
    linarith
  · intro l hl
    have hmem : rawRight x l ∈ N :=
      Finset.mem_union_right A' (Finset.mem_image_of_mem _ hl)
    have hle_nat : (g ∘ rawRight x) l ≤ rawRight x l := hg_le (rawRight x l) hmem
    have hle_real : ((g ∘ rawRight x) l : ℝ) ≤ (rawRight x l : ℝ) := by exact_mod_cast hle_nat
    have hle_div : (rawRight x l : ℝ) ≤ (l : ℝ) / (1 - x) := rawRight_le_div hx1 l
    linarith

/-- Bundled `Finset` partition formulation of
`Papers.arxiv_2201_05870.exists_interlacing_partition`: for `x ∈ (0, 1)`, `n ≥ 3`, and
`1 ≤ k ≤ n - 2`, `{1, ..., n - 1}` splits into disjoint finite sets `A` of cardinality `k` and
`B` of cardinality `n - k - 1` admitting bijections `ns` from `{1, ..., k}` onto `A` and `ms`
from `{1, ..., n - k - 1}` onto `B` with `ns i ≤ i / x` and `ms i ≤ i / (1 - x)`. -/
theorem exists_interlacing_finset_partition {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) :
    ∃ A B : Finset ℕ,
      Disjoint A B ∧ A ∪ B = Finset.Icc 1 (n - 1) ∧
      A.card = k ∧ B.card = n - k - 1 ∧
      (∃ ns : ℕ → ℕ, Set.BijOn ns (Set.Icc 1 k) (A : Set ℕ) ∧
        ∀ i ∈ Finset.Icc 1 k, (ns i : ℝ) ≤ (i : ℝ) / x) ∧
      (∃ ms : ℕ → ℕ, Set.BijOn ms (Set.Icc 1 (n - k - 1)) (B : Set ℕ) ∧
        ∀ i ∈ Finset.Icc 1 (n - k - 1), (ms i : ℝ) ≤ (i : ℝ) / (1 - x)) := by
  obtain ⟨ns, ms, hns_inj, hms_inj, hdisj, hunion, hns_le, hms_le⟩ :=
    exists_interlacing_partition hx0 hx1 hn hk1 hkn
  refine ⟨(Finset.Icc 1 k).image ns, (Finset.Icc 1 (n - k - 1)).image ms,
    hdisj, hunion, ?_, ?_, ⟨ns, ?_, hns_le⟩, ⟨ms, ?_, hms_le⟩⟩
  · have hinj : Set.InjOn ns (Finset.Icc 1 k : Set ℕ) := by simpa using hns_inj
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  · have hinj : Set.InjOn ms (Finset.Icc 1 (n - k - 1) : Set ℕ) := by simpa using hms_inj
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  · rw [Finset.coe_image, Finset.coe_Icc]
    exact hns_inj.bijOn_image
  · rw [Finset.coe_image, Finset.coe_Icc]
    exact hms_inj.bijOn_image

/-! ### Strict rational-sum inequality -/

private lemma sum_range_eq_sum_Icc_of_zero {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℝ} (hf0 : f 0 = 0) :
    ∑ i ∈ Finset.range m, f i = ∑ i ∈ Finset.Icc 1 (m - 1), f i := by
  have hset : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
    ext u
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp), hf0, zero_add]

private lemma one_add_mul_pos_of_le_div_min {x c u : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {n : ℕ} (hn : 2 ≤ n) (hc : -min x (1 - x) / ((n : ℝ) - 1) < c)
    (hu0 : 0 ≤ u) (hu : u ≤ ((n : ℝ) - 1) / min x (1 - x)) :
    0 < 1 + u * c := by
  have hm_pos : 0 < min x (1 - x) := lt_min hx0 (sub_pos.mpr hx1)
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hc_mul : -min x (1 - x) < c * ((n : ℝ) - 1) := (div_lt_iff₀ hn1_pos).mp hc
  rcases le_or_gt 0 c with hc0 | hc_neg
  · have huc : 0 ≤ u * c := mul_nonneg hu0 hc0
    linarith
  · have hU : (((n : ℝ) - 1) / min x (1 - x)) * c ≤ u * c :=
      mul_le_mul_of_nonpos_right hu (le_of_lt hc_neg)
    have hU_pos : 0 < 1 + (((n : ℝ) - 1) / min x (1 - x)) * c := by
      have hnum : 0 < min x (1 - x) + ((n : ℝ) - 1) * c := by linarith
      have heq : 1 + (((n : ℝ) - 1) / min x (1 - x)) * c =
          (min x (1 - x) + ((n : ℝ) - 1) * c) / min x (1 - x) := by
        field_simp [ne_of_gt hm_pos]
      rw [heq]
      exact div_pos hnum hm_pos
    linarith

private lemma div_one_add_mul_lt {c u₁ u₂ : ℝ}
    (h1 : 0 < 1 + u₁ * c) (h2 : 0 < 1 + u₂ * c) (hlt : u₁ < u₂) :
    u₁ / (1 + u₁ * c) < u₂ / (1 + u₂ * c) := by
  rw [div_lt_div_iff₀ h1 h2]
  have hid : u₂ * (1 + u₁ * c) - u₁ * (1 + u₂ * c) = u₂ - u₁ := by ring
  linarith

private lemma div_one_add_mul_le {c u₁ u₂ : ℝ}
    (h1 : 0 < 1 + u₁ * c) (h2 : 0 < 1 + u₂ * c) (hle : u₁ ≤ u₂) :
    u₁ / (1 + u₁ * c) ≤ u₂ / (1 + u₂ * c) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (div_one_add_mul_lt h1 h2 hlt)

private lemma div_scale_one_add_mul {y c z : ℝ} (hy : y ≠ 0) :
    (z / y) / (1 + (z / y) * c) = z / (y + z * c) := by
  by_cases hden : y + z * c = 0
  · have hden' : 1 + (z / y) * c = 0 := by
      have hcalc : (1 + (z / y) * c) * y = y + z * c := by
        field_simp [hy]
      rw [hden] at hcalc
      exact (mul_eq_zero.mp hcalc).resolve_right hy
    simp [hden, hden']
  · field_simp [hy, hden]

private lemma nat_div_le_div_min {m y : ℝ} (hm0 : 0 < m) (hmy : m ≤ y)
    {n u : ℕ} (hn : 1 ≤ n) (hu : u ≤ n - 1) :
    (u : ℝ) / y ≤ ((n : ℝ) - 1) / m := by
  have hy0 : 0 < y := lt_of_lt_of_le hm0 hmy
  have hu_le : (u : ℝ) ≤ (n : ℝ) - 1 := by
    have hcast : (u : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hu
    rwa [Nat.cast_sub hn, Nat.cast_one] at hcast
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact le_trans (div_le_div_of_nonneg_right hu_le (le_of_lt hy0))
    (div_le_div_of_nonneg_left (by linarith) hm0 hmy)

/-- For `x ∈ (0, 1)`, integers `n ≥ 2` and `0 ≤ k ≤ n - 1`, and replacement ratio
`c > -min x (1 - x) / (n - 1)`, the rational logarithmic-derivative sum satisfies
`∑ i < n, i / (1 + i * c) < ∑ i < k + 1, i / (x + i * c) + ∑ i < n - k, i / (1 - x + i * c)`. -/
theorem sum_div_polya_step_gt {x c : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 1)
    (hc : -min x (1 - x) / ((n : ℝ) - 1) < c) :
    ∑ i ∈ Finset.range n, (i : ℝ) / (1 + (i : ℝ) * c) <
      ∑ i ∈ Finset.range (k + 1), (i : ℝ) / (x + (i : ℝ) * c) +
        ∑ i ∈ Finset.range (n - k), (i : ℝ) / (1 - x + (i : ℝ) * c) := by
  have hy0 : 0 < 1 - x := sub_pos.mpr hx1
  have hy1 : 1 - x < 1 := sub_lt_self 1 hx0
  have hm_pos : 0 < min x (1 - x) := lt_min hx0 hy0
  have hm_le1 : min x (1 - x) ≤ 1 := le_trans (min_le_left x (1 - x)) (le_of_lt hx1)
  have hn1 : 1 ≤ n := by omega
  let U : ℝ := ((n : ℝ) - 1) / min x (1 - x)
  let φ : ℝ → ℝ := fun u ↦ u / (1 + u * c)
  have hφ_pos : ∀ {u : ℝ}, 0 ≤ u → u ≤ U → 0 < 1 + u * c :=
    fun hu0 huU ↦ one_add_mul_pos_of_le_div_min hx0 hx1 hn hc hu0 huU
  have h_nat_le_U : ∀ {u : ℕ}, u ≤ n - 1 → (u : ℝ) ≤ U := by
    intro u hu
    simpa using nat_div_le_div_min hm_pos hm_le1 hn1 hu
  have h_div_x_le_U : ∀ {i : ℕ}, i ≤ k → (i : ℝ) / x ≤ U :=
    fun hi ↦ nat_div_le_div_min hm_pos (min_le_left x (1 - x)) hn1 (le_trans hi hk)
  have h_div_y_le_U : ∀ {i : ℕ}, i ≤ n - k - 1 → (i : ℝ) / (1 - x) ≤ U :=
    fun hi ↦ nat_div_le_div_min hm_pos (min_le_right x (1 - x)) hn1 (by omega)
  rw [sum_range_eq_sum_Icc_of_zero (by omega) (by simp),
    sum_range_eq_sum_Icc_of_zero (by omega) (by simp),
    sum_range_eq_sum_Icc_of_zero (by omega) (by simp)]
  simp only [Nat.add_sub_cancel]
  have h_rw_x : ∀ i ∈ Finset.Icc 1 k,
      (i : ℝ) / (x + (i : ℝ) * c) = φ ((i : ℝ) / x) := by
    intro i _
    exact (div_scale_one_add_mul (ne_of_gt hx0)).symm
  have h_rw_y : ∀ i ∈ Finset.Icc 1 (n - k - 1),
      (i : ℝ) / (1 - x + (i : ℝ) * c) = φ ((i : ℝ) / (1 - x)) := by
    intro i _
    exact (div_scale_one_add_mul (ne_of_gt hy0)).symm
  rw [Finset.sum_congr rfl h_rw_x, Finset.sum_congr rfl h_rw_y]
  change ∑ i ∈ Finset.Icc 1 (n - 1), φ (i : ℝ) <
    ∑ i ∈ Finset.Icc 1 k, φ ((i : ℝ) / x) + ∑ i ∈ Finset.Icc 1 (n - k - 1), φ ((i : ℝ) / (1 - x))
  rcases eq_zero_or_pos k with rfl | hk_pos
  · simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, zero_add, Nat.sub_zero]
    have hne : (Finset.Icc 1 (n - 1)).Nonempty :=
      Finset.nonempty_Icc.mpr (by omega)
    refine Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hin : i ≤ n - 1 := (Finset.mem_Icc.mp hi).2
    have hlt_u : (i : ℝ) < (i : ℝ) / (1 - x) := by
      have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
      exact (lt_div_iff₀ hy0).mpr (by nlinarith)
    exact div_one_add_mul_lt (hφ_pos (Nat.cast_nonneg i) (h_nat_le_U hin))
      (hφ_pos (by positivity) (h_div_y_le_U hin)) hlt_u
  · rcases eq_or_lt_of_le hk with rfl | hk_lt
    · have hsub : n - (n - 1) - 1 = 0 := by omega
      rw [hsub]
      simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero]
      have hne : (Finset.Icc 1 (n - 1)).Nonempty :=
        Finset.nonempty_Icc.mpr (by omega)
      refine Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hin : i ≤ n - 1 := (Finset.mem_Icc.mp hi).2
      have hlt_u : (i : ℝ) < (i : ℝ) / x := by
        have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
        exact (lt_div_iff₀ hx0).mpr (by nlinarith)
      exact div_one_add_mul_lt (hφ_pos (Nat.cast_nonneg i) (h_nat_le_U hin))
        (hφ_pos (by positivity) (h_div_x_le_U hin)) hlt_u
    · have hn3 : 3 ≤ n := by omega
      have hk1 : 1 ≤ k := by omega
      have hkn : k ≤ n - 2 := by omega
      obtain ⟨ns, ms, hns_inj, hms_inj, hdisj, hunion, hns_le, hms_le⟩ :=
        exists_interlacing_partition hx0 hx1 hn3 hk1 hkn
      have hns_inj' : Set.InjOn ns (Finset.Icc 1 k : Set ℕ) := by simpa using hns_inj
      have hms_inj' : Set.InjOn ms (Finset.Icc 1 (n - k - 1) : Set ℕ) := by simpa using hms_inj
      rw [← hunion, Finset.sum_union hdisj,
        Finset.sum_image (f := fun u : ℕ ↦ φ (u : ℝ)) hns_inj',
        Finset.sum_image (f := fun u : ℕ ↦ φ (u : ℝ)) hms_inj']
      have hns_bound : ∀ i ∈ Finset.Icc 1 k, ns i ≤ n - 1 := by
        intro i hi
        have hmem : ns i ∈ Finset.Icc 1 (n - 1) := by
          rw [← hunion]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem ns hi)
        exact (Finset.mem_Icc.mp hmem).2
      have hms_bound : ∀ i ∈ Finset.Icc 1 (n - k - 1), ms i ≤ n - 1 := by
        intro i hi
        have hmem : ms i ∈ Finset.Icc 1 (n - 1) := by
          rw [← hunion]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem ms hi)
        exact (Finset.mem_Icc.mp hmem).2
      have hle_left : ∀ i ∈ Finset.Icc 1 k, φ (ns i : ℝ) ≤ φ ((i : ℝ) / x) := by
        intro i hi
        exact div_one_add_mul_le
          (hφ_pos (Nat.cast_nonneg (ns i)) (h_nat_le_U (hns_bound i hi)))
          (hφ_pos (by positivity) (h_div_x_le_U (Finset.mem_Icc.mp hi).2))
          (hns_le i hi)
      have hle_right : ∀ i ∈ Finset.Icc 1 (n - k - 1), φ (ms i : ℝ) ≤ φ ((i : ℝ) / (1 - x)) := by
        intro i hi
        exact div_one_add_mul_le
          (hφ_pos (Nat.cast_nonneg (ms i)) (h_nat_le_U (hms_bound i hi)))
          (hφ_pos (by positivity) (h_div_y_le_U (Finset.mem_Icc.mp hi).2))
          (hms_le i hi)
      have h1_mem : 1 ∈ (Finset.Icc 1 k).image ns ∪ (Finset.Icc 1 (n - k - 1)).image ms := by
        rw [hunion]
        exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      rcases Finset.mem_union.mp h1_mem with h1A | h1B
      · rcases Finset.mem_image.mp h1A with ⟨i₀, hi₀, hns_eq⟩
        have hlt_left : ∑ i ∈ Finset.Icc 1 k, φ (ns i : ℝ) <
            ∑ i ∈ Finset.Icc 1 k, φ ((i : ℝ) / x) := by
          refine Finset.sum_lt_sum hle_left ⟨i₀, hi₀, ?_⟩
          have hlt_u : (ns i₀ : ℝ) < (i₀ : ℝ) / x := by
            rw [hns_eq, Nat.cast_one]
            exact one_lt_div_of_one_le hx0 hx1 (Finset.mem_Icc.mp hi₀).1
          exact div_one_add_mul_lt
            (hφ_pos (Nat.cast_nonneg (ns i₀)) (h_nat_le_U (hns_bound i₀ hi₀)))
            (hφ_pos (by positivity) (h_div_x_le_U (Finset.mem_Icc.mp hi₀).2))
            hlt_u
        exact add_lt_add_of_lt_of_le hlt_left (Finset.sum_le_sum hle_right)
      · rcases Finset.mem_image.mp h1B with ⟨i₀, hi₀, hms_eq⟩
        have hlt_right : ∑ i ∈ Finset.Icc 1 (n - k - 1), φ (ms i : ℝ) <
            ∑ i ∈ Finset.Icc 1 (n - k - 1), φ ((i : ℝ) / (1 - x)) := by
          refine Finset.sum_lt_sum hle_right ⟨i₀, hi₀, ?_⟩
          have hlt_u : (ms i₀ : ℝ) < (i₀ : ℝ) / (1 - x) := by
            rw [hms_eq, Nat.cast_one]
            exact one_lt_div_of_one_le hy0 hy1 (Finset.mem_Icc.mp hi₀).1
          exact div_one_add_mul_lt
            (hφ_pos (Nat.cast_nonneg (ms i₀)) (h_nat_le_U (hms_bound i₀ hi₀)))
            (hφ_pos (by positivity) (h_div_y_le_U (Finset.mem_Icc.mp hi₀).2))
            hlt_u
        exact add_lt_add_of_le_of_lt (Finset.sum_le_sum hle_left) hlt_right

/-! ### Concrete non-vacuity and sharpness checks -/

/-- Concrete non-vacuity witness at `n = 4`, `k = 2`, `x = 2 / 5`, and negative replacement ratio
`c = -1 / 10 > -min (2 / 5) (3 / 5) / 3 = -2 / 15`: `{1, 2, 3}` admits a disjoint `(2, 1)`
interlacing partition (where the raw Beatty term `⌈2 / (2 / 5)⌉₊ - 1 = 4` overflows `3` and is
compressed into `{1, 2, 3}`), and the strict rational-sum inequality holds. -/
theorem exists_interlacing_partition_four_two :
    (∃ A B : Finset ℕ,
      Disjoint A B ∧ A ∪ B = Finset.Icc 1 3 ∧ A.card = 2 ∧ B.card = 1 ∧
      (∃ ns : ℕ → ℕ, Set.BijOn ns (Set.Icc 1 2) (A : Set ℕ) ∧
        ∀ i ∈ Finset.Icc 1 2, (ns i : ℝ) ≤ (i : ℝ) / (2 / 5 : ℝ)) ∧
      (∃ ms : ℕ → ℕ, Set.BijOn ms (Set.Icc 1 1) (B : Set ℕ) ∧
        ∀ i ∈ Finset.Icc 1 1, (ms i : ℝ) ≤ (i : ℝ) / (1 - (2 / 5 : ℝ)))) ∧
    (∑ i ∈ Finset.range 4, (i : ℝ) / (1 + (i : ℝ) * (-1 / 10 : ℝ)) <
      ∑ i ∈ Finset.range 3, (i : ℝ) / ((2 / 5 : ℝ) + (i : ℝ) * (-1 / 10 : ℝ)) +
        ∑ i ∈ Finset.range 2, (i : ℝ) / (1 - (2 / 5 : ℝ) + (i : ℝ) * (-1 / 10 : ℝ))) := by
  refine ⟨?_, ?_⟩
  · simpa using exists_interlacing_finset_partition
      (x := (2 / 5 : ℝ)) (by norm_num) (by norm_num)
      (n := 4) (k := 2) (by decide) (by decide) (by decide)
  · have hc : -min (2 / 5 : ℝ) (1 - (2 / 5 : ℝ)) / ((4 : ℝ) - 1) < (-1 / 10 : ℝ) := by
      have hmin : min (2 / 5 : ℝ) (1 - (2 / 5 : ℝ)) = 2 / 5 := min_eq_left (by norm_num)
      rw [hmin]
      norm_num
    exact sum_div_polya_step_gt (x := (2 / 5 : ℝ)) (c := (-1 / 10 : ℝ))
      (by norm_num) (by norm_num) (n := 4) (k := 2) (by decide) (by decide) hc

/-- Sharpness of the upper bound `x < 1` in
`Papers.arxiv_2201_05870.exists_interlacing_partition`: for any `x > 1`, `n : ℕ`, and `1 ≤ k`,
no sequences `ns, ms` can cover `{1, ..., n - 1}` while satisfying `ns 1 ≤ 1 / x`, since
`ns 1 ∈ {1, ..., n - 1}` forces `1 ≤ ns 1` whereas `1 / x < 1`. -/
theorem not_exists_interlacing_partition_of_one_lt {x : ℝ} (hx1 : 1 < x)
    (n : ℕ) {k : ℕ} (hk1 : 1 ≤ k) :
    ¬ ∃ (ns ms : ℕ → ℕ),
      (Finset.Icc 1 k).image ns ∪ (Finset.Icc 1 (n - k - 1)).image ms =
        Finset.Icc 1 (n - 1) ∧
      (∀ i ∈ Finset.Icc 1 k, (ns i : ℝ) ≤ (i : ℝ) / x) := by
  rintro ⟨ns, ms, hunion, hns_le⟩
  have h1_k : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩
  have hns1_mem : ns 1 ∈ Finset.Icc 1 (n - 1) := by
    rw [← hunion]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem ns h1_k)
  have hns1_ge1 : (1 : ℝ) ≤ (ns 1 : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp hns1_mem).1
  have hns1_le : (ns 1 : ℝ) ≤ (1 : ℝ) / x := by
    simpa using hns_le 1 h1_k
  have hdiv_lt1 : (1 : ℝ) / x < 1 := (div_lt_one (by linarith)).mpr hx1
  linarith

/-- Sharpness of the replacement-parameter bound `-min x (1 - x) / (n - 1) < c` in
`Papers.arxiv_2201_05870.sum_div_polya_step_gt`: at `n = 2`, `k = 1`, `x = 2 / 5`, and
`c = -1 / 2 < -min (2 / 5) (3 / 5) / 1 = -2 / 5`, every denominator is nonzero (`1`, `1 / 2`,
`2 / 5`, `-1 / 10`, and `3 / 5`), and the strict rational-sum inequality reverses (`2 > -10`). -/
theorem not_sum_div_polya_step_gt_counterexample :
    ¬ (∑ i ∈ Finset.range 2, (i : ℝ) / (1 + (i : ℝ) * (-1 / 2 : ℝ)) <
      ∑ i ∈ Finset.range 2, (i : ℝ) / ((2 / 5 : ℝ) + (i : ℝ) * (-1 / 2 : ℝ)) +
        ∑ i ∈ Finset.range 1, (i : ℝ) / (1 - (2 / 5 : ℝ) + (i : ℝ) * (-1 / 2 : ℝ))) := by
  norm_num [Finset.sum_range_succ]

end Papers.arxiv_2201_05870
