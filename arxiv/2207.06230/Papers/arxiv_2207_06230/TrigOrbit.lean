module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kula, "Intersections of vertical
   lines with non-vertical lines", arXiv:2207.06230 (v1), https://arxiv.org/abs/2207.06230.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Trigonometric Periodicity and Modular Involution Orbit Counting

Helper arithmetic and trigonometric lemmas supporting the calculation of parallel-cover sizes
$I(Q)$ for regular polygons in Mateusz Kula, *"Intersections of vertical lines with non-vertical
lines"* (`arXiv:2207.06230v1`, `main.tex:88-94`).

## Main declarations

- `Papers.«arxiv-2207.06230».cos_eq_cos_iff_int`,
  `Papers.«arxiv-2207.06230».sin_eq_sin_iff_int`: integer-multiple `2π` characterizations of
  equality of cosines and sines.
- `Papers.«arxiv-2207.06230».two_mul_card_image_of_involution`: orbit-counting identity
  `2 * (S.image g).card = S.card + (S.filter (fun x ↦ σ x = x)).card` for a finite involution `σ`.
- `Papers.«arxiv-2207.06230».fixed_count_even`, `Papers.«arxiv-2207.06230».fixed_count_odd`:
  exact fixed-point counts for the modular reflection `i ↦ (m - i) % n` on `{0, ..., n - 1}`.

## Source correspondence

- `main.tex:88-94`: modular reflection symmetry of regular `n`-gon projections.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2207_06230

/-- Two real angles have equal cosine iff their sum or difference is an integer multiple of `2π`. -/
lemma cos_eq_cos_iff_int (α β : ℝ) :
    Real.cos α = Real.cos β ↔
      (∃ k : ℤ, α + β = 2 * Real.pi * k) ∨ (∃ k : ℤ, α - β = 2 * Real.pi * k) := by
  rw [← sub_eq_zero, Real.cos_sub_cos]
  simp only [mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, false_or, Real.sin_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · left; refine ⟨k, ?_⟩; linear_combination -2 * hk
    · right; refine ⟨k, ?_⟩; linear_combination -2 * hk
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · left; refine ⟨k, ?_⟩; linear_combination -hk / 2
    · right; refine ⟨k, ?_⟩; linear_combination -hk / 2

/-- Two real angles have equal sine iff their difference is `2πk` or their sum is `π + 2πk`. -/
lemma sin_eq_sin_iff_int (α β : ℝ) :
    Real.sin α = Real.sin β ↔
      (∃ k : ℤ, α - β = 2 * Real.pi * k) ∨ (∃ k : ℤ, α + β = Real.pi + 2 * Real.pi * k) := by
  rw [← Real.cos_pi_div_two_sub α, ← Real.cos_pi_div_two_sub β, cos_eq_cos_iff_int]
  refine ⟨?_, ?_⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · right; refine ⟨-k, ?_⟩; push_cast; linear_combination -hk
    · left; refine ⟨-k, ?_⟩; push_cast; linear_combination -hk
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · right; refine ⟨-k, ?_⟩; push_cast; linear_combination -hk
    · left; refine ⟨-k, ?_⟩; push_cast; linear_combination -hk

/-- Involution orbit-counting identity: if `σ : ℕ → ℕ` is an involution on `S` and `g : ℕ → ℝ`
identifies elements of `S` iff they are equal or swapped by `σ`, then
`2 * (S.image g).card = S.card + (S.filter (fun x ↦ σ x = x)).card`. -/
lemma two_mul_card_image_of_involution (S : Finset ℕ) (σ : ℕ → ℕ) (g : ℕ → ℝ)
    (hmaps : ∀ x ∈ S, σ x ∈ S) (hinv : ∀ x ∈ S, σ (σ x) = x)
    (hg : ∀ x ∈ S, ∀ y ∈ S, g x = g y ↔ x = y ∨ y = σ x) :
    2 * (S.image g).card = S.card + (S.filter (fun x ↦ σ x = x)).card := by
  classical
  have hfiber_eq : ∀ x ∈ S, S.filter (fun y ↦ g y = g x) = ({x, σ x} : Finset ℕ) := by
    intro x hx
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hy, hgy⟩
      rcases (hg y hy x hx).mp hgy with rfl | h
      · exact Or.inl rfl
      · right; rw [h, hinv y hy]
    · rintro (rfl | rfl)
      · exact ⟨hx, rfl⟩
      · exact ⟨hmaps x hx, (hg (σ x) (hmaps x hx) x hx).mpr (Or.inr (hinv x hx).symm)⟩
  have hfiber_sum : ∀ v ∈ S.image g,
      (S.filter (fun y ↦ g y = v)).card +
        ((S.filter (fun x ↦ σ x = x)).filter (fun y ↦ g y = v)).card = 2 := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have h1 : S.filter (fun y ↦ g y = g x) = ({x, σ x} : Finset ℕ) := hfiber_eq x hx
    have h2 : (S.filter (fun y ↦ σ y = y)).filter (fun y ↦ g y = g x) =
        ({x, σ x} : Finset ℕ).filter (fun y ↦ σ y = y) := by
      rw [← h1]
      ext y
      simp only [Finset.mem_filter]
      tauto
    rw [h1, h2]
    by_cases hfix : σ x = x
    · have hpair : ({x, σ x} : Finset ℕ) = {x} := by simp [hfix]
      rw [hpair]
      simp [Finset.filter_singleton, hfix]
    · have hpair_card : ({x, σ x} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm hfix)
      have hfix_empty : ({x, σ x} : Finset ℕ).filter (fun y ↦ σ y = y) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl)
        · exact hfix
        · rw [hinv x hx]; exact Ne.symm hfix
      rw [hpair_card, hfix_empty, Finset.card_empty]
  have hS_card : S.card = ∑ v ∈ S.image g, (S.filter (fun y ↦ g y = v)).card :=
    Finset.card_eq_sum_card_fiberwise (f := g) (t := S.image g)
      fun x hx ↦ Finset.mem_image_of_mem g hx
  have hF_card : (S.filter (fun x ↦ σ x = x)).card =
      ∑ v ∈ S.image g, ((S.filter (fun x ↦ σ x = x)).filter (fun y ↦ g y = v)).card :=
    Finset.card_eq_sum_card_fiberwise (f := g) (t := S.image g)
      fun x hx ↦ Finset.mem_image_of_mem g (Finset.mem_filter.mp hx).1
  rw [hS_card, hF_card, ← Finset.sum_add_distrib, Finset.sum_congr rfl hfiber_sum,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- Fixed-point count of `i ↦ (m - i) % (2 * k)` on `{0, ..., 2 * k - 1}`: `2` if `m` is even,
and `0` if `m` is odd. -/
lemma fixed_count_even (k : ℕ) (hk : 1 ≤ k) (m : ℤ) :
    (Finset.filter (fun i : ℕ ↦ ((m - (i : ℤ)) % ((2 * k : ℕ) : ℤ)).toNat = i)
      (Finset.range (2 * k))).card = if Even m then 2 else 0 := by
  have hn_pos : (0 : ℤ) < (2 * k : ℕ) := Int.natCast_pos.mpr (by omega)
  have hiff : ∀ i < 2 * k,
      (((m - (i : ℤ)) % ((2 * k : ℕ) : ℤ)).toNat = i) ↔
        ∃ q : ℤ, m = 2 * (i : ℤ) + (2 * (k : ℤ)) * q := by
    intro i hi
    have hnonneg : 0 ≤ (m - (i : ℤ)) % ((2 * k : ℕ) : ℤ) :=
      Int.emod_nonneg (m - (i : ℤ)) (ne_of_gt hn_pos)
    refine ⟨fun h ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · have hcoe : (((m - (i : ℤ)) % ((2 * k : ℕ) : ℤ)).toNat : ℤ) = (i : ℤ) :=
        congrArg Nat.cast h
      rw [Int.toNat_of_nonneg hnonneg] at hcoe
      have hdiv := Int.emod_add_mul_ediv (m - (i : ℤ)) ((2 * k : ℕ) : ℤ)
      refine ⟨(m - (i : ℤ)) / ((2 * k : ℕ) : ℤ), ?_⟩
      push_cast at hdiv hcoe ⊢
      rw [hcoe] at hdiv
      linear_combination -hdiv
    · have hsub : m - (i : ℤ) = (i : ℤ) + ((2 * k : ℕ) : ℤ) * q := by push_cast; linarith
      rw [hsub, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      exact Int.toNat_natCast i
  split_ifs with heven
  · obtain ⟨r, hr⟩ := heven
    have hk_pos : (0 : ℤ) < k := Int.natCast_pos.mpr (by omega)
    let r₀ : ℕ := (r % (k : ℤ)).toNat
    have hr₀_lt : r₀ < k := by
      have hlt := Int.emod_lt_of_pos r hk_pos
      have hnn := Int.emod_nonneg r (ne_of_gt hk_pos)
      omega
    have hr₀_coe : (r₀ : ℤ) = r % (k : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg r (ne_of_gt hk_pos))
    have hset : Finset.filter (fun i : ℕ ↦ ((m - (i : ℤ)) % ((2 * k : ℕ) : ℤ)).toNat = i)
        (Finset.range (2 * k)) = ({r₀, r₀ + k} : Finset ℕ) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨hi, hfix⟩
        obtain ⟨q, hq⟩ := (hiff i hi).mp hfix
        have hdiv := Int.emod_add_mul_ediv r (k : ℤ)
        have hmod_eq : (i : ℤ) ≡ (r₀ : ℤ) [ZMOD (k : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨q - r / (k : ℤ), ?_⟩
          linarith
        rw [Int.ModEq, Int.emod_eq_of_lt (Int.natCast_nonneg r₀) (by exact_mod_cast hr₀_lt)]
          at hmod_eq
        have hq' : (i : ℤ) = (r₀ : ℤ) + (k : ℤ) * ((i : ℤ) / (k : ℤ)) := by
          have h := Int.emod_add_mul_ediv (i : ℤ) (k : ℤ)
          rw [hmod_eq] at h
          linarith
        have hq_ge : 0 ≤ (i : ℤ) / (k : ℤ) := Int.ediv_nonneg (by omega) (by omega)
        have hq_lt : (i : ℤ) / (k : ℤ) < 2 :=
          Int.ediv_lt_of_lt_mul (by omega) (by omega)
        have hquot : (i : ℤ) / (k : ℤ) = 0 ∨ (i : ℤ) / (k : ℤ) = 1 := by omega
        rcases hquot with h0 | h1
        · left; rw [h0, mul_zero, add_zero] at hq'; exact_mod_cast hq'
        · right; rw [h1, mul_one] at hq'; exact_mod_cast hq'
      · rintro (rfl | rfl)
        · refine ⟨by omega, (hiff r₀ (by omega)).mpr ?_⟩
          have hdiv := Int.emod_add_mul_ediv r (k : ℤ)
          refine ⟨r / (k : ℤ), ?_⟩
          linarith
        · refine ⟨by omega, (hiff (r₀ + k) (by omega)).mpr ?_⟩
          have hdiv := Int.emod_add_mul_ediv r (k : ℤ)
          refine ⟨r / (k : ℤ) - 1, ?_⟩
          push_cast
          linarith
    rw [hset]
    exact Finset.card_pair (by omega)
  · apply Finset.card_eq_zero.mpr
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    intro hi hfix
    obtain ⟨q, hq⟩ := (hiff i hi).mp hfix
    apply heven
    refine ⟨(i : ℤ) + (k : ℤ) * q, ?_⟩
    linarith

/-- Fixed-point count of `i ↦ (m - i) % (2 * k + 1)` on `{0, ..., 2 * k}`: always `1`. -/
lemma fixed_count_odd (k : ℕ) (m : ℤ) :
    (Finset.filter (fun i : ℕ ↦ ((m - (i : ℤ)) % ((2 * k + 1 : ℕ) : ℤ)).toNat = i)
      (Finset.range (2 * k + 1))).card = 1 := by
  have hn_pos : (0 : ℤ) < (2 * k + 1 : ℕ) := Int.natCast_pos.mpr (by omega)
  let i₀ : ℕ := ((m * ((k : ℤ) + 1)) % ((2 * k + 1 : ℕ) : ℤ)).toNat
  have hi₀_lt : i₀ < 2 * k + 1 := by
    have hlt := Int.emod_lt_of_pos (m * ((k : ℤ) + 1)) hn_pos
    have hnn := Int.emod_nonneg (m * ((k : ℤ) + 1)) (ne_of_gt hn_pos)
    omega
  have hi₀_coe : (i₀ : ℤ) = (m * ((k : ℤ) + 1)) % ((2 * k + 1 : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg (m * ((k : ℤ) + 1)) (ne_of_gt hn_pos))
  have hset : Finset.filter (fun i : ℕ ↦ ((m - (i : ℤ)) % ((2 * k + 1 : ℕ) : ℤ)).toNat = i)
      (Finset.range (2 * k + 1)) = ({i₀} : Finset ℕ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    have hnonneg : 0 ≤ (m - (i : ℤ)) % ((2 * k + 1 : ℕ) : ℤ) :=
      Int.emod_nonneg (m - (i : ℤ)) (ne_of_gt hn_pos)
    refine ⟨?_, ?_⟩
    · rintro ⟨hi, hfix⟩
      have hcoe : (((m - (i : ℤ)) % ((2 * k + 1 : ℕ) : ℤ)).toNat : ℤ) = (i : ℤ) :=
        congrArg Nat.cast hfix
      rw [Int.toNat_of_nonneg hnonneg] at hcoe
      have hdiv := Int.emod_add_mul_ediv (m - (i : ℤ)) ((2 * k + 1 : ℕ) : ℤ)
      have hm_eq : m = 2 * (i : ℤ) + ((2 * k + 1 : ℕ) : ℤ) *
          ((m - (i : ℤ)) / ((2 * k + 1 : ℕ) : ℤ)) := by linarith
      have hmod : (m * ((k : ℤ) + 1)) % ((2 * k + 1 : ℕ) : ℤ) = (i : ℤ) := by
        have hid : m * ((k : ℤ) + 1) = (i : ℤ) + ((2 * k + 1 : ℕ) : ℤ) *
            ((i : ℤ) + ((k : ℤ) + 1) * ((m - (i : ℤ)) / ((2 * k + 1 : ℕ) : ℤ))) := by
          calc m * ((k : ℤ) + 1)
              = (2 * (i : ℤ) + ((2 * k + 1 : ℕ) : ℤ) *
                  ((m - (i : ℤ)) / ((2 * k + 1 : ℕ) : ℤ))) * ((k : ℤ) + 1) := by rw [← hm_eq]
            _ = (i : ℤ) + ((2 * k + 1 : ℕ) : ℤ) *
                  ((i : ℤ) + ((k : ℤ) + 1) * ((m - (i : ℤ)) / ((2 * k + 1 : ℕ) : ℤ))) := by
                push_cast; ring
        rw [hid, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      have hcoe' : (i₀ : ℤ) = (i : ℤ) := hi₀_coe.trans hmod
      exact_mod_cast hcoe'.symm
    · rintro rfl
      refine ⟨hi₀_lt, ?_⟩
      have hdiv := Int.emod_add_mul_ediv (m * ((k : ℤ) + 1)) ((2 * k + 1 : ℕ) : ℤ)
      have h1 : (i₀ : ℤ) + ((2 * k + 1 : ℕ) : ℤ) *
          ((m * ((k : ℤ) + 1)) / ((2 * k + 1 : ℕ) : ℤ)) = m * ((k : ℤ) + 1) := by
        rw [hi₀_coe]
        exact hdiv
      have h2 : ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by push_cast; ring
      have hsub : m - (i₀ : ℤ) = (i₀ : ℤ) + ((2 * k + 1 : ℕ) : ℤ) *
          (2 * ((m * ((k : ℤ) + 1)) / ((2 * k + 1 : ℕ) : ℤ)) - m) := by
        linear_combination -2 * h1 + m * h2
      rw [hsub, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      exact Int.toNat_natCast i₀
  rw [hset, Finset.card_singleton]

end Papers.arxiv_2207_06230

end
