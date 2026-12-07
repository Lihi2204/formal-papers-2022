module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yoshinori Kanamura and Hyuga Yoshizaki, "Some periodic integer continued fraction expansions of
sqrt(m) and application to the Pell equations", arXiv:2208.08347 (v3),
https://arxiv.org/abs/2208.08347. Original paper copyright (c) 2022 Yoshinori Kanamura and Hyuga
Yoshizaki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Squarefree.Basic
public import Papers.arxiv_2208_08347.PCFVariety
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Int.Basic

/-!
# Integer Points on Periodic Continued Fraction Varieties

Complete determination of all non-degenerate integer points on the Periodic Continued Fraction
(PCF) varieties `V(√m)_{1,l}` for `l = 1, 2, 3`, following Section 3 of Kanamura and Yoshizaki
(`arXiv:2208.08347v3`), together with minimal-period refinements and genuine-carrier witnesses
for compiled-source discrepancies.

## Main declarations

- `(1, 1)`-type: `exists_inPCFVarietyNonDeg_one_one_iff`,
  `inPCFVarietyNonDeg_one_one_iff_eq`, `pcfVarietyNonDeg_one_one_eq`.
- `(1, 2)`-type: `exists_inPCFVarietyNonDeg_one_two_iff_dvd`,
  `exists_dvd_eq_iff_polyM2_or_polyM2Prime`, `inPCFVarietyNonDeg_one_two_iff_param`,
  `pcfVarietyNonDeg_one_two_eq`, `exists_inPCFVarietyNonDeg_one_two_iff`,
  `inPCFVarietyNonDeg_one_two_minPeriod_iff_param`,
  `exists_inPCFVarietyNonDeg_one_two_minPeriod_iff`.
- `(1, 3)`-type: `inPCFVarietyNonDeg_one_three_iff_param`, `pcfVarietyNonDeg_one_three_eq`,
  `inPCFVarietyNonDeg_one_three_minPeriod_iff_param`,
  `exists_inPCFVarietyNonDeg_one_three_iff`,
  `exists_inPCFVarietyNonDeg_one_three_minPeriod_iff`.
- Counterexample witnesses: `counterexample_13effective_t_zero`,
  `counterexample_13effective_neg_one`, `counterexample_iffcondition_zero_param`,
  `counterexample_iffcondition_minperiod_two`.

## Source correspondence

In `contifrac_third_draft_ver2.tex` (`arXiv:2208.08347v3`):
- Section 3.1 (Propositions 3.1–3.2):
  `exists_inPCFVarietyNonDeg_one_one_iff`, `inPCFVarietyNonDeg_one_one_iff_eq`,
  `pcfVarietyNonDeg_one_one_eq`.
- Section 3.2 (Proposition 3.3, Remark 3.4, Corollary 3.5):
  `exists_inPCFVarietyNonDeg_one_two_iff_dvd`, `exists_dvd_eq_iff_polyM2_or_polyM2Prime`,
  `inPCFVarietyNonDeg_one_two_iff_param`, `pcfVarietyNonDeg_one_two_eq`,
  `exists_inPCFVarietyNonDeg_one_two_iff`.
- Section 3.3 (Proposition 3.6, Corollary 3.7):
  `inPCFVarietyNonDeg_one_three_iff_param`, `pcfVarietyNonDeg_one_three_eq`,
  `inPCFVarietyNonDeg_one_three_minPeriod_iff_param`,
  `exists_inPCFVarietyNonDeg_one_three_iff`,
  `exists_inPCFVarietyNonDeg_one_three_minPeriod_iff`.
-/

public section

namespace Papers.arxiv_2208_08347

/-! ### `(1, 1)`-Type PCF Varieties -/

section OneOne

/-- Existence criterion for non-degenerate integer points on the `(1, 1)`-type PCF variety:
`V(√m)_{1,1}(ℤ)_nd` is nonempty if and only if `m = polyM1 t` for some nonzero integer `t`. -/
theorem exists_inPCFVarietyNonDeg_one_one_iff (m : ℤ) :
    (∃ y₁ x₁ : ℤ, InPCFVarietyNonDeg m [y₁] [x₁]) ↔ ∃ t : ℤ, t ≠ 0 ∧ m = polyM1 t := by
  constructor
  · rintro ⟨y₁, x₁, hnd_all⟩
    rw [inPCFVarietyNonDeg_def, inPCFVariety_one_one_iff] at hnd_all
    rcases hnd_all with ⟨⟨h1, h2⟩, hnd⟩
    have hx₁ : x₁ ≠ 0 := hnd x₁ (by simp)
    refine ⟨y₁, by omega, ?_⟩
    rw [polyM1_def]; linear_combination -h2 + y₁ * h1
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, 2 * t, (inPCFVarietyNonDeg_def _ _ _).mpr ⟨?_, ?_⟩⟩
    · rw [inPCFVariety_one_one_iff, polyM1_def]; exact ⟨by ring, by ring⟩
    · intro a ha; simp only [List.mem_singleton] at ha; omega

/-- Pointwise determination of `V(√(polyM1 t))_{1,1}(ℤ)_nd` for any nonzero integer `t`. -/
theorem inPCFVarietyNonDeg_one_one_iff_eq {t : ℤ} (ht : t ≠ 0) (y₁ x₁ : ℤ) :
    InPCFVarietyNonDeg (polyM1 t) [y₁] [x₁] ↔
      (y₁ = t ∧ x₁ = 2 * t) ∨ (y₁ = -t ∧ x₁ = -2 * t) := by
  rw [inPCFVarietyNonDeg_def, inPCFVariety_one_one_iff, polyM1_def]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩
    have hsq : (y₁ - t) * (y₁ + t) = 0 := by linear_combination h2 - y₁ * h1
    rcases mul_eq_zero.mp hsq with h | h
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      refine ⟨⟨by ring, by ring⟩, fun a ha ↦ ?_⟩ <;>
      · simp only [List.mem_singleton] at ha; omega

/-- Set-level determination of `V(√(polyM1 t))_{1,1}(ℤ)_nd` for any nonzero integer `t`. -/
theorem pcfVarietyNonDeg_one_one_eq {t : ℤ} (ht : t ≠ 0) :
    {p : ℤ × ℤ | InPCFVarietyNonDeg (polyM1 t) [p.1] [p.2]} = {(t, 2 * t), (-t, -2 * t)} := by
  ext ⟨y₁, x₁⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  exact inPCFVarietyNonDeg_one_one_iff_eq ht y₁ x₁

end OneOne

/-! ### `(1, 2)`-Type PCF Varieties -/

section OneTwo

/-- Existence criterion for non-degenerate integer points on the `(1, 2)`-type PCF variety in
terms of `(s * t / 2)² + t` with `2 ∣ s * t`. -/
theorem exists_inPCFVarietyNonDeg_one_two_iff_dvd (m : ℤ) :
    (∃ y₁ x₁ x₂ : ℤ, InPCFVarietyNonDeg m [y₁] [x₁, x₂]) ↔
      ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ 2 ∣ s * t ∧ m = (s * t / 2) ^ 2 + t := by
  constructor
  · rintro ⟨y₁, x₁, x₂, hnd_all⟩
    rw [inPCFVarietyNonDeg_def, inPCFVariety_one_two_iff] at hnd_all
    rcases hnd_all with ⟨⟨h1, h2⟩, hnd⟩
    have hx₁ : x₁ ≠ 0 := hnd x₁ (by simp)
    have hx₂ : x₂ ≠ 0 := hnd x₂ (by simp)
    have hx₂_eq : x₂ = 2 * y₁ := by
      have hfac : x₁ * (x₂ - 2 * y₁) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd h hx₁
      · omega
    have hy₁ : y₁ ≠ 0 := by omega
    have hprod : x₁ * (m - y₁ ^ 2) = 2 * y₁ := by rw [hx₂_eq] at h2; linear_combination -h2
    have ht : m - y₁ ^ 2 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hprod; omega
    refine ⟨x₁, m - y₁ ^ 2, hx₁, ht, ⟨y₁, hprod⟩, ?_⟩
    rw [hprod, Int.mul_ediv_cancel_left y₁ (by norm_num)]; ring
  · rintro ⟨s, t, hs, ht, ⟨q, hq⟩, rfl⟩
    refine ⟨q, s, s * t, (inPCFVarietyNonDeg_def _ _ _).mpr ⟨?_, ?_⟩⟩
    · rw [inPCFVariety_one_two_iff, hq, Int.mul_ediv_cancel_left q (by norm_num)]
      exact ⟨by ring, by linear_combination -hq⟩
    · intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hs
      · exact mul_ne_zero hs ht

/-- Parity splitting: `m = (s * t / 2)² + t` with `s, t ≠ 0` and `2 ∣ s * t` holds if and only
if `m = polyM2 s t` or `m = polyM2Prime s t` for some nonzero integers `s, t`. -/
theorem exists_dvd_eq_iff_polyM2_or_polyM2Prime (m : ℤ) :
    (∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ 2 ∣ s * t ∧ m = (s * t / 2) ^ 2 + t) ↔
      ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ (m = polyM2 s t ∨ m = polyM2Prime s t) := by
  constructor
  · rintro ⟨s, t, hs, ht, hdvd, rfl⟩
    rcases Int.prime_two.dvd_or_dvd hdvd with ⟨s', rfl⟩ | ⟨t', rfl⟩
    · refine ⟨s', t, by omega, ht, Or.inl ?_⟩
      rw [polyM2_def, show 2 * s' * t = 2 * (s' * t) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]; ring
    · refine ⟨s, t', hs, by omega, Or.inr ?_⟩
      rw [polyM2Prime_def, show s * (2 * t') = 2 * (s * t') by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]; ring
  · rintro ⟨s, t, hs, ht, rfl | rfl⟩
    · refine ⟨2 * s, t, by omega, ht, ⟨s * t, by ring⟩, ?_⟩
      rw [polyM2_def, show 2 * s * t = 2 * (s * t) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]; ring
    · refine ⟨s, 2 * t, hs, by omega, ⟨s * t, by ring⟩, ?_⟩
      rw [polyM2Prime_def, show s * (2 * t) = 2 * (s * t) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]; ring

/-- Pointwise parametric characterization of all non-degenerate integer points on `V(√m)_{1,2}`. -/
theorem inPCFVarietyNonDeg_one_two_iff_param (m y₁ x₁ x₂ : ℤ) :
    InPCFVarietyNonDeg m [y₁] [x₁, x₂] ↔
      (∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ m = polyM2 s t ∧
        ((y₁ = s * t ∧ x₁ = 2 * s ∧ x₂ = 2 * s * t) ∨
          (y₁ = -(s * t) ∧ x₁ = -(2 * s) ∧ x₂ = -(2 * s * t)))) ∨
      (∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ m = polyM2Prime s t ∧
        ((y₁ = s * t ∧ x₁ = s ∧ x₂ = 2 * s * t) ∨
          (y₁ = -(s * t) ∧ x₁ = -s ∧ x₂ = -(2 * s * t)))) := by
  constructor
  · intro hnd_all
    rw [inPCFVarietyNonDeg_def, inPCFVariety_one_two_iff] at hnd_all
    rcases hnd_all with ⟨⟨h1, h2⟩, hnd⟩
    have hx₁ : x₁ ≠ 0 := hnd x₁ (by simp)
    have hx₂ : x₂ ≠ 0 := hnd x₂ (by simp)
    have hx₂_eq : x₂ = 2 * y₁ := by
      have hfac : x₁ * (x₂ - 2 * y₁) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd h hx₁
      · omega
    have hy₁ : y₁ ≠ 0 := by omega
    set t : ℤ := m - y₁ ^ 2
    have ht_def : m - y₁ ^ 2 = t := rfl
    have hprod : x₁ * t = 2 * y₁ := by rw [hx₂_eq] at h2; dsimp only [t]; linear_combination -h2
    have ht : t ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hprod; omega
    rcases Int.prime_two.dvd_or_dvd ⟨y₁, hprod⟩ with ⟨s, hs_eq⟩ | ⟨t', ht_eq⟩
    · left
      have hs : s ≠ 0 := by omega
      have hy₁_eq : y₁ = s * t := by
        have : 2 * y₁ = 2 * (s * t) := by linear_combination -hprod + t * hs_eq
        omega
      refine ⟨s, t, hs, ht, ?_, Or.inl ⟨hy₁_eq, hs_eq, by linear_combination hx₂_eq + 2 * hy₁_eq⟩⟩
      rw [polyM2_def]; linear_combination ht_def + (y₁ + s * t) * hy₁_eq
    · right
      have ht' : t' ≠ 0 := by omega
      have hy₁_eq : y₁ = x₁ * t' := by
        have : 2 * y₁ = 2 * (x₁ * t') := by linear_combination -hprod + x₁ * ht_eq
        omega
      refine ⟨x₁, t', hx₁, ht', ?_,
        Or.inl ⟨hy₁_eq, rfl, by linear_combination hx₂_eq + 2 * hy₁_eq⟩⟩
      rw [polyM2Prime_def]; linear_combination ht_def + ht_eq + (y₁ + x₁ * t') * hy₁_eq
  · rintro (⟨s, t, hs, ht, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ |
        ⟨s, t, hs, ht, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩) <;>
      rw [inPCFVarietyNonDeg_def, inPCFVariety_one_two_iff]
    · refine ⟨by rw [polyM2_def]; exact ⟨by ring, by ring⟩, fun a ha ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · omega
      · exact mul_ne_zero (by omega) ht
    · refine ⟨by rw [polyM2_def]; exact ⟨by ring, by ring⟩, fun a ha ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · omega
      · exact neg_ne_zero.mpr (mul_ne_zero (by omega) ht)
    · refine ⟨by rw [polyM2Prime_def]; exact ⟨by ring, by ring⟩, fun a ha ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hs
      · exact mul_ne_zero (by omega) ht
    · refine ⟨by rw [polyM2Prime_def]; exact ⟨by ring, by ring⟩, fun a ha ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact neg_ne_zero.mpr hs
      · exact neg_ne_zero.mpr (mul_ne_zero (by omega) ht)

/-- Set-level determination of `V(√m)_{1,2}(ℤ)_nd`. -/
theorem pcfVarietyNonDeg_one_two_eq (m : ℤ) :
    {p : ℤ × ℤ × ℤ | InPCFVarietyNonDeg m [p.1] [p.2.1, p.2.2]} =
      {p | ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ m = polyM2 s t ∧
          (p = (s * t, 2 * s, 2 * s * t) ∨ p = (-(s * t), -(2 * s), -(2 * s * t)))} ∪
      {p | ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ m = polyM2Prime s t ∧
          (p = (s * t, s, 2 * s * t) ∨ p = (-(s * t), -s, -(2 * s * t)))} := by
  ext ⟨y₁, x₁, x₂⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, Prod.mk.injEq]
  exact inPCFVarietyNonDeg_one_two_iff_param m y₁ x₁ x₂

/-- Combined existence criterion for non-degenerate integer points on `V(√m)_{1,2}` in terms of
`polyM2` and `polyM2Prime`. -/
theorem exists_inPCFVarietyNonDeg_one_two_iff (m : ℤ) :
    (∃ y₁ x₁ x₂ : ℤ, InPCFVarietyNonDeg m [y₁] [x₁, x₂]) ↔
      ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ (m = polyM2 s t ∨ m = polyM2Prime s t) :=
  (exists_inPCFVarietyNonDeg_one_two_iff_dvd m).trans (exists_dvd_eq_iff_polyM2_or_polyM2Prime m)

/-- Minimal-period parametric characterization of `V(√m)_{1,2}(ℤ)_nd`: imposing
`HasMinimalPeriod [x₁, x₂]` excludes `t = 1` in the `polyM2` branch (where `2s = 2st`). -/
theorem inPCFVarietyNonDeg_one_two_minPeriod_iff_param (m y₁ x₁ x₂ : ℤ) :
    (InPCFVarietyNonDeg m [y₁] [x₁, x₂] ∧ HasMinimalPeriod [x₁, x₂]) ↔
      (∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ t ≠ 1 ∧ m = polyM2 s t ∧
        ((y₁ = s * t ∧ x₁ = 2 * s ∧ x₂ = 2 * s * t) ∨
          (y₁ = -(s * t) ∧ x₁ = -(2 * s) ∧ x₂ = -(2 * s * t)))) ∨
      (∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ m = polyM2Prime s t ∧
        ((y₁ = s * t ∧ x₁ = s ∧ x₂ = 2 * s * t) ∨
          (y₁ = -(s * t) ∧ x₁ = -s ∧ x₂ = -(2 * s * t)))) := by
  rw [inPCFVarietyNonDeg_one_two_iff_param, hasMinimalPeriod_pair_iff]
  constructor
  · rintro ⟨(⟨s, t, hs, ht, hm, hpts⟩ | ⟨s, t, hs, ht, hm, hpts⟩), hne⟩
    · refine Or.inl ⟨s, t, hs, ht, ?_, hm, hpts⟩
      rintro rfl
      rcases hpts with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact hne (by ring)
    · exact Or.inr ⟨s, t, hs, ht, hm, hpts⟩
  · rintro (⟨s, t, hs, ht, ht1, hm, hpts⟩ | ⟨s, t, hs, ht, hm, hpts⟩)
    · refine ⟨Or.inl ⟨s, t, hs, ht, hm, hpts⟩, ?_⟩
      rcases hpts with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · intro h
        have hfac : 2 * s * (t - 1) = 0 := by linear_combination -h
        rcases mul_eq_zero.mp hfac with h2s | ht0 <;> omega
      · intro h
        have hfac : 2 * s * (t - 1) = 0 := by linear_combination h
        rcases mul_eq_zero.mp hfac with h2s | ht0 <;> omega
    · refine ⟨Or.inr ⟨s, t, hs, ht, hm, hpts⟩, ?_⟩
      rcases hpts with ⟨_, hx1, hx2⟩ | ⟨_, hx1, hx2⟩
      · intro h
        have hfac : s * (2 * t - 1) = 0 := by linear_combination hx1 - hx2 - h
        rcases mul_eq_zero.mp hfac with hs0 | ht0
        · exact hs hs0
        · omega
      · intro h
        have hfac : s * (2 * t - 1) = 0 := by linear_combination hx2 - hx1 + h
        rcases mul_eq_zero.mp hfac with hs0 | ht0
        · exact hs hs0
        · omega

/-- Existence criterion for minimal-period non-degenerate integer points on `V(√m)_{1,2}`. -/
theorem exists_inPCFVarietyNonDeg_one_two_minPeriod_iff (m : ℤ) :
    (∃ y₁ x₁ x₂ : ℤ, InPCFVarietyNonDeg m [y₁] [x₁, x₂] ∧ HasMinimalPeriod [x₁, x₂]) ↔
      ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ ((t ≠ 1 ∧ m = polyM2 s t) ∨ m = polyM2Prime s t) := by
  constructor
  · rintro ⟨y₁, x₁, x₂, h⟩
    rw [inPCFVarietyNonDeg_one_two_minPeriod_iff_param] at h
    rcases h with ⟨s, t, hs, ht, ht1, hm, _⟩ | ⟨s, t, hs, ht, hm, _⟩
    · exact ⟨s, t, hs, ht, Or.inl ⟨ht1, hm⟩⟩
    · exact ⟨s, t, hs, ht, Or.inr hm⟩
  · rintro ⟨s, t, hs, ht, ⟨ht1, hm⟩ | hm⟩
    · refine ⟨s * t, 2 * s, 2 * s * t, ?_⟩
      rw [inPCFVarietyNonDeg_one_two_minPeriod_iff_param]
      exact Or.inl ⟨s, t, hs, ht, ht1, hm, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · refine ⟨s * t, s, 2 * s * t, ?_⟩
      rw [inPCFVarietyNonDeg_one_two_minPeriod_iff_param]
      exact Or.inr ⟨s, t, hs, ht, hm, Or.inl ⟨rfl, rfl, rfl⟩⟩

end OneTwo

/-! ### `(1, 3)`-Type PCF Varieties -/

section OneThree

private lemma inPCFVarietyNonDeg_one_three_neg (m y₁ x₁ x₂ x₃ : ℤ) :
    InPCFVarietyNonDeg m [-y₁] [-x₁, -x₂, -x₃] ↔ InPCFVarietyNonDeg m [y₁] [x₁, x₂, x₃] := by
  simp only [inPCFVarietyNonDeg_def, inPCFVariety_one_three_iff, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, neg_ne_zero]
  constructor <;> rintro ⟨⟨h1, h2⟩, hnd⟩ <;>
    exact ⟨⟨by linear_combination -h1, by linear_combination h2⟩, hnd⟩

private lemma s_add_four_sq_add_one_mul_ne_zero {s : ℤ} (hs : s ≠ 0) (t : ℤ) :
    s + (4 * s ^ 2 + 1) * t ≠ 0 := by
  intro h
  rcases eq_or_ne t 0 with rfl | ht
  · exact hs (by omega)
  · have ht1 : 1 ≤ |t| := Int.one_le_abs ht
    have hs1 : 1 ≤ |s| := Int.one_le_abs hs
    have h4 : 0 < 4 * s ^ 2 + 1 := by positivity
    have habs : |s| = (4 * s ^ 2 + 1) * |t| := by
      calc |s| = |-((4 * s ^ 2 + 1) * t)| := congrArg abs (by linarith)
        _ = (4 * s ^ 2 + 1) * |t| := by rw [abs_neg, abs_mul, abs_of_pos h4]
    nlinarith [sq_abs s]

/-- Private helper for Case 1 (`|x₁ - x₂| > |x₂ * x₁ + 1|`) with `0 < x₁` and `x₂ < 0`. -/
private lemma one_three_case1_pos_neg {m y₁ x₁ x₂ x₃ : ℤ} (hm : m ≠ 1)
    (h1 : 2 * y₁ * x₂ * x₁ + 2 * y₁ - x₃ * x₂ * x₁ + x₂ - x₁ - x₃ = 0)
    (h2 : m * (x₂ * x₁ + 1) =
      y₁ * (x₃ * x₂ * x₁ + x₁ + x₃ - x₂) - y₁ ^ 2 * (x₂ * x₁ + 1) + x₃ * x₂ + 1)
    (hgt : |x₂ * x₁ + 1| < |x₁ - x₂|) (hx₁ : 0 < x₁) (hx₂ : x₂ < 0) :
    ∃ t : ℤ, t ≠ 0 ∧ m = polyM3 0 t ∧
      ((y₁ = -2 + t ∧ x₁ = 1 ∧ x₂ = -2 ∧ x₃ = -1 + 2 * t) ∨
        (y₁ = -1 + t ∧ x₁ = 2 ∧ x₂ = -1 ∧ x₃ = 1 + 2 * t)) := by
  have hsq_lt : (x₂ * x₁ + 1) ^ 2 < (x₁ - x₂) ^ 2 := sq_lt_sq.mpr hgt
  have hineq : (x₁ ^ 2 - 1) * (x₂ ^ 2 - 1) + 4 * x₁ * x₂ < 0 := by nlinarith
  by_cases hx1_eq : x₁ = 1
  · subst hx1_eq
    have hfac : (x₂ + 1) * (2 * y₁ - x₃ + 1) = 2 := by linear_combination h1
    have hne : x₂ + 1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hfac; norm_num at hfac
    have hlt3 : -2 ≤ x₂ + 1 := by
      by_contra hc; push Not at hc
      have hge3 : 3 ≤ -(x₂ + 1) := by omega
      have hq : 1 ≤ -(2 * y₁ - x₃ + 1) := by nlinarith
      nlinarith
    have hx2_cases : x₂ = -2 ∨ x₂ = -3 := by omega
    rcases hx2_cases with rfl | rfl
    · have hx3 : x₃ = 2 * y₁ + 3 := by omega
      rw [hx3] at h2
      have hm_eq : m = (y₁ + 2) ^ 2 + 1 := by linarith
      refine ⟨y₁ + 2, fun ht0 ↦ hm (by rw [hm_eq, ht0]; norm_num),
        by rw [polyM3_zero_left, hm_eq], Or.inl ⟨by ring, rfl, rfl, by omega⟩⟩
    · have hx3 : x₃ = 2 * y₁ + 2 := by omega
      rw [hx3] at h2
      have hpar : 2 * m = 2 * y₁ ^ 2 + 6 * y₁ + 5 := by linarith
      omega
  · have hx1_ge2 : 2 ≤ x₁ := by omega
    by_cases hx2_eq : x₂ = -1
    · subst hx2_eq
      have hfac : (x₁ - 1) * (x₃ - 2 * y₁ - 1) = 2 := by linear_combination h1
      have hge1 : 1 ≤ x₁ - 1 := by omega
      have hle2 : x₁ - 1 ≤ 2 := by
        by_contra hc; push Not at hc
        have hq : 1 ≤ x₃ - 2 * y₁ - 1 := by nlinarith
        nlinarith
      have hx1_cases : x₁ = 2 ∨ x₁ = 3 := by omega
      rcases hx1_cases with rfl | rfl
      · have hx3 : x₃ = 2 * y₁ + 3 := by omega
        rw [hx3] at h2
        have hm_eq : m = (y₁ + 1) ^ 2 + 1 := by linarith
        refine ⟨y₁ + 1, fun ht0 ↦ hm (by rw [hm_eq, ht0]; norm_num),
          by rw [polyM3_zero_left, hm_eq], Or.inr ⟨by ring, rfl, rfl, by omega⟩⟩
      · have hx3 : x₃ = 2 * y₁ + 2 := by omega
        rw [hx3] at h2
        have hpar : 2 * m = 2 * y₁ ^ 2 + 2 * y₁ + 1 := by linarith
        omega
    · have hx2_le2 : x₂ ≤ -2 := by omega
      by_cases h22 : x₁ = 2 ∧ x₂ = -2
      · rcases h22 with ⟨rfl, rfl⟩; omega
      · set b : ℤ := -x₂
        have hb2 : 2 ≤ b := by omega
        have hineq' : (x₁ ^ 2 - 1) * (b ^ 2 - 1) < 4 * x₁ * b := by dsimp only [b]; nlinarith
        rcases (show 3 ≤ x₁ ∨ 3 ≤ b by omega) with hx3 | hb3
        · have hA : 8 * x₁ ≤ 3 * (x₁ ^ 2 - 1) := by nlinarith
          have hB : 3 * b ≤ 2 * (b ^ 2 - 1) := by nlinarith
          nlinarith
        · have hA : 3 * x₁ ≤ 2 * (x₁ ^ 2 - 1) := by nlinarith
          have hB : 8 * b ≤ 3 * (b ^ 2 - 1) := by nlinarith
          nlinarith

/-- Private helper for Case 2(a) with `2 * y₁ - x₃ = 1`. -/
private lemma one_three_case2_diff_one {m y₁ x₁ x₂ x₃ : ℤ}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (h1 : 2 * y₁ * x₂ * x₁ + 2 * y₁ - x₃ * x₂ * x₁ + x₂ - x₁ - x₃ = 0)
    (h2 : m * (x₂ * x₁ + 1) =
      y₁ * (x₃ * x₂ * x₁ + x₁ + x₃ - x₂) - y₁ ^ 2 * (x₂ * x₁ + 1) + x₃ * x₂ + 1)
    (hdiff : 2 * y₁ - x₃ = 1) :
    ∃ t : ℤ, m = polyM3 1 t ∧
      ((y₁ = 2 + 5 * t ∧ x₁ = -2 ∧ x₂ = 3 ∧ x₃ = 3 + 10 * t) ∨
        (y₁ = -(1 + 5 * t) ∧ x₁ = -3 ∧ x₂ = 2 ∧ x₃ = -(3 + 10 * t))) := by
  have hx3 : x₃ = 2 * y₁ - 1 := by omega
  have hfac : (x₁ + 1) * (x₂ - 1) = -2 := by rw [hx3] at h1; linear_combination h1
  have habs_le : |x₁ + 1| ≤ 2 := by
    have hne : x₂ - 1 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hfac; norm_num at hfac
    have h1le : 1 ≤ |x₂ - 1| := Int.one_le_abs hne
    have hprod : |x₁ + 1| * |x₂ - 1| = 2 := by rw [← abs_mul, hfac]; norm_num
    nlinarith [abs_nonneg (x₁ + 1)]
  have hx1_range : x₁ + 1 = -2 ∨ x₁ + 1 = -1 ∨ x₁ + 1 = 1 ∨ x₁ + 1 = 2 := by
    have hlo : -2 ≤ x₁ + 1 := neg_le_of_abs_le habs_le
    have hhi : x₁ + 1 ≤ 2 := le_of_abs_le habs_le
    have hne0 : x₁ + 1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hfac; norm_num at hfac
    omega
  rcases hx1_range with h | h | h | h
  · have hx1_eq : x₁ = -3 := by omega
    have hx2_eq : x₂ = 2 := by rw [h] at hfac; omega
    subst hx1_eq; subst hx2_eq; rw [hx3] at h2
    have h5m : 5 * m = 5 * y₁ ^ 2 - 4 * y₁ + 1 := by linarith
    have hdvd : 5 ∣ y₁ + 1 := ⟨y₁ - y₁ ^ 2 + m, by linarith⟩
    rcases hdvd with ⟨k, hk⟩
    refine ⟨-k, ?_, Or.inr ⟨by omega, rfl, rfl, by omega⟩⟩
    rw [polyM3_one_left]
    have hy1 : y₁ = 5 * k - 1 := by omega
    rw [hy1] at h5m; linarith
  · have hx1_eq : x₁ = -2 := by omega
    have hx2_eq : x₂ = 3 := by rw [h] at hfac; omega
    subst hx1_eq; subst hx2_eq; rw [hx3] at h2
    have h5m : 5 * m = 5 * y₁ ^ 2 - 6 * y₁ + 2 := by linarith
    have hdvd : 5 ∣ y₁ - 2 := ⟨y₁ ^ 2 - y₁ - m, by linarith⟩
    rcases hdvd with ⟨t, ht⟩
    refine ⟨t, ?_, Or.inl ⟨by omega, rfl, rfl, by omega⟩⟩
    rw [polyM3_one_left]
    have hy1 : y₁ = 2 + 5 * t := by omega
    rw [hy1] at h5m; linarith
  · exact absurd (by omega : x₁ = 0) hx₁
  · exact absurd (by rw [h] at hfac; omega : x₂ = 0) hx₂

/-- Private helper for Case 2(b) with `2 * y₁ - x₃ = 0`. -/
private lemma one_three_case2_diff_zero {m y₁ x₁ x₂ x₃ : ℤ}
    (hx₁ : x₁ ≠ 0)
    (h1 : 2 * y₁ * x₂ * x₁ + 2 * y₁ - x₃ * x₂ * x₁ + x₂ - x₁ - x₃ = 0)
    (h2 : m * (x₂ * x₁ + 1) =
      y₁ * (x₃ * x₂ * x₁ + x₁ + x₃ - x₂) - y₁ ^ 2 * (x₂ * x₁ + 1) + x₃ * x₂ + 1)
    (hdiff : 2 * y₁ - x₃ = 0) :
    ∃ s t : ℤ, s ≠ 0 ∧ m = polyM3 s t ∧
      y₁ = s + (4 * s ^ 2 + 1) * t ∧ x₁ = 2 * s ∧ x₂ = 2 * s ∧
      x₃ = 2 * (s + (4 * s ^ 2 + 1) * t) := by
  have hx3 : x₃ = 2 * y₁ := by omega
  have hx2 : x₂ = x₁ := by rw [hx3] at h1; linarith
  have hrel : (m - y₁ ^ 2) * (x₁ ^ 2 + 1) = 2 * y₁ * x₁ + 1 := by
    rw [hx3, hx2] at h2; linear_combination h2
  have heven : 2 ∣ x₁ := by
    by_contra hodd
    have hx1_eq : x₁ = 2 * (x₁ / 2) + 1 := by omega
    have hsq_even : x₁ ^ 2 + 1 = 2 * (2 * (x₁ / 2) ^ 2 + 2 * (x₁ / 2) + 1) := by
      linear_combination (x₁ + 2 * (x₁ / 2) + 1) * hx1_eq
    have hdvd2 : 2 ∣ 2 * y₁ * x₁ + 1 :=
      ⟨(m - y₁ ^ 2) * (2 * (x₁ / 2) ^ 2 + 2 * (x₁ / 2) + 1),
        by linear_combination -hrel + (m - y₁ ^ 2) * hsq_even⟩
    rcases hdvd2 with ⟨k, hk⟩
    have hlin : 2 * (y₁ * x₁) + 1 = 2 * k := by linear_combination hk
    omega
  rcases heven with ⟨s, hs_eq⟩
  have hs : s ≠ 0 := by omega
  set t : ℤ := y₁ - s * (m - y₁ ^ 2)
  have hrel' : (m - y₁ ^ 2) * (4 * s ^ 2 + 1) = 4 * y₁ * s + 1 := by
    rw [hs_eq] at hrel; linear_combination hrel
  have hy1 : y₁ = s + (4 * s ^ 2 + 1) * t := by dsimp only [t]; linear_combination s * hrel'
  have hm_mul : (4 * s ^ 2 + 1) * m = (4 * s ^ 2 + 1) * polyM3 s t := by
    rw [polyM3_def]
    linear_combination hrel' + (4 * s ^ 2 + 1) * (y₁ + s + (4 * s ^ 2 + 1) * t) * hy1 + 4 * s * hy1
  have h4pos : 4 * s ^ 2 + 1 ≠ 0 := by positivity
  exact ⟨s, t, hs, mul_left_cancel₀ h4pos hm_mul, hy1, hs_eq, hx2.trans hs_eq, by omega⟩

/-- Pointwise parametric characterization of all non-degenerate integer points on `V(√m)_{1,3}`
for `m ≠ 1`. This is the sharp form of Corollary `\label{13effective}`: the first family ranges
over all `s ≠ 0` and `t : ℤ` (including `t = 0`), and the third family uses `polyM3 1 t`. -/
theorem inPCFVarietyNonDeg_one_three_iff_param {m : ℤ} (hm : m ≠ 1) (y₁ x₁ x₂ x₃ : ℤ) :
    InPCFVarietyNonDeg m [y₁] [x₁, x₂, x₃] ↔
      (∃ s t : ℤ, s ≠ 0 ∧ m = polyM3 s t ∧
        ((y₁ = s + (4 * s ^ 2 + 1) * t ∧ x₁ = 2 * s ∧ x₂ = 2 * s ∧
            x₃ = 2 * (s + (4 * s ^ 2 + 1) * t)) ∨
          (y₁ = -(s + (4 * s ^ 2 + 1) * t) ∧ x₁ = -(2 * s) ∧ x₂ = -(2 * s) ∧
            x₃ = -(2 * (s + (4 * s ^ 2 + 1) * t))))) ∨
      (∃ t : ℤ, t ≠ 0 ∧ m = polyM3 0 t ∧
        ((y₁ = -2 + t ∧ x₁ = 1 ∧ x₂ = -2 ∧ x₃ = -1 + 2 * t) ∨
          (y₁ = -(-2 + t) ∧ x₁ = -1 ∧ x₂ = 2 ∧ x₃ = -(-1 + 2 * t)) ∨
          (y₁ = -1 + t ∧ x₁ = 2 ∧ x₂ = -1 ∧ x₃ = 1 + 2 * t) ∨
          (y₁ = -(-1 + t) ∧ x₁ = -2 ∧ x₂ = 1 ∧ x₃ = -(1 + 2 * t)))) ∨
      (∃ t : ℤ, m = polyM3 1 t ∧
        ((y₁ = 2 + 5 * t ∧ x₁ = -2 ∧ x₂ = 3 ∧ x₃ = 3 + 10 * t) ∨
          (y₁ = -(2 + 5 * t) ∧ x₁ = 2 ∧ x₂ = -3 ∧ x₃ = -(3 + 10 * t)) ∨
          (y₁ = 1 + 5 * t ∧ x₁ = 3 ∧ x₂ = -2 ∧ x₃ = 3 + 10 * t) ∨
          (y₁ = -(1 + 5 * t) ∧ x₁ = -3 ∧ x₂ = 2 ∧ x₃ = -(3 + 10 * t)))) := by
  constructor
  · intro hnd_all
    have hnd_orig := hnd_all
    rw [inPCFVarietyNonDeg_def, inPCFVariety_one_three_iff] at hnd_all
    rcases hnd_all with ⟨⟨h1, h2⟩, hnd⟩
    have hx₁ : x₁ ≠ 0 := hnd x₁ (by simp)
    have hx₂ : x₂ ≠ 0 := hnd x₂ (by simp)
    by_cases hgt : |x₂ * x₁ + 1| < |x₁ - x₂|
    · right; left
      have hsq_lt : (x₂ * x₁ + 1) ^ 2 < (x₁ - x₂) ^ 2 := sq_lt_sq.mpr hgt
      have hprod_neg : x₁ * x₂ < 0 := by
        have h1sq : 1 ≤ x₁ ^ 2 := by nlinarith [Int.one_le_abs hx₁, sq_abs x₁]
        have h2sq : 1 ≤ x₂ ^ 2 := by nlinarith [Int.one_le_abs hx₂, sq_abs x₂]
        nlinarith
      rcases lt_or_gt_of_ne hx₁ with hx1_neg | hx1_pos
      · have hx2_pos : 0 < x₂ := by nlinarith
        have hneg := (inPCFVarietyNonDeg_one_three_neg m y₁ x₁ x₂ x₃).mpr hnd_orig
        rw [inPCFVarietyNonDeg_def, inPCFVariety_one_three_iff] at hneg
        have hgt' : |(-x₂) * (-x₁) + 1| < |-x₁ - -x₂| := by
          rw [neg_mul_neg, show -x₁ - -x₂ = -(x₁ - x₂) by ring, abs_neg]; exact hgt
        obtain ⟨t, ht, hm_eq, hcases⟩ :=
          one_three_case1_pos_neg hm hneg.1.1 hneg.1.2 hgt' (by omega) (by omega)
        refine ⟨t, ht, hm_eq, ?_⟩
        rcases hcases with ⟨hy, ha, hb, hc⟩ | ⟨hy, ha, hb, hc⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))
      · have hx2_neg : x₂ < 0 := by nlinarith
        obtain ⟨t, ht, hm_eq, hcases⟩ :=
          one_three_case1_pos_neg hm h1 h2 hgt hx1_pos hx2_neg
        refine ⟨t, ht, hm_eq, ?_⟩
        rcases hcases with hQ | hR
        · exact Or.inl hQ
        · exact Or.inr (Or.inr (Or.inl hR))
    · have hle : |x₁ - x₂| ≤ |x₂ * x₁ + 1| := not_lt.mp hgt
      have hfac : (2 * y₁ - x₃) * (x₂ * x₁ + 1) = x₁ - x₂ := by linear_combination h1
      have hden_ne : x₂ * x₁ + 1 ≠ 0 := fun h0 ↦ by
        have heq : x₁ = x₂ := by rw [h0, mul_zero] at hfac; omega
        subst heq; nlinarith [sq_nonneg x₁]
      have habs_diff : |2 * y₁ - x₃| ≤ 1 := by
        have hmul : |2 * y₁ - x₃| * |x₂ * x₁ + 1| ≤ 1 * |x₂ * x₁ + 1| := by
          rw [← abs_mul, hfac, one_mul]; exact hle
        exact le_of_mul_le_mul_right hmul (abs_pos.mpr hden_ne)
      have hdiff_cases : 2 * y₁ - x₃ = 1 ∨ 2 * y₁ - x₃ = -1 ∨ 2 * y₁ - x₃ = 0 := by
        have hlo : -1 ≤ 2 * y₁ - x₃ := neg_le_of_abs_le habs_diff
        have hhi : 2 * y₁ - x₃ ≤ 1 := le_of_abs_le habs_diff
        omega
      rcases hdiff_cases with hpos1 | hneg1 | hzero
      · right; right
        obtain ⟨t, hm_eq, hcases⟩ := one_three_case2_diff_one hx₁ hx₂ h1 h2 hpos1
        refine ⟨t, hm_eq, ?_⟩
        rcases hcases with hO | hLneg
        · exact Or.inl hO
        · exact Or.inr (Or.inr (Or.inr hLneg))
      · right; right
        have hneg := (inPCFVarietyNonDeg_one_three_neg m y₁ x₁ x₂ x₃).mpr hnd_orig
        rw [inPCFVarietyNonDeg_def, inPCFVariety_one_three_iff] at hneg
        obtain ⟨t, hm_eq, hcases⟩ := one_three_case2_diff_one (neg_ne_zero.mpr hx₁)
          (neg_ne_zero.mpr hx₂) hneg.1.1 hneg.1.2 (by omega)
        refine ⟨t, hm_eq, ?_⟩
        rcases hcases with ⟨hy, ha, hb, hc⟩ | ⟨hy, ha, hb, hc⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
      · left
        obtain ⟨s, t, hs, hm_eq, hy, hx1e, hx2e, hx3e⟩ :=
          one_three_case2_diff_zero hx₁ h1 h2 hzero
        exact ⟨s, t, hs, hm_eq, Or.inl ⟨hy, hx1e, hx2e, hx3e⟩⟩
  · have hP : ∀ (s t : ℤ), s ≠ 0 →
        InPCFVarietyNonDeg (polyM3 s t) [s + (4 * s ^ 2 + 1) * t]
          [2 * s, 2 * s, 2 * (s + (4 * s ^ 2 + 1) * t)] := fun s t hs ↦ by
      rw [inPCFVarietyNonDeg_def, inPCFVariety_one_three_iff, polyM3_def]
      refine ⟨⟨by ring, by ring⟩, fun a ha ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · omega
      · omega
      · have := s_add_four_sq_add_one_mul_ne_zero hs t; omega
    have hQ : ∀ t : ℤ, InPCFVarietyNonDeg (polyM3 0 t) [-2 + t] [1, -2, -1 + 2 * t] := fun t ↦ by
      rw [inPCFVarietyNonDeg_def, inPCFVariety_one_three_iff, polyM3_zero_left]
      refine ⟨⟨by ring, by ring⟩, fun a ha ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> omega
    have hR : ∀ t : ℤ, InPCFVarietyNonDeg (polyM3 0 t) [-1 + t] [2, -1, 1 + 2 * t] := fun t ↦ by
      rw [inPCFVarietyNonDeg_def, inPCFVariety_one_three_iff, polyM3_zero_left]
      refine ⟨⟨by ring, by ring⟩, fun a ha ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> omega
    have hO : ∀ t : ℤ, InPCFVarietyNonDeg (polyM3 1 t) [2 + 5 * t] [-2, 3, 3 + 10 * t] := fun t ↦ by
      rw [inPCFVarietyNonDeg_def, inPCFVariety_one_three_iff, polyM3_one_left]
      refine ⟨⟨by ring, by ring⟩, fun a ha ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> omega
    have hL : ∀ t : ℤ, InPCFVarietyNonDeg (polyM3 1 t) [1 + 5 * t] [3, -2, 3 + 10 * t] := fun t ↦ by
      rw [inPCFVarietyNonDeg_def, inPCFVariety_one_three_iff, polyM3_one_left]
      refine ⟨⟨by ring, by ring⟩, fun a ha ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> omega
    rintro (⟨s, t, hs, rfl, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ |
      ⟨t, _, rfl, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ |
      ⟨t, rfl, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩)
    · exact hP s t hs
    · exact (inPCFVarietyNonDeg_one_three_neg _ _ _ _ _).mpr (hP s t hs)
    · exact hQ t
    · exact (inPCFVarietyNonDeg_one_three_neg _ _ _ _ _).mpr (hQ t)
    · exact hR t
    · exact (inPCFVarietyNonDeg_one_three_neg _ _ _ _ _).mpr (hR t)
    · exact hO t
    · exact (inPCFVarietyNonDeg_one_three_neg _ _ _ _ _).mpr (hO t)
    · exact hL t
    · exact (inPCFVarietyNonDeg_one_three_neg _ _ _ _ _).mpr (hL t)

/-- Set-level determination of `V(√m)_{1,3}(ℤ)_nd` for `m ≠ 1`. -/
theorem pcfVarietyNonDeg_one_three_eq {m : ℤ} (hm : m ≠ 1) :
    {p : ℤ × ℤ × ℤ × ℤ | InPCFVarietyNonDeg m [p.1] [p.2.1, p.2.2.1, p.2.2.2]} =
      {p | ∃ s t : ℤ, s ≠ 0 ∧ m = polyM3 s t ∧
          (p = (s + (4 * s ^ 2 + 1) * t, 2 * s, 2 * s, 2 * (s + (4 * s ^ 2 + 1) * t)) ∨
            p = (-(s + (4 * s ^ 2 + 1) * t), -(2 * s), -(2 * s),
              -(2 * (s + (4 * s ^ 2 + 1) * t))))} ∪
      {p | ∃ t : ℤ, t ≠ 0 ∧ m = polyM3 0 t ∧
          (p = (-2 + t, 1, -2, -1 + 2 * t) ∨
            p = (-(-2 + t), -1, 2, -(-1 + 2 * t)) ∨
            p = (-1 + t, 2, -1, 1 + 2 * t) ∨
            p = (-(-1 + t), -2, 1, -(1 + 2 * t)))} ∪
      {p | ∃ t : ℤ, m = polyM3 1 t ∧
          (p = (2 + 5 * t, -2, 3, 3 + 10 * t) ∨
            p = (-(2 + 5 * t), 2, -3, -(3 + 10 * t)) ∨
            p = (1 + 5 * t, 3, -2, 3 + 10 * t) ∨
            p = (-(1 + 5 * t), -3, 2, -(3 + 10 * t)))} := by
  ext ⟨y₁, x₁, x₂, x₃⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, Prod.mk.injEq, or_assoc]
  exact inPCFVarietyNonDeg_one_three_iff_param hm y₁ x₁ x₂ x₃

/-- Minimal-period parametric characterization of `V(√m)_{1,3}(ℤ)_nd` for `m ≠ 1`: imposing
`HasMinimalPeriod [x₁, x₂, x₃]` excludes exactly `t = 0` from the first family. -/
theorem inPCFVarietyNonDeg_one_three_minPeriod_iff_param {m : ℤ} (hm : m ≠ 1)
    (y₁ x₁ x₂ x₃ : ℤ) :
    (InPCFVarietyNonDeg m [y₁] [x₁, x₂, x₃] ∧ HasMinimalPeriod [x₁, x₂, x₃]) ↔
      (∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ m = polyM3 s t ∧
        ((y₁ = s + (4 * s ^ 2 + 1) * t ∧ x₁ = 2 * s ∧ x₂ = 2 * s ∧
            x₃ = 2 * (s + (4 * s ^ 2 + 1) * t)) ∨
          (y₁ = -(s + (4 * s ^ 2 + 1) * t) ∧ x₁ = -(2 * s) ∧ x₂ = -(2 * s) ∧
            x₃ = -(2 * (s + (4 * s ^ 2 + 1) * t))))) ∨
      (∃ t : ℤ, t ≠ 0 ∧ m = polyM3 0 t ∧
        ((y₁ = -2 + t ∧ x₁ = 1 ∧ x₂ = -2 ∧ x₃ = -1 + 2 * t) ∨
          (y₁ = -(-2 + t) ∧ x₁ = -1 ∧ x₂ = 2 ∧ x₃ = -(-1 + 2 * t)) ∨
          (y₁ = -1 + t ∧ x₁ = 2 ∧ x₂ = -1 ∧ x₃ = 1 + 2 * t) ∨
          (y₁ = -(-1 + t) ∧ x₁ = -2 ∧ x₂ = 1 ∧ x₃ = -(1 + 2 * t)))) ∨
      (∃ t : ℤ, m = polyM3 1 t ∧
        ((y₁ = 2 + 5 * t ∧ x₁ = -2 ∧ x₂ = 3 ∧ x₃ = 3 + 10 * t) ∨
          (y₁ = -(2 + 5 * t) ∧ x₁ = 2 ∧ x₂ = -3 ∧ x₃ = -(3 + 10 * t)) ∨
          (y₁ = 1 + 5 * t ∧ x₁ = 3 ∧ x₂ = -2 ∧ x₃ = 3 + 10 * t) ∨
          (y₁ = -(1 + 5 * t) ∧ x₁ = -3 ∧ x₂ = 2 ∧ x₃ = -(3 + 10 * t)))) := by
  rw [inPCFVarietyNonDeg_one_three_iff_param hm, hasMinimalPeriod_triple_iff]
  constructor
  · rintro ⟨(⟨s, t, hs, hm_eq, hpts⟩ | h2 | h3), hmin⟩
    · refine Or.inl ⟨s, t, hs, ?_, hm_eq, hpts⟩
      rintro rfl
      rcases hpts with ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ <;> exact hmin ⟨rfl, by ring⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · rintro (⟨s, t, hs, ht, hm_eq, hpts⟩ | ⟨t, ht, hm_eq, hpts⟩ | ⟨t, hm_eq, hpts⟩)
    · refine ⟨Or.inl ⟨s, t, hs, hm_eq, hpts⟩, ?_⟩
      rcases hpts with ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩
      · rintro ⟨_, h23⟩
        have hzero : 2 * (4 * s ^ 2 + 1) * t = 0 := by linear_combination -h23
        have hpos : 2 * (4 * s ^ 2 + 1) ≠ 0 := by positivity
        exact ht ((mul_eq_zero.mp hzero).resolve_left hpos)
      · rintro ⟨_, h23⟩
        have hzero : 2 * (4 * s ^ 2 + 1) * t = 0 := by linear_combination h23
        have hpos : 2 * (4 * s ^ 2 + 1) ≠ 0 := by positivity
        exact ht ((mul_eq_zero.mp hzero).resolve_left hpos)
    · refine ⟨Or.inr (Or.inl ⟨t, ht, hm_eq, hpts⟩), ?_⟩
      rcases hpts with ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ |
          ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ <;> omega
    · refine ⟨Or.inr (Or.inr ⟨t, hm_eq, hpts⟩), ?_⟩
      rcases hpts with ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ |
          ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ <;> omega

/-- Existence criterion for non-degenerate integer points on `V(√m)_{1,3}` for `m ≠ 1`. -/
theorem exists_inPCFVarietyNonDeg_one_three_iff {m : ℤ} (hm : m ≠ 1) :
    (∃ y₁ x₁ x₂ x₃ : ℤ, InPCFVarietyNonDeg m [y₁] [x₁, x₂, x₃]) ↔
      ∃ s t : ℤ, (s ≠ 0 ∨ t ≠ 0) ∧ m = polyM3 s t := by
  constructor
  · rintro ⟨y₁, x₁, x₂, x₃, h⟩
    rw [inPCFVarietyNonDeg_one_three_iff_param hm] at h
    rcases h with ⟨s, t, hs, hm_eq, _⟩ | ⟨t, ht, hm_eq, _⟩ | ⟨t, hm_eq, _⟩
    · exact ⟨s, t, Or.inl hs, hm_eq⟩
    · exact ⟨0, t, Or.inr ht, hm_eq⟩
    · exact ⟨1, t, Or.inl one_ne_zero, hm_eq⟩
  · rintro ⟨s, t, hst, hm_eq⟩
    by_cases hs : s = 0
    · subst hs
      have ht : t ≠ 0 := hst.resolve_left (not_not.mpr rfl)
      refine ⟨-2 + t, 1, -2, -1 + 2 * t, ?_⟩
      rw [inPCFVarietyNonDeg_one_three_iff_param hm]
      exact Or.inr (Or.inl ⟨t, ht, hm_eq, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)
    · refine ⟨s + (4 * s ^ 2 + 1) * t, 2 * s, 2 * s, 2 * (s + (4 * s ^ 2 + 1) * t), ?_⟩
      rw [inPCFVarietyNonDeg_one_three_iff_param hm]
      exact Or.inl ⟨s, t, hs, hm_eq, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Existence criterion for minimal-period non-degenerate integer points on `V(√m)_{1,3}` for
`m ≠ 1`: coincides with `∃ s t, (s ≠ 0 ∨ t ≠ 0) ∧ m = polyM3 s t` because `polyM3 s 0 = polyM3 0 s`
is covered by the minimal-period family at `s = 0`. -/
theorem exists_inPCFVarietyNonDeg_one_three_minPeriod_iff {m : ℤ} (hm : m ≠ 1) :
    (∃ y₁ x₁ x₂ x₃ : ℤ,
        InPCFVarietyNonDeg m [y₁] [x₁, x₂, x₃] ∧ HasMinimalPeriod [x₁, x₂, x₃]) ↔
      ∃ s t : ℤ, (s ≠ 0 ∨ t ≠ 0) ∧ m = polyM3 s t := by
  constructor
  · rintro ⟨y₁, x₁, x₂, x₃, h, _⟩
    exact (exists_inPCFVarietyNonDeg_one_three_iff hm).mp ⟨y₁, x₁, x₂, x₃, h⟩
  · rintro ⟨s, t, hst, hm_eq⟩
    by_cases hs : s = 0
    · subst hs
      have ht : t ≠ 0 := hst.resolve_left (not_not.mpr rfl)
      refine ⟨-2 + t, 1, -2, -1 + 2 * t, ?_⟩
      rw [inPCFVarietyNonDeg_one_three_minPeriod_iff_param hm]
      exact Or.inr (Or.inl ⟨t, ht, hm_eq, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)
    · by_cases ht : t = 0
      · subst ht
        have hm_eq' : m = polyM3 0 s := by simpa [polyM3_zero_right, polyM3_zero_left] using hm_eq
        refine ⟨-2 + s, 1, -2, -1 + 2 * s, ?_⟩
        rw [inPCFVarietyNonDeg_one_three_minPeriod_iff_param hm]
        exact Or.inr (Or.inl ⟨s, hs, hm_eq', Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)
      · refine ⟨s + (4 * s ^ 2 + 1) * t, 2 * s, 2 * s, 2 * (s + (4 * s ^ 2 + 1) * t), ?_⟩
        rw [inPCFVarietyNonDeg_one_three_minPeriod_iff_param hm]
        exact Or.inl ⟨s, t, hs, ht, hm_eq, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

end OneThree

/-! ### Compiled-Source Discrepancy Counterexample Witnesses -/

section ErrataWitnesses

private lemma int_dvd_prime_cases {p t : ℤ} (hp : Nat.Prime p.natAbs) (hp_pos : 0 < p)
    (hdvd : t ∣ p) : t = 1 ∨ t = -1 ∨ t = p ∨ t = -p := by
  have hnat : t.natAbs ∣ p.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
  rcases hp.eq_one_or_self_of_dvd t.natAbs hnat with h1 | hp'
  · rcases Int.natAbs_eq t with ht | ht <;> omega
  · have hp_abs : (p.natAbs : ℤ) = p := Int.natAbs_of_nonneg hp_pos.le
    rcases Int.natAbs_eq t with ht | ht <;> omega

private lemma int_sq_ne_of_between (n a : ℤ) (s : ℤ) (ha : 0 ≤ a)
    (h1 : a ^ 2 < n) (h2 : n < (a + 1) ^ 2) : s ^ 2 ≠ n := by
  intro hs
  have hlt1 : a < |s| := by nlinarith [sq_abs s, abs_nonneg s]
  have hlt2 : |s| < a + 1 := by nlinarith [sq_abs s, abs_nonneg s]
  omega

/-- Witness that the first set in the printed `(1, 3)` classification omits `t = 0, s ≠ 0`:
for positive square-free `m = 2 = polyM3 1 0`, `(1, 2, 2, 2) ∈ V(√2)_{1,3}(ℤ)_nd` fails to
appear in any of the three families when the first family restricts to `s ≠ 0 ∧ t ≠ 0`. -/
theorem counterexample_13effective_t_zero :
    Squarefree (2 : ℤ) ∧ (2 : ℤ) = polyM3 1 0 ∧ InPCFVarietyNonDeg (2 : ℤ) [1] [2, 2, 2] ∧
      ¬ ((∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ (2 : ℤ) = polyM3 s t ∧
          (((1 : ℤ) = s + (4 * s ^ 2 + 1) * t ∧ (2 : ℤ) = 2 * s ∧ (2 : ℤ) = 2 * s ∧
              (2 : ℤ) = 2 * (s + (4 * s ^ 2 + 1) * t)) ∨
            ((1 : ℤ) = -(s + (4 * s ^ 2 + 1) * t) ∧ (2 : ℤ) = -(2 * s) ∧ (2 : ℤ) = -(2 * s) ∧
              (2 : ℤ) = -(2 * (s + (4 * s ^ 2 + 1) * t))))) ∨
        (∃ t : ℤ, t ≠ 0 ∧ (2 : ℤ) = polyM3 0 t ∧
          (((1 : ℤ) = -2 + t ∧ (2 : ℤ) = 1 ∧ (2 : ℤ) = -2 ∧ (2 : ℤ) = -1 + 2 * t) ∨
            ((1 : ℤ) = -(-2 + t) ∧ (2 : ℤ) = -1 ∧ (2 : ℤ) = 2 ∧ (2 : ℤ) = -(-1 + 2 * t)) ∨
            ((1 : ℤ) = -1 + t ∧ (2 : ℤ) = 2 ∧ (2 : ℤ) = -1 ∧ (2 : ℤ) = 1 + 2 * t) ∨
            ((1 : ℤ) = -(-1 + t) ∧ (2 : ℤ) = -2 ∧ (2 : ℤ) = 1 ∧ (2 : ℤ) = -(1 + 2 * t)))) ∨
        (∃ t : ℤ, ((2 : ℤ) = polyM3 1 t ∨ (2 : ℤ) = polyM3 (-1) t) ∧
          (((1 : ℤ) = 2 + 5 * t ∧ (2 : ℤ) = -2 ∧ (2 : ℤ) = 3 ∧ (2 : ℤ) = 3 + 10 * t) ∨
            ((1 : ℤ) = -(2 + 5 * t) ∧ (2 : ℤ) = 2 ∧ (2 : ℤ) = -3 ∧ (2 : ℤ) = -(3 + 10 * t)) ∨
            ((1 : ℤ) = 1 + 5 * t ∧ (2 : ℤ) = 3 ∧ (2 : ℤ) = -2 ∧ (2 : ℤ) = 3 + 10 * t) ∨
            ((1 : ℤ) = -(1 + 5 * t) ∧ (2 : ℤ) = -3 ∧ (2 : ℤ) = 2 ∧ (2 : ℤ) = -(3 + 10 * t))))) := by
  refine ⟨Int.prime_two.squarefree, by rw [polyM3_zero_right]; norm_num, ?_, ?_⟩
  · rw [inPCFVarietyNonDeg_one_three_iff_param (by norm_num)]
    exact Or.inl ⟨1, 0, one_ne_zero, by rw [polyM3_zero_right]; norm_num,
      Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · rintro (⟨s, t, _, ht, _, ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩⟩ |
        ⟨t, _, _, h⟩ | ⟨t, _, h⟩)
    · have hs : s = 1 := by omega
      subst hs; omega
    · have hs : s = -1 := by omega
      subst hs; omega
    · rcases h with ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _, _⟩ <;> norm_num at h
    · rcases h with ⟨_, h, _, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ <;> norm_num at h

/-- Witness that `polyM3 (-1) t` fails in the third `(1, 3)` family: at `t = 1`,
`polyM3 (-1) 1 = 13` is positive square-free, yet neither `(2 + 5t, -2, 3, 3 + 10t)` nor
`(1 + 5t, 3, -2, 3 + 10t)` lies on `V(√13)_{1,3}` (both lie on `V(√41)_{1,3}` where
`41 = polyM3 1 1`). -/
theorem counterexample_13effective_neg_one :
    Squarefree (13 : ℤ) ∧ polyM3 (-1) 1 = 13 ∧ polyM3 1 1 = 41 ∧
      ¬ InPCFVariety (13 : ℤ) [2 + 5 * 1] [-2, 3, 3 + 10 * 1] ∧
      ¬ InPCFVariety (13 : ℤ) [1 + 5 * 1] [3, -2, 3 + 10 * 1] ∧
      InPCFVarietyNonDeg (41 : ℤ) [2 + 5 * 1] [-2, 3, 3 + 10 * 1] ∧
      InPCFVarietyNonDeg (41 : ℤ) [1 + 5 * 1] [3, -2, 3 + 10 * 1] := by
  have h13_sqf : Squarefree (13 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (13 : ℤ).natAbs)).squarefree
  refine ⟨h13_sqf, by rw [polyM3_neg_one_left]; norm_num, by rw [polyM3_one_left]; norm_num,
    ?_, ?_, ?_, ?_⟩
  · rw [inPCFVariety_one_three_iff]; norm_num
  · rw [inPCFVariety_one_three_iff]; norm_num
  · rw [inPCFVarietyNonDeg_one_three_iff_param (by norm_num)]
    exact Or.inr (Or.inr ⟨1, by rw [polyM3_one_left]; norm_num, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)
  · rw [inPCFVarietyNonDeg_one_three_iff_param (by norm_num)]
    exact Or.inr (Or.inr ⟨1, by rw [polyM3_one_left]; norm_num,
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩)

/-- Witness that nonzero parameter constraints are required for `(1, 2)` existence:
`13 = polyM2 0 13` is positive square-free, yet `V(√13)_{1,2}(ℤ)_nd` is empty. -/
theorem counterexample_iffcondition_zero_param :
    Squarefree (13 : ℤ) ∧ (13 : ℤ) = polyM2 0 13 ∧
      ¬ ∃ y₁ x₁ x₂ : ℤ, InPCFVarietyNonDeg (13 : ℤ) [y₁] [x₁, x₂] := by
  have h13_prime : Nat.Prime (13 : ℤ).natAbs := by decide
  refine ⟨(Int.prime_iff_natAbs_prime.mpr h13_prime).squarefree,
    by rw [polyM2_def]; norm_num, ?_⟩
  rw [exists_inPCFVarietyNonDeg_one_two_iff]
  rintro ⟨s, t, hs, _, hm | hm⟩
  · rw [polyM2_def] at hm
    have hdvd : t ∣ 13 := ⟨s ^ 2 * t + 1, by linarith⟩
    rcases int_dvd_prime_cases h13_prime (by norm_num) hdvd with rfl | rfl | rfl | rfl
    · exact int_sq_ne_of_between 12 3 s (by norm_num) (by norm_num) (by norm_num) (by linarith)
    · exact int_sq_ne_of_between 14 3 s (by norm_num) (by norm_num) (by norm_num) (by linarith)
    · exact hs (sq_eq_zero_iff.mp (by linarith : s ^ 2 = 0))
    · omega
  · rw [polyM2Prime_def] at hm
    have hdvd : t ∣ 13 := ⟨s ^ 2 * t + 2, by linarith⟩
    rcases int_dvd_prime_cases h13_prime (by norm_num) hdvd with rfl | rfl | rfl | rfl
    · exact int_sq_ne_of_between 11 3 s (by norm_num) (by norm_num) (by norm_num) (by linarith)
    · exact int_sq_ne_of_between 15 3 s (by norm_num) (by norm_num) (by norm_num) (by linarith)
    · nlinarith [sq_nonneg s]
    · omega

/-- Witness that under the minimal-period convention for `(1, 2)`, `t = 1` must be excluded from
`polyM2`: `5 = polyM2 2 1` is positive square-free, yet `V(√5)_{1,2}(ℤ)_nd` contains no point
with minimal period `2`. -/
theorem counterexample_iffcondition_minperiod_two :
    Squarefree (5 : ℤ) ∧ (5 : ℤ) = polyM2 2 1 ∧
      ¬ ∃ y₁ x₁ x₂ : ℤ, InPCFVarietyNonDeg (5 : ℤ) [y₁] [x₁, x₂] ∧ HasMinimalPeriod [x₁, x₂] := by
  have h5_prime : Nat.Prime (5 : ℤ).natAbs := by decide
  refine ⟨(Int.prime_iff_natAbs_prime.mpr h5_prime).squarefree,
    by rw [polyM2_def]; norm_num, ?_⟩
  rw [exists_inPCFVarietyNonDeg_one_two_minPeriod_iff]
  rintro ⟨s, t, hs, _, ⟨ht1, hm⟩ | hm⟩
  · rw [polyM2_def] at hm
    have hdvd : t ∣ 5 := ⟨s ^ 2 * t + 1, by linarith⟩
    rcases int_dvd_prime_cases h5_prime (by norm_num) hdvd with rfl | rfl | rfl | rfl
    · exact ht1 rfl
    · exact int_sq_ne_of_between 6 2 s (by norm_num) (by norm_num) (by norm_num) (by linarith)
    · exact hs (sq_eq_zero_iff.mp (by linarith : s ^ 2 = 0))
    · omega
  · rw [polyM2Prime_def] at hm
    have hdvd : t ∣ 5 := ⟨s ^ 2 * t + 2, by linarith⟩
    rcases int_dvd_prime_cases h5_prime (by norm_num) hdvd with rfl | rfl | rfl | rfl
    · exact int_sq_ne_of_between 3 1 s (by norm_num) (by norm_num) (by norm_num) (by linarith)
    · exact int_sq_ne_of_between 7 2 s (by norm_num) (by norm_num) (by norm_num) (by linarith)
    · nlinarith [sq_nonneg s]
    · omega

end ErrataWitnesses

end Papers.arxiv_2208_08347
