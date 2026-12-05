module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Kobayashi, "Optimal General Factor
   Problem and Jump System Intersection", arXiv:2209.00779, https://arxiv.org/abs/2209.00779.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jump Systems, `(SBO-JUMP)`, `(SBO-M-JUMP)`, and `(M-JUMP)`

Core vector, step, jump-system, and exchange-axiom definitions and Section 1 & 5 structural
implications for Yusuke Kobayashi, *Optimal General Factor Problem and Jump System Intersection*
(`arXiv:2209.00779`).

## Main definitions

- `charVec`, `l1Norm`, `dotInt`: characteristic vectors `χ_v`, `ℓ₁`-norm, integer inner product.
- `IsStep`, `IsJumpSystem`, `IsConstantParity` (`main.tex` §1.2–§1.3).
- `HasGapOfLength`, `NoGapGtOne` (`main.tex` §1.1–§1.2).
- `IsTwoStepDecomp`, `IsSBOJumpSystem` (`(SBO-JUMP)`, `main.tex:191-200`).
- `IsSBOMJump` (`(SBO-M-JUMP)`, `main.tex:1045-1052`) and `IsMJump` (`(M-JUMP)`, `rem:mjump`).

## Main results

- `isJumpSystem_oneDim_iff_noGapGtOne`, `isJumpSystem_pi` (`main.tex:160-162`).
- `IsSBOJumpSystem.isJumpSystem`, `IsSBOJumpSystem.isConstantParity` (`main.tex:201-206`).
- `IsSBOMJump.isSBOJumpSystem`, `IsSBOJumpSystem.isSBOMJump_dotInt` (`main.tex:1057`).
- `IsSBOMJump.isMJump` (`rem:mjump`, `main.tex:1137-1160`).
-/

public section

namespace Papers.arxiv_2209_00779

section CharVec

variable {V : Type*}

/-- Standard unit characteristic vector `χ_v ∈ ℤ^V` (`main.tex:316`). -/
def charVec [DecidableEq V] (v : V) : V → ℤ :=
  fun u ↦ if u = v then 1 else 0

@[simp]
theorem charVec_self [DecidableEq V] (v : V) : charVec v v = 1 := by
  simp [charVec]

@[simp]
theorem charVec_of_ne [DecidableEq V] {u v : V} (h : u ≠ v) : charVec v u = 0 := by
  simp [charVec, h]

theorem charVec_apply [DecidableEq V] (v u : V) : charVec v u = if u = v then 1 else 0 := by
  rfl

theorem charVec_nonneg [DecidableEq V] (v u : V) : 0 ≤ charVec v u := by
  rw [charVec_apply]; split_ifs <;> omega

end CharVec

section L1AndDot

variable {V : Type*} [Fintype V]

/-- The `ℓ₁`-norm `‖x‖₁ = ∑ v, |x v|` on `V → ℤ`, valued in `ℕ`. -/
def l1Norm (x : V → ℤ) : ℕ :=
  ∑ v : V, (x v).natAbs

/-- The inner product `cᵀ x = ∑ v, c v * x v` on `V → ℤ`. -/
def dotInt (c x : V → ℤ) : ℤ :=
  ∑ v : V, c v * x v

theorem l1Norm_eq_sum (x : V → ℤ) : l1Norm x = ∑ v : V, (x v).natAbs := by rfl

theorem dotInt_eq_sum (c x : V → ℤ) : dotInt c x = ∑ v : V, c v * x v := by rfl

theorem dotInt_add_right (c x y : V → ℤ) : dotInt c (x + y) = dotInt c x + dotInt c y := by
  simp only [dotInt, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dotInt_sub_right (c x y : V → ℤ) : dotInt c (x - y) = dotInt c x - dotInt c y := by
  simp only [dotInt, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dotInt_sum_right {ι : Type*} (s : Finset ι) (c : V → ℤ) (f : ι → V → ℤ) :
    dotInt c (∑ i ∈ s, f i) = ∑ i ∈ s, dotInt c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dotInt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dotInt_add_right, ih]

@[simp]
theorem l1Norm_zero : l1Norm (0 : V → ℤ) = 0 := by
  simp [l1Norm]

@[simp]
theorem l1Norm_neg (x : V → ℤ) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm]

theorem l1Norm_sub_comm (x y : V → ℤ) : l1Norm (x - y) = l1Norm (y - x) := by
  rw [← l1Norm_neg, neg_sub]

theorem l1Norm_eq_zero_iff {x : V → ℤ} : l1Norm x = 0 ↔ x = 0 := by
  simp only [l1Norm, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    Int.natAbs_eq_zero, funext_iff, Pi.zero_apply]

theorem l1Norm_pos_of_ne_zero {x : V → ℤ} (hx : x ≠ 0) : 0 < l1Norm x :=
  Nat.pos_of_ne_zero fun h ↦ hx (l1Norm_eq_zero_iff.mp h)

theorem l1Norm_add_le (x y : V → ℤ) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  calc
    l1Norm (x + y) = ∑ v : V, (x v + y v).natAbs := rfl
    _ ≤ ∑ v : V, ((x v).natAbs + (y v).natAbs) :=
      Finset.sum_le_sum fun v _ ↦ Int.natAbs_add_le (x v) (y v)
    _ = l1Norm x + l1Norm y := Finset.sum_add_distrib

theorem l1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → V → ℤ) :
    l1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

@[simp]
theorem l1Norm_charVec [DecidableEq V] (v : V) : l1Norm (charVec v) = 1 := by
  unfold l1Norm charVec
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ huv; simp [huv]
  · intro hv; exact absurd (Finset.mem_univ v) hv

theorem l1Norm_two_charVec [DecidableEq V] (v : V) : l1Norm (charVec v + charVec v) = 2 := by
  unfold l1Norm charVec
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ huv; simp [huv]
  · intro hv; exact absurd (Finset.mem_univ v) hv

theorem l1Norm_charVec_add_charVec [DecidableEq V] (u v : V) :
    l1Norm (charVec u + charVec v) = 2 := by
  by_cases huv : u = v
  · subst huv; exact l1Norm_two_charVec u
  · unfold l1Norm charVec
    rw [Finset.sum_eq_add u v huv]
    · simp [huv, Ne.symm huv]
    · intro w _ hw; simp [hw.1, hw.2]
    · intro hu; exact absurd (Finset.mem_univ u) hu
    · intro hv; exact absurd (Finset.mem_univ v) hv

theorem l1Norm_charVec_sub_charVec [DecidableEq V] {u v : V} (huv : u ≠ v) :
    l1Norm (charVec u - charVec v) = 2 := by
  unfold l1Norm charVec
  rw [Finset.sum_eq_add u v huv]
  · simp [huv, Ne.symm huv]
  · intro w _ hw; simp [hw.1, hw.2]
  · intro hu; exact absurd (Finset.mem_univ u) hu
  · intro hv; exact absurd (Finset.mem_univ v) hv

theorem l1Norm_eq_one_iff [DecidableEq V] {s : V → ℤ} :
    l1Norm s = 1 ↔ ∃ v : V, s = charVec v ∨ s = -charVec v := by
  constructor
  · intro hs
    have hne : ∃ v : V, (s v).natAbs ≠ 0 := by
      by_contra h
      push Not at h
      have : l1Norm s = 0 := Finset.sum_eq_zero fun v _ ↦ h v
      omega
    obtain ⟨v, hv⟩ := hne
    have hv_le : (s v).natAbs ≤ l1Norm s :=
      Finset.single_le_sum (f := fun u ↦ (s u).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    have hv1 : (s v).natAbs = 1 := by omega
    have hother : ∀ u : V, u ≠ v → s u = 0 := by
      intro u huv
      have hsum : (s v).natAbs + (s u).natAbs ≤ l1Norm s := by
        have hsub : ({v, u} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset (f := fun w ↦ (s w).natAbs) hsub
        rw [Finset.sum_pair huv.symm] at hle
        exact hle
      exact Int.natAbs_eq_zero.mp (by omega)
    rcases Int.natAbs_eq_iff.mp hv1 with h1 | h1
    · refine ⟨v, Or.inl ?_⟩
      funext u
      by_cases huv : u = v
      · subst huv; simp [h1]
      · simp [hother u huv, huv]
    · refine ⟨v, Or.inr ?_⟩
      funext u
      by_cases huv : u = v
      · subst huv; simp [h1]
      · simp [hother u huv, huv]
  · rintro ⟨v, rfl | rfl⟩
    · exact l1Norm_charVec v
    · simp

theorem l1Norm_eq_two_of_nonneg_iff [DecidableEq V] {p : V → ℤ} (hnn : ∀ v, 0 ≤ p v) :
    l1Norm p = 2 ↔ ∃ a b : V, p = charVec a + charVec b := by
  constructor
  · intro hp
    have hne : ∃ a : V, 0 < (p a).natAbs := by
      by_contra h
      push Not at h
      have : l1Norm p = 0 := Finset.sum_eq_zero fun v _ ↦ by have := h v; omega
      omega
    obtain ⟨a, ha⟩ := hne
    have ha_le : (p a).natAbs ≤ 2 := by
      rw [← hp]
      exact Finset.single_le_sum (f := fun u ↦ (p u).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
    by_cases ha2 : (p a).natAbs = 2
    · refine ⟨a, a, ?_⟩
      funext u
      by_cases hua : u = a
      · subst hua
        have hpa : p u = 2 := by have := hnn u; omega
        simp [hpa]
      · have hsum : (p a).natAbs + (p u).natAbs ≤ l1Norm p := by
          have hsub : ({a, u} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset (f := fun w ↦ (p w).natAbs) hsub
          rw [Finset.sum_pair (Ne.symm hua)] at hle
          exact hle
        have hpu : p u = 0 := Int.natAbs_eq_zero.mp (by omega)
        simp [hpu, hua]
    · have ha1 : (p a).natAbs = 1 := by omega
      have hne2 : ∃ b : V, b ≠ a ∧ 0 < (p b).natAbs := by
        by_contra h
        push Not at h
        have : l1Norm p = (p a).natAbs := by
          unfold l1Norm
          rw [Finset.sum_eq_single a]
          · intro u _ hua; have := h u hua; omega
          · intro ha'; exact absurd (Finset.mem_univ a) ha'
        omega
      obtain ⟨b, hba, hb⟩ := hne2
      have hsum_ab : (p a).natAbs + (p b).natAbs ≤ l1Norm p := by
        have hsub : ({a, b} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset (f := fun w ↦ (p w).natAbs) hsub
        rw [Finset.sum_pair hba.symm] at hle
        exact hle
      have hb1 : (p b).natAbs = 1 := by omega
      refine ⟨a, b, ?_⟩
      funext u
      by_cases hua : u = a
      · subst hua
        have hpa : p u = 1 := by have := hnn u; omega
        simp [hpa, hba.symm]
      · by_cases hub : u = b
        · subst hub
          have hpb : p u = 1 := by have := hnn u; omega
          simp [hpb, hba]
        · have hsub : ({a, b, u} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset (f := fun w ↦ (p w).natAbs) hsub
          have hab' : a ∉ ({b, u} : Finset V) := by simp [hba.symm, Ne.symm hua]
          have hbu' : b ∉ ({u} : Finset V) := by simp [Ne.symm hub]
          rw [Finset.sum_insert hab', Finset.sum_insert hbu', Finset.sum_singleton] at hle
          have hle' : (p a).natAbs + ((p b).natAbs + (p u).natAbs) ≤ l1Norm p := hle
          have hpu : p u = 0 := Int.natAbs_eq_zero.mp (by omega)
          simp [hpu, hua, hub]
  · rintro ⟨a, b, rfl⟩
    exact l1Norm_charVec_add_charVec a b

theorem even_l1Norm_iff_even_sum (x : V → ℤ) :
    Even (l1Norm x) ↔ Even (∑ v : V, x v) := by
  have hparity : ∀ z : ℤ, ((z.natAbs : ℤ) - z) % 2 = 0 := fun z ↦ by
    cases Int.natAbs_eq z with
    | inl h => omega
    | inr h => omega
  have hsum : (((l1Norm x : ℕ) : ℤ) - ∑ v : V, x v) % 2 = 0 := by
    have h1 : (((l1Norm x : ℕ) : ℤ) - ∑ v : V, x v) = ∑ v : V, ((x v).natAbs - x v) := by
      simp only [l1Norm, Nat.cast_sum, Finset.sum_sub_distrib]
    rw [h1]
    exact Int.emod_eq_zero_of_dvd (Finset.dvd_sum fun v _ ↦ Int.dvd_of_emod_eq_zero (hparity (x v)))
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero (show (∑ v : V, x v) % 2 = 0 by omega)
    exact ⟨m, by omega⟩
  · rintro ⟨k, hk⟩
    have h2 : ((l1Norm x : ℕ) : ℤ) % 2 = 0 := by omega
    exact ⟨l1Norm x / 2, by omega⟩

end L1AndDot

section JumpSystems

variable {V : Type*} [Fintype V]

/-- `s` is an `(x, y)`-step (`main.tex:150-151`): `‖s‖₁ = 1` and `‖(x + s) - y‖₁ = ‖x - y‖₁ - 1`. -/
def IsStep (x y s : V → ℤ) : Prop :=
  l1Norm s = 1 ∧ l1Norm (x + s - y) + 1 = l1Norm (x - y)

theorem isStep_iff_charVec [DecidableEq V] {x y s : V → ℤ} :
    IsStep x y s ↔ ∃ v : V, (s = charVec v ∧ x v < y v) ∨ (s = -charVec v ∧ y v < x v) := by
  constructor
  · rintro ⟨hs1, hdec⟩
    obtain ⟨v, rfl | rfl⟩ := l1Norm_eq_one_iff.mp hs1
    · refine ⟨v, Or.inl ⟨rfl, ?_⟩⟩
      have h1 : l1Norm (x + charVec v - y) =
          (x v + 1 - y v).natAbs + ∑ u ∈ Finset.univ.erase v, ((x - y) u).natAbs := by
        unfold l1Norm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        congr 1
        · simp
        · exact Finset.sum_congr rfl fun u hu ↦ by simp [Finset.ne_of_mem_erase hu]
      have h2 : l1Norm (x - y) =
          (x v - y v).natAbs + ∑ u ∈ Finset.univ.erase v, ((x - y) u).natAbs := by
        unfold l1Norm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        rfl
      omega
    · refine ⟨v, Or.inr ⟨rfl, ?_⟩⟩
      have h1 : l1Norm (x + -charVec v - y) =
          (x v - 1 - y v).natAbs + ∑ u ∈ Finset.univ.erase v, ((x - y) u).natAbs := by
        unfold l1Norm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        congr 1
        · simp [sub_eq_add_neg, add_assoc]
        · exact Finset.sum_congr rfl fun u hu ↦ by simp [Finset.ne_of_mem_erase hu]
      have h2 : l1Norm (x - y) =
          (x v - y v).natAbs + ∑ u ∈ Finset.univ.erase v, ((x - y) u).natAbs := by
        unfold l1Norm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        rfl
      omega
  · rintro ⟨v, ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩⟩
    · refine ⟨l1Norm_charVec v, ?_⟩
      have h1 : l1Norm (x + charVec v - y) =
          (x v + 1 - y v).natAbs + ∑ u ∈ Finset.univ.erase v, ((x - y) u).natAbs := by
        unfold l1Norm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        congr 1
        · simp
        · exact Finset.sum_congr rfl fun u hu ↦ by simp [Finset.ne_of_mem_erase hu]
      have h2 : l1Norm (x - y) =
          (x v - y v).natAbs + ∑ u ∈ Finset.univ.erase v, ((x - y) u).natAbs := by
        unfold l1Norm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        rfl
      omega
    · refine ⟨by simp, ?_⟩
      have h1 : l1Norm (x + -charVec v - y) =
          (x v - 1 - y v).natAbs + ∑ u ∈ Finset.univ.erase v, ((x - y) u).natAbs := by
        unfold l1Norm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        congr 1
        · simp [sub_eq_add_neg, add_assoc]
        · exact Finset.sum_congr rfl fun u hu ↦ by simp [Finset.ne_of_mem_erase hu]
      have h2 : l1Norm (x - y) =
          (x v - y v).natAbs + ∑ u ∈ Finset.univ.erase v, ((x - y) u).natAbs := by
        unfold l1Norm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        rfl
      omega

/-- A jump system (`(JUMP)`, `main.tex:152-157`). -/
def IsJumpSystem (J : Set (V → ℤ)) : Prop :=
  J.Nonempty ∧ ∀ x ∈ J, ∀ y ∈ J, ∀ s : V → ℤ,
    IsStep x y s → x + s ∈ J ∨ ∃ t : V → ℤ, IsStep (x + s) y t ∧ x + s + t ∈ J

theorem isJumpSystem_iff {J : Set (V → ℤ)} :
    IsJumpSystem J ↔ J.Nonempty ∧ ∀ x ∈ J, ∀ y ∈ J, ∀ s : V → ℤ,
      IsStep x y s → x + s ∈ J ∨ ∃ t : V → ℤ, IsStep (x + s) y t ∧ x + s + t ∈ J := Iff.rfl

/-- A set `J ⊆ ℤ^V` has constant parity (`main.tex:205-206`). -/
def IsConstantParity (J : Set (V → ℤ)) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, Even (∑ v : V, (y v - x v))

theorem isConstantParity_iff {J : Set (V → ℤ)} :
    IsConstantParity J ↔ ∀ x ∈ J, ∀ y ∈ J, Even (∑ v : V, (y v - x v)) := Iff.rfl

/-- A subset `S ⊆ ℤ` has a gap of length `p` (`main.tex:122-123`). -/
def HasGapOfLength (S : Set ℤ) (p : ℕ) : Prop :=
  ∃ α ∈ S, (∀ k : ℕ, 1 ≤ k → k ≤ p → α + (k : ℤ) ∉ S) ∧ α + ((p + 1 : ℕ) : ℤ) ∈ S

theorem hasGapOfLength_iff {S : Set ℤ} {p : ℕ} :
    HasGapOfLength S p ↔
      ∃ α ∈ S, (∀ k : ℕ, 1 ≤ k → k ≤ p → α + (k : ℤ) ∉ S) ∧ α + ((p + 1 : ℕ) : ℤ) ∈ S := Iff.rfl

/-- A subset `S ⊆ ℤ` has no gap of length more than one (`main.tex:121-123`). -/
def NoGapGtOne (S : Set ℤ) : Prop :=
  ∀ p : ℕ, 2 ≤ p → ¬ HasGapOfLength S p

theorem noGapGtOne_iff {S : Set ℤ} :
    NoGapGtOne S ↔ ∀ p : ℕ, 2 ≤ p → ¬ HasGapOfLength S p := Iff.rfl

theorem NoGapGtOne.mem_or_mem_of_le {S : Set ℤ} (hS : NoGapGtOne S) {a b : ℤ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a + 2 ≤ b) : a + 1 ∈ S ∨ a + 2 ∈ S := by
  classical
  by_contra h
  push Not at h
  have hne : ∃ d : ℕ, 0 < d ∧ a + (d : ℤ) ∈ S :=
    ⟨(b - a).toNat, by omega, by convert hb using 1; omega⟩
  set d := Nat.find hne
  have hd_spec : 0 < d ∧ a + (d : ℤ) ∈ S := Nat.find_spec hne
  have hd_min : ∀ m < d, 0 < m → a + (m : ℤ) ∉ S := fun m hm hpos hmem ↦
    Nat.find_min hne hm ⟨hpos, hmem⟩
  have hd_ge3 : 3 ≤ d := by
    by_contra hlt
    have h12 : d = 1 ∨ d = 2 := by omega
    rcases h12 with hd1 | hd2
    · exact h.1 (by rw [hd1] at hd_spec; simpa using hd_spec.2)
    · exact h.2 (by rw [hd2] at hd_spec; simpa using hd_spec.2)
  refine hS (d - 1) (by omega) ⟨a, ha, ?_, ?_⟩
  · intro k hk1 hkp
    exact hd_min k (by omega) (by omega)
  · convert hd_spec.2 using 2; omega

theorem NoGapGtOne.sub_mem_or_mem_of_le {S : Set ℤ} (hS : NoGapGtOne S) {a b : ℤ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a + 2 ≤ b) : b - 1 ∈ S ∨ b - 2 ∈ S := by
  classical
  by_contra h
  push Not at h
  have hne : ∃ d : ℕ, 0 < d ∧ b - (d : ℤ) ∈ S :=
    ⟨(b - a).toNat, by omega, by convert ha using 1; omega⟩
  set d := Nat.find hne
  have hd_spec : 0 < d ∧ b - (d : ℤ) ∈ S := Nat.find_spec hne
  have hd_min : ∀ m < d, 0 < m → b - (m : ℤ) ∉ S := fun m hm hpos hmem ↦
    Nat.find_min hne hm ⟨hpos, hmem⟩
  have hd_ge3 : 3 ≤ d := by
    by_contra hlt
    have h12 : d = 1 ∨ d = 2 := by omega
    rcases h12 with hd1 | hd2
    · exact h.1 (by rw [hd1] at hd_spec; simpa using hd_spec.2)
    · exact h.2 (by rw [hd2] at hd_spec; simpa using hd_spec.2)
  refine hS (d - 1) (by omega) ⟨b - d, hd_spec.2, ?_, ?_⟩
  · intro k hk1 hkp
    have h1 := hd_min (d - k) (by omega) (by omega)
    rwa [show b - (d : ℤ) + (k : ℤ) = b - ((d - k : ℕ) : ℤ) by omega]
  · rwa [show b - (d : ℤ) + ((d - 1 + 1 : ℕ) : ℤ) = b by omega]

theorem NoGapGtOne.flank_mem {S : Set ℤ} (hS : NoGapGtOne S) {a b z : ℤ}
    (ha : a ∈ S) (hb : b ∈ S) (haz : a ≤ z) (hzb : z ≤ b) (hz : z ∉ S) :
    z - 1 ∈ S ∧ z + 1 ∈ S := by
  classical
  have haz' : a < z := lt_of_le_of_ne haz fun h ↦ hz (h ▸ ha)
  have hzb' : z < b := lt_of_le_of_ne hzb fun h ↦ hz (h.symm ▸ hb)
  have hne_hi : ∃ d : ℕ, 0 < d ∧ z + (d : ℤ) ∈ S :=
    ⟨(b - z).toNat, by omega, by rwa [show z + ((b - z).toNat : ℤ) = b by omega]⟩
  have hne_lo : ∃ d : ℕ, 0 < d ∧ z - (d : ℤ) ∈ S :=
    ⟨(z - a).toNat, by omega, by rwa [show z - ((z - a).toNat : ℤ) = a by omega]⟩
  set dhi := Nat.find hne_hi
  set dlo := Nat.find hne_lo
  have hhi : 0 < dhi ∧ z + (dhi : ℤ) ∈ S := Nat.find_spec hne_hi
  have hlo : 0 < dlo ∧ z - (dlo : ℤ) ∈ S := Nat.find_spec hne_lo
  have hgap : HasGapOfLength S (dlo + dhi - 1) := by
    refine ⟨z - dlo, hlo.2, ?_, ?_⟩
    · intro k hk1 hkp
      by_cases hlt : k < dlo
      · have h1 : z - ((dlo - k : ℕ) : ℤ) ∉ S := fun hm ↦
          Nat.find_min hne_lo (by omega) ⟨by omega, hm⟩
        rwa [show z - (dlo : ℤ) + (k : ℤ) = z - ((dlo - k : ℕ) : ℤ) by omega]
      · by_cases heq : k = dlo
        · rwa [show z - (dlo : ℤ) + (k : ℤ) = z by omega]
        · have h1 : z + ((k - dlo : ℕ) : ℤ) ∉ S := fun hm ↦
            Nat.find_min hne_hi (by omega) ⟨by omega, hm⟩
          rwa [show z - (dlo : ℤ) + (k : ℤ) = z + ((k - dlo : ℕ) : ℤ) by omega]
    · rw [show z - (dlo : ℤ) + ((dlo + dhi - 1 + 1 : ℕ) : ℤ) = z + (dhi : ℤ) by omega]
      exact hhi.2
  have hsum_le : dlo + dhi - 1 < 2 := by
    by_contra hge
    exact hS (dlo + dhi - 1) (by omega) hgap
  have hdlo1 : dlo = 1 := by omega
  have hdhi1 : dhi = 1 := by omega
  refine ⟨?_, ?_⟩
  · rw [hdlo1] at hlo; simpa using hlo.2
  · rw [hdhi1] at hhi; simpa using hhi.2

theorem NoGapGtOne.neg {S : Set ℤ} (hS : NoGapGtOne S) :
    NoGapGtOne {z : ℤ | -z ∈ S} := by
  intro p hp ⟨α, hα, hmid, hhi⟩
  refine hS p hp ⟨-(α + ((p + 1 : ℕ) : ℤ)), hhi, ?_, ?_⟩
  · intro k hk1 hkp hmem
    refine hmid (p + 1 - k) (by omega) (by omega) ?_
    change -(α + ((p + 1 - k : ℕ) : ℤ)) ∈ S
    rwa [show -(α + ((p + 1 - k : ℕ) : ℤ)) = -(α + ((p + 1 : ℕ) : ℤ)) + (k : ℤ) by omega]
  · rwa [show -(α + ((p + 1 : ℕ) : ℤ)) + ((p + 1 : ℕ) : ℤ) = -α by omega]

/-- A one-dimensional subset `S ⊆ ℤ` is a jump system iff it is nonempty and has no gap of length
more than one (`main.tex:160-161`). -/
theorem isJumpSystem_oneDim_iff_noGapGtOne (S : Set ℤ) :
    IsJumpSystem {x : Unit → ℤ | x () ∈ S} ↔ S.Nonempty ∧ NoGapGtOne S := by
  constructor
  · rintro ⟨⟨x0, hx0⟩, hjump⟩
    refine ⟨⟨x0 (), hx0⟩, ?_⟩
    intro p hp ⟨α, hα, hmid, hhi⟩
    let x : Unit → ℤ := fun _ ↦ α
    let y : Unit → ℤ := fun _ ↦ α + ((p + 1 : ℕ) : ℤ)
    let s : Unit → ℤ := charVec ()
    have hs : IsStep x y s :=
      isStep_iff_charVec.mpr ⟨(), Or.inl ⟨rfl, by dsimp [x, y]; omega⟩⟩
    rcases hjump x hα y hhi s hs with h1 | ⟨t, ht, h2⟩
    · exact hmid 1 le_rfl (by omega) (by simpa [x, s] using h1)
    · obtain ⟨u, ⟨rfl, _⟩ | ⟨rfl, hlt⟩⟩ := isStep_iff_charVec.mp ht
      · cases u
        have hval : (x + s + charVec ()) () = α + 2 := by simp [x, s]; omega
        exact hmid 2 (by omega) hp (by simpa [hval] using h2)
      · cases u; dsimp [x, y, s] at hlt; simp at hlt; omega
  · rintro ⟨⟨a0, ha0⟩, hS⟩
    refine ⟨⟨fun _ ↦ a0, ha0⟩, ?_⟩
    intro x hx y hy s hs
    obtain ⟨u, ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩⟩ := isStep_iff_charVec.mp hs
    · have hlt' : x () < y () := by cases u; exact hlt
      by_cases h1 : x () + 1 ∈ S
      · exact Or.inl (by cases u; simpa using h1)
      · have hle : x () + 2 ≤ y () := by
          by_contra hgt
          have heq : y () = x () + 1 := by omega
          exact h1 (heq ▸ hy)
        have h2 : x () + 2 ∈ S := (hS.mem_or_mem_of_le hx hy hle).resolve_left h1
        refine Or.inr ⟨charVec (), isStep_iff_charVec.mpr ⟨(), Or.inl ⟨rfl, by
          cases u; simp; omega⟩⟩, ?_⟩
        have hval : (x + charVec u + charVec ()) () = x () + 2 := by cases u; simp; omega
        simpa [hval] using h2
    · have hlt' : y () < x () := by cases u; exact hlt
      by_cases h1 : x () - 1 ∈ S
      · exact Or.inl (by cases u; simpa [sub_eq_add_neg] using h1)
      · have hle : y () + 2 ≤ x () := by
          by_contra hgt
          have heq : y () = x () - 1 := by omega
          exact h1 (heq ▸ hy)
        have h2 : x () - 2 ∈ S := (hS.sub_mem_or_mem_of_le hy hx hle).resolve_left h1
        refine Or.inr ⟨-charVec (), isStep_iff_charVec.mpr ⟨(), Or.inr ⟨rfl, by
          cases u; simp; omega⟩⟩, ?_⟩
        have hval : (x + -charVec u + -charVec ()) () = x () - 2 := by cases u; simp; omega
        simpa [hval] using h2

/-- The direct product of one-dimensional jump systems is a jump system (`main.tex:162`). -/
theorem isJumpSystem_pi (S : V → Set ℤ) (hne : ∀ v, (S v).Nonempty)
    (hS : ∀ v, NoGapGtOne (S v)) :
    IsJumpSystem {x : V → ℤ | ∀ v, x v ∈ S v} := by
  classical
  refine ⟨⟨fun v ↦ (hne v).choose, fun v ↦ (hne v).choose_spec⟩, ?_⟩
  intro x hx y hy s hs
  obtain ⟨v, ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩⟩ := isStep_iff_charVec.mp hs
  · by_cases h1 : x v + 1 ∈ S v
    · left
      intro u
      by_cases huv : u = v
      · subst huv; simpa using h1
      · simpa [huv] using hx u
    · have hle : x v + 2 ≤ y v := by
        by_contra hgt
        have heq : y v = x v + 1 := by omega
        exact h1 (heq ▸ hy v)
      have h2 : x v + 2 ∈ S v := ((hS v).mem_or_mem_of_le (hx v) (hy v) hle).resolve_left h1
      refine Or.inr ⟨charVec v, isStep_iff_charVec.mpr ⟨v, Or.inl ⟨rfl, by simp; omega⟩⟩, ?_⟩
      intro u
      by_cases huv : u = v
      · subst huv
        have hval : (x + charVec u + charVec u) u = x u + 2 := by simp; omega
        simpa [hval] using h2
      · simpa [huv] using hx u
  · by_cases h1 : x v - 1 ∈ S v
    · left
      intro u
      by_cases huv : u = v
      · subst huv; simpa [sub_eq_add_neg] using h1
      · simpa [huv] using hx u
    · have hle : y v + 2 ≤ x v := by
        by_contra hgt
        have heq : y v = x v - 1 := by omega
        exact h1 (heq ▸ hy v)
      have h2 : x v - 2 ∈ S v := ((hS v).sub_mem_or_mem_of_le (hy v) (hx v) hle).resolve_left h1
      refine Or.inr ⟨-charVec v, isStep_iff_charVec.mpr ⟨v, Or.inr ⟨rfl, by simp; omega⟩⟩, ?_⟩
      intro u
      by_cases huv : u = v
      · subst huv
        have hval : (x + -charVec u + -charVec u) u = x u - 2 := by simp; omega
        simpa [hval] using h2
      · simpa [huv] using hx u

/-- A `2`-step decomposition `{p_1, ..., p_ℓ}` of `y - x` (`main.tex:191-192`). -/
def IsTwoStepDecomp (x y : V → ℤ) {ℓ : ℕ} (p : Fin ℓ → (V → ℤ)) : Prop :=
  (∀ i, l1Norm (p i) = 2) ∧ l1Norm (y - x) = 2 * ℓ ∧ y - x = ∑ i, p i

theorem isTwoStepDecomp_iff {x y : V → ℤ} {ℓ : ℕ} {p : Fin ℓ → (V → ℤ)} :
    IsTwoStepDecomp x y p ↔ (∀ i, l1Norm (p i) = 2) ∧ l1Norm (y - x) = 2 * ℓ ∧ y - x = ∑ i, p i :=
  Iff.rfl

theorem IsTwoStepDecomp.norm_eq {x y : V → ℤ} {ℓ : ℕ} {p : Fin ℓ → (V → ℤ)}
    (hp : IsTwoStepDecomp x y p) (i : Fin ℓ) : l1Norm (p i) = 2 := hp.1 i

theorem IsTwoStepDecomp.l1Norm_eq {x y : V → ℤ} {ℓ : ℕ} {p : Fin ℓ → (V → ℤ)}
    (hp : IsTwoStepDecomp x y p) : l1Norm (y - x) = 2 * ℓ := hp.2.1

theorem IsTwoStepDecomp.sum_eq {x y : V → ℤ} {ℓ : ℕ} {p : Fin ℓ → (V → ℤ)}
    (hp : IsTwoStepDecomp x y p) : y - x = ∑ i, p i := hp.2.2

theorem IsTwoStepDecomp.neg {x y : V → ℤ} {ℓ : ℕ} {p : Fin ℓ → (V → ℤ)}
    (hp : IsTwoStepDecomp x y p) : IsTwoStepDecomp y x (fun i ↦ -p i) := by
  refine ⟨fun i ↦ by simp [hp.1 i], ?_, ?_⟩
  · rw [l1Norm_sub_comm]; exact hp.2.1
  · rw [Finset.sum_neg_distrib, ← hp.2.2, neg_sub]

private theorem natAbs_sum_le_sum_natAbs {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem eq_of_sum_eq_sum_of_le {ι : Type*} {s : Finset ι} {f g : ι → ℕ}
    (hle : ∀ i ∈ s, f i ≤ g i) (heq : ∑ i ∈ s, f i = ∑ i ∈ s, g i) {i : ι} (hi : i ∈ s) :
    f i = g i := by
  classical
  have h1 : f i + ∑ j ∈ s.erase i, f j = g i + ∑ j ∈ s.erase i, g j := by
    rw [Finset.add_sum_erase s f hi, Finset.add_sum_erase s g hi, heq]
  have h2 : ∑ j ∈ s.erase i, f j ≤ ∑ j ∈ s.erase i, g j :=
    Finset.sum_le_sum fun j hj ↦ hle j (Finset.mem_of_mem_erase hj)
  have h3 : f i ≤ g i := hle i hi
  omega

private theorem sign_align_nonneg {ι : Type*} {s : Finset ι} {f : ι → ℤ}
    (heq : (∑ i ∈ s, f i).natAbs = ∑ i ∈ s, (f i).natAbs) (hsum : 0 ≤ ∑ i ∈ s, f i)
    {i : ι} (hi : i ∈ s) : 0 ≤ f i := by
  classical
  by_contra hneg
  have h1 : (∑ j ∈ s, f j : ℤ) = ∑ j ∈ s, ((f j).natAbs : ℤ) := by
    have : ((∑ j ∈ s, f j).natAbs : ℤ) = ∑ j ∈ s, f j := Int.natAbs_of_nonneg hsum
    rw [← this, heq, Nat.cast_sum]
  have h2 : ∀ j ∈ s, f j ≤ ((f j).natAbs : ℤ) := fun j _ ↦ Int.le_natAbs
  have h3 : f i < ((f i).natAbs : ℤ) := by omega
  have h4 : ∑ j ∈ s, f j < ∑ j ∈ s, ((f j).natAbs : ℤ) :=
    Finset.sum_lt_sum h2 ⟨i, hi, h3⟩
  omega

private theorem sign_align_nonpos {ι : Type*} {s : Finset ι} {f : ι → ℤ}
    (heq : (∑ i ∈ s, f i).natAbs = ∑ i ∈ s, (f i).natAbs) (hsum : ∑ i ∈ s, f i ≤ 0)
    {i : ι} (hi : i ∈ s) : f i ≤ 0 := by
  have h1 := sign_align_nonneg (s := s) (f := fun j ↦ -f j)
    (by simpa [Finset.sum_neg_distrib] using heq)
    (by simpa [Finset.sum_neg_distrib] using neg_nonneg.mpr hsum) hi
  omega

theorem IsTwoStepDecomp.natAbs_sum_coord {x y : V → ℤ} {ℓ : ℕ} {p : Fin ℓ → (V → ℤ)}
    (hp : IsTwoStepDecomp x y p) (v : V) :
    (∑ i : Fin ℓ, p i v).natAbs = ∑ i : Fin ℓ, (p i v).natAbs := by
  have htotal : ∑ u : V, (∑ i : Fin ℓ, p i u).natAbs =
      ∑ u : V, ∑ i : Fin ℓ, (p i u).natAbs := by
    have hL : ∑ u : V, (∑ i : Fin ℓ, p i u).natAbs = l1Norm (y - x) := by
      unfold l1Norm
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hu := congrFun hp.2.2 u
      simp only [Finset.sum_apply] at hu
      rw [hu]
    have hR : ∑ u : V, ∑ i : Fin ℓ, (p i u).natAbs = 2 * ℓ := by
      rw [Finset.sum_comm]
      calc
        ∑ i : Fin ℓ, ∑ u : V, (p i u).natAbs = ∑ i : Fin ℓ, l1Norm (p i) := rfl
        _ = ∑ _i : Fin ℓ, 2 := Finset.sum_congr rfl fun i _ ↦ hp.1 i
        _ = 2 * ℓ := by simp [Nat.mul_comm]
    rw [hL, hR, hp.2.1]
  exact eq_of_sum_eq_sum_of_le (fun u _ ↦ natAbs_sum_le_sum_natAbs _ _)
    htotal (Finset.mem_univ v)

theorem IsTwoStepDecomp.coord_nonneg {x y : V → ℤ} {ℓ : ℕ} {p : Fin ℓ → (V → ℤ)}
    (hp : IsTwoStepDecomp x y p) {v : V} (hxy : x v ≤ y v) (i : Fin ℓ) : 0 ≤ p i v := by
  have hsum : ∑ j : Fin ℓ, p j v = y v - x v := by
    have hu := congrFun hp.2.2 v
    simpa [Finset.sum_apply] using hu.symm
  exact sign_align_nonneg (hp.natAbs_sum_coord v) (by omega) (Finset.mem_univ i)

theorem IsTwoStepDecomp.coord_nonpos {x y : V → ℤ} {ℓ : ℕ} {p : Fin ℓ → (V → ℤ)}
    (hp : IsTwoStepDecomp x y p) {v : V} (hxy : y v ≤ x v) (i : Fin ℓ) : p i v ≤ 0 := by
  have hsum : ∑ j : Fin ℓ, p j v = y v - x v := by
    have hu := congrFun hp.2.2 v
    simpa [Finset.sum_apply] using hu.symm
  exact sign_align_nonpos (hp.natAbs_sum_coord v) (by omega) (Finset.mem_univ i)

theorem IsTwoStepDecomp.coord_eq_zero {x y : V → ℤ} {ℓ : ℕ} {p : Fin ℓ → (V → ℤ)}
    (hp : IsTwoStepDecomp x y p) {v : V} (hxy : x v = y v) (i : Fin ℓ) : p i v = 0 :=
  le_antisymm (hp.coord_nonpos (le_of_eq hxy.symm) i) (hp.coord_nonneg (le_of_eq hxy) i)

theorem IsTwoStepDecomp.partial_between {x y : V → ℤ} {ℓ : ℕ} {p : Fin ℓ → (V → ℤ)}
    (hp : IsTwoStepDecomp x y p) (I : Finset (Fin ℓ)) (v : V) :
    min (x v) (y v) ≤ (x + ∑ i ∈ I, p i) v ∧ (x + ∑ i ∈ I, p i) v ≤ max (x v) (y v) := by
  have hsum : ∑ i : Fin ℓ, p i v = y v - x v := by
    have hu := congrFun hp.2.2 v
    simpa [Finset.sum_apply] using hu.symm
  have hsplit : ∑ i ∈ I, p i v + ∑ i ∈ Iᶜ, p i v = y v - x v := by
    rw [Finset.sum_add_sum_compl, hsum]
  simp only [Pi.add_apply, Finset.sum_apply]
  rcases le_total (x v) (y v) with hle | hle
  · have h1 : 0 ≤ ∑ i ∈ I, p i v := Finset.sum_nonneg fun i _ ↦ hp.coord_nonneg hle i
    have h2 : 0 ≤ ∑ i ∈ Iᶜ, p i v := Finset.sum_nonneg fun i _ ↦ hp.coord_nonneg hle i
    rw [min_eq_left hle, max_eq_right hle]
    omega
  · have h1 : ∑ i ∈ I, p i v ≤ 0 := Finset.sum_nonpos fun i _ ↦ hp.coord_nonpos hle i
    have h2 : ∑ i ∈ Iᶜ, p i v ≤ 0 := Finset.sum_nonpos fun i _ ↦ hp.coord_nonpos hle i
    rw [min_eq_right hle, max_eq_left hle]
    omega

theorem IsTwoStepDecomp.l1Norm_partial {x y : V → ℤ} {ℓ : ℕ} {p : Fin ℓ → (V → ℤ)}
    (hp : IsTwoStepDecomp x y p) (I : Finset (Fin ℓ)) :
    l1Norm (∑ i ∈ I, p i) = 2 * I.card := by
  have hle1 : l1Norm (∑ i ∈ I, p i) ≤ 2 * I.card := by
    calc
      l1Norm (∑ i ∈ I, p i) ≤ ∑ i ∈ I, l1Norm (p i) := l1Norm_sum_le I p
      _ = ∑ _i ∈ I, 2 := Finset.sum_congr rfl fun i _ ↦ hp.1 i
      _ = 2 * I.card := by simp [Nat.mul_comm]
  have hle2 : l1Norm (∑ i ∈ Iᶜ, p i) ≤ 2 * Iᶜ.card := by
    calc
      l1Norm (∑ i ∈ Iᶜ, p i) ≤ ∑ i ∈ Iᶜ, l1Norm (p i) := l1Norm_sum_le Iᶜ p
      _ = ∑ _i ∈ Iᶜ, 2 := Finset.sum_congr rfl fun i _ ↦ hp.1 i
      _ = 2 * Iᶜ.card := by simp [Nat.mul_comm]
  have htri : l1Norm (y - x) ≤ l1Norm (∑ i ∈ I, p i) + l1Norm (∑ i ∈ Iᶜ, p i) := by
    rw [hp.2.2, ← Finset.sum_add_sum_compl I p]
    exact l1Norm_add_le _ _
  have hcard : I.card + Iᶜ.card = ℓ := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hlen : l1Norm (y - x) = 2 * ℓ := hp.2.1
  omega

theorem IsTwoStepDecomp.exists_step_pair {x y : V → ℤ} {ℓ : ℕ}
    {p : Fin ℓ → (V → ℤ)} (hp : IsTwoStepDecomp x y p) {s : V → ℤ} (hs : IsStep x y s) :
    ∃ (i : Fin ℓ) (t : V → ℤ), IsStep (x + s) y t ∧ s + t = p i := by
  classical
  obtain ⟨v, ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩⟩ := isStep_iff_charVec.mp hs
  · have hpos_sum : 0 < ∑ i : Fin ℓ, p i v := by
      have hu := congrFun hp.2.2 v
      simp only [Pi.sub_apply, Finset.sum_apply] at hu
      omega
    have hex : ∃ i : Fin ℓ, 0 < p i v := by
      by_contra h
      push Not at h
      have hle : ∑ i : Fin ℓ, p i v ≤ 0 := Finset.sum_nonpos fun i _ ↦ h i
      omega
    obtain ⟨i, hi⟩ := hex
    let t := p i - charVec v
    have ht1 : l1Norm t = 1 := by
      have hpi : l1Norm (p i) = 2 := hp.1 i
      have ht_sum : l1Norm t = (p i v - 1).natAbs + ∑ u ∈ Finset.univ.erase v, (p i u).natAbs := by
        unfold l1Norm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        congr 1
        · simp [t]
        · exact Finset.sum_congr rfl fun u hu ↦ by simp [t, Finset.ne_of_mem_erase hu]
      have hp_sum : l1Norm (p i) = (p i v).natAbs + ∑ u ∈ Finset.univ.erase v, (p i u).natAbs := by
        unfold l1Norm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      omega
    have hstep_t : IsStep (x + charVec v) y t := by
      obtain ⟨w, hw | hw⟩ := l1Norm_eq_one_iff.mp ht1
      · refine isStep_iff_charVec.mpr ⟨w, Or.inl ⟨hw, ?_⟩⟩
        have hpi_w : p i w = charVec v w + 1 := by
          have := congrFun hw w; simp only [t, Pi.sub_apply, charVec_self] at this; omega
        by_cases hwv : w = v
        · subst hwv
          have hge2 : 2 ≤ p i w := by simp at hpi_w; omega
          have hsum : ∑ j : Fin ℓ, p j w = y w - x w := by
            have hu := congrFun hp.2.2 w; simpa [Finset.sum_apply] using hu.symm
          have hle : p i w ≤ ∑ j : Fin ℓ, p j w :=
            Finset.single_le_sum (fun j _ ↦ hp.coord_nonneg (le_of_lt hlt) j) (Finset.mem_univ i)
          simp; omega
        · have hpi_pos : 0 < p i w := by simp [hwv] at hpi_w; omega
          have hlt_w : x w < y w := by
            by_contra hge
            have := hp.coord_nonpos (by omega : y w ≤ x w) i
            omega
          simp [hwv, hlt_w]
      · refine isStep_iff_charVec.mpr ⟨w, Or.inr ⟨hw, ?_⟩⟩
        have hpi_w : p i w = charVec v w - 1 := by
          have := congrFun hw w
          simp only [t, Pi.sub_apply, Pi.neg_apply, charVec_self] at this
          omega
        have hwv : w ≠ v := by intro heq; subst heq; simp at hpi_w; omega
        have hpi_neg : p i w < 0 := by simp [hwv] at hpi_w; omega
        have hlt_w : y w < x w := by
          by_contra hge
          have := hp.coord_nonneg (by omega : x w ≤ y w) i
          omega
        simp [hwv, hlt_w]
    exact ⟨i, t, hstep_t, by simp [t]⟩
  · have hneg_sum : ∑ i : Fin ℓ, p i v < 0 := by
      have hu := congrFun hp.2.2 v
      simp only [Pi.sub_apply, Finset.sum_apply] at hu
      omega
    have hex : ∃ i : Fin ℓ, p i v < 0 := by
      by_contra h
      push Not at h
      have hge : 0 ≤ ∑ i : Fin ℓ, p i v := Finset.sum_nonneg fun i _ ↦ h i
      omega
    obtain ⟨i, hi⟩ := hex
    let t := p i + charVec v
    have ht1 : l1Norm t = 1 := by
      have hpi : l1Norm (p i) = 2 := hp.1 i
      have ht_sum : l1Norm t = (p i v + 1).natAbs + ∑ u ∈ Finset.univ.erase v, (p i u).natAbs := by
        unfold l1Norm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        congr 1
        · simp [t]
        · exact Finset.sum_congr rfl fun u hu ↦ by simp [t, Finset.ne_of_mem_erase hu]
      have hp_sum : l1Norm (p i) = (p i v).natAbs + ∑ u ∈ Finset.univ.erase v, (p i u).natAbs := by
        unfold l1Norm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      omega
    have hstep_t : IsStep (x + -charVec v) y t := by
      obtain ⟨w, hw | hw⟩ := l1Norm_eq_one_iff.mp ht1
      · refine isStep_iff_charVec.mpr ⟨w, Or.inl ⟨hw, ?_⟩⟩
        have hpi_w : p i w = 1 - charVec v w := by
          have := congrFun hw w; simp only [t, Pi.add_apply, charVec_self] at this; omega
        have hwv : w ≠ v := by intro heq; subst heq; simp at hpi_w; omega
        have hpi_pos : 0 < p i w := by simp [hwv] at hpi_w; omega
        have hlt_w : x w < y w := by
          by_contra hge
          have := hp.coord_nonpos (by omega : y w ≤ x w) i
          omega
        simp [hwv, hlt_w]
      · refine isStep_iff_charVec.mpr ⟨w, Or.inr ⟨hw, ?_⟩⟩
        have hpi_w : p i w = -1 - charVec v w := by
          have := congrFun hw w
          simp only [t, Pi.add_apply, Pi.neg_apply, charVec_self] at this
          omega
        by_cases hwv : w = v
        · subst hwv
          have hle_m2 : p i w ≤ -2 := by simp at hpi_w; omega
          have hsum : ∑ j : Fin ℓ, p j w = y w - x w := by
            have hu := congrFun hp.2.2 w; simpa [Finset.sum_apply] using hu.symm
          have hle_neg : -p i w ≤ ∑ j : Fin ℓ, -p j w :=
            Finset.single_le_sum (fun j _ ↦ neg_nonneg.mpr (hp.coord_nonpos (le_of_lt hlt) j))
              (Finset.mem_univ i)
          rw [Finset.sum_neg_distrib] at hle_neg
          simp; omega
        · have hpi_neg : p i w < 0 := by simp [hwv] at hpi_w; omega
          have hlt_w : y w < x w := by
            by_contra hge
            have := hp.coord_nonneg (by omega : x w ≤ y w) i
            omega
          simp [hwv, hlt_w]
    exact ⟨i, t, hstep_t, by simp [t]⟩

/-- Jump system with the SBO property (`(SBO-JUMP)`, `main.tex:197-200`). -/
def IsSBOJumpSystem (J : Set (V → ℤ)) : Prop :=
  J.Nonempty ∧ ∀ x ∈ J, ∀ y ∈ J,
    ∃ (ℓ : ℕ) (p : Fin ℓ → (V → ℤ)),
      IsTwoStepDecomp x y p ∧ ∀ I : Finset (Fin ℓ), x + ∑ i ∈ I, p i ∈ J

theorem isSBOJumpSystem_iff {J : Set (V → ℤ)} :
    IsSBOJumpSystem J ↔ J.Nonempty ∧ ∀ x ∈ J, ∀ y ∈ J,
      ∃ (ℓ : ℕ) (p : Fin ℓ → (V → ℤ)),
        IsTwoStepDecomp x y p ∧ ∀ I : Finset (Fin ℓ), x + ∑ i ∈ I, p i ∈ J := Iff.rfl

/-- `(SBO-JUMP)` implies `(JUMP)` (`main.tex:201-204`). -/
theorem IsSBOJumpSystem.isJumpSystem {J : Set (V → ℤ)} (hJ : IsSBOJumpSystem J) :
    IsJumpSystem J := by
  classical
  refine ⟨hJ.1, fun x hx y hy s hs ↦ ?_⟩
  obtain ⟨ℓ, p, hp, hmem⟩ := hJ.2 x hx y hy
  obtain ⟨i, t, ht, hst⟩ := hp.exists_step_pair hs
  refine Or.inr ⟨t, ht, ?_⟩
  have h1 : x + s + t = x + ∑ j ∈ ({i} : Finset (Fin ℓ)), p j := by
    simp [add_assoc, hst]
  rw [h1]
  exact hmem {i}

/-- Every jump system with the SBO property has constant parity (`main.tex:205-206`). -/
theorem IsSBOJumpSystem.isConstantParity {J : Set (V → ℤ)} (hJ : IsSBOJumpSystem J) :
    IsConstantParity J := by
  intro x hx y hy
  obtain ⟨ℓ, p, hp, _⟩ := hJ.2 x hx y hy
  exact (even_l1Norm_iff_even_sum (y - x)).mp ⟨ℓ, by have := hp.2.1; omega⟩

/-- Valuated exchange property `(SBO-M-JUMP)` (`main.tex:1045-1052`). -/
def IsSBOMJump (J : Set (V → ℤ)) (f : (V → ℤ) → ℤ) : Prop :=
  J.Nonempty ∧ ∀ x ∈ J, ∀ y ∈ J,
    ∃ (ℓ : ℕ) (p : Fin ℓ → (V → ℤ)) (g : Fin ℓ → ℝ),
      IsTwoStepDecomp x y p ∧
      (∀ I : Finset (Fin ℓ),
        x + ∑ i ∈ I, p i ∈ J ∧ (f x : ℝ) + ∑ i ∈ I, g i ≤ (f (x + ∑ i ∈ I, p i) : ℝ)) ∧
      (f y : ℝ) = (f x : ℝ) + ∑ i : Fin ℓ, g i

theorem isSBOMJump_iff {J : Set (V → ℤ)} {f : (V → ℤ) → ℤ} :
    IsSBOMJump J f ↔ J.Nonempty ∧ ∀ x ∈ J, ∀ y ∈ J,
      ∃ (ℓ : ℕ) (p : Fin ℓ → (V → ℤ)) (g : Fin ℓ → ℝ),
        IsTwoStepDecomp x y p ∧
        (∀ I : Finset (Fin ℓ),
          x + ∑ i ∈ I, p i ∈ J ∧ (f x : ℝ) + ∑ i ∈ I, g i ≤ (f (x + ∑ i ∈ I, p i) : ℝ)) ∧
        (f y : ℝ) = (f x : ℝ) + ∑ i : Fin ℓ, g i := Iff.rfl

/-- M-concave function on a constant-parity jump system (`(M-JUMP)`, `rem:mjump`,
`main.tex:1145-1149`). -/
def IsMJump (J : Set (V → ℤ)) (f : (V → ℤ) → ℤ) : Prop :=
  J.Nonempty ∧ ∀ x ∈ J, ∀ y ∈ J, ∀ s : V → ℤ, IsStep x y s →
    ∃ t : V → ℤ, IsStep (x + s) y t ∧
      x + s + t ∈ J ∧ y - s - t ∈ J ∧ f x + f y ≤ f (x + s + t) + f (y - s - t)

theorem isMJump_iff {J : Set (V → ℤ)} {f : (V → ℤ) → ℤ} :
    IsMJump J f ↔ J.Nonempty ∧ ∀ x ∈ J, ∀ y ∈ J, ∀ s : V → ℤ, IsStep x y s →
      ∃ t : V → ℤ, IsStep (x + s) y t ∧
        x + s + t ∈ J ∧ y - s - t ∈ J ∧ f x + f y ≤ f (x + s + t) + f (y - s - t) := Iff.rfl

/-- If `f` satisfies `(SBO-M-JUMP)`, its effective domain `J` satisfies `(SBO-JUMP)`
(`main.tex:1057`). -/
theorem IsSBOMJump.isSBOJumpSystem {J : Set (V → ℤ)} {f : (V → ℤ) → ℤ} (hf : IsSBOMJump J f) :
    IsSBOJumpSystem J := by
  refine ⟨hf.1, fun x hx y hy ↦ ?_⟩
  obtain ⟨ℓ, p, _, hp, hI, _⟩ := hf.2 x hx y hy
  exact ⟨ℓ, p, hp, fun I ↦ (hI I).1⟩

/-- Every linear function `x ↦ cᵀ x` on a jump system with `(SBO-JUMP)` satisfies `(SBO-M-JUMP)`. -/
theorem IsSBOJumpSystem.isSBOMJump_dotInt {J : Set (V → ℤ)} (hJ : IsSBOJumpSystem J)
    (c : V → ℤ) : IsSBOMJump J (dotInt c) := by
  refine ⟨hJ.1, fun x hx y hy ↦ ?_⟩
  obtain ⟨ℓ, p, hp, hmem⟩ := hJ.2 x hx y hy
  refine ⟨ℓ, p, fun i ↦ (dotInt c (p i) : ℝ), hp, fun I ↦ ⟨hmem I, ?_⟩, ?_⟩
  · rw [dotInt_add_right, dotInt_sum_right]
    simp
  · have hyx : y = x + ∑ i : Fin ℓ, p i := by
      have := hp.2.2; ext v; have hv := congrFun this v; simp at hv ⊢; omega
    conv_lhs => rw [hyx, dotInt_add_right, dotInt_sum_right]
    simp

/-- `(SBO-M-JUMP)` implies `(M-JUMP)` (`rem:mjump`, `main.tex:1137-1160`). -/
theorem IsSBOMJump.isMJump {J : Set (V → ℤ)} {f : (V → ℤ) → ℤ} (hf : IsSBOMJump J f) :
    IsMJump J f := by
  classical
  refine ⟨hf.1, fun x hx y hy s hs ↦ ?_⟩
  obtain ⟨ℓ, p, g, hp, hI, hfy⟩ := hf.2 x hx y hy
  obtain ⟨i, t, ht, hst⟩ := hp.exists_step_pair hs
  have h1 : x + s + t = x + ∑ j ∈ ({i} : Finset (Fin ℓ)), p j := by
    simp [add_assoc, hst]
  have h2 : y - s - t = x + ∑ j ∈ (Finset.univ.erase i : Finset (Fin ℓ)), p j := by
    ext v
    have hv := congrFun hp.2.2 v
    have hst_v := congrFun hst v
    have hsum : ∑ j : Fin ℓ, p j v = p i v + ∑ j ∈ Finset.univ.erase i, p j v :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ p j v) (Finset.mem_univ i)).symm
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply] at hv hst_v ⊢
    omega
  obtain ⟨hmem1, hineq1⟩ := hI {i}
  obtain ⟨hmem2, hineq2⟩ := hI (Finset.univ.erase i)
  rw [← h1] at hmem1 hineq1
  rw [← h2] at hmem2 hineq2
  refine ⟨t, ht, hmem1, hmem2, ?_⟩
  have hg : g i + ∑ j ∈ Finset.univ.erase i, g j = ∑ j : Fin ℓ, g j :=
    Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
  have hreal : (f x : ℝ) + (f y : ℝ) ≤ (f (x + s + t) : ℝ) + (f (y - s - t) : ℝ) := by
    simp only [Finset.sum_singleton] at hineq1
    linarith
  exact_mod_cast hreal

end JumpSystems

end Papers.arxiv_2209_00779
