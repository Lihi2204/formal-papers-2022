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

public import Papers.arxiv_2209_00779.Defs
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# Parity Intervals, Product Jump Boxes, Distance, and the Parity Lemma

Section 2 preliminaries (`main.tex:313-368`) for Yusuke Kobayashi,
*Optimal General Factor Problem and Jump System Intersection* (`arXiv:2209.00779`).

## Main definitions

- `ParityInterval`: parity interval `{α, α + 2, ..., β}` (`main.tex:250-252`, `322-323`).
- `JumpBox`: direct product `B = ∏_v B(v)` of finite 1D jump systems (`main.tex:317-318`).
- `distPotential`, `distCoord`, `JumpBox.dist`: consecutive-pair / maximal-parity-interval
  distance (`main.tex:326-331`).
- `IsMaximalParityInterval`, `parityIntervalAt`: unique partition of `B(v)` into maximal parity
  intervals (`main.tex:324-325`).
- `JumpBox.defectCount`: `q(x) = |{v ∈ V | x(v) ∉ B(v)}|` (`main.tex:320`).
- `JumpBox.flip`, `JumpBox.flipVec`, `JumpBox.orientSign`: axis-reversal symmetry.

## Main results

- `existsUnique_isMaximalParityInterval`: unique maximal parity interval decomposition.
- `JumpBox.dist_triangle`: triangle inequality for `dist_B` (`main.tex:332`).
- `JumpBox.defectCount_eq_min_l1Norm`: `q(x) = min_{y ∈ B} ‖x - y‖₁` (`main.tex:321`).
- `JumpBox.l1Norm_le_two_mul_size`: `‖x - y‖₁ ≤ 2 * B_size` (`main.tex:584`).
- `JumpBox.parity_lemma`: **Lemma 2.1 (`lem:parity`, `main.tex:350-367`)**.
-/

public section

namespace Papers.arxiv_2209_00779

/-- A parity interval `{lo, lo + 2, ..., hi}` (`main.tex:250-252`, `322-323`). -/
@[ext]
structure ParityInterval where
  /-- Lower endpoint `α`. -/
  lo : ℤ
  /-- Upper endpoint `β`. -/
  hi : ℤ
  /-- Ordering `α ≤ β`. -/
  lo_le_hi : lo ≤ hi
  /-- Parity matching `α ≡ β (mod 2)`. -/
  even_sub : Even (hi - lo)

namespace ParityInterval

/-- Membership predicate `a ∈ {lo, lo + 2, ..., hi}`. -/
def mem (I : ParityInterval) (a : ℤ) : Prop :=
  I.lo ≤ a ∧ a ≤ I.hi ∧ Even (a - I.lo)

theorem mem_iff (I : ParityInterval) (a : ℤ) :
    I.mem a ↔ I.lo ≤ a ∧ a ≤ I.hi ∧ Even (a - I.lo) := Iff.rfl

instance instDecidablePredMem (I : ParityInterval) : DecidablePred I.mem := fun a ↦
  decidable_of_iff (I.lo ≤ a ∧ a ≤ I.hi ∧ (a - I.lo) % 2 = 0) <| by
    rw [mem_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    exact ⟨fun h ↦ let ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h; ⟨k, by omega⟩,
      fun ⟨k, hk⟩ ↦ by omega⟩

theorem mem_lo (I : ParityInterval) : I.mem I.lo :=
  ⟨le_rfl, I.lo_le_hi, by simp⟩

theorem mem_hi (I : ParityInterval) : I.mem I.hi :=
  ⟨I.lo_le_hi, le_rfl, I.even_sub⟩

/-- Singleton parity interval `{a}`. -/
def singleton (a : ℤ) : ParityInterval :=
  ⟨a, a, le_rfl, by simp⟩

@[simp]
theorem mem_singleton_iff (a b : ℤ) : (singleton a).mem b ↔ b = a := by
  constructor
  · rintro ⟨h1, h2, _⟩; exact le_antisymm h2 h1
  · rintro rfl; exact mem_lo _

/-- The finite set of integers in a parity interval. -/
def toFinset (I : ParityInterval) : Finset ℤ :=
  (Finset.Icc I.lo I.hi).filter (fun a ↦ I.mem a)

@[simp]
theorem mem_toFinset_iff (I : ParityInterval) (a : ℤ) : a ∈ I.toFinset ↔ I.mem a := by
  simp only [toFinset, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.1⟩, h⟩⟩

/-- Direct product of parity intervals `B' = ∏ v, B'(v) ⊆ ℤ^V`. -/
def prodSet {V : Type*} (B' : V → ParityInterval) : Set (V → ℤ) :=
  {x | ∀ v, (B' v).mem (x v)}

theorem mem_prodSet_iff {V : Type*} (B' : V → ParityInterval) (x : V → ℤ) :
    x ∈ prodSet B' ↔ ∀ v, (B' v).mem (x v) := Iff.rfl

end ParityInterval

/-- A finite product of one-dimensional jump systems `B = ∏_v B(v)` (`main.tex:317-318`). -/
structure JumpBox (V : Type*) where
  /-- Coordinate sets `B(v) ⊆ ℤ`. -/
  sets : V → Finset ℤ
  /-- Each `B(v)` is nonempty. -/
  nonempty : ∀ v, (sets v).Nonempty
  /-- Each `B(v)` has no gap of length more than one. -/
  no_gap : ∀ v, NoGapGtOne (sets v : Set ℤ)

/-- Potential `F_S(a) = |{t ∈ S | t < a ∧ t + 1 ∈ S}|` counting consecutive pairs below `a`. -/
def distPotential (S : Finset ℤ) (a : ℤ) : ℕ :=
  (S.filter fun t ↦ t < a ∧ t + 1 ∈ S).card

/-- Coordinatewise distance `dist_S(a, b)` counting consecutive integer pairs in `S ∩ [min a b,
max a b]` (`main.tex:326-329`). -/
def distCoord (S : Finset ℤ) (a b : ℤ) : ℕ :=
  ((distPotential S b : ℤ) - (distPotential S a : ℤ)).natAbs

theorem distPotential_mono (S : Finset ℤ) {a b : ℤ} (hab : a ≤ b) :
    distPotential S a ≤ distPotential S b :=
  Finset.card_le_card fun t ht ↦ by
    simp only [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, lt_of_lt_of_le ht.2.1 hab, ht.2.2⟩

theorem distPotential_succ (S : Finset ℤ) (a : ℤ) :
    distPotential S (a + 1) = distPotential S a + if a ∈ S ∧ a + 1 ∈ S then 1 else 0 := by
  unfold distPotential
  by_cases ha : a ∈ S ∧ a + 1 ∈ S
  · simp only [ha, and_self, ↓reduceIte]
    have hEq : (S.filter fun t ↦ t < a + 1 ∧ t + 1 ∈ S) =
        insert a (S.filter fun t ↦ t < a ∧ t + 1 ∈ S) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨htS, hlt, ht1⟩
        by_cases hta : t = a
        · exact Or.inl hta
        · exact Or.inr ⟨htS, by omega, ht1⟩
      · rintro (rfl | ⟨htS, hlt, ht1⟩)
        · exact ⟨ha.1, by omega, ha.2⟩
        · exact ⟨htS, by omega, ht1⟩
    have hnot : a ∉ S.filter (fun t ↦ t < a ∧ t + 1 ∈ S) := by simp
    rw [hEq, Finset.card_insert_of_notMem hnot, Nat.add_comm]
  · simp only [ha, ↓reduceIte, Nat.add_zero]
    congr 1
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨htS, hlt, ht1⟩
      have hne : t ≠ a := fun hta ↦ ha ⟨hta ▸ htS, hta ▸ ht1⟩
      exact ⟨htS, by omega, ht1⟩
    · rintro ⟨htS, hlt, ht1⟩
      exact ⟨htS, by omega, ht1⟩

theorem distCoord_self (S : Finset ℤ) (a : ℤ) : distCoord S a a = 0 := by
  simp [distCoord]

theorem distCoord_comm (S : Finset ℤ) (a b : ℤ) : distCoord S a b = distCoord S b a := by
  unfold distCoord
  rw [← Int.natAbs_neg, neg_sub]

theorem distCoord_of_le (S : Finset ℤ) {a b : ℤ} (hab : a ≤ b) :
    distCoord S a b = distPotential S b - distPotential S a := by
  have h := distPotential_mono S hab
  unfold distCoord
  omega

theorem distCoord_eq_natAbs_potential (S : Finset ℤ) (a b : ℤ) :
    distCoord S a b = ((distPotential S b : ℤ) - (distPotential S a : ℤ)).natAbs := by rfl

theorem distCoord_add_of_le (S : Finset ℤ) {a c b : ℤ} (hac : a ≤ c) (hcb : c ≤ b) :
    distCoord S a c + distCoord S c b = distCoord S a b := by
  have h1 := distPotential_mono S hac
  have h2 := distPotential_mono S hcb
  rw [distCoord_of_le S hac, distCoord_of_le S hcb, distCoord_of_le S (hac.trans hcb)]
  omega

theorem distCoord_triangle (S : Finset ℤ) (a b c : ℤ) :
    distCoord S a c ≤ distCoord S a b + distCoord S b c := by
  unfold distCoord
  have h := Int.natAbs_add_le ((distPotential S b : ℤ) - distPotential S a)
    ((distPotential S c : ℤ) - distPotential S b)
  have heq : ((distPotential S b : ℤ) - distPotential S a) +
      ((distPotential S c : ℤ) - distPotential S b) =
      (distPotential S c : ℤ) - distPotential S a := by ring
  rw [heq] at h
  exact h

theorem distCoord_succ_right (S : Finset ℤ) (a : ℤ) :
    distCoord S a (a + 1) = if a ∈ S ∧ a + 1 ∈ S then 1 else 0 := by
  rw [distCoord_of_le S (by omega), distPotential_succ]
  omega

/-- Equivalent characterization of `distCoord` as the number of consecutive integer pairs in
`S ∩ [a, b]` (`main.tex:328`). -/
theorem distCoord_eq_card_consec (S : Finset ℤ) {a b : ℤ} (hab : a ≤ b) :
    distCoord S a b = (S.filter fun t ↦ a ≤ t ∧ t + 1 ≤ b ∧ t + 1 ∈ S).card := by
  rw [distCoord_of_le S hab]
  unfold distPotential
  have hdisj : Disjoint (S.filter fun t ↦ t < a ∧ t + 1 ∈ S)
      (S.filter fun t ↦ a ≤ t ∧ t + 1 ≤ b ∧ t + 1 ∈ S) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  have hunion : (S.filter fun t ↦ t < b ∧ t + 1 ∈ S) =
      (S.filter fun t ↦ t < a ∧ t + 1 ∈ S) ∪
      (S.filter fun t ↦ a ≤ t ∧ t + 1 ≤ b ∧ t + 1 ∈ S) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨htS, hlt, ht1⟩
      by_cases hta : t < a
      · exact Or.inl ⟨htS, hta, ht1⟩
      · exact Or.inr ⟨htS, by omega, by omega, ht1⟩
    · rintro (⟨htS, hlt, ht1⟩ | ⟨htS, _, hle, ht1⟩)
      · exact ⟨htS, by omega, ht1⟩
      · exact ⟨htS, by omega, ht1⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  omega

theorem distCoord_eq_zero_of_not_mem_right (S : Finset ℤ) {a : ℤ} (ha : a ∉ S) :
    distCoord S (a - 1) a = 0 := by
  have h := distCoord_succ_right S (a - 1)
  have heq : a - 1 + 1 = a := by omega
  rw [heq] at h
  simp only [ha, and_false, ↓reduceIte] at h
  exact h

theorem distCoord_eq_zero_of_not_mem_left (S : Finset ℤ) {a : ℤ} (ha : a ∉ S) :
    distCoord S a (a + 1) = 0 := by
  rw [distCoord_succ_right]
  simp only [ha, false_and, ↓reduceIte]

theorem distCoord_neg (S : Finset ℤ) (a b : ℤ) :
    distCoord (S.image Neg.neg) (-a) (-b) = distCoord S a b := by
  wlog hab : a ≤ b generalizing a b
  · rw [distCoord_comm (S.image Neg.neg), distCoord_comm S]
    exact this b a (le_of_not_ge hab)
  rw [distCoord_comm (S.image Neg.neg), distCoord_eq_card_consec (S.image Neg.neg) (by omega),
    distCoord_eq_card_consec S hab]
  refine Finset.card_bij (fun t _ ↦ -(t + 1)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_image] at ht ⊢
    rcases ht with ⟨⟨s, hsS, rfl⟩, h1, h2, ⟨s', hs'S, hs'eq⟩⟩
    have hs'_eq : s' = s - 1 := by omega
    refine ⟨?_, by omega, by omega, ?_⟩
    · have : -(-s + 1) = s - 1 := by omega
      rw [this, ← hs'_eq]; exact hs'S
    · have : -(-s + 1) + 1 = s := by omega
      rw [this]; exact hsS
  · intro t1 _ t2 _ h; omega
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_image] at hs ⊢
    refine ⟨-(s + 1), ⟨⟨s + 1, hs.2.2.2, rfl⟩, by omega, by omega,
      ⟨s, hs.1, by omega⟩⟩, by omega⟩

/-- One-dimensional parity invariant underlying Lemma 2.1 (`lem:parity`). -/
theorem even_distCoord_add_natAbs {S : Finset ℤ} (hS : NoGapGtOne (S : Set ℤ))
    {lo hi a b : ℤ} (hlo : lo ∈ S) (hhi : hi ∈ S)
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) :
    Even (distCoord S a b + (b - a).natAbs + (if a ∉ S then 1 else 0) +
      (if b ∉ S then 1 else 0)) := by
  wlog hab : a ≤ b generalizing a b
  · have h := this hb ha (le_of_not_ge hab)
    rw [distCoord_comm S b a, show (a - b).natAbs = (b - a).natAbs by omega] at h
    convert h using 1; omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
  subst hk
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, distCoord_self, sub_self, Int.natAbs_zero, zero_add]
    by_cases hmem : a ∈ S <;> simp [hmem]
  | succ k ih =>
    have hmid : lo ≤ a + k ∧ a + k ≤ hi := ⟨by omega, by omega⟩
    have ih' := ih hmid (by omega)
    have hstep : distCoord S a (a + (k + 1 : ℕ)) =
        distCoord S a (a + k) + if (a + k) ∈ S ∧ (a + k) + 1 ∈ S then 1 else 0 := by
      rw [← distCoord_add_of_le S (c := a + k) (by omega) (by omega),
        show a + ((k + 1 : ℕ) : ℤ) = (a + k) + 1 by omega, distCoord_succ_right]
    have hno_both : ¬ ((a + k) ∉ S ∧ (a + k) + 1 ∉ S) := by
      rintro ⟨h1, h2⟩
      have hflank := hS.flank_mem hlo hhi hmid.1 hmid.2 h1
      exact h2 hflank.2
    have hnat : ((a + ((k + 1 : ℕ) : ℤ)) - a).natAbs = ((a + k) - a).natAbs + 1 := by omega
    rw [hstep, hnat]
    have hcast : a + ((k + 1 : ℕ) : ℤ) = (a + k) + 1 := by omega
    rw [hcast]
    by_cases h1 : (a + k) ∈ S <;> by_cases h2 : (a + k) + 1 ∈ S
    · simp only [h1, h2, and_self, ↓reduceIte, not_true_eq_false] at ih' ⊢
      obtain ⟨m, hm⟩ := ih'; exact ⟨m + 1, by omega⟩
    · simp only [h1, h2, and_false, ↓reduceIte, not_true_eq_false, not_false_eq_true] at ih' ⊢
      obtain ⟨m, hm⟩ := ih'; exact ⟨m + 1, by omega⟩
    · simp only [h1, h2, false_and, ↓reduceIte, not_false_eq_true, not_true_eq_false] at ih' ⊢
      obtain ⟨m, hm⟩ := ih'; exact ⟨m, by omega⟩
    · exact absurd ⟨h1, h2⟩ hno_both

/-- If `distCoord S a b = 0` with `a, b ∈ S` and `a ≤ b`, then `S ∩ [a, b]` consists of all
integers in `[a, b]` having the same parity as `a`. -/
theorem mem_iff_even_of_distCoord_eq_zero {S : Finset ℤ} (hS : NoGapGtOne (S : Set ℤ))
    {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) (hdist : distCoord S a b = 0)
    {c : ℤ} (hac : a ≤ c) (hcb : c ≤ b) :
    c ∈ S ↔ Even (c - a) := by
  have hd_ac : distCoord S a c = 0 := by
    have := distCoord_add_of_le S hac hcb; omega
  have hpar := even_distCoord_add_natAbs hS ha hb ⟨le_rfl, hab⟩ ⟨hac, hcb⟩
  have hna : ¬ (a ∉ S) := not_not.mpr ha
  simp only [hd_ac, hna, ↓reduceIte, zero_add, add_zero] at hpar
  have hca : Even ((c - a).natAbs) ↔ Even (c - a) := by
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
    · rintro ⟨k, hk⟩; exact ⟨k.toNat, by omega⟩
  constructor
  · intro hc
    have hnc : ¬ (c ∉ S) := not_not.mpr hc
    simp only [hnc, ↓reduceIte, add_zero] at hpar
    exact hca.mp hpar
  · intro hev
    by_contra hnc
    rw [ite_eq_left hnc] at hpar
    obtain ⟨m, hm⟩ := hca.mpr hev
    obtain ⟨r, hr⟩ := hpar
    omega

/-- In a one-dimensional jump system `S`, consecutive elements differ by at most `2`, hence
`max S - min S ≤ 2 * (|S| - 1)`. -/
theorem max_sub_min_le_two_mul_card_sub_one {S : Finset ℤ} (hne : S.Nonempty)
    (hS : NoGapGtOne (S : Set ℤ)) :
    (S.max' hne - S.min' hne).toNat ≤ 2 * (S.card - 1) := by
  have hbound : ∀ (n : ℕ) (a : ℤ), a ∈ S → a ≤ S.max' hne →
      (S.max' hne - a).toNat ≤ n →
      (S.max' hne - a).toNat ≤ 2 * ((S.filter (fun x ↦ a < x)).card) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a ha hle hn
      by_cases heq : a = S.max' hne
      · subst heq; simp
      · by_cases h1 : a + 1 ∈ S
        · have hsub : insert (a + 1) (S.filter (fun x ↦ a + 1 < x)) ⊆
              S.filter (fun x ↦ a < x) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_filter] at hx ⊢
            rcases hx with rfl | ⟨hxS, hlt⟩
            · exact ⟨h1, by omega⟩
            · exact ⟨hxS, by omega⟩
          have hnot : a + 1 ∉ S.filter (fun x ↦ a + 1 < x) := by simp
          have hcard : (S.filter (fun x ↦ a + 1 < x)).card + 1 ≤
              (S.filter (fun x ↦ a < x)).card := by
            have := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hnot] at this
            exact this
          have hih := ih (n - 1) (by omega) (a + 1) h1 (by omega) (by omega)
          omega
        · have ha2 : a + 2 ≤ S.max' hne := by
            by_contra hgt
            have heq' : S.max' hne = a + 1 := by omega
            exact h1 (heq' ▸ Finset.max'_mem S hne)
          have h2 : a + 2 ∈ S :=
            (hS.mem_or_mem_of_le ha (Finset.max'_mem S hne) ha2).resolve_left h1
          have hsub : insert (a + 2) (S.filter (fun x ↦ a + 2 < x)) ⊆
              S.filter (fun x ↦ a < x) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_filter] at hx ⊢
            rcases hx with rfl | ⟨hxS, hlt⟩
            · exact ⟨h2, by omega⟩
            · exact ⟨hxS, by omega⟩
          have hnot : a + 2 ∉ S.filter (fun x ↦ a + 2 < x) := by simp
          have hcard : (S.filter (fun x ↦ a + 2 < x)).card + 1 ≤
              (S.filter (fun x ↦ a < x)).card := by
            have := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hnot] at this
            exact this
          have hih := ih (n - 2) (by omega) (a + 2) h2 ha2 (by omega)
          omega
  have h0 := hbound (S.max' hne - S.min' hne).toNat (S.min' hne)
    (Finset.min'_mem S hne) (Finset.min'_le S _ (Finset.max'_mem S hne)) le_rfl
  have hfilt : (S.filter (fun x ↦ S.min' hne < x)) = S.erase (S.min' hne) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hxS, hlt⟩; exact ⟨ne_of_gt hlt, hxS⟩
    · rintro ⟨hne', hxS⟩
      exact ⟨hxS, lt_of_le_of_ne (Finset.min'_le S x hxS) (Ne.symm hne')⟩
  rw [hfilt, Finset.card_erase_of_mem (Finset.min'_mem S hne)] at h0
  exact h0

/-- A parity interval `I` is a *maximal parity interval* of `S` (`main.tex:324-325`) if it equals
`S ∩ [I.lo, I.hi]` and cannot be extended by `I.lo - 2` (when `I.lo - 1 ∉ S`) or `I.hi + 2`
(when `I.hi + 1 ∉ S`). -/
def IsMaximalParityInterval (S : Finset ℤ) (I : ParityInterval) : Prop :=
  (∀ a, I.lo ≤ a → a ≤ I.hi → (a ∈ S ↔ I.mem a)) ∧
  (I.lo - 1 ∉ S → I.lo - 2 ∉ S) ∧
  (I.hi + 1 ∉ S → I.hi + 2 ∉ S)

/-- For a one-dimensional jump system `S` and potential level `k`, the fiber
`{a ∈ S | distPotential S a = k}` packaged as an `Option ParityInterval`. -/
def parityIntervalAt (S : Finset ℤ) (hS : NoGapGtOne (S : Set ℤ)) (k : ℕ) :
    Option ParityInterval :=
  let C := S.filter fun a ↦ distPotential S a = k
  if hC : C.Nonempty then
    let lo := C.min' hC
    let hi := C.max' hC
    have hloC : lo ∈ C := Finset.min'_mem C hC
    have hhiC : hi ∈ C := Finset.max'_mem C hC
    have hloS : lo ∈ S := (Finset.mem_filter.mp hloC).1
    have hhiS : hi ∈ S := (Finset.mem_filter.mp hhiC).1
    have hle : lo ≤ hi := Finset.min'_le C hi hhiC
    have hd : distCoord S lo hi = 0 := by
      rw [distCoord_of_le S hle, (Finset.mem_filter.mp hloC).2, (Finset.mem_filter.mp hhiC).2]
      omega
    have hev : Even (hi - lo) :=
      (mem_iff_even_of_distCoord_eq_zero hS hloS hhiS hle hd hle le_rfl).mp hhiS
    some ⟨lo, hi, hle, hev⟩
  else
    none

theorem mem_parityIntervalAt_iff {S : Finset ℤ} (hS : NoGapGtOne (S : Set ℤ))
    {k : ℕ} {I : ParityInterval} (hI : parityIntervalAt S hS k = some I) (a : ℤ) :
    I.mem a ↔ a ∈ S ∧ distPotential S a = k := by
  unfold parityIntervalAt at hI
  dsimp only at hI
  set C := S.filter fun b ↦ distPotential S b = k
  by_cases hC : C.Nonempty
  · rw [dite_eq_left hC] at hI
    cases hI
    have hloC : C.min' hC ∈ C := Finset.min'_mem C hC
    have hhiC : C.max' hC ∈ C := Finset.max'_mem C hC
    have hloS : C.min' hC ∈ S := (Finset.mem_filter.mp hloC).1
    have hhiS : C.max' hC ∈ S := (Finset.mem_filter.mp hhiC).1
    have hle : C.min' hC ≤ C.max' hC := Finset.min'_le C _ hhiC
    have hd : distCoord S (C.min' hC) (C.max' hC) = 0 := by
      rw [distCoord_of_le S hle, (Finset.mem_filter.mp hloC).2, (Finset.mem_filter.mp hhiC).2]
      omega
    constructor
    · rintro ⟨h1, h2, h3⟩
      have haS : a ∈ S :=
        (mem_iff_even_of_distCoord_eq_zero hS hloS hhiS hle hd h1 h2).mpr h3
      have hpot1 : distPotential S (C.min' hC) ≤ distPotential S a := distPotential_mono S h1
      have hpot2 : distPotential S a ≤ distPotential S (C.max' hC) := distPotential_mono S h2
      have hk1 : distPotential S (C.min' hC) = k := (Finset.mem_filter.mp hloC).2
      have hk2 : distPotential S (C.max' hC) = k := (Finset.mem_filter.mp hhiC).2
      exact ⟨haS, by omega⟩
    · rintro ⟨haS, hpot⟩
      have haC : a ∈ C := Finset.mem_filter.mpr ⟨haS, hpot⟩
      have h1 : C.min' hC ≤ a := Finset.min'_le C a haC
      have h2 : a ≤ C.max' hC := Finset.le_max' C a haC
      have h3 : Even (a - C.min' hC) :=
        (mem_iff_even_of_distCoord_eq_zero hS hloS hhiS hle hd h1 h2).mp haS
      exact ⟨h1, h2, h3⟩
  · rw [dite_eq_right hC] at hI
    cases hI

theorem parityIntervalAt_isSome_of_mem {S : Finset ℤ} (hS : NoGapGtOne (S : Set ℤ))
    {a : ℤ} (ha : a ∈ S) :
    ∃ I : ParityInterval, parityIntervalAt S hS (distPotential S a) = some I ∧ I.mem a := by
  have hC : (S.filter fun b ↦ distPotential S b = distPotential S a).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  have hEq : ∃ I : ParityInterval, parityIntervalAt S hS (distPotential S a) = some I := by
    unfold parityIntervalAt
    dsimp only
    rw [dite_eq_left hC]
    exact ⟨_, rfl⟩
  obtain ⟨I, hI⟩ := hEq
  exact ⟨I, hI, (mem_parityIntervalAt_iff hS hI a).mpr ⟨ha, rfl⟩⟩

/-- Every `a ∈ S` (when `S` has no gap `> 1`) belongs to a unique maximal parity interval of `S`
(`main.tex:324-325`), given by `parityIntervalAt S hS (distPotential S a)`. -/
theorem existsUnique_isMaximalParityInterval {S : Finset ℤ} (hS : NoGapGtOne (S : Set ℤ))
    {a : ℤ} (ha : a ∈ S) :
    ∃! I : ParityInterval, IsMaximalParityInterval S I ∧ I.mem a := by
  obtain ⟨I0, hI0, hI0a⟩ := parityIntervalAt_isSome_of_mem hS ha
  have hmem0 := mem_parityIntervalAt_iff hS hI0
  have hI0_max : IsMaximalParityInterval S I0 := by
    refine ⟨fun b h1 h2 ↦ ?_, ?_, ?_⟩
    · constructor
      · intro hbS
        have hlo := (hmem0 I0.lo).mp I0.mem_lo
        have hhi := (hmem0 I0.hi).mp I0.mem_hi
        have hp1 := distPotential_mono S h1
        have hp2 := distPotential_mono S h2
        exact (hmem0 b).mpr ⟨hbS, by omega⟩
      · intro hb; exact ((hmem0 b).mp hb).1
    · intro h1 h2
      have hlo := (hmem0 I0.lo).mp I0.mem_lo
      have hstep1 : distCoord S (I0.lo - 2) (I0.lo - 1) = 0 := by
        have := distCoord_eq_zero_of_not_mem_right S h1
        rwa [show I0.lo - 1 - 1 = I0.lo - 2 by omega] at this
      have hstep2 : distCoord S (I0.lo - 1) I0.lo = 0 := by
        have := distCoord_eq_zero_of_not_mem_left S h1
        rwa [show I0.lo - 1 + 1 = I0.lo by omega] at this
      have hd0 : distCoord S (I0.lo - 2) I0.lo = 0 := by
        rw [← distCoord_add_of_le S (c := I0.lo - 1) (by omega) (by omega), hstep1, hstep2]
      have hpot : distPotential S (I0.lo - 2) = distPotential S a := by
        rw [distCoord_of_le S (by omega)] at hd0
        have := distPotential_mono S (show I0.lo - 2 ≤ I0.lo by omega)
        omega
      have hmem2 : I0.mem (I0.lo - 2) := (hmem0 (I0.lo - 2)).mpr ⟨h2, hpot⟩
      have := hmem2.1; omega
    · intro h1 h2
      have hhi := (hmem0 I0.hi).mp I0.mem_hi
      have hstep1 : distCoord S I0.hi (I0.hi + 1) = 0 := by
        have := distCoord_eq_zero_of_not_mem_right S h1
        rwa [show I0.hi + 1 - 1 = I0.hi by omega] at this
      have hstep2 : distCoord S (I0.hi + 1) (I0.hi + 2) = 0 := by
        have := distCoord_eq_zero_of_not_mem_left S h1
        rwa [show I0.hi + 1 + 1 = I0.hi + 2 by omega] at this
      have hd0 : distCoord S I0.hi (I0.hi + 2) = 0 := by
        rw [← distCoord_add_of_le S (c := I0.hi + 1) (by omega) (by omega), hstep1, hstep2]
      have hpot : distPotential S (I0.hi + 2) = distPotential S a := by
        rw [distCoord_of_le S (by omega)] at hd0
        have := distPotential_mono S (show I0.hi ≤ I0.hi + 2 by omega)
        omega
      have hmem2 : I0.mem (I0.hi + 2) := (hmem0 (I0.hi + 2)).mpr ⟨h2, hpot⟩
      have := hmem2.2.1; omega
  refine ⟨I0, ⟨hI0_max, hI0a⟩, ?_⟩
  rintro I ⟨⟨hI_cov, hI_lo, hI_hi⟩, hIa⟩
  have hI_pot : ∀ b, I.mem b → distPotential S b = distPotential S a := by
    have hd_all : distCoord S I.lo I.hi = 0 := by
      rw [distCoord_eq_card_consec S I.lo_le_hi, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t ht ⟨h1, h2, ht1⟩
      have hm1 : I.mem t := (hI_cov t h1 (by omega)).mp ht
      have hm2 : I.mem (t + 1) := (hI_cov (t + 1) (by omega) h2).mp ht1
      obtain ⟨k1, hk1⟩ := hm1.2.2
      obtain ⟨k2, hk2⟩ := hm2.2.2
      omega
    intro b hb
    have hpot_lo : distPotential S I.lo = distPotential S I.hi := by
      rw [distCoord_of_le S I.lo_le_hi] at hd_all
      have := distPotential_mono S I.lo_le_hi
      omega
    have h1 := distPotential_mono S hb.1
    have h2 := distPotential_mono S hb.2.1
    have h3 := distPotential_mono S hIa.1
    have h4 := distPotential_mono S hIa.2.1
    omega
  have hsub : ∀ b, I.mem b → I0.mem b := fun b hb ↦
    (hmem0 b).mpr ⟨(hI_cov b hb.1 hb.2.1).mpr hb, hI_pot b hb⟩
  have hlo_ge : I0.lo ≤ I.lo := (hsub I.lo I.mem_lo).1
  have hhi_le : I.hi ≤ I0.hi := (hsub I.hi I.mem_hi).2.1
  have hIlo_le_hi : I.lo ≤ I.hi := I.lo_le_hi
  have hlo_eq : I.lo = I0.lo := by
    by_contra hne
    have hlt : I0.lo < I.lo := lt_of_le_of_ne hlo_ge (Ne.symm hne)
    have hpar_Ilo : Even (I.lo - I0.lo) := (hsub I.lo I.mem_lo).2.2
    have hle2 : I0.lo ≤ I.lo - 2 := by obtain ⟨k, hk⟩ := hpar_Ilo; omega
    have hmem_m2 : I.lo - 2 ∈ S :=
      ((hmem0 (I.lo - 2)).mp ⟨hle2, by omega,
        by obtain ⟨k, hk⟩ := hpar_Ilo; exact ⟨k - 1, by omega⟩⟩).1
    have hnot_m1 : I.lo - 1 ∉ S := by
      intro hm1
      have h1 := (hI0_max.1 (I.lo - 1) (by omega) (by omega)).mp hm1
      obtain ⟨k1, hk1⟩ := hpar_Ilo
      obtain ⟨k2, hk2⟩ := h1.2.2
      omega
    exact hI_lo hnot_m1 hmem_m2
  have hhi_eq : I.hi = I0.hi := by
    by_contra hne
    have hlt : I.hi < I0.hi := lt_of_le_of_ne hhi_le hne
    have hpar_Ihi : Even (I.hi - I0.lo) := (hsub I.hi I.mem_hi).2.2
    have hpar_hi0 : Even (I0.hi - I0.lo) := I0.even_sub
    have hle2 : I.hi + 2 ≤ I0.hi := by
      obtain ⟨k1, hk1⟩ := hpar_Ihi; obtain ⟨k2, hk2⟩ := hpar_hi0; omega
    have hlo0_le_Ihi : I0.lo ≤ I.hi := hlo_ge.trans hIlo_le_hi
    have hmem_p2 : I.hi + 2 ∈ S :=
      ((hmem0 (I.hi + 2)).mp ⟨by omega, hle2,
        by obtain ⟨k, hk⟩ := hpar_Ihi; exact ⟨k + 1, by omega⟩⟩).1
    have hnot_p1 : I.hi + 1 ∉ S := by
      intro hp1
      have h1 := (hI0_max.1 (I.hi + 1) (by omega) (by omega)).mp hp1
      obtain ⟨k1, hk1⟩ := hpar_Ihi
      obtain ⟨k2, hk2⟩ := h1.2.2
      omega
    exact hI_hi hnot_p1 hmem_p2
  exact ParityInterval.ext hlo_eq hhi_eq

private theorem even_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, Even (f i)) : Even (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

namespace JumpBox

variable {V : Type*}

/-- Membership `x ∈ B` in the product box `B = ∏_v B(v)` (`main.tex:318`). -/
def mem (B : JumpBox V) (x : V → ℤ) : Prop :=
  ∀ v, x v ∈ B.sets v

theorem mem_iff (B : JumpBox V) (x : V → ℤ) : B.mem x ↔ ∀ v, x v ∈ B.sets v := Iff.rfl

theorem mem.coord {B : JumpBox V} {x : V → ℤ} (hx : B.mem x) (v : V) : x v ∈ B.sets v := hx v

/-- The carrier set `{x : V → ℤ | ∀ v, x v ∈ B(v)}`. -/
def carrier (B : JumpBox V) : Set (V → ℤ) :=
  {x | B.mem x}

theorem mem_carrier_iff (B : JumpBox V) (x : V → ℤ) : x ∈ B.carrier ↔ B.mem x := Iff.rfl

/-- Minimum element `min B(v)`. -/
def minCoord (B : JumpBox V) (v : V) : ℤ :=
  (B.sets v).min' (B.nonempty v)

/-- Maximum element `max B(v)`. -/
def maxCoord (B : JumpBox V) (v : V) : ℤ :=
  (B.sets v).max' (B.nonempty v)

theorem minCoord_mem (B : JumpBox V) (v : V) : B.minCoord v ∈ B.sets v :=
  Finset.min'_mem (B.sets v) (B.nonempty v)

theorem maxCoord_mem (B : JumpBox V) (v : V) : B.maxCoord v ∈ B.sets v :=
  Finset.max'_mem (B.sets v) (B.nonempty v)

/-- Bounding condition `min B ≤ x ≤ max B` (`main.tex:319`). -/
def InBounds (B : JumpBox V) (x : V → ℤ) : Prop :=
  ∀ v, B.minCoord v ≤ x v ∧ x v ≤ B.maxCoord v

theorem inBounds_iff (B : JumpBox V) (x : V → ℤ) :
    B.InBounds x ↔ ∀ v, B.minCoord v ≤ x v ∧ x v ≤ B.maxCoord v := Iff.rfl

theorem InBounds.of_mem {B : JumpBox V} {x : V → ℤ} (hx : B.mem x) : B.InBounds x :=
  fun v ↦ ⟨Finset.min'_le _ _ (hx v), Finset.le_max' _ _ (hx v)⟩

theorem InBounds.flank_mem {B : JumpBox V} {x : V → ℤ} (hx : B.InBounds x) {v : V}
    (hv : x v ∉ B.sets v) : x v - 1 ∈ B.sets v ∧ x v + 1 ∈ B.sets v :=
  (B.no_gap v).flank_mem (B.minCoord_mem v) (B.maxCoord_mem v) (hx v).1 (hx v).2 hv

/-- Every box `B` is a jump system (`main.tex:162`). -/
theorem isJumpSystem [Fintype V] (B : JumpBox V) : IsJumpSystem B.carrier :=
  isJumpSystem_pi (fun v ↦ (B.sets v : Set ℤ)) (fun v ↦ B.nonempty v) B.no_gap

/-- Total size `B_size = ∑_v |B(v)|` (`main.tex:579`). -/
def size [Fintype V] (B : JumpBox V) : ℕ :=
  ∑ v : V, (B.sets v).card

theorem size_eq_sum [Fintype V] (B : JumpBox V) : B.size = ∑ v : V, (B.sets v).card := by rfl

/-- Number of coordinates outside `B(v)`: `q(x) = |{v ∈ V | x(v) ∉ B(v)}|` (`main.tex:320`). -/
def defectCount [Fintype V] (B : JumpBox V) (x : V → ℤ) : ℕ :=
  (Finset.univ.filter fun v ↦ x v ∉ B.sets v).card

theorem defectCount_eq_card [Fintype V] (B : JumpBox V) (x : V → ℤ) :
    B.defectCount x = (Finset.univ.filter fun v ↦ x v ∉ B.sets v).card := by rfl

theorem defectCount_eq_zero_iff [Fintype V] (B : JumpBox V) (x : V → ℤ) :
    B.defectCount x = 0 ↔ B.mem x := by
  simp [defectCount, mem, Finset.filter_eq_empty_iff]

/-- Distance `dist_B(x, y) = ∑_v dist_{B(v)}(x(v), y(v))` (`main.tex:330-331`). -/
def dist [Fintype V] (B : JumpBox V) (x y : V → ℤ) : ℕ :=
  ∑ v : V, distCoord (B.sets v) (x v) (y v)

theorem dist_eq_sum [Fintype V] (B : JumpBox V) (x y : V → ℤ) :
    B.dist x y = ∑ v : V, distCoord (B.sets v) (x v) (y v) := by rfl

theorem dist_self [Fintype V] (B : JumpBox V) (x : V → ℤ) : B.dist x x = 0 := by
  simp [dist, distCoord_self]

theorem dist_comm [Fintype V] (B : JumpBox V) (x y : V → ℤ) : B.dist x y = B.dist y x := by
  unfold dist
  exact Finset.sum_congr rfl fun v _ ↦ distCoord_comm (B.sets v) (x v) (y v)

/-- Triangle inequality for `dist_B` (`main.tex:332`). -/
theorem dist_triangle [Fintype V] (B : JumpBox V) (x y z : V → ℤ) :
    B.dist x z ≤ B.dist x y + B.dist y z := by
  calc
    B.dist x z = ∑ v : V, distCoord (B.sets v) (x v) (z v) := rfl
    _ ≤ ∑ v : V, (distCoord (B.sets v) (x v) (y v) + distCoord (B.sets v) (y v) (z v)) :=
      Finset.sum_le_sum fun v _ ↦ distCoord_triangle (B.sets v) (x v) (y v) (z v)
    _ = B.dist x y + B.dist y z := Finset.sum_add_distrib

theorem dist_add_of_between [Fintype V] (B : JumpBox V) {x z y : V → ℤ}
    (h : ∀ v, (x v ≤ z v ∧ z v ≤ y v) ∨ (y v ≤ z v ∧ z v ≤ x v)) :
    B.dist x z + B.dist z y = B.dist x y := by
  unfold dist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rcases h v with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact distCoord_add_of_le (B.sets v) h1 h2
  · rw [distCoord_comm (B.sets v) (x v) (z v), distCoord_comm (B.sets v) (z v) (y v),
      distCoord_comm (B.sets v) (x v) (y v), Nat.add_comm]
    exact distCoord_add_of_le (B.sets v) h1 h2

/-- If `min B ≤ x ≤ max B`, then `q(x) = min_{y ∈ B} ‖x - y‖₁` (`main.tex:321`). -/
theorem defectCount_eq_min_l1Norm [Fintype V] (B : JumpBox V) {x : V → ℤ} (hx : B.InBounds x) :
    (∀ y, B.mem y → B.defectCount x ≤ l1Norm (x - y)) ∧
    ∃ y, B.mem y ∧ l1Norm (x - y) = B.defectCount x := by
  constructor
  · intro y hy
    calc
      B.defectCount x = ∑ _v ∈ Finset.univ.filter (fun v ↦ x v ∉ B.sets v), 1 := by
        simp [defectCount]
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v ↦ x v ∉ B.sets v), (x v - y v).natAbs := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hnv : x v ∉ B.sets v := (Finset.mem_filter.mp hv).2
        have hne : x v ≠ y v := fun heq ↦ hnv (heq ▸ hy v)
        omega
      _ ≤ ∑ v : V, (x v - y v).natAbs :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = l1Norm (x - y) := (l1Norm_eq_sum (x - y)).symm
  · let y : V → ℤ := fun v ↦ if x v ∈ B.sets v then x v else x v + 1
    refine ⟨y, fun v ↦ ?_, ?_⟩
    · dsimp only [y]
      split_ifs with hv
      · exact hv
      · exact (hx.flank_mem hv).2
    · rw [l1Norm_eq_sum, defectCount_eq_card, Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [y, Pi.sub_apply]
      split_ifs <;> simp

/-- For any `x, y ∈ B`, `‖x - y‖₁ ≤ 2 * B.size` (`main.tex:584`). -/
theorem l1Norm_le_two_mul_size [Fintype V] (B : JumpBox V) {x y : V → ℤ}
    (hx : B.mem x) (hy : B.mem y) : l1Norm (x - y) ≤ 2 * B.size := by
  calc
    l1Norm (x - y) = ∑ v : V, (x v - y v).natAbs := l1Norm_eq_sum (x - y)
    _ ≤ ∑ v : V, (B.maxCoord v - B.minCoord v).toNat := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hx' := InBounds.of_mem hx v
      have hy' := InBounds.of_mem hy v
      omega
    _ ≤ ∑ v : V, (2 * ((B.sets v).card - 1)) :=
      Finset.sum_le_sum fun v _ ↦ max_sub_min_le_two_mul_card_sub_one (B.nonempty v) (B.no_gap v)
    _ ≤ ∑ v : V, (2 * (B.sets v).card) :=
      Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
    _ = 2 * B.size := by rw [← Finset.mul_sum]; rfl

/-- **Lemma 2.1 (`lem:parity`, `main.tex:350-367`)**: For `x, y ∈ ℤ^V` with `min B ≤ x, y ≤ max B`,
`dist_B(x, y) + ‖x - y‖₁ + q(x) + q(y)` is even. -/
theorem parity_lemma [Fintype V] (B : JumpBox V) {x y : V → ℤ}
    (hx : B.InBounds x) (hy : B.InBounds y) :
    Even (B.dist x y + l1Norm (x - y) + B.defectCount x + B.defectCount y) := by
  have hsum : B.dist x y + l1Norm (x - y) + B.defectCount x + B.defectCount y =
      ∑ v : V, (distCoord (B.sets v) (x v) (y v) + (y v - x v).natAbs +
        (if x v ∉ B.sets v then 1 else 0) + (if y v ∉ B.sets v then 1 else 0)) := by
    rw [dist_eq_sum, l1Norm_eq_sum, defectCount_eq_card, defectCount_eq_card]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_add_distrib, Pi.sub_apply]
    congr 1; congr 1; congr 1
    exact Finset.sum_congr rfl fun v _ ↦ by omega
  rw [hsum]
  exact even_finset_sum Finset.univ _ fun v _ ↦
    even_distCoord_add_natAbs (B.no_gap v) (B.minCoord_mem v) (B.maxCoord_mem v) (hx v) (hy v)

/-- Coordinate sign-flip of a vector along `s : V → Bool`. -/
def flipVec (s : V → Bool) (x : V → ℤ) : V → ℤ :=
  fun v ↦ if s v then -x v else x v

theorem flipVec_apply (s : V → Bool) (x : V → ℤ) (v : V) :
    flipVec s x v = if s v then -x v else x v := by rfl

theorem flipVec_invol (s : V → Bool) (x : V → ℤ) : flipVec s (flipVec s x) = x := by
  funext v
  unfold flipVec
  cases s v <;> simp

theorem flipVec_add (s : V → Bool) (x y : V → ℤ) :
    flipVec s (x + y) = flipVec s x + flipVec s y := by
  funext v
  unfold flipVec
  cases h : s v
  · simp [h]
  · simp only [Pi.add_apply, h, ↓reduceIte]; omega

theorem flipVec_sub (s : V → Bool) (x y : V → ℤ) :
    flipVec s (x - y) = flipVec s x - flipVec s y := by
  funext v
  unfold flipVec
  cases h : s v
  · simp [h]
  · simp only [Pi.sub_apply, h, ↓reduceIte]; omega

theorem flipVec_sum {ι : Type*} (s : V → Bool) (I : Finset ι) (f : ι → V → ℤ) :
    flipVec s (∑ i ∈ I, f i) = ∑ i ∈ I, flipVec s (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => funext v; unfold flipVec; cases s v <;> simp
  | insert a I ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, flipVec_add, ih]

theorem l1Norm_flipVec [Fintype V] (s : V → Bool) (x : V → ℤ) :
    l1Norm (flipVec s x) = l1Norm x := by
  rw [l1Norm_eq_sum, l1Norm_eq_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [flipVec_apply]
  cases s v <;> simp

theorem isTwoStepDecomp_flipVec [Fintype V] (s : V → Bool) {x y : V → ℤ} {ℓ : ℕ}
    {p : Fin ℓ → (V → ℤ)} (hp : IsTwoStepDecomp x y p) :
    IsTwoStepDecomp (flipVec s x) (flipVec s y) (fun i ↦ flipVec s (p i)) := by
  rw [isTwoStepDecomp_iff]
  refine ⟨fun i ↦ by rw [l1Norm_flipVec]; exact hp.norm_eq i, ?_, ?_⟩
  · rw [← flipVec_sub, l1Norm_flipVec]; exact hp.l1Norm_eq
  · rw [← flipVec_sub, ← flipVec_sum, hp.sum_eq]

/-- Coordinate sign-flip of a `JumpBox` along `s : V → Bool` (used to assume `x ≤ y`,
`main.tex:444`, `613`). -/
def flip (B : JumpBox V) (s : V → Bool) : JumpBox V where
  sets := fun v ↦ if s v then (B.sets v).image Neg.neg else B.sets v
  nonempty := fun v ↦ by
    cases h : s v
    · simp [B.nonempty v]
    · simp [(B.nonempty v).image Neg.neg]
  no_gap := fun v ↦ by
    cases h : s v
    · simp [B.no_gap v]
    · simp only [↓reduceIte]
      have hset : (((B.sets v).image Neg.neg : Finset ℤ) : Set ℤ) =
          {z : ℤ | -z ∈ (B.sets v : Set ℤ)} := by
        ext z
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
        exact ⟨fun ⟨w, hw, hweq⟩ ↦ by subst hweq; simpa using hw,
          fun hz ↦ ⟨-z, hz, neg_neg z⟩⟩
      rw [hset]
      exact (B.no_gap v).neg

theorem sets_flip (B : JumpBox V) (s : V → Bool) (v : V) :
    (B.flip s).sets v = if s v then (B.sets v).image Neg.neg else B.sets v := by rfl

theorem mem_flip_iff (B : JumpBox V) (s : V → Bool) (x : V → ℤ) :
    (B.flip s).mem (flipVec s x) ↔ B.mem x := by
  unfold mem flip flipVec
  refine forall_congr' fun v ↦ ?_
  cases h : s v
  · simp [h]
  · simp only [h, ↓reduceIte, Finset.mem_image]
    refine ⟨fun ⟨w, hw, hweq⟩ ↦ ?_, fun hx ↦ ⟨x v, hx, rfl⟩⟩
    have hwx : w = x v := by omega
    rwa [← hwx]

theorem dist_flip [Fintype V] (B : JumpBox V) (s : V → Bool) (x y : V → ℤ) :
    (B.flip s).dist (flipVec s x) (flipVec s y) = B.dist x y := by
  unfold dist flip flipVec
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases h : s v
  · simp [h]
  · simp only [h, ↓reduceIte]; exact distCoord_neg (B.sets v) (x v) (y v)

theorem defectCount_flip [Fintype V] (B : JumpBox V) (s : V → Bool) (x : V → ℤ) :
    (B.flip s).defectCount (flipVec s x) = B.defectCount x := by
  unfold defectCount flip flipVec
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases s v
  · simp
  · simp only [↓reduceIte, Finset.mem_image]
    constructor
    · intro hn hx; exact hn ⟨x v, hx, rfl⟩
    · intro hn ⟨w, hw, hweq⟩
      have hwx : w = x v := by omega
      exact hn (hwx ▸ hw)

/-- Flip signs so that `flipVec (orientSign x y) x ≤ flipVec (orientSign x y) y`. -/
def orientSign (x y : V → ℤ) : V → Bool :=
  fun v ↦ decide (y v < x v)

theorem flipVec_orientSign_le (x y : V → ℤ) (v : V) :
    flipVec (orientSign x y) x v ≤ flipVec (orientSign x y) y v := by
  unfold flipVec orientSign
  by_cases h : y v < x v <;> simp [h] <;> omega

end JumpBox

end Papers.arxiv_2209_00779
