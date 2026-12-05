module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Ramazi, Mohammad Hossein Roohi,
   "Characterizing Oscillations in Heterogeneous Populations of Coordinators and
   Anticoordinators", arXiv:2202.00223, https://arxiv.org/abs/2202.00223. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00223.Model
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stability Distance, Stability Sets, and Basic Benchmarks

This helper module for `Papers.arxiv_2202_00223.StabilityDefs` formalizes the first part of
Section 6 of `arXiv:2202.00223`:
$L^1$ state metric, set distance in `ℕ∞`, Lyapunov stability,
equality sets $\mathcal{L}(\mathbf{z})$ and $\mathcal{R}(\mathbf{z})$, temper-floor strict
monotonicity, 1-based perturbations, and the basic wandering
benchmarks $z_{\mathcal{W}}, n_{\mathcal{W}}, z^{\mathtt{e}}, z^{\mathtt{f}}$.

## Main declarations

* `l1Dist`, `distToSet`, `IsStable`, `lem_stabilityDefinition`
* `LSet`, `RSet`, `TauFloorStrictAnti`, `tauAntiExt_floor_strictAntiOn`
* `State.addOneAnti`, `State.subOneAnti`, `State.addOneCoord`, `State.subOneCoord`,
  `addOneAnti_mem_ISet_iff`, `subOneAnti_mem_ISet_iff`
* `zW`, `nW`, `benchE`, `benchF`
-/

@[expose] public section

namespace Papers.arxiv_2202_00223

section Distance

variable {P : Population}

/-- Discrete $L^1$ distance $\|\mathbf{x} - \mathbf{y}\|$ between two population states. -/
def l1Dist {P : Population} (x y : State P) : ℕ :=
  (∑ i : Fin P.b, Int.natAbs ((x.xAnti i : ℤ) - y.xAnti i)) +
    (∑ j : Fin P.b', Int.natAbs ((x.xCoord j : ℤ) - y.xCoord j))

theorem l1Dist_def (x y : State P) :
    l1Dist x y =
      (∑ i : Fin P.b, Int.natAbs ((x.xAnti i : ℤ) - y.xAnti i)) +
        (∑ j : Fin P.b', Int.natAbs ((x.xCoord j : ℤ) - y.xCoord j)) := rfl

@[simp] theorem l1Dist_self (x : State P) : l1Dist x x = 0 := by simp [l1Dist]

theorem l1Dist_comm (x y : State P) : l1Dist x y = l1Dist y x := by
  simp only [l1Dist]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> rw [← Int.natAbs_neg] <;> ring_nf

private lemma sum_natAbs_tri {ι : Type*} (f g h : ι → ℕ) [Fintype ι] :
    ∑ i : ι, Int.natAbs ((f i : ℤ) - h i) ≤
      (∑ i : ι, Int.natAbs ((f i : ℤ) - g i)) +
        (∑ i : ι, Int.natAbs ((g i : ℤ) - h i)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ht := Int.natAbs_add_le ((f i : ℤ) - g i) ((g i : ℤ) - h i)
  rwa [show ((f i : ℤ) - g i) + ((g i : ℤ) - h i) = (f i : ℤ) - h i by ring] at ht

theorem l1Dist_triangle (x y z : State P) : l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  have hA := sum_natAbs_tri x.xAnti y.xAnti z.xAnti
  have hC := sum_natAbs_tri x.xCoord y.xCoord z.xCoord
  simp only [l1Dist]; omega

@[simp] theorem l1Dist_eq_zero_iff (x y : State P) : l1Dist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact l1Dist_self x⟩
  simp only [l1Dist, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff,
    Finset.mem_univ, forall_true_left] at h
  ext i <;> [have := h.1 i; have := h.2 i] <;> omega

private lemma sum_eq_one_of_single {ι : Type*} [Fintype ι] (f g : ι → ℕ) (i : ι)
    (hi : Int.natAbs ((f i : ℤ) - g i) = 1) (hrest : ∀ k ≠ i, g k = f k) :
    ∑ k : ι, Int.natAbs ((f k : ℤ) - g k) = 1 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h0 : ∑ k ∈ Finset.univ.erase i, Int.natAbs ((f k : ℤ) - g k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [hrest k (Finset.ne_of_mem_erase hk)]; simp
  omega

@[simp] theorem l1Dist_addAnti (x : State P) (i : Fin P.b) (h : x.xAnti i < P.nAnti i) :
    l1Dist x (x.addAnti i h) = 1 := by
  have hA := sum_eq_one_of_single x.xAnti (x.addAnti i h).xAnti i (by simp)
    (fun k hk ↦ by simp [hk])
  simp [l1Dist, hA]

@[simp] theorem l1Dist_subAnti (x : State P) (i : Fin P.b) (h : 0 < x.xAnti i) :
    l1Dist x (x.subAnti i h) = 1 := by
  have hA := sum_eq_one_of_single x.xAnti (x.subAnti i h).xAnti i (by simp; omega)
    (fun k hk ↦ by simp [hk])
  simp [l1Dist, hA]

@[simp] theorem l1Dist_addCoord (x : State P) (j : Fin P.b') (h : x.xCoord j < P.nCoord j) :
    l1Dist x (x.addCoord j h) = 1 := by
  have hC := sum_eq_one_of_single x.xCoord (x.addCoord j h).xCoord j (by simp)
    (fun l hl ↦ by simp [hl])
  simp [l1Dist, hC]

@[simp] theorem l1Dist_subCoord (x : State P) (j : Fin P.b') (h : 0 < x.xCoord j) :
    l1Dist x (x.subCoord j h) = 1 := by
  have hC := sum_eq_one_of_single x.xCoord (x.subCoord j h).xCoord j (by simp; omega)
    (fun l hl ↦ by simp [hl])
  simp [l1Dist, hC]

private lemma sum_eq_one_extract {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∑ k ∈ s, f k = 1) : ∃ i ∈ s, f i = 1 ∧ ∀ k ∈ s, k ≠ i → f k = 0 := by
  classical
  have hex : ∃ i ∈ s, f i ≠ 0 := by
    by_contra hnone; push Not at hnone; have := Finset.sum_eq_zero hnone; omega
  obtain ⟨i, his, hfi⟩ := hex
  have hsplit := Finset.add_sum_erase s f his
  refine ⟨i, his, by omega, fun k hks hki ↦ ?_⟩
  exact Finset.sum_eq_zero_iff.mp (by omega : ∑ k ∈ s.erase i, f k = 0) k
    (Finset.mem_erase.mpr ⟨hki, hks⟩)

/-- Characterization of unit $L^1$ distance in terms of single-coordinate perturbations. -/
theorem l1Dist_eq_one_iff (x y : State P) :
    l1Dist x y = 1 ↔
      (∃ (i : Fin P.b) (h : x.xAnti i < P.nAnti i), y = x.addAnti i h) ∨
      (∃ (i : Fin P.b) (h : 0 < x.xAnti i), y = x.subAnti i h) ∨
      (∃ (j : Fin P.b') (h : x.xCoord j < P.nCoord j), y = x.addCoord j h) ∨
      (∃ (j : Fin P.b') (h : 0 < x.xCoord j), y = x.subCoord j h) := by
  constructor
  · intro h; rw [l1Dist_def] at h
    rcases (by omega :
        (∑ i : Fin P.b, Int.natAbs ((x.xAnti i : ℤ) - y.xAnti i) = 1 ∧
          ∑ j : Fin P.b', Int.natAbs ((x.xCoord j : ℤ) - y.xCoord j) = 0) ∨
        (∑ i : Fin P.b, Int.natAbs ((x.xAnti i : ℤ) - y.xAnti i) = 0 ∧
          ∑ j : Fin P.b', Int.natAbs ((x.xCoord j : ℤ) - y.xCoord j) = 1)) with
      ⟨hA, hC⟩ | ⟨hA, hC⟩
    · obtain ⟨i, _, hdi, hrest⟩ := sum_eq_one_extract Finset.univ _ hA
      have hC0 : ∀ j : Fin P.b', y.xCoord j = x.xCoord j := fun j ↦ by
        have := Finset.sum_eq_zero_iff.mp hC j (Finset.mem_univ j); omega
      have hArest : ∀ k ≠ i, y.xAnti k = x.xAnti k := fun k hk ↦ by
        have := hrest k (Finset.mem_univ k) hk; omega
      rcases (by omega : y.xAnti i = x.xAnti i + 1 ∨ x.xAnti i = y.xAnti i + 1) with hi | hi
      · left; refine ⟨i, lt_of_lt_of_le (by omega) (y.hxAnti i), ?_⟩
        ext k <;> [by_cases hk : k = i <;> simp [hk, hi, hArest]; simp [hC0]]
      · right; left; refine ⟨i, by omega, ?_⟩
        ext k
        · by_cases hk : k = i
          · subst hk; simp; omega
          · simp [hk, hArest k hk]
        · simp [hC0]
    · obtain ⟨j, _, hdj, hrest⟩ := sum_eq_one_extract Finset.univ _ hC
      have hA0 : ∀ i : Fin P.b, y.xAnti i = x.xAnti i := fun i ↦ by
        have := Finset.sum_eq_zero_iff.mp hA i (Finset.mem_univ i); omega
      have hCrest : ∀ l ≠ j, y.xCoord l = x.xCoord l := fun l hl ↦ by
        have := hrest l (Finset.mem_univ l) hl; omega
      rcases (by omega : y.xCoord j = x.xCoord j + 1 ∨ x.xCoord j = y.xCoord j + 1) with hj | hj
      · right; right; left; refine ⟨j, lt_of_lt_of_le (by omega) (y.hxCoord j), ?_⟩
        ext l <;> [simp [hA0]; by_cases hl : l = j <;> simp [hl, hj, hCrest]]
      · right; right; right; refine ⟨j, by omega, ?_⟩
        ext l
        · simp [hA0]
        · by_cases hl : l = j
          · subst hl; simp; omega
          · simp [hl, hCrest l hl]
  · rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp

theorem l1Dist_step_le_one {x y : State P} (h : IsStep x y) : l1Dist x y ≤ 1 := by
  rcases h with ⟨⟨k, c⟩, ha, rfl⟩
  cases k with
  | anti i =>
    cases c with
    | A =>
      have ha' : 0 < x.xAnti i := ha
      change l1Dist x (if Activation.nextStrategy x ⟨.anti i, .A⟩ = .B
        then x.subAnti i ha' else x) ≤ 1; split_ifs <;> simp
    | B =>
      have ha' : x.xAnti i < P.nAnti i := ha
      change l1Dist x (if Activation.nextStrategy x ⟨.anti i, .B⟩ = .A
        then x.addAnti i ha' else x) ≤ 1; split_ifs <;> simp
  | coord j =>
    cases c with
    | A =>
      have ha' : 0 < x.xCoord j := ha
      change l1Dist x (if Activation.nextStrategy x ⟨.coord j, .A⟩ = .B
        then x.subCoord j ha' else x) ≤ 1; split_ifs <;> simp
    | B =>
      have ha' : x.xCoord j < P.nCoord j := ha
      change l1Dist x (if Activation.nextStrategy x ⟨.coord j, .B⟩ = .A
        then x.addCoord j ha' else x) ≤ 1; split_ifs <;> simp

theorem l1Dist_le_one_anti_monotone_dichotomy {x y : State P} (h : l1Dist x y ≤ 1) :
    (∀ i : Fin P.b, x.xAnti i ≤ y.xAnti i) ∨ (∀ i : Fin P.b, y.xAnti i ≤ x.xAnti i) := by
  rcases Nat.eq_zero_or_pos (l1Dist x y) with h0 | hpos
  · rw [l1Dist_eq_zero_iff] at h0; subst h0; exact Or.inl fun _ ↦ le_rfl
  · rcases (l1Dist_eq_one_iff x y).mp (by omega) with
      ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · left; intro k; by_cases hk : k = i <;> simp [hk]
    · right; intro k; by_cases hk : k = i <;> simp [hk]
    · left; intro _; simp
    · left; intro _; simp

/-- Set distance $\|\mathbf{x}\|_{\mathcal{O}} =
\inf_{\mathbf{y} \in \mathcal{O}} \|\mathbf{x} - \mathbf{y}\|$ in `ℕ∞`. -/
noncomputable def distToSet {P : Population} (x : State P) (O : Set (State P)) : ℕ∞ :=
  ⨅ y ∈ O, (l1Dist x y : ℕ∞)

theorem distToSet_def (x : State P) (O : Set (State P)) :
    distToSet x O = ⨅ y ∈ O, (l1Dist x y : ℕ∞) := rfl

theorem distToSet_le_of_mem {x y : State P} {O : Set (State P)} (hy : y ∈ O) :
    distToSet x O ≤ (l1Dist x y : ℕ∞) := iInf₂_le y hy

theorem distToSet_le_natCast_iff {x : State P} {O : Set (State P)} {k : ℕ} :
    distToSet x O ≤ k ↔ ∃ y ∈ O, l1Dist x y ≤ k := by
  refine ⟨fun h ↦ ?_, fun ⟨y, hy, hle⟩ ↦ le_trans (distToSet_le_of_mem hy) (Nat.cast_le.mpr hle)⟩
  by_cases hne : O.Nonempty
  · have : Nonempty { y // y ∈ O } := ⟨⟨hne.some, hne.some_mem⟩⟩
    obtain ⟨⟨y, hy⟩, hymin⟩ := ENat.exists_eq_iInf (fun y : { y // y ∈ O } ↦ (l1Dist x y.1 : ℕ∞))
    have hle : (l1Dist x y : ℕ∞) ≤ distToSet x O := by
      rw [show (l1Dist x y : ℕ∞) = ⨅ z : { z // z ∈ O }, (l1Dist x z.1 : ℕ∞) from hymin,
        distToSet_def]
      exact le_iInf₂ fun z hz ↦ iInf_le (fun w : { w // w ∈ O } ↦ (l1Dist x w.1 : ℕ∞)) ⟨z, hz⟩
    exact ⟨y, hy, Nat.cast_le.mp (le_trans hle h)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne; simp [distToSet] at h

@[simp] theorem distToSet_eq_zero_iff (x : State P) (O : Set (State P)) :
    distToSet x O = 0 ↔ x ∈ O := by
  refine ⟨fun h ↦ ?_, fun hx ↦ le_antisymm (distToSet_le_natCast_iff.mpr ⟨x, hx, by simp⟩) bot_le⟩
  obtain ⟨y, hy, hy0⟩ := distToSet_le_natCast_iff.mp (le_of_eq h)
  rwa [(l1Dist_eq_zero_iff x y).mp (Nat.le_zero.mp hy0)]

theorem distToSet_le_one_iff (x : State P) (O : Set (State P)) :
    distToSet x O ≤ 1 ↔ ∃ y ∈ O, l1Dist x y ≤ 1 := by
  simpa using (distToSet_le_natCast_iff (x := x) (O := O) (k := 1))

theorem distToSet_eq_one_iff (x : State P) (O : Set (State P)) :
    distToSet x O = 1 ↔ x ∉ O ∧ ∃ y ∈ O, l1Dist x y = 1 := by
  constructor
  · intro h
    have hx : x ∉ O := fun hm ↦ zero_ne_one ((distToSet_eq_zero_iff x O).mpr hm ▸ h)
    obtain ⟨y, hy, hy1⟩ := (distToSet_le_one_iff x O).mp (le_of_eq h)
    have hne : l1Dist x y ≠ 0 := fun h0 ↦ hx ((l1Dist_eq_zero_iff x y).mp h0 ▸ hy)
    exact ⟨hx, y, hy, by omega⟩
  · rintro ⟨hx, y, hy, hy1⟩
    have hle := (distToSet_le_one_iff x O).mpr ⟨y, hy, hy1.le⟩
    have hne0 : distToSet x O ≠ 0 := fun h0 ↦ hx ((distToSet_eq_zero_iff x O).mp h0)
    exact le_antisymm hle (Order.succ_le_of_lt (pos_iff_ne_zero.mpr hne0))

theorem two_le_distToSet_iff (x : State P) (O : Set (State P)) :
    2 ≤ distToSet x O ↔ ∀ y ∈ O, 2 ≤ l1Dist x y := by
  rw [distToSet_def]
  exact ⟨fun h y hy ↦ Nat.cast_le.mp (le_trans h (iInf₂_le y hy)),
    fun h ↦ le_iInf₂ fun y hy ↦ Nat.cast_le.mpr (h y hy)⟩

@[simp] theorem distToSet_eq_top_iff (x : State P) (O : Set (State P)) :
    distToSet x O = ⊤ ↔ O = ∅ := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp [distToSet]⟩
  by_contra hne; obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hle := distToSet_le_of_mem (x := x) hy
  rw [h] at hle; exact absurd hle (by simp)

/-- Stability of $\mathcal{O} \subseteq \mathcal{X}$. -/
def IsStable {P : Population} (O : Set (State P)) : Prop :=
  ∀ traj, IsTrajectory traj → distToSet (traj 0) O ≤ 1 → ∀ t, distToSet (traj t) O ≤ 1

/-- One-step characterization of stability for a positively invariant set $\mathcal{O}$. -/
theorem lem_stabilityDefinition {O : Set (State P)} (hO : IsPosInvariant O) :
    IsStable O ↔ ∀ ⦃x y : State P⦄, distToSet x O = 1 → IsStep x y → distToSet y O ≤ 1 := by
  constructor
  · intro hSt x y hx hxy; classical
    have hex : ∀ z : State P, { w : State P // IsStep z w } := fun z ↦
      ⟨Classical.choose (exists_isStep z), Classical.choose_spec (exists_isStep z)⟩
    let tail : ℕ → State P := Nat.rec y (fun _ cur ↦ (hex cur).1)
    let traj : ℕ → State P := fun t ↦ match t with | 0 => x | k + 1 => tail k
    exact hSt traj (fun t ↦ by cases t <;> [exact hxy; exact (hex _).2]) (by simp [traj, hx]) 1
  · intro hstep traj htraj h0 t
    induction t with
    | zero => exact h0
    | succ t ih =>
      by_cases h0t : distToSet (traj t) O = 0
      · have hmem1 := hO ((distToSet_eq_zero_iff (traj t) O).mp h0t) (htraj t)
        rw [(distToSet_eq_zero_iff (traj (t + 1)) O).mpr hmem1]; exact zero_le_one
      · exact hstep (le_antisymm ih (Order.succ_le_of_lt (pos_iff_ne_zero.mpr h0t))) (htraj t)

end Distance

section StabilitySets

variable {P : Population}

/-- Wandering indices $i \in (p, q)$ where $(\mathfrak{L})$ holds with equality. -/
noncomputable def LSet (P : Population) (p q p' : ℕ) (z : State P) : Finset ℕ := by
  classical
  exact (Finset.Ico (p + 1) q).filter fun i ↦
    ((P.sumNCoordLt p' + P.sumNAntiLt p + sumXAntiIcc z i (q - 1) : ℕ) : ℤ) =
      ⌊P.tauAntiExt i⌋ + 1

/-- Wandering indices $i \in (p, q)$ where $(\mathfrak{R})$ holds with equality. -/
noncomputable def RSet (P : Population) (p q q' : ℕ) (z : State P) : Finset ℕ := by
  classical
  exact (Finset.Ico (p + 1) q).filter fun i ↦
    ((P.sumNCoordLt (q' - 1) + P.sumNAntiLt p +
      sumXAntiIcc z (p + 1) i + P.sumNAntiIcc (i + 1) (q - 1) : ℕ) : ℤ) =
      ⌊P.tauAntiExt i⌋ + 1

theorem mem_LSet_iff (P : Population) (p q p' : ℕ) (z : State P) (i : ℕ) :
    i ∈ LSet P p q p' z ↔ p + 1 ≤ i ∧ i < q ∧
      ((P.sumNCoordLt p' + P.sumNAntiLt p + sumXAntiIcc z i (q - 1) : ℕ) : ℤ) =
        ⌊P.tauAntiExt i⌋ + 1 := by
  classical
  simp [LSet, Finset.mem_Ico, and_assoc]

theorem mem_RSet_iff (P : Population) (p q q' : ℕ) (z : State P) (i : ℕ) :
    i ∈ RSet P p q q' z ↔ p + 1 ≤ i ∧ i < q ∧
      ((P.sumNCoordLt (q' - 1) + P.sumNAntiLt p +
        sumXAntiIcc z (p + 1) i + P.sumNAntiIcc (i + 1) (q - 1) : ℕ) : ℤ) =
        ⌊P.tauAntiExt i⌋ + 1 := by
  classical
  simp [RSet, Finset.mem_Ico, and_assoc]

theorem LSet_subset_Ico (P : Population) (p q p' : ℕ) (z : State P) :
    LSet P p q p' z ⊆ Finset.Ico (p + 1) q := by
  classical
  exact Finset.filter_subset _ _

theorem RSet_subset_Ico (P : Population) (p q q' : ℕ) (z : State P) :
    RSet P p q q' z ⊆ Finset.Ico (p + 1) q := by
  classical
  exact Finset.filter_subset _ _

/-- Condition that anticoordinator temper floors are strictly decreasing in type index. -/
def TauFloorStrictAnti (P : Population) : Prop :=
  ∀ i : Fin P.b, 0 < i.val → ⌊P.tauAnti i⌋ < ⌊P.tauAnti ⟨i.val - 1, by omega⟩⌋

theorem tauFloorStrictAnti_strictAnti {P : Population} (h : TauFloorStrictAnti P) :
    StrictAnti (fun i : Fin P.b ↦ ⌊P.tauAnti i⌋) := by
  have haux : ∀ (m : ℕ) (hm : m < P.b) (a : ℕ) (ha : a < P.b),
      a < m → ⌊P.tauAnti ⟨m, hm⟩⌋ < ⌊P.tauAnti ⟨a, ha⟩⌋ := by
    intro m; induction m with
    | zero => intro _ a _ ha0; omega
    | succ k ih =>
      intro hk a ha hak
      have hstep := h ⟨k + 1, hk⟩ (Nat.succ_pos k)
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hak) with rfl | hlt
      · exact hstep
      · exact lt_trans hstep (ih (by omega) a ha hlt)
  exact fun i j hij ↦ haux j.val j.isLt i.val i.isLt hij

theorem tauAntiExt_floor_strictAntiOn {P : Population} (h : TauFloorStrictAnti P)
    {k l : ℕ} (hkl : k < l) (hl : l ≤ P.b + 1) : ⌊P.tauAntiExt l⌋ < ⌊P.tauAntiExt k⌋ := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hmem := (P.tauAnti_mem_Icc ⟨0, P.hb⟩).2; rw [← Population.totalPop_def] at hmem
    have hfl1 : ⌊P.tauAntiExt 1⌋ ≤ (P.totalPop : ℤ) - 1 := by
      rw [P.tauAntiExt_succ ⟨0, P.hb⟩]; exact Int.floor_le_iff.mpr (by push_cast; linarith)
    have hfl_le : ⌊P.tauAntiExt l⌋ ≤ ⌊P.tauAntiExt 1⌋ :=
      Int.floor_mono (P.tauAntiExt_antiOn hkl hl)
    have h0 : ⌊P.tauAntiExt 0⌋ = (P.totalPop : ℤ) := by
      rw [Population.tauAntiExt_zero, Int.floor_natCast]
    omega
  · by_cases hlb : l ≤ P.b
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have heqK : P.tauAntiExt k = P.tauAnti ⟨k - 1, by omega⟩ := by
        simpa [show k - 1 + 1 = k by omega] using P.tauAntiExt_succ ⟨k - 1, by omega⟩
      have heqL : P.tauAntiExt l = P.tauAnti ⟨l - 1, by omega⟩ := by
        simpa [show l - 1 + 1 = l by omega] using P.tauAntiExt_succ ⟨l - 1, by omega⟩
      rw [heqK, heqL]; exact tauFloorStrictAnti_strictAnti h (Fin.mk_lt_mk.mpr (by omega))
    · have hl_eq : l = P.b + 1 := by omega
      subst hl_eq
      have hbot : P.tauAntiExt (P.b + 1) = -2 := P.tauAntiExt_of_gt (Nat.lt_succ_self P.b)
      have heqK : P.tauAntiExt k = P.tauAnti ⟨k - 1, by omega⟩ := by
        simpa [show k - 1 + 1 = k by omega] using P.tauAntiExt_succ ⟨k - 1, by omega⟩
      have hfl0 : (0 : ℤ) ≤ ⌊P.tauAnti ⟨k - 1, by omega⟩⌋ :=
        Int.floor_nonneg.mpr (P.tauAnti_mem_Icc ⟨k - 1, by omega⟩).1
      have hm2 : ⌊(-2 : ℝ)⌋ = -2 := by norm_num
      rw [hbot, heqK]; omega

namespace State

/-- Increment the $\mathtt{A}$-playing count at 1-based anticoordinator index `s`. -/
def addOneAnti (x : State P) (s : ℕ) (hs : 1 ≤ s ∧ s ≤ P.b)
    (h : x.xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩) : State P :=
  x.addAnti ⟨s - 1, by omega⟩ h

/-- Decrement the $\mathtt{A}$-playing count at 1-based anticoordinator index `s`. -/
def subOneAnti (x : State P) (s : ℕ) (hs : 1 ≤ s ∧ s ≤ P.b)
    (h : 0 < x.xAnti ⟨s - 1, by omega⟩) : State P :=
  x.subAnti ⟨s - 1, by omega⟩ h

/-- Increment the $\mathtt{A}$-playing count at 1-based coordinator index `j`. -/
def addOneCoord (x : State P) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : x.xCoord ⟨j - 1, by omega⟩ < P.nCoord ⟨j - 1, by omega⟩) : State P :=
  x.addCoord ⟨j - 1, by omega⟩ h

/-- Decrement the $\mathtt{A}$-playing count at 1-based coordinator index `j`. -/
def subOneCoord (x : State P) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : 0 < x.xCoord ⟨j - 1, by omega⟩) : State P :=
  x.subCoord ⟨j - 1, by omega⟩ h

@[simp] theorem addOneAnti_xAnti_same (x : State P) (s : ℕ) (hs : 1 ≤ s ∧ s ≤ P.b)
    (h : x.xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩) :
    (x.addOneAnti s hs h).xAnti ⟨s - 1, by omega⟩ = x.xAnti ⟨s - 1, by omega⟩ + 1 :=
  addAnti_xAnti_same x ⟨s - 1, by omega⟩ h
@[simp] theorem addOneAnti_xAnti_ne (x : State P) {s : ℕ} (hs : 1 ≤ s ∧ s ≤ P.b)
    (h : x.xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩) {k : Fin P.b}
    (hk : k.val + 1 ≠ s) : (x.addOneAnti s hs h).xAnti k = x.xAnti k :=
  addAnti_xAnti_ne x h (fun heq ↦ hk (by simp [heq]; omega))
@[simp] theorem addOneAnti_xCoord (x : State P) (s : ℕ) (hs : 1 ≤ s ∧ s ≤ P.b)
    (h : x.xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩) :
    (x.addOneAnti s hs h).xCoord = x.xCoord := rfl
@[simp] theorem subOneAnti_xAnti_same (x : State P) (s : ℕ) (hs : 1 ≤ s ∧ s ≤ P.b)
    (h : 0 < x.xAnti ⟨s - 1, by omega⟩) :
    (x.subOneAnti s hs h).xAnti ⟨s - 1, by omega⟩ = x.xAnti ⟨s - 1, by omega⟩ - 1 :=
  subAnti_xAnti_same x ⟨s - 1, by omega⟩ h
@[simp] theorem subOneAnti_xAnti_ne (x : State P) {s : ℕ} (hs : 1 ≤ s ∧ s ≤ P.b)
    (h : 0 < x.xAnti ⟨s - 1, by omega⟩) {k : Fin P.b} (hk : k.val + 1 ≠ s) :
    (x.subOneAnti s hs h).xAnti k = x.xAnti k :=
  subAnti_xAnti_ne x h (fun heq ↦ hk (by simp [heq]; omega))
@[simp] theorem subOneAnti_xCoord (x : State P) (s : ℕ) (hs : 1 ≤ s ∧ s ≤ P.b)
    (h : 0 < x.xAnti ⟨s - 1, by omega⟩) : (x.subOneAnti s hs h).xCoord = x.xCoord := rfl
@[simp] theorem addOneCoord_xCoord_same (x : State P) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : x.xCoord ⟨j - 1, by omega⟩ < P.nCoord ⟨j - 1, by omega⟩) :
    (x.addOneCoord j hj h).xCoord ⟨j - 1, by omega⟩ = x.xCoord ⟨j - 1, by omega⟩ + 1 :=
  addCoord_xCoord_same x ⟨j - 1, by omega⟩ h
@[simp] theorem addOneCoord_xCoord_ne (x : State P) {j : ℕ} (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : x.xCoord ⟨j - 1, by omega⟩ < P.nCoord ⟨j - 1, by omega⟩) {l : Fin P.b'}
    (hl : l.val + 1 ≠ j) : (x.addOneCoord j hj h).xCoord l = x.xCoord l :=
  addCoord_xCoord_ne x h (fun heq ↦ hl (by simp [heq]; omega))
@[simp] theorem addOneCoord_xAnti (x : State P) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : x.xCoord ⟨j - 1, by omega⟩ < P.nCoord ⟨j - 1, by omega⟩) :
    (x.addOneCoord j hj h).xAnti = x.xAnti := rfl
@[simp] theorem subOneCoord_xCoord_same (x : State P) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : 0 < x.xCoord ⟨j - 1, by omega⟩) :
    (x.subOneCoord j hj h).xCoord ⟨j - 1, by omega⟩ = x.xCoord ⟨j - 1, by omega⟩ - 1 :=
  subCoord_xCoord_same x ⟨j - 1, by omega⟩ h
@[simp] theorem subOneCoord_xCoord_ne (x : State P) {j : ℕ} (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : 0 < x.xCoord ⟨j - 1, by omega⟩) {l : Fin P.b'} (hl : l.val + 1 ≠ j) :
    (x.subOneCoord j hj h).xCoord l = x.xCoord l :=
  subCoord_xCoord_ne x h (fun heq ↦ hl (by simp [heq]; omega))
@[simp] theorem subOneCoord_xAnti (x : State P) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : 0 < x.xCoord ⟨j - 1, by omega⟩) : (x.subOneCoord j hj h).xAnti = x.xAnti := rfl

@[simp] theorem numA_addOneAnti (x : State P) (s : ℕ) (hs : 1 ≤ s ∧ s ≤ P.b)
    (h : x.xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩) :
    (x.addOneAnti s hs h).numA = x.numA + 1 := numA_addAnti x ⟨s - 1, by omega⟩ h
@[simp] theorem numA_subOneAnti (x : State P) (s : ℕ) (hs : 1 ≤ s ∧ s ≤ P.b)
    (h : 0 < x.xAnti ⟨s - 1, by omega⟩) :
    (x.subOneAnti s hs h).numA = x.numA - 1 := numA_subAnti x ⟨s - 1, by omega⟩ h
@[simp] theorem numA_addOneCoord (x : State P) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : x.xCoord ⟨j - 1, by omega⟩ < P.nCoord ⟨j - 1, by omega⟩) :
    (x.addOneCoord j hj h).numA = x.numA + 1 := numA_addCoord x ⟨j - 1, by omega⟩ h
@[simp] theorem numA_subOneCoord (x : State P) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : 0 < x.xCoord ⟨j - 1, by omega⟩) :
    (x.subOneCoord j hj h).numA = x.numA - 1 := numA_subCoord x ⟨j - 1, by omega⟩ h

end State

@[simp] theorem l1Dist_addOneAnti (x : State P) (s : ℕ) (hs : 1 ≤ s ∧ s ≤ P.b)
    (h : x.xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩) :
    l1Dist x (x.addOneAnti s hs h) = 1 := l1Dist_addAnti x ⟨s - 1, by omega⟩ h
@[simp] theorem l1Dist_subOneAnti (x : State P) (s : ℕ) (hs : 1 ≤ s ∧ s ≤ P.b)
    (h : 0 < x.xAnti ⟨s - 1, by omega⟩) :
    l1Dist x (x.subOneAnti s hs h) = 1 := l1Dist_subAnti x ⟨s - 1, by omega⟩ h
@[simp] theorem l1Dist_addOneCoord (x : State P) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : x.xCoord ⟨j - 1, by omega⟩ < P.nCoord ⟨j - 1, by omega⟩) :
    l1Dist x (x.addOneCoord j hj h) = 1 := l1Dist_addCoord x ⟨j - 1, by omega⟩ h
@[simp] theorem l1Dist_subOneCoord (x : State P) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : 0 < x.xCoord ⟨j - 1, by omega⟩) :
    l1Dist x (x.subOneCoord j hj h) = 1 := l1Dist_subCoord x ⟨j - 1, by omega⟩ h

theorem addOneAnti_subOneAnti_cancel (x : State P) {s : ℕ} (hs : 1 ≤ s ∧ s ≤ P.b)
    (hsa : x.xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩)
    (hpos : 0 < (x.addOneAnti s hs hsa).xAnti ⟨s - 1, by omega⟩) :
    (x.addOneAnti s hs hsa).subOneAnti s hs hpos = x := by
  ext i
  · by_cases his : i.val + 1 = s
    · rw [show i = (⟨s - 1, by omega⟩ : Fin P.b) from Fin.ext (by dsimp; omega)]
      simp
    · simp [his]
  · rfl

theorem subOneAnti_addOneAnti_cancel (x : State P) {s : ℕ} (hs : 1 ≤ s ∧ s ≤ P.b)
    (hsa : 0 < x.xAnti ⟨s - 1, by omega⟩)
    (hlt : (x.subOneAnti s hs hsa).xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩) :
    (x.subOneAnti s hs hsa).addOneAnti s hs hlt = x := by
  ext i
  · by_cases his : i.val + 1 = s
    · rw [show i = (⟨s - 1, by omega⟩ : Fin P.b) from Fin.ext (by dsimp; omega)]
      simp; omega
    · simp [his]
  · rfl

theorem addOneAnti_subOneAnti_comm (x : State P) {s v : ℕ}
    (hs : 1 ≤ s ∧ s ≤ P.b) (hv : 1 ≤ v ∧ v ≤ P.b) (hne : s ≠ v)
    (hsa : x.xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩)
    (hva : 0 < x.xAnti ⟨v - 1, by omega⟩) :
    (x.addOneAnti s hs hsa).subOneAnti v hv
        (by rw [State.addOneAnti_xAnti_ne x hs hsa (by dsimp; omega)]; exact hva) =
      (x.subOneAnti v hv hva).addOneAnti s hs
        (by rw [State.subOneAnti_xAnti_ne x hv hva (by dsimp; omega)]; exact hsa) := by
  ext i
  · by_cases his : i.val + 1 = s
    · rw [show i = (⟨s - 1, by omega⟩ : Fin P.b) from Fin.ext (by dsimp; omega)]
      rw [State.subOneAnti_xAnti_ne _ hv _ (by dsimp; omega), State.addOneAnti_xAnti_same,
        State.addOneAnti_xAnti_same, State.subOneAnti_xAnti_ne x hv hva (by dsimp; omega)]
    · by_cases hiv : i.val + 1 = v
      · rw [show i = (⟨v - 1, by omega⟩ : Fin P.b) from Fin.ext (by dsimp; omega)]
        rw [State.subOneAnti_xAnti_same, State.addOneAnti_xAnti_ne x hs hsa (by dsimp; omega),
          State.addOneAnti_xAnti_ne _ hs _ (by dsimp; omega), State.subOneAnti_xAnti_same]
      · simp [his, hiv]
  · rfl

theorem addOneAnti_addOneAnti_comm (x : State P) {s v : ℕ}
    (hs : 1 ≤ s ∧ s ≤ P.b) (hv : 1 ≤ v ∧ v ≤ P.b) (hne : s ≠ v)
    (hsa : x.xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩)
    (hva : x.xAnti ⟨v - 1, by omega⟩ < P.nAnti ⟨v - 1, by omega⟩) :
    (x.addOneAnti s hs hsa).addOneAnti v hv
        (by rw [State.addOneAnti_xAnti_ne x hs hsa (by dsimp; omega)]; exact hva) =
      (x.addOneAnti v hv hva).addOneAnti s hs
        (by rw [State.addOneAnti_xAnti_ne x hv hva (by dsimp; omega)]; exact hsa) := by
  ext i
  · by_cases his : i.val + 1 = s
    · rw [show i = (⟨s - 1, by omega⟩ : Fin P.b) from Fin.ext (by dsimp; omega)]
      rw [State.addOneAnti_xAnti_ne _ hv _ (by dsimp; omega), State.addOneAnti_xAnti_same,
        State.addOneAnti_xAnti_same, State.addOneAnti_xAnti_ne x hv hva (by dsimp; omega)]
    · by_cases hiv : i.val + 1 = v
      · rw [show i = (⟨v - 1, by omega⟩ : Fin P.b) from Fin.ext (by dsimp; omega)]
        rw [State.addOneAnti_xAnti_same, State.addOneAnti_xAnti_ne x hs hsa (by dsimp; omega),
          State.addOneAnti_xAnti_ne _ hs _ (by dsimp; omega), State.addOneAnti_xAnti_same]
      · simp [his, hiv]
  · rfl

theorem subOneAnti_subOneAnti_comm (x : State P) {s v : ℕ}
    (hs : 1 ≤ s ∧ s ≤ P.b) (hv : 1 ≤ v ∧ v ≤ P.b) (hne : s ≠ v)
    (hsa : 0 < x.xAnti ⟨s - 1, by omega⟩) (hva : 0 < x.xAnti ⟨v - 1, by omega⟩) :
    (x.subOneAnti s hs hsa).subOneAnti v hv
        (by rw [State.subOneAnti_xAnti_ne x hs hsa (by dsimp; omega)]; exact hva) =
      (x.subOneAnti v hv hva).subOneAnti s hs
        (by rw [State.subOneAnti_xAnti_ne x hv hva (by dsimp; omega)]; exact hsa) := by
  ext i
  · by_cases his : i.val + 1 = s
    · rw [show i = (⟨s - 1, by omega⟩ : Fin P.b) from Fin.ext (by dsimp; omega)]
      rw [State.subOneAnti_xAnti_ne _ hv _ (by dsimp; omega), State.subOneAnti_xAnti_same,
        State.subOneAnti_xAnti_same, State.subOneAnti_xAnti_ne x hv hva (by dsimp; omega)]
    · by_cases hiv : i.val + 1 = v
      · rw [show i = (⟨v - 1, by omega⟩ : Fin P.b) from Fin.ext (by dsimp; omega)]
        rw [State.subOneAnti_xAnti_same, State.subOneAnti_xAnti_ne x hs hsa (by dsimp; omega),
          State.subOneAnti_xAnti_ne _ hs _ (by dsimp; omega), State.subOneAnti_xAnti_same]
      · simp [his, hiv]
  · rfl

theorem addOneAnti_subOneAnti_subOneAnti (x : State P) {s v : ℕ}
    (hs : 1 ≤ s ∧ s ≤ P.b) (hv : 1 ≤ v ∧ v ≤ P.b) (hne : s ≠ v)
    (hsa : x.xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩)
    (hva : 0 < x.xAnti ⟨v - 1, by omega⟩)
    (hv1 : 0 < (x.addOneAnti s hs hsa).xAnti ⟨v - 1, by omega⟩)
    (hs1 : 0 < ((x.addOneAnti s hs hsa).subOneAnti v hv hv1).xAnti ⟨s - 1, by omega⟩) :
    ((x.addOneAnti s hs hsa).subOneAnti v hv hv1).subOneAnti s hs hs1 =
      x.subOneAnti v hv hva := by
  ext i
  · have := congrArg (fun st : State P ↦ st.xAnti i)
      (addOneAnti_subOneAnti_comm x hs hv hne hsa hva)
    by_cases his : i.val + 1 = s
    · rw [show i = (⟨s - 1, by omega⟩ : Fin P.b) from Fin.ext (by dsimp; omega)] at this ⊢
      rw [State.subOneAnti_xAnti_same, this, State.addOneAnti_xAnti_same]; omega
    · rw [State.subOneAnti_xAnti_ne _ hs _ (by dsimp; omega), this,
        State.addOneAnti_xAnti_ne _ hs _ (by dsimp; omega)]
  · rfl

theorem addOneAnti_addOneAnti_subOneAnti (x : State P) {s v : ℕ}
    (hs : 1 ≤ s ∧ s ≤ P.b) (hv : 1 ≤ v ∧ v ≤ P.b) (hne : s ≠ v)
    (hsa : x.xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩)
    (hva : x.xAnti ⟨v - 1, by omega⟩ < P.nAnti ⟨v - 1, by omega⟩)
    (hv1 : (x.addOneAnti s hs hsa).xAnti ⟨v - 1, by omega⟩ < P.nAnti ⟨v - 1, by omega⟩)
    (hs1 : 0 < ((x.addOneAnti s hs hsa).addOneAnti v hv hv1).xAnti ⟨s - 1, by omega⟩) :
    ((x.addOneAnti s hs hsa).addOneAnti v hv hv1).subOneAnti s hs hs1 =
      x.addOneAnti v hv hva := by
  ext i
  · have := congrArg (fun st : State P ↦ st.xAnti i)
      (addOneAnti_addOneAnti_comm x hs hv hne hsa hva)
    by_cases his : i.val + 1 = s
    · rw [show i = (⟨s - 1, by omega⟩ : Fin P.b) from Fin.ext (by dsimp; omega)] at this ⊢
      rw [State.subOneAnti_xAnti_same, this, State.addOneAnti_xAnti_same]; omega
    · rw [State.subOneAnti_xAnti_ne _ hs _ (by dsimp; omega), this,
        State.addOneAnti_xAnti_ne _ hs _ (by dsimp; omega)]
  · rfl

theorem subOneAnti_subOneAnti_addOneAnti (x : State P) {s v : ℕ}
    (hs : 1 ≤ s ∧ s ≤ P.b) (hv : 1 ≤ v ∧ v ≤ P.b) (hne : s ≠ v)
    (hsa : 0 < x.xAnti ⟨s - 1, by omega⟩) (hva : 0 < x.xAnti ⟨v - 1, by omega⟩)
    (hv1 : 0 < (x.subOneAnti s hs hsa).xAnti ⟨v - 1, by omega⟩)
    (hs1 : ((x.subOneAnti s hs hsa).subOneAnti v hv hv1).xAnti ⟨s - 1, by omega⟩ <
      P.nAnti ⟨s - 1, by omega⟩) :
    ((x.subOneAnti s hs hsa).subOneAnti v hv hv1).addOneAnti s hs hs1 =
      x.subOneAnti v hv hva := by
  ext i
  · have := congrArg (fun st : State P ↦ st.xAnti i)
      (subOneAnti_subOneAnti_comm x hs hv hne hsa hva)
    by_cases his : i.val + 1 = s
    · rw [show i = (⟨s - 1, by omega⟩ : Fin P.b) from Fin.ext (by dsimp; omega)] at this ⊢
      have hs_pos : 0 < (x.subOneAnti v hv hva).xAnti ⟨s - 1, by omega⟩ := by
        rw [State.subOneAnti_xAnti_ne x hv hva (by dsimp; omega)]; exact hsa
      rw [State.addOneAnti_xAnti_same, this, State.subOneAnti_xAnti_same]; omega
    · rw [State.addOneAnti_xAnti_ne _ hs _ (by dsimp; omega), this,
        State.subOneAnti_xAnti_ne _ hs _ (by dsimp; omega)]
  · rfl

private lemma sumXAntiIcc_single_add {x y : State P} {i0 : Fin P.b} {a b : ℕ}
    (hi0 : a ≤ i0.val + 1 ∧ i0.val + 1 ≤ b) (hrest : ∀ i ≠ i0, y.xAnti i = x.xAnti i) :
    sumXAntiIcc y a b + x.xAnti i0 = sumXAntiIcc x a b + y.xAnti i0 := by
  let S := Finset.univ.filter (fun i : Fin P.b ↦ a ≤ i.val + 1 ∧ i.val + 1 ≤ b)
  have hmem : i0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩
  change (∑ i ∈ S, y.xAnti i) + x.xAnti i0 = (∑ i ∈ S, x.xAnti i) + y.xAnti i0
  rw [← Finset.add_sum_erase S y.xAnti hmem, ← Finset.add_sum_erase S x.xAnti hmem]
  have hr : ∑ i ∈ S.erase i0, y.xAnti i = ∑ i ∈ S.erase i0, x.xAnti i :=
    Finset.sum_congr rfl fun i hi ↦ hrest i (Finset.ne_of_mem_erase hi)
  omega

theorem sumXAntiIcc_addOneAnti_of_mem (x : State P) {s a b : ℕ} (hs : 1 ≤ s ∧ s ≤ P.b)
    (h : x.xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩) (ha : a ≤ s) (hb : s ≤ b) :
    sumXAntiIcc (x.addOneAnti s hs h) a b = sumXAntiIcc x a b + 1 := by
  have heq := sumXAntiIcc_single_add (x := x) (y := x.addOneAnti s hs h)
    (i0 := ⟨s - 1, by omega⟩) (a := a) (b := b) (by dsimp; omega)
    fun i hi ↦ State.addOneAnti_xAnti_ne x hs h (fun heq ↦ hi (Fin.ext (by dsimp; omega)))
  rw [State.addOneAnti_xAnti_same] at heq; omega

theorem sumXAntiIcc_addOneAnti_of_not_mem (x : State P) {s a b : ℕ} (hs : 1 ≤ s ∧ s ≤ P.b)
    (h : x.xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩) (hnot : ¬ (a ≤ s ∧ s ≤ b)) :
    sumXAntiIcc (x.addOneAnti s hs h) a b = sumXAntiIcc x a b :=
  Finset.sum_congr rfl fun _ hi ↦ State.addOneAnti_xAnti_ne x hs h
    (fun heq ↦ hnot (heq ▸ (Finset.mem_filter.mp hi).2))

theorem sumXAntiIcc_subOneAnti_of_mem (x : State P) {s a b : ℕ} (hs : 1 ≤ s ∧ s ≤ P.b)
    (h : 0 < x.xAnti ⟨s - 1, by omega⟩) (ha : a ≤ s) (hb : s ≤ b) :
    1 ≤ sumXAntiIcc x a b ∧
      sumXAntiIcc (x.subOneAnti s hs h) a b = sumXAntiIcc x a b - 1 := by
  have h1 : 1 ≤ sumXAntiIcc x a b := Nat.le_trans h
    (Finset.single_le_sum (f := x.xAnti) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩))
  have heq := sumXAntiIcc_single_add (x := x) (y := x.subOneAnti s hs h)
    (i0 := ⟨s - 1, by omega⟩) (a := a) (b := b) (by dsimp; omega)
    fun i hi ↦ State.subOneAnti_xAnti_ne x hs h (fun heq ↦ hi (Fin.ext (by dsimp; omega)))
  rw [State.subOneAnti_xAnti_same] at heq; exact ⟨h1, by omega⟩

theorem sumXAntiIcc_subOneAnti_of_not_mem (x : State P) {s a b : ℕ} (hs : 1 ≤ s ∧ s ≤ P.b)
    (h : 0 < x.xAnti ⟨s - 1, by omega⟩) (hnot : ¬ (a ≤ s ∧ s ≤ b)) :
    sumXAntiIcc (x.subOneAnti s hs h) a b = sumXAntiIcc x a b :=
  Finset.sum_congr rfl fun _ hi ↦ State.subOneAnti_xAnti_ne x hs h
    (fun heq ↦ hnot (heq ▸ (Finset.mem_filter.mp hi).2))

@[simp] theorem sumXAntiIcc_addOneCoord (x : State P) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : x.xCoord ⟨j - 1, by omega⟩ < P.nCoord ⟨j - 1, by omega⟩) (a b : ℕ) :
    sumXAntiIcc (x.addOneCoord j hj h) a b = sumXAntiIcc x a b := rfl

@[simp] theorem sumXAntiIcc_subOneCoord (x : State P) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : 0 < x.xCoord ⟨j - 1, by omega⟩) (a b : ℕ) :
    sumXAntiIcc (x.subOneCoord j hj h) a b = sumXAntiIcc x a b := rfl

theorem sumXAntiIcc_le_add_l1Dist (x y : State P) (a b : ℕ) :
    sumXAntiIcc x a b ≤ sumXAntiIcc y a b + l1Dist x y := by
  let S := Finset.univ.filter (fun i : Fin P.b ↦ a ≤ i.val + 1 ∧ i.val + 1 ≤ b)
  have hsub := Finset.sum_le_sum_of_subset
    (f := fun i : Fin P.b ↦ Int.natAbs ((x.xAnti i : ℤ) - y.xAnti i))
    (Finset.filter_subset (fun i : Fin P.b ↦ a ≤ i.val + 1 ∧ i.val + 1 ≤ b) Finset.univ)
  change ∑ i ∈ S, Int.natAbs ((x.xAnti i : ℤ) - y.xAnti i) ≤ _ at hsub
  have hsum : ∑ i ∈ S, x.xAnti i ≤
      ∑ i ∈ S, (y.xAnti i + Int.natAbs ((x.xAnti i : ℤ) - y.xAnti i)) :=
    Finset.sum_le_sum fun _ _ ↦ by omega
  rw [Finset.sum_add_distrib] at hsum
  change sumXAntiIcc x a b ≤ sumXAntiIcc y a b + ∑ i ∈ S, _ at hsum
  rw [l1Dist_def]; omega

theorem addOneAnti_mem_XSet_iff {p q q' p' s : ℕ} {x : State P}
    (hx : x ∈ XSet P p q q' p') (hs : 1 ≤ s ∧ s ≤ P.b)
    (h : x.xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩) :
    x.addOneAnti s hs h ∈ XSet P p q q' p' ↔ p < s ∧ s < q := by
  rcases hx with ⟨h1, h2, h3, h4⟩
  refine ⟨fun hm ↦ ⟨?_, ?_⟩, fun ⟨_, _⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, h3, h4⟩⟩
  · by_contra; have := h1 ⟨s - 1, by omega⟩ (by dsimp; omega); omega
  · by_contra; have h2' := hm.2.1 ⟨s - 1, by omega⟩ (by dsimp; omega); simp at h2'
  · rw [State.addOneAnti_xAnti_ne x hs h (by omega)]; exact h1 i hi
  · rw [State.addOneAnti_xAnti_ne x hs h (by omega)]; exact h2 i hi

theorem subOneAnti_mem_XSet_iff {p q q' p' s : ℕ} {x : State P}
    (hx : x ∈ XSet P p q q' p') (hs : 1 ≤ s ∧ s ≤ P.b) (h : 0 < x.xAnti ⟨s - 1, by omega⟩) :
    x.subOneAnti s hs h ∈ XSet P p q q' p' ↔ p < s ∧ s < q := by
  rcases hx with ⟨h1, h2, h3, h4⟩
  refine ⟨fun hm ↦ ⟨?_, ?_⟩, fun ⟨_, _⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, h3, h4⟩⟩
  · by_contra
    have h1' := hm.1 ⟨s - 1, by omega⟩ (by dsimp; omega)
    have := P.hnAnti ⟨s - 1, by omega⟩
    rw [State.subOneAnti_xAnti_same, h1 ⟨s - 1, by omega⟩ (by dsimp; omega)] at h1'; omega
  · by_contra; have := h2 ⟨s - 1, by omega⟩ (by dsimp; omega); omega
  · rw [State.subOneAnti_xAnti_ne x hs h (by omega)]; exact h1 i hi
  · rw [State.subOneAnti_xAnti_ne x hs h (by omega)]; exact h2 i hi

theorem addOneCoord_mem_XSet_iff {p q q' p' j : ℕ} {x : State P}
    (hx : x ∈ XSet P p q q' p') (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : x.xCoord ⟨j - 1, by omega⟩ < P.nCoord ⟨j - 1, by omega⟩) :
    x.addOneCoord j hj h ∈ XSet P p q q' p' ↔ p' < j ∧ j < q' := by
  rcases hx with ⟨h1, h2, h3, h4⟩
  refine ⟨fun hm ↦ ⟨?_, ?_⟩, fun ⟨_, _⟩ ↦ ⟨h1, h2, fun l hl ↦ ?_, fun l hl ↦ ?_⟩⟩
  · by_contra; have := h3 ⟨j - 1, by omega⟩ (by dsimp; omega); omega
  · by_contra; have h4' := hm.2.2.2 ⟨j - 1, by omega⟩ (by dsimp; omega); simp at h4'
  · rw [State.addOneCoord_xCoord_ne x hj h (by omega)]; exact h3 l hl
  · rw [State.addOneCoord_xCoord_ne x hj h (by omega)]; exact h4 l hl

theorem subOneCoord_mem_XSet_iff {p q q' p' j : ℕ} {x : State P}
    (hx : x ∈ XSet P p q q' p') (hj : 1 ≤ j ∧ j ≤ P.b') (h : 0 < x.xCoord ⟨j - 1, by omega⟩) :
    x.subOneCoord j hj h ∈ XSet P p q q' p' ↔ p' < j ∧ j < q' := by
  rcases hx with ⟨h1, h2, h3, h4⟩
  refine ⟨fun hm ↦ ⟨?_, ?_⟩, fun ⟨_, _⟩ ↦ ⟨h1, h2, fun l hl ↦ ?_, fun l hl ↦ ?_⟩⟩
  · by_contra
    have h3' := hm.2.2.1 ⟨j - 1, by omega⟩ (by dsimp; omega)
    have := P.hnCoord ⟨j - 1, by omega⟩
    rw [State.subOneCoord_xCoord_same, h3 ⟨j - 1, by omega⟩ (by dsimp; omega)] at h3'; omega
  · by_contra; have := h4 ⟨j - 1, by omega⟩ (by dsimp; omega); omega
  · rw [State.subOneCoord_xCoord_ne x hj h (by omega)]; exact h3 l hl
  · rw [State.subOneCoord_xCoord_ne x hj h (by omega)]; exact h4 l hl

theorem condL_iff (P : Population) (p q p' : ℕ) (x : State P) (i : ℕ) :
    condL P p q p' x i ↔
      ((P.sumNCoordLt p' + P.sumNAntiLt p + sumXAntiIcc x i (q - 1) : ℕ) : ℤ) ≤
        ⌊P.tauAntiExt i⌋ + 1 := Iff.rfl

theorem condR_iff (P : Population) (p q q' : ℕ) (x : State P) (i : ℕ) :
    condR P p q q' x i ↔
      ⌊P.tauAntiExt i⌋ + 1 ≤
        ((P.sumNCoordLt (q' - 1) + P.sumNAntiLt p +
          sumXAntiIcc x (p + 1) i + P.sumNAntiIcc (i + 1) (q - 1) : ℕ) : ℤ) := Iff.rfl

theorem condL_addOneAnti_iff_not_mem_LSet {p q p' s i : ℕ} {z : State P}
    (hi1 : p + 1 ≤ i) (hi2 : i < q) (hs : 1 ≤ s ∧ s ≤ P.b)
    (hsa : z.xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩)
    (hcond : condL P p q p' z i) (his : i ≤ s) (hsq : s < q) :
    condL P p q p' (z.addOneAnti s hs hsa) i ↔ i ∉ LSet P p q p' z := by
  have hsum := sumXAntiIcc_addOneAnti_of_mem z hs hsa his (by omega : s ≤ q - 1)
  simp only [condL_iff, hsum, mem_LSet_iff, hi1, hi2, true_and] at hcond ⊢; omega

theorem condL_addOneAnti_of_not_mem {p q p' s i : ℕ} {z : State P} (hs : 1 ≤ s ∧ s ≤ P.b)
    (hsa : z.xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩) (hnot : ¬ (i ≤ s ∧ s ≤ q - 1)) :
    condL P p q p' (z.addOneAnti s hs hsa) i ↔ condL P p q p' z i := by
  simp only [condL_iff, sumXAntiIcc_addOneAnti_of_not_mem z hs hsa hnot]

theorem condL_subOneAnti {p q p' s i : ℕ} {z : State P} (hs : 1 ≤ s ∧ s ≤ P.b)
    (hsa : 0 < z.xAnti ⟨s - 1, by omega⟩) (hcond : condL P p q p' z i) :
    condL P p q p' (z.subOneAnti s hs hsa) i := by
  by_cases hmem : i ≤ s ∧ s ≤ q - 1
  · have hsum := (sumXAntiIcc_subOneAnti_of_mem z hs hsa hmem.1 hmem.2).2
    simp only [condL_iff, hsum] at hcond ⊢; omega
  · rwa [condL_iff, sumXAntiIcc_subOneAnti_of_not_mem z hs hsa hmem]

theorem condR_subOneAnti_iff_not_mem_RSet {p q q' s i : ℕ} {z : State P}
    (hi1 : p + 1 ≤ i) (hi2 : i < q) (hs : 1 ≤ s ∧ s ≤ P.b)
    (hsa : 0 < z.xAnti ⟨s - 1, by omega⟩) (hcond : condR P p q q' z i)
    (hps : p + 1 ≤ s) (hsi : s ≤ i) :
    condR P p q q' (z.subOneAnti s hs hsa) i ↔ i ∉ RSet P p q q' z := by
  obtain ⟨_, hsum⟩ := sumXAntiIcc_subOneAnti_of_mem z hs hsa hps hsi
  simp only [condR_iff, hsum, mem_RSet_iff, hi1, hi2, true_and] at hcond ⊢; omega

theorem condR_subOneAnti_of_not_mem {p q q' s i : ℕ} {z : State P} (hs : 1 ≤ s ∧ s ≤ P.b)
    (hsa : 0 < z.xAnti ⟨s - 1, by omega⟩) (hnot : ¬ (p + 1 ≤ s ∧ s ≤ i)) :
    condR P p q q' (z.subOneAnti s hs hsa) i ↔ condR P p q q' z i := by
  simp only [condR_iff, sumXAntiIcc_subOneAnti_of_not_mem z hs hsa hnot]

theorem condR_addOneAnti {p q q' s i : ℕ} {z : State P} (hs : 1 ≤ s ∧ s ≤ P.b)
    (hsa : z.xAnti ⟨s - 1, by omega⟩ < P.nAnti ⟨s - 1, by omega⟩)
    (hcond : condR P p q q' z i) : condR P p q q' (z.addOneAnti s hs hsa) i := by
  by_cases hmem : p + 1 ≤ s ∧ s ≤ i
  · have hsum := sumXAntiIcc_addOneAnti_of_mem z hs hsa hmem.1 hmem.2
    simp only [condR_iff, hsum] at hcond ⊢; omega
  · rwa [condR_iff, sumXAntiIcc_addOneAnti_of_not_mem z hs hsa hmem]

@[simp] theorem condL_addOneCoord {p q p' j i : ℕ} {z : State P} (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : z.xCoord ⟨j - 1, by omega⟩ < P.nCoord ⟨j - 1, by omega⟩) :
    condL P p q p' (z.addOneCoord j hj h) i = condL P p q p' z i := rfl
@[simp] theorem condL_subOneCoord {p q p' j i : ℕ} {z : State P} (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : 0 < z.xCoord ⟨j - 1, by omega⟩) :
    condL P p q p' (z.subOneCoord j hj h) i = condL P p q p' z i := rfl
@[simp] theorem condR_addOneCoord {p q q' j i : ℕ} {z : State P} (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : z.xCoord ⟨j - 1, by omega⟩ < P.nCoord ⟨j - 1, by omega⟩) :
    condR P p q q' (z.addOneCoord j hj h) i = condR P p q q' z i := rfl
@[simp] theorem condR_subOneCoord {p q q' j i : ℕ} {z : State P} (hj : 1 ≤ j ∧ j ≤ P.b')
    (h : 0 < z.xCoord ⟨j - 1, by omega⟩) :
    condR P p q q' (z.subOneCoord j hj h) i = condR P p q q' z i := rfl

theorem addOneAnti_mem_ISet_iff {p q q' p' s : ℕ} {z : State P}
    (hquad : IsQuadruple P p q q' p') (hz : z ∈ ISet P p q q' p') (hps : p < s) (hsq : s < q)
    (hsb : s - 1 < P.b) (hs : z.xAnti ⟨s - 1, hsb⟩ < P.nAnti ⟨s - 1, hsb⟩) :
    z.addOneAnti s (by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega) hs ∈ ISet P p q q' p' ↔
      ∀ i ∈ LSet P p q p' z, ¬ (p < i ∧ i ≤ s) := by
  rcases hquad with ⟨_, _, hq, _, _, _⟩; rw [mem_ISet_iff]
  refine ⟨fun h i hiL ⟨_, his⟩ ↦ ?_, fun hnoL ↦ ⟨(addOneAnti_mem_XSet_iff hz.1 (by omega) hs).mpr
      ⟨hps, hsq⟩, fun i hi1 hi2 ↦ ⟨?_, condR_addOneAnti (by omega) hs (hz.2 i hi1 hi2).2⟩⟩⟩
  · have hiL' := (mem_LSet_iff P p q p' z i).mp hiL
    exact ((condL_addOneAnti_iff_not_mem_LSet hiL'.1 hiL'.2.1 (by omega) hs
      (hz.2 i hiL'.1 (by omega)).1 his hsq).mp (h.2 i hiL'.1 (by omega)).1) hiL
  · by_cases his : i ≤ s
    · rw [condL_addOneAnti_iff_not_mem_LSet hi1 (by omega) (by omega) hs
        (hz.2 i hi1 hi2).1 his hsq]
      exact fun hiL ↦ hnoL i hiL ⟨by omega, his⟩
    · rw [condL_addOneAnti_of_not_mem (by omega) hs (by omega)]; exact (hz.2 i hi1 hi2).1

theorem subOneAnti_mem_ISet_iff {p q q' p' s : ℕ} {z : State P}
    (hquad : IsQuadruple P p q q' p') (hz : z ∈ ISet P p q q' p') (hps : p < s) (hsq : s < q)
    (hsb : s - 1 < P.b) (hs : 0 < z.xAnti ⟨s - 1, hsb⟩) :
    z.subOneAnti s (by rcases hquad with ⟨_, _, hq, _, _, _⟩; omega) hs ∈ ISet P p q q' p' ↔
      ∀ i ∈ RSet P p q q' z, ¬ (s ≤ i ∧ i < q) := by
  rcases hquad with ⟨_, _, hq, _, _, _⟩; rw [mem_ISet_iff]
  refine ⟨fun h i hiR ⟨hsi, _⟩ ↦ ?_, fun hnoR ↦ ⟨(subOneAnti_mem_XSet_iff hz.1 (by omega) hs).mpr
      ⟨hps, hsq⟩, fun i hi1 hi2 ↦ ⟨condL_subOneAnti (by omega) hs (hz.2 i hi1 hi2).1, ?_⟩⟩⟩
  · have hiR' := (mem_RSet_iff P p q q' z i).mp hiR
    exact ((condR_subOneAnti_iff_not_mem_RSet hiR'.1 hiR'.2.1 (by omega) hs
      (hz.2 i hiR'.1 (by omega)).2 (by omega) hsi).mp (h.2 i hiR'.1 (by omega)).2) hiR
  · by_cases hsi : s ≤ i
    · rw [condR_subOneAnti_iff_not_mem_RSet hi1 (by omega) (by omega) hs
        (hz.2 i hi1 hi2).2 (by omega) hsi]
      exact fun hiR ↦ hnoR i hiR ⟨hsi, by omega⟩
    · rw [condR_subOneAnti_of_not_mem (by omega) hs (by omega)]; exact (hz.2 i hi1 hi2).2

end StabilitySets

section BasicBenchmarks

variable {P : Population}

/-- Total number of $\mathtt{A}$-playing wandering anticoordinators $z_{\mathcal{W}}$. -/
def zW (P : Population) (p q : ℕ) (z : State P) : ℕ := sumXAntiIcc z (p + 1) (q - 1)

/-- Total number of wandering anticoordinators $n_{\mathcal{W}}$. -/
def nW (P : Population) (p q : ℕ) : ℕ := P.sumNAntiIcc (p + 1) (q - 1)

theorem zW_le_nW (P : Population) (p q : ℕ) (z : State P) : zW P p q z ≤ nW P p q := by
  rw [zW, nW]; exact Finset.sum_le_sum fun i _ ↦ z.hxAnti i

theorem zW_lt_nW_iff {p q : ℕ} (z : State P) :
    zW P p q z < nW P p q ↔
      ∃ i ∈ Finset.Ico (p + 1) q, ∃ h : i - 1 < P.b,
        z.xAnti ⟨i - 1, h⟩ < P.nAnti ⟨i - 1, h⟩ := by
  let S := Finset.univ.filter (fun i : Fin P.b ↦ p + 1 ≤ i.val + 1 ∧ i.val + 1 ≤ q - 1)
  refine ⟨fun hlt ↦ ?_, fun ⟨i, hi, hltb, hlt⟩ ↦ ?_⟩
  · by_contra hnone; push Not at hnone
    have heq : ∑ i ∈ S, z.xAnti i = ∑ i ∈ S, P.nAnti i := Finset.sum_congr rfl fun i hi ↦ by
      have hi' := (Finset.mem_filter.mp hi).2
      have hge := hnone (i.val + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by simp)
      have := z.hxAnti i
      rw [show (⟨i.val + 1 - 1, by simp⟩ : Fin P.b) = i from Fin.ext (by simp)] at hge; omega
    change ∑ i ∈ S, z.xAnti i < ∑ i ∈ S, P.nAnti i at hlt; omega
  · have hi' := Finset.mem_Ico.mp hi
    exact Finset.sum_lt_sum (fun i _ ↦ z.hxAnti i)
      ⟨⟨i - 1, hltb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, hlt⟩

theorem zero_lt_zW_iff {p q : ℕ} (z : State P) :
    0 < zW P p q z ↔
      ∃ i ∈ Finset.Ico (p + 1) q, ∃ h : i - 1 < P.b, 0 < z.xAnti ⟨i - 1, h⟩ := by
  let S := Finset.univ.filter (fun i : Fin P.b ↦ p + 1 ≤ i.val + 1 ∧ i.val + 1 ≤ q - 1)
  refine ⟨fun hpos ↦ ?_, fun ⟨i, hi, hltb, hpos⟩ ↦ ?_⟩
  · by_contra hnone; push Not at hnone
    have h0 : ∑ i ∈ S, z.xAnti i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hi' := (Finset.mem_filter.mp hi).2
      have hle0 := hnone (i.val + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by simp)
      rw [show (⟨i.val + 1 - 1, by simp⟩ : Fin P.b) = i from Fin.ext (by simp)] at hle0; omega
    change 0 < ∑ i ∈ S, z.xAnti i at hpos; omega
  · have hi' := Finset.mem_Ico.mp hi
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨i - 1, hltb⟩ : Fin P.b), by dsimp; omega⟩))

theorem icoMax_ge {p : ℕ} {S : Finset ℕ} (hsub : ∀ i ∈ S, p + 1 ≤ i) :
    p ≤ if h : S.Nonempty then S.max' h else p := by
  split_ifs with h <;> [have := hsub _ (Finset.max'_mem S h); skip] <;> omega
theorem icoMax_lt {p q : ℕ} (hpq : p < q) {S : Finset ℕ} (hsub : ∀ i ∈ S, i < q) :
    (if h : S.Nonempty then S.max' h else p) < q := by
  split_ifs with h <;> [exact hsub _ (Finset.max'_mem S h); exact hpq]
theorem icoMax_mem {p : ℕ} {S : Finset ℕ} (hgt : p < if h : S.Nonempty then S.max' h else p) :
    (if h : S.Nonempty then S.max' h else p) ∈ S := by
  by_cases h : S.Nonempty <;> [simp [h, Finset.max'_mem S h]; simp [h] at hgt]
theorem le_icoMax_of_mem {p i : ℕ} {S : Finset ℕ} (hi : i ∈ S) :
    i ≤ if h : S.Nonempty then S.max' h else p := by
  have hne : S.Nonempty := ⟨i, hi⟩; simp only [hne, ↓reduceDIte]; exact Finset.le_max' S i hi
theorem icoMin_gt {p q : ℕ} (hpq : p < q) {S : Finset ℕ} (hsub : ∀ i ∈ S, p + 1 ≤ i) :
    p < if h : S.Nonempty then S.min' h else q := by
  split_ifs with h <;> [have := hsub _ (Finset.min'_mem S h); skip] <;> omega
theorem icoMin_le {q : ℕ} {S : Finset ℕ} (hsub : ∀ i ∈ S, i < q) :
    (if h : S.Nonempty then S.min' h else q) ≤ q := by
  split_ifs with h <;> [exact (hsub _ (Finset.min'_mem S h)).le; exact le_rfl]
theorem icoMin_mem {q : ℕ} {S : Finset ℕ} (hlt : (if h : S.Nonempty then S.min' h else q) < q) :
    (if h : S.Nonempty then S.min' h else q) ∈ S := by
  by_cases h : S.Nonempty <;> [simp [h, Finset.min'_mem S h]; simp [h] at hlt]
theorem icoMin_le_of_mem {q i : ℕ} {S : Finset ℕ} (hi : i ∈ S) :
    (if h : S.Nonempty then S.min' h else q) ≤ i := by
  have hne : S.Nonempty := ⟨i, hi⟩; simp only [hne, ↓reduceDIte]; exact Finset.min'_le S i hi

/-- Maximum wandering index $z^{\mathtt{e}} \in (p, q)$ with $z_i < n_i$, or `p`. -/
noncomputable def benchE (P : Population) (p q : ℕ) (z : State P) : ℕ := by
  classical
  let S := (Finset.Ico (p + 1) q).filter
    fun i ↦ ∃ h : i - 1 < P.b, z.xAnti ⟨i - 1, h⟩ < P.nAnti ⟨i - 1, h⟩
  exact if h : S.Nonempty then S.max' h else p

/-- Minimum wandering index $z^{\mathtt{f}} \in (p, q)$ with $0 < z_i$, or `q`. -/
noncomputable def benchF (P : Population) (p q : ℕ) (z : State P) : ℕ := by
  classical
  let S := (Finset.Ico (p + 1) q).filter fun i ↦ ∃ h : i - 1 < P.b, 0 < z.xAnti ⟨i - 1, h⟩
  exact if h : S.Nonempty then S.min' h else q

theorem benchE_ge (P : Population) (p q : ℕ) (z : State P) : p ≤ benchE P p q z := by
  classical
  exact icoMax_ge fun _ hi ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1

theorem benchE_lt {p q : ℕ} (hpq : p < q) (z : State P) : benchE P p q z < q := by
  classical
  exact icoMax_lt hpq fun _ hi ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2

theorem benchE_mem {p q : ℕ} {z : State P} (hgt : p < benchE P p q z) :
    benchE P p q z < q ∧ ∃ h : benchE P p q z - 1 < P.b,
      z.xAnti ⟨benchE P p q z - 1, h⟩ < P.nAnti ⟨benchE P p q z - 1, h⟩ := by
  classical
  have hm := Finset.mem_filter.mp (icoMax_mem hgt)
  exact ⟨(Finset.mem_Ico.mp hm.1).2, hm.2⟩

theorem le_benchE_of_lt {p q s : ℕ} {z : State P} (hps : p < s) (hsq : s < q)
    (hsb : s - 1 < P.b) (h : z.xAnti ⟨s - 1, hsb⟩ < P.nAnti ⟨s - 1, hsb⟩) :
    s ≤ benchE P p q z := by
  classical
  exact le_icoMax_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hps, hsq⟩, hsb, h⟩)

theorem eq_nAnti_of_benchE_lt {p q s : ℕ} {z : State P} (hs : benchE P p q z < s)
    (hsq : s < q) (hsb : s - 1 < P.b) : z.xAnti ⟨s - 1, hsb⟩ = P.nAnti ⟨s - 1, hsb⟩ := by
  have := z.hxAnti ⟨s - 1, hsb⟩; have := benchE_ge P p q z; by_contra hne
  have hlt : z.xAnti ⟨s - 1, hsb⟩ < P.nAnti ⟨s - 1, hsb⟩ := by omega
  have hle' := le_benchE_of_lt (p := p) (by omega) hsq hsb hlt; omega

theorem p_lt_benchE_iff {p q : ℕ} (z : State P) :
    p < benchE P p q z ↔ zW P p q z < nW P p q := by
  rw [zW_lt_nW_iff]
  refine ⟨fun hgt ↦ ?_, fun ⟨i, hi, hsb, hlt_n⟩ ↦ ?_⟩
  · obtain ⟨hlt, hsb, hlt_n⟩ := benchE_mem hgt
    exact ⟨benchE P p q z, Finset.mem_Ico.mpr ⟨by omega, hlt⟩, hsb, hlt_n⟩
  · have hi' := Finset.mem_Ico.mp hi
    exact lt_of_lt_of_le (by omega) (le_benchE_of_lt (by omega) hi'.2 hsb hlt_n)

theorem benchE_eq_p_iff {p q : ℕ} (z : State P) :
    benchE P p q z = p ↔ zW P p q z = nW P p q := by
  have := p_lt_benchE_iff (p := p) (q := q) z; have := benchE_ge P p q z
  have := zW_le_nW P p q z; omega

theorem p_lt_benchF {p q : ℕ} (hpq : p < q) (z : State P) : p < benchF P p q z := by
  classical
  exact icoMin_gt hpq fun _ hi ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1

theorem benchF_le (P : Population) (p q : ℕ) (z : State P) : benchF P p q z ≤ q := by
  classical
  exact icoMin_le fun _ hi ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2

theorem benchF_mem {p q : ℕ} {z : State P} (hlt : benchF P p q z < q) :
    p + 1 ≤ benchF P p q z ∧ ∃ h : benchF P p q z - 1 < P.b,
      0 < z.xAnti ⟨benchF P p q z - 1, h⟩ := by
  classical
  have hm := Finset.mem_filter.mp (icoMin_mem hlt)
  exact ⟨(Finset.mem_Ico.mp hm.1).1, hm.2⟩

theorem benchF_le_of_pos {p q s : ℕ} {z : State P} (hps : p < s) (hsq : s < q)
    (hsb : s - 1 < P.b) (h : 0 < z.xAnti ⟨s - 1, hsb⟩) : benchF P p q z ≤ s := by
  classical
  exact icoMin_le_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hps, hsq⟩, hsb, h⟩)

theorem eq_zero_of_lt_benchF {p q s : ℕ} {z : State P} (hps : p < s)
    (hs : s < benchF P p q z) (hsb : s - 1 < P.b) : z.xAnti ⟨s - 1, hsb⟩ = 0 := by
  by_contra hne; have hpos : 0 < z.xAnti ⟨s - 1, hsb⟩ := by omega
  have hle := benchF_le_of_pos hps (lt_of_lt_of_le hs (benchF_le P p q z)) hsb hpos; omega

theorem benchF_lt_q_iff {p q : ℕ} (z : State P) :
    benchF P p q z < q ↔ 0 < zW P p q z := by
  rw [zero_lt_zW_iff]
  refine ⟨fun hlt ↦ ?_, fun ⟨i, hi, hsb, hpos⟩ ↦ ?_⟩
  · obtain ⟨hge, hsb, hpos⟩ := benchF_mem hlt
    exact ⟨benchF P p q z, Finset.mem_Ico.mpr ⟨hge, hlt⟩, hsb, hpos⟩
  · have hi' := Finset.mem_Ico.mp hi
    exact lt_of_le_of_lt (benchF_le_of_pos (by omega) hi'.2 hsb hpos) hi'.2

theorem benchF_eq_q_iff {p q : ℕ} (z : State P) :
    benchF P p q z = q ↔ zW P p q z = 0 := by
  have := benchF_lt_q_iff (p := p) (q := q) z; have := benchF_le P p q z; omega

end BasicBenchmarks

end Papers.arxiv_2202_00223
