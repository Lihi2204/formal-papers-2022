module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi and Samir Kabbaj,
   "Functions with a maximal number of finite invariant or internally-1-quasi-invariant sets or
   supersets", arXiv:2210.11412v2, https://arxiv.org/abs/2210.11412 (2023). Original paper
   copyright (c) 2023 Nizar El Idrissi and Samir Kabbaj, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2210_11412.Basic

/-!
# Nearest Joint-Orbit Intersection Map and Pairwise-Intersecting Infinite Orbits

This module formalizes the joint forward-orbit intersection domain `D_φ`, the minimal orbit-hitting
time `m^z_a` and its sum over a finite seed set, the nearest joint-orbit intersection map `ξ_φ`,
and the pairwise infinite-orbit intersection property `P̃(φ)` for a discrete dynamical system
`φ : I → I`:

1. **Joint forward-orbit intersection and nearest intersection point**:
   `orbitIntersectionDomain`, `orbitHitTime`, `orbitHitTimeSum`,
   `IsOrbitMeetMinimizer`, and `orbitMeet`, showing that the joint forward-orbit
   intersection of any `s ∈ D_φ` coincides with `forwardOrbit φ (orbitMeet φ ⟨s, hs⟩)`, that the
   minimizer is unique whenever all seeds in `s` have infinite forward orbits, that pairwise
   intersecting infinite forward orbits over a nonempty finite set have an infinite joint
   intersection, and that no member of `D_φ` can mix finite and infinite forward orbits.
2. **Maps with pairwise intersecting infinite orbits**:
   `PairwiseInfiniteOrbitsIntersect`, its equivalence with pairwise nonemptiness of
   intersections of infinite forward orbits and with `D_φ` containing all nonempty finite subsets
   of infinite-orbit points, and sufficient conditions when `I` is finite or admits a cofinite
   forward orbit.

## Main declarations

- `orbitIntersectionDomain`, `mem_orbitIntersectionDomain_iff`: the domain `D_φ`
  of nonempty finite subsets of `I` whose forward orbits have nonempty joint intersection.
- `orbitHitTime`, `orbitHitTimeSum`, `IsOrbitMeetMinimizer`,
  `exists_isOrbitMeetMinimizer`,
  `unique_isOrbitMeetMinimizer_of_forall_infinite`, `orbitMeet`: minimal
  orbit-hitting times, total hitting-time minimizers, and the nearest joint-orbit intersection map
  `ξ_φ : D_φ → I`.
- `mem_orbitIntersectionDomain_of_forall_cofinite`,
  `iInter_forwardOrbit_eq_forwardOrbit_of_isOrbitMeetMinimizer`,
  `iInter_forwardOrbit_eq_forwardOrbit_orbitMeet`,
  `forwardOrbit_inter_infinite_of_infinite_of_inter_nonempty`,
  `iInter_forwardOrbit_infinite_of_pairwise_inter`,
  `mem_orbitIntersectionDomain_of_pairwise_inter`,
  `mem_orbitIntersectionDomain_subset_infinite_or_finite`: structural lemmas on joint
  intersections of forward orbits and `D_φ`.
- `PairwiseInfiniteOrbitsIntersect`,
  `pairwiseInfiniteOrbitsIntersect_iff_inter_nonempty`,
  `pairwiseInfiniteOrbitsIntersect_of_finite`,
  `pairwiseInfiniteOrbitsIntersect_of_exists_cofinite`,
  `pairwiseInfiniteOrbitsIntersect_iff_subset_orbitIntersectionDomain`: the property
  `P̃(φ)` of pairwise intersecting infinite forward orbits and its characterizations.

## Source correspondence

Corresponds to `article.tex`, Sections 3.2 and 3.3
(lines 315–432):

- Definition 3.1 (and introductory uniqueness note, `article.tex:317–325`):
  `orbitIntersectionDomain`, `orbitIntersectionDomain_def`,
  `mem_orbitIntersectionDomain_iff`, `orbitHitTime`,
  `orbitHitTime_def`, `iterate_orbitHitTime`, `orbitHitTime_le`,
  `le_orbitHitTime`, `orbitHitTime_self`,
  `orbitHitTime_eq_zero_iff`, `orbitHitTimeSum`,
  `orbitHitTimeSum_def`, `IsOrbitMeetMinimizer`,
  `isOrbitMeetMinimizer_def`, `isOrbitMeetMinimizer_iff`,
  `exists_isOrbitMeetMinimizer`,
  `unique_isOrbitMeetMinimizer_of_forall_infinite`, `orbitMeet`,
  `orbitMeet_def`, `isOrbitMeetMinimizer_orbitMeet`,
  `orbitMeet_mem_iInter`,
  `orbitMeet_eq_of_isOrbitMeetMinimizer_of_forall_infinite`.
- Example 3.1 (`article.tex:330–332`):
  `iInter_forwardOrbit_cofinite_of_forall_cofinite`,
  `mem_orbitIntersectionDomain_of_forall_cofinite`.
- Lemma 3.6 (`article.tex:334–345`):
  `iInter_forwardOrbit_eq_forwardOrbit_of_isOrbitMeetMinimizer`,
  `iInter_forwardOrbit_eq_forwardOrbit_orbitMeet`.
- Lemma 3.7 (`article.tex:347–356`):
  `forwardOrbit_inter_infinite_of_infinite_of_inter_nonempty`,
  `forwardOrbit_inter_infinite_of_infinite_of_inter_nonempty'`.
- Corollary 3.4 (`article.tex:359–368`):
  `iInter_forwardOrbit_infinite_of_pairwise_inter`,
  `mem_orbitIntersectionDomain_of_pairwise_inter`.
- Lemma 3.8 (`article.tex:372–380`):
  `mem_orbitIntersectionDomain_subset_infinite_or_finite`.
- Definition 3.2 (`article.tex:388–391`):
  `PairwiseInfiniteOrbitsIntersect`,
  `pairwiseInfiniteOrbitsIntersect_def`,
  `pairwiseInfiniteOrbitsIntersect_iff`.
- Remark 3.2 (`article.tex:393–397`):
  `pairwiseInfiniteOrbitsIntersect_iff_inter_nonempty`.
- Example 3.2 (`article.tex:399–404`):
  `pairwiseInfiniteOrbitsIntersect_of_finite`,
  `pairwiseInfiniteOrbitsIntersect_of_exists_cofinite`.
- Lemma 3.9 (`article.tex:406–415`):
  `pairwiseInfiniteOrbitsIntersect_iff_subset_orbitIntersectionDomain`.
- Lemma 3.10 (`article.tex:417–424`):
  `pairwiseInfiniteOrbitsIntersect_of_exists_cofinite`.
-/

public section

namespace Papers.arxiv_2210_11412

open Dynamics

section OrbitMeet

/-- The joint forward-orbit intersection domain `D_φ` of a self-map `φ : I → I`, consisting of all
`s : NonemptyFinset I` whose elements' forward orbits under `φ` have nonempty intersection. -/
def orbitIntersectionDomain {I : Type*} (φ : I → I) : Set (NonemptyFinset I) :=
  {s | (⋂ a ∈ s.1, forwardOrbit φ a).Nonempty}

/-- Definitional unfolding of `orbitIntersectionDomain`. -/
lemma orbitIntersectionDomain_def {I : Type*} (φ : I → I) :
    orbitIntersectionDomain φ = {s | (⋂ a ∈ s.1, forwardOrbit φ a).Nonempty} := by
  rfl

/-- Membership characterization for `orbitIntersectionDomain`. -/
@[simp, grind =]
lemma mem_orbitIntersectionDomain_iff {I : Type*} {φ : I → I} {s : NonemptyFinset I} :
    s ∈ orbitIntersectionDomain φ ↔ (⋂ a ∈ s.1, forwardOrbit φ a).Nonempty := by
  rfl

/-- Minimal hitting time `m^z_a` of `z` along the forward `φ`-orbit of `a`: the least `m : ℕ`
satisfying `(φ^[m]) a = z` when `z ∈ forwardOrbit φ a`, and `0` otherwise. -/
noncomputable def orbitHitTime {I : Type*} (φ : I → I) (a z : I) : ℕ :=
  let _ := Classical.propDecidable
  if h : z ∈ forwardOrbit φ a then Nat.find (mem_forwardOrbit_iff.mp h) else 0

/-- Definitional unfolding of `orbitHitTime`. -/
lemma orbitHitTime_def {I : Type*} (φ : I → I) (a z : I) :
    orbitHitTime φ a z =
      (let _ := Classical.propDecidable
      if h : z ∈ forwardOrbit φ a then Nat.find (mem_forwardOrbit_iff.mp h) else 0) := by
  rfl

/-- When `z ∈ forwardOrbit φ a`, iterating `φ` `orbitHitTime φ a z` times at `a` reaches `z`. -/
theorem iterate_orbitHitTime {I : Type*} {φ : I → I} {a z : I} (hz : z ∈ forwardOrbit φ a) :
    (φ^[orbitHitTime φ a z]) a = z := by
  classical
  rw [orbitHitTime_def, dite_eq_left_of_eq_true (eq_true hz)]
  exact Nat.find_spec (mem_forwardOrbit_iff.mp hz)

/-- `orbitHitTime φ a z` is at most any `m : ℕ` satisfying `(φ^[m]) a = z`. -/
theorem orbitHitTime_le {I : Type*} {φ : I → I} {a z : I} {m : ℕ} (hm : (φ^[m]) a = z) :
    orbitHitTime φ a z ≤ m := by
  classical
  have hz : z ∈ forwardOrbit φ a := mem_forwardOrbit_iff.mpr ⟨m, hm⟩
  rw [orbitHitTime_def, dite_eq_left_of_eq_true (eq_true hz)]
  exact Nat.find_min' (mem_forwardOrbit_iff.mp hz) hm

/-- When `z ∈ forwardOrbit φ a`, a natural number `m` is at most `orbitHitTime φ a z` if and only
if `(φ^[k]) a ≠ z` for all `k < m`. -/
theorem le_orbitHitTime {I : Type*} {φ : I → I} {a z : I} {m : ℕ} (hz : z ∈ forwardOrbit φ a) :
    m ≤ orbitHitTime φ a z ↔ ∀ k < m, (φ^[k]) a ≠ z := by
  classical
  rw [orbitHitTime_def, dite_eq_left_of_eq_true (eq_true hz)]
  exact Nat.le_find_iff (mem_forwardOrbit_iff.mp hz) m

/-- The minimal hitting time of `a` from `a` itself is `0`. -/
@[simp]
lemma orbitHitTime_self {I : Type*} (φ : I → I) (a : I) :
    orbitHitTime φ a a = 0 :=
  Nat.le_zero.mp (orbitHitTime_le (m := 0) rfl)

/-- Under `z ∈ forwardOrbit φ a`, `orbitHitTime φ a z = 0` if and only if `z = a`. -/
theorem orbitHitTime_eq_zero_iff {I : Type*} {φ : I → I} {a z : I}
    (hz : z ∈ forwardOrbit φ a) :
    orbitHitTime φ a z = 0 ↔ z = a := by
  constructor
  · intro h0
    have hit := iterate_orbitHitTime hz
    rw [h0, Function.iterate_zero_apply] at hit
    exact hit.symm
  · rintro rfl
    exact orbitHitTime_self φ z

/-- Sum `∑ a ∈ s, orbitHitTime φ a z` of minimal hitting times to `z` across `a ∈ s`. -/
noncomputable def orbitHitTimeSum {I : Type*} (φ : I → I) (s : Finset I) (z : I) : ℕ :=
  ∑ a ∈ s, orbitHitTime φ a z

/-- Definitional unfolding of `orbitHitTimeSum`. -/
lemma orbitHitTimeSum_def {I : Type*} (φ : I → I) (s : Finset I) (z : I) :
    orbitHitTimeSum φ s z = ∑ a ∈ s, orbitHitTime φ a z := by
  rfl

/-- A point `z : I` is an orbit-meet minimizer for `s : Finset I` under `φ` if `z` belongs to the
joint forward-orbit intersection `⋂ a ∈ s, forwardOrbit φ a` and minimizes `orbitHitTimeSum φ s`
among all points in that intersection. -/
def IsOrbitMeetMinimizer {I : Type*} (φ : I → I) (s : Finset I) (z : I) : Prop :=
  z ∈ (⋂ a ∈ s, forwardOrbit φ a) ∧
    ∀ w ∈ (⋂ a ∈ s, forwardOrbit φ a), orbitHitTimeSum φ s z ≤ orbitHitTimeSum φ s w

/-- Definitional unfolding of `IsOrbitMeetMinimizer`. -/
lemma isOrbitMeetMinimizer_def {I : Type*} (φ : I → I) (s : Finset I) (z : I) :
    IsOrbitMeetMinimizer φ s z =
      (z ∈ (⋂ a ∈ s, forwardOrbit φ a) ∧
        ∀ w ∈ (⋂ a ∈ s, forwardOrbit φ a), orbitHitTimeSum φ s z ≤ orbitHitTimeSum φ s w) := by
  rfl

/-- Characterization of `IsOrbitMeetMinimizer`. -/
@[simp, grind =]
lemma isOrbitMeetMinimizer_iff {I : Type*} {φ : I → I} {s : Finset I} {z : I} :
    IsOrbitMeetMinimizer φ s z ↔
      z ∈ (⋂ a ∈ s, forwardOrbit φ a) ∧
        ∀ w ∈ (⋂ a ∈ s, forwardOrbit φ a), orbitHitTimeSum φ s z ≤ orbitHitTimeSum φ s w := by
  rfl

/-- Every finite set `s : Finset I` whose forward orbits have nonempty joint intersection admits
an orbit-meet minimizer. -/
theorem exists_isOrbitMeetMinimizer {I : Type*} (φ : I → I) (s : Finset I)
    (hne : (⋂ a ∈ s, forwardOrbit φ a).Nonempty) :
    ∃ z : I, IsOrbitMeetMinimizer φ s z := by
  classical
  have hex : ∃ n : ℕ, ∃ z ∈ (⋂ a ∈ s, forwardOrbit φ a), orbitHitTimeSum φ s z = n := by
    obtain ⟨w, hw⟩ := hne
    exact ⟨orbitHitTimeSum φ s w, w, hw, rfl⟩
  obtain ⟨z, hz, hsum⟩ := Nat.find_spec hex
  refine ⟨z, hz, fun w hw ↦ ?_⟩
  rw [hsum]
  exact Nat.find_min' hex ⟨w, hw, rfl⟩

/-- If `z` is an orbit-meet minimizer for a nonempty finite set `s`, then the joint forward-orbit
intersection `⋂ a ∈ s, forwardOrbit φ a` equals `forwardOrbit φ z`. -/
theorem iInter_forwardOrbit_eq_forwardOrbit_of_isOrbitMeetMinimizer {I : Type*} {φ : I → I}
    {s : Finset I} (hs : s.Nonempty) {z : I} (hz : IsOrbitMeetMinimizer φ s z) :
    (⋂ a ∈ s, forwardOrbit φ a) = forwardOrbit φ z := by
  rcases hz with ⟨hz_mem, hz_min⟩
  apply Set.Subset.antisymm
  · intro w hw
    have hex_le : ∃ a ∈ s, orbitHitTime φ a z ≤ orbitHitTime φ a w := by
      by_contra hnot
      push Not at hnot
      have hlt : ∑ a ∈ s, orbitHitTime φ a w < ∑ a ∈ s, orbitHitTime φ a z :=
        Finset.sum_lt_sum_of_nonempty hs hnot
      exact (hz_min w hw).not_gt hlt
    obtain ⟨a, ha, hle⟩ := hex_le
    have hza : z ∈ forwardOrbit φ a := Set.mem_iInter₂.mp hz_mem a ha
    have hwa : w ∈ forwardOrbit φ a := Set.mem_iInter₂.mp hw a ha
    refine mem_forwardOrbit_iff.mpr ⟨orbitHitTime φ a w - orbitHitTime φ a z, ?_⟩
    calc (φ^[orbitHitTime φ a w - orbitHitTime φ a z]) z
        = (φ^[orbitHitTime φ a w - orbitHitTime φ a z]) ((φ^[orbitHitTime φ a z]) a) := by
          rw [iterate_orbitHitTime hza]
      _ = (φ^[orbitHitTime φ a w - orbitHitTime φ a z + orbitHitTime φ a z]) a :=
          (Function.iterate_add_apply φ _ _ a).symm
      _ = (φ^[orbitHitTime φ a w]) a := by rw [Nat.sub_add_cancel hle]
      _ = w := iterate_orbitHitTime hwa
  · intro w hw
    rcases mem_forwardOrbit_iff.mp hw with ⟨n, rfl⟩
    refine Set.mem_iInter₂.mpr fun a ha ↦ ?_
    have hza : z ∈ forwardOrbit φ a := Set.mem_iInter₂.mp hz_mem a ha
    refine mem_forwardOrbit_iff.mpr ⟨n + orbitHitTime φ a z, ?_⟩
    rw [Function.iterate_add_apply, iterate_orbitHitTime hza]

private lemma forwardOrbit_subset_of_mem_forwardOrbit {I : Type*} {φ : I → I} {a b : I}
    (hb : b ∈ forwardOrbit φ a) : forwardOrbit φ b ⊆ forwardOrbit φ a := by
  rcases mem_forwardOrbit_iff.mp hb with ⟨p, rfl⟩
  intro y hy
  rcases mem_forwardOrbit_iff.mp hy with ⟨k, rfl⟩
  exact mem_forwardOrbit_iff.mpr ⟨k + p, Function.iterate_add_apply φ k p a⟩

private lemma forwardOrbit_infinite_of_mem_forwardOrbit {I : Type*} {φ : I → I} {a b : I}
    (ha : (forwardOrbit φ a).Infinite) (hb : b ∈ forwardOrbit φ a) :
    (forwardOrbit φ b).Infinite := by
  intro hbfin
  exact (Set.disjoint_left.mp (disjoint_forwardOrbit_of_infinite_of_finite ha hbfin) hb)
    (mem_forwardOrbit_self φ b)

/-- When `s` is nonempty, every `a ∈ s` has an infinite forward orbit under `φ`, and the forward
orbits of `s` have nonempty joint intersection, there exists a unique orbit-meet minimizer for `s`
under `φ`. -/
theorem unique_isOrbitMeetMinimizer_of_forall_infinite {I : Type*} {φ : I → I} {s : Finset I}
    (hs : s.Nonempty) (hinf : ∀ a ∈ s, (forwardOrbit φ a).Infinite)
    (hne : (⋂ a ∈ s, forwardOrbit φ a).Nonempty) :
    ∃! z : I, IsOrbitMeetMinimizer φ s z := by
  obtain ⟨z, hz⟩ := exists_isOrbitMeetMinimizer φ s hne
  refine ⟨z, hz, fun w hw ↦ ?_⟩
  have heq : forwardOrbit φ w = forwardOrbit φ z :=
    (iInter_forwardOrbit_eq_forwardOrbit_of_isOrbitMeetMinimizer hs hw).symm.trans
      (iInter_forwardOrbit_eq_forwardOrbit_of_isOrbitMeetMinimizer hs hz)
  have hwz : w ∈ forwardOrbit φ z := heq ▸ mem_forwardOrbit_self φ w
  have hzw : z ∈ forwardOrbit φ w := heq.symm ▸ mem_forwardOrbit_self φ z
  rcases mem_forwardOrbit_iff.mp hwz with ⟨m, rfl⟩
  rcases mem_forwardOrbit_iff.mp hzw with ⟨n, hn⟩
  obtain ⟨a₀, ha₀⟩ := hs
  have hz_inf : (forwardOrbit φ z).Infinite :=
    forwardOrbit_infinite_of_mem_forwardOrbit (hinf a₀ ha₀)
      (Set.mem_iInter₂.mp hz.1 a₀ ha₀)
  have hinj : Function.Injective (fun k : ℕ ↦ (φ^[k]) z) :=
    (forwardOrbit_infinite_iff_injective φ z).mp hz_inf
  have hnm : n + m = 0 := hinj (by simpa only [Function.iterate_add_apply,
    Function.iterate_zero_apply] using hn)
  have hm0 : m = 0 := Nat.eq_zero_of_add_eq_zero_left hnm
  simp [hm0]

/-- Noncanonical nearest joint-orbit intersection map `ξ_φ : D_φ → I`, choosing an orbit-meet
minimizer for each `s : orbitIntersectionDomain φ`. -/
noncomputable def orbitMeet {I : Type*} (φ : I → I) (s : orbitIntersectionDomain φ) : I :=
  Classical.choose
    (exists_isOrbitMeetMinimizer φ s.1.1 (mem_orbitIntersectionDomain_iff.mp s.2))

/-- Definitional unfolding of `orbitMeet`. -/
lemma orbitMeet_def {I : Type*} (φ : I → I) (s : orbitIntersectionDomain φ) :
    orbitMeet φ s = Classical.choose
      (exists_isOrbitMeetMinimizer φ s.1.1 (mem_orbitIntersectionDomain_iff.mp s.2)) := by
  rfl

/-- `orbitMeet φ s` is an orbit-meet minimizer for `s.1.1` under `φ`. -/
theorem isOrbitMeetMinimizer_orbitMeet {I : Type*} (φ : I → I)
    (s : orbitIntersectionDomain φ) :
    IsOrbitMeetMinimizer φ s.1.1 (orbitMeet φ s) :=
  Classical.choose_spec
    (exists_isOrbitMeetMinimizer φ s.1.1 (mem_orbitIntersectionDomain_iff.mp s.2))

/-- `orbitMeet φ s` belongs to the joint forward-orbit intersection
`⋂ a ∈ s.1.1, forwardOrbit φ a`. -/
theorem orbitMeet_mem_iInter {I : Type*} (φ : I → I) (s : orbitIntersectionDomain φ) :
    orbitMeet φ s ∈ ⋂ a ∈ s.1.1, forwardOrbit φ a :=
  (isOrbitMeetMinimizer_orbitMeet φ s).1

/-- When every `a ∈ s.1.1` has an infinite forward orbit under `φ`, `orbitMeet φ s` coincides with
any orbit-meet minimizer for `s.1.1`. -/
theorem orbitMeet_eq_of_isOrbitMeetMinimizer_of_forall_infinite {I : Type*} {φ : I → I}
    (s : orbitIntersectionDomain φ) (hinf : ∀ a ∈ s.1.1, (forwardOrbit φ a).Infinite) {z : I}
    (hz : IsOrbitMeetMinimizer φ s.1.1 z) :
    orbitMeet φ s = z :=
  (unique_isOrbitMeetMinimizer_of_forall_infinite s.1.2 hinf s.2).unique
    (isOrbitMeetMinimizer_orbitMeet φ s) hz

/-- For every `s : NonemptyFinset I`, if `forwardOrbit φ a` is cofinite for all `a ∈ s.1`, then
the joint intersection `⋂ a ∈ s.1, forwardOrbit φ a` is cofinite. -/
theorem iInter_forwardOrbit_cofinite_of_forall_cofinite {I : Type*} {φ : I → I}
    {s : NonemptyFinset I} (hcof : ∀ a ∈ s.1, (forwardOrbit φ a)ᶜ.Finite) :
    (⋂ a ∈ s.1, forwardOrbit φ a)ᶜ.Finite := by
  rw [Set.compl_iInter₂]
  exact s.1.finite_toSet.biUnion hcof

/-- On an infinite type `I`, if `forwardOrbit φ a` is cofinite for every `a ∈ s.1`, then
`s ∈ orbitIntersectionDomain φ` (and in fact the joint intersection is infinite). -/
theorem mem_orbitIntersectionDomain_of_forall_cofinite {I : Type*} [Infinite I] {φ : I → I}
    {s : NonemptyFinset I} (hcof : ∀ a ∈ s.1, (forwardOrbit φ a)ᶜ.Finite) :
    s ∈ orbitIntersectionDomain φ := by
  rw [mem_orbitIntersectionDomain_iff]
  exact (Set.infinite_of_finite_compl
    (iInter_forwardOrbit_cofinite_of_forall_cofinite hcof)).nonempty

/-- For every `s : NonemptyFinset I` with `hs : s ∈ orbitIntersectionDomain φ`, the joint
forward-orbit intersection `⋂ a ∈ s.1, forwardOrbit φ a` equals
`forwardOrbit φ (orbitMeet φ ⟨s, hs⟩)`. -/
theorem iInter_forwardOrbit_eq_forwardOrbit_orbitMeet {I : Type*} {φ : I → I}
    (s : NonemptyFinset I) (hs : s ∈ orbitIntersectionDomain φ) :
    (⋂ a ∈ s.1, forwardOrbit φ a) = forwardOrbit φ (orbitMeet φ ⟨s, hs⟩) :=
  iInter_forwardOrbit_eq_forwardOrbit_of_isOrbitMeetMinimizer s.2
    (isOrbitMeetMinimizer_orbitMeet φ ⟨s, hs⟩)

/-- If `forwardOrbit φ a` is infinite, `forwardOrbit φ a` and `forwardOrbit φ b` have nonempty
intersection (which automatically makes `forwardOrbit φ b` infinite), and `c ∈ forwardOrbit φ b`,
then `forwardOrbit φ a ∩ forwardOrbit φ c` is infinite. -/
theorem forwardOrbit_inter_infinite_of_infinite_of_inter_nonempty {I : Type*} {φ : I → I}
    {a b c : I} (ha : (forwardOrbit φ a).Infinite)
    (hab : (forwardOrbit φ a ∩ forwardOrbit φ b).Nonempty) (hc : c ∈ forwardOrbit φ b) :
    (forwardOrbit φ a ∩ forwardOrbit φ c).Infinite := by
  obtain ⟨x, hxa, hxb⟩ := hab
  rcases mem_forwardOrbit_iff.mp hxa with ⟨n, rfl⟩
  rcases mem_forwardOrbit_iff.mp hxb with ⟨m, hm⟩
  rcases mem_forwardOrbit_iff.mp hc with ⟨p, rfl⟩
  have hcommon : (φ^[p + n]) a = (φ^[m]) ((φ^[p]) b) := by
    calc (φ^[p + n]) a
        = (φ^[p]) ((φ^[n]) a) := Function.iterate_add_apply φ p n a
      _ = (φ^[p]) ((φ^[m]) b) := by rw [← hm]
      _ = (φ^[p + m]) b := (Function.iterate_add_apply φ p m b).symm
      _ = (φ^[m + p]) b := by rw [add_comm]
      _ = (φ^[m]) ((φ^[p]) b) := Function.iterate_add_apply φ m p b
  let w : I := (φ^[p + n]) a
  have hwa : w ∈ forwardOrbit φ a := iterate_mem_forwardOrbit φ a (p + n)
  have hwc : w ∈ forwardOrbit φ ((φ^[p]) b) := mem_forwardOrbit_iff.mpr ⟨m, hcommon.symm⟩
  have hsub : forwardOrbit φ w ⊆ forwardOrbit φ a ∩ forwardOrbit φ ((φ^[p]) b) :=
    Set.subset_inter (forwardOrbit_subset_of_mem_forwardOrbit hwa)
      (forwardOrbit_subset_of_mem_forwardOrbit hwc)
  exact (forwardOrbit_infinite_of_mem_forwardOrbit ha hwa).mono hsub

/-- Specialization of `forwardOrbit_inter_infinite_of_infinite_of_inter_nonempty` at
`c = b`: if `forwardOrbit φ a` is infinite and meets `forwardOrbit φ b`, their intersection is
infinite. -/
theorem forwardOrbit_inter_infinite_of_infinite_of_inter_nonempty' {I : Type*} {φ : I → I}
    {a b : I} (ha : (forwardOrbit φ a).Infinite)
    (hab : (forwardOrbit φ a ∩ forwardOrbit φ b).Nonempty) :
    (forwardOrbit φ a ∩ forwardOrbit φ b).Infinite :=
  forwardOrbit_inter_infinite_of_infinite_of_inter_nonempty ha hab (mem_forwardOrbit_self φ b)

private lemma iInter_forwardOrbit_infinite_of_pairwise {I : Type*} {φ : I → I}
    {t : Finset I} (ht : t.Nonempty) (hinf : ∀ a ∈ t, (forwardOrbit φ a).Infinite)
    (hpair : (t : Set I).Pairwise fun a b ↦ (forwardOrbit φ a ∩ forwardOrbit φ b).Nonempty) :
    (⋂ a ∈ t, forwardOrbit φ a).Infinite := by
  classical
  induction t using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty ht).elim
  | cons x r hxr ih =>
    rcases r.eq_empty_or_nonempty with rfl | hr
    · simp only [Finset.cons_empty, Finset.mem_singleton, Set.iInter_iInter_eq_left]
      exact hinf x (Finset.mem_singleton_self x)
    · have hinf_r : ∀ a ∈ r, (forwardOrbit φ a).Infinite :=
        fun a ha ↦ hinf a (Finset.mem_cons_of_mem ha)
      have hpair_r : (r : Set I).Pairwise
          fun a b ↦ (forwardOrbit φ a ∩ forwardOrbit φ b).Nonempty :=
        hpair.mono (Finset.coe_subset.mpr (Finset.subset_cons hxr))
      have hr_inf : (⋂ a ∈ r, forwardOrbit φ a).Infinite := ih hr hinf_r hpair_r
      let sr : NonemptyFinset I := ⟨r, hr⟩
      have hsr : sr ∈ orbitIntersectionDomain φ := hr_inf.nonempty
      let z : I := orbitMeet φ ⟨sr, hsr⟩
      have heq_r : (⋂ a ∈ r, forwardOrbit φ a) = forwardOrbit φ z :=
        iInter_forwardOrbit_eq_forwardOrbit_orbitMeet sr hsr
      obtain ⟨b, hb⟩ := hr
      have hxb_ne : x ≠ b := fun h ↦ hxr (h ▸ hb)
      have hx_mem : x ∈ (Finset.cons x r hxr : Set I) :=
        Finset.mem_coe.mpr (Finset.mem_cons_self x r)
      have hb_mem : b ∈ (Finset.cons x r hxr : Set I) :=
        Finset.mem_coe.mpr (Finset.mem_cons_of_mem hb)
      have hxb_inter : (forwardOrbit φ x ∩ forwardOrbit φ b).Nonempty :=
        hpair hx_mem hb_mem hxb_ne
      have hzb : z ∈ forwardOrbit φ b :=
        Set.mem_iInter₂.mp (orbitMeet_mem_iInter φ ⟨sr, hsr⟩) b hb
      have hxz_inf : (forwardOrbit φ x ∩ forwardOrbit φ z).Infinite :=
        forwardOrbit_inter_infinite_of_infinite_of_inter_nonempty
          (hinf x (Finset.mem_cons_self x r)) hxb_inter hzb
      have hcons_eq : (⋂ a ∈ Finset.cons x r hxr, forwardOrbit φ a) =
          forwardOrbit φ x ∩ forwardOrbit φ z := by
        rw [← heq_r]
        ext y
        simp only [Set.mem_iInter, Finset.mem_cons, Set.mem_inter_iff, forall_eq_or_imp]
      exact hcons_eq ▸ hxz_inf

/-- If `s : NonemptyFinset I` consists of points with infinite forward orbits under `φ` whose
forward orbits intersect jointly or in pairs, then the joint intersection
`⋂ a ∈ s.1, forwardOrbit φ a` is infinite. -/
theorem iInter_forwardOrbit_infinite_of_pairwise_inter {I : Type*} {φ : I → I}
    {s : NonemptyFinset I} (hinf : ∀ a ∈ s.1, (forwardOrbit φ a).Infinite)
    (hinter : (⋂ a ∈ s.1, forwardOrbit φ a).Nonempty ∨
      (s.1 : Set I).Pairwise fun a b ↦ (forwardOrbit φ a ∩ forwardOrbit φ b).Nonempty) :
    (⋂ a ∈ s.1, forwardOrbit φ a).Infinite := by
  refine iInter_forwardOrbit_infinite_of_pairwise s.2 hinf ?_
  rcases hinter with ⟨z, hz⟩ | hpair
  · intro a ha b hb _
    exact ⟨z, Set.mem_iInter₂.mp hz a ha, Set.mem_iInter₂.mp hz b hb⟩
  · exact hpair

/-- If `s : NonemptyFinset I` consists of points with infinite forward orbits under `φ` that
intersect pairwise, then `s ∈ orbitIntersectionDomain φ`. -/
theorem mem_orbitIntersectionDomain_of_pairwise_inter {I : Type*} {φ : I → I}
    {s : NonemptyFinset I} (hinf : ∀ a ∈ s.1, (forwardOrbit φ a).Infinite)
    (hpair : (s.1 : Set I).Pairwise fun a b ↦ (forwardOrbit φ a ∩ forwardOrbit φ b).Nonempty) :
    s ∈ orbitIntersectionDomain φ :=
  (iInter_forwardOrbit_infinite_of_pairwise_inter hinf (Or.inr hpair)).nonempty

/-- No element of `orbitIntersectionDomain φ` can mix infinite and finite forward orbits: every
`s ∈ orbitIntersectionDomain φ` either consists entirely of infinite-orbit points or consists
entirely of finite-orbit points. -/
theorem mem_orbitIntersectionDomain_subset_infinite_or_finite {I : Type*} {φ : I → I}
    {s : NonemptyFinset I} (hs : s ∈ orbitIntersectionDomain φ) :
    (∀ a ∈ s.1, (forwardOrbit φ a).Infinite) ∨ (∀ a ∈ s.1, (forwardOrbit φ a).Finite) := by
  by_cases hall : ∀ a ∈ s.1, (forwardOrbit φ a).Finite
  · exact Or.inr hall
  · refine Or.inl fun a ha ↦ ?_
    push Not at hall
    obtain ⟨b, hb, hbinf⟩ := hall
    intro hafin
    obtain ⟨z, hz⟩ := hs
    exact (Set.disjoint_left.mp (disjoint_forwardOrbit_of_infinite_of_finite hbinf hafin)
      (Set.mem_iInter₂.mp hz b hb)) (Set.mem_iInter₂.mp hz a ha)

end OrbitMeet

section PairwiseInfiniteOrbitsIntersect

/-- Property `P̃(φ)` of a self-map `φ : I → I`: any two infinite forward orbits under `φ` have
an infinite intersection. -/
def PairwiseInfiniteOrbitsIntersect {I : Type*} (φ : I → I) : Prop :=
  ∀ a b : I, (forwardOrbit φ a).Infinite → (forwardOrbit φ b).Infinite →
    (forwardOrbit φ a ∩ forwardOrbit φ b).Infinite

/-- Definitional unfolding of `PairwiseInfiniteOrbitsIntersect`. -/
lemma pairwiseInfiniteOrbitsIntersect_def {I : Type*} (φ : I → I) :
    PairwiseInfiniteOrbitsIntersect φ =
      ∀ a b : I, (forwardOrbit φ a).Infinite → (forwardOrbit φ b).Infinite →
        (forwardOrbit φ a ∩ forwardOrbit φ b).Infinite := by
  rfl

/-- Characterization of `PairwiseInfiniteOrbitsIntersect`. -/
@[simp, grind =]
lemma pairwiseInfiniteOrbitsIntersect_iff {I : Type*} {φ : I → I} :
    PairwiseInfiniteOrbitsIntersect φ ↔
      ∀ a b : I, (forwardOrbit φ a).Infinite → (forwardOrbit φ b).Infinite →
        (forwardOrbit φ a ∩ forwardOrbit φ b).Infinite := by
  rfl

/-- `PairwiseInfiniteOrbitsIntersect φ` holds if and only if any two infinite forward orbits under
`φ` have nonempty intersection. -/
theorem pairwiseInfiniteOrbitsIntersect_iff_inter_nonempty {I : Type*} {φ : I → I} :
    PairwiseInfiniteOrbitsIntersect φ ↔
      ∀ a b : I, (forwardOrbit φ a).Infinite → (forwardOrbit φ b).Infinite →
        (forwardOrbit φ a ∩ forwardOrbit φ b).Nonempty := by
  rw [pairwiseInfiniteOrbitsIntersect_iff]
  refine forall₂_congr fun a b ↦ imp_congr_right fun ha ↦ imp_congr_right fun _ ↦ ⟨?_, ?_⟩
  · exact Set.Infinite.nonempty
  · exact forwardOrbit_inter_infinite_of_infinite_of_inter_nonempty' ha

/-- On a finite type `I`, `PairwiseInfiniteOrbitsIntersect φ` holds vacuously for every
`φ : I → I`. -/
theorem pairwiseInfiniteOrbitsIntersect_of_finite {I : Type*} [Finite I] (φ : I → I) :
    PairwiseInfiniteOrbitsIntersect φ :=
  fun a _ ha _ ↦ (ha (Set.toFinite (forwardOrbit φ a))).elim

/-- `PairwiseInfiniteOrbitsIntersect φ` holds if and only if every `s : NonemptyFinset I` whose
elements all have infinite forward orbits under `φ` belongs to `orbitIntersectionDomain φ`. -/
theorem pairwiseInfiniteOrbitsIntersect_iff_subset_orbitIntersectionDomain {I : Type*}
    {φ : I → I} :
    PairwiseInfiniteOrbitsIntersect φ ↔
      ∀ s : NonemptyFinset I, (∀ a ∈ s.1, (forwardOrbit φ a).Infinite) →
        s ∈ orbitIntersectionDomain φ := by
  rw [pairwiseInfiniteOrbitsIntersect_iff_inter_nonempty]
  constructor
  · intro h s hinf
    refine mem_orbitIntersectionDomain_of_pairwise_inter hinf fun a ha b hb _ ↦ ?_
    exact h a b (hinf a ha) (hinf b hb)
  · intro h a b ha hb
    have hmem : NonemptyFinset.pair a b ∈ orbitIntersectionDomain φ := by
      refine h (NonemptyFinset.pair a b) fun x hx ↦ ?_
      rcases NonemptyFinset.mem_pair_iff.mp hx with rfl | rfl
      · exact ha
      · exact hb
    obtain ⟨z, hz⟩ := hmem
    exact ⟨z, Set.mem_iInter₂.mp hz a (NonemptyFinset.mem_pair_iff.mpr (Or.inl rfl)),
      Set.mem_iInter₂.mp hz b (NonemptyFinset.mem_pair_iff.mpr (Or.inr rfl))⟩

/-- If there exists `a : I` whose forward orbit under `φ` is cofinite, then
`PairwiseInfiniteOrbitsIntersect φ` holds. -/
theorem pairwiseInfiniteOrbitsIntersect_of_exists_cofinite {I : Type*} {φ : I → I}
    (hcof : ∃ a : I, (forwardOrbit φ a)ᶜ.Finite) :
    PairwiseInfiniteOrbitsIntersect φ := by
  obtain ⟨a, ha⟩ := hcof
  rw [pairwiseInfiniteOrbitsIntersect_iff_inter_nonempty]
  intro b₁ b₂ hb₁ hb₂
  have hb₁_cof : (forwardOrbit φ b₁)ᶜ.Finite :=
    forwardOrbit_cofinite_of_cofinite_of_infinite ha hb₁
  exact forwardOrbit_inter_nonempty_of_cofinite_of_infinite hb₁_cof hb₂

end PairwiseInfiniteOrbitsIntersect

end Papers.arxiv_2210_11412
