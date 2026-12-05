module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi and Samir Kabbaj,
   "Functions with a maximal number of finite invariant or internally-1-quasi-invariant sets or
   supersets", arXiv:2210.11412, https://arxiv.org/abs/2210.11412 (2023). Original paper
   copyright (c) 2023 Nizar El Idrissi and Samir Kabbaj, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Dynamics.PeriodicPts.PreperiodicSet
public import PaperLib.Dynamics.Topological.Embedding

/-!
# Quasi-Invariant Sets, Finite Intervals, and Elementary Forward-Orbit Lemmas

This module lays the foundational definitions and elementary forward-orbit lemmas for discrete
dynamical systems on a set `I`:

1. **External and internal `k`-quasi-invariance**: `IsExtQuasiInvariant`,
   `IsIntQuasiInvariant`, and `IsIntOneQuasiInvariant`, together with cardinality
   and `Finset` characterizations and the singleton-action specializations at `k = 0` and `k = 1`.
2. **Nonempty finite subsets and finite closed intervals**: `NonemptyFinset`,
   `IsFiniteClosedInterval`, and `NatInterval` with canonical interval
   constructors and `min'` / `max'` normalization.
3. **Elementary forward-orbit lemmas**: bridges between `Dynamics.forwardOrbit` and
   `Dynamics.singlePreperiodicSet`, injectivity vs. eventual periodicity characterizations of orbit
   finiteness, orbit conjugation to `Nat.succ` (infinite case) or a finite tail plus cycle (finite
   case), cofinite-orbit intersection results, and the `optionNatShift` counterexample.

## Main declarations

- `IsExtQuasiInvariant`, `isExtQuasiInvariant_iff_ncard_sdiff`: external
  `k`-quasi-invariance under a set action `ρ : A → I → I`.
- `IsIntQuasiInvariant`, `isIntQuasiInvariant_iff_exists_finset`,
  `IsIntOneQuasiInvariant`, `isIntQuasiInvariant_unit_zero_iff`,
  `isIntQuasiInvariant_unit_one_iff_of_nonempty`: internal `k`-quasi-invariance and
  single-map `0`- and `1`-quasi-invariance.
- `NonemptyFinset`, `IsFiniteClosedInterval`, `NatInterval`: nonempty
  finite subsets, finite closed intervals in linear orders, and closed intervals in `ℕ`.
- `forwardOrbit_finite_iff_mem_singlePreperiodicSet`,
  `forwardOrbit_infinite_iff_notMem_singlePreperiodicSet`,
  `forwardOrbit_infinite_iff_injective`,
  `forwardOrbit_finite_iff_eventuallyPeriodic`,
  `forwardOrbit_conj_succ_of_infinite`,
  `forwardOrbit_conj_tail_cycle_of_finite`,
  `bijOn_forwardOrbit_sdiff_self_of_infinite`,
  `disjoint_forwardOrbit_of_infinite_of_finite`,
  `forwardOrbit_inter_nonempty_of_cofinite_of_infinite`,
  `forwardOrbit_inter_nonempty_iff_infinite_of_cofinite`,
  `forwardOrbit_inter_cofinite_of_cofinite_of_infinite`,
  `forwardOrbit_cofinite_of_cofinite_of_infinite`,
  `forall_forwardOrbit_cofinite_of_forwardOrbit_eq_univ`,
  `optionNatShift`, `forall_forwardOrbit_cofinite_optionNatShift`,
  `forall_forwardOrbit_ne_univ_optionNatShift`: elementary forward-orbit results.

## Source correspondence

Corresponds to `article.tex`, Sections 1, 2, and 3.1
(lines 168–314):

- Section 1 (lines 168–189): `IsExtQuasiInvariant`, `IsExtQuasiInvariant`
  `ncard` characterization (`isExtQuasiInvariant_iff_ncard_sdiff`),
  `IsIntQuasiInvariant`, `IsIntOneQuasiInvariant`,
  `isIntQuasiInvariant_unit_zero_iff`,
  `isIntQuasiInvariant_unit_one_iff_of_nonempty`.
- Section 2 (lines 190–195): `NonemptyFinset`, `IsFiniteClosedInterval`,
  `NatInterval`.
- `\label{lemmaDistinct}`: `forwardOrbit_infinite_iff_injective`,
  `forwardOrbit_finite_iff_eventuallyPeriodic`,
  `forwardOrbit_finite_iff_exists_lt_iterate_eq`.
- Unlabelled orbit-conjugation lemma (lines 217–234):
  `forwardOrbit_conj_succ_of_infinite`,
  `forwardOrbit_conj_tail_cycle_of_finite`.
- `\label{corOrbCofMapBijec}`: `bijOn_forwardOrbit_sdiff_self_of_infinite`.
- `\label{lemmaTwoOrbInfAndFinDon'tIntersect}`:
  `disjoint_forwardOrbit_of_infinite_of_finite`.
- `\label{lemmaTwoOrbInfAndCofIntersectCofinitely}`:
  `forwardOrbit_inter_nonempty_of_cofinite_of_infinite`.
- `\label{corollaryACofOrbIntersectsAnOrbitWhenThisOrbitIsInfinite}`:
  `forwardOrbit_inter_nonempty_iff_infinite_of_cofinite`.
- `\label{lemmaOrbCofImplications}`:
  `forwardOrbit_inter_cofinite_of_cofinite_of_infinite`,
  `forwardOrbit_cofinite_of_cofinite_of_infinite`.
- `\label{corollaryOrbPhiIAllOrbCof}`:
  `forall_forwardOrbit_cofinite_of_forwardOrbit_eq_univ`.
- Unlabelled remark (lines 310–313): `optionNatShift`,
  `forall_forwardOrbit_cofinite_optionNatShift`,
  `forall_forwardOrbit_ne_univ_optionNatShift`.
-/

@[expose] public section

namespace Papers.arxiv_2210_11412

open Dynamics

section QuasiInvariance

/-- A subset `S ⊆ I` is externally `k`-quasi-invariant under an action `ρ : A → I → I` if for
every `a : A` there exists a finite set `P ⊆ I` of cardinality at most `k` such that
`ρ a '' S ⊆ S ∪ P`. -/
def IsExtQuasiInvariant {A I : Type*} (ρ : A → I → I) (k : ℕ) (S : Set I) : Prop :=
  ∀ a : A, ∃ P : Set I, P.Finite ∧ P.ncard ≤ k ∧ ρ a '' S ⊆ S ∪ P

/-- Definitional unfolding of `IsExtQuasiInvariant`. -/
lemma isExtQuasiInvariant_def {A I : Type*} (ρ : A → I → I) (k : ℕ) (S : Set I) :
    IsExtQuasiInvariant ρ k S =
      ∀ a : A, ∃ P : Set I, P.Finite ∧ P.ncard ≤ k ∧ ρ a '' S ⊆ S ∪ P :=
  rfl

/-- Characterization of `IsExtQuasiInvariant`. -/
@[simp, grind =]
lemma isExtQuasiInvariant_iff {A I : Type*} {ρ : A → I → I} {k : ℕ} {S : Set I} :
    IsExtQuasiInvariant ρ k S ↔
      ∀ a : A, ∃ P : Set I, P.Finite ∧ P.ncard ≤ k ∧ ρ a '' S ⊆ S ∪ P :=
  Iff.rfl

/-- External `k`-quasi-invariance of `S` under `ρ` is equivalent to `ρ a '' S \ S` being finite
with cardinality at most `k` for every `a : A`. -/
theorem isExtQuasiInvariant_iff_ncard_sdiff {A I : Type*} {ρ : A → I → I} {k : ℕ} {S : Set I} :
    IsExtQuasiInvariant ρ k S ↔
      ∀ a : A, (ρ a '' S \ S).Finite ∧ (ρ a '' S \ S).ncard ≤ k := by
  rw [isExtQuasiInvariant_iff]
  refine forall_congr' fun a ↦ ⟨?_, ?_⟩
  · rintro ⟨P, hPfin, hPcard, hsub⟩
    have hdiff_sub : ρ a '' S \ S ⊆ P := by
      intro y hy
      rcases hsub hy.1 with hyS | hyP
      · exact (hy.2 hyS).elim
      · exact hyP
    exact ⟨hPfin.subset hdiff_sub, (Set.ncard_le_ncard hdiff_sub hPfin).trans hPcard⟩
  · rintro ⟨hfin, hcard⟩
    refine ⟨ρ a '' S \ S, hfin, hcard, fun y hy ↦ ?_⟩
    by_cases hyS : y ∈ S
    · exact Or.inl hyS
    · exact Or.inr ⟨hy, hyS⟩

/-- A subset `S ⊆ I` is internally `k`-quasi-invariant under an action `ρ : A → I → I` if for
every `a : A` there exists a finite set `P ⊆ I` of cardinality at most `k` such that
`ρ a '' (S \ P) ⊆ S`. -/
def IsIntQuasiInvariant {A I : Type*} (ρ : A → I → I) (k : ℕ) (S : Set I) : Prop :=
  ∀ a : A, ∃ P : Set I, P.Finite ∧ P.ncard ≤ k ∧ ρ a '' (S \ P) ⊆ S

/-- Definitional unfolding of `IsIntQuasiInvariant`. -/
lemma isIntQuasiInvariant_def {A I : Type*} (ρ : A → I → I) (k : ℕ) (S : Set I) :
    IsIntQuasiInvariant ρ k S =
      ∀ a : A, ∃ P : Set I, P.Finite ∧ P.ncard ≤ k ∧ ρ a '' (S \ P) ⊆ S :=
  rfl

/-- Characterization of `IsIntQuasiInvariant`. -/
@[simp, grind =]
lemma isIntQuasiInvariant_iff {A I : Type*} {ρ : A → I → I} {k : ℕ} {S : Set I} :
    IsIntQuasiInvariant ρ k S ↔
      ∀ a : A, ∃ P : Set I, P.Finite ∧ P.ncard ≤ k ∧ ρ a '' (S \ P) ⊆ S :=
  Iff.rfl

/-- Internal `k`-quasi-invariance of `S` under `ρ` is equivalent to the existence of a `Finset I`
of cardinality at most `k` for each `a : A` whose removal makes `S` forward-invariant under
`ρ a`. -/
theorem isIntQuasiInvariant_iff_exists_finset {A I : Type*} {ρ : A → I → I} {k : ℕ} {S : Set I} :
    IsIntQuasiInvariant ρ k S ↔
      ∀ a : A, ∃ P : Finset I, P.card ≤ k ∧ ρ a '' (S \ P) ⊆ S := by
  classical
  rw [isIntQuasiInvariant_iff]
  refine forall_congr' fun a ↦ ⟨?_, ?_⟩
  · rintro ⟨P, hPfin, hPcard, hsub⟩
    refine ⟨hPfin.toFinset, ?_, ?_⟩
    · simpa [Set.ncard_eq_toFinset_card P hPfin] using hPcard
    · simpa [Set.Finite.coe_toFinset] using hsub
  · rintro ⟨P, hPcard, hsub⟩
    exact ⟨(P : Set I), P.finite_toSet, by simpa using hPcard, hsub⟩

/-- A subset `S ⊆ I` is internally `1`-quasi-invariant under a self-map `f : I → I` if there
exists `a ∈ S` such that `f '' (S \ {a}) ⊆ S`. -/
def IsIntOneQuasiInvariant {I : Type*} (f : I → I) (S : Set I) : Prop :=
  ∃ a ∈ S, f '' (S \ {a}) ⊆ S

/-- Definitional unfolding of `IsIntOneQuasiInvariant`. -/
lemma isIntOneQuasiInvariant_def {I : Type*} (f : I → I) (S : Set I) :
    IsIntOneQuasiInvariant f S = ∃ a ∈ S, f '' (S \ {a}) ⊆ S :=
  rfl

/-- Characterization of `IsIntOneQuasiInvariant`. -/
@[simp, grind =]
lemma isIntOneQuasiInvariant_iff {I : Type*} {f : I → I} {S : Set I} :
    IsIntOneQuasiInvariant f S ↔ ∃ a ∈ S, f '' (S \ {a}) ⊆ S :=
  Iff.rfl

/-- Characterization of `IsIntOneQuasiInvariant` on a `Finset I`. -/
theorem isIntOneQuasiInvariant_finset_iff {I : Type*} {f : I → I} {s : Finset I} :
    IsIntOneQuasiInvariant f (s : Set I) ↔ ∃ a ∈ s, ∀ x ∈ s, x ≠ a → f x ∈ s := by
  rw [isIntOneQuasiInvariant_iff]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  rw [Set.image_subset_iff]
  simp only [Set.subset_def, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_preimage,
    Finset.mem_coe, and_imp]

/-- Under a singleton action `fun _ : Unit ↦ f`, internal `0`-quasi-invariance of `S` is
equivalent to forward invariance `f '' S ⊆ S`. -/
theorem isIntQuasiInvariant_unit_zero_iff {I : Type*} {f : I → I} {S : Set I} :
    IsIntQuasiInvariant (fun _ : Unit ↦ f) 0 S ↔ f '' S ⊆ S := by
  rw [isIntQuasiInvariant_iff]
  constructor
  · intro h
    obtain ⟨P, hPfin, hPcard, hsub⟩ := h ()
    have hPempty : P = ∅ := (Set.ncard_eq_zero hPfin).mp (Nat.le_zero.mp hPcard)
    simpa [hPempty] using hsub
  · intro h _
    exact ⟨∅, Set.finite_empty, by simp, by simpa using h⟩

/-- On a nonempty set `S`, internal `1`-quasi-invariance under the singleton action
`fun _ : Unit ↦ f` is equivalent to `IsIntOneQuasiInvariant f S`. -/
theorem isIntQuasiInvariant_unit_one_iff_of_nonempty {I : Type*} {f : I → I} {S : Set I}
    (hS : S.Nonempty) :
    IsIntQuasiInvariant (fun _ : Unit ↦ f) 1 S ↔ IsIntOneQuasiInvariant f S := by
  rw [isIntQuasiInvariant_iff, isIntOneQuasiInvariant_iff]
  constructor
  · intro h
    obtain ⟨P, hPfin, hPcard, hsub⟩ := h ()
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hPcard with h0 | h1
    · have hPempty : P = ∅ := (Set.ncard_eq_zero hPfin).mp h0
      obtain ⟨a, ha⟩ := hS
      refine ⟨a, ha, ?_⟩
      have hdiff : S \ {a} ⊆ S \ P := by simp [hPempty]
      exact (Set.image_mono hdiff).trans hsub
    · obtain ⟨b, rfl⟩ := Set.ncard_eq_one.mp h1
      by_cases hb : b ∈ S
      · exact ⟨b, hb, hsub⟩
      · obtain ⟨a, ha⟩ := hS
        refine ⟨a, ha, ?_⟩
        have hdiff : S \ {a} ⊆ S \ {b} := fun x hx ↦
          ⟨hx.1, fun hxb ↦ hb (hxb ▸ hx.1)⟩
        exact (Set.image_mono hdiff).trans hsub
  · rintro ⟨a, ha, hsub⟩ _
    exact ⟨{a}, Set.finite_singleton a, by simp, hsub⟩

end QuasiInvariance

section NonemptyFinsetAndIntervals

/-- The type of nonempty finite subsets of `I`. -/
abbrev NonemptyFinset (I : Type*) := {s : Finset I // s.Nonempty}

/-- Extensionality for `NonemptyFinset`. -/
lemma NonemptyFinset.ext {I : Type*} {s t : NonemptyFinset I}
    (h : ∀ x : I, x ∈ s.1 ↔ x ∈ t.1) : s = t :=
  Subtype.ext (Finset.ext h)

/-- Every `NonemptyFinset` is nonempty as a `Finset`. -/
lemma NonemptyFinset.nonempty {I : Type*} (s : NonemptyFinset I) : s.1.Nonempty :=
  s.2

/-- The singleton `NonemptyFinset` `{x}`. -/
def NonemptyFinset.singleton {I : Type*} (x : I) : NonemptyFinset I :=
  ⟨{x}, Finset.singleton_nonempty x⟩

/-- Definitional unfolding of `NonemptyFinset.singleton`. -/
lemma NonemptyFinset.singleton_def {I : Type*} (x : I) :
    NonemptyFinset.singleton x = ⟨{x}, Finset.singleton_nonempty x⟩ :=
  rfl

/-- Underlying `Finset` of `NonemptyFinset.singleton`. -/
@[simp, grind =]
lemma NonemptyFinset.singleton_val {I : Type*} (x : I) :
    (NonemptyFinset.singleton x).1 = {x} :=
  rfl

/-- The unordered pair `NonemptyFinset` `{x, y}`. -/
noncomputable def NonemptyFinset.pair {I : Type*} (x y : I) : NonemptyFinset I :=
  let _ := Classical.decEq I
  ⟨{x, y}, ⟨x, Finset.mem_insert_self x {y}⟩⟩

/-- Definitional unfolding of `NonemptyFinset.pair`. -/
lemma NonemptyFinset.pair_def {I : Type*} (x y : I) :
    NonemptyFinset.pair x y =
      (let _ := Classical.decEq I; ⟨{x, y}, ⟨x, Finset.mem_insert_self x {y}⟩⟩) :=
  rfl

/-- Membership in `NonemptyFinset.pair`. -/
@[simp, grind =]
lemma NonemptyFinset.mem_pair_iff {I : Type*} {x y z : I} :
    z ∈ (NonemptyFinset.pair x y).1 ↔ z = x ∨ z = y := by
  let _ := Classical.decEq I
  change z ∈ ({x, y} : Finset I) ↔ z = x ∨ z = y
  simp

/-- Set coercion of `NonemptyFinset.pair`. -/
@[simp, grind =]
lemma NonemptyFinset.coe_pair {I : Type*} (x y : I) :
    ((NonemptyFinset.pair x y).1 : Set I) = {x, y} := by
  ext z
  simp

/-- A subset `s` of a linear order `A` is a finite closed interval if there exist `a ≤ b` in `A`
such that `s = Set.Icc a b` and `s.Finite`. -/
def IsFiniteClosedInterval {A : Type*} [LinearOrder A] (s : Set A) : Prop :=
  ∃ a b : A, a ≤ b ∧ s = Set.Icc a b ∧ s.Finite

/-- Definitional unfolding of `IsFiniteClosedInterval`. -/
lemma isFiniteClosedInterval_def {A : Type*} [LinearOrder A] (s : Set A) :
    IsFiniteClosedInterval s = ∃ a b : A, a ≤ b ∧ s = Set.Icc a b ∧ s.Finite :=
  rfl

/-- Characterization of `IsFiniteClosedInterval`. -/
@[simp, grind =]
lemma isFiniteClosedInterval_iff {A : Type*} [LinearOrder A] {s : Set A} :
    IsFiniteClosedInterval s ↔ ∃ a b : A, a ≤ b ∧ s = Set.Icc a b ∧ s.Finite :=
  Iff.rfl

/-- The type of nonempty finite closed intervals `[a, b]` in `ℕ` with `a ≤ b`. -/
abbrev NatInterval := {s : Finset ℕ // ∃ a b : ℕ, a ≤ b ∧ s = Finset.Icc a b}

/-- Extensionality for `NatInterval`. -/
lemma NatInterval.ext {s t : NatInterval} (h : ∀ x : ℕ, x ∈ s.1 ↔ x ∈ t.1) : s = t :=
  Subtype.ext (Finset.ext h)

/-- Canonical `NatInterval` constructor from endpoints `a ≤ b`. -/
def NatInterval.icc (a b : ℕ) (hab : a ≤ b) : NatInterval :=
  ⟨Finset.Icc a b, a, b, hab, rfl⟩

/-- Definitional unfolding of `NatInterval.icc`. -/
lemma NatInterval.icc_def (a b : ℕ) (hab : a ≤ b) :
    NatInterval.icc a b hab = ⟨Finset.Icc a b, a, b, hab, rfl⟩ :=
  rfl

/-- Underlying `Finset ℕ` of `NatInterval.icc`. -/
@[simp, grind =]
lemma NatInterval.icc_val (a b : ℕ) (hab : a ≤ b) :
    (NatInterval.icc a b hab).1 = Finset.Icc a b :=
  rfl

/-- Every `NatInterval` is nonempty as a `Finset ℕ`. -/
lemma NatInterval.nonempty (s : NatInterval) : s.1.Nonempty := by
  rcases s.2 with ⟨a, b, hab, hs⟩
  exact ⟨a, hs ▸ Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩

/-- Coercion of a `NatInterval` to `NonemptyFinset ℕ`. -/
def NatInterval.toNonemptyFinset (s : NatInterval) : NonemptyFinset ℕ :=
  ⟨s.1, s.nonempty⟩

/-- Definitional unfolding of `NatInterval.toNonemptyFinset`. -/
lemma NatInterval.toNonemptyFinset_def (s : NatInterval) :
    s.toNonemptyFinset = ⟨s.1, s.nonempty⟩ :=
  rfl

/-- Underlying `Finset ℕ` of `NatInterval.toNonemptyFinset`. -/
@[simp, grind =]
lemma NatInterval.toNonemptyFinset_val (s : NatInterval) :
    s.toNonemptyFinset.1 = s.1 :=
  rfl

/-- Membership characterization for `NatInterval.icc`. -/
lemma NatInterval.mem_icc_iff {a b x : ℕ} (hab : a ≤ b) :
    x ∈ (NatInterval.icc a b hab).1 ↔ a ≤ x ∧ x ≤ b := by
  simp

/-- Uniqueness of endpoints for `NatInterval.icc`. -/
lemma NatInterval.icc_eq_icc_iff {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    NatInterval.icc a b hab = NatInterval.icc c d hcd ↔ a = c ∧ b = d := by
  rw [Subtype.ext_iff, icc_val, icc_val, ← Finset.coe_inj, Finset.coe_Icc, Finset.coe_Icc,
    Set.Icc_eq_Icc_iff hab]

/-- Minimum element of `NatInterval.icc a b hab` is `a`. -/
lemma NatInterval.min'_icc {a b : ℕ} (hab : a ≤ b) :
    (NatInterval.icc a b hab).1.min' (NatInterval.icc a b hab).nonempty = a := by
  apply le_antisymm
  · exact Finset.min'_le _ _ ((NatInterval.mem_icc_iff hab).mpr ⟨le_rfl, hab⟩)
  · exact (Finset.le_min'_iff _ _).mpr fun x hx ↦ ((NatInterval.mem_icc_iff hab).mp hx).1

/-- Maximum element of `NatInterval.icc a b hab` is `b`. -/
lemma NatInterval.max'_icc {a b : ℕ} (hab : a ≤ b) :
    (NatInterval.icc a b hab).1.max' (NatInterval.icc a b hab).nonempty = b := by
  apply le_antisymm
  · exact (Finset.max'_le_iff _ _).mpr fun x hx ↦ ((NatInterval.mem_icc_iff hab).mp hx).2
  · exact Finset.le_max' _ _ ((NatInterval.mem_icc_iff hab).mpr ⟨hab, le_rfl⟩)

/-- Every `NatInterval` equals `NatInterval.icc` of its minimum and maximum elements. -/
lemma NatInterval.eq_icc_min_max (s : NatInterval) :
    s = NatInterval.icc (s.1.min' s.nonempty) (s.1.max' s.nonempty)
      (Finset.min'_le _ _ (s.1.max'_mem s.nonempty)) := by
  rcases s with ⟨s, a, b, hab, rfl⟩
  apply NatInterval.ext
  intro x
  simp only [icc_val]
  rw [show (Finset.Icc a b).min' _ = a from NatInterval.min'_icc hab,
    show (Finset.Icc a b).max' _ = b from NatInterval.max'_icc hab]

/-- Every `NatInterval` defines a `IsFiniteClosedInterval` in `ℕ`. -/
lemma NatInterval.isFiniteClosedInterval (s : NatInterval) :
    IsFiniteClosedInterval (s.1 : Set ℕ) := by
  rcases s.2 with ⟨a, b, hab, hs⟩
  refine ⟨a, b, hab, ?_, s.1.finite_toSet⟩
  rw [hs, Finset.coe_Icc]

end NonemptyFinsetAndIntervals

section ForwardOrbitPreliminaries

/-- A point has a finite forward orbit under `φ` if and only if it belongs to
`Dynamics.singlePreperiodicSet φ`. -/
lemma forwardOrbit_finite_iff_mem_singlePreperiodicSet {I : Type*} (φ : I → I) (a : I) :
    (forwardOrbit φ a).Finite ↔ a ∈ singlePreperiodicSet φ := by
  rw [forwardOrbit_def, mem_singlePreperiodicSet_iff_finite_range]

/-- A point has an infinite forward orbit under `φ` if and only if it does not belong to
`Dynamics.singlePreperiodicSet φ`. -/
lemma forwardOrbit_infinite_iff_notMem_singlePreperiodicSet {I : Type*} (φ : I → I) (a : I) :
    (forwardOrbit φ a).Infinite ↔ a ∉ singlePreperiodicSet φ := by
  rw [Set.Infinite, forwardOrbit_finite_iff_mem_singlePreperiodicSet]

/-- The forward orbit of `a` under `φ` is infinite if and only if the iterate sequence
`n ↦ (φ^[n]) a` is injective. -/
theorem forwardOrbit_infinite_iff_injective {I : Type*} (φ : I → I) (a : I) :
    (forwardOrbit φ a).Infinite ↔ Function.Injective (fun n : ℕ ↦ (φ^[n]) a) := by
  rw [forwardOrbit_infinite_iff_notMem_singlePreperiodicSet, mem_singlePreperiodicSet_iff]
  constructor
  · intro hnot m n hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnot ⟨m, n, hlt, hmn⟩
    · exact hnot ⟨n, m, hgt, hmn.symm⟩
  · rintro hinj ⟨m, n, hmn, heq⟩
    exact hmn.ne (hinj heq)

/-- The forward orbit of `a` under `φ` is finite if and only if two distinct iterates `(φ^[m]) a`
and `(φ^[n]) a` coincide with `m < n`. -/
theorem forwardOrbit_finite_iff_exists_lt_iterate_eq {I : Type*} (φ : I → I) (a : I) :
    (forwardOrbit φ a).Finite ↔ ∃ m n : ℕ, m < n ∧ (φ^[m]) a = (φ^[n]) a := by
  rw [forwardOrbit_finite_iff_mem_singlePreperiodicSet, mem_singlePreperiodicSet_iff]

/-- The forward orbit of `a` under `φ` is finite if and only if the iterate sequence
`n ↦ (φ^[n]) a` is eventually periodic. -/
theorem forwardOrbit_finite_iff_eventuallyPeriodic {I : Type*} (φ : I → I) (a : I) :
    (forwardOrbit φ a).Finite ↔
      ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, (φ^[n + p]) a = (φ^[n]) a := by
  rw [forwardOrbit_finite_iff_mem_singlePreperiodicSet,
    mem_singlePreperiodicSet_iff_exists_pos_add]
  constructor
  · rintro ⟨N, p, hp, hper⟩
    refine ⟨N, p, hp, fun n hn ↦ ?_⟩
    have h1 : n + p = (n - N) + (p + N) := by omega
    have h2 : n = (n - N) + N := by omega
    calc (φ^[n + p]) a
        = (φ^[(n - N) + (p + N)]) a := by rw [h1]
      _ = (φ^[n - N]) ((φ^[p + N]) a) := Function.iterate_add_apply φ _ _ a
      _ = (φ^[n - N]) ((φ^[N]) a) := by rw [hper]
      _ = (φ^[(n - N) + N]) a := (Function.iterate_add_apply φ _ _ a).symm
      _ = (φ^[n]) a := by rw [← h2]
  · rintro ⟨N, p, hp, hper⟩
    refine ⟨N, p, hp, ?_⟩
    rw [add_comm]
    exact hper N le_rfl

/-- If the forward orbit of `a` under `φ` is infinite, then there exists an equivalence
`α : ℕ ≃ forwardOrbit φ a` satisfying `(α n).1 = (φ^[n]) a` and intertwining `Nat.succ` with `φ`. -/
theorem forwardOrbit_conj_succ_of_infinite {I : Type*} {φ : I → I} {a : I}
    (hinf : (forwardOrbit φ a).Infinite) :
    ∃ α : ℕ ≃ forwardOrbit φ a,
      (∀ n : ℕ, (α n).1 = (φ^[n]) a) ∧ ∀ n : ℕ, φ (α n).1 = (α (n + 1)).1 := by
  have hinj : Function.Injective (fun n : ℕ ↦ (φ^[n]) a) :=
    (forwardOrbit_infinite_iff_injective φ a).mp hinf
  let f : ℕ → forwardOrbit φ a := fun n ↦ ⟨(φ^[n]) a, iterate_mem_forwardOrbit φ a n⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun m n hmn ↦ hinj (congrArg Subtype.val hmn), fun ⟨y, hy⟩ ↦ ?_⟩
    rcases mem_forwardOrbit_iff.mp hy with ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  refine ⟨Equiv.ofBijective f hf_bij, fun n ↦ rfl, fun n ↦ ?_⟩
  exact (Function.iterate_succ_apply' φ n a).symm

/-- If the forward orbit of `a` under `φ` is finite, then it decomposes as a disjoint union of an
initial segment of length `u` (on which `φ` acts as successor) and a cycle of length `v > 0`
(on which `φ` acts as cyclic shift). -/
theorem forwardOrbit_conj_tail_cycle_of_finite {I : Type*} {φ : I → I} {a : I}
    (hfin : (forwardOrbit φ a).Finite) :
    ∃ u v : ℕ, 0 < v ∧
      Set.BijOn (fun n : ℕ ↦ (φ^[n]) a) (Set.Ico 0 (u + v)) (forwardOrbit φ a) ∧
      Disjoint ((fun n ↦ (φ^[n]) a) '' Set.Ico 0 u)
        ((fun n ↦ (φ^[n]) a) '' Set.Ico u (u + v)) ∧
      ((fun n ↦ (φ^[n]) a) '' Set.Ico 0 u ∪
        (fun n ↦ (φ^[n]) a) '' Set.Ico u (u + v) = forwardOrbit φ a) ∧
      (∀ n ∈ Set.Ico 0 u, φ ((φ^[n]) a) = (φ^[n + 1]) a) ∧
      Set.BijOn (fun n : ℕ ↦ n + 1) (Set.Ico 0 u) (Set.Ico 1 (u + 1)) ∧
      (∀ n ∈ Set.Ico u (u + v),
        φ ((φ^[n]) a) = (φ^[if n + 1 = u + v then u else n + 1]) a) := by
  classical
  have hex : ∃ n : ℕ, ∃ m < n, (φ^[m]) a = (φ^[n]) a := by
    obtain ⟨m, n, hmn, heq⟩ := (forwardOrbit_finite_iff_exists_lt_iterate_eq φ a).mp hfin
    exact ⟨n, m, hmn, heq⟩
  let N : ℕ := Nat.find hex
  obtain ⟨u, hu_lt, hu_eq⟩ := Nat.find_spec hex
  have hmin : ∀ k < N, ¬ ∃ m < k, (φ^[m]) a = (φ^[k]) a := fun k hk ↦ Nat.find_min hex hk
  let v : ℕ := N - u
  have hv_pos : 0 < v := Nat.sub_pos_of_lt hu_lt
  have huv_eq : u + v = N := Nat.add_sub_cancel' hu_lt.le
  have hper : (φ^[u + v]) a = (φ^[u]) a := by rw [huv_eq, hu_eq]
  have hred : ∀ k : ℕ, ∃ r < u + v, (φ^[k]) a = (φ^[r]) a := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hlt : k < u + v
      · exact ⟨k, hlt, rfl⟩
      · push Not at hlt
        have hk_eq : k = (k - (u + v)) + (u + v) := (Nat.sub_add_cancel hlt).symm
        have hkv_eq : (k - (u + v)) + u = k - v := by omega
        have hstep : (φ^[k]) a = (φ^[k - v]) a := by
          calc (φ^[k]) a = (φ^[(k - (u + v)) + (u + v)]) a := by rw [← hk_eq]
            _ = (φ^[k - (u + v)]) ((φ^[u + v]) a) := Function.iterate_add_apply φ _ _ a
            _ = (φ^[k - (u + v)]) ((φ^[u]) a) := by rw [hper]
            _ = (φ^[(k - (u + v)) + u]) a := (Function.iterate_add_apply φ _ _ a).symm
            _ = (φ^[k - v]) a := by rw [hkv_eq]
        obtain ⟨r, hr, hreq⟩ := ih (k - v) (by omega)
        exact ⟨r, hr, hstep.trans hreq⟩
  have hbij : Set.BijOn (fun n : ℕ ↦ (φ^[n]) a) (Set.Ico 0 (u + v)) (forwardOrbit φ a) := by
    refine ⟨fun n _ ↦ iterate_mem_forwardOrbit φ a n, fun m hm n hn hmn ↦ ?_, fun y hy ↦ ?_⟩
    · simp only [Set.mem_Ico] at hm hn
      rw [huv_eq] at hm hn
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact (hmin n hn.2 ⟨m, hlt, hmn⟩).elim
      · rfl
      · exact (hmin m hm.2 ⟨n, hgt, hmn.symm⟩).elim
    · rcases mem_forwardOrbit_iff.mp hy with ⟨k, rfl⟩
      obtain ⟨r, hr, hreq⟩ := hred k
      exact ⟨r, ⟨Nat.zero_le r, hr⟩, hreq.symm⟩
  refine ⟨u, v, hv_pos, hbij, ?_, ?_, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr ?_
    rintro x ⟨m, hm, rfl⟩ ⟨n, hn, hmn⟩
    simp only [Set.mem_Ico] at hm hn
    have hm' : m ∈ Set.Ico 0 (u + v) := ⟨hm.1, lt_of_lt_of_le hm.2 (Nat.le_add_right u v)⟩
    have hn' : n ∈ Set.Ico 0 (u + v) := ⟨Nat.zero_le n, hn.2⟩
    have heq : m = n := hbij.injOn hm' hn' hmn.symm
    omega
  · rw [← Set.image_union, Set.Ico_union_Ico_eq_Ico (Nat.zero_le u) (Nat.le_add_right u v),
      hbij.image_eq]
  · intro n _
    exact (Function.iterate_succ_apply' φ n a).symm
  · refine ⟨fun n hn ↦ ?_, fun m _ n _ hmn ↦ by dsimp only at hmn; omega, fun y hy ↦ ?_⟩
    · simp only [Set.mem_Ico] at hn ⊢
      omega
    · simp only [Set.mem_Ico] at hy
      exact ⟨y - 1, by simp only [Set.mem_Ico]; omega, by dsimp only; omega⟩
  · intro n hn
    by_cases hlast : n + 1 = u + v
    · simp only [hlast, ↓reduceIte]
      rw [← Function.iterate_succ_apply' φ n a, Nat.succ_eq_add_one, hlast, hper]
    · simp only [hlast, ↓reduceIte]
      exact (Function.iterate_succ_apply' φ n a).symm

/-- If the forward orbit of `a` under `φ` is infinite, then `φ` restricts to a bijection from
`forwardOrbit φ a` onto `forwardOrbit φ a \ {a}`. -/
theorem bijOn_forwardOrbit_sdiff_self_of_infinite {I : Type*} {φ : I → I} {a : I}
    (hinf : (forwardOrbit φ a).Infinite) :
    Set.BijOn φ (forwardOrbit φ a) (forwardOrbit φ a \ {a}) := by
  have hinj : Function.Injective (fun n : ℕ ↦ (φ^[n]) a) :=
    (forwardOrbit_infinite_iff_injective φ a).mp hinf
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases mem_forwardOrbit_iff.mp hx with ⟨n, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← Function.iterate_succ_apply' φ n a]
      exact iterate_mem_forwardOrbit φ a (n + 1)
    · intro heq
      rw [Set.mem_singleton_iff] at heq
      have h0 : (φ^[n + 1]) a = (φ^[0]) a := by
        simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using heq
      exact Nat.succ_ne_zero n (hinj h0)
  · intro x hx y hy hxy
    rcases mem_forwardOrbit_iff.mp hx with ⟨m, rfl⟩
    rcases mem_forwardOrbit_iff.mp hy with ⟨n, rfl⟩
    have heq : (φ^[m + 1]) a = (φ^[n + 1]) a := by
      simpa only [Function.iterate_succ_apply'] using hxy
    have hmn_eq : m = n := Nat.succ.inj (hinj heq)
    rw [hmn_eq]
  · rintro y ⟨hy, hya⟩
    rcases mem_forwardOrbit_iff.mp hy with ⟨n, rfl⟩
    cases n with
    | zero => exact (hya rfl).elim
    | succ k =>
      exact ⟨(φ^[k]) a, iterate_mem_forwardOrbit φ a k,
        (Function.iterate_succ_apply' φ k a).symm⟩

private lemma iterate_sub_add_of_iterate_eq {I : Type*} {φ : I → I} {a b : I} {u v k : ℕ}
    (huv : (φ^[v]) b = (φ^[u]) a) (huk : u ≤ k) :
    (φ^[k - u + v]) b = (φ^[k]) a := by
  calc (φ^[k - u + v]) b
      = (φ^[k - u]) ((φ^[v]) b) := Function.iterate_add_apply φ _ _ b
    _ = (φ^[k - u]) ((φ^[u]) a) := by rw [huv]
    _ = (φ^[(k - u) + u]) a := (Function.iterate_add_apply φ _ _ a).symm
    _ = (φ^[k]) a := by rw [Nat.sub_add_cancel huk]

/-- An infinite forward orbit and a finite forward orbit under `φ` are disjoint. -/
theorem disjoint_forwardOrbit_of_infinite_of_finite {I : Type*} {φ : I → I} {a b : I}
    (ha : (forwardOrbit φ a).Infinite) (hb : (forwardOrbit φ b).Finite) :
    Disjoint (forwardOrbit φ a) (forwardOrbit φ b) := by
  refine Set.disjoint_left.mpr ?_
  intro x hxa hxb
  rcases mem_forwardOrbit_iff.mp hxa with ⟨u, rfl⟩
  rcases mem_forwardOrbit_iff.mp hxb with ⟨v, hv⟩
  have hsub : forwardOrbit φ a ⊆
      ((fun k : ℕ ↦ (φ^[k]) a) '' Set.Iio u) ∪ forwardOrbit φ b := by
    intro y hy
    rcases mem_forwardOrbit_iff.mp hy with ⟨k, rfl⟩
    by_cases hku : k < u
    · exact Or.inl ⟨k, hku, rfl⟩
    · exact Or.inr (mem_forwardOrbit_iff.mpr
        ⟨k - u + v, iterate_sub_add_of_iterate_eq hv (Nat.le_of_not_lt hku)⟩)
  have hfin_rhs : (((fun k : ℕ ↦ (φ^[k]) a) '' Set.Iio u) ∪ forwardOrbit φ b).Finite :=
    ((Set.finite_Iio u).image _).union hb
  exact ha (hfin_rhs.subset hsub)

/-- A cofinite forward orbit and an infinite forward orbit under `φ` have nonempty intersection. -/
theorem forwardOrbit_inter_nonempty_of_cofinite_of_infinite {I : Type*} {φ : I → I} {a b : I}
    (ha : (forwardOrbit φ a)ᶜ.Finite) (hb : (forwardOrbit φ b).Infinite) :
    (forwardOrbit φ a ∩ forwardOrbit φ b).Nonempty := by
  by_contra hne
  have hsub : forwardOrbit φ b ⊆ (forwardOrbit φ a)ᶜ := by
    intro x hx hxa
    exact hne ⟨x, hxa, hx⟩
  exact hb (ha.subset hsub)

/-- On an infinite type `I`, if `forwardOrbit φ a` is cofinite, then it intersects
`forwardOrbit φ b` if and only if `forwardOrbit φ b` is infinite. -/
theorem forwardOrbit_inter_nonempty_iff_infinite_of_cofinite {I : Type*} [Infinite I]
    {φ : I → I} {a b : I} (ha : (forwardOrbit φ a)ᶜ.Finite) :
    (forwardOrbit φ a ∩ forwardOrbit φ b).Nonempty ↔ (forwardOrbit φ b).Infinite := by
  constructor
  · intro hne
    by_contra hbfin
    rw [Set.not_infinite] at hbfin
    have hainf : (forwardOrbit φ a).Infinite := by
      intro hafin
      have huniv : (Set.univ : Set I).Finite := by
        rw [← Set.union_compl_self (forwardOrbit φ a)]
        exact hafin.union ha
      exact Set.infinite_univ huniv
    have hdisj := disjoint_forwardOrbit_of_infinite_of_finite hainf hbfin
    exact (Set.not_disjoint_iff_nonempty_inter.mpr hne) hdisj
  · exact forwardOrbit_inter_nonempty_of_cofinite_of_infinite ha

/-- If `forwardOrbit φ a` is cofinite and `forwardOrbit φ b` is infinite, then their intersection
`forwardOrbit φ a ∩ forwardOrbit φ b` is cofinite. -/
theorem forwardOrbit_inter_cofinite_of_cofinite_of_infinite {I : Type*} {φ : I → I} {a b : I}
    (ha : (forwardOrbit φ a)ᶜ.Finite) (hb : (forwardOrbit φ b).Infinite) :
    (forwardOrbit φ a ∩ forwardOrbit φ b)ᶜ.Finite := by
  obtain ⟨x, hxa, hxb⟩ := forwardOrbit_inter_nonempty_of_cofinite_of_infinite ha hb
  rcases mem_forwardOrbit_iff.mp hxa with ⟨u, rfl⟩
  rcases mem_forwardOrbit_iff.mp hxb with ⟨v, hv⟩
  have hsub : (forwardOrbit φ a ∩ forwardOrbit φ b)ᶜ ⊆
      (forwardOrbit φ a)ᶜ ∪ ((fun k : ℕ ↦ (φ^[k]) a) '' Set.Iio u) := by
    intro y hy
    by_cases hya : y ∈ forwardOrbit φ a
    · refine Or.inr ?_
      rcases mem_forwardOrbit_iff.mp hya with ⟨k, rfl⟩
      by_cases hku : k < u
      · exact ⟨k, hku, rfl⟩
      · exfalso
        exact hy ⟨iterate_mem_forwardOrbit φ a k, mem_forwardOrbit_iff.mpr
          ⟨k - u + v, iterate_sub_add_of_iterate_eq hv (Nat.le_of_not_lt hku)⟩⟩
    · exact Or.inl hya
  exact (ha.union ((Set.finite_Iio u).image _)).subset hsub

/-- If `forwardOrbit φ a` is cofinite and `forwardOrbit φ b` is infinite, then `forwardOrbit φ b`
is cofinite. -/
theorem forwardOrbit_cofinite_of_cofinite_of_infinite {I : Type*} {φ : I → I} {a b : I}
    (ha : (forwardOrbit φ a)ᶜ.Finite) (hb : (forwardOrbit φ b).Infinite) :
    (forwardOrbit φ b)ᶜ.Finite :=
  (forwardOrbit_inter_cofinite_of_cofinite_of_infinite ha hb).subset
    (Set.compl_subset_compl.mpr Set.inter_subset_right)

/-- If the forward orbit of `a` under `φ` is all of `Set.univ`, then the forward orbit of every
`b : I` under `φ` is cofinite. -/
theorem forall_forwardOrbit_cofinite_of_forwardOrbit_eq_univ {I : Type*} {φ : I → I} {a : I}
    (ha : forwardOrbit φ a = Set.univ) (b : I) : (forwardOrbit φ b)ᶜ.Finite := by
  have hb : b ∈ forwardOrbit φ a := ha ▸ Set.mem_univ b
  rcases mem_forwardOrbit_iff.mp hb with ⟨k, hk⟩
  have hsub : (forwardOrbit φ b)ᶜ ⊆ (fun i : ℕ ↦ (φ^[i]) a) '' Set.Iio k := by
    intro x hx
    have hxa : x ∈ forwardOrbit φ a := ha ▸ Set.mem_univ x
    rcases mem_forwardOrbit_iff.mp hxa with ⟨j, rfl⟩
    by_cases hjk : j < k
    · exact ⟨j, hjk, rfl⟩
    · exfalso
      exact hx (mem_forwardOrbit_iff.mpr
        ⟨j - k, by simpa only [Nat.add_zero] using
          iterate_sub_add_of_iterate_eq (v := 0) hk.symm (Nat.le_of_not_lt hjk)⟩)
  exact ((Set.finite_Iio k).image _).subset hsub

/-- The shift map on `Option ℕ` sending `some n ↦ some (n + 1)` and `none ↦ some 1`. -/
def optionNatShift : Option ℕ → Option ℕ
  | some n => some (n + 1)
  | none => some 1

/-- Definitional unfolding of `optionNatShift`. -/
lemma optionNatShift_def (x : Option ℕ) :
    optionNatShift x = match x with | some n => some (n + 1) | none => some 1 :=
  rfl

/-- Evaluation of `optionNatShift` on `some n`. -/
@[simp, grind =]
lemma optionNatShift_some (n : ℕ) : optionNatShift (some n) = some (n + 1) :=
  rfl

/-- Evaluation of `optionNatShift` on `none`. -/
@[simp, grind =]
lemma optionNatShift_none : optionNatShift none = some 1 :=
  rfl

private lemma optionNatShift_iterate_some (m k : ℕ) :
    (optionNatShift^[k]) (some m) = some (m + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, optionNatShift_some, add_assoc]

/-- Every forward orbit under `optionNatShift` is cofinite. -/
theorem forall_forwardOrbit_cofinite_optionNatShift (a : Option ℕ) :
    (forwardOrbit optionNatShift a)ᶜ.Finite := by
  cases a with
  | none =>
    have hsub : (forwardOrbit optionNatShift none)ᶜ ⊆ ({some 0} : Set (Option ℕ)) := by
      intro x hx
      cases x with
      | none => exact (hx (mem_forwardOrbit_self optionNatShift none)).elim
      | some n =>
        cases n with
        | zero => exact Set.mem_singleton (some 0)
        | succ k =>
          exfalso
          apply hx
          refine mem_forwardOrbit_iff.mpr ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply, optionNatShift_none, optionNatShift_iterate_some]
          simp [add_comm]
    exact (Set.finite_singleton (some 0)).subset hsub
  | some m =>
    have hsub : (forwardOrbit optionNatShift (some m))ᶜ ⊆
        insert none (some '' Set.Iio m) := by
      intro x hx
      cases x with
      | none => exact Set.mem_insert none _
      | some n =>
        by_cases hnm : n < m
        · exact Set.mem_insert_of_mem _ ⟨n, hnm, rfl⟩
        · exfalso
          apply hx
          refine mem_forwardOrbit_iff.mpr ⟨n - m, ?_⟩
          rw [optionNatShift_iterate_some, Nat.add_sub_cancel' (Nat.le_of_not_lt hnm)]
    exact (((Set.finite_Iio m).image some).insert none).subset hsub

/-- No forward orbit under `optionNatShift` equals `Set.univ`. -/
theorem forall_forwardOrbit_ne_univ_optionNatShift (a : Option ℕ) :
    forwardOrbit optionNatShift a ≠ Set.univ := by
  cases a with
  | none =>
    intro huniv
    have h0 : some 0 ∈ forwardOrbit optionNatShift none := huniv ▸ Set.mem_univ (some 0)
    rcases mem_forwardOrbit_iff.mp h0 with ⟨k, hk⟩
    cases k with
    | zero => simp at hk
    | succ j =>
      rw [Function.iterate_succ_apply, optionNatShift_none, optionNatShift_iterate_some] at hk
      simp at hk
  | some m =>
    intro huniv
    have hnone : none ∈ forwardOrbit optionNatShift (some m) := huniv ▸ Set.mem_univ none
    rcases mem_forwardOrbit_iff.mp hnone with ⟨k, hk⟩
    rw [optionNatShift_iterate_some] at hk
    simp at hk

end ForwardOrbitPreliminaries

end Papers.arxiv_2210_11412
