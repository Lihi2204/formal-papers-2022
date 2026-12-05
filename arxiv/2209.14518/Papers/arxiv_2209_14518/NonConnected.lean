module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elhamdadi, Tushar Gona, Hitakshi
   Lahrani, "Topologies, Posets and Finite Quandles", arXiv:2209.14518,
   https://arxiv.org/abs/2209.14518. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14518.Defs
public import PaperLib.Algebra.Quandle.Composition

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.EquivFin

/-!
# Topologies and Posets on Non-Connected Finite Quandles

This module formalizes Section 4 (general finite quandle and orbit decomposition results) and the
abstract main equivalence of Mohamed Elhamdadi, Tushar Gona, and Hitakshi Lahrani, "Topologies,
Posets and Finite Quandles" (`arXiv:2209.14518`), under standard Lean axioms:

1. **Left-continuous finite quandles**:
   `eq_of_le_of_isLeftContinuousPoset`, `qLeftMul_eq_of_le_of_isLeftTopological`,
   `qLeftMul_eq_of_specializes_of_isLeftTopological`,
   `qLeftMul_const_on_chain_of_isLeftContinuousPoset`,
   `qLeftMul_const_on_chain_of_isLeftTopological`.
2. **Orbit preservation, connected, and Latin finite quandles**:
   `not_lt_of_mem_innerAutSubgroup`, `not_lt_in_same_orbit`, `eq_of_le_of_orbitRel`,
   `not_lt_in_same_orbit_of_isRightTopological`, `eq_of_le_of_orbitRel_of_isRightTopological`,
   `discreteTopology_of_finite_isConnected_isRightTopological`,
   `discreteTopology_of_finite_isLatin_isRightTopological`,
   `discreteTopology_dihedral_of_odd_isRightTopological`.
3. **Orbit decomposition `Q = X₁ ⊔ {a}`**:
   `topSingletonPoset`, `botSingletonPoset`, `isRightContinuousPoset_topSingletonPoset`,
   `isRightContinuousPoset_botSingletonPoset`, `eq_topSingletonPoset_of_lt`,
   `eq_botSingletonPoset_of_lt`, `eq_top_or_bot_of_twoOrbit_singleton`,
   `topologicalSpace_eq_upperSet_top_or_bot_of_twoOrbit_singleton`,
   `isEmpty_orderIso_top_bot_singletonPoset`, `isEmpty_homeomorph_upperSet_top_bot_singleton`.
4. **Bipartite, `n`-partite, and complete `n`-partite posets**:
   `isIndepSet_comparabilityGraph_of_orbit`, `isBipartiteWith_digraphOfPartialOrder_of_two_orbits`,
   `isBipartiteWith_comparabilityGraph_of_two_orbits`, `comparabilityGraphOrbitColoring`,
   `colorable_comparabilityGraph_of_card_orbits_le`, `bipartiteOrbitPoset`,
   `isRightContinuousPoset_bipartiteOrbitPoset`,
   `isRightContinuousPoset_and_completeBipartite_of_two_orbits`, `orbitPullbackPoset`,
   `isRightContinuousPoset_orbitPullbackPoset`, `comparabilityGraphOrbitPullbackIso`,
   `exists_completeMultipartite_isRightContinuousPoset`,
   `exists_nontrivial_isRightContinuousPoset_iff`, `exists_nondiscrete_t0_rightTopological_iff`,
   `exists_nondiscrete_t0_rightTopological_iff_not_isConnected`.

## Source correspondence

`main.tex` (`\label{Main}` and Abstract):
- Theorem 4.1 (`\label{left}`) & Corollary 4.2: `qLeftMul_eq_of_le_of_isLeftTopological`,
  `qLeftMul_const_on_chain_of_isLeftTopological`.
- Theorem 4.4 (`\label{noT0}`) & Corollary 4.5 (`\label{noodd}`):
  `discreteTopology_of_finite_isConnected_isRightTopological`,
  `discreteTopology_of_finite_isLatin_isRightTopological`,
  `discreteTopology_dihedral_of_odd_isRightTopological`.
- Proposition 4.6 (`\label{Prop}`): `topSingletonPoset`, `botSingletonPoset`,
  `eq_top_or_bot_of_twoOrbit_singleton`,
  `topologicalSpace_eq_upperSet_top_or_bot_of_twoOrbit_singleton`,
  `isEmpty_homeomorph_upperSet_top_bot_singleton`.
- Proposition 4.7 (`\label{Bipar}`): `isBipartiteWith_digraphOfPartialOrder_of_two_orbits`,
  `isBipartiteWith_comparabilityGraph_of_two_orbits`.
- Proposition 4.8 (`\label{biComp}`):
  `isRightContinuousPoset_bipartiteOrbitPoset_of_orbits`,
  `isCompleteBipartiteWith_digraphOfPartialOrder_bipartiteOrbitPoset`,
  `isRightContinuousPoset_and_completeBipartite_of_two_orbits`.
- Remark 4.9 & Abstract: `exists_completeMultipartite_isRightContinuousPoset`,
  `exists_nondiscrete_t0_rightTopological_iff`,
  `exists_nondiscrete_t0_rightTopological_iff_not_isConnected`.

## Formalization notes

Proposition 4.6 (`\label{Prop}`) asserts a unique nontrivial right-continuous `T₀` topology
`x < a` (`x ∈ X₁`) on `X = X₁ ⊔ {a}`; in fact the dual `a < x` (`botSingletonPoset a`) is also
right-continuous, distinct, and non-homeomorphic whenever `|X₁| ≥ 2`
(`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2209_14518

open scoped Quandles

/-! ### 1. Left-Continuous Finite Quandles (Theorem 4.1 & Corollary 4.2) -/

section LeftContinuous

/-- In a finite left-continuous rack or quandle, if `x ≤ y` then `qLeftMul z x = qLeftMul z y`
for every `z : Q`. -/
theorem eq_of_le_of_isLeftContinuousPoset {Q : Type*} [Rack Q] [Finite Q] [PartialOrder Q]
    [IsLeftContinuousPoset Q] {x y : Q} (hxy : x ≤ y) (z : Q) :
    qLeftMul z x = qLeftMul z y := by
  by_contra hne
  have hz : qMul z x < qMul z y :=
    lt_of_le_of_ne (IsLeftContinuousPoset.monotone_qLeftMul z hxy) hne
  let step : {a : Q // qMul a x < qMul a y} → {a : Q // qMul a x < qMul a y} := fun ⟨a, ha⟩ ↦ by
    let a' := Classical.choose (qRightMul_surjective x (qMul a y))
    have ha'x : qMul a' x = qMul a y := Classical.choose_spec (qRightMul_surjective x (qMul a y))
    have hne_a : a ≠ a' := fun heq ↦ ne_of_lt ha (by rw [← heq] at ha'x; exact ha'x)
    have hle' : qMul a' x ≤ qMul a' y := IsLeftContinuousPoset.monotone_qLeftMul a' hxy
    refine ⟨a', lt_of_le_of_ne hle' fun heq ↦ hne_a (qRightMul_injective y ?_)⟩
    exact ha'x.symm.trans heq
  let seq : ℕ → {a : Q // qMul a x < qMul a y} := fun n ↦ step^[n] ⟨z, hz⟩
  have hstep : ∀ n : ℕ, qMul (seq (n + 1)).1 x = qMul (seq n).1 y := fun n ↦ by
    rw [show seq (n + 1) = step (seq n) from Function.iterate_succ_apply' step n ⟨z, hz⟩]
    exact Classical.choose_spec (qRightMul_surjective x (qMul (seq n).1 y))
  have hinc : StrictMono (fun n : ℕ ↦ qMul (seq n).1 x) :=
    strictMono_nat_of_lt_succ fun n ↦ by simpa only [hstep n] using (seq n).2
  exact not_injective_infinite_finite (fun n ↦ qMul (seq n).1 x) hinc.injective

/-- Right-multiplicative form of `eq_of_le_of_isLeftContinuousPoset`. -/
theorem qMul_eq_of_le_of_isLeftContinuousPoset {Q : Type*} [Rack Q] [Finite Q] [PartialOrder Q]
    [IsLeftContinuousPoset Q] {x y : Q} (hxy : x ≤ y) (z : Q) :
    qMul z x = qMul z y :=
  eq_of_le_of_isLeftContinuousPoset hxy z

/-- In a finite left-topological `T₀` rack or quandle, if `x ≤ y` in `specializationOrder Q` then
`qLeftMul z x = qLeftMul z y` for every `z : Q`. -/
theorem qLeftMul_eq_of_le_of_isLeftTopological {Q : Type*} [Rack Q] [Finite Q]
    [TopologicalSpace Q] [T0Space Q] [IsLeftTopologicalQuandle Q]
    {x y : Q} (hxy : (@specializationOrder Q _ _).le x y) (z : Q) :
    qLeftMul z x = qLeftMul z y := by
  let _ : PartialOrder Q := specializationOrder Q
  have _ : IsLeftContinuousPoset Q := isLeftTopologicalQuandle_iff_isLeftContinuousPoset.mp ‹_›
  exact eq_of_le_of_isLeftContinuousPoset hxy z

/-- Specialization form: in a finite left-topological `T₀` rack or quandle, if `y ⤳ x` then
`qLeftMul z x = qLeftMul z y`. -/
theorem qLeftMul_eq_of_specializes_of_isLeftTopological {Q : Type*} [Rack Q] [Finite Q]
    [TopologicalSpace Q] [T0Space Q] [IsLeftTopologicalQuandle Q]
    {x y : Q} (hxy : y ⤳ x) (z : Q) :
    qLeftMul z x = qLeftMul z y :=
  qLeftMul_eq_of_le_of_isLeftTopological hxy z

/-- In a finite left-continuous rack or quandle, every `qLeftMul z` is constant on any chain `C`. -/
theorem qLeftMul_const_on_chain_of_isLeftContinuousPoset {Q : Type*} [Rack Q] [Finite Q]
    [PartialOrder Q] [IsLeftContinuousPoset Q] {C : Set Q} (hC : IsChain (· ≤ ·) C)
    (z : Q) {x y : Q} (hx : x ∈ C) (hy : y ∈ C) :
    qLeftMul z x = qLeftMul z y :=
  (hC.total hx hy).elim (fun h ↦ eq_of_le_of_isLeftContinuousPoset h z)
    fun h ↦ (eq_of_le_of_isLeftContinuousPoset h z).symm

/-- In a finite left-topological `T₀` rack or quandle, every `qLeftMul z` is constant on any chain
`C` of `specializationOrder Q`. -/
theorem qLeftMul_const_on_chain_of_isLeftTopological {Q : Type*} [Rack Q] [Finite Q]
    [TopologicalSpace Q] [T0Space Q] [IsLeftTopologicalQuandle Q]
    {C : Set Q} (hC : IsChain (@specializationOrder Q _ _).le C) (z : Q)
    {x y : Q} (hx : x ∈ C) (hy : y ∈ C) :
    qLeftMul z x = qLeftMul z y := by
  let _ : PartialOrder Q := specializationOrder Q
  have _ : IsLeftContinuousPoset Q := isLeftTopologicalQuandle_iff_isLeftContinuousPoset.mp ‹_›
  exact qLeftMul_const_on_chain_of_isLeftContinuousPoset hC z hx hy

end LeftContinuous

/-! ### 2. Orbit Preservation, Connected, and Latin Finite Quandles (Thm 4.4 & Cor 4.5) -/

section OrbitPreservationAndConnected

/-- No inner automorphism of a finite right-continuous rack can strictly increase an element. -/
theorem not_lt_of_mem_innerAutSubgroup {Q : Type*} [Rack Q] [Finite Q] [PartialOrder Q]
    [IsRightContinuousPoset Q] {φ : Q ≃◃ Q} (hφ : φ ∈ Rack.innerAutSubgroup Q) (x : Q) :
    ¬ x < φ x := by
  intro hlt
  have _ : Finite (Q ≃◃ Q) := Finite.of_injective _ (ShelfEquiv.toPermHom_injective Q)
  have hmono : StrictMono (φ : Q → Q) := strictMono_innerAutSubgroup_of_finite hφ
  have hpow : ∀ k : ℕ, x < (φ ^ (k + 1)) x := fun k ↦ by
    induction k with
    | zero => simpa only [zero_add, pow_one] using hlt
    | succ k ih =>
      have hsucc : φ x < φ ((φ ^ (k + 1)) x) := hmono ih
      exact hlt.trans (by simpa only [pow_succ', ShelfEquiv.mul_apply] using hsucc)
  have hm := hpow (orderOf φ - 1)
  rw [Nat.sub_add_cancel (orderOf_pos φ), pow_orderOf_eq_one, ShelfEquiv.one_apply] at hm
  exact lt_irrefl x hm

/-- Key orbit-preservation lemma: in a finite right-continuous rack, elements in the same
`Inn(Q)`-orbit cannot be strictly comparable (`¬ (x < y)`). -/
theorem not_lt_in_same_orbit {Q : Type*} [Rack Q] [Finite Q] [PartialOrder Q]
    [IsRightContinuousPoset Q] {x y : Q}
    (horb : MulAction.orbitRel (Rack.innerAutSubgroup Q) Q x y) : ¬ x < y := by
  obtain ⟨⟨φ, hφ⟩, hxy⟩ := orbitRel_innerAutSubgroup_iff.mp (Setoid.symm' _ horb)
  rw [← hxy]
  exact not_lt_of_mem_innerAutSubgroup hφ x

/-- In a finite right-continuous rack, `x ≤ y` within the same `Inn(Q)`-orbit forces `x = y`. -/
theorem eq_of_le_of_orbitRel {Q : Type*} [Rack Q] [Finite Q] [PartialOrder Q]
    [IsRightContinuousPoset Q] {x y : Q} (hxy : x ≤ y)
    (horb : MulAction.orbitRel (Rack.innerAutSubgroup Q) Q x y) : x = y :=
  (eq_or_lt_of_le hxy).resolve_right (not_lt_in_same_orbit horb)

/-- Topological form of `not_lt_in_same_orbit` for `specializationOrder Q`. -/
theorem not_lt_in_same_orbit_of_isRightTopological {Q : Type*} [Rack Q] [Finite Q]
    [TopologicalSpace Q] [T0Space Q] [IsRightTopologicalQuandle Q] {x y : Q}
    (horb : MulAction.orbitRel (Rack.innerAutSubgroup Q) Q x y) :
    ¬ (@specializationOrder Q _ _).lt x y := by
  let _ : PartialOrder Q := specializationOrder Q
  have _ : IsRightContinuousPoset Q := isRightTopologicalQuandle_iff_isRightContinuousPoset.mp ‹_›
  exact not_lt_in_same_orbit horb

/-- Topological form of `eq_of_le_of_orbitRel` for `specializationOrder Q`. -/
theorem eq_of_le_of_orbitRel_of_isRightTopological {Q : Type*} [Rack Q] [Finite Q]
    [TopologicalSpace Q] [T0Space Q] [IsRightTopologicalQuandle Q] {x y : Q}
    (hxy : (@specializationOrder Q _ _).le x y)
    (horb : MulAction.orbitRel (Rack.innerAutSubgroup Q) Q x y) : x = y := by
  let _ : PartialOrder Q := specializationOrder Q
  have _ : IsRightContinuousPoset Q := isRightTopologicalQuandle_iff_isRightContinuousPoset.mp ‹_›
  exact eq_of_le_of_orbitRel hxy horb

/-- Every finite connected right-topological `T₀` rack or quandle carries the discrete
topology. -/
theorem discreteTopology_of_finite_isConnected_isRightTopological {Q : Type*} [Rack Q] [Finite Q]
    [TopologicalSpace Q] [T0Space Q] [IsRightTopologicalQuandle Q] (hc : Rack.IsConnected Q) :
    DiscreteTopology Q := by
  refine (discreteTopology_iff_no_strict_specializationOrder Q).mpr fun x y hxy ↦ ?_
  obtain ⟨⟨φ, hφ⟩, hφx⟩ := (Rack.isConnected_iff.mp hc).2 x y
  exact not_lt_in_same_orbit_of_isRightTopological
    (orbitRel_innerAutSubgroup_iff.mpr ⟨⟨φ⁻¹, Subgroup.inv_mem _ hφ⟩, by
      change φ⁻¹ y = x; rw [← hφx]; exact ShelfEquiv.inv_apply_self φ x⟩) hxy

/-- Contrapositive form: a non-discrete finite connected `T₀` rack or quandle cannot be
right-topological. -/
theorem not_isRightTopological_of_finite_isConnected_nondiscrete {Q : Type*} [Rack Q] [Finite Q]
    [TopologicalSpace Q] [T0Space Q] (hc : Rack.IsConnected Q) (hnd : ¬ DiscreteTopology Q) :
    ¬ IsRightTopologicalQuandle Q :=
  fun _ ↦ hnd (discreteTopology_of_finite_isConnected_isRightTopological hc)

/-- Every finite Latin right-topological `T₀` rack or quandle carries the discrete topology. -/
theorem discreteTopology_of_finite_isLatin_isRightTopological {Q : Type*} [Rack Q] [Finite Q]
    [TopologicalSpace Q] [T0Space Q] [IsRightTopologicalQuandle Q] (hlat : Shelf.IsLatin Q) :
    DiscreteTopology Q := by
  rcases isEmpty_or_nonempty Q with hempty | _
  · exact (discreteTopology_iff_no_strict_specializationOrder Q).mpr fun x ↦ isEmptyElim x
  · exact discreteTopology_of_finite_isConnected_isRightTopological hlat.isConnected

/-- Every right-topological `T₀` topology on an odd dihedral quandle `Quandle.Dihedral n` is
discrete. -/
theorem discreteTopology_dihedral_of_odd_isRightTopological {n : ℕ} (hn : Odd n)
    [TopologicalSpace (Quandle.Dihedral n)] [T0Space (Quandle.Dihedral n)]
    [IsRightTopologicalQuandle (Quandle.Dihedral n)] :
    DiscreteTopology (Quandle.Dihedral n) := by
  let _ : NeZero n := ⟨hn.pos.ne'⟩
  exact discreteTopology_of_finite_isLatin_isRightTopological (Quandle.isLatin_dihedral_of_odd hn)

end OrbitPreservationAndConnected

/-! ### 3. Orbit Decomposition `Q = X₁ ⊔ {a}` (Proposition 4.6, Repaired) -/

section TwoOrbitSingleton

/-- Poset on `Q` placing a distinguished point `a` strictly above all other points (`x < a` for
all `x ≠ a`), while `Q \ {a}` forms an antichain. -/
@[instance_reducible]
def topSingletonPoset {Q : Type*} (a : Q) : PartialOrder Q where
  le x y := x = y ∨ (x ≠ a ∧ y = a)
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨hx, rfl⟩
    · exact hyz
    · rcases hyz with rfl | ⟨ha, _⟩
      · exact Or.inr ⟨hx, rfl⟩
      · exact False.elim (ha rfl)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨hx, rfl⟩
    · rfl
    · rcases hyx with h | ⟨_, ha⟩
      · exact h.symm
      · exact False.elim (hx ha)

/-- Definitional unfolding of `(topSingletonPoset a).le`. -/
theorem topSingletonPoset_le_def {Q : Type*} (a : Q) :
    (topSingletonPoset a).le = fun x y ↦ x = y ∨ (x ≠ a ∧ y = a) := rfl

/-- Order characterization for `topSingletonPoset a`. -/
@[simp] theorem topSingletonPoset_le_iff {Q : Type*} {a x y : Q} :
    (topSingletonPoset a).le x y ↔ x = y ∨ (x ≠ a ∧ y = a) := Iff.rfl

/-- Strict-order characterization for `topSingletonPoset a`: `x < y ↔ x ≠ a ∧ y = a`. -/
@[simp] theorem topSingletonPoset_lt_iff {Q : Type*} {a x y : Q} :
    (topSingletonPoset a).lt x y ↔ x ≠ a ∧ y = a := by
  change (topSingletonPoset a).le x y ∧ ¬ (topSingletonPoset a).le y x ↔ x ≠ a ∧ y = a
  refine ⟨fun ⟨hxy, hyx⟩ ↦ hxy.elim (fun h ↦ False.elim (hyx (Or.inl h.symm))) id,
    fun ⟨hx, hy⟩ ↦ ⟨Or.inr ⟨hx, hy⟩, fun h ↦ h.elim (fun heq ↦ hx (heq ▸ hy)) fun h' ↦ hx h'.2⟩⟩

/-- Dual poset on `Q` placing a distinguished point `a` strictly below all other points (`a < x` for
all `x ≠ a`), while `Q \ {a}` forms an antichain. -/
@[instance_reducible]
def botSingletonPoset {Q : Type*} (a : Q) : PartialOrder Q where
  le x y := x = y ∨ (x = a ∧ y ≠ a)
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨rfl, hy⟩
    · exact hyz
    · rcases hyz with rfl | ⟨ha, hz⟩
      · exact Or.inr ⟨rfl, hy⟩
      · exact False.elim (hy ha)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨rfl, hy⟩
    · rfl
    · rcases hyx with h | ⟨ha, _⟩
      · exact h.symm
      · exact False.elim (hy ha)

/-- Definitional unfolding of `(botSingletonPoset a).le`. -/
theorem botSingletonPoset_le_def {Q : Type*} (a : Q) :
    (botSingletonPoset a).le = fun x y ↦ x = y ∨ (x = a ∧ y ≠ a) := rfl

/-- Order characterization for `botSingletonPoset a`. -/
@[simp] theorem botSingletonPoset_le_iff {Q : Type*} {a x y : Q} :
    (botSingletonPoset a).le x y ↔ x = y ∨ (x = a ∧ y ≠ a) := Iff.rfl

/-- Strict-order characterization for `botSingletonPoset a`: `x < y ↔ x = a ∧ y ≠ a`. -/
@[simp] theorem botSingletonPoset_lt_iff {Q : Type*} {a x y : Q} :
    (botSingletonPoset a).lt x y ↔ x = a ∧ y ≠ a := by
  change (botSingletonPoset a).le x y ∧ ¬ (botSingletonPoset a).le y x ↔ x = a ∧ y ≠ a
  refine ⟨fun ⟨hxy, hyx⟩ ↦ hxy.elim (fun h ↦ False.elim (hyx (Or.inl h.symm))) id,
    fun ⟨hx, hy⟩ ↦ ⟨Or.inr ⟨hx, hy⟩, fun h ↦ h.elim (fun heq ↦ hy (heq ▸ hx)) fun h' ↦ hy h'.1⟩⟩

/-- Being fixed by `Inn(Q)` is equivalent to being fixed by every right multiplication
`qMul a z`. -/
theorem forall_smul_eq_self_iff_forall_qMul_eq {Q : Type*} [Rack Q] (a : Q) :
    (∀ g : Rack.innerAutSubgroup Q, g • a = a) ↔ ∀ z : Q, qMul a z = a := by
  refine ⟨fun h z ↦ h ⟨Rack.innerAut z, Rack.innerAut_mem_innerAutSubgroup z⟩, fun h ⟨g, hg⟩ ↦ ?_⟩
  change g a = a
  induction hg using Subgroup.closure_induction with
  | mem _ hu => obtain ⟨z, rfl⟩ := hu; exact h z
  | one => rfl
  | mul u v _ _ ihu ihv => change u (v a) = a; rw [ihv, ihu]
  | inv u _ ihu =>
    calc
      u⁻¹ a = u⁻¹ (u a) := by rw [ihu]
      _ = a := ShelfEquiv.inv_apply_self u a

/-- Whenever `a` is fixed by `Inn(Q)`, `topSingletonPoset a` is right-continuous. -/
theorem isRightContinuousPoset_topSingletonPoset {Q : Type*} [Rack Q] (a : Q)
    (hfix : ∀ g : Rack.innerAutSubgroup Q, g • a = a) :
    @IsRightContinuousPoset Q _ (topSingletonPoset a) := by
  let _ : PartialOrder Q := topSingletonPoset a
  have hmul : ∀ z : Q, qMul a z = a := (forall_smul_eq_self_iff_forall_qMul_eq a).mp hfix
  refine ⟨fun z x y hxy ↦ ?_⟩
  rcases hxy with rfl | ⟨hx, rfl⟩
  · exact le_rfl
  · exact Or.inr ⟨fun heq ↦ hx (qRightMul_injective z (heq.trans (hmul z).symm)), hmul z⟩

/-- Whenever `a` is fixed by `Inn(Q)`, `botSingletonPoset a` is right-continuous. -/
theorem isRightContinuousPoset_botSingletonPoset {Q : Type*} [Rack Q] (a : Q)
    (hfix : ∀ g : Rack.innerAutSubgroup Q, g • a = a) :
    @IsRightContinuousPoset Q _ (botSingletonPoset a) := by
  let _ : PartialOrder Q := botSingletonPoset a
  have hmul : ∀ z : Q, qMul a z = a := (forall_smul_eq_self_iff_forall_qMul_eq a).mp hfix
  refine ⟨fun z x y hxy ↦ ?_⟩
  rcases hxy with rfl | ⟨rfl, hy⟩
  · exact le_rfl
  · exact Or.inr ⟨hmul z, fun heq ↦ hy (qRightMul_injective z (heq.trans (hmul z).symm))⟩

/-- `topSingletonPoset a` and `botSingletonPoset a` induce distinct `T₀` topologies whenever `Q`
has an element distinct from `a`. -/
theorem upperSet_topSingletonPoset_ne_botSingletonPoset {Q : Type*} (a : Q)
    (hne : ∃ x₀ : Q, x₀ ≠ a) :
    @Topology.upperSet Q (topSingletonPoset a).toPreorder ≠
      @Topology.upperSet Q (botSingletonPoset a).toPreorder := by
  intro heq
  obtain ⟨x₀, hx₀⟩ := hne
  have hopen_top : @IsOpen Q (@Topology.upperSet Q (topSingletonPoset a).toPreorder) {a} := by
    change @IsUpperSet Q (topSingletonPoset a).toLE {a}
    rintro x y (rfl | ⟨hxa, rfl⟩) hx
    · exact hx
    · rfl
  have hopen_bot : @IsOpen Q (@Topology.upperSet Q (botSingletonPoset a).toPreorder) {a} :=
    heq ▸ hopen_top
  change @IsUpperSet Q (botSingletonPoset a).toLE {a} at hopen_bot
  exact hx₀ (hopen_bot (a := a) (b := x₀) (Or.inr ⟨rfl, hx₀⟩) rfl)

/-- If `a` is fixed by `Inn(Q)` and `Inn(Q)` acts transitively on `Q \ {a}`, then `Q \ {a}` is
an antichain in every right-continuous poset on `Q`. -/
theorem antichain_ne_of_twoOrbit_singleton {Q : Type*} [Rack Q] [Finite Q] [PartialOrder Q]
    [IsRightContinuousPoset Q] {a : Q}
    (htrans : ∀ ⦃x y : Q⦄, x ≠ a → y ≠ a → ∃ g : Rack.innerAutSubgroup Q, g • x = y)
    {x y : Q} (hx : x ≠ a) (hy : y ≠ a) : ¬ x < y := by
  obtain ⟨g, hgx⟩ := htrans hx hy
  exact not_lt_in_same_orbit (orbitRel_innerAutSubgroup_iff.mpr ⟨g⁻¹, by
    change (g : Q ≃◃ Q)⁻¹ y = x; rw [← hgx]; exact ShelfEquiv.inv_apply_self _ _⟩)

/-- Fixing `x₀ < a` in a right-continuous poset on a finite rack with orbit decomposition
`Q = X₁ ⊔ {a}` forces the poset to be `topSingletonPoset a`. -/
theorem eq_topSingletonPoset_of_lt {Q : Type*} [Rack Q] [Finite Q] (p : PartialOrder Q)
    (hp : @IsRightContinuousPoset Q _ p) {a x₀ : Q}
    (hfix : ∀ g : Rack.innerAutSubgroup Q, g • a = a)
    (htrans : ∀ ⦃x y : Q⦄, x ≠ a → y ≠ a → ∃ g : Rack.innerAutSubgroup Q, g • x = y)
    (hx₀ : x₀ ≠ a) (hlt : p.lt x₀ a) : p = topSingletonPoset a := by
  suffices hlt_iff : ∀ u v : Q, p.lt u v ↔ u ≠ a ∧ v = a from
    @PartialOrder.ext_lt Q p (topSingletonPoset a) fun u v ↦
      (hlt_iff u v).trans topSingletonPoset_lt_iff.symm
  let _ : PartialOrder Q := p
  intro u v
  refine ⟨fun huv ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
  · by_cases hv_eq : v = a
    · rw [hv_eq] at huv ⊢; exact ⟨fun h ↦ lt_irrefl _ (h ▸ huv), rfl⟩
    · by_cases hu_eq : u = a
      · rw [hu_eq] at huv
        exact False.elim (antichain_ne_of_twoOrbit_singleton htrans hx₀ hv_eq (hlt.trans huv))
      · exact False.elim (antichain_ne_of_twoOrbit_singleton htrans hu_eq hv_eq huv)
  · rw [hv]
    obtain ⟨⟨g, hg⟩, hgx⟩ := htrans hx₀ hu
    have hlt' : g x₀ < g a := (lt_iff_of_mem_innerAutSubgroup_of_finite hg x₀ a).mpr hlt
    simpa only [show g x₀ = u from hgx, show g a = a from hfix ⟨g, hg⟩] using hlt'

/-- Fixing `a < x₀` in a right-continuous poset on a finite rack with orbit decomposition
`Q = X₁ ⊔ {a}` forces the poset to be `botSingletonPoset a`. -/
theorem eq_botSingletonPoset_of_lt {Q : Type*} [Rack Q] [Finite Q] (p : PartialOrder Q)
    (hp : @IsRightContinuousPoset Q _ p) {a x₀ : Q}
    (hfix : ∀ g : Rack.innerAutSubgroup Q, g • a = a)
    (htrans : ∀ ⦃x y : Q⦄, x ≠ a → y ≠ a → ∃ g : Rack.innerAutSubgroup Q, g • x = y)
    (hx₀ : x₀ ≠ a) (hlt : p.lt a x₀) : p = botSingletonPoset a := by
  suffices hlt_iff : ∀ u v : Q, p.lt u v ↔ u = a ∧ v ≠ a from
    @PartialOrder.ext_lt Q p (botSingletonPoset a) fun u v ↦
      (hlt_iff u v).trans botSingletonPoset_lt_iff.symm
  let _ : PartialOrder Q := p
  intro u v
  refine ⟨fun huv ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
  · by_cases hu_eq : u = a
    · rw [hu_eq] at huv ⊢; exact ⟨rfl, fun h ↦ lt_irrefl _ (h ▸ huv)⟩
    · by_cases hv_eq : v = a
      · rw [hv_eq] at huv
        exact False.elim (antichain_ne_of_twoOrbit_singleton htrans hu_eq hx₀ (huv.trans hlt))
      · exact False.elim (antichain_ne_of_twoOrbit_singleton htrans hu_eq hv_eq huv)
  · rw [hu]
    obtain ⟨⟨g, hg⟩, hgx⟩ := htrans hx₀ hv
    have hlt' : g a < g x₀ := (lt_iff_of_mem_innerAutSubgroup_of_finite hg a x₀).mpr hlt
    simpa only [show g a = a from hfix ⟨g, hg⟩, show g x₀ = v from hgx] using hlt'

/-- On a finite rack or quandle with orbit decomposition `Q = X₁ ⊔ {a}`, every nontrivial
right-continuous poset is either `topSingletonPoset a` or `botSingletonPoset a`. -/
theorem eq_top_or_bot_of_twoOrbit_singleton {Q : Type*} [Rack Q] [Finite Q] (p : PartialOrder Q)
    (hp : @IsRightContinuousPoset Q _ p) {a : Q}
    (hfix : ∀ g : Rack.innerAutSubgroup Q, g • a = a)
    (htrans : ∀ ⦃x y : Q⦄, x ≠ a → y ≠ a → ∃ g : Rack.innerAutSubgroup Q, g • x = y)
    (hnt : ∃ u v : Q, p.lt u v) :
    p = topSingletonPoset a ∨ p = botSingletonPoset a := by
  let _ : PartialOrder Q := p
  obtain ⟨u, v, huv⟩ := hnt
  by_cases hv : v = a
  · rw [hv] at huv
    have hu : u ≠ a := fun h ↦ lt_irrefl a (h ▸ huv)
    exact Or.inl (eq_topSingletonPoset_of_lt p hp hfix htrans hu huv)
  · by_cases hu : u = a
    · rw [hu] at huv
      exact Or.inr (eq_botSingletonPoset_of_lt p hp hfix htrans hv huv)
    · exact False.elim (antichain_ne_of_twoOrbit_singleton htrans hu hv huv)

/-- On a finite rack or quandle with orbit decomposition `Q = X₁ ⊔ {a}`, every non-discrete
right-topological `T₀` topology is the upper-set topology of `topSingletonPoset a` or of
`botSingletonPoset a`. -/
theorem topologicalSpace_eq_upperSet_top_or_bot_of_twoOrbit_singleton {Q : Type*} [Rack Q]
    [Finite Q] [t : TopologicalSpace Q] [T0Space Q] [IsRightTopologicalQuandle Q] {a : Q}
    (hfix : ∀ g : Rack.innerAutSubgroup Q, g • a = a)
    (htrans : ∀ ⦃x y : Q⦄, x ≠ a → y ≠ a → ∃ g : Rack.innerAutSubgroup Q, g • x = y)
    (hnd : ¬ DiscreteTopology Q) :
    t = @Topology.upperSet Q (topSingletonPoset a).toPreorder ∨
      t = @Topology.upperSet Q (botSingletonPoset a).toPreorder := by
  have hp : @IsRightContinuousPoset Q _ (specializationOrder Q) :=
    isRightTopologicalQuandle_iff_isRightContinuousPoset.mp ‹_›
  have hnt : ∃ u v : Q, (@specializationOrder Q _ _).lt u v := by
    by_contra hnone
    push Not at hnone
    exact hnd ((discreteTopology_iff_no_strict_specializationOrder Q).mpr hnone)
  have htop : t = @Topology.upperSet Q (specializationOrder Q).toPreorder :=
    (@isUpperSet_specializationOrder_of_finite Q _ t _).topology_eq_upperSetTopology
  rcases eq_top_or_bot_of_twoOrbit_singleton (specializationOrder Q) hp hfix htrans hnt with
    h | h
  · exact Or.inl (htop.trans (by rw [h]))
  · exact Or.inr (htop.trans (by rw [h]))

/-- When `|Q \ {a}| ≥ 2`, `topSingletonPoset a` and `botSingletonPoset a` are non-isomorphic as
posets. -/
theorem isEmpty_orderIso_top_bot_singletonPoset {Q : Type*} (a : Q)
    [Nontrivial {x : Q // x ≠ a}] :
    IsEmpty (@OrderIso Q Q (topSingletonPoset a).toLE (botSingletonPoset a).toLE) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hne⟩ := exists_pair_ne {x : Q // x ≠ a}
  have h1 : (botSingletonPoset a).lt (f x₁) (f a) :=
    (@OrderIso.lt_iff_lt Q Q (topSingletonPoset a).toPreorder
      (botSingletonPoset a).toPreorder f).mpr (topSingletonPoset_lt_iff.mpr ⟨hx₁, rfl⟩)
  have h2 : (botSingletonPoset a).lt (f x₂) (f a) :=
    (@OrderIso.lt_iff_lt Q Q (topSingletonPoset a).toPreorder
      (botSingletonPoset a).toPreorder f).mpr (topSingletonPoset_lt_iff.mpr ⟨hx₂, rfl⟩)
  rw [botSingletonPoset_lt_iff] at h1 h2
  exact hne (Subtype.ext (EquivLike.injective f (h1.1.trans h2.1.symm)))

/-- When `|Q \ {a}| ≥ 2`, the upper-set `T₀` topologies of `topSingletonPoset a` and
`botSingletonPoset a` are not homeomorphic. -/
theorem isEmpty_homeomorph_upperSet_top_bot_singleton {Q : Type*} (a : Q)
    [Nontrivial {x : Q // x ≠ a}] :
    IsEmpty (@Homeomorph Q Q (@Topology.upperSet Q (topSingletonPoset a).toPreorder)
      (@Topology.upperSet Q (botSingletonPoset a).toPreorder)) :=
  ⟨fun h ↦ (isEmpty_orderIso_top_bot_singletonPoset a).false
    ((orderIsoEquivHomeomorphUpperSet (topSingletonPoset a) (botSingletonPoset a)).symm h)⟩

/-- Refutation of uniqueness in Proposition 4.6 (`\label{Prop}`): whenever `a` is fixed by `Inn(Q)`
and `|Q \ {a}| ≥ 2`, `Q` admits two distinct, non-homeomorphic non-discrete right-topological `T₀`
topologies. -/
theorem not_unique_nontrivial_rightTopological_of_twoOrbit_singleton {Q : Type*} [Rack Q]
    {a : Q} (hfix : ∀ g : Rack.innerAutSubgroup Q, g • a = a)
    [Nontrivial {x : Q // x ≠ a}] :
    ∃ t₁ t₂ : TopologicalSpace Q,
      (@T0Space Q t₁ ∧ @IsRightTopologicalQuandle Q _ t₁ ∧ ¬ @DiscreteTopology Q t₁) ∧
      (@T0Space Q t₂ ∧ @IsRightTopologicalQuandle Q _ t₂ ∧ ¬ @DiscreteTopology Q t₂) ∧
      t₁ ≠ t₂ ∧ IsEmpty (@Homeomorph Q Q t₁ t₂) := by
  obtain ⟨⟨x₀, hx₀⟩, _, _⟩ := exists_pair_ne {x : Q // x ≠ a}
  refine ⟨@Topology.upperSet Q (topSingletonPoset a).toPreorder,
    @Topology.upperSet Q (botSingletonPoset a).toPreorder,
    ⟨@t0Space_upperSet Q (topSingletonPoset a),
      (@isRightTopologicalQuandle_upperSet_iff Q _ (topSingletonPoset a)).mpr
        (isRightContinuousPoset_topSingletonPoset a hfix),
      fun hdisc ↦ by
        let _ : PartialOrder Q := topSingletonPoset a
        let t := @Topology.upperSet Q (topSingletonPoset a).toPreorder
        have ht0 : @T0Space Q t := t0Space_upperSet Q
        have htriv : ∀ x y : Q, (@specializationOrder Q t ht0).le x y → x = y := fun x y hxy ↦
          ((show y ⤳ x from hxy).mem_open (@isOpen_discrete Q t hdisc {x}) rfl).symm
        rw [@specializationOrder_upperSet Q (topSingletonPoset a)] at htriv
        exact hx₀ (htriv x₀ a (Or.inr ⟨hx₀, rfl⟩))⟩,
    ⟨@t0Space_upperSet Q (botSingletonPoset a),
      (@isRightTopologicalQuandle_upperSet_iff Q _ (botSingletonPoset a)).mpr
        (isRightContinuousPoset_botSingletonPoset a hfix),
      fun hdisc ↦ by
        let _ : PartialOrder Q := botSingletonPoset a
        let t := @Topology.upperSet Q (botSingletonPoset a).toPreorder
        have ht0 : @T0Space Q t := t0Space_upperSet Q
        have htriv : ∀ x y : Q, (@specializationOrder Q t ht0).le x y → x = y := fun x y hxy ↦
          ((show y ⤳ x from hxy).mem_open (@isOpen_discrete Q t hdisc {x}) rfl).symm
        rw [@specializationOrder_upperSet Q (botSingletonPoset a)] at htriv
        exact hx₀ (htriv a x₀ (Or.inr ⟨rfl, hx₀⟩)).symm⟩,
    upperSet_topSingletonPoset_ne_botSingletonPoset a ⟨x₀, hx₀⟩,
    isEmpty_homeomorph_upperSet_top_bot_singleton a⟩

end TwoOrbitSingleton

/-! ### 4. Bipartite, `n`-Partite, and Complete `n`-Partite Posets (Props 4.7, 4.8, Remark 4.9) -/

section MultipartiteAndIff

/-- Any subset `S` contained in a single `Inn(Q)`-orbit is an independent set of
`Order.comparabilityGraph Q` for any finite right-continuous poset on `Q`. -/
theorem isIndepSet_comparabilityGraph_of_orbit {Q : Type*} [Rack Q] [Finite Q] [PartialOrder Q]
    [IsRightContinuousPoset Q] {S : Set Q}
    (horb : ∀ ⦃x y : Q⦄, x ∈ S → y ∈ S → MulAction.orbitRel (Rack.innerAutSubgroup Q) Q x y) :
    (Order.comparabilityGraph Q).IsIndepSet S := by
  intro x hx y hy _ hadj
  exact hadj.elim (not_lt_in_same_orbit (horb hx hy)) (not_lt_in_same_orbit (horb hy hx))

/-- Any subset `S` contained in a single `Inn(Q)`-orbit is an independent set of
`digraphOfPartialOrder Q` for any finite right-continuous poset on `Q`. -/
theorem isIndepSet_digraphOfPartialOrder_of_orbit {Q : Type*} [Rack Q] [Finite Q] [PartialOrder Q]
    [IsRightContinuousPoset Q] {S : Set Q}
    (horb : ∀ ⦃x y : Q⦄, x ∈ S → y ∈ S → MulAction.orbitRel (Rack.innerAutSubgroup Q) Q x y) :
    Digraph.IsIndepSet (digraphOfPartialOrder Q) S :=
  (Digraph.isIndepSet_digraphOfPartialOrder_iff S).mpr
    (isIndepSet_comparabilityGraph_of_orbit horb)

/-- On a finite quandle with two orbits `X₁` and `X₂`, any right-continuous poset gives a
bipartite digraph with parts `X₁` and `X₂`. -/
theorem isBipartiteWith_digraphOfPartialOrder_of_two_orbits {Q : Type*} [Rack Q] [Finite Q]
    [PartialOrder Q] [IsRightContinuousPoset Q] {X₁ X₂ : Set Q}
    (hdisj : Disjoint X₁ X₂) (huniv : X₁ ∪ X₂ = Set.univ)
    (h₁ : ∀ ⦃x y : Q⦄, x ∈ X₁ → y ∈ X₁ → MulAction.orbitRel (Rack.innerAutSubgroup Q) Q x y)
    (h₂ : ∀ ⦃x y : Q⦄, x ∈ X₂ → y ∈ X₂ → MulAction.orbitRel (Rack.innerAutSubgroup Q) Q x y) :
    Digraph.IsBipartiteWith (digraphOfPartialOrder Q) X₁ X₂ :=
  ⟨hdisj, huniv, isIndepSet_digraphOfPartialOrder_of_orbit h₁,
    isIndepSet_digraphOfPartialOrder_of_orbit h₂⟩

/-- On a finite quandle with two orbits `X₁` and `X₂`, the comparability graph of any
right-continuous poset is bipartite with parts `X₁` and `X₂`. -/
theorem isBipartiteWith_comparabilityGraph_of_two_orbits {Q : Type*} [Rack Q] [Finite Q]
    [PartialOrder Q] [IsRightContinuousPoset Q] {X₁ X₂ : Set Q}
    (hdisj : Disjoint X₁ X₂) (huniv : X₁ ∪ X₂ = Set.univ)
    (h₁ : ∀ ⦃x y : Q⦄, x ∈ X₁ → y ∈ X₁ → MulAction.orbitRel (Rack.innerAutSubgroup Q) Q x y)
    (h₂ : ∀ ⦃x y : Q⦄, x ∈ X₂ → y ∈ X₂ → MulAction.orbitRel (Rack.innerAutSubgroup Q) Q x y) :
    (Order.comparabilityGraph Q).IsBipartiteWith X₁ X₂ :=
  (isBipartiteWith_digraphOfPartialOrder_of_two_orbits hdisj huniv h₁ h₂).toSimpleGraph

/-- Proper coloring of `Order.comparabilityGraph Q` by the `Inn(Q)`-orbit quotient for any finite
right-continuous poset on `Q`. -/
def comparabilityGraphOrbitColoring (Q : Type*) [Rack Q] [Finite Q] [PartialOrder Q]
    [IsRightContinuousPoset Q] :
    (Order.comparabilityGraph Q).Coloring
      (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q) :=
  SimpleGraph.Coloring.mk (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q))
    fun {x y} hadj hq ↦
      have horb : MulAction.orbitRel (Rack.innerAutSubgroup Q) Q x y := Quotient.exact hq
      hadj.elim (not_lt_in_same_orbit horb) (not_lt_in_same_orbit (Setoid.symm' _ horb))

/-- Definitional unfolding of `comparabilityGraphOrbitColoring`. -/
theorem comparabilityGraphOrbitColoring_def (Q : Type*) [Rack Q] [Finite Q] [PartialOrder Q]
    [IsRightContinuousPoset Q] :
    ⇑(comparabilityGraphOrbitColoring Q) =
      Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) := rfl

/-- Evaluation of `comparabilityGraphOrbitColoring Q`. -/
@[simp, grind =] theorem comparabilityGraphOrbitColoring_apply {Q : Type*} [Rack Q] [Finite Q]
    [PartialOrder Q] [IsRightContinuousPoset Q] (x : Q) :
    comparabilityGraphOrbitColoring Q x =
      Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) x := rfl

/-- If `Q` is a finite right-continuous rack with at most `n` `Inn(Q)`-orbits, then
`Order.comparabilityGraph Q` is `n`-colorable. -/
theorem colorable_comparabilityGraph_of_card_orbits_le {Q : Type*} [Rack Q] [Finite Q]
    [PartialOrder Q] [IsRightContinuousPoset Q]
    [Fintype (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q)] {n : ℕ}
    (hn : Fintype.card (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q) ≤ n) :
    (Order.comparabilityGraph Q).Colorable n :=
  (comparabilityGraphOrbitColoring Q).colorable.mono hn

/-- Topological form of `colorable_comparabilityGraph_of_card_orbits_le` for
`specializationOrder Q`. -/
theorem colorable_comparabilityGraph_specializationOrder_of_card_orbits_le {Q : Type*} [Rack Q]
    [Finite Q] [TopologicalSpace Q] [T0Space Q] [IsRightTopologicalQuandle Q]
    [Fintype (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q)] {n : ℕ}
    (hn : Fintype.card (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q) ≤ n) :
    (@Order.comparabilityGraph Q (specializationOrder Q)).Colorable n := by
  let _ : PartialOrder Q := specializationOrder Q
  have _ : IsRightContinuousPoset Q := isRightTopologicalQuandle_iff_isRightContinuousPoset.mp ‹_›
  exact colorable_comparabilityGraph_of_card_orbits_le hn

/-- Given disjoint sets `X₁, X₂ : Set Q`, the complete bipartite poset ordering `x < y` whenever
`x ∈ X₁` and `y ∈ X₂`. -/
@[instance_reducible]
def bipartiteOrbitPoset {Q : Type*} {X₁ X₂ : Set Q} (hdisj : Disjoint X₁ X₂) : PartialOrder Q where
  le x y := x = y ∨ (x ∈ X₁ ∧ y ∈ X₂)
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨hx₁, hy₂⟩
    · exact hyz
    · rcases hyz with rfl | ⟨hy₁, _⟩
      · exact Or.inr ⟨hx₁, hy₂⟩
      · exact False.elim (Set.disjoint_left.mp hdisj hy₁ hy₂)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨hx₁, hy₂⟩
    · rfl
    · rcases hyx with h | ⟨hy₁, _⟩
      · exact h.symm
      · exact False.elim (Set.disjoint_left.mp hdisj hy₁ hy₂)

/-- Definitional unfolding of `(bipartiteOrbitPoset hdisj).le`. -/
theorem bipartiteOrbitPoset_le_def {Q : Type*} {X₁ X₂ : Set Q} (hdisj : Disjoint X₁ X₂) :
    (bipartiteOrbitPoset hdisj).le = fun x y ↦ x = y ∨ (x ∈ X₁ ∧ y ∈ X₂) := rfl

/-- Order characterization for `bipartiteOrbitPoset hdisj`. -/
@[simp] theorem bipartiteOrbitPoset_le_iff {Q : Type*} {X₁ X₂ : Set Q} (hdisj : Disjoint X₁ X₂)
    {x y : Q} : (bipartiteOrbitPoset hdisj).le x y ↔ x = y ∨ (x ∈ X₁ ∧ y ∈ X₂) := Iff.rfl

/-- Strict-order characterization for `bipartiteOrbitPoset hdisj`: `x < y ↔ x ∈ X₁ ∧ y ∈ X₂`. -/
@[simp] theorem bipartiteOrbitPoset_lt_iff {Q : Type*} {X₁ X₂ : Set Q} (hdisj : Disjoint X₁ X₂)
    {x y : Q} : (bipartiteOrbitPoset hdisj).lt x y ↔ x ∈ X₁ ∧ y ∈ X₂ := by
  change (bipartiteOrbitPoset hdisj).le x y ∧ ¬ (bipartiteOrbitPoset hdisj).le y x ↔
    x ∈ X₁ ∧ y ∈ X₂
  refine ⟨fun ⟨hxy, hyx⟩ ↦ hxy.elim (fun h ↦ False.elim (hyx (Or.inl h.symm))) id,
    fun ⟨hx₁, hy₂⟩ ↦ ⟨Or.inr ⟨hx₁, hy₂⟩, fun h ↦ h.elim (fun heq ↦ ?_) fun ⟨hy₁, _⟩ ↦ ?_⟩⟩
  · exact Set.disjoint_left.mp hdisj (heq ▸ hx₁) hy₂
  · exact Set.disjoint_left.mp hdisj hy₁ hy₂

/-- When `X₁` and `X₂` are right-multiplication invariant, `bipartiteOrbitPoset hdisj` is a
right-continuous poset. -/
theorem isRightContinuousPoset_bipartiteOrbitPoset {Q : Type*} [Shelf Q] {X₁ X₂ : Set Q}
    (hdisj : Disjoint X₁ X₂) (hinv₁ : ∀ ⦃x z : Q⦄, x ∈ X₁ → qMul x z ∈ X₁)
    (hinv₂ : ∀ ⦃y z : Q⦄, y ∈ X₂ → qMul y z ∈ X₂) :
    @IsRightContinuousPoset Q _ (bipartiteOrbitPoset hdisj) := by
  let _ : PartialOrder Q := bipartiteOrbitPoset hdisj
  refine ⟨fun z x y hxy ↦ ?_⟩
  rcases hxy with rfl | ⟨hx₁, hy₂⟩
  · exact le_rfl
  · exact Or.inr ⟨hinv₁ hx₁, hinv₂ hy₂⟩

/-- When `a₁` and `a₂` have disjoint `Inn(Q)`-orbits, `bipartiteOrbitPoset hdisj` is a
right-continuous poset on `Q`. -/
theorem isRightContinuousPoset_bipartiteOrbitPoset_of_orbits {Q : Type*} [Rack Q] {a₁ a₂ : Q}
    (hdisj : Disjoint (MulAction.orbit (Rack.innerAutSubgroup Q) a₁)
      (MulAction.orbit (Rack.innerAutSubgroup Q) a₂)) :
    @IsRightContinuousPoset Q _ (bipartiteOrbitPoset hdisj) :=
  isRightContinuousPoset_bipartiteOrbitPoset hdisj
    (fun _ z hx ↦ (orbit_innerAutSubgroup_eq_same hx) ▸ qRightMul_mem_orbit z _)
    (fun _ z hy ↦ (orbit_innerAutSubgroup_eq_same hy) ▸ qRightMul_mem_orbit z _)

/-- Complete bipartite digraph property for `bipartiteOrbitPoset hdisj`. -/
theorem isCompleteBipartiteWith_digraphOfPartialOrder_bipartiteOrbitPoset {Q : Type*}
    {X₁ X₂ : Set Q} (hdisj : Disjoint X₁ X₂) (huniv : X₁ ∪ X₂ = Set.univ) :
    @Digraph.IsCompleteBipartiteWith Q (@digraphOfPartialOrder Q (bipartiteOrbitPoset hdisj))
      X₁ X₂ := by
  let _ : PartialOrder Q := bipartiteOrbitPoset hdisj
  refine ⟨⟨hdisj, huniv, ?_, ?_⟩, fun u v hu hv ↦ Or.inl ((bipartiteOrbitPoset_lt_iff hdisj).mpr
    ⟨hu, hv⟩)⟩
  · intro x hx y hy _ hlt
    rw [digraphOfPartialOrder_adj, bipartiteOrbitPoset_lt_iff] at hlt
    exact Set.disjoint_left.mp hdisj hy hlt.2
  · intro x hx y hy _ hlt
    rw [digraphOfPartialOrder_adj, bipartiteOrbitPoset_lt_iff] at hlt
    exact Set.disjoint_left.mp hdisj hlt.1 hx

/-- On any rack partitioned into two `Inn(Q)`-orbits `X₁` and `X₂`, the complete bipartite poset
`bipartiteOrbitPoset hdisj` is right-continuous and its order digraph is complete bipartite with
parts `X₁` and `X₂`. -/
theorem isRightContinuousPoset_and_completeBipartite_of_two_orbits {Q : Type*} [Rack Q]
    {a₁ a₂ : Q}
    (hdisj : Disjoint (MulAction.orbit (Rack.innerAutSubgroup Q) a₁)
      (MulAction.orbit (Rack.innerAutSubgroup Q) a₂))
    (huniv : MulAction.orbit (Rack.innerAutSubgroup Q) a₁ ∪
      MulAction.orbit (Rack.innerAutSubgroup Q) a₂ = Set.univ) :
    @IsRightContinuousPoset Q _ (bipartiteOrbitPoset hdisj) ∧
      @Digraph.IsCompleteBipartiteWith Q (@digraphOfPartialOrder Q (bipartiteOrbitPoset hdisj))
        (MulAction.orbit (Rack.innerAutSubgroup Q) a₁)
        (MulAction.orbit (Rack.innerAutSubgroup Q) a₂) :=
  ⟨isRightContinuousPoset_bipartiteOrbitPoset_of_orbits hdisj,
    isCompleteBipartiteWith_digraphOfPartialOrder_bipartiteOrbitPoset hdisj huniv⟩

/-- Complete betweenness of `X₁` and `X₂` in `Order.comparabilityGraph` for
`bipartiteOrbitPoset hdisj`. -/
theorem isCompleteBetween_comparabilityGraph_bipartiteOrbitPoset {Q : Type*} {X₁ X₂ : Set Q}
    (hdisj : Disjoint X₁ X₂) :
    (@Order.comparabilityGraph Q (bipartiteOrbitPoset hdisj)).IsCompleteBetween X₁ X₂ :=
  fun _ hu _ hv ↦ Or.inl ((bipartiteOrbitPoset_lt_iff hdisj).mpr ⟨hu, hv⟩)

/-- Pulling back any partial order `p` on the `Inn(Q)`-orbit quotient yields a partial order on
`Q` where elements in distinct orbits compare via `p` and each orbit is an antichain. -/
@[instance_reducible]
def orbitPullbackPoset {Q : Type*} [Rack Q]
    (p : PartialOrder (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q)) :
    PartialOrder Q where
  le x y := x = y ∨
    p.lt (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) x)
      (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) y)
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    let _ : PartialOrder (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q) := p
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (hxy.trans hyz)
  le_antisymm x y hxy hyx := by
    let _ : PartialOrder (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q) := p
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with h | hyx
      · exact h.symm
      · exact False.elim (lt_asymm hxy hyx)

/-- Definitional unfolding of `(orbitPullbackPoset p).le`. -/
theorem orbitPullbackPoset_le_def {Q : Type*} [Rack Q]
    (p : PartialOrder (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q)) :
    (orbitPullbackPoset p).le = fun x y ↦ x = y ∨
      p.lt (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) x)
        (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) y) := rfl

/-- Order characterization for `orbitPullbackPoset p`. -/
@[simp] theorem orbitPullbackPoset_le_iff {Q : Type*} [Rack Q]
    (p : PartialOrder (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q)) (x y : Q) :
    (orbitPullbackPoset p).le x y ↔ x = y ∨
      p.lt (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) x)
        (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) y) := Iff.rfl

/-- Strict-order characterization for `orbitPullbackPoset p`. -/
@[simp] theorem orbitPullbackPoset_lt_iff {Q : Type*} [Rack Q]
    (p : PartialOrder (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q)) (x y : Q) :
    (orbitPullbackPoset p).lt x y ↔
      p.lt (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) x)
        (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) y) := by
  let _ : PartialOrder (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q) := p
  change (orbitPullbackPoset p).le x y ∧ ¬ (orbitPullbackPoset p).le y x ↔
    Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) x <
      Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) y
  refine ⟨fun ⟨hxy, hyx⟩ ↦ hxy.elim (fun h ↦ False.elim (hyx (Or.inl h.symm))) id,
    fun hlt ↦ ⟨Or.inr hlt, fun h ↦ h.elim (fun heq ↦ ?_) (lt_asymm hlt)⟩⟩
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- Every `orbitPullbackPoset p` is a right-continuous poset on `Q`. -/
theorem isRightContinuousPoset_orbitPullbackPoset {Q : Type*} [Rack Q]
    (p : PartialOrder (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q)) :
    @IsRightContinuousPoset Q _ (orbitPullbackPoset p) := by
  let _ : PartialOrder Q := orbitPullbackPoset p
  refine ⟨fun z x y hxy ↦ ?_⟩
  rcases hxy with rfl | hlt
  · exact le_rfl
  · have hq : ∀ w : Q,
        Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) (qRightMul z w) =
          Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) w := fun w ↦
      Quotient.sound (mem_orbit_innerAutSubgroup_iff_orbitRel.mp (qRightMul_mem_orbit z w))
    exact Or.inr (by simpa only [hq x, hq y] using hlt)

/-- Adjacency characterization of `Order.comparabilityGraph` for the pullback of a linear order
on `Inn(Q)`-orbits: two vertices are adjacent iff they lie in distinct orbits. -/
theorem comparabilityGraph_orbitPullbackPoset_adj_iff_of_linearOrder {Q : Type*} [Rack Q]
    (lo : LinearOrder (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q)) (x y : Q) :
    (@Order.comparabilityGraph Q (orbitPullbackPoset lo.toPartialOrder)).Adj x y ↔
      Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) x ≠
        Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) y := by
  let _ : PartialOrder Q := orbitPullbackPoset lo.toPartialOrder
  let _ : LinearOrder (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q) := lo
  rw [Order.comparabilityGraph_adj, orbitPullbackPoset_lt_iff, orbitPullbackPoset_lt_iff]
  exact ⟨fun h heq ↦ h.elim (fun hlt ↦ lt_irrefl _ (heq ▸ hlt)) (fun hlt ↦ lt_irrefl _ (heq ▸ hlt)),
    lt_or_gt_of_ne⟩

/-- Graph isomorphism identifying the comparability graph of `orbitPullbackPoset lo.toPartialOrder`
with the complete multipartite graph on the `Inn(Q)`-orbits of `Q`. -/
def comparabilityGraphOrbitPullbackIso {Q : Type*} [Rack Q]
    (lo : LinearOrder (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q)) :
    (@Order.comparabilityGraph Q (orbitPullbackPoset lo.toPartialOrder)) ≃g
      SimpleGraph.completeMultipartiteGraph
        (fun q : MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q ↦
          {x : Q // Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) x = q}) where
  toFun x := ⟨Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) x, ⟨x, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := fun ⟨_, ⟨_, hx⟩⟩ ↦ by subst hx; rfl
  map_rel_iff' := by
    intro x y
    exact (comparabilityGraph_orbitPullbackPoset_adj_iff_of_linearOrder lo x y).symm

/-- Any rack with `n` `Inn(Q)`-orbits admits a right-continuous poset whose comparability graph
is complete `n`-partite with parts given by the `Inn(Q)`-orbits. -/
theorem exists_completeMultipartite_isRightContinuousPoset {Q : Type*} [Rack Q] {n : ℕ}
    (e : MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q ≃ Fin n) :
    ∃ p : PartialOrder Q, @IsRightContinuousPoset Q _ p ∧
      Nonempty ((@Order.comparabilityGraph Q p) ≃g
        SimpleGraph.completeMultipartiteGraph
          (fun i : Fin n ↦
            {x : Q //
              e (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) x) =
                i})) := by
  let lo : LinearOrder (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q) :=
    LinearOrder.lift' e e.injective
  refine ⟨orbitPullbackPoset lo.toPartialOrder,
    isRightContinuousPoset_orbitPullbackPoset lo.toPartialOrder, ⟨{
      toFun := fun x ↦ ⟨e (Quotient.mk _ x), ⟨x, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨_, hx⟩⟩ ↦ by subst hx; rfl
      map_rel_iff' := fun {x y} ↦ by
        simp [e.injective.ne_iff]
    }⟩⟩

/-- On a nonempty rack, having more than one `Inn(Q)`-orbit is equivalent to
`¬ Rack.IsConnected Q`. -/
theorem nontrivial_orbitQuotient_iff_not_isConnected {Q : Type*} [Rack Q] [Nonempty Q] :
    Nontrivial (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q) ↔
      ¬ Rack.IsConnected Q := by
  rw [← not_subsingleton_iff_nontrivial, not_iff_not, Rack.isConnected_iff]
  refine ⟨fun _ ↦ ⟨inferInstance, fun x y ↦ ?_⟩, fun ⟨_, h⟩ ↦ ⟨fun q₁ q₂ ↦ ?_⟩⟩
  · obtain ⟨g, hg⟩ := orbitRel_innerAutSubgroup_iff.mp (Quotient.exact (Subsingleton.elim
      (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) y)
      (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) x)))
    exact ⟨g, hg⟩
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
    obtain ⟨g, hg⟩ := h y x
    exact Quotient.sound (orbitRel_innerAutSubgroup_iff.mpr ⟨g, hg⟩)

/-- A finite rack admits a nontrivial right-continuous poset iff it has more than one
`Inn(Q)`-orbit. -/
theorem exists_nontrivial_isRightContinuousPoset_iff {Q : Type*} [Rack Q] [Finite Q] :
    (∃ p : PartialOrder Q, @IsRightContinuousPoset Q _ p ∧ ∃ x y : Q, p.lt x y) ↔
      Nontrivial (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q) := by
  refine ⟨fun ⟨p, hp, x, y, hlt⟩ ↦ ?_, fun hnt ↦ ?_⟩
  · let _ : PartialOrder Q := p
    refine ⟨⟨Quotient.mk _ x, Quotient.mk _ y, fun heq ↦ ?_⟩⟩
    exact not_lt_in_same_orbit (Quotient.exact heq) hlt
  · have _ : Fintype (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q) :=
      Fintype.ofFinite _
    let e := Fintype.equivFin (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q)
    let lo : LinearOrder (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q) :=
      LinearOrder.lift' e e.injective
    let _ : LinearOrder (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q) := lo
    obtain ⟨q₁, q₂, hne⟩ := exists_pair_ne (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q)
    refine ⟨orbitPullbackPoset lo.toPartialOrder,
      isRightContinuousPoset_orbitPullbackPoset lo.toPartialOrder, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨x, hx⟩ := Quotient.exists_rep q₁
      obtain ⟨y, hy⟩ := Quotient.exists_rep q₂
      exact ⟨x, y, (orbitPullbackPoset_lt_iff lo.toPartialOrder x y).mpr (hx ▸ hy ▸ hlt)⟩
    · obtain ⟨x, hx⟩ := Quotient.exists_rep q₂
      obtain ⟨y, hy⟩ := Quotient.exists_rep q₁
      exact ⟨x, y, (orbitPullbackPoset_lt_iff lo.toPartialOrder x y).mpr (hx ▸ hy ▸ hlt)⟩

/-- A finite rack or quandle admits a non-discrete right-topological `T₀` topology iff it has more
than one `Inn(Q)`-orbit. -/
theorem exists_nondiscrete_t0_rightTopological_iff {Q : Type*} [Rack Q] [Finite Q] :
    (∃ t : TopologicalSpace Q,
        @T0Space Q t ∧ @IsRightTopologicalQuandle Q _ t ∧ ¬ @DiscreteTopology Q t) ↔
      Nontrivial (MulAction.orbitRel.Quotient (Rack.innerAutSubgroup Q) Q) := by
  refine ⟨fun ⟨t, ht0, hrt, hnd⟩ ↦ ?_, fun hnt ↦ ?_⟩
  · have hno : ¬ ∀ x y : Q, ¬ (@specializationOrder Q t ht0).lt x y := by
      rw [← @discreteTopology_iff_no_strict_specializationOrder Q _ t ht0]
      exact hnd
    push Not at hno
    exact exists_nontrivial_isRightContinuousPoset_iff.mp
      ⟨@specializationOrder Q t ht0,
        (@isRightTopologicalQuandle_iff_isRightContinuousPoset Q _ _ t ht0).mp hrt, hno⟩
  · obtain ⟨p, hp, x, y, hlt⟩ := exists_nontrivial_isRightContinuousPoset_iff.mpr hnt
    let t : TopologicalSpace Q := @Topology.upperSet Q p.toPreorder
    have ht0 : @T0Space Q t := t0Space_upperSet Q
    refine ⟨t, ht0, (isRightTopologicalQuandle_upperSet_iff Q).mpr hp, fun hdisc ↦ ?_⟩
    have hno := (@discreteTopology_iff_no_strict_specializationOrder Q _ t ht0).mp hdisc
    rw [@specializationOrder_upperSet Q p] at hno
    exact hno x y hlt

/-- A nonempty finite rack or quandle admits a non-discrete right-topological `T₀` topology iff
it is not connected. -/
theorem exists_nondiscrete_t0_rightTopological_iff_not_isConnected {Q : Type*} [Rack Q] [Finite Q]
    [Nonempty Q] :
    (∃ t : TopologicalSpace Q,
        @T0Space Q t ∧ @IsRightTopologicalQuandle Q _ t ∧ ¬ @DiscreteTopology Q t) ↔
      ¬ Rack.IsConnected Q :=
  exists_nondiscrete_t0_rightTopological_iff.trans nontrivial_orbitQuotient_iff_not_isConnected

end MultipartiteAndIff

end Papers.arxiv_2209_14518
