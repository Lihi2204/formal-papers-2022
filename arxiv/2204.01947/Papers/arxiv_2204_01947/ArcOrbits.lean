module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gordon F. Royle, Cheryl E. Praeger, S. P.
   Glasby, Saul D. Freedman, Alice Devillers, "Tournaments and Even Graphs are Equinumerous",
   arXiv:2204.01947, https://arxiv.org/abs/2204.01947, DOI:
   https://doi.org/10.1007/s10801-022-01197-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01947.GraphAction

/-!
# Ordered Arc Pairs, Self-Paired Arc Orbits, and Odd Tournament Automorphisms

This module formalizes the ordered-arc permutation action, self-paired cycle characterization,
and odd-order tournament automorphism theorems from Royle, Praeger, Glasby, Freedman, and
Devillers, *Tournaments and Even Graphs are Equinumerous*
(`tournaments-arxiv.tex`, Section 3), inside
`Papers.arxiv_2204_01947`:

1. **Ordered arc pairs and induced arc permutations**:
   - `Papers.arxiv_2204_01947.ArcPair`: ordered pairs `(u, v)` of distinct vertices of `V`,
     with arc reversal `ArcPair.rev` and 2-to-1 projection `ArcPair.toEdgePair` onto `EdgePair V`;
   - `Papers.arxiv_2204_01947.arcPerm` and `Papers.arxiv_2204_01947.arcPermHom`: induced
     permutation of `ArcPair V` and its group homomorphism from `Equiv.Perm V`, commuting with
     `ArcPair.rev` (`arcPerm_rev`) and intertwining `ArcPair.toEdgePair` with `edgePerm`
     (`toEdgePair_arcPerm`).
2. **Arc orbits, self-paired cycles, and undirected images**:
   - `Papers.arxiv_2204_01947.revArcOrbit`: involutive reversal action on `arcPerm g`-orbits;
   - `Papers.arxiv_2204_01947.IsSelfPairedArcOrbit`: predicate for arc orbits fixed by
     `revArcOrbit g`, whose minimal period is even
     (`Papers.arxiv_2204_01947.even_minimalPeriod_of_isSelfPairedArcOrbit`);
   - `Papers.arxiv_2204_01947.arcOrbitToEdgeOrbit`: surjective 2-to-1 projection from
     `arcPerm g`-orbits onto `edgePerm g`-orbits, yielding
     `TauCeti.orbitCount (arcPerm g) = 2 * TauCeti.orbitCount (edgePerm g)` when no arc orbit is
     self-paired (`Papers.arxiv_2204_01947.orbitCount_arcPerm_eq_two_mul_orbitCount_edgePerm`,
     `Papers.arxiv_2204_01947.orbitCount_arcPerm_div_two_eq_orbitCount_edgePerm`).
3. **Self-paired cycles vs. permutation order parity and odd tournament automorphisms**:
   - `Papers.arxiv_2204_01947.exists_isSelfPairedArcOrbit_iff_even_orderOf` (Lemma
     ): `arcPerm g` has a self-paired arc orbit if and only if
     `orderOf g` is even;
   - `Papers.arxiv_2204_01947.odd_orderOf_mem_stabilizer_of_isTournament`,
     `Papers.arxiv_2204_01947.odd_orderOf_iso_of_isTournament`, and
     `Papers.arxiv_2204_01947.odd_card_iso_of_isTournament` (Corollary ):
     every automorphism of a finite tournament has odd order, and the automorphism group
     `D.Iso D` of a finite tournament has odd cardinality.
4. **Concrete `Fin 4` and `Fin 3` witnesses**:
   - `Papers.arxiv_2204_01947.orbitCount_arcPerm_finRotate_four` and
     `Papers.arxiv_2204_01947.isSelfPairedArcOrbit_finRotate_four` illustrating `finRotate 4` on
     `ArcPair (Fin 4)`;
   - `Papers.arxiv_2204_01947.odd_card_iso_cycTournamentFinThree` illustrating odd automorphism
     group cardinality on `Digraph.cycTournamentFinThree`.

## Main declarations

- `Papers.arxiv_2204_01947.ArcPair`, `Papers.arxiv_2204_01947.ArcPair.rev`,
  `Papers.arxiv_2204_01947.ArcPair.toEdgePair`, `Papers.arxiv_2204_01947.arcPerm`,
  `Papers.arxiv_2204_01947.arcPermHom`
- `Papers.arxiv_2204_01947.revArcOrbit`, `Papers.arxiv_2204_01947.IsSelfPairedArcOrbit`,
  `Papers.arxiv_2204_01947.arcOrbitToEdgeOrbit`,
  `Papers.arxiv_2204_01947.even_minimalPeriod_of_isSelfPairedArcOrbit`,
  `Papers.arxiv_2204_01947.orbitCount_arcPerm_eq_two_mul_orbitCount_edgePerm`,
  `Papers.arxiv_2204_01947.orbitCount_arcPerm_div_two_eq_orbitCount_edgePerm`
- `Papers.arxiv_2204_01947.exists_isSelfPairedArcOrbit_iff_even_orderOf`
- `Papers.arxiv_2204_01947.odd_orderOf_mem_stabilizer_of_isTournament`,
  `Papers.arxiv_2204_01947.odd_orderOf_iso_of_isTournament`,
  `Papers.arxiv_2204_01947.instFintypeDigraphIso`,
  `Papers.arxiv_2204_01947.odd_card_iso_of_isTournament`
- `Papers.arxiv_2204_01947.orbitCount_arcPerm_finRotate_four`,
  `Papers.arxiv_2204_01947.isSelfPairedArcOrbit_finRotate_four`,
  `Papers.arxiv_2204_01947.odd_card_iso_cycTournamentFinThree`

## Source correspondence

- `tournaments-arxiv.tex` (`arXiv:2204.01947`), Section 3:
  - Arc set `A_n`, `g_A`, reversal `\overline{a}`, and `e(a)`:
    `Papers.arxiv_2204_01947.ArcPair`, `Papers.arxiv_2204_01947.arcPerm`,
    `Papers.arxiv_2204_01947.ArcPair.rev`, `Papers.arxiv_2204_01947.ArcPair.toEdgePair`.
  - Self-paired cycles and undirected image: `Papers.arxiv_2204_01947.revArcOrbit`,
    `Papers.arxiv_2204_01947.IsSelfPairedArcOrbit`,
    `Papers.arxiv_2204_01947.arcOrbitToEdgeOrbit`,
    `Papers.arxiv_2204_01947.even_minimalPeriod_of_isSelfPairedArcOrbit`,
    `Papers.arxiv_2204_01947.orbitCount_arcPerm_eq_two_mul_orbitCount_edgePerm`.
  - Four-vertex example `(1, 2, 3, 4)`:
    `Papers.arxiv_2204_01947.orbitCount_arcPerm_finRotate_four`,
    `Papers.arxiv_2204_01947.isSelfPairedArcOrbit_finRotate_four`.
  - Lemma :
    `Papers.arxiv_2204_01947.exists_isSelfPairedArcOrbit_iff_even_orderOf`.
  - Corollary :
    `Papers.arxiv_2204_01947.odd_orderOf_mem_stabilizer_of_isTournament`,
    `Papers.arxiv_2204_01947.odd_orderOf_iso_of_isTournament`,
    `Papers.arxiv_2204_01947.odd_card_iso_of_isTournament`, with concrete witness
    `Papers.arxiv_2204_01947.odd_card_iso_cycTournamentFinThree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_01947

open scoped Papers.arxiv_2204_01947

section ArcPair

variable {V : Type*}

/-- Ordered pairs `(u, v)` of distinct vertices of `V`, representing all possible directed arcs
of a loopless digraph on `V`. -/
abbrev ArcPair (V : Type*) : Type _ := {a : V × V // a.1 ≠ a.2}

/-- Reversal of an ordered distinct vertex pair, sending `(u, v)` to `(v, u)`. -/
def ArcPair.rev (a : ArcPair V) : ArcPair V :=
  ⟨(a.1.2, a.1.1), a.2.symm⟩

/-- Definitional unfolding of `ArcPair.rev`. -/
lemma ArcPair.rev_def (a : ArcPair V) :
    a.rev = ⟨(a.1.2, a.1.1), a.2.symm⟩ := by rfl

/-- First coordinate of a reversed arc pair equals the second coordinate of the original pair. -/
theorem ArcPair.rev_fst (a : ArcPair V) : (a.rev.1).1 = a.1.2 := by rfl

/-- Second coordinate of a reversed arc pair equals the first coordinate of the original pair. -/
theorem ArcPair.rev_snd (a : ArcPair V) : (a.rev.1).2 = a.1.1 := by rfl

/-- Reversing an arc pair twice recovers the original arc pair. -/
theorem ArcPair.rev_rev (a : ArcPair V) : a.rev.rev = a :=
  Subtype.ext rfl

/-- An arc pair is never equal to its reversal because its endpoints are distinct. -/
theorem ArcPair.rev_ne_self (a : ArcPair V) : a.rev ≠ a :=
  fun h ↦ a.2 (congrArg (fun x : ArcPair V ↦ x.1.1) h).symm

/-- An arc pair is never equal to its reversal. -/
theorem ArcPair.ne_rev_self (a : ArcPair V) : a ≠ a.rev :=
  a.rev_ne_self.symm

/-- Reversal of arc pairs is an involution. -/
theorem ArcPair.rev_involutive : Function.Involutive (ArcPair.rev (V := V)) :=
  ArcPair.rev_rev

/-- Reversal of arc pairs is injective. -/
theorem ArcPair.rev_injective : Function.Injective (ArcPair.rev (V := V)) :=
  ArcPair.rev_involutive.injective

/-- Two arc pairs have equal reversals if and only if they are equal. -/
theorem ArcPair.rev_inj {a b : ArcPair V} : a.rev = b.rev ↔ a = b :=
  ArcPair.rev_injective.eq_iff

/-- Projection of an ordered arc pair `(u, v)` to the unordered edge pair `{u, v}`. -/
def ArcPair.toEdgePair (a : ArcPair V) : EdgePair V :=
  ⟨s(a.1.1, a.1.2), Sym2.mk_isDiag_iff.not.mpr a.2⟩

/-- Definitional unfolding of `ArcPair.toEdgePair`. -/
lemma ArcPair.toEdgePair_def (a : ArcPair V) :
    a.toEdgePair = ⟨s(a.1.1, a.1.2), Sym2.mk_isDiag_iff.not.mpr a.2⟩ := by rfl

/-- Underlying unordered pair of `a.toEdgePair`. -/
theorem ArcPair.toEdgePair_val (a : ArcPair V) : a.toEdgePair.1 = s(a.1.1, a.1.2) := by rfl

/-- Reversing an arc pair preserves its underlying unordered edge pair. -/
theorem ArcPair.toEdgePair_rev (a : ArcPair V) : a.rev.toEdgePair = a.toEdgePair :=
  Subtype.ext Sym2.eq_swap

/-- Two arc pairs map to the same edge pair if and only if they are equal or mutually reverse. -/
theorem ArcPair.toEdgePair_eq_iff {a b : ArcPair V} :
    a.toEdgePair = b.toEdgePair ↔ a = b ∨ a = b.rev := by
  rw [← Subtype.coe_inj]
  simp only [toEdgePair_val, Sym2.eq_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (Subtype.ext (Prod.ext h1 h2))
    · exact Or.inr (Subtype.ext (Prod.ext h1 h2))
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- Every unordered distinct vertex pair lifts to at least one ordered arc pair. -/
theorem ArcPair.toEdgePair_surjective :
    Function.Surjective (ArcPair.toEdgePair (V := V)) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v => exact ⟨⟨(u, v), Sym2.mk_isDiag_iff.not.mp he⟩, rfl⟩

end ArcPair

attribute [scoped simp, scoped grind =]
  ArcPair.rev_fst ArcPair.rev_snd ArcPair.rev_rev ArcPair.rev_inj
  ArcPair.toEdgePair_val ArcPair.toEdgePair_rev ArcPair.toEdgePair_eq_iff

attribute [scoped simp] ArcPair.rev_ne_self ArcPair.ne_rev_self

section ArcPerm

variable {V : Type*}

/-- The permutation of ordered distinct vertex pairs `ArcPair V` induced by `g : Equiv.Perm V`. -/
def arcPerm (g : Equiv.Perm V) : Equiv.Perm (ArcPair V) where
  toFun a := ⟨(g a.1.1, g a.1.2), g.injective.ne a.2⟩
  invFun a := ⟨(g⁻¹ a.1.1, g⁻¹ a.1.2), g⁻¹.injective.ne a.2⟩
  left_inv a := Subtype.ext (Prod.ext (g.symm_apply_apply a.1.1) (g.symm_apply_apply a.1.2))
  right_inv a := Subtype.ext (Prod.ext (g.apply_symm_apply a.1.1) (g.apply_symm_apply a.1.2))

/-- Definitional unfolding of `arcPerm`. -/
lemma arcPerm_def (g : Equiv.Perm V) :
    arcPerm g =
      ⟨fun a ↦ ⟨(g a.1.1, g a.1.2), g.injective.ne a.2⟩,
       fun a ↦ ⟨(g⁻¹ a.1.1, g⁻¹ a.1.2), g⁻¹.injective.ne a.2⟩,
       fun a ↦ Subtype.ext (Prod.ext (g.symm_apply_apply a.1.1) (g.symm_apply_apply a.1.2)),
       fun a ↦ Subtype.ext (Prod.ext (g.apply_symm_apply a.1.1) (g.apply_symm_apply a.1.2))⟩ := by
  rfl

/-- Applying `arcPerm g` to an arc pair `(u, v)` yields `(g u, g v)`. -/
@[scoped simp]
theorem arcPerm_apply (g : Equiv.Perm V) (a : ArcPair V) :
    arcPerm g a = ⟨(g a.1.1, g a.1.2), g.injective.ne a.2⟩ := by rfl

/-- The identity vertex permutation induces the identity permutation on `ArcPair V`. -/
@[scoped simp]
theorem arcPerm_one : arcPerm (1 : Equiv.Perm V) = 1 :=
  Equiv.Perm.ext fun _ ↦ Subtype.ext rfl

/-- `arcPerm` preserves permutation multiplication. -/
theorem arcPerm_mul (g₁ g₂ : Equiv.Perm V) :
    arcPerm (g₁ * g₂) = arcPerm g₁ * arcPerm g₂ :=
  Equiv.Perm.ext fun _ ↦ Subtype.ext rfl

/-- Inverting `arcPerm g` agrees with `arcPerm g⁻¹`. -/
@[scoped simp]
theorem arcPerm_inv (g : Equiv.Perm V) : (arcPerm g)⁻¹ = arcPerm g⁻¹ :=
  Equiv.Perm.ext fun _ ↦ rfl

/-- Group homomorphism `Equiv.Perm V →* Equiv.Perm (ArcPair V)` induced by vertex permutations. -/
def arcPermHom (V : Type*) : Equiv.Perm V →* Equiv.Perm (ArcPair V) where
  toFun := arcPerm
  map_one' := arcPerm_one
  map_mul' := arcPerm_mul

/-- Definitional unfolding of `arcPermHom`. -/
lemma arcPermHom_def (V : Type*) :
    arcPermHom V = { toFun := arcPerm, map_one' := arcPerm_one, map_mul' := arcPerm_mul } := by
  rfl

/-- Applying `arcPermHom V` to `g` yields `arcPerm g`. -/
@[scoped simp]
theorem arcPermHom_apply (g : Equiv.Perm V) : arcPermHom V g = arcPerm g := by rfl

/-- `arcPerm g` commutes with arc reversal. -/
theorem arcPerm_rev (g : Equiv.Perm V) (a : ArcPair V) :
    arcPerm g a.rev = (arcPerm g a).rev :=
  Subtype.ext rfl

/-- `ArcPair.toEdgePair` intertwines `arcPerm g` with `edgePerm g`. -/
theorem toEdgePair_arcPerm (g : Equiv.Perm V) (a : ArcPair V) :
    (arcPerm g a).toEdgePair = edgePerm g a.toEdgePair :=
  Subtype.ext (by simp)

/-- Natural powers of `arcPerm g` coincide with `arcPerm (g ^ k)`. -/
theorem arcPerm_pow (g : Equiv.Perm V) (k : ℕ) :
    arcPerm g ^ k = arcPerm (g ^ k) :=
  (map_pow (arcPermHom V) g k).symm

/-- Integer powers of `arcPerm g` coincide with `arcPerm (g ^ k)`. -/
theorem arcPerm_zpow (g : Equiv.Perm V) (k : ℤ) :
    arcPerm g ^ k = arcPerm (g ^ k) :=
  (map_zpow (arcPermHom V) g k).symm

/-- Applying `(arcPerm g) ^ k` agrees with `arcPerm (g ^ k)`. -/
theorem arcPerm_pow_apply (g : Equiv.Perm V) (k : ℕ) (a : ArcPair V) :
    (arcPerm g ^ k) a = arcPerm (g ^ k) a := by
  rw [arcPerm_pow]

/-- Applying `(arcPerm g) ^ k` for `k : ℤ` agrees with `arcPerm (g ^ k)`. -/
theorem arcPerm_zpow_apply (g : Equiv.Perm V) (k : ℤ) (a : ArcPair V) :
    (arcPerm g ^ k) a = arcPerm (g ^ k) a := by
  rw [arcPerm_zpow]

/-- Natural powers of `arcPerm g` commute with arc reversal. -/
theorem arcPerm_pow_rev (g : Equiv.Perm V) (k : ℕ) (a : ArcPair V) :
    (arcPerm g ^ k) a.rev = ((arcPerm g ^ k) a).rev := by
  rw [arcPerm_pow_apply, arcPerm_pow_apply, arcPerm_rev]

/-- Integer powers of `arcPerm g` commute with arc reversal. -/
theorem arcPerm_zpow_rev (g : Equiv.Perm V) (k : ℤ) (a : ArcPair V) :
    (arcPerm g ^ k) a.rev = ((arcPerm g ^ k) a).rev := by
  rw [arcPerm_zpow_apply, arcPerm_zpow_apply, arcPerm_rev]

/-- Two reversed arc pairs lie in the same `arcPerm g`-cycle iff the original pairs do. -/
theorem sameCycle_arcPerm_rev_iff (g : Equiv.Perm V) {a b : ArcPair V} :
    (arcPerm g).SameCycle a.rev b.rev ↔ (arcPerm g).SameCycle a b := by
  constructor <;> rintro ⟨k, hk⟩
  · exact ⟨k, ArcPair.rev_injective (by rwa [← arcPerm_zpow_rev])⟩
  · exact ⟨k, by rw [arcPerm_zpow_rev, hk]⟩

/-- Arc pairs in the same `arcPerm g`-cycle project to edge pairs in the same `edgePerm g`-cycle. -/
theorem sameCycle_toEdgePair_of_sameCycle_arcPerm {g : Equiv.Perm V} {a b : ArcPair V}
    (h : (arcPerm g).SameCycle a b) :
    (edgePerm g).SameCycle a.toEdgePair b.toEdgePair := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k, ?_⟩
  rw [← edgePermHom_apply, ← map_zpow, edgePermHom_apply,
    ← toEdgePair_arcPerm, arcPerm_zpow_apply]

/-- Two arc pairs project to the same `edgePerm g`-cycle if and only if they lie in the same
`arcPerm g`-cycle up to reversing the second arc. -/
theorem sameCycle_edgePerm_toEdgePair_iff (g : Equiv.Perm V) (a b : ArcPair V) :
    (edgePerm g).SameCycle a.toEdgePair b.toEdgePair ↔
      (arcPerm g).SameCycle a b ∨ (arcPerm g).SameCycle a b.rev := by
  constructor
  · rintro ⟨k, hk⟩
    have hpow : (edgePerm g ^ k) a.toEdgePair = ((arcPerm g ^ k) a).toEdgePair := by
      rw [← edgePermHom_apply, ← map_zpow, edgePermHom_apply,
        ← toEdgePair_arcPerm, arcPerm_zpow_apply]
    rw [hpow, ArcPair.toEdgePair_eq_iff] at hk
    exact hk.imp (fun h ↦ ⟨k, h⟩) fun h ↦ ⟨k, h⟩
  · rintro (h | h)
    · exact sameCycle_toEdgePair_of_sameCycle_arcPerm h
    · simpa only [ArcPair.toEdgePair_rev] using sameCycle_toEdgePair_of_sameCycle_arcPerm h

end ArcPerm

section ArcOrbits

variable {V : Type*}

/-- Reversal action on `arcPerm g`-orbits, sending the cycle of `a` to the cycle of `a.rev`. -/
def revArcOrbit (g : Equiv.Perm V) :
    Quotient (Equiv.Perm.SameCycle.setoid (arcPerm g)) →
      Quotient (Equiv.Perm.SameCycle.setoid (arcPerm g)) :=
  Quotient.map ArcPair.rev fun _ _ h ↦ (sameCycle_arcPerm_rev_iff g).mpr h

/-- Definitional unfolding of `revArcOrbit`. -/
lemma revArcOrbit_def (g : Equiv.Perm V) :
    revArcOrbit g = Quotient.map ArcPair.rev fun _ _ h ↦ (sameCycle_arcPerm_rev_iff g).mpr h := by
  rfl

/-- Evaluating `revArcOrbit g` on the orbit of `a` yields the orbit of `a.rev`. -/
@[scoped simp]
theorem revArcOrbit_mk (g : Equiv.Perm V) (a : ArcPair V) :
    revArcOrbit g (Quotient.mk _ a) = Quotient.mk _ a.rev := by rfl

/-- Reversing an arc orbit twice recovers the original arc orbit. -/
@[scoped simp]
theorem revArcOrbit_revArcOrbit (g : Equiv.Perm V)
    (C : Quotient (Equiv.Perm.SameCycle.setoid (arcPerm g))) :
    revArcOrbit g (revArcOrbit g C) = C := by
  induction C using Quotient.inductionOn with
  | _ a => simp

/-- `revArcOrbit g` is an involution on the arc orbits of `arcPerm g`. -/
theorem revArcOrbit_involutive (g : Equiv.Perm V) : Function.Involutive (revArcOrbit g) :=
  revArcOrbit_revArcOrbit g

/-- An arc orbit `C` of `arcPerm g` is self-paired if reversing every arc in `C` yields `C`. -/
def IsSelfPairedArcOrbit (g : Equiv.Perm V)
    (C : Quotient (Equiv.Perm.SameCycle.setoid (arcPerm g))) : Prop :=
  revArcOrbit g C = C

/-- Definitional unfolding of `IsSelfPairedArcOrbit`. -/
lemma isSelfPairedArcOrbit_def (g : Equiv.Perm V)
    (C : Quotient (Equiv.Perm.SameCycle.setoid (arcPerm g))) :
    IsSelfPairedArcOrbit g C = (revArcOrbit g C = C) := by rfl

/-- Characterization of `IsSelfPairedArcOrbit` via equality with `revArcOrbit g C`. -/
@[scoped grind =]
theorem isSelfPairedArcOrbit_iff {g : Equiv.Perm V}
    {C : Quotient (Equiv.Perm.SameCycle.setoid (arcPerm g))} :
    IsSelfPairedArcOrbit g C ↔ revArcOrbit g C = C := by rfl

/-- An arc orbit containing `a` is self-paired if and only if `a` and `a.rev` lie in the same
cycle of `arcPerm g`. -/
@[scoped simp]
theorem isSelfPairedArcOrbit_mk_iff (g : Equiv.Perm V) (a : ArcPair V) :
    IsSelfPairedArcOrbit g (Quotient.mk _ a) ↔ (arcPerm g).SameCycle a a.rev := by
  rw [isSelfPairedArcOrbit_iff, revArcOrbit_mk, Quotient.eq]
  exact Equiv.Perm.sameCycle_comm

/-- Over a finite vertex type, the orbit of `a` under `arcPerm g` is self-paired if and only if
some natural power of `arcPerm g` maps `a` to `a.rev`. -/
theorem isSelfPairedArcOrbit_mk_iff_exists_pow [Finite V] (g : Equiv.Perm V) (a : ArcPair V) :
    IsSelfPairedArcOrbit g (Quotient.mk _ a) ↔ ∃ k : ℕ, (arcPerm g ^ k) a = a.rev := by
  rw [isSelfPairedArcOrbit_mk_iff]
  exact ⟨fun h ↦ h.exists_nat_pow_eq, fun ⟨k, hk⟩ ↦ ⟨k, by simpa using hk⟩⟩

/-- Any arc in a self-paired orbit of `arcPerm g` has even minimal period. -/
theorem even_minimalPeriod_of_isSelfPairedArcOrbit {g : Equiv.Perm V} {a : ArcPair V}
    (ha : IsSelfPairedArcOrbit g (Quotient.mk _ a)) :
    Even (Function.minimalPeriod (arcPerm g) a) := by
  set d := Function.minimalPeriod (arcPerm g) a
  obtain ⟨k, hk⟩ := (isSelfPairedArcOrbit_mk_iff g a).mp ha
  have h2k : (arcPerm g ^ (2 * k)) a = a := by
    rw [two_mul, zpow_add, Equiv.Perm.mul_apply, hk, arcPerm_zpow_rev, hk, ArcPair.rev_rev]
  have hdvd2k : (d : ℤ) ∣ 2 * k :=
    (Equiv.Perm.minimalPeriod_dvd_iff_zpow_eq (arcPerm g) a (2 * k)).mpr h2k
  have hndvd : ¬ ((d : ℤ) ∣ k) := by
    intro hdvd
    have ha_eq : (arcPerm g ^ k) a = a :=
      (Equiv.Perm.minimalPeriod_dvd_iff_zpow_eq (arcPerm g) a k).mp hdvd
    exact ArcPair.rev_ne_self a (hk.symm.trans ha_eq)
  by_contra hne
  rcases Nat.not_even_iff_odd.mp hne with ⟨m, hm⟩
  rw [hm] at hdvd2k hndvd
  rcases hdvd2k with ⟨q, hq⟩
  have hq_eq : q = 2 * (k - (m : ℤ) * q) := by
    calc
      q = (2 * (m : ℤ) + 1) * q - 2 * ((m : ℤ) * q) := by ring
      _ = ((2 * m + 1 : ℕ) : ℤ) * q - 2 * ((m : ℤ) * q) := by push_cast; ring
      _ = 2 * k - 2 * ((m : ℤ) * q) := by rw [← hq]
      _ = 2 * (k - (m : ℤ) * q) := by ring
  have hmul : 2 * k = 2 * (((2 * m + 1 : ℕ) : ℤ) * (k - (m : ℤ) * q)) := by
    calc
      2 * k = ((2 * m + 1 : ℕ) : ℤ) * q := hq
      _ = ((2 * m + 1 : ℕ) : ℤ) * (2 * (k - (m : ℤ) * q)) := by conv_lhs => rw [hq_eq]
      _ = 2 * (((2 * m + 1 : ℕ) : ℤ) * (k - (m : ℤ) * q)) := by ring
  exact hndvd ⟨k - (m : ℤ) * q, mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hmul⟩

/-- Undirected image map projecting each `arcPerm g`-orbit to its `edgePerm g`-orbit. -/
def arcOrbitToEdgeOrbit (g : Equiv.Perm V) :
    Quotient (Equiv.Perm.SameCycle.setoid (arcPerm g)) →
      Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) :=
  Quotient.map ArcPair.toEdgePair fun _ _ h ↦ sameCycle_toEdgePair_of_sameCycle_arcPerm h

/-- Definitional unfolding of `arcOrbitToEdgeOrbit`. -/
lemma arcOrbitToEdgeOrbit_def (g : Equiv.Perm V) :
    arcOrbitToEdgeOrbit g =
      Quotient.map ArcPair.toEdgePair fun _ _ h ↦ sameCycle_toEdgePair_of_sameCycle_arcPerm h := by
  rfl

/-- Evaluating `arcOrbitToEdgeOrbit g` on the orbit of `a` yields the orbit of `a.toEdgePair`. -/
@[scoped simp]
theorem arcOrbitToEdgeOrbit_mk (g : Equiv.Perm V) (a : ArcPair V) :
    arcOrbitToEdgeOrbit g (Quotient.mk _ a) = Quotient.mk _ a.toEdgePair := by rfl

/-- Reversing an arc orbit leaves its undirected edge-orbit image unchanged. -/
@[scoped simp]
theorem arcOrbitToEdgeOrbit_revArcOrbit (g : Equiv.Perm V)
    (C : Quotient (Equiv.Perm.SameCycle.setoid (arcPerm g))) :
    arcOrbitToEdgeOrbit g (revArcOrbit g C) = arcOrbitToEdgeOrbit g C := by
  induction C using Quotient.inductionOn with
  | _ a => simp

/-- Every `edgePerm g`-orbit arises as the undirected image of an `arcPerm g`-orbit. -/
theorem arcOrbitToEdgeOrbit_surjective (g : Equiv.Perm V) :
    Function.Surjective (arcOrbitToEdgeOrbit g) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ e =>
    obtain ⟨a, rfl⟩ := ArcPair.toEdgePair_surjective e
    exact ⟨Quotient.mk _ a, rfl⟩

/-- Two arc orbits have the same undirected edge-orbit image if and only if they are equal or
mutually reverse. -/
theorem arcOrbitToEdgeOrbit_eq_iff (g : Equiv.Perm V)
    (C₁ C₂ : Quotient (Equiv.Perm.SameCycle.setoid (arcPerm g))) :
    arcOrbitToEdgeOrbit g C₁ = arcOrbitToEdgeOrbit g C₂ ↔ C₁ = C₂ ∨ C₁ = revArcOrbit g C₂ := by
  induction C₁, C₂ using Quotient.inductionOn₂ with
  | _ a b =>
    simp only [arcOrbitToEdgeOrbit_mk, revArcOrbit_mk, Quotient.eq]
    exact sameCycle_edgePerm_toEdgePair_iff g a b

/-- When `arcPerm g` has no self-paired arc orbits, `arcPerm g` has exactly twice as many orbits
as `edgePerm g`. -/
theorem orbitCount_arcPerm_eq_two_mul_orbitCount_edgePerm {g : Equiv.Perm V}
    (hno : ∀ C, ¬ IsSelfPairedArcOrbit g C) :
    TauCeti.orbitCount (arcPerm g) = 2 * TauCeti.orbitCount (edgePerm g) := by
  let Q₁ := Quotient (Equiv.Perm.SameCycle.setoid (arcPerm g))
  let Q₂ := Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g))
  let sec : Q₂ → Q₁ := fun e ↦ (arcOrbitToEdgeOrbit_surjective g e).choose
  have hsec : ∀ e : Q₂, arcOrbitToEdgeOrbit g (sec e) = e :=
    fun e ↦ (arcOrbitToEdgeOrbit_surjective g e).choose_spec
  let f : Q₂ × Bool → Q₁ := fun p ↦ if p.2 then sec p.1 else revArcOrbit g (sec p.1)
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h
      have heq : e₁ = e₂ := by
        have hproj := congrArg (arcOrbitToEdgeOrbit g) h
        cases b₁ <;> cases b₂ <;> simpa [f, hsec] using hproj
      subst heq
      cases b₁ <;> cases b₂
      · rfl
      · change revArcOrbit g (sec e₁) = sec e₁ at h
        exact absurd (isSelfPairedArcOrbit_iff.mpr h) (hno (sec e₁))
      · change sec e₁ = revArcOrbit g (sec e₁) at h
        exact absurd (isSelfPairedArcOrbit_iff.mpr h.symm) (hno (sec e₁))
      · rfl
    · intro C
      let e := arcOrbitToEdgeOrbit g C
      have hmem : C = sec e ∨ C = revArcOrbit g (sec e) :=
        (arcOrbitToEdgeOrbit_eq_iff g C (sec e)).mp (hsec e).symm
      rcases hmem with hC | hC
      · exact ⟨(e, true), hC.symm⟩
      · exact ⟨(e, false), hC.symm⟩
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def,
    ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

/-- When `arcPerm g` has no self-paired arc orbits, the number of `edgePerm g`-orbits is half the
number of `arcPerm g`-orbits. -/
theorem orbitCount_arcPerm_div_two_eq_orbitCount_edgePerm {g : Equiv.Perm V}
    (hno : ∀ C, ¬ IsSelfPairedArcOrbit g C) :
    TauCeti.orbitCount (arcPerm g) / 2 = TauCeti.orbitCount (edgePerm g) := by
  rw [orbitCount_arcPerm_eq_two_mul_orbitCount_edgePerm hno]
  omega

end ArcOrbits

section SelfPairedAndTournamentAut

variable {V : Type*}

/-- On a finite vertex type `V`, `arcPerm g` has a self-paired arc orbit if and only if
`orderOf g` is even. -/
theorem exists_isSelfPairedArcOrbit_iff_even_orderOf [Finite V] (g : Equiv.Perm V) :
    (∃ C, IsSelfPairedArcOrbit g C) ↔ Even (orderOf g) := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨a, rfl⟩ := Quotient.exists_rep C
    have heven := even_minimalPeriod_of_isSelfPairedArcOrbit hC
    have hper_dvd : Function.minimalPeriod (arcPerm g) a ∣ orderOf (arcPerm g) :=
      Int.ofNat_dvd.mp ((Equiv.Perm.minimalPeriod_dvd_iff_zpow_eq (arcPerm g) a
        (orderOf (arcPerm g))).mpr (by simp [pow_orderOf_eq_one]))
    have hord_dvd : orderOf (arcPerm g) ∣ orderOf g := by
      simpa only [arcPermHom_apply] using orderOf_map_dvd (arcPermHom V) g
    exact even_iff_two_dvd.mpr
      (dvd_trans (even_iff_two_dvd.mp heven) (dvd_trans hper_dvd hord_dvd))
  · intro heven
    have hpos : 0 < orderOf g := orderOf_pos g
    rcases heven with ⟨m, hm⟩
    have hm_pos : 0 < m := by omega
    have hm_lt : m < orderOf g := by omega
    have hpow_ne : g ^ m ≠ 1 := by
      intro h1
      have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one h1
      exact Nat.not_lt_of_ge (Nat.le_of_dvd hm_pos hdvd) hm_lt
    have hex : ∃ u : V, (g ^ m) u ≠ u := by
      by_contra hall
      push Not at hall
      exact hpow_ne (Equiv.Perm.ext hall)
    obtain ⟨u, hu⟩ := hex
    let a : ArcPair V := ⟨(u, (g ^ m) u), hu.symm⟩
    refine ⟨Quotient.mk _ a, (isSelfPairedArcOrbit_mk_iff_exists_pow g a).mpr ⟨m, ?_⟩⟩
    have h2m : (g ^ m) ((g ^ m) u) = u := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← hm, pow_orderOf_eq_one, Equiv.Perm.one_apply]
    exact Subtype.ext (Prod.ext (by simp [a, arcPerm_pow_apply])
      (by simp [a, arcPerm_pow_apply, h2m]))

/-- Every permutation fixing a finite tournament `D` has odd order. -/
theorem odd_orderOf_mem_stabilizer_of_isTournament [Finite V] {D : Digraph V} (hD : D.IsTournament)
    {g : Equiv.Perm V} (hg : g • D = D) : Odd (orderOf g) := by
  rw [← Nat.not_even_iff_odd, ← exists_isSelfPairedArcOrbit_iff_even_orderOf]
  rintro ⟨C, hC⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep C
  have hsc : (arcPerm g).SameCycle a a.rev := (isSelfPairedArcOrbit_mk_iff g a).mp hC
  have hinv : ∀ b : ArcPair V, D.Adj (arcPerm g b).1.1 (arcPerm g b).1.2 = D.Adj b.1.1 b.1.2 := by
    intro b
    apply propext
    calc
      D.Adj (arcPerm g b).1.1 (arcPerm g b).1.2 ↔ D.Adj (g b.1.1) (g b.1.2) := by
        simp only [arcPerm_apply]
      _ ↔ (g • D).Adj (g b.1.1) (g b.1.2) := by rw [hg]
      _ ↔ D.Adj b.1.1 b.1.2 := digraph_perm_smul_adj_apply g D b.1.1 b.1.2
  have heq : D.Adj a.1.1 a.1.2 ↔ D.Adj a.1.2 a.1.1 := by
    simpa only [ArcPair.rev_fst, ArcPair.rev_snd] using
      (hsc.apply_eq_of_apply_eq (f := fun b : ArcPair V ↦ D.Adj b.1.1 b.1.2) hinv).to_iff
  have hnot := hD.adj_iff_not_adj a.2
  tauto

/-- Every digraph automorphism `φ : D.Iso D` of a finite tournament `D` has odd order. -/
theorem odd_orderOf_iso_of_isTournament [Finite V] {D : Digraph V} (hD : D.IsTournament)
    (φ : D.Iso D) : Odd (orderOf φ) := by
  let g := (stabilizerEquivDigraphIso D).symm φ
  have hg : orderOf φ = orderOf g.1 := by
    have hmul := MulEquiv.orderOf_eq (stabilizerEquivDigraphIso D) g
    rw [(stabilizerEquivDigraphIso D).apply_symm_apply φ] at hmul
    exact hmul.trans (Subgroup.orderOf_coe g).symm
  rw [hg]
  exact odd_orderOf_mem_stabilizer_of_isTournament hD g.2

/-- Any two digraphs on a finite vertex type have finitely many isomorphisms between them. -/
noncomputable scoped instance instFintypeDigraphIso [Finite V] (D E : Digraph V) :
    Fintype (D.Iso E) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun φ : D.Iso E ↦ φ.toEquiv) fun _ _ h ↦
    RelIso.ext fun v ↦ congrArg (fun e : V ≃ V ↦ e v) h)

/-- The automorphism group `D.Iso D` of a finite tournament `D` has odd cardinality. -/
theorem odd_card_iso_of_isTournament [Finite V] {D : Digraph V} (hD : D.IsTournament)
    [Fintype (D.Iso D)] : Odd (Fintype.card (D.Iso D)) := by
  rw [← Nat.not_even_iff_odd]
  intro heven
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨φ, hφ⟩ := exists_prime_orderOf_dvd_card (G := D.Iso D) 2 (even_iff_two_dvd.mp heven)
  have hodd := odd_orderOf_iso_of_isTournament hD φ
  rw [hφ] at hodd
  exact Nat.not_even_iff_odd.mpr hodd even_two

end SelfPairedAndTournamentAut

section Witnesses

/-- Concrete `Fin 4` example: the 4-cycle `finRotate 4` partitions `ArcPair (Fin 4)` into `3`
orbits. -/
theorem orbitCount_arcPerm_finRotate_four :
    TauCeti.orbitCount (arcPerm (finRotate 4)) = 3 := by
  let σ := arcPerm (finRotate 4)
  let orb : ArcPair (Fin 4) → Fin 3 := fun a ↦
    if a.1.2 = finRotate 4 a.1.1 then 0
    else if a.1.1 = finRotate 4 a.1.2 then 1
    else 2
  have horb : ∀ a : ArcPair (Fin 4), orb (σ a) = orb a := by
    rintro ⟨⟨u, v⟩, huv⟩
    fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | simp [orb, σ]
  let a01 : ArcPair (Fin 4) := ⟨(0, 1), by decide⟩
  let a10 : ArcPair (Fin 4) := ⟨(1, 0), by decide⟩
  let a02 : ArcPair (Fin 4) := ⟨(0, 2), by decide⟩
  have hz0 : ∀ x : ArcPair (Fin 4), (σ ^ (0 : ℤ)) x = x := fun _ ↦ rfl
  have hz1 : ∀ x : ArcPair (Fin 4), (σ ^ (1 : ℤ)) x = σ x := fun x ↦ by rw [zpow_one]
  have hz2 : ∀ x : ArcPair (Fin 4), (σ ^ (2 : ℤ)) x = σ (σ x) := fun x ↦ by
    rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  have hz3 : ∀ x : ArcPair (Fin 4), (σ ^ (3 : ℤ)) x = σ (σ (σ x)) := fun x ↦ by
    rw [show (3 : ℤ) = 1 + (1 + 1) from rfl, zpow_add, zpow_add, zpow_one,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have hbij : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ Fin 3 :=
    { toFun := Quotient.lift orb fun _ _ h ↦ h.apply_eq_of_apply_eq horb
      invFun := fun i ↦ match i with
        | 0 => Quotient.mk _ a01
        | 1 => Quotient.mk _ a10
        | 2 => Quotient.mk _ a02
      left_inv := fun q ↦ Quotient.inductionOn q fun a ↦ by
        rcases a with ⟨⟨u, v⟩, huv⟩
        fin_cases u <;> fin_cases v <;>
          first
          | exact absurd rfl huv
          | exact Quotient.sound ⟨(0 : ℤ), Subtype.ext (by rw [hz0]; rfl)⟩
          | exact Quotient.sound ⟨(1 : ℤ),
              Subtype.ext (by rw [hz1]; dsimp [σ, a01, a10, a02]; decide)⟩
          | exact Quotient.sound ⟨(2 : ℤ),
              Subtype.ext (by rw [hz2]; dsimp [σ, a01, a10, a02]; decide)⟩
          | exact Quotient.sound ⟨(3 : ℤ),
              Subtype.ext (by rw [hz3]; dsimp [σ, a01, a10, a02]; decide)⟩
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  rw [TauCeti.orbitCount_def, Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Concrete `Fin 4` self-paired vs. non-self-paired witness: under `finRotate 4`, the arc
`(0, 2)` generates a self-paired orbit while `(0, 1)` does not. -/
theorem isSelfPairedArcOrbit_finRotate_four :
    IsSelfPairedArcOrbit (finRotate 4)
        (Quotient.mk _ (⟨(0, 2), by decide⟩ : ArcPair (Fin 4))) ∧
      ¬ IsSelfPairedArcOrbit (finRotate 4)
        (Quotient.mk _ (⟨(0, 1), by decide⟩ : ArcPair (Fin 4))) := by
  constructor
  · rw [isSelfPairedArcOrbit_mk_iff]
    refine ⟨(2 : ℤ), Subtype.ext ?_⟩
    rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    decide
  · rw [isSelfPairedArcOrbit_mk_iff]
    intro hsc
    let p : ArcPair (Fin 4) → Bool := fun a ↦ decide (a.1.2 = finRotate 4 a.1.1)
    have hp : ∀ a : ArcPair (Fin 4), p (arcPerm (finRotate 4) a) = p a := by
      rintro ⟨⟨u, v⟩, huv⟩
      fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | simp [p]
    have heq : p ⟨(0, 1), by decide⟩ = p (ArcPair.rev ⟨(0, 1), by decide⟩) :=
      hsc.apply_eq_of_apply_eq hp
    revert heq
    decide

/-- Concrete `Fin 3` witness: the cyclic 3-tournament `cycTournamentFinThree` has an automorphism
group of odd cardinality. -/
theorem odd_card_iso_cycTournamentFinThree :
    Odd (Fintype.card (Digraph.cycTournamentFinThree.Iso Digraph.cycTournamentFinThree)) :=
  odd_card_iso_of_isTournament Digraph.isTournament_cycTournamentFinThree

end Witnesses

end Papers.arxiv_2204_01947
