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

public import Papers.arxiv_2204_01947.ArcOrbits

/-!
# Counting Unlabelled Tournaments

This module formalizes the unlabelled tournament enumeration formula from Royle, Praeger, Glasby,
Freedman, and Devillers, *Tournaments and Even Graphs are Equinumerous*
(`tournaments-arxiv.tex`, Section 3, Theorem
and Eq. `\eqref{exp:tourn}`), inside `Papers.arxiv_2204_01947`:

1. **Permutation action and tournament isomorphism classes**:
   - `Papers.arxiv_2204_01947.instMulActionPermTournament`: scoped left action of
     `Equiv.Perm V` on `{D : Digraph V // D.IsTournament}`, with `perm_smul_tournament_def` and
     `coe_perm_smul_tournament`;
   - `Papers.arxiv_2204_01947.TournamentIsoClass`,
     `Papers.arxiv_2204_01947.nonempty_iso_iff_tournamentOrbitRel`,
     `Papers.arxiv_2204_01947.tournamentIsoClass_mk_eq_iff`, and
     `Papers.arxiv_2204_01947.tournamentIsoClassEquiv`: isomorphism classes of tournaments and
     canonical equivalence with the tournament locus of `DigraphIsoClass V`.
2. **Fixed tournaments under even- and odd-order permutations**:
   - `Papers.arxiv_2204_01947.isEmpty_fixedBy_tournament_of_even_orderOf` and
     `Papers.arxiv_2204_01947.card_fixedBy_tournament_of_even_orderOf`: even-order permutations
     fix `0` tournaments;
   - `Papers.arxiv_2204_01947.arcOrbitSection`,
     `Papers.arxiv_2204_01947.fixedByTournamentEquiv`,
     `Papers.arxiv_2204_01947.card_fixedBy_tournament_of_odd_orderOf`, and
     `Papers.arxiv_2204_01947.card_fixedBy_tournament_of_odd_orderOf_arcPerm`: odd-order
     permutations fix `2 ^ o(edgePerm g) = 2 ^ (o(arcPerm g) / 2)` tournaments.
3. **Unlabelled tournament counting formulas**:
   - `Papers.arxiv_2204_01947.oddOrderPerms`,
     `Papers.arxiv_2204_01947.card_tournamentIsoClass_mul_factorial`,
     `Papers.arxiv_2204_01947.card_tournamentIsoClass_eq_average`, and
     `Papers.arxiv_2204_01947.card_tournamentIsoClass_eq_average_fin`:
     `|TournamentIsoClass V| = (1 / |V|!) * ∑ g ∈ oddOrderPerms V, 2 ^ o(edgePerm g)`.

## Main declarations

- `Papers.arxiv_2204_01947.instMulActionPermTournament`,
  `Papers.arxiv_2204_01947.TournamentIsoClass`,
  `Papers.arxiv_2204_01947.tournamentIsoClassEquiv`
- `Papers.arxiv_2204_01947.isEmpty_fixedBy_tournament_of_even_orderOf`,
  `Papers.arxiv_2204_01947.card_fixedBy_tournament_of_even_orderOf`,
  `Papers.arxiv_2204_01947.arcOrbitSection`, `Papers.arxiv_2204_01947.fixedByTournamentEquiv`,
  `Papers.arxiv_2204_01947.card_fixedBy_tournament_of_odd_orderOf`,
  `Papers.arxiv_2204_01947.card_fixedBy_tournament_of_odd_orderOf_arcPerm`
- `Papers.arxiv_2204_01947.oddOrderPerms`,
  `Papers.arxiv_2204_01947.card_tournamentIsoClass_mul_factorial`,
  `Papers.arxiv_2204_01947.card_tournamentIsoClass_eq_average`,
  `Papers.arxiv_2204_01947.card_tournamentIsoClass_eq_average_fin`

## Source correspondence

- `tournaments-arxiv.tex` (`arXiv:2204.01947`), Section 3,
  Theorem  and Eq. `\eqref{exp:tourn}`:
  - `Papers.arxiv_2204_01947.card_fixedBy_tournament_of_even_orderOf`
  - `Papers.arxiv_2204_01947.card_fixedBy_tournament_of_odd_orderOf`
  - `Papers.arxiv_2204_01947.card_tournamentIsoClass_mul_factorial`
  - `Papers.arxiv_2204_01947.card_tournamentIsoClass_eq_average`
  - `Papers.arxiv_2204_01947.card_tournamentIsoClass_eq_average_fin`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_01947

open scoped Papers.arxiv_2204_01947

section TournamentEnumeration

variable {V : Type*}

/-- Left permutation action of `Equiv.Perm V` on the subtype of tournaments on `V`. -/
scoped instance instMulActionPermTournament :
    MulAction (Equiv.Perm V) {D : Digraph V // D.IsTournament} where
  smul g D := ⟨g • D.1, (perm_smul_isTournament_iff g D.1).mpr D.2⟩
  one_smul D := Subtype.ext (one_smul (Equiv.Perm V) D.1)
  mul_smul g₁ g₂ D := Subtype.ext (mul_smul g₁ g₂ D.1)

/-- Definitional unfolding of the permutation action on tournaments. -/
lemma perm_smul_tournament_def (g : Equiv.Perm V) (D : {D : Digraph V // D.IsTournament}) :
    g • D = ⟨g • D.1, (perm_smul_isTournament_iff g D.1).mpr D.2⟩ := rfl

/-- Coercing `g • D` from `{D : Digraph V // D.IsTournament}` to `Digraph V` commutes with the
permutation action. -/
@[scoped simp, scoped grind =]
theorem coe_perm_smul_tournament (g : Equiv.Perm V) (D : {D : Digraph V // D.IsTournament}) :
    ((g • D : {D : Digraph V // D.IsTournament}) : Digraph V) = g • D.1 := rfl

/-- Isomorphism classes (unlabelled tournaments) on `V` as `Equiv.Perm V`-orbits on
`{D : Digraph V // D.IsTournament}`. -/
abbrev TournamentIsoClass (V : Type*) : Type _ :=
  MulAction.orbitRel.Quotient (Equiv.Perm V) {D : Digraph V // D.IsTournament}

/-- Noncomputable finiteness of `MulAction.fixedBy {D : Digraph V // D.IsTournament} g` over a
finite vertex type. -/
noncomputable scoped instance instFintypeFixedByTournament [Fintype V] (g : Equiv.Perm V) :
    Fintype (MulAction.fixedBy {D : Digraph V // D.IsTournament} g) := Fintype.ofFinite _

/-- Noncomputable finiteness of `TournamentIsoClass V` over a finite vertex type. -/
noncomputable scoped instance instFintypeTournamentIsoClass [Fintype V] :
    Fintype (TournamentIsoClass V) := Fintype.ofFinite _

/-- Two tournaments on `V` are isomorphic if and only if they lie in the same `Equiv.Perm V`-orbit
of `{D : Digraph V // D.IsTournament}`. -/
theorem nonempty_iso_iff_tournamentOrbitRel {D E : {D : Digraph V // D.IsTournament}} :
    Nonempty (D.1.Iso E.1) ↔
      MulAction.orbitRel (Equiv.Perm V) {D : Digraph V // D.IsTournament} D E :=
  (nonempty_digraphIso_iff_orbitRel (D := D.1) (E := E.1)).trans
    ⟨fun ⟨g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩, fun ⟨g, hg⟩ ↦ ⟨g, congrArg Subtype.val hg⟩⟩

/-- Two tournaments represent the same `TournamentIsoClass V` element if and only if their
underlying digraphs are isomorphic. -/
theorem tournamentIsoClass_mk_eq_iff {D E : {D : Digraph V // D.IsTournament}} :
    (Quotient.mk (MulAction.orbitRel (Equiv.Perm V) {D : Digraph V // D.IsTournament}) D :
        TournamentIsoClass V) =
      Quotient.mk _ E ↔ Nonempty (D.1.Iso E.1) :=
  Quotient.eq.trans nonempty_iso_iff_tournamentOrbitRel.symm

/-- Two digraphs in the same `Equiv.Perm V`-orbit have equal `IsTournament` predicates. -/
theorem orbitRel_isTournament_eq {D E : Digraph V}
    (h : MulAction.orbitRel (Equiv.Perm V) (Digraph V) D E) :
    D.IsTournament = E.IsTournament := by
  obtain ⟨g, rfl⟩ := h
  exact propext (perm_smul_isTournament_iff g E)

/-- Canonical equivalence identifying `TournamentIsoClass V` with the subtype of
`DigraphIsoClass V` consisting of tournament isomorphism classes. -/
def tournamentIsoClassEquiv (V : Type*) :
    TournamentIsoClass V ≃
      {q : DigraphIsoClass V //
        Quotient.liftOn' q Digraph.IsTournament fun _ _ h ↦ orbitRel_isTournament_eq h} where
  toFun := Quotient.lift (fun D ↦ ⟨Quotient.mk _ D.1, D.2⟩) fun _ _ ⟨g, hg⟩ ↦
    Subtype.ext (Quotient.sound ⟨g, congrArg Subtype.val hg⟩)
  invFun q := Quotient.hrecOn q.1 (fun D hD ↦ Quotient.mk _ ⟨D, hD⟩) (fun _ _ hab ↦
    Function.hfunext (orbitRel_isTournament_eq hab) fun _ _ _ ↦
      heq_of_eq (Quotient.sound (by obtain ⟨g, rfl⟩ := hab; exact ⟨g, rfl⟩))) q.2
  left_inv q := by
    obtain ⟨D, rfl⟩ := Quotient.exists_rep q
    rfl
  right_inv q := by
    rcases q with ⟨q, hq⟩
    obtain ⟨D, rfl⟩ := Quotient.exists_rep q
    rfl

/-- Evaluating `tournamentIsoClassEquiv V` on the tournament class of `D` yields the digraph
isomorphism class of `D.1`. -/
@[scoped simp]
theorem tournamentIsoClassEquiv_mk (D : {D : Digraph V // D.IsTournament}) :
    (tournamentIsoClassEquiv V (Quotient.mk _ D)).1 = Quotient.mk _ D.1 := by rfl

/-- Evaluating `(tournamentIsoClassEquiv V).symm` on the digraph class of a tournament `D` yields
its `TournamentIsoClass V` element. -/
@[scoped simp]
theorem tournamentIsoClassEquiv_symm_mk (D : Digraph V) (hD : D.IsTournament) :
    (tournamentIsoClassEquiv V).symm ⟨Quotient.mk _ D, hD⟩ = Quotient.mk _ ⟨D, hD⟩ := by rfl

/-- A permutation of even order on a finite vertex type fixes no tournaments. -/
theorem isEmpty_fixedBy_tournament_of_even_orderOf [Finite V] {g : Equiv.Perm V}
    (hg : Even (orderOf g)) :
    IsEmpty (MulAction.fixedBy {D : Digraph V // D.IsTournament} g) := by
  refine ⟨fun ⟨D, hfix⟩ ↦ ?_⟩
  have hD : g • D.1 = D.1 := congrArg Subtype.val hfix
  exact Nat.not_odd_iff_even.mpr hg (odd_orderOf_mem_stabilizer_of_isTournament D.2 hD)

/-- A permutation of even order on a finite vertex type has `0` fixed tournaments. -/
theorem card_fixedBy_tournament_of_even_orderOf [Fintype V] {g : Equiv.Perm V}
    (hg : Even (orderOf g)) :
    Fintype.card (MulAction.fixedBy {D : Digraph V // D.IsTournament} g) = 0 := by
  have := isEmpty_fixedBy_tournament_of_even_orderOf hg
  exact Fintype.card_eq_zero

/-- Chosen section sending each `edgePerm g`-orbit to a representative `arcPerm g`-orbit
projecting onto it under `arcOrbitToEdgeOrbit g`. -/
noncomputable def arcOrbitSection (g : Equiv.Perm V)
    (e : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g))) :
    Quotient (Equiv.Perm.SameCycle.setoid (arcPerm g)) :=
  (arcOrbitToEdgeOrbit_surjective g e).choose

/-- Definitional unfolding of `arcOrbitSection`. -/
lemma arcOrbitSection_def (g : Equiv.Perm V)
    (e : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g))) :
    arcOrbitSection g e = (arcOrbitToEdgeOrbit_surjective g e).choose := by rfl

/-- Applying `arcOrbitToEdgeOrbit g` to `arcOrbitSection g e` recovers `e`. -/
@[scoped simp]
theorem arcOrbitToEdgeOrbit_arcOrbitSection (g : Equiv.Perm V)
    (e : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g))) :
    arcOrbitToEdgeOrbit g (arcOrbitSection g e) = e :=
  (arcOrbitToEdgeOrbit_surjective g e).choose_spec

/-- In a digraph fixed by `g`, adjacency is invariant along `arcPerm g`-orbits. -/
lemma sameCycle_arcPerm_adj_iff {g : Equiv.Perm V} {D : Digraph V} (hfix : g • D = D)
    {a b : ArcPair V} (hab : (arcPerm g).SameCycle a b) :
    D.Adj a.1.1 a.1.2 ↔ D.Adj b.1.1 b.1.2 := by
  have hinv : ∀ x : ArcPair V, D.Adj (arcPerm g x).1.1 (arcPerm g x).1.2 = D.Adj x.1.1 x.1.2 := by
    intro x
    apply propext
    calc
      D.Adj (arcPerm g x).1.1 (arcPerm g x).1.2 ↔ D.Adj (g x.1.1) (g x.1.2) := by
        simp only [arcPerm_apply]
      _ ↔ (g • D).Adj (g x.1.1) (g x.1.2) := by rw [hfix]
      _ ↔ D.Adj x.1.1 x.1.2 := digraph_perm_smul_adj_apply g D x.1.1 x.1.2
  exact (hab.apply_eq_of_apply_eq (f := fun x : ArcPair V ↦ D.Adj x.1.1 x.1.2) hinv).to_iff

private noncomputable def fixedByTournamentInvDigraph (g : Equiv.Perm V)
    (c : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) → Bool) : Digraph V where
  Adj u v :=
    ∃ h : u ≠ v,
      Quotient.mk (Equiv.Perm.SameCycle.setoid (arcPerm g)) ⟨(u, v), h⟩ =
        if c (Quotient.mk _ (ArcPair.toEdgePair ⟨(u, v), h⟩))
        then arcOrbitSection g (Quotient.mk _ (ArcPair.toEdgePair ⟨(u, v), h⟩))
        else revArcOrbit g
          (arcOrbitSection g (Quotient.mk _ (ArcPair.toEdgePair ⟨(u, v), h⟩)))

private lemma fixedByTournamentInvDigraph_isTournament [Finite V] {g : Equiv.Perm V}
    (hg : Odd (orderOf g))
    (c : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) → Bool) :
    (fixedByTournamentInvDigraph g c).IsTournament := by
  classical
  have hno : ∀ C, ¬ IsSelfPairedArcOrbit g C := fun C hC ↦
    Nat.not_even_iff_odd.mpr hg ((exists_isSelfPairedArcOrbit_iff_even_orderOf g).mp ⟨C, hC⟩)
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun v ⟨h, _⟩ ↦ h rfl, fun u v hne ↦ ?_⟩
  let a : ArcPair V := ⟨(u, v), hne⟩
  let e := Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm g)) a.toEdgePair
  let rep := arcOrbitSection g e
  have hsplit : Quotient.mk _ a = rep ∨ Quotient.mk _ a = revArcOrbit g rep := by
    rw [← arcOrbitToEdgeOrbit_eq_iff g, arcOrbitToEdgeOrbit_mk]
    exact (arcOrbitToEdgeOrbit_arcOrbitSection g e).symm
  have hne_rep : revArcOrbit g rep ≠ rep :=
    fun h ↦ hno rep (isSelfPairedArcOrbit_iff.mpr h)
  have ha_rev_eq : (⟨(v, u), hne.symm⟩ : ArcPair V) = a.rev :=
    (ArcPair.rev_def a).symm
  have ha_rev :
      Quotient.mk (Equiv.Perm.SameCycle.setoid (arcPerm g)) (⟨(v, u), hne.symm⟩ : ArcPair V) =
        revArcOrbit g (Quotient.mk _ a) := by
    rw [ha_rev_eq, revArcOrbit_mk]
  have he_rev :
      Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm g))
          (ArcPair.toEdgePair ⟨(v, u), hne.symm⟩) = e := by
    rw [ha_rev_eq, ArcPair.toEdgePair_rev]
  dsimp only [fixedByTournamentInvDigraph]
  have hsnd :
      (∃ _ : v ≠ u,
        Quotient.mk (Equiv.Perm.SameCycle.setoid (arcPerm g)) ⟨(v, u), hne.symm⟩ =
          if c (Quotient.mk _ (ArcPair.toEdgePair ⟨(v, u), hne.symm⟩))
          then arcOrbitSection g (Quotient.mk _ (ArcPair.toEdgePair ⟨(v, u), hne.symm⟩))
          else revArcOrbit g
            (arcOrbitSection g (Quotient.mk _ (ArcPair.toEdgePair ⟨(v, u), hne.symm⟩)))) ↔
        revArcOrbit g (Quotient.mk _ a) = if c e then rep else revArcOrbit g rep := by
    rw [ha_rev, he_rev]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hne.symm, h⟩⟩
  have hfst :
      (∃ _ : u ≠ v,
        Quotient.mk (Equiv.Perm.SameCycle.setoid (arcPerm g)) ⟨(u, v), hne⟩ =
          if c (Quotient.mk _ (ArcPair.toEdgePair ⟨(u, v), hne⟩))
          then arcOrbitSection g (Quotient.mk _ (ArcPair.toEdgePair ⟨(u, v), hne⟩))
          else revArcOrbit g
            (arcOrbitSection g (Quotient.mk _ (ArcPair.toEdgePair ⟨(u, v), hne⟩)))) ↔
        Quotient.mk _ a = if c e then rep else revArcOrbit g rep :=
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hne, h⟩⟩
  rw [hfst, hsnd]
  cases hce : c e <;> rcases hsplit with h1 | h1 <;> simp [h1, hne_rep, hne_rep.symm]

private lemma fixedByTournamentInvDigraph_smul_eq (g : Equiv.Perm V)
    (c : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) → Bool) :
    g • fixedByTournamentInvDigraph g c = fixedByTournamentInvDigraph g c := by
  refine Digraph.ext (funext₂ fun u v ↦ propext ?_)
  rw [digraph_perm_smul_adj]
  dsimp only [fixedByTournamentInvDigraph]
  constructor
  · rintro ⟨h, hq⟩
    have hne : u ≠ v := fun heq ↦ h (by simp [heq])
    let a' : ArcPair V := ⟨(g⁻¹ u, g⁻¹ v), h⟩
    let a : ArcPair V := ⟨(u, v), hne⟩
    have hsc : (arcPerm g).SameCycle a' a := ⟨1, Subtype.ext (by simp [a', a])⟩
    have hq_arc :
        Quotient.mk (Equiv.Perm.SameCycle.setoid (arcPerm g)) ⟨(g⁻¹ u, g⁻¹ v), h⟩ =
          Quotient.mk _ ⟨(u, v), hne⟩ :=
      Quotient.sound hsc
    have hq_edge :
        Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm g))
            (ArcPair.toEdgePair ⟨(g⁻¹ u, g⁻¹ v), h⟩) =
          Quotient.mk _ (ArcPair.toEdgePair ⟨(u, v), hne⟩) :=
      Quotient.sound (sameCycle_toEdgePair_of_sameCycle_arcPerm hsc)
    refine ⟨hne, ?_⟩
    simpa only [hq_arc, hq_edge] using hq
  · rintro ⟨h, hq⟩
    have hne : g⁻¹ u ≠ g⁻¹ v := g⁻¹.injective.ne h
    let a' : ArcPair V := ⟨(g⁻¹ u, g⁻¹ v), hne⟩
    let a : ArcPair V := ⟨(u, v), h⟩
    have hsc : (arcPerm g).SameCycle a' a := ⟨1, Subtype.ext (by simp [a', a])⟩
    have hq_arc :
        Quotient.mk (Equiv.Perm.SameCycle.setoid (arcPerm g)) ⟨(g⁻¹ u, g⁻¹ v), hne⟩ =
          Quotient.mk _ ⟨(u, v), h⟩ :=
      Quotient.sound hsc
    have hq_edge :
        Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm g))
            (ArcPair.toEdgePair ⟨(g⁻¹ u, g⁻¹ v), hne⟩) =
          Quotient.mk _ (ArcPair.toEdgePair ⟨(u, v), h⟩) :=
      Quotient.sound (sameCycle_toEdgePair_of_sameCycle_arcPerm hsc)
    refine ⟨hne, ?_⟩
    simpa only [← hq_arc, ← hq_edge] using hq

private lemma fixedByTournamentEquiv_left_inv {g : Equiv.Perm V}
    (D : MulAction.fixedBy {D : Digraph V // D.IsTournament} g) :
    fixedByTournamentInvDigraph g
        (fun e ↦ @decide _ (Classical.propDecidable
          (D.1.1.Adj (arcOrbitSection g e).out.1.1 (arcOrbitSection g e).out.1.2))) =
      D.1.1 := by
  classical
  refine Digraph.ext (funext₂ fun u v ↦ propext ?_)
  have hfix : g • D.1.1 = D.1.1 := congrArg Subtype.val D.2
  dsimp only [fixedByTournamentInvDigraph]
  constructor
  · rintro ⟨h, hq⟩
    let a : ArcPair V := ⟨(u, v), h⟩
    let e := Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm g)) a.toEdgePair
    let rep := arcOrbitSection g e
    change Quotient.mk _ a =
      if decide (D.1.1.Adj rep.out.1.1 rep.out.1.2) then rep else revArcOrbit g rep at hq
    by_cases hadj : D.1.1.Adj rep.out.1.1 rep.out.1.2
    · have hq' : Quotient.mk _ a = rep := by
        simpa only [decide_eq_true hadj, ↓reduceIte] using hq
      have hsc : (arcPerm g).SameCycle a rep.out :=
        Quotient.exact (hq'.trans (Quotient.out_eq rep).symm)
      exact (sameCycle_arcPerm_adj_iff hfix hsc).mpr hadj
    · have hq' : Quotient.mk _ a = revArcOrbit g rep := by
        simpa only [decide_eq_false hadj, Bool.false_eq_true, ↓reduceIte] using hq
      have hsc : (arcPerm g).SameCycle a rep.out.rev := by
        rw [← Quotient.out_eq rep, revArcOrbit_mk] at hq'
        exact Quotient.exact hq'
      have hadj_rev : D.1.1.Adj (rep.out.rev).1.1 (rep.out.rev).1.2 := by
        simpa only [ArcPair.rev_fst, ArcPair.rev_snd] using
          (D.1.2.adj_iff_not_adj rep.out.2.symm).mpr hadj
      exact (sameCycle_arcPerm_adj_iff hfix hsc).mpr hadj_rev
  · intro huv
    have hne : u ≠ v := D.1.2.isLoopless.ne_of_adj huv
    let a : ArcPair V := ⟨(u, v), hne⟩
    let e := Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm g)) a.toEdgePair
    let rep := arcOrbitSection g e
    have hsplit : Quotient.mk _ a = rep ∨ Quotient.mk _ a = revArcOrbit g rep := by
      rw [← arcOrbitToEdgeOrbit_eq_iff g, arcOrbitToEdgeOrbit_mk]
      exact (arcOrbitToEdgeOrbit_arcOrbitSection g e).symm
    refine ⟨hne, ?_⟩
    change Quotient.mk _ a =
      if decide (D.1.1.Adj rep.out.1.1 rep.out.1.2) then rep else revArcOrbit g rep
    by_cases hadj : D.1.1.Adj rep.out.1.1 rep.out.1.2
    · simp only [decide_eq_true hadj, ↓reduceIte]
      rcases hsplit with h1 | h1
      · exact h1
      · have hsc : (arcPerm g).SameCycle a rep.out.rev := by
          rw [← Quotient.out_eq rep, revArcOrbit_mk] at h1
          exact Quotient.exact h1
        have hadj_rev : D.1.1.Adj rep.out.1.2 rep.out.1.1 := by
          simpa only [ArcPair.rev_fst, ArcPair.rev_snd] using
            (sameCycle_arcPerm_adj_iff hfix hsc).mp huv
        exact absurd hadj_rev ((D.1.2.adj_iff_not_adj rep.out.2).mp hadj)
    · simp only [decide_eq_false hadj, Bool.false_eq_true, ↓reduceIte]
      rcases hsplit with h1 | h1
      · have hsc : (arcPerm g).SameCycle a rep.out :=
          Quotient.exact (h1.trans (Quotient.out_eq rep).symm)
        exact absurd ((sameCycle_arcPerm_adj_iff hfix hsc).mp huv) hadj
      · exact h1

private lemma fixedByTournamentEquiv_right_inv [Finite V] {g : Equiv.Perm V}
    (hg : Odd (orderOf g))
    (c : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) → Bool)
    (e : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g))) :
    @decide _ (Classical.propDecidable
        ((fixedByTournamentInvDigraph g c).Adj (arcOrbitSection g e).out.1.1
          (arcOrbitSection g e).out.1.2)) = c e := by
  have hno : ∀ C, ¬ IsSelfPairedArcOrbit g C := fun C hC ↦
    Nat.not_even_iff_odd.mpr hg ((exists_isSelfPairedArcOrbit_iff_even_orderOf g).mp ⟨C, hC⟩)
  let rep := arcOrbitSection g e
  let a := rep.out
  have ha_mk : Quotient.mk (Equiv.Perm.SameCycle.setoid (arcPerm g)) a = rep :=
    Quotient.out_eq rep
  have ha_edge :
      Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm g)) a.toEdgePair = e := by
    calc
      Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm g)) a.toEdgePair
          = arcOrbitToEdgeOrbit g (Quotient.mk _ a) := (arcOrbitToEdgeOrbit_mk g a).symm
      _ = arcOrbitToEdgeOrbit g rep := by rw [ha_mk]
      _ = e := arcOrbitToEdgeOrbit_arcOrbitSection g e
  have hne_rep : revArcOrbit g rep ≠ rep :=
    fun h ↦ hno rep (isSelfPairedArcOrbit_iff.mpr h)
  rw [Bool.eq_iff_iff, @decide_eq_true_iff _ (Classical.propDecidable _)]
  dsimp only [fixedByTournamentInvDigraph]
  constructor
  · rintro ⟨h, hq⟩
    have ha_eq : (⟨(a.1.1, a.1.2), h⟩ : ArcPair V) = a := Subtype.ext rfl
    rw [ha_eq, ha_mk, ha_edge] at hq
    cases hce : c e
    · rw [hce] at hq
      change rep = revArcOrbit g rep at hq
      exact absurd hq.symm hne_rep
    · rfl
  · intro hce
    refine ⟨a.2, ?_⟩
    have ha_eq : (⟨(a.1.1, a.1.2), a.2⟩ : ArcPair V) = a := Subtype.ext rfl
    rw [ha_eq, ha_mk, ha_edge, hce]
    rfl

/-- For a permutation `g` of odd order on a finite vertex type `V`, tournaments fixed by `g`
correspond bijectively to Boolean colourings of the cycle orbits of `edgePerm g`. -/
noncomputable def fixedByTournamentEquiv [Finite V] {g : Equiv.Perm V} (hg : Odd (orderOf g)) :
    MulAction.fixedBy {D : Digraph V // D.IsTournament} g ≃
      (Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) → Bool) where
  toFun D e := by
    classical
    exact decide (D.1.1.Adj (arcOrbitSection g e).out.1.1 (arcOrbitSection g e).out.1.2)
  invFun c :=
    ⟨⟨{ Adj := fun u v ↦
          ∃ h : u ≠ v,
            Quotient.mk (Equiv.Perm.SameCycle.setoid (arcPerm g)) ⟨(u, v), h⟩ =
              if c (Quotient.mk _ (ArcPair.toEdgePair ⟨(u, v), h⟩))
              then arcOrbitSection g (Quotient.mk _ (ArcPair.toEdgePair ⟨(u, v), h⟩))
              else revArcOrbit g
                (arcOrbitSection g (Quotient.mk _ (ArcPair.toEdgePair ⟨(u, v), h⟩))) },
        by exact fixedByTournamentInvDigraph_isTournament hg c⟩,
      Subtype.ext (by exact fixedByTournamentInvDigraph_smul_eq g c)⟩
  left_inv D := Subtype.ext (Subtype.ext (by
    classical
    exact fixedByTournamentEquiv_left_inv D))
  right_inv c := funext fun e ↦ by exact fixedByTournamentEquiv_right_inv hg c e

/-- Evaluating `fixedByTournamentEquiv hg D` on an edge orbit `e` tests whether the chosen
representative arc `(arcOrbitSection g e).out` is an arc of `D`. -/
@[scoped simp]
theorem fixedByTournamentEquiv_apply [Finite V] {g : Equiv.Perm V} (hg : Odd (orderOf g))
    (D : MulAction.fixedBy {D : Digraph V // D.IsTournament} g)
    (e : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g))) :
    fixedByTournamentEquiv hg D e = true ↔
      D.1.1.Adj (arcOrbitSection g e).out.1.1 (arcOrbitSection g e).out.1.2 := by
  classical
  change decide (D.1.1.Adj (arcOrbitSection g e).out.1.1 (arcOrbitSection g e).out.1.2) = true ↔ _
  exact decide_eq_true_iff
    (p := D.1.1.Adj (arcOrbitSection g e).out.1.1 (arcOrbitSection g e).out.1.2)

/-- Adjacency in the tournament reconstructed by `(fixedByTournamentEquiv hg).symm c`. -/
@[scoped simp]
theorem fixedByTournamentEquiv_symm_apply_adj [Finite V] {g : Equiv.Perm V} (hg : Odd (orderOf g))
    (c : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) → Bool) (u v : V) :
    ((fixedByTournamentEquiv hg).symm c).1.1.Adj u v ↔
      ∃ h : u ≠ v,
        Quotient.mk (Equiv.Perm.SameCycle.setoid (arcPerm g)) ⟨(u, v), h⟩ =
          if c (Quotient.mk _ (ArcPair.toEdgePair ⟨(u, v), h⟩))
          then arcOrbitSection g (Quotient.mk _ (ArcPair.toEdgePair ⟨(u, v), h⟩))
          else revArcOrbit g
            (arcOrbitSection g (Quotient.mk _ (ArcPair.toEdgePair ⟨(u, v), h⟩))) := by
  rfl

/-- Number of tournaments on a finite vertex type `V` fixed by a permutation `g` of odd order. -/
theorem card_fixedBy_tournament_of_odd_orderOf [Fintype V] {g : Equiv.Perm V}
    (hg : Odd (orderOf g)) :
    Fintype.card (MulAction.fixedBy {D : Digraph V // D.IsTournament} g) =
      2 ^ TauCeti.orbitCount (edgePerm g) := by
  classical
  rw [Fintype.card_congr (fixedByTournamentEquiv hg), Fintype.card_fun, Fintype.card_bool,
    TauCeti.orbitCount_def, Nat.card_eq_fintype_card]

/-- Number of tournaments fixed by an odd-order permutation `g` expressed in terms of half the
number of `arcPerm g`-orbits. -/
theorem card_fixedBy_tournament_of_odd_orderOf_arcPerm [Fintype V] {g : Equiv.Perm V}
    (hg : Odd (orderOf g)) :
    Fintype.card (MulAction.fixedBy {D : Digraph V // D.IsTournament} g) =
      2 ^ (TauCeti.orbitCount (arcPerm g) / 2) := by
  have hno : ∀ C, ¬ IsSelfPairedArcOrbit g C := fun C hC ↦
    Nat.not_even_iff_odd.mpr hg ((exists_isSelfPairedArcOrbit_iff_even_orderOf g).mp ⟨C, hC⟩)
  rw [card_fixedBy_tournament_of_odd_orderOf hg,
    orbitCount_arcPerm_div_two_eq_orbitCount_edgePerm hno]

/-- Finset of all permutations of odd order on a finite decidable vertex type `V`. -/
noncomputable def oddOrderPerms (V : Type*) [Fintype V] [DecidableEq V] : Finset (Equiv.Perm V) :=
  @Finset.filter (Equiv.Perm V) (fun g ↦ Odd (orderOf g))
    (fun g ↦ Classical.propDecidable (Odd (orderOf g))) Finset.univ

/-- Definitional unfolding of `oddOrderPerms`. -/
lemma oddOrderPerms_def (V : Type*) [Fintype V] [DecidableEq V] :
    oddOrderPerms V = @Finset.filter (Equiv.Perm V) (fun g ↦ Odd (orderOf g))
      (fun g ↦ Classical.propDecidable (Odd (orderOf g))) Finset.univ := by rfl

/-- Membership in `oddOrderPerms V` is equivalent to having odd order. -/
@[scoped simp, scoped grind =]
theorem mem_oddOrderPerms {V : Type*} [Fintype V] [DecidableEq V] {g : Equiv.Perm V} :
    g ∈ oddOrderPerms V ↔ Odd (orderOf g) := by
  classical
  simp [oddOrderPerms]

/-- Counting unlabelled tournaments (integer product form): `|TournamentIsoClass V| * |V|!` equals
the sum over odd-order permutations `g ∈ oddOrderPerms V` of `2 ^ o(edgePerm g)`. -/
theorem card_tournamentIsoClass_mul_factorial [Fintype V] [DecidableEq V] :
    Fintype.card (TournamentIsoClass V) * (Fintype.card V).factorial =
      ∑ g ∈ oddOrderPerms V, 2 ^ TauCeti.orbitCount (edgePerm g) := by
  classical
  calc
    Fintype.card (TournamentIsoClass V) * (Fintype.card V).factorial
        = Fintype.card (TournamentIsoClass V) * Fintype.card (Equiv.Perm V) := by
            rw [Fintype.card_perm]
    _ = ∑ g : Equiv.Perm V,
          Fintype.card (MulAction.fixedBy {D : Digraph V // D.IsTournament} g) :=
          (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
            (Equiv.Perm V) {D : Digraph V // D.IsTournament}).symm
    _ = ∑ g ∈ oddOrderPerms V,
          Fintype.card (MulAction.fixedBy {D : Digraph V // D.IsTournament} g) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ ?_).symm
          rw [mem_oddOrderPerms, Nat.not_odd_iff_even] at hg
          exact card_fixedBy_tournament_of_even_orderOf hg
    _ = ∑ g ∈ oddOrderPerms V, 2 ^ TauCeti.orbitCount (edgePerm g) :=
          Finset.sum_congr rfl fun g hg ↦
            card_fixedBy_tournament_of_odd_orderOf (mem_oddOrderPerms.mp hg)

/-- Counting unlabelled tournaments (rational averaging form):
`|TournamentIsoClass V| = (1 / |V|!) * ∑ g ∈ oddOrderPerms V, 2 ^ o(edgePerm g)`. -/
theorem card_tournamentIsoClass_eq_average [Fintype V] [DecidableEq V] :
    (Fintype.card (TournamentIsoClass V) : ℚ) =
      (1 / ((Fintype.card V).factorial : ℚ)) *
        ∑ g ∈ oddOrderPerms V, (2 : ℚ) ^ TauCeti.orbitCount (edgePerm g) := by
  have hmul :
      (Fintype.card (TournamentIsoClass V) : ℚ) * ((Fintype.card V).factorial : ℚ) =
        ∑ g ∈ oddOrderPerms V, (2 : ℚ) ^ TauCeti.orbitCount (edgePerm g) := by
    exact_mod_cast card_tournamentIsoClass_mul_factorial (V := V)
  have hfac : ((Fintype.card V).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hmul, one_div, mul_comm (Fintype.card (TournamentIsoClass V) : ℚ),
    ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- Unlabelled tournament counting formula specialized to `Fin n`. -/
theorem card_tournamentIsoClass_eq_average_fin (n : ℕ) :
    (Fintype.card (TournamentIsoClass (Fin n)) : ℚ) =
      (1 / (n.factorial : ℚ)) *
        ∑ g ∈ oddOrderPerms (Fin n), (2 : ℚ) ^ TauCeti.orbitCount (edgePerm g) := by
  simpa only [Fintype.card_fin] using card_tournamentIsoClass_eq_average (V := Fin n)

end TournamentEnumeration

end Papers.arxiv_2204_01947
