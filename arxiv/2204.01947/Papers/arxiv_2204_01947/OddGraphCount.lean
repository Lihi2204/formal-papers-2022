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

public import Papers.arxiv_2204_01947.CycleInversion
public import Papers.arxiv_2204_01947.EdgeSign
public import Papers.arxiv_2204_01947.TournamentCount

/-!
# Counting Odd Graphs and Equinumerosity of Tournaments and Even Graphs

This module completes the formalization of Royle, Praeger, Glasby, Freedman, and Devillers,
*Tournaments and Even Graphs are Equinumerous*
(`tournaments-arxiv.tex`, Sections 1 & 4), inside
`Papers.arxiv_2204_01947`:

1. **Even-order permutations and unlabelled odd-graph enumeration (,
   `\eqref{eqn:oddgraph}`)**:
   - `Papers.arxiv_2204_01947.evenOrderPerms`: finset of permutations of even order on `V`,
     partitioning `Equiv.Perm V` alongside `Papers.arxiv_2204_01947.oddOrderPerms V`;
   - Double counting over `(X, g)` where `g` is an odd automorphism of an odd graph `X`:
     permutations of odd order fix zero odd-inversion graphs
     (`Papers.arxiv_2204_01947.card_fixedBy_odd_inversionEdgeCount_of_odd_orderOf`), while each
     permutation `g` of even order fixes `2 ^ (o(edgePerm g) - 1)` odd-inversion graphs via
     toggling a self-paired-image edge orbit
     (`Papers.arxiv_2204_01947.two_mul_card_fixedBy_odd_inversionEdgeCount_of_even_orderOf`,
     `Papers.arxiv_2204_01947.card_fixedBy_odd_inversionEdgeCount_of_even_orderOf`), yielding
     `|OddIsoClass V| * |V|! = ∑ g ∈ evenOrderPerms V, 2 ^ o(edgePerm g)` and its rational average
     form `Papers.arxiv_2204_01947.card_oddIsoClass_eq_average`
     (`Papers.arxiv_2204_01947.card_oddIsoClass_eq_average_fin`).
2. **Main equinumerosity theorem**:
   - `Papers.arxiv_2204_01947.card_graphIsoClass_eq_card_tournamentIsoClass_add_card_oddIsoClass`:
     `|GraphIsoClass V| = |TournamentIsoClass V| + |OddIsoClass V|`;
   - `Papers.arxiv_2204_01947.card_evenIsoClass_eq_card_tournamentIsoClass` and
     `Papers.arxiv_2204_01947.card_evenIsoClass_fin_eq_card_tournamentIsoClass`: unlabelled even
     graphs and unlabelled tournaments on `V` (and on `Fin n`) are equinumerous.
3. **Boundary and finite count witnesses (`Fin 0`, `Fin 1`, `Fin 2`, `Fin 4`)**:
   - Direct verification that `|EvenIsoClass (Fin 0)| = |TournamentIsoClass (Fin 0)| = 1`
     (`|OddIsoClass (Fin 0)| = 0`, `|GraphIsoClass (Fin 0)| = 1`),
     `|EvenIsoClass (Fin 1)| = |TournamentIsoClass (Fin 1)| = 1`
     (`|OddIsoClass (Fin 1)| = 0`, `|GraphIsoClass (Fin 1)| = 1`),
     `|EvenIsoClass (Fin 2)| = |OddIsoClass (Fin 2)| = |TournamentIsoClass (Fin 2)| = 1`
     (`|GraphIsoClass (Fin 2)| = 2`), and
     `|EvenIsoClass (Fin 4)| = |TournamentIsoClass (Fin 4)| = 4`,
     `|OddIsoClass (Fin 4)| = 7`, `|GraphIsoClass (Fin 4)| = 11` (Figures 1–2).

## Main declarations

- `Papers.arxiv_2204_01947.instFintypeEdgePermQuotient`
- `Papers.arxiv_2204_01947.evenOrderPerms`, `Papers.arxiv_2204_01947.evenOrderPerms_def`,
  `Papers.arxiv_2204_01947.mem_evenOrderPerms`,
  `Papers.arxiv_2204_01947.disjoint_oddOrderPerms_evenOrderPerms`,
  `Papers.arxiv_2204_01947.oddOrderPerms_union_evenOrderPerms`
- `Papers.arxiv_2204_01947.inversionEdgeCount_fixedByGraphEquiv_symm`,
  `Papers.arxiv_2204_01947.card_fixedBy_odd_inversionEdgeCount_of_odd_orderOf`,
  `Papers.arxiv_2204_01947.two_mul_card_fixedBy_odd_inversionEdgeCount_of_even_orderOf`,
  `Papers.arxiv_2204_01947.card_fixedBy_odd_inversionEdgeCount_of_even_orderOf`,
  `Papers.arxiv_2204_01947.oddAutSigmaEquivFixedByOddInversion`
- `Papers.arxiv_2204_01947.card_oddIsoClass_mul_factorial`,
  `Papers.arxiv_2204_01947.card_oddIsoClass_eq_average`,
  `Papers.arxiv_2204_01947.card_oddIsoClass_eq_average_fin`
- `Papers.arxiv_2204_01947.card_graphIsoClass_eq_card_tournamentIsoClass_add_card_oddIsoClass`,
  `Papers.arxiv_2204_01947.card_evenIsoClass_eq_card_tournamentIsoClass`,
  `Papers.arxiv_2204_01947.card_evenIsoClass_fin_eq_card_tournamentIsoClass`
- `Papers.arxiv_2204_01947.card_evenIsoClass_fin_zero`,
  `Papers.arxiv_2204_01947.card_oddIsoClass_fin_zero`,
  `Papers.arxiv_2204_01947.card_tournamentIsoClass_fin_zero`,
  `Papers.arxiv_2204_01947.card_graphIsoClass_fin_zero`,
  `Papers.arxiv_2204_01947.card_evenIsoClass_fin_one`,
  `Papers.arxiv_2204_01947.card_oddIsoClass_fin_one`,
  `Papers.arxiv_2204_01947.card_tournamentIsoClass_fin_one`,
  `Papers.arxiv_2204_01947.card_graphIsoClass_fin_one`,
  `Papers.arxiv_2204_01947.card_evenIsoClass_fin_two`,
  `Papers.arxiv_2204_01947.card_oddIsoClass_fin_two`,
  `Papers.arxiv_2204_01947.card_tournamentIsoClass_fin_two`,
  `Papers.arxiv_2204_01947.card_graphIsoClass_fin_two`,
  `Papers.arxiv_2204_01947.card_tournamentIsoClass_fin_four`,
  `Papers.arxiv_2204_01947.card_evenIsoClass_fin_four`,
  `Papers.arxiv_2204_01947.card_graphIsoClass_fin_four`,
  `Papers.arxiv_2204_01947.card_oddIsoClass_fin_four`

## Source correspondence

- `tournaments-arxiv.tex` (`arXiv:2204.01947`), Sections 1 & 4:
  - Theorem  and Eq. `\eqref{eqn:oddgraph}`:
    `Papers.arxiv_2204_01947.evenOrderPerms`,
    `Papers.arxiv_2204_01947.card_oddIsoClass_mul_factorial`,
    `Papers.arxiv_2204_01947.card_oddIsoClass_eq_average`,
    `Papers.arxiv_2204_01947.card_oddIsoClass_eq_average_fin`.
  - Sections 1 & 4 sum identity (`# Graphs = # Tournaments + # Odd Graphs`):
    `Papers.arxiv_2204_01947.card_graphIsoClass_eq_card_tournamentIsoClass_add_card_oddIsoClass`.
  - Theorem :
    `Papers.arxiv_2204_01947.card_evenIsoClass_eq_card_tournamentIsoClass`,
    `Papers.arxiv_2204_01947.card_evenIsoClass_fin_eq_card_tournamentIsoClass` (proved for all
    `n : ℕ`, covering `n ≥ 2`, with boundary counts on `Fin 0`, `Fin 1`, `Fin 2` and Figures 1–2
    ,  counts on `Fin 4`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_01947

open Finset
open scoped Papers.arxiv_2204_01947

section OddGraphEnumeration

variable {V : Type*}

/-- Noncomputable finiteness of `edgePerm g`-orbits over a finite vertex type. -/
noncomputable scoped instance instFintypeEdgePermQuotient [Finite V] (g : Equiv.Perm V) :
    Fintype (Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g))) :=
  Fintype.ofFinite _

/-- Finset of all permutations of even order on a finite decidable vertex type `V`. -/
noncomputable def evenOrderPerms (V : Type*) [Fintype V] [DecidableEq V] : Finset (Equiv.Perm V) :=
  @Finset.filter (Equiv.Perm V) (fun g ↦ Even (orderOf g))
    (fun g ↦ Classical.propDecidable (Even (orderOf g))) Finset.univ

/-- Definitional unfolding of `evenOrderPerms`. -/
lemma evenOrderPerms_def (V : Type*) [Fintype V] [DecidableEq V] :
    evenOrderPerms V = @Finset.filter (Equiv.Perm V) (fun g ↦ Even (orderOf g))
      (fun g ↦ Classical.propDecidable (Even (orderOf g))) Finset.univ := by rfl

/-- Membership in `evenOrderPerms V` is equivalent to having even order. -/
@[scoped simp, scoped grind =]
theorem mem_evenOrderPerms [Fintype V] [DecidableEq V] {g : Equiv.Perm V} :
    g ∈ evenOrderPerms V ↔ Even (orderOf g) := by
  classical
  simp [evenOrderPerms_def]

/-- `oddOrderPerms V` and `evenOrderPerms V` are disjoint. -/
theorem disjoint_oddOrderPerms_evenOrderPerms (V : Type*) [Fintype V] [DecidableEq V] :
    Disjoint (oddOrderPerms V) (evenOrderPerms V) := by
  rw [Finset.disjoint_left]
  intro g hg_odd hg_even
  rw [mem_oddOrderPerms] at hg_odd
  rw [mem_evenOrderPerms] at hg_even
  exact Nat.not_odd_iff_even.mpr hg_even hg_odd

/-- `oddOrderPerms V` and `evenOrderPerms V` cover all permutations on `V`. -/
theorem oddOrderPerms_union_evenOrderPerms (V : Type*) [Fintype V] [DecidableEq V] :
    oddOrderPerms V ∪ evenOrderPerms V = Finset.univ := by
  ext g
  simp only [Finset.mem_union, mem_oddOrderPerms, mem_evenOrderPerms, Finset.mem_univ, iff_true]
  exact (Nat.even_or_odd (orderOf g)).symm

/-- For a Boolean colouring `c` of `edgePerm g`-orbits, the number of edge inversions of `g` in
`(fixedByGraphEquiv g).symm c` equals the sum of `orbitInversionCount g q` over orbits with
`c q`. -/
theorem inversionEdgeCount_fixedByGraphEquiv_symm [Finite V] [LinearOrder V] (g : Equiv.Perm V)
    (c : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) → Bool) :
    inversionEdgeCount ((fixedByGraphEquiv g).symm c).1 g =
      ∑ q, if c q then orbitInversionCount g q else 0 := by
  classical
  let _ : ∀ q : {q : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) // c q = true},
      Fintype {e : EdgePair V // Quotient.mk _ e = q.1 ∧ IsInversion g e.1} :=
    fun _ ↦ Fintype.ofFinite _
  let X := ((fixedByGraphEquiv g).symm c).1
  have hmem_iff : ∀ e : EdgePair V, e.1 ∈ X.edgeSet ↔ c (Quotient.mk _ e) = true := by
    intro e
    rw [← fixedByGraphEquiv_apply g ((fixedByGraphEquiv g).symm c) e,
      (fixedByGraphEquiv g).apply_symm_apply c]
  let S₁ := {e : X.edgeSet // IsInversion g e.1}
  let S₂ := Σ q : {q : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) // c q = true},
    {e : EdgePair V // Quotient.mk _ e = q.1 ∧ IsInversion g e.1}
  have hbij : S₁ ≃ S₂ :=
    { toFun := fun ⟨⟨e, he⟩, hinv⟩ ↦
        let ep : EdgePair V := ⟨e, X.not_isDiag_of_mem_edgeSet he⟩
        let q := Quotient.mk (Equiv.Perm.SameCycle.setoid (edgePerm g)) ep
        ⟨⟨q, (hmem_iff ep).mp he⟩, ⟨ep, rfl, hinv⟩⟩
      invFun := fun p ↦
        ⟨⟨p.2.1.1, (hmem_iff p.2.1).mpr (by rw [p.2.2.1]; exact p.1.2)⟩, p.2.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun p ↦ by
        rcases p with ⟨⟨q, hcq⟩, ⟨ep, hq, hinv⟩⟩
        dsimp only
        cases hq
        rfl }
  rw [inversionEdgeCount_def, Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hterm :
      (∑ q : {q : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) // c q = true},
        Fintype.card {e : EdgePair V // Quotient.mk _ e = q.1 ∧ IsInversion g e.1}) =
        ∑ q : {q : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) // c q = true},
          orbitInversionCount g q.1 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [orbitInversionCount_def, Nat.card_eq_fintype_card]
  rw [hterm, ← Finset.sum_subtype (Finset.univ.filter fun q ↦ c q = true)
    (fun _ ↦ by simp), Finset.sum_filter]

/-- A permutation of odd order on a finite linearly ordered vertex type fixes no graph on which it
has an odd number of edge inversions. -/
theorem card_fixedBy_odd_inversionEdgeCount_of_odd_orderOf [Fintype V] [LinearOrder V]
    {g : Equiv.Perm V} (hg : Odd (orderOf g)) :
    Fintype.card {X : MulAction.fixedBy (SimpleGraph V) g // Odd (inversionEdgeCount X.1 g)} =
      0 := by
  have hno : ∀ C : Quotient (Equiv.Perm.SameCycle.setoid (arcPerm g)),
      ¬ IsSelfPairedArcOrbit g C := fun C hC ↦
    Nat.not_even_iff_odd.mpr hg
      ((exists_isSelfPairedArcOrbit_iff_even_orderOf g).mp ⟨C, hC⟩)
  have heven_orb : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)),
      Even (orbitInversionCount g q) := by
    intro q
    rw [← Nat.not_odd_iff_even, odd_orbitInversionCount_iff_exists_isSelfPairedArcOrbit]
    rintro ⟨C, hC, _⟩
    exact hno C hC
  have hempty :
      IsEmpty {X : MulAction.fixedBy (SimpleGraph V) g // Odd (inversionEdgeCount X.1 g)} := by
    refine ⟨fun ⟨X, hodd⟩ ↦ ?_⟩
    let c := fixedByGraphEquiv g X
    have hX : ((fixedByGraphEquiv g).symm c).1 = X.1 :=
      congrArg Subtype.val ((fixedByGraphEquiv g).symm_apply_apply X)
    rw [← hX, inversionEdgeCount_fixedByGraphEquiv_symm] at hodd
    have heven : Even (∑ q, if c q then orbitInversionCount g q else 0) := by
      refine Finset.sum_induction _ (fun n ↦ Even n) (fun _ _ ha hb ↦ ha.add hb) Even.zero
        fun q _ ↦ ?_
      cases c q
      · simp
      · simpa using heven_orb q
    exact Nat.not_odd_iff_even.mpr heven hodd
  exact Fintype.card_eq_zero

/-- For a permutation `g` of even order on a finite linearly ordered vertex type, exactly half of
the `2 ^ o(edgePerm g)` graphs fixed by `g` have an odd number of edge inversions. -/
theorem two_mul_card_fixedBy_odd_inversionEdgeCount_of_even_orderOf [Fintype V] [LinearOrder V]
    {g : Equiv.Perm V} (hg : Even (orderOf g)) :
    2 * Fintype.card
        {X : MulAction.fixedBy (SimpleGraph V) g // Odd (inversionEdgeCount X.1 g)} =
      2 ^ TauCeti.orbitCount (edgePerm g) := by
  classical
  obtain ⟨C, hC⟩ := (exists_isSelfPairedArcOrbit_iff_even_orderOf g).mpr hg
  let q₀ := arcOrbitToEdgeOrbit g C
  have hq₀ : Odd (orbitInversionCount g q₀) :=
    (odd_orbitInversionCount_iff_exists_isSelfPairedArcOrbit g q₀).mpr ⟨C, hC, rfl⟩
  let P : (Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) → Bool) → Prop :=
    fun c ↦ Odd (∑ q, if c q then orbitInversionCount g q else 0)
  let toggle : (Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) → Bool) →
      (Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) → Bool) :=
    fun c ↦ Function.update c q₀ (!c q₀)
  have htoggle_invol : ∀ c, toggle (toggle c) = c := by
    intro c
    ext q
    by_cases hq : q = q₀
    · subst hq
      simp [toggle]
    · simp [toggle, hq]
  have htoggle_parity : ∀ c, P (toggle c) ↔ ¬ P c := by
    intro c
    let f : (Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) → Bool) →
        Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) → ℕ :=
      fun d q ↦ if d q then orbitInversionCount g q else 0
    have hsplit : ∀ d, ∑ q, f d q = f d q₀ + ∑ q ∈ Finset.univ.erase q₀, f d q :=
      fun d ↦ (Finset.add_sum_erase Finset.univ (f d) (Finset.mem_univ q₀)).symm
    have hrest :
        ∑ q ∈ Finset.univ.erase q₀, f (toggle c) q = ∑ q ∈ Finset.univ.erase q₀, f c q := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hne : q ≠ q₀ := Finset.ne_of_mem_erase hq
      simp only [f, toggle, Function.update_of_ne hne]
    change Odd (∑ q, f (toggle c) q) ↔ ¬ Odd (∑ q, f c q)
    rw [hsplit (toggle c), hsplit c, hrest]
    rcases Nat.even_or_odd (∑ q ∈ Finset.univ.erase q₀, f c q) with hS | hS
    · cases hc : c q₀
      · have hf1 : f (toggle c) q₀ = orbitInversionCount g q₀ := by simp [f, toggle, hc]
        have hf2 : f c q₀ = 0 := by simp [f, hc]
        rw [hf1, hf2, zero_add]
        exact ⟨fun _ ↦ Nat.not_odd_iff_even.mpr hS, fun _ ↦ hq₀.add_even hS⟩
      · have hf1 : f (toggle c) q₀ = 0 := by simp [f, toggle, hc]
        have hf2 : f c q₀ = orbitInversionCount g q₀ := by simp [f, hc]
        rw [hf1, hf2, zero_add]
        exact ⟨fun ho ↦ absurd ho (Nat.not_odd_iff_even.mpr hS),
          fun hn ↦ absurd (hq₀.add_even hS) hn⟩
    · cases hc : c q₀
      · have hf1 : f (toggle c) q₀ = orbitInversionCount g q₀ := by simp [f, toggle, hc]
        have hf2 : f c q₀ = 0 := by simp [f, hc]
        rw [hf1, hf2, zero_add]
        have hev := hq₀.add_odd hS
        exact ⟨fun ho ↦ absurd ho (Nat.not_odd_iff_even.mpr hev), fun hn ↦ absurd hS hn⟩
      · have hf1 : f (toggle c) q₀ = 0 := by simp [f, toggle, hc]
        have hf2 : f c q₀ = orbitInversionCount g q₀ := by simp [f, hc]
        rw [hf1, hf2, zero_add]
        exact ⟨fun _ ↦ Nat.not_odd_iff_even.mpr (hq₀.add_odd hS), fun _ ↦ hS⟩
  have hbij_fixed :
      {X : MulAction.fixedBy (SimpleGraph V) g // Odd (inversionEdgeCount X.1 g)} ≃
        {c // P c} :=
    { toFun := fun ⟨X, hodd⟩ ↦ ⟨fixedByGraphEquiv g X, by
        have hX : ((fixedByGraphEquiv g).symm (fixedByGraphEquiv g X)).1 = X.1 :=
          congrArg Subtype.val ((fixedByGraphEquiv g).symm_apply_apply X)
        change Odd (∑ q, if fixedByGraphEquiv g X q then orbitInversionCount g q else 0)
        rw [← inversionEdgeCount_fixedByGraphEquiv_symm, hX]
        exact hodd⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨(fixedByGraphEquiv g).symm c, by
        rw [inversionEdgeCount_fixedByGraphEquiv_symm]; exact hc⟩
      left_inv := fun ⟨X, _⟩ ↦ Subtype.ext ((fixedByGraphEquiv g).symm_apply_apply X)
      right_inv := fun ⟨c, _⟩ ↦ Subtype.ext ((fixedByGraphEquiv g).apply_symm_apply c) }
  have hbij_compl : {c // P c} ≃ {c // ¬ P c} :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨toggle c, fun h ↦ (htoggle_parity c).mp h hc⟩
      invFun := fun ⟨c, hnc⟩ ↦ ⟨toggle c, (htoggle_parity c).mpr hnc⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (htoggle_invol c)
      right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (htoggle_invol c) }
  have hsum :
      Fintype.card {c // P c} + Fintype.card {c // ¬ P c} =
        Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) → Bool) := by
    rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl P)
  calc
    2 * Fintype.card {X : MulAction.fixedBy (SimpleGraph V) g // Odd (inversionEdgeCount X.1 g)}
        = 2 * Fintype.card {c // P c} := by rw [Fintype.card_congr hbij_fixed]
    _ = Fintype.card {c // P c} + Fintype.card {c // ¬ P c} := by
          rw [two_mul, Fintype.card_congr hbij_compl]
    _ = Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (edgePerm g)) → Bool) := hsum
    _ = 2 ^ TauCeti.orbitCount (edgePerm g) := by
          rw [Fintype.card_fun, Fintype.card_bool, TauCeti.orbitCount_def,
            Nat.card_eq_fintype_card]

/-- For a permutation `g` of even order on a finite linearly ordered vertex type, the number of
graphs fixed by `g` with an odd number of edge inversions equals `2 ^ (o(edgePerm g) - 1)`. -/
theorem card_fixedBy_odd_inversionEdgeCount_of_even_orderOf [Fintype V] [LinearOrder V]
    {g : Equiv.Perm V} (hg : Even (orderOf g)) :
    Fintype.card
        {X : MulAction.fixedBy (SimpleGraph V) g // Odd (inversionEdgeCount X.1 g)} =
      2 ^ (TauCeti.orbitCount (edgePerm g) - 1) := by
  obtain ⟨C, _⟩ := (exists_isSelfPairedArcOrbit_iff_even_orderOf g).mpr hg
  have hpos : 0 < TauCeti.orbitCount (edgePerm g) := by
    rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨arcOrbitToEdgeOrbit g C⟩
  have htwo := two_mul_card_fixedBy_odd_inversionEdgeCount_of_even_orderOf hg
  have hpow : 2 ^ TauCeti.orbitCount (edgePerm g) =
    2 * 2 ^ (TauCeti.orbitCount (edgePerm g) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  omega

/-- Double-counting equivalence identifying pairs `(X, g)` where `g` is an odd automorphism of an
odd graph `X` with pairs `(g, X)` where `g` fixes `X` and induces an odd number of edge
inversions on `X`. -/
def oddAutSigmaEquivFixedByOddInversion [Fintype V] [LinearOrder V] :
    (Σ X : {X : SimpleGraph V // IsOddGraph X},
      {g : MulAction.stabilizer (Equiv.Perm V) X.1 //
        IsOddAut X.1 (stabilizerEquivGraphIso X.1 g)}) ≃
      (Σ g : Equiv.Perm V,
        {X : MulAction.fixedBy (SimpleGraph V) g // Odd (inversionEdgeCount X.1 g)}) where
  toFun p :=
    let X := p.1.1
    let g := p.2.1.1
    let hg_fix : X ∈ MulAction.fixedBy (SimpleGraph V) g :=
      MulAction.mem_fixedBy.mpr (MulAction.mem_stabilizer_iff.mp p.2.1.2)
    ⟨g, ⟨⟨X, hg_fix⟩, (isOddAut_stabilizer_iff_odd_inversionEdgeCount X p.2.1).mp p.2.2⟩⟩
  invFun q :=
    let g := q.1
    let X := q.2.1.1
    let g_stab : MulAction.stabilizer (Equiv.Perm V) X :=
      ⟨g, MulAction.mem_stabilizer_iff.mpr (MulAction.mem_fixedBy.mp q.2.1.2)⟩
    let hg_odd : IsOddAut X (stabilizerEquivGraphIso X g_stab) :=
      (isOddAut_stabilizer_iff_odd_inversionEdgeCount X g_stab).mpr q.2.2
    ⟨⟨X, isOddGraph_iff.mpr ⟨stabilizerEquivGraphIso X g_stab, hg_odd⟩⟩, ⟨g_stab, hg_odd⟩⟩
  left_inv := by rintro ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩; rfl
  right_inv := by rintro ⟨_, ⟨⟨_, _⟩, _⟩⟩; rfl

/-- First projection of `oddAutSigmaEquivFixedByOddInversion`. -/
@[scoped simp]
theorem oddAutSigmaEquivFixedByOddInversion_apply_fst [Fintype V] [LinearOrder V]
    (p : Σ X : {X : SimpleGraph V // IsOddGraph X},
      {g : MulAction.stabilizer (Equiv.Perm V) X.1 //
        IsOddAut X.1 (stabilizerEquivGraphIso X.1 g)}) :
    (oddAutSigmaEquivFixedByOddInversion p).1 = p.2.1.1 := by rfl

/-- Underlying graph of the second projection of `oddAutSigmaEquivFixedByOddInversion`. -/
@[scoped simp]
theorem oddAutSigmaEquivFixedByOddInversion_apply_snd_coe [Fintype V] [LinearOrder V]
    (p : Σ X : {X : SimpleGraph V // IsOddGraph X},
      {g : MulAction.stabilizer (Equiv.Perm V) X.1 //
        IsOddAut X.1 (stabilizerEquivGraphIso X.1 g)}) :
    (oddAutSigmaEquivFixedByOddInversion p).2.1.1 = p.1.1 := by rfl

/-- Underlying graph of the first projection of `oddAutSigmaEquivFixedByOddInversion.symm`. -/
@[scoped simp]
theorem oddAutSigmaEquivFixedByOddInversion_symm_apply_fst_coe [Fintype V] [LinearOrder V]
    (q : Σ g : Equiv.Perm V,
      {X : MulAction.fixedBy (SimpleGraph V) g // Odd (inversionEdgeCount X.1 g)}) :
    ((oddAutSigmaEquivFixedByOddInversion.symm q).1 : SimpleGraph V) = q.2.1.1 := by rfl

/-- Underlying permutation of the second projection of
`oddAutSigmaEquivFixedByOddInversion.symm`. -/
@[scoped simp]
theorem oddAutSigmaEquivFixedByOddInversion_symm_apply_snd_coe [Fintype V] [LinearOrder V]
    (q : Σ g : Equiv.Perm V,
      {X : MulAction.fixedBy (SimpleGraph V) g // Odd (inversionEdgeCount X.1 g)}) :
    ((oddAutSigmaEquivFixedByOddInversion.symm q).2.1 : Equiv.Perm V) = q.1 := by rfl

private lemma two_mul_ncard_oddAutSigma [Fintype V] :
    2 * Nat.card
        (Σ X : {X : SimpleGraph V // IsOddGraph X},
          {g : MulAction.stabilizer (Equiv.Perm V) X.1 //
            IsOddAut X.1 (stabilizerEquivGraphIso X.1 g)}) =
      Fintype.card (OddIsoClass V) * (Fintype.card V).factorial := by
  classical
  let _ : Fintype {X : SimpleGraph V // IsOddGraph X} := Fintype.ofFinite _
  let _ : ∀ X : {X : SimpleGraph V // IsOddGraph X},
      Fintype (MulAction.stabilizer (Equiv.Perm V) X.1) := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ X : {X : SimpleGraph V // IsOddGraph X},
      Fintype {g : MulAction.stabilizer (Equiv.Perm V) X.1 //
        IsOddAut X.1 (stabilizerEquivGraphIso X.1 g)} := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ X : {X : SimpleGraph V // IsOddGraph X},
      Fintype (MulAction.stabilizer (Equiv.Perm V) X) := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ g : Equiv.Perm V,
      Fintype (MulAction.fixedBy {X : SimpleGraph V // IsOddGraph X} g) :=
    fun _ ↦ Fintype.ofFinite _
  have hstab_equiv : ∀ X : {X : SimpleGraph V // IsOddGraph X},
      MulAction.stabilizer (Equiv.Perm V) X.1 ≃
        MulAction.stabilizer (Equiv.Perm V) X := fun X ↦
    { toFun := fun ⟨g, hg⟩ ↦ ⟨g, MulAction.mem_stabilizer_iff.mpr
        (Subtype.ext (by rw [coe_perm_smul_oddGraph]; exact MulAction.mem_stabilizer_iff.mp hg))⟩
      invFun := fun ⟨g, hg⟩ ↦ ⟨g, MulAction.mem_stabilizer_iff.mpr
        (by simpa only [coe_perm_smul_oddGraph] using
          congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp hg))⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsig_equiv :
      (Σ X : {X : SimpleGraph V // IsOddGraph X}, MulAction.stabilizer (Equiv.Perm V) X) ≃
        (Σ g : Equiv.Perm V, MulAction.fixedBy {X : SimpleGraph V // IsOddGraph X} g) :=
    { toFun := fun ⟨X, ⟨g, hg⟩⟩ ↦
        ⟨g, ⟨X, MulAction.mem_fixedBy.mpr (MulAction.mem_stabilizer_iff.mp hg)⟩⟩
      invFun := fun ⟨g, ⟨X, hg⟩⟩ ↦
        ⟨X, ⟨g, MulAction.mem_stabilizer_iff.mpr (MulAction.mem_fixedBy.mp hg)⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  calc
    2 * Nat.card
          (Σ X : {X : SimpleGraph V // IsOddGraph X},
            {g : MulAction.stabilizer (Equiv.Perm V) X.1 //
              IsOddAut X.1 (stabilizerEquivGraphIso X.1 g)})
        = ∑ X : {X : SimpleGraph V // IsOddGraph X},
            2 * Fintype.card {g : MulAction.stabilizer (Equiv.Perm V) X.1 //
              IsOddAut X.1 (stabilizerEquivGraphIso X.1 g)} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.mul_sum]
    _ = ∑ X : {X : SimpleGraph V // IsOddGraph X},
          Fintype.card (MulAction.stabilizer (Equiv.Perm V) X) :=
          Finset.sum_congr rfl fun X _ ↦
            (two_mul_card_stabilizer_oddAut_eq X.1 X.2).trans (Fintype.card_congr (hstab_equiv X))
    _ = ∑ g : Equiv.Perm V,
          Fintype.card (MulAction.fixedBy {X : SimpleGraph V // IsOddGraph X} g) := by
          rw [← Fintype.card_sigma, Fintype.card_congr hsig_equiv, Fintype.card_sigma]
    _ = Fintype.card (OddIsoClass V) * (Fintype.card V).factorial := by
          rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group, Fintype.card_perm]

/-- **Counting unlabelled odd graphs (integer product form)**: `|OddIsoClass V| * |V|!` equals the
sum over even-order permutations `g ∈ evenOrderPerms V` of `2 ^ o(edgePerm g)`. -/
theorem card_oddIsoClass_mul_factorial [Fintype V] [DecidableEq V] :
    Fintype.card (OddIsoClass V) * (Fintype.card V).factorial =
      ∑ g ∈ evenOrderPerms V, 2 ^ TauCeti.orbitCount (edgePerm g) := by
  let l : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hlhs :
      Fintype.card (OddIsoClass V) * (Fintype.card V).factorial =
        2 * Nat.card
          (Σ g : Equiv.Perm V,
            {X : MulAction.fixedBy (SimpleGraph V) g //
              @Odd ℕ _ (@inversionEdgeCount V _ l X.1 g)}) := by
    rw [← two_mul_ncard_oddAutSigma,
      Nat.card_congr (@oddAutSigmaEquivFixedByOddInversion V _ l)]
  have hrhs :
      2 * Nat.card
          (Σ g : Equiv.Perm V,
            {X : MulAction.fixedBy (SimpleGraph V) g //
              @Odd ℕ _ (@inversionEdgeCount V _ l X.1 g)}) =
        ∑ g ∈ evenOrderPerms V, 2 ^ TauCeti.orbitCount (edgePerm g) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.mul_sum]
    calc
      ∑ g : Equiv.Perm V,
          2 * Fintype.card {X : MulAction.fixedBy (SimpleGraph V) g //
            @Odd ℕ _ (@inversionEdgeCount V _ l X.1 g)}
          = ∑ g ∈ evenOrderPerms V,
              2 * Fintype.card {X : MulAction.fixedBy (SimpleGraph V) g //
                @Odd ℕ _ (@inversionEdgeCount V _ l X.1 g)} := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ ?_).symm
            rw [mem_evenOrderPerms, Nat.not_even_iff_odd] at hg
            rw [@card_fixedBy_odd_inversionEdgeCount_of_odd_orderOf V _ l g hg, mul_zero]
      _ = ∑ g ∈ evenOrderPerms V, 2 ^ TauCeti.orbitCount (edgePerm g) := by
            refine Finset.sum_congr rfl fun g hg ↦ ?_
            exact @two_mul_card_fixedBy_odd_inversionEdgeCount_of_even_orderOf V _ l g
              (mem_evenOrderPerms.mp hg)
  exact hlhs.trans hrhs

/-- **Counting unlabelled odd graphs (rational averaging form)**:
`|OddIsoClass V| = (1 / |V|!) * ∑ g ∈ evenOrderPerms V, 2 ^ o(edgePerm g)` over `ℚ`. -/
theorem card_oddIsoClass_eq_average [Fintype V] [DecidableEq V] :
    (Fintype.card (OddIsoClass V) : ℚ) =
      (1 / ((Fintype.card V).factorial : ℚ)) *
        ∑ g ∈ evenOrderPerms V, (2 : ℚ) ^ TauCeti.orbitCount (edgePerm g) := by
  have hmul :
      (Fintype.card (OddIsoClass V) : ℚ) * ((Fintype.card V).factorial : ℚ) =
        ∑ g ∈ evenOrderPerms V, (2 : ℚ) ^ TauCeti.orbitCount (edgePerm g) := by
    exact_mod_cast card_oddIsoClass_mul_factorial (V := V)
  have hfac : ((Fintype.card V).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hmul, one_div, mul_comm (Fintype.card (OddIsoClass V) : ℚ), ← mul_assoc,
    inv_mul_cancel₀ hfac, one_mul]

/-- Unlabelled odd graph counting formula specialized to `Fin n`. -/
theorem card_oddIsoClass_eq_average_fin (n : ℕ) :
    (Fintype.card (OddIsoClass (Fin n)) : ℚ) =
      (1 / (n.factorial : ℚ)) *
        ∑ g ∈ evenOrderPerms (Fin n), (2 : ℚ) ^ TauCeti.orbitCount (edgePerm g) := by
  simpa only [Fintype.card_fin] using card_oddIsoClass_eq_average (V := Fin n)

end OddGraphEnumeration

section MainTheorem

/-- **Main equinumerosity sum identity**: on any finite vertex type `V`, the number of unlabelled
graphs equals the number of unlabelled tournaments plus the number of unlabelled odd graphs. -/
theorem card_graphIsoClass_eq_card_tournamentIsoClass_add_card_oddIsoClass (V : Type*) [Fintype V] :
    Fintype.card (GraphIsoClass V) =
      Fintype.card (TournamentIsoClass V) + Fintype.card (OddIsoClass V) := by
  classical
  have hmul :
      Fintype.card (GraphIsoClass V) * (Fintype.card V).factorial =
        (Fintype.card (TournamentIsoClass V) + Fintype.card (OddIsoClass V)) *
          (Fintype.card V).factorial := by
    calc
      Fintype.card (GraphIsoClass V) * (Fintype.card V).factorial
          = ∑ g : Equiv.Perm V, 2 ^ TauCeti.orbitCount (edgePerm g) :=
            card_graphIsoClass_mul_factorial
      _ = ∑ g ∈ oddOrderPerms V ∪ evenOrderPerms V,
            2 ^ TauCeti.orbitCount (edgePerm g) := by
            rw [oddOrderPerms_union_evenOrderPerms]
      _ = (∑ g ∈ oddOrderPerms V, 2 ^ TauCeti.orbitCount (edgePerm g)) +
            (∑ g ∈ evenOrderPerms V, 2 ^ TauCeti.orbitCount (edgePerm g)) :=
            Finset.sum_union (disjoint_oddOrderPerms_evenOrderPerms V)
      _ = Fintype.card (TournamentIsoClass V) * (Fintype.card V).factorial +
            Fintype.card (OddIsoClass V) * (Fintype.card V).factorial := by
            rw [card_tournamentIsoClass_mul_factorial, card_oddIsoClass_mul_factorial]
      _ = (Fintype.card (TournamentIsoClass V) + Fintype.card (OddIsoClass V)) *
            (Fintype.card V).factorial := (add_mul _ _ _).symm
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) hmul

/-- **Equinumerosity of unlabelled even graphs and tournaments**: on any finite vertex type `V`,
the number of unlabelled even graphs equals the number of unlabelled tournaments. -/
theorem card_evenIsoClass_eq_card_tournamentIsoClass (V : Type*) [Fintype V] :
    Fintype.card (EvenIsoClass V) = Fintype.card (TournamentIsoClass V) := by
  have h1 := card_graphIsoClass_eq_card_oddIsoClass_add_card_evenIsoClass (V := V)
  have h2 := card_graphIsoClass_eq_card_tournamentIsoClass_add_card_oddIsoClass V
  omega

/-- **Main theorem specialized to `Fin n`**: for every `n : ℕ`, the number of pairwise
non-isomorphic even graphs on `Fin n` equals the number of pairwise non-isomorphic tournaments on
`Fin n`. -/
theorem card_evenIsoClass_fin_eq_card_tournamentIsoClass (n : ℕ) :
    Fintype.card (EvenIsoClass (Fin n)) = Fintype.card (TournamentIsoClass (Fin n)) :=
  card_evenIsoClass_eq_card_tournamentIsoClass (Fin n)

end MainTheorem

section FiniteWitnesses

private lemma card_evenIsoClass_of_subsingleton (V : Type*) [Fintype V] [Subsingleton V] :
    Fintype.card (EvenIsoClass V) = 1 := by
  let _ : Unique (EvenIsoClass V) :=
    { default := Quotient.mk _ ⟨⊥, isEvenGraph_bot⟩
      uniq := fun q ↦ Quotient.inductionOn q fun X ↦
        congrArg (Quotient.mk _) (Subtype.ext (Subsingleton.elim X.1 ⊥)) }
  exact Fintype.card_unique

private lemma card_oddIsoClass_of_subsingleton (V : Type*) [Fintype V] [Subsingleton V] :
    Fintype.card (OddIsoClass V) = 0 := by
  have _ : IsEmpty (OddIsoClass V) :=
    ⟨fun q ↦ Quotient.inductionOn q fun X ↦ by
      have h : X.1 = (⊥ : SimpleGraph V) := Subsingleton.elim X.1 ⊥
      exact absurd (h ▸ isEvenGraph_bot) (not_isEvenGraph_iff.mpr X.2)⟩
  exact Fintype.card_eq_zero

/-- Boundary witness on `Fin 0`: there is a unique isomorphism class of even graphs on
`Fin 0`. -/
theorem card_evenIsoClass_fin_zero : Fintype.card (EvenIsoClass (Fin 0)) = 1 :=
  card_evenIsoClass_of_subsingleton (Fin 0)

/-- Boundary witness on `Fin 0`: there are zero isomorphism classes of odd graphs on `Fin 0`. -/
theorem card_oddIsoClass_fin_zero : Fintype.card (OddIsoClass (Fin 0)) = 0 :=
  card_oddIsoClass_of_subsingleton (Fin 0)

/-- Boundary witness on `Fin 0`: there is a unique tournament isomorphism class on `Fin 0`. -/
theorem card_tournamentIsoClass_fin_zero : Fintype.card (TournamentIsoClass (Fin 0)) = 1 := by
  rw [← card_evenIsoClass_fin_eq_card_tournamentIsoClass 0, card_evenIsoClass_fin_zero]

/-- Boundary witness on `Fin 0`: there is a unique graph isomorphism class on `Fin 0`. -/
theorem card_graphIsoClass_fin_zero : Fintype.card (GraphIsoClass (Fin 0)) = 1 := by
  rw [card_graphIsoClass_eq_card_oddIsoClass_add_card_evenIsoClass, card_oddIsoClass_fin_zero,
    card_evenIsoClass_fin_zero]

/-- Boundary witness on `Fin 1`: there is a unique isomorphism class of even graphs on
`Fin 1`. -/
theorem card_evenIsoClass_fin_one : Fintype.card (EvenIsoClass (Fin 1)) = 1 :=
  card_evenIsoClass_of_subsingleton (Fin 1)

/-- Boundary witness on `Fin 1`: there are zero isomorphism classes of odd graphs on `Fin 1`. -/
theorem card_oddIsoClass_fin_one : Fintype.card (OddIsoClass (Fin 1)) = 0 :=
  card_oddIsoClass_of_subsingleton (Fin 1)

/-- Boundary witness on `Fin 1`: there is a unique tournament isomorphism class on `Fin 1`. -/
theorem card_tournamentIsoClass_fin_one : Fintype.card (TournamentIsoClass (Fin 1)) = 1 := by
  rw [← card_evenIsoClass_fin_eq_card_tournamentIsoClass 1, card_evenIsoClass_fin_one]

/-- Boundary witness on `Fin 1`: there is a unique graph isomorphism class on `Fin 1`. -/
theorem card_graphIsoClass_fin_one : Fintype.card (GraphIsoClass (Fin 1)) = 1 := by
  rw [card_graphIsoClass_eq_card_oddIsoClass_add_card_evenIsoClass, card_oddIsoClass_fin_one,
    card_evenIsoClass_fin_one]

private lemma simpleGraph_fin_two_eq_top_or_bot (X : SimpleGraph (Fin 2)) : X = ⊤ ∨ X = ⊥ := by
  by_cases h01 : X.Adj 0 1
  · refine Or.inl ?_; ext u v; fin_cases u <;> fin_cases v <;> simp [h01, h01.symm]
  · refine Or.inr ?_; ext u v
    fin_cases u <;> fin_cases v <;> simp [h01, mt (fun h : X.Adj 1 0 ↦ h.symm) h01]

private lemma isOddGraph_top_fin_two : IsOddGraph (⊤ : SimpleGraph (Fin 2)) := by
  rw [isOddGraph_iff]
  let φ : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2)) := ⟨Equiv.swap 0 1, by simp⟩
  have hinv : IsInversion φ.toEquiv s((0 : Fin 2), 1) := by
    rw [isInversion_mk]; exact .inl ⟨by decide, by simp [φ]⟩
  let S := {e : (⊤ : SimpleGraph (Fin 2)).edgeSet // IsInversion φ.toEquiv e.1}
  let _ : Unique S :=
    { default := ⟨⟨s(0, 1), by decide⟩, hinv⟩
      uniq := fun ⟨⟨e, he⟩, _⟩ ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          have hne : u ≠ v :=
            (⊤ : SimpleGraph (Fin 2)).ne_of_adj (((⊤ : SimpleGraph (Fin 2)).mem_edgeSet).mp he)
          fin_cases u <;> fin_cases v
          · exact absurd rfl hne
          · rfl
          · exact Subtype.ext (Subtype.ext Sym2.eq_swap)
          · exact absurd rfl hne }
  refine ⟨φ, (isOddAut_iff_odd_inversionEdgeCount φ).mpr ?_⟩
  rw [inversionEdgeCount_def, Nat.card_unique]; exact odd_one

/-- Non-vacuity witness on `Fin 2`: there is a unique isomorphism class of even graphs on
`Fin 2` (namely that of the empty graph `⊥`). -/
theorem card_evenIsoClass_fin_two : Fintype.card (EvenIsoClass (Fin 2)) = 1 := by
  let X₀ : {X : SimpleGraph (Fin 2) // IsEvenGraph X} := ⟨⊥, isEvenGraph_bot⟩
  let _ : Unique (EvenIsoClass (Fin 2)) :=
    { default := Quotient.mk _ X₀
      uniq := fun q ↦ Quotient.inductionOn q fun X ↦ by
        rcases simpleGraph_fin_two_eq_top_or_bot X.1 with htop | hbot
        · exact absurd (htop ▸ isOddGraph_top_fin_two) (isEvenGraph_iff.mp X.2)
        · exact congrArg (Quotient.mk _) (Subtype.ext hbot) }
  exact Fintype.card_unique

/-- Non-vacuity witness on `Fin 2`: there is a unique isomorphism class of odd graphs on `Fin 2`
(namely that of the complete graph `⊤`). -/
theorem card_oddIsoClass_fin_two : Fintype.card (OddIsoClass (Fin 2)) = 1 := by
  let X₁ : {X : SimpleGraph (Fin 2) // IsOddGraph X} := ⟨⊤, isOddGraph_top_fin_two⟩
  let _ : Unique (OddIsoClass (Fin 2)) :=
    { default := Quotient.mk _ X₁
      uniq := fun q ↦ Quotient.inductionOn q fun X ↦ by
        rcases simpleGraph_fin_two_eq_top_or_bot X.1 with htop | hbot
        · exact congrArg (Quotient.mk _) (Subtype.ext htop)
        · exact absurd (hbot ▸ isEvenGraph_bot) (not_isEvenGraph_iff.mpr X.2) }
  exact Fintype.card_unique

/-- Non-vacuity witness on `Fin 2`: there is a unique tournament isomorphism class on `Fin 2`. -/
theorem card_tournamentIsoClass_fin_two : Fintype.card (TournamentIsoClass (Fin 2)) = 1 := by
  let D₀ : {D : Digraph (Fin 2) // D.IsTournament} :=
    ⟨Digraph.ofLinearOrder inferInstance, Digraph.isTournament_ofLinearOrder _⟩
  let _ : Unique (TournamentIsoClass (Fin 2)) :=
    { default := Quotient.mk _ D₀
      uniq := fun q ↦ Quotient.inductionOn q fun D ↦ by
        rcases D.2.adj_or_adj (by decide : (0 : Fin 2) ≠ 1) with h01 | h10
        · refine congrArg (Quotient.mk _) (Subtype.ext (Digraph.ext (funext₂ fun u v ↦ propext ?_)))
          rw [Digraph.ofLinearOrder_adj]
          fin_cases u <;> fin_cases v <;>
            simp [D.2.isLoopless.not_adj_self, h01, D.2.isOriented.not_adj_symm h01]
        · refine Quotient.sound ⟨Equiv.swap 0 1, Subtype.ext (Digraph.ext (funext₂ fun u v ↦ ?_))⟩
          apply propext
          rw [coe_perm_smul_tournament, digraph_perm_smul_adj, Digraph.ofLinearOrder_adj]
          fin_cases u <;> fin_cases v <;>
            simp [D.2.isLoopless.not_adj_self, h10, D.2.isOriented.not_adj_symm h10] }
  exact Fintype.card_unique

/-- Non-vacuity witness on `Fin 2`: there are `2` graph isomorphism classes on `Fin 2`. -/
theorem card_graphIsoClass_fin_two : Fintype.card (GraphIsoClass (Fin 2)) = 2 := by
  rw [card_graphIsoClass_eq_card_oddIsoClass_add_card_evenIsoClass, card_oddIsoClass_fin_two,
    card_evenIsoClass_fin_two]

private lemma odd_orderOf_iff_pow_three_eq_one_fin_four (g : Equiv.Perm (Fin 4)) :
    Odd (orderOf g) ↔ g ^ 3 = 1 := by
  constructor
  · intro hodd
    have hdvd : orderOf g ∣ 24 := by
      simpa [Fintype.card_perm, Fintype.card_fin, show Nat.factorial 4 = 24 from rfl] using
        orderOf_dvd_card (x := g)
    have hcop : Nat.Coprime (orderOf g) 8 := Nat.Coprime.pow_right 3 hodd.coprime_two_right
    have hdvd3 : orderOf g ∣ 3 :=
      hcop.dvd_of_dvd_mul_left (by simpa [show (24 : ℕ) = 8 * 3 from rfl] using hdvd)
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd3
  · intro hpow
    exact (Nat.odd_iff.mpr (by decide : 3 % 2 = 1)).of_dvd_nat
      (orderOf_dvd_iff_pow_eq_one.mpr hpow)

private lemma orbitCount_eq_card_image_of_sameCycle_iff {α β : Type*} [Fintype α] [DecidableEq β]
    (σ : Equiv.Perm α) (f : α → β) (hiff : ∀ x y : α, σ.SameCycle x y ↔ f x = f y) :
    TauCeti.orbitCount σ = (Finset.univ.image f).card := by
  let S := Finset.univ.image f
  have hbij : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ S :=
    { toFun := Quotient.lift (fun x ↦ ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩)
        fun _ _ h ↦ Subtype.ext ((hiff _ _).mp h)
      invFun := fun y ↦ Quotient.mk _ (Finset.mem_image.mp y.2).choose
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦
        Quotient.sound ((hiff _ _).mpr
          (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ x))).choose_spec.2)
      right_inv := fun y ↦ Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2 }
  rw [TauCeti.orbitCount_def, Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma orbitCount_edgePerm_fin_four_of_pow_eq_one {g : Equiv.Perm (Fin 4)}
    {m : ℕ} (hm : 0 < m) (hgm : g ^ m = 1) :
    TauCeti.orbitCount (edgePerm g) =
      (Finset.univ.image fun e : EdgePair (Fin 4) ↦
        (Finset.range m).image fun i ↦ e.1.map ⇑(g ^ i)).card := by
  let f : EdgePair (Fin 4) → Finset (Sym2 (Fin 4)) :=
    fun e ↦ (Finset.range m).image fun i ↦ e.1.map ⇑(g ^ i)
  have hpow_val : ∀ (k : ℕ) (e : EdgePair (Fin 4)), ((edgePerm g ^ k) e).1 = e.1.map ⇑(g ^ k) := by
    intro k e
    rw [← edgePermHom_apply, ← map_pow, edgePermHom_apply, edgePerm_apply]
  have hstep : ∀ e : EdgePair (Fin 4), f (edgePerm g e) = f e := by
    intro e
    ext s
    simp only [f, edgePerm_apply, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases him : i + 1 < m
      · exact ⟨i + 1, him, by rw [Sym2.map_map, pow_succ]; rfl⟩
      · refine ⟨0, hm, ?_⟩
        rw [Sym2.map_map, ← Equiv.Perm.coe_mul, ← pow_succ, show i + 1 = m by omega, hgm]
        simp
    · rintro ⟨i, hi, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0
        refine ⟨m - 1, Nat.sub_lt hm zero_lt_one, ?_⟩
        rw [Sym2.map_map, ← Equiv.Perm.coe_mul, ← pow_succ, Nat.sub_add_cancel (by omega), hgm]
        simp
      · exact ⟨i - 1, by omega, by
          rw [Sym2.map_map, ← Equiv.Perm.coe_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]⟩
  refine orbitCount_eq_card_image_of_sameCycle_iff (edgePerm g) f fun e₁ e₂ ↦
    ⟨fun hsc ↦ hsc.apply_eq_of_apply_eq hstep, fun heq ↦ ?_⟩
  have hmem : e₁.1 ∈ f e₂ := heq ▸ Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, by simp⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  have he1 : e₁ = (edgePerm g ^ i) e₂ := Subtype.ext (hi.symm.trans (hpow_val i e₂).symm)
  exact ⟨-(i : ℤ), by rw [he1, zpow_neg, zpow_natCast]; exact (edgePerm g ^ i).symm_apply_apply e₂⟩

private lemma orbitCount_edgePerm_fin_four_of_pow_three {g : Equiv.Perm (Fin 4)}
    (hg1 : g ≠ 1) (hg3 : g ^ 3 = 1) : TauCeti.orbitCount (edgePerm g) = 2 := by
  rw [orbitCount_edgePerm_fin_four_of_pow_eq_one (by decide) hg3]
  revert g; decide

private lemma orbitCount_edgePerm_fin_four_of_pow_two {g : Equiv.Perm (Fin 4)}
    (hg1 : g ≠ 1) (hg2 : g ^ 2 = 1) : TauCeti.orbitCount (edgePerm g) = 4 := by
  rw [orbitCount_edgePerm_fin_four_of_pow_eq_one (by decide) hg2]
  revert g; decide

private lemma orbitCount_edgePerm_fin_four_of_order_four {g : Equiv.Perm (Fin 4)}
    (hg2 : g ^ 2 ≠ 1) (hg3 : g ^ 3 ≠ 1) : TauCeti.orbitCount (edgePerm g) = 2 := by
  have hg4 : g ^ 4 = 1 := by revert g; decide
  rw [orbitCount_edgePerm_fin_four_of_pow_eq_one (by decide) hg4]
  revert g; decide

/-- Concrete `Fin 4` count witness: there are `4` pairwise non-isomorphic tournaments on `Fin 4`.
-/
theorem card_tournamentIsoClass_fin_four :
    Fintype.card (TournamentIsoClass (Fin 4)) = 4 := by
  have hmul := card_tournamentIsoClass_mul_factorial (V := Fin 4)
  rw [Fintype.card_fin, show Nat.factorial 4 = 24 from rfl] at hmul
  let S : Finset (Equiv.Perm (Fin 4)) := Finset.univ.filter fun g ↦ g ^ 3 = 1 ∧ g ≠ 1
  have hS_card : S.card = 8 := by decide
  have h1_notMem : (1 : Equiv.Perm (Fin 4)) ∉ S := by simp [S]
  have hpart : oddOrderPerms (Fin 4) = insert 1 S := by
    ext g
    simp only [mem_oddOrderPerms, odd_orderOf_iff_pow_three_eq_one_fin_four,
      Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, S]
    by_cases hg : g = 1 <;> simp [hg]
  have hsum :
      ∑ g ∈ oddOrderPerms (Fin 4), 2 ^ TauCeti.orbitCount (edgePerm g) = 96 := by
    rw [hpart, Finset.sum_insert h1_notMem, edgePerm_one, TauCeti.orbitCount_one,
      Nat.card_eq_fintype_card]
    have h6 : Fintype.card (EdgePair (Fin 4)) = 6 := by decide
    have hS_sum : ∑ g ∈ S, 2 ^ TauCeti.orbitCount (edgePerm g) = ∑ g ∈ S, 4 := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hg' := (Finset.mem_filter.mp hg).2
      rw [orbitCount_edgePerm_fin_four_of_pow_three hg'.2 hg'.1]
      norm_num
    rw [h6, hS_sum, Finset.sum_const, hS_card]
    norm_num
  omega

/-- Concrete `Fin 4` count witness: there are `4` pairwise non-isomorphic even graphs on `Fin 4`.
-/
theorem card_evenIsoClass_fin_four : Fintype.card (EvenIsoClass (Fin 4)) = 4 := by
  rw [card_evenIsoClass_fin_eq_card_tournamentIsoClass 4, card_tournamentIsoClass_fin_four]

/-- Concrete `Fin 4` count witness: there are `11` pairwise non-isomorphic simple graphs on
`Fin 4`. -/
theorem card_graphIsoClass_fin_four : Fintype.card (GraphIsoClass (Fin 4)) = 11 := by
  have hmul := card_graphIsoClass_mul_factorial (V := Fin 4)
  rw [Fintype.card_fin, show Nat.factorial 4 = 24 from rfl] at hmul
  have hodd_sum : ∑ g ∈ oddOrderPerms (Fin 4), 2 ^ TauCeti.orbitCount (edgePerm g) = 96 := by
    have ht := card_tournamentIsoClass_mul_factorial (V := Fin 4)
    rw [card_tournamentIsoClass_fin_four, Fintype.card_fin, show Nat.factorial 4 = 24 from rfl]
      at ht
    omega
  let S2 : Finset (Equiv.Perm (Fin 4)) := Finset.univ.filter fun g ↦ g ^ 2 = 1 ∧ g ≠ 1
  let S4 : Finset (Equiv.Perm (Fin 4)) := Finset.univ.filter fun g ↦ g ^ 2 ≠ 1 ∧ g ^ 3 ≠ 1
  have hS2_card : S2.card = 9 := by decide
  have hS4_card : S4.card = 6 := by decide
  have hdisj24 : Disjoint S2 S4 := by
    rw [Finset.disjoint_left]
    intro g hg2 hg4
    exact (Finset.mem_filter.mp hg4).2.1 (Finset.mem_filter.mp hg2).2.1
  have heven_part : evenOrderPerms (Fin 4) = S2 ∪ S4 := by
    ext g
    simp only [mem_evenOrderPerms, ← Nat.not_odd_iff_even,
      odd_orderOf_iff_pow_three_eq_one_fin_four, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, S2, S4]
    by_cases hg1 : g = 1
    · subst hg1; simp
    · by_cases hg2 : g ^ 2 = 1
      · have hg3 : g ^ 3 ≠ 1 := by
          intro hg3
          have hpow : g ^ 3 = g ^ 2 * g := pow_succ g 2
          rw [hg3, hg2, one_mul] at hpow
          exact hg1 hpow.symm
        simp only [ne_eq, hg1, hg2, hg3, not_false_eq_true, and_self, true_or]
      · by_cases hg3 : g ^ 3 = 1
        · simp only [ne_eq, hg2, hg3, not_false_eq_true, not_true_eq_false, and_false, false_and,
            false_or]
        · simp only [ne_eq, hg2, hg3, not_false_eq_true, false_and, and_self, false_or]
  have heven_sum :
      ∑ g ∈ evenOrderPerms (Fin 4), 2 ^ TauCeti.orbitCount (edgePerm g) = 168 := by
    rw [heven_part, Finset.sum_union hdisj24]
    have hS2_sum : ∑ g ∈ S2, 2 ^ TauCeti.orbitCount (edgePerm g) = ∑ g ∈ S2, 16 := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hg' := (Finset.mem_filter.mp hg).2
      rw [orbitCount_edgePerm_fin_four_of_pow_two hg'.2 hg'.1]
      norm_num
    have hS4_sum : ∑ g ∈ S4, 2 ^ TauCeti.orbitCount (edgePerm g) = ∑ g ∈ S4, 4 := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hg' := (Finset.mem_filter.mp hg).2
      rw [orbitCount_edgePerm_fin_four_of_order_four hg'.1 hg'.2]
      norm_num
    rw [hS2_sum, hS4_sum, Finset.sum_const, Finset.sum_const, hS2_card, hS4_card]
    norm_num
  have hall_sum :
      ∑ g : Equiv.Perm (Fin 4), 2 ^ TauCeti.orbitCount (edgePerm g) = 264 := by
    rw [← oddOrderPerms_union_evenOrderPerms (Fin 4),
      Finset.sum_union (disjoint_oddOrderPerms_evenOrderPerms (Fin 4)), hodd_sum, heven_sum]
  omega

/-- Concrete `Fin 4` count witness: there are `7` pairwise non-isomorphic odd graphs on `Fin 4`.
-/
theorem card_oddIsoClass_fin_four : Fintype.card (OddIsoClass (Fin 4)) = 7 := by
  have hsum := card_graphIsoClass_eq_card_oddIsoClass_add_card_evenIsoClass (V := Fin 4)
  rw [card_graphIsoClass_fin_four, card_evenIsoClass_fin_four] at hsum
  omega

end FiniteWitnesses

end Papers.arxiv_2204_01947
