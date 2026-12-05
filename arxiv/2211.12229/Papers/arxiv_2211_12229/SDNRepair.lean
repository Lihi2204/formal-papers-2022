module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hossein Hojjat, Philipp Rümmer, "OptiRica: Towards an Efficient Optimizing Horn Solver",
arXiv:2211.12229 (EPTCS 373, 2022, pp. 35-43, DOI 10.4204/EPTCS.373.4),
https://arxiv.org/abs/2211.12229. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Basic
public import Papers.arxiv_2211_12229.HornClauses

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Section 4: Software-Defined Networking (SDN) Repair Case Study

Formalization of the SDN repair case study from Section 4 of Hossein Hojjat and Philipp Rümmer,
*OptiRica: Towards an Efficient Optimizing Horn Solver* (`arXiv:2211.12229`, EPTCS 373, 2022,
pp. 35–43):

1. **Inverted interval lattice for port-range filtering** (Figure 3,
   lines 416–444 and 471):
   Using Mathlib's canonical complete lattice `Interval α`, we construct the inverted interval
   lattice `(Interval (WithTop (WithBot (Fin 3))))ᵒᵈ` corresponding to the closed intervals over
   breakpoints `{-∞, 2, 3, 4, +∞}` (with `0 ↦ 2`, `1 ↦ 3`, `2 ↦ 4`), prove its diagram cardinality
   is `14` (`ncard_fig3Intervals_eq_fourteen`), and prove that the port-blocking parameter
   substitution `m_I(filter) = (port ∉ I)` is monotone on `(Interval α)ᵒᵈ`
   (`monotone_portFilterSubst`), guaranteeing downward-closedness of CHC satisfiability under
   `clauseSatLattice`.
2. **Three-layer data-center SDN topology and parameterized CHC model** (Figure 2, lines
352–412, 448–472, 505–515):
   We model the 10-switch fat-tree network (`T1..T4`, `A1..A4`, `C1, C2`) with packet `(dst, typ)`
   over `ℤ × ℤ` (destinations `1..4` and traffic types `0..7`, with type `0` originating from host
   `H1`), disabled link `A3–T4`, and `C1` filtering `H1` traffic toward `A4`. We prove:
   - **Pre-maintenance safety (with `C2` offline)** (`isSatisfiable_sdn_c2_offline`):
     when core switch `C2` is disabled, no `H1` traffic (`typ = 0`) can reach `T4` (`H4`).
   - **Safety violation when `C2` comes back online** (`not_isSatisfiable_sdn_c2_online`):
     enabling `C2` creates a path `H1 → T1 → A1 → C2 → A4 → T4`, making the CHC safety encoding
     unsatisfiable.
   - **Link-disabling repairs** (Section 4.1–4.2, lines 460–465, 511–515):
     disabling either single link `A4–T4` (`isSatisfiable_sdn_disable_a4t4`) or `C2–A4`
     (`isSatisfiable_sdn_disable_c2a4`), or disconnecting `{A1–C2, A2–C2}`
     (`isSatisfiable_sdn_disable_a1c2_a2c2`), restores satisfiability (network safety).
3. **Fine-grained destination and type filter derivation on link `A4–T4`** (Listing 3, lines
474–501 and 517–532):
   We construct `dstLatt = PowerSetLattice({1..4})`, `typLatt = PowerSetLattice({0..7})`,
   their product `latt2` scored by `|sDst| + |sTyp|`, and
   `latt3 = ClauseSatLattice(latt2, sdnBaseClauses true, {dstFilter, typFilter})` directly using
   `LabeledOptLattice.prod` and `Papers.arxiv_2211_12229.CHC.clauseSatLattice`. We prove:
   - Exact feasibility characterization (`mem_latt3_feasible_iff`):
     `(sDst, sTyp)` is feasible iff `¬ ((3 : Fin 4) ∈ sDst ∧ (0 : Fin 8) ∈ sTyp)`.
   - Exact classification of optimal solutions (`optimalSet_latt3_eq`,
     `ncard_optimalSet_latt3_eq_two`):
     there are precisely **two** optimal solutions, both attaining score `11`:
     - filtering out destination `H4` (`sDst = {1, 2, 3}`, `sTyp = {0..7}`),
     - filtering out packet type `0` (`sDst = {1, 2, 3, 4}`, `sTyp = {1..7}`),
     matching Section 4.2 lines 530–532.

## Main declarations

- `Papers.arxiv_2211_12229.SDNRepair.portFilterSubst`,
  `Papers.arxiv_2211_12229.SDNRepair.monotone_portFilterSubst`,
  `Papers.arxiv_2211_12229.SDNRepair.PortEndpoint`,
  `Papers.arxiv_2211_12229.SDNRepair.portEndpointEquivFin5`,
  `Papers.arxiv_2211_12229.SDNRepair.fig3Intervals`,
  `Papers.arxiv_2211_12229.SDNRepair.ncard_fig3Intervals_eq_fourteen`
- `Papers.arxiv_2211_12229.SDNRepair.Switch`,
  `Papers.arxiv_2211_12229.SDNRepair.sdnBaseClauses`,
  `Papers.arxiv_2211_12229.SDNRepair.isSatisfiable_sdn_c2_offline`,
  `Papers.arxiv_2211_12229.SDNRepair.not_isSatisfiable_sdn_c2_online`,
  `Papers.arxiv_2211_12229.SDNRepair.isSatisfiable_sdn_disable_a4t4`,
  `Papers.arxiv_2211_12229.SDNRepair.isSatisfiable_sdn_disable_c2a4`,
  `Papers.arxiv_2211_12229.SDNRepair.isSatisfiable_sdn_disable_a1c2_a2c2`
- `Papers.arxiv_2211_12229.SDNRepair.dstLatt`,
  `Papers.arxiv_2211_12229.SDNRepair.typLatt`,
  `Papers.arxiv_2211_12229.SDNRepair.latt2`,
  `Papers.arxiv_2211_12229.SDNRepair.latt3`
- `Papers.arxiv_2211_12229.SDNRepair.mem_latt3_feasible_iff`,
  `Papers.arxiv_2211_12229.SDNRepair.maximalFeasibleSet_latt3_eq`,
  `Papers.arxiv_2211_12229.SDNRepair.optimalSet_latt3_eq`,
  `Papers.arxiv_2211_12229.SDNRepair.ncard_optimalSet_latt3_eq_two`

## Source correspondence

- `main.tex` (arXiv:2211.12229 / EPTCS 373):
  - Section 4.1, Figure 3 (`\label{fig:lattice}`, lines 416–444 & 471):
    `portFilterSubst`, `monotone_portFilterSubst`, `fig3Intervals`,
    `ncard_fig3Intervals_eq_fourteen`.
  - Section 4.1, Figure 2 (`\label{fig:example}`, lines 352–412, 448–472):
    `Switch`, `sdnBaseClauses`, `isSatisfiable_sdn_c2_offline`,
    `not_isSatisfiable_sdn_c2_online`, `isSatisfiable_sdn_disable_a4t4`,
    `isSatisfiable_sdn_disable_c2a4`, `isSatisfiable_sdn_disable_a1c2_a2c2`.
  - Section 4.2, Listing 3 (`\label{lst:filtering}`, lines 474–501, 517–532):
    `dstLatt`, `typLatt`, `latt2`, `latt3`, `mem_latt3_feasible_iff`,
    `maximalFeasibleSet_latt3_eq`, `optimalSet_latt3_eq`, `ncard_optimalSet_latt3_eq_two`.

## Formalization Notes

None. See `README.md#formalization-notes` for a minor prose notation note regarding
`$(2, 3)$` vs `$[2, 3]$` in Section 4.1 (line 471 vs Figure 3 line 423).
-/

@[expose] public section

namespace Papers.arxiv_2211_12229.SDNRepair

open Papers.arxiv_2211_12229.CHC

/-! ### Part 1: Inverted interval lattice for port-range filtering -/

section IntervalLattice

/-- Given a port-blocking interval `I : (Interval α)ᵒᵈ` (ordered by reverse inclusion so smaller
blocked ranges lie higher in the lattice), the parameter substitution `m_I(filter)(p) ↔ p ∉ I`
allows precisely packets whose port does not fall in the blocked interval `I`. -/
def portFilterSubst {α : Type*} [PartialOrder α] (I : (Interval α)ᵒᵈ) :
    ParamSubst Unit (fun _ ↦ 1) α :=
  fun _ v ↦ v 0 ∉ ((OrderDual.ofDual I : Interval α) : Set α)

/-- Definitional equality for `portFilterSubst`. -/
theorem portFilterSubst_def {α : Type*} [PartialOrder α] (I : (Interval α)ᵒᵈ) :
    portFilterSubst I = fun _ v ↦ v 0 ∉ ((OrderDual.ofDual I : Interval α) : Set α) := rfl

@[simp, grind =]
lemma portFilterSubst_apply {α : Type*} [PartialOrder α] (I : (Interval α)ᵒᵈ)
    (u : Unit) (v : Fin 1 → α) :
    portFilterSubst I u v ↔ v 0 ∉ ((OrderDual.ofDual I : Interval α) : Set α) := Iff.rfl

/-- `portFilterSubst` is monotone on the inverted interval lattice `(Interval α)ᵒᵈ`: moving up
in the inverted lattice shrinks the blocked interval, hence weakens the filter constraint
(allows more packets), ensuring syntactic downward-closedness of `clauseSatLattice`. -/
theorem monotone_portFilterSubst {α : Type*} [PartialOrder α] :
    Monotone (portFilterSubst (α := α)) := by
  intro I₁ I₂ hle _ v hv hmem
  have hsub : ((OrderDual.ofDual I₂ : Interval α) : Set α) ⊆
      ((OrderDual.ofDual I₁ : Interval α) : Set α) :=
    Interval.coe_subset_coe.mpr hle
  exact hv (hsub hmem)

/-- Extended endpoint type `{-∞, 2, 3, 4, +∞}` represented by `WithTop (WithBot (Fin 3))` where
`0 ↦ 2`, `1 ↦ 3`, `2 ↦ 4`. -/
abbrev PortEndpoint : Type := WithTop (WithBot (Fin 3))

/-- The non-degenerate port-range intervals over `PortEndpoint`: either `⊥` (the empty blocked
set `∅`) or a nonempty closed interval `[l, u]` with `l < +∞` and `u > -∞` (excluding the
degenerate infinity-only intervals `[-∞, -∞]` and `[+∞, +∞]`). -/
def fig3Intervals : Set (Interval PortEndpoint) :=
  {I : Interval PortEndpoint |
    I = ⊥ ∨ ∃ s : NonemptyInterval PortEndpoint, I = s ∧ s.fst ≠ ⊤ ∧ s.snd ≠ ⊥}

/-- Order-preserving bijection between `PortEndpoint = WithTop (WithBot (Fin 3))` and `Fin 5`
mapping `-∞ ↦ 0`, `2 ↦ 1`, `3 ↦ 2`, `4 ↦ 3`, `+∞ ↦ 4`. -/
def portEndpointEquivFin5 : PortEndpoint ≃ Fin 5 where
  toFun := fun x ↦ match x with
    | none => 4
    | some none => 0
    | some (some ⟨0, _⟩) => 1
    | some (some ⟨1, _⟩) => 2
    | some (some ⟨2, _⟩) => 3
  invFun := fun i ↦ match i with
    | ⟨0, _⟩ => some none
    | ⟨1, _⟩ => some (some 0)
    | ⟨2, _⟩ => some (some 1)
    | ⟨3, _⟩ => some (some 2)
    | ⟨4, _⟩ => none
  left_inv := fun x ↦ by
    cases x with
    | none => rfl
    | some y =>
      cases y with
      | bot => rfl
      | coe k => fin_cases k <;> rfl
  right_inv := fun i ↦ by fin_cases i <;> rfl

@[simp]
lemma portEndpointEquivFin5_top : portEndpointEquivFin5 (⊤ : PortEndpoint) = 4 := rfl

@[simp]
lemma portEndpointEquivFin5_bot : portEndpointEquivFin5 (⊥ : PortEndpoint) = 0 := rfl

@[simp]
lemma portEndpointEquivFin5_symm_zero :
    portEndpointEquivFin5.symm 0 = (⊥ : PortEndpoint) := rfl

@[simp]
lemma portEndpointEquivFin5_symm_four :
    portEndpointEquivFin5.symm 4 = (⊤ : PortEndpoint) := rfl

private lemma portEndpointEquivFin5_le_iff (a b : PortEndpoint) :
    a ≤ b ↔ portEndpointEquivFin5 a ≤ portEndpointEquivFin5 b := by
  cases a with
  | none =>
    cases b with
    | none => exact iff_of_true le_rfl le_rfl
    | some yb =>
      cases yb with
      | bot =>
        refine iff_of_false ?_ (by decide)
        change ¬ (⊤ : PortEndpoint) ≤ (⊥ : PortEndpoint)
        exact not_le_of_gt (WithTop.coe_lt_top _)
      | coe kb =>
        fin_cases kb <;>
          exact iff_of_false (not_le_of_gt (WithTop.coe_lt_top _)) (by decide)
  | some ya =>
    cases ya with
    | bot =>
      cases b with
      | none => exact iff_of_true (le_top (a := (⊥ : PortEndpoint))) (by decide)
      | some yb =>
        cases yb with
        | bot => exact iff_of_true le_rfl (by decide)
        | coe kb =>
          fin_cases kb <;>
            exact iff_of_true (WithTop.coe_le_coe.mpr bot_le) (by decide)
    | coe ka =>
      cases b with
      | none => fin_cases ka <;> exact iff_of_true le_top (by decide)
      | some yb =>
        cases yb with
        | bot =>
          fin_cases ka <;>
            exact iff_of_false (fun h ↦ WithBot.not_coe_le_bot _ (WithTop.coe_le_coe.mp h))
              (by decide)
        | coe kb =>
          change ((ka : WithBot (Fin 3)) : PortEndpoint) ≤
            ((kb : WithBot (Fin 3)) : PortEndpoint) ↔ _
          rw [WithTop.coe_le_coe, WithBot.coe_le_coe]
          fin_cases ka <;> fin_cases kb <;> decide

/-- The set `fig3Intervals` of non-degenerate closed intervals over breakpoints `{-∞, 2, 3, 4, +∞}`
contains exactly `14` intervals: `(-∞, 2]`, `[2, 2]`, `(-∞, 3]`, `[2, 3]`, `(-∞, 4]`, `∅`,
`[3, 3]`, `[2, 4]`, `(-∞, +∞)`, `[3, 4]`, `[2, +∞)`, `[4, 4]`, `[3, +∞)`, and `[4, +∞)`. -/
theorem ncard_fig3Intervals_eq_fourteen : fig3Intervals.ncard = 14 := by
  classical
  let allPair : Finset (Fin 5 × Fin 5) :=
    Finset.univ.filter (fun q : Fin 5 × Fin 5 ↦ q.1 ≤ q.2 ∧ q.1 ≠ 4 ∧ q.2 ≠ 0)
  have hallPair_card : allPair.card = 13 := by decide
  have htop : ∀ x : PortEndpoint, x ≠ ⊤ ↔ portEndpointEquivFin5 x ≠ 4 := fun x ↦ by
    cases x with
    | none => exact iff_of_false (not_not.mpr rfl) (by decide)
    | some y =>
      cases y with
      | bot => exact iff_of_true (WithTop.coe_ne_top) (by decide)
      | coe k => fin_cases k <;> exact iff_of_true WithTop.coe_ne_top (by decide)
  have hbot : ∀ x : PortEndpoint, x ≠ ⊥ ↔ portEndpointEquivFin5 x ≠ 0 := fun x ↦ by
    cases x with
    | none => exact iff_of_true (ne_of_gt (WithTop.coe_lt_top _)) (by decide)
    | some y =>
      cases y with
      | bot => exact iff_of_false (not_not.mpr rfl) (by decide)
      | coe k =>
        fin_cases k <;>
          exact iff_of_true (fun h ↦ WithBot.coe_ne_bot (WithTop.coe_inj.mp h)) (by decide)
  let e : fig3Intervals ≃ Option {q // q ∈ allPair} :=
    { toFun := fun ⟨I, hI⟩ ↦
        match I, hI with
        | ⊥, _ => none
        | (s : NonemptyInterval PortEndpoint), hs =>
          some ⟨(portEndpointEquivFin5 s.fst, portEndpointEquivFin5 s.snd),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (portEndpointEquivFin5_le_iff _ _).mp s.fst_le_snd, by
                rcases hs with hbotI | ⟨s', heq, h1, h2⟩
                · exact (WithBot.coe_ne_bot hbotI).elim
                · have hs' : s = s' := Interval.coe_injective heq
                  subst hs'
                  exact ⟨(htop _).mp h1, (hbot _).mp h2⟩⟩⟩
      invFun := fun o ↦
        match o with
        | none => ⟨⊥, Or.inl rfl⟩
        | some ⟨q, hq⟩ =>
          let hq' := (Finset.mem_filter.mp hq).2
          have hle : portEndpointEquivFin5.symm q.1 ≤ portEndpointEquivFin5.symm q.2 := by
            rw [portEndpointEquivFin5_le_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact hq'.1
          have h1 : portEndpointEquivFin5.symm q.1 ≠ ⊤ := by
            rw [htop, Equiv.apply_symm_apply]; exact hq'.2.1
          have h2 : portEndpointEquivFin5.symm q.2 ≠ ⊥ := by
            rw [hbot, Equiv.apply_symm_apply]; exact hq'.2.2
          ⟨(⟨(portEndpointEquivFin5.symm q.1, portEndpointEquivFin5.symm q.2), hle⟩ :
            NonemptyInterval PortEndpoint),
            Or.inr ⟨⟨(portEndpointEquivFin5.symm q.1, portEndpointEquivFin5.symm q.2), hle⟩,
              rfl, h1, h2⟩⟩
      left_inv := fun ⟨I, hI⟩ ↦ by
        cases I with
        | bot => rfl
        | coe s =>
          apply Subtype.ext
          change ((⟨(portEndpointEquivFin5.symm (portEndpointEquivFin5 s.fst),
              portEndpointEquivFin5.symm (portEndpointEquivFin5 s.snd)), _⟩ :
              NonemptyInterval PortEndpoint) : Interval PortEndpoint) = (s : Interval PortEndpoint)
          congr 1
          apply NonemptyInterval.ext
          simp
      right_inv := fun o ↦ by
        cases o with
        | none => rfl
        | some q =>
          apply congrArg some
          apply Subtype.ext
          simp }
  have hcard : Nat.card fig3Intervals = 14 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe,
      hallPair_card]
  rw [← Nat.card_coe_set_eq]
  exact hcard

end IntervalLattice

/-! ### Part 2: Three-layer data-center SDN topology & CHC model -/

section SDNTopology

/-- The 10 switches of the three-layer fat-tree data-center network: Top-of-Rack `T1..T4`,
Aggregation `A1..A4`, and Core `C1, C2`. -/
inductive Switch : Type
  | t1 | t2 | t3 | t4
  | a1 | a2 | a3 | a4
  | c1 | c2
  deriving DecidableEq, Repr

/-- Arity of each switch predicate `s(dst, typ)`: binary over `(dst, typ)`. -/
abbrev switchArity : Switch → ℕ := fun _ ↦ 2

/-- Packet environment `(dst, typ) : ℤ × ℤ` with destinations `1..4` and traffic types `0..7`
(type `0` denotes packets originating from host `H1`). -/
abbrev PktEnv : Type := ℤ × ℤ

/-- Relational atom `sw(dst, typ)` for switch `sw`. -/
def swAtom (sw : Switch) : RelAtom Switch switchArity PktEnv ℤ where
  rel := sw
  args := fun ρ i ↦ match i with
    | ⟨0, _⟩ => ρ.1
    | ⟨1, _⟩ => ρ.2

/-- Filter parameter symbols `dstFilter` and `typFilter`, each unary over `ℤ`. -/
inductive FilterPar : Type
  | dstFilter
  | typFilter
  deriving DecidableEq

/-- Arity of filter parameters (`1` for both `dstFilter` and `typFilter`). -/
abbrev filterParArity : FilterPar → ℕ := fun _ ↦ 1

/-- Unary parameter atom `dstFilter(dst)`. -/
def dstFilterAtom : RelAtom FilterPar filterParArity PktEnv ℤ where
  rel := .dstFilter
  args := fun ρ _ ↦ ρ.1

/-- Unary parameter atom `typFilter(typ)`. -/
def typFilterAtom : RelAtom FilterPar filterParArity PktEnv ℤ where
  rel := .typFilter
  args := fun ρ _ ↦ ρ.2

/-- Forwarding clause `tgt(dst, typ) ← src(dst, typ) ∧ cond(dst, typ)` with no parameters. -/
def linkClause (src tgt : Switch) (cond : PktEnv → Prop) :
    ParamHornClause Switch FilterPar switchArity filterParArity PktEnv ℤ where
  head := some (swAtom tgt)
  body := [swAtom src]
  params := []
  constraint := cond

/-- Ingress clause for host `H1`: injects packets with type `0` and destinations `1..4` at `T1`. -/
def ingressH1 : ParamHornClause Switch FilterPar switchArity filterParArity PktEnv ℤ where
  head := some (swAtom .t1)
  body := []
  params := []
  constraint := fun ρ ↦ (1 ≤ ρ.1 ∧ ρ.1 ≤ 4) ∧ ρ.2 = 0

/-- Ingress clause for hosts `H2, H3, H4`: injects non-`H1` traffic of fixed type `typ`. -/
def ingressOther (sw : Switch) (typ : ℤ) :
    ParamHornClause Switch FilterPar switchArity filterParArity PktEnv ℤ where
  head := some (swAtom sw)
  body := []
  params := []
  constraint := fun ρ ↦ (1 ≤ ρ.1 ∧ ρ.1 ≤ 4) ∧ ρ.2 = typ

/-- Safety property clause: `H1` traffic (`typ = 0`) must not reach `T4` (`H4`). -/
def safetyPropH4 : ParamHornClause Switch FilterPar switchArity filterParArity PktEnv ℤ where
  head := none
  body := [swAtom .t4]
  params := []
  constraint := fun ρ ↦ ρ.2 = 0

/-- Parameterized link clause `A4 → T4`:
`t4(dst, typ) ← a4(dst, typ) ∧ dst = 4 ∧ dstFilter(dst) ∧ typFilter(typ)`. -/
def linkA4T4Param : ParamHornClause Switch FilterPar switchArity filterParArity PktEnv ℤ where
  head := some (swAtom .t4)
  body := [swAtom .a4]
  params := [dstFilterAtom, typFilterAtom]
  constraint := fun ρ ↦ ρ.1 = 4

/-- Core forwarding clauses of the three-layer fat-tree topology, parameterized by a Boolean
`c2Online` controlling whether core switch `C2` is active (`C1 → A4` filters `H1` traffic
`ρ.2 ≠ 0`, and `A3 → T4` is disabled). -/
def sdnBaseClauses (c2Online : Bool) :
    Set (ParamHornClause Switch FilterPar switchArity filterParArity PktEnv ℤ) :=
  { ingressH1,
    ingressOther .t2 1,
    ingressOther .t3 2,
    ingressOther .t4 3,
    safetyPropH4,
    linkClause .t1 .a1 (fun ρ ↦ ρ.1 ≠ 1),
    linkClause .t1 .a2 (fun ρ ↦ ρ.1 ≠ 1),
    linkClause .t2 .a1 (fun ρ ↦ ρ.1 ≠ 2),
    linkClause .t2 .a2 (fun ρ ↦ ρ.1 ≠ 2),
    linkClause .a1 .t1 (fun ρ ↦ ρ.1 = 1),
    linkClause .a1 .t2 (fun ρ ↦ ρ.1 = 2),
    linkClause .a2 .t1 (fun ρ ↦ ρ.1 = 1),
    linkClause .a2 .t2 (fun ρ ↦ ρ.1 = 2),
    linkClause .a1 .c1 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4),
    linkClause .a2 .c1 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4),
    linkClause .c1 .a3 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4),
    linkClause .c1 .a4 (fun ρ ↦ (ρ.1 = 3 ∨ ρ.1 = 4) ∧ ρ.2 ≠ 0),
    linkClause .a3 .t3 (fun ρ ↦ ρ.1 = 3),
    linkClause .a4 .t3 (fun ρ ↦ ρ.1 = 3),
    linkA4T4Param } ∪
  if c2Online then
    { linkClause .a1 .c2 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4),
      linkClause .a2 .c2 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4),
      linkClause .c2 .a3 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4),
      linkClause .c2 .a4 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4) }
  else ∅

/-- Trivial (always-allow) filter substitution `dstFilter ≡ True, typFilter ≡ True`. -/
def allowAllFilter : ParamSubst FilterPar filterParArity ℤ :=
  fun _ _ ↦ True

/-- Shared counterexample derivation: under any filter substitution `m` that permits `(4, 0)` on
`linkA4T4Param`, the online SDN clause set `sdnBaseClauses true` is unsatisfiable via the path
`H1 → T1 → A1 → C2 → A4 → T4`. -/
private theorem not_isSatisfiable_sdn_online_of_allows {m : ParamSubst FilterPar filterParArity ℤ}
    (hdst : dstFilterAtom.eval m (4, 0)) (htyp : typFilterAtom.eval m (4, 0)) :
    ¬ IsSatisfiable (instantiateSet (sdnBaseClauses true) m) := by
  rintro ⟨I, hI⟩
  have hmem : ∀ c ∈ sdnBaseClauses true, (c.instantiate m).Satisfies I :=
    fun c hc ↦ hI _ ⟨c, hc, rfl⟩
  have hT1 : (swAtom .t1).eval I (4, 0) :=
    hmem ingressH1 (by simp [sdnBaseClauses]) (4, 0)
      (by simp [ParamHornClause.instantiate_body, ingressH1])
      ⟨⟨⟨by omega, by omega⟩, rfl⟩, by simp [ingressH1]⟩
  have hA1 : (swAtom .a1).eval I (4, 0) :=
    hmem (linkClause .t1 .a1 (fun ρ ↦ ρ.1 ≠ 1)) (by simp [sdnBaseClauses]) (4, 0)
      (by
        intro a ha
        rw [ParamHornClause.instantiate_body] at ha
        simp only [linkClause, List.mem_singleton] at ha
        subst ha
        exact hT1)
      ⟨by change (4 : ℤ) ≠ 1; omega, by simp [linkClause]⟩
  have hC2 : (swAtom .c2).eval I (4, 0) :=
    hmem (linkClause .a1 .c2 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4)) (by simp [sdnBaseClauses]) (4, 0)
      (by
        intro a ha
        rw [ParamHornClause.instantiate_body] at ha
        simp only [linkClause, List.mem_singleton] at ha
        subst ha
        exact hA1)
      ⟨Or.inr rfl, by simp [linkClause]⟩
  have hA4 : (swAtom .a4).eval I (4, 0) :=
    hmem (linkClause .c2 .a4 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4)) (by simp [sdnBaseClauses]) (4, 0)
      (by
        intro a ha
        rw [ParamHornClause.instantiate_body] at ha
        simp only [linkClause, List.mem_singleton] at ha
        subst ha
        exact hC2)
      ⟨Or.inr rfl, by simp [linkClause]⟩
  have hT4 : (swAtom .t4).eval I (4, 0) := by
    apply hmem linkA4T4Param (by simp [sdnBaseClauses]) (4, 0)
    · intro a ha
      rw [ParamHornClause.instantiate_body] at ha
      simp only [linkA4T4Param, List.mem_singleton] at ha
      subst ha
      exact hA4
    · refine ⟨rfl, ?_⟩
      intro a ha
      simp only [linkA4T4Param, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hdst
      · exact htyp
  exact hmem safetyPropH4 (by simp [sdnBaseClauses]) (4, 0)
    (by
      intro a ha
      rw [ParamHornClause.instantiate_body] at ha
      simp only [safetyPropH4, List.mem_singleton] at ha
      subst ha
      exact hT4)
    ⟨rfl, by simp [safetyPropH4]⟩

/-- Build a safe interpretation where switches in `guarded` reject `H1` traffic (`typ = 0`) and
all other switches accept every packet. -/
private def guardedInterp (guarded : Switch → Prop) : Interp Switch switchArity ℤ :=
  fun sw v ↦ guarded sw → v 1 ≠ 0

/-- Shared model-checking helper for `sdnBaseClauses`: if `guarded` guards `.t4` and leaves
`.t1, .t2, .t3, .a1, .a2, .a3, .c1` unguarded, and the five remaining cross-boundary clauses
(`c1 → a4`, `a4 → t4`, `a1 → c2`, `a2 → c2`, `c2 → a4`) are satisfied whenever present in `S`,
then `guardedInterp guarded` is a model of `instantiateSet S m`. -/
private theorem isSatisfiable_of_guardedInterp {c2Online : Bool}
    {S : Set (ParamHornClause Switch FilterPar switchArity filterParArity PktEnv ℤ)}
    (hS : S ⊆ sdnBaseClauses c2Online)
    {m : ParamSubst FilterPar filterParArity ℤ}
    (guarded : Switch → Prop)
    (hT4 : guarded .t4)
    (hFree : ¬ guarded .t1 ∧ ¬ guarded .t2 ∧ ¬ guarded .t3 ∧
      ¬ guarded .a1 ∧ ¬ guarded .a2 ∧ ¬ guarded .a3 ∧ ¬ guarded .c1)
    (hC1A4 : linkClause .c1 .a4 (fun ρ ↦ (ρ.1 = 3 ∨ ρ.1 = 4) ∧ ρ.2 ≠ 0) ∈ S →
      ((linkClause .c1 .a4 (fun ρ ↦ (ρ.1 = 3 ∨ ρ.1 = 4) ∧ ρ.2 ≠ 0)).instantiate m).Satisfies
        (guardedInterp guarded))
    (hA4T4 : linkA4T4Param ∈ S → (linkA4T4Param.instantiate m).Satisfies (guardedInterp guarded))
    (hA1C2 : c2Online = true → linkClause .a1 .c2 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4) ∈ S →
      ((linkClause .a1 .c2 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4)).instantiate m).Satisfies
        (guardedInterp guarded))
    (hA2C2 : c2Online = true → linkClause .a2 .c2 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4) ∈ S →
      ((linkClause .a2 .c2 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4)).instantiate m).Satisfies
        (guardedInterp guarded))
    (hC2A4 : c2Online = true → linkClause .c2 .a4 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4) ∈ S →
      ((linkClause .c2 .a4 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4)).instantiate m).Satisfies
        (guardedInterp guarded)) :
    IsSatisfiable (instantiateSet S m) := by
  obtain ⟨hT1, hT2, hT3, hA1, hA2, hA3, hC1⟩ := hFree
  refine ⟨guardedInterp guarded, ?_⟩
  rintro d ⟨c, hcS, rfl⟩
  have hc := hS hcS
  simp only [sdnBaseClauses, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hc2
  · exact fun _ _ _ hg ↦ (hT1 hg).elim
  · exact fun _ _ _ hg ↦ (hT2 hg).elim
  · exact fun _ _ _ hg ↦ (hT3 hg).elim
  · exact fun ρ _ ⟨hC, _⟩ _ ↦ by change ρ.2 ≠ 0; have : ρ.2 = 3 := hC.2; omega
  · exact fun ρ hbody ⟨hC, _⟩ ↦
      hbody (swAtom .t4) (by simp [ParamHornClause.instantiate_body, safetyPropH4]) hT4 hC
  · exact fun _ _ _ hg ↦ (hA1 hg).elim
  · exact fun _ _ _ hg ↦ (hA2 hg).elim
  · exact fun _ _ _ hg ↦ (hA1 hg).elim
  · exact fun _ _ _ hg ↦ (hA2 hg).elim
  · exact fun _ _ _ hg ↦ (hT1 hg).elim
  · exact fun _ _ _ hg ↦ (hT2 hg).elim
  · exact fun _ _ _ hg ↦ (hT1 hg).elim
  · exact fun _ _ _ hg ↦ (hT2 hg).elim
  · exact fun _ _ _ hg ↦ (hC1 hg).elim
  · exact fun _ _ _ hg ↦ (hC1 hg).elim
  · exact fun _ _ _ hg ↦ (hA3 hg).elim
  · exact hC1A4 hcS
  · exact fun _ _ _ hg ↦ (hT3 hg).elim
  · exact fun _ _ _ hg ↦ (hT3 hg).elim
  · exact hA4T4 hcS
  · cases c2Online with
    | false => exact hc2.elim
    | true =>
      simp only [↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hc2
      rcases hc2 with rfl | rfl | rfl | rfl
      · exact hA1C2 rfl hcS
      · exact hA2C2 rfl hcS
      · exact fun _ _ _ hg ↦ (hA3 hg).elim
      · exact hC2A4 rfl hcS

/-- Pre-maintenance network safety: when core switch `C2` is offline, the SDN Horn clause model
is satisfiable (no `H1` traffic can reach `H4`). -/
theorem isSatisfiable_sdn_c2_offline :
    IsSatisfiable (instantiateSet (sdnBaseClauses false) allowAllFilter) :=
  isSatisfiable_of_guardedInterp Set.Subset.rfl (fun sw ↦ sw = .a4 ∨ sw = .t4) (Or.inr rfl)
    (by decide)
    (fun _ _ _ ⟨hC, _⟩ _ ↦ hC.2)
    (fun _ _ hbody _ _ ↦
      hbody (swAtom .a4) (by simp [ParamHornClause.instantiate_body, linkA4T4Param]) (Or.inl rfl))
    (fun h _ ↦ by contradiction) (fun h _ ↦ by contradiction) (fun h _ ↦ by contradiction)

/-- Post-maintenance safety violation: when core switch `C2` is brought back online with no
additional filters on `A4–T4`, the packet `(dst = 4, typ = 0)` travels along
`H1 → T1 → A1 → C2 → A4 → T4`, making the CHC system unsatisfiable. -/
theorem not_isSatisfiable_sdn_c2_online :
    ¬ IsSatisfiable (instantiateSet (sdnBaseClauses true) allowAllFilter) :=
  not_isSatisfiable_sdn_online_of_allows trivial trivial

/-- Single-link repair: disabling link `A4–T4` restores network safety. -/
theorem isSatisfiable_sdn_disable_a4t4 :
    IsSatisfiable (instantiateSet (sdnBaseClauses true \ {linkA4T4Param}) allowAllFilter) :=
  isSatisfiable_of_guardedInterp Set.sdiff_subset (fun sw ↦ sw = .t4) rfl (by decide)
    (fun _ _ _ _ hg ↦ by contradiction) (fun h ↦ (h.2 rfl).elim)
    (fun _ _ _ _ _ hg ↦ by contradiction) (fun _ _ _ _ _ hg ↦ by contradiction)
    (fun _ _ _ _ _ hg ↦ by contradiction)

/-- Single-link repair: disabling link `C2–A4` restores network safety. -/
theorem isSatisfiable_sdn_disable_c2a4 :
    IsSatisfiable
      (instantiateSet (sdnBaseClauses true \ {linkClause .c2 .a4 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4)})
        allowAllFilter) :=
  isSatisfiable_of_guardedInterp Set.sdiff_subset (fun sw ↦ sw = .a4 ∨ sw = .t4) (Or.inr rfl)
    (by decide)
    (fun _ _ _ ⟨hC, _⟩ _ ↦ hC.2)
    (fun _ _ hbody _ _ ↦
      hbody (swAtom .a4) (by simp [ParamHornClause.instantiate_body, linkA4T4Param]) (Or.inl rfl))
    (fun _ _ _ _ _ hg ↦ by rcases hg with h | h <;> contradiction)
    (fun _ _ _ _ _ hg ↦ by rcases hg with h | h <;> contradiction)
    (fun _ h ↦ (h.2 rfl).elim)

/-- Two-link repair: disconnecting links `{A1–C2, A2–C2}` restores network safety. -/
theorem isSatisfiable_sdn_disable_a1c2_a2c2 :
    IsSatisfiable
      (instantiateSet
        (sdnBaseClauses true \
          {linkClause .a1 .c2 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4),
           linkClause .a2 .c2 (fun ρ ↦ ρ.1 = 3 ∨ ρ.1 = 4)})
        allowAllFilter) :=
  isSatisfiable_of_guardedInterp Set.sdiff_subset (fun sw ↦ sw = .c2 ∨ sw = .a4 ∨ sw = .t4)
    (Or.inr (Or.inr rfl)) (by decide)
    (fun _ _ _ ⟨hC, _⟩ _ ↦ hC.2)
    (fun _ _ hbody _ _ ↦
      hbody (swAtom .a4) (by simp [ParamHornClause.instantiate_body, linkA4T4Param])
        (Or.inr (Or.inl rfl)))
    (fun _ h ↦ (h.2 (Or.inl rfl)).elim)
    (fun _ h ↦ (h.2 (Or.inr rfl)).elim)
    (fun _ _ _ hbody _ _ ↦
      hbody (swAtom .c2) (by simp [ParamHornClause.instantiate_body, linkClause]) (Or.inl rfl))

end SDNTopology

/-! ### Part 3: Fine-grained filter derivation on link `A4–T4` -/

section FilterDerivation

/-- Destination set `{1, 2, 3, 4}` represented canonically by `Fin 4` via `i ↦ (i.val + 1 : ℤ)`. -/
def dstVal (i : Fin 4) : ℤ := (i.val + 1 : ℕ)

/-- Traffic type set `{0, 1, …, 7}` represented canonically by `Fin 8` via `j ↦ (j.val : ℤ)`. -/
def typVal (j : Fin 8) : ℤ := (j.val : ℕ)

/-- Disjunction formula `⋁_{t ∈ s} (v₀ = dstVal t)` labeling a subset of allowed destinations. -/
def dstDisj (s : Set (Fin 4)) : (Fin 1 → ℤ) → Prop :=
  fun v ↦ ∃ i ∈ s, v 0 = dstVal i

/-- Definitional equality for `dstDisj`. -/
theorem dstDisj_def (s : Set (Fin 4)) : dstDisj s = fun v ↦ ∃ i ∈ s, v 0 = dstVal i := rfl

@[simp, grind =]
lemma dstDisj_apply (s : Set (Fin 4)) (v : Fin 1 → ℤ) :
    dstDisj s v ↔ ∃ i ∈ s, v 0 = dstVal i := Iff.rfl

/-- Disjunction formula `⋁_{t ∈ s} (v₀ = typVal t)` labeling a subset of allowed traffic types. -/
def typDisj (s : Set (Fin 8)) : (Fin 1 → ℤ) → Prop :=
  fun v ↦ ∃ j ∈ s, v 0 = typVal j

/-- Definitional equality for `typDisj`. -/
theorem typDisj_def (s : Set (Fin 8)) : typDisj s = fun v ↦ ∃ j ∈ s, v 0 = typVal j := rfl

@[simp, grind =]
lemma typDisj_apply (s : Set (Fin 8)) (v : Fin 1 → ℤ) :
    typDisj s v ↔ ∃ j ∈ s, v 0 = typVal j := Iff.rfl

/-- Combined parameter substitution assigning `c1` to `dstFilter` and `c2` to `typFilter`. -/
def filterSubst (c1 c2 : (Fin 1 → ℤ) → Prop) : ParamSubst FilterPar filterParArity ℤ :=
  fun p ↦ match p with
    | .dstFilter => c1
    | .typFilter => c2

@[simp, grind =]
lemma filterSubst_dstFilter (c1 c2 : (Fin 1 → ℤ) → Prop) :
    filterSubst c1 c2 .dstFilter = c1 := rfl

@[simp, grind =]
lemma filterSubst_typFilter (c1 c2 : (Fin 1 → ℤ) → Prop) :
    filterSubst c1 c2 .typFilter = c2 := rfl

/-- Powerset optimization lattice of `{1, 2, 3, 4}` labeled by destination disjunctions. -/
noncomputable def dstLatt :
    LabeledOptLattice (Set (Fin 4)) ℕ ((Fin 1 → ℤ) → Prop) :=
  (LabeledOptLattice.powerset (α := Fin 4)).map dstDisj

/-- Powerset optimization lattice of `{0, …, 7}` labeled by type disjunctions. -/
noncomputable def typLatt :
    LabeledOptLattice (Set (Fin 8)) ℕ ((Fin 1 → ℤ) → Prop) :=
  (LabeledOptLattice.powerset (α := Fin 8)).map typDisj

/-- Product optimization lattice of `dstLatt` and `typLatt`, labeled by `filterSubst` and scored by
`|sDst| + |sTyp|`. -/
noncomputable def latt2 :
    LabeledOptLattice (Set (Fin 4) × Set (Fin 8)) ℕ (ParamSubst FilterPar filterParArity ℤ) :=
  dstLatt.prod typLatt filterSubst (· + ·) (fun _ _ _ _ h1 h2 ↦ Nat.add_le_add h1 h2)

/-- The parameter-substitution labeling of `latt2` is monotone. -/
theorem monotone_latt2_getLabel : Monotone latt2.getLabel := by
  rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ ⟨hs, ht⟩ p v hv
  cases p with
  | dstFilter =>
    obtain ⟨i, hi, heq⟩ := hv
    exact ⟨i, hs hi, heq⟩
  | typFilter =>
    obtain ⟨j, hj, heq⟩ := hv
    exact ⟨j, ht hj, heq⟩

/-- Filtered filter-synthesis optimization lattice `clauseSatLattice` over `latt2` and
`sdnBaseClauses true`. -/
noncomputable def latt3 :
    LabeledOptLattice (Set (Fin 4) × Set (Fin 8)) ℕ (ParamSubst FilterPar filterParArity ℤ) :=
  clauseSatLattice latt2 monotone_latt2_getLabel (sdnBaseClauses true)

/-- Exact feasibility characterization for `latt3`: a pair `(sDst, sTyp)` of permitted
destinations and types on link `A4–T4` makes the SDN safe (CHC-satisfiable) if and only if it does
not permit both destination `4` (`(3 : Fin 4)`) and traffic type `0` (`(0 : Fin 8)`). -/
theorem mem_latt3_feasible_iff (p : Set (Fin 4) × Set (Fin 8)) :
    p ∈ latt3.toOptLattice.feasible ↔ ¬ ((3 : Fin 4) ∈ p.1 ∧ (0 : Fin 8) ∈ p.2) := by
  have hdef : p ∈ latt3.toOptLattice.feasible ↔
      IsSatisfiable (instantiateSet (sdnBaseClauses true) (latt2.getLabel p)) := by
    simp [latt3, latt2, dstLatt, typLatt]
  rw [hdef]
  constructor
  · rintro hsat ⟨h4, h0⟩
    have hdst : dstFilterAtom.eval (latt2.getLabel p) (4, 0) :=
      ⟨3, h4, by decide⟩
    have htyp : typFilterAtom.eval (latt2.getLabel p) (4, 0) :=
      ⟨0, h0, by decide⟩
    exact not_isSatisfiable_sdn_online_of_allows hdst htyp hsat
  · intro hnot
    refine isSatisfiable_of_guardedInterp Set.Subset.rfl (fun sw ↦ sw = .t4) rfl (by decide)
      (fun _ _ _ _ hg ↦ by contradiction) ?_
      (fun _ _ _ _ _ hg ↦ by contradiction) (fun _ _ _ _ _ hg ↦ by contradiction)
      (fun _ _ _ _ _ hg ↦ by contradiction)
    intro _ ρ _ ⟨hC, hP⟩ _ hρ2
    change ρ.2 = 0 at hρ2
    have hdst := hP dstFilterAtom (by simp [linkA4T4Param])
    have htyp := hP typFilterAtom (by simp [linkA4T4Param])
    obtain ⟨i, hi, hi_eq⟩ := hdst
    obtain ⟨j, hj, hj_eq⟩ := htyp
    have hρ1 : ρ.1 = 4 := hC
    have hi3 : i = 3 := by
      fin_cases i <;> simp [dstVal, dstFilterAtom, hρ1] at hi_eq
      rfl
    have hj0 : j = 0 := by
      fin_cases j <;> simp [typVal, typFilterAtom, hρ2] at hj_eq
      rfl
    exact hnot ⟨hi3 ▸ hi, hj0 ▸ hj⟩

/-- Filter solution blocking destination `H4` (`dst = 4`) on link `A4–T4` while allowing all other
destinations `{1, 2, 3}` and all 8 traffic types `{0, …, 7}`. -/
def filterDst4Sol : Set (Fin 4) × Set (Fin 8) :=
  (Set.univ \ {(3 : Fin 4)}, Set.univ)

/-- Filter solution blocking `H1` traffic (`typ = 0`) on link `A4–T4` while allowing all 4
destinations `{1, 2, 3, 4}` and all other traffic types `{1, …, 7}`. -/
def filterTyp0Sol : Set (Fin 4) × Set (Fin 8) :=
  (Set.univ, Set.univ \ {(0 : Fin 8)})

/-- Exact classification of maximal feasible elements of `latt3`: the two solutions
`filterDst4Sol` and `filterTyp0Sol` are the sole maximal feasible elements. -/
theorem maximalFeasibleSet_latt3_eq :
    latt3.toOptLattice.maximalFeasibleSet = {filterDst4Sol, filterTyp0Sol} := by
  ext ⟨s, t⟩
  simp only [OptLattice.mem_maximalFeasibleSet_iff, OptLattice.isMaximalFeasible_iff,
    mem_latt3_feasible_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hfeas, hmax⟩
    by_cases h3 : (3 : Fin 4) ∈ s
    · have h0 : (0 : Fin 8) ∉ t := fun h0 ↦ hfeas ⟨h3, h0⟩
      right
      have hle : (s, t) ≤ filterTyp0Sol :=
        ⟨Set.subset_univ s, fun x hx ↦ ⟨Set.mem_univ x, fun hxeq ↦ h0 (hxeq ▸ hx)⟩⟩
      by_contra hne
      have hlt : (s, t) < filterTyp0Sol := lt_of_le_of_ne hle hne
      exact hmax filterTyp0Sol hlt (by simp [filterTyp0Sol])
    · left
      have hle : (s, t) ≤ filterDst4Sol :=
        ⟨fun x hx ↦ ⟨Set.mem_univ x, fun hxeq ↦ h3 (hxeq ▸ hx)⟩, Set.subset_univ t⟩
      by_contra hne
      have hlt : (s, t) < filterDst4Sol := lt_of_le_of_ne hle hne
      exact hmax filterDst4Sol hlt (by simp [filterDst4Sol])
  · rintro (h | h)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨by simp, fun ⟨s', t'⟩ hlt ht' ↦ ?_⟩
      rcases Prod.lt_iff.mp hlt with ⟨hs', ht_le⟩ | ⟨_, ht'⟩
      · obtain ⟨a, has', ha⟩ := Set.exists_of_ssubset hs'
        have ha3 : a = 3 := by simpa using ha
        subst ha3
        exact ht' ⟨has', ht_le (Set.mem_univ 0)⟩
      · exact ht'.not_subset (Set.subset_univ t')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨by simp, fun ⟨s', t'⟩ hlt ht' ↦ ?_⟩
      rcases Prod.lt_iff.mp hlt with ⟨hs', _⟩ | ⟨hs_le, ht_ss⟩
      · exact hs'.not_subset (Set.subset_univ s')
      · obtain ⟨b, hbt', hb⟩ := Set.exists_of_ssubset ht_ss
        have hb0 : b = 0 := by simpa using hb
        subst hb0
        exact ht' ⟨hs_le (Set.mem_univ 3), hbt'⟩

private lemma card_univ_sdiff_singleton {α : Type*} [Fintype α] (a : α) :
    Nat.card ((Set.univ \ {a} : Set α)) = Fintype.card α - 1 := by
  classical
  have heq : (Set.univ \ {a} : Set α) = ((Finset.univ.erase a : Finset α) : Set α) := by
    ext x; simp
  rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ]

/-- `filterDst4Sol` attains the optimal score `11` (`3 + 8 = 11`). -/
theorem obj_filterDst4Sol : latt3.toOptLattice.obj filterDst4Sol = 11 := by
  simp only [latt3, latt2, dstLatt, typLatt, filterDst4Sol, clauseSatLattice_obj,
    LabeledOptLattice.prod_toOptLattice, OptLattice.prod_obj, LabeledOptLattice.map_toOptLattice,
    LabeledOptLattice.powerset_toOptLattice, OptLattice.powerset_obj]
  rw [card_univ_sdiff_singleton, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
  decide

/-- `filterTyp0Sol` also attains the optimal score `11` (`4 + 7 = 11`). -/
theorem obj_filterTyp0Sol : latt3.toOptLattice.obj filterTyp0Sol = 11 := by
  simp only [latt3, latt2, dstLatt, typLatt, filterTyp0Sol, clauseSatLattice_obj,
    LabeledOptLattice.prod_toOptLattice, OptLattice.prod_obj, LabeledOptLattice.map_toOptLattice,
    LabeledOptLattice.powerset_toOptLattice, OptLattice.powerset_obj]
  rw [card_univ_sdiff_singleton, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
  decide

/-- The fine-grained filter optimization problem `latt3` on link `A4–T4` has precisely two optimal
solutions — filtering out destination `H4` (`filterDst4Sol`) or filtering out traffic type `0`
(`filterTyp0Sol`) — both with score `11`. -/
theorem optimalSet_latt3_eq :
    latt3.toOptLattice.optimalSet = {filterDst4Sol, filterTyp0Sol} := by
  ext p
  rw [OptLattice.mem_optimalSet_iff, latt3.toOptLattice.isOptimal_iff_forall_maximalFeasible]
  simp only [maximalFeasibleSet_latt3_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro ⟨hmax, _⟩
    have hm : p ∈ latt3.toOptLattice.maximalFeasibleSet := hmax
    rw [maximalFeasibleSet_latt3_eq] at hm
    exact hm
  · intro hp
    have hmax : latt3.toOptLattice.IsMaximalFeasible p := by
      rw [← OptLattice.mem_maximalFeasibleSet_iff, maximalFeasibleSet_latt3_eq]
      exact hp
    refine ⟨hmax, fun m hm ↦ ?_⟩
    rcases hp with rfl | rfl <;> rcases hm with rfl | rfl <;>
      simp only [obj_filterDst4Sol, obj_filterTyp0Sol, le_rfl]

/-- There are exactly `2` optimal solutions in `latt3.optimalSet`. -/
theorem ncard_optimalSet_latt3_eq_two :
    latt3.toOptLattice.optimalSet.ncard = 2 := by
  rw [optimalSet_latt3_eq]
  have hne : filterDst4Sol ≠ filterTyp0Sol := fun h ↦ by
    have h1 := congrArg Prod.fst h
    have : (3 : Fin 4) ∈ (Set.univ \ {(3 : Fin 4)} : Set (Fin 4)) := by
      rw [show (Set.univ \ {(3 : Fin 4)} : Set (Fin 4)) = Set.univ from h1]
      exact Set.mem_univ 3
    simp at this
  rw [Set.ncard_insert_of_notMem (by simp [hne]), Set.ncard_singleton]

end FilterDerivation

end Papers.arxiv_2211_12229.SDNRepair
