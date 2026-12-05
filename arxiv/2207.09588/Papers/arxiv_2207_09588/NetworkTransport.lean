module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Bertsekas, "New Auction Algorithms
   for Path Planning, Network Transport, and Reinforcement Learning", arXiv:2207.09588 (v1),
   https://arxiv.org/abs/2207.09588. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09588.Defs
public import Papers.arxiv_2207_09588.Invariants
public import Papers.arxiv_2207_09588.Termination
public import TauCeti.Combinatorics.Network.Flow
public import TauCeti.Combinatorics.Network.Augmentation
public import TauCeti.Combinatorics.Network.AugmentingPath

import TauCeti.Combinatorics.Network.Decomposition

/-!
# Multi-Destination Path Construction and Unweighted Network Transport

Formalization of Section 4.1 (multiple-destination sequential removal with price reuse) and
Section 5.1 (unweighted fixed-flow feasibility Eqs. (5.1)-(5.3), `∞`-capacity reduction, reduced
graph, and APC augmenting-path iteration with price reuse) from `Auction_Path_Planning.tex`.

## Main declarations
- `Papers.arxiv_2207_09588.MultiDestState`,
  `Papers.arxiv_2207_09588.MultiDestState.init`,
  `Papers.arxiv_2207_09588.MultiDestState.visit`,
  `Papers.arxiv_2207_09588.MultiDestStep`,
  `Papers.arxiv_2207_09588.multiDest_first_hit`,
  `Papers.arxiv_2207_09588.multiDest_terminates`,
  `Papers.arxiv_2207_09588.multiDest_fin3_witness`
- `Papers.arxiv_2207_09588.IsFixedFlow`,
  `Papers.arxiv_2207_09588.isFixedFlow_equations`,
  `Papers.arxiv_2207_09588.withTopCapTrunc`,
  `Papers.arxiv_2207_09588.exists_fixedFlow_withTop_iff`
- `Papers.arxiv_2207_09588.reducedDigraph`,
  `Papers.arxiv_2207_09588.reducedDigraph_isLoopless`,
  `Papers.arxiv_2207_09588.positiveReachable_iff_nonempty_reducedWalk`,
  `Papers.arxiv_2207_09588.liftReducedWalk`,
  `Papers.arxiv_2207_09588.fixedFlow_apc_step_dichotomy`,
  `Papers.arxiv_2207_09588.fixedFlow_apc_multi_terminates`

## Source correspondence
- `Auction_Path_Planning.tex` (`arXiv:2207.09588v1`):
  - Section 4.1 (L661): multiple-destination sequential removal with AWPC/APC.
  - Section 5.1 (L698-725, Eqs. (5.1)-(5.3)): unweighted fixed-flow problem, `∞`-capacity
    reduction, reduced graph (`\ddag`), and successive APC flow augmentations with price reuse.

## Formalization Notes
None in this module; see `README.md#formalization-notes` for figure/remark notes in Sections
3.1-3.2, 3.5, and 5.1.
-/

public section

namespace Papers.arxiv_2207_09588

open TauCeti

section MultiDestination
variable {V : Type*}

/-- Phase state of the Section 4.1 multiple-destination AWPC algorithm (L661): remaining
unreached destinations `rem`, finite carried prices `prices`, and constructed simple `s`-to-`t`
paths recorded for reached destinations. -/
@[ext]
structure MultiDestState (D : Digraph V) (s : V) where
  /-- Remaining unreached destinations. -/
  rem : Finset V
  /-- Current finite node prices carried into the next phase. -/
  prices : V → ℝ
  /-- Constructed simple `s`-to-`t` paths recorded for reached destinations. -/
  reached : ∀ t : V, Option { w : ArrowWalk D.AdjHom s t // w.IsPath }

/-- Initial Section 4.1 multiple-destination state with target set `T` and initial prices
`p₀`. -/
def MultiDestState.init (D : Digraph V) (s : V) (T : Finset V) (p₀ : V → ℝ) :
    MultiDestState D s where
  rem := T
  prices := p₀
  reached := fun _ ↦ none

@[simp] lemma MultiDestState.init_rem (D : Digraph V) (s : V) (T : Finset V) (p₀ : V → ℝ) :
    (MultiDestState.init D s T p₀).rem = T := by
  unfold MultiDestState.init; rfl

@[simp] lemma MultiDestState.init_prices (D : Digraph V) (s : V) (T : Finset V) (p₀ : V → ℝ) :
    (MultiDestState.init D s T p₀).prices = p₀ := by
  unfold MultiDestState.init; rfl

@[simp] lemma MultiDestState.init_reached (D : Digraph V) (s : V) (T : Finset V) (p₀ : V → ℝ)
    (t : V) : (MultiDestState.init D s T p₀).reached t = none := by
  unfold MultiDestState.init; rfl

/-- Advances a Section 4.1 state by removing reached destination `u`, updating carried prices to
`pNext`, and recording the constructed simple `s`-to-`u` path `⟨w, hw⟩`. -/
def MultiDestState.visit [DecidableEq V] {D : Digraph V} {s : V} (st : MultiDestState D s)
    (u : V) (pNext : V → ℝ) (w : ArrowWalk D.AdjHom s u) (hw : w.IsPath) :
    MultiDestState D s where
  rem := st.rem.erase u
  prices := pNext
  reached t := if h : t = u then some ⟨h ▸ w, h ▸ hw⟩ else st.reached t

@[simp] lemma MultiDestState.visit_rem [DecidableEq V] {D : Digraph V} {s : V}
    (st : MultiDestState D s) (u : V) (pNext : V → ℝ) (w : ArrowWalk D.AdjHom s u)
    (hw : w.IsPath) : (st.visit u pNext w hw).rem = st.rem.erase u := by
  unfold MultiDestState.visit; rfl

@[simp] lemma MultiDestState.visit_prices [DecidableEq V] {D : Digraph V} {s : V}
    (st : MultiDestState D s) (u : V) (pNext : V → ℝ) (w : ArrowWalk D.AdjHom s u)
    (hw : w.IsPath) : (st.visit u pNext w hw).prices = pNext := by
  unfold MultiDestState.visit; rfl

@[simp] lemma MultiDestState.visit_reached_self [DecidableEq V] {D : Digraph V} {s : V}
    (st : MultiDestState D s) (u : V) (pNext : V → ℝ) (w : ArrowWalk D.AdjHom s u)
    (hw : w.IsPath) : (st.visit u pNext w hw).reached u = some ⟨w, hw⟩ := by
  unfold MultiDestState.visit; simp

lemma MultiDestState.visit_reached_of_ne [DecidableEq V] {D : Digraph V} {s : V}
    (st : MultiDestState D s) {u t : V} (htu : t ≠ u) (pNext : V → ℝ)
    (w : ArrowWalk D.AdjHom s u) (hw : w.IsPath) :
    (st.visit u pNext w hw).reached t = st.reached t := by
  unfold MultiDestState.visit; simp [htu]

/-- Single-phase transition of the Section 4.1 multiple-destination AWPC algorithm (L661):
chooses `t₀ ∈ st.rem`, executes an `IsAWPCRun` from `st.prices` toward `t₀` until first hitting
`u = (seq m).term ∈ st.rem`, updates prices monotonically to `st'.prices`, removes `u` from
`st.rem`, and records the constructed simple `s`-to-`u` path. -/
def MultiDestStep [DecidableEq V] (D : Digraph V) (a : V → V → ℝ) (ε : ℝ) (s : V)
    (st st' : MultiDestState D s) : Prop :=
  ∃ (t₀ : V) (_ : t₀ ∈ st.rem) (m : ℕ) (seq : ℕ → AuctionIterate D s),
    IsAWPCRun a ε s t₀ st.prices seq ∧
    (seq m).term ∈ st.rem ∧ ∃ (hw : (seq m).walk.IsPath),
      (∀ k < m, (seq k).term ∉ st.rem) ∧
      (∀ v, (st.prices v : WithTop ℝ) ≤ (seq m).price v) ∧
      (∀ v, st.prices v ≤ st'.prices v) ∧
      (∀ v, (seq m).price v ≠ ⊤ → (seq m).price v = (st'.prices v : WithTop ℝ)) ∧
      st' = st.visit (seq m).term st'.prices (seq m).walk hw

/-- Single-phase first-hit property for multiple destinations (Sec. 4.1, L661): when `t₀ ∈ R` is
reachable from `s`, any `IsAWPCRun` aimed at `t₀` hits some destination `u ∈ R` at a minimal step
`m`, yielding a simple `s`-to-`u` path and monotonic updated prices. -/
theorem multiDest_first_hit [Finite V] {D : Digraph V} (hloop : D.IsLoopless)
    {a : V → V → ℝ} (hcyc : NonnegCycleWeights D a) {ε : ℝ} (hε : 0 < ε) {s : V}
    {R : Finset V} {t₀ : V} (ht₀ : t₀ ∈ R) (hreach : Nonempty (ArrowWalk D.AdjHom s t₀))
    {p₀ : V → ℝ} {seq : ℕ → AuctionIterate D s} (hrun : IsAWPCRun a ε s t₀ p₀ seq) :
    ∃ m : ℕ, (seq m).term ∈ R ∧ (seq m).walk.IsPath ∧
      (∀ k < m, (seq k).term ∉ R) ∧
      (∀ v, (p₀ v : WithTop ℝ) ≤ (seq m).price v) ∧
      ModDownhillPathProperty a (seq m).price (seq m).walk := by
  classical
  obtain ⟨m₀, hm₀⟩ := awpc_terminates hloop hcyc hε hrun hreach
  have hex : ∃ m, (seq m).term ∈ R := ⟨m₀, hm₀ ▸ ht₀⟩
  let m := Nat.find hex
  have hm_mem : (seq m).term ∈ R := Nat.find_spec hex
  have hmin : ∀ k < m, (seq k).term ∉ R := fun k hk ↦ Nat.find_min hex hk
  have hinv := (awpcInvariant_iff _ _).mp (hrun.invariant hloop hcyc hε.le m)
  have hmono : ∀ v, (p₀ v : WithTop ℝ) ≤ (seq m).price v := fun v ↦ by
    have h0 : (seq 0).price v = (p₀ v : WithTop ℝ) := by
      rw [((isAWPCRun_iff _ _ _ _ _ _).mp hrun).1, AuctionIterate.init_price]
    exact h0 ▸ hrun.price_mono_of_le hloop hcyc hε.le (Nat.zero_le m) v
  exact ⟨m, hm_mem, hinv.2.1, hmin, hmono, hinv.1.to_modDownhill⟩

/-- **Section 4.1 (L661) Multi-Destination Termination**: starting from a finite set `T` of
reachable destinations and arbitrary initial prices `p₀ : V → ℝ`, sequential `MultiDestStep` runs
starting at `MultiDestState.init D s T p₀` terminate in `T.card` phases with `rem = ∅`, monotonic
carried prices `pFinal ≥ p₀`, and a simple `s`-to-`t` path recorded in `reached t` for every
`t ∈ T`. -/
theorem multiDest_terminates [Finite V] [DecidableEq V] {D : Digraph V} (hloop : D.IsLoopless)
    {a : V → V → ℝ} (hcyc : NonnegCycleWeights D a) {ε : ℝ} (hε : 0 < ε) (s : V)
    (T : Finset V) (hreach : ∀ t ∈ T, Nonempty (ArrowWalk D.AdjHom s t)) (p₀ : V → ℝ) :
    ∃ (pFinal : V → ℝ) (states : Fin (T.card + 1) → MultiDestState D s),
      states 0 = MultiDestState.init D s T p₀ ∧
      (states (Fin.last T.card)).rem = ∅ ∧
      (states (Fin.last T.card)).prices = pFinal ∧
      (∀ i : Fin T.card, MultiDestStep D a ε s (states i.castSucc) (states i.succ)) ∧
      (∀ v, p₀ v ≤ pFinal v) ∧
      (∀ t ∈ T, ∃ (w : ArrowWalk D.AdjHom s t) (hw : w.IsPath),
        (states (Fin.last T.card)).reached t = some ⟨w, hw⟩) := by
  classical
  have hrec : ∀ (n : ℕ) (st₀ : MultiDestState D s),
      st₀.rem.card = n → st₀.rem ⊆ T →
      (∀ t ∈ T, t ∉ st₀.rem → ∃ (w : ArrowWalk D.AdjHom s t) (hw : w.IsPath),
        st₀.reached t = some ⟨w, hw⟩) →
      ∃ (states : Fin (n + 1) → MultiDestState D s),
        states 0 = st₀ ∧
        (states (Fin.last n)).rem = ∅ ∧
        (∀ i : Fin n, MultiDestStep D a ε s (states i.castSucc) (states i.succ)) ∧
        (∀ v, st₀.prices v ≤ (states (Fin.last n)).prices v) ∧
        (∀ t ∈ T, ∃ (w : ArrowWalk D.AdjHom s t) (hw : w.IsPath),
          (states (Fin.last n)).reached t = some ⟨w, hw⟩) := by
    intro n
    induction n with
    | zero =>
      intro st₀ hcard _ hrec0
      have hrem : st₀.rem = ∅ := Finset.card_eq_zero.mp hcard
      exact ⟨fun _ ↦ st₀, rfl, hrem, fun i ↦ Fin.elim0 i, fun _ ↦ le_rfl,
        fun t ht ↦ hrec0 t ht (by simp [hrem])⟩
    | succ k ih =>
      intro st₀ hcard hsub hrec0
      have hne : st₀.rem.Nonempty := Finset.card_pos.mp (by omega)
      let t₀ := hne.choose
      have ht₀ : t₀ ∈ st₀.rem := hne.choose_spec
      obtain ⟨seq, hrun⟩ := exists_isAWPCRun (D := D) a ε s t₀ st₀.prices
      obtain ⟨m, huR, huPath, hmin, hmono, -⟩ :=
        multiDest_first_hit hloop hcyc hε ht₀ (hreach t₀ (hsub ht₀)) hrun
      let u := (seq m).term
      let pNext : V → ℝ := fun v ↦ WithTop.untopD (st₀.prices v) ((seq m).price v)
      have hp_next : ∀ v, st₀.prices v ≤ pNext v := fun v ↦ by
        dsimp only [pNext]
        cases hpx : (seq m).price v with
        | top => simp
        | coe b =>
          have hle := hmono v
          rw [hpx, WithTop.coe_le_coe] at hle
          simpa using hle
      have hfin_next : ∀ v, (seq m).price v ≠ ⊤ →
          (seq m).price v = (pNext v : WithTop ℝ) := fun v hv ↦ by
        obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hv
        dsimp only [pNext]; rw [← hb]; rfl
      let st₁ : MultiDestState D s := st₀.visit u pNext (seq m).walk huPath
      have hstep0 : MultiDestStep D a ε s st₀ st₁ :=
        ⟨t₀, ht₀, m, seq, hrun, huR, huPath, hmin, hmono, hp_next, hfin_next, rfl⟩
      have hcard' : st₁.rem.card = k := by
        rw [MultiDestState.visit_rem, Finset.card_erase_of_mem huR, hcard, Nat.add_sub_cancel]
      have hsub' : st₁.rem ⊆ T := by
        rw [MultiDestState.visit_rem]
        exact (Finset.erase_subset u st₀.rem).trans hsub
      have hrec1 : ∀ t ∈ T, t ∉ st₁.rem →
          ∃ (w : ArrowWalk D.AdjHom s t) (hw : w.IsPath), st₁.reached t = some ⟨w, hw⟩ := by
        intro t ht htn
        rw [MultiDestState.visit_rem, Finset.mem_erase, not_and_or, not_not] at htn
        rcases htn with rfl | ht0
        · exact ⟨(seq m).walk, huPath, MultiDestState.visit_reached_self st₀ _ pNext _ huPath⟩
        · obtain ⟨w, hw, hsome⟩ := hrec0 t ht ht0
          have hne_u : t ≠ u := fun h ↦ by
            subst h
            exact ht0 huR
          exact ⟨w, hw, (MultiDestState.visit_reached_of_ne st₀ hne_u pNext _ huPath).trans
            hsome⟩
      obtain ⟨states', hs0, hsempty, hssteps, hsmono, hsreach⟩ := ih st₁ hcard' hsub' hrec1
      let states : Fin (k + 2) → MultiDestState D s := Fin.cons st₀ states'
      have hlast : states (Fin.last (k + 1)) = states' (Fin.last k) := by
        change Fin.cons (α := fun _ ↦ MultiDestState D s) st₀ states' (Fin.last k).succ =
          states' (Fin.last k)
        exact Fin.cons_succ (α := fun _ ↦ MultiDestState D s) st₀ states' (Fin.last k)
      refine ⟨states, rfl, ?_, fun i ↦ ?_, fun v ↦ ?_, ?_⟩
      · rw [hlast]; exact hsempty
      · refine Fin.cases (motive := fun j : Fin (k + 1) ↦
            MultiDestStep D a ε s (states j.castSucc) (states j.succ)) ?_ (fun j ↦ ?_) i
        · simpa [states, hs0] using hstep0
        · simpa [states] using hssteps j
      · rw [hlast]; exact (hp_next v).trans (hsmono v)
      · rw [hlast]; exact hsreach
  obtain ⟨states, hs0, hsempty, hsteps, hmono, hrecT⟩ :=
    hrec T.card (MultiDestState.init D s T p₀) rfl Finset.Subset.rfl
      (fun t ht htn ↦ absurd ht (by simpa using htn))
  exact ⟨(states (Fin.last T.card)).prices, states, hs0, hsempty, rfl, hsteps, hmono, hrecT⟩

/-- Non-degenerate 3-node multi-destination witness instantiating `MultiDestState`,
`MultiDestStep`, and `multiDest_terminates` on a 2-destination digraph (`T = {1, 2}`). -/
theorem multiDest_fin3_witness :
    let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ v = 2)⟩
    let a : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u = 0 ∧ v = 2 then 3 else 1
    ∃ (pFinal : Fin 3 → ℝ) (states : Fin 3 → MultiDestState D 0),
      states 0 = MultiDestState.init D 0 ({1, 2} : Finset (Fin 3)) (fun _ ↦ 0) ∧
      (states 2).rem = ∅ ∧
      (states 2).prices = pFinal ∧
      (∀ i : Fin 2, MultiDestStep D a 1 0 (states i.castSucc) (states i.succ)) ∧
      (∀ v, 0 ≤ pFinal v) ∧
      (states 2).reached 1 ≠ none ∧ (states 2).reached 2 ≠ none := by
  intro D a
  have hloop : D.IsLoopless := fun v hv ↦ by fin_cases v <;> simp [D] at hv
  have hcyc : NonnegCycleWeights D a := by
    rw [nonnegCycleWeights_iff]
    intro u c
    have hnonneg : ∀ {x y : Fin 3} (w : ArrowWalk D.AdjHom x y), 0 ≤ walkWeight a w := by
      intro x y w
      induction w with
      | nil => simp
      | @cons mid z q _ ih =>
        rw [walkWeight_cons]
        have ha : 0 ≤ a mid z := by dsimp [a]; split_ifs <;> norm_num
        linarith
    exact hnonneg c
  have hreach : ∀ t ∈ ({1, 2} : Finset (Fin 3)), Nonempty (ArrowWalk D.AdjHom 0 t) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨(ArrowWalk.nil 0).cons ⟨Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
    · exact ⟨(ArrowWalk.nil 0).cons ⟨Or.inl ⟨rfl, Or.inr rfl⟩⟩⟩
  let T : Finset (Fin 3) := {1, 2}
  obtain ⟨pFinal, states, hs0, hrem, hp, hsteps, hmono, hrec⟩ :=
    multiDest_terminates hloop hcyc zero_lt_one 0 T hreach (fun _ ↦ 0)
  have hcard : T.card = 2 := by decide
  let states' : Fin 3 → MultiDestState D 0 := fun i ↦ states ⟨i.1, by omega⟩
  have h0 : states' 0 = states 0 := congrArg states (Fin.ext rfl)
  have h2 : states' 2 = states (Fin.last T.card) := congrArg states (Fin.ext (by simp [hcard]))
  obtain ⟨w1, hw1, eq1⟩ := hrec 1 (by simp [T])
  obtain ⟨w2, hw2, eq2⟩ := hrec 2 (by simp [T])
  refine ⟨pFinal, states', h0.trans hs0, by rw [h2]; exact hrem, by rw [h2]; exact hp,
    fun i ↦ ?_, hmono, by rw [h2, eq1]; simp, by rw [h2, eq2]; simp⟩
  have hstep := hsteps ⟨i.1, by omega⟩
  have hcs : states' i.castSucc = states (Fin.mk i.1 (by omega)).castSucc :=
    congrArg states (Fin.ext rfl)
  have hsu : states' i.succ = states (Fin.mk i.1 (by omega)).succ :=
    congrArg states (Fin.ext rfl)
  rwa [hcs, hsu]

end MultiDestination

section FixedFlow
variable {V : Type*} {Q : V → V → Type*}

/-- Feasibility predicate for the **Unweighted Fixed-Flow Problem** (Section 5.1, Eqs. (5.1)-(5.3),
L713-719): `f : Flow cap s t` transfers exact supply `r` from `s` to `t`. -/
def IsFixedFlow [Fintype V] [∀ u v, Fintype (Q u v)] (cap : Assignment Q ℝ) (s t : V)
    (r : ℝ) (f : Flow cap s t) : Prop :=
  f.val = r

/-- Definitional equality for `IsFixedFlow`. -/
lemma isFixedFlow_def [Fintype V] [∀ u v, Fintype (Q u v)] (cap : Assignment Q ℝ) (s t : V)
    (r : ℝ) (f : Flow cap s t) : IsFixedFlow cap s t r f = (f.val = r) := by
  unfold IsFixedFlow; rfl

/-- Characterization of `IsFixedFlow`. -/
@[simp, grind =] lemma isFixedFlow_iff [Fintype V] [∀ u v, Fintype (Q u v)]
    (cap : Assignment Q ℝ) (s t : V) (r : ℝ) (f : Flow cap s t) :
    IsFixedFlow cap s t r f ↔ f.val = r := Iff.rfl

/-- **Equations (5.1)-(5.3)** (L713-719): under no incoming arcs to `s` and no outgoing arcs from
`t`, `IsFixedFlow cap s t r f` is equivalent to flow conservation (5.1), source/sink supply `r`
(5.2), and capacity constraints (5.3). -/
theorem isFixedFlow_equations [Fintype V] [∀ u v, Fintype (Q u v)]
    {cap : Assignment Q ℝ} {s t : V} (_hst : s ≠ t) (r : ℝ) (hr : 0 ≤ r)
    (hin_s : ∀ w (e : Q w s), cap e = 0) (hout_t : ∀ w (e : Q t w), cap e = 0)
    (f : Assignment Q ℝ) :
    (∃ fl : Flow cap s t, fl.toFun = f ∧ IsFixedFlow cap s t r fl) ↔
      (∀ i : V, i ≠ s → i ≠ t →
        (∑ j, ∑ e : Q i j, f e) - (∑ j, ∑ e : Q j i, f e) = 0) ∧
      ((∑ j, ∑ e : Q s j, f e) = r ∧ (∑ j, ∑ e : Q j t, f e) = r) ∧
      (∀ ⦃i j : V⦄ (e : Q i j), 0 ≤ f e ∧ f e ≤ cap e) := by
  have f_in_s_zero : (∀ ⦃i j : V⦄ (e : Q i j), 0 ≤ f e ∧ f e ≤ cap e) →
      (∑ j, ∑ e : Q j s, f e) = 0 := fun hbd ↦
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun e _ ↦ by
      have := hbd e; linarith [hin_s j e]
  have f_out_t_zero : (∀ ⦃i j : V⦄ (e : Q i j), 0 ≤ f e ∧ f e ≤ cap e) →
      (∑ j, ∑ e : Q t j, f e) = 0 := fun hbd ↦
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun e _ ↦ by
      have := hbd e; linarith [hout_t j e]
  constructor
  · rintro ⟨fl, rfl, hval⟩
    have hbd : ∀ ⦃i j : V⦄ (e : Q i j), 0 ≤ fl.toFun e ∧ fl.toFun e ≤ cap e :=
      fun _ _ e ↦ ⟨fl.nonneg e, fl.toBoundedFlow.le_upper e⟩
    refine ⟨fun i his hit ↦ ?_, ⟨?_, ?_⟩, hbd⟩
    · have hc := fl.conserve i his hit
      rw [excessAt_def] at hc; linarith
    · have hs := fl.toBoundedFlow.excessAt_source
      rw [excessAt_def, f_in_s_zero hbd, (isFixedFlow_iff _ _ _ _ _).mp hval] at hs; linarith
    · have ht := fl.toBoundedFlow.val_def
      rw [excessAt_def, f_out_t_zero hbd, (isFixedFlow_iff _ _ _ _ _).mp hval] at ht; linarith
  · rintro ⟨hcons, ⟨hs, ht⟩, hbd⟩
    have hmem : f ∈ Set.Icc (0 : Assignment Q ℝ) cap :=
      ⟨fun _ _ e ↦ (hbd e).1, fun _ _ e ↦ (hbd e).2⟩
    let bf : BoundedFlow 0 cap s t :=
      ⟨f, hmem, fun v hvs hvt ↦ by rw [excessAt_def]; linarith [hcons v hvs hvt]⟩
    have hval : bf.val = r := by
      rw [BoundedFlow.val_def, excessAt_def, f_out_t_zero hbd, ht]; ring
    exact ⟨⟨bf, by rw [← BoundedFlow.val_def, hval]; exact hr⟩, rfl, hval⟩

/-- Truncating `WithTop ℝ` capacities at `⊤` to finite bound `r` (L709). -/
def withTopCapTrunc (cap : Assignment Q (WithTop ℝ)) (r : ℝ) : Assignment Q ℝ :=
  fun _ _ e ↦ match cap e with
  | ⊤ => r
  | (c : ℝ) => c

/-- Equivalence of fixed-flow feasibility with `WithTop ℝ` capacities (`0 ≤ cap`, L709) and
finite truncated capacities `withTopCapTrunc cap r`, proved by discarding cycles via
`PathCycleDecomposition`. -/
theorem exists_fixedFlow_withTop_iff [Fintype V] [∀ u v, Fintype (Q u v)]
    {cap : Assignment Q (WithTop ℝ)} (_hcap : ∀ ⦃x y : V⦄ (e : Q x y), (0 : WithTop ℝ) ≤ cap e)
    {s t : V} (_hst : s ≠ t) {r : ℝ} (hr : 0 ≤ r) :
    (∃ f : Assignment Q ℝ,
      (∀ ⦃x y : V⦄ (e : Q x y), (0 : WithTop ℝ) ≤ (f e : WithTop ℝ) ∧ (f e : WithTop ℝ) ≤ cap e) ∧
      (∀ v, v ≠ s → v ≠ t → excessAt f v = 0) ∧ excessAt f t = r) ↔
      ∃ fl : Flow (withTopCapTrunc cap r) s t,
        IsFixedFlow (withTopCapTrunc cap r) s t r fl := by
  classical
  constructor
  · rintro ⟨f, hbd, hcons, ht⟩
    have hf0 : (0 : Assignment Q ℝ) ≤ f := fun _ _ e ↦ by exact_mod_cast (hbd e).1
    let fl0 : Flow f s t := ⟨⟨f, ⟨hf0, le_rfl⟩, hcons⟩, ht.symm ▸ hr⟩
    obtain ⟨D⟩ := nonempty_pathCycleDecomposition hf0
    have hcons' : ∀ v, v ≠ s → v ≠ t → excessAt D.pathAssignment v = 0 := fun v hvs hvt ↦ by
      rw [D.excessAt_pathAssignment]; exact hcons v hvs hvt
    have ht' : excessAt D.pathAssignment t = r := by
      rw [D.excessAt_pathAssignment]; exact ht
    have hmem : D.pathAssignment ∈ Set.Icc (0 : Assignment Q ℝ) (withTopCapTrunc cap r) := by
      refine ⟨D.pathAssignment_nonneg, fun x y e ↦ ?_⟩
      dsimp only [withTopCapTrunc]
      cases hc : cap e with
      | top =>
        have hle := D.pathAssignment_apply_le_val (f := fl0) e
        simpa [fl0, BoundedFlow.val_def, ht] using hle
      | coe c =>
        have hle_c : f e ≤ c := by
          have h1 := (hbd e).2; rw [hc, WithTop.coe_le_coe] at h1; exact h1
        exact (D.pathAssignment_le x y e).trans hle_c
    exact ⟨⟨⟨D.pathAssignment, hmem, hcons'⟩, ht'.symm ▸ hr⟩,
      by simp [IsFixedFlow, BoundedFlow.val_def, ht']⟩
  · rintro ⟨fl, hval⟩
    refine ⟨fl.toFun, fun x y e ↦ ?_, fl.conserve,
      by rw [← fl.toBoundedFlow.val_def]; exact (isFixedFlow_iff _ _ _ _ _).mp hval⟩
    refine ⟨by exact_mod_cast fl.nonneg e, ?_⟩
    have h2 := fl.toBoundedFlow.le_upper e
    cases hc : cap e with
    | top => exact le_top
    | coe c =>
      dsimp [withTopCapTrunc] at h2; rw [hc] at h2; exact_mod_cast h2

/-- The **reduced digraph** `reducedDigraph cap f` (L723 footnote `‡`): a loopless `Digraph V`
having an arc `(u, v)` iff `u ≠ v` and some residual arrow `a : ResidualHom Q u v` has positive
residual capacity under `f`. -/
def reducedDigraph [Fintype V] [∀ u v, Fintype (Q u v)] (cap : Assignment Q ℝ) {s t : V}
    (f : Flow cap s t) : Digraph V where
  Adj u v := u ≠ v ∧ ∃ a : ResidualHom Q u v, 0 < residualCapacity 0 cap f.toFun a

/-- Adjacency characterization for `reducedDigraph`. -/
@[simp, grind =] lemma reducedDigraph_adj [Fintype V] [∀ u v, Fintype (Q u v)]
    (cap : Assignment Q ℝ) {s t : V} (f : Flow cap s t) (u v : V) :
    (reducedDigraph cap f).Adj u v ↔
      u ≠ v ∧ ∃ a : ResidualHom Q u v, 0 < residualCapacity 0 cap f.toFun a :=
  Iff.rfl

/-- `reducedDigraph cap f` is loopless. -/
theorem reducedDigraph_isLoopless [Fintype V] [∀ u v, Fintype (Q u v)] (cap : Assignment Q ℝ)
    {s t : V} (f : Flow cap s t) : (reducedDigraph cap f).IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- `PositiveReachable` in the residual network is equivalent to walk reachability in
`reducedDigraph cap f`. -/
theorem positiveReachable_iff_nonempty_reducedWalk [Fintype V] [∀ u v, Fintype (Q u v)]
    (cap : Assignment Q ℝ) {s t : V} (f : Flow cap s t) :
    PositiveReachable (residualCapacity 0 cap f.toFun) s t ↔
      Nonempty (ArrowWalk (reducedDigraph cap f).AdjHom s t) := by
  classical
  constructor
  · intro hreach
    obtain ⟨p, hp, hpos⟩ :=
      (positiveReachable_iff_exists_isPath (c := residualCapacity 0 cap f.toFun)).mp hreach
    have hnodup : ∀ {x y : V} (q : ArrowWalk (ResidualHom Q) x y),
        q.IsPath → (∀ a ∈ q.arrows, 0 < residualCapacity 0 cap f.toFun a.2.2) →
        Nonempty (ArrowWalk (reducedDigraph cap f).AdjHom x y) := by
      let _ : Quiver V := ⟨ResidualHom Q⟩
      intro x y q hqp hqp_pos
      induction q with
      | nil => exact ⟨ArrowWalk.nil x⟩
      | @cons mid z q₀ e ih =>
        have hq₀_pos : ∀ a ∈ ArrowWalk.arrows (Q := ResidualHom Q) q₀,
            0 < residualCapacity 0 cap f.toFun a.2.2 := fun a ha ↦
          hqp_pos a (by rw [ArrowWalk.arrows_cons]; exact List.mem_append_left _ ha)
        obtain ⟨w₀⟩ := ih (ArrowWalk.IsPath.of_cons (p := q₀) (e := e) hqp) hq₀_pos
        have hne : mid ≠ z := fun h ↦
          ArrowWalk.IsPath.target_notMem_vertices_of_cons (p := q₀) (e := e) hqp
            (h ▸ Quiver.Path.end_mem_vertices q₀)
        have he_pos : 0 < residualCapacity 0 cap f.toFun e :=
          hqp_pos ⟨mid, z, e⟩ (by rw [ArrowWalk.arrows_cons]; simp)
        exact ⟨w₀.cons ⟨hne, ⟨e, he_pos⟩⟩⟩
    exact hnodup p hp hpos
  · rintro ⟨w⟩
    have hpos : ∀ {x y : V}, ArrowWalk (reducedDigraph cap f).AdjHom x y →
        PositiveReachable (residualCapacity 0 cap f.toFun) x y := by
      intro x y q
      induction q with
      | nil => exact PositiveReachable.refl _ _
      | cons _ e ih => exact ih.tail e.down.2.choose e.down.2.choose_spec
    exact hpos w

/-- Lifts a directed walk in `reducedDigraph cap f` to a positive-capacity residual walk in
`ResidualHom Q` with identical vertex sequence. -/
noncomputable def liftReducedWalk [Fintype V] [∀ u v, Fintype (Q u v)]
    (cap : Assignment Q ℝ) {s t : V} (f : Flow cap s t) :
    ∀ {u v : V}, ArrowWalk (reducedDigraph cap f).AdjHom u v → ArrowWalk (ResidualHom Q) u v
  | _, _, .nil u => .nil u
  | _, _, .cons w e => (liftReducedWalk cap f w).cons (Classical.choose e.down.2)

@[simp] lemma liftReducedWalk_vertices [Fintype V] [∀ u v, Fintype (Q u v)]
    (cap : Assignment Q ℝ) {s t : V} (f : Flow cap s t) {u v : V}
    (w : ArrowWalk (reducedDigraph cap f).AdjHom u v) :
    (liftReducedWalk cap f w).vertices = w.vertices := by
  induction w with
  | nil => simp [liftReducedWalk]
  | cons _ _ ih => simp [liftReducedWalk, ih]

lemma liftReducedWalk_pos [Fintype V] [∀ u v, Fintype (Q u v)]
    (cap : Assignment Q ℝ) {s t : V} (f : Flow cap s t) {u v : V}
    (w : ArrowWalk (reducedDigraph cap f).AdjHom u v) :
    ∀ a ∈ (liftReducedWalk cap f w).arrows, 0 < residualCapacity 0 cap f.toFun a.2.2 := by
  induction w with
  | nil => simp [liftReducedWalk]
  | cons w₀ e ih =>
    intro a ha
    rw [liftReducedWalk, ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact ih a ha
    · exact Classical.choose_spec e.down.2

lemma liftReducedWalk_isPath [Fintype V] [∀ u v, Fintype (Q u v)]
    (cap : Assignment Q ℝ) {s t : V} (f : Flow cap s t) {u v : V}
    {w : ArrowWalk (reducedDigraph cap f).AdjHom u v} (hw : w.IsPath) :
    (liftReducedWalk cap f w).IsPath := by
  rwa [ArrowWalk.isPath_def, liftReducedWalk_vertices, ← ArrowWalk.isPath_def]

/-- **Section 5.1 Single-Augmentation APC Dichotomy (L721-725)**: given any flow `f : Flow cap s t`
with `f.val < r` (`s ≠ t`) and arbitrary prices `p : V → ℝ`, every APC run on `reducedDigraph cap f`
either terminates at `t` with an augmenting walk yielding strictly larger flow `f' ≤ r` (and
`f'.val = r` when `r - f.val ≤ bottleneck`), or diverges on `divergentNodes seq` yielding a
saturated `s`-`t` min-cut `S` proving `f.val = arrowSum cap S Sᶜ < r` (infeasibility of `r`). -/
theorem fixedFlow_apc_step_dichotomy [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    {cap : Assignment Q ℝ} {s t : V} (hst : s ≠ t) (f : Flow cap s t) {r : ℝ} (hfr : f.val < r)
    {ε : ℝ} (hε : 0 < ε) (p : V → ℝ) {seq : ℕ → AuctionIterate (reducedDigraph cap f) s}
    (hrun : IsAPCRun (D := reducedDigraph cap f) ε s t p seq) :
    (∃ (m : ℕ) (P : ArrowWalk (ResidualHom Q) s t) (hP_ne : P.arrows ≠ []),
      (seq m).term = t ∧ P.IsPath ∧ (∀ a ∈ P.arrows, 0 < residualCapacity 0 cap f.toFun a.2.2) ∧
      ∃ (f' : Flow cap s t), f.val < f'.val ∧ f'.val ≤ r ∧
        (r - f.val ≤ P.bottleneck (residualCapacity 0 cap f.toFun) hP_ne →
          IsFixedFlow cap s t r f')) ∨
    ((∀ m, (seq m).term ≠ t) ∧ s ∈ divergentNodes seq ∧ t ∉ divergentNodes seq ∧
      ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ f.val = arrowSum cap S Sᶜ ∧ arrowSum cap S Sᶜ < r ∧
        ∀ g : Flow cap s t, ¬ IsFixedFlow cap s t r g) := by
  classical
  by_cases hreach : PositiveReachable (residualCapacity 0 cap f.toFun) s t
  · left
    obtain ⟨m, hm⟩ := apc_terminates (reducedDigraph_isLoopless cap f) hε hrun
      ((positiveReachable_iff_nonempty_reducedWalk cap f).mp hreach)
    have hinv := (awpcInvariant_iff _ _).mp
      (((isAPCRun_iff _ _ _ _ _).mp hrun).invariant (reducedDigraph_isLoopless cap f)
        (nonnegCycleWeights_zero _) hε.le m)
    have haug : ∀ {u : V} (w : ArrowWalk (reducedDigraph cap f).AdjHom s u), u = t → w.IsPath →
        ∃ (P : ArrowWalk (ResidualHom Q) s t) (hP_ne : P.arrows ≠ []),
          P.IsPath ∧ (∀ a ∈ P.arrows, 0 < residualCapacity 0 cap f.toFun a.2.2) ∧
          ∃ (f' : Flow cap s t), f.val < f'.val ∧ f'.val ≤ r ∧
            (r - f.val ≤ P.bottleneck (residualCapacity 0 cap f.toFun) hP_ne →
              IsFixedFlow cap s t r f') := by
      intro u w hut hw_path
      subst u
      let P := liftReducedWalk cap f w
      have hP_path : P.IsPath := liftReducedWalk_isPath cap f hw_path
      have hP_nd : P.arrows.Nodup := hP_path.nodup_arrows
      have hP_ne : P.arrows ≠ [] := ArrowWalk.arrows_ne_nil P hst
      have hP_pos := liftReducedWalk_pos cap f w
      let bn := P.bottleneck (residualCapacity 0 cap f.toFun) hP_ne
      have hbn_pos : 0 < bn := ArrowWalk.lt_bottleneck_iff.mpr hP_pos
      let q := min (r - f.val) bn
      have hq_pos : 0 < q := lt_min (sub_pos.mpr hfr) hbn_pos
      have hq_le : ∀ a ∈ P.arrows, q ≤ residualCapacity 0 cap f.toFun a.2.2 := fun a ha ↦
        (min_le_right _ _).trans (ArrowWalk.bottleneck_le ha)
      let f' := f.augmentWalk P hP_nd hq_pos.le hq_le
      refine ⟨P, hP_ne, hP_path, hP_pos, f', ?_, ?_, ?_⟩
      · rw [f.val_augmentWalk hst]; linarith
      · rw [f.val_augmentWalk hst]; linarith [min_le_left (r - f.val) bn]
      · intro hle
        rw [isFixedFlow_iff, f.val_augmentWalk hst, show q = r - f.val from min_eq_left hle]
        ring
    obtain ⟨P, hP_ne, hP_path, hP_pos, f', hlt, hle, hfix⟩ := haug (seq m).walk hm hinv.2.1
    exact ⟨m, P, hP_ne, hm, hP_path, hP_pos, f', hlt, hle, hfix⟩
  · right
    have hno : IsEmpty (ArrowWalk (reducedDigraph cap f).AdjHom s t) :=
      ⟨fun w ↦ hreach ((positiveReachable_iff_nonempty_reducedWalk cap f).mpr ⟨w⟩)⟩
    obtain ⟨hnt, hs_div, ht_div, -, hclosed⟩ :=
      apc_diverges (reducedDigraph_isLoopless cap f) hε hrun hno
    let S : Finset V := Finset.univ.filter (· ∈ divergentNodes seq)
    have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_div⟩
    have htS : t ∉ S := fun h ↦ ht_div (Finset.mem_filter.mp h).2
    have hres0 : arrowSum (residualCapacity 0 cap f.toFun) S Sᶜ = 0 := by
      refine (arrowSum_eq_zero_iff_of_nonneg (residualCapacity_nonneg f.mem_Icc)).mpr
        fun u hu v hv a ↦ le_antisymm ?_ (residualCapacity_nonneg f.mem_Icc u v a)
      by_contra hpos; rw [not_le] at hpos
      have huv : u ≠ v := fun heq ↦ (Finset.mem_compl.mp hv) (heq ▸ hu)
      have hv_div := hclosed (show (reducedDigraph cap f).Adj u v from ⟨huv, ⟨a, hpos⟩⟩)
        (Finset.mem_filter.mp hu).2
      exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_div⟩)
    have hsub := f.toBoundedFlow.cutBound_sub_val hsS htS
    rw [cutBound_zero_left, hres0, sub_eq_zero] at hsub
    have hval_cut : f.val = arrowSum cap S Sᶜ := hsub.symm
    refine ⟨hnt, hs_div, ht_div, S, hsS, htS, hval_cut, hval_cut ▸ hfr, fun g hg ↦ ?_⟩
    have hle := g.val_le_arrowSum hsS htS
    rw [(isFixedFlow_iff _ _ _ _ _).mp hg] at hle
    linarith [hval_cut ▸ hfr]

/-- **Section 5.1 Multi-Augmentation Finite Termination (L723-733)** for `d`-discrete capacities
(`d > 0`, e.g., unit/integer capacities): starting from `Flow.zero` and arbitrary initial prices
`p₀ : V → ℝ`, iterating APC augmentations with price reuse terminates in finitely many phases
either at a feasible fixed flow of exact supply `r` or with a saturated min-cut proving `r` is
infeasible. -/
theorem fixedFlow_apc_multi_terminates [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    {cap : Assignment Q ℝ} (hcap : 0 ≤ cap) {s t : V} (hst : s ≠ t) {d r : ℝ} (hd : 0 < d)
    (hr0 : 0 ≤ r) (hcap_d : ∀ ⦃u v : V⦄ (e : Q u v), cap e ∈ AddSubgroup.zmultiples d)
    (hr_d : r ∈ AddSubgroup.zmultiples d) {ε : ℝ} (hε : 0 < ε) (p₀ : V → ℝ) :
    (∃ (f : Flow cap s t) (pF : V → ℝ), (∀ v, p₀ v ≤ pF v) ∧ IsFixedFlow cap s t r f) ∨
      (∃ (f : Flow cap s t) (S : Finset V) (p : V → ℝ)
        (seq : ℕ → AuctionIterate (reducedDigraph cap f) s),
        IsAPCRun (D := reducedDigraph cap f) ε s t p seq ∧
        (∀ v, p₀ v ≤ p v) ∧
        (∀ m, (seq m).term ≠ t) ∧ s ∈ divergentNodes seq ∧ t ∉ divergentNodes seq ∧
        s ∈ S ∧ t ∉ S ∧ f.val = arrowSum cap S Sᶜ ∧ arrowSum cap S Sᶜ < r ∧
        ∀ g : Flow cap s t, ¬ IsFixedFlow cap s t r g) := by
  classical
  have hrec : ∀ (k : ℕ) (f : Flow cap s t) (p : V → ℝ),
      (∀ v, p₀ v ≤ p v) →
      (∀ ⦃u v : V⦄ (e : Q u v), f.toFun e ∈ AddSubgroup.zmultiples d) →
      f.val ≤ r → r - f.val ≤ (k : ℝ) * d →
      (∃ (f' : Flow cap s t) (pF : V → ℝ), (∀ v, p₀ v ≤ pF v) ∧ IsFixedFlow cap s t r f') ∨
        (∃ (f' : Flow cap s t) (S : Finset V) (p' : V → ℝ)
          (seq : ℕ → AuctionIterate (reducedDigraph cap f') s),
          IsAPCRun (D := reducedDigraph cap f') ε s t p' seq ∧
          (∀ v, p₀ v ≤ p' v) ∧
          (∀ m, (seq m).term ≠ t) ∧ s ∈ divergentNodes seq ∧ t ∉ divergentNodes seq ∧
          s ∈ S ∧ t ∉ S ∧ f'.val = arrowSum cap S Sᶜ ∧ arrowSum cap S Sᶜ < r ∧
          ∀ g : Flow cap s t, ¬ IsFixedFlow cap s t r g) := by
    intro k
    induction k with
    | zero =>
      intro f p hp₀ _ hle hgap
      have h0 : r - f.val ≤ 0 := by simpa using hgap
      exact Or.inl ⟨f, p, hp₀, le_antisymm hle (by linarith)⟩
    | succ k ih =>
      intro f p hp₀ hf_d hle hgap
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Or.inl ⟨f, p, hp₀, heq⟩
      · obtain ⟨seq, hrun0⟩ := exists_isAWPCRun (D := reducedDigraph cap f) (fun _ _ ↦ 0) ε s t p
        have hrun : IsAPCRun (D := reducedDigraph cap f) ε s t p seq :=
          (isAPCRun_iff _ _ _ _ _).mpr hrun0
        by_cases hreach : PositiveReachable (residualCapacity 0 cap f.toFun) s t
        · obtain ⟨m, hm⟩ := apc_terminates (reducedDigraph_isLoopless cap f) hε hrun
            ((positiveReachable_iff_nonempty_reducedWalk cap f).mp hreach)
          have hinv := (awpcInvariant_iff _ _).mp
            (hrun0.invariant (reducedDigraph_isLoopless cap f) (nonnegCycleWeights_zero _) hε.le m)
          have hstep : ∀ {u : V} (w : ArrowWalk (reducedDigraph cap f).AdjHom s u),
              u = t → w.IsPath →
              ∃ (f' : Flow cap s t),
                (∀ ⦃x y : V⦄ (e : Q x y), f'.toFun e ∈ AddSubgroup.zmultiples d) ∧
                f'.val ≤ r ∧ r - f'.val ≤ (k : ℝ) * d := by
            intro u w hut hw_path
            subst u
            let P := liftReducedWalk cap f w
            have hP_path : P.IsPath := liftReducedWalk_isPath cap f hw_path
            have hP_nd : P.arrows.Nodup := hP_path.nodup_arrows
            have hP_ne : P.arrows ≠ [] := ArrowWalk.arrows_ne_nil P hst
            have hP_pos := liftReducedWalk_pos cap f w
            let bn := P.bottleneck (residualCapacity 0 cap f.toFun) hP_ne
            have hbn_pos : 0 < bn := ArrowWalk.lt_bottleneck_iff.mpr hP_pos
            have hbn_d : bn ∈ AddSubgroup.zmultiples d :=
              ArrowWalk.bottleneck_mem fun a _ ↦
                residualCapacity_mem (AddSubgroup.zmultiples d)
                  (fun _ _ _ ↦ zero_mem _) hcap_d hf_d a.2.2
            have hf_val_d : f.val ∈ AddSubgroup.zmultiples d := by
              rw [f.toBoundedFlow.val_def]
              exact excessAt_mem (H := AddSubgroup.zmultiples d) hf_d t
            have hrf_d : r - f.val ∈ AddSubgroup.zmultiples d :=
              (AddSubgroup.zmultiples d).sub_mem hr_d hf_val_d
            have hq_d : d ≤ min (r - f.val) bn := by
              have hd_le : ∀ x ∈ AddSubgroup.zmultiples d, 0 < x → d ≤ x := fun x hx hpos ↦ by
                obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
                have hz_pos : (0 : ℤ) < z := by
                  by_contra hle0; rw [not_lt] at hle0
                  have : z • d ≤ 0 := smul_nonpos_of_nonpos_of_nonneg hle0 hd.le
                  linarith
                calc d = (1 : ℤ) • d := by simp
                  _ ≤ z • d := smul_le_smul_of_nonneg_right hz_pos hd.le
              exact le_min (hd_le _ hrf_d (sub_pos.mpr hlt)) (hd_le _ hbn_d hbn_pos)
            let q := min (r - f.val) bn
            have hq_mem : q ∈ AddSubgroup.zmultiples d := by
              by_cases hcmp : r - f.val ≤ bn
              · simpa [q, min_eq_left hcmp] using hrf_d
              · simpa [q, min_eq_right (le_of_not_ge hcmp)] using hbn_d
            have hq_pos : 0 < q := lt_of_lt_of_le hd hq_d
            have hq_le : ∀ a ∈ P.arrows, q ≤ residualCapacity 0 cap f.toFun a.2.2 := fun a ha ↦
              (min_le_right _ _).trans (ArrowWalk.bottleneck_le ha)
            let f' := f.augmentWalk P hP_nd hq_pos.le hq_le
            have hf'_d : ∀ ⦃x y : V⦄ (e : Q x y), f'.toFun e ∈ AddSubgroup.zmultiples d :=
              fun _ _ e ↦ f.augmentWalk_mem hf_d hq_mem e
            have hf'_val : f'.val = f.val + q := f.val_augmentWalk hst
            have hle' : f'.val ≤ r := by rw [hf'_val]; linarith [min_le_left (r - f.val) bn]
            have hgap' : r - f'.val ≤ (k : ℝ) * d := by
              rw [hf'_val]; push_cast at hgap; linarith
            exact ⟨f', hf'_d, hle', hgap'⟩
          obtain ⟨f', hf'_d, hle', hgap'⟩ := hstep (seq m).walk hm hinv.2.1
          let p' : V → ℝ := fun v ↦ WithTop.untopD (p v) ((seq m).price v)
          have hp' : ∀ v, p₀ v ≤ p' v := fun v ↦ by
            have h0 : (seq 0).price v = (p v : WithTop ℝ) := by
              rw [((isAWPCRun_iff _ _ _ _ _ _).mp hrun0).1, AuctionIterate.init_price]
            have hmono := h0 ▸ hrun0.price_mono_of_le (reducedDigraph_isLoopless cap f)
              (nonnegCycleWeights_zero _) hε.le (Nat.zero_le m) v
            dsimp only [p']
            cases hpx : (seq m).price v with
            | top => simp [hp₀ v]
            | coe b =>
              rw [hpx, WithTop.coe_le_coe] at hmono
              exact (hp₀ v).trans (by simpa using hmono)
          exact ih f' p' hp' hf'_d hle' hgap'
        · rcases fixedFlow_apc_step_dichotomy hst f hlt hε p hrun with
            ⟨m, P, _, _, _, hP_pos, _⟩ | ⟨hnt, hsd, htd, S, hsS, htS, hval, hlt_cut, hno⟩
          · exact absurd (positiveReachable_def.mpr ⟨P, hP_pos⟩) hreach
          · exact Or.inr ⟨f, S, p, seq, hrun, hp₀, hnt, hsd, htd, hsS, htS, hval, hlt_cut, hno⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hr_d
  have hk0 : 0 ≤ k := by
    by_contra hlt; rw [not_le] at hlt
    have : k • d < 0 := smul_neg_of_neg_of_pos hlt hd
    linarith [hk ▸ this]
  refine hrec k.toNat (Flow.zero hcap) p₀ (fun _ ↦ le_rfl)
    (fun _ _ _ ↦ by rw [Flow.zero_toFun]; exact zero_mem _) (by simp [Flow.val_zero, hr0]) ?_
  rw [Flow.val_zero, sub_zero, ← hk, zsmul_eq_mul, ← Int.toNat_of_nonneg hk0]
  exact le_rfl
end FixedFlow

end Papers.arxiv_2207_09588
