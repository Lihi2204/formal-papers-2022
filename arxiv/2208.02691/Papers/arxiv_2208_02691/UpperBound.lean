module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Infinite
   Separation between General and Chromatic Memory", arXiv:2208.02691,
   https://arxiv.org/abs/2208.02691. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02691.NotPositional

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Proposition 1: Upper Bound on General Memory (`arXiv:2208.02691`, Section 4)

Proves Proposition 1 (`main.tex:452-454`): `genMem ropeLadder = 2`.

Following Section 4 of the paper (`main.tex:455-513`), for any finite arena `A` over `MonotoneMap`
and any Protagonist strategy `S₁` winning from a set `U` of vertices:
1. Using König's lemma, there are only finitely many irregular finite plays with `S₁` starting
   in `U` (`finite_irregPlays`).
2. Replacing regular plays by shorter irregular equivalents yields a strategy `S₁'` whose plays
   from `U` visit only finitely many ant positions in `Ω` (`exists_uniformly_bounded_strategy`).
3. Recording the at most two maximal reachable ant positions at each reachable vertex gives a
   2-state general memory strategy `S₂` winning from every vertex in `U`
   (`exists_two_state_generalMemory_winning`).

## Main definitions

- `IsRegularPlay`, `IsIrregularPlay`: regular and irregular plays (`main.tex:465`).

## Main results

- `exists_two_state_generalMemory_winning`: any winning strategy w.r.t. `RL` can be replaced by
  a 2-state general memory strategy winning from all the same vertices (`main.tex:455-456`).
- `hasGeneralMemoryBound_ropeLadder_two`: `HasGeneralMemoryBound ropeLadder 2`.
- `genMem_ropeLadder_eq_two`: Proposition 1 (`main.tex:452-454`), `genMem ropeLadder = 2`.
-/

public section

namespace Papers.arxiv_2208_02691

universe v

section UpperBound

variable {V : Type v}

/-- A finite play `p` in an arena over `MonotoneMap` is regular (`main.tex:465`) if it has two
prefixes `q₁, q₂` with `q₁.length < q₂.length`, `q₁.target = q₂.target`, and
`antPos q₁.colors = antPos q₂.colors`. -/
def IsRegularPlay {A : Arena MonotoneMap V} (p : FinPath A) : Prop :=
  ∃ q₁ q₂ : FinPath A,
    q₁.IsPrefix p ∧ q₂.IsPrefix p ∧ q₁.length < q₂.length ∧
      q₁.target = q₂.target ∧ antPos q₁.colors = antPos q₂.colors

/-- A finite play is irregular (`main.tex:465`) if it is not regular. -/
def IsIrregularPlay {A : Arena MonotoneMap V} (p : FinPath A) : Prop :=
  ¬ IsRegularPlay p

/-- Characterization of `IsRegularPlay`. -/
theorem isRegularPlay_iff {A : Arena MonotoneMap V} (p : FinPath A) :
    IsRegularPlay p ↔
      ∃ q₁ q₂ : FinPath A,
        q₁.IsPrefix p ∧ q₂.IsPrefix p ∧ q₁.length < q₂.length ∧
          q₁.target = q₂.target ∧ antPos q₁.colors = antPos q₂.colors := by rfl

/-- Characterization of `IsIrregularPlay`. -/
theorem isIrregularPlay_iff {A : Arena MonotoneMap V} (p : FinPath A) :
    IsIrregularPlay p ↔ ¬ IsRegularPlay p := by rfl

/-- Every zero-length play is irregular (`main.tex:472`). -/
theorem isIrregularPlay_nil {A : Arena MonotoneMap V} (w : V) :
    IsIrregularPlay (FinPath.nil (A := A) w) := by
  rintro ⟨q₁, q₂, _, h2, hlt, _, _⟩
  rw [FinPath.isPrefix_iff_eq_take] at h2
  have h0 : q₂.length ≤ 0 := by simpa using h2.1
  omega

/-- Every prefix of an irregular play is irregular (`main.tex:467`). -/
theorem isIrregularPlay_of_isPrefix {A : Arena MonotoneMap V} {p q : FinPath A}
    (hpq : p.IsPrefix q) (hq : IsIrregularPlay q) : IsIrregularPlay p := by
  rintro ⟨r₁, r₂, h1, h2, hlt, ht, ha⟩
  exact hq ⟨r₁, r₂, FinPath.isPrefix_trans h1 hpq, FinPath.isPrefix_trans h2 hpq, hlt, ht, ha⟩

/-- If `p` is irregular and `p.snoc e he` is regular, then `p` has an irregular prefix `q₁`
with the same target and ant position as `p.snoc e he` (`main.tex:473`). -/
private theorem exists_irregular_prefix_of_regular_snoc {A : Arena MonotoneMap V}
    {p : FinPath A} {e : A.Edge} (he : e.source = p.target)
    (hp : IsIrregularPlay p) (hreg : IsRegularPlay (p.snoc e he)) :
    ∃ q₁ : FinPath A, q₁.IsPrefix p ∧ IsIrregularPlay q₁ ∧
      q₁.target = (p.snoc e he).target ∧ antPos q₁.colors = antPos (p.snoc e he).colors := by
  rcases hreg with ⟨q₁, q₂, h1, h2, hlt, ht, ha⟩
  have hq₂ : q₂ = p.snoc e he := by
    rcases FinPath.eq_or_isPrefix_of_isPrefix_snoc he h2 with rfl | h2p
    · rfl
    · have h1p : q₁.IsPrefix p := by
        rcases FinPath.eq_or_isPrefix_of_isPrefix_snoc he h1 with rfl | h1p
        · have hle := (FinPath.isPrefix_iff_eq_take.mp h2p).1
          simp only [FinPath.length_snoc] at hlt
          omega
        · exact h1p
      exact absurd ⟨q₁, q₂, h1p, h2p, hlt, ht, ha⟩ hp
  subst hq₂
  have h1p : q₁.IsPrefix p := by
    rcases FinPath.eq_or_isPrefix_of_isPrefix_snoc he h1 with rfl | h1p
    · exact absurd hlt (Nat.lt_irrefl _)
    · exact h1p
  exact ⟨q₁, h1p, isIrregularPlay_of_isPrefix h1p hp, ht, ha⟩

/-! ### Step 1: Finiteness of Irregular Plays via König's Lemma (`main.tex:465-467`) -/

private def irregPlays {A : Arena MonotoneMap V} (S₁ : Strategy A) (U : Set V) :
    Set (FinPath A) :=
  { p | p.start ∈ U ∧ S₁.IsConsistentFin p ∧ IsIrregularPlay p }

private theorem irregPlays_prefix_closed {A : Arena MonotoneMap V} {S₁ : Strategy A} {U : Set V}
    {p q : FinPath A} (hpq : p.IsPrefix q) (hq : q ∈ irregPlays S₁ U) :
    p ∈ irregPlays S₁ U := by
  have hs : p.start = q.start := (FinPath.isPrefix_iff.mp hpq).1
  exact ⟨hs.symm ▸ hq.1, Strategy.isConsistentFin_of_isPrefix hpq hq.2.1,
    isIrregularPlay_of_isPrefix hpq hq.2.2⟩

/-- There are only finitely many irregular plays with `S₁` starting in `U` (`main.tex:467`). -/
private theorem finite_irregPlays {A : Arena MonotoneMap V} (S₁ : Strategy A) (U : Set V)
    (hwin : ∀ u ∈ U, S₁.IsWinningFrom ropeLadder u) : (irregPlays S₁ U).Finite := by
  classical
  have _ : Finite V := A.finiteV
  have _ : Finite A.Edge := A.finite_edge
  by_contra hinf
  have hInf : (irregPlays S₁ U).Infinite := hinf
  let InfExt : FinPath A → Prop := fun p ↦ { q ∈ irregPlays S₁ U | p.IsPrefix q }.Infinite
  -- Find a starting vertex with infinitely many irregular plays.
  have hcov0 : irregPlays S₁ U ⊆ ⋃ w : V, { q ∈ irregPlays S₁ U | (FinPath.nil w).IsPrefix q } := by
    intro q hq
    refine Set.mem_iUnion.mpr ⟨q.start, hq, FinPath.isPrefix_nil_iff.mpr rfl⟩
  have hex0 : ∃ w : V, InfExt (FinPath.nil w) := by
    by_contra hall
    push Not at hall
    have hfinU : (⋃ w : V, { q ∈ irregPlays S₁ U | (FinPath.nil w).IsPrefix q }).Finite :=
      Set.finite_iUnion fun w ↦ Set.not_infinite.mp (hall w)
    exact hInf (hfinU.subset hcov0)
  -- Every node with infinitely many extensions has an outgoing edge with infinitely many
  -- extensions.
  have hstep : ∀ p : FinPath A, InfExt p →
      ∃ (e : A.Edge) (he : e.source = p.target), InfExt (p.snoc e he) := by
    intro p hp
    let Out := { e : A.Edge // e.source = p.target }
    have hcov : { q ∈ irregPlays S₁ U | p.IsPrefix q } ⊆
        {p} ∪ ⋃ e : Out, { q ∈ irregPlays S₁ U | (p.snoc e.1 e.2).IsPrefix q } := by
      intro q ⟨hqT, hpq⟩
      rw [FinPath.isPrefix_iff_eq_take] at hpq
      rcases Nat.eq_or_lt_of_le hpq.1 with heq | hlt
      · left
        have : p = q := hpq.2.trans (by rw [heq, FinPath.take_length])
        exact this.symm
      · right
        have hlt_ed : p.length < q.edges.length := by rwa [← FinPath.length_eq]
        let e : A.Edge := q.edges[p.length]'hlt_ed
        have hsrc : e.source = p.target :=
          (q.target_take_eq_source hlt_ed).trans (congrArg FinPath.target hpq.2.symm)
        refine Set.mem_iUnion.mpr ⟨⟨e, hsrc⟩, hqT, ?_⟩
        have htake_succ := q.take_succ_eq_snoc hlt_ed
        have hsnoc_eq : p.snoc e hsrc = q.take (p.length + 1) := by
          refine FinPath.ext ?_ ?_
          · rw [FinPath.start_snoc, FinPath.start_take, hpq.2, FinPath.start_take]
          · rw [FinPath.edges_snoc, htake_succ, FinPath.edges_snoc]
            exact congrArg (fun l ↦ l ++ [e]) (congrArg FinPath.edges hpq.2)
        rw [hsnoc_eq]
        exact q.isPrefix_take (p.length + 1)
    by_contra hall
    push Not at hall
    have hfinOut : (⋃ e : Out, { q ∈ irregPlays S₁ U | (p.snoc e.1 e.2).IsPrefix q }).Finite :=
      Set.finite_iUnion fun e ↦ Set.not_infinite.mp (hall e.1 e.2)
    exact hp (((Set.finite_singleton p).union hfinOut).subset hcov)
  -- Build an infinite König branch.
  let v₀ : V := hex0.choose
  let branch : ℕ → { p : FinPath A // InfExt p } :=
    Nat.rec ⟨FinPath.nil v₀, hex0.choose_spec⟩
      (fun _ cur ↦
        let h := hstep cur.1 cur.2
        ⟨cur.1.snoc h.choose h.choose_spec.choose, h.choose_spec.choose_spec⟩)
  let edgeAt : ℕ → A.Edge := fun n ↦ (hstep (branch n).1 (branch n).2).choose
  have hedgeSrc : ∀ n, (edgeAt n).source = (branch n).1.target :=
    fun n ↦ (hstep (branch n).1 (branch n).2).choose_spec.choose
  have hbranch_succ : ∀ n, (branch (n + 1)).1 = (branch n).1.snoc (edgeAt n) (hedgeSrc n) :=
    fun _ ↦ rfl
  have hvalid : ∀ i : ℕ, (edgeAt i).target = (edgeAt (i + 1)).source := by
    intro i
    calc (edgeAt i).target = ((branch i).1.snoc (edgeAt i) (hedgeSrc i)).target :=
          (FinPath.target_snoc _ _ _).symm
      _ = (branch (i + 1)).1.target := by rw [hbranch_succ]
      _ = (edgeAt (i + 1)).source := (hedgeSrc (i + 1)).symm
  let P : InfPath A := ⟨⟨edgeAt⟩, hvalid⟩
  have hPsrc : P.source = v₀ := by
    rw [InfPath.source_eq]
    exact (hedgeSrc 0).trans (FinPath.target_nil v₀)
  have hPtake : ∀ n, P.take n = (branch n).1 := by
    intro n
    induction n with
    | zero =>
      rw [InfPath.take_zero, hPsrc]
      rfl
    | succ k ih =>
      rw [InfPath.take_succ, hbranch_succ]
      refine FinPath.ext ?_ ?_
      · rw [FinPath.start_snoc, FinPath.start_snoc, ih]
      · rw [FinPath.edges_snoc, FinPath.edges_snoc, ih]
        rfl
  -- Every finite prefix of `P` lies in `irregPlays S₁ U`.
  have hP_irreg : ∀ n, P.take n ∈ irregPlays S₁ U := by
    intro n
    have hne : { q ∈ irregPlays S₁ U | (branch n).1.IsPrefix q }.Nonempty :=
      (branch n).2.nonempty
    obtain ⟨q, hqT, hpre⟩ := hne
    rw [hPtake n]
    exact irregPlays_prefix_closed hpre hqT
  have hv0U : v₀ ∈ U := by
    have h0 := (hP_irreg 0).1
    rwa [InfPath.start_take, hPsrc] at h0
  have hPcons : S₁.IsConsistentInf P :=
    (Strategy.isConsistentInf_iff_forall_take S₁ P).mpr fun n ↦ (hP_irreg n).2.1
  have hPwin : P.colors ∈ ropeLadder :=
    (Strategy.isWinningFrom_iff S₁ ropeLadder v₀).mp (hwin v₀ hv0U) P hPsrc hPcons
  rw [mem_ropeLadder_iff_layer_bdd] at hPwin
  obtain ⟨N, hN⟩ := hPwin
  -- Pigeonhole on `(target, layer, side)` gives a regular prefix of `P`.
  let tag : ℕ → V × Fin (N + 1) × Bool := fun n ↦
    ((P.take n).target,
      ⟨(antPos (P.take n).colors).layer,
        Nat.lt_succ_of_le (by rw [InfPath.colors_take_eq_ωTake]; exact hN n)⟩,
      (antPos (P.take n).colors).side)
  obtain ⟨i, j, hij, htag⟩ := Finite.exists_ne_map_eq_of_infinite tag
  have hpair : ∃ a b : ℕ, a < b ∧ (P.take a).target = (P.take b).target ∧
      antPos (P.take a).colors = antPos (P.take b).colors := by
    have htgt : (P.take i).target = (P.take j).target := congrArg Prod.fst htag
    have hlay : (antPos (P.take i).colors).layer = (antPos (P.take j).colors).layer :=
      congrArg (fun x ↦ x.2.1.1) htag
    have hside : (antPos (P.take i).colors).side = (antPos (P.take j).colors).side :=
      congrArg (fun x ↦ x.2.2) htag
    have hant : antPos (P.take i).colors = antPos (P.take j).colors := Omega.ext hlay hside
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, htgt, hant⟩
    · exact ⟨j, i, hgt, htgt.symm, hant.symm⟩
  obtain ⟨a, b, hab, htgt, hant⟩ := hpair
  have hpre_ab : (P.take a).IsPrefix (P.take b) := by
    rw [FinPath.isPrefix_iff_eq_take]
    refine ⟨by simp [Nat.le_of_lt hab], ?_⟩
    refine FinPath.ext (by simp) ?_
    rw [FinPath.edges_take, InfPath.length_take, InfPath.edges_take, InfPath.edges_take]
    refine List.ext_getElem (by simp [Nat.le_of_lt hab]) fun m hm₁ hm₂ ↦ ?_
    simp
  have hreg : IsRegularPlay (P.take b) :=
    ⟨P.take a, P.take b, hpre_ab, FinPath.isPrefix_refl _, by simp [hab], htgt, hant⟩
  exact (hP_irreg b).2.2 hreg

/-! ### Step 2: Uniformly Bounded Strategy `S₁'` (`main.tex:469-474`) -/

private noncomputable def stepRep {A : Arena MonotoneMap V} (S₁ : Strategy A) :
    Option (FinPath A) → A.Edge → Option (FinPath A)
  | none, _ => none
  | some p, e => by
      classical
      exact
        if he : e.source = p.target then
          if ∀ hp : p.target ∈ A.protagonist, e = S₁.move p hp then
            if hreg : IsIrregularPlay p ∧ IsRegularPlay (p.snoc e he) then
              some (exists_irregular_prefix_of_regular_snoc he hreg.1 hreg.2).choose
            else
              some (p.snoc e he)
          else none
        else none

private noncomputable def repPath {A : Arena MonotoneMap V} (S₁ : Strategy A) (U : Set V)
    (p : FinPath A) : Option (FinPath A) := by
  classical
  exact p.edges.foldl (stepRep S₁) (if p.start ∈ U then some (FinPath.nil p.start) else none)

private theorem repPath_nil {A : Arena MonotoneMap V} (S₁ : Strategy A) (U : Set V) (w : V)
    (hw : w ∈ U) : repPath S₁ U (FinPath.nil w) = some (FinPath.nil w) := by
  classical
  simp [repPath, hw]

private theorem repPath_snoc {A : Arena MonotoneMap V} (S₁ : Strategy A) (U : Set V)
    (p : FinPath A) (e : A.Edge) (he : e.source = p.target) :
    repPath S₁ U (p.snoc e he) = stepRep S₁ (repPath S₁ U p) e := by
  classical
  simp [repPath]

/-- From a strategy `S₁` winning from `U`, construct a strategy `S₁'` whose finite plays from `U`
visit only finitely many ant positions in `Ω` (`main.tex:463, 469-474`). -/
private theorem exists_uniformly_bounded_strategy {A : Arena MonotoneMap V} (S₁ : Strategy A)
    (U : Set V) (hwin : ∀ u ∈ U, S₁.IsWinningFrom ropeLadder u) :
    ∃ S₁' : Strategy A,
      { x : Omega | ∃ p : FinPath A, p.start ∈ U ∧ S₁'.IsConsistentFin p ∧
        antPos p.colors = x }.Finite := by
  classical
  let S₁' : Strategy A :=
    { move := fun p hp ↦
        match repPath S₁ U p with
        | some q =>
          if hqt : q.target = p.target then
            S₁.move q (hqt.symm ▸ hp)
          else
            (A.exists_outgoing p.target).choose
        | none => (A.exists_outgoing p.target).choose
      source_move := fun p hp ↦ by
        cases h : repPath S₁ U p with
        | none => exact (A.exists_outgoing p.target).choose_spec
        | some q =>
          change (if hqt : q.target = p.target then S₁.move q (hqt.symm ▸ hp)
            else (A.exists_outgoing p.target).choose).source = p.target
          split_ifs with hqt
          · exact (S₁.source_move q (hqt.symm ▸ hp)).trans hqt
          · exact (A.exists_outgoing p.target).choose_spec }
  have hinv : ∀ p : FinPath A, p.start ∈ U → S₁'.IsConsistentFin p →
      ∃ q ∈ irregPlays S₁ U,
        repPath S₁ U p = some q ∧ q.target = p.target ∧ antPos q.colors = antPos p.colors := by
    intro p
    induction p using FinPath.snoc_induction with
    | hnil w =>
      intro hw _
      rw [FinPath.start_nil] at hw
      refine ⟨FinPath.nil w, ⟨by rwa [FinPath.start_nil], S₁.isConsistentFin_nil w,
        isIrregularPlay_nil w⟩, repPath_nil S₁ U w hw, rfl, rfl⟩
    | hsnoc p e he ih =>
      intro hstart hcons
      rw [FinPath.start_snoc] at hstart
      rw [Strategy.isConsistentFin_snoc_iff] at hcons
      obtain ⟨q, hqT, hrep, hqt, hqa⟩ := ih hstart hcons.1
      have he_src : e.source = q.target := he.trans hqt.symm
      have he_S1 : ∀ hqp : q.target ∈ A.protagonist, e = S₁.move q hqp := by
        intro hqp
        have hpp : p.target ∈ A.protagonist := hqt ▸ hqp
        have heS1' : e = S₁'.move p hpp := hcons.2 hpp
        have hmove : S₁'.move p hpp = S₁.move q hqp := by
          change (match repPath S₁ U p with
            | some q' =>
              if hqt' : q'.target = p.target then S₁.move q' (hqt'.symm ▸ hpp)
              else (A.exists_outgoing p.target).choose
            | none => (A.exists_outgoing p.target).choose) = S₁.move q hqp
          rw [hrep]
          simp only [hqt, ↓reduceDIte]
        exact heS1'.trans hmove
      have hqsnoc_cons : S₁.IsConsistentFin (q.snoc e he_src) :=
        (Strategy.isConsistentFin_snoc_iff S₁ q e he_src).mpr ⟨hqT.2.1, he_S1⟩
      have hqsnoc_start : (q.snoc e he_src).start ∈ U := by
        rw [FinPath.start_snoc]
        exact hqT.1
      have hqsnoc_ant : antPos (q.snoc e he_src).colors = antPos (p.snoc e he).colors := by
        rw [FinPath.colors_snoc, FinPath.colors_snoc, antPos_snoc, antPos_snoc, hqa]
      rw [repPath_snoc, hrep]
      by_cases hreg : IsRegularPlay (q.snoc e he_src)
      · have hcond : IsIrregularPlay q ∧ IsRegularPlay (q.snoc e he_src) := ⟨hqT.2.2, hreg⟩
        let hwit := exists_irregular_prefix_of_regular_snoc he_src hqT.2.2 hreg
        let q₁ := hwit.choose
        have hq₁ := hwit.choose_spec
        refine ⟨q₁, irregPlays_prefix_closed hq₁.1 hqT, ?_, ?_, ?_⟩
        · dsimp only [stepRep]
          split_ifs
          rfl
        · exact hq₁.2.2.1.trans (FinPath.target_snoc q e he_src |>.trans
            (FinPath.target_snoc p e he).symm)
        · exact hq₁.2.2.2.trans hqsnoc_ant
      · refine ⟨q.snoc e he_src, ⟨hqsnoc_start, hqsnoc_cons, hreg⟩, ?_, ?_, hqsnoc_ant⟩
        · dsimp only [stepRep]
          split_ifs
          · rename_i h; exact absurd h.2 hreg
          · rfl
        · simp
  have hfin_irreg := finite_irregPlays S₁ U hwin
  refine ⟨S₁', (hfin_irreg.image (fun q : FinPath A ↦ antPos q.colors)).subset ?_⟩
  rintro x ⟨p, hstart, hcons, rfl⟩
  obtain ⟨q, hqT, _, _, hqa⟩ := hinv p hstart hcons
  exact ⟨q, hqT, hqa⟩

/-! ### Step 3: Two-State General Memory Strategy `S₂` (`main.tex:476-513`) -/

/-- For every finite arena `A` over `MonotoneMap` and every Protagonist strategy `S₁`, there
exists a 2-state general memory strategy `S₂` winning w.r.t. `RL` from every vertex from which
`S₁` wins (`main.tex:455-456`). -/
theorem exists_two_state_generalMemory_winning (A : Arena MonotoneMap V) (S₁ : Strategy A) :
    ∃ S₂ : Strategy A, S₂.HasGeneralMemory 2 ∧
      ∀ u : V, S₁.IsWinningFrom ropeLadder u → S₂.IsWinningFrom ropeLadder u := by
  classical
  let U : Set V := { u | S₁.IsWinningFrom ropeLadder u }
  obtain ⟨S₁', hfin_ant⟩ := exists_uniformly_bounded_strategy S₁ U (fun _ hu ↦ hu)
  let X : Set V := { v | ∃ p : FinPath A, p.start ∈ U ∧ S₁'.IsConsistentFin p ∧ p.target = v }
  let Ωv : V → Set Omega := fun v ↦
    { x | ∃ p : FinPath A, p.start ∈ U ∧ S₁'.IsConsistentFin p ∧ p.target = v ∧
      antPos p.colors = x }
  have hΩv_ne : ∀ v ∈ X, (Ωv v).Nonempty := by
    rintro v ⟨p, hU, hcons, ht⟩
    exact ⟨antPos p.colors, p, hU, hcons, ht, rfl⟩
  have hΩv_fin : ∀ v : V, (Ωv v).Finite := fun v ↦
    hfin_ant.subset fun _ ⟨p, hU, hcons, _, ha⟩ ↦ ⟨p, hU, hcons, ha⟩
  have hmax : ∀ v ∈ X, ∃ m₀ m₁ : Omega, m₀ ∈ Ωv v ∧ m₁ ∈ Ωv v ∧
      (∀ x ∈ Ωv v, x ≤ m₀ ∨ x ≤ m₁) ∧ (Omega.zero ∈ Ωv v → Omega.zero ≤ m₀) :=
    fun v hv ↦ Omega.exists_two_maxima (hΩv_ne v hv) (hΩv_fin v)
  let maxPt : (v : V) → v ∈ X → Bool → Omega := fun v hv b ↦
    if b then (hmax v hv).choose_spec.choose else (hmax v hv).choose
  have hmax_congr : ∀ {v₁ v₂ : V} (hv₁ : v₁ ∈ X) (hv₂ : v₂ ∈ X) (heq : v₁ = v₂) (b : Bool),
      maxPt v₁ hv₁ b = maxPt v₂ hv₂ b := by
    intro v₁ v₂ hv₁ hv₂ heq b
    subst heq
    rfl
  have hmax_mem : ∀ (v : V) (hv : v ∈ X) (b : Bool), maxPt v hv b ∈ Ωv v := by
    intro v hv b
    cases b with
    | false => exact (hmax v hv).choose_spec.choose_spec.1
    | true => exact (hmax v hv).choose_spec.choose_spec.2.1
  have hmax_dom : ∀ (v : V) (hv : v ∈ X) (x : Omega), x ∈ Ωv v →
      x ≤ maxPt v hv false ∨ x ≤ maxPt v hv true :=
    fun v hv x hx ↦ (hmax v hv).choose_spec.choose_spec.2.2.1 x hx
  have hmax_zero : ∀ (v : V) (hv : v ∈ X), Omega.zero ∈ Ωv v → Omega.zero ≤ maxPt v hv false :=
    fun v hv hz ↦ (hmax v hv).choose_spec.choose_spec.2.2.2 hz
  let witPath : (v : V) → (hv : v ∈ X) → Bool → FinPath A :=
    fun v hv b ↦ (hmax_mem v hv b).choose
  have hwit_congr : ∀ {v₁ v₂ : V} (hv₁ : v₁ ∈ X) (hv₂ : v₂ ∈ X) (heq : v₁ = v₂) (b : Bool),
      witPath v₁ hv₁ b = witPath v₂ hv₂ b := by
    intro v₁ v₂ hv₁ hv₂ heq b
    subst heq
    rfl
  have hwit_start : ∀ (v : V) (hv : v ∈ X) (b : Bool), (witPath v hv b).start ∈ U :=
    fun v hv b ↦ (hmax_mem v hv b).choose_spec.1
  have hwit_cons : ∀ (v : V) (hv : v ∈ X) (b : Bool), S₁'.IsConsistentFin (witPath v hv b) :=
    fun v hv b ↦ (hmax_mem v hv b).choose_spec.2.1
  have hwit_tgt : ∀ (v : V) (hv : v ∈ X) (b : Bool), (witPath v hv b).target = v :=
    fun v hv b ↦ (hmax_mem v hv b).choose_spec.2.2.1
  have hwit_ant : ∀ (v : V) (hv : v ∈ X) (b : Bool),
      antPos (witPath v hv b).colors = maxPt v hv b :=
    fun v hv b ↦ (hmax_mem v hv b).choose_spec.2.2.2
  -- 2-state memory structure on `Bool` (`false = 0`, `true = 1`).
  let 𝓜₂ : MemoryStructure A Bool :=
    { tr := fun I e ↦
        if h : ∃ (hu : e.source ∈ X) (hv : e.target ∈ X),
            e.color (maxPt e.source hu I) ∈ Ωv e.target then
          let hu := h.choose
          let hv := h.choose_spec.choose
          if e.color (maxPt e.source hu I) ≤ maxPt e.target hv false then false else true
        else false
      start := false
      finiteM := inferInstance }
  let nextMove : (v : V) → v ∈ A.protagonist → Bool → A.Edge := fun v hvP I ↦
    if hv : v ∈ X then
      S₁'.move (witPath v hv I) (by rw [hwit_tgt v hv I]; exact hvP)
    else
      (A.exists_outgoing v).choose
  have hnext_src : ∀ (v : V) (hvP : v ∈ A.protagonist) (I : Bool),
      (nextMove v hvP I).source = v := by
    intro v hvP I
    dsimp only [nextMove]
    split_ifs with hv
    · exact (S₁'.source_move _ _).trans (hwit_tgt v hv I)
    · exact (A.exists_outgoing v).choose_spec
  let S₂ : Strategy A := Strategy.ofMemory 𝓜₂ nextMove hnext_src
  -- Main invariant (`main.tex:493-512`): every play with `S₂` from `U` stays in `X` and satisfies
  -- `ant(p) ≤ M_I^{target(p)}`.
  have hinv : ∀ p : FinPath A, p.start ∈ U → S₂.IsConsistentFin p →
      ∃ hv : p.target ∈ X, antPos p.colors ≤ maxPt p.target hv (𝓜₂.stateAfter p) := by
    intro p
    induction p using FinPath.snoc_induction with
    | hnil w =>
      intro hw _
      rw [FinPath.start_nil] at hw
      have hwX : w ∈ X :=
        ⟨FinPath.nil w, by rwa [FinPath.start_nil], S₁'.isConsistentFin_nil w, FinPath.target_nil w⟩
      have hzero_mem : Omega.zero ∈ Ωv w :=
        ⟨FinPath.nil w, by rwa [FinPath.start_nil], S₁'.isConsistentFin_nil w,
          FinPath.target_nil w, by rw [FinPath.colors_nil, antPos_nil]⟩
      have hwX' : (FinPath.nil (A := A) w).target ∈ X := by
        rw [FinPath.target_nil]
        exact hwX
      refine ⟨hwX', ?_⟩
      rw [FinPath.colors_nil, antPos_nil, MemoryStructure.stateAfter_nil,
        hmax_congr hwX' hwX (FinPath.target_nil w) false]
      exact hmax_zero w hwX hzero_mem
    | hsnoc q e he ih =>
      intro hstart hcons
      rw [FinPath.start_snoc] at hstart
      rw [Strategy.isConsistentFin_snoc_iff] at hcons
      obtain ⟨huX, hq_le⟩ := ih hstart hcons.1
      set I := 𝓜₂.stateAfter q
      have huX' : e.source ∈ X := he.symm ▸ huX
      have he_src_wit : e.source = (witPath e.source huX' I).target :=
        (hwit_tgt e.source huX' I).symm
      let q_wit := (witPath e.source huX' I).snoc e he_src_wit
      have hqwit_start : q_wit.start ∈ U := by
        rw [FinPath.start_snoc]
        exact hwit_start e.source huX' I
      have hqwit_cons : S₁'.IsConsistentFin q_wit := by
        rw [Strategy.isConsistentFin_snoc_iff]
        refine ⟨hwit_cons e.source huX' I, fun hprot ↦ ?_⟩
        have huP : q.target ∈ A.protagonist := by
          rw [← he, ← hwit_tgt e.source huX' I]
          exact hprot
        have heS2 : e = S₂.move q huP := hcons.2 huP
        rw [Strategy.ofMemory_move] at heS2
        have h1 : nextMove q.target huP I =
            S₁'.move (witPath q.target huX I) (by rw [hwit_tgt q.target huX I]; exact huP) := by
          dsimp only [nextMove]
          split_ifs
          rfl
        have h2 : S₁'.move (witPath q.target huX I) (by rw [hwit_tgt q.target huX I]; exact huP) =
            S₁'.move (witPath e.source huX' I) hprot :=
          S₁'.move_congr (hwit_congr huX huX' he.symm I) _ hprot
        exact heS2.trans (h1.trans h2)
      have hvX : e.target ∈ X :=
        ⟨q_wit, hqwit_start, hqwit_cons, FinPath.target_snoc _ _ _⟩
      have hvX' : (q.snoc e he).target ∈ X := by
        rw [FinPath.target_snoc]
        exact hvX
      have hcol_mem : e.color (maxPt e.source huX' I) ∈ Ωv e.target := by
        refine ⟨q_wit, hqwit_start, hqwit_cons, FinPath.target_snoc _ _ _, ?_⟩
        rw [FinPath.colors_snoc, antPos_snoc, hwit_ant e.source huX' I]
      have hcond : ∃ (hu : e.source ∈ X) (hv : e.target ∈ X),
          e.color (maxPt e.source hu I) ∈ Ωv e.target := ⟨huX', hvX, hcol_mem⟩
      have hstep_le : e.color (maxPt e.source huX' I) ≤
          maxPt e.target hvX (𝓜₂.tr I e) := by
        have hdom := hmax_dom e.target hvX (e.color (maxPt e.source huX' I)) hcol_mem
        change e.color (maxPt e.source huX' I) ≤ maxPt e.target hvX
          (if h : ∃ (hu : e.source ∈ X) (hv : e.target ∈ X),
              e.color (maxPt e.source hu I) ∈ Ωv e.target then
            if e.color (maxPt e.source h.choose I) ≤ maxPt e.target h.choose_spec.choose false then
              false else true
          else false)
        simp only [hcond, ↓reduceDIte]
        split_ifs with hle0
        · exact hle0
        · exact hdom.resolve_left hle0
      have hmono : e.color (antPos q.colors) ≤ e.color (maxPt e.source huX' I) := by
        have hq_le' : antPos q.colors ≤ maxPt e.source huX' I := by
          rw [hmax_congr huX' huX he I]
          exact hq_le
        exact e.color.monotone' hq_le'
      refine ⟨hvX', ?_⟩
      rw [FinPath.colors_snoc, antPos_snoc, MemoryStructure.stateAfter_snoc,
        hmax_congr hvX' hvX (FinPath.target_snoc q e he)]
      exact le_trans hmono hstep_le
  -- Bound the layer across the finite set of pairs `(v, b) ∈ V × Bool`.
  have _ : Finite V := A.finiteV
  let allMax : Set Omega :=
    Set.range fun p : { v : V // v ∈ X } × Bool ↦ maxPt p.1.1 p.1.2 p.2
  have hallMax_fin : allMax.Finite := Set.finite_range _
  have hlayer_bdd : ∃ N : ℕ, ∀ (v : V) (hv : v ∈ X) (b : Bool), (maxPt v hv b).layer ≤ N := by
    by_cases hne : allMax.Nonempty
    · let fs := hallMax_fin.toFinset
      have hfs_ne : fs.Nonempty := by
        obtain ⟨x, hx⟩ := hne
        exact ⟨x, hallMax_fin.mem_toFinset.mpr hx⟩
      refine ⟨(fs.image Omega.layer).max' (hfs_ne.image Omega.layer), fun v hv b ↦ ?_⟩
      have hmem : maxPt v hv b ∈ allMax := ⟨(⟨v, hv⟩, b), rfl⟩
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (hallMax_fin.mem_toFinset.mpr hmem))
    · refine ⟨0, fun v hv b ↦ ?_⟩
      exact absurd ⟨maxPt v hv b, ⟨(⟨v, hv⟩, b), rfl⟩⟩ hne
  obtain ⟨N, hN⟩ := hlayer_bdd
  refine ⟨S₂, ?_, ?_⟩
  · have hmem2 := Strategy.hasGeneralMemory_of_memoryStructure 𝓜₂
      (Strategy.ofMemory_isBuiltOn 𝓜₂ nextMove hnext_src)
    simpa [Fintype.card_bool] using hmem2
  · intro u hu
    rw [Strategy.isWinningFrom_iff]
    intro P hsrc hcons
    rw [mem_ropeLadder_iff_layer_bdd]
    refine ⟨N, fun n ↦ ?_⟩
    rw [← InfPath.colors_take_eq_ωTake]
    have htake_start : (P.take n).start ∈ U := by rwa [InfPath.start_take, hsrc]
    have htake_cons : S₂.IsConsistentFin (P.take n) :=
      (Strategy.isConsistentInf_iff_forall_take S₂ P).mp hcons n
    obtain ⟨hvX, hle⟩ := hinv (P.take n) htake_start htake_cons
    exact le_trans (Omega.layer_le_of_le hle) (hN _ hvX _)

/-- Every finite arena over `MonotoneMap` admits an optimal 2-state general memory strategy
w.r.t. `RL` (`main.tex:455-456`). -/
theorem hasGeneralMemoryBound_ropeLadder_two : HasGeneralMemoryBound ropeLadder 2 := by
  rw [hasGeneralMemoryBound_iff]
  refine ⟨by decide, fun V A ↦ ?_⟩
  obtain ⟨S₁, hopt₁⟩ := Strategy.exists_optimal_strategy A ropeLadder
  obtain ⟨S₂, hmem₂, hwin₂⟩ := exists_two_state_generalMemory_winning A S₁
  refine ⟨S₂, hmem₂, ?_⟩
  rw [Strategy.isOptimal_iff] at hopt₁ ⊢
  intro u hu
  exact hwin₂ u (hopt₁ u hu)

/-- Proposition 1 (`main.tex:452-454`): `GenMem(RL) = 2`. -/
theorem genMem_ropeLadder_eq_two : genMem ropeLadder = 2 := by
  have hle : genMem ropeLadder ≤ 2 := genMem_le_of_bound hasGeneralMemoryBound_ropeLadder_two
  have hgt : (1 : ℕ∞) < genMem ropeLadder := genMem_ropeLadder_gt_one
  have hge : (2 : ℕ∞) ≤ genMem ropeLadder := Order.add_one_le_of_lt hgt
  exact le_antisymm hle hge

end UpperBound

end Papers.arxiv_2208_02691
