module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Markakis, Georgios
   Papasotiropoulos, "On the Complexity of Winner Determination and Strategic Control in
   Conditional Approval Voting", arXiv:2202.01660, https://arxiv.org/abs/2202.01660. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Lattice.Nat

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Conditional Approval Voting: Core Definitions, Semantics, and Example 1

This module formalizes Section 2 (`sec:prelims`) and the graph-theoretic definitions of
Section 4 (`sec:opt`) of Markakis and Papasotiropoulos (`arXiv:2202.01660`, staged TeX title:
*Computational Aspects of Conditional Minisum Approval Voting in Elections with Interdependent
Issues*):

* **Conditional approval ballots and profiles** (`main.tex:162-171`): `IssueBallot`, `Profile`,
  `Profile.WellFormed`, `Profile.InDegreeLe`.
* **Dissatisfaction and Conditional Minisum (CMS)** (`main.tex:205-238`):
  `IssueBallot.isSatisfied`, `IssueBallot.isDissatisfied`, `voterDissat`,
  `Profile.totalDissat`, `Profile.totalDissatList`, `Profile.optCost`.
* **Global dependency graph and undirected version** (`main.tex:392-396, 404, 475`):
  `Profile.globalDepAdj`, `Profile.globalUndirGraph`.
* **Example 1** (`main.tex:173-226`, ): `example1Profile`, verification
  of all 24 dissatisfaction table entries `δ_i(s)`, and optimality of `wm c̄` with cost `1`.
* **Machine encodings**: `encIssueBallot` and `encProfile` with polynomial-time projection and
  constructor rules for `Turing.MultiTapeTM.ComputableInPolyTime`.
-/

public section

namespace Papers.arxiv_2202_01660

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Conditional approval ballots and profiles (`main.tex:162-171`) -/

/-- A voter's conditional approval ballot on a single issue `I_j` (`main.tex:162-164`).
`preds` lists the direct predecessors `N_i^-(I_j)` in the voter's dependency graph `G_i`, and
`approved` lists the approved conditional statements `{t : d}`, where `t` specifies outcomes for
the predecessors in the order of `preds` and `d` is the approved outcome for `I_j`. -/
@[ext]
structure IssueBallot where
  /-- Direct predecessors `N_i^-(I_j)` of issue `I_j` in `G_i`. -/
  preds : List ℕ
  /-- Approved conditional statements `{t : d} ∈ B_i^j`. -/
  approved : List (List Bool × Bool)
  deriving DecidableEq

instance : Inhabited IssueBallot := ⟨⟨[], []⟩⟩

/-- A conditional approval voting profile `P = (I, V, B)` over `numIssues` binary issues
`I = {0, ..., numIssues - 1}` and `ballots.length` voters (`main.tex:162-171`). Entry
`ballots[i][j]` is voter `i`'s ballot projection `B_i^j` on issue `j`. -/
@[ext]
structure Profile where
  /-- Number `m` of binary issues. -/
  numIssues : ℕ
  /-- List of `n` voter ballots, each specifying one `IssueBallot` per issue. -/
  ballots : List (List IssueBallot)
  deriving DecidableEq

instance : Inhabited Profile := ⟨⟨0, []⟩⟩

/-- Number `n` of voters in a conditional approval voting profile. -/
@[expose] def Profile.numVoters (P : Profile) : ℕ :=
  P.ballots.length

/-- Structural well-formedness of a conditional approval voting profile (`main.tex:156-171`):
every voter supplies one ballot per issue, each issue's predecessor list is duplicate-free and
consists of distinct other issues in `{0, ..., m - 1}`, and every conditional statement `{t : d}`
matches the arity `|N_i^-(I_j)|`. -/
def Profile.WellFormed (P : Profile) : Prop :=
  ∀ b ∈ P.ballots,
    b.length = P.numIssues ∧
    ∀ (j : ℕ) (hj : j < b.length),
      (b[j].preds).Nodup ∧
      (∀ u ∈ b[j].preds, u < P.numIssues ∧ u ≠ j) ∧
      (∀ td ∈ b[j].approved, td.1.length = b[j].preds.length)

/-- Maximum in-degree bound `Δ_i ≤ k` for every voter `i` (`main.tex:169`). -/
def Profile.InDegreeLe (P : Profile) (k : ℕ) : Prop :=
  ∀ b ∈ P.ballots, ∀ ib ∈ b, ib.preds.length ≤ k

/-- Characterization of `Profile.WellFormed`. -/
theorem Profile.wellFormed_iff {P : Profile} :
    P.WellFormed ↔
      ∀ b ∈ P.ballots,
        b.length = P.numIssues ∧
        ∀ (j : ℕ) (hj : j < b.length),
          (b[j].preds).Nodup ∧
          (∀ u ∈ b[j].preds, u < P.numIssues ∧ u ≠ j) ∧
          (∀ td ∈ b[j].approved, td.1.length = b[j].preds.length) := by rfl

/-- Every voter ballot in a well-formed profile has length `P.numIssues`. -/
theorem Profile.WellFormed.ballot_length {P : Profile} (hP : P.WellFormed)
    {b : List IssueBallot} (hb : b ∈ P.ballots) : b.length = P.numIssues :=
  (hP b hb).1

/-- Every issue's predecessor list in a well-formed profile is duplicate-free. -/
theorem Profile.WellFormed.preds_nodup {P : Profile} (hP : P.WellFormed)
    {b : List IssueBallot} (hb : b ∈ P.ballots) {j : ℕ} (hj : j < b.length) :
    b[j].preds.Nodup :=
  ((hP b hb).2 j hj).1

/-- Every predecessor of issue `j` in a well-formed profile is a valid issue `< P.numIssues`. -/
theorem Profile.WellFormed.preds_lt {P : Profile} (hP : P.WellFormed)
    {b : List IssueBallot} (hb : b ∈ P.ballots) {j : ℕ} (hj : j < b.length)
    {u : ℕ} (hu : u ∈ b[j].preds) : u < P.numIssues :=
  (((hP b hb).2 j hj).2.1 u hu).1

/-- No issue depends on itself in a well-formed profile. -/
theorem Profile.WellFormed.preds_ne {P : Profile} (hP : P.WellFormed)
    {b : List IssueBallot} (hb : b ∈ P.ballots) {j : ℕ} (hj : j < b.length)
    {u : ℕ} (hu : u ∈ b[j].preds) : u ≠ j :=
  (((hP b hb).2 j hj).2.1 u hu).2

/-- Every conditional approval statement matches the arity of `preds`. -/
theorem Profile.WellFormed.approved_length {P : Profile} (hP : P.WellFormed)
    {b : List IssueBallot} (hb : b ∈ P.ballots) {j : ℕ} (hj : j < b.length)
    {td : List Bool × Bool} (htd : td ∈ b[j].approved) :
    td.1.length = b[j].preds.length :=
  ((hP b hb).2 j hj).2.2 td htd

/-- Characterization of `Profile.InDegreeLe`. -/
theorem Profile.inDegreeLe_iff {P : Profile} {k : ℕ} :
    P.InDegreeLe k ↔ ∀ b ∈ P.ballots, ∀ ib ∈ b, ib.preds.length ≤ k := by rfl

/-- Predecessor count bound from `Profile.InDegreeLe`. -/
theorem Profile.InDegreeLe.preds_length_le {P : Profile} {k : ℕ} (h : P.InDegreeLe k)
    {b : List IssueBallot} (hb : b ∈ P.ballots) {ib : IssueBallot} (hib : ib ∈ b) :
    ib.preds.length ≤ k :=
  h b hb ib hib

/-- Monotonicity of `Profile.InDegreeLe` in the degree bound `k`. -/
theorem Profile.InDegreeLe.mono {P : Profile} {k₁ k₂ : ℕ}
    (h : P.InDegreeLe k₁) (hle : k₁ ≤ k₂) : P.InDegreeLe k₂ :=
  fun b hb ib hib => (h b hb ib hib).trans hle

/-! ### Dissatisfaction and Conditional Minisum (`main.tex:205-238`) -/

/-- Whether voter's ballot `ib` on issue `j` is satisfied by outcome `s` (`main.tex:205-207`):
holds iff `{s|_{N^-(j)} : s_j} ∈ B_i^j`. -/
def IssueBallot.isSatisfied (ib : IssueBallot) (s : ℕ → Bool) (j : ℕ) : Bool :=
  ib.approved.contains (ib.preds.map s, s j)

/-- Whether voter's ballot `ib` on issue `j` is dissatisfied by outcome `s` (`main.tex:205-207`):
holds iff `{s|_{N^-(j)} : s_j} ∉ B_i^j`. -/
def IssueBallot.isDissatisfied (ib : IssueBallot) (s : ℕ → Bool) (j : ℕ) : Bool :=
  !(ib.isSatisfied s j)

/-- Semantic characterization of `IssueBallot.isSatisfied`. -/
theorem IssueBallot.isSatisfied_eq_true_iff (ib : IssueBallot) (s : ℕ → Bool) (j : ℕ) :
    ib.isSatisfied s j = true ↔ (ib.preds.map s, s j) ∈ ib.approved := by
  simp [IssueBallot.isSatisfied]

/-- Boolean formula for `IssueBallot.isDissatisfied`. -/
theorem IssueBallot.isDissatisfied_eq_not_contains (ib : IssueBallot) (s : ℕ → Bool) (j : ℕ) :
    ib.isDissatisfied s j = !ib.approved.contains (ib.preds.map s, s j) := by rfl

/-- Semantic characterization of `IssueBallot.isDissatisfied`. -/
theorem IssueBallot.isDissatisfied_eq_true_iff (ib : IssueBallot) (s : ℕ → Bool) (j : ℕ) :
    ib.isDissatisfied s j = true ↔ (ib.preds.map s, s j) ∉ ib.approved := by
  simp [IssueBallot.isDissatisfied, IssueBallot.isSatisfied]

/-- Agreement of `IssueBallot.isDissatisfied` when two assignments agree on `j` and `preds`. -/
theorem IssueBallot.isDissatisfied_congr (ib : IssueBallot) {s₁ s₂ : ℕ → Bool} {j : ℕ}
    (hj : s₁ j = s₂ j) (hp : ∀ u ∈ ib.preds, s₁ u = s₂ u) :
    ib.isDissatisfied s₁ j = ib.isDissatisfied s₂ j := by
  have hmap : ib.preds.map s₁ = ib.preds.map s₂ := List.map_congr_left hp
  simp only [IssueBallot.isDissatisfied, IssueBallot.isSatisfied, hj, hmap]

/-- Number `δ_i(s)` of issues that dissatisfy voter `b` under outcome `s` (`main.tex:205-207`). -/
def voterDissat (b : List IssueBallot) (s : ℕ → Bool) : ℕ :=
  (List.range b.length).countP fun j => (b.getD j default).isDissatisfied s j

/-- `voterDissat` counts dissatisfied issue indices `j < b.length`. -/
theorem voterDissat_eq_sum (b : List IssueBallot) (s : ℕ → Bool) :
    voterDissat b s =
      ∑ j : Fin b.length, if b[j].isDissatisfied s j.val then 1 else 0 := by
  unfold voterDissat
  rw [List.countP_eq_length_filter]
  have h1 :
      ((List.range b.length).filter fun j => (b.getD j default).isDissatisfied s j).length =
        ((List.range b.length).map fun j =>
          if (b.getD j default).isDissatisfied s j = true then 1 else 0).sum := by
    induction List.range b.length with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases h : (b.getD a default).isDissatisfied s a with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
      | true => simp only [↓reduceIte, List.length_cons, ih, Nat.add_comm]
  rw [h1, ← List.map_coe_finRange_eq_range, List.map_map, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, List.getD_eq_getElem _ _ j.isLt, Fin.getElem_fin]

/-- A voter is dissatisfied with at most `b.length` issues. -/
theorem voterDissat_le_length (b : List IssueBallot) (s : ℕ → Bool) :
    voterDissat b s ≤ b.length := by
  unfold voterDissat
  exact (List.countP_le_length).trans (by simp)

/-- Agreement of `voterDissat` on assignments agreeing on `{0, ..., m - 1}`. -/
theorem voterDissat_congr {m : ℕ} {b : List IssueBallot}
    (hlen : b.length = m)
    (hpreds : ∀ (j : ℕ) (hj : j < b.length), ∀ u ∈ b[j].preds, u < m)
    {s₁ s₂ : ℕ → Bool} (hs : ∀ j < m, s₁ j = s₂ j) :
    voterDissat b s₁ = voterDissat b s₂ := by
  rw [voterDissat_eq_sum, voterDissat_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcongr : b[j].isDissatisfied s₁ j.val = b[j].isDissatisfied s₂ j.val :=
    b[j].isDissatisfied_congr (hs j.val (hlen ▸ j.isLt))
      (fun u hu => hs u (hpreds j.val j.isLt u hu))
  rw [hcongr]

/-- Total dissatisfaction `∑_{i ∈ [n]} δ_i(s)` of all voters under outcome `s`
(`main.tex:226-238`). -/
def Profile.totalDissat (P : Profile) (s : ℕ → Bool) : ℕ :=
  (P.ballots.map fun b => voterDissat b s).sum

/-- List-assignment wrapper: total dissatisfaction of outcome `s : List Bool` (defaulting to
`false` past `s.length`). -/
def Profile.totalDissatList (P : Profile) (s : List Bool) : ℕ :=
  P.totalDissat fun j => s.getD j false

/-- Express `Profile.totalDissatList` directly via `Profile.totalDissat`. -/
theorem Profile.totalDissatList_eq (P : Profile) (s : List Bool) :
    P.totalDissatList s = P.totalDissat (fun j => s.getD j false) := by rfl

/-- Express `Profile.totalDissat` as a list sum over voter ballots. -/
theorem Profile.totalDissat_eq_listSum (P : Profile) (s : ℕ → Bool) :
    P.totalDissat s = (P.ballots.map fun b => voterDissat b s).sum := by rfl

/-- Total dissatisfaction equals the sum of individual voter dissatisfactions over
`Fin P.numVoters`. -/
theorem Profile.totalDissat_eq_sum (P : Profile) (s : ℕ → Bool) :
    P.totalDissat s = ∑ i : Fin P.numVoters, voterDissat P.ballots[i] s := by
  unfold Profile.totalDissat
  change (P.ballots.map fun b => voterDissat b s).sum =
    ∑ i : Fin P.ballots.length, voterDissat P.ballots[i.val] s
  rw [Fin.sum_univ_fun_getElem P.ballots (fun b => voterDissat b s)]

/-- On a well-formed profile, total dissatisfaction is at most `n * m`. -/
theorem Profile.totalDissat_le_mul {P : Profile} (hP : P.WellFormed) (s : ℕ → Bool) :
    P.totalDissat s ≤ P.numVoters * P.numIssues := by
  rw [P.totalDissat_eq_sum]
  calc
    ∑ i : Fin P.numVoters, voterDissat P.ballots[i] s
      ≤ ∑ _i : Fin P.numVoters, P.numIssues := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hlen := (hP P.ballots[i] (List.getElem_mem i.isLt)).1
        exact (voterDissat_le_length _ s).trans (le_of_eq hlen)
    _ = P.numVoters * P.numIssues := by simp

/-- On a well-formed profile, total dissatisfaction depends only on issues `0, ..., m - 1`. -/
theorem Profile.totalDissat_congr {P : Profile} (hP : P.WellFormed)
    {s₁ s₂ : ℕ → Bool} (hs : ∀ j < P.numIssues, s₁ j = s₂ j) :
    P.totalDissat s₁ = P.totalDissat s₂ := by
  rw [P.totalDissat_eq_sum, P.totalDissat_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hbi := hP P.ballots[i] (List.getElem_mem i.isLt)
  exact voterDissat_congr hbi.1 (fun j hj u hu => (hbi.2 j hj).2.1 u hu |>.1) hs

/-- Optimal Conditional Minisum cost `OPT(P) = min_{s ∈ D} ∑_{i ∈ [n]} δ_i(s)`
(`main.tex:235`). -/
noncomputable def Profile.optCost (P : Profile) : ℕ :=
  sInf (Set.range P.totalDissat)

/-- `OPT(P)` is at most the dissatisfaction of any outcome `s`. -/
theorem Profile.optCost_le (P : Profile) (s : ℕ → Bool) :
    P.optCost ≤ P.totalDissat s :=
  Nat.sInf_le ⟨s, rfl⟩

/-- `OPT(P)` is at most the dissatisfaction of any list outcome `s`. -/
theorem Profile.optCost_le_list (P : Profile) (s : List Bool) :
    P.optCost ≤ P.totalDissatList s :=
  P.optCost_le _

/-- Every profile admits an optimal outcome achieving `OPT(P)`. -/
theorem Profile.exists_optimal (P : Profile) :
    ∃ s : ℕ → Bool, P.totalDissat s = P.optCost :=
  Nat.sInf_mem (Set.range_nonempty P.totalDissat)

/-- Every well-formed profile admits an optimal list outcome of length `P.numIssues`. -/
theorem Profile.exists_optimal_list {P : Profile} (hP : P.WellFormed) :
    ∃ s : List Bool, s.length = P.numIssues ∧ P.totalDissatList s = P.optCost := by
  obtain ⟨s, hs⟩ := P.exists_optimal
  refine ⟨List.ofFn (fun j : Fin P.numIssues => s j.val), by simp, ?_⟩
  rw [Profile.totalDissatList, ← hs]
  refine P.totalDissat_congr hP fun j hj => ?_
  simp [hj]

/-- On a well-formed profile, `OPT(P) ≤ n * m`. -/
theorem Profile.optCost_le_mul {P : Profile} (hP : P.WellFormed) :
    P.optCost ≤ P.numVoters * P.numIssues :=
  (P.optCost_le (fun _ => false)).trans (P.totalDissat_le_mul hP _)

/-! ### Global dependency graph and undirected version (`main.tex:392-396, 404, 475`) -/

/-- Directed edge relation `(u, v) ∈ ⋃_{i ∈ [n]} E_i` of the global dependency graph of `P`
(`main.tex:392-396`): issue `v` depends on issue `u` for at least one voter. -/
def Profile.globalDepAdj (P : Profile) (u v : Fin P.numIssues) : Prop :=
  ∃ b ∈ P.ballots, ∃ hv : v.val < b.length, u.val ∈ b[v.val].preds

/-- Characterization of `Profile.globalDepAdj`. -/
theorem Profile.globalDepAdj_iff {P : Profile} {u v : Fin P.numIssues} :
    P.globalDepAdj u v ↔
      ∃ b ∈ P.ballots, ∃ hv : v.val < b.length, u.val ∈ b[v.val].preds := by rfl

/-- Undirected version `Ḡ` of the global dependency graph of `P` (`main.tex:475`):
edges connect distinct issues `u ≠ v` whenever `(u, v)` or `(v, u)` appears in `⋃_i E_i`. -/
def Profile.globalUndirGraph (P : Profile) : SimpleGraph (Fin P.numIssues) where
  Adj u v := u ≠ v ∧ (P.globalDepAdj u v ∨ P.globalDepAdj v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization for `Profile.globalUndirGraph` on well-formed profiles. -/
theorem Profile.globalUndirGraph_adj_iff {P : Profile} (hP : P.WellFormed)
    (u v : Fin P.numIssues) :
    P.globalUndirGraph.Adj u v ↔ P.globalDepAdj u v ∨ P.globalDepAdj v u := by
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with ⟨b, hb, hv, hu⟩ | ⟨b, hb, hu, hv⟩
    · intro heq
      exact ((hP b hb).2 v.val hv).2.1 u.val hu |>.2 (congrArg Fin.val heq)
    · intro heq
      exact ((hP b hb).2 u.val hu).2.1 v.val hv |>.2 (congrArg Fin.val heq.symm)

/-! ### Machine encodings and polynomial-time accessors -/

/-- Framed binary encoding of `IssueBallot` using unary predecessor indices and framed
boolean lists for approved statements. -/
@[expose] def encIssueBallot : IssueBallot ↪ List Bool :=
  ⟨fun ib =>
      encPair (encList encUnary) (encList (encPair (encList encBool) encBool))
        (ib.preds, ib.approved),
    fun a b h => by
      have h' := (encPair _ _).injective h
      cases a
      cases b
      simp only [Prod.mk.injEq] at h'
      rw [h'.1, h'.2]⟩

/-- Framed binary encoding of `Profile` using unary `numIssues` (representing the explicit set
of `m` issues) and a framed list of voter ballots. -/
@[expose] def encProfile : Profile ↪ List Bool :=
  ⟨fun P =>
      encPair encUnary (encList (encList encIssueBallot)) (P.numIssues, P.ballots),
    fun a b h => by
      have h' := (encPair _ _).injective h
      cases a
      cases b
      simp only [Prod.mk.injEq] at h'
      rw [h'.1, h'.2]⟩

/-- Accessing `IssueBallot.preds` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_issueBallot_preds :
    ComputableInPolyTime IssueBallot.preds encIssueBallot (encList encUnary) :=
  (fst (encList encUnary) (encList (encPair (encList encBool) encBool))).comp
    (of_eq (f := fun ib : IssueBallot => (ib.preds, ib.approved)) fun _ => rfl)

/-- Accessing `IssueBallot.approved` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_issueBallot_approved :
    ComputableInPolyTime IssueBallot.approved encIssueBallot
      (encList (encPair (encList encBool) encBool)) :=
  (snd (encList encUnary) (encList (encPair (encList encBool) encBool))).comp
    (of_eq (f := fun ib : IssueBallot => (ib.preds, ib.approved)) fun _ => rfl)

/-- Constructing an `IssueBallot` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_issueBallot_mk :
    ComputableInPolyTime
      (fun p : List ℕ × List (List Bool × Bool) => IssueBallot.mk p.1 p.2)
      (encPair (encList encUnary) (encList (encPair (encList encBool) encBool)))
      encIssueBallot :=
  of_eq fun _ => rfl

/-- Accessing `Profile.numIssues` in unary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_profile_numIssues :
    ComputableInPolyTime Profile.numIssues encProfile encUnary :=
  (fst encUnary (encList (encList encIssueBallot))).comp
    (of_eq (f := fun P : Profile => (P.numIssues, P.ballots)) fun _ => rfl)

/-- Accessing `Profile.ballots` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_profile_ballots :
    ComputableInPolyTime Profile.ballots encProfile (encList (encList encIssueBallot)) :=
  (snd encUnary (encList (encList encIssueBallot))).comp
    (of_eq (f := fun P : Profile => (P.numIssues, P.ballots)) fun _ => rfl)

/-- Constructing a `Profile` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_profile_mk :
    ComputableInPolyTime
      (fun p : ℕ × List (List IssueBallot) => Profile.mk p.1 p.2)
      (encPair encUnary (encList (encList encIssueBallot)))
      encProfile :=
  of_eq fun _ => rfl

/-- `P.numIssues` is bounded by the encoded length of `P`. -/
theorem numIssues_le_length_encProfile (P : Profile) :
    P.numIssues ≤ (encProfile P).length := by
  change P.numIssues ≤
    (encPair encUnary (encList (encList encIssueBallot)) (P.numIssues, P.ballots)).length
  rw [length_encPair, encUnary_apply, List.length_replicate]
  omega

/-- `P.numVoters` is bounded by the encoded length of `P`. -/
theorem numVoters_le_length_encProfile (P : Profile) :
    P.numVoters ≤ (encProfile P).length := by
  change P.ballots.length ≤
    (encPair encUnary (encList (encList encIssueBallot)) (P.numIssues, P.ballots)).length
  rw [length_encPair]
  simp only
  have h := length_le_length_encList (encList encIssueBallot) P.ballots
  omega

/-! ### Example 1 (`main.tex:173-226`, ) -/

/-- The 3-voter, 3-issue co-author voting profile of Example 1 (`main.tex:173-200`).
Issues are `0` (`w`: work), `1` (`m`: multiple papers), `2` (`c`: new co-author). -/
def example1Profile : Profile where
  numIssues := 3
  ballots :=
    [ -- Voter 1: E_1 = {(0,1), (1,2)}; w; w̄:m̄, w:m; m:c̄, m̄:c
      [ ⟨[], [([], true)]⟩,
        ⟨[0], [([false], false), ([true], true)]⟩,
        ⟨[1], [([true], false), ([false], true)]⟩ ],
      -- Voter 2: E_2 = {(0,2), (1,2)}; w̄, {m, m̄}; wm:c̄, w̄m:c̄, wm̄:c, w̄m̄:c̄
      [ ⟨[], [([], false)]⟩,
        ⟨[], [([], true), ([], false)]⟩,
        ⟨[0, 1], [([true, true], false), ([false, true], false),
                  ([true, false], true), ([false, false], false)]⟩ ],
      -- Voter 3: E_3 = {(0,2), (1,2)}; w, m; wm:{c,c̄}, w̄m:{c,c̄}, wm̄:{c,c̄}, w̄m̄:c̄
      [ ⟨[], [([], true)]⟩,
        ⟨[], [([], true)]⟩,
        ⟨[0, 1], [([true, true], true), ([true, true], false),
                  ([false, true], true), ([false, true], false),
                  ([true, false], true), ([true, false], false),
                  ([false, false], false)]⟩ ] ]

/-- Example 1 is a well-formed profile with maximum in-degree `2`. -/
theorem example1Profile_wellFormed_and_inDegree :
    example1Profile.WellFormed ∧ example1Profile.InDegreeLe 2 := by
  constructor
  · intro b hb
    simp only [example1Profile, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;>
    · refine ⟨rfl, fun j hj => ?_⟩
      have hj' : j < 3 := hj
      interval_cases j <;> (dsimp [example1Profile]; decide)
  · intro b hb ib hib
    simp only [example1Profile, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hib
      rcases hib with rfl | rfl | rfl <;> decide

/-- Verification of all 24 entries of the dissatisfaction table `δ_i(s)` in Example 1
(`main.tex:213-221`) across all 3 voters and all 8 binary outcomes. -/
theorem example1_dissat_table :
    let v1 := example1Profile.ballots.getD 0 []
    let v2 := example1Profile.ballots.getD 1 []
    let v3 := example1Profile.ballots.getD 2 []
    let mk (w m c : Bool) : ℕ → Bool := fun j => [w, m, c].getD j false
    -- Voter 1 row: 1, 0, 1, 2, 3, 2, 1, 2
    (voterDissat v1 (mk true true true) = 1 ∧
     voterDissat v1 (mk true true false) = 0 ∧
     voterDissat v1 (mk true false true) = 1 ∧
     voterDissat v1 (mk true false false) = 2 ∧
     voterDissat v1 (mk false true true) = 3 ∧
     voterDissat v1 (mk false true false) = 2 ∧
     voterDissat v1 (mk false false true) = 1 ∧
     voterDissat v1 (mk false false false) = 2) ∧
    -- Voter 2 row: 2, 1, 1, 2, 1, 0, 1, 0
    (voterDissat v2 (mk true true true) = 2 ∧
     voterDissat v2 (mk true true false) = 1 ∧
     voterDissat v2 (mk true false true) = 1 ∧
     voterDissat v2 (mk true false false) = 2 ∧
     voterDissat v2 (mk false true true) = 1 ∧
     voterDissat v2 (mk false true false) = 0 ∧
     voterDissat v2 (mk false false true) = 1 ∧
     voterDissat v2 (mk false false false) = 0) ∧
    -- Voter 3 row: 0, 0, 1, 1, 1, 1, 3, 2
    (voterDissat v3 (mk true true true) = 0 ∧
     voterDissat v3 (mk true true false) = 0 ∧
     voterDissat v3 (mk true false true) = 1 ∧
     voterDissat v3 (mk true false false) = 1 ∧
     voterDissat v3 (mk false true true) = 1 ∧
     voterDissat v3 (mk false true false) = 1 ∧
     voterDissat v3 (mk false false true) = 3 ∧
     voterDissat v3 (mk false false false) = 2) := by
  decide

/-- The unique Conditional Minisum outcome for Example 1 is `wm c̄` (`[true, true, false]`) with
total dissatisfaction `1` (`main.tex:226`). -/
theorem example1_optCost_and_unique_winner :
    example1Profile.optCost = 1 ∧
      example1Profile.totalDissatList [true, true, false] = 1 ∧
      ∀ s : ℕ → Bool, example1Profile.totalDissat s = 1 →
        s 0 = true ∧ s 1 = true ∧ s 2 = false := by
  have hwf := example1Profile_wellFormed_and_inDegree.1
  have hval : example1Profile.totalDissatList [true, true, false] = 1 := by decide
  have hall : ∀ s : ℕ → Bool,
      1 ≤ example1Profile.totalDissat s ∧
        (example1Profile.totalDissat s = 1 → s 0 = true ∧ s 1 = true ∧ s 2 = false) := by
    intro s
    have hcongr : example1Profile.totalDissat s =
        example1Profile.totalDissatList [s 0, s 1, s 2] := by
      refine example1Profile.totalDissat_congr hwf fun j hj => ?_
      have hj' : j < 3 := hj
      change s j = [s 0, s 1, s 2].getD j false
      interval_cases j <;> rfl
    rw [hcongr]
    cases hs0 : s 0 <;> cases hs1 : s 1 <;> cases hs2 : s 2 <;> decide
  refine ⟨le_antisymm ?_ ?_, hval, fun s hs => (hall s).2 hs⟩
  · exact (example1Profile.optCost_le_list [true, true, false]).trans (le_of_eq hval)
  · obtain ⟨s, hs⟩ := example1Profile.exists_optimal
    rw [← hs]
    exact (hall s).1

end Papers.arxiv_2202_01660
