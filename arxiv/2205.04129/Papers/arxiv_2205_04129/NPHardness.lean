module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Karpiński, Marek Piotrów, "Reusing
   Comparator Networks in Pseudo-Boolean Encodings", arXiv:2205.04129,
   https://arxiv.org/abs/2205.04129, DOI: https://doi.org/10.1109/ICTAI56018.2022.00117.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04129.Defs
public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover
public import TauCeti.Combinatorics.Hypergraph.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD

/-!
# NP-Hardness of BooleanSequenceCover (Section 3, Theorem `\ref{thm:np}`)

This module formalizes Theorem 2 (, `main.tex:537-577`) of Karpiński and Piotrów
(`arXiv:2205.04129`): `\textsc{BooleanSequenceCover}` is NP-hard via a polynomial-time reduction
from `\textsc{3-Uniform HypergraphMatching}`.

## Main definitions

* `Papers.arxiv_2205_04129.IsHypergraphMatching`, `IsMaxMatching`, `finsetToBoolSeq`,
  `hypergraphTarget`, `hypergraphSeqSet`: optimization-level 3-uniform hypergraph matching on
  `TauCeti.UniformHypergraph 3 V` and the paper's reduction to `BoolSeq V` (`main.tex:571-576`).
* `Papers.arxiv_2205_04129.ThreeUniformHypergraphMatching`, `encThreeUniformHypergraphMatching`:
  encoded decision problem for 3-uniform hypergraph matching (`main.tex:563-568`).
* `Papers.arxiv_2205_04129.BooleanSequenceCoverDecision`, `encBooleanSequenceCover`: encoded
  decision problem for `\textsc{BooleanSequenceCover}` (`main.tex:537-545`).
* `Papers.arxiv_2205_04129.threeExactCoverToHypergraph`, `hypergraphToBSC`: explicit
  polynomial-time reductions `ThreeExactCover ≤_p ThreeUniformHypergraphMatching` and
  `ThreeUniformHypergraphMatching ≤_p BooleanSequenceCoverDecision`.

## Main results

* `hypergraphMaxMatching_iff_optimalCover`: exact 1-to-1 correspondence between maximum matchings
  of a finite 3-uniform hypergraph `H` and optimal solutions of `\textsc{BooleanSequenceCover}`
  on `(hypergraphSeqSet H, hypergraphTarget V)` (`main.tex:573-575`).
* `polyTimeReducible_threeExactCover_threeUniformHypergraphMatching`,
  `threeUniformHypergraphMatching_npHard`: 3-uniform hypergraph matching is NP-hard (reduced from
  `Cslib.Complexity.ThreeExactCover`).
* `polyTimeReducible_threeUniformHypergraphMatching_booleanSequenceCover`,
  `booleanSequenceCover_npHard`: **Theorem 2 (, `main.tex:554-577`)** —
  `\textsc{BooleanSequenceCover}` is NP-hard under `Cslib.Complexity.NPHard`.
-/

public section

namespace Papers.arxiv_2205_04129

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Optimization-level 1-to-1 correspondence on `TauCeti.UniformHypergraph 3 V` -/

section OptimizationCorrespondence

variable {V : Type*} [LinearOrder V]

/-- A matching in a 3-uniform hypergraph `H` is a subset `M ⊆ H.edges` of pairwise disjoint edges
(`main.tex:567`). -/
def IsHypergraphMatching (H : TauCeti.UniformHypergraph 3 V) (M : Finset (Finset V)) : Prop :=
  M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id

/-- A maximum-cardinality matching in a 3-uniform hypergraph `H` (`main.tex:567`). -/
def IsMaxMatching (H : TauCeti.UniformHypergraph 3 V) (M : Finset (Finset V)) : Prop :=
  IsHypergraphMatching H M ∧ ∀ M', IsHypergraphMatching H M' → M'.card ≤ M.card

/-- Arrange a finite set of vertices in the global linear ordering of `V` (`main.tex:572`). -/
def finsetToBoolSeq (s : Finset V) : BoolSeq V :=
  ⟨s.sort (· ≤ ·), Finset.pairwise_sort s (· ≤ ·)⟩

theorem finsetToBoolSeq_length (s : Finset V) : (finsetToBoolSeq s).length = s.card := by
  rw [BoolSeq.length_eq]
  exact Finset.length_sort (r := (· ≤ ·))

theorem finsetToBoolSeq_count (s : Finset V) (v : V) :
    (finsetToBoolSeq s).count v = if v ∈ s then 1 else 0 := by
  rw [BoolSeq.count_eq]
  change (s.sort (· ≤ ·)).count v = if v ∈ s then 1 else 0
  have hnodup : (s.sort (· ≤ ·)).Nodup := Finset.sort_nodup s (· ≤ ·)
  by_cases hv : v ∈ s
  · have hmem : v ∈ s.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hv
    simp [hv, hmem]
  · have hmem : v ∉ s.sort (· ≤ ·) := fun h => hv ((Finset.mem_sort (· ≤ ·)).mp h)
    simp [hv, List.count_eq_zero.mpr hmem]

theorem finsetToBoolSeq_injective : Function.Injective (finsetToBoolSeq (V := V)) := by
  intro s₁ s₂ h
  ext v
  have hc := congrArg (fun b => b.count v) h
  simp only [finsetToBoolSeq_count] at hc
  by_cases h1 : v ∈ s₁ <;> by_cases h2 : v ∈ s₂ <;> simp_all

/-- Target sequence `d̄ = ⟨v_1, …, v_n⟩` containing all vertices of `V` once (`main.tex:573`). -/
def hypergraphTarget [Fintype V] : BoolSeq V :=
  finsetToBoolSeq Finset.univ

/-- Candidate set `S = {e_1, …, e_m}` obtained by ordering each edge of `H` (`main.tex:573`). -/
def hypergraphSeqSet (H : TauCeti.UniformHypergraph 3 V) : Finset (BoolSeq V) :=
  H.edges.image finsetToBoolSeq

theorem mutuallyDisjointIn_image_iff [Fintype V] (H : TauCeti.UniformHypergraph 3 V)
    {M : Finset (Finset V)} (hM : M ⊆ H.edges) :
    MutuallyDisjointIn (M.image finsetToBoolSeq) (hypergraphTarget (V := V)) ↔
      IsHypergraphMatching H M := by
  rw [mutuallyDisjointIn_iff, IsHypergraphMatching]
  simp only [hM, true_and]
  have hsum_eq : ∀ v : V,
      (∑ s ∈ M.image finsetToBoolSeq, s.count v) = (M.filter fun e => v ∈ e).card := by
    intro v
    rw [Finset.sum_image (fun _ _ _ _ h => finsetToBoolSeq_injective h)]
    simp only [finsetToBoolSeq_count, Finset.sum_boole, Nat.cast_id]
  have htarget : ∀ v : V, (hypergraphTarget (V := V)).count v = 1 := by
    intro v
    simp [hypergraphTarget, finsetToBoolSeq_count]
  constructor
  · intro h e₁ he₁ e₂ he₂ hne
    change Disjoint e₁ e₂
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hle := h v
    rw [hsum_eq v, htarget v] at hle
    have hsub : ({e₁, e₂} : Finset (Finset V)) ⊆ M.filter fun e => v ∈ e := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact Finset.mem_filter.mpr ⟨he₁, hv₁⟩
      · rcases Finset.mem_singleton.mp he with rfl
        exact Finset.mem_filter.mpr ⟨he₂, hv₂⟩
    have hcard : 2 ≤ (M.filter fun e => v ∈ e).card := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hne] at this
    omega
  · intro hdisj v
    rw [hsum_eq v, htarget v]
    by_contra hgt
    have h2 : 1 < (M.filter fun e => v ∈ e).card := Nat.lt_of_not_ge hgt
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp h2
    rw [Finset.mem_filter] at he₁ he₂
    exact Finset.disjoint_left.mp (hdisj he₁.1 he₂.1 hne) he₁.2 he₂.2

theorem seqSetLen_image_eq_three_mul (H : TauCeti.UniformHypergraph 3 V)
    {M : Finset (Finset V)} (hM : M ⊆ H.edges) :
    seqSetLen (M.image finsetToBoolSeq) = 3 * M.card := by
  rw [seqSetLen_eq, Finset.sum_image (fun _ _ _ _ h => finsetToBoolSeq_injective h)]
  have h3 : ∀ e ∈ M, (finsetToBoolSeq e).length = 3 := fun e he => by
    rw [finsetToBoolSeq_length]
    exact H.edge_card e (hM he)
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Exact 1-to-1 optimization correspondence (`main.tex:573-575`): for any finite 3-uniform
hypergraph `H`, a subset `M ⊆ H.edges` is a maximum matching of `H` if and only if
`M.image finsetToBoolSeq` is an optimal solution to `\textsc{BooleanSequenceCover}` on
`(hypergraphSeqSet H, hypergraphTarget V)`. -/
theorem hypergraphMaxMatching_iff_optimalCover [Fintype V] (H : TauCeti.UniformHypergraph 3 V)
    {M : Finset (Finset V)} (hM : M ⊆ H.edges) :
    IsMaxMatching H M ↔
      IsOptimalCover (hypergraphSeqSet H) (hypergraphTarget (V := V))
        (M.image finsetToBoolSeq) := by
  rw [isOptimalCover_iff]
  have hpre : ∀ S' ⊆ hypergraphSeqSet H,
      ∃ M' ⊆ H.edges, M'.image finsetToBoolSeq = S' := by
    intro S' hS'
    refine ⟨H.edges.filter fun e => finsetToBoolSeq e ∈ S', Finset.filter_subset _ _, ?_⟩
    ext s
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨_, heS'⟩, rfl⟩
      exact heS'
    · intro hs
      obtain ⟨e, heH, rfl⟩ := Finset.mem_image.mp (hS' hs)
      exact ⟨e, ⟨heH, hs⟩, rfl⟩
  constructor
  · rintro ⟨hmatch, hmax⟩
    refine ⟨Finset.image_subset_image hM,
      (mutuallyDisjointIn_image_iff H hM).mpr hmatch, ?_⟩
    intro S' hS' hdisj'
    obtain ⟨M', hM', rfl⟩ := hpre S' hS'
    rw [seqSetLen_image_eq_three_mul H hM', seqSetLen_image_eq_three_mul H hM]
    exact Nat.mul_le_mul_left 3 (hmax M' ((mutuallyDisjointIn_image_iff H hM').mp hdisj'))
  · rintro ⟨_, hdisj, hopt⟩
    refine ⟨(mutuallyDisjointIn_image_iff H hM).mp hdisj, fun M' hmatch' => ?_⟩
    have hdisj' := (mutuallyDisjointIn_image_iff H hmatch'.1).mpr hmatch'
    have hle := hopt (M'.image finsetToBoolSeq) (Finset.image_subset_image hmatch'.1) hdisj'
    rw [seqSetLen_image_eq_three_mul H hmatch'.1, seqSetLen_image_eq_three_mul H hM] at hle
    omega

end OptimizationCorrespondence

/-! ### Part 2: Encoded decision problems and polynomial-time reductions -/

/-- Framing encoding for an instance `((V, E), t)` of `\textsc{3-Uniform HypergraphMatching}`. -/
abbrev encThreeUniformHypergraphMatching :
    ((List ℕ × List (List ℕ)) × ℕ) ↪ List Bool :=
  encPair (encPair (encList encNat) encNatSetList) encNat

/-- Decision version of `\textsc{3-Uniform HypergraphMatching}` (`main.tex:563-568`): given
vertex list `V` (without duplicates), edge list `E` of 3-element subsets of `V`, and target `t`,
does there exist a pairwise disjoint matching `M` of at least `t` edges from `E`? -/
def ThreeUniformHypergraphMatching : Set ((List ℕ × List (List ℕ)) × ℕ) :=
  { x | x.1.1.Nodup ∧
        (∀ e ∈ x.1.2, e.length = 3 ∧ e.Nodup ∧ ∀ v ∈ e, v ∈ x.1.1) ∧
        ∃ M : Finset (Finset ℕ),
          (∀ e ∈ M, ∃ l ∈ x.1.2, l.toFinset = e) ∧
          (M : Set (Finset ℕ)).PairwiseDisjoint id ∧
          x.2 ≤ M.card }

/-- Framing encoding for an instance `((S, d), k)` of `\textsc{BooleanSequenceCover}`. -/
abbrev encBooleanSequenceCover : ((List (List ℕ) × List ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair encNatSetList (encList encNat)) encNat

/-- Decision version of `\textsc{BooleanSequenceCover}` (`main.tex:537-545`): given sorted literal
sequences `S`, a sorted target sequence `d`, and threshold `k`, does there exist `S' ⊆ S` mutually
disjoint in `d` with `len(S') ≥ k`? -/
def BooleanSequenceCoverDecision : Set ((List (List ℕ) × List ℕ) × ℕ) :=
  { x | (∀ s ∈ x.1.1, s.Pairwise (· ≤ ·)) ∧
        x.1.2.Pairwise (· ≤ ·) ∧
        ∃ S' : Finset (BoolSeq ℕ),
          S' ⊆ (x.1.1.map BoolSeq.ofList).toFinset ∧
          MutuallyDisjointIn S' (BoolSeq.ofList x.1.2) ∧
          x.2 ≤ seqSetLen S' }

/-- Check that a list consists of three distinct natural numbers. -/
private def isTripleCheck (e : List ℕ) : Bool :=
  (e.length == 3) && (e.getD 0 0 != e.getD 1 0) && (e.getD 0 0 != e.getD 2 0) &&
    (e.getD 1 0 != e.getD 2 0)

private theorem isTripleCheck_eq_true_iff (e : List ℕ) :
    isTripleCheck e = true ↔ e.length = 3 ∧ e.Nodup := by
  rcases e with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  all_goals simp [isTripleCheck, List.getD, List.nodup_cons, and_assoc, and_left_comm, and_comm]

private theorem computableInPolyTime_isTripleCheck :
    ComputableInPolyTime isTripleCheck (encList encNat) encBool := by
  unfold isTripleCheck
  fun_prop

attribute [local fun_prop] computableInPolyTime_isTripleCheck

/-- Reduction from `Cslib.Complexity.ThreeExactCover` to `ThreeUniformHypergraphMatching`. -/
def threeExactCoverToHypergraph (C : List (List ℕ)) : (List ℕ × List (List ℕ)) × ℕ :=
  let V := C.flatten.eraseDupsBy fun a b => decide (a = b)
  if C.all isTripleCheck && decide (V.length % 3 = 0) then
    ((V, C), V.length / 3)
  else
    (([], []), 1)

/-- The paper's reduction (`main.tex:571-576`) from `ThreeUniformHypergraphMatching` to
`BooleanSequenceCoverDecision`: sorts the vertices `V` into `d̄`, sorts each 3-element edge into a
sequence in `S`, and scales the target cardinality by `3`. -/
def hypergraphToBSC (x : (List ℕ × List (List ℕ)) × ℕ) : (List (List ℕ) × List ℕ) × ℕ :=
  let V := x.1.1
  let E := x.1.2
  let validV := decide V.Nodup
  let validE := E.all fun e => isTripleCheck e && e.all fun v => decide (v ∈ V)
  if validV && validE then
    let d := V.insertionSort (· ≤ ·)
    let S := E.map fun e => e.insertionSort (· ≤ ·)
    ((S, d), 3 * x.2)
  else
    (([], []), 1)

private theorem noInstance_notMem_hypergraph :
    (([], []), 1) ∉ ThreeUniformHypergraphMatching := by
  rintro ⟨_, _, M, hM, _, hle⟩
  have h0 : M = ∅ := by
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    obtain ⟨_, hl, _⟩ := hM e he
    cases hl
  simp [h0] at hle

private theorem noInstance_notMem_bsc :
    (([], []), 1) ∉ BooleanSequenceCoverDecision := by
  rintro ⟨_, _, S', hS', _, hle⟩
  have h0 : S' = ∅ := by
    ext s
    simp only [Finset.notMem_empty, iff_false]
    intro hs
    have := hS' hs
    simp at this
  simp [h0] at hle

/-- Correctness of the reduction `ThreeExactCover → ThreeUniformHypergraphMatching`. -/
theorem threeExactCoverToHypergraph_mem_iff (C : List (List ℕ)) :
    threeExactCoverToHypergraph C ∈ ThreeUniformHypergraphMatching ↔ C ∈ ThreeExactCover := by
  set V := C.flatten.eraseDupsBy fun a b => decide (a = b)
  have hV_nodup : V.Nodup := List.nodup_eraseDupsBy_eq C.flatten
  have hV_mem : ∀ v, v ∈ V ↔ v ∈ C.flatten := fun v => List.mem_eraseDupsBy_eq
  unfold threeExactCoverToHypergraph
  dsimp only
  split_ifs with hcond
  · simp only [Bool.and_eq_true, List.all_eq_true, isTripleCheck_eq_true_iff,
      decide_eq_true_eq] at hcond
    obtain ⟨htriples, hmod⟩ := hcond
    have hmodV : V.length % 3 = 0 := hmod
    constructor
    · rintro ⟨_, _, M, hM_mem, hM_disj, hM_card⟩
      have hM_cardV : V.length / 3 ≤ M.card := hM_card
      refine ⟨htriples, ?_⟩
      have hM_card3 : ∀ e ∈ M, e.card = 3 := by
        intro e he
        obtain ⟨l, hlC, rfl⟩ := hM_mem e he
        obtain ⟨hl3, hlnodup⟩ := htriples l hlC
        rw [List.toFinset_card_of_nodup hlnodup, hl3]
      have hM_sub : M.biUnion id ⊆ V.toFinset := by
        intro v hv
        rw [Finset.mem_biUnion] at hv
        obtain ⟨e, heM, hve⟩ := hv
        obtain ⟨l, hlC, rfl⟩ := hM_mem e heM
        simp only [id_eq, List.mem_toFinset] at hve ⊢
        exact (hV_mem v).mpr (List.mem_flatten.mpr ⟨l, hlC, hve⟩)
      have hbi_card : (M.biUnion id).card = 3 * M.card := by
        rw [Finset.card_biUnion hM_disj]
        simp only [id_eq]
        rw [Finset.sum_congr rfl hM_card3, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have hV_card : V.toFinset.card = V.length := List.toFinset_card_of_nodup hV_nodup
      have hbi_eq : M.biUnion id = V.toFinset := by
        refine Finset.eq_of_subset_of_card_le hM_sub ?_
        omega
      classical
      let pick : Finset ℕ → List ℕ := fun e =>
        if h : ∃ l ∈ C, l.toFinset = e then h.choose else []
      have hpick_spec : ∀ e ∈ M, pick e ∈ C ∧ (pick e).toFinset = e := by
        intro e he
        have hex := hM_mem e he
        simp only [pick, hex, ↓reduceDIte]
        exact hex.choose_spec
      refine ⟨M.image pick, ?_, ?_⟩
      · intro l hl
        obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hl
        exact (hpick_spec e heM).1
      · intro u hu
        have huV : u ∈ M.biUnion id := by
          rw [hbi_eq, List.mem_toFinset]
          exact (hV_mem u).mpr hu
        obtain ⟨e, heM, hue⟩ := Finset.mem_biUnion.mp huV
        have huniq : (M.image pick).filter (u ∈ ·) = {pick e} := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨e', he'M, rfl⟩, hul⟩
            have hue' : u ∈ e' := by
              rw [← (hpick_spec e' he'M).2, List.mem_toFinset]
              exact hul
            have hee' : e' = e := by
              by_contra hne
              exact Finset.disjoint_left.mp (hM_disj he'M heM hne) hue' hue
            rw [hee']
          · rintro rfl
            refine ⟨⟨e, heM, rfl⟩, ?_⟩
            rw [← List.mem_toFinset, (hpick_spec e heM).2]
            exact hue
        rw [huniq, Finset.card_singleton]
    · rintro ⟨_, D, hDC, hDcov⟩
      have hdisj : ((D.image List.toFinset : Finset (Finset ℕ)) : Set (Finset ℕ)).PairwiseDisjoint
          id := by
        intro e₁ he₁ e₂ he₂ hne
        obtain ⟨l₁, hl₁D, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨l₂, hl₂D, rfl⟩ := Finset.mem_image.mp he₂
        have hlne : l₁ ≠ l₂ := fun h => hne (congrArg List.toFinset h)
        change Disjoint l₁.toFinset l₂.toFinset
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        rw [List.mem_toFinset] at hu₁ hu₂
        have h1 := hDcov u (List.mem_flatten.mpr ⟨l₁, hDC l₁ hl₁D, hu₁⟩)
        have hsub : ({l₁, l₂} : Finset (List ℕ)) ⊆ D.filter (u ∈ ·) := by
          intro l hl
          rcases Finset.mem_insert.mp hl with rfl | hl
          · exact Finset.mem_filter.mpr ⟨hl₁D, hu₁⟩
          · rcases Finset.mem_singleton.mp hl with rfl
            exact Finset.mem_filter.mpr ⟨hl₂D, hu₂⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair hlne] at h2
        omega
      refine ⟨hV_nodup, fun e he => ⟨(htriples e he).1, (htriples e he).2, fun v hv =>
        (hV_mem v).mpr (List.mem_flatten.mpr ⟨e, he, hv⟩)⟩,
        D.image List.toFinset, ?_, hdisj, ?_⟩
      · intro e he
        obtain ⟨l, hlD, rfl⟩ := Finset.mem_image.mp he
        exact ⟨l, hDC l hlD, rfl⟩
      · have hbi_eq : (D.image List.toFinset).biUnion id = V.toFinset := by
          ext u
          simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, List.mem_toFinset]
          constructor
          · rintro ⟨_, ⟨l, hlD, rfl⟩, hu⟩
            rw [List.mem_toFinset] at hu
            exact (hV_mem u).mpr (List.mem_flatten.mpr ⟨l, hDC l hlD, hu⟩)
          · intro hu
            have huflat := (hV_mem u).mp hu
            have hcard := hDcov u huflat
            obtain ⟨l, hl⟩ := Finset.card_pos.mp (by omega : 0 < (D.filter (u ∈ ·)).card)
            rw [Finset.mem_filter] at hl
            exact ⟨l.toFinset, ⟨l, hl.1, rfl⟩, List.mem_toFinset.mpr hl.2⟩
        have hcard3 : ∀ e ∈ D.image List.toFinset, e.card = 3 := by
          intro e he
          obtain ⟨l, hlD, rfl⟩ := Finset.mem_image.mp he
          obtain ⟨hl3, hlnodup⟩ := htriples l (hDC l hlD)
          rw [List.toFinset_card_of_nodup hlnodup, hl3]
        have hV_card : V.length = 3 * (D.image List.toFinset).card := by
          rw [← List.toFinset_card_of_nodup hV_nodup, ← hbi_eq, Finset.card_biUnion hdisj]
          simp only [id_eq]
          rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        change V.length / 3 ≤ (D.image List.toFinset).card
        omega
  · simp only [Bool.and_eq_true, List.all_eq_true, isTripleCheck_eq_true_iff,
      decide_eq_true_eq, not_and] at hcond
    refine ⟨fun h => absurd h noInstance_notMem_hypergraph, fun hC => ?_⟩
    obtain ⟨htriples, D, hDC, hDcov⟩ := hC
    have hnotmod : V.length % 3 ≠ 0 := hcond htriples
    have hdisj : ((D.image List.toFinset : Finset (Finset ℕ)) : Set (Finset ℕ)).PairwiseDisjoint
        id := by
      intro e₁ he₁ e₂ he₂ hne
      obtain ⟨l₁, hl₁D, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨l₂, hl₂D, rfl⟩ := Finset.mem_image.mp he₂
      have hlne : l₁ ≠ l₂ := fun h => hne (congrArg List.toFinset h)
      change Disjoint l₁.toFinset l₂.toFinset
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      rw [List.mem_toFinset] at hu₁ hu₂
      have h1 := hDcov u (List.mem_flatten.mpr ⟨l₁, hDC l₁ hl₁D, hu₁⟩)
      have hsub : ({l₁, l₂} : Finset (List ℕ)) ⊆ D.filter (u ∈ ·) := by
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact Finset.mem_filter.mpr ⟨hl₁D, hu₁⟩
        · rcases Finset.mem_singleton.mp hl with rfl
          exact Finset.mem_filter.mpr ⟨hl₂D, hu₂⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hlne] at h2
      omega
    have hbi_eq : (D.image List.toFinset).biUnion id = V.toFinset := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, List.mem_toFinset]
      constructor
      · rintro ⟨_, ⟨l, hlD, rfl⟩, hu⟩
        rw [List.mem_toFinset] at hu
        exact (hV_mem u).mpr (List.mem_flatten.mpr ⟨l, hDC l hlD, hu⟩)
      · intro hu
        have huflat := (hV_mem u).mp hu
        have hcard := hDcov u huflat
        obtain ⟨l, hl⟩ := Finset.card_pos.mp (by omega : 0 < (D.filter (u ∈ ·)).card)
        rw [Finset.mem_filter] at hl
        exact ⟨l.toFinset, ⟨l, hl.1, rfl⟩, List.mem_toFinset.mpr hl.2⟩
    have hcard3 : ∀ e ∈ D.image List.toFinset, e.card = 3 := by
      intro e he
      obtain ⟨l, hlD, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hl3, hlnodup⟩ := htriples l (hDC l hlD)
      rw [List.toFinset_card_of_nodup hlnodup, hl3]
    have hV_card : V.length = 3 * (D.image List.toFinset).card := by
      rw [← List.toFinset_card_of_nodup hV_nodup, ← hbi_eq, Finset.card_biUnion hdisj]
      simp only [id_eq]
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    exact absurd (by omega) hnotmod

/-- Polynomial-time computability of `threeExactCoverToHypergraph`. -/
theorem computableInPolyTime_threeExactCoverToHypergraph :
    ComputableInPolyTime threeExactCoverToHypergraph encNatSetList
      encThreeUniformHypergraphMatching := by
  unfold threeExactCoverToHypergraph
  have hV : ComputableInPolyTime
      (fun C : List (List ℕ) => C.flatten.eraseDupsBy fun a b => decide (a = b))
      encNatSetList (encList encNat) := by
    refine ComputableInPolyTime.eraseDupsByWithInput (by fun_prop) ?_
    have heq : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => decide (p.1.2 = p.2))
        (encPair (encPair encNatSetList encNat) encNat) encBool := by
      fun_prop
    exact heq
  have hVlen : ComputableInPolyTime
      (fun C : List (List ℕ) => (C.flatten.eraseDupsBy fun a b => decide (a = b)).length)
      encNatSetList encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (enc := encNat)).comp hV)
  have hmod : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        decide ((C.flatten.eraseDupsBy fun a b => decide (a = b)).length % 3 = 0))
      encNatSetList encBool := by
    have hm : ComputableInPolyTime
        (fun C : List (List ℕ) => (C.flatten.eraseDupsBy fun a b => decide (a = b)).length % 3)
        encNatSetList encNat :=
      ComputableInPolyTime.binary_mod' hVlen (ComputableInPolyTime.const 3)
    fun_prop
  have hdiv : ComputableInPolyTime
      (fun C : List (List ℕ) => (C.flatten.eraseDupsBy fun a b => decide (a = b)).length / 3)
      encNatSetList encNat :=
    ComputableInPolyTime.binary_div' hVlen (ComputableInPolyTime.const 3)
  have hall : ComputableInPolyTime (fun C : List (List ℕ) => C.all isTripleCheck)
      encNatSetList encBool := by
    fun_prop
  have hcond : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        C.all isTripleCheck &&
          decide ((C.flatten.eraseDupsBy fun a b => decide (a = b)).length % 3 = 0))
      encNatSetList encBool := by
    fun_prop
  have hthen : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        ((C.flatten.eraseDupsBy fun a b => decide (a = b), C),
          (C.flatten.eraseDupsBy fun a b => decide (a = b)).length / 3))
      encNatSetList encThreeUniformHypergraphMatching :=
    (hV.prod (ComputableInPolyTime.id' (encIn := encNatSetList))).prod hdiv
  exact ComputableInPolyTime.ite' hcond hthen (ComputableInPolyTime.const (([], []), 1))

/-- `Cslib.Complexity.ThreeExactCover` polynomial-time reduces to
`ThreeUniformHypergraphMatching`. -/
theorem polyTimeReducible_threeExactCover_threeUniformHypergraphMatching :
    PolyTimeReducible encNatSetList encThreeUniformHypergraphMatching
      ThreeExactCover ThreeUniformHypergraphMatching :=
  ⟨threeExactCoverToHypergraph, computableInPolyTime_threeExactCoverToHypergraph,
    fun C => (threeExactCoverToHypergraph_mem_iff C).symm⟩

/-- `\textsc{3-Uniform HypergraphMatching}` is NP-hard (used as the source problem in the proof of
Theorem 2, `main.tex:559-568`). -/
theorem threeUniformHypergraphMatching_npHard :
    NPHard encThreeUniformHypergraphMatching ThreeUniformHypergraphMatching :=
  ThreeExactCover_npHard.trans polyTimeReducible_threeExactCover_threeUniformHypergraphMatching

/-- Correctness of the paper's reduction (`main.tex:571-576`) from
`ThreeUniformHypergraphMatching` to `BooleanSequenceCoverDecision`. -/
theorem hypergraphToBSC_mem_iff (x : (List ℕ × List (List ℕ)) × ℕ) :
    hypergraphToBSC x ∈ BooleanSequenceCoverDecision ↔ x ∈ ThreeUniformHypergraphMatching := by
  rcases x with ⟨⟨V, E⟩, t⟩
  unfold hypergraphToBSC
  dsimp only
  split_ifs with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      isTripleCheck_eq_true_iff] at hcond
    obtain ⟨hV_nodup, hE_valid⟩ := hcond
    set d : BoolSeq ℕ := BoolSeq.ofList (V.insertionSort (· ≤ ·))
    have hd_count : ∀ v : ℕ, d.count v = if v ∈ V then 1 else 0 := by
      intro v
      have hperm : (V.insertionSort (· ≤ ·)).Perm V := List.perm_insertionSort (· ≤ ·) V
      rw [BoolSeq.count_ofList, hperm.count_eq v]
      by_cases hv : v ∈ V
      · simp [hv, List.Nodup.count hV_nodup]
      · simp [hv, List.count_eq_zero.mpr hv]
    have hsort_ofList : ∀ l : List ℕ,
        BoolSeq.ofList (l.insertionSort (· ≤ ·)) = BoolSeq.ofList l := by
      intro l
      apply BoolSeq.ext_count
      intro v
      rw [BoolSeq.count_ofList, BoolSeq.count_ofList,
        (List.perm_insertionSort (· ≤ ·) l).count_eq v]
    have hE_ofList_eq : ∀ e ∈ E, BoolSeq.ofList e = finsetToBoolSeq e.toFinset := by
      intro e he
      have hnodup := (hE_valid e he).1.2
      apply BoolSeq.ext_count
      intro v
      rw [BoolSeq.count_ofList, finsetToBoolSeq_count]
      simp only [List.mem_toFinset]
      by_cases hv : v ∈ e
      · simp [hv, List.Nodup.count hnodup]
      · simp [hv, List.count_eq_zero.mpr hv]
    have hS_eq : ((E.map fun e => e.insertionSort (· ≤ ·)).map BoolSeq.ofList).toFinset =
        (E.map List.toFinset).toFinset.image finsetToBoolSeq := by
      ext s
      simp only [List.map_map, List.mem_toFinset, List.mem_map, Function.comp_apply,
        Finset.mem_image]
      constructor
      · rintro ⟨e, heE, rfl⟩
        refine ⟨e.toFinset, ⟨e, heE, rfl⟩, ?_⟩
        rw [hsort_ofList e, hE_ofList_eq e heE]
      · rintro ⟨f, ⟨e, heE, rfl⟩, rfl⟩
        refine ⟨e, heE, ?_⟩
        rw [hsort_ofList e, hE_ofList_eq e heE]
    have hvalid_edges : ∀ e ∈ (E.map List.toFinset).toFinset,
        e.card = 3 ∧ ∀ v ∈ e, v ∈ V := by
      intro e he
      rw [List.mem_toFinset, List.mem_map] at he
      obtain ⟨l, hlE, rfl⟩ := he
      obtain ⟨⟨hl3, hlnodup⟩, hlV⟩ := hE_valid l hlE
      refine ⟨by rw [List.toFinset_card_of_nodup hlnodup, hl3], fun v hv => ?_⟩
      exact hlV v (List.mem_toFinset.mp hv)
    constructor
    · rintro ⟨_, _, S', hS'sub, hS'disj, hS'len⟩
      refine ⟨hV_nodup, fun e he => ⟨(hE_valid e he).1.1, (hE_valid e he).1.2, (hE_valid e he).2⟩,
        ?_⟩
      rw [hS_eq] at hS'sub
      let M : Finset (Finset ℕ) :=
        (E.map List.toFinset).toFinset.filter fun e => finsetToBoolSeq e ∈ S'
      have hM_img : M.image finsetToBoolSeq = S' := by
        ext s
        simp only [M, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨e, ⟨_, hes⟩, rfl⟩
          exact hes
        · intro hs
          obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp (hS'sub hs)
          exact ⟨e, ⟨heE, hs⟩, rfl⟩
      have hM_mem : ∀ e ∈ M, ∃ l ∈ E, l.toFinset = e := by
        intro e he
        have heE := (Finset.mem_filter.mp he).1
        rw [List.mem_toFinset, List.mem_map] at heE
        exact heE
      have hM_disj : (M : Set (Finset ℕ)).PairwiseDisjoint id := by
        intro e₁ he₁ e₂ he₂ hne
        change Disjoint e₁ e₂
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        have hle := (mutuallyDisjointIn_iff S' d).mp hS'disj v
        rw [← hM_img, Finset.sum_image (fun _ _ _ _ h => finsetToBoolSeq_injective h)] at hle
        simp only [finsetToBoolSeq_count, Finset.sum_boole, Nat.cast_id] at hle
        have hvV : v ∈ V := (hvalid_edges e₁ (Finset.mem_filter.mp he₁).1).2 v hv₁
        rw [hd_count v] at hle
        simp only [hvV, ↓reduceIte] at hle
        have hsub : ({e₁, e₂} : Finset (Finset ℕ)) ⊆ M.filter fun e => v ∈ e := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | he
          · exact Finset.mem_filter.mpr ⟨he₁, hv₁⟩
          · rcases Finset.mem_singleton.mp he with rfl
            exact Finset.mem_filter.mpr ⟨he₂, hv₂⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at h2
        omega
      have hM_len : seqSetLen S' = 3 * M.card := by
        rw [← hM_img, seqSetLen_eq,
          Finset.sum_image (fun _ _ _ _ h => finsetToBoolSeq_injective h)]
        have h3 : ∀ e ∈ M, (finsetToBoolSeq e).length = 3 := fun e he => by
          rw [finsetToBoolSeq_length]
          exact (hvalid_edges e (Finset.mem_filter.mp he).1).1
        rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      exact ⟨M, hM_mem, hM_disj, by omega⟩
    · rintro ⟨_, _, M, hM_mem, hM_disj, hM_card⟩
      refine ⟨fun s hs => ?_, List.pairwise_insertionSort (· ≤ ·) V, ?_⟩
      · rw [List.mem_map] at hs
        obtain ⟨e, _, rfl⟩ := hs
        exact List.pairwise_insertionSort (· ≤ ·) e
      · refine ⟨M.image finsetToBoolSeq, ?_, ?_, ?_⟩
        · rw [hS_eq]
          refine Finset.image_subset_image fun e he => ?_
          rw [List.mem_toFinset, List.mem_map]
          exact hM_mem e he
        · rw [mutuallyDisjointIn_iff]
          intro v
          rw [Finset.sum_image (fun _ _ _ _ h => finsetToBoolSeq_injective h)]
          simp only [finsetToBoolSeq_count, Finset.sum_boole, Nat.cast_id]
          by_cases hmem : ∃ e ∈ M, v ∈ e
          · obtain ⟨e₀, he₀, hv₀⟩ := hmem
            have hvV : v ∈ V := by
              obtain ⟨l, hlE, rfl⟩ := hM_mem e₀ he₀
              exact (hE_valid l hlE).2 v (List.mem_toFinset.mp hv₀)
            change (M.filter fun e => v ∈ e).card ≤ d.count v
            rw [hd_count v]
            simp only [hvV, ↓reduceIte]
            by_contra hgt
            obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hgt)
            rw [Finset.mem_filter] at he₁ he₂
            exact Finset.disjoint_left.mp (hM_disj he₁.1 he₂.1 hne) he₁.2 he₂.2
          · have hzero : M.filter (fun e => v ∈ e) = ∅ := by
              ext e
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro he hv
              exact hmem ⟨e, he, hv⟩
            rw [hzero, Finset.card_empty]
            exact Nat.zero_le _
        · rw [seqSetLen_eq, Finset.sum_image (fun _ _ _ _ h => finsetToBoolSeq_injective h)]
          have h3 : ∀ e ∈ M, (finsetToBoolSeq e).length = 3 := fun e he => by
            obtain ⟨l, hlE, rfl⟩ := hM_mem e he
            rw [finsetToBoolSeq_length, List.toFinset_card_of_nodup (hE_valid l hlE).1.2,
              (hE_valid l hlE).1.1]
          rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
          omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      isTripleCheck_eq_true_iff, not_and] at hcond
    refine ⟨fun h => absurd h noInstance_notMem_bsc, fun hx => ?_⟩
    obtain ⟨hV_nodup, hE_valid, _⟩ := hx
    exact False.elim (hcond hV_nodup fun e he =>
      ⟨⟨(hE_valid e he).1, (hE_valid e he).2.1⟩, (hE_valid e he).2.2⟩)

/-- Polynomial-time computability of the paper's reduction `hypergraphToBSC` (`main.tex:576`). -/
theorem computableInPolyTime_hypergraphToBSC :
    ComputableInPolyTime hypergraphToBSC encThreeUniformHypergraphMatching
      encBooleanSequenceCover := by
  unfold hypergraphToBSC
  have hvalidV : ComputableInPolyTime
      (fun x : (List ℕ × List (List ℕ)) × ℕ => decide x.1.1.Nodup)
      encThreeUniformHypergraphMatching encBool :=
    ComputableInPolyTime.decide_nodup (by fun_prop)
  have hvalidE : ComputableInPolyTime
      (fun x : (List ℕ × List (List ℕ)) × ℕ =>
        x.1.2.all fun e => isTripleCheck e && e.all fun v => decide (v ∈ x.1.1))
      encThreeUniformHypergraphMatching encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encList encNat) (by fun_prop) ?_
    have hinner : ComputableInPolyTime
        (fun p : ((List ℕ × List (List ℕ)) × ℕ) × List ℕ =>
          p.2.all fun v => decide (v ∈ p.1.1.1))
        (encPair encThreeUniformHypergraphMatching (encList encNat)) encBool := by
      refine ComputableInPolyTime.allWithInput (encA := encNat) (by fun_prop) ?_
      exact ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
    have htrip : ComputableInPolyTime
        (fun p : ((List ℕ × List (List ℕ)) × ℕ) × List ℕ => isTripleCheck p.2)
        (encPair encThreeUniformHypergraphMatching (encList encNat)) encBool := by
      fun_prop
    fun_prop
  have hcond : ComputableInPolyTime
      (fun x : (List ℕ × List (List ℕ)) × ℕ =>
        decide x.1.1.Nodup &&
          x.1.2.all fun e => isTripleCheck e && e.all fun v => decide (v ∈ x.1.1))
      encThreeUniformHypergraphMatching encBool := by
    fun_prop
  have hsortV : ComputableInPolyTime
      (fun x : (List ℕ × List (List ℕ)) × ℕ => x.1.1.insertionSort (· ≤ ·))
      encThreeUniformHypergraphMatching (encList encNat) := by
    refine ComputableInPolyTime.insertionSortWithInput (encA := encNat) (by fun_prop) ?_
    exact ComputableInPolyTime.binary_le.comp
      (g := fun p : (((List ℕ × List (List ℕ)) × ℕ) × ℕ) × ℕ => (p.1.2, p.2)) (by fun_prop)
  have hsortOne : ComputableInPolyTime
      (fun e : List ℕ => e.insertionSort (· ≤ ·)) (encList encNat) (encList encNat) := by
    refine ComputableInPolyTime.insertionSortWithInput (encA := encNat) (by fun_prop) ?_
    exact ComputableInPolyTime.binary_le.comp
      (g := fun p : (List ℕ × ℕ) × ℕ => (p.1.2, p.2)) (by fun_prop)
  have hsortE : ComputableInPolyTime
      (fun x : (List ℕ × List (List ℕ)) × ℕ => x.1.2.map fun e => e.insertionSort (· ≤ ·))
      encThreeUniformHypergraphMatching encNatSetList :=
    (ComputableInPolyTime.map hsortOne).comp (by fun_prop)
  have hmul : ComputableInPolyTime
      (fun x : (List ℕ × List (List ℕ)) × ℕ => 3 * x.2)
      encThreeUniformHypergraphMatching encNat :=
    ComputableInPolyTime.binary_mul.comp
      (g := fun x : (List ℕ × List (List ℕ)) × ℕ => (3, x.2)) (by fun_prop)
  exact ComputableInPolyTime.ite' hcond ((hsortE.prod hsortV).prod hmul)
    (ComputableInPolyTime.const (([], []), 1))

/-- Polynomial-time reduction from `\textsc{3-Uniform HypergraphMatching}` to
`\textsc{BooleanSequenceCover}` (`main.tex:571-576`). -/
theorem polyTimeReducible_threeUniformHypergraphMatching_booleanSequenceCover :
    PolyTimeReducible encThreeUniformHypergraphMatching encBooleanSequenceCover
      ThreeUniformHypergraphMatching BooleanSequenceCoverDecision :=
  ⟨hypergraphToBSC, computableInPolyTime_hypergraphToBSC,
    fun x => (hypergraphToBSC_mem_iff x).symm⟩

/-- **Theorem 2 (, `main.tex:554-577`)**: `\textsc{BooleanSequenceCover}` is
NP-hard. -/
theorem booleanSequenceCover_npHard :
    NPHard encBooleanSequenceCover BooleanSequenceCoverDecision :=
  threeUniformHypergraphMatching_npHard.trans
    polyTimeReducible_threeUniformHypergraphMatching_booleanSequenceCover

/-- Concrete non-degenerate positive witness showing `ThreeUniformHypergraphMatching` and
`BooleanSequenceCoverDecision` are inhabited on a 6-vertex, 2-disjoint-edge instance. -/
theorem booleanSequenceCoverDecision_nonvacuity :
    (([0, 1, 2, 3, 4, 5], [[0, 1, 2], [3, 4, 5]]), 2) ∈ ThreeUniformHypergraphMatching ∧
    (([[0, 1, 2], [3, 4, 5]], [0, 1, 2, 3, 4, 5]), 6) ∈ BooleanSequenceCoverDecision := by
  have h1 : (([0, 1, 2, 3, 4, 5], [[0, 1, 2], [3, 4, 5]]), 2) ∈ ThreeUniformHypergraphMatching := by
    refine ⟨by decide, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · decide
      · rcases List.mem_singleton.mp he with rfl
        decide
    · refine ⟨{[0, 1, 2].toFinset, [3, 4, 5].toFinset}, ?_, ?_, by decide⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact ⟨[0, 1, 2], by simp, rfl⟩
        · rcases Finset.mem_singleton.mp he with rfl
          exact ⟨[3, 4, 5], by simp, rfl⟩
      · intro e₁ he₁ e₂ he₂ hne
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        · exact absurd rfl hne
        · decide
        · decide
        · exact absurd rfl hne
  have hsort_eq : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → l.insertionSort (· ≤ ·) = l := by
    intro l hl
    have hseq :
        (⟨l.insertionSort (· ≤ ·), List.pairwise_insertionSort (· ≤ ·) l⟩ : BoolSeq ℕ) =
          ⟨l, hl⟩ := by
      apply BoolSeq.ext_count
      intro v
      rw [BoolSeq.count_eq, BoolSeq.count_eq]
      exact (List.perm_insertionSort (· ≤ ·) l).count_eq v
    exact congrArg BoolSeq.elems hseq
  have h2 := (hypergraphToBSC_mem_iff (([0, 1, 2, 3, 4, 5], [[0, 1, 2], [3, 4, 5]]), 2)).mpr h1
  have hEq : hypergraphToBSC (([0, 1, 2, 3, 4, 5], [[0, 1, 2], [3, 4, 5]]), 2) =
      (([[0, 1, 2], [3, 4, 5]], [0, 1, 2, 3, 4, 5]), 6) := by
    have hcond :
        (decide ([0, 1, 2, 3, 4, 5] : List ℕ).Nodup &&
          ([[0, 1, 2], [3, 4, 5]] : List (List ℕ)).all
            (fun e => isTripleCheck e && e.all fun v => decide (v ∈ ([0, 1, 2, 3, 4, 5] : List ℕ))))
          = true := by decide
    simp only [hypergraphToBSC, hcond, ↓reduceIte, List.map_cons, List.map_nil]
    rw [hsort_eq [0, 1, 2] (by decide), hsort_eq [3, 4, 5] (by decide),
      hsort_eq [0, 1, 2, 3, 4, 5] (by decide)]
  rw [hEq] at h2
  exact ⟨h1, h2⟩

end Papers.arxiv_2205_04129
