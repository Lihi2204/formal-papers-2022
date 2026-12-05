module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Saraswati Nanoti, "Eternal
   Vertex Cover on Bipartite and Co-Bipartite Graphs", arXiv:2201.03820,
   https://arxiv.org/abs/2201.03820. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Parameterized.Compression
public import Papers.arxiv_2201_03820.SplitGraphs
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Algorithms and Polynomial Kernels for Split-Graph EVC / ECVC

Using the exact characterization of `EVC` and `ECVC` on finite split graphs (`SplitGraphs.lean`),
this module implements degree-threshold polynomial-time deciders `splitDeciderEVC` and
`splitDeciderECVC`, proving:

- `splitEVC_mem_P : SplitEVC ∈ P encEVC` and `splitECVC_mem_P : SplitECVC ∈ P encEVC`;
- `splitEVC_hasPolyKernel`, `splitEVC_hasPolyCompression`, `splitECVC_hasPolyKernel`,
  `splitECVC_hasPolyCompression`: both `SplitEVC` and `SplitECVC` unconditionally admit polynomial
  kernels and polynomial compressions;
- `NP_subset_P_of_splitEVC_npHard`, `NP_subset_P_of_splitECVC_npHard`: neither is `NP`-hard
  unless `NP ⊆ P`.

Together with `SplitGraphs.lean`, this provides a complete unconditional refutation (under standard
Lean axioms) of the split-graph hardness and no-polynomial-compression claim in Theorem 1 of
`arXiv:2201.03820` (`main.tex:434–436`, `1868`, `1872–1874`).

## Main definitions

- `Papers.arxiv_2201_03820.candCliques`, `isMaximalSplitCliqueBool`, `splitEVCGivenClique`,
  `splitECVCGivenClique`, `splitDeciderEVC`, `splitDeciderECVC`.

## Main results

- `splitEVC_mem_P`, `splitECVC_mem_P`, `splitEVC_hasPolyKernel`, `splitEVC_hasPolyCompression`,
  `splitECVC_hasPolyKernel`, `splitECVC_hasPolyCompression`, `NP_subset_P_of_splitEVC_npHard`,
  `NP_subset_P_of_splitECVC_npHard`.
-/

public section

namespace Papers.arxiv_2201_03820

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section PolyTimeSplitDeciders

/-- Degree of vertex `v` in `G` counted over `V = G.distinctVertices`. -/
private def degIn (G : Graph) (V : List ℕ) (v : ℕ) : ℕ :=
  V.countP (G.adjBool v)

/-- Degree-threshold candidate cliques for a graph `G`: for each `m ≤ |V|`, the high-degree set
`A_m = {v ∈ V | deg(v) ≥ m}` and (for `m ≥ 1`) every `w :: A_m` with `deg(w) = m - 1`. Every split
graph has a maximal clique split partition whose clique appears (as a set) in `candCliques G`. -/
def candCliques (G : Graph) : List (List ℕ) :=
  let V := G.distinctVertices
  (List.range (V.length + 1)).flatMap fun m =>
    let A := V.filter fun v => decide (m ≤ degIn G V v)
    let S := V.filter fun v => decide (degIn G V v = m - 1)
    A :: (if decide (1 ≤ m) then S.map fun w => w :: A else [])

/-- Executable test that `K` is a maximal clique split partition of `G` (relative to
`V = G.distinctVertices`). -/
def isMaximalSplitCliqueBool (G : Graph) (K : List ℕ) : Bool :=
  let V := G.distinctVertices
  let I := V.filter fun v => !K.any fun u => decide (u = v)
  (K.all fun u => K.all fun v => decide (u = v) || G.adjBool u v) &&
    (I.all fun x => I.all fun y => !G.adjBool x y) &&
    (I.all fun x => K.any fun u => !G.adjBool u x)

/-- Executable check for whether any vertex in `V \ K` is adjacent to a vertex in `K`. -/
private def splitHasCrossBool (G : Graph) (K : List ℕ) : Bool :=
  let I := G.distinctVertices.filter fun v => !K.any fun u => decide (u = v)
  I.any fun x => K.any fun u => G.adjBool u x

/-- Executable tightness test matching `SplitTight` for a split partition `(K, V \ K)`. -/
private def splitTightBool (G : Graph) (K : List ℕ) : Bool :=
  let I := G.distinctVertices.filter fun v => !K.any fun u => decide (u = v)
  (K.any fun u => I.all fun x => !G.adjBool u x) ||
    (I.all fun x =>
      !(K.any fun v => G.adjBool v x) ||
        ((K.any fun w₁ => K.any fun w₂ =>
            decide (w₁ ≠ w₂) && G.adjBool x w₁ && G.adjBool x w₂) &&
          (K.any fun u => I.all fun y => G.adjBool u y == decide (y = x))))

/-- Executable EVC decision on a split graph given a valid duplicate-free maximal clique `K`. -/
def splitEVCGivenClique (G : Graph) (K : List ℕ) (k : ℕ) : Bool :=
  if splitHasCrossBool G K then
    if splitTightBool G K then decide (K.length ≤ k) else decide (K.length + 1 ≤ k)
  else
    decide (K.length - 1 ≤ k)

/-- Executable ECVC decision on a split graph given a valid duplicate-free maximal clique `K`. -/
def splitECVCGivenClique (G : Graph) (K : List ℕ) (k : ℕ) : Bool :=
  if splitHasCrossBool G K then
    if splitTightBool G K then decide (K.length ≤ k) else decide (K.length + 1 ≤ k)
  else
    decide (1 ≤ G.distinctVertices.length) && decide (1 ≤ k) && decide (K.length - 1 ≤ k)

/-- Polynomial-time decider for `SplitEVC`. -/
def splitDeciderEVC (x : EVCInstance) : Bool :=
  (candCliques x.graph).any fun K =>
    isMaximalSplitCliqueBool x.graph K && splitEVCGivenClique x.graph K x.k

/-- Polynomial-time decider for `SplitECVC`. -/
def splitDeciderECVC (x : EVCInstance) : Bool :=
  (candCliques x.graph).any fun K =>
    isMaximalSplitCliqueBool x.graph K && splitECVCGivenClique x.graph K x.k

/-! ### Correctness of `candCliques`, `splitDeciderEVC`, and `splitDeciderECVC` -/

private theorem candCliques_nodup_and_sub {G : Graph} {K : List ℕ} (hK : K ∈ candCliques G) :
    K.Nodup ∧ ∀ v ∈ K, v ∈ G.distinctVertices := by
  have hVnd : G.distinctVertices.Nodup := G.nodup_distinctVertices
  simp only [candCliques, List.mem_flatMap, List.mem_range, List.mem_cons] at hK
  obtain ⟨m, -, rfl | hrest⟩ := hK
  · exact ⟨hVnd.filter _, fun v hv => (List.mem_filter.1 hv).1⟩
  · by_cases hm : decide (1 ≤ m) = true
    · simp only [hm, ↓reduceIte, List.mem_map] at hrest
      obtain ⟨w, hwS, rfl⟩ := hrest
      obtain ⟨hwV, hwdeg⟩ := List.mem_filter.1 hwS
      have hm1 : 1 ≤ m := of_decide_eq_true hm
      have hwdeg' : degIn G G.distinctVertices w = m - 1 := of_decide_eq_true hwdeg
      have hwnot : w ∉ G.distinctVertices.filter
          (fun v => decide (m ≤ degIn G G.distinctVertices v)) := by
        intro hmem
        have hle : m ≤ degIn G G.distinctVertices w := of_decide_eq_true (List.mem_filter.1 hmem).2
        omega
      refine ⟨List.nodup_cons.2 ⟨hwnot, hVnd.filter _⟩, fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hvA
      · exact hwV
      · exact (List.mem_filter.1 hvA).1
    · simp [hm] at hrest

private theorem degIn_eq_card_nbrs (G : Graph) (v : ℕ) :
    degIn G G.distinctVertices v =
      (Finset.univ.filter fun w : {u // u ∈ G.vertices} => G.adjBool v w.1 = true).card := by
  unfold degIn
  rw [List.countP_eq_length_filter]
  have hnd : (G.distinctVertices.filter (G.adjBool v)).Nodup :=
    G.nodup_distinctVertices.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  let f : {u // u ∈ G.vertices} ↪ ℕ := Function.Embedding.subtype _
  rw [← Finset.card_map f]
  congr 1
  ext w
  simp only [List.mem_toFinset, List.mem_filter, Graph.mem_distinctVertices,
    Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, f,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨hwV, hadj⟩; exact ⟨⟨w, hwV⟩, hadj, rfl⟩
  · rintro ⟨⟨w, hwV⟩, hadj, rfl⟩; exact ⟨hwV, hadj⟩

private theorem exists_mem_candCliques_of_isMaximalSplitPartition {G : Graph}
    {K I : Finset {v // v ∈ G.vertices}} (hpart : IsMaximalSplitPartition G.induced K I) :
    ∃ L ∈ candCliques G, ∀ v : {u // u ∈ G.vertices}, v ∈ K ↔ v.1 ∈ L := by
  classical
  obtain ⟨hdisj, hunion, hK, hI, hmax⟩ := isMaximalSplitPartition_iff.1 hpart
  set m := K.card
  have hm_le : m ≤ G.distinctVertices.length := by
    rw [Graph.length_distinctVertices, ← Graph.card_vertexSubtype]
    exact Finset.card_le_univ K
  have hdeg_K : ∀ u ∈ K, m - 1 ≤ degIn G G.distinctVertices u.1 := by
    intro u huK
    rw [degIn_eq_card_nbrs]
    have hsub : K.erase u ⊆ Finset.univ.filter fun w : {v // v ∈ G.vertices} =>
        G.adjBool u.1 w.1 = true := by
      intro w hw
      obtain ⟨hwu, hwK⟩ := Finset.mem_erase.1 hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Graph.adjBool_eq_true_iff G u.1 w.1).2 (hK huK hwK hwu.symm)⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem huK] at this
  have hdeg_I : ∀ x ∈ I, degIn G G.distinctVertices x.1 ≤ m - 1 := by
    intro x hxI
    rw [degIn_eq_card_nbrs]
    obtain ⟨u₀, hu₀K, hnot⟩ := hmax x hxI
    have hsub : (Finset.univ.filter fun w : {v // v ∈ G.vertices} =>
        G.adjBool x.1 w.1 = true) ⊆ K.erase u₀ := by
      intro w hw
      have hadj : G.induced.Adj x w :=
        (Graph.adjBool_eq_true_iff G x.1 w.1).1 (Finset.mem_filter.1 hw).2
      have hwK : w ∈ K := (hunion w).resolve_right (fun hwI => hI hxI hwI hadj.ne hadj)
      exact Finset.mem_erase.2 ⟨fun h => hnot (h ▸ hadj.symm), hwK⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem hu₀K] at this
  let KS := K.filter fun u => degIn G G.distinctVertices u.1 = m - 1
  by_cases hKS0 : KS.card = 0
  · refine ⟨G.distinctVertices.filter fun v => decide (m ≤ degIn G G.distinctVertices v),
      ?_, fun v => ?_⟩
    · simp only [candCliques, List.mem_flatMap, List.mem_range, List.mem_cons]
      exact ⟨m, by omega, Or.inl rfl⟩
    · simp only [List.mem_filter, Graph.mem_distinctVertices, v.2, true_and, decide_eq_true_iff]
      constructor
      · intro hvK
        have hge := hdeg_K v hvK
        have hne : degIn G G.distinctVertices v.1 ≠ m - 1 := by
          intro heq
          have hvKS : v ∈ KS := Finset.mem_filter.2 ⟨hvK, heq⟩
          exact (Finset.card_ne_zero_of_mem hvKS) hKS0
        omega
      · intro hge
        by_contra hvK
        have hvI : v ∈ I := (hunion v).resolve_left hvK
        have hle := hdeg_I v hvI
        by_cases hm0 : m = 0
        · obtain ⟨u₀, hu₀K, -⟩ := hmax v hvI
          have := Finset.card_pos.2 ⟨u₀, hu₀K⟩
          omega
        · omega
  · by_cases hKS1 : KS.card = 1
    · obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.1 hKS1
      have hu₀KS : u₀ ∈ KS := hu₀_eq.symm ▸ Finset.mem_singleton_self u₀
      obtain ⟨hu₀K, hu₀deg⟩ := Finset.mem_filter.1 hu₀KS
      have hm1 : 1 ≤ m := Finset.card_pos.2 ⟨u₀, hu₀K⟩
      refine ⟨u₀.1 :: G.distinctVertices.filter
          (fun v => decide (m ≤ degIn G G.distinctVertices v)), ?_, fun v => ?_⟩
      · simp only [candCliques, List.mem_flatMap, List.mem_range, List.mem_cons]
        refine ⟨m, by omega, Or.inr ?_⟩
        simp only [decide_eq_true hm1, ↓reduceIte, List.mem_map]
        exact ⟨u₀.1, List.mem_filter.2 ⟨Graph.mem_distinctVertices.2 u₀.2, decide_eq_true hu₀deg⟩,
          rfl⟩
      · simp only [List.mem_cons, List.mem_filter, Graph.mem_distinctVertices, v.2, true_and,
          decide_eq_true_iff]
        constructor
        · intro hvK
          by_cases hvu : v = u₀
          · exact Or.inl (congrArg Subtype.val hvu)
          · right
            have hge := hdeg_K v hvK
            have hne : degIn G G.distinctVertices v.1 ≠ m - 1 := by
              intro heq
              have hvKS : v ∈ KS := Finset.mem_filter.2 ⟨hvK, heq⟩
              rw [hu₀_eq, Finset.mem_singleton] at hvKS
              exact hvu hvKS
            omega
        · rintro (hvu | hge)
          · exact (Subtype.ext hvu).symm ▸ hu₀K
          · by_contra hvK
            have hle := hdeg_I v ((hunion v).resolve_left hvK)
            omega
    · obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.1 (show 1 < KS.card by omega)
      obtain ⟨hu₁K, hu₁deg⟩ := Finset.mem_filter.1 hu₁
      obtain ⟨hu₂K, hu₂deg⟩ := Finset.mem_filter.1 hu₂
      have hm2 : 2 ≤ m := by
        have hsub : ({u₁, u₂} : Finset _) ⊆ K := by
          intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hz1
          · exact hu₁K
          · exact Finset.mem_singleton.1 hz1 ▸ hu₂K
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair hu12] at this
      have hno_nbr_I : ∀ u ∈ K, degIn G G.distinctVertices u.1 = m - 1 →
          ∀ x ∈ I, ¬G.induced.Adj u x := by
        intro u huK hudeg x hxI hux
        rw [degIn_eq_card_nbrs] at hudeg
        have hsub : insert x (K.erase u) ⊆ Finset.univ.filter fun w : {v // v ∈ G.vertices} =>
            G.adjBool u.1 w.1 = true := by
          intro w hw
          rcases Finset.mem_insert.1 hw with hwx | hwKu
          · subst w
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (Graph.adjBool_eq_true_iff G u.1 x.1).2 hux⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (Graph.adjBool_eq_true_iff G u.1 w.1).2
                (hK huK (Finset.mem_erase.1 hwKu).2 (Finset.mem_erase.1 hwKu).1.symm)⟩
        have hxnot : x ∉ K.erase u :=
          fun h => Finset.disjoint_right.1 hdisj hxI (Finset.mem_erase.1 h).2
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hxnot, Finset.card_erase_of_mem huK] at hcard
        omega
      have hdeg_I2 : ∀ x ∈ I, degIn G G.distinctVertices x.1 ≤ m - 2 := by
        intro x hxI
        rw [degIn_eq_card_nbrs]
        have hsub : (Finset.univ.filter fun w : {v // v ∈ G.vertices} =>
            G.adjBool x.1 w.1 = true) ⊆ (K.erase u₁).erase u₂ := by
          intro w hw
          have hadj : G.induced.Adj x w :=
            (Graph.adjBool_eq_true_iff G x.1 w.1).1 (Finset.mem_filter.1 hw).2
          have hwK : w ∈ K := (hunion w).resolve_right (fun hwI => hI hxI hwI hadj.ne hadj)
          refine Finset.mem_erase.2 ⟨fun h => hno_nbr_I u₂ hu₂K hu₂deg x hxI (h ▸ hadj.symm),
            Finset.mem_erase.2 ⟨fun h => hno_nbr_I u₁ hu₁K hu₁deg x hxI (h ▸ hadj.symm), hwK⟩⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hu12.symm, hu₂K⟩),
          Finset.card_erase_of_mem hu₁K] at hcard
        omega
      refine ⟨G.distinctVertices.filter fun v => decide (m - 1 ≤ degIn G G.distinctVertices v),
        ?_, fun v => ?_⟩
      · simp only [candCliques, List.mem_flatMap, List.mem_range, List.mem_cons]
        exact ⟨m - 1, by omega, Or.inl rfl⟩
      · simp only [List.mem_filter, Graph.mem_distinctVertices, v.2, true_and, decide_eq_true_iff]
        constructor
        · exact hdeg_K v
        · intro hge
          by_contra hvK
          have hle := hdeg_I2 v ((hunion v).resolve_left hvK)
          omega

private theorem isMaximalSplitCliqueBool_spec {G : Graph} {L : List ℕ}
    (hLnd : L.Nodup) (hLsub : ∀ v ∈ L, v ∈ G.distinctVertices)
    (hmax : isMaximalSplitCliqueBool G L = true) :
    let K : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v => v.1 ∈ L
    let I : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v => v.1 ∉ L
    IsMaximalSplitPartition G.induced K I ∧ K.card = L.length := by
  classical
  set K : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v => v.1 ∈ L
  set I : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v => v.1 ∉ L
  simp only [isMaximalSplitCliqueBool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', List.mem_filter, Graph.mem_distinctVertices,
    decide_eq_true_iff, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_false_iff] at hmax
  obtain ⟨⟨hKcl, hIind⟩, hMax⟩ := hmax
  have hI_mem : ∀ v : {u // u ∈ G.vertices},
      (v.1 ∈ G.vertices ∧ (L.any fun u => decide (u = v.1)) = false) ↔ v ∈ I := by
    intro v
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, v.2, List.any_eq_false,
      decide_eq_true_eq]
    exact ⟨fun h hvL => h v.1 hvL rfl, fun h u huL heq => h (heq ▸ huL)⟩
  refine ⟨isMaximalSplitPartition_iff.2 ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvK hvI
    exact (Finset.mem_filter.1 hvI).2 (Finset.mem_filter.1 hvK).2
  · intro v
    by_cases hv : v.1 ∈ L
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
  · intro a ha b hb hab
    have h1 := hKcl a.1 (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
      b.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
    exact h1.resolve_left (fun h => hab (Subtype.ext h))
  · intro a ha b hb _
    exact hIind a.1 ((hI_mem a).2 (Finset.mem_coe.1 ha)) b.1 ((hI_mem b).2 (Finset.mem_coe.1 hb))
  · intro x hxI
    obtain ⟨u, huL, hnot⟩ := hMax x.1 ((hI_mem x).2 hxI)
    have huV : u ∈ G.vertices := Graph.mem_distinctVertices.1 (hLsub u huL)
    exact ⟨⟨u, huV⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, huL⟩, hnot⟩
  · rw [← List.toFinset_card_of_nodup hLnd]
    let f : {v // v ∈ G.vertices} ↪ ℕ := Function.Embedding.subtype _
    rw [← Finset.card_map f]
    congr 1
    ext w
    simp only [K, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, f, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨_, hwL, rfl⟩; exact hwL
    · intro hwL; exact ⟨⟨w, Graph.mem_distinctVertices.1 (hLsub w hwL)⟩, hwL, rfl⟩

private theorem isMaximalSplitCliqueBool_of_partition {G : Graph}
    {K I : Finset {v // v ∈ G.vertices}} (hpart : IsMaximalSplitPartition G.induced K I)
    {L : List ℕ} (hLsub : ∀ v ∈ L, v ∈ G.distinctVertices)
    (hKL : ∀ v : {u // u ∈ G.vertices}, v ∈ K ↔ v.1 ∈ L) :
    isMaximalSplitCliqueBool G L = true := by
  obtain ⟨_, hunion, hK, hI, hmax⟩ := isMaximalSplitPartition_iff.1 hpart
  simp only [isMaximalSplitCliqueBool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', List.mem_filter, Graph.mem_distinctVertices,
    decide_eq_true_iff, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_false_iff]
  have hI_iff : ∀ v : {u // u ∈ G.vertices},
      (L.any fun u => decide (u = v.1)) = false → v ∈ I := by
    intro v h
    have hvnot : v.1 ∉ L := by
      intro hvL
      have := List.any_eq_false.1 h v.1 hvL
      simp at this
    exact (hunion v).resolve_left (fun hvK => hvnot ((hKL v).1 hvK))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u huL v hvL
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have huV := Graph.mem_distinctVertices.1 (hLsub u huL)
      have hvV := Graph.mem_distinctVertices.1 (hLsub v hvL)
      exact hK ((hKL ⟨u, huV⟩).2 huL) ((hKL ⟨v, hvV⟩).2 hvL) (fun h => huv (congrArg Subtype.val h))
  · intro x ⟨hxV, hxnot⟩ y ⟨hyV, hynot⟩
    by_cases hxy : x = y
    · subst hxy; exact G.toSimpleGraph.loopless.irrefl x
    · exact hI (hI_iff ⟨x, hxV⟩ hxnot) (hI_iff ⟨y, hyV⟩ hynot)
        (fun h => hxy (congrArg Subtype.val h))
  · intro x ⟨hxV, hxnot⟩
    obtain ⟨u, huK, hnot⟩ := hmax ⟨x, hxV⟩ (hI_iff ⟨x, hxV⟩ hxnot)
    exact ⟨u.1, (hKL u).1 huK, hnot⟩

private theorem splitHasCrossBool_iff {G : Graph} {L : List ℕ}
    (hLsub : ∀ v ∈ L, v ∈ G.distinctVertices) :
    splitHasCrossBool G L = true ↔
      ∃ x ∈ (Finset.univ.filter fun v : {u // u ∈ G.vertices} => v.1 ∉ L),
        ∃ u ∈ (Finset.univ.filter fun v : {u // u ∈ G.vertices} => v.1 ∈ L),
          G.induced.Adj u x := by
  classical
  simp only [splitHasCrossBool, List.any_eq_true, List.mem_filter, Graph.mem_distinctVertices,
    Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq, Graph.adjBool_eq_true_iff,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨hxV, hxnot⟩, u, huL, hadj⟩
    exact ⟨⟨x, hxV⟩, fun hxL => hxnot x hxL rfl, ⟨u, Graph.mem_distinctVertices.1 (hLsub u huL)⟩,
      huL, hadj⟩
  · rintro ⟨x, hxI, u, huK, hadj⟩
    exact ⟨x.1, ⟨x.2, fun w hwL heq => hxI (heq ▸ hwL)⟩, u.1, huK, hadj⟩

private theorem splitTightBool_iff {G : Graph} {L : List ℕ}
    (hLsub : ∀ v ∈ L, v ∈ G.distinctVertices) :
    splitTightBool G L = true ↔
      SplitTight G.induced (Finset.univ.filter fun v : {u // u ∈ G.vertices} => v.1 ∈ L)
        (Finset.univ.filter fun v : {u // u ∈ G.vertices} => v.1 ∉ L) := by
  classical
  set K : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v => v.1 ∈ L
  set I : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v => v.1 ∉ L
  set Ilist := G.distinctVertices.filter fun v => !L.any fun u => decide (u = v)
  have hIlist : ∀ x : ℕ, x ∈ Ilist ↔
      ∃ hx : x ∈ G.vertices, (⟨x, hx⟩ : {v // v ∈ G.vertices}) ∈ I := by
    intro x
    simp only [Ilist, I, List.mem_filter, Graph.mem_distinctVertices, Bool.not_eq_true',
      List.any_eq_false, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hxV, hn⟩ => ⟨hxV, fun h => hn x h rfl⟩,
      fun ⟨hxV, hn⟩ => ⟨hxV, fun u hu heq => hn (heq ▸ hu)⟩⟩
  have hKlist : ∀ u : ℕ, u ∈ L ↔ ∃ hu : u ∈ G.vertices, (⟨u, hu⟩ : {v // v ∈ G.vertices}) ∈ K := by
    intro u
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun huL => ⟨Graph.mem_distinctVertices.1 (hLsub u huL), huL⟩, fun ⟨_, huL⟩ => huL⟩
  rw [splitTight_iff]
  unfold splitTightBool
  dsimp only
  change ((L.any fun u => Ilist.all fun x => !G.adjBool u x) ||
    (Ilist.all fun x => !(L.any fun v => G.adjBool v x) ||
      ((L.any fun w₁ => L.any fun w₂ =>
          decide (w₁ ≠ w₂) && G.adjBool x w₁ && G.adjBool x w₂) &&
        (L.any fun u => Ilist.all fun y => G.adjBool u y == decide (y = x))))) = true ↔ _
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    List.all_eq_true, List.any_eq_false, decide_eq_true_iff, Graph.adjBool_eq_true_iff,
    Graph.adjBool_eq_false_iff, beq_iff_eq]
  constructor
  · rintro (⟨u, huL, hfree⟩ | hpriv)
    · obtain ⟨huV, huK⟩ := (hKlist u).1 huL
      exact Or.inl ⟨⟨u, huV⟩, huK, fun x hxI => hfree x.1 ((hIlist x.1).2 ⟨x.2, hxI⟩)⟩
    · right
      intro x hxI ⟨v, hvK, hvx⟩
      rcases hpriv x.1 ((hIlist x.1).2 ⟨x.2, hxI⟩) with hno |
        ⟨⟨w₁, hw₁L, w₂, hw₂L, ⟨hne, hxw1⟩, hxw2⟩, ⟨u, huL, hux⟩⟩
      · exact absurd hvx (hno v.1 ((hKlist v.1).2 ⟨v.2, hvK⟩))
      · obtain ⟨hw₁V, hw₁K⟩ := (hKlist w₁).1 hw₁L
        obtain ⟨hw₂V, hw₂K⟩ := (hKlist w₂).1 hw₂L
        obtain ⟨huV, huK⟩ := (hKlist u).1 huL
        refine ⟨⟨⟨w₁, hw₁V⟩, hw₁K, ⟨w₂, hw₂V⟩, hw₂K, fun h => hne (congrArg Subtype.val h),
          hxw1, hxw2⟩, ⟨u, huV⟩, huK, fun y hyI => ?_⟩
        have hy := hux y.1 ((hIlist y.1).2 ⟨y.2, hyI⟩)
        constructor
        · intro huy
          have h1 : G.adjBool u y.1 = true := (Graph.adjBool_eq_true_iff G u y.1).2 huy
          rw [hy] at h1
          exact Subtype.ext (of_decide_eq_true h1)
        · intro hyx
          subst hyx
          have h1 : decide (y.1 = y.1) = true := by simp
          rw [← hy] at h1
          exact (Graph.adjBool_eq_true_iff G u y.1).1 h1
  · rintro (⟨u, huK, hfree⟩ | hpriv)
    · exact Or.inl ⟨u.1, (hKlist u.1).2 ⟨u.2, huK⟩, fun x hx =>
        let ⟨hxV, hxI⟩ := (hIlist x).1 hx; hfree ⟨x, hxV⟩ hxI⟩
    · right
      intro x hx
      obtain ⟨hxV, hxI⟩ := (hIlist x).1 hx
      by_cases hnbr : ∃ v ∈ K, G.induced.Adj v ⟨x, hxV⟩
      · right
        obtain ⟨⟨w₁, hw₁K, w₂, hw₂K, hw12, hxw1, hxw2⟩, ⟨u, huK, hux⟩⟩ := hpriv ⟨x, hxV⟩ hxI hnbr
        refine ⟨⟨w₁.1, (hKlist w₁.1).2 ⟨w₁.2, hw₁K⟩,
            w₂.1, (hKlist w₂.1).2 ⟨w₂.2, hw₂K⟩,
            ⟨fun h => hw12 (Subtype.ext h), hxw1⟩, hxw2⟩,
          ⟨u.1, (hKlist u.1).2 ⟨u.2, huK⟩, fun y hy => ?_⟩⟩
        obtain ⟨hyV, hyI⟩ := (hIlist y).1 hy
        by_cases hyx : y = x
        · subst hyx
          have hadj : G.adjBool u.1 y = true :=
            (Graph.adjBool_eq_true_iff G u.1 y).2 ((hux ⟨y, hyV⟩ hyI).2 rfl)
          simp [hadj]
        · have hnot : G.adjBool u.1 y = false :=
            (Graph.adjBool_eq_false_iff G u.1 y).2 fun h =>
              hyx (congrArg Subtype.val ((hux ⟨y, hyV⟩ hyI).1 h))
          simp [hnot, hyx]
      · left
        intro v hvL
        obtain ⟨hvV, hvK⟩ := (hKlist v).1 hvL
        exact fun hadj => hnbr ⟨⟨v, hvV⟩, hvK, hadj⟩

private theorem splitEVCGivenClique_iff {G : Graph} {L : List ℕ}
    (hLnd : L.Nodup) (hLsub : ∀ v ∈ L, v ∈ G.distinctVertices)
    (hmax : isMaximalSplitCliqueBool G L = true) (k : ℕ) :
    splitEVCGivenClique G L k = true ↔ HasEternalVertexCover G.induced k := by
  classical
  obtain ⟨hpart, hKcard⟩ := isMaximalSplitCliqueBool_spec hLnd hLsub hmax
  rw [hasEternalVertexCover_splitGraph_iff hpart, hKcard]
  unfold splitEVCGivenClique
  by_cases hc : splitHasCrossBool G L = true
  · rw [ite_eq_left hc]
    have hc' := (splitHasCrossBool_iff hLsub).1 hc
    by_cases ht : splitTightBool G L = true
    · rw [ite_eq_left ht, decide_eq_true_iff]
      have ht' := (splitTightBool_iff hLsub).1 ht
      exact ⟨fun h => Or.inl ⟨hc', Or.inl ⟨ht', h⟩⟩, fun
        | Or.inl ⟨_, Or.inl ⟨_, h⟩⟩ => h
        | Or.inl ⟨_, Or.inr ⟨hnt, _⟩⟩ => absurd ht' hnt
        | Or.inr ⟨hnc, _⟩ => absurd hc' hnc⟩
    · rw [ite_eq_right ht, decide_eq_true_iff]
      have ht' := fun h => ht ((splitTightBool_iff hLsub).2 h)
      exact ⟨fun h => Or.inl ⟨hc', Or.inr ⟨ht', h⟩⟩, fun
        | Or.inl ⟨_, Or.inl ⟨htt, _⟩⟩ => absurd htt ht'
        | Or.inl ⟨_, Or.inr ⟨_, h⟩⟩ => h
        | Or.inr ⟨hnc, _⟩ => absurd hc' hnc⟩
  · rw [ite_eq_right hc, decide_eq_true_iff]
    have hc' := fun h => hc ((splitHasCrossBool_iff hLsub).2 h)
    exact ⟨fun h => Or.inr ⟨hc', h⟩, fun
      | Or.inl ⟨hcc, _⟩ => absurd hcc hc'
      | Or.inr ⟨_, h⟩ => h⟩

private theorem splitECVCGivenClique_iff {G : Graph} {L : List ℕ}
    (hLnd : L.Nodup) (hLsub : ∀ v ∈ L, v ∈ G.distinctVertices)
    (hmax : isMaximalSplitCliqueBool G L = true) (k : ℕ) :
    splitECVCGivenClique G L k = true ↔ HasEternalConnectedVertexCover G.induced k := by
  classical
  obtain ⟨hpart, hKcard⟩ := isMaximalSplitCliqueBool_spec hLnd hLsub hmax
  have hne_iff : 1 ≤ G.distinctVertices.length ↔ Nonempty {v // v ∈ G.vertices} := by
    rw [Graph.length_distinctVertices, ← Graph.card_vertexSubtype]
    exact Fintype.card_pos_iff
  rw [hasEternalConnectedVertexCover_splitGraph_iff hpart, hKcard]
  unfold splitECVCGivenClique
  by_cases hc : splitHasCrossBool G L = true
  · rw [ite_eq_left hc]
    have hc' := (splitHasCrossBool_iff hLsub).1 hc
    by_cases ht : splitTightBool G L = true
    · rw [ite_eq_left ht, decide_eq_true_iff]
      have ht' := (splitTightBool_iff hLsub).1 ht
      exact ⟨fun h => Or.inl ⟨hc', Or.inl ⟨ht', h⟩⟩, fun
        | Or.inl ⟨_, Or.inl ⟨_, h⟩⟩ => h
        | Or.inl ⟨_, Or.inr ⟨hnt, _⟩⟩ => absurd ht' hnt
        | Or.inr ⟨hnc, _⟩ => absurd hc' hnc⟩
    · rw [ite_eq_right ht, decide_eq_true_iff]
      have ht' := fun h => ht ((splitTightBool_iff hLsub).2 h)
      exact ⟨fun h => Or.inl ⟨hc', Or.inr ⟨ht', h⟩⟩, fun
        | Or.inl ⟨_, Or.inl ⟨htt, _⟩⟩ => absurd htt ht'
        | Or.inl ⟨_, Or.inr ⟨_, h⟩⟩ => h
        | Or.inr ⟨hnc, _⟩ => absurd hc' hnc⟩
  · rw [ite_eq_right hc]
    simp only [Bool.and_eq_true, decide_eq_true_iff, hne_iff]
    have hc' := fun h => hc ((splitHasCrossBool_iff hLsub).2 h)
    exact ⟨fun ⟨⟨hne, h1⟩, h2⟩ => Or.inr ⟨hc', hne, h1, h2⟩, fun
      | Or.inl ⟨hcc, _⟩ => absurd hcc hc'
      | Or.inr ⟨_, hne, h1, h2⟩ => ⟨⟨hne, h1⟩, h2⟩⟩

/-- Correctness of `splitDeciderEVC`. -/
theorem splitDeciderEVC_eq_true_iff (x : EVCInstance) :
    x ∈ SplitEVC ↔ splitDeciderEVC x = true := by
  rw [mem_splitEVC_iff, mem_eternalVertexCover_iff]
  simp only [splitDeciderEVC, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨hsplit, hevc⟩
    obtain ⟨K, I, hpart⟩ := exists_isMaximalSplitPartition hsplit
    obtain ⟨L, hLmem, hKL⟩ := exists_mem_candCliques_of_isMaximalSplitPartition hpart
    obtain ⟨hLnd, hLsub⟩ := candCliques_nodup_and_sub hLmem
    have hmax := isMaximalSplitCliqueBool_of_partition hpart hLsub hKL
    exact ⟨L, hLmem, hmax, (splitEVCGivenClique_iff hLnd hLsub hmax x.k).2 hevc⟩
  · rintro ⟨L, hLmem, hmax, hdec⟩
    obtain ⟨hLnd, hLsub⟩ := candCliques_nodup_and_sub hLmem
    obtain ⟨hpart, -⟩ := isMaximalSplitCliqueBool_spec hLnd hLsub hmax
    obtain ⟨hdisj, hunion, hKcl, hIind, -⟩ := isMaximalSplitPartition_iff.1 hpart
    refine ⟨⟨_, _, Finset.disjoint_coe.2 hdisj, ?_, hKcl, hIind⟩,
      (splitEVCGivenClique_iff hLnd hLsub hmax x.k).1 hdec⟩
    ext v
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_univ, iff_true]
    exact hunion v

/-- Correctness of `splitDeciderECVC`. -/
theorem splitDeciderECVC_eq_true_iff (x : EVCInstance) :
    x ∈ SplitECVC ↔ splitDeciderECVC x = true := by
  rw [mem_splitECVC_iff, mem_eternalConnectedVertexCover_iff]
  simp only [splitDeciderECVC, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨hsplit, hecvc⟩
    obtain ⟨K, I, hpart⟩ := exists_isMaximalSplitPartition hsplit
    obtain ⟨L, hLmem, hKL⟩ := exists_mem_candCliques_of_isMaximalSplitPartition hpart
    obtain ⟨hLnd, hLsub⟩ := candCliques_nodup_and_sub hLmem
    have hmax := isMaximalSplitCliqueBool_of_partition hpart hLsub hKL
    exact ⟨L, hLmem, hmax, (splitECVCGivenClique_iff hLnd hLsub hmax x.k).2 hecvc⟩
  · rintro ⟨L, hLmem, hmax, hdec⟩
    obtain ⟨hLnd, hLsub⟩ := candCliques_nodup_and_sub hLmem
    obtain ⟨hpart, -⟩ := isMaximalSplitCliqueBool_spec hLnd hLsub hmax
    obtain ⟨hdisj, hunion, hKcl, hIind, -⟩ := isMaximalSplitPartition_iff.1 hpart
    refine ⟨⟨_, _, Finset.disjoint_coe.2 hdisj, ?_, hKcl, hIind⟩,
      (splitECVCGivenClique_iff hLnd hLsub hmax x.k).1 hdec⟩
    ext v
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_univ, iff_true]
    exact hunion v

/-! ### Polynomial-time computability of `splitDeciderEVC` and `splitDeciderECVC` -/

private abbrev encQuadGraph : ((Graph × List ℕ) × ℕ) × ℕ ↪ List Bool :=
  encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat

private theorem computableInPolyTime_quad_adjBool :
    ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.1.adjBool q.1.2 q.2)
      encQuadGraph encBool := by
  have hG : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.1)
      encQuadGraph encGraph :=
    (fst encGraph (encList encNat)).comp'
      ((fst (encPair encGraph (encList encNat)) encNat).comp'
        (fst (encPair (encPair encGraph (encList encNat)) encNat) encNat))
  have hv : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.2)
      encQuadGraph encNat :=
    (snd (encPair encGraph (encList encNat)) encNat).comp'
      (fst (encPair (encPair encGraph (encList encNat)) encNat) encNat)
  have hw : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.2)
      encQuadGraph encNat :=
    snd (encPair (encPair encGraph (encList encNat)) encNat) encNat
  exact Graph.computableInPolyTime_adjBool_comp hG hv hw

private theorem computableInPolyTime_quad_adjBool_rev :
    ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.1.adjBool q.2 q.1.2)
      encQuadGraph encBool := by
  have hG : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.1)
      encQuadGraph encGraph :=
    (fst encGraph (encList encNat)).comp'
      ((fst (encPair encGraph (encList encNat)) encNat).comp'
        (fst (encPair (encPair encGraph (encList encNat)) encNat) encNat))
  have hv : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.2)
      encQuadGraph encNat :=
    (snd (encPair encGraph (encList encNat)) encNat).comp'
      (fst (encPair (encPair encGraph (encList encNat)) encNat) encNat)
  have hw : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.2)
      encQuadGraph encNat :=
    snd (encPair (encPair encGraph (encList encNat)) encNat) encNat
  exact Graph.computableInPolyTime_adjBool_comp hG hw hv

private theorem computableInPolyTime_quad_eq :
    ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => decide (q.1.2 = q.2))
      encQuadGraph encBool :=
  decide_eq'
    ((snd (encPair encGraph (encList encNat)) encNat).comp'
      (fst (encPair (encPair encGraph (encList encNat)) encNat) encNat))
    (snd (encPair (encPair encGraph (encList encNat)) encNat) encNat)

private theorem computableInPolyTime_degIn :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => degIn p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encUnary := by
  unfold degIn
  have hV : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
    (snd encGraph (encList encNat)).comp' (fst (encPair encGraph (encList encNat)) encNat)
  exact countPWithInput hV computableInPolyTime_quad_adjBool

private theorem computableInPolyTime_candCliques :
    ComputableInPolyTime candCliques encGraph (encList (encList encNat)) := by
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hlen : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length + 1)
      encGraph encUnary :=
    unary_add.comp' (((length_list encNat).comp' hV).prod (const 1))
  have hDeg : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => degIn q.1.1 q.1.1.distinctVertices q.2)
      (encPair (encPair encGraph encUnary) encNat) encUnary := by
    have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1)
        (encPair (encPair encGraph encUnary) encNat) encGraph :=
      (fst encGraph encUnary).comp' (fst (encPair encGraph encUnary) encNat)
    exact computableInPolyTime_degIn.comp'
      ((hG.prod (hV.comp' hG)).prod (snd (encPair encGraph encUnary) encNat))
  have hA : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        p.1.distinctVertices.filter fun v => decide (p.2 ≤ degIn p.1 p.1.distinctVertices v))
      (encPair encGraph encUnary) (encList encNat) :=
    filterWithInput (hV.comp' (fst encGraph encUnary))
      (unary_le' ((snd encGraph encUnary).comp' (fst (encPair encGraph encUnary) encNat)) hDeg)
  have hS : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        p.1.distinctVertices.filter fun v => decide (degIn p.1 p.1.distinctVertices v = p.2 - 1))
      (encPair encGraph encUnary) (encList encNat) := by
    have hm1 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2 - 1)
        (encPair (encPair encGraph encUnary) encNat) encUnary :=
      unary_sub.comp'
        (((snd encGraph encUnary).comp' (fst (encPair encGraph encUnary) encNat)).prod (const 1))
    exact filterWithInput (hV.comp' (fst encGraph encUnary)) (unary_eq' hDeg hm1)
  have hMapped : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (p.1.distinctVertices.filter fun v =>
            decide (degIn p.1 p.1.distinctVertices v = p.2 - 1)).map
          fun w => w :: p.1.distinctVertices.filter fun v =>
            decide (p.2 ≤ degIn p.1 p.1.distinctVertices v))
      (encPair encGraph encUnary) (encList (encList encNat)) :=
    mapWithInput hS
      (cons' (snd (encPair encGraph encUnary) encNat)
        (hA.comp' (fst (encPair encGraph encUnary) encNat)))
  have hCond : ComputableInPolyTime (fun p : Graph × ℕ => decide (1 ≤ p.2))
      (encPair encGraph encUnary) encBool :=
    unary_le' (const 1) (snd encGraph encUnary)
  unfold candCliques
  exact flatMapWithInput (unary_range' hlen) (cons' hA (ite' hCond hMapped (const [])))

private theorem computableInPolyTime_complList :
    ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        p.1.distinctVertices.filter fun v => !p.2.any fun u => decide (u = v))
      (encPair encGraph (encList encNat)) (encList encNat) := by
  refine filterWithInput (Graph.computableInPolyTime_distinctVertices.comp'
    (fst encGraph (encList encNat))) ?_
  refine bool_not.comp' (anyWithInput
    ((snd encGraph (encList encNat)).comp' (fst (encPair encGraph (encList encNat)) encNat)) ?_)
  have hu : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat :=
    snd (encPair (encPair encGraph (encList encNat)) encNat) encNat
  have hv : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat :=
    (snd (encPair encGraph (encList encNat)) encNat).comp'
      (fst (encPair (encPair encGraph (encList encNat)) encNat) encNat)
  exact decide_eq' hu hv

private theorem computableInPolyTime_isMaximalSplitCliqueBool :
    ComputableInPolyTime (fun p : Graph × List ℕ => isMaximalSplitCliqueBool p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  have hK : ComputableInPolyTime (fun p : Graph × List ℕ => p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := snd encGraph (encList encNat)
  have hI := computableInPolyTime_complList
  have hClique : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        p.2.all fun u => p.2.all fun v => decide (u = v) || p.1.adjBool u v)
      (encPair encGraph (encList encNat)) encBool :=
    allWithInput hK
      (allWithInput (hK.comp' (fst (encPair encGraph (encList encNat)) encNat))
        (bool_or.comp' (computableInPolyTime_quad_eq.prod computableInPolyTime_quad_adjBool)))
  have hInd : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        let I := p.1.distinctVertices.filter fun v => !p.2.any fun u => decide (u = v)
        I.all fun x => I.all fun y => !p.1.adjBool x y)
      (encPair encGraph (encList encNat)) encBool :=
    allWithInput hI
      (allWithInput (hI.comp' (fst (encPair encGraph (encList encNat)) encNat))
        (bool_not.comp' computableInPolyTime_quad_adjBool))
  have hMax : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        let I := p.1.distinctVertices.filter fun v => !p.2.any fun u => decide (u = v)
        I.all fun x => p.2.any fun u => !p.1.adjBool u x)
      (encPair encGraph (encList encNat)) encBool :=
    allWithInput hI
      (anyWithInput (hK.comp' (fst (encPair encGraph (encList encNat)) encNat))
        (bool_not.comp' computableInPolyTime_quad_adjBool_rev))
  unfold isMaximalSplitCliqueBool
  exact bool_and.comp' ((bool_and.comp' (hClique.prod hInd)).prod hMax)

private theorem computableInPolyTime_splitHasCross :
    ComputableInPolyTime (fun p : Graph × List ℕ => splitHasCrossBool p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  have hK : ComputableInPolyTime (fun p : Graph × List ℕ => p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := snd encGraph (encList encNat)
  unfold splitHasCrossBool
  exact anyWithInput computableInPolyTime_complList
    (anyWithInput (hK.comp' (fst (encPair encGraph (encList encNat)) encNat))
      computableInPolyTime_quad_adjBool_rev)

private theorem computableInPolyTime_splitTight :
    ComputableInPolyTime (fun p : Graph × List ℕ => splitTightBool p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  have hK : ComputableInPolyTime (fun p : Graph × List ℕ => p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := snd encGraph (encList encNat)
  have hI := computableInPolyTime_complList
  have hFree : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        p.2.any fun u =>
          (p.1.distinctVertices.filter fun v => !p.2.any fun u => decide (u = v)).all
            fun x => !p.1.adjBool u x)
      (encPair encGraph (encList encNat)) encBool :=
    anyWithInput hK
      (allWithInput (hI.comp' (fst (encPair encGraph (encList encNat)) encNat))
        (bool_not.comp' computableInPolyTime_quad_adjBool))
  have hPriv : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        let I := p.1.distinctVertices.filter fun v => !p.2.any fun u => decide (u = v)
        I.all fun x =>
          !(p.2.any fun v => p.1.adjBool v x) ||
            ((p.2.any fun w₁ => p.2.any fun w₂ =>
                decide (w₁ ≠ w₂) && p.1.adjBool x w₁ && p.1.adjBool x w₂) &&
              (p.2.any fun u => I.all fun y => p.1.adjBool u y == decide (y = x))))
      (encPair encGraph (encList encNat)) encBool := by
    refine allWithInput hI ?_
    have hK1 : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2)
        (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
      hK.comp' (fst (encPair encGraph (encList encNat)) encNat)
    have hI1 : ComputableInPolyTime
        (fun p : (Graph × List ℕ) × ℕ =>
          p.1.1.distinctVertices.filter fun v => !p.1.2.any fun u => decide (u = v))
        (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
      hI.comp' (fst (encPair encGraph (encList encNat)) encNat)
    have hNoNbr : ComputableInPolyTime
        (fun p : (Graph × List ℕ) × ℕ => !(p.1.2.any fun v => p.1.1.adjBool v p.2))
        (encPair (encPair encGraph (encList encNat)) encNat) encBool :=
      bool_not.comp' (anyWithInput hK1 computableInPolyTime_quad_adjBool_rev)
    have hTwoNbr : ComputableInPolyTime
        (fun p : (Graph × List ℕ) × ℕ =>
          p.1.2.any fun w₁ => p.1.2.any fun w₂ =>
            decide (w₁ ≠ w₂) && p.1.1.adjBool p.2 w₁ && p.1.1.adjBool p.2 w₂)
        (encPair (encPair encGraph (encList encNat)) encNat) encBool := by
      refine anyWithInput hK1 (anyWithInput
        (hK1.comp' (fst (encPair (encPair encGraph (encList encNat)) encNat) encNat)) ?_)
      have hG : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1)
          (encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
          encGraph :=
        (fst encGraph (encList encNat)).comp'
          ((fst (encPair encGraph (encList encNat)) encNat).comp'
            ((fst (encPair (encPair encGraph (encList encNat)) encNat) encNat).comp'
              (fst (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)))
      have hx : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2)
          (encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
          encNat :=
        (snd (encPair encGraph (encList encNat)) encNat).comp'
          ((fst (encPair (encPair encGraph (encList encNat)) encNat) encNat).comp'
            (fst (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat))
      have hw1 : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => q.1.2)
          (encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
          encNat :=
        (snd (encPair (encPair encGraph (encList encNat)) encNat) encNat).comp'
          (fst (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
      have hw2 : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => q.2)
          (encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
          encNat :=
        snd (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat
      exact bool_and.comp'
        ((bool_and.comp' ((decide_ne hw1 hw2).prod
          (Graph.computableInPolyTime_adjBool_comp hG hx hw1))).prod
          (Graph.computableInPolyTime_adjBool_comp hG hx hw2))
    have hUniq : ComputableInPolyTime
        (fun p : (Graph × List ℕ) × ℕ =>
          let I := p.1.1.distinctVertices.filter fun v => !p.1.2.any fun u => decide (u = v)
          p.1.2.any fun u => I.all fun y => p.1.1.adjBool u y == decide (y = p.2))
        (encPair (encPair encGraph (encList encNat)) encNat) encBool := by
      refine anyWithInput hK1 (allWithInput
        (hI1.comp' (fst (encPair (encPair encGraph (encList encNat)) encNat) encNat)) ?_)
      have hG : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1)
          (encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
          encGraph :=
        (fst encGraph (encList encNat)).comp'
          ((fst (encPair encGraph (encList encNat)) encNat).comp'
            ((fst (encPair (encPair encGraph (encList encNat)) encNat) encNat).comp'
              (fst (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)))
      have hx : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2)
          (encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
          encNat :=
        (snd (encPair encGraph (encList encNat)) encNat).comp'
          ((fst (encPair (encPair encGraph (encList encNat)) encNat) encNat).comp'
            (fst (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat))
      have hu : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => q.1.2)
          (encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
          encNat :=
        (snd (encPair (encPair encGraph (encList encNat)) encNat) encNat).comp'
          (fst (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
      have hy : ComputableInPolyTime (fun q : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => q.2)
          (encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
          encNat :=
        snd (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat
      exact beq (Graph.computableInPolyTime_adjBool_comp hG hu hy) (decide_eq' hy hx)
    exact bool_or.comp' (hNoNbr.prod (bool_and.comp' (hTwoNbr.prod hUniq)))
  unfold splitTightBool
  exact bool_or.comp' (hFree.prod hPriv)

/-- `splitDeciderEVC` is computable in polynomial time. -/
theorem computableInPolyTime_splitDeciderEVC :
    ComputableInPolyTime splitDeciderEVC encEVC encBool := by
  unfold splitDeciderEVC
  refine anyWithInput (computableInPolyTime_candCliques.comp' (encEVC_graph_polyTime id')) ?_
  have hGK : ComputableInPolyTime (fun p : EVCInstance × List ℕ => (p.1.graph, p.2))
      (encPair encEVC (encList encNat)) (encPair encGraph (encList encNat)) :=
    ((encEVC_graph_polyTime id').comp' (fst encEVC (encList encNat))).prod
      (snd encEVC (encList encNat))
  have hk : ComputableInPolyTime (fun p : EVCInstance × List ℕ => p.1.k)
      (encPair encEVC (encList encNat)) encNat :=
    (encEVC_k_polyTime id').comp' (fst encEVC (encList encNat))
  have hKlen : ComputableInPolyTime (fun p : EVCInstance × List ℕ => p.2.length)
      (encPair encEVC (encList encNat)) encUnary :=
    (length_list encNat).comp' (snd encEVC (encList encNat))
  have hMax := computableInPolyTime_isMaximalSplitCliqueBool.comp' hGK
  have hGiven : ComputableInPolyTime
      (fun p : EVCInstance × List ℕ => splitEVCGivenClique p.1.graph p.2 p.1.k)
      (encPair encEVC (encList encNat)) encBool := by
    unfold splitEVCGivenClique
    exact ite' (computableInPolyTime_splitHasCross.comp' hGK)
      (ite' (computableInPolyTime_splitTight.comp' hGK)
        (binary_le' (unary_to_binary.comp' hKlen) hk)
        (binary_le' (binary_add' (unary_to_binary.comp' hKlen) (const 1)) hk))
      (binary_le' (unary_to_binary.comp' (unary_sub.comp' (hKlen.prod (const 1)))) hk)
  exact bool_and.comp' (hMax.prod hGiven)

/-- `splitDeciderECVC` is computable in polynomial time. -/
theorem computableInPolyTime_splitDeciderECVC :
    ComputableInPolyTime splitDeciderECVC encEVC encBool := by
  unfold splitDeciderECVC
  refine anyWithInput (computableInPolyTime_candCliques.comp' (encEVC_graph_polyTime id')) ?_
  have hGK : ComputableInPolyTime (fun p : EVCInstance × List ℕ => (p.1.graph, p.2))
      (encPair encEVC (encList encNat)) (encPair encGraph (encList encNat)) :=
    ((encEVC_graph_polyTime id').comp' (fst encEVC (encList encNat))).prod
      (snd encEVC (encList encNat))
  have hk : ComputableInPolyTime (fun p : EVCInstance × List ℕ => p.1.k)
      (encPair encEVC (encList encNat)) encNat :=
    (encEVC_k_polyTime id').comp' (fst encEVC (encList encNat))
  have hKlen : ComputableInPolyTime (fun p : EVCInstance × List ℕ => p.2.length)
      (encPair encEVC (encList encNat)) encUnary :=
    (length_list encNat).comp' (snd encEVC (encList encNat))
  have hVlen : ComputableInPolyTime
      (fun p : EVCInstance × List ℕ => p.1.graph.distinctVertices.length)
      (encPair encEVC (encList encNat)) encUnary :=
    (length_list encNat).comp'
      (Graph.computableInPolyTime_distinctVertices.comp'
        ((encEVC_graph_polyTime id').comp' (fst encEVC (encList encNat))))
  have hMax := computableInPolyTime_isMaximalSplitCliqueBool.comp' hGK
  have hGiven : ComputableInPolyTime
      (fun p : EVCInstance × List ℕ => splitECVCGivenClique p.1.graph p.2 p.1.k)
      (encPair encEVC (encList encNat)) encBool := by
    unfold splitECVCGivenClique
    exact ite' (computableInPolyTime_splitHasCross.comp' hGK)
      (ite' (computableInPolyTime_splitTight.comp' hGK)
        (binary_le' (unary_to_binary.comp' hKlen) hk)
        (binary_le' (binary_add' (unary_to_binary.comp' hKlen) (const 1)) hk))
      (bool_and.comp'
        ((bool_and.comp' ((unary_le' (const 1) hVlen).prod (binary_le' (const 1) hk))).prod
          (binary_le' (unary_to_binary.comp' (unary_sub.comp' (hKlen.prod (const 1)))) hk)))
  exact bool_and.comp' (hMax.prod hGiven)

/-- **Split-graph EVC is in `P`** (unconditional refutation of the split-graph part of Theorem 1 in
`arXiv:2201.03820`, `main.tex:434–436`, `1872–1874`). -/
theorem splitEVC_mem_P : SplitEVC ∈ P encEVC :=
  ⟨splitDeciderEVC, computableInPolyTime_splitDeciderEVC, splitDeciderEVC_eq_true_iff⟩

/-- **Split-graph ECVC is in `P`** (unconditional refutation of the split-graph part of Theorem 1
in `arXiv:2201.03820`, `main.tex:434–436`, `1872–1874`). -/
theorem splitECVC_mem_P : SplitECVC ∈ P encEVC :=
  ⟨splitDeciderECVC, computableInPolyTime_splitDeciderECVC, splitDeciderECVC_eq_true_iff⟩

/-- **Disproof of Theorem 1 (split-graph EVC no-polynomial-kernel claim)**: `SplitEVC`
unconditionally admits a polynomial kernel parameterized by `k`. -/
theorem splitEVC_hasPolyKernel : HasPolyKernel encEVC EVCInstance.k SplitEVC :=
  hasPolyKernel_of_mem_P splitEVC_mem_P

/-- **Disproof of Theorem 1 (split-graph EVC no-polynomial-compression claim)**: `SplitEVC`
unconditionally admits a polynomial compression parameterized by `k`. -/
theorem splitEVC_hasPolyCompression : HasPolyCompression encEVC EVCInstance.k SplitEVC :=
  splitEVC_hasPolyKernel.hasPolyCompression

/-- **Disproof of Theorem 1 (split-graph ECVC no-polynomial-kernel claim)**: `SplitECVC`
unconditionally admits a polynomial kernel parameterized by `k`. -/
theorem splitECVC_hasPolyKernel : HasPolyKernel encEVC EVCInstance.k SplitECVC :=
  hasPolyKernel_of_mem_P splitECVC_mem_P

/-- **Disproof of Theorem 1 (split-graph ECVC no-polynomial-compression claim)**: `SplitECVC`
unconditionally admits a polynomial compression parameterized by `k`. -/
theorem splitECVC_hasPolyCompression : HasPolyCompression encEVC EVCInstance.k SplitECVC :=
  splitECVC_hasPolyKernel.hasPolyCompression

/-- **Disproof of Theorem 1 (split-graph EVC `NP`-hardness claim)**: if `SplitEVC` were `NP`-hard,
then `NP ⊆ P` for every encoding of instances. -/
theorem NP_subset_P_of_splitEVC_npHard (h : NPHard encEVC SplitEVC)
    {δ : Type} (encC : δ ↪ List Bool) : NP encC ⊆ P encC :=
  fun B hB => (h encC B hB).mem_P splitEVC_mem_P

/-- **Disproof of Theorem 1 (split-graph ECVC `NP`-hardness claim)**: if `SplitECVC` were
`NP`-hard, then `NP ⊆ P` for every encoding of instances. -/
theorem NP_subset_P_of_splitECVC_npHard (h : NPHard encEVC SplitECVC)
    {δ : Type} (encC : δ ↪ List Bool) : NP encC ⊆ P encC :=
  fun B hB => (h encC B hB).mem_P splitECVC_mem_P

end PolyTimeSplitDeciders

end Papers.arxiv_2201_03820
