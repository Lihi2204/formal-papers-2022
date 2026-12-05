module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Krithika, Roohani Sharma, Prafullkumar
   Tale, "The Complexity of Contracting Bipartite Graphs into Small Cycles", arXiv:2206.07358,
   https://arxiv.org/abs/2206.07358, DOI: https://doi.org/10.46298/dmtcs.14658. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import PaperLib.Computability.Complexity.GraphContractibility
public import PaperLib.Computability.Complexity.PositiveNAESAT

import Mathlib.Tactic.FinCases

/-!
# Shared Definitions and Preliminaries for Cycle Contractibility on Bipartite Graphs

Formalizes Section 2 (, including Definition 2.1
) of R. Krithika, Roohani Sharma, and Prafullkumar Tale,
*"The Complexity of Contracting Bipartite Graphs into Small Cycles"* (`arXiv:2206.07358`,
*Discrete Mathematics & Theoretical Computer Science* 27:3, 2025), together with the canonical
complexity-theoretic problem formulations on `Cslib.Complexity.Graph` (`encGraph`), indexed
positive NAE-SAT formulas, dihedral cycle automorphisms, and encoded-graph isomorphism helpers used
across Sections 3–5.

## Main definitions

* `Papers.arxiv_2206_07358.IsContractionMap`, `Papers.arxiv_2206_07358.IsWitnessStructure`,
  `Papers.arxiv_2206_07358.IsContractibleTo`: Definition 2.1.
* `Papers.arxiv_2206_07358.IsBigWitnessSet`, `Papers.arxiv_2206_07358.IsSingletonWitnessSet`,
  `Papers.arxiv_2206_07358.IsDominatingSet`: Section 2 terminology.
* `Papers.arxiv_2206_07358.PositiveNAESAT`, `Papers.arxiv_2206_07358.CycleContractibility`,
  `Papers.arxiv_2206_07358.BipartiteCycleContractibility`,
  `Papers.arxiv_2206_07358.K4FreeDiam2CycleContractibility`,
  `Papers.arxiv_2206_07358.K4FreeDiam2BicliqueContractibility`, and their promise-problem
  counterparts `bipartiteCycleContractibilityPromise`, `k4FreeDiam2CycleContractibilityPromise`,
  and `k4FreeDiam2BicliqueContractibilityPromise`.
* `Papers.arxiv_2206_07358.PosNAESatisfiable`, `Papers.arxiv_2206_07358.cnfApp`: combinatorial
  positive NAE-SAT incidence satisfaction and extraction from `Cslib.Logic.PL.CNF ℕ`.

## Main results

* `Papers.arxiv_2206_07358.isContractibleTo_iff_witnessStructure`,
  `Papers.arxiv_2206_07358.exists_adj_mem_of_isBigWitnessSet`: Section 2 witness-structure
  characterization and big-witness-set neighbor property.
* `Papers.arxiv_2206_07358.posNAESatisfiable_cnfApp_iff`: equivalence between
  `PosNAESatisfiable (cnfApp φ)` and `φ ∈ PositiveNAESAT` for positive formulas.
* `Papers.arxiv_2206_07358.inducedIsoOfCode`: graph isomorphism `F ≃g G.induced` from an
  injective natural-number vertex coding.
* `Papers.arxiv_2206_07358.cycleGraphAutOfAdj`: upgrade of any injective cyclic-adjacency map
  `f : Fin (k + 3) → Fin (k + 3)` to an automorphism of `cycleGraph (k + 3)`.
* `Papers.arxiv_2206_07358.bicliqueTwoTwoIsoCycleFour`: canonical isomorphism
  `completeBipartiteGraph (Fin 2) (Fin 2) ≃g cycleGraph 4`.
-/

public section

namespace Papers.arxiv_2206_07358

open PaperLib.SimpleGraph PaperLib.Computability _root_.SimpleGraph Cslib.Complexity Cslib.Logic.PL
  Turing.MultiTapeTM

/-! ### 1. Section 2 Preliminaries and Definition 2.1 (`def:graph-contraction`) -/

/-- Surjective contraction map `ψ : V → W` from `G` onto `H` (Definition 2.1,
`main-arXiv.tex:289-295`). -/
abbrev IsContractionMap {V W : Type*} (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)
    (ψ : V → W) : Prop :=
  PaperLib.SimpleGraph.IsContractionMap G H ψ

/-- Indexed `H`-witness structure `𝒲 : W → Set V` partitioning `V` into connected witness sets that
preserve and reflect adjacency of `H` (Definition 2.1, `main-arXiv.tex:289-295`). -/
abbrev IsWitnessStructure {V W : Type*} (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W)
    (𝒲 : W → Set V) : Prop :=
  PaperLib.SimpleGraph.IsWitnessStructure G H 𝒲

/-- Graph contractibility relation: `G` is contractible to `H` via a surjective contraction map
(Definition 2.1, `main-arXiv.tex:289-295`). -/
abbrev IsContractibleTo {V W : Type*} (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) :
    Prop :=
  PaperLib.SimpleGraph.IsContractibleTo G H

/-- A witness set `S ⊆ V` is a *big witness set* if it contains at least two distinct vertices
(`main-arXiv.tex:297`). -/
@[expose] def IsBigWitnessSet {V : Type*} (S : Set V) : Prop :=
  S.Nontrivial

/-- A witness set `S ⊆ V` is a *small* (or *singleton*) witness set if `S = {v}` for some `v : V`
(`main-arXiv.tex:297`). -/
@[expose] def IsSingletonWitnessSet {V : Type*} (S : Set V) : Prop :=
  ∃ v : V, S = {v}

/-- A subset `S ⊆ V` is a *dominating set* of `G` if `N_G[S] = V`, i.e., every vertex belongs to
`S` or is adjacent to a vertex of `S` (`main-arXiv.tex:272`). -/
@[expose] def IsDominatingSet {V : Type*} (G : _root_.SimpleGraph V) (S : Set V) : Prop :=
  ∀ v : V, v ∈ S ∨ ∃ s ∈ S, G.Adj v s

/-- Equivalent outside-`S` formulation of `IsDominatingSet`. -/
theorem isDominatingSet_iff_forall_notMem {V : Type*} {G : _root_.SimpleGraph V} {S : Set V} :
    IsDominatingSet G S ↔ ∀ v : V, v ∉ S → ∃ s ∈ S, G.Adj v s :=
  forall_congr' fun v ↦
    ⟨fun h hv ↦ h.resolve_left hv, fun h ↦ by classical exact (em (v ∈ S)).imp_right h⟩

/-- A nonempty witness set is either a singleton witness set or a big witness set. -/
theorem isSingletonWitnessSet_or_isBigWitnessSet {V W : Type*} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲) (h : W) :
    IsSingletonWitnessSet (𝒲 h) ∨ IsBigWitnessSet (𝒲 h) := by
  classical
  obtain ⟨x, hx⟩ := h𝒲.nonempty h
  by_cases hall : ∀ y ∈ 𝒲 h, y = x
  · exact Or.inl ⟨x, Set.ext fun y ↦ ⟨fun hy ↦ hall y hy, fun hy ↦ hy.symm ▸ hx⟩⟩
  · push Not at hall
    obtain ⟨y, hy, hyx⟩ := hall
    exact Or.inr ⟨x, hx, y, hy, hyx.symm⟩

/-- `G` is contractible to `H` if and only if `G` admits an `H`-witness structure (Definition 2.1,
`main-arXiv.tex:297`). -/
theorem isContractibleTo_iff_witnessStructure {V W : Type*} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} :
    IsContractibleTo G H ↔ ∃ 𝒲 : W → Set V, IsWitnessStructure G H 𝒲 :=
  isContractibleTo_iff_exists_isWitnessStructure

/-- Every vertex in a big witness set has at least one neighbor in the same witness set
(`main-arXiv.tex:297`). -/
theorem exists_adj_mem_of_isBigWitnessSet {V W : Type*} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲) {h : W} {v : V}
    (hv : v ∈ 𝒲 h) (hbig : IsBigWitnessSet (𝒲 h)) :
    ∃ u ∈ 𝒲 h, G.Adj v u :=
  h𝒲.exists_adj_mem_of_nontrivial hv hbig

/-- If a dominating set `S` is contained in a single witness set `𝒲 h`, then `h` is adjacent in `H`
to every other vertex `h' ≠ h`. -/
theorem IsDominatingSet.adj_of_subset_witness {V W : Type*} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} {𝒲 : W → Set V} (h𝒲 : IsWitnessStructure G H 𝒲) {S : Set V}
    (hdom : IsDominatingSet G S) {h h' : W} (hS : S ⊆ 𝒲 h) (hne : h' ≠ h) :
    H.Adj h h' :=
  h𝒲.adj_of_dominating_subset hS (isDominatingSet_iff_forall_notMem.mp hdom) hne

/-- Every witness set contained in an independent set of `G` is a singleton witness set. -/
theorem IsWitnessStructure.isSingletonWitnessSet_of_isIndepSet {V W : Type*}
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} {𝒲 : W → Set V}
    (h𝒲 : IsWitnessStructure G H 𝒲) {S : Set V} (hind : G.IsIndepSet S) {h : W}
    (hsub : 𝒲 h ⊆ S) : IsSingletonWitnessSet (𝒲 h) :=
  h𝒲.exists_eq_singleton_of_forall_not_adj fun _ hx _ hy hxy ↦
    hind (hsub hx) (hsub hy) hxy.ne hxy

/-! ### 2. Decision and Promise Problem Formulations on `Cslib.Complexity.Graph` -/

/-- Positive Not-All-Equal SAT (`main-arXiv.tex:260`), encoded by `Cslib.Complexity.encCNF`. -/
abbrev PositiveNAESAT : Set (CNF ℕ) :=
  PaperLib.Computability.positiveNAESAT

/-- `C_ℓ`-Contractibility on general finite graphs under `encGraph` (`main-arXiv.tex:210`). -/
abbrev CycleContractibility (ℓ : ℕ) : Set Graph :=
  graphContractibility (cycleGraph ℓ)

/-- `C_ℓ`-Contractibility on bipartite graphs as a decision language under `encGraph`
(Theorems 1 and 2, `main-arXiv.tex:250-258`). -/
abbrev BipartiteCycleContractibility (ℓ : ℕ) : Set Graph :=
  bipartiteGraphContractibility (cycleGraph ℓ)

/-- `C_ℓ`-Contractibility on bipartite graphs as a promise problem (promise: `G.induced` is
bipartite; Theorems 1 and 2, `main-arXiv.tex:250-258`). -/
@[expose] def bipartiteCycleContractibilityPromise (ℓ : ℕ) : PromiseProblem Graph :=
  (PromiseProblem.ofSet (CycleContractibility ℓ)).restrict {G | G.induced.IsBipartite}

/-- `C_ℓ`-Contractibility on `K_4`-free graphs of diameter `2` as a decision language under
`encGraph` (Theorem 3, `main-arXiv.tex:613-616`). -/
abbrev K4FreeDiam2CycleContractibility (ℓ : ℕ) : Set Graph :=
  cliqueFreeDiamGraphContractibility 4 2 (cycleGraph ℓ)

/-- `C_ℓ`-Contractibility on `K_4`-free graphs of diameter `2` as a promise problem (Theorem 3,
`main-arXiv.tex:613-616`). -/
@[expose] def k4FreeDiam2CycleContractibilityPromise (ℓ : ℕ) : PromiseProblem Graph :=
  (PromiseProblem.ofSet (CycleContractibility ℓ)).restrict
    {G | G.induced.CliqueFree 4 ∧ G.induced.ediam = 2}

/-- `K_{p,q}`-Contractibility on `K_4`-free graphs of diameter `2` as a decision language under
`encGraph` (Remark, `main-arXiv.tex:658`). -/
abbrev K4FreeDiam2BicliqueContractibility (p q : ℕ) : Set Graph :=
  cliqueFreeDiamGraphContractibility 4 2 (completeBipartiteGraph (Fin p) (Fin q))

/-- `K_{p,q}`-Contractibility on `K_4`-free graphs of diameter `2` as a promise problem (Remark,
`main-arXiv.tex:658`). -/
@[expose] def k4FreeDiam2BicliqueContractibilityPromise (p q : ℕ) : PromiseProblem Graph :=
  (PromiseProblem.ofSet (graphContractibility (completeBipartiteGraph (Fin p) (Fin q)))).restrict
    {G | G.induced.CliqueFree 4 ∧ G.induced.ediam = 2}

/-! ### 3. Indexed Positive NAE-SAT Instances and `CNF ℕ` Bridge -/

/-- Combinatorial positive not-all-equal satisfiability for an incidence relation
`app : Fin N → Fin M → Prop` between `N` variables `{X_1, …, X_N}` and `M` clauses
`{C_1, …, C_M}`: there exists an assignment `π : Fin N → Bool` setting at least one variable in each
clause to `true` and at least one to `false` (`main-arXiv.tex:260`). -/
@[expose] def PosNAESatisfiable {N M : ℕ} (app : Fin N → Fin M → Prop) : Prop :=
  ∃ π : Fin N → Bool, ∀ j : Fin M,
    (∃ i : Fin N, app i j ∧ π i = true) ∧ (∃ i' : Fin N, app i' j ∧ π i' = false)

/-- Variable-clause incidence predicate extracted from a `CNF ℕ` formula `φ`: variable index
`i : Fin φ.distinctVars.length` appears positively in clause index `j : Fin φ.length`. -/
@[expose] def cnfApp (φ : CNF ℕ) (i : Fin φ.distinctVars.length) (j : Fin φ.length) : Prop :=
  (φ.distinctVars[i.1], true) ∈ φ[j.1]

/-- For a positive formula `φ`, `cnfApp φ i j` holds iff some literal in `φ[j]` has variable
`φ.distinctVars[i]`. -/
theorem cnfApp_iff_any {φ : CNF ℕ} (hpos : OneSAT.positiveCheck φ = true)
    (i : Fin φ.distinctVars.length) (j : Fin φ.length) :
    cnfApp φ i j ↔ (φ[j.1].any fun l ↦ decide (l.1 = φ.distinctVars[i.1])) = true := by
  have hp := (OneSAT.positiveCheck_iff φ).mp hpos φ[j.1] (List.getElem_mem j.2)
  simp only [cnfApp, List.any_eq_true, decide_eq_true_eq]
  refine ⟨fun h ↦ ⟨(φ.distinctVars[i.1], true), h, rfl⟩, ?_⟩
  rintro ⟨⟨v, b⟩, hl, rfl⟩
  have hb : b = true := hp _ hl
  exact hb ▸ hl

/-- For any positive CNF formula `φ`, combinatorial `PosNAESatisfiable (cnfApp φ)` is equivalent to
`φ ∈ PositiveNAESAT`. -/
theorem posNAESatisfiable_cnfApp_iff {φ : CNF ℕ} (hpos : OneSAT.positiveCheck φ = true) :
    PosNAESatisfiable (cnfApp φ) ↔ φ ∈ PositiveNAESAT := by
  have hp := (OneSAT.positiveCheck_iff φ).mp hpos
  rw [mem_positiveNAESAT_iff, and_iff_right hp]
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨fun v ↦ if hv : v ∈ φ.distinctVars then
        π ⟨φ.distinctVars.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩ else false, fun c hc ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨⟨i, hi, hπi⟩, ⟨i', hi', hπi'⟩⟩ := hπ ⟨j, hj⟩
    have hmem : ∀ k : Fin φ.distinctVars.length, φ.distinctVars[k.1] ∈ φ.distinctVars :=
      fun k ↦ List.getElem_mem k.2
    have hidx : ∀ k : Fin φ.distinctVars.length,
        (⟨φ.distinctVars.idxOf φ.distinctVars[k.1],
          List.idxOf_lt_length_iff.mpr (hmem k)⟩ : Fin φ.distinctVars.length) = k :=
      fun k ↦ Fin.ext (φ.nodup_distinctVars.idxOf_getElem k.1 k.2)
    refine ⟨⟨φ.distinctVars[i.1], hi, by simp [hmem i, hidx i, hπi]⟩,
      ⟨φ.distinctVars[i'.1], hi', by simp [hmem i', hidx i', hπi']⟩⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i ↦ σ φ.distinctVars[i.1], fun j ↦ ?_⟩
    obtain ⟨⟨u, hu, hσu⟩, ⟨v, hv, hσv⟩⟩ := hσ φ[j.1] (List.getElem_mem j.2)
    have hud : u ∈ φ.distinctVars := CNF.mem_distinctVars.mpr
      (List.mem_map.mpr ⟨(u, true), List.mem_flatten.mpr ⟨φ[j.1], List.getElem_mem j.2, hu⟩, rfl⟩)
    have hvd : v ∈ φ.distinctVars := CNF.mem_distinctVars.mpr
      (List.mem_map.mpr ⟨(v, true), List.mem_flatten.mpr ⟨φ[j.1], List.getElem_mem j.2, hv⟩, rfl⟩)
    have hiu := List.idxOf_lt_length_iff.mpr hud
    have hiv := List.idxOf_lt_length_iff.mpr hvd
    refine ⟨⟨⟨φ.distinctVars.idxOf u, hiu⟩, ?_, ?_⟩, ⟨⟨φ.distinctVars.idxOf v, hiv⟩, ?_, ?_⟩⟩
    · simpa [cnfApp, List.getElem_idxOf hiu] using hu
    · simpa [List.getElem_idxOf hiu] using hσu
    · simpa [cnfApp, List.getElem_idxOf hiv] using hv
    · simpa [List.getElem_idxOf hiv] using hσv

/-! ### 4. Encoded-Graph Isomorphism, Cycle Automorphisms, and Small-Cycle Helpers -/

/-- Builds a graph isomorphism `F ≃g G.induced` from an injective coding `code : V → ℕ` whose range
is the declared vertex set of `G` and which preserves and reflects adjacency. -/
noncomputable def inducedIsoOfCode {V : Type*} {F : _root_.SimpleGraph V} {G : Graph}
    (code : V → ℕ) (hinj : Function.Injective code)
    (hverts : ∀ n : ℕ, n ∈ G.vertices ↔ ∃ v : V, code v = n)
    (hadj : ∀ u v : V, G.toSimpleGraph.Adj (code u) (code v) ↔ F.Adj u v) :
    F ≃g G.induced where
  toEquiv := Equiv.ofBijective (fun v ↦ ⟨code v, (hverts (code v)).mpr ⟨v, rfl⟩⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
     fun ⟨n, hn⟩ ↦ let ⟨v, hv⟩ := (hverts n).mp hn; ⟨v, Subtype.ext hv⟩⟩
  map_rel_iff' := by
    intro u v
    exact hadj u v

/-- Any injective map `f : Fin (k + 3) → Fin (k + 3)` mapping every consecutive pair `(p, p + 1)` to
an adjacent pair in `cycleGraph (k + 3)` is a graph automorphism of `cycleGraph (k + 3)`. -/
noncomputable def cycleGraphAutOfAdj {k : ℕ} {f : Fin (k + 3) → Fin (k + 3)}
    (hinj : Function.Injective f)
    (hadj : ∀ p : Fin (k + 3), (cycleGraph (k + 3)).Adj (f p) (f (p + 1))) :
    cycleGraph (k + 3) ≃g cycleGraph (k + 3) where
  toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  map_rel_iff' := by
    intro p q
    change (cycleGraph (k + 3)).Adj (f p) (f q) ↔ (cycleGraph (k + 3)).Adj p q
    have hforward : ∀ a b : Fin (k + 3), (cycleGraph (k + 3)).Adj a b →
        (cycleGraph (k + 3)).Adj (f a) (f b) := by
      intro a b hab
      rcases cycleGraph_adj.mp hab with h1 | h1
      · have hba : a = b + 1 := eq_add_of_sub_eq' h1
        exact hba ▸ (hadj b).symm
      · have hab' : b = a + 1 := eq_add_of_sub_eq' h1
        exact hab' ▸ hadj a
    refine ⟨fun hfpq ↦ ?_, hforward p q⟩
    have hnext : f (p + 1) ∈ (cycleGraph (k + 3)).neighborFinset (f p) :=
      (mem_neighborFinset (cycleGraph (k + 3)) (f p) (f (p + 1))).mpr (hadj p)
    have hprev : f (p - 1) ∈ (cycleGraph (k + 3)).neighborFinset (f p) :=
      (mem_neighborFinset (cycleGraph (k + 3)) (f p) (f (p - 1))).mpr
        (by simpa using (hadj (p - 1)).symm)
    have hne_pm : p + 1 ≠ p - 1 := by
      intro heq
      have h2 : (2 : Fin (k + 3)) = 0 := by
        have hsub : (p + 1) - (p - 1) = (p - 1) - (p - 1) :=
          congrArg (fun x ↦ x - (p - 1)) heq
        have hcalc : p + 1 - (p - 1) = (2 : Fin (k + 3)) := by
          rw [sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left]
          exact rfl
        rwa [sub_self, hcalc] at hsub
      have hval : (2 : Fin (k + 3)).val = 0 := congrArg Fin.val h2
      have hval2 : (2 : Fin (k + 3)).val = 2 := Nat.mod_eq_of_lt (by omega : 2 < k + 3)
      omega
    have hpair_sub : ({f (p + 1), f (p - 1)} : Finset (Fin (k + 3))) ⊆
        (cycleGraph (k + 3)).neighborFinset (f p) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      exact hz.elim (fun h ↦ h ▸ hnext) (fun h ↦ h ▸ hprev)
    have hcard_pair : ({f (p + 1), f (p - 1)} : Finset (Fin (k + 3))).card = 2 :=
      Finset.card_pair (hinj.ne hne_pm)
    have hcard_nb : ((cycleGraph (k + 3)).neighborFinset (f p)).card = 2 :=
      cycleGraph_degree_three_le (n := k) (v := f p)
    have heq_set : {f (p + 1), f (p - 1)} = (cycleGraph (k + 3)).neighborFinset (f p) :=
      Finset.eq_of_subset_of_card_le hpair_sub (by omega)
    have hmem : f q ∈ ({f (p + 1), f (p - 1)} : Finset (Fin (k + 3))) :=
      heq_set.symm ▸ (mem_neighborFinset (cycleGraph (k + 3)) (f p) (f q)).mpr hfpq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [cycleGraph_adj]
    rcases hmem with hq | hq
    · exact Or.inr (by rw [hinj hq, add_sub_cancel_left])
    · exact Or.inl (by rw [hinj hq, sub_sub_cancel])

/-- Forward evaluation of `cycleGraphAutOfAdj`. -/
@[simp]
theorem cycleGraphAutOfAdj_apply {k : ℕ} {f : Fin (k + 3) → Fin (k + 3)}
    (hinj : Function.Injective f)
    (hadj : ∀ p : Fin (k + 3), (cycleGraph (k + 3)).Adj (f p) (f (p + 1)))
    (p : Fin (k + 3)) :
    cycleGraphAutOfAdj hinj hadj p = f p := by
  rfl

/-- Canonical isomorphism `K_{2,2} ≃g C_4` matching the base cycle `(t', f', t, f)` (Remark,
`main-arXiv.tex:658`). -/
def bicliqueTwoTwoIsoCycleFour : completeBipartiteGraph (Fin 2) (Fin 2) ≃g cycleGraph 4 where
  toEquiv :=
    { toFun
        | .inl 0 => 0
        | .inr 0 => 1
        | .inl 1 => 2
        | .inr 1 => 3
      invFun
        | 0 => .inl 0
        | 1 => .inr 0
        | 2 => .inl 1
        | 3 => .inr 1
      left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  map_rel_iff' := by
    rintro (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      (rw [cycleGraph_adj, completeBipartiteGraph_adj]; decide)

/-- Independent permutations of the two parts induce an automorphism of `K_{p,q}`. -/
def completeBipartiteAut {p q : ℕ} (eL : Fin p ≃ Fin p) (eR : Fin q ≃ Fin q) :
    completeBipartiteGraph (Fin p) (Fin q) ≃g completeBipartiteGraph (Fin p) (Fin q) where
  toEquiv := Equiv.sumCongr eL eR
  map_rel_iff' := by rintro (a | a) (b | b) <;> simp [completeBipartiteGraph]

/-- Common-neighbor obstruction in `C_5`: if `u` and `v` share a common neighbor `w ∉ {λ}` and `λ`
has open neighborhood `{u, v}`, then `{λ}` cannot be a singleton witness set in any `C_5`-witness
structure (used in Lemma 1, `main-arXiv.tex:354-356`). -/
theorem not_singleton_c5_witness_of_commonNeighbor {V : Type*} {G : _root_.SimpleGraph V}
    {𝒲 : Fin 5 → Set V} (h𝒲 : IsWitnessStructure G (cycleGraph 5) 𝒲) {k : Fin 5}
    {lam u v w : V} (hsingle : 𝒲 k = {lam}) (hnb : ∀ z : V, G.Adj lam z → z = u ∨ z = v)
    (huw : G.Adj u w) (hvw : G.Adj v w) (hw : w ≠ lam) : False := by
  obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := h𝒲.exists_adj
    (show (cycleGraph 5).Adj k (k + 1) by fin_cases k <;> decide)
  obtain ⟨a₂, ha₂, b₂, hb₂, hab₂⟩ := h𝒲.exists_adj
    (show (cycleGraph 5).Adj k (k + 4) by fin_cases k <;> decide)
  rw [hsingle, Set.mem_singleton_iff] at ha₁ ha₂
  subst ha₁; subst ha₂
  obtain ⟨kw, hkw⟩ := h𝒲.exists_mem w
  have hkw_ne : kw ≠ k := fun heq ↦ hw (Set.mem_singleton_iff.mp (hsingle ▸ heq ▸ hkw))
  have h14 : k + 1 ≠ k + 4 := by fin_cases k <;> decide
  rcases hnb b₁ hab₁ with rfl | rfl <;> rcases hnb b₂ hab₂ with rfl | rfl
  · exact h14 (h𝒲.eq_of_mem hb₁ hb₂)
  · have h1 := h𝒲.eq_or_adj_of_adj hb₁ hkw huw
    have h2 := h𝒲.eq_or_adj_of_adj hb₂ hkw hvw
    revert hkw_ne h1 h2
    fin_cases k <;> fin_cases kw <;> decide
  · have h1 := h𝒲.eq_or_adj_of_adj hb₁ hkw hvw
    have h2 := h𝒲.eq_or_adj_of_adj hb₂ hkw huw
    revert hkw_ne h1 h2
    fin_cases k <;> fin_cases kw <;> decide
  · exact h14 (h𝒲.eq_of_mem hb₁ hb₂)

/-- Twin degree-two obstruction in `C_4`: if three distinct vertices `d 0, d 1, d 2` each have open
neighborhood `{u, v}`, then in every `C_4`-witness structure `u` and `v` lie in the same or
adjacent witness sets, and each `d p` lies in a big witness set (used in Lemma 5,
`main-arXiv.tex:515-518`). -/
theorem c4_witness_of_three_degree_two_twins {V : Type*} {G : _root_.SimpleGraph V}
    {𝒲 : Fin 4 → Set V} (h𝒲 : IsWitnessStructure G (cycleGraph 4) 𝒲) {u v : V}
    {d : Fin 3 → V} (hd_inj : Function.Injective d)
    (hdu : ∀ p : Fin 3, G.Adj (d p) u) (hdv : ∀ p : Fin 3, G.Adj (d p) v)
    (hnb : ∀ (p : Fin 3) (z : V), G.Adj (d p) z → z = u ∨ z = v) :
    (∀ {ku kv : Fin 4}, u ∈ 𝒲 ku → v ∈ 𝒲 kv → ku = kv ∨ (cycleGraph 4).Adj ku kv) ∧
      ∀ (p : Fin 3) {kd : Fin 4}, d p ∈ 𝒲 kd → IsBigWitnessSet (𝒲 kd) := by
  refine ⟨fun {ku kv} hu hv ↦ ?_, fun p {kd} hdp ↦ ?_⟩
  · by_contra hnot
    obtain ⟨k0, hk0⟩ := h𝒲.exists_mem (d 0)
    obtain ⟨k1, hk1⟩ := h𝒲.exists_mem (d 1)
    obtain ⟨k2, hk2⟩ := h𝒲.exists_mem (d 2)
    have hmem : ∀ (p : Fin 3) {kp : Fin 4}, d p ∈ 𝒲 kp → kp = ku + 1 ∨ kp = ku + 3 := by
      intro p kp hp
      have hpu := h𝒲.eq_or_adj_of_adj hp hu (hdu p)
      have hpv := h𝒲.eq_or_adj_of_adj hp hv (hdv p)
      revert hnot hpu hpv
      fin_cases ku <;> fin_cases kv <;> fin_cases kp <;> decide
    have hno_nb : ∀ (p q : Fin 3) {kp : Fin 4}, p ≠ q → d p ∈ 𝒲 kp → d q ∈ 𝒲 kp → False := by
      intro p q kp hpq hp hq
      obtain ⟨z, hz, hdz⟩ := h𝒲.exists_adj_mem_of_nontrivial hp ⟨d p, hp, d q, hq, hd_inj.ne hpq⟩
      have hkp := hmem p hp
      rcases hnb p z hdz with rfl | rfl
      · have heq := h𝒲.eq_of_mem hz hu
        revert hkp heq; fin_cases ku <;> fin_cases kp <;> decide
      · have heq := h𝒲.eq_of_mem hz hv
        revert hnot hkp heq; fin_cases ku <;> fin_cases kv <;> fin_cases kp <;> decide
    rcases hmem 0 hk0 with h0 | h0 <;> rcases hmem 1 hk1 with h1 | h1 <;>
      rcases hmem 2 hk2 with h2 | h2
    · exact hno_nb 0 1 (by decide) hk0 (h0.trans h1.symm ▸ hk1)
    · exact hno_nb 0 1 (by decide) hk0 (h0.trans h1.symm ▸ hk1)
    · exact hno_nb 0 2 (by decide) hk0 (h0.trans h2.symm ▸ hk2)
    · exact hno_nb 1 2 (by decide) hk1 (h1.trans h2.symm ▸ hk2)
    · exact hno_nb 1 2 (by decide) hk1 (h1.trans h2.symm ▸ hk2)
    · exact hno_nb 0 2 (by decide) hk0 (h0.trans h2.symm ▸ hk2)
    · exact hno_nb 0 1 (by decide) hk0 (h0.trans h1.symm ▸ hk1)
    · exact hno_nb 0 1 (by decide) hk0 (h0.trans h1.symm ▸ hk1)
  · rcases isSingletonWitnessSet_or_isBigWitnessSet h𝒲 kd with ⟨x, hx⟩ | hbig
    · exfalso
      have hdx : x = d p := (Set.mem_singleton_iff.mp (hx ▸ hdp)).symm
      rw [hdx] at hx
      obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := h𝒲.exists_adj
        (show (cycleGraph 4).Adj kd (kd + 1) by fin_cases kd <;> decide)
      obtain ⟨a₃, ha₃, b₃, hb₃, hab₃⟩ := h𝒲.exists_adj
        (show (cycleGraph 4).Adj kd (kd + 3) by fin_cases kd <;> decide)
      rw [hx, Set.mem_singleton_iff] at ha₁ ha₃
      subst ha₁; subst ha₃
      have h13 : kd + 1 ≠ kd + 3 := by fin_cases kd <;> decide
      have hsplit : (u ∈ 𝒲 (kd + 1) ∧ v ∈ 𝒲 (kd + 3)) ∨ (v ∈ 𝒲 (kd + 1) ∧ u ∈ 𝒲 (kd + 3)) := by
        rcases hnb p b₁ hab₁ with rfl | rfl <;> rcases hnb p b₃ hab₃ with rfl | rfl
        · exact (h13 (h𝒲.eq_of_mem hb₁ hb₃)).elim
        · exact Or.inl ⟨hb₁, hb₃⟩
        · exact Or.inr ⟨hb₁, hb₃⟩
        · exact (h13 (h𝒲.eq_of_mem hb₁ hb₃)).elim
      have hother_in_opp : ∀ q : Fin 3, q ≠ p → d q ∈ 𝒲 (kd + 2) := by
        intro q hqp
        obtain ⟨kq, hkq⟩ := h𝒲.exists_mem (d q)
        have hkne : kq ≠ kd := fun heq ↦
          hd_inj.ne hqp (Set.mem_singleton_iff.mp (hx ▸ heq ▸ hkq))
        rcases hsplit with ⟨hu1, hv3⟩ | ⟨hv1, hu3⟩
        · have h1 := h𝒲.eq_or_adj_of_adj hkq hu1 (hdu q)
          have h3 := h𝒲.eq_or_adj_of_adj hkq hv3 (hdv q)
          have heq : kq = kd + 2 := by
            revert hkne h1 h3; fin_cases kd <;> fin_cases kq <;> decide
          exact heq ▸ hkq
        · have h1 := h𝒲.eq_or_adj_of_adj hkq hv1 (hdv q)
          have h3 := h𝒲.eq_or_adj_of_adj hkq hu3 (hdu q)
          have heq : kq = kd + 2 := by
            revert hkne h1 h3; fin_cases kd <;> fin_cases kq <;> decide
          exact heq ▸ hkq
      let q₁ : Fin 3 := p + 1
      let q₂ : Fin 3 := p + 2
      have hq₁p : q₁ ≠ p := by fin_cases p <;> decide
      have hq₂p : q₂ ≠ p := by fin_cases p <;> decide
      have hq₁₂ : q₁ ≠ q₂ := by fin_cases p <;> decide
      have h₁ := hother_in_opp q₁ hq₁p
      have h₂ := hother_in_opp q₂ hq₂p
      obtain ⟨z, hz, hdz⟩ := h𝒲.exists_adj_mem_of_nontrivial h₁ ⟨d q₁, h₁, d q₂, h₂, hd_inj.ne hq₁₂⟩
      have h21 : kd + 2 ≠ kd + 1 := by fin_cases kd <;> decide
      have h23 : kd + 2 ≠ kd + 3 := by fin_cases kd <;> decide
      rcases hsplit with ⟨hu1, hv3⟩ | ⟨hv1, hu3⟩ <;> rcases hnb q₁ z hdz with rfl | rfl
      · exact h21 (h𝒲.eq_of_mem hz hu1)
      · exact h23 (h𝒲.eq_of_mem hz hv3)
      · exact h23 (h𝒲.eq_of_mem hz hu3)
      · exact h21 (h𝒲.eq_of_mem hz hv1)
    · exact hbig

end Papers.arxiv_2206_07358
