module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta-Wei Tu, "Subquadratic Weighted Matroid
   Intersection Under Rank Oracles", arXiv:2212.00508, https://arxiv.org/abs/2212.00508.
   Original paper copyright (c) 2022 Ta-Wei Tu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00508.Defs
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.Matroid.Rank

/-!
# Matroid Exchange Lemmas and Path Existence in the Weighted Exchange Graph

This module proves the matroid-theoretic lemmas from Appendix A.2 and Section 3.2 of Ta-Wei Tu,
*Subquadratic Weighted Matroid Intersection Under Rank Oracles* (`arXiv:2212.00508`):

## Main results

* `lemma_has_path_unweighted` (`lemma:has_path_unweighted`, `main.tex:957`): the unweighted
  exchange digraph `\tilde{G}_S` admits an `st`-path whenever `|S| < r`.
* `claim_still_edge` (`claim:still_edge`, `main.tex:967`): exchange edges persist when enlarging
  `S ⊆ S' ∈ I`.
* `claim_extend` (`claim:extend`, `main.tex:985`): extending an independent element `x ∉ S'` into
  a basis `S' ⊇ S` finds a replacement in `S' \ S`.
* `lemma_has_path` (`lemma:has_path`, `main.tex:526`): the weighted exchange multi-graph
  `G_{w^ε, S}` admits an `st`-path whenever `S₁ ≠ S₂` and `M₁, M₂` share a common basis.
* `lemma_can_augment` (`lemma:can_augment`, `main.tex:1040`): chordless exchange sequences preserve
  independence (Price [2015], Proposition 2.4.1).
* `lemma_new_edges` (`lemma:new_edges`, `main.tex:1057`): repaired characterization of new exchange
  edges after chordless augmentation (adding the symmetric `a k = x` disjunct when
  `x ∈ {a₁, ..., a_p}`; see `lemma_new_edges_literal_counterexample`).
* `lemma_new_edges_literal_counterexample`: concrete disproof on the uniform rank-1 matroid
  `U_{1, 3}` showing that the literal wording of `main.tex:1057-1069` fails when `x = a₁`.
-/

public section

open Cslib.Algorithms.Lean.Matroid

namespace Papers.arxiv_2212_00508

section UnweightedAndPathExistence

variable {α : Type*} [DecidableEq α]

/-- **Lemma A.2 (`lemma:has_path_unweighted`, `main.tex:957`)**: if `S ⊆ V` is a common
independent set of `(M₁, M₂)` with `|S| < |S₀|` for some common independent set `S₀ ⊆ V`
(in particular `|S| < r`), then the unweighted exchange digraph `\tilde{G}_S` admits an
`X₁(S)`-to-`X₂(S)` augmenting walk. -/
theorem lemma_has_path_unweighted {M₁ M₂ : Matroid α} {V S S₀ : Finset α}
    (hSV : S ⊆ V) (hS : IsCommonIndep M₁ M₂ S)
    (hS₀V : S₀ ⊆ V) (hS₀ : IsCommonIndep M₁ M₂ S₀)
    (hlt : S.card < S₀.card) :
    ∃ p : List α, IsExchAugWalk M₁ M₂ V S p := by
  by_contra hno
  obtain ⟨U, -, heq⟩ := exists_separator_of_not_exists_exchAugWalk hSV hS hno
  have hle := hS₀.card_le_eRk_add_eRk hS₀V U
  rw [← heq] at hle
  have hcard : S₀.card ≤ S.card := Nat.cast_le.mp hle
  omega

/-- Helper: `insert y (S.erase x)` coerced to `Set α` equals `insert y ↑S \ {x}` when `x ∈ S`
and `y ∉ S`. -/
private theorem coe_insert_erase_eq {S : Finset α} {x y : α} (hx : x ∈ S) (hy : y ∉ S) :
    ((insert y (S.erase x) : Finset α) : Set α) = insert y (S : Set α) \ {x} := by
  ext z
  simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe,
    Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨hzS, hne⟩)
    · exact ⟨.inl rfl, fun h ↦ hy (h ▸ hx)⟩
    · exact ⟨.inr hzS, hne⟩
  · rintro ⟨rfl | hzS, hne⟩
    · exact .inl rfl
    · exact .inr ⟨hzS, hne⟩

/-- **Claim (`claim:still_edge`, `main.tex:967`)**: if `S ⊆ S' ∈ I`, `x ∈ S`, `y ∉ S'`,
`(S \ {x}) ∪ {y} ∈ I`, and `S ∪ {y} ∉ I`, then `(S' \ {x}) ∪ {y} ∈ I`. -/
theorem claim_still_edge {M : Matroid α} {S S' : Finset α} {x y : α}
    (hS' : M.Indep (S' : Set α)) (hSS' : S ⊆ S') (hx : x ∈ S) (hy : y ∉ S')
    (hex : M.Indep ((insert y (S.erase x) : Finset α) : Set α))
    (hdep : ¬ M.Indep ((insert y S : Finset α) : Set α)) :
    M.Indep ((insert y (S'.erase x) : Finset α) : Set α) := by
  have hS : M.Indep (S : Set α) := hS'.subset (Finset.coe_subset.mpr hSS')
  have hyE : y ∈ M.E := hex.subset_ground (by simp)
  have hyS : y ∉ S := fun h ↦ hy (hSS' h)
  have hyclS : y ∈ M.closure (S : Set α) := by
    rw [hS.mem_closure_iff']
    exact ⟨hyE, fun hi ↦ (hdep (by simpa [Finset.coe_insert] using hi)).elim⟩
  have hyclS' : y ∈ M.closure (S' : Set α) :=
    M.closure_subset_closure (Finset.coe_subset.mpr hSS') hyclS
  have hC_sub : M.fundCircuit y (S' : Set α) ⊆ M.fundCircuit y (S : Set α) := by
    rw [Matroid.fundCircuit_eq_sInter hyclS', Matroid.fundCircuit_eq_sInter hyclS]
    refine Set.insert_subset_insert ?_
    intro z hz J hJ
    exact hz J ⟨hJ.1.trans (Finset.coe_subset.mpr hSS'), hJ.2⟩
  have hC_eq : M.fundCircuit y (S' : Set α) = M.fundCircuit y (S : Set α) :=
    (hS'.fundCircuit_isCircuit hyclS' hy).eq_of_subset_isCircuit
      (hS.fundCircuit_isCircuit hyclS hyS) hC_sub
  have hxC : x ∈ M.fundCircuit y (S : Set α) := by
    rw [hS.mem_fundCircuit_iff hyclS hyS, ← coe_insert_erase_eq hx hyS]
    exact hex
  rw [← hC_eq, hS'.mem_fundCircuit_iff hyclS' hy, ← coe_insert_erase_eq (hSS' hx) hy] at hxC
  exact hxC

/-- **Claim (`claim:extend`, `main.tex:985`, generalized without requiring `S ⊆ S'`)**:
if `S'` is a basis of `M`, `x ∈ M.E \ S'`, and `S ∪ {x} ∈ I`, then there exists `y ∈ S' \ S`
such that `(S' \ {y}) ∪ {x} ∈ I`. -/
theorem claim_extend {M : Matroid α} {S S' : Finset α} {x : α}
    (hS' : M.IsBase (S' : Set α))
    (hxE : x ∈ M.E) (hxS' : x ∉ S')
    (hind : M.Indep ((insert x S : Finset α) : Set α)) :
    ∃ y ∈ S' \ S, M.Indep ((insert x (S'.erase y) : Finset α) : Set α) := by
  have hxcl : x ∈ M.closure (S' : Set α) := by
    rw [hS'.closure_eq]
    exact hxE
  have hC : M.IsCircuit (M.fundCircuit x (S' : Set α)) :=
    hS'.indep.fundCircuit_isCircuit hxcl hxS'
  have hnot_sub : ¬ M.fundCircuit x (S' : Set α) ⊆ ((insert x S : Finset α) : Set α) := fun hsub ↦
    hC.not_indep (hind.subset hsub)
  obtain ⟨y, hyC, hy_not⟩ := Set.not_subset.mp hnot_sub
  have hy_in : y ∈ insert x (S' : Set α) := M.fundCircuit_subset_insert x (S' : Set α) hyC
  have hyx : y ≠ x := fun h ↦ hy_not (by simp [h])
  have hyS' : y ∈ S' := by
    rcases Set.mem_insert_iff.mp hy_in with rfl | hmem
    · exact absurd rfl hyx
    · exact Finset.mem_coe.mp hmem
  have hyS : y ∉ S := fun h ↦ hy_not (by simp [h])
  refine ⟨y, Finset.mem_sdiff.mpr ⟨hyS', hyS⟩, ?_⟩
  rw [hS'.indep.mem_fundCircuit_iff hxcl hxS', ← coe_insert_erase_eq hyS' hxS'] at hyC
  exact hyC

/-- Helper: given a list `L` of vertices in `V` whose first element lies in `S₁ \ S₂`, whose last
element lies in `S₂ \ S₁`, and such that every consecutive pair `(L[m], L[m+1])` with `L[m]`,
`L[m+1]` avoiding `(S₁ \ S₂) ∪ (S₂ \ S₁)` appropriately is an edge of `G_{w^ε, S}`, we can slice
from the last `S₁ \ S₂` vertex to the first `S₂ \ S₁` vertex after it to obtain an `st`-path. -/
private theorem exists_stPath_of_vertex_chain {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    (L : List α) (hne : L ≠ [])
    (hmemV : ∀ v ∈ L, v ∈ V)
    (hhead : L.head hne ∈ S₁ \ S₂)
    (hlast : L.getLast hne ∈ S₂ \ S₁)
    (hstep : ∀ m (hm : m + 1 < L.length),
      (L[m + 1] ∉ S₁ \ S₂) → (L[m] ∉ S₂ \ S₁) →
      ∃ k : ExchEdgeKind, IsExchEdge M₁ M₂ V S₁ S₂ ⟨L[m], L[m + 1], k⟩) :
    ∃ v₀ es, IsSTPath M₁ M₂ V S₁ S₂ v₀ es := by
  -- Induct on `L.length` so we can cleanly peel prefixes/suffixes until `L` has no interior
  -- vertices in `(S₁ \ S₂) ∪ (S₂ \ S₁)`.
  suffices ∀ n (L : List α) (hne : L ≠ []), L.length ≤ n →
      (∀ v ∈ L, v ∈ V) → L.head hne ∈ S₁ \ S₂ → L.getLast hne ∈ S₂ \ S₁ →
      (∀ m (hm : m + 1 < L.length), L[m + 1] ∉ S₁ \ S₂ → L[m] ∉ S₂ \ S₁ →
        ∃ k : ExchEdgeKind, IsExchEdge M₁ M₂ V S₁ S₂ ⟨L[m], L[m + 1], k⟩) →
      ∃ v₀ es, IsSTPath M₁ M₂ V S₁ S₂ v₀ es from
    this L.length L hne le_rfl hmemV hhead hlast hstep
  intro n
  induction n with
  | zero =>
    intro L hne hlen
    have := List.length_pos_of_ne_nil hne
    omega
  | succ n ih =>
    intro L hne hlen hmemV hhead hlast hstep
    by_cases hmid₁ : ∃ i, ∃ (hi : 0 < i ∧ i < L.length), L[i]'(hi.2) ∈ S₁ \ S₂
    · -- Drop everything before `i`: shorter list starting at `L[i] ∈ S₁ \ S₂`.
      obtain ⟨i, ⟨hi0, hilt⟩, hiS⟩ := hmid₁
      have hdrop_ne : L.drop i ≠ [] := by rw [Ne, List.drop_eq_nil_iff]; omega
      refine ih (L.drop i) hdrop_ne (by rw [List.length_drop]; omega)
        (fun v hv ↦ hmemV v (List.mem_of_mem_drop hv))
        (by rwa [List.head_drop]) (by rwa [List.getLast_drop]) ?_
      intro m hm h1 h2
      have hm' : i + m + 1 < L.length := by rw [List.length_drop] at hm; omega
      have hget1 : (L.drop i)[m + 1]'hm = L[i + m + 1]'hm' := by
        simp [List.getElem_drop, Nat.add_assoc]
      have hget0 : (L.drop i)[m]'(by omega) = L[i + m]'(by omega) := by
        simp [List.getElem_drop]
      rw [hget1] at h1 ⊢
      rw [hget0] at h2 ⊢
      exact hstep (i + m) hm' h1 h2
    · by_cases hmid₂ : ∃ j, ∃ (hj : j + 1 < L.length), L[j]'(by omega) ∈ S₂ \ S₁
      · -- Take prefix up to `j`: shorter list ending at `L[j] ∈ S₂ \ S₁`.
        obtain ⟨j, hjlt, hjS⟩ := hmid₂
        have htake_ne : L.take (j + 1) ≠ [] :=
          List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
        refine ih (L.take (j + 1)) htake_ne
          (by rw [List.length_take]; omega)
          (fun v hv ↦ hmemV v (List.mem_of_mem_take hv))
          (by rwa [List.head_take])
          (by
            rw [List.getLast_eq_getElem]
            have hlen_t : (L.take (j + 1)).length = j + 1 := by
              rw [List.length_take]; omega
            simpa [List.getElem_take, hlen_t] using hjS) ?_
        intro m hm h1 h2
        rw [List.length_take] at hm
        have hm' : m + 1 < L.length := by omega
        have hget1 : (L.take (j + 1))[m + 1]'(by rw [List.length_take]; omega) = L[m + 1]'hm' := by
          simp [List.getElem_take]
        have hget0 : (L.take (j + 1))[m]'(by rw [List.length_take]; omega) = L[m]'(by omega) := by
          simp [List.getElem_take]
        rw [hget1] at h1 ⊢
        rw [hget0] at h2 ⊢
        exact hstep m hm' h1 h2
      · -- Every consecutive step now satisfies both avoidance conditions!
        have hall : ∀ m (hm : m + 1 < L.length),
            ∃ k : ExchEdgeKind, IsExchEdge M₁ M₂ V S₁ S₂ ⟨L[m], L[m + 1], k⟩ := by
          intro m hm
          refine hstep m hm ?_ ?_
          · intro hmem
            exact hmid₁ ⟨m + 1, ⟨by omega, hm⟩, hmem⟩
          · intro hmem
            exact hmid₂ ⟨m, hm, hmem⟩
        -- Build the walk inductively along `L`.
        have hbuild : ∀ (M : List α) (hMne : M ≠ []),
            (∀ v ∈ M, v ∈ V) →
            (∀ m (hm : m + 1 < M.length),
              ∃ k : ExchEdgeKind, IsExchEdge M₁ M₂ V S₁ S₂ ⟨M[m], M[m + 1], k⟩) →
            ∃ es : List (ExchEdge α),
              IsValidWalk M₁ M₂ V S₁ S₂ (M.head hMne) es ∧
              walkEnd (M.head hMne) es = M.getLast hMne := by
          intro M
          induction M with
          | nil => intro h; exact absurd rfl h
          | cons a rest ihM =>
            cases rest with
            | nil =>
              intro _ hV _
              exact ⟨[], isValidWalk_nil_iff.mpr (hV a List.mem_cons_self), walkEnd_nil _⟩
            | cons b rest' =>
              intro _ hV hed
              obtain ⟨k, hk⟩ := hed 0 (by simp)
              obtain ⟨es, hvalid, hend⟩ := ihM (List.cons_ne_nil b rest')
                (fun v hv ↦ hV v (List.mem_cons_of_mem a hv))
                (fun m hm ↦ hed (m + 1) (by simpa using Nat.succ_lt_succ hm))
              refine ⟨⟨a, b, k⟩ :: es, ?_, ?_⟩
              · exact isValidWalk_cons_iff.mpr ⟨hV a List.mem_cons_self, rfl, hk, hvalid⟩
              · rw [walkEnd_cons]
                simpa using hend
        obtain ⟨es, hvalid, hend⟩ := hbuild L hne hmemV hall
        exact ⟨L.head hne, es, isSTPath_iff.mpr ⟨hhead, hvalid, hend.symm ▸ hlast⟩⟩

/-- **Lemma 3.2 (`lemma:has_path`, `main.tex:526`)**: if `M₁` and `M₂` on `V` share a common basis
`S₀`, and `S₁, S₂` are distinct bases of `M₁, M₂` respectively, then the exchange multi-graph
`G_{w^ε, S}` admits an `st`-path. -/
theorem lemma_has_path {M₁ M₂ : Matroid α} {V S₁ S₂ S₀ : Finset α}
    (hV₁ : M₁.E = (V : Set α)) (hV₂ : M₂.E = (V : Set α))
    (hS₁ : M₁.IsBase (S₁ : Set α)) (hS₂ : M₂.IsBase (S₂ : Set α))
    (hS₀₁ : M₁.IsBase (S₀ : Set α)) (hS₀₂ : M₂.IsBase (S₀ : Set α))
    (hne : S₁ ≠ S₂) :
    ∃ v₀ es, IsSTPath M₁ M₂ V S₁ S₂ v₀ es := by
  have hS₁V : S₁ ⊆ V := by
    rw [← Finset.coe_subset, ← hV₁]; exact hS₁.subset_ground
  have hS₂V : S₂ ⊆ V := by
    rw [← Finset.coe_subset, ← hV₂]; exact hS₂.subset_ground
  have hS₀V : S₀ ⊆ V := by
    rw [← Finset.coe_subset, ← hV₁]; exact hS₀₁.subset_ground
  set I : Finset α := S₁ ∩ S₂
  have hIV : I ⊆ V := Finset.inter_subset_left.trans hS₁V
  have hI : IsCommonIndep M₁ M₂ I :=
    ⟨hS₁.indep.subset (Finset.coe_subset.mpr Finset.inter_subset_left),
     hS₂.indep.subset (Finset.coe_subset.mpr Finset.inter_subset_right)⟩
  have hcard_eq : S₁.card = S₂.card :=
    (isBase_card_eq hS₁ hS₀₁).trans (isBase_card_eq hS₀₂ hS₂)
  have hI_lt : I.card < S₀.card := by
    have hle : I.card ≤ S₁.card := Finset.card_le_card Finset.inter_subset_left
    have hne_card : I.card ≠ S₁.card := by
      intro heq
      have h1 : I = S₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left heq.ge
      have h2 : I = S₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by omega)
      exact hne (h1.symm.trans h2)
    have hr := isBase_card_eq hS₁ hS₀₁
    omega
  obtain ⟨p, hshort⟩ := exists_isShortestExchAugWalk
    (lemma_has_path_unweighted hIV hI hS₀V ⟨hS₀₁.indep, hS₀₂.indep⟩ hI_lt)
  obtain ⟨⟨hpne, hsrc, hsnk, hpV, hchain⟩, hmin⟩ := hshort
  -- Minimality of `p`: no vertex at index `> 0` outside `I` is a source, and no vertex at
  -- index `< len - 1` outside `I` is a sink.
  have hno_src : ∀ i (hi : i < p.length), 0 < i → p[i]'hi ∉ I →
      ¬ M₁.Indep ((insert (p[i]'hi) I : Finset α) : Set α) := by
    intro i hi hi0 hnotI hind
    have hdrop_ne : p.drop i ≠ [] := by rw [Ne, List.drop_eq_nil_iff]; omega
    have haug : IsExchAugWalk M₁ M₂ V I (p.drop i) := by
      refine ⟨hdrop_ne, ?_, ?_, fun z hz ↦ hpV z (List.mem_of_mem_drop hz), hchain.drop i⟩
      · rw [List.head_drop]
        exact ⟨Finset.mem_sdiff.mpr ⟨hpV _ (List.getElem_mem hi), hnotI⟩, hind⟩
      · rwa [List.getLast_drop]
    have hlen := hmin _ haug
    rw [List.length_drop] at hlen
    omega
  have hno_snk : ∀ i (hi : i < p.length), i + 1 < p.length → p[i]'hi ∉ I →
      ¬ M₂.Indep ((insert (p[i]'hi) I : Finset α) : Set α) := by
    intro i hi hilt hnotI hind
    have htake_ne : p.take (i + 1) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
    have haug : IsExchAugWalk M₁ M₂ V I (p.take (i + 1)) := by
      refine ⟨htake_ne, ?_, ?_, fun z hz ↦ hpV z (List.mem_of_mem_take hz), hchain.take (i + 1)⟩
      · rwa [List.head_take]
      · rw [List.getLast_eq_getElem]
        have hlt_len : (p.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
        have hlast_eq : (p.take (i + 1))[(p.take (i + 1)).length - 1]'(by omega) = p[i]'hi := by
          simp [List.getElem_take, hlt_len]
        rw [hlast_eq]
        exact ⟨Finset.mem_sdiff.mpr ⟨hpV _ (List.getElem_mem hi), hnotI⟩, hind⟩
    have hlen := hmin _ haug
    rw [List.length_take] at hlen
    omega
  -- Every consecutive pair `(p[m], p[m+1])` with `p[m+1] ∉ S₁ \ S₂` and `p[m] ∉ S₂ \ S₁`
  -- is already an edge of `G_{w^ε, S}` by `claim_still_edge`!
  have hp_edge : ∀ m (hm : m + 1 < p.length),
      p[m + 1]'hm ∉ S₁ \ S₂ → p[m]'(by omega) ∉ S₂ \ S₁ →
      ∃ k : ExchEdgeKind, IsExchEdge M₁ M₂ V S₁ S₂ ⟨p[m]'(by omega), p[m + 1]'hm, k⟩ := by
    intro m hm h1 h2
    have harc := List.IsChain.getElem hchain m hm
    rcases harc with ⟨huI, hvVI, hind₁⟩ | ⟨huVI, hvI, hind₂⟩
    · -- `E₁`-arc: `p[m] ∈ I ⊆ S₁`, `p[m+1] ∈ V \ I`, `insert p[m+1] (I.erase p[m]) ∈ I₁`.
      have hv_not_I : p[m + 1] ∉ I := (Finset.mem_sdiff.mp hvVI).2
      have hv_not_S₁ : p[m + 1] ∉ S₁ := by
        intro hvS₁
        by_cases hvS₂ : p[m + 1] ∈ S₂
        · exact hv_not_I (Finset.mem_inter.mpr ⟨hvS₁, hvS₂⟩)
        · exact h1 (Finset.mem_sdiff.mpr ⟨hvS₁, hvS₂⟩)
      have hdep := hno_src (m + 1) hm (by omega) hv_not_I
      refine ⟨.e1, isExchEdge_e1_iff.mpr ⟨(Finset.mem_inter.mp huI).1,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hvVI).1, hv_not_S₁⟩, ?_⟩⟩
      exact claim_still_edge hS₁.indep Finset.inter_subset_left huI hv_not_S₁ hind₁ hdep
    · -- `E₂`-arc: `p[m] ∈ V \ I`, `p[m+1] ∈ I ⊆ S₂`, `insert p[m] (I.erase p[m+1]) ∈ I₂`.
      have hu_not_I : p[m] ∉ I := (Finset.mem_sdiff.mp huVI).2
      have hu_not_S₂ : p[m] ∉ S₂ := by
        intro huS₂
        by_cases huS₁ : p[m] ∈ S₁
        · exact hu_not_I (Finset.mem_inter.mpr ⟨huS₁, huS₂⟩)
        · exact h2 (Finset.mem_sdiff.mpr ⟨huS₂, huS₁⟩)
      have hdep := hno_snk m (by omega) hm hu_not_I
      refine ⟨.e2, isExchEdge_e2_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp huVI).1,
        hu_not_S₂⟩, (Finset.mem_inter.mp hvI).2, ?_⟩⟩
      exact claim_still_edge hS₂.indep Finset.inter_subset_right hvI hu_not_S₂ hind₂ hdep
  -- Optionally prepend `v₀ ∈ S₁ \ S₂` if `p.head ∉ S₁ \ S₂`.
  have hpre : ∃ L₁ : List α, ∃ hne₁ : L₁ ≠ [],
      (∀ v ∈ L₁, v ∈ V) ∧ L₁.head hne₁ ∈ S₁ \ S₂ ∧ L₁.getLast hne₁ = p.getLast hpne ∧
      (∀ m (hm : m + 1 < L₁.length), L₁[m + 1] ∉ S₁ \ S₂ → L₁[m] ∉ S₂ \ S₁ →
        ∃ k : ExchEdgeKind, IsExchEdge M₁ M₂ V S₁ S₂ ⟨L₁[m], L₁[m + 1], k⟩) := by
    by_cases h0 : p.head hpne ∈ S₁ \ S₂
    · exact ⟨p, hpne, hpV, h0, rfl, hp_edge⟩
    · have h0_not_I : p.head hpne ∉ I := (Finset.mem_sdiff.mp hsrc.1).2
      have h0_not_S₁ : p.head hpne ∉ S₁ := by
        intro hmem
        by_cases h2 : p.head hpne ∈ S₂
        · exact h0_not_I (Finset.mem_inter.mpr ⟨hmem, h2⟩)
        · exact h0 (Finset.mem_sdiff.mpr ⟨hmem, h2⟩)
      have h0E : p.head hpne ∈ M₁.E := by
        rw [hV₁]; exact Finset.mem_coe.mpr (Finset.mem_sdiff.mp hsrc.1).1
      obtain ⟨v₀, hv₀_diff, hv₀_ex⟩ := claim_extend hS₁ h0E h0_not_S₁ hsrc.2
      have hv₀_S₁S₂ : v₀ ∈ S₁ \ S₂ := by
        obtain ⟨hv₀S₁, hv₀I⟩ := Finset.mem_sdiff.mp hv₀_diff
        exact Finset.mem_sdiff.mpr ⟨hv₀S₁, fun h ↦ hv₀I (Finset.mem_inter.mpr ⟨hv₀S₁, h⟩)⟩
      refine ⟨v₀ :: p, List.cons_ne_nil v₀ p, ?_, hv₀_S₁S₂, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hvp
        · exact hS₁V (Finset.mem_sdiff.mp hv₀_S₁S₂).1
        · exact hpV v hvp
      · exact List.getLast_cons hpne
      · intro m hm h1 h2
        cases m with
        | zero =>
          refine ⟨.e1, isExchEdge_e1_iff.mpr ⟨(Finset.mem_sdiff.mp hv₀_S₁S₂).1, ?_, ?_⟩⟩
          · simp only [List.getElem_cons_succ, ← List.head_eq_getElem hpne]
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hsrc.1).1, h0_not_S₁⟩
          · simpa [← List.head_eq_getElem hpne] using hv₀_ex
        | succ m =>
          exact hp_edge m (Nat.lt_of_succ_lt_succ hm) h1 h2
  obtain ⟨L₁, hne₁, hV_L₁, hhead₁, hlast₁, hstep₁⟩ := hpre
  -- Optionally append `v_last ∈ S₂ \ S₁` if `p.getLast ∉ S₂ \ S₁`.
  by_cases hlast_in : p.getLast hpne ∈ S₂ \ S₁
  · exact exists_stPath_of_vertex_chain L₁ hne₁ hV_L₁ hhead₁ (hlast₁.symm ▸ hlast_in) hstep₁
  · have hk_not_I : p.getLast hpne ∉ I := (Finset.mem_sdiff.mp hsnk.1).2
    have hk_not_S₂ : p.getLast hpne ∉ S₂ := by
      intro hmem
      by_cases h1 : p.getLast hpne ∈ S₁
      · exact hk_not_I (Finset.mem_inter.mpr ⟨h1, hmem⟩)
      · exact hlast_in (Finset.mem_sdiff.mpr ⟨hmem, h1⟩)
    have hkE : p.getLast hpne ∈ M₂.E := by
      rw [hV₂]; exact Finset.mem_coe.mpr (Finset.mem_sdiff.mp hsnk.1).1
    obtain ⟨v_last, hv_diff, hv_ex⟩ := claim_extend hS₂ hkE hk_not_S₂ hsnk.2
    have hv_S₂S₁ : v_last ∈ S₂ \ S₁ := by
      obtain ⟨hvS₂, hvI⟩ := Finset.mem_sdiff.mp hv_diff
      exact Finset.mem_sdiff.mpr ⟨hvS₂, fun h ↦ hvI (Finset.mem_inter.mpr ⟨h, hvS₂⟩)⟩
    have hL₂_ne : L₁ ++ [v_last] ≠ [] := List.append_ne_nil_of_left_ne_nil hne₁ _
    refine exists_stPath_of_vertex_chain (L₁ ++ [v_last]) hL₂_ne ?_ ?_ ?_ ?_
    · intro v hv
      rcases List.mem_append.mp hv with h1 | h2
      · exact hV_L₁ v h1
      · rw [List.mem_singleton.mp h2]
        exact hS₂V (Finset.mem_sdiff.mp hv_S₂S₁).1
    · rwa [List.head_append_of_ne_nil hne₁]
    · simpa using hv_S₂S₁
    · intro m hm h1 h2
      rw [List.length_append, List.length_singleton] at hm
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt | heq
      · have hget1 : (L₁ ++ [v_last])[m + 1]'(by rw [List.length_append]; omega) = L₁[m + 1]'hlt :=
          List.getElem_append_left hlt
        have hget0 : (L₁ ++ [v_last])[m]'(by rw [List.length_append]; omega) =
            L₁[m]'(by omega) := List.getElem_append_left (by omega)
        rw [hget1] at h1 ⊢
        rw [hget0] at h2 ⊢
        exact hstep₁ m hlt h1 h2
      · have hm_eq : m = L₁.length - 1 := by omega
        have hget0 : (L₁ ++ [v_last])[m]'(by rw [List.length_append]; omega) = p.getLast hpne := by
          rw [List.getElem_append_left (by omega), ← hlast₁, List.getLast_eq_getElem]
          congr 1
        have hget1 : (L₁ ++ [v_last])[m + 1]'(by rw [List.length_append]; omega) = v_last := by
          rw [List.getElem_append_right (by omega)]
          simp [heq]
        rw [hget0, hget1]
        exact ⟨.e2, isExchEdge_e2_iff.mpr ⟨Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp hsnk.1).1, hk_not_S₂⟩, (Finset.mem_sdiff.mp hv_S₂S₁).1, hv_ex⟩⟩

end UnweightedAndPathExistence

/-! ### Chordless exchange augmentation (Appendix A.2, Lemmas A.5 & A.6) -/

section ChordlessAugmentation

variable {α : Type*} [DecidableEq α]

/-- Helper: injectivity of `a` and `b` follows automatically from the diagonal and triangular
conditions of Lemma A.5 (`lemma:can_augment`). -/
theorem chordless_injective {M : Matroid α} {S : Finset α} {p : ℕ}
    {a b : Fin p → α}
    (hdiag : ∀ i, M.Indep ((insert (a i) (S.erase (b i)) : Finset α) : Set α))
    (hno : ∀ j i : Fin p, j < i →
      ¬ M.Indep ((insert (a i) (S.erase (b j)) : Finset α) : Set α)) :
    Function.Injective a ∧ Function.Injective b := by
  constructor
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno i j hlt (hij ▸ hdiag i)
    · exact hno j i hgt (hij.symm ▸ hdiag j)
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno i j hlt (hij ▸ hdiag j)
    · exact hno j i hgt (hij.symm ▸ hdiag i)

/-- Cardinality of `(S \ image b) ∪ image a` equals `S.card` when `b` is injective into `S` and
`a` is injective outside `S`. -/
theorem card_chordless_aug {S : Finset α} {p : ℕ} {a b : Fin p → α}
    (ha_not : ∀ i, a i ∉ S) (hb_mem : ∀ i, b i ∈ S)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b) :
    ((S \ Finset.univ.image b) ∪ Finset.univ.image a).card = S.card := by
  have hB_sub : Finset.univ.image b ⊆ S := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hb_mem i
  have hdisj : Disjoint (S \ Finset.univ.image b) (Finset.univ.image a) := by
    rw [Finset.disjoint_right]
    intro z hz hmem
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact ha_not i (Finset.mem_sdiff.mp hmem).1
  have hA_card : (Finset.univ.image a).card = p := by
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_fin]
  have hB_card : (Finset.univ.image b).card = p := by
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_fin]
  have hp_le : p ≤ S.card := hB_card ▸ Finset.card_le_card hB_sub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hB_sub, hA_card, hB_card]
  omega

/-- **Lemma (`lemma:can_augment`, `main.tex:1040`, Price [2015] Proposition 2.4.1)**: if `S ∈ I`,
`(a₁, ..., a_p) ⊆ V \ S`, `(b₁, ..., b_p) ⊆ S` satisfy
(1) `(S \ {b_i}) ∪ {a_i} ∈ I` for all `i`, and
(2) `(S \ {b_j}) ∪ {a_i} ∉ I` for all `j < i`,
then `(S \ {b₁, ..., b_p}) ∪ {a₁, ..., a_p} ∈ I`. -/
theorem lemma_can_augment {M : Matroid α} {S : Finset α} {p : ℕ}
    (hS : M.Indep (S : Set α))
    {a b : Fin p → α}
    (ha_not : ∀ i, a i ∉ S) (hb_mem : ∀ i, b i ∈ S)
    (hdiag : ∀ i, M.Indep ((insert (a i) (S.erase (b i)) : Finset α) : Set α))
    (hno : ∀ j i : Fin p, j < i →
      ¬ M.Indep ((insert (a i) (S.erase (b j)) : Finset α) : Set α)) :
    M.Indep ((((S \ Finset.univ.image b) ∪ Finset.univ.image a : Finset α)) : Set α) := by
  obtain ⟨ha_inj, hb_inj⟩ := chordless_injective hdiag hno
  cases p with
  | zero =>
    simpa using hS
  | succ m =>
    by_cases h0 : M.Indep ((insert (a 0) S : Finset α) : Set α)
    · -- `S ∪ {a 0} ∈ I`: apply `Cslib`'s `indep_exchange_chain` to indices `1, ..., m` and drop
      -- `b 0` by downward closure!
      let x : Fin m → α := fun i ↦ b i.succ
      let y : Fin m → α := fun i ↦ a i.succ
      have hx_mem : ∀ i, x i ∈ S := fun i ↦ hb_mem i.succ
      have hx_inj : Function.Injective x := fun i j hij ↦
        Fin.succ_injective m (hb_inj hij)
      have hy_not : ∀ i, y i ∉ insert (a 0) S := fun i hm ↦ by
        rcases Finset.mem_insert.mp hm with heq | hmemS
        · exact Fin.succ_ne_zero i (ha_inj heq)
        · exact ha_not i.succ hmemS
      have hy_inj : Function.Injective y := fun i j hij ↦
        Fin.succ_injective m (ha_inj hij)
      have hy_dep : ∀ i, ¬ M.Indep ((insert (y i) S : Finset α) : Set α) := fun i hind ↦
        hno 0 i.succ (Fin.succ_pos i)
          (hind.subset (Finset.coe_subset.mpr
            (Finset.insert_subset_insert _ (Finset.erase_subset _ _))))
      have hdiag' : ∀ i, M.Indep ((insert (y i) (S.erase (x i)) : Finset α) : Set α) :=
        fun i ↦ hdiag i.succ
      have hno' : ∀ i j : Fin m, i < j →
          ¬ M.Indep ((insert (y j) (S.erase (x i)) : Finset α) : Set α) := fun i j hij ↦
        hno i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
      have hind_big := indep_exchange_chain h0 hx_mem hx_inj hy_not hy_inj hy_dep hdiag' hno'
      refine hind_big.subset (Finset.coe_subset.mpr ?_)
      intro z hz
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert] at hz ⊢
      rcases hz with ⟨hzS, hzB⟩ | ⟨i, rfl⟩
      · refine .inl ⟨.inr hzS, fun ⟨j, hj⟩ ↦ hzB ⟨j.succ, hj⟩⟩
      · refine Fin.cases ?_ (fun j ↦ .inr ⟨j, rfl⟩) i
        exact .inl ⟨.inl rfl, fun ⟨j, hj⟩ ↦ ha_not 0 (hj ▸ hb_mem j.succ)⟩
    · -- Every `a i` satisfies `¬ M.Indep (insert (a i) S)`!
      have ha_dep : ∀ i : Fin (m + 1), ¬ M.Indep ((insert (a i) S : Finset α) : Set α) := by
        intro i hind
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact h0 hind
        · exact hno 0 j.succ (Fin.succ_pos j)
            (hind.subset (Finset.coe_subset.mpr
              (Finset.insert_subset_insert _ (Finset.erase_subset _ _))))
      let S' : Finset α := (S \ Finset.univ.image b) ∪ Finset.univ.image a
      have ha_ground : ∀ i, a i ∈ M.E := fun i ↦ (hdiag i).subset_ground (by simp)
      have hS'_ground : (S' : Set α) ⊆ M.E := by
        intro z hz
        simp only [S', Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
          Finset.mem_univ, true_and] at hz
        rcases hz with ⟨hzS, -⟩ | ⟨i, rfl⟩
        · exact hS.subset_ground hzS
        · exact ha_ground i
      -- Downward induction on `i` shows `b i ∈ M.closure S'` for every `i`.
      have hb_cl : ∀ i : Fin (m + 1), b i ∈ M.closure (S' : Set α) := by
        intro i
        induction i using WellFoundedGT.induction with
        | ind i ih =>
          have ha_cl : a i ∈ M.closure (S : Set α) := by
            rw [hS.mem_closure_iff']
            exact ⟨ha_ground i, fun hi ↦ (ha_dep i (by simpa [Finset.coe_insert] using hi)).elim⟩
          have hC_isC := hS.fundCircuit_isCircuit ha_cl (ha_not i)
          have hbi_C : b i ∈ M.fundCircuit (a i) (S : Set α) := by
            rw [hS.mem_fundCircuit_iff ha_cl (ha_not i),
              ← coe_insert_erase_eq (hb_mem i) (ha_not i)]
            exact hdiag i
          -- Every element of `C \ {b i}` lies in `M.closure S'`.
          have hrest : M.fundCircuit (a i) (S : Set α) \ {b i} ⊆ M.closure (S' : Set α) := by
            intro z hz
            obtain ⟨hzC, hzne⟩ := hz
            have hz_in := M.fundCircuit_subset_insert (a i) (S : Set α) hzC
            rcases Set.mem_insert_iff.mp hz_in with rfl | hzS
            · exact M.subset_closure_of_subset' Set.Subset.rfl hS'_ground
                (Finset.mem_coe.mpr (Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
            · have hzS' : z ∈ S := Finset.mem_coe.mp hzS
              by_cases hzB : z ∈ Finset.univ.image b
              · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hzB
                have hji : i < j := by
                  rcases lt_trichotomy j i with hlt | rfl | hgt
                  · exfalso
                    rw [hS.mem_fundCircuit_iff ha_cl (ha_not i),
                      ← coe_insert_erase_eq (hb_mem j) (ha_not i)] at hzC
                    exact hno j i hlt hzC
                  · exact absurd rfl hzne
                  · exact hgt
                exact ih j hji
              · exact M.subset_closure_of_subset' Set.Subset.rfl hS'_ground
                  (Finset.mem_coe.mpr (Finset.mem_union_left _
                    (Finset.mem_sdiff.mpr ⟨hzS', hzB⟩)))
          have hbi_in_cl_rest : b i ∈ M.closure (M.fundCircuit (a i) (S : Set α) \ {b i}) :=
            hC_isC.mem_closure_sdiff_singleton_of_mem hbi_C
          exact (M.closure_subset_closure_of_subset_closure hrest) hbi_in_cl_rest
      have hS_sub_cl : (S : Set α) ⊆ M.closure (S' : Set α) := by
        intro z hz
        have hzS : z ∈ S := Finset.mem_coe.mp hz
        by_cases hzB : z ∈ Finset.univ.image b
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hzB
          exact hb_cl i
        · exact M.subset_closure_of_subset' Set.Subset.rfl hS'_ground
            (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzS, hzB⟩)))
      have hcard_eq : S'.card = S.card := card_chordless_aug ha_not hb_mem ha_inj hb_inj
      have heRk_ge : (S'.card : ℕ∞) ≤ M.eRk (S' : Set α) := by
        calc (S'.card : ℕ∞) = (S.card : ℕ∞) := by rw [hcard_eq]
          _ = (S : Set α).encard := (Set.encard_coe_eq_coe_finsetCard S).symm
          _ = M.eRk (S : Set α) := hS.eRk_eq_encard.symm
          _ ≤ M.eRk (M.closure (S' : Set α)) := M.eRk_mono hS_sub_cl
          _ = M.eRk (S' : Set α) := M.eRk_closure_eq _
      have heRk_le : M.eRk (S' : Set α) ≤ (S' : Set α).encard := M.eRk_le_encard _
      rw [Set.encard_coe_eq_coe_finsetCard] at heRk_le
      have heRk_eq : M.eRk (S' : Set α) = (S' : Set α).encard := by
        rw [Set.encard_coe_eq_coe_finsetCard]
        exact le_antisymm heRk_le heRk_ge
      exact (M.indep_iff_eRk_eq_encard_of_finite S'.finite_toSet).mpr heRk_eq

/-- **Lemma (`lemma:new_edges`, `main.tex:1057`, repaired Price [2015] Lemma 2.4.2)**:
under the hypotheses of `lemma_can_augment`, let `S' = (S \ {b₁, ..., b_p}) ∪ {a₁, ..., a_p}`.
For `x ∈ S'` and `y ∈ V \ S'`, if `(S' \ {x}) ∪ {y} ∈ I` and either `y ∈ S` or
`(S \ {x}) ∪ {y} ∉ I`, then there exist `ℓ ≤ k` such that
`(a k = x ∨ (S \ {x}) ∪ {a k} ∈ I)` and `(b ℓ = y ∨ (S \ {b ℓ}) ∪ {y} ∈ I)`.

Note: the literal text at `main.tex:1066` omits the symmetric disjunct `a k = x` when
`x ∈ {a₁, ..., a_p}`; see `lemma_new_edges_literal_counterexample`. -/
theorem lemma_new_edges {M : Matroid α} {S : Finset α} {p : ℕ}
    (hS : M.Indep (S : Set α))
    {a b : Fin p → α}
    (ha_not : ∀ i, a i ∉ S) (hb_mem : ∀ i, b i ∈ S)
    (hdiag : ∀ i, M.Indep ((insert (a i) (S.erase (b i)) : Finset α) : Set α))
    (hno : ∀ j i : Fin p, j < i →
      ¬ M.Indep ((insert (a i) (S.erase (b j)) : Finset α) : Set α))
    {x y : α}
    (hx : x ∈ (S \ Finset.univ.image b) ∪ Finset.univ.image a)
    (hy : y ∉ (S \ Finset.univ.image b) ∪ Finset.univ.image a)
    (hnew : M.Indep ((insert y (((S \ Finset.univ.image b) ∪ Finset.univ.image a).erase x) :
      Finset α) : Set α))
    (hor : y ∈ S ∨ ¬ M.Indep ((insert y (S.erase x) : Finset α) : Set α)) :
    ∃ ℓ k : Fin p, ℓ ≤ k ∧
      (a k = x ∨ (x ∈ S ∧ M.Indep ((insert (a k) (S.erase x) : Finset α) : Set α))) ∧
      (b ℓ = y ∨ (y ∉ S ∧ M.Indep ((insert y (S.erase (b ℓ)) : Finset α) : Set α))) := by
  classical
  obtain ⟨ha_inj, hb_inj⟩ := chordless_injective hdiag hno
  set A : Finset α := Finset.univ.image a
  set B : Finset α := Finset.univ.image b
  set S' : Finset α := (S \ B) ∪ A
  set S'' : Finset α := insert y (S'.erase x)
  have ha_ground : ∀ i, a i ∈ M.E := fun i ↦ (hdiag i).subset_ground (by simp)
  have hy_ground : y ∈ M.E := hnew.subset_ground (Finset.mem_coe.mpr (Finset.mem_insert_self y _))
  by_contra hcontra
  push Not at hcontra
  -- Define `K` = indices `k` with `a k = x ∨ (x ∈ S ∧ (S \ {x}) ∪ {a k} ∈ I)`,
  -- and `L` = indices `ℓ` with `b ℓ = y ∨ (y ∉ S ∧ (S \ {b ℓ}) ∪ {y} ∈ I)`.
  -- `hcontra` says every `k ∈ K` is strictly less than every `ℓ ∈ L`.
  let K : Finset (Fin p) := Finset.univ.filter fun k ↦
    a k = x ∨ (x ∈ S ∧ M.Indep ((insert (a k) (S.erase x) : Finset α) : Set α))
  -- Threshold `m : ℕ` (`0 ≤ m ≤ p`) separating `K` (`k.1 < m`) from `L` (`m ≤ ℓ.1`).
  let m : ℕ := if hK : K.Nonempty then (K.max' hK).1 + 1 else 0
  have hm_le : m ≤ p := by
    dsimp only [m]
    split_ifs with hK
    · exact Nat.succ_le_of_lt (K.max' hK).2
    · exact Nat.zero_le p
  have hK_lt_m : ∀ k : Fin p,
      (a k = x ∨ (x ∈ S ∧ M.Indep ((insert (a k) (S.erase x) : Finset α) : Set α))) → k.1 < m := by
    intro k hk
    have hkK : k ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    have hKne : K.Nonempty := ⟨k, hkK⟩
    simp only [m, hKne, ↓reduceDIte]
    exact Nat.lt_succ_of_le (Finset.le_max' K k hkK)
  have hm_le_L : ∀ ℓ : Fin p,
      (b ℓ = y ∨ (y ∉ S ∧ M.Indep ((insert y (S.erase (b ℓ)) : Finset α) : Set α))) → m ≤ ℓ.1 := by
    intro ℓ hℓ
    dsimp only [m]
    split_ifs with hK
    · set k₀ := K.max' hK
      have hk₀ := (Finset.mem_filter.mp (Finset.max'_mem K hK)).2
      by_contra hlt
      push Not at hlt
      have hle : ℓ ≤ k₀ := Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hlt)
      have hc := hcontra ℓ k₀ hle hk₀
      rcases hℓ with hby | ⟨hyS, hind⟩
      · exact hc.1 hby
      · exact hc.2 hyS hind
    · exact Nat.zero_le _
  -- Prefix `B_lo = {b j | j < m}`, suffix `A_hi = {a k | m ≤ k}`.
  let B_lo : Finset α := (Finset.univ.filter fun j : Fin p ↦ j.1 < m).image b
  let A_hi : Finset α := (Finset.univ.filter fun k : Fin p ↦ m ≤ k.1).image a
  have hB_lo_card : B_lo.card = m := by
    rw [Finset.card_image_of_injective _ hb_inj]
    have hbij : (Finset.univ.filter fun j : Fin p ↦ j.1 < m).card = m := by
      have : (Finset.univ.filter fun j : Fin p ↦ j.1 < m) =
          (Finset.range m).attach.image
            (fun ⟨n, hn⟩ ↦ ⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hm_le⟩) := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Fin.mk.injEq, Subtype.exists, Finset.mem_range]
        exact ⟨fun h ↦ ⟨j, h, rfl⟩, fun ⟨_, h, heq⟩ ↦ heq ▸ h⟩
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro ⟨n₁, _⟩ ⟨n₂, _⟩ h
        simp only [Fin.mk.injEq] at h
        exact Subtype.ext h
    exact hbij
  have hA_hi_card : A_hi.card = p - m := by
    rw [Finset.card_image_of_injective _ ha_inj]
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
      (p := fun j : Fin p ↦ j.1 < m)
    have hlo : (Finset.univ.filter fun j : Fin p ↦ j.1 < m).card = m := by
      have := hB_lo_card
      rwa [Finset.card_image_of_injective _ hb_inj] at this
    have heq_f : (Finset.univ.filter fun j : Fin p ↦ ¬ j.1 < m) =
        (Finset.univ.filter fun j : Fin p ↦ m ≤ j.1) := by
      ext j; simp
    rw [heq_f, hlo, Finset.card_univ, Fintype.card_fin] at hcomp
    omega
  -- Common sets `R ⊆ S` and `W ⊆ S''` with `W ⊆ M.closure R` and `|W| = |R| + 1`.
  -- `R = (S \ B_lo).erase x` (note: if `x ∈ A`, `x ∉ S` so `.erase x` is a no-op!).
  -- `W = ((S \ B).erase x) ∪ A_hi ∪ {y}`.
  let R : Finset α := (S \ B_lo).erase x
  let W : Finset α := insert y (((S \ B).erase x) ∪ A_hi)
  -- First prove `W ⊆ S''`.
  have hW_sub : W ⊆ S'' := by
    intro z hz
    simp only [W, S'', S', Finset.mem_insert, Finset.mem_union, Finset.mem_erase] at hz ⊢
    rcases hz with rfl | ⟨hzx, hzSB⟩ | hzA
    · exact .inl rfl
    · exact .inr ⟨hzx, .inl hzSB⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzA
      have hkm : m ≤ k.1 := (Finset.mem_filter.mp hk).2
      have hne_x : a k ≠ x := fun h ↦ by have := hK_lt_m k (.inl h); omega
      exact .inr ⟨hne_x, .inr (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩
  -- Next prove `W ⊆ M.closure R`.
  have hR_sub_S : R ⊆ S := (Finset.erase_subset x _).trans Finset.sdiff_subset
  have hR_ind : M.Indep (R : Set α) := hS.subset (Finset.coe_subset.mpr hR_sub_S)
  -- Helper: any `z ∈ M.E \ S` with `¬ M.Indep (insert z (S.erase x))` and
  -- `∀ j < m, ¬ M.Indep (insert z (S.erase (b j)))` lies in `M.closure R`!
  have hmem_cl_R : ∀ z, z ∈ M.E → z ∉ S →
      ¬ M.Indep ((insert z (S.erase x) : Finset α) : Set α) →
      (∀ j : Fin p, j.1 < m → ¬ M.Indep ((insert z (S.erase (b j)) : Finset α) : Set α)) →
      z ∈ M.closure (R : Set α) := by
    intro z hzE hzS hzx hzj
    have hz_dep : ¬ M.Indep ((insert z S : Finset α) : Set α) := fun hi ↦
      hzx (hi.subset (Finset.coe_subset.mpr
        (Finset.insert_subset_insert z (Finset.erase_subset x S))))
    have hz_clS : z ∈ M.closure (S : Set α) := by
      rw [hS.mem_closure_iff']
      exact ⟨hzE, fun hi ↦ (hz_dep (by simpa [Finset.coe_insert] using hi)).elim⟩
    have hC_sub : M.fundCircuit z (S : Set α) \ {z} ⊆ (R : Set α) := by
      intro u hu
      obtain ⟨huC, huz⟩ := hu
      have hu_in := M.fundCircuit_subset_insert z (S : Set α) huC
      have huS : u ∈ S := by
        rcases Set.mem_insert_iff.mp hu_in with rfl | hmem
        · exact absurd rfl huz
        · exact Finset.mem_coe.mp hmem
      have hu_ex : M.Indep ((insert z (S.erase u) : Finset α) : Set α) := by
        rw [hS.mem_fundCircuit_iff hz_clS hzS, ← coe_insert_erase_eq huS hzS] at huC
        exact huC
      refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hux ↦ hzx (hux ▸ hu_ex),
        Finset.mem_sdiff.mpr ⟨huS, fun huBlo ↦ ?_⟩⟩)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp huBlo
      exact hzj j (Finset.mem_filter.mp hj).2 hu_ex
    have hC_isC := hS.fundCircuit_isCircuit hz_clS hzS
    have hz_in_cl : z ∈ M.closure (M.fundCircuit z (S : Set α) \ {z}) :=
      hC_isC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit z (S : Set α))
    exact M.closure_subset_closure hC_sub hz_in_cl
  have hW_sub_cl : (W : Set α) ⊆ M.closure (R : Set α) := by
    intro z hz
    simp only [W, Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_erase] at hz
    rcases hz with hzy | ⟨hzx, hzSB⟩ | hzA
    · -- `z = y`: either `y ∈ S` (hence `y ∈ B`, so `y = b ℓ` with `ℓ ≥ m`, so `y ∈ R`!)
      -- or `y ∉ S` (so `hmem_cl_R` applies!).
      rw [hzy]
      by_cases hyS : y ∈ S
      · have hyB : y ∈ B := by
          by_contra hnotB
          exact hy (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyS, hnotB⟩))
        obtain ⟨ℓ, -, hℓeq⟩ := Finset.mem_image.mp hyB
        have hℓm : m ≤ ℓ.1 := hm_le_L ℓ (.inl hℓeq)
        have hnotBlo : y ∉ B_lo := by
          intro hmem
          obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
          have hjm : j.1 < m := (Finset.mem_filter.mp hj).2
          have := hb_inj (hjeq.trans hℓeq.symm)
          omega
        have hne_x : y ≠ x := fun heq ↦ hy (heq ▸ hx)
        exact M.subset_closure_of_subset' Set.Subset.rfl hR_ind.subset_ground
          (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne_x, Finset.mem_sdiff.mpr ⟨hyS, hnotBlo⟩⟩))
      · have hyx : ¬ M.Indep ((insert y (S.erase x) : Finset α) : Set α) :=
          hor.resolve_left hyS
        refine hmem_cl_R y hy_ground hyS hyx fun j hjm hind ↦ ?_
        have := hm_le_L j (.inr ⟨hyS, hind⟩)
        omega
    · -- `z ∈ (S \ B).erase x ⊆ R`.
      have hBlo_sub_B : B_lo ⊆ B := Finset.image_subset_image (Finset.filter_subset _ _)
      have hzR : z ∈ R := Finset.mem_erase.mpr ⟨hzx, Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hzSB).1, fun h ↦ (Finset.mem_sdiff.mp hzSB).2 (hBlo_sub_B h)⟩⟩
      exact M.subset_closure_of_subset' Set.Subset.rfl hR_ind.subset_ground (Finset.mem_coe.mpr hzR)
    · -- `z = a k` with `m ≤ k`: `hmem_cl_R` applies!
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzA
      have hkm : m ≤ k.1 := (Finset.mem_filter.mp hk).2
      refine hmem_cl_R (a k) (ha_ground k) (ha_not k) ?_ ?_
      · intro hind
        by_cases hxS : x ∈ S
        · have := hK_lt_m k (.inr ⟨hxS, hind⟩)
          omega
        · -- `x ∉ S`, so `x ∈ A`, i.e., `x = a r` with `r < m ≤ k`, and `S.erase x = S`.
          rw [Finset.erase_eq_of_notMem hxS] at hind
          have hxA : x ∈ A := by
            rcases Finset.mem_union.mp hx with hSB | hA
            · exact absurd (Finset.mem_sdiff.mp hSB).1 hxS
            · exact hA
          obtain ⟨r, -, hr_eq⟩ := Finset.mem_image.mp hxA
          have hrm : r.1 < m := hK_lt_m r (.inl hr_eq)
          have hrk : r < k := Fin.lt_def.mpr (lt_of_lt_of_le hrm hkm)
          exact hno r k hrk (hind.subset (Finset.coe_subset.mpr
            (Finset.insert_subset_insert _ (Finset.erase_subset _ _))))
      · intro j hjm
        exact hno j k (Fin.lt_def.mpr (lt_of_lt_of_le hjm hkm))
  -- Finally compare `W.card` and `R.card`: `W.card = R.card + 1`!
  have hW_ind : M.Indep (W : Set α) := hnew.subset (Finset.coe_subset.mpr hW_sub)
  have hcard_le : W.card ≤ R.card := by
    have h1 : (W.card : ℕ∞) = M.eRk (W : Set α) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hW_ind.eRk_eq_encard]
    have h2 : M.eRk (W : Set α) ≤ M.eRk (M.closure (R : Set α)) := M.eRk_mono hW_sub_cl
    rw [M.eRk_closure_eq, hR_ind.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard] at h2
    exact Nat.cast_le.mp (h1.trans_le h2)
  -- Compute `R.card` and `W.card`.
  have hB_sub_S : B ⊆ S := by
    intro z hz; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz; exact hb_mem i
  have hBlo_sub_S : B_lo ⊆ S :=
    (Finset.image_subset_image (Finset.filter_subset _ _)).trans hB_sub_S
  have hB_card : B.card = p := by
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_fin]
  have hp_le_S : p ≤ S.card := hB_card ▸ Finset.card_le_card hB_sub_S
  have hy_not_inner : y ∉ ((S \ B).erase x) ∪ A_hi := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact hy (Finset.mem_union_left _ (Finset.mem_of_mem_erase h1))
    · exact hy (Finset.mem_union_right _
        (Finset.image_subset_image (Finset.filter_subset _ _) h2))
  have hdisj_inner : Disjoint ((S \ B).erase x) A_hi := by
    rw [Finset.disjoint_right]
    intro z hzA hmem
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hzA
    exact ha_not k (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hmem)).1
  have hW_card : W.card = ((S \ B).erase x).card + (p - m) + 1 := by
    rw [Finset.card_insert_of_notMem hy_not_inner, Finset.card_union_of_disjoint hdisj_inner,
      hA_hi_card]
  have hx_mem_iff : x ∈ S \ B ↔ x ∈ S \ B_lo := by
    constructor
    · intro h
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, fun hlo ↦
        (Finset.mem_sdiff.mp h).2 (Finset.image_subset_image (Finset.filter_subset _ _) hlo)⟩
    · intro h
      have hxS := (Finset.mem_sdiff.mp h).1
      rcases Finset.mem_union.mp hx with hSB | hA
      · exact hSB
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hA
        exact absurd hxS (ha_not k)
  by_cases hxSB : x ∈ S \ B
  · have hxSlo : x ∈ S \ B_lo := hx_mem_iff.mp hxSB
    have hR_card : R.card = S.card - m - 1 := by
      rw [Finset.card_erase_of_mem hxSlo, Finset.card_sdiff_of_subset hBlo_sub_S, hB_lo_card]
    have hSB_er : ((S \ B).erase x).card = S.card - p - 1 := by
      rw [Finset.card_erase_of_mem hxSB, Finset.card_sdiff_of_subset hB_sub_S, hB_card]
    have hpos : 1 ≤ S.card - p := by
      have := Finset.card_pos.mpr ⟨x, hxSB⟩
      rw [Finset.card_sdiff_of_subset hB_sub_S, hB_card] at this
      exact this
    omega
  · have hxSlo : x ∉ S \ B_lo := fun h ↦ hxSB (hx_mem_iff.mpr h)
    have hR_card : R.card = S.card - m := by
      dsimp only [R]
      rw [Finset.erase_eq_of_notMem hxSlo, Finset.card_sdiff_of_subset hBlo_sub_S, hB_lo_card]
    have hSB_er : ((S \ B).erase x).card = S.card - p := by
      rw [Finset.erase_eq_of_notMem hxSB, Finset.card_sdiff_of_subset hB_sub_S, hB_card]
    omega

/-- **Counterexample to the literal statement of Lemma A.6 (`lemma:new_edges`,
`main.tex:1057-1069`)**: on the uniform rank-1 matroid `U_{1, 3}` over `Fin 3`, with `S = {1}`,
`a = ![0]`, `b = ![1]`, `S' = {0}`, `x = 0 ∈ S'`, and `y = 2 ∉ S'`, all hypotheses of
`lemma:new_edges` hold, yet `(S \ {x}) ∪ {a 0} = {1, 0}` is dependent (because `x = a 0 ∉ S`,
showing that the symmetric disjunct `a k = x ∨` is necessary). -/
theorem lemma_new_edges_literal_counterexample :
    ∃ (M : Matroid (Fin 3)) (S : Finset (Fin 3)) (a b : Fin 1 → Fin 3) (x y : Fin 3),
      M.E = Set.univ ∧
      M.Indep (S : Set (Fin 3)) ∧
      (∀ i, a i ∉ S) ∧ (∀ i, b i ∈ S) ∧
      (∀ i, M.Indep ((insert (a i) (S.erase (b i)) : Finset (Fin 3)) : Set (Fin 3))) ∧
      (∀ j i : Fin 1, j < i →
        ¬ M.Indep ((insert (a i) (S.erase (b j)) : Finset (Fin 3)) : Set (Fin 3))) ∧
      x ∈ (S \ Finset.univ.image b) ∪ Finset.univ.image a ∧
      y ∉ (S \ Finset.univ.image b) ∪ Finset.univ.image a ∧
      M.Indep ((insert y (((S \ Finset.univ.image b) ∪ Finset.univ.image a).erase x) :
        Finset (Fin 3)) : Set (Fin 3)) ∧
      (y ∈ S ∨ ¬ M.Indep ((insert y (S.erase x) : Finset (Fin 3)) : Set (Fin 3))) ∧
      ¬ ∃ ℓ k : Fin 1, ℓ ≤ k ∧
        M.Indep ((insert (a k) (S.erase x) : Finset (Fin 3)) : Set (Fin 3)) ∧
        (b ℓ = y ∨ M.Indep ((insert y (S.erase (b ℓ)) : Finset (Fin 3)) : Set (Fin 3))) := by
  let M : Matroid (Fin 3) := Matroid.unifOn Set.univ 1
  refine ⟨M, {1}, fun _ ↦ 0, fun _ ↦ 1, 0, 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [M, Matroid.unifOn_ground]
  · simp [M, Matroid.unifOn_indep_iff]
  · decide
  · decide
  · intro _
    have hf : insert (0 : Fin 3) (({1} : Finset (Fin 3)).erase 1) = {0} := by decide
    rw [hf, Matroid.unifOn_indep_iff]
    simp
  · intro j i hlt
    exact absurd hlt (by omega)
  · decide
  · decide
  · have hf : insert (2 : Fin 3)
        (((({1} : Finset (Fin 3)) \ Finset.univ.image (fun _ : Fin 1 ↦ (1 : Fin 3))) ∪
          Finset.univ.image (fun _ : Fin 1 ↦ (0 : Fin 3))).erase 0) = {2} := by decide
    rw [hf, Matroid.unifOn_indep_iff]
    simp
  · right
    have hf : insert (2 : Fin 3) (({1} : Finset (Fin 3)).erase 0) = {1, 2} := by decide
    rw [hf, Matroid.unifOn_indep_iff]
    simp [Set.encard_pair (by decide : (1 : Fin 3) ≠ 2)]
  · rintro ⟨_, _, -, hind, -⟩
    have hf : insert (0 : Fin 3) (({1} : Finset (Fin 3)).erase 0) = {0, 1} := by decide
    rw [hf, Matroid.unifOn_indep_iff] at hind
    have hcard : (({0, 1} : Finset (Fin 3)) : Set (Fin 3)).encard = 2 := by
      rw [Set.encard_coe_eq_coe_finsetCard]; decide
    rw [hcard] at hind
    have hle : (2 : ℕ∞) ≤ 1 := hind.2
    exact absurd (Nat.cast_le.mp hle) (by decide)

end ChordlessAugmentation

end Papers.arxiv_2212_00508
