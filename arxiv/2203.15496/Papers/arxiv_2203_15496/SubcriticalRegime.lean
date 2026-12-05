module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Phase
   transition in count approximation by Count-Min sketch with conservative updates",
   arXiv:2203.15496, https://arxiv.org/abs/2203.15496, DOI:
   https://doi.org/10.1007/978-3-031-30448-4_17. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15496.RandomGraphAsymptotics
public import Papers.arxiv_2203_15496.RandomHypergraphBounds
public import Papers.arxiv_2203_15496.Relabeling

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subcritical Regime Theorem (`\label{theo:subcriti}`, `arXiv:2203.15496`)

This module proves **Theorem 2 (`\label{theo:subcriti}`, `main.tex:269–272`)** for every `k ≥ 2`
and every `0 < λ < peelabilityThreshold k`, under both the `N`-balanced and `N`-uniform stream
models, unconditionally under standard Lean axioms:

- **Case `k = 2` (`0 < λ < 1/2`, Section 4.2)**: combines `erGraph_subcritical_edge_in_bounded_tree`
  with tree-component peelability (`isMarkedPeelable_treeSubHypergraph`) and uniform subhypergraph
  transfer (`subhypergraph_{balanced,uniform}_relError_le`).
- **Case `k ≥ 3` (`0 < λ < λ_k`, Section 4.3)**: combines Molloy's Lemma 7
  (`molloy_peeling_level_bounded`), the uniform local ball size bound (`ball_card_tail_le`),
  Cauchy–Schwarz degree-bias transfer (`prob_randomEdgeVertex_le_sqrt`), Lemma 6
  (`descendantHypergraph_peelable`), Remark 1 (`descendantHypergraph_verts_subset_ball`), and
  uniform subhypergraph transfer (`subhypergraph_{balanced,uniform}_relError_le`).
-/

public section

namespace Papers.arxiv_2203_15496

open Finset Filter Topology

section SubcriticalRegime

/-- Transfer `markedPeelIter` across an isomorphism of hypergraphs. -/
private lemma markedPeelIter_iso_iff {V₁ E₁ V₂ E₂ : Type*}
    (H₁ : MultiHypergraph V₁ E₁) (H₂ : MultiHypergraph V₂ E₂)
    (eV : H₁.verts ≃ H₂.verts) (eE : H₁.edges ≃ H₂.edges)
    (hinc : ∀ (e : H₁.edges) (u : H₁.verts), u.1 ∈ H₁.inc e.1 ↔ (eV u).1 ∈ H₂.inc (eE e).1) :
    ∀ t : ℕ,
      (∀ u : H₁.verts, u.1 ∈ (markedPeelIter H₁ ∅ t).verts ↔
        (eV u).1 ∈ (markedPeelIter H₂ ∅ t).verts) ∧
      (∀ e : H₁.edges, e.1 ∈ (markedPeelIter H₁ ∅ t).edges ↔
        (eE e).1 ∈ (markedPeelIter H₂ ∅ t).edges) := by
  classical
  intro t
  induction t with
  | zero =>
    refine ⟨fun u ↦ ?_, fun e ↦ ?_⟩
    · simp only [markedPeelIter_zero, u.2, (eV u).2]
    · simp only [markedPeelIter_zero, e.2, (eE e).2]
  | succ t ih =>
    have hdeg : ∀ u : H₁.verts,
        (markedPeelIter H₁ ∅ t).degree u.1 = (markedPeelIter H₂ ∅ t).degree (eV u).1 := by
      intro u
      rw [MultiHypergraph.degree_def, MultiHypergraph.degree_def]
      refine Finset.card_bij
        (fun e he ↦ (eE ⟨e, (isSubhypergraph_markedPeelIter H₁ ∅ t).2.1
          (MultiHypergraph.mem_incEdges_iff.mp he).1⟩).1)
        (fun e he ↦ ?_)
        (fun e₁ _ e₂ _ heq ↦ congrArg Subtype.val (eE.injective (Subtype.ext heq)))
        (fun f hf ↦ ?_)
      · rw [MultiHypergraph.mem_incEdges_iff] at he ⊢
        have he1 : e ∈ H₁.edges := (isSubhypergraph_markedPeelIter H₁ ∅ t).2.1 he.1
        have hf_t : (eE ⟨e, he1⟩).1 ∈ (markedPeelIter H₂ ∅ t).edges := (ih.2 ⟨e, he1⟩).mp he.1
        refine ⟨hf_t, ?_⟩
        rw [(isSubhypergraph_markedPeelIter H₂ ∅ t).2.2 hf_t]
        have hu := he.2
        rw [(isSubhypergraph_markedPeelIter H₁ ∅ t).2.2 he.1] at hu
        exact (hinc ⟨e, he1⟩ u).mp hu
      · rw [MultiHypergraph.mem_incEdges_iff] at hf
        have hf2 : f ∈ H₂.edges := (isSubhypergraph_markedPeelIter H₂ ∅ t).2.1 hf.1
        let e : H₁.edges := eE.symm ⟨f, hf2⟩
        have he_t : e.1 ∈ (markedPeelIter H₁ ∅ t).edges :=
          (ih.2 e).mpr (by simpa [e] using hf.1)
        have hu : u.1 ∈ (markedPeelIter H₁ ∅ t).inc e.1 := by
          rw [(isSubhypergraph_markedPeelIter H₁ ∅ t).2.2 he_t, hinc e u]
          have hfe : (eE e).1 = f := congrArg Subtype.val (eE.apply_symm_apply ⟨f, hf2⟩)
          rw [hfe]
          have hf2' := hf.2
          rwa [(isSubhypergraph_markedPeelIter H₂ ∅ t).2.2 hf.1] at hf2'
        exact ⟨e.1, MultiHypergraph.mem_incEdges_iff.mpr ⟨he_t, hu⟩, by simp [e]⟩
    have hv_succ : ∀ u : H₁.verts,
        u.1 ∈ (markedPeelIter H₁ ∅ (t + 1)).verts ↔
          (eV u).1 ∈ (markedPeelIter H₂ ∅ (t + 1)).verts := by
      intro u
      rw [markedPeelIter_succ, markedPeelIter_succ, mem_markedPeelStep_verts_iff,
        mem_markedPeelStep_verts_iff, ih.1 u, hdeg u]
      simp
    refine ⟨hv_succ, fun e ↦ ?_⟩
    rw [markedPeelIter_succ, markedPeelIter_succ, mem_markedPeelStep_edges_iff,
      mem_markedPeelStep_edges_iff, ih.2 e]
    refine and_congr_right fun he2 ↦ ?_
    have he1 : e.1 ∈ (markedPeelIter H₁ ∅ t).edges := (ih.2 e).mpr he2
    rw [(isSubhypergraph_markedPeelIter H₁ ∅ t).2.2 he1,
      (isSubhypergraph_markedPeelIter H₂ ∅ t).2.2 he2]
    constructor
    · intro hall y hy
      have hyV : y ∈ H₂.verts := H₂.inc_subset_verts (eE e).2 hy
      let u : H₁.verts := eV.symm ⟨y, hyV⟩
      have huy : (eV u).1 = y := congrArg Subtype.val (eV.apply_symm_apply ⟨y, hyV⟩)
      have hu_inc : u.1 ∈ H₁.inc e.1 := (hinc e u).mpr (huy.symm ▸ hy)
      have h1 : u.1 ∈ (markedPeelIter H₁ ∅ (t + 1)).verts := by
        rw [markedPeelIter_succ]; exact hall u.1 hu_inc
      have h2 := (hv_succ u).mp h1
      rw [markedPeelIter_succ, huy] at h2
      exact h2
    · intro hall x hx
      have hxV : x ∈ H₁.verts := H₁.inc_subset_verts e.2 hx
      have h1 : (eV ⟨x, hxV⟩).1 ∈ (markedPeelIter H₂ ∅ (t + 1)).verts := by
        rw [markedPeelIter_succ]
        exact hall (eV ⟨x, hxV⟩).1 ((hinc e ⟨x, hxV⟩).mp hx)
      have h2 := (hv_succ ⟨x, hxV⟩).mpr h1
      rwa [markedPeelIter_succ] at h2

/-- The `MultiHypergraph (Fin n) (Finset (Fin n))` formed by a tree `T` on `S ⊆ Fin n`. -/
private noncomputable def treeSubHypergraph {n : ℕ} (S : Finset (Fin n)) (T : SimpleGraph S) :
    MultiHypergraph (Fin n) (Finset (Fin n)) where
  verts := S
  edges := treeEdgeSet S T
  inc e := if e ∈ treeEdgeSet S T then e else ∅
  inc_subset_verts e he := by
    simp only [he, ↓reduceIte]
    exact subset_of_mem_treeEdgeSet he
  inc_eq_empty_of_notMem e he := by
    simp only [he, ↓reduceIte]

private lemma treeSubHypergraph_inc_of_mem {n : ℕ} (S : Finset (Fin n)) (T : SimpleGraph S)
    {e : Finset (Fin n)} (he : e ∈ treeEdgeSet S T) :
    (treeSubHypergraph S T).inc e = e := by
  dsimp only [treeSubHypergraph]
  simp only [he, ↓reduceIte]

private lemma isMarkedPeelable_treeSubHypergraph {n : ℕ} (S : Finset (Fin n))
    (T : SimpleGraph S) (hT : T.IsTree) :
    IsMarkedPeelable (treeSubHypergraph S T) ∅ := by
  classical
  let H₁ := treeSubHypergraph S T
  let H₂ := T.toMultiHypergraph
  have hpeel2 : IsMarkedPeelable H₂ ∅ := isMarkedPeelable_of_isTree T hT
  let eV : H₁.verts ≃ H₂.verts :=
    { toFun := fun u ↦ ⟨u, by rw [SimpleGraph.toMultiHypergraph_verts]; exact Finset.mem_univ u⟩
      invFun := fun v ↦ v.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmem_e : ∀ e : Sym2 S, e ∈ H₂.edges → e.toFinset.image Subtype.val ∈ H₁.edges := by
    intro e he
    have he' : e ∈ T.edgeFinset := by rwa [SimpleGraph.toMultiHypergraph_edges] at he
    rcases e with ⟨a, b⟩
    have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he'
    have heq : (s(a, b) : Sym2 S).toFinset.image Subtype.val = {a.1, b.1} := by
      ext x
      simp only [Finset.mem_image, Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨w, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨b, Or.inr rfl, rfl⟩
    rw [heq]
    exact mem_treeEdgeSet_iff.mpr ⟨a, b, hab, rfl⟩
  let toE₁ : H₂.edges → H₁.edges := fun e ↦ ⟨e.1.toFinset.image Subtype.val, hmem_e e.1 e.2⟩
  have hbij : Function.Bijective toE₁ := by
    constructor
    · intro e₁ e₂ heq
      have hset : e₁.1.toFinset.image Subtype.val = e₂.1.toFinset.image Subtype.val :=
        congrArg Subtype.val heq
      have htf : e₁.1.toFinset = e₂.1.toFinset := by
        ext w
        have h1 : w.1 ∈ e₁.1.toFinset.image Subtype.val ↔ w ∈ e₁.1.toFinset := by
          simp only [Finset.mem_image]
          exact ⟨fun ⟨z, hz, hzw⟩ ↦ (Subtype.ext hzw) ▸ hz, fun hw ↦ ⟨w, hw, rfl⟩⟩
        have h2 : w.1 ∈ e₂.1.toFinset.image Subtype.val ↔ w ∈ e₂.1.toFinset := by
          simp only [Finset.mem_image]
          exact ⟨fun ⟨z, hz, hzw⟩ ↦ (Subtype.ext hzw) ▸ hz, fun hw ↦ ⟨w, hw, rfl⟩⟩
        rw [← h1, hset, h2]
      apply Subtype.ext
      rcases e₁ with ⟨⟨a₁, b₁⟩, h₁⟩; rcases e₂ with ⟨⟨a₂, b₂⟩, h₂⟩
      dsimp only at htf
      have ha1 : a₁ ∈ (s(a₂, b₂) : Sym2 S) :=
        Sym2.mem_toFinset.mp (htf ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a₁ b₁))
      have hb1 : b₁ ∈ (s(a₂, b₂) : Sym2 S) :=
        Sym2.mem_toFinset.mp (htf ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_right a₁ b₁))
      have hne1 : a₁ ≠ b₁ :=
        (SimpleGraph.mem_edgeFinset.mp ((SimpleGraph.toMultiHypergraph_edges T) ▸ h₁) :
          T.Adj a₁ b₁).ne
      simp only [Sym2.mem_iff] at ha1 hb1
      rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
      · exact absurd rfl hne1
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne1
    · intro ⟨e, he⟩
      obtain ⟨a, b, hab, rfl⟩ := mem_treeEdgeSet_iff.mp he
      have he2 : s(a, b) ∈ H₂.edges := by
        rw [SimpleGraph.toMultiHypergraph_edges]; exact SimpleGraph.mem_edgeFinset.mpr hab
      refine ⟨⟨s(a, b), he2⟩, Subtype.ext ?_⟩
      dsimp only [toE₁]
      ext x
      simp only [Finset.mem_image, Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨w, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨b, Or.inr rfl, rfl⟩
  let eE : H₁.edges ≃ H₂.edges := (Equiv.ofBijective toE₁ hbij).symm
  have hinc : ∀ (e : H₁.edges) (u : H₁.verts), u.1 ∈ H₁.inc e.1 ↔ (eV u).1 ∈ H₂.inc (eE e).1 := by
    intro e u
    have hback : toE₁ (eE e) = e := (Equiv.ofBijective toE₁ hbij).apply_symm_apply e
    have he_eq : e.1 = (eE e).1.toFinset.image Subtype.val := (congrArg Subtype.val hback).symm
    have hH1 : H₁.inc e.1 = e.1 := treeSubHypergraph_inc_of_mem S T e.2
    have hH2 : H₂.inc (eE e).1 = (eE e).1.toFinset := by
      have he2' : (eE e).1 ∈ T.edgeFinset := (SimpleGraph.toMultiHypergraph_edges T) ▸ (eE e).2
      exact SimpleGraph.toMultiHypergraph_inc_of_mem T he2'
    rw [hH1, hH2, he_eq]
    dsimp only [eV]
    simp only [Finset.mem_image]
    exact ⟨fun ⟨z, hz, hzu⟩ ↦ (Subtype.ext hzu) ▸ hz, fun hu ↦ ⟨u, hu, rfl⟩⟩
  rw [isMarkedPeelable_iff] at hpeel2 ⊢
  intro u hu _
  obtain ⟨i, hi⟩ := hpeel2 (eV ⟨u, hu⟩).1 (eV ⟨u, hu⟩).2 (Finset.notMem_empty _)
  refine ⟨i, hasPeelLevel_iff.mpr ⟨?_, ?_⟩⟩
  · exact (markedPeelIter_iso_iff H₁ H₂ eV eE hinc i).1 ⟨u, hu⟩ |>.mpr (hasPeelLevel_iff.mp hi).1
  · intro hm
    exact (hasPeelLevel_iff.mp hi).2 ((markedPeelIter_iso_iff H₁ H₂ eV eE hinc (i + 1)).1 ⟨u, hu⟩
      |>.mp hm)

/-- Unified subcritical expectation bound: if a `[0, 1]`-valued edge failure probability
`badProb H e N` is uniformly `≤ δ` for all `N ≥ N₀(s, eMax, δ)` whenever `e` has an endpoint
inside a peelable marked subhypergraph of size `≤ (s, eMax)`, then its average over random
`(H, e)` in `H^k_{n, ⌊λn⌋}` is `≤ ε` for all `n, N ≥ M₀`. -/
private lemma subcritical_badProb_expect_le {k : ℕ} (hk : 2 ≤ k) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < peelabilityThreshold k)
    (badProb : ∀ {n : ℕ}, TauCeti.UniformHypergraph k (Fin n) → Finset (Fin n) → ℕ → ℝ)
    (hbad_le1 : ∀ {n : ℕ} (H : TauCeti.UniformHypergraph k (Fin n)) (e : Finset (Fin n)) (N : ℕ),
      0 ≤ badProb H e N ∧ badProb H e N ≤ 1)
    (hbad_peel : ∀ (s eMax : ℕ) {δ : ℝ}, 0 < δ → ∃ N₀ : ℕ, ∀ {n : ℕ}
      (H : TauCeti.UniformHypergraph k (Fin n))
      (H' : MultiHypergraph (Fin n) (Finset (Fin n))) (W₀ : Finset (Fin n))
      (e : Finset (Fin n)) (v : Fin n),
      e ∈ H.edges → v ∈ e →
      H'.verts.card ≤ s → H'.edges.card ≤ eMax →
      H'.edges ⊆ H.edges →
      (∀ e' ∈ H'.edges, H'.inc e' = e') →
      v ∈ W₀ → v ∈ H'.verts →
      (∀ u ∈ W₀, ∀ e' ∈ H.edges, u ∈ e' → e' ∈ H'.edges) →
      IsMarkedPeelable H' (H'.verts \ W₀) →
      (∀ u ∈ H'.verts, u ∉ H'.verts \ W₀ → ∃ e' ∈ H'.edges, u ∈ H'.inc e') →
      ∀ N ≥ N₀, badProb H e N ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ n ≥ M₀, ∀ N ≥ M₀,
      1 ≤ Nat.floor (lam * (n : ℝ)) ∧ Nat.floor (lam * (n : ℝ)) ≤ n.choose k ∧
      finsetExpect (erHypergraphs k n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ finsetExpect H.edges (fun e ↦ badProb H e N)) ≤ ε := by
  classical
  have hev_dom : ∀ᶠ n : ℕ in atTop,
      k ≤ n ∧ 1 ≤ Nat.floor (lam * (n : ℝ)) ∧
      Nat.floor (lam * (n : ℝ)) ≤ n.choose k ∧
      (lam / 2) * (n : ℝ) ≤ (Nat.floor (lam * (n : ℝ)) : ℝ) := by
    have hM_div : Tendsto (fun n : ℕ ↦ (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ) ^ k)
        atTop (𝓝 0) := by
      have hle : ∀ᶠ n : ℕ in atTop,
          (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ) ^ k ≤ lam / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ k :=
          pow_le_pow_right₀ (by exact_mod_cast hn) hk
        have hfl : (Nat.floor (lam * (n : ℝ)) : ℝ) ≤ lam * (n : ℝ) := Nat.floor_le (by positivity)
        rw [div_le_div_iff₀ (pow_pos hn_pos k) hn_pos]
        nlinarith [sq (n : ℝ)]
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hle
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hsub : Tendsto (fun n : ℕ ↦
        ((n.choose k : ℝ) - (Nat.floor (lam * (n : ℝ)) : ℝ)) / (n : ℝ) ^ k)
        atTop (𝓝 (1 / (k.factorial : ℝ))) := by
      simpa [sub_div, sub_zero] using (tendsto_choose_div_pow k).sub hM_div
    have hpos := hsub.eventually
      (Ioi_mem_nhds (by positivity : (0 : ℝ) < 1 / (k.factorial : ℝ)))
    filter_upwards [hpos, eventually_ge_atTop (max k (Nat.ceil (2 / lam) + 2))] with n hp hn
    have hk_le : k ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlt : (Nat.floor (lam * (n : ℝ)) : ℝ) < (n.choose k : ℝ) := by
      have := (div_pos_iff_of_pos_right (pow_pos hn_pos k)).mp hp; linarith
    have hc : 2 / lam ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (2 / lam) ≤ n by
        have := (le_max_right k _).trans hn; omega))
    have h2_le : 2 ≤ lam * (n : ℝ) := by have := (div_le_iff₀ hlam0).mp hc; linarith
    have hfl1 := Nat.sub_one_lt_floor (lam * (n : ℝ))
    refine ⟨hk_le, ?_, by exact_mod_cast hlt.le, by linarith⟩
    rw [Nat.one_le_iff_ne_zero]
    intro hz
    have : (Nat.floor (lam * (n : ℝ)) : ℝ) = 0 := by exact_mod_cast hz
    linarith
  rw [Filter.eventually_atTop] at hev_dom
  obtain ⟨n_dom, hn_dom⟩ := hev_dom
  by_cases hk2 : k = 2
  · -- Case `k = 2`: isolated bounded tree components (`erGraph_subcritical_edge_in_bounded_tree`).
    subst hk2
    rw [peelabilityThreshold_two] at hlam
    obtain ⟨K, n₁, hn₁⟩ := erGraph_subcritical_edge_in_bounded_tree hlam0 hlam (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := hbad_peel K (2 ^ K) (half_pos hε)
    refine ⟨max (max 1 n_dom) (max n₁ N₀),
      (le_max_left 1 n_dom).trans (le_max_left _ _), fun n hn N hN ↦ ?_⟩
    have hnd : n_dom ≤ n := (le_max_right 1 n_dom).trans ((le_max_left _ _).trans hn)
    have hn1 : n₁ ≤ n := (le_max_left n₁ N₀).trans ((le_max_right _ _).trans hn)
    have hN0 : N₀ ≤ N := (le_max_right n₁ N₀).trans ((le_max_right _ _).trans hN)
    obtain ⟨_, hM1, hMch, _⟩ := hn_dom n hnd
    refine ⟨hM1, hMch, ?_⟩
    set M := Nat.floor (lam * (n : ℝ))
    have hH_le : ∀ H ∈ erHypergraphs 2 n M,
        finsetExpect H.edges (fun e ↦ badProb H e N) ≤
          ε / 2 + finsetProb H.edges (fun e ↦ ¬ edgeInBoundedTree H K e) := by
      intro H hH
      have hHe_ne : H.edges.Nonempty :=
        Finset.card_pos.mp (by rw [mem_erHypergraphs_iff.mp hH]; omega)
      have hpoint : ∀ e ∈ H.edges, badProb H e N ≤
          ε / 2 + if ¬ edgeInBoundedTree H K e then (1 : ℝ) else 0 := by
        intro e heH
        by_cases htr : edgeInBoundedTree H K e
        · simp only [htr, not_true_eq_false, ↓reduceIte, add_zero]
          obtain ⟨S, T, h2, hSK, hiso, heT⟩ := htr
          have he_ne : e.Nonempty := Finset.card_pos.mp (by rw [H.edge_card e heH]; omega)
          obtain ⟨v, hv_e⟩ := he_ne
          have hvS : v ∈ S := subset_of_mem_treeEdgeSet heT hv_e
          let H' := treeSubHypergraph S T
          have hH'_edges_card : H'.edges.card ≤ 2 ^ K := by
            have hsubP : treeEdgeSet S T ⊆ S.powerset := fun e' he' ↦
              Finset.mem_powerset.mpr (subset_of_mem_treeEdgeSet he')
            calc (treeEdgeSet S T).card ≤ S.powerset.card := Finset.card_le_card hsubP
              _ = 2 ^ S.card := Finset.card_powerset S
              _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hSK
          have hni : ∀ u ∈ H'.verts, u ∉ H'.verts \ S → ∃ e' ∈ H'.edges, u ∈ H'.inc e' := by
            intro u hu _
            have hT_ne : T.edgeFinset.Nonempty := by
              have hSc : 1 ≤ S.card - 1 := by omega
              have hcardT := card_treeEdgeSet_of_isTree hiso.1
              have he_pos : 0 < (treeEdgeSet S T).card := by omega
              obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp he_pos
              obtain ⟨a, b, hab, _⟩ := mem_treeEdgeSet_iff.mp he₀
              exact ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab⟩
            obtain ⟨e₀, he₀⟩ := hT_ne
            rcases e₀ with ⟨a, b⟩
            have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he₀
            by_cases hua : (⟨u, hu⟩ : S) = a
            · have heab : ({a.1, b.1} : Finset (Fin n)) ∈ treeEdgeSet S T :=
                mem_treeEdgeSet_iff.mpr ⟨a, b, hab, rfl⟩
              refine ⟨{a.1, b.1}, heab, ?_⟩
              rw [treeSubHypergraph_inc_of_mem S T heab]
              have : u = a.1 := congrArg Subtype.val hua
              simp [this]
            · obtain ⟨p⟩ := hiso.1.1 ⟨u, hu⟩ a
              cases p with
              | nil => exact absurd rfl hua
              | @cons _ w _ huw _ =>
                have heuw : ({u, w.1} : Finset (Fin n)) ∈ treeEdgeSet S T :=
                  mem_treeEdgeSet_iff.mpr ⟨⟨u, hu⟩, w, huw, rfl⟩
                refine ⟨{u, w.1}, heuw, ?_⟩
                rw [treeSubHypergraph_inc_of_mem S T heuw]
                simp
          have hsdiff : H'.verts \ S = ∅ := Finset.sdiff_self S
          exact hN₀ H H' S e v heH hv_e hSK hH'_edges_card hiso.2.1
            (fun e' he' ↦ treeSubHypergraph_inc_of_mem S T he')
            hvS hvS
            (fun u hu e' he' hu_e' ↦ hiso.2.2 e' he' ⟨u, Finset.mem_inter.mpr ⟨hu_e', hu⟩⟩)
            (hsdiff ▸ isMarkedPeelable_treeSubHypergraph S T hiso.1) hni N hN0
        · simp only [htr, not_false_eq_true, ↓reduceIte]
          have := (hbad_le1 H e N).2; linarith
      rw [finsetExpect_eq_div, finsetProb_eq_div, Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have hcard_pos : (0 : ℝ) < (H.edges.card : ℝ) := by exact_mod_cast hHe_ne.card_pos
      calc (∑ e ∈ H.edges, badProb H e N) / (H.edges.card : ℝ)
          ≤ (∑ e ∈ H.edges, (ε / 2 + if ¬ edgeInBoundedTree H K e then (1 : ℝ) else 0)) /
              (H.edges.card : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpoint) hcard_pos.le
        _ = ε / 2 + (∑ e ∈ H.edges, if ¬ edgeInBoundedTree H K e then (1 : ℝ) else 0) /
              (H.edges.card : ℝ) := by
            rw [Finset.sum_add_distrib, add_div, Finset.sum_const, nsmul_eq_mul,
              mul_div_cancel_left₀ _ hcard_pos.ne']
    have hℋ_ne : (erHypergraphs 2 n M).Nonempty :=
      Finset.card_pos.mp (by rw [card_erHypergraphs]; exact Nat.choose_pos hMch)
    have hℋ_pos : (0 : ℝ) < ((erHypergraphs 2 n M).card : ℝ) := by exact_mod_cast hℋ_ne.card_pos
    have havg : finsetExpect (erHypergraphs 2 n M)
        (fun H ↦ finsetExpect H.edges (fun e ↦ badProb H e N)) ≤
        ε / 2 + finsetExpect (erHypergraphs 2 n M)
          (fun H ↦ finsetProb H.edges (fun e ↦ ¬ edgeInBoundedTree H K e)) := by
      rw [finsetExpect_eq_div, finsetExpect_eq_div]
      calc (∑ H ∈ erHypergraphs 2 n M, finsetExpect H.edges (fun e ↦ badProb H e N)) /
              ((erHypergraphs 2 n M).card : ℝ)
          ≤ (∑ H ∈ erHypergraphs 2 n M,
              (ε / 2 + finsetProb H.edges (fun e ↦ ¬ edgeInBoundedTree H K e))) /
              ((erHypergraphs 2 n M).card : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hH_le) hℋ_pos.le
        _ = _ := by
            rw [Finset.sum_add_distrib, add_div, Finset.sum_const, nsmul_eq_mul,
              mul_div_cancel_left₀ _ hℋ_pos.ne']
    have hcomp : finsetExpect (erHypergraphs 2 n M)
        (fun H ↦ finsetProb H.edges (fun e ↦ ¬ edgeInBoundedTree H K e)) =
        1 - finsetExpect (erHypergraphs 2 n M)
          (fun H ↦ finsetProb H.edges (edgeInBoundedTree H K)) := by
      rw [finsetExpect_eq_div, finsetExpect_eq_div]
      have hterm : ∀ H ∈ erHypergraphs 2 n M,
          finsetProb H.edges (fun e ↦ ¬ edgeInBoundedTree H K e) =
          1 - finsetProb H.edges (edgeInBoundedTree H K) := fun H hH ↦
        finsetProb_not (Finset.card_pos.mp (by rw [mem_erHypergraphs_iff.mp hH]; omega)) _
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sub_div, Finset.sum_const,
        nsmul_eq_mul, mul_one, div_self hℋ_pos.ne']
    have hgood := hn₁ n hn1
    linarith
  · -- Case `k ≥ 3`: Molloy Lemma 7 + local ball tail + Cauchy–Schwarz degree-bias transfer.
    have hk3 : 3 ≤ k := by omega
    set C : ℝ := 2 / ((k : ℝ) * lam) + 1
    have hC_pos : 0 < C := by positivity
    set η_v : ℝ := (ε / 2) ^ 2 / (2 * C)
    have hη_pos : 0 < η_v := by positivity
    obtain ⟨R, n₁, hn₁⟩ := molloy_peeling_level_bounded hk3 hlam0 hlam hη_pos
    obtain ⟨s, hs_ball⟩ := ball_card_tail_le hk hlam0 (R + 1) hη_pos
    obtain ⟨N₀, hN₀⟩ := hbad_peel s (2 ^ s) (half_pos hε)
    refine ⟨max (max 1 n_dom) (max n₁ N₀),
      (le_max_left 1 n_dom).trans (le_max_left _ _), fun n hn N hN ↦ ?_⟩
    have hnd : n_dom ≤ n := (le_max_right 1 n_dom).trans ((le_max_left _ _).trans hn)
    have hn1 : n₁ ≤ n := (le_max_left n₁ N₀).trans ((le_max_right _ _).trans hn)
    have hN0 : N₀ ≤ N := (le_max_right n₁ N₀).trans ((le_max_right _ _).trans hN)
    obtain ⟨hkn, hM1, hMch, hM_lo⟩ := hn_dom n hnd
    refine ⟨hM1, hMch, ?_⟩
    set M := Nat.floor (lam * (n : ℝ))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hℋ_ne : (erHypergraphs k n M).Nonempty :=
      Finset.card_pos.mp (by rw [card_erHypergraphs]; exact Nat.choose_pos hMch)
    have hℋ_pos : (0 : ℝ) < ((erHypergraphs k n M).card : ℝ) := by exact_mod_cast hℋ_ne.card_pos
    let BadV : TauCeti.UniformHypergraph k (Fin n) → Fin n → Prop := fun H v ↦
      ¬ ((∃ i ≤ R, hasPeelLevel (uniformHypergraphToMulti H) ∅ v i) ∧
         (hgDistLe (uniformHypergraphToMulti H) v (R + 1)).card ≤ s)
    have hbadV_le : finsetExpect (erHypergraphs k n M)
        (fun H ↦ finsetProb (Finset.univ : Finset (Fin n)) (BadV H)) ≤ 2 * η_v := by
      have hH_pt : ∀ H ∈ erHypergraphs k n M,
          finsetProb (Finset.univ : Finset (Fin n)) (BadV H) ≤
          (1 - finsetProb (Finset.univ : Finset (Fin n))
            (fun v ↦ ∃ i ≤ R, hasPeelLevel (uniformHypergraphToMulti H) ∅ v i)) +
          finsetProb (Finset.univ : Finset (Fin n))
            (fun v ↦ s < (hgDistLe (uniformHypergraphToMulti H) v (R + 1)).card) := by
        intro H _
        have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega)
        rw [← finsetProb_not huniv_ne]
        refine (finsetProb_mono _ fun v _ hbad ↦ ?_).trans (finsetProb_or_le _ _ _)
        dsimp only [BadV] at hbad
        by_contra hnot
        push Not at hnot
        exact hbad hnot
      have hsum_le : finsetExpect (erHypergraphs k n M)
            (fun H ↦ finsetProb (Finset.univ : Finset (Fin n)) (BadV H)) ≤
          (1 - finsetExpect (erHypergraphs k n M)
            (fun H ↦ finsetProb (Finset.univ : Finset (Fin n))
              (fun v ↦ ∃ i ≤ R, hasPeelLevel (uniformHypergraphToMulti H) ∅ v i))) +
          finsetExpect (erHypergraphs k n M)
            (fun H ↦ finsetProb (Finset.univ : Finset (Fin n))
              (fun v ↦ s < (hgDistLe (uniformHypergraphToMulti H) v (R + 1)).card)) := by
        rw [finsetExpect_eq_div, finsetExpect_eq_div, finsetExpect_eq_div]
        calc (∑ H ∈ erHypergraphs k n M,
                finsetProb (Finset.univ : Finset (Fin n)) (BadV H)) /
                ((erHypergraphs k n M).card : ℝ)
            ≤ (∑ H ∈ erHypergraphs k n M,
                ((1 - finsetProb (Finset.univ : Finset (Fin n))
                  (fun v ↦ ∃ i ≤ R, hasPeelLevel (uniformHypergraphToMulti H) ∅ v i)) +
                finsetProb (Finset.univ : Finset (Fin n))
                  (fun v ↦ s < (hgDistLe (uniformHypergraphToMulti H) v (R + 1)).card))) /
                ((erHypergraphs k n M).card : ℝ) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum hH_pt) hℋ_pos.le
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_div, sub_div,
                Finset.sum_const, nsmul_eq_mul, mul_one, div_self hℋ_pos.ne']
      have h1 := hn₁ n hn1
      have h2 := hs_ball n hkn hMch
      linarith
    have hedgeV_le : finsetExpect (erHypergraphs k n M)
        (fun H ↦ finsetExpect H.edges (fun e ↦ finsetProb e (BadV H))) ≤ ε / 2 := by
      have hcs := prob_randomEdgeVertex_le_sqrt hk hkn hM1 hMch BadV
      have hfac : (n : ℝ) / ((k : ℝ) * (M : ℝ)) + 1 ≤ C := by
        dsimp only [C]
        have h1 : (n : ℝ) / ((k : ℝ) * (M : ℝ)) ≤ 2 / ((k : ℝ) * lam) := by
          rw [div_le_div_iff₀ (mul_pos hk_pos hM_pos) (mul_pos hk_pos hlam0)]
          nlinarith
        linarith
      have hprod_le : ((n : ℝ) / ((k : ℝ) * (M : ℝ)) + 1) *
            finsetExpect (erHypergraphs k n M)
              (fun H ↦ finsetProb (Finset.univ : Finset (Fin n)) (BadV H)) ≤
            (ε / 2) ^ 2 := by
        have hnn : 0 ≤ finsetExpect (erHypergraphs k n M)
            (fun H ↦ finsetProb (Finset.univ : Finset (Fin n)) (BadV H)) := by
          rw [finsetExpect_eq_div]
          exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ finsetProb_nonneg _ _) hℋ_pos.le
        calc _ ≤ C * (2 * η_v) := mul_le_mul hfac hbadV_le hnn hC_pos.le
          _ = (ε / 2) ^ 2 := by dsimp only [η_v]; field_simp [hC_pos.ne']
      have hsqrt : Real.sqrt (((n : ℝ) / ((k : ℝ) * (M : ℝ)) + 1) *
          finsetExpect (erHypergraphs k n M)
            (fun H ↦ finsetProb (Finset.univ : Finset (Fin n)) (BadV H))) ≤ ε / 2 := by
        calc _ ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt hprod_le
          _ = ε / 2 := Real.sqrt_sq (by linarith)
      rw [Real.sqrt_mul (by positivity)] at hsqrt
      exact hcs.trans hsqrt
    have hH_le : ∀ H ∈ erHypergraphs k n M,
        finsetExpect H.edges (fun e ↦ badProb H e N) ≤
          ε / 2 + finsetExpect H.edges (fun e ↦ finsetProb e (BadV H)) := by
      intro H hH
      have hHe_ne : H.edges.Nonempty :=
        Finset.card_pos.mp (by rw [mem_erHypergraphs_iff.mp hH]; omega)
      have hHe_pos : (0 : ℝ) < (H.edges.card : ℝ) := by exact_mod_cast hHe_ne.card_pos
      have he_le : ∀ e ∈ H.edges, badProb H e N ≤ ε / 2 + finsetProb e (BadV H) := by
        intro e heH
        have he_card : e.card = k := H.edge_card e heH
        have hv_pt : ∀ v ∈ e, badProb H e N ≤ ε / 2 + if BadV H v then (1 : ℝ) else 0 := by
          intro v hv_e
          by_cases hbv : BadV H v
          · simp only [hbv, ↓reduceIte]
            have := (hbad_le1 H e N).2; linarith
          · simp only [hbv, ↓reduceIte, add_zero]
            dsimp only [BadV] at hbv
            push Not at hbv
            obtain ⟨⟨i, hiR, hlv⟩, hball_le⟩ := hbv
            let Hm := uniformHypergraphToMulti H
            let H' := descendantHypergraph Hm v
            let W₀ := descendantSet Hm v
            have hvHm : v ∈ Hm.verts := by
              rw [uniformHypergraphToMulti_verts]; exact Finset.mem_univ v
            have hvD : v ∈ W₀ := self_mem_descendantSet hvHm
            have he_in_E : e ∈ descendantEdges Hm v :=
              mem_descendantEdges_iff.mpr ⟨(uniformHypergraphToMulti_edges H).symm ▸ heH, v, hvD,
                by rw [uniformHypergraphToMulti_inc_of_mem H heH]; exact hv_e⟩
            have hvV : v ∈ H'.verts :=
              mem_descendantHypergraph_verts_iff.mpr ⟨hvHm, e, he_in_E,
                by rw [uniformHypergraphToMulti_inc_of_mem H heH]; exact hv_e⟩
            have hV_sub : H'.verts ⊆ hgDistLe Hm v (R + 1) :=
              (descendantHypergraph_verts_subset_ball hlv).trans
                (hgDistLe_mono Hm v (Nat.add_le_add_right hiR 1))
            have hV_card : H'.verts.card ≤ s := (Finset.card_le_card hV_sub).trans hball_le
            have hE_sub : H'.edges ⊆ H.edges := fun e' he' ↦ by
              rw [descendantHypergraph_edges] at he'
              exact (uniformHypergraphToMulti_edges H) ▸ (mem_descendantEdges_iff.mp he').1
            have hinc_eq : ∀ e' ∈ H'.edges, H'.inc e' = e' := fun e' he' ↦ by
              have he'D : e' ∈ descendantEdges Hm v := by rwa [descendantHypergraph_edges] at he'
              rw [descendantHypergraph_inc_of_mem he'D,
                uniformHypergraphToMulti_inc_of_mem H (hE_sub he')]
            have hE_card : H'.edges.card ≤ 2 ^ s := by
              have hsubP : H'.edges ⊆ H'.verts.powerset := fun e' he' ↦
                Finset.mem_powerset.mpr (by rw [← hinc_eq e' he']; exact H'.inc_subset_verts he')
              calc H'.edges.card ≤ H'.verts.powerset.card := Finset.card_le_card hsubP
                _ = 2 ^ H'.verts.card := Finset.card_powerset _
                _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hV_card
            have hW₀ : ∀ u ∈ W₀, ∀ e' ∈ H.edges, u ∈ e' → e' ∈ H'.edges :=
              fun u hu e' he' hu_e' ↦ by
              rw [descendantHypergraph_edges]
              exact mem_descendantEdges_iff.mpr ⟨(uniformHypergraphToMulti_edges H).symm ▸ he',
                u, hu, by rw [uniformHypergraphToMulti_inc_of_mem H he']; exact hu_e'⟩
            have hmark_eq : H'.verts \ W₀ = descendantMarked Hm v := by
              ext x; simp [Finset.mem_sdiff, mem_descendantMarked_iff, H', W₀]
            have hpeel : IsMarkedPeelable H' (H'.verts \ W₀) :=
              hmark_eq ▸ descendantHypergraph_peelable hlv
            have hni : ∀ u ∈ H'.verts, u ∉ H'.verts \ W₀ → ∃ e' ∈ H'.edges, u ∈ H'.inc e' := by
              intro u hu _
              obtain ⟨_, e', he', hu_e'⟩ := mem_descendantHypergraph_verts_iff.mp hu
              exact ⟨e', (descendantHypergraph_edges Hm v).symm ▸ he',
                by rw [descendantHypergraph_inc_of_mem he']; exact hu_e'⟩
            exact hN₀ H H' W₀ e v heH hv_e hV_card hE_card hE_sub hinc_eq hvD hvV hW₀ hpeel hni
              N hN0
        rw [finsetProb_eq_div, he_card, Finset.card_filter, Nat.cast_sum]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        change badProb H e N ≤ ε / 2 + (∑ v ∈ e, if BadV H v then (1 : ℝ) else 0) / (k : ℝ)
        have hsum := Finset.sum_le_sum hv_pt
        rw [Finset.sum_const, he_card, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
          he_card, nsmul_eq_mul] at hsum
        calc badProb H e N
            = (k : ℝ) * badProb H e N / (k : ℝ) := (mul_div_cancel_left₀ _ hk_pos.ne').symm
          _ ≤ ((k : ℝ) * (ε / 2) + ∑ v ∈ e, if BadV H v then (1 : ℝ) else 0) / (k : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hk_pos.le
          _ = ε / 2 + (∑ v ∈ e, if BadV H v then (1 : ℝ) else 0) / (k : ℝ) := by
              rw [add_div, mul_div_cancel_left₀ _ hk_pos.ne']
      rw [finsetExpect_eq_div, finsetExpect_eq_div]
      calc (∑ e ∈ H.edges, badProb H e N) / (H.edges.card : ℝ)
          ≤ (∑ e ∈ H.edges, (ε / 2 + finsetProb e (BadV H))) / (H.edges.card : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum he_le) hHe_pos.le
        _ = _ := by
            rw [Finset.sum_add_distrib, add_div, Finset.sum_const, nsmul_eq_mul,
              mul_div_cancel_left₀ _ hHe_pos.ne']
    rw [finsetExpect_eq_div]
    calc (∑ H ∈ erHypergraphs k n M, finsetExpect H.edges (fun e ↦ badProb H e N)) /
            ((erHypergraphs k n M).card : ℝ)
        ≤ (∑ H ∈ erHypergraphs k n M,
            (ε / 2 + finsetExpect H.edges (fun e ↦ finsetProb e (BadV H)))) /
            ((erHypergraphs k n M).card : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hH_le) hℋ_pos.le
      _ = ε / 2 + finsetExpect (erHypergraphs k n M)
            (fun H ↦ finsetExpect H.edges (fun e ↦ finsetProb e (BadV H))) := by
          rw [Finset.sum_add_distrib, add_div, Finset.sum_const, nsmul_eq_mul,
            mul_div_cancel_left₀ _ hℋ_pos.ne', finsetExpect_eq_div]
      _ ≤ ε := by linarith

/-- **Theorem 2 (`\label{theo:subcriti}`, `main.tex:269–272`) — `N`-balanced model**:
for every `k ≥ 2`, `0 < λ < peelabilityThreshold k`, and `ε > 0`, there exists `M₀` such that for
all `n ≥ M₀` and `N ≥ M₀`, a uniformly random edge of `H^k_{n, ⌊λn⌋}` has relative error
`R_e^{(N)} ≤ ε` with probability at least `1 - ε`. -/
theorem subcritical_relError_balanced {k : ℕ} (hk : 2 ≤ k) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < peelabilityThreshold k) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ n ≥ M₀, ∀ N ≥ M₀,
      1 - ε ≤ finsetExpect (erHypergraphs k n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ finsetExpect H.edges (fun e ↦
          balancedModelProb (uniformHypergraphToMulti H) N (fun seq ↦
            relError (uniformHypergraphToMulti H) seq (N * H.edges.card) e ≤ ε))) := by
  let badProb : ∀ {n : ℕ}, TauCeti.UniformHypergraph k (Fin n) → Finset (Fin n) → ℕ → ℝ :=
    fun H e N ↦ balancedModelProb (uniformHypergraphToMulti H) N
      (fun seq ↦ ε ≤ relError (uniformHypergraphToMulti H) seq (N * H.edges.card) e)
  obtain ⟨M₀, _, hM₀⟩ := subcritical_badProb_expect_le hk hlam0 hlam badProb
    (fun H e N ↦ ⟨balancedModelProb_nonneg _ N _,
      by dsimp only [badProb]; rw [balancedModelProb_eq_finsetProb]; exact finsetProb_le_one _ _⟩)
    (fun s eMax {δ} hδ ↦ by
      obtain ⟨N₀, _, hN₀⟩ := subhypergraph_balanced_relError_le s eMax (lt_min hδ hε)
      refine ⟨N₀, fun {n} H H' W₀ e v heH hv_e hs heM hEsub hinc hvW hvV hW₀ hpeel hni N hN ↦ ?_⟩
      have h1 := hN₀ (uniformHypergraphToMulti H) H' W₀ e v
        ((uniformHypergraphToMulti_edges H).symm ▸ heH)
        (by rw [uniformHypergraphToMulti_inc_of_mem H heH]; exact hv_e)
        hs heM (by rw [uniformHypergraphToMulti_edges]; exact hEsub)
        (fun e' he' ↦ by
          rw [hinc e' he', uniformHypergraphToMulti_inc_of_mem H (hEsub he')])
        hvW hvV
        (fun u hu e' he' hu_e' ↦ by
          have he'H : e' ∈ H.edges := (uniformHypergraphToMulti_edges H) ▸ he'
          exact hW₀ u hu e' he'H (by rwa [uniformHypergraphToMulti_inc_of_mem H he'H] at hu_e'))
        hpeel hni N hN
      rw [uniformHypergraphToMulti_edges] at h1
      have hmono : badProb H e N ≤ balancedModelProb (uniformHypergraphToMulti H) N
          (fun seq ↦ min δ ε ≤ relError (uniformHypergraphToMulti H) seq (N * H.edges.card) e) :=
        balancedModelProb_mono _ N fun _ _ h ↦ (min_le_right δ ε).trans h
      exact hmono.trans (h1.trans (min_le_left δ ε)))
    hε
  refine ⟨M₀, fun n hn N hN ↦ ?_⟩
  obtain ⟨hM1, hMch, hbad_le⟩ := hM₀ n hn N hN
  set M := Nat.floor (lam * (n : ℝ))
  have hℋ_ne : (erHypergraphs k n M).Nonempty :=
    Finset.card_pos.mp (by rw [card_erHypergraphs]; exact Nat.choose_pos hMch)
  have hℋ_pos : (0 : ℝ) < ((erHypergraphs k n M).card : ℝ) := by exact_mod_cast hℋ_ne.card_pos
  have hpoint : ∀ H ∈ erHypergraphs k n M,
      1 - finsetExpect H.edges (fun e ↦ badProb H e N) ≤
      finsetExpect H.edges (fun e ↦
        balancedModelProb (uniformHypergraphToMulti H) N (fun seq ↦
          relError (uniformHypergraphToMulti H) seq (N * H.edges.card) e ≤ ε)) := by
    intro H hH
    have hHe_ne : H.edges.Nonempty :=
      Finset.card_pos.mp (by rw [mem_erHypergraphs_iff.mp hH]; omega)
    have hHe_pos : (0 : ℝ) < (H.edges.card : ℝ) := by exact_mod_cast hHe_ne.card_pos
    have he_ge : ∀ e ∈ H.edges, 1 - badProb H e N ≤
        balancedModelProb (uniformHypergraphToMulti H) N (fun seq ↦
          relError (uniformHypergraphToMulti H) seq (N * H.edges.card) e ≤ ε) := by
      intro e _
      have hne_bal : (balancedSeqs (uniformHypergraphToMulti H).edges N).Nonempty :=
        balancedSeqs_nonempty _ N
      have hnot := finsetProb_not hne_bal
        (fun s ↦ ε ≤ relError (uniformHypergraphToMulti H) (seqToList s) (N * H.edges.card) e)
      have hmono : finsetProb (balancedSeqs (uniformHypergraphToMulti H).edges N)
            (fun s ↦ ¬ ε ≤ relError (uniformHypergraphToMulti H) (seqToList s)
              (N * H.edges.card) e) ≤
          balancedModelProb (uniformHypergraphToMulti H) N (fun seq ↦
            relError (uniformHypergraphToMulti H) seq (N * H.edges.card) e ≤ ε) := by
        rw [balancedModelProb_eq_finsetProb]
        exact finsetProb_mono _ fun _ _ h ↦ (not_le.mp h).le
      dsimp only [badProb]
      rw [balancedModelProb_eq_finsetProb]
      linarith
    rw [finsetExpect_eq_div, finsetExpect_eq_div]
    calc 1 - (∑ e ∈ H.edges, badProb H e N) / (H.edges.card : ℝ)
        = (∑ e ∈ H.edges, (1 - badProb H e N)) / (H.edges.card : ℝ) := by
            rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, nsmul_eq_mul, mul_one,
              div_self hHe_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (Finset.sum_le_sum he_ge) hHe_pos.le
  rw [finsetExpect_eq_div]
  have h1 : 1 - finsetExpect (erHypergraphs k n M)
        (fun H ↦ finsetExpect H.edges (fun e ↦ badProb H e N)) ≤
      (∑ H ∈ erHypergraphs k n M,
        finsetExpect H.edges (fun e ↦
          balancedModelProb (uniformHypergraphToMulti H) N (fun seq ↦
            relError (uniformHypergraphToMulti H) seq (N * H.edges.card) e ≤ ε))) /
        ((erHypergraphs k n M).card : ℝ) := by
    rw [finsetExpect_eq_div]
    calc 1 - (∑ H ∈ erHypergraphs k n M, finsetExpect H.edges (fun e ↦ badProb H e N)) /
            ((erHypergraphs k n M).card : ℝ)
        = (∑ H ∈ erHypergraphs k n M, (1 - finsetExpect H.edges (fun e ↦ badProb H e N))) /
            ((erHypergraphs k n M).card : ℝ) := by
            rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, nsmul_eq_mul, mul_one,
              div_self hℋ_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (Finset.sum_le_sum hpoint) hℋ_pos.le
  linarith

/-- **Theorem 2 (`\label{theo:subcriti}`, `main.tex:269–272`) — `N`-uniform model**:
for every `k ≥ 2`, `0 < λ < peelabilityThreshold k`, and `ε > 0`, there exists `M₀` such that for
all `n ≥ M₀` and `N ≥ M₀`, a uniformly random edge of `H^k_{n, ⌊λn⌋}` occurs at least once
(`0 < o_e^{(N)}`) and has relative error `R_e^{(N)} ≤ ε` with probability at least `1 - ε`. -/
theorem subcritical_relError_uniform {k : ℕ} (hk : 2 ≤ k) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < peelabilityThreshold k) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ n ≥ M₀, ∀ N ≥ M₀,
      1 - ε ≤ finsetExpect (erHypergraphs k n (Nat.floor (lam * (n : ℝ))))
        (fun H ↦ finsetExpect H.edges (fun e ↦
          uniformModelProb (uniformHypergraphToMulti H) N (fun seq ↦
            0 < occCount seq (N * H.edges.card) e ∧
            relError (uniformHypergraphToMulti H) seq (N * H.edges.card) e ≤ ε))) := by
  let badProb : ∀ {n : ℕ}, TauCeti.UniformHypergraph k (Fin n) → Finset (Fin n) → ℕ → ℝ :=
    fun H e N ↦ uniformModelProb (uniformHypergraphToMulti H) N (fun seq ↦
      occCount seq (N * H.edges.card) e = 0 ∨
      ε ≤ relError (uniformHypergraphToMulti H) seq (N * H.edges.card) e)
  obtain ⟨M₀, _, hM₀⟩ := subcritical_badProb_expect_le hk hlam0 hlam badProb
    (fun H e N ↦ ⟨uniformModelProb_nonneg _ N _,
      by dsimp only [badProb]; rw [uniformModelProb_eq_finsetProb]; exact finsetProb_le_one _ _⟩)
    (fun s eMax {δ} hδ ↦ by
      obtain ⟨N₀, _, hN₀⟩ := subhypergraph_uniform_relError_le s eMax (lt_min hδ hε)
      refine ⟨N₀, fun {n} H H' W₀ e v heH hv_e hs heM hEsub hinc hvW hvV hW₀ hpeel hni N hN ↦ ?_⟩
      have h1 := hN₀ (uniformHypergraphToMulti H) H' W₀ e v
        ((uniformHypergraphToMulti_edges H).symm ▸ heH)
        (by rw [uniformHypergraphToMulti_inc_of_mem H heH]; exact hv_e)
        hs heM (by rw [uniformHypergraphToMulti_edges]; exact hEsub)
        (fun e' he' ↦ by
          rw [hinc e' he', uniformHypergraphToMulti_inc_of_mem H (hEsub he')])
        hvW hvV
        (fun u hu e' he' hu_e' ↦ by
          have he'H : e' ∈ H.edges := (uniformHypergraphToMulti_edges H) ▸ he'
          exact hW₀ u hu e' he'H (by rwa [uniformHypergraphToMulti_inc_of_mem H he'H] at hu_e'))
        hpeel hni N hN
      rw [uniformHypergraphToMulti_edges] at h1
      have hmono : badProb H e N ≤ uniformModelProb (uniformHypergraphToMulti H) N (fun seq ↦
            occCount seq (N * H.edges.card) e = 0 ∨
            min δ ε ≤ relError (uniformHypergraphToMulti H) seq (N * H.edges.card) e) :=
        uniformModelProb_mono _ N fun _ _ _ h ↦ h.imp id (fun hr ↦ (min_le_right δ ε).trans hr)
      exact hmono.trans (h1.trans (min_le_left δ ε)))
    hε
  refine ⟨M₀, fun n hn N hN ↦ ?_⟩
  obtain ⟨hM1, hMch, hbad_le⟩ := hM₀ n hn N hN
  set M := Nat.floor (lam * (n : ℝ))
  have hℋ_ne : (erHypergraphs k n M).Nonempty :=
    Finset.card_pos.mp (by rw [card_erHypergraphs]; exact Nat.choose_pos hMch)
  have hℋ_pos : (0 : ℝ) < ((erHypergraphs k n M).card : ℝ) := by exact_mod_cast hℋ_ne.card_pos
  have hpoint : ∀ H ∈ erHypergraphs k n M,
      1 - finsetExpect H.edges (fun e ↦ badProb H e N) ≤
      finsetExpect H.edges (fun e ↦
        uniformModelProb (uniformHypergraphToMulti H) N (fun seq ↦
          0 < occCount seq (N * H.edges.card) e ∧
          relError (uniformHypergraphToMulti H) seq (N * H.edges.card) e ≤ ε)) := by
    intro H hH
    have hHe_ne : H.edges.Nonempty :=
      Finset.card_pos.mp (by rw [mem_erHypergraphs_iff.mp hH]; omega)
    have hHe_pos : (0 : ℝ) < (H.edges.card : ℝ) := by exact_mod_cast hHe_ne.card_pos
    have he_ge : ∀ e ∈ H.edges, 1 - badProb H e N ≤
        uniformModelProb (uniformHypergraphToMulti H) N (fun seq ↦
          0 < occCount seq (N * H.edges.card) e ∧
          relError (uniformHypergraphToMulti H) seq (N * H.edges.card) e ≤ ε) := by
      intro e _
      obtain ⟨e₀, he₀⟩ := hHe_ne
      let U : Finset (UniformSeq (uniformHypergraphToMulti H).edges N) := Finset.univ
      have hne_u : U.Nonempty :=
        ⟨fun _ ↦ ⟨e₀, (uniformHypergraphToMulti_edges H).symm ▸ he₀⟩, Finset.mem_univ _⟩
      have hnot := finsetProb_not hne_u (fun s ↦
        occCount (seqToList s) (N * H.edges.card) e = 0 ∨
        ε ≤ relError (uniformHypergraphToMulti H) (seqToList s) (N * H.edges.card) e)
      have hmono : finsetProb U
            (fun s ↦ ¬ (occCount (seqToList s) (N * H.edges.card) e = 0 ∨
              ε ≤ relError (uniformHypergraphToMulti H) (seqToList s) (N * H.edges.card) e)) ≤
          uniformModelProb (uniformHypergraphToMulti H) N (fun seq ↦
            0 < occCount seq (N * H.edges.card) e ∧
            relError (uniformHypergraphToMulti H) seq (N * H.edges.card) e ≤ ε) := by
        rw [uniformModelProb_eq_finsetProb]
        refine finsetProb_mono _ fun _ _ h ↦ ?_
        push Not at h
        exact ⟨Nat.pos_of_ne_zero h.1, h.2.le⟩
      dsimp only [badProb]
      rw [uniformModelProb_eq_finsetProb]
      linarith
    rw [finsetExpect_eq_div, finsetExpect_eq_div]
    calc 1 - (∑ e ∈ H.edges, badProb H e N) / (H.edges.card : ℝ)
        = (∑ e ∈ H.edges, (1 - badProb H e N)) / (H.edges.card : ℝ) := by
            rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, nsmul_eq_mul, mul_one,
              div_self hHe_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (Finset.sum_le_sum he_ge) hHe_pos.le
  rw [finsetExpect_eq_div]
  have h1 : 1 - finsetExpect (erHypergraphs k n M)
        (fun H ↦ finsetExpect H.edges (fun e ↦ badProb H e N)) ≤
      (∑ H ∈ erHypergraphs k n M,
        finsetExpect H.edges (fun e ↦
          uniformModelProb (uniformHypergraphToMulti H) N (fun seq ↦
            0 < occCount seq (N * H.edges.card) e ∧
            relError (uniformHypergraphToMulti H) seq (N * H.edges.card) e ≤ ε))) /
        ((erHypergraphs k n M).card : ℝ) := by
    rw [finsetExpect_eq_div]
    calc 1 - (∑ H ∈ erHypergraphs k n M, finsetExpect H.edges (fun e ↦ badProb H e N)) /
            ((erHypergraphs k n M).card : ℝ)
        = (∑ H ∈ erHypergraphs k n M, (1 - finsetExpect H.edges (fun e ↦ badProb H e N))) /
            ((erHypergraphs k n M).card : ℝ) := by
            rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, nsmul_eq_mul, mul_one,
              div_self hℋ_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (Finset.sum_le_sum hpoint) hℋ_pos.le
  linarith

end SubcriticalRegime

end Papers.arxiv_2203_15496
