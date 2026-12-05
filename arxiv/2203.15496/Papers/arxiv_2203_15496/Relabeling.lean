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

public import Papers.arxiv_2203_15496.PeelingAndTrees
public import Papers.arxiv_2203_15496.SubsequenceLaws

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Size Hypergraph Relabeling and Uniform Subhypergraph Transfer (`arXiv:2203.15496`)

This module supplies the uniform finite-size concentration step shared by the `k = 2` and `k ≥ 3`
subcritical proofs of Theorem 2 (`\label{theo:subcriti}`, Sections 4.2–4.3 of `arXiv:2203.15496`):

- **Hypergraph relabeling invariance**: any finite marked hypergraph `(H, marked, v)` with
  `|V(H)| ≤ s` and `|E(H)| ≤ eMax` is isomorphic to a canonical instance on `Fin r` and `Fin m`
  (`r ≤ s`, `m ≤ eMax`), preserving `markedPeelIter`, `IsMarkedPeelable`, `cuMarkedCounter`,
  `balancedModelProb`, and `uniformModelProb`.
- **Uniform `N₀(s, eMax, ε)` bounds** (`uniform_peelable_balanced_N0`,
  `uniform_peelable_uniform_N0`): taking a finite supremum over canonical instances turns Lemma 5
  (`marked_peelable_counter_tendsto_{balanced,uniform}`) into a single `N₀` independent of `H`.
- **Ambient subhypergraph relative-error bounds** (`subhypergraph_balanced_relError_le`,
  `subhypergraph_uniform_relError_le`): combine Lemma 8 (`cu_monotone_subhypergraph`),
  `balancedModelProb_filter_eq`, `binomial_chebyshev_finsetProb`, and `uniform_filterSeq_transfer`
  to bound `P(R_e^{(N)} ≥ ε)` (and `o_e^{(N)} = 0` in the `N`-uniform model) purely in terms of
  the size `(s, eMax)` of a peelable marked subhypergraph `H'` around an endpoint `v ∈ e`,
  completely independent of the ambient hypergraph size.
-/

public section

namespace Papers.arxiv_2203_15496

open Finset Filter Topology

section Relabeling

/-- Canonical hypergraph on `Fin r` vertices and `Fin m` edges determined by an incidence map. -/
private def canonHypergraph {r m : ℕ} (incFun : Fin m → Finset (Fin r)) :
    MultiHypergraph (Fin r) (Fin m) where
  verts := Finset.univ
  edges := Finset.univ
  inc := incFun
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem e he := absurd (Finset.mem_univ e) he

/-- Finite index type of all canonical marked hypergraphs with at most `s` vertices, at most
`eMax` edges, and a distinguished vertex. -/
private abbrev CanonicalMarkedInst (s eMax : ℕ) :=
  Σ (r : Fin (s + 1)) (m : Fin (eMax + 1)),
    (Fin m.1 → Finset (Fin r.1)) × Finset (Fin r.1) × Fin r.1

private lemma markedPeelIter_relabel_iff {V E : Type*} {r m : ℕ}
    (H : MultiHypergraph V E) (marked : Finset V)
    (eV : H.verts ≃ Fin r) (eE : H.edges ≃ Fin m)
    (incFun : Fin m → Finset (Fin r))
    (hinc : ∀ (e : H.edges) (u : H.verts), u.1 ∈ H.inc e.1 ↔ eV u ∈ incFun (eE e))
    (marked' : Finset (Fin r))
    (hmark : ∀ (u : H.verts), u.1 ∈ marked ↔ eV u ∈ marked') :
    ∀ t : ℕ,
      (∀ u : H.verts, u.1 ∈ (markedPeelIter H marked t).verts ↔
        eV u ∈ (markedPeelIter (canonHypergraph incFun) marked' t).verts) ∧
      (∀ e : H.edges, e.1 ∈ (markedPeelIter H marked t).edges ↔
        eE e ∈ (markedPeelIter (canonHypergraph incFun) marked' t).edges) := by
  classical
  set Hc := canonHypergraph incFun
  intro t
  induction t with
  | zero =>
    refine ⟨fun u ↦ ?_, fun e ↦ ?_⟩
    · simp only [markedPeelIter_zero, Hc, canonHypergraph, Finset.mem_univ, iff_true]
      exact u.2
    · simp only [markedPeelIter_zero, Hc, canonHypergraph, Finset.mem_univ, iff_true]
      exact e.2
  | succ t ih =>
    have hdeg : ∀ u : H.verts,
        (markedPeelIter H marked t).degree u.1 =
          (markedPeelIter Hc marked' t).degree (eV u) := by
      intro u
      rw [MultiHypergraph.degree_def, MultiHypergraph.degree_def]
      refine Finset.card_bij
        (fun e he ↦ eE ⟨e, (isSubhypergraph_markedPeelIter H marked t).2.1
          (MultiHypergraph.mem_incEdges_iff.mp he).1⟩)
        (fun e he ↦ ?_)
        (fun e₁ h1 e₂ h2 heq ↦ ?_)
        (fun j hj ↦ ?_)
      · rw [MultiHypergraph.mem_incEdges_iff] at he ⊢
        have heH : e ∈ H.edges := (isSubhypergraph_markedPeelIter H marked t).2.1 he.1
        have he' : eE ⟨e, heH⟩ ∈ (markedPeelIter Hc marked' t).edges := (ih.2 ⟨e, heH⟩).mp he.1
        refine ⟨he', ?_⟩
        rw [(isSubhypergraph_markedPeelIter Hc marked' t).2.2 he']
        have hu_inc : u.1 ∈ H.inc e := by
          have he2 := he.2
          rwa [(isSubhypergraph_markedPeelIter H marked t).2.2 he.1] at he2
        exact (hinc ⟨e, heH⟩ u).mp hu_inc
      · exact congrArg Subtype.val (eE.injective heq)
      · rw [MultiHypergraph.mem_incEdges_iff] at hj
        let e : H.edges := eE.symm j
        have he_t : e.1 ∈ (markedPeelIter H marked t).edges :=
          (ih.2 e).mpr (by simpa [e] using hj.1)
        have hu_inc : u.1 ∈ (markedPeelIter H marked t).inc e.1 := by
          rw [(isSubhypergraph_markedPeelIter H marked t).2.2 he_t, hinc e u]
          have hje : eE e = j := eE.apply_symm_apply j
          rw [hje]
          have hj2 := hj.2
          rw [(isSubhypergraph_markedPeelIter Hc marked' t).2.2 hj.1] at hj2
          exact hj2
        exact ⟨e.1, MultiHypergraph.mem_incEdges_iff.mpr ⟨he_t, hu_inc⟩, by simp [e]⟩
    have hv_succ : ∀ u : H.verts,
        u.1 ∈ (markedPeelIter H marked (t + 1)).verts ↔
          eV u ∈ (markedPeelIter Hc marked' (t + 1)).verts := by
      intro u
      rw [markedPeelIter_succ, markedPeelIter_succ, mem_markedPeelStep_verts_iff,
        mem_markedPeelStep_verts_iff, ih.1 u, hmark u, hdeg u]
    refine ⟨hv_succ, fun e ↦ ?_⟩
    rw [markedPeelIter_succ, markedPeelIter_succ, mem_markedPeelStep_edges_iff,
      mem_markedPeelStep_edges_iff, ih.2 e]
    refine and_congr_right fun he_c ↦ ?_
    have he_t : e.1 ∈ (markedPeelIter H marked t).edges := (ih.2 e).mpr he_c
    rw [(isSubhypergraph_markedPeelIter H marked t).2.2 he_t,
      (isSubhypergraph_markedPeelIter Hc marked' t).2.2 he_c]
    constructor
    · intro hall x hx
      let u : H.verts := eV.symm x
      have hx' : x ∈ incFun (eE e) := hx
      have hu_inc : u.1 ∈ H.inc e.1 := (hinc e u).mpr (by simpa [u] using hx')
      have h1 : u.1 ∈ (markedPeelIter H marked (t + 1)).verts := by
        rw [markedPeelIter_succ]; exact hall u.1 hu_inc
      have h2 := (hv_succ u).mp h1
      rw [markedPeelIter_succ] at h2
      simpa [u] using h2
    · intro hall u hu
      have huV : u ∈ H.verts := H.inc_subset_verts e.2 hu
      have h1 : eV ⟨u, huV⟩ ∈ (markedPeelIter Hc marked' (t + 1)).verts := by
        rw [markedPeelIter_succ]
        exact hall (eV ⟨u, huV⟩) ((hinc e ⟨u, huV⟩).mp hu)
      have h2 := (hv_succ ⟨u, huV⟩).mpr h1
      rwa [markedPeelIter_succ] at h2

private lemma isMarkedPeelable_relabel {V E : Type*} {r m : ℕ}
    (H : MultiHypergraph V E) (marked : Finset V)
    (eV : H.verts ≃ Fin r) (eE : H.edges ≃ Fin m)
    (incFun : Fin m → Finset (Fin r))
    (hinc : ∀ (e : H.edges) (u : H.verts), u.1 ∈ H.inc e.1 ↔ eV u ∈ incFun (eE e))
    (marked' : Finset (Fin r))
    (hmark : ∀ (u : H.verts), u.1 ∈ marked ↔ eV u ∈ marked')
    (hpeel : IsMarkedPeelable H marked) :
    IsMarkedPeelable (canonHypergraph incFun) marked' := by
  rw [isMarkedPeelable_iff] at hpeel ⊢
  intro x _ hx_unm
  let u : H.verts := eV.symm x
  have hu_unm : u.1 ∉ marked := fun hm ↦ hx_unm (by simpa [u] using (hmark u).mp hm)
  obtain ⟨i, hi⟩ := hpeel u.1 u.2 hu_unm
  refine ⟨i, hasPeelLevel_iff.mpr ⟨?_, ?_⟩⟩
  · have h1 := (markedPeelIter_relabel_iff H marked eV eE incFun hinc marked' hmark i).1 u
    simpa [u] using h1.mp (hasPeelLevel_iff.mp hi).1
  · have h2 := (markedPeelIter_relabel_iff H marked eV eE incFun hinc marked' hmark (i + 1)).1 u
    intro hmem
    exact (hasPeelLevel_iff.mp hi).2 (h2.mpr (by simpa [u] using hmem))

private lemma cuMarkedState_relabel {V E : Type*} {r m : ℕ}
    (H : MultiHypergraph V E) (marked : Finset V)
    (eV : H.verts ≃ Fin r) (eE : H.edges ≃ Fin m)
    (incFun : Fin m → Finset (Fin r))
    (hinc : ∀ (e : H.edges) (u : H.verts), u.1 ∈ H.inc e.1 ↔ eV u ∈ incFun (eE e))
    (marked' : Finset (Fin r))
    (hmark : ∀ (u : H.verts), u.1 ∈ marked ↔ eV u ∈ marked')
    (L : List H.edges) :
    ∀ t ≤ L.length, ∀ u : H.verts,
      cuMarkedState H marked (L.map Subtype.val) t u.1 =
        cuMarkedState (canonHypergraph incFun) marked' (L.map eE) t (eV u) := by
  intro t
  induction t with
  | zero =>
    intro _ u
    by_cases hu : u.1 ∈ marked
    · rw [cuMarkedState_eq_top H marked _ 0 hu,
        cuMarkedState_eq_top (canonHypergraph incFun) marked' _ 0 ((hmark u).mp hu)]
    · have hu' : eV u ∉ marked' := fun h ↦ hu ((hmark u).mpr h)
      rw [← coe_cuMarkedCounter H marked _ 0 hu,
        ← coe_cuMarkedCounter (canonHypergraph incFun) marked' _ 0 hu',
        cuMarkedCounter_zero H marked _ hu,
        cuMarkedCounter_zero (canonHypergraph incFun) marked' _ hu']
  | succ t ih =>
    intro ht u
    have ht1 : t < (L.map Subtype.val).length := by simp; omega
    have ht2 : t < (L.map eE).length := by simp; omega
    have htL : t < L.length := by omega
    have hih := ih (Nat.le_of_succ_le ht)
    rw [cuMarkedState_succ H marked _ ht1,
      cuMarkedState_succ (canonHypergraph incFun) marked' _ ht2]
    have hg1 : (L.map Subtype.val)[t] = (L[t]).1 := by simp
    have hg2 : (L.map eE)[t] = eE L[t] := by simp
    rw [hg1, hg2]
    have hmin : edgeMinMarked H (cuMarkedState H marked (L.map Subtype.val) t) (L[t]).1 =
        edgeMinMarked (canonHypergraph incFun)
          (cuMarkedState (canonHypergraph incFun) marked' (L.map eE) t) (eE L[t]) := by
      refine le_antisymm ?_ ?_
      · rw [le_edgeMinMarked_iff]
        intro x hx
        let w : H.verts := eV.symm x
        have hx' : x ∈ incFun (eE L[t]) := hx
        have hw_inc : w.1 ∈ H.inc (L[t]).1 := (hinc L[t] w).mpr (by simpa [w] using hx')
        have heqw : cuMarkedState H marked (L.map Subtype.val) t w.1 =
            cuMarkedState (canonHypergraph incFun) marked' (L.map eE) t x := by
          simpa [w] using hih w
        rw [← heqw]
        exact edgeMinMarked_le hw_inc
      · rw [le_edgeMinMarked_iff]
        intro w hw
        have hwV : w ∈ H.verts := H.inc_subset_verts (L[t]).2 hw
        rw [hih ⟨w, hwV⟩]
        exact edgeMinMarked_le ((hinc L[t] ⟨w, hwV⟩).mp hw)
    have hcond :
        (u.1 ∈ H.inc (L[t]).1 ∧
          cuMarkedState H marked (L.map Subtype.val) t u.1 =
            edgeMinMarked H (cuMarkedState H marked (L.map Subtype.val) t) (L[t]).1) ↔
        (eV u ∈ (canonHypergraph incFun).inc (eE L[t]) ∧
          cuMarkedState (canonHypergraph incFun) marked' (L.map eE) t (eV u) =
            edgeMinMarked (canonHypergraph incFun)
              (cuMarkedState (canonHypergraph incFun) marked' (L.map eE) t) (eE L[t])) := by
      rw [hinc L[t] u, hih u, hmin]; rfl
    by_cases hc : u.1 ∈ H.inc (L[t]).1 ∧
        cuMarkedState H marked (L.map Subtype.val) t u.1 =
          edgeMinMarked H (cuMarkedState H marked (L.map Subtype.val) t) (L[t]).1
    · have hc' := hcond.mp hc
      rw [cuStepMarked_of_min H _ hc.1 hc.2,
        cuStepMarked_of_min (canonHypergraph incFun) _ hc'.1 hc'.2, hih u]
    · have hc' : ¬ (eV u ∈ (canonHypergraph incFun).inc (eE L[t]) ∧
          cuMarkedState (canonHypergraph incFun) marked' (L.map eE) t (eV u) =
            edgeMinMarked (canonHypergraph incFun)
              (cuMarkedState (canonHypergraph incFun) marked' (L.map eE) t) (eE L[t])) :=
        fun h ↦ hc (hcond.mpr h)
      rw [cuStepMarked_of_not_min H _ hc,
        cuStepMarked_of_not_min (canonHypergraph incFun) _ hc', hih u]

private lemma cuMarkedCounter_relabel {V E : Type*} {r m N : ℕ}
    (H : MultiHypergraph V E) (marked : Finset V)
    (eV : H.verts ≃ Fin r) (eE : H.edges ≃ Fin m)
    (incFun : Fin m → Finset (Fin r))
    (hinc : ∀ (e : H.edges) (u : H.verts), u.1 ∈ H.inc e.1 ↔ eV u ∈ incFun (eE e))
    (marked' : Finset (Fin r))
    (hmark : ∀ (u : H.verts), u.1 ∈ marked ↔ eV u ∈ marked')
    (hlen : N * (canonHypergraph incFun).edges.card = N * H.edges.card)
    (s : UniformSeq H.edges N) (u : H.verts) (hu_unm : u.1 ∉ marked) :
    let s' : UniformSeq (canonHypergraph incFun).edges N :=
      fun i ↦ ⟨eE (s (Fin.cast hlen i)), Finset.mem_univ _⟩
    cuMarkedCounter H marked (seqToList s) (N * H.edges.card) u.1 =
      cuMarkedCounter (canonHypergraph incFun) marked' (seqToList s')
        (N * (canonHypergraph incFun).edges.card) (eV u) := by
  intro s'
  have hu'_unm : eV u ∉ marked' := fun h ↦ hu_unm ((hmark u).mpr h)
  rw [← Nat.cast_inj (R := ℕ∞), coe_cuMarkedCounter H marked _ _ hu_unm,
    coe_cuMarkedCounter (canonHypergraph incFun) marked' _ _ hu'_unm]
  let L : List H.edges := (List.finRange (N * H.edges.card)).map s
  have hL_len : L.length = N * H.edges.card := by simp [L]
  have hs_eq : seqToList s = L.map Subtype.val := by
    rw [seqToList_eq_map_finRange, List.map_map]; rfl
  have hs'_eq : seqToList s' = L.map eE := by
    rw [seqToList_eq_map_finRange]
    dsimp only [L, s']
    rw [List.map_map]
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
    simp [Function.comp_def]
  rw [hs_eq, hs'_eq, hlen]
  exact cuMarkedState_relabel H marked eV eE incFun hinc marked' hmark L (N * H.edges.card)
    (by omega) u

/-- **Uniform finite-size `N₀` for the `N`-balanced model**:
for every vertex cap `s`, edge cap `eMax`, and `ε > 0`, there exists a single `N₀` working
simultaneously for every finite peelable marked hypergraph `(H, marked)` with `|V(H)| ≤ s` and
`|E(H)| ≤ eMax` and every unmarked non-isolated vertex `v`. -/
theorem uniform_peelable_balanced_N0 (s eMax : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {V E : Type*} (H : MultiHypergraph V E) (marked : Finset V) (v : V),
      H.verts.card ≤ s → H.edges.card ≤ eMax →
      IsMarkedPeelable H marked →
      (∀ u ∈ H.verts, u ∉ marked → ∃ e ∈ H.edges, u ∈ H.inc e) →
      v ∈ H.verts → v ∉ marked →
      ∀ N ≥ N₀,
        balancedModelProb H N (fun seq ↦
          ε ≤ |(cuMarkedCounter H marked seq (N * H.edges.card) v : ℝ) / (N : ℝ) - 1|) ≤ ε := by
  classical
  let Good : CanonicalMarkedInst s eMax → Prop := fun ⟨r, m, incFun, marked', v'⟩ ↦
    IsMarkedPeelable (canonHypergraph incFun) marked' ∧
    (∀ u' : Fin r.1, u' ∉ marked' → ∃ e' : Fin m.1, u' ∈ incFun e') ∧
    v' ∉ marked'
  have hper : ∀ inst : CanonicalMarkedInst s eMax, ∃ N_inst : ℕ,
      Good inst → ∀ N ≥ N_inst,
        balancedModelProb (canonHypergraph inst.2.2.1) N (fun seq ↦
          ε ≤ |(cuMarkedCounter (canonHypergraph inst.2.2.1) inst.2.2.2.1 seq
            (N * (canonHypergraph inst.2.2.1).edges.card) inst.2.2.2.2 : ℝ) /
              (N : ℝ) - 1|) ≤ ε := by
    rintro ⟨r, m, incFun, marked', v'⟩
    by_cases hg : Good ⟨r, m, incFun, marked', v'⟩
    · have htend := marked_peelable_counter_tendsto_balanced (canonHypergraph incFun) marked'
        hg.1 (fun u _ hu ↦ by
          obtain ⟨e', he'⟩ := hg.2.1 u hu
          exact ⟨e', Finset.mem_univ e', he'⟩) (Finset.mem_univ v') hg.2.2 hε
      have hev := htend.eventually (Iio_mem_nhds hε)
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N₁, hN₁⟩ := hev
      exact ⟨N₁, fun _ N hN ↦ (hN₁ N hN).le⟩
    · exact ⟨0, fun h ↦ absurd h hg⟩
  let N_of : CanonicalMarkedInst s eMax → ℕ := fun inst ↦ Classical.choose (hper inst)
  refine ⟨max 1 (Finset.univ.sup N_of), le_max_left _ _,
    fun {V E} H marked v hr_le hm_le hpeel hni hvV hv_unm N hN ↦ ?_⟩
  set r := H.verts.card
  set m := H.edges.card
  let eV : H.verts ≃ Fin r :=
    (Fintype.equivFin ↥H.verts).trans (finCongr (Fintype.card_coe H.verts))
  let eE : H.edges ≃ Fin m :=
    (Fintype.equivFin ↥H.edges).trans (finCongr (Fintype.card_coe H.edges))
  let incFun : Fin m → Finset (Fin r) := fun j ↦
    (H.inc (eE.symm j).1).attach.image fun u ↦ eV ⟨u.1, H.inc_subset_verts (eE.symm j).2 u.2⟩
  let marked' : Finset (Fin r) :=
    (marked ∩ H.verts).attach.image fun u ↦ eV ⟨u.1, (Finset.mem_inter.mp u.2).2⟩
  have hinc : ∀ (e : H.edges) (u : H.verts), u.1 ∈ H.inc e.1 ↔ eV u ∈ incFun (eE e) := by
    intro e u
    dsimp only [incFun]
    rw [eE.symm_apply_apply, Finset.mem_image]
    constructor
    · intro hu
      exact ⟨⟨u.1, hu⟩, Finset.mem_attach _ _, rfl⟩
    · rintro ⟨⟨w, hw⟩, _, heq⟩
      have hwu : (⟨w, H.inc_subset_verts e.2 hw⟩ : H.verts) = u := eV.injective heq
      have : w = u.1 := congrArg Subtype.val hwu
      rwa [← this]
  have hmark : ∀ (u : H.verts), u.1 ∈ marked ↔ eV u ∈ marked' := by
    intro u
    dsimp only [marked']
    rw [Finset.mem_image]
    constructor
    · intro hu
      exact ⟨⟨u.1, Finset.mem_inter.mpr ⟨hu, u.2⟩⟩, Finset.mem_attach _ _, rfl⟩
    · rintro ⟨⟨w, hw⟩, _, heq⟩
      have hwu : (⟨w, (Finset.mem_inter.mp hw).2⟩ : H.verts) = u := eV.injective heq
      have : w = u.1 := congrArg Subtype.val hwu
      rw [← this]
      exact (Finset.mem_inter.mp hw).1
  let inst : CanonicalMarkedInst s eMax :=
    ⟨⟨r, Nat.lt_succ_of_le hr_le⟩, ⟨m, Nat.lt_succ_of_le hm_le⟩, incFun, marked', eV ⟨v, hvV⟩⟩
  have hGood : Good inst := by
    refine ⟨isMarkedPeelable_relabel H marked eV eE incFun hinc marked' hmark hpeel,
      fun u' hu' ↦ ?_, fun hm ↦ hv_unm ((hmark ⟨v, hvV⟩).mpr hm)⟩
    let u : H.verts := eV.symm u'
    have hu_unm : u.1 ∉ marked := fun hm ↦ hu' (by simpa [u] using (hmark u).mp hm)
    obtain ⟨e, heH, hu_e⟩ := hni u.1 u.2 hu_unm
    exact ⟨eE ⟨e, heH⟩, by simpa [u] using (hinc ⟨e, heH⟩ u).mp hu_e⟩
  have hN_ge : N_of inst ≤ N := (Finset.le_sup (f := N_of) (Finset.mem_univ inst)).trans
    ((le_max_right 1 _).trans hN)
  have hcanon_le := Classical.choose_spec (hper inst) hGood N hN_ge
  -- Show `balancedModelProb H N ... = balancedModelProb Hc N ...` via bijection.
  set Hc := canonHypergraph incFun
  have hlen_eq : N * Hc.edges.card = N * H.edges.card := by simp [Hc, canonHypergraph, m]
  let φ : UniformSeq H.edges N ≃ UniformSeq Hc.edges N :=
    { toFun := fun f i ↦ ⟨eE (f (Fin.cast hlen_eq i)), Finset.mem_univ _⟩
      invFun := fun g i ↦ eE.symm (g (Fin.cast hlen_eq.symm i)).1
      left_inv := fun f ↦ by funext i; simp
      right_inv := fun g ↦ by funext i; apply Subtype.ext; simp }
  have hbal_iff : ∀ f : UniformSeq H.edges N,
      f ∈ balancedSeqs H.edges N ↔ φ f ∈ balancedSeqs Hc.edges N := by
    intro f
    rw [mem_balancedSeqs_iff, mem_balancedSeqs_iff]
    constructor
    · intro hf ⟨j, _⟩
      have hcard : (Finset.univ.filter fun i : Fin (N * Hc.edges.card) ↦
            φ f i = ⟨j, Finset.mem_univ j⟩).card =
          (Finset.univ.filter fun i : Fin (N * H.edges.card) ↦ f i = eE.symm j).card := by
        refine Finset.card_bij (fun i _ ↦ Fin.cast hlen_eq i)
          (fun i hi ↦ by
            have h := (Finset.mem_filter.mp hi).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hv : eE (f (Fin.cast hlen_eq i)) = j := congrArg Subtype.val h
            rw [← hv, eE.symm_apply_apply])
          (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi ↦ by
            have h := (Finset.mem_filter.mp hi).2
            refine ⟨Fin.cast hlen_eq.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              by simp⟩
            apply Subtype.ext
            change eE (f (Fin.cast hlen_eq (Fin.cast hlen_eq.symm i))) = j
            rw [Fin.cast_cast, Fin.cast_eq_self, h, eE.apply_symm_apply])
      rw [hcard]
      exact hf (eE.symm j)
    · intro hφ e
      have hcard : (Finset.univ.filter fun i : Fin (N * H.edges.card) ↦ f i = e).card =
          (Finset.univ.filter fun i : Fin (N * Hc.edges.card) ↦
            φ f i = ⟨eE e, Finset.mem_univ _⟩).card := by
        refine Finset.card_bij (fun i _ ↦ Fin.cast hlen_eq.symm i)
          (fun i hi ↦ by
            have h := (Finset.mem_filter.mp hi).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            apply Subtype.ext
            change eE (f (Fin.cast hlen_eq (Fin.cast hlen_eq.symm i))) = eE e
            rw [Fin.cast_cast, Fin.cast_eq_self, h])
          (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi ↦ by
            have h := (Finset.mem_filter.mp hi).2
            have hv : eE (f (Fin.cast hlen_eq i)) = eE e := congrArg Subtype.val h
            exact ⟨Fin.cast hlen_eq i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eE.injective hv⟩,
              by simp⟩)
      rw [hcard]
      exact hφ ⟨eE e, Finset.mem_univ _⟩
  have hprob_eq :
      balancedModelProb H N (fun seq ↦
        ε ≤ |(cuMarkedCounter H marked seq (N * H.edges.card) v : ℝ) / (N : ℝ) - 1|) =
      balancedModelProb Hc N (fun seq ↦
        ε ≤ |(cuMarkedCounter Hc marked' seq (N * Hc.edges.card) (eV ⟨v, hvV⟩) : ℝ) /
          (N : ℝ) - 1|) := by
    rw [balancedModelProb_eq_finsetProb, balancedModelProb_eq_finsetProb, finsetProb_eq_div,
      finsetProb_eq_div]
    have hden : (balancedSeqs H.edges N).card = (balancedSeqs Hc.edges N).card :=
      Finset.card_bij (fun f _ ↦ φ f) (fun f hf ↦ (hbal_iff f).mp hf)
        (fun _ _ _ _ h ↦ φ.injective h)
        (fun g hg ↦ ⟨φ.symm g, (hbal_iff (φ.symm g)).mpr (by simpa using hg), φ.apply_symm_apply g⟩)
    have hnum : ((balancedSeqs H.edges N).filter fun f ↦
          ε ≤ |(cuMarkedCounter H marked (seqToList f) (N * H.edges.card) v : ℝ) /
            (N : ℝ) - 1|).card =
        ((balancedSeqs Hc.edges N).filter fun g ↦
          ε ≤ |(cuMarkedCounter Hc marked' (seqToList g) (N * Hc.edges.card) (eV ⟨v, hvV⟩) : ℝ) /
            (N : ℝ) - 1|).card := by
      refine Finset.card_bij (fun f _ ↦ φ f)
        (fun f hf ↦ by
          rw [Finset.mem_filter] at hf ⊢
          refine ⟨(hbal_iff f).mp hf.1, ?_⟩
          have hct : cuMarkedCounter H marked (seqToList f) (N * H.edges.card) v =
              cuMarkedCounter Hc marked' (seqToList (φ f)) (N * Hc.edges.card) (eV ⟨v, hvV⟩) :=
            cuMarkedCounter_relabel H marked eV eE incFun hinc marked' hmark hlen_eq f
              ⟨v, hvV⟩ hv_unm
          rw [← hct]
          exact hf.2)
        (fun _ _ _ _ h ↦ φ.injective h)
        (fun g hg ↦ by
          rw [Finset.mem_filter] at hg
          refine ⟨φ.symm g, Finset.mem_filter.mpr ⟨(hbal_iff _).mpr (by simpa using hg.1), ?_⟩,
            φ.apply_symm_apply g⟩
          have hct := cuMarkedCounter_relabel H marked eV eE incFun hinc marked' hmark hlen_eq
            (φ.symm g) ⟨v, hvV⟩ hv_unm
          have hφs : (fun i ↦ ⟨eE ((φ.symm g) (Fin.cast hlen_eq i)), Finset.mem_univ _⟩ :
              UniformSeq Hc.edges N) = g := φ.apply_symm_apply g
          rw [hφs] at hct
          rw [hct]
          exact hg.2)
    rw [hnum, hden]
  rw [hprob_eq]
  exact hcanon_le

/-- **Uniform finite-size `N₀` for the `N`-uniform model**:
for every vertex cap `s`, edge cap `eMax`, and `ε > 0`, there exists a single `N₀` working
simultaneously for every finite peelable marked hypergraph `(H, marked)` with `|V(H)| ≤ s` and
`|E(H)| ≤ eMax` and every unmarked non-isolated vertex `v`. -/
theorem uniform_peelable_uniform_N0 (s eMax : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {V E : Type*} (H : MultiHypergraph V E) (marked : Finset V) (v : V),
      H.verts.card ≤ s → H.edges.card ≤ eMax →
      IsMarkedPeelable H marked →
      (∀ u ∈ H.verts, u ∉ marked → ∃ e ∈ H.edges, u ∈ H.inc e) →
      v ∈ H.verts → v ∉ marked →
      ∀ N ≥ N₀,
        uniformModelProb H N (fun seq ↦
          ε ≤ |(cuMarkedCounter H marked seq (N * H.edges.card) v : ℝ) / (N : ℝ) - 1|) ≤ ε := by
  classical
  let Good : CanonicalMarkedInst s eMax → Prop := fun ⟨r, m, incFun, marked', v'⟩ ↦
    IsMarkedPeelable (canonHypergraph incFun) marked' ∧
    (∀ u' : Fin r.1, u' ∉ marked' → ∃ e' : Fin m.1, u' ∈ incFun e') ∧
    v' ∉ marked'
  have hper : ∀ inst : CanonicalMarkedInst s eMax, ∃ N_inst : ℕ,
      Good inst → ∀ N ≥ N_inst,
        uniformModelProb (canonHypergraph inst.2.2.1) N (fun seq ↦
          ε ≤ |(cuMarkedCounter (canonHypergraph inst.2.2.1) inst.2.2.2.1 seq
            (N * (canonHypergraph inst.2.2.1).edges.card) inst.2.2.2.2 : ℝ) /
              (N : ℝ) - 1|) ≤ ε := by
    rintro ⟨r, m, incFun, marked', v'⟩
    by_cases hg : Good ⟨r, m, incFun, marked', v'⟩
    · have htend := marked_peelable_counter_tendsto_uniform (canonHypergraph incFun) marked'
        hg.1 (fun u _ hu ↦ by
          obtain ⟨e', he'⟩ := hg.2.1 u hu
          exact ⟨e', Finset.mem_univ e', he'⟩) (Finset.mem_univ v') hg.2.2 hε
      have hev := htend.eventually (Iio_mem_nhds hε)
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N₁, hN₁⟩ := hev
      exact ⟨N₁, fun _ N hN ↦ (hN₁ N hN).le⟩
    · exact ⟨0, fun h ↦ absurd h hg⟩
  let N_of : CanonicalMarkedInst s eMax → ℕ := fun inst ↦ Classical.choose (hper inst)
  refine ⟨max 1 (Finset.univ.sup N_of), le_max_left _ _,
    fun {V E} H marked v hr_le hm_le hpeel hni hvV hv_unm N hN ↦ ?_⟩
  set r := H.verts.card
  set m := H.edges.card
  let eV : H.verts ≃ Fin r :=
    (Fintype.equivFin ↥H.verts).trans (finCongr (Fintype.card_coe H.verts))
  let eE : H.edges ≃ Fin m :=
    (Fintype.equivFin ↥H.edges).trans (finCongr (Fintype.card_coe H.edges))
  let incFun : Fin m → Finset (Fin r) := fun j ↦
    (H.inc (eE.symm j).1).attach.image fun u ↦ eV ⟨u.1, H.inc_subset_verts (eE.symm j).2 u.2⟩
  let marked' : Finset (Fin r) :=
    (marked ∩ H.verts).attach.image fun u ↦ eV ⟨u.1, (Finset.mem_inter.mp u.2).2⟩
  have hinc : ∀ (e : H.edges) (u : H.verts), u.1 ∈ H.inc e.1 ↔ eV u ∈ incFun (eE e) := by
    intro e u
    dsimp only [incFun]
    rw [eE.symm_apply_apply, Finset.mem_image]
    constructor
    · intro hu; exact ⟨⟨u.1, hu⟩, Finset.mem_attach _ _, rfl⟩
    · rintro ⟨⟨w, hw⟩, _, heq⟩
      have : w = u.1 := congrArg Subtype.val (eV.injective heq)
      rwa [← this]
  have hmark : ∀ (u : H.verts), u.1 ∈ marked ↔ eV u ∈ marked' := by
    intro u
    dsimp only [marked']
    rw [Finset.mem_image]
    constructor
    · intro hu; exact ⟨⟨u.1, Finset.mem_inter.mpr ⟨hu, u.2⟩⟩, Finset.mem_attach _ _, rfl⟩
    · rintro ⟨⟨w, hw⟩, _, heq⟩
      have : w = u.1 := congrArg Subtype.val (eV.injective heq)
      rw [← this]; exact (Finset.mem_inter.mp hw).1
  let inst : CanonicalMarkedInst s eMax :=
    ⟨⟨r, Nat.lt_succ_of_le hr_le⟩, ⟨m, Nat.lt_succ_of_le hm_le⟩, incFun, marked', eV ⟨v, hvV⟩⟩
  have hGood : Good inst := by
    refine ⟨isMarkedPeelable_relabel H marked eV eE incFun hinc marked' hmark hpeel,
      fun u' hu' ↦ ?_, fun hm ↦ hv_unm ((hmark ⟨v, hvV⟩).mpr hm)⟩
    let u : H.verts := eV.symm u'
    have hu_unm : u.1 ∉ marked := fun hm ↦ hu' (by simpa [u] using (hmark u).mp hm)
    obtain ⟨e, heH, hu_e⟩ := hni u.1 u.2 hu_unm
    exact ⟨eE ⟨e, heH⟩, by simpa [u] using (hinc ⟨e, heH⟩ u).mp hu_e⟩
  have hN_ge : N_of inst ≤ N := (Finset.le_sup (f := N_of) (Finset.mem_univ inst)).trans
    ((le_max_right 1 _).trans hN)
  have hcanon_le := Classical.choose_spec (hper inst) hGood N hN_ge
  set Hc := canonHypergraph incFun
  have hlen_eq : N * Hc.edges.card = N * H.edges.card := by simp [Hc, canonHypergraph, m]
  let φ : UniformSeq H.edges N ≃ UniformSeq Hc.edges N :=
    { toFun := fun f i ↦ ⟨eE (f (Fin.cast hlen_eq i)), Finset.mem_univ _⟩
      invFun := fun g i ↦ eE.symm (g (Fin.cast hlen_eq.symm i)).1
      left_inv := fun f ↦ by funext i; simp
      right_inv := fun g ↦ by funext i; apply Subtype.ext; simp }
  have hprob_eq :
      uniformModelProb H N (fun seq ↦
        ε ≤ |(cuMarkedCounter H marked seq (N * H.edges.card) v : ℝ) / (N : ℝ) - 1|) =
      uniformModelProb Hc N (fun seq ↦
        ε ≤ |(cuMarkedCounter Hc marked' seq (N * Hc.edges.card) (eV ⟨v, hvV⟩) : ℝ) /
          (N : ℝ) - 1|) := by
    rw [uniformModelProb_eq_finsetProb, uniformModelProb_eq_finsetProb, finsetProb_eq_div,
      finsetProb_eq_div]
    have hden : (Finset.univ : Finset (UniformSeq H.edges N)).card =
        (Finset.univ : Finset (UniformSeq Hc.edges N)).card := by
      rw [Finset.card_univ, Finset.card_univ]
      exact Fintype.card_congr φ
    have hnum : ((Finset.univ : Finset (UniformSeq H.edges N)).filter fun f ↦
          ε ≤ |(cuMarkedCounter H marked (seqToList f) (N * H.edges.card) v : ℝ) /
            (N : ℝ) - 1|).card =
        ((Finset.univ : Finset (UniformSeq Hc.edges N)).filter fun g ↦
          ε ≤ |(cuMarkedCounter Hc marked' (seqToList g) (N * Hc.edges.card) (eV ⟨v, hvV⟩) : ℝ) /
            (N : ℝ) - 1|).card := by
      refine Finset.card_bij (fun f _ ↦ φ f)
        (fun f hf ↦ by
          rw [Finset.mem_filter] at hf ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hct : cuMarkedCounter H marked (seqToList f) (N * H.edges.card) v =
              cuMarkedCounter Hc marked' (seqToList (φ f)) (N * Hc.edges.card) (eV ⟨v, hvV⟩) :=
            cuMarkedCounter_relabel H marked eV eE incFun hinc marked' hmark hlen_eq f
              ⟨v, hvV⟩ hv_unm
          rw [← hct]
          exact hf.2)
        (fun _ _ _ _ h ↦ φ.injective h)
        (fun g hg ↦ by
          rw [Finset.mem_filter] at hg
          refine ⟨φ.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply g⟩
          have hct := cuMarkedCounter_relabel H marked eV eE incFun hinc marked' hmark hlen_eq
            (φ.symm g) ⟨v, hvV⟩ hv_unm
          have hφs : (fun i ↦ ⟨eE ((φ.symm g) (Fin.cast hlen_eq i)), Finset.mem_univ _⟩ :
              UniformSeq Hc.edges N) = g := φ.apply_symm_apply g
          rw [hφs] at hct
          rw [hct]
          exact hg.2)
    rw [hnum, hden]
  rw [hprob_eq]
  exact hcanon_le

end Relabeling

/-! ### Ambient subhypergraph relative-error bounds -/

section SubhypergraphTransfer

private lemma cuMarkedState_append_left {V E : Type*} (H : MultiHypergraph V E)
    (marked : Finset V) (s₁ s₂ : List E) :
    ∀ t ≤ s₁.length, ∀ v : V,
      cuMarkedState H marked (s₁ ++ s₂) t v = cuMarkedState H marked s₁ t v := by
  intro t
  induction t with
  | zero =>
    intro _ v
    by_cases hv : v ∈ marked
    · rw [cuMarkedState_eq_top H marked _ 0 hv, cuMarkedState_eq_top H marked _ 0 hv]
    · rw [← coe_cuMarkedCounter H marked _ 0 hv, ← coe_cuMarkedCounter H marked _ 0 hv,
        cuMarkedCounter_zero H marked _ hv, cuMarkedCounter_zero H marked _ hv]
  | succ t ih =>
    intro ht v
    have ht1 : t < s₁.length := by omega
    have ht2 : t < (s₁ ++ s₂).length := by simp; omega
    have hih : cuMarkedState H marked (s₁ ++ s₂) t = cuMarkedState H marked s₁ t :=
      funext (ih (Nat.le_of_succ_le ht))
    rw [cuMarkedState_succ H marked _ ht2, cuMarkedState_succ H marked _ ht1,
      List.getElem_append_left ht1, hih]

private lemma cuMarkedCounter_le_append {V E : Type*} (H : MultiHypergraph V E)
    (marked : Finset V) (s₁ s₂ : List E) {v : V} (hv_unm : v ∉ marked) :
    cuMarkedCounter H marked s₁ s₁.length v ≤
      cuMarkedCounter H marked (s₁ ++ s₂) (s₁ ++ s₂).length v := by
  rw [← Nat.cast_le (α := ℕ∞), coe_cuMarkedCounter H marked _ _ hv_unm,
    coe_cuMarkedCounter H marked _ _ hv_unm, ← cuMarkedState_append_left H marked s₁ s₂ s₁.length
      le_rfl v]
  exact cuMarkedState_mono H marked (s₁ ++ s₂) (by simp) v

/-- **Ambient `N`-balanced relative-error bound from a bounded peelable marked subhypergraph**:
if `e ∈ H.edges` has an endpoint `v` belonging to a peelable marked subhypergraph `(H', V(H') \ W₀)`
with `|V(H')| ≤ s` and `|E(H')| ≤ eMax`, then for all `N ≥ N₀(s, eMax, ε)` (independent of `H`),
`balancedModelProb H N (fun seq ↦ ε ≤ relError H seq (N * |E(H)|) e) ≤ ε`. -/
theorem subhypergraph_balanced_relError_le (s eMax : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {V E : Type*} [DecidableEq V]
      (H H' : MultiHypergraph V E) (W₀ : Finset V) (e : E) (v : V),
      e ∈ H.edges → v ∈ H.inc e →
      H'.verts.card ≤ s → H'.edges.card ≤ eMax →
      H'.edges ⊆ H.edges →
      (∀ e' ∈ H'.edges, H'.inc e' = H.inc e') →
      v ∈ W₀ → v ∈ H'.verts →
      (∀ u ∈ W₀, ∀ e' ∈ H.edges, u ∈ H.inc e' → e' ∈ H'.edges) →
      IsMarkedPeelable H' (H'.verts \ W₀) →
      (∀ u ∈ H'.verts, u ∉ H'.verts \ W₀ → ∃ e' ∈ H'.edges, u ∈ H'.inc e') →
      ∀ N ≥ N₀,
        balancedModelProb H N (fun seq ↦
          ε ≤ relError H seq (N * H.edges.card) e) ≤ ε := by
  obtain ⟨N₀, hN₀_1, hN₀⟩ := uniform_peelable_balanced_N0 s eMax hε
  refine ⟨N₀, hN₀_1,
    fun {V E} _ H H' W₀ e v heH hv_inc hs heM hEsub hinc hvW hvV hW₀ hpeel hni N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hv_unm : v ∉ H'.verts \ W₀ := by simp [hvW]
  have hstep1 : balancedModelProb H N (fun seq ↦ ε ≤ relError H seq (N * H.edges.card) e) ≤
      balancedModelProb H N (fun seq ↦
        ε ≤ |(cuMarkedCounter H' (H'.verts \ W₀) (filterSeq H'.edges seq)
          (filterSeq H'.edges seq).length v : ℝ) / (N : ℝ) - 1|) := by
    refine balancedModelProb_mono H N fun seq_s hs hrel ↦ ?_
    have hocc : occCount (seqToList seq_s) (N * H.edges.card) e = N :=
      occCount_of_mem_balancedSeqs hs heH
    have hlen : (seqToList seq_s).length = N * H.edges.card := length_seqToList seq_s
    have hce_le : cuEdgeCounter H (seqToList seq_s) (N * H.edges.card) e ≤
        cuCounter H (seqToList seq_s) (N * H.edges.card) v :=
      cuEdgeCounter_le_cuCounter H (seqToList seq_s) _ hv_inc
    have hmon := cu_monotone_subhypergraph H H' hinc W₀ hW₀ (seqToList seq_s)
      (fun _ h ↦ mem_of_mem_seqToList seq_s h) v hvW
    rw [hlen] at hmon
    have hle_r : (cuEdgeCounter H (seqToList seq_s) (N * H.edges.card) e : ℝ) ≤
        (cuMarkedCounter H' (H'.verts \ W₀) (filterSeq H'.edges (seqToList seq_s))
          (filterSeq H'.edges (seqToList seq_s)).length v : ℝ) := by
      exact_mod_cast hce_le.trans hmon
    rw [relError_eq_div, hocc] at hrel
    have h1 : ε ≤ (cuMarkedCounter H' (H'.verts \ W₀) (filterSeq H'.edges (seqToList seq_s))
        (filterSeq H'.edges (seqToList seq_s)).length v : ℝ) / (N : ℝ) - 1 := by
      have hdiv : ((cuMarkedCounter H' (H'.verts \ W₀) (filterSeq H'.edges (seqToList seq_s))
          (filterSeq H'.edges (seqToList seq_s)).length v : ℝ) - (N : ℝ)) / (N : ℝ) =
          (cuMarkedCounter H' (H'.verts \ W₀) (filterSeq H'.edges (seqToList seq_s))
            (filterSeq H'.edges (seqToList seq_s)).length v : ℝ) / (N : ℝ) - 1 := by
        field_simp [hNpos.ne']
      rw [← hdiv]
      exact hrel.trans (div_le_div_of_nonneg_right (by linarith) hNpos.le)
    exact h1.trans (le_abs_self _)
  have hfilt : balancedModelProb H N (fun seq ↦
        ε ≤ |(cuMarkedCounter H' (H'.verts \ W₀) (filterSeq H'.edges seq)
          (filterSeq H'.edges seq).length v : ℝ) / (N : ℝ) - 1|) =
      balancedModelProb H' N (fun seq' ↦
        ε ≤ |(cuMarkedCounter H' (H'.verts \ W₀) seq' (N * H'.edges.card) v : ℝ) /
          (N : ℝ) - 1|) := by
    rw [balancedModelProb_eq_finsetProb, balancedModelProb_eq_finsetProb]
    have hbal := balancedModelProb_filter_eq hEsub N (fun seq' ↦
      ε ≤ |(cuMarkedCounter H' (H'.verts \ W₀) seq' seq'.length v : ℝ) / (N : ℝ) - 1|)
    rw [hbal]
    refine finsetProb_congr _ fun s' _ ↦ by rw [length_seqToList s']
  exact hstep1.trans (hfilt ▸ hN₀ H' (H'.verts \ W₀) v hs heM hpeel hni hvV hv_unm N hN)

/-- **Ambient `N`-uniform relative-error bound from a bounded peelable marked subhypergraph**:
under the same hypotheses as `subhypergraph_balanced_relError_le`, for all `N ≥ N₀(s, eMax, ε)`
(independent of `H` and `|E(H)|`),
`uniformModelProb H N (fun seq ↦ occCount seq (N * |E(H)|) e = 0 ∨ ε ≤ relError ...) ≤ ε`. -/
theorem subhypergraph_uniform_relError_le (s eMax : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ {V E : Type*} [DecidableEq V]
      (H H' : MultiHypergraph V E) (W₀ : Finset V) (e : E) (v : V),
      e ∈ H.edges → v ∈ H.inc e →
      H'.verts.card ≤ s → H'.edges.card ≤ eMax →
      H'.edges ⊆ H.edges →
      (∀ e' ∈ H'.edges, H'.inc e' = H.inc e') →
      v ∈ W₀ → v ∈ H'.verts →
      (∀ u ∈ W₀, ∀ e' ∈ H.edges, u ∈ H.inc e' → e' ∈ H'.edges) →
      IsMarkedPeelable H' (H'.verts \ W₀) →
      (∀ u ∈ H'.verts, u ∉ H'.verts \ W₀ → ∃ e' ∈ H'.edges, u ∈ H'.inc e') →
      ∀ N ≥ N₀,
        uniformModelProb H N (fun seq ↦
          occCount seq (N * H.edges.card) e = 0 ∨
          ε ≤ relError H seq (N * H.edges.card) e) ≤ ε := by
  set η : ℝ := min (1 / 4) (ε / 8)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_le4 : η ≤ 1 / 4 := min_le_left _ _
  have hη_leε : η ≤ ε / 8 := min_le_right _ _
  set δ : ℝ := min η (ε / 3)
  have hδ_pos : 0 < δ := lt_min hη_pos (by linarith)
  obtain ⟨N₁, hN₁_1, hN₁⟩ := uniform_peelable_uniform_N0 s eMax hδ_pos
  set N₂ : ℕ := max (Nat.ceil (3 / (η ^ 2 * ε)) + 1) (Nat.ceil (1 / η) + 1)
  refine ⟨max N₁ N₂, hN₁_1.trans (le_max_left _ _),
    fun {V E} _ H H' W₀ e v heH hv_inc hs heM hEsub hinc hvW hvV hW₀ hpeel hni N hN ↦ ?_⟩
  classical
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have heH' : e ∈ H'.edges := hW₀ v hvW e heH hv_inc
  have hm_pos : 0 < H.edges.card := Finset.card_pos.mpr ⟨e, heH⟩
  have hm'_pos : 0 < H'.edges.card := Finset.card_pos.mpr ⟨e, heH'⟩
  have hm_r : (0 : ℝ) < H.edges.card := by exact_mod_cast hm_pos
  have hm'_r : (0 : ℝ) < H'.edges.card := by exact_mod_cast hm'_pos
  have hv_unm : v ∉ H'.verts \ W₀ := by simp [hvW]
  have h1_le_ηN : 1 ≤ η * (N : ℝ) := by
    have hc : 1 / η ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / η) ≤ N))
    have := (div_le_iff₀ hη_pos).mp hc
    linarith
  set N_plus : ℕ := N + Nat.ceil (η * (N : ℝ))
  have hN_le_Np : N ≤ N_plus := Nat.le_add_right _ _
  have hNp_ge : (1 + η) * (N : ℝ) ≤ (N_plus : ℝ) := by
    dsimp only [N_plus]; push_cast
    linarith [Nat.le_ceil (η * (N : ℝ))]
  have hNp_le : (N_plus : ℝ) ≤ (1 + 2 * η) * (N : ℝ) := by
    dsimp only [N_plus]; push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ η * (N : ℝ))]
  have hNp_pos : (0 : ℝ) < (N_plus : ℝ) := by exact_mod_cast (by omega : 0 < N_plus)
  -- Chebyshev bound `1 / (η² * N) ≤ ε / 3`.
  have hcheb_le : 1 / (η ^ 2 * (N : ℝ)) ≤ ε / 3 := by
    have hc : 3 / (η ^ 2 * ε) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (3 / (η ^ 2 * ε)) ≤ N))
    have h1 : 3 ≤ (N : ℝ) * (η ^ 2 * ε) := (div_le_iff₀ (by positivity)).mp hc
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- Event A: `|o_e - N| ≥ η * N`.
  have hprobA : uniformModelProb H N (fun seq ↦
      η * (N : ℝ) ≤ |(occCount seq (N * H.edges.card) e : ℝ) - (N : ℝ)|) ≤ ε / 3 := by
    rw [uniformModelProb_eq_finsetProb]
    have hch := binomial_chebyshev_finsetProb (E_set := H.edges) (A := {e})
      (Finset.singleton_subset_iff.mpr heH) hm_pos (N * H.edges.card) (mul_pos hη_pos hNpos)
    have hmean : ((N * H.edges.card : ℕ) : ℝ) * (({e} : Finset E).card : ℝ) /
        (H.edges.card : ℝ) = (N : ℝ) := by
      rw [Nat.cast_mul, Finset.card_singleton, Nat.cast_one, mul_one,
        mul_div_cancel_right₀ _ hm_r.ne']
    rw [hmean] at hch
    have heq : finsetProb (Finset.univ : Finset (UniformSeq H.edges N)) (fun s ↦
          η * (N : ℝ) ≤ |(occCount (seqToList s) (N * H.edges.card) e : ℝ) - (N : ℝ)|) =
        finsetProb (Finset.univ : Finset (UniformSeq H.edges N)) (fun s ↦
          η * (N : ℝ) ≤ |((@Finset.filter (Fin (N * H.edges.card))
            (fun i ↦ (s i).1 ∈ ({e} : Finset E))
            (Classical.decPred _) Finset.univ).card : ℝ) - (N : ℝ)|) := by
      refine finsetProb_congr _ fun s _ ↦ ?_
      have hocc_eq : occCount (seqToList s) (N * H.edges.card) e =
          (@Finset.filter (Fin (N * H.edges.card)) (fun i ↦ (s i).1 ∈ ({e} : Finset E))
            (Classical.decPred _) Finset.univ).card := by
        rw [occCount_seqToList_eq_card_filter s le_rfl heH]
        congr 1; ext i
        simp [Subtype.ext_iff]
      rw [hocc_eq]
    rw [heq]
    refine hch.trans ?_
    have hrew : (N : ℝ) / (η * (N : ℝ)) ^ 2 = 1 / (η ^ 2 * (N : ℝ)) := by
      field_simp [hη_pos.ne', hNpos.ne']
    rw [hrew]
    exact hcheb_le
  -- Event B: `|filterSeq H'.edges seq| > N_plus * m'`.
  have hprobB : uniformModelProb H N (fun seq ↦
      N_plus * H'.edges.card < (filterSeq H'.edges seq).length) ≤ ε / 3 := by
    rw [uniformModelProb_eq_finsetProb]
    have hch := binomial_chebyshev_finsetProb hEsub hm_pos (N * H.edges.card)
      (mul_pos (mul_pos hη_pos hNpos) hm'_r)
    have hmean : ((N * H.edges.card : ℕ) : ℝ) * (H'.edges.card : ℝ) /
        (H.edges.card : ℝ) = (N : ℝ) * (H'.edges.card : ℝ) := by
      rw [Nat.cast_mul]; field_simp [hm_r.ne']
    rw [hmean] at hch
    have hmono : finsetProb (Finset.univ : Finset (UniformSeq H.edges N))
          (fun s ↦ N_plus * H'.edges.card < (filterSeq H'.edges (seqToList s)).length) ≤
        finsetProb (Finset.univ : Finset (UniformSeq H.edges N))
          (fun s ↦ η * (N : ℝ) * (H'.edges.card : ℝ) ≤
            |((@Finset.filter (Fin (N * H.edges.card)) (fun i ↦ (s i).1 ∈ H'.edges)
              (Classical.decPred _) Finset.univ).card : ℝ) - (N : ℝ) * (H'.edges.card : ℝ)|) := by
      refine finsetProb_mono _ fun s _ hgt ↦ ?_
      have hlen_f : (filterSeq H'.edges (seqToList s)).length =
          (@Finset.filter (Fin (N * H.edges.card)) (fun i ↦ (s i).1 ∈ H'.edges)
            (Classical.decPred _) Finset.univ).card := by
        rw [length_filterSeq_seqToList s]
        congr 1; ext i; simp
      rw [← hlen_f]
      have hgt_r : (N_plus : ℝ) * (H'.edges.card : ℝ) <
          ((filterSeq H'.edges (seqToList s)).length : ℝ) := by exact_mod_cast hgt
      have hle_diff : η * (N : ℝ) * (H'.edges.card : ℝ) ≤
          ((filterSeq H'.edges (seqToList s)).length : ℝ) - (N : ℝ) * (H'.edges.card : ℝ) := by
        nlinarith [hNp_ge, hm'_r]
      exact hle_diff.trans (le_abs_self _)
    refine hmono.trans (hch.trans ?_)
    have hrew : (N : ℝ) * (H'.edges.card : ℝ) / (η * (N : ℝ) * (H'.edges.card : ℝ)) ^ 2 =
        (1 / (H'.edges.card : ℝ)) * (1 / (η ^ 2 * (N : ℝ))) := by
      field_simp [hη_pos.ne', hNpos.ne', hm'_r.ne']
    rw [hrew]
    have hm'_inv : 1 / (H'.edges.card : ℝ) ≤ 1 := by
      rw [div_le_one hm'_r]; exact_mod_cast hm'_pos
    calc (1 / (H'.edges.card : ℝ)) * (1 / (η ^ 2 * (N : ℝ)))
        ≤ 1 * (1 / (η ^ 2 * (N : ℝ))) := mul_le_mul_of_nonneg_right hm'_inv (by positivity)
      _ = 1 / (η ^ 2 * (N : ℝ)) := one_mul _
      _ ≤ ε / 3 := hcheb_le
  -- Event C: `cuMarkedCounter H' (H'.verts \ W₀) (filterSeq H'.edges seq) _ v ≥ (1 + η) * N_plus`.
  let Q : List E → Prop := fun seq' ↦
    (1 + η) * (N_plus : ℝ) ≤
      (cuMarkedCounter H' (H'.verts \ W₀) seq' seq'.length v : ℝ)
  have hQ_mono : ∀ s₁ s₂ : List E, (∀ e' ∈ s₂, e' ∈ H'.edges) → Q s₁ → Q (s₁ ++ s₂) := by
    intro s₁ s₂ _ h1
    have hle : (cuMarkedCounter H' (H'.verts \ W₀) s₁ s₁.length v : ℝ) ≤
        (cuMarkedCounter H' (H'.verts \ W₀) (s₁ ++ s₂) (s₁ ++ s₂).length v : ℝ) := by
      exact_mod_cast cuMarkedCounter_le_append H' (H'.verts \ W₀) s₁ s₂ hv_unm
    exact h1.trans hle
  have hprobC : uniformModelProb H N (fun seq ↦ Q (filterSeq H'.edges seq)) ≤ 2 * (ε / 3) := by
    rw [uniformModelProb_eq_finsetProb]
    have htr := uniform_filterSeq_transfer hEsub ⟨e, heH'⟩ N N_plus Q hQ_mono
    have hQ_Np : finsetProb (Finset.univ : Finset (UniformSeq H'.edges N_plus))
        (fun s' ↦ Q (seqToList s')) ≤ ε / 3 := by
      have h1 : finsetProb (Finset.univ : Finset (UniformSeq H'.edges N_plus))
            (fun s' ↦ Q (seqToList s')) ≤
          uniformModelProb H' N_plus (fun seq' ↦
            δ ≤ |(cuMarkedCounter H' (H'.verts \ W₀) seq' (N_plus * H'.edges.card) v : ℝ) /
              (N_plus : ℝ) - 1|) := by
        rw [uniformModelProb_eq_finsetProb]
        refine finsetProb_mono _ fun s' _ hQ ↦ ?_
        dsimp only [Q] at hQ
        rw [length_seqToList s'] at hQ
        have hdiv : 1 + η ≤ (cuMarkedCounter H' (H'.verts \ W₀) (seqToList s')
            (N_plus * H'.edges.card) v : ℝ) / (N_plus : ℝ) :=
          (le_div_iff₀ hNp_pos).mpr hQ
        have hη_le : η ≤ (cuMarkedCounter H' (H'.verts \ W₀) (seqToList s')
            (N_plus * H'.edges.card) v : ℝ) / (N_plus : ℝ) - 1 := by linarith
        exact (min_le_left η (ε / 3)).trans (hη_le.trans (le_abs_self _))
      have h2 := hN₁ H' (H'.verts \ W₀) v hs heM hpeel hni hvV hv_unm N_plus (hN1.trans hN_le_Np)
      exact h1.trans (h2.trans (min_le_right η (ε / 3)))
    have hB' : finsetProb (Finset.univ : Finset (UniformSeq H.edges N))
        (fun s ↦ N_plus * H'.edges.card < (filterSeq H'.edges (seqToList s)).length) ≤ ε / 3 := by
      rwa [uniformModelProb_eq_finsetProb] at hprobB
    linarith
  -- Combine Events A and C by union bound.
  have hcomb : uniformModelProb H N (fun seq ↦
        occCount seq (N * H.edges.card) e = 0 ∨ ε ≤ relError H seq (N * H.edges.card) e) ≤
      uniformModelProb H N (fun seq ↦
        η * (N : ℝ) ≤ |(occCount seq (N * H.edges.card) e : ℝ) - (N : ℝ)| ∨
        Q (filterSeq H'.edges seq)) := by
    refine uniformModelProb_mono H N fun seq hlen hseq hbad ↦ ?_
    by_contra hgood
    push Not at hgood
    rcases hgood with ⟨hA, hC⟩
    dsimp only [Q] at hC
    push Not at hC
    have hoe_lo : (1 - η) * (N : ℝ) < (occCount seq (N * H.edges.card) e : ℝ) := by
      have := (abs_lt.mp hA).1; linarith
    have hoe_pos : (0 : ℝ) < (occCount seq (N * H.edges.card) e : ℝ) := by nlinarith
    rcases hbad with hzero | hrel
    · rw [hzero, Nat.cast_zero] at hoe_pos; exact lt_irrefl 0 hoe_pos
    · have hce_le : cuEdgeCounter H seq (N * H.edges.card) e ≤
          cuCounter H seq (N * H.edges.card) v :=
        cuEdgeCounter_le_cuCounter H seq _ hv_inc
      have hmon := cu_monotone_subhypergraph H H' hinc W₀ hW₀ seq hseq v hvW
      rw [hlen] at hmon
      have hce_lt : (cuEdgeCounter H seq (N * H.edges.card) e : ℝ) <
          (1 + η) * (N_plus : ℝ) := by
        have hle_r : (cuEdgeCounter H seq (N * H.edges.card) e : ℝ) ≤
            (cuMarkedCounter H' (H'.verts \ W₀) (filterSeq H'.edges seq)
              (filterSeq H'.edges seq).length v : ℝ) := by
          exact_mod_cast hce_le.trans hmon
        exact hle_r.trans_lt hC
      have hce_lt2 : (cuEdgeCounter H seq (N * H.edges.card) e : ℝ) <
          (1 + η) * (1 + 2 * η) * (N : ℝ) := by
        have hmul : (1 + η) * (N_plus : ℝ) ≤ (1 + η) * ((1 + 2 * η) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hNp_le (by linarith)
        linarith
      rw [relError_eq_div, le_div_iff₀ hoe_pos] at hrel
      -- Contradiction: `ε * (1 - η) * N < ε * o_e ≤ c_e - o_e < ((1 + η)(1 + 2η) - (1 - η)) * N`,
      -- while `(1 + η)(1 + 2η) - (1 - η) = 4η + 2η² ≤ (9/2)η ≤ (9/16)ε ≤ (3/4)ε ≤ ε(1 - η)`.
      have hquad : (1 + η) * (1 + 2 * η) - (1 - η) ≤ ε * (1 - η) := by nlinarith
      nlinarith
  have hunion := uniformModelProb_or_le H N
    (fun seq ↦ η * (N : ℝ) ≤ |(occCount seq (N * H.edges.card) e : ℝ) - (N : ℝ)|)
    (fun seq ↦ Q (filterSeq H'.edges seq))
  linarith

end SubhypergraphTransfer

end Papers.arxiv_2203_15496
