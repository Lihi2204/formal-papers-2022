module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolson Bell, Alan Frieze, "Rainbow powers
   of a Hamilton cycle in G n,p", arXiv:2210.08534v2, https://arxiv.org/abs/2210.08534v2, DOI:
   https://doi.org/10.1002/jgt.23054. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08534.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity

/-!
# Powers of Hamilton Cycles: Hypergraph Symmetry, Counting, and Overlap Bounds

Cycle-power hypergraph symmetry, cardinality, vertex-insertion containment bounds, bounded-degree
subgraph component counts, and normalized overlap bounds for `cyclePowerHypergraph n k` under
standard Lean axioms (`arXiv:2210.08534`).

## Main declarations
- `Papers.«arxiv-2210.08534».cyclePowerHypergraph_nonempty`,
  `Papers.«arxiv-2210.08534».isEdgeTransitive_cyclePowerHypergraph`
- `Papers.«arxiv-2210.08534».degree_cyclePowerGraph`,
  `Papers.«arxiv-2210.08534».card_cyclePowerGraph_edgeFinset`,
  `Papers.«arxiv-2210.08534».sized_cyclePowerHypergraph`
- `Papers.«arxiv-2210.08534».card_cyclePowerHypergraph_eq`,
  `Papers.«arxiv-2210.08534».card_cyclePowerHypergraph_le_half_factorial`
- `Papers.«arxiv-2210.08534».proposition_prop1`,
  `Papers.«arxiv-2210.08534».proposition_prop2_repaired`,
  `Papers.«arxiv-2210.08534».cyclePowerHypergraph_overlap_bound_repaired`

## Source correspondence
Section 3 (`\label{appen}`, lines 421–450): Proposition 1 (`\label{prop1}`), Proposition 2
(`\label{prop2}`), and the overlap display of `main.tex`
(`arXiv:2210.08534v2`). In `proposition_prop2_repaired` and
`cyclePowerHypergraph_overlap_bound_repaired`, `\binom{2t}{c}` (line 437) is replaced by
`n.choose c`; see `Errata.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_08534

open Finset SimpleGraph
private abbrev cpg := SimpleGraph.cyclePowerGraph

/-! ### 1. Cycle-Power Hypergraph Structure, Symmetry, and Cardinality -/

section StructureAndCardinality
private def sym2Perm {V : Type*} (σ : Equiv.Perm V) : Equiv.Perm (Sym2 V) :=
  ⟨Sym2.map σ, Sym2.map σ.symm, fun e ↦ by simp [Sym2.map_map], fun e ↦ by simp [Sym2.map_map]⟩
@[simp] private lemma sym2Perm_apply {V : Type*} (σ : Equiv.Perm V) (e : Sym2 V) :
    sym2Perm σ e = Sym2.map σ e := rfl
@[simp] private lemma sym2Perm_one {V : Type*} : sym2Perm (1 : Equiv.Perm V) = 1 :=
  Equiv.ext fun e ↦ by simp
private lemma sym2Perm_mul {V : Type*} (σ τ : Equiv.Perm V) : sym2Perm (σ * τ) = sym2Perm σ *
    sym2Perm τ :=
  Equiv.ext fun e ↦ by change Sym2.map (σ ∘ τ) e = Sym2.map σ (Sym2.map τ e); rw [Sym2.map_map]
private lemma map_sym2Perm {V : Type*} (A : Finset (Sym2 V)) (σ τ : Equiv.Perm V) : (A.map
    (sym2Perm τ).toEmbedding).map (sym2Perm σ).toEmbedding = A.map (sym2Perm (σ * τ)).toEmbedding
    := by
  rw [Finset.map_map]; congr 1; ext e; simp [sym2Perm_mul]
private lemma map_sym2Perm_one {V : Type*} (A : Finset (Sym2 V)) : A.map (sym2Perm (1 :
    Equiv.Perm V)).toEmbedding = A := by
  convert Finset.map_refl; ext e; simp
private lemma edgeFinset_map {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (σ :
    Equiv.Perm V) [Fintype (G.map σ.toEmbedding).edgeSet] : (G.map σ.toEmbedding).edgeFinset =
    G.edgeFinset.map (sym2Perm σ).toEmbedding := by
  ext e; induction e using Sym2.ind with | _ x y =>
  rw [mem_edgeFinset, mem_edgeSet, SimpleGraph.map_adj]
  simp only [mem_map, Equiv.coe_toEmbedding, mem_edgeFinset]
  refine ⟨by rintro ⟨a, b, hab, rfl, rfl⟩; exact ⟨s(a, b), by rwa [mem_edgeSet], rfl⟩, ?_⟩
  rintro ⟨e', he', hmap⟩; induction e' using Sym2.ind with | _ a b =>
  rw [mem_edgeSet] at he'
  rcases Sym2.eq_iff.mp (show s(σ a, σ b) = s(x, y) from hmap) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨a, b, he', rfl, rfl⟩, ⟨b, a, he'.symm, rfl, rfl⟩]
private lemma sym2Perm_aut (n k : ℕ) (τ : Equiv.Perm (Fin n)) : sym2Perm τ ∈
    BooleanFunction.familyAutGroup (cyclePowerHypergraph n k : Set (Finset (Sym2 (Fin n)))) := by
  rw [BooleanFunction.mem_familyAutGroup_iff]; intro A
  simp only [Finset.mem_coe, mem_cyclePowerHypergraph_iff]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨τ⁻¹ * σ, ?_⟩, fun ⟨σ, h⟩ ↦ ⟨τ * σ, ?_⟩⟩
  · rw [edgeFinset_map] at hσ ⊢
    have hmap := congrArg (Finset.map (sym2Perm τ⁻¹).toEmbedding) hσ
    rwa [map_sym2Perm, map_sym2Perm, inv_mul_cancel, map_sym2Perm_one] at hmap
  · subst h; rw [edgeFinset_map, edgeFinset_map, map_sym2Perm]

/-- The cycle-power hypergraph `cyclePowerHypergraph n k` is always nonempty. -/
theorem cyclePowerHypergraph_nonempty (n k : ℕ) : (cyclePowerHypergraph n k).Nonempty :=
  ⟨((cpg n k).map (1 : Equiv.Perm (Fin n)).toEmbedding).edgeFinset,
    mem_cyclePowerHypergraph_iff.mpr ⟨1, rfl⟩⟩

/-- The cycle-power hypergraph `cyclePowerHypergraph n k` is edge-transitive. -/
theorem isEdgeTransitive_cyclePowerHypergraph (n k : ℕ) : IsEdgeTransitive (cyclePowerHypergraph n
    k) := by
  rw [isEdgeTransitive_iff]; intro A hA B hB
  obtain ⟨σ₁, rfl⟩ := mem_cyclePowerHypergraph_iff.mp hA
  obtain ⟨σ₂, rfl⟩ := mem_cyclePowerHypergraph_iff.mp hB
  refine ⟨sym2Perm (σ₂ * σ₁⁻¹), sym2Perm_aut n k (σ₂ * σ₁⁻¹), ?_⟩
  rw [edgeFinset_map, edgeFinset_map, map_sym2Perm, mul_assoc, inv_mul_cancel, mul_one]
private lemma mod_eq_or_add (a n : ℕ) (h : a < 2 * n) : a % n = a ∨ a % n + n = a := by
  rcases lt_or_ge a n with hlt | hge; · exact Or.inl (Nat.mod_eq_of_lt hlt)
  obtain ⟨d, rfl⟩ : ∃ d, a = d + n := ⟨a - n, by omega⟩
  right; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
private lemma nbr_cpg {n k : ℕ} (hn : 2 * k + 1 ≤ n) (x : Fin n) :
    (cpg n k).neighborFinset x = (Icc 1 k ∪ Icc (n - k) (n - 1)).image
      (fun d ↦ (⟨(x.1 + d) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) := by
  have hn0 : 0 < n := by omega
  ext y; simp only [mem_neighborFinset, cyclePowerGraph_adj, mem_image, mem_union, mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, s, ⟨hs1, hsk⟩, hyx | hxy⟩
    · exact ⟨s, Or.inl ⟨hs1, hsk⟩,
        Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt y.2] using hyx.symm)⟩
    · refine ⟨n - s, Or.inr ⟨by omega, by omega⟩, Fin.ext ?_⟩
      have hm : x.1 + (n - s) ≡ y.1 [MOD n] := (hxy.add_right (n - s)).trans
        (by rw [show y.1 + s + (n - s) = y.1 + n by omega]; simp [Nat.ModEq])
      simpa [Nat.ModEq, Nat.mod_eq_of_lt y.2] using hm
  · rintro ⟨d, hd, rfl⟩
    have hdb : 1 ≤ d ∧ d < n := by rcases hd with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hne : (⟨(x.1 + d) % n, Nat.mod_lt _ hn0⟩ : Fin n) ≠ x := fun heq ↦ by
      have hd0 : d ≡ 0 [MOD n] := Nat.ModEq.add_left_cancel' x.1
        (by simpa [Nat.ModEq, Nat.mod_eq_of_lt x.2] using congrArg Fin.val heq)
      rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hdb.2] at hd0; omega
    refine ⟨hne.symm, ?_⟩; rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨d, ⟨h1, h2⟩, Or.inl (Nat.mod_modEq (x.1 + d) n)⟩
    · refine ⟨n - d, ⟨by omega, by omega⟩, Or.inr ?_⟩
      calc x.1 ≡ x.1 + n [MOD n] := by simp [Nat.ModEq]
        _ = (x.1 + d) + (n - d) := by omega
        _ ≡ (x.1 + d) % n + (n - d) [MOD n] := (Nat.mod_modEq _ n).symm.add_right (n - d)

/-- Every vertex of `SimpleGraph.cyclePowerGraph n k` has degree `2 * k` when `1 ≤ k` and `2 * k +
1 ≤ n`. -/
theorem degree_cyclePowerGraph {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) (x : Fin n) :
    (SimpleGraph.cyclePowerGraph n k).degree x = 2 * k := by
  have hn0 : 0 < n := (by omega); rw [← card_neighborFinset_eq_degree, nbr_cpg hn x]
  let S : Finset ℕ := Icc 1 k ∪ Icc (n - k) (n - 1)
  have hinj : Set.InjOn (fun d : ℕ ↦ (⟨(x.1 + d) % n, Nat.mod_lt _ hn0⟩ : Fin n)) (S : Set ℕ) :=
    fun d₁ hd₁ d₂ hd₂ heq ↦ by
      simp only [S, Finset.mem_coe, mem_union, mem_Icc] at hd₁ hd₂
      have hlt₁ : d₁ < n := by rcases hd₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hlt₂ : d₂ < n := by rcases hd₂ with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] using
        Nat.ModEq.add_left_cancel' x.1 (congrArg Fin.val heq)
  change (S.image _).card = 2 * k
  rw [card_image_of_injOn hinj, card_union_of_disjoint
    (Finset.disjoint_left.mpr fun d h1 h2 ↦ by rw [mem_Icc] at h1 h2; omega),
    Nat.card_Icc, Nat.card_Icc]; omega

/-- The edge set of `SimpleGraph.cyclePowerGraph n k` has size `k * n` when `2 * k + 1 ≤ n`. -/
theorem card_cyclePowerGraph_edgeFinset {n k : ℕ} (hn : 2 * k + 1 ≤ n) :
    (SimpleGraph.cyclePowerGraph n k).edgeFinset.card = k * n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hempty : (cpg n 0).edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ x y => simp
    simp [hempty]
  · have hsum := sum_degrees_eq_twice_card_edges (cyclePowerGraph n k)
    simp only [degree_cyclePowerGraph hk hn, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      at hsum
    have : n * (2 * k) = 2 * (k * n) := (by ring); omega

/-- Every hyperedge in `cyclePowerHypergraph n k` has cardinality `k * n` when `2 * k + 1 ≤ n`. -/
theorem sized_cyclePowerHypergraph {n k : ℕ} (hn : 2 * k + 1 ≤ n) : ((cyclePowerHypergraph n k :
    Set (Finset (Sym2 (Fin n)))).Sized (k * n)) := by
  intro S hS; obtain ⟨σ, rfl⟩ := mem_cyclePowerHypergraph_iff.mp hS
  rw [edgeFinset_map, card_map, card_cyclePowerGraph_edgeFinset hn]
private def rotFun {n : ℕ} (hn : 0 < n) (a : ℕ) (x : Fin n) : Fin n :=
  ⟨(a + x.1) % n, Nat.mod_lt _ hn⟩
private lemma rotFun_comp {n : ℕ} (hn : 0 < n) (a b : ℕ) (x : Fin n) : rotFun hn a (rotFun hn b x)
    = rotFun hn (a + b) x :=
  Fin.ext (by simp [rotFun, Nat.add_mod, add_assoc])
private def rotPerm {n : ℕ} (hn : 0 < n) (a : Fin n) : Equiv.Perm (Fin n) :=
  ⟨rotFun hn a.1, rotFun hn (n - a.1),
    fun x ↦ by
      rw [rotFun_comp, Nat.sub_add_cancel a.2.le]
      exact Fin.ext (by simp [rotFun, Nat.mod_eq_of_lt x.2]),
    fun x ↦ by
      rw [rotFun_comp, Nat.add_sub_cancel' a.2.le]
      exact Fin.ext (by simp [rotFun, Nat.mod_eq_of_lt x.2])⟩
private lemma rev_involutive {n : ℕ} (hn : 0 < n) :
    Function.Involutive (fun x : Fin n ↦ (⟨(n - x.1) % n, Nat.mod_lt _ hn⟩ : Fin n)) := fun x ↦ by
  ext; dsimp; rcases Nat.eq_zero_or_pos x.1 with hx0 | _
  · simp [hx0]
  · rw [Nat.mod_eq_of_lt (by omega : n - x.1 < n),
      show n - (n - x.1) = x.1 by have := x.2; omega, Nat.mod_eq_of_lt x.2]
private def revPerm {n : ℕ} (hn : 0 < n) : Equiv.Perm (Fin n) := (rev_involutive hn).toPerm _
@[simp] private lemma revPerm_val {n : ℕ} (hn : 0 < n) (x : Fin n) :
    (revPerm hn x).1 = (n - x.1) % n := by simp [revPerm, Function.Involutive.toPerm]
@[simp] private lemma revPerm_apply_revPerm {n : ℕ} (hn : 0 < n) (x : Fin n) :
    revPerm hn (revPerm hn x) = x := (revPerm hn).left_inv x
private lemma cpg_adj_rotPerm {n : ℕ} (k : ℕ) (hn : 0 < n) (a x y : Fin n) : (cpg n k).Adj (rotPerm
    hn a x) (rotPerm hn a y) ↔ (cpg n k).Adj x y := by
  have fwd : ∀ (b : ℕ) (hb : Function.Injective (rotFun hn b)) (u v : Fin n),
      (cpg n k).Adj u v → (cpg n k).Adj (rotFun hn b u) (rotFun hn b v) := fun b hb u v hadj ↦ by
    rw [cyclePowerGraph_adj] at hadj ⊢; rcases hadj with ⟨hne, s, hs, huv | hvu⟩
    · exact ⟨hb.ne hne, s, hs, Or.inl ((Nat.mod_modEq _ n).trans ((huv.add_left b).trans
        (by rw [← add_assoc]; exact (Nat.mod_modEq _ n).symm.add_right s)))⟩
    · exact ⟨hb.ne hne, s, hs, Or.inr ((Nat.mod_modEq _ n).trans ((hvu.add_left b).trans
        (by rw [← add_assoc]; exact (Nat.mod_modEq _ n).symm.add_right s)))⟩
  refine ⟨fun h ↦ ?_, fwd a.1 (rotPerm hn a).injective x y⟩
  have h' := fwd (n - a.1) (rotPerm hn a).symm.injective _ _ h
  change (cpg n k).Adj ((rotPerm hn a).symm _) ((rotPerm hn a).symm _) at h'
  rwa [(rotPerm hn a).symm_apply_apply, (rotPerm hn a).symm_apply_apply] at h'
private lemma cpg_adj_revPerm {n : ℕ} (k : ℕ) (hn : 0 < n) (x y : Fin n) : (cpg n k).Adj (revPerm
    hn x) (revPerm hn y) ↔ (cpg n k).Adj x y := by
  have step : ∀ (u v : Fin n) (s : ℕ), v.1 ≡ u.1 + s [MOD n] →
      (n - u.1) % n ≡ (n - v.1) % n + s [MOD n] := fun u v s huv ↦
    Nat.ModEq.add_right_cancel' v.1 <|
      calc (n - u.1) % n + v.1 ≡ (n - u.1) + (u.1 + s) [MOD n] := (Nat.mod_modEq _ n).add huv
        _ = ((n - v.1) + v.1) + s := by have := u.2; have := v.2; omega
        _ ≡ ((n - v.1) % n + v.1) + s [MOD n] :=
            ((Nat.mod_modEq _ n).symm.add_right v.1).add_right s
        _ = ((n - v.1) % n + s) + v.1 := by omega
  have fwd : ∀ u v : Fin n, (cpg n k).Adj u v → (cpg n k).Adj (revPerm hn u) (revPerm hn v) :=
    fun u v hadj ↦ by
      rw [cyclePowerGraph_adj] at hadj ⊢; rcases hadj with ⟨hne, s, hs, huv | hvu⟩
      · exact ⟨(revPerm hn).injective.ne hne, s, hs, Or.inr (by simpa using step u v s huv)⟩
      · exact ⟨(revPerm hn).injective.ne hne, s, hs, Or.inl (by simpa using step v u s hvu)⟩
  exact ⟨fun h ↦ by simpa using fwd (revPerm hn x) (revPerm hn y) h, fwd x y⟩
private def cpgStab (n k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun τ ↦ (cpg n k).edgeFinset.map (sym2Perm τ).toEmbedding = (cpg n k).edgeFinset
private lemma mem_cpgStab_iff {n k : ℕ} {τ : Equiv.Perm (Fin n)} : τ ∈ cpgStab n k ↔ ∀ x y : Fin n,
    (cpg n k).Adj (τ x) (τ y) ↔ (cpg n k).Adj x y := by
  simp only [cpgStab, mem_filter, mem_univ, true_and]; refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · have hmem : sym2Perm τ s(x, y) ∈ (cpg n k).edgeFinset.map (sym2Perm τ).toEmbedding ↔
        s(x, y) ∈ (cpg n k).edgeFinset :=
      ⟨fun hm ↦ by obtain ⟨a, ha, heq⟩ := mem_map.mp hm; exact (sym2Perm τ).injective heq ▸ ha,
        fun ha ↦ mem_map.mpr ⟨_, ha, rfl⟩⟩
    rw [h] at hmem; change s(τ x, τ y) ∈ (cpg n k).edgeFinset ↔ _ at hmem
    rwa [mem_edgeFinset, mem_edgeSet, mem_edgeFinset, mem_edgeSet] at hmem
  · ext e; induction e using Sym2.ind with | _ x y =>
    simp only [mem_map, Equiv.coe_toEmbedding, mem_edgeFinset]
    refine ⟨by rintro ⟨e', he', hmap⟩; induction e' using Sym2.ind with | _ a b =>
               rw [mem_edgeSet] at he' ⊢
               rcases Sym2.eq_iff.mp (show s(τ a, τ b) = s(x, y) from hmap) with
                 ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
               exacts [(h a b).mpr he', ((h a b).mpr he').symm],
      fun hxy ↦ ⟨s(τ.symm x, τ.symm y), by
        rw [mem_edgeSet] at hxy ⊢
        rwa [← h (τ.symm x) (τ.symm y), τ.apply_symm_apply, τ.apply_symm_apply], by simp⟩⟩
private lemma stab_mul {n k : ℕ} {α β : Equiv.Perm (Fin n)} (hα : α ∈ cpgStab n k) (hβ : β ∈
    cpgStab n k) : α * β ∈ cpgStab n k :=
  mem_cpgStab_iff.mpr fun _ _ ↦ (mem_cpgStab_iff.mp hα _ _).trans (mem_cpgStab_iff.mp hβ _ _)
private lemma stab_inv {n k : ℕ} {α : Equiv.Perm (Fin n)} (hα : α ∈ cpgStab n k) : α⁻¹ ∈ cpgStab n
    k :=
  mem_cpgStab_iff.mpr fun x y ↦ by
    have h := (mem_cpgStab_iff.mp hα (α.symm x) (α.symm y)).symm
    rwa [α.apply_symm_apply, α.apply_symm_apply] at h
private lemma card_sdiff_perm {n k : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ cpgStab n k) (u v : Fin
    n) : ((cpg n k).neighborFinset (τ u) \ (cpg n k).neighborFinset (τ v)).card = ((cpg n
    k).neighborFinset u \ (cpg n k).neighborFinset v).card := by
  have hadj := mem_cpgStab_iff.mp hτ
  refine card_bij (fun w _ ↦ τ.symm w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ τ.symm.injective h) fun w
    hw ↦ ?_
  · simp only [mem_sdiff, mem_neighborFinset] at hw ⊢
    exact ⟨(hadj u (τ.symm w)).mp (by simpa using hw.1),
      fun h ↦ hw.2 (by simpa using (hadj v (τ.symm w)).mpr h)⟩
  · simp only [mem_sdiff, mem_neighborFinset] at hw
    refine ⟨τ w, Finset.mem_coe.mpr (mem_sdiff.mpr ⟨?_, ?_⟩), by simp⟩ <;> rw [mem_neighborFinset]
    · exact (hadj u w).mpr hw.1
    · exact mt (hadj v w).mp hw.2
private lemma card_mul_stab (n k : ℕ) : (cyclePowerHypergraph n k).card * (cpgStab n k).card =
    n.factorial := by
  let f : Equiv.Perm (Fin n) → Finset (Sym2 (Fin n)) := fun σ ↦ (cpg n k).edgeFinset.map (sym2Perm
    σ).toEmbedding
  have himg : (univ : Finset (Equiv.Perm (Fin n))).image f = cyclePowerHypergraph n k := by
    ext S; simp only [mem_image, mem_univ, true_and, mem_cyclePowerHypergraph_iff, f]
    exact exists_congr fun σ ↦ by rw [edgeFinset_map]
  have hfib : ∀ S ∈ cyclePowerHypergraph n k,
      ((univ : Finset (Equiv.Perm (Fin n))).filter (fun σ ↦ f σ = S)).card =
        (cpgStab n k).card := fun S hS ↦ by
    obtain ⟨σ₀, -, rfl⟩ := mem_image.mp (himg.symm ▸ hS)
    refine card_bij (fun σ _ ↦ σ₀⁻¹ * σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ ↦ mul_left_cancel) fun τ hτ ↦
      ?_
    · simp only [mem_filter, mem_univ, true_and, cpgStab, f] at hσ ⊢
      have hmap := congrArg (Finset.map (sym2Perm σ₀⁻¹).toEmbedding) hσ
      rwa [map_sym2Perm, map_sym2Perm, inv_mul_cancel, map_sym2Perm_one] at hmap
    · simp only [cpgStab, mem_filter, mem_univ, true_and] at hτ
      refine ⟨σ₀ * τ, Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩), inv_mul_cancel_left ..⟩
      exact (map_sym2Perm _ σ₀ τ).symm.trans (congrArg _ hτ)
  have hcard := card_eq_sum_card_image f (univ : Finset (Equiv.Perm (Fin n)))
  rw [card_univ, Fintype.card_perm, Fintype.card_fin, himg, sum_congr rfl hfib, sum_const,
    smul_eq_mul] at hcard; exact hcard.symm
private def dihPerm {n : ℕ} (hn : 0 < n) (p : Bool × Fin n) : Equiv.Perm (Fin n) :=
  if p.1 then rotPerm hn p.2 * revPerm hn else rotPerm hn p.2
private lemma dihPerm_mem_stab {n : ℕ} (k : ℕ) (hn : 0 < n) (p : Bool × Fin n) : dihPerm hn p ∈
    cpgStab n k := by
  rw [mem_cpgStab_iff]; intro x y; rcases p with ⟨b, a⟩; cases b
  · simpa [dihPerm] using cpg_adj_rotPerm k hn a x y
  · simp only [dihPerm, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [cpg_adj_rotPerm, cpg_adj_revPerm]
private lemma dihPerm_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (dihPerm (by omega : 0 < n)) := by
  have hn0 : 0 < n := by omega
  rintro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ heq; have h0 := Equiv.Perm.ext_iff.mp heq ⟨0, hn0⟩
  have hv0 : ∀ b a, dihPerm hn0 (b, a) ⟨0, hn0⟩ = a := fun b a ↦ by
    cases b <;> (ext; simp [dihPerm, rotPerm, rotFun, Nat.mod_eq_of_lt a.2])
  rw [hv0, hv0] at h0; subst h0; by_cases hb : b₁ = b₂; · subst hb; rfl
  exfalso; have h1 := congrArg Fin.val (Equiv.Perm.ext_iff.mp heq ⟨1, by omega⟩)
  have hne : (a₁.1 + 1) % n ≠ (a₁.1 + (n - 1) % n) % n := fun h ↦ by
    rw [Nat.mod_eq_of_lt (by omega : n - 1 < n)] at h; have hc := Nat.ModEq.add_left_cancel' a₁.1 h
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hc; omega
  cases b₁ <;> cases b₂ <;> first | exact hb rfl | exact hne h1 | exact hne h1.symm
private lemma sdiff_one_le {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 2 ≤ n) :
    ((cpg n k).neighborFinset ⟨0, by omega⟩ \ (cpg n k).neighborFinset ⟨1, by omega⟩).card ≤ 2 := by
  refine (card_le_card (t := {⟨1, by omega⟩, ⟨n - k, by omega⟩}) fun x hx ↦ ?_).trans
    ((card_insert_le _ _).trans (by simp))
  obtain ⟨hx0, hx1⟩ := mem_sdiff.mp hx; rw [nbr_cpg (by omega), mem_image] at hx0 hx1
  obtain ⟨d, hd, hdx⟩ := hx0; rw [mem_union, mem_Icc, mem_Icc] at hd
  have hxv : x.1 = d := by
    simpa [Nat.mod_eq_of_lt (by rcases hd with ⟨_, _⟩ | ⟨_, _⟩ <;> omega : d < n)] using
      (congrArg Fin.val hdx).symm
  by_contra hnot; simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff] at hnot
  exact hx1 ⟨d - 1, mem_union.mpr (by
    rcases hd with ⟨_, _⟩ | ⟨_, _⟩ <;> [left; right] <;>
      exact mem_Icc.mpr ⟨by omega, by omega⟩),
    Fin.ext (by dsimp; rw [show 1 + (d - 1) = d by
      rcases hd with ⟨_, _⟩ | ⟨_, _⟩ <;> omega, ← hxv, Nat.mod_eq_of_lt x.2])⟩
private lemma sdiff_step_ge {n k d : ℕ} (hn : 4 * k + 2 ≤ n) (hd2 : 2 ≤ d) (hdk : d ≤ k) :
    3 ≤ ((cpg n k).neighborFinset ⟨0, by omega⟩ \ (cpg n k).neighborFinset ⟨d, by omega⟩).card := by
  let z0 : Fin n := ⟨0, by omega⟩; let vd : Fin n := ⟨d, by omega⟩
  let B : Finset (Fin n) := {vd, ⟨n - k, by omega⟩, ⟨n - k + 1, by omega⟩}
  have hB_card : B.card = 3 := by
    rw [card_insert_of_notMem, card_pair (Fin.ne_of_val_ne (by dsimp; omega))]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨Fin.ne_of_val_ne (by dsimp [vd]; omega), Fin.ne_of_val_ne (by dsimp [vd]; omega)⟩
  rw [← hB_card]; refine card_le_card fun x hx ↦ mem_sdiff.mpr ⟨?_, fun hm ↦ ?_⟩
  · rw [nbr_cpg (by omega), mem_image]
    refine ⟨x.1, ?_, Fin.ext (by dsimp [z0]; rw [zero_add, Nat.mod_eq_of_lt x.2])⟩
    simp only [B, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl
    · exact mem_union_left _ (mem_Icc.mpr ⟨by dsimp [vd]; omega, hdk⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨le_rfl, by dsimp; omega⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩)
  · have hxv : x.1 = d ∨ x.1 = n - k ∨ x.1 = n - k + 1 := by
      simp only [B, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> simp [vd]
    rw [nbr_cpg (by omega), mem_image] at hm; obtain ⟨r, hr, hrx⟩ := hm
    rw [mem_union, mem_Icc, mem_Icc] at hr; have hval := congrArg Fin.val hrx; dsimp [vd] at hval
    have hlt2 : d + r < 2 * n := by rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rcases mod_eq_or_add (d + r) n hlt2 with h | h <;> rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
private lemma stab_img_one {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ cpgStab n k) (h0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    σ ⟨1, by omega⟩ = ⟨1, by omega⟩ ∨ σ ⟨1, by omega⟩ = ⟨n - 1, by omega⟩ := by
  have hn0 : 0 < n := by omega
  have hadj01 : (cpg n k).Adj ⟨0, hn0⟩ ⟨1, by omega⟩ :=
    cyclePowerGraph_adj.mpr ⟨Fin.ne_of_val_ne (by simp), 1, mem_Icc.mpr ⟨le_rfl, hk⟩, Or.inl rfl⟩
  have hmem : σ ⟨1, by omega⟩ ∈ (cpg n k).neighborFinset ⟨0, hn0⟩ := by
    rw [mem_neighborFinset, ← h0]; exact (mem_cpgStab_iff.mp hσ _ _).mpr hadj01
  have hle2 : ((cpg n k).neighborFinset ⟨0, hn0⟩ \
      (cpg n k).neighborFinset (σ ⟨1, by omega⟩)).card ≤ 2 := by
    have hc := card_sdiff_perm hσ ⟨0, hn0⟩ ⟨1, by omega⟩
    rw [h0] at hc; exact hc.trans_le (sdiff_one_le hk hn)
  rw [nbr_cpg (by omega)] at hmem; simp only [mem_image, mem_union, mem_Icc, zero_add] at hmem
  obtain ⟨d, ⟨hd1, hdk⟩ | ⟨hd1, hdn⟩, hd_eq⟩ := hmem
  · rcases eq_or_lt_of_le hd1 with rfl | hd2
    · exact Or.inl (hd_eq.symm.trans (Fin.ext (Nat.mod_eq_of_lt (by omega))))
    · exfalso; have hσ1 : σ ⟨1, by omega⟩ = ⟨d, by omega⟩ :=
        hd_eq.symm.trans (Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega)))
      rw [hσ1] at hle2; have := sdiff_step_ge hn hd2 hdk; omega
  · rcases eq_or_lt_of_le hdn with rfl | hdn2
    · exact Or.inr (hd_eq.symm.trans (Fin.ext (Nat.mod_eq_of_lt (by omega))))
    · exfalso; have hrev_d : revPerm hn0 (σ ⟨1, by omega⟩) = ⟨n - d, by omega⟩ := by
        rw [← hd_eq]; ext; rw [revPerm_val]; dsimp
        rw [Nat.mod_eq_of_lt (by omega : d < n), Nat.mod_eq_of_lt (by omega : n - d < n)]
      have hrev0 : revPerm hn0 ⟨0, hn0⟩ = ⟨0, hn0⟩ := Fin.ext (by simp)
      have hc := card_sdiff_perm (mem_cpgStab_iff.mpr (cpg_adj_revPerm k hn0)) ⟨0, hn0⟩
        (σ ⟨1, by omega⟩)
      rw [hrev0, hrev_d] at hc
      have := sdiff_step_ge hn (by omega : 2 ≤ n - d) (by omega : n - d ≤ k); omega
private lemma aut_eq_one {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 2 ≤ n) (ρ : Equiv.Perm (Fin n))
    (hρ : ρ ∈ cpgStab n k) (h0 : ρ ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (h1 : ρ ⟨1, by omega⟩ = ⟨1, by omega⟩) : ρ = 1 := by
  have hn0 : 0 < n := by omega
  have hstep : ∀ m : ℕ, (hm : m < n) → ρ ⟨m, hm⟩ = ⟨m, hm⟩ := fun m ↦ by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm; rcases m with _ | _ | m₂; · exact h0
      · exact h1
      have hm0 : m₂ < n := (by omega); have hm1 : m₂ + 1 < n := by omega
      let sh := rotPerm hn0 ⟨m₂ + 1, hm1⟩
      have hsh : sh ∈ cpgStab n k := dihPerm_mem_stab k hn0 (false, _); let σ := sh⁻¹ * ρ * sh
      have hsh0 : sh ⟨0, hn0⟩ = ⟨m₂ + 1, hm1⟩ :=
        Fin.ext (by dsimp [sh, rotPerm, rotFun]; exact Nat.mod_eq_of_lt hm1)
      have hsh1 : sh ⟨1, by omega⟩ = ⟨m₂ + 2, hm⟩ :=
        Fin.ext (by dsimp [sh, rotPerm, rotFun]; exact Nat.mod_eq_of_lt hm)
      have hσ0 : σ ⟨0, hn0⟩ = ⟨0, hn0⟩ := by
        change sh⁻¹ (ρ (sh ⟨0, hn0⟩)) = _; rw [hsh0, ih (m₂ + 1) (by omega) hm1, ← hsh0]; simp
      rcases stab_img_one hk hn (stab_mul (stab_mul (stab_inv hsh) hρ) hsh) hσ0 with hσ1 | hσn1
      · simpa [σ, hsh1] using congrArg sh hσ1
      · exfalso; have happ : ρ ⟨m₂ + 2, hm⟩ = sh ⟨n - 1, by omega⟩ := by
          simpa [σ, hsh1] using congrArg sh hσn1
        have hprev : sh ⟨n - 1, by omega⟩ = ⟨m₂, hm0⟩ := Fin.ext (by
          dsimp [sh, rotPerm, rotFun]; rw [show m₂ + 1 + (n - 1) = m₂ + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hm0])
        rw [hprev, ← ih m₂ (by omega) hm0] at happ
        have := congrArg Fin.val (ρ.injective happ); dsimp at this; omega
  exact Equiv.ext fun x ↦ hstep x.1 x.2
private lemma stab_sub_dih {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 2 ≤ n) :
    cpgStab n k ⊆ (univ : Finset (Bool × Fin n)).image (dihPerm (by omega)) := fun τ hτ ↦ by
  have hn0 : 0 < n := (by omega); let a := τ ⟨0, hn0⟩; let r := rotPerm hn0 a
  have hr : r ∈ cpgStab n k := dihPerm_mem_stab k hn0 (false, a)
  have hτ₁ : r⁻¹ * τ ∈ cpgStab n k := stab_mul (stab_inv hr) hτ
  have h0 : (r⁻¹ * τ) ⟨0, hn0⟩ = ⟨0, hn0⟩ := by
    change r⁻¹ a = _; rw [show a = r ⟨0, hn0⟩ from
      Fin.ext (by dsimp [r, rotPerm, rotFun]; exact (Nat.mod_eq_of_lt a.2).symm)]; simp
  rw [mem_image]; rcases stab_img_one hk hn hτ₁ h0 with h1 | hn1
  · have hid := aut_eq_one hk hn (r⁻¹ * τ) hτ₁ h0 h1
    exact ⟨(false, a), mem_univ _, by simp [dihPerm, r, inv_mul_eq_one.mp hid]⟩
  · have hrev : revPerm hn0 ∈ cpgStab n k := mem_cpgStab_iff.mpr (cpg_adj_revPerm k hn0)
    have hid := aut_eq_one hk hn (revPerm hn0 * (r⁻¹ * τ)) (stab_mul hrev hτ₁)
      (by change revPerm hn0 ((r⁻¹ * τ) ⟨0, hn0⟩) = _; rw [h0]; ext; simp)
      (by change revPerm hn0 ((r⁻¹ * τ) ⟨1, by omega⟩) = _; rw [hn1]; ext; rw [revPerm_val]
          dsimp; rw [show n - (n - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < n)])
    have hrev_sq : revPerm hn0 * revPerm hn0 = 1 := Equiv.ext (revPerm_apply_revPerm hn0)
    refine ⟨(true, a), mem_univ _, ?_⟩; simp only [dihPerm, ↓reduceIte]
    calc r * revPerm hn0 = r * revPerm hn0 * (revPerm hn0 * (r⁻¹ * τ)) := by rw [hid, mul_one]
      _ = r * (revPerm hn0 * revPerm hn0) * (r⁻¹ * τ) := by simp only [mul_assoc]
      _ = τ := by rw [hrev_sq, mul_one, mul_inv_cancel_left]

/-- For `1 ≤ k` and `4 * k + 2 ≤ n`, `(cyclePowerHypergraph n k).card = (n - 1).factorial / 2`. -/
theorem card_cyclePowerHypergraph_eq {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 2 ≤ n) :
    (cyclePowerHypergraph n k).card = (n - 1).factorial / 2 := by
  have hn0 : 0 < n := by omega
  have hstab_eq : cpgStab n k = (univ : Finset (Bool × Fin n)).image (dihPerm hn0) :=
    Subset.antisymm (stab_sub_dih hk hn) fun τ hτ ↦ by
      obtain ⟨p, _, rfl⟩ := mem_image.mp hτ; exact dihPerm_mem_stab k hn0 p
  have hstab : (cpgStab n k).card = 2 * n := by
    rw [hstab_eq, card_image_of_injective _ (dihPerm_injective (by omega)), card_univ,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hmul := card_mul_stab n k
  have hfac : n.factorial = n * (n - 1).factorial := by
    rcases n with _ | m; · omega
    simp [Nat.factorial_succ]
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (by omega : 0 < 2) (by omega : 2 ≤ n - 1)
  rw [hstab, hfac, hq] at hmul; rw [hq, show (2 * q) / 2 = q by omega]
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * n) (by linarith)

/-- For `1 ≤ k` and `3 ≤ n`, `(cyclePowerHypergraph n k).card ≤ (n - 1).factorial / 2`. -/
theorem card_cyclePowerHypergraph_le_half_factorial {n k : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) :
    (cyclePowerHypergraph n k).card ≤ (n - 1).factorial / 2 := by
  have _ := hk; have hn0 : 0 < n := by omega
  have hge : 2 * n ≤ (cpgStab n k).card := by
    calc 2 * n = ((univ : Finset (Bool × Fin n)).image (dihPerm hn0)).card := by
          rw [card_image_of_injective _ (dihPerm_injective hn), card_univ, Fintype.card_prod,
            Fintype.card_bool, Fintype.card_fin]
      _ ≤ (cpgStab n k).card := card_le_card fun τ hτ ↦ by
          obtain ⟨p, _, rfl⟩ := mem_image.mp hτ; exact dihPerm_mem_stab k hn0 p
  have hfac : n.factorial = n * (n - 1).factorial := by
    rcases n with _ | m; · omega
    simp [Nat.factorial_succ]
  have hle := (Nat.mul_le_mul_left _ hge).trans_eq ((card_mul_stab n k).trans hfac)
  have : (cyclePowerHypergraph n k).card * 2 ≤ (n - 1).factorial := (by nlinarith); omega

end StructureAndCardinality

/-! ### 2. Hyperedge Containment Upper Bound -/

section PropositionOne
private abbrev mapEdges {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Sym2 (Fin n)) :=
  ((cpg n k).map σ.toEmbedding).edgeFinset
private lemma adj_symm_of_mem {n k : ℕ} {σ : Equiv.Perm (Fin n)} {u v : Fin n} (h : s(u, v) ∈
    mapEdges k σ) : (cpg n k).Adj (σ.symm u) (σ.symm v) := by
  rw [mapEdges, mem_edgeFinset, mem_edgeSet, SimpleGraph.map_adj] at h
  obtain ⟨a, b, hab, rfl, rfl⟩ := h; simpa using hab
private lemma eq_of_modEq_lt {a b : ℤ} {n : ℕ} (h : a ≡ b [ZMOD (n : ℤ)]) (hlt : -(n : ℤ) < a - b ∧
    a - b < n) : a = b := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp h.symm
  have hq0 : q = 0 := by rcases lt_trichotomy q 0 with _ | rfl | _ <;> nlinarith
  rw [hq0, mul_zero] at hq; linarith
private lemma arc_edges_le {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)} {k : ℕ} (hk : 1 ≤ k)
    (hne : E.Nonempty) (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (pos : V → ℤ) (hinj : Set.InjOn pos
    (activeVerts E : Set V)) (hdist : ∀ u v : V, s(u, v) ∈ E → |pos u - pos v| ≤ (k : ℤ)) : E.card
    + (2 * k - 1) ≤ k * (activeVerts E).card := by
  let A := activeVerts E
  have hmA : ∀ {u v}, s(u, v) ∈ E → u ∈ A ∧ v ∈ A := fun h ↦ ⟨mem_activeVerts_iff.mpr ⟨_, h,
    Sym2.mem_mk_left ..⟩, mem_activeVerts_iff.mpr ⟨_, h, Sym2.mem_mk_right ..⟩⟩
  have hv2 : 2 ≤ A.card := by
    obtain ⟨e, he⟩ := hne; induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hdiag s(a, b) he
    exact (card_pair hab).symm.trans_le (card_le_card (insert_subset_iff.mpr ⟨(hmA he).1,
      singleton_subset_iff.mpr (hmA he).2⟩))
  let P := A.image pos; have hP_card : P.card = A.card := card_image_of_injOn hinj
  have hP_ne : P.Nonempty := card_pos.mp (by omega); let m₁ := P.max' hP_ne
  have hP₁_ne : (P.erase m₁).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem (max'_mem P hP_ne)]; omega)
  let m₂ := (P.erase m₁).max' hP₁_ne; let R := (P.erase m₁).erase m₂
  have hR_card : R.card = A.card - 2 := by
    rw [card_erase_of_mem (max'_mem _ hP₁_ne), card_erase_of_mem (max'_mem P hP_ne), hP_card]; omega
  let target : Finset (Sym2 ℤ) := insert s(m₂, m₁) (R.biUnion fun x ↦ (Icc (x + 1) (x + (k :
    ℤ))).image fun y ↦ s(x, y))
  have hmaps : Set.MapsTo (Sym2.map pos) (E : Set (Sym2 V)) (target : Set (Sym2 ℤ)) := fun e he ↦ by
    rw [Finset.mem_coe] at he ⊢; induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hdiag s(a, b) he
    obtain ⟨haA, hbA⟩ := hmA he
    have hstep : ∀ x y : ℤ, x ∈ P → y ∈ P → x < y → y - x ≤ (k : ℤ) → s(x, y) ∈ target :=
      fun x y hx hy hlt hd ↦ by
        have hy_le : y ≤ m₁ := le_max' P y hy
        by_cases hx₂ : x = m₂
        · subst hx₂; have hy₁ : y = m₁ := by
            by_contra hne; have := le_max' (P.erase m₁) y (mem_erase.mpr ⟨hne, hy⟩); omega
          subst hy₁; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_biUnion.mpr ⟨x,
            mem_erase.mpr ⟨hx₂, mem_erase.mpr ⟨by omega, hx⟩⟩,
            mem_image.mpr ⟨y, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩)
    rcases lt_or_gt_of_ne (fun h ↦ hab (hinj haA hbA h)) with hlt | hgt
    · exact hstep (pos a) (pos b) (mem_image_of_mem pos haA) (mem_image_of_mem pos hbA) hlt
        ((le_abs_self _).trans (by rw [abs_sub_comm]; exact hdist a b he))
    · rw [Sym2.map_mk, Sym2.eq_swap]
      exact hstep (pos b) (pos a) (mem_image_of_mem pos hbA) (mem_image_of_mem pos haA) hgt
        ((le_abs_self _).trans (hdist a b he))
  have hinj_map : Set.InjOn (Sym2.map pos) (E : Set (Sym2 V)) := fun e₁ he₁ e₂ he₂ heq ↦ by
    rw [Finset.mem_coe] at he₁ he₂
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    rcases Sym2.eq_iff.mp (show s(pos a₁, pos b₁) = s(pos a₂, pos b₂) from heq) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hinj (hmA he₁).1 (hmA he₂).1 h1, hinj (hmA he₁).2 (hmA he₂).2 h2]
    · rw [hinj (hmA he₁).1 (hmA he₂).2 h1, hinj (hmA he₁).2 (hmA he₂).1 h2, Sym2.eq_swap]
  have hcard_le : E.card ≤ 1 + (A.card - 2) * k := by
    refine ((card_le_card_of_injOn (Sym2.map pos) hmaps hinj_map).trans (card_insert_le _ _)).trans
      ?_
    rw [add_comm _ 1]; refine Nat.add_le_add_left ?_ 1
    refine (card_biUnion_le.trans (sum_le_sum (g := fun _ ↦ k) fun x _ ↦
      card_image_le.trans (by rw [Int.card_Icc]; omega))).trans ?_
    rw [sum_const, smul_eq_mul, hR_card]
  have hmul : (A.card - 2) * k + 2 * k = k * A.card := by
    rw [← Nat.add_mul, show A.card - 2 + 2 = A.card by omega, mul_comm]
  change E.card + (2 * k - 1) ≤ k * A.card; omega
private lemma int_offset_adj {n k : ℕ} {x y : Fin n} (hadj : (cpg n k).Adj x y) : ∃ δ : ℤ, |δ| ≤ (k
    : ℤ) ∧ (y.1 : ℤ) ≡ (x.1 : ℤ) + δ [ZMOD (n : ℤ)] := by
  rw [cyclePowerGraph_adj] at hadj; rcases hadj with ⟨_, s, hs, hyx | hxy⟩ <;> rw [mem_Icc] at hs
  · exact ⟨(s : ℤ), by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hs.2,
      by exact_mod_cast Int.natCast_modEq_iff.mpr hyx⟩
  · refine ⟨-(s : ℤ), by rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast hs.2, ?_⟩
    have hz : (x.1 : ℤ) ≡ (y.1 : ℤ) + (s : ℤ) [ZMOD (n : ℤ)] := by
      exact_mod_cast Int.natCast_modEq_iff.mpr hxy
    simpa [sub_eq_add_neg] using hz.symm.sub_right (s : ℤ)
private lemma comp_edge_bd {n k : ℕ} (hk : 1 ≤ k) {σ₀ : Equiv.Perm (Fin n)} {T : Finset (Sym2 (Fin
    n))} (hT_sub : T ⊆ mapEdges k σ₀) (ht : T.card ≤ n / (3 * k)) (C : ((edgeSetGraph T).induce
    (activeVerts T : Set (Fin n))).ConnectedComponent) : (componentEdgeSet T C).card + (2 * k - 1)
    ≤ k * (activeVerts (componentEdgeSet T C)).card := by
  let E := componentEdgeSet T C; have hE_sub_T : E ⊆ T := componentEdgeSet_subset
  have hE_sub := hE_sub_T.trans hT_sub; have hE_ne : E.Nonempty := componentEdgeSet_nonempty C
  have hdiag : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ ((cpg n k).map
    σ₀.toEmbedding).not_isDiag_of_mem_edgeFinset (hE_sub he)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (card_pos.mpr hE_ne)) with hcard1 | hcard2
  · obtain ⟨e, he_eq⟩ := card_eq_one.mp hcard1.symm; induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := by
      simpa [Sym2.mk_isDiag_iff] using hdiag s(a, b) (he_eq ▸ mem_singleton_self _)
    have hverts : activeVerts E = {a, b} := by
      rw [he_eq]; ext x; simp [mem_activeVerts_iff, Sym2.mem_iff]
    rw [← hcard1, hverts, card_pair hab]; omega
  · have h3k : 3 * k * E.card ≤ n := (Nat.mul_le_mul_left _ (card_le_card hE_sub_T)).trans
      ((Nat.mul_le_mul_left _ ht).trans (Nat.mul_div_le n (3 * k)))
    have hlt_n : 2 * k * E.card + k < n := by nlinarith
    let g : Fin n → ℤ := fun u ↦ ((σ₀.symm u).1 : ℤ)
    have hadj_step : ∀ u v : Fin n, s(u, v) ∈ E → ∃ δ : ℤ, |δ| ≤ k ∧ g v ≡ g u + δ [ZMOD n] := fun
      u v he ↦ int_offset_adj (adj_symm_of_mem (hE_sub he))
    let H := (edgeSetGraph E).induce (activeVerts E : Set (Fin n))
    have hwalk : ∀ {a b : ↥(activeVerts E : Set (Fin n))} (p : H.Walk a b),
        ∃ z : ℤ, |z| ≤ (k : ℤ) * p.length ∧ g b.1 ≡ g a.1 + z [ZMOD n] := by
      intro a b p; induction p with
      | nil => exact ⟨0, by simp, by simp⟩
      | @cons x y _ hadj _ ih =>
        obtain ⟨δ, hδ, hm₁⟩ := hadj_step x.1 y.1 (edgeSetGraph_adj.mp hadj).1
        obtain ⟨z', hz', hm₂⟩ := ih
        refine ⟨δ + z', ?_, by rw [← add_assoc]; exact hm₂.trans (hm₁.add_right z')⟩
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        exact (abs_add_le δ z').trans ((add_le_add hδ hz').trans_eq (by ring))
    have hconn : H.Connected := activeComponentCount_eq_one_iff.mp
      (activeComponentCount_componentEdgeSet C)
    let r₀ := hconn.nonempty.some
    have hex_pos : ∀ u ∈ activeVerts E, ∃ z : ℤ, |z| ≤ (k * E.card : ℕ) ∧
        g u ≡ g r₀.1 + z [ZMOD n] := fun u hu ↦ by
      let q := (hconn.preconnected r₀ ⟨u, hu⟩).some.toPath; obtain ⟨z, hz, hm⟩ := hwalk q.1
      have hlen : q.1.length ≤ E.card := by
        rw [← SimpleGraph.Walk.length_edges, ← List.toFinset_card_of_nodup q.2.isTrail.edges_nodup]
        refine card_le_card_of_injOn (Sym2.map Subtype.val) (fun e he ↦ ?_) (Sym2.map.injective
          Subtype.val_injective).injOn
        rw [Finset.mem_coe, List.mem_toFinset] at he; have hed := q.1.edges_subset_edgeSet he
        induction e using Sym2.ind with | _ x y =>
        rw [mem_edgeSet] at hed; exact Finset.mem_coe.mpr (edgeSetGraph_adj.mp hed).1
      exact ⟨z, hz.trans (by push_cast; gcongr), hm⟩
    let pos : Fin n → ℤ := fun u ↦ if hu : u ∈ activeVerts E then (hex_pos u hu).choose else 0
    have hsp : ∀ u (hu : u ∈ activeVerts E),
        |pos u| ≤ (k * E.card : ℕ) ∧ g u ≡ g r₀.1 + pos u [ZMOD n] := fun u hu ↦ by
      dsimp only [pos]; split_ifs; exact (hex_pos u hu).choose_spec
    have hinj : Set.InjOn pos (activeVerts E : Set (Fin n)) := fun u hu v hv heq ↦ by
      have hm := (hsp u hu).2; rw [heq] at hm
      have hge := eq_of_modEq_lt (hm.trans (hsp v hv).2.symm)
        (by dsimp [g]; have := (σ₀.symm u).2; have := (σ₀.symm v).2; omega)
      exact σ₀.symm.injective (Fin.ext (by dsimp [g] at hge; omega))
    have hdist : ∀ u v : Fin n, s(u, v) ∈ E → |pos u - pos v| ≤ (k : ℤ) := fun u v he ↦ by
      have hu := mem_activeVerts_iff.mpr ⟨s(u, v), he, Sym2.mem_mk_left u v⟩
      have hv := mem_activeVerts_iff.mpr ⟨s(u, v), he, Sym2.mem_mk_right u v⟩
      obtain ⟨δ, hδ, hmuv⟩ := hadj_step u v he
      have hmd := Int.ModEq.add_left_cancel' (g r₀.1) ((hsp v hv).2.symm.trans
        (hmuv.trans (by simpa [add_assoc] using ((hsp u hu).2.add_right δ))))
      have hbu := abs_le.mp (hsp u hu).1; have hbv := abs_le.mp (hsp v hv).1; have := abs_le.mp hδ
      have hpv := eq_of_modEq_lt hmd (by constructor <;> push_cast at hbu hbv ⊢ <;> linarith)
      rw [show pos u - pos v = -δ by linarith, abs_neg]; exact hδ
    exact arc_edges_le hk hE_ne hdiag pos hinj hdist
private lemma tot_edge_bd {n k : ℕ} (hk : 1 ≤ k) {σ₀ : Equiv.Perm (Fin n)} {T : Finset (Sym2 (Fin
    n))} (hT_sub : T ⊆ mapEdges k σ₀) (ht : T.card ≤ n / (3 * k)) : T.card + (2 * k - 1) *
    activeComponentCount T ≤ k * (activeVerts T).card := by
  let H := (edgeSetGraph T).induce (activeVerts T : Set (Fin n))
  have hpart : univ.biUnion (fun C : H.ConnectedComponent ↦ activeVerts (componentEdgeSet T C)) =
      activeVerts T := by
    ext v; simp only [mem_biUnion, mem_univ, true_and, mem_activeVerts_componentEdgeSet_iff]
    exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨_, hv, rfl⟩⟩
  have hdisj : Pairwise (fun C₁ C₂ : H.ConnectedComponent ↦ Disjoint (activeVerts (componentEdgeSet
    T C₁)) (activeVerts (componentEdgeSet T C₂))) := fun _ _ hne ↦ Finset.disjoint_left.mpr fun _
    hv₁ hv₂ ↦ hne ((mem_activeVerts_componentEdgeSet_iff.mp hv₁).2.symm.trans
    (mem_activeVerts_componentEdgeSet_iff.mp hv₂).2)
  have hv_sum : ∑ C : H.ConnectedComponent, (activeVerts (componentEdgeSet T C)).card =
      (activeVerts T).card := by rw [← card_biUnion (fun _ _ _ _ hne ↦ hdisj hne), hpart]
  calc T.card + (2 * k - 1) * activeComponentCount T
      = ∑ C : H.ConnectedComponent, ((componentEdgeSet T C).card + (2 * k - 1)) := by
        rw [sum_add_distrib, sum_card_componentEdgeSet, sum_const, card_univ, smul_eq_mul,
          mul_comm, activeComponentCount_def]
    _ ≤ ∑ C : H.ConnectedComponent, k * (activeVerts (componentEdgeSet T C)).card :=
        sum_le_sum fun C _ ↦ comp_edge_bd hk hT_sub ht C
    _ = k * (activeVerts T).card := by rw [← mul_sum, hv_sum]
private def rankIn {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (a : Fin n) : ℕ :=
  if a ∈ U then (U.filter (fun b ↦ (σ.symm b).1 < (σ.symm a).1)).card else 0
private def nextRank {n : ℕ} (U : Finset (Fin n)) (w : Fin n) (j : ℕ) (r : Fin n → ℕ) (a : Fin n) :
    ℕ :=
  if a = w then j else if a ∈ U then (if r a < j then r a else r a + 1) else 0
private lemma rankIn_insert {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n)) {w : Fin n} (hw :
    w ∉ U) : rankIn σ (insert w U) = nextRank U w ((U.filter (fun b ↦ (σ.symm b).1 < (σ.symm
    w).1)).card) (rankIn σ U) := by
  set j := (U.filter (fun b ↦ (σ.symm b).1 < (σ.symm w).1)).card
  funext a; dsimp only [rankIn, nextRank]
  by_cases haw : a = w; · subst haw; simp [filter_insert, j]
  simp only [haw, ↓reduceIte, mem_insert]; by_cases haU : a ∈ U
  · simp only [haU, or_true, ↓reduceIte, filter_insert]
    have hne : (σ.symm a).1 ≠ (σ.symm w).1 := fun h ↦ haw (σ.symm.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hr_lt : (U.filter (fun b ↦ (σ.symm b).1 < (σ.symm a).1)).card < j :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun b hb ↦ by rw [mem_filter] at hb ⊢; exact ⟨hb.1, hb.2.trans hlt⟩, fun h ↦ by
            have hm : a ∈ U.filter (fun b ↦ (σ.symm b).1 < (σ.symm w).1) := mem_filter.mpr ⟨haU,
              hlt⟩
            rw [← h, mem_filter] at hm; exact lt_irrefl _ hm.2⟩)
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ absurd hr_lt h]
    · have hj_le : j ≤ (U.filter (fun b ↦ (σ.symm b).1 < (σ.symm a).1)).card :=
        card_le_card fun b hb ↦ by rw [mem_filter] at hb ⊢; exact ⟨hb.1, hb.2.trans hgt⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h,
        card_insert_of_notMem fun hm ↦ hw (mem_filter.mp hm).1,
        ite_eq_right_iff.mpr (by omega)]
  · simp [haU]
private lemma card_rankIn_ins {n : ℕ} (G : Finset (Equiv.Perm (Fin n))) (U : Finset (Fin n)) {w :
    Fin n} (hw : w ∉ U) (S : (Fin n → ℕ) → Finset ℕ) (M : ℕ) (hS : ∀ r, (S r).card ≤ M) (hmem : ∀ σ
    ∈ G, (U.filter (fun b ↦ (σ.symm b).1 < (σ.symm w).1)).card ∈ S (rankIn σ U)) : (G.image (fun σ
    ↦ rankIn σ (insert w U))).card ≤ M * (G.image (fun σ ↦ rankIn σ U)).card := by
  have hsub : G.image (fun σ ↦ rankIn σ (insert w U)) ⊆
      (G.image (fun σ ↦ rankIn σ U)).biUnion fun r ↦
        (S r).image fun j ↦ nextRank U w j r := fun r' hr' ↦ by
    obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hr'
    exact mem_biUnion.mpr ⟨rankIn σ U, mem_image_of_mem _ hσ, mem_image.mpr ⟨_, hmem σ hσ,
      (rankIn_insert σ U hw).symm⟩⟩
  exact (((card_le_card hsub).trans card_biUnion_le).trans
    (sum_le_sum fun r _ ↦ card_image_le.trans (hS r))).trans_eq
    (by rw [sum_const, smul_eq_mul, mul_comm])
private def slots (m i k : ℕ) : Finset ℕ :=
  (Ico 0 (2 * k)).image fun d ↦ (i + m * (k + 1) - k + d) % m + 1
private lemma card_slots_le (m i k : ℕ) : (slots m i k).card ≤ 2 * k :=
  card_image_le.trans (by simp)
private lemma mem_slots {m i k j q : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) (hlo : i + m * (k + 1) - k ≤ j
    - 1 + m * q) (hhi : j - 1 + m * q < i + m * (k + 1) + k) : j ∈ slots m i k := by
  have hmk : k ≤ m * (k + 1) :=
    le_trans (by omega : k ≤ k + 1) (Nat.le_mul_of_pos_left _ (by omega))
  refine mem_image.mpr ⟨j - 1 + m * q - (i + m * (k + 1) - k), mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [show i + m * (k + 1) - k + (j - 1 + m * q - (i + m * (k + 1) - k)) = j - 1 + m * q by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : j - 1 < m)]; omega
private lemma filter_lt_split {α : Type*} (A : Finset α) (f : α → ℕ) {a b : ℕ} (hab : a ≤ b) :
    (A.filter (fun z ↦ f z < b)).card = (A.filter (fun z ↦ f z < a)).card + (A.filter (fun z ↦ a ≤
    f z ∧ f z < b)).card := by
  classical
  rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega), ← filter_or]
  exact congrArg card (filter_congr fun _ _ ↦ by omega)
private lemma mem_slots_adj {n k : ℕ} (hk : 1 ≤ k) (hn : 3 * k ≤ n)
    {σ : Equiv.Perm (Fin n)} {u₀ u w : Fin n} {A : Finset (Fin n)}
    (hσ0 : σ ⟨0, by omega⟩ = u₀) (hu₀ : u₀ ∈ A) (hu : u ∈ A) (hw : w ∉ A)
    (hadj : (cpg n k).Adj (σ.symm u) (σ.symm w)) :
    (A.filter (fun a ↦ (σ.symm a).1 < (σ.symm w).1)).card ∈ slots A.card (rankIn σ A u) k := by
  have hn0 : 0 < n := by omega
  simp only [rankIn, hu, ↓reduceIte]; let f : Fin n → ℕ := fun a ↦ (σ.symm a).1
  let m := A.card; let x := f u; let y := f w
  let i := (A.filter (fun a ↦ f a < x)).card; let j := (A.filter (fun a ↦ f a < y)).card
  have hx_lt : x < n := (σ.symm u).2; have hy_lt : y < n := (σ.symm w).2
  have hm_pos : 1 ≤ m := card_pos.mpr ⟨u, hu⟩
  have hy_pos : 0 < y := by
    by_contra hy0
    have h0 : σ.symm w = ⟨0, hn0⟩ := Fin.ext (by change ¬ 0 < (σ.symm w).1 at hy0; dsimp; omega)
    exact hw ((show w = u₀ by rw [← hσ0, ← h0]; simp) ▸ hu₀)
  have hj_pos : 1 ≤ j := card_pos.mpr ⟨u₀, mem_filter.mpr ⟨hu₀, by
    have : σ.symm u₀ = ⟨0, hn0⟩ := σ.injective (by simpa using hσ0.symm)
    simpa [f, this] using hy_pos⟩⟩
  have hj_le : j ≤ m := card_filter_le _ _
  have hi_lt : i < m := card_lt_card (filter_ssubset.mpr ⟨u, hu, lt_irrefl x⟩)
  have hAf : A.filter (fun a ↦ f a < n) = A := filter_true_of_mem fun a _ ↦ (σ.symm a).2
  have hy_succ : A.filter (fun a ↦ f a < y + 1) = A.filter (fun a ↦ f a < y) :=
    filter_congr fun a ha ↦ by
      have : f a ≠ y := fun h ↦ hw (σ.symm.injective (Fin.ext h) ▸ ha); omega
  have hIco : ∀ a b : ℕ, (A.filter (fun z ↦ a ≤ f z ∧ f z < b)).card ≤ b - a := fun a b ↦
    (card_le_card_of_injOn f (fun z hz ↦ Finset.mem_coe.mpr (mem_Ico.mpr (mem_filter.mp hz).2)) fun
    _ _ _ _ h ↦ σ.symm.injective (Fin.ext h)).trans_eq (Nat.card_Ico a b)
  set mk := m * k; have hmk : k ≤ mk := Nat.le_mul_of_pos_left k hm_pos
  have hmk1 : m * (k + 1) = mk + m := (by ring); have hmk2 : m * (k + 2) = mk + 2 * m := by ring
  change j ∈ slots m i k; rw [cyclePowerGraph_adj] at hadj
  rcases hadj with ⟨_, s, hs_mem, hyx | hxy⟩ <;> rw [mem_Icc] at hs_mem
  · change y ≡ x + s [MOD n] at hyx
    have hmod : y = (x + s) % n := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hy_lt] using hyx
    rcases mod_eq_or_add (x + s) n (by omega) with h | h
    · have hj_eq : j = i + (A.filter (fun z ↦ x ≤ f z ∧ f z < y)).card :=
        filter_lt_split A f (by omega : x ≤ y)
      have hmid_pos : 1 ≤ (A.filter (fun z ↦ x ≤ f z ∧ f z < y)).card :=
        card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, le_rfl, by omega⟩⟩
      have := hIco x y; exact mem_slots hj_pos hj_le (q := k + 1) (by omega) (by omega)
    · have hcomp : m = i + (A.filter (fun z ↦ x ≤ f z ∧ f z < n)).card := by
        have hc := filter_lt_split A f hx_lt.le; rwa [hAf] at hc
      have := hIco x n; have : j ≤ y := by simpa using hIco 0 y
      exact mem_slots hj_pos hj_le (q := k + 2) (by omega) (by omega)
  · change x ≡ y + s [MOD n] at hxy
    have hmod : x = (y + s) % n := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hx_lt] using hxy
    rcases mod_eq_or_add (y + s) n (by omega) with h | h
    · have hi_eq : i = j + (A.filter (fun z ↦ y + 1 ≤ f z ∧ f z < x)).card := by
        have hc := filter_lt_split A f (by omega : y + 1 ≤ x); rwa [hy_succ] at hc
      have := hIco (y + 1) x; exact mem_slots hj_pos hj_le (q := k + 1) (by omega) (by omega)
    · have hcomp : m = j + (A.filter (fun z ↦ y + 1 ≤ f z ∧ f z < n)).card := by
        have hc := filter_lt_split A f hy_lt; rwa [hAf, hy_succ] at hc
      have := hIco (y + 1) n; have : i ≤ x := by simpa using hIco 0 x
      exact mem_slots hj_pos hj_le (q := k) (by omega) (by omega)
private lemma card_base_ranks {n : ℕ} (hn0 : 0 < n) {u₀ : Fin n} {U₀ : Finset (Fin n)} (hu₀ : u₀ ∈
    U₀) (G : Finset (Equiv.Perm (Fin n))) (hG : ∀ σ ∈ G, σ ⟨0, hn0⟩ = u₀) : (G.image (fun σ ↦
    rankIn σ U₀)).card ≤ (U₀.card - 1).factorial := by
  have hind : ∀ B : Finset (Fin n), u₀ ∉ B →
      (G.image (fun σ ↦ rankIn σ (insert u₀ B))).card ≤ B.card.factorial := by
    intro B; induction B using Finset.induction_on with
    | empty =>
      intro _; refine (card_le_card (t := {fun _ : Fin n ↦ 0}) fun r hr ↦ ?_).trans (by simp)
      obtain ⟨σ, _, rfl⟩ := mem_image.mp hr; rw [mem_singleton]; funext a
      by_cases ha : a = u₀ <;> simp [rankIn, ha, filter_singleton]
    | @insert w B hw ih =>
      intro huw; obtain ⟨hw_ne, huB⟩ := not_or.mp (mt mem_insert.mpr huw)
      let U := insert u₀ B; have hU_card : U.card = B.card + 1 := card_insert_of_notMem huB
      have hwU : w ∉ U := fun h ↦ (mem_insert.mp h).elim (fun h' ↦ hw_ne h'.symm) hw
      have hins : insert u₀ (insert w B) = insert w U := by ext x; simp [U, or_left_comm]
      rw [hins, card_insert_of_notMem hw, Nat.factorial_succ]
      refine (card_rankIn_ins G U hwU (fun _ ↦ Icc 1 U.card) (B.card + 1)
        (fun _ ↦ by rw [Nat.card_Icc, hU_card]; omega) fun σ hσ ↦ ?_).trans
        (Nat.mul_le_mul_left _ (ih huB))
      have h0 : σ.symm u₀ = ⟨0, hn0⟩ := σ.injective (by simpa using (hG σ hσ).symm)
      have hpos : 0 < (σ.symm w).1 := by
        by_contra h; exact hw_ne (σ.symm.injective (Fin.ext (by rw [h0]; dsimp; omega)))
      exact mem_Icc.mpr ⟨card_pos.mpr ⟨u₀, mem_filter.mpr ⟨mem_insert_self u₀ B, by rwa [h0]⟩⟩,
        card_filter_le _ _⟩
  have hB := hind (U₀.erase u₀) (notMem_erase u₀ U₀)
  rwa [insert_erase hu₀, card_erase_of_mem hu₀] at hB
private lemma rankIn_univ_inj {n : ℕ} :
    Function.Injective (fun σ : Equiv.Perm (Fin n) ↦ rankIn σ univ) := fun σ₁ σ₂ heq ↦ by
  have hval : ∀ (σ : Equiv.Perm (Fin n)) (a : Fin n), rankIn σ univ a = (σ.symm a).1 :=
    fun σ a ↦ by
      simp only [rankIn, mem_univ, ↓reduceIte]
      refine (card_bij (fun b _ ↦ (σ.symm b).1) (fun b hb ↦ mem_range.mpr (mem_filter.mp hb).2)
        (fun _ _ _ _ h ↦ σ.symm.injective (Fin.ext h)) fun m hm ↦ ?_).trans (card_range _)
      rw [mem_range] at hm; exact ⟨σ ⟨m, hm.trans (σ.symm a).2⟩,
        Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by simp [hm]⟩), by simp⟩
  exact Equiv.symm_bijective.injective (Equiv.ext fun a ↦ Fin.ext (by
    simpa [hval] using congrFun heq a))

/-- For any edge set `T ⊆ Sym2 (Fin n)` with `T.card ≤ n / (3 * k)` (`1 ≤ k`, `3 * k ≤ n`) and `c =
SimpleGraph.activeComponentCount T` active components, the number of hyperedges in
`cyclePowerHypergraph n k` containing `T` is at most `(2 * k) ^ (2 * T.card) * (n - ⌈(T.card + (2 *
k - 1) * c) / k⌉ + c - 1)!`. -/
theorem proposition_prop1 {n k : ℕ} (hk : 1 ≤ k) (hn : 3 * k ≤ n) (T : Finset (Sym2 (Fin n))) (ht :
    T.card ≤ n / (3 * k)) : (((cyclePowerHypergraph n k).filter (fun S ↦ T ⊆ S)).card : ℝ) ≤ ((2 *
    (k : ℝ)) ^ (2 * T.card)) * ((n - Nat.ceil (((T.card + (2 * k - 1) *
    SimpleGraph.activeComponentCount T : ℕ) : ℝ) / (k : ℝ)) + SimpleGraph.activeComponentCount T -
    1).factorial : ℝ) := by
  let filt := (cyclePowerHypergraph n k).filter (fun S ↦ T ⊆ S)
  rcases filt.eq_empty_or_nonempty with hempty | hfilt_ne
  · change (filt.card : ℝ) ≤ _; rw [hempty, card_empty, Nat.cast_zero]; positivity
  rcases T.eq_empty_or_nonempty with rfl | hT_ne
  · have hcard : filt.card ≤ (n - 1).factorial := (card_filter_le _ _).trans
      ((card_cyclePowerHypergraph_le_half_factorial hk (by omega)).trans (Nat.div_le_self _ 2))
    simpa [filt] using (Nat.cast_le (α := ℝ).mpr hcard)
  have hn0 : 0 < n := by omega
  obtain ⟨S₀, hS₀_mem⟩ := hfilt_ne; obtain ⟨hS₀_H, hT_S₀⟩ := mem_filter.mp hS₀_mem
  obtain ⟨σ₀, rfl⟩ := mem_cyclePowerHypergraph_iff.mp hS₀_H
  have hdiag : ∀ e ∈ T, ¬ e.IsDiag := fun e he ↦ ((cpg n k).map
    σ₀.toEmbedding).not_isDiag_of_mem_edgeFinset (hT_S₀ he)
  let v := (activeVerts T).card; let c := activeComponentCount T
  have hc1 : 1 ≤ c := one_le_activeComponentCount hT_ne hdiag
  have hc_le_t : c ≤ T.card := activeComponentCount_le_card T
  have hv_le_tc : v ≤ T.card + c := card_activeVerts_le_card_add_activeComponentCount hdiag
  have hv_le_n : v ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hedge_bd : T.card + (2 * k - 1) * c ≤ v * k := by linarith [tot_edge_bd hk hT_S₀ ht]
  have hceil_le : Nat.ceil (((T.card + (2 * k - 1) * c : ℕ) : ℝ) / (k : ℝ)) ≤ v :=
    Nat.ceil_le.mpr ((div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hedge_bd))
  let H := (edgeSetGraph T).induce (activeVerts T : Set (Fin n))
  let R : Finset (Fin n) := univ.image (fun C : H.ConnectedComponent ↦ C.out.1)
  have hR_card : R.card = c := card_image_of_injective _ fun C₁ C₂ heq ↦ by
    rw [← C₁.out_eq, ← C₂.out_eq]; exact congrArg H.connectedComponentMk (Subtype.ext heq)
  let U₀ : Finset (Fin n) := R ∪ (univ \ activeVerts T)
  have hU₀_disj : Disjoint R (univ \ activeVerts T) :=
    Finset.disjoint_left.mpr fun r hr hnr ↦
      (mem_sdiff.mp hnr).2 (by obtain ⟨C, _, rfl⟩ := mem_image.mp hr; exact C.out.2)
  have hU₀_card : U₀.card = n - v + c := by
    rw [card_union_of_disjoint hU₀_disj, hR_card, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin]; omega
  obtain ⟨u₀, hu₀_mem⟩ := card_pos.mp (by omega : 0 < U₀.card)
  let Good : Finset (Equiv.Perm (Fin n)) := univ.filter fun σ ↦ σ ⟨0, hn0⟩ = u₀ ∧ T ⊆ mapEdges k σ
  have hfilt_le_good : filt.card ≤ Good.card := by
    refine (card_le_card (t := Good.image (mapEdges k)) fun S hS ↦ ?_).trans card_image_le
    obtain ⟨hSH, hTS⟩ := mem_filter.mp hS; obtain ⟨σ, rfl⟩ := mem_cyclePowerHypergraph_iff.mp hSH
    let σ' := σ * rotPerm hn0 (σ.symm u₀)
    have hS_eq : mapEdges k σ' = mapEdges k σ := by
      rw [mapEdges, mapEdges, edgeFinset_map, edgeFinset_map, ← map_sym2Perm]
      exact congrArg (Finset.map (sym2Perm σ).toEmbedding) (mem_filter.mp (dihPerm_mem_stab k hn0
        (false, σ.symm u₀))).2
    have hσ'0 : σ' ⟨0, hn0⟩ = u₀ := by
      change σ (rotPerm hn0 (σ.symm u₀) ⟨0, hn0⟩) = u₀
      rw [show rotPerm hn0 (σ.symm u₀) ⟨0, hn0⟩ = σ.symm u₀ from
        Fin.ext (by dsimp [rotPerm, rotFun]; exact Nat.mod_eq_of_lt (σ.symm u₀).2)]
      exact σ.apply_symm_apply u₀
    exact mem_image.mpr ⟨σ', mem_filter.mpr ⟨mem_univ _, hσ'0, hS_eq.symm ▸ hTS⟩, hS_eq⟩
  let img (U : Finset (Fin n)) := Good.image (fun σ ↦ rankIn σ U)
  have hstage_ind : ∀ (rem : ℕ) (U : Finset (Fin n)), U₀ ⊆ U → (univ \ U).card = rem →
      (img univ).card ≤ (2 * k) ^ rem * (img U).card := by
    intro rem; induction rem with
    | zero =>
      intro U _ hrem; have hU : U = univ := Subset.antisymm (subset_univ _)
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hrem)); subst hU; simp
    | succ m' ih =>
      intro U hU₀_sub hrem; obtain ⟨z, hz_sdiff⟩ := card_pos.mp (by omega : 0 < (univ \ U).card)
      have hz_notU : z ∉ U := (mem_sdiff.mp hz_sdiff).2
      have hz_act : z ∈ activeVerts T := by
        by_contra hna; exact hz_notU (hU₀_sub (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ z, hna⟩)))
      let Cz := H.connectedComponentMk ⟨z, hz_act⟩
      have hex_edge : ∀ {a b : ↥(activeVerts T : Set (Fin n))} (p : H.Walk a b),
          a.1 ∈ U → b.1 ∉ U → ∃ u ∈ U, ∃ w ∉ U, s(u, w) ∈ T := by
        intro a b p; induction p with
        | nil => intro ha hb; exact absurd ha hb
        | @cons x y _ hadj _ ihp =>
          intro hx hq; by_cases hy : y.1 ∈ U; · exact ihp hy hq
          · exact ⟨x.1, hx, y.1, hy, (edgeSetGraph_adj.mp hadj).1⟩
      obtain ⟨u, huU, w, hwU, huwT⟩ := hex_edge (SimpleGraph.ConnectedComponent.exact
        Cz.out_eq).some (hU₀_sub (mem_union_left _ (mem_image.mpr ⟨Cz, mem_univ _, rfl⟩))) hz_notU
      have hstep_card : (img (insert w U)).card ≤ (2 * k) * (img U).card :=
        card_rankIn_ins Good U hwU (fun r ↦ slots U.card (r u) k) (2 * k)
          (fun _ ↦ card_slots_le ..) fun σ hσ ↦ by
            obtain ⟨_, hσ0, hσT⟩ := mem_filter.mp hσ
            exact mem_slots_adj hk hn hσ0 (hU₀_sub hu₀_mem) huU hwU (adj_symm_of_mem (hσT huwT))
      have hrem' : (univ \ insert w U).card = m' := by
        have hs : univ \ insert w U = (univ \ U).erase w := by ext x; simp [mem_sdiff, mem_erase]
        rw [hs, card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ w, hwU⟩), hrem]; omega
      exact (ih (insert w U) (hU₀_sub.trans (subset_insert w U)) hrem').trans
        ((Nat.mul_le_mul_left _ hstep_card).trans_eq (by ring))
  have hsdiff_U₀ : (univ \ U₀).card = v - c := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU₀_card]; omega
  have hgood_le : Good.card ≤ (2 * k) ^ (v - c) * (n - v + c - 1).factorial :=
    calc Good.card = (img univ).card := (card_image_of_injective _ rankIn_univ_inj).symm
      _ ≤ (2 * k) ^ (v - c) * (img U₀).card := hstage_ind (v - c) U₀ Subset.rfl hsdiff_U₀
      _ ≤ (2 * k) ^ (v - c) * (U₀.card - 1).factorial := Nat.mul_le_mul_left _
          (card_base_ranks hn0 hu₀_mem Good fun σ hσ ↦ (mem_filter.mp hσ).2.1)
      _ = (2 * k) ^ (v - c) * (n - v + c - 1).factorial := by rw [hU₀_card]
  have hnat_final : filt.card ≤ (2 * k) ^ (2 * T.card) *
      (n - Nat.ceil (((T.card + (2 * k - 1) * c : ℕ) : ℝ) / (k : ℝ)) + c - 1).factorial :=
    hfilt_le_good.trans (hgood_le.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.factorial_le (by omega))))
  exact_mod_cast hnat_final

end PropositionOne

/-! ### 3. Bounded-Degree Component Count and Repaired Overlap Bound -/

section PropositionTwoAndOverlap

/-- For any `S ∈ cyclePowerHypergraph n k` (`1 ≤ k`, `2 * k + 1 ≤ n`) and `t, c : ℕ`, the number of
`t`-edge subsets `T ⊆ S` with `SimpleGraph.activeComponentCount T = c` is at most `(4 * k *
Real.exp 1) ^ t * (n.choose c)`. -/
theorem proposition_prop2_repaired {n k t c : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) {S : Finset
    (Sym2 (Fin n))} (hS : S ∈ cyclePowerHypergraph n k) : (((S.powersetCard t).filter (fun T ↦
    SimpleGraph.activeComponentCount T = c)).card : ℝ) ≤ (4 * (k : ℝ) * Real.exp 1) ^ t * (n.choose
    c : ℝ) := by
  classical
  obtain ⟨σ, rfl⟩ := mem_cyclePowerHypergraph_iff.mp hS; let G' := (cpg n k).map σ.toEmbedding
  have hS_eq : ((cpg n k).map σ.toEmbedding).edgeFinset = G'.edgeFinset := by
    ext e; simp [G', mem_edgeFinset]
  have hdeg : ∀ v : Fin n, G'.degree v ≤ 2 * k := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, ← degree_cyclePowerGraph hk hn (σ.symm v), ←
      card_neighborFinset_eq_degree]
    refine card_le_card_of_injOn σ.symm (fun w hw ↦ ?_) σ.symm.injective.injOn
    rw [Finset.mem_coe, mem_neighborFinset, SimpleGraph.map_adj] at hw
    obtain ⟨a, b, hab, rfl, rfl⟩ := hw; simpa [mem_neighborFinset] using hab
  rw [hS_eq]; refine (card_subgraph_components_le_real G' hdeg t c).trans_eq ?_
  rw [Fintype.card_fin]; push_cast; ring

/-- For `1 ≤ k`, `4 * k + 2 ≤ n`, `S ∈ cyclePowerHypergraph n k`, and `1 ≤ t ≤ n / (3 * k)`, the
normalized overlap count `overlapCount (cyclePowerHypergraph n k) S t / |cyclePowerHypergraph n k|`
is bounded above by the component-stratified sum with `n.choose c` root choices. -/
theorem cyclePowerHypergraph_overlap_bound_repaired {n k t : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 2 ≤ n)
    {S : Finset (Sym2 (Fin n))} (hS : S ∈ cyclePowerHypergraph n k) (ht1 : 1 ≤ t) (ht2 : t ≤ n / (3
    * k)) : (overlapCount (cyclePowerHypergraph n k) S t : ℝ) / ((cyclePowerHypergraph n k).card :
    ℝ) ≤ 2 * ∑ c ∈ Icc 1 t, (2 * (k : ℝ)) ^ (2 * t) * ((n - Nat.ceil (((t + (2 * k - 1) * c : ℕ) :
    ℝ) / (k : ℝ)) + c - 1).factorial : ℝ) * (4 * (k : ℝ) * Real.exp 1) ^ t * (n.choose c : ℝ) / ((n
    - 1).factorial : ℝ) := by
  let ℋ := cyclePowerHypergraph n k
  let term : ℕ → ℝ := fun c ↦ (2 * (k : ℝ)) ^ (2 * t) * ((n - Nat.ceil (((t + (2 * k - 1) * c : ℕ)
    : ℝ) / (k : ℝ)) + c - 1).factorial : ℝ)
  obtain ⟨σS, hσS⟩ := mem_cyclePowerHypergraph_iff.mp hS
  have hdiagS : ∀ e ∈ S, ¬ e.IsDiag := fun e he ↦ ((cpg n k).map
    σS.toEmbedding).not_isDiag_of_mem_edgeFinset (hσS ▸ he)
  have hover_nat : overlapCount ℋ S t ≤
      ∑ T ∈ S.powersetCard t, (ℋ.filter (fun B ↦ T ⊆ B)).card := by
    rw [overlapCount_def]; refine (card_le_card fun B hB ↦ ?_).trans card_biUnion_le
    obtain ⟨hBH, hBcard⟩ := mem_filter.mp hB
    exact mem_biUnion.mpr ⟨B ∩ S, mem_powersetCard.mpr ⟨inter_subset_right, hBcard⟩, mem_filter.mpr
      ⟨hBH, inter_subset_left⟩⟩
  have hmaps_c : ∀ T ∈ S.powersetCard t, activeComponentCount T ∈ Icc 1 t := fun T hT ↦ by
    obtain ⟨hTS, hTcard⟩ := mem_powersetCard.mp hT
    exact mem_Icc.mpr ⟨one_le_activeComponentCount (card_pos.mp (by omega))
      (fun e he ↦ hdiagS e (hTS he)), hTcard ▸ activeComponentCount_le_card T⟩
  have hover_real : (overlapCount ℋ S t : ℝ) ≤
      ∑ c ∈ Icc 1 t, term c * ((4 * (k : ℝ) * Real.exp 1) ^ t * (n.choose c : ℝ)) :=
    calc (overlapCount ℋ S t : ℝ)
        ≤ ∑ T ∈ S.powersetCard t, ((ℋ.filter (fun B ↦ T ⊆ B)).card : ℝ) := by
          exact_mod_cast hover_nat
      _ = ∑ c ∈ Icc 1 t, ∑ T ∈ (S.powersetCard t).filter (fun T ↦ activeComponentCount T = c),
            ((ℋ.filter (fun B ↦ T ⊆ B)).card : ℝ) := (sum_fiberwise_of_maps_to hmaps_c _).symm
      _ ≤ ∑ c ∈ Icc 1 t, ∑ T ∈ (S.powersetCard t).filter (fun T ↦ activeComponentCount T = c),
            term c := sum_le_sum fun c _ ↦ sum_le_sum fun T hT ↦ by
          obtain ⟨hTp, hTc⟩ := mem_filter.mp hT; have hTcard := (mem_powersetCard.mp hTp).2
          simpa [ℋ, term, hTcard, hTc] using proposition_prop1 hk (by omega) T (hTcard ▸ ht2)
      _ = ∑ c ∈ Icc 1 t, term c *
            ((((S.powersetCard t).filter (fun T ↦ activeComponentCount T = c)).card : ℕ) : ℝ) :=
          sum_congr rfl fun c _ ↦ by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ Icc 1 t, term c * ((4 * (k : ℝ) * Real.exp 1) ^ t * (n.choose c : ℝ)) :=
          sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
            (proposition_prop2_repaired hk (by omega) hS) (by dsimp [term]; positivity)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (by omega : 0 < 2) (by omega : 2 ≤ n - 1)
  have hcard_eq : (ℋ.card : ℝ) = ((n - 1).factorial : ℝ) / 2 := by
    dsimp only [ℋ]; rw [card_cyclePowerHypergraph_eq hk hn, hq, show (2 * q) / 2 = q by omega]
    push_cast; ring
  have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcard_pos : (0 : ℝ) < (ℋ.card : ℝ) := by rw [hcard_eq]; positivity
  calc (overlapCount ℋ S t : ℝ) / (ℋ.card : ℝ)
      ≤ (∑ c ∈ Icc 1 t, term c * ((4 * (k : ℝ) * Real.exp 1) ^ t * (n.choose c : ℝ))) /
          (ℋ.card : ℝ) := div_le_div_of_nonneg_right hover_real hcard_pos.le
    _ = 2 * ∑ c ∈ Icc 1 t, term c * (4 * (k : ℝ) * Real.exp 1) ^ t * (n.choose c : ℝ) /
          ((n - 1).factorial : ℝ) := by
        rw [hcard_eq, div_div_eq_mul_div, mul_comm _ 2, mul_div_assoc, sum_div]
        congr 1; exact sum_congr rfl fun c _ ↦ by ring
    _ = _ := rfl

end PropositionTwoAndOverlap

end Papers.arxiv_2210_08534
