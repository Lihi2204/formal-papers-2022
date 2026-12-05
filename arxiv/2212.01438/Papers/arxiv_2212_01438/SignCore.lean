/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Matvey Smirnov, Nikolai
   Zamarashkin, "On the optimal rank-1 approximation of matrices in the Chebyshev norm",
   arXiv:2212.01438, https://arxiv.org/abs/2212.01438, DOI:
   https://doi.org/10.1016/j.laa.2023.09.007. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Papers.arxiv_2212_01438.Preliminaries
public import TauCeti.Combinatorics.Digraph.DirectedCycle

/-!
# Directed Graph APIs, Sign Vectors, and Orthant Sign Independence

This module provides the foundational graph-theoretic primitives, sign-vector type `SignVec`,
orthant sign independence (`chebyshevSign_chebyshevPhi_eq_of_chebyshevSign_eq`), and sign
transition operators ($\mathcal{R}, \mathcal{T}, \mathcal{V}$) formalized from
`signAnalysis.tex` of Morozov, Smirnov, and Zamarashkin,
*On the optimal rank-1 approximation of matrices in the Chebyshev norm*.

## Main declarations

* `Digraph.IsLoopVertex`, `Digraph.IsAcyclicApartFromLoops`, `Digraph.depth`:
  loop vertices, directed acyclicity apart from self-loops, and maximum simple-chain depth.
* `Matrix.SignVec`, `Matrix.chebyshevSign`, `Matrix.IsChebyshevVec.toSignVec`,
  `Matrix.chebyshevSign_chebyshevPhi_eq_of_chebyshevSign_eq`,
  `Matrix.chebyshevSign_chebyshevPsi_eq_of_chebyshevSign_eq`:
  sign vectors $\{-1, 1\}^n$, the sign map $\mathcal{S}$, and orthant sign independence.
* `Matrix.rowDomIdx`, `Matrix.colDomIdx`, `Matrix.signMapR`, `Matrix.signMapT`, `Matrix.signMapV`,
  `Matrix.signTransitionDigraph`, `Matrix.signDepDigraph`:
  dominant row/column indices $\mathfrak{j}, \mathfrak{i}$, sign operators
  $\mathcal{R}, \mathcal{T}, \mathcal{V}$, and directed graphs $G_A, G_A^{sd}$.

## Source correspondence

* Sign vectors and $\mathcal{S}$ (`signAnalysis.tex:17`):
  `Matrix.SignVec`, `Matrix.chebyshevSign`, `Matrix.IsChebyshevVec.toSignVec`.
*  (`signAnalysis.tex:18–39`):
  `Matrix.chebyshevSign_chebyshevPhi_eq_of_chebyshevSign_eq`,
  `Matrix.chebyshevSign_chebyshevPsi_eq_of_chebyshevSign_eq`,
  `Matrix.chebyshevSign_altMinV_eq_of_chebyshevSign_eq`,
  `Matrix.chebyshevSign_altMinU_eq_of_chebyshevSign_eq`.
* Operators $\mathcal{R}, \mathcal{T}, \mathcal{V}$, , $G_A$,
  $G_A^{sd}$, and digraph notions (`signAnalysis.tex:46–73`):
  `Matrix.rowDomIdx`, `Matrix.colDomIdx`, `Matrix.signMapR`, `Matrix.signMapT`, `Matrix.signMapV`,
  `Matrix.sign_altMinU_succ_eq`, `Matrix.sign_altMinV_succ_eq`,
  `Matrix.sign_altMinV_succ_transition`, `Matrix.signMapV_apply`,
  `Matrix.toSignVec_altMinV_eq_iterate_signMapV`, `Matrix.signTransitionDigraph`,
  `Matrix.signDepDigraph`, `Digraph.IsLoopVertex`, `Digraph.IsAcyclicApartFromLoops`,
  `Digraph.depth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_01438

open _root_.Matrix _root_.Digraph
open scoped _root_.Matrix _root_.Matrix.Norms.Elementwise

/-! ### Part 1: Directed graph loop vertices, acyclicity apart from loops, and depth -/

namespace Digraph

section General

variable {V : Type*}

/-- A vertex `v` of a digraph `G` is a *loop vertex* if `G` has a self-loop `v → v`. -/
def IsLoopVertex (G : Digraph V) (v : V) : Prop := G.Adj v v

theorem isLoopVertex_def (G : Digraph V) (v : V) : IsLoopVertex G v ↔ G.Adj v v := by rfl

/-- Decidability of `Digraph.IsLoopVertex` from decidable adjacency. -/
instance instDecidablePredIsLoopVertex (G : Digraph V) [DecidableRel G.Adj] :
    DecidablePred (IsLoopVertex G) :=
  fun v ↦ inferInstanceAs (Decidable (G.Adj v v))

/-- Decidability of adjacency in `G.toSimpleGraphInclusive` when vertex equality and `G.Adj` are
decidable. -/
scoped instance instDecidableRelToSimpleGraphInclusiveAdj (G : Digraph V) [DecidableEq V]
    [DecidableRel G.Adj] : DecidableRel G.toSimpleGraphInclusive.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (G.Adj u v ∨ G.Adj v u)))

/-- A digraph `G` is *acyclic apart from loops* if no directed cycle visits two distinct vertices,
equivalently `G.Adj u v` and `Relation.ReflTransGen G.Adj v u` imply `u = v`. -/
def IsAcyclicApartFromLoops (G : Digraph V) : Prop :=
  ∀ u v : V, G.Adj u v → Relation.ReflTransGen G.Adj v u → u = v

theorem isAcyclicApartFromLoops_def (G : Digraph V) :
    IsAcyclicApartFromLoops G ↔ ∀ u v : V, G.Adj u v → Relation.ReflTransGen G.Adj v u → u = v := by
  rfl

private lemma reflTransGen_of_isChain {G : Digraph V} :
    ∀ {l : List V} (hl : l ≠ []), l.IsChain G.Adj →
      Relation.ReflTransGen G.Adj (l.head hl) (l.getLast hl)
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => Relation.ReflTransGen.refl
  | a :: b :: rest, _, hch => by
    rw [List.isChain_cons_cons] at hch
    exact Relation.ReflTransGen.head hch.1 (reflTransGen_of_isChain (List.cons_ne_nil b rest) hch.2)

private lemma exists_nodup_isChain_of_reflTransGen {G : Digraph V} {a b : V}
    (h : Relation.ReflTransGen G.Adj a b) :
    ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.head? = some a ∧ l.getLast? = some b := by
  classical
  induction h with
  | refl => exact ⟨[a], List.nodup_singleton a, List.isChain_singleton a, rfl, rfl⟩
  | @tail x y _ hxy ih =>
    obtain ⟨l, hnd, hch, hhead, hlast⟩ := ih
    by_cases hy : y ∈ l
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hy
      refine ⟨l₁ ++ [y], ?_, ?_, ?_, by simp⟩
      · have hsub : (l₁ ++ [y]).Sublist (l₁ ++ y :: l₂) :=
          List.Sublist.append_left (List.cons_sublist_cons.mpr (List.nil_sublist l₂)) l₁
        exact hnd.sublist hsub
      · have hpre : (l₁ ++ [y]) <+: (l₁ ++ y :: l₂) := ⟨l₂, by simp⟩
        obtain ⟨k, hk⟩ := hpre
        rw [← hk] at hch
        exact hch.left_of_append
      · cases l₁ with
        | nil => simpa using hhead
        | cons z zs => simpa using hhead
    · refine ⟨l ++ [y], ?_, ?_, ?_, by simp⟩
      · exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton y, fun z hz w hw hzw ↦ by
          rw [List.mem_singleton] at hw; subst hw; subst hzw; exact hy hz⟩
      · refine List.IsChain.append hch (List.isChain_singleton y) fun z hz w hw ↦ ?_
        rw [hlast, Option.mem_some_iff] at hz
        rw [List.head?_singleton, Option.mem_some_iff] at hw
        subst hz; subst hw; exact hxy
      · cases l with
        | nil => simp at hhead
        | cons z zs => simpa using hhead

/-- Characterization of `IsAcyclicApartFromLoops` via absence of simple directed cycles on `2` or
more distinct vertices. -/
theorem isAcyclicApartFromLoops_iff_forall_nodup_isChain (G : Digraph V) :
    IsAcyclicApartFromLoops G ↔
      ∀ l : List V, 2 ≤ l.length → l.Nodup → l.IsChain G.Adj →
        ∀ u ∈ l.head?, ∀ v ∈ l.getLast?, ¬ G.Adj v u := by
  constructor
  · intro hG l hlen hnd hch u hu v hv hvu
    rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.head?_cons, Option.mem_some_iff] at hu
      subst hu
      rw [List.isChain_cons_cons] at hch
      rw [List.nodup_cons] at hnd
      have hv_eq : (b :: rest).getLast (List.cons_ne_nil b rest) = v := by
        have hlast : (a :: b :: rest).getLast? = some v := Option.mem_def.mp hv
        rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil b rest),
          Option.some.injEq] at hlast
        exact hlast
      have hbw : Relation.ReflTransGen G.Adj b v := by
        simpa [hv_eq] using reflTransGen_of_isChain (List.cons_ne_nil b rest) hch.2
      have hba : a = b := hG a b hch.1 (hbw.tail hvu)
      subst hba
      exact hnd.1 List.mem_cons_self
  · intro hno u v huv hvu
    by_contra hne
    obtain ⟨l, hnd, hch, hhead, hlast⟩ := exists_nodup_isChain_of_reflTransGen hvu
    have hlen : 2 ≤ l.length := by
      rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · simp at hhead
      · simp only [List.head?_singleton, List.getLast?_singleton, Option.some.injEq] at hhead hlast
        exact absurd (hlast.symm.trans hhead) hne
      · simp
    exact hno l hlen hnd hch v hhead u hlast huv

/-- Characterization of `IsAcyclicApartFromLoops` via `TauCeti.ArrowWalk.LiesOnCycle`: every
adjacency arrow lying on a directed cycle is a self-loop. -/
theorem isAcyclicApartFromLoops_iff_forall_liesOnCycle (G : Digraph V) :
    IsAcyclicApartFromLoops G ↔
      ∀ u v : V, ∀ h : G.Adj u v,
        TauCeti.ArrowWalk.LiesOnCycle (Q := G.AdjHom) (PLift.up h) → u = v := by
  simp only [IsAcyclicApartFromLoops, liesOnCycle_adjHom_iff]

/-- The *depth* of a digraph `G`: the supremum of lengths `p` of duplicate-free vertex chains
`t₁ → t₂ → ⋯ → tₚ` in `G`. -/
noncomputable def depth (G : Digraph V) : ℕ :=
  sSup {p : ℕ | ∃ l : List V, l.length = p ∧ l.Nodup ∧ l.IsChain G.Adj}

theorem depth_def (G : Digraph V) :
    depth G = sSup {p : ℕ | ∃ l : List V, l.length = p ∧ l.Nodup ∧ l.IsChain G.Adj} := by rfl

private lemma chainLengths_nonempty (G : Digraph V) :
    {p : ℕ | ∃ l : List V, l.length = p ∧ l.Nodup ∧ l.IsChain G.Adj}.Nonempty :=
  ⟨0, [], rfl, List.nodup_nil, List.isChain_nil⟩

private lemma chainLengths_bddAbove [Finite V] (G : Digraph V) :
    BddAbove {p : ℕ | ∃ l : List V, l.length = p ∧ l.Nodup ∧ l.IsChain G.Adj} := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V, by rintro _ ⟨l, rfl, hnd, -⟩; exact hnd.length_le_card⟩

/-- Every duplicate-free directed chain in a finite digraph `G` has length at most `depth G`. -/
theorem length_le_depth_of_nodup_isChain [Finite V] {G : Digraph V} {l : List V} (hnd : l.Nodup)
    (hch : l.IsChain G.Adj) : l.length ≤ depth G :=
  le_csSup (chainLengths_bddAbove G) ⟨l, rfl, hnd, hch⟩

/-- On a finite vertex type, there exists a duplicate-free directed chain in `G` attaining
`depth G`. -/
theorem exists_nodup_isChain_length_eq_depth [Finite V] (G : Digraph V) :
    ∃ l : List V, l.length = depth G ∧ l.Nodup ∧ l.IsChain G.Adj :=
  Nat.sSup_mem (chainLengths_nonempty G) (chainLengths_bddAbove G)

/-- The depth of a finite digraph does not exceed the number of vertices `Fintype.card V`. -/
theorem depth_le_card [Fintype V] (G : Digraph V) : depth G ≤ Fintype.card V :=
  csSup_le (chainLengths_nonempty G) (by rintro _ ⟨l, rfl, hnd, -⟩; exact hnd.length_le_card)

/-- Any digraph on a nonempty finite vertex type has depth at least `1`. -/
theorem one_le_depth [Finite V] [Nonempty V] (G : Digraph V) : 1 ≤ depth G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa using length_le_depth_of_nodup_isChain (G := G) (List.nodup_singleton v)
    (List.isChain_singleton v)

/-- Equivalence between `p ≤ depth G` and the existence of an injective path `Fin p ↪ V` in `G` on
a finite vertex type. -/
theorem le_depth_iff_exists_embedding [Finite V] (G : Digraph V) (p : ℕ) :
    p ≤ depth G ↔
      ∃ f : Fin p ↪ V, ∀ (k : Fin p) (hk : k.1 + 1 < p), G.Adj (f k) (f ⟨k.1 + 1, hk⟩) := by
  constructor
  · intro hp
    obtain ⟨l, hlen, hnd, hch⟩ := exists_nodup_isChain_length_eq_depth G
    have hplen : p ≤ l.length := hlen ▸ hp
    have hlt_l : ∀ k : Fin p, k.1 < l.length := fun k ↦ Nat.lt_of_lt_of_le k.2 hplen
    refine ⟨⟨fun k : Fin p ↦ l[k.1]'(hlt_l k), fun i j hij ↦
      Fin.ext ((hnd.getElem_inj_iff).mp hij)⟩, fun k hk ↦ ?_⟩
    exact List.isChain_iff_getElem.mp hch k.1 (Nat.lt_of_lt_of_le hk hplen)
  · rintro ⟨f, hf⟩
    let l := List.ofFn (fun k : Fin p ↦ f k)
    have hnd : l.Nodup := List.nodup_ofFn.mpr f.injective
    have hch : l.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have hlen : l.length = p := List.length_ofFn
      have hi' : i + 1 < p := hlen ▸ hi
      have hi0 : i < p := by omega
      have h1 : l[i] = f ⟨i, hi0⟩ := by simp [l]
      have h2 : l[i + 1] = f ⟨i + 1, hi'⟩ := by simp [l]
      rw [h1, h2]
      exact hf ⟨i, hi0⟩ hi'
    have hle := length_le_depth_of_nodup_isChain hnd hch
    rwa [List.length_ofFn] at hle

/-- Characterization of `depth G` as the supremum of lengths `p` of injective directed paths
`Fin p ↪ V`. -/
theorem depth_eq_sSup_embedding [Finite V] (G : Digraph V) :
    depth G = sSup {p : ℕ | ∃ f : Fin p ↪ V,
      ∀ (k : Fin p) (hk : k.1 + 1 < p), G.Adj (f k) (f ⟨k.1 + 1, hk⟩)} := by
  cases nonempty_fintype V
  apply le_antisymm
  · obtain ⟨f, hf⟩ := (le_depth_iff_exists_embedding G (depth G)).mp le_rfl
    exact le_csSup ⟨Fintype.card V, by
      rintro p ⟨g, -⟩
      simpa using Fintype.card_le_of_injective g g.injective⟩ ⟨f, hf⟩
  · refine csSup_le ⟨0, ⟨Fin.elim0, fun k ↦ Fin.elim0 k⟩, fun k ↦ Fin.elim0 k⟩ ?_
    rintro p ⟨f, hf⟩
    exact (le_depth_iff_exists_embedding G p).mpr ⟨f, hf⟩

end General

end Digraph

/-! ### Part 2: Sign vectors, the sign operator $\mathcal{S}$, and orthant sign independence -/

namespace Matrix

open _root_.Papers.arxiv_2212_01438.Digraph

private lemma real_sign_mul (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Real.sign_of_neg hx, Real.sign_of_neg hy, Real.sign_of_pos (mul_pos_of_neg_of_neg hx hy)]
    norm_num
  · simp
  · rw [Real.sign_of_neg hx, Real.sign_of_pos hy, Real.sign_of_neg (mul_neg_of_neg_of_pos hx hy)]
    norm_num
  · simp
  · simp
  · simp
  · rw [Real.sign_of_pos hx, Real.sign_of_neg hy, Real.sign_of_neg (mul_neg_of_pos_of_neg hx hy)]
    norm_num
  · simp
  · rw [Real.sign_of_pos hx, Real.sign_of_pos hy, Real.sign_of_pos (mul_pos hx hy)]
    norm_num

private lemma real_sign_mul_self {x : ℝ} (hx : x ≠ 0) : Real.sign x * Real.sign x = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> rw [h] <;> norm_num

section SignVec

variable {m n : ℕ}

/-- The finite set $\{-1, 1\}^n$ of sign vectors in `Fin n → ℝ`. -/
@[expose]
def SignVec (n : ℕ) : Type := {t : Fin n → ℝ // ∀ i : Fin n, t i = -1 ∨ t i = 1}

/-- Coercion from `SignVec n` to `Fin n → ℝ`. -/
instance instCoeSignVec : Coe (SignVec n) (Fin n → ℝ) := ⟨Subtype.val⟩

/-- Function coercion from `SignVec n` to `Fin n → ℝ`. -/
instance instCoeFunSignVec : CoeFun (SignVec n) (fun _ ↦ Fin n → ℝ) := ⟨Subtype.val⟩

@[ext]
theorem SignVec.ext {t₁ t₂ : SignVec n} (h : ∀ i : Fin n, t₁ i = t₂ i) : t₁ = t₂ :=
  Subtype.ext (funext h)

theorem SignVec.coe_inj {t₁ t₂ : SignVec n} : (t₁ : Fin n → ℝ) = t₂ ↔ t₁ = t₂ :=
  Subtype.coe_inj

/-- The all-ones sign vector `(1, …, 1) ∈ {-1, 1}^n`. -/
instance instOneSignVec : One (SignVec n) := ⟨⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl⟩⟩

/-- Coordinatewise negation on `SignVec n`. -/
instance instNegSignVec : Neg (SignVec n) :=
  ⟨fun t ↦ ⟨-t.1, fun i ↦ (t.2 i).symm.imp
    (fun h ↦ by simp [Pi.neg_apply, h]) (fun h ↦ by simp [Pi.neg_apply, h])⟩⟩

/-- Negation on `SignVec n` is involutive. -/
instance instInvolutiveNegSignVec : InvolutiveNeg (SignVec n) where
  neg_neg t := by ext i; exact neg_neg (t i)

/-- Default inhabitant `(1, …, 1)` of `SignVec n`. -/
instance instInhabitedSignVec : Inhabited (SignVec n) := ⟨1⟩

@[simp, grind =]
theorem SignVec.one_apply (i : Fin n) : (1 : SignVec n) i = 1 := by rfl

@[simp, grind =]
theorem SignVec.neg_apply (t : SignVec n) (i : Fin n) : (-t) i = -t i := by rfl

theorem SignVec.apply_eq_neg_one_or_one (t : SignVec n) (i : Fin n) : t i = -1 ∨ t i = 1 :=
  t.2 i

/-- Every coordinate of a sign vector is nonzero. -/
theorem SignVec.apply_ne_zero (t : SignVec n) (i : Fin n) : t i ≠ 0 := by
  rcases t.apply_eq_neg_one_or_one i with h | h <;> rw [h] <;> norm_num

@[simp, grind =]
theorem SignVec.abs_apply (t : SignVec n) (i : Fin n) : |t i| = 1 := by
  rcases t.apply_eq_neg_one_or_one i with h | h <;> rw [h] <;> norm_num

@[simp, grind =]
theorem SignVec.mul_self_apply (t : SignVec n) (i : Fin n) : t i * t i = 1 := by
  rcases t.apply_eq_neg_one_or_one i with h | h <;> rw [h] <;> norm_num

@[simp, grind =]
theorem SignVec.div_self_apply (t : SignVec n) (i : Fin n) : t i / t i = 1 :=
  div_self (t.apply_ne_zero i)

theorem SignVec.div_apply_eq_mul (t₁ t₂ : SignVec n) (i : Fin n) :
    t₁ i / t₂ i = t₁ i * t₂ i := by
  rcases t₂.apply_eq_neg_one_or_one i with h | h <;> rw [h] <;> ring

/-- Every sign vector is a Chebyshev vector. -/
theorem SignVec.isChebyshevVec (t : SignVec n) : IsChebyshevVec (t : Fin n → ℝ) :=
  (isChebyshevVec_def _).mpr t.apply_ne_zero

/-- Bundled equivalence between `SignVec n` and `Fin n → Bool` sending `1` to `true` and `-1` to
`false`. -/
noncomputable def SignVec.equivBool (n : ℕ) : SignVec n ≃ (Fin n → Bool) where
  toFun t i := @decide (t i = 1) (Classical.propDecidable _)
  invFun b := ⟨fun i ↦ if b i then 1 else -1, fun i ↦ by
    cases hb : b i
    · left; dsimp only; rw [hb]; norm_num
    · right; dsimp only; rw [hb]; norm_num⟩
  left_inv t := by
    ext i
    change (if @decide (t i = 1) (Classical.propDecidable _) then (1 : ℝ) else -1) = t i
    rcases t.apply_eq_neg_one_or_one i with h | h
    · rw [h, decide_eq_false (by norm_num)]; norm_num
    · rw [h, decide_eq_true rfl]; norm_num
  right_inv b := by
    ext i
    change @decide ((if b i then (1 : ℝ) else -1) = 1) (Classical.propDecidable _) = b i
    cases hb : b i
    · norm_num
    · norm_num

@[simp]
theorem SignVec.equivBool_apply (t : SignVec n) (i : Fin n) :
    SignVec.equivBool n t i = @decide (t i = 1) (Classical.propDecidable _) := by rfl

@[simp]
theorem SignVec.equivBool_symm_apply (b : Fin n → Bool) (i : Fin n) :
    ((SignVec.equivBool n).symm b) i = if b i then 1 else -1 := by rfl

/-- Classical decidable equality on `SignVec n`. -/
noncomputable instance instDecidableEqSignVec : DecidableEq (SignVec n) :=
  (SignVec.equivBool n).injective.decidableEq

/-- Finite type structure on `SignVec n` via `SignVec.equivBool`. -/
noncomputable instance instFintypeSignVec : Fintype (SignVec n) :=
  Fintype.ofEquiv (Fin n → Bool) (SignVec.equivBool n).symm

/-- There are `2 ^ n` sign vectors in `SignVec n`. -/
@[simp]
theorem SignVec.card (n : ℕ) : Fintype.card (SignVec n) = 2 ^ n := by
  rw [Fintype.card_congr (SignVec.equivBool n), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]

/-- Coordinatewise sign map $\mathcal{S}(v)_i = \mathrm{sign}(v_i)$ on `Fin n → ℝ`. -/
noncomputable def chebyshevSign (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.sign (v i)

theorem chebyshevSign_def (v : Fin n → ℝ) : chebyshevSign v = fun i ↦ Real.sign (v i) := by rfl

@[simp, grind =]
theorem chebyshevSign_apply (v : Fin n → ℝ) (i : Fin n) : chebyshevSign v i = Real.sign (v i) := by
  rfl

/-- Bundled sign vector $\mathcal{S}(v) \in \{-1, 1\}^n$ of a Chebyshev vector `v`. -/
noncomputable def IsChebyshevVec.toSignVec {v : Fin n → ℝ} (hv : IsChebyshevVec v) : SignVec n :=
  ⟨chebyshevSign v, fun i ↦ Real.sign_apply_eq_of_ne_zero (v i) (hv.apply_ne_zero i)⟩

@[simp, grind =]
theorem IsChebyshevVec.toSignVec_apply {v : Fin n → ℝ} (hv : IsChebyshevVec v) (i : Fin n) :
    hv.toSignVec i = Real.sign (v i) := by rfl

theorem IsChebyshevVec.coe_toSignVec {v : Fin n → ℝ} (hv : IsChebyshevVec v) :
    (hv.toSignVec : Fin n → ℝ) = chebyshevSign v := by rfl

@[simp]
theorem chebyshevSign_coe_signVec (t : SignVec n) : chebyshevSign (t : Fin n → ℝ) = t := by
  ext i
  rw [chebyshevSign_apply]
  rcases t.apply_eq_neg_one_or_one i with h | h
  · rw [h, Real.sign_of_neg (by norm_num)]
  · rw [h, Real.sign_of_pos (by norm_num)]

@[simp]
theorem SignVec.toSignVec_isChebyshevVec (t : SignVec n) : t.isChebyshevVec.toSignVec = t := by
  ext i
  rw [IsChebyshevVec.toSignVec_apply]
  exact congrFun (chebyshevSign_coe_signVec t) i

@[simp]
theorem chebyshevSign_neg (v : Fin n → ℝ) : chebyshevSign (-v) = -chebyshevSign v := by
  ext i
  rw [chebyshevSign_apply, Pi.neg_apply, Pi.neg_apply, chebyshevSign_apply, Real.sign_neg]

/-- Scaling `v` by a strictly positive scalar leaves `chebyshevSign v` unchanged. -/
theorem chebyshevSign_smul_of_pos {c : ℝ} (hc : 0 < c) (v : Fin n → ℝ) :
    chebyshevSign (c • v) = chebyshevSign v := by
  ext i
  rw [chebyshevSign_apply, chebyshevSign_apply, Pi.smul_apply, smul_eq_mul, real_sign_mul,
    Real.sign_of_pos hc, one_mul]

/-! ### Orthant sign independence -/

private lemma convex_setOf_isChebyshevVec_chebyshevSign_eq (v₀ : Fin n → ℝ) :
    Convex ℝ {v : Fin n → ℝ | IsChebyshevVec v ∧ chebyshevSign v = chebyshevSign v₀} := by
  intro x ⟨hx_c, hx_s⟩ y ⟨hy_c, hy_s⟩ a b ha hb hab
  have hsign : ∀ i : Fin n, 0 < x i * y i := fun i ↦ by
    have hxi := hx_c.apply_ne_zero i
    have hyi := hy_c.apply_ne_zero i
    have hsi : Real.sign (x i) = Real.sign (y i) := by
      simpa using congrFun (hx_s.trans hy_s.symm) i
    rcases lt_or_gt_of_ne hxi with hx_lt | hx_gt <;> rcases lt_or_gt_of_ne hyi with hy_lt | hy_gt
    · exact mul_pos_of_neg_of_neg hx_lt hy_lt
    · rw [Real.sign_of_neg hx_lt, Real.sign_of_pos hy_gt] at hsi; norm_num at hsi
    · rw [Real.sign_of_pos hx_gt, Real.sign_of_neg hy_lt] at hsi; norm_num at hsi
    · exact mul_pos hx_gt hy_gt
  have hcomb : ∀ i : Fin n, 0 < (a • x + b • y) i * x i := fun i ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx_sq : 0 < x i * x i := mul_self_pos.mpr (hx_c.apply_ne_zero i)
    have hxy : 0 < y i * x i := by linarith [hsign i]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith
  refine ⟨(isChebyshevVec_def _).mpr fun i h0 ↦ ?_, ?_⟩
  · have := hcomb i; rw [h0, zero_mul] at this; exact lt_irrefl 0 this
  · ext i
    simp only [chebyshevSign_apply]
    have hpos := hcomb i
    have hxi := hx_c.apply_ne_zero i
    have hsi : Real.sign (x i) = Real.sign (v₀ i) := by simpa using congrFun hx_s i
    rcases lt_or_gt_of_ne hxi with hx_lt | hx_gt
    · rw [Real.sign_of_neg (by nlinarith), ← hsi, Real.sign_of_neg hx_lt]
    · rw [Real.sign_of_pos (by nlinarith), ← hsi, Real.sign_of_pos hx_gt]

/-- For `1 < n` and `A ∈ PC_{m,n}`, if two Chebyshev vectors `v₁, v₂` have the same coordinatewise
signs, then `chebyshevPhi A v₁` and `chebyshevPhi A v₂` also have the same coordinatewise signs. -/
theorem chebyshevSign_chebyshevPhi_eq_of_chebyshevSign_eq (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v₁ v₂ : Fin n → ℝ}
    (hv₁ : IsChebyshevVec v₁) (hv₂ : IsChebyshevVec v₂)
    (hsign : chebyshevSign v₁ = chebyshevSign v₂) :
    chebyshevSign (chebyshevPhi A v₁) = chebyshevSign (chebyshevPhi A v₂) := by
  let O : Set (Fin n → ℝ) :=
    {v : Fin n → ℝ | IsChebyshevVec v ∧ chebyshevSign v = chebyshevSign v₁}
  have hO_pre : IsPreconnected O :=
    (convex_setOf_isChebyshevVec_chebyshevSign_eq v₁).isPreconnected
  have hv₁O : v₁ ∈ O := ⟨hv₁, rfl⟩
  have hv₂O : v₂ ∈ O := ⟨hv₂, hsign.symm⟩
  ext i
  simp only [chebyshevSign_apply]
  have hcont : ContinuousOn (fun v : Fin n → ℝ ↦ chebyshevPhi A v i) O :=
    ((continuous_apply i).comp_continuousOn (continuousOn_chebyshevPhi hn A)).mono
      (fun _ hv ↦ mem_chebyshevVecSet_iff.mpr hv.1)
  have hne : ∀ v ∈ O, chebyshevPhi A v i ≠ 0 := fun v hv ↦ (hA.chebyshevPhi hv.1).apply_ne_zero i
  rcases hO_pre.mapsTo_Ioi_or_Iio hcont hne with hpos | hneg
  · rw [Real.sign_of_pos (hpos hv₁O), Real.sign_of_pos (hpos hv₂O)]
  · rw [Real.sign_of_neg (hneg hv₁O), Real.sign_of_neg (hneg hv₂O)]

/-- Bundled `SignVec` form of orthant sign independence for `chebyshevPhi A`. -/
theorem toSignVec_chebyshevPhi_eq_of_toSignVec_eq (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v₁ v₂ : Fin n → ℝ}
    (hv₁ : IsChebyshevVec v₁) (hv₂ : IsChebyshevVec v₂)
    (hsign : hv₁.toSignVec = hv₂.toSignVec) :
    (hA.chebyshevPhi hv₁).toSignVec = (hA.chebyshevPhi hv₂).toSignVec := by
  have hs : chebyshevSign v₁ = chebyshevSign v₂ := congrArg Subtype.val hsign
  exact Subtype.ext (chebyshevSign_chebyshevPhi_eq_of_chebyshevSign_eq hn hA hv₁ hv₂ hs)

/-- For `1 < m` and `A ∈ PC_{m,n}`, if two Chebyshev vectors `u₁, u₂` have the same coordinatewise
signs, then `chebyshevPsi A u₁` and `chebyshevPsi A u₂` also have the same coordinatewise signs. -/
theorem chebyshevSign_chebyshevPsi_eq_of_chebyshevSign_eq (hm : 1 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {u₁ u₂ : Fin m → ℝ}
    (hu₁ : IsChebyshevVec u₁) (hu₂ : IsChebyshevVec u₂)
    (hsign : chebyshevSign u₁ = chebyshevSign u₂) :
    chebyshevSign (chebyshevPsi A u₁) = chebyshevSign (chebyshevPsi A u₂) := by
  rw [chebyshevPsi_eq_chebyshevPhi_transpose, chebyshevPsi_eq_chebyshevPhi_transpose]
  exact chebyshevSign_chebyshevPhi_eq_of_chebyshevSign_eq hm
    (preservesChebyshev_transpose_iff.mpr hA) hu₁ hu₂ hsign

/-- Bundled `SignVec` form of orthant sign independence for `chebyshevPsi A`. -/
theorem toSignVec_chebyshevPsi_eq_of_toSignVec_eq (hm : 1 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {u₁ u₂ : Fin m → ℝ}
    (hu₁ : IsChebyshevVec u₁) (hu₂ : IsChebyshevVec u₂)
    (hsign : hu₁.toSignVec = hu₂.toSignVec) :
    (hA.chebyshevPsi hu₁).toSignVec = (hA.chebyshevPsi hu₂).toSignVec := by
  have hs : chebyshevSign u₁ = chebyshevSign u₂ := congrArg Subtype.val hsign
  exact Subtype.ext (chebyshevSign_chebyshevPsi_eq_of_chebyshevSign_eq hm hA hu₁ hu₂ hs)

/-- Initial Chebyshev vectors with coinciding signs generate alternating minimization sequences
`altMinV` with coinciding signs at every step `k`. -/
theorem chebyshevSign_altMinV_eq_of_chebyshevSign_eq (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v₁ v₂ : Fin n → ℝ}
    (hv₁ : IsChebyshevVec v₁) (hv₂ : IsChebyshevVec v₂)
    (hsign : chebyshevSign v₁ = chebyshevSign v₂) (k : ℕ) :
    chebyshevSign (altMinV A v₁ k) = chebyshevSign (altMinV A v₂ k) := by
  induction k with
  | zero => rw [altMinV_zero, altMinV_zero]; exact hsign
  | succ k ih =>
    rw [altMinV_succ, altMinV_succ, altMinU_succ, altMinU_succ]
    refine chebyshevSign_chebyshevPsi_eq_of_chebyshevSign_eq hm hA
      (hA.chebyshevPhi (hA.isChebyshevVec_altMinV hv₁ k))
      (hA.chebyshevPhi (hA.isChebyshevVec_altMinV hv₂ k)) ?_
    exact chebyshevSign_chebyshevPhi_eq_of_chebyshevSign_eq hn hA
      (hA.isChebyshevVec_altMinV hv₁ k) (hA.isChebyshevVec_altMinV hv₂ k) ih

/-- Initial Chebyshev vectors with coinciding signs generate alternating minimization sequences
`altMinU` with coinciding signs at every step `k`. -/
theorem chebyshevSign_altMinU_eq_of_chebyshevSign_eq (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v₁ v₂ : Fin n → ℝ}
    (hv₁ : IsChebyshevVec v₁) (hv₂ : IsChebyshevVec v₂)
    (hsign : chebyshevSign v₁ = chebyshevSign v₂) (k : ℕ) :
    chebyshevSign (altMinU A v₁ k) = chebyshevSign (altMinU A v₂ k) := by
  rw [altMinU_def, altMinU_def]
  exact chebyshevSign_chebyshevPhi_eq_of_chebyshevSign_eq hn hA
    (hA.isChebyshevVec_altMinV hv₁ (k - 1)) (hA.isChebyshevVec_altMinV hv₂ (k - 1))
    (chebyshevSign_altMinV_eq_of_chebyshevSign_eq hm hn hA hv₁ hv₂ hsign (k - 1))

/-- Sequence-predicate form of orthant sign independence for arbitrary sequences satisfying
`IsAltMinSeq`. -/
theorem IsAltMinSeq.chebyshevSign_eq_of_chebyshevSign_eq (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v₁ v₂ : Fin n → ℝ}
    (hv₁ : IsChebyshevVec v₁) (hv₂ : IsChebyshevVec v₂)
    {uSeq₁ uSeq₂ : ℕ → Fin m → ℝ} {vSeq₁ vSeq₂ : ℕ → Fin n → ℝ}
    (h₁ : IsAltMinSeq A v₁ uSeq₁ vSeq₁) (h₂ : IsAltMinSeq A v₂ uSeq₂ vSeq₂)
    (hsign : chebyshevSign v₁ = chebyshevSign v₂) :
    (∀ k : ℕ, chebyshevSign (vSeq₁ k) = chebyshevSign (vSeq₂ k)) ∧
      (∀ k ≥ 1, chebyshevSign (uSeq₁ k) = chebyshevSign (uSeq₂ k)) :=
  ⟨fun k ↦ by
    rw [h₁.vSeq_eq_altMinV, h₂.vSeq_eq_altMinV]
    exact chebyshevSign_altMinV_eq_of_chebyshevSign_eq hm hn hA hv₁ hv₂ hsign k,
    fun k hk ↦ by
    rw [h₁.uSeq_eq_altMinU hk, h₂.uSeq_eq_altMinU hk]
    exact chebyshevSign_altMinU_eq_of_chebyshevSign_eq hm hn hA hv₁ hv₂ hsign k⟩

end SignVec

/-! ### Part 3: Sign operators $\mathcal{R}, \mathcal{T}, \mathcal{V}$ and graphs $G_A, G_A^{sd}$ -/

section SignOperators

variable {m n : ℕ}

/-- Dominant column index $\mathfrak{j}(i) = \chi(a^i)$ of the `i`-th row of `A`. -/
@[expose]
noncomputable def rowDomIdx [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : Fin n :=
  maxAbsIdx (A i)

/-- Dominant row index $\mathfrak{i}(j) = \chi(a_j)$ of the `j`-th column of `A`. -/
@[expose]
noncomputable def colDomIdx [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : Fin m :=
  maxAbsIdx (Aᵀ j)

theorem rowDomIdx_def [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowDomIdx A i = maxAbsIdx (A i) := by rfl

theorem colDomIdx_def [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colDomIdx A j = maxAbsIdx (Aᵀ j) := by rfl

@[simp]
theorem colDomIdx_eq_rowDomIdx_transpose [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colDomIdx A j = rowDomIdx Aᵀ j := by rfl

/-- For `1 < n` and `A ∈ PC_{m,n}`, `|A i (rowDomIdx A i)|` is strictly positive for every `i`. -/
theorem abs_rowDomIdx_pos [NeZero n] (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) (i : Fin m) : 0 < |A i (rowDomIdx A i)| :=
  abs_pos.mpr ((hA.row_isAlternanceFree hn i).apply_maxAbsIdx_ne_zero hn)

/-- For `1 < m` and `A ∈ PC_{m,n}`, `|A (colDomIdx A j) j|` is strictly positive for every `j`. -/
theorem abs_colDomIdx_pos [NeZero m] (hm : 1 < m) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) (j : Fin n) : 0 < |A (colDomIdx A j) j| :=
  abs_pos.mpr ((hA.col_isAlternanceFree hm j).apply_maxAbsIdx_ne_zero hm)

/-- Sign operator $\mathcal{R}(p) = \mathcal{S}(\psi(A, p))$ from `SignVec m` to `SignVec n`
(defaulting to `1` when `A ∉ PC_{m,n}`). -/
noncomputable def signMapR (A : Matrix (Fin m) (Fin n) ℝ) (p : SignVec m) : SignVec n :=
  @dite (SignVec n) (PreservesChebyshev A) (Classical.propDecidable _)
    (fun hA ↦ (hA.chebyshevPsi p.isChebyshevVec).toSignVec) (fun _ ↦ 1)

/-- Sign operator $\mathcal{T}(q) = \mathcal{S}(\phi(A, q))$ from `SignVec n` to `SignVec m`
(defaulting to `1` when `A ∉ PC_{m,n}`). -/
noncomputable def signMapT (A : Matrix (Fin m) (Fin n) ℝ) (q : SignVec n) : SignVec m :=
  @dite (SignVec m) (PreservesChebyshev A) (Classical.propDecidable _)
    (fun hA ↦ (hA.chebyshevPhi q.isChebyshevVec).toSignVec) (fun _ ↦ 1)

/-- Composite sign transition operator $\mathcal{V} = \mathcal{R} \circ \mathcal{T}$ on
`SignVec n`. -/
noncomputable def signMapV (A : Matrix (Fin m) (Fin n) ℝ) : SignVec n → SignVec n :=
  signMapR A ∘ signMapT A

theorem signMapR_def (A : Matrix (Fin m) (Fin n) ℝ) (p : SignVec m) :
    signMapR A p = @dite (SignVec n) (PreservesChebyshev A) (Classical.propDecidable _)
      (fun hA ↦ (hA.chebyshevPsi p.isChebyshevVec).toSignVec) (fun _ ↦ 1) := by rfl

theorem signMapT_def (A : Matrix (Fin m) (Fin n) ℝ) (q : SignVec n) :
    signMapT A q = @dite (SignVec m) (PreservesChebyshev A) (Classical.propDecidable _)
      (fun hA ↦ (hA.chebyshevPhi q.isChebyshevVec).toSignVec) (fun _ ↦ 1) := by rfl

theorem signMapV_def (A : Matrix (Fin m) (Fin n) ℝ) :
    signMapV A = signMapR A ∘ signMapT A := by rfl

@[simp, grind =]
theorem signMapV_apply_def (A : Matrix (Fin m) (Fin n) ℝ) (t : SignVec n) :
    signMapV A t = signMapR A (signMapT A t) := by rfl

@[simp]
theorem coe_signMapR_of_preservesChebyshev {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) (p : SignVec m) :
    (signMapR A p : Fin n → ℝ) = chebyshevSign (chebyshevPsi A p) := by
  simp [signMapR, hA, IsChebyshevVec.coe_toSignVec]

@[simp]
theorem coe_signMapT_of_preservesChebyshev {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) (q : SignVec n) :
    (signMapT A q : Fin m → ℝ) = chebyshevSign (chebyshevPhi A q) := by
  simp [signMapT, hA, IsChebyshevVec.coe_toSignVec]

theorem signMapR_neg {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (p : SignVec m) :
    signMapR A (-p) = -signMapR A p := by
  ext j
  have hneg : ((-p : SignVec m) : Fin m → ℝ) = -(p : Fin m → ℝ) := by ext i; rfl
  have h1 := congrFun (coe_signMapR_of_preservesChebyshev hA (-p)) j
  have h2 := congrFun (coe_signMapR_of_preservesChebyshev hA p) j
  rw [SignVec.neg_apply, h1, h2, hneg, chebyshevPsi_neg_right, chebyshevSign_neg, Pi.neg_apply]

theorem signMapT_neg {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (q : SignVec n) :
    signMapT A (-q) = -signMapT A q := by
  ext i
  have hneg : ((-q : SignVec n) : Fin n → ℝ) = -(q : Fin n → ℝ) := by ext j; rfl
  have h1 := congrFun (coe_signMapT_of_preservesChebyshev hA (-q)) i
  have h2 := congrFun (coe_signMapT_of_preservesChebyshev hA q) i
  rw [SignVec.neg_apply, h1, h2, hneg, chebyshevPhi_neg_right, chebyshevSign_neg, Pi.neg_apply]

theorem signMapV_neg {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (t : SignVec n) :
    signMapV A (-t) = -signMapV A t := by
  rw [signMapV_apply_def, signMapT_neg hA, signMapR_neg hA, signMapV_apply_def]

/-- Coordinatewise sign identity for `chebyshevPhi A v`. -/
theorem sign_chebyshevPhi_apply [NeZero n] (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v : Fin n → ℝ} (hv : IsChebyshevVec v) (i : Fin m) :
    Real.sign (chebyshevPhi A v i) =
      Real.sign (A i (rowDomIdx A i)) * Real.sign (v (rowDomIdx A i)) := by
  rw [chebyshevPhi_apply, sign_chebyshevMu_eq hn (hA.row_isAlternanceFree hn i) hv, real_sign_mul,
    rowDomIdx_def]

/-- Coordinatewise sign identity for `chebyshevPsi A u`. -/
theorem sign_chebyshevPsi_apply [NeZero m] (hm : 1 < m) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {u : Fin m → ℝ} (hu : IsChebyshevVec u) (j : Fin n) :
    Real.sign (chebyshevPsi A u j) =
      Real.sign (A (colDomIdx A j) j) * Real.sign (u (colDomIdx A j)) := by
  rw [chebyshevPsi_apply, sign_chebyshevMu_eq hm (hA.col_isAlternanceFree hm j) hu, real_sign_mul,
    colDomIdx_def, transpose_apply]

/-- Row-step sign transition formula
$\mathrm{sign}(u_i^{(k+1)}) = \mathrm{sign}(a_{i,\mathfrak{j}(i)})
  \mathrm{sign}(v_{\mathfrak{j}(i)}^{(k)})$. -/
theorem sign_altMinU_succ_eq [NeZero n] (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ} (hv₀ : IsChebyshevVec v₀) (k : ℕ) (i : Fin m) :
    Real.sign (altMinU A v₀ (k + 1) i) =
      Real.sign (A i (rowDomIdx A i)) * Real.sign (altMinV A v₀ k (rowDomIdx A i)) := by
  rw [altMinU_succ]
  exact sign_chebyshevPhi_apply hn hA (hA.isChebyshevVec_altMinV hv₀ k) i

/-- Column-step sign transition formula
$\mathrm{sign}(v_j^{(k+1)}) = \mathrm{sign}(a_{\mathfrak{i}(j),j})
  \mathrm{sign}(u_{\mathfrak{i}(j)}^{(k+1)})$. -/
theorem sign_altMinV_succ_eq [NeZero m] (hm : 1 < m) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ} (hv₀ : IsChebyshevVec v₀) (k : ℕ) (j : Fin n) :
    Real.sign (altMinV A v₀ (k + 1) j) =
      Real.sign (A (colDomIdx A j) j) * Real.sign (altMinU A v₀ (k + 1) (colDomIdx A j)) := by
  rw [altMinV_succ]
  exact sign_chebyshevPsi_apply hm hA (hA.isChebyshevVec_altMinU hv₀ (k + 1)) j

/-- Full one-step sign transition law for `altMinV`:
$\mathrm{sign}(v_j^{(k+1)}) = \mathrm{sign}(a_{\mathfrak{i}(j),j}) \cdot
  \mathrm{sign}(a_{\mathfrak{i}(j),\mathfrak{j}(\mathfrak{i}(j))}) \cdot
  \mathrm{sign}(v_{\mathfrak{j}(\mathfrak{i}(j))}^{(k)})$. -/
theorem sign_altMinV_succ_transition [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ}
    (hv₀ : IsChebyshevVec v₀) (k : ℕ) (j : Fin n) :
    Real.sign (altMinV A v₀ (k + 1) j) =
      Real.sign (A (colDomIdx A j) j) *
        Real.sign (A (colDomIdx A j) (rowDomIdx A (colDomIdx A j))) *
        Real.sign (altMinV A v₀ k (rowDomIdx A (colDomIdx A j))) := by
  rw [sign_altMinV_succ_eq hm hA hv₀ k j, sign_altMinU_succ_eq hn hA hv₀ k (colDomIdx A j),
    mul_assoc]

theorem signMapT_apply [NeZero n] (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) (q : SignVec n) (i : Fin m) :
    (signMapT A q) i = Real.sign (A i (rowDomIdx A i)) * q (rowDomIdx A i) := by
  have h1 := congrFun (coe_signMapT_of_preservesChebyshev hA q) i
  have hq : Real.sign (q (rowDomIdx A i)) = q (rowDomIdx A i) :=
    congrFun (chebyshevSign_coe_signVec q) (rowDomIdx A i)
  rw [h1, chebyshevSign_apply, sign_chebyshevPhi_apply hn hA q.isChebyshevVec i, hq]

theorem signMapR_apply [NeZero m] (hm : 1 < m) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) (p : SignVec m) (j : Fin n) :
    (signMapR A p) j = Real.sign (A (colDomIdx A j) j) * p (colDomIdx A j) := by
  have h1 := congrFun (coe_signMapR_of_preservesChebyshev hA p) j
  have hp : Real.sign (p (colDomIdx A j)) = p (colDomIdx A j) :=
    congrFun (chebyshevSign_coe_signVec p) (colDomIdx A j)
  rw [h1, chebyshevSign_apply, sign_chebyshevPsi_apply hm hA p.isChebyshevVec j, hp]

/-- Explicit coordinate formula for `signMapV A t`:
$\mathcal{V}(t)_j = \mathrm{sign}(a_{\mathfrak{i}(j),j}) \cdot
  \mathrm{sign}(a_{\mathfrak{i}(j),\mathfrak{j}(\mathfrak{i}(j))}) \cdot
  t_{\mathfrak{j}(\mathfrak{i}(j))}$. -/
theorem signMapV_apply [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) (t : SignVec n) (j : Fin n) :
    (signMapV A t) j =
      Real.sign (A (colDomIdx A j) j) *
        Real.sign (A (colDomIdx A j) (rowDomIdx A (colDomIdx A j))) *
        t (rowDomIdx A (colDomIdx A j)) := by
  rw [signMapV_apply_def, signMapR_apply hm hA, signMapT_apply hn hA, mul_assoc]

/-- The bundled sign vector of the `k`-th alternating minimization iterate `altMinV A v₀ k` equals
`(signMapV A)^[k] hv₀.toSignVec`. -/
theorem toSignVec_altMinV_eq_iterate_signMapV (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ}
    (hv₀ : IsChebyshevVec v₀) (k : ℕ) :
    (hA.isChebyshevVec_altMinV hv₀ k).toSignVec = (signMapV A)^[k] hv₀.toSignVec := by
  induction k with
  | zero =>
    ext j
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    set vk := altMinV A v₀ k
    have hvk : IsChebyshevVec vk := hA.isChebyshevVec_altMinV hv₀ k
    apply SignVec.coe_inj.mp
    rw [IsChebyshevVec.coe_toSignVec, signMapV_apply_def, coe_signMapR_of_preservesChebyshev hA,
      altMinV_succ, altMinU_succ]
    refine chebyshevSign_chebyshevPsi_eq_of_chebyshevSign_eq hm hA
      (hA.chebyshevPhi hvk) (signMapT A hvk.toSignVec).isChebyshevVec ?_
    rw [chebyshevSign_coe_signVec, coe_signMapT_of_preservesChebyshev hA]
    exact chebyshevSign_chebyshevPhi_eq_of_chebyshevSign_eq hn hA
      hvk hvk.toSignVec.isChebyshevVec (by rw [chebyshevSign_coe_signVec, hvk.coe_toSignVec])

/-- The *sign transition digraph* $G_A$ on `SignVec n`, with a directed edge `t₁ → t₂` iff
`signMapV A t₁ = t₂`. -/
@[expose]
def signTransitionDigraph (A : Matrix (Fin m) (Fin n) ℝ) : Digraph (SignVec n) where
  Adj t₁ t₂ := signMapV A t₁ = t₂

theorem signTransitionDigraph_def (A : Matrix (Fin m) (Fin n) ℝ) :
    signTransitionDigraph A = { Adj := fun t₁ t₂ ↦ signMapV A t₁ = t₂ } := by rfl

@[simp, grind =]
theorem signTransitionDigraph_adj (A : Matrix (Fin m) (Fin n) ℝ) (t₁ t₂ : SignVec n) :
    (signTransitionDigraph A).Adj t₁ t₂ ↔ signMapV A t₁ = t₂ := Iff.rfl

/-- Decidability of adjacency in `signTransitionDigraph A`. -/
noncomputable instance instDecidableRelSignTransitionDigraphAdj (A : Matrix (Fin m) (Fin n) ℝ) :
    DecidableRel (signTransitionDigraph A).Adj :=
  fun t₁ t₂ ↦ inferInstanceAs (Decidable (signMapV A t₁ = t₂))

/-- The *sign dependency digraph* $G_A^{sd}$ on `Fin n`, with a directed edge `k → l` iff
`k = rowDomIdx A (colDomIdx A l)`. -/
@[expose]
def signDepDigraph [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) : Digraph (Fin n) where
  Adj k l := k = rowDomIdx A (colDomIdx A l)

theorem signDepDigraph_def [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    signDepDigraph A = { Adj := fun k l ↦ k = rowDomIdx A (colDomIdx A l) } := by rfl

@[simp, grind =]
theorem signDepDigraph_adj [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) (k l : Fin n) :
    (signDepDigraph A).Adj k l ↔ k = rowDomIdx A (colDomIdx A l) := Iff.rfl

/-- Decidability of adjacency in `signDepDigraph A`. -/
noncomputable instance instDecidableRelSignDepDigraphAdj [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) : DecidableRel (signDepDigraph A).Adj :=
  fun k l ↦ inferInstanceAs (Decidable (k = rowDomIdx A (colDomIdx A l)))

end SignOperators

end Matrix
end Papers.arxiv_2212_01438
end
