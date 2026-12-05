module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum strongly biconnected
   spanning directed subgraph problem", arXiv:2207.04321, https://arxiv.org/abs/2207.04321.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04321.Algorithm1
public import Papers.arxiv_2207_04321.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.Linarith

/-!
# Union Reduction, 3-Cycle Contraction Analysis, and Open Problem

This module formalizes three mathematical components for Raed Jaberi,
*Minimum strongly biconnected spanning directed subgraph problem* (`arXiv:2207.04321`):

1. **Lemma 2.7 union reduction (`main.tex:290-299`)**: combining any `t₁`-approximate strongly
   connected spanning subgraph of `G` and any `t₂`-approximate biconnected (or 2-vertex-connected)
   spanning undirected subgraph of `U(G)` produces a `(t₁ + t₂)`-approximate strongly biconnected
   spanning subgraph of `G` (specializing to `3/2 + 4/3 = 17/6`).
2. **3-Cycle Contraction & Tree-of-2-Cycles Lower Bound**: the combinatorial engine behind our
   unconditional polynomial-time `11/4 < 17/6`-approximation algorithm in `Approx17Over6.lean`.
   Contracting a simple directed cycle of length `ℓ ≥ 3` in the SCC quotient maintains the
   potential `2 * arcCount H + 3 * sccCount H ≤ 3 * |V|`; once no directed cycle of length `≥ 3`
   remains, the SCC quotient `Q` is symmetric, `underlyingGraph Q` is a tree, `arcCount Q =
   2 * (sccCount H - 1)`, and every strongly connected spanning subgraph of `G` has at least
   `2 * (sccCount H - 1)` arcs.
3. **Section 3 Open Problem (`main.tex:304`)**: whether every minimal strongly biconnected
   directed graph on `n` vertices has at most `2 * n` arcs (`minimalSBSSAtMostTwoN`).

## Main definitions

- `SameSCC`, `sameSCCSetoid`, `sccCount`, `quotDigraph`, `NoLongCycle`: SCC equivalence,
  quotient digraph, and absence of directed cycles of length `≥ 3`.
- `IsMinimalStronglyBiconnected`, `minimalSBSSAtMostTwoN`: Section 3 open problem.

## Main results

- `IsBiconnected.mono`: spanning supergraphs of biconnected graphs remain biconnected.
- `lemma2_7_union_approx_rat`, `lemma2_7_union_approx_twoVertexConnected_rat`,
  `lemma2_7_vetta_vempala_reduction`: the paper's `(t₁ + t₂)` union reduction for Lemma 2.7.
- `sccCount_drop_of_cycle_merge`, `potential_step_of_cycle_merge`: potential drop under
  `≥ 3`-cycle contraction.
- `quotDigraph_symm_of_noLongCycle`, `quotDigraph_isTree_of_noLongCycle`,
  `quotDigraph_arcCount_eq_of_noLongCycle`, `two_mul_sccCount_sub_one_le_optSCSS`: symmetric
  tree structure and `2 * (k - 1) ≤ optSCSS G` lower bound.
- `seven_quarter_scss_bound`: combining the potential invariant and tree lower bound yields
  `4 * arcCount H₂ ≤ 7 * optSCSS G`.
-/

public section

namespace Papers.arxiv_2207_04321

/-! ### 1. Monotonicity of Biconnectedness and Lemma 2.7 Union Reduction -/

section UnionReduction

variable {V : Type*}

/-- **Lemma 2.7 union reduction (`main.tex:290-299`)**: If `G₁ ≤ G` is a `t₁`-approximation for
minimum strongly connected spanning subgraph (`0 ≤ t₁`) and `U₂ ≤ underlyingGraph G` is a
`t₂`-approximation for minimum biconnected spanning undirected subgraph (`0 ≤ t₂`), then lifting
`U₂` to `G` and taking the union with `G₁` produces a strongly biconnected spanning subgraph of `G`
of size at most `(t₁ + t₂) * optSBSS G`. -/
theorem lemma2_7_union_approx_rat [Fintype V] {G G₁ : Digraph V} {U₂ : SimpleGraph V}
    {t₁ t₂ : ℚ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hG : IsStronglyBiconnected G)
    (hle₁ : G₁ ≤ G) (hG₁ : IsStronglyConnected G₁)
    (hle₂ : U₂ ≤ underlyingGraph G) (hU₂ : IsBiconnected U₂)
    (happrox₁ : (arcCount G₁ : ℚ) ≤ t₁ * (optSCSS G : ℚ))
    (happrox₂ : (edgeCount U₂ : ℚ) ≤ t₂ * (optBiconnected (underlyingGraph G) : ℚ)) :
    ∃ H : Digraph V, H ≤ G ∧ IsStronglyBiconnected H ∧
      (arcCount H : ℚ) ≤ (t₁ + t₂) * (optSBSS G : ℚ) := by
  obtain ⟨G₂, hG₂le, hG₂u, hG₂arc⟩ := exists_lift_of_le_underlyingGraph hle₂
  let H : Digraph V := G₁ ⊔ G₂
  have hHle : H ≤ G := sup_le hle₁ hG₂le
  have hHsc : IsStronglyConnected H := hG₁.mono le_sup_left
  have hU₂_le : U₂ ≤ underlyingGraph H := hG₂u.trans (underlyingGraph_mono le_sup_right)
  have hHsb : IsStronglyBiconnected H := isStronglyBiconnected_iff.mpr ⟨hHsc, hU₂.mono hU₂_le⟩
  have hHarc : arcCount H ≤ arcCount G₁ + edgeCount U₂ :=
    (arcCount_sup_le G₁ G₂).trans (Nat.add_le_add_left hG₂arc _)
  have hopt₁ : (optSCSS G : ℚ) ≤ (optSBSS G : ℚ) := by
    exact_mod_cast optSCSS_le_optSBSS hG
  have hopt₂ : (optBiconnected (underlyingGraph G) : ℚ) ≤ (optSBSS G : ℚ) := by
    exact_mod_cast optBiconnected_underlyingGraph_le_optSBSS hG
  have h1 : (arcCount G₁ : ℚ) ≤ t₁ * (optSBSS G : ℚ) :=
    happrox₁.trans (mul_le_mul_of_nonneg_left hopt₁ ht₁)
  have h2 : (edgeCount U₂ : ℚ) ≤ t₂ * (optSBSS G : ℚ) :=
    happrox₂.trans (mul_le_mul_of_nonneg_left hopt₂ ht₂)
  have hHarc_q : (arcCount H : ℚ) ≤ (arcCount G₁ : ℚ) + (edgeCount U₂ : ℚ) := by
    exact_mod_cast hHarc
  exact ⟨H, hHle, hHsb, by linarith⟩

/-- Variant of `lemma2_7_union_approx_rat` stated with `SimpleGraph.IsVertexConnected 2` and
`optTwoVertexConnected` (for `3 ≤ |V|`). -/
theorem lemma2_7_union_approx_twoVertexConnected_rat [Fintype V] {G G₁ : Digraph V}
    {U₂ : SimpleGraph V} {t₁ t₂ : ℚ} (hcard : 3 ≤ Fintype.card V)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hG : IsStronglyBiconnected G)
    (hle₁ : G₁ ≤ G) (hG₁ : IsStronglyConnected G₁)
    (hle₂ : U₂ ≤ underlyingGraph G) (hU₂ : U₂.IsVertexConnected 2)
    (happrox₁ : (arcCount G₁ : ℚ) ≤ t₁ * (optSCSS G : ℚ))
    (happrox₂ : (edgeCount U₂ : ℚ) ≤ t₂ * (optTwoVertexConnected (underlyingGraph G) : ℚ)) :
    ∃ H : Digraph V, H ≤ G ∧ IsStronglyBiconnected H ∧
      (arcCount H : ℚ) ≤ (t₁ + t₂) * (optSBSS G : ℚ) := by
  obtain ⟨G₂, hG₂le, hG₂u, hG₂arc⟩ := exists_lift_of_le_underlyingGraph hle₂
  let H : Digraph V := G₁ ⊔ G₂
  have hHle : H ≤ G := sup_le hle₁ hG₂le
  have hHsc : IsStronglyConnected H := hG₁.mono le_sup_left
  have hU₂bic : IsBiconnected U₂ := (isVertexConnected_two_iff_isBiconnected.mp hU₂).2
  have hU₂_le : U₂ ≤ underlyingGraph H := hG₂u.trans (underlyingGraph_mono le_sup_right)
  have hHsb : IsStronglyBiconnected H := isStronglyBiconnected_iff.mpr ⟨hHsc, hU₂bic.mono hU₂_le⟩
  have hHarc : arcCount H ≤ arcCount G₁ + edgeCount U₂ :=
    (arcCount_sup_le G₁ G₂).trans (Nat.add_le_add_left hG₂arc _)
  have hopt₁ : (optSCSS G : ℚ) ≤ (optSBSS G : ℚ) := by
    exact_mod_cast optSCSS_le_optSBSS hG
  have hopt₂ : (optTwoVertexConnected (underlyingGraph G) : ℚ) ≤ (optSBSS G : ℚ) := by
    exact_mod_cast optTwoVertexConnected_underlyingGraph_le_optSBSS hcard hG
  have h1 : (arcCount G₁ : ℚ) ≤ t₁ * (optSBSS G : ℚ) :=
    happrox₁.trans (mul_le_mul_of_nonneg_left hopt₁ ht₁)
  have h2 : (edgeCount U₂ : ℚ) ≤ t₂ * (optSBSS G : ℚ) :=
    happrox₂.trans (mul_le_mul_of_nonneg_left hopt₂ ht₂)
  have hHarc_q : (arcCount H : ℚ) ≤ (arcCount G₁ : ℚ) + (edgeCount U₂ : ℚ) := by
    exact_mod_cast hHarc
  exact ⟨H, hHle, hHsb, by linarith⟩

/-- **Paper's `3/2 + 4/3 = 17/6` combination (`main.tex:293-299`)**: specializing
`lemma2_7_union_approx_rat` to a `3/2`-approximate SCSS and a `4/3`-approximate biconnected
spanning subgraph yields a `17/6`-approximate SBSS. -/
theorem lemma2_7_vetta_vempala_reduction [Fintype V] {G G₁ : Digraph V} {U₂ : SimpleGraph V}
    (hG : IsStronglyBiconnected G) (hle₁ : G₁ ≤ G) (hG₁ : IsStronglyConnected G₁)
    (hle₂ : U₂ ≤ underlyingGraph G) (hU₂ : IsBiconnected U₂)
    (happrox₁ : (arcCount G₁ : ℚ) ≤ (3 / 2 : ℚ) * (optSCSS G : ℚ))
    (happrox₂ : (edgeCount U₂ : ℚ) ≤ (4 / 3 : ℚ) * (optBiconnected (underlyingGraph G) : ℚ)) :
    ∃ H : Digraph V, H ≤ G ∧ IsStronglyBiconnected H ∧
      (arcCount H : ℚ) ≤ (17 / 6 : ℚ) * (optSBSS G : ℚ) := by
  have h := lemma2_7_union_approx_rat (t₁ := 3 / 2) (t₂ := 4 / 3) (by norm_num) (by norm_num)
    hG hle₁ hG₁ hle₂ hU₂ happrox₁ happrox₂
  have hsum : (3 / 2 : ℚ) + 4 / 3 = 17 / 6 := by norm_num
  rwa [hsum] at h

end UnionReduction

/-! ### 2. SCC Quotients and 3-Cycle Contraction Analysis -/

section CycleContraction

variable {V : Type*}

/-- Mutual reachability in a digraph `H` (strongly connected component equivalence). -/
def SameSCC (H : Digraph V) (u v : V) : Prop :=
  Relation.ReflTransGen H.Adj u v ∧ Relation.ReflTransGen H.Adj v u

/-- Characterization of `SameSCC`. -/
theorem sameSCC_iff (H : Digraph V) (u v : V) :
    SameSCC H u v ↔ Relation.ReflTransGen H.Adj u v ∧ Relation.ReflTransGen H.Adj v u :=
  Iff.rfl

/-- `SameSCC H` is an equivalence relation on `V`. -/
theorem sameSCC_equivalence (H : Digraph V) : Equivalence (SameSCC H) where
  refl _ := ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  symm h := ⟨h.2, h.1⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- `Setoid` of strongly connected components of `H`. -/
def sameSCCSetoid (H : Digraph V) : Setoid V where
  r := SameSCC H
  iseqv := sameSCC_equivalence H

/-- Equality in `Quotient (sameSCCSetoid H)` is equivalent to `SameSCC H`. -/
theorem quotient_mk_sameSCC_eq_iff (H : Digraph V) (u v : V) :
    Quotient.mk (sameSCCSetoid H) u = Quotient.mk (sameSCCSetoid H) v ↔ SameSCC H u v :=
  Quotient.eq

/-- Number of strongly connected components of a finite digraph `H`. -/
noncomputable def sccCount [Fintype V] (H : Digraph V) : ℕ := by
  classical
  exact Fintype.card (Quotient (sameSCCSetoid H))

/-- `sccCount H` equals `Fintype.card (Quotient (sameSCCSetoid H))` for any `Fintype` instance. -/
theorem sccCount_eq_card [Fintype V] (H : Digraph V) [Fintype (Quotient (sameSCCSetoid H))] :
    sccCount H = Fintype.card (Quotient (sameSCCSetoid H)) := by
  unfold sccCount
  convert rfl

/-- The empty digraph `⊥` has `|V|` strongly connected components. -/
theorem sccCount_bot [Fintype V] : sccCount (⊥ : Digraph V) = Fintype.card V := by
  classical
  unfold sccCount
  refine (Fintype.card_congr
    (Equiv.ofBijective (fun v : V => Quotient.mk (sameSCCSetoid (⊥ : Digraph V)) v) ⟨?_, ?_⟩)).symm
  · intro u v huv
    have h : SameSCC (⊥ : Digraph V) u v := Quotient.exact huv
    cases h.1 with
    | refl => rfl
    | @tail _ _ _ hbot => exact False.elim hbot
  · exact Quotient.mk_surjective

/-- Any finite digraph on a nonempty vertex set has at least `1` SCC. -/
theorem one_le_sccCount [Fintype V] [Nonempty V] (H : Digraph V) : 1 ≤ sccCount H := by
  classical
  unfold sccCount
  obtain ⟨v⟩ := ‹Nonempty V›
  have : Nonempty (Quotient (sameSCCSetoid H)) := ⟨Quotient.mk _ v⟩
  exact Fintype.card_pos

/-- Helper: monotonicity of `ReflTransGen` along subgraph inclusion. -/
private theorem reflTransGen_mono {H₁ H₂ : Digraph V} (hle : H₁ ≤ H₂) {u v : V}
    (h : Relation.ReflTransGen H₁.Adj u v) : Relation.ReflTransGen H₂.Adj u v :=
  Relation.ReflTransGen.mono (fun _ _ hab => hle hab) _ _ h

/-- Monotonicity: adding arcs to `H` never increases `sccCount`. -/
theorem sccCount_mono [Fintype V] {H₁ H₂ : Digraph V} (hle : H₁ ≤ H₂) :
    sccCount H₂ ≤ sccCount H₁ := by
  classical
  unfold sccCount
  let f : Quotient (sameSCCSetoid H₁) → Quotient (sameSCCSetoid H₂) :=
    Quotient.lift (fun v => Quotient.mk (sameSCCSetoid H₂) v) (fun u v huv =>
      Quotient.sound ⟨reflTransGen_mono hle huv.1, reflTransGen_mono hle huv.2⟩)
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep y
    exact ⟨Quotient.mk _ v, rfl⟩
  exact Fintype.card_le_of_surjective f hsurj

/-- Supervertex quotient digraph `Q(G, H)` on the SCCs of `H`: distinct SCCs `X ≠ Y` have an arc
`X → Y` iff `G` has an arc from some vertex in `X` to some vertex in `Y`. -/
def quotDigraph (G H : Digraph V) : Digraph (Quotient (sameSCCSetoid H)) where
  Adj X Y := X ≠ Y ∧
    ∃ u v : V, Quotient.mk (sameSCCSetoid H) u = X ∧
      Quotient.mk (sameSCCSetoid H) v = Y ∧ G.Adj u v

/-- Adjacency characterization of `quotDigraph`. -/
theorem quotDigraph_adj (G H : Digraph V) (X Y : Quotient (sameSCCSetoid H)) :
    (quotDigraph G H).Adj X Y ↔ X ≠ Y ∧
      ∃ u v : V, Quotient.mk (sameSCCSetoid H) u = X ∧
        Quotient.mk (sameSCCSetoid H) v = Y ∧ G.Adj u v :=
  Iff.rfl

/-- `quotDigraph G H` is always loopless. -/
theorem quotDigraph_isLoopless (G H : Digraph V) : IsLoopless (quotDigraph G H) := by
  rw [isLoopless_iff]
  intro X h
  exact h.1 rfl

/-- If `G` is strongly connected, then `quotDigraph G H` is strongly connected. -/
theorem quotDigraph_isStronglyConnected {G H : Digraph V} (hG : IsStronglyConnected G) :
    IsStronglyConnected (quotDigraph G H) := by
  rw [isStronglyConnected_iff]
  intro X Y
  obtain ⟨u, rfl⟩ := Quotient.exists_rep X
  obtain ⟨v, rfl⟩ := Quotient.exists_rep Y
  induction hG.reachable u v with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    by_cases heq : Quotient.mk (sameSCCSetoid H) b = Quotient.mk (sameSCCSetoid H) c
    · rwa [heq] at ih
    · exact ih.tail ⟨heq, b, c, rfl, rfl, hbc⟩

/-- **Cycle-contraction SCC drop**: If `C` is a list of pairwise distinct SCCs of `H` (`C ≠ []`)
and `H' ≥ H` contains a witness arc from each `C[i]` to `C[(i + 1) % C.length]`, then all SCCs in
`C` merge into a single SCC of `H'`, reducing `sccCount` by at least `C.length - 1`. -/
theorem sccCount_drop_of_cycle_merge [Fintype V] {H H' : Digraph V}
    (hle : H ≤ H') {C : List (Quotient (sameSCCSetoid H))}
    (hnd : C.Nodup) (hne : C ≠ [])
    (hcyc : ∀ i : Fin C.length,
      ∃ u v : V, Quotient.mk (sameSCCSetoid H) u = C[i] ∧
        Quotient.mk (sameSCCSetoid H) v = C[(i.val + 1) % C.length]'(Nat.mod_lt _
          (List.length_pos_iff.mpr hne)) ∧ H'.Adj u v) :
    sccCount H' + (C.length - 1) ≤ sccCount H := by
  classical
  unfold sccCount
  have hlen_pos : 0 < C.length := List.length_pos_iff.mpr hne
  let f : Quotient (sameSCCSetoid H) → Quotient (sameSCCSetoid H') :=
    Quotient.lift (fun v => Quotient.mk (sameSCCSetoid H') v) (fun u v huv =>
      Quotient.sound ⟨reflTransGen_mono hle huv.1, reflTransGen_mono hle huv.2⟩)
  -- Helper: reachability from any vertex in `C[i]` to any vertex in `C[(i+1) % ℓ]` in `H'`.
  have hstep_reach : ∀ (i : Fin C.length) (x y : V),
      Quotient.mk (sameSCCSetoid H) x = C[i] →
      Quotient.mk (sameSCCSetoid H) y = C[(i.val + 1) % C.length]'(Nat.mod_lt _ hlen_pos) →
      Relation.ReflTransGen H'.Adj x y := by
    intro i x y hx hy
    obtain ⟨u, v, hu, hv, huv⟩ := hcyc i
    have hxu : SameSCC H x u := Quotient.exact (hx.trans hu.symm)
    have hvy : SameSCC H v y := Quotient.exact (hv.trans hy.symm)
    exact ((reflTransGen_mono hle hxu.1).tail huv).trans (reflTransGen_mono hle hvy.1)
  -- Reachability along `k` steps around the cycle.
  have hk_reach : ∀ (k : ℕ) (i : Fin C.length) (x y : V),
      Quotient.mk (sameSCCSetoid H) x = C[i] →
      Quotient.mk (sameSCCSetoid H) y =
        C[(i.val + k) % C.length]'(Nat.mod_lt _ hlen_pos) →
      Relation.ReflTransGen H'.Adj x y := by
    intro k
    induction k with
    | zero =>
      intro i x y hx hy
      have hidx : (i.val + 0) % C.length = i.val := Nat.mod_eq_of_lt i.isLt
      simp only [hidx] at hy
      exact reflTransGen_mono hle (Quotient.exact (hx.trans hy.symm)).1
    | succ k ih =>
      intro i x y hx hy
      obtain ⟨z, hz⟩ := Quotient.exists_rep
        (C[(i.val + k) % C.length]'(Nat.mod_lt _ hlen_pos))
      have h1 := ih i x z hx hz
      have hmod : (((i.val + k) % C.length) + 1) % C.length = (i.val + (k + 1)) % C.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have h2 := hstep_reach ⟨(i.val + k) % C.length, Nat.mod_lt _ hlen_pos⟩ z y hz
        (by simpa only [hmod] using hy)
      exact h1.trans h2
  -- All elements of `C` map to `f C[0]`.
  have hall_eq : ∀ i : Fin C.length, f C[i] = f (C[0]'hlen_pos) := by
    intro i
    obtain ⟨x, hx⟩ := Quotient.exists_rep C[i]
    obtain ⟨y, hy⟩ := Quotient.exists_rep (C[0]'hlen_pos)
    rw [← hx, ← hy]
    apply Quotient.sound
    constructor
    · refine hk_reach (C.length - i.val) i x y hx ?_
      have hi := i.isLt
      have h0 : (i.val + (C.length - i.val)) % C.length = 0 := by
        rw [show i.val + (C.length - i.val) = C.length by omega, Nat.mod_self]
      simpa only [h0] using hy
    · refine hk_reach i.val ⟨0, hlen_pos⟩ y x hy ?_
      have hi := i.isLt
      have h0 : (0 + i.val) % C.length = i.val := by rw [Nat.zero_add, Nat.mod_eq_of_lt hi]
      simp only [h0]
      exact hx
  -- Restrict `f` to `Finset.univ \ C.tail.toFinset`: it is still surjective!
  let dropSet : Finset (Quotient (sameSCCSetoid H)) := C.tail.toFinset
  have hcard_drop : dropSet.card = C.length - 1 := by
    rw [List.toFinset_card_of_nodup hnd.tail, List.length_tail]
  have hsurj_rest :
      Set.SurjOn f (↑(Finset.univ \ dropSet : Finset (Quotient (sameSCCSetoid H))))
        (↑(Finset.univ : Finset (Quotient (sameSCCSetoid H')))) := by
    intro y _
    obtain ⟨v, rfl⟩ := Quotient.exists_rep y
    let X : Quotient (sameSCCSetoid H) := Quotient.mk (sameSCCSetoid H) v
    by_cases hX : X ∈ dropSet
    · refine ⟨C[0]'hlen_pos, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, fun h0 => ?_⟩
        rw [List.mem_toFinset] at h0
        cases C with
        | nil => exact hne rfl
        | cons a as =>
          simp only [List.getElem_cons_zero, List.tail_cons] at h0
          exact (List.nodup_cons.mp hnd).1 h0
      · have hXmem : X ∈ C := List.mem_of_mem_tail (List.mem_toFinset.mp hX)
        obtain ⟨k, hk, hXk⟩ := List.getElem_of_mem hXmem
        have hEq := hall_eq ⟨k, hk⟩
        change f C[k] = f (C[0]'hlen_pos) at hEq
        rw [hXk] at hEq
        exact hEq.symm
    · exact ⟨X, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hX⟩), rfl⟩
  have hle_card := Finset.card_le_card_of_surjOn f hsurj_rest
  rw [Finset.card_univ, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    hcard_drop] at hle_card
  have hsub_le : C.length - 1 ≤ Fintype.card (Quotient (sameSCCSetoid H)) := by
    rw [← hcard_drop]
    exact Finset.card_le_univ dropSet
  omega

/-- **Potential invariant step**: Contracting a simple directed cycle of length `ℓ ≥ 3` while
adding at most `ℓ` arcs never increases `2 * arcCount H + 3 * sccCount H`. -/
theorem potential_step_of_cycle_merge [Fintype V] {H H' : Digraph V}
    (hle : H ≤ H') {C : List (Quotient (sameSCCSetoid H))}
    (hnd : C.Nodup) (h3 : 3 ≤ C.length)
    (harc : arcCount H' ≤ arcCount H + C.length)
    (hcyc : ∀ i : Fin C.length,
      ∃ u v : V, Quotient.mk (sameSCCSetoid H) u = C[i] ∧
        Quotient.mk (sameSCCSetoid H) v = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∧
        H'.Adj u v) :
    2 * arcCount H' + 3 * sccCount H' ≤ 2 * arcCount H + 3 * sccCount H := by
  have hne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hdrop := sccCount_drop_of_cycle_merge hle hnd hne hcyc
  omega

/-! ### 3. Structure of Strongly Connected Digraphs Without Directed Cycles of Length `≥ 3` -/

/-- A digraph `Q` has no directed cycle of length `≥ 3` when no triple of pairwise distinct
vertices `a, b, c` with `Q.Adj a b` and `Q.Adj b c` has a directed walk from `c` to `a` avoiding
`b`. -/
def NoLongCycle {W : Type*} (Q : Digraph W) : Prop :=
  ∀ a b c : W, a ≠ b → b ≠ c → a ≠ c → Q.Adj a b → Q.Adj b c →
    ¬Relation.ReflTransGen (fun x y => Q.Adj x y ∧ x ≠ b ∧ y ≠ b) c a

/-- Characterization of `NoLongCycle`. -/
theorem noLongCycle_iff {W : Type*} (Q : Digraph W) :
    NoLongCycle Q ↔
      ∀ a b c : W, a ≠ b → b ≠ c → a ≠ c → Q.Adj a b → Q.Adj b c →
        ¬Relation.ReflTransGen (fun x y => Q.Adj x y ∧ x ≠ b ∧ y ≠ b) c a :=
  Iff.rfl

/-- A strongly connected loopless digraph with `NoLongCycle` is symmetric. -/
theorem symm_of_noLongCycle {W : Type*} {Q : Digraph W}
    (hloop : IsLoopless Q) (hsc : IsStronglyConnected Q) (hnolc : NoLongCycle Q)
    {x y : W} (hxy : Q.Adj x y) : Q.Adj y x := by
  classical
  have hne : x ≠ y := fun h => (isLoopless_iff.mp hloop) x (h ▸ hxy)
  have hex_all : ∀ {a b : W}, Relation.ReflTransGen Q.Adj a b →
      ∃ l : List W, l.head? = some a ∧ l.getLast? = some b ∧ l.IsChain Q.Adj := by
    intro a b hr
    induction hr with
    | refl => exact ⟨[a], rfl, rfl, List.isChain_singleton _⟩
    | @tail c d _ hcd ih =>
      obtain ⟨l, hh, hl, hch⟩ := ih
      refine ⟨l ++ [d], ?_, by simp, ?_⟩
      · cases l with
        | nil => simp at hh
        | cons _ _ => simpa using hh
      · refine List.isChain_append.mpr ⟨hch, List.isChain_singleton _, ?_⟩
        intro z hz w hw
        rw [Option.mem_def, hl, Option.some.injEq] at hz
        rw [Option.mem_def, List.head?_cons, Option.some.injEq] at hw
        subst hz; subst hw; exact hcd
  have hex := hex_all (hsc.reachable y x)
  let P : ℕ → Prop := fun m => ∃ l : List W,
    l.head? = some y ∧ l.getLast? = some x ∧ l.IsChain Q.Adj ∧ l.length = m
  obtain ⟨l₀, hh₀, hl₀, hch₀⟩ := hex
  have hexP : ∃ m, P m := ⟨l₀.length, l₀, hh₀, hl₀, hch₀, rfl⟩
  obtain ⟨l, hh, hl, hch, hlen⟩ := Nat.find_spec hexP
  have hnd : l.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hget
    apply Fin.ext
    dsimp only at hget ⊢
    by_contra hne_ij
    wlog hlt : i < j generalizing i j hi hj
    · exact this j hj i hi hget.symm (Ne.symm hne_ij) (by omega)
    let l' := l.take i ++ l.drop j
    have hlt' : l'.length < l.length := by
      simp only [l', List.length_append, List.length_take, List.length_drop]; omega
    have hdrop_ne : l.drop j ≠ [] := by simp [List.drop_eq_nil_iff]; omega
    have hh' : l'.head? = some y := by
      by_cases hi0 : i = 0
      · subst hi0
        have hjh : (l.drop j).head? = some l[j] := by
          rw [List.head?_drop, List.getElem?_eq_getElem hj]
        have h0h : l.head? = some l[0] := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi]
        rw [hh] at h0h
        simp [l', hjh, ← hget, Option.some.inj h0h]
      · have htake_ne : l.take i ≠ [] := by
          rw [ne_eq, List.take_eq_nil_iff]
          push Not
          exact ⟨hi0, List.ne_nil_of_length_pos (by omega)⟩
        rw [List.head?_append_of_ne_nil _ htake_ne]
        cases l with
        | nil => simp at hi
        | cons a as =>
          cases i with
          | zero => contradiction
          | succ _ => simpa using hh
    have hl' : l'.getLast? = some x := by
      rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_drop,
        ite_eq_right (by omega), hl]
    have hch' : l'.IsChain Q.Adj := by
      refine List.isChain_append.mpr ⟨hch.take i, hch.drop j, ?_⟩
      intro a ha b hb
      rw [Option.mem_def] at ha hb
      have hi_pos : 0 < i := by
        by_contra h0
        have : i = 0 := by omega
        subst this; simp at ha
      have ha_eq : a = l[i - 1] := by
        have hlt_t : (l.take i).length = i := List.length_take_of_le (by omega)
        rw [List.getLast?_eq_getElem?, hlt_t, List.getElem?_take_of_lt (by omega),
          List.getElem?_eq_getElem (by omega)] at ha
        exact (Option.some.inj ha).symm
      have hb_eq : b = l[j] := by
        rw [List.head?_drop, List.getElem?_eq_getElem hj] at hb
        exact (Option.some.inj hb).symm
      rw [ha_eq, hb_eq, ← hget]
      have hp := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
      simpa [show i - 1 + 1 = i by omega] using hp
    exact Nat.find_min hexP (hlen ▸ hlt') ⟨l', hh', hl', hch', rfl⟩
  cases l with
  | nil => simp at hh
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst a
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      exact (hne hl.symm).elim
    | cons z tail =>
      cases hch with
      | cons_cons hyz htail_ch =>
        cases tail with
        | nil =>
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
          subst hl
          exact hyz
        | cons w ws =>
          exfalso
          have hynot : y ∉ z :: w :: ws := (List.nodup_cons.mp hnd).1
          have hz_ne_y : y ≠ z := fun h => hynot (by simp [h])
          have hznot : z ∉ w :: ws := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
          have hx_in_tail : x ∈ w :: ws := by
            have hmem : (w :: ws).getLast? = some x := by simpa using hl
            exact List.mem_of_getLast? hmem
          have hx_ne_z : x ≠ z := fun h => hznot (h ▸ hx_in_tail)
          have hreach_avoid :
              Relation.ReflTransGen (fun u v => Q.Adj u v ∧ u ≠ y ∧ v ≠ y) z x := by
            have hlast : (z :: w :: ws).getLast? = some x := by simpa using hl
            suffices ∀ (q : List W) (s : W),
                q.head? = some s → q.getLast? = some x → q.IsChain Q.Adj → y ∉ q →
                Relation.ReflTransGen (fun u v => Q.Adj u v ∧ u ≠ y ∧ v ≠ y) s x from
              this (z :: w :: ws) z rfl hlast htail_ch hynot
            intro q
            induction q with
            | nil => intro _ h; simp at h
            | cons u us ihq =>
              intro s hs hlast hcq hnot
              simp only [List.head?_cons, Option.some.injEq] at hs
              subst hs
              cases us with
              | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hlast
                subst hlast
                exact Relation.ReflTransGen.refl
              | cons v vs =>
                cases hcq with
                | cons_cons huv hrest =>
                  have hu : u ≠ y := fun h => hnot (by simp [h])
                  have hv : v ≠ y := fun h => hnot (by simp [h])
                  have hnot' : y ∉ v :: vs := fun h => hnot (List.mem_cons_of_mem _ h)
                  exact Relation.ReflTransGen.head ⟨huv, hu, hv⟩
                    (ihq v rfl (by simpa using hlast) hrest hnot')
          exact hnolc x y z hne hz_ne_y hx_ne_z hxy hyz hreach_avoid

/-- If `Q` is strongly connected, loopless, and satisfies `NoLongCycle Q`, then
`underlyingGraph Q` is a tree. -/
theorem isTree_underlyingGraph_of_noLongCycle {W : Type*} [Nonempty W]
    {Q : Digraph W} (hloop : IsLoopless Q) (hsc : IsStronglyConnected Q)
    (hnolc : NoLongCycle Q) : (underlyingGraph Q).IsTree := by
  have hsymm : ∀ {x y : W}, Q.Adj x y → Q.Adj y x := fun h => symm_of_noLongCycle hloop hsc hnolc h
  have hadj_iff : ∀ x y : W, (underlyingGraph Q).Adj x y ↔ Q.Adj x y := by
    intro x y
    rw [underlyingGraph_adj]
    exact ⟨fun ⟨_, h⟩ => h.elim id hsymm,
      fun h => ⟨fun heq => (isLoopless_iff.mp hloop) x (heq ▸ h), Or.inl h⟩⟩
  refine ⟨hsc.connected_underlyingGraph, ?_⟩
  intro a p hp
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  cases p with
  | nil => simp at hlen3
  | @cons _ b _ hab p1 =>
    cases p1 with
    | nil => simp at hlen3
    | @cons _ c _ hbc q =>
      have hnd_tail : (b :: c :: q.support.tail).Nodup := by
        simpa [SimpleGraph.Walk.support_cons] using hp.support_nodup
      have hne_bc : b ≠ c := fun h => (List.nodup_cons.mp hnd_tail).1 (by simp [h])
      have hne_ab : a ≠ b := hab.ne
      have ha_in_q : a ∈ q.support := q.end_mem_support
      have hq_not_nil : q.length ≠ 0 := by simp at hlen3; omega
      have hne_ac : a ≠ c := by
        intro hEq
        subst hEq
        cases q with
        | nil => simp at hq_not_nil
        | cons _ _ =>
          -- Then `a = c` is also at the end of `q`, contradicting `b :: a :: q.support.tail` nodup.
          have ha_in_tail : a ∈ (SimpleGraph.Walk.cons ‹_› ‹_›).support.tail := by
            rw [SimpleGraph.Walk.support_cons, List.tail_cons]
            exact SimpleGraph.Walk.end_mem_support _
          exact (List.nodup_cons.mp (List.nodup_cons.mp hnd_tail).2).1 ha_in_tail
      have hb_not_q : b ∉ q.support := by
        have hq_supp : q.support = c :: q.support.tail := by
          cases q <;> simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
        rw [hq_supp]
        exact (List.nodup_cons.mp hnd_tail).1
      have hreach : Relation.ReflTransGen (fun x y => Q.Adj x y ∧ x ≠ b ∧ y ≠ b) c a := by
        have hwalk : ∀ {x y : W} (w : (underlyingGraph Q).Walk x y), b ∉ w.support →
            Relation.ReflTransGen (fun u v => Q.Adj u v ∧ u ≠ b ∧ v ≠ b) x y := by
          intro x y w
          induction w with
          | nil => intro _; exact Relation.ReflTransGen.refl
          | @cons u v z huv w' ih =>
            intro hnot
            have hu : u ≠ b := fun h => hnot (by simp [h])
            have hv : v ≠ b := fun h =>
              hnot (List.mem_cons_of_mem _ (h ▸ w'.start_mem_support))
            have hnot' : b ∉ w'.support := fun h => hnot (List.mem_cons_of_mem _ h)
            exact Relation.ReflTransGen.head ⟨(hadj_iff u v).mp huv, hu, hv⟩ (ih hnot')
        exact hwalk q hb_not_q
      exact hnolc a b c hne_ab hne_bc hne_ac ((hadj_iff a b).mp hab) ((hadj_iff b c).mp hbc) hreach

/-- For a strongly connected loopless finite digraph `Q` with `NoLongCycle Q`,
`arcCount Q = 2 * (|W| - 1)`. -/
theorem arcCount_eq_two_mul_card_sub_one_of_noLongCycle {W : Type*} [Fintype W] [Nonempty W]
    {Q : Digraph W} (hloop : IsLoopless Q) (hsc : IsStronglyConnected Q)
    (hnolc : NoLongCycle Q) :
    arcCount Q = 2 * (Fintype.card W - 1) := by
  classical
  have htree := isTree_underlyingGraph_of_noLongCycle hloop hsc hnolc
  have hsymm : ∀ {x y : W}, Q.Adj x y → Q.Adj y x := fun h => symm_of_noLongCycle hloop hsc hnolc h
  have hadj_iff : ∀ x y : W, (underlyingGraph Q).Adj x y ↔ Q.Adj x y := by
    intro x y
    rw [underlyingGraph_adj]
    exact ⟨fun ⟨_, h⟩ => h.elim id hsymm,
      fun h => ⟨fun heq => (isLoopless_iff.mp hloop) x (heq ▸ h), Or.inl h⟩⟩
  have hU_edges : (underlyingGraph Q).edgeFinset.card + 1 = Fintype.card W := htree.card_edgeFinset
  have hsum_deg := (underlyingGraph Q).sum_degrees_eq_twice_card_edges
  have harc_eq : arcCount Q = ∑ v : W, (underlyingGraph Q).degree v := by
    rw [arcCount_eq_card_filter]
    simp_rw [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (underlyingGraph Q).neighborFinset v = Finset.univ.filter fun w => Q.Adj v w := by
      ext w
      simp [SimpleGraph.mem_neighborFinset, hadj_iff]
    rw [hnb]
    simp_rw [Finset.card_filter]
  omega

/-- **Tree-of-2-cycles lower bound**: If `G` is strongly connected and `H ≤ G` has no directed
cycle of length `≥ 3` in its SCC quotient `quotDigraph G H`, then every strongly connected
spanning subgraph `H* ≤ G` has at least `2 * (sccCount H - 1)` arcs. -/
theorem two_mul_sccCount_sub_one_le_arcCount_of_noLongCycle [Fintype V] [Nonempty V]
    {G H Hstar : Digraph V} (hG : IsStronglyConnected G)
    (hnolc : NoLongCycle (quotDigraph G H))
    (hstar_le : Hstar ≤ G) (hstar_sc : IsStronglyConnected Hstar) :
    2 * (sccCount H - 1) ≤ arcCount Hstar := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have : Nonempty (Quotient (sameSCCSetoid H)) := ⟨Quotient.mk _ v₀⟩
  let Q := quotDigraph G H
  have hQloop : IsLoopless Q := quotDigraph_isLoopless G H
  have hQsc : IsStronglyConnected Q := quotDigraph_isStronglyConnected hG
  have hQtree : (underlyingGraph Q).IsTree :=
    isTree_underlyingGraph_of_noLongCycle hQloop hQsc hnolc
  have hQarc : arcCount Q = 2 * (sccCount H - 1) := by
    simpa [sccCount] using arcCount_eq_two_mul_card_sub_one_of_noLongCycle hQloop hQsc hnolc
  rw [← hQarc, arcCount_eq_card_filter, arcCount_eq_card_filter]
  let proj : V × V → Quotient (sameSCCSetoid H) × Quotient (sameSCCSetoid H) :=
    fun p => (Quotient.mk (sameSCCSetoid H) p.1, Quotient.mk (sameSCCSetoid H) p.2)
  refine Finset.card_le_card_of_surjOn proj ?_
  intro q hq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  rcases q with ⟨X, Y⟩
  have hXY_adj : (underlyingGraph Q).Adj X Y := by
    rw [underlyingGraph_adj]
    exact ⟨hq.1, Or.inl hq⟩
  have hbridge : (underlyingGraph Q).IsBridge s(X, Y) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hQtree.isAcyclic hXY_adj
  have hnot_reach : ¬((underlyingGraph Q).deleteEdges {s(X, Y)}).Reachable X Y :=
    SimpleGraph.isBridge_iff.mp hbridge
  let U' := (underlyingGraph Q).deleteEdges {s(X, Y)}
  let S : Set V := {v : V | U'.Reachable X (Quotient.mk (sameSCCSetoid H) v)}
  obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep X
  obtain ⟨y₀, hy₀⟩ := Quotient.exists_rep Y
  have hx₀S : x₀ ∈ S := by simp [S, hx₀]
  have hy₀nS : y₀ ∉ S := fun h => hnot_reach (by simpa [S, hy₀] using h)
  -- Walk in `Hstar` from `x₀ ∈ S` to `y₀ ∉ S` must cross from `S` to `Sᶜ`.
  have hcross : ∀ {a b : V}, Relation.ReflTransGen Hstar.Adj a b → a ∈ S → b ∉ S →
      ∃ u w : V, Hstar.Adj u w ∧ u ∈ S ∧ w ∉ S := by
    intro a b h
    induction h with
    | refl => intro ha hb; exact (hb ha).elim
    | @tail c d _ hcd ih =>
      intro ha hd
      by_cases hc : c ∈ S
      · exact ⟨c, d, hcd, hc, hd⟩
      · exact ih ha hc
  obtain ⟨u, w, huw, huS, hwnS⟩ := hcross (hstar_sc.reachable x₀ y₀) hx₀S hy₀nS
  let Uu := Quotient.mk (sameSCCSetoid H) u
  let Uw := Quotient.mk (sameSCCSetoid H) w
  have hne_uw : Uu ≠ Uw := fun hEq => hwnS (by simpa [S, Uu, Uw, hEq] using huS)
  have hQ_uw : Q.Adj Uu Uw := ⟨hne_uw, u, w, rfl, rfl, hstar_le huw⟩
  have hU_uw : (underlyingGraph Q).Adj Uu Uw :=
    underlyingGraph_adj.mpr ⟨hne_uw, Or.inl hQ_uw⟩
  have hsym_eq : s(Uu, Uw) = s(X, Y) := by
    by_contra hne_e
    have hU'_uw : U'.Adj Uu Uw := by
      simp only [U', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨hU_uw, hne_e⟩
    exact hwnS (huS.trans hU'_uw.reachable)
  have hpair_eq : (Uu, Uw) = (X, Y) := by
    rcases Sym2.eq_iff.mp hsym_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have : U'.Reachable X Y := h1 ▸ huS
      exact hnot_reach this
  exact ⟨(u, w), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩), hpair_eq⟩

/-- Corollary: `2 * (sccCount H - 1) ≤ optSCSS G` whenever `quotDigraph G H` has `NoLongCycle`. -/
theorem two_mul_sccCount_sub_one_le_optSCSS [Fintype V] [Nonempty V] {G H : Digraph V}
    (hG : IsStronglyConnected G) (hnolc : NoLongCycle (quotDigraph G H)) :
    2 * (sccCount H - 1) ≤ optSCSS G := by
  obtain ⟨Hstar, hle, hsc, hcard⟩ := exists_optSCSS hG
  rw [← hcard]
  exact two_mul_sccCount_sub_one_le_arcCount_of_noLongCycle hG hnolc hle hsc

/-- **7/4-approximation arithmetic for 3-cycle contraction**: Combining the potential bound
`2 * arcCount H₁ + 3 * sccCount H₁ ≤ 3 * n`, the completion bound
`arcCount H₂ ≤ arcCount H₁ + 2 * (sccCount H₁ - 1)`, and the tree lower bound
`2 * (sccCount H₁ - 1) ≤ optSCSS G` yields `4 * arcCount H₂ ≤ 7 * optSCSS G`. -/
theorem seven_quarter_scss_bound [Fintype V] {G H₁ H₂ : Digraph V}
    (hG : IsStronglyConnected G)
    (hpot : 2 * arcCount H₁ + 3 * sccCount H₁ ≤ 3 * Fintype.card V)
    (hfinish : arcCount H₂ ≤ arcCount H₁ + 2 * (sccCount H₁ - 1))
    (hnolc : NoLongCycle (quotDigraph G H₁)) :
    4 * arcCount H₂ ≤ 7 * optSCSS G := by
  by_cases h2 : 2 ≤ Fintype.card V
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hk1 : 1 ≤ sccCount H₁ := one_le_sccCount H₁
    have hlow1 : Fintype.card V ≤ optSCSS G := card_le_optSCSS h2 hG
    have hlow2 : 2 * (sccCount H₁ - 1) ≤ optSCSS G :=
      two_mul_sccCount_sub_one_le_optSCSS hG hnolc
    omega
  · by_cases h0 : Fintype.card V = 0
    · have : sccCount H₁ = 0 := by
        classical
        unfold sccCount
        have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
        have : IsEmpty (Quotient (sameSCCSetoid H₁)) :=
          ⟨fun q => Quotient.inductionOn q isEmptyElim⟩
        exact Fintype.card_eq_zero
      omega
    · have h1 : Fintype.card V = 1 := by omega
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have hk1 : 1 ≤ sccCount H₁ := one_le_sccCount H₁
      omega

end CycleContraction

/-! ### 4. Section 3 Open Problem (`main.tex:304`) -/

section OpenProblem

/-- A digraph `G` is *minimal strongly biconnected* if it is strongly biconnected and no proper
spanning subgraph of `G` is strongly biconnected (`main.tex:304`). -/
def IsMinimalStronglyBiconnected {V : Type*} (G : Digraph V) : Prop :=
  IsStronglyBiconnected G ∧
    ∀ H : Digraph V, H ≤ G → IsStronglyBiconnected H → H = G

/-- **Section 3 Open Problem (`main.tex:304`)**: Whether every minimal strongly biconnected
loopless directed graph on `n` vertices has at most `2 * n` arcs. -/
def minimalSBSSAtMostTwoN : Prop :=
  ∀ (n : ℕ) (G : Digraph (Fin n)),
    IsLoopless G → IsMinimalStronglyBiconnected G → arcCount G ≤ 2 * n

/-- Positive witness for `IsMinimalStronglyBiconnected` and the `≤ 2n` bound on a directed
3-cycle (`n = 3`, `arcCount = 3 ≤ 6`). -/
theorem k3Cycle_isMinimalStronglyBiconnected :
    ∃ G : Digraph (Fin 3),
      IsLoopless G ∧ IsMinimalStronglyBiconnected G ∧ arcCount G = 3 ∧ arcCount G ≤ 2 * 3 := by
  let G : Digraph (Fin 3) := ⟨fun a b => (a.val + 1) % 3 = b.val⟩
  have hloop : IsLoopless G := by
    rw [isLoopless_iff]
    intro v hv
    fin_cases v <;> revert hv <;> decide
  have hsc : IsStronglyConnected G := by
    rw [isStronglyConnected_iff]
    intro u v
    fin_cases u <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by decide)
    · exact Relation.ReflTransGen.head (b := (1 : Fin 3)) (by decide)
        (Relation.ReflTransGen.single (by decide))
    · exact Relation.ReflTransGen.head (b := (2 : Fin 3)) (by decide)
        (Relation.ReflTransGen.single (by decide))
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by decide)
    · exact Relation.ReflTransGen.single (by decide)
    · exact Relation.ReflTransGen.head (b := (0 : Fin 3)) (by decide)
        (Relation.ReflTransGen.single (by decide))
    · exact Relation.ReflTransGen.refl
  have hbic : IsBiconnected (underlyingGraph G) := by
    rw [isBiconnected_iff]
    refine ⟨hsc.connected_underlyingGraph, fun c hc => ?_⟩
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hc
    obtain ⟨u, w, huc, hwc, -, hall⟩ := hc
    by_cases huw : u = w
    · subst huw
      have hmem := hall .nil
      simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
      exact huc hmem.symm
    · have hadj : (underlyingGraph G).Adj u w := by
        rw [underlyingGraph_adj]
        fin_cases c <;> fin_cases u <;> fin_cases w <;>
          first | exact (huc rfl).elim | exact (hwc rfl).elim | exact (huw rfl).elim | decide
      have hmem := hall (.cons hadj .nil)
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact huc rfl
      · exact hwc rfl
  have hGsb : IsStronglyBiconnected G := isStronglyBiconnected_iff.mpr ⟨hsc, hbic⟩
  have hGcard : arcCount G = 3 := by
    rw [arcCount_eq_card_filter]
    decide
  have hmin : IsMinimalStronglyBiconnected G := by
    refine ⟨hGsb, fun H hle hHsb => ?_⟩
    have hHge : 3 ≤ arcCount H :=
      card_le_arcCount_of_isStronglyConnected (by decide) hHsb.isStronglyConnected
    have hHle : arcCount H ≤ 3 := (arcCount_mono hle).trans hGcard.le
    classical
    rw [arcCount_eq_card_filter] at hHge hHle hGcard
    have hsub : (Finset.univ.filter fun p : Fin 3 × Fin 3 => H.Adj p.1 p.2) ⊆
        (Finset.univ.filter fun p : Fin 3 × Fin 3 => G.Adj p.1 p.2) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hle hp
    have hset_eq := Finset.eq_of_subset_of_card_le hsub (by omega)
    ext u v
    have := Finset.ext_iff.mp hset_eq (u, v)
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
  exact ⟨G, hloop, hmin, hGcard, by omega⟩

end OpenProblem

end Papers.arxiv_2207_04321
