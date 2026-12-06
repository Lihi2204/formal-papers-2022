/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec,
   "A graph related to the sum of element orders of a finite group", arXiv:2203.00071 (v1),
   https://arxiv.org/abs/2203.00071. Original paper copyright (c) 2021-2022 Mihai-Silviu Lazorec,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.ElementOrderSum.Divisibility
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.NatDivisors

import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# The $\psi$-Divisibility Graph of a Finite Group: Core Definitions, Completeness, and Degrees

This module formalizes the core definitions and initial structural results (Section 1, Lemma 2.1,
Proposition 2.2, Proposition 2.3, and the arithmetic conditions `(P₁)`, `(P₂)`, `(P₃)`) of
Mihai-Silviu Lazorec, *"A graph related to the sum of element orders of a finite group"*
(`arXiv:2203.00071v1`).

For a finite group $G$, the $\psi$-divisibility graph $\psi_G$
(`Papers.arxiv_2203_00071.psiDivisibilityGraph`)
is the simple undirected graph on the non-trivial subgroups $V(\psi_G) = L(G) \setminus \{\{1\}\}$
(`Papers.arxiv_2203_00071.PsiVertex`), where distinct subgroups $H, K$ are adjacent if and only
if $H \subset K$ and $\psi(H) \mid \psi(K)$, or $K \subset H$ and $\psi(K) \mid \psi(H)$.

## Main declarations

- `Papers.arxiv_2203_00071.PsiVertex`, `Papers.arxiv_2203_00071.psiDivisibilityGraph`,
  `Papers.arxiv_2203_00071.psiDivisibilityGraph_adj`: vertex type $L(G) \setminus \{\bot\}$ and
  simple graph $\psi_G$, with `@[simp]` adjacency characterization and invariance under group
  isomorphism (`Papers.arxiv_2203_00071.psiDivisibilityGraphIso`).
- `Papers.arxiv_2203_00071.NontrivialDivisor`,
  `Papers.arxiv_2203_00071.cyclicDivisorPsiGraph`,
  `Papers.arxiv_2203_00071.cyclicPsiDivisibilityGraphIso`: canonical graph isomorphism between
  $\psi_G$ for a finite cyclic group $G$ of order $n$ and the divisor $\psi$-divisibility graph on
  $\{d \in \mathbb{N} \mid d \mid n \land 1 < d\}$.
- `Papers.arxiv_2203_00071.forall_subgroup_isPsiDivisible_iff`,
  `Papers.arxiv_2203_00071.elementOrderSum_prod_eq_mul_iff`,
  `Papers.arxiv_2203_00071.cyclicElementOrderSum_prime_pow_eq`,
  `Papers.arxiv_2203_00071.cast_cyclicElementOrderSum_prime_pow_eq`,
  `Papers.arxiv_2203_00071.cyclicElementOrderSum_prime_pow_dvd_iff`,
  `Papers.arxiv_2203_00071.coprime_cyclicElementOrderSum_small_prime_pow`: Theorem 1.1 and
  Lemma 2.1(i)–(iv).
- `Papers.arxiv_2203_00071.psiDivisibilityGraph_eq_top_iff`,
  `Papers.arxiv_2203_00071.psiDivisibilityGraph_eq_top_iff_isCyclic_and_prime`:
  Proposition 2.2 ($\psi_G$ is complete for a nontrivial finite group $G$ iff $G$ is cyclic of
  prime order).
- `Papers.arxiv_2203_00071.degree_primePow_cyclic`,
  `Papers.arxiv_2203_00071.natCard_neighborSet_primePow_cyclic`,
  `Papers.arxiv_2203_00071.cast_degree_primePow_cyclic`,
  `Papers.arxiv_2203_00071.degree_sylow_cyclic`,
  `Papers.arxiv_2203_00071.natCard_neighborSet_sylow_cyclic`,
  `Papers.arxiv_2203_00071.cast_degree_sylow_cyclic`: Proposition 2.3(i)–(ii) (exact vertex
  degrees in $\psi_{C_{p^\alpha}}$ and of Sylow subgroups in $\psi_{C_n}$ when $|\pi(G)| \ge 2$,
  in `ℕ`, `Nat.card`, and `ℤ`/`ℚ`-floor forms).
- `Papers.arxiv_2203_00071.HoldsP1`, `Papers.arxiv_2203_00071.HoldsP2`,
  `Papers.arxiv_2203_00071.HoldsP3`: divisibility relation families $(P_1)$, $(P_2)$, $(P_3)$ for
  primes $p, q$, plus concrete computational witness checks $(2, 5)$, $(3, 7)$, $(151, 33469)$,
  $(2, 7)$, and $(7, 2)$.

## Source correspondence

- `main.tex` (`arXiv:2203.00071v1`):
  - Section 1, p. 2, lines 84–88: Theorem 1.1
    (`Papers.arxiv_2203_00071.forall_subgroup_isPsiDivisible_iff`) and definition of $\psi_G$
    (`Papers.arxiv_2203_00071.PsiVertex`, `Papers.arxiv_2203_00071.psiDivisibilityGraph`).
  - Section 2, Lemma 2.1, lines 94–100:
    `Papers.arxiv_2203_00071.elementOrderSum_prod_eq_mul_iff`,
    `Papers.arxiv_2203_00071.cyclicElementOrderSum_prime_pow_eq`,
    `Papers.arxiv_2203_00071.cast_cyclicElementOrderSum_prime_pow_eq`,
    `Papers.arxiv_2203_00071.cyclicElementOrderSum_prime_pow_dvd_iff`,
    `Papers.arxiv_2203_00071.coprime_cyclicElementOrderSum_small_prime_pow`.
  - Section 2, Proposition 2.2, line 114:
    `Papers.arxiv_2203_00071.psiDivisibilityGraph_eq_top_iff`,
    `Papers.arxiv_2203_00071.psiDivisibilityGraph_eq_top_iff_isCyclic_and_prime`.
  - Section 2, Proposition 2.3, lines 123–128:
    `Papers.arxiv_2203_00071.degree_primePow_cyclic`,
    `Papers.arxiv_2203_00071.natCard_neighborSet_primePow_cyclic`,
    `Papers.arxiv_2203_00071.cast_degree_primePow_cyclic`,
    `Papers.arxiv_2203_00071.degree_sylow_cyclic`,
    `Papers.arxiv_2203_00071.natCard_neighborSet_sylow_cyclic`,
    `Papers.arxiv_2203_00071.cast_degree_sylow_cyclic`.
  - Section 2, conditions $(P_1)$–$(P_3)$, lines 141–162:
    `Papers.arxiv_2203_00071.HoldsP1`, `Papers.arxiv_2203_00071.HoldsP2`,
    `Papers.arxiv_2203_00071.HoldsP3`,
    `Papers.arxiv_2203_00071.holdsP1_two_five_and_not_holdsP1_three_seven`,
    `Papers.arxiv_2203_00071.holdsP1_151_33469`,
    `Papers.arxiv_2203_00071.holdsP2_and_holdsP3_two_seven`,
    `Papers.arxiv_2203_00071.holdsP3_seven_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_00071

/-! ### 1. Vertex Set $V(\psi_G) = L(G) \setminus \{\{1\}\}$ and $\psi$-Divisibility Graph -/

section GraphDefinition

/-- The vertex type $V(\psi_G) = L(G) \setminus \{\bot\}$ of non-trivial subgroups of $G$. -/
abbrev PsiVertex (G : Type*) [Group G] : Type _ :=
  {H : Subgroup G // H ≠ ⊥}

/-- For any finite group $G$, the vertex type $V(\psi_G)$ of nontrivial subgroups is finite. -/
instance instFinitePsiVertex (G : Type*) [Group G] [Finite G] : Finite (PsiVertex G) :=
  Subtype.finite

/-- A group $G$ is nontrivial if and only if $V(\psi_G)$ is nonempty. -/
theorem nonempty_psiVertex_iff (G : Type*) [Group G] :
    Nonempty (PsiVertex G) ↔ Nontrivial G := by
  refine ⟨fun ⟨⟨H, hH⟩⟩ ↦ ?_, fun hG ↦ ⟨⟨⊤, top_ne_bot⟩⟩⟩
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact hH (Subsingleton.elim H ⊥)

/-- For any nontrivial group $G$, the vertex type $V(\psi_G)$ is nonempty. -/
instance instNonemptyPsiVertex (G : Type*) [Group G] [Nontrivial G] : Nonempty (PsiVertex G) :=
  (nonempty_psiVertex_iff G).mpr inferInstance

/-- The top vertex $G$ in $V(\psi_G)$ for a nontrivial group $G$. -/
@[expose] def topPsiVertex (G : Type*) [Group G] [Nontrivial G] : PsiVertex G :=
  ⟨⊤, top_ne_bot⟩

@[simp]
lemma coe_topPsiVertex (G : Type*) [Group G] [Nontrivial G] :
    (topPsiVertex G : Subgroup G) = ⊤ := by rfl

/-- Every vertex $v \in V(\psi_G)$ of a finite group $G$ has cardinality $|v| \ge 2$. -/
theorem two_le_card_psiVertex {G : Type*} [Group G] [Finite G] (v : PsiVertex G) :
    2 ≤ Nat.card v.1 := by
  have hpos : 0 < Nat.card v.1 := Nat.card_pos
  have hne1 : Nat.card v.1 ≠ 1 := fun h1 ↦ v.2 ((Subgroup.eq_bot_iff_card v.1).mpr h1)
  omega

/-- The $\psi$-divisibility graph $\psi_G$ of a group $G$: vertices are non-trivial subgroups
$H \ne \bot$, and distinct vertices $H, K$ are adjacent iff $H < K$ and $\psi(H) \mid \psi(K)$ or
$K < H$ and $\psi(K) \mid \psi(H)$. -/
@[expose] def psiDivisibilityGraph (G : Type*) [Group G] : SimpleGraph (PsiVertex G) where
  Adj u v :=
    (u.1 < v.1 ∧ Monoid.elementOrderSum u.1 ∣ Monoid.elementOrderSum v.1) ∨
      (v.1 < u.1 ∧ Monoid.elementOrderSum v.1 ∣ Monoid.elementOrderSum u.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.1.ne rfl) (fun h2 ↦ h2.1.ne rfl)⟩

/-- Definitional formula for `psiDivisibilityGraph`. -/
lemma psiDivisibilityGraph_def (G : Type*) [Group G] :
    psiDivisibilityGraph G =
      { Adj := fun u v ↦
          (u.1 < v.1 ∧ Monoid.elementOrderSum u.1 ∣ Monoid.elementOrderSum v.1) ∨
            (v.1 < u.1 ∧ Monoid.elementOrderSum v.1 ∣ Monoid.elementOrderSum u.1)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.1.ne rfl) (fun h2 ↦ h2.1.ne rfl)⟩ } := by rfl

/-- Unfolding characterization of adjacency in $\psi_G$. -/
@[simp, grind =]
theorem psiDivisibilityGraph_adj {G : Type*} [Group G] (u v : PsiVertex G) :
    (psiDivisibilityGraph G).Adj u v ↔
      (u.1 < v.1 ∧ Monoid.elementOrderSum u.1 ∣ Monoid.elementOrderSum v.1) ∨
        (v.1 < u.1 ∧ Monoid.elementOrderSum v.1 ∣ Monoid.elementOrderSum u.1) := by rfl

/-- If $u < v$ as subgroups of $G$, adjacency between $u$ and $v$ in $\psi_G$ reduces to
$\psi(u) \mid \psi(v)$. -/
theorem psiDivisibilityGraph_adj_of_lt {G : Type*} [Group G] {u v : PsiVertex G}
    (hlt : u.1 < v.1) :
    (psiDivisibilityGraph G).Adj u v ↔
      Monoid.elementOrderSum u.1 ∣ Monoid.elementOrderSum v.1 := by
  rw [psiDivisibilityGraph_adj]
  exact ⟨fun h ↦ h.elim And.right fun h2 ↦ absurd (hlt.trans h2.1) (lt_irrefl _),
    fun hd ↦ Or.inl ⟨hlt, hd⟩⟩

/-- Group isomorphisms induce graph isomorphisms between $\psi$-divisibility graphs. -/
def psiDivisibilityGraphIso {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    psiDivisibilityGraph G ≃g psiDivisibilityGraph H where
  toFun u := ⟨u.1.map e.toMonoidHom, fun hb ↦ u.2 (by
    ext x
    constructor
    · intro hx
      have hxm : e x ∈ u.1.map e.toMonoidHom := ⟨x, hx, rfl⟩
      rw [hb] at hxm
      exact e.injective (hxm.trans e.map_one.symm)
    · intro hx
      exact hx ▸ u.1.one_mem)⟩
  invFun v := ⟨v.1.map e.symm.toMonoidHom, fun hb ↦ v.2 (by
    ext y
    constructor
    · intro hy
      have hym : e.symm y ∈ v.1.map e.symm.toMonoidHom := ⟨y, hy, rfl⟩
      rw [hb] at hym
      exact e.symm.injective (hym.trans e.symm.map_one.symm)
    · intro hy
      exact hy ▸ v.1.one_mem)⟩
  left_inv u := by
    ext x
    simp [Subgroup.mem_map]
  right_inv v := by
    ext y
    simp [Subgroup.mem_map]
  map_rel_iff' {u v} := by
    have hlt_iff : ∀ a b : Subgroup G,
        a.map e.toMonoidHom < b.map e.toMonoidHom ↔ a < b := fun a b ↦ by
      have hle : ∀ x y : Subgroup G,
          x.map e.toMonoidHom ≤ y.map e.toMonoidHom ↔ x ≤ y := fun x y ↦
        ⟨fun h g hg ↦ by
          obtain ⟨g', hg', heq⟩ := h ⟨g, hg, rfl⟩
          exact e.injective heq ▸ hg',
          Subgroup.map_mono⟩
      simp only [lt_iff_le_not_ge, hle]
    have hpsi : ∀ a : Subgroup G,
        Monoid.elementOrderSum (a.map e.toMonoidHom) = Monoid.elementOrderSum a := fun a ↦
      (Monoid.elementOrderSum_congr (e.subgroupMap a)).symm
    change ((u.1.map e.toMonoidHom < v.1.map e.toMonoidHom ∧
        Monoid.elementOrderSum (u.1.map e.toMonoidHom) ∣
          Monoid.elementOrderSum (v.1.map e.toMonoidHom)) ∨
        (v.1.map e.toMonoidHom < u.1.map e.toMonoidHom ∧
          Monoid.elementOrderSum (v.1.map e.toMonoidHom) ∣
            Monoid.elementOrderSum (u.1.map e.toMonoidHom))) ↔
      (psiDivisibilityGraph G).Adj u v
    simp only [hlt_iff, hpsi, psiDivisibilityGraph_adj]

@[simp]
lemma psiDivisibilityGraphIso_apply_coe {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (u : PsiVertex G) :
    ((psiDivisibilityGraphIso e u : PsiVertex H) : Subgroup H) = u.1.map e.toMonoidHom := by rfl

end GraphDefinition

/-! ### 2. Element-Order Sum Divisibility Foundations -/

section FoundationalResults

/-- All subgroups of a finite group $G$ are $\psi$-divisible if and only if $G$ is cyclic of
squarefree order. -/
theorem forall_subgroup_isPsiDivisible_iff (G : Type*) [Group G] [Finite G] :
    (∀ H : Subgroup G, Group.IsPsiDivisible H) ↔ IsCyclic G ∧ Squarefree (Nat.card G) :=
  Group.forall_subgroup_isPsiDivisible_iff G

/-- For finite groups $G_1, G_2$, $\psi(G_1 \times G_2) = \psi(G_1)\psi(G_2)$ if and only if
$\gcd(|G_1|, |G_2|) = 1$. -/
theorem elementOrderSum_prod_eq_mul_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁]
    [Finite G₂] :
    Monoid.elementOrderSum (G₁ × G₂) =
        Monoid.elementOrderSum G₁ * Monoid.elementOrderSum G₂ ↔
      (Nat.card G₁).Coprime (Nat.card G₂) :=
  Monoid.elementOrderSum_prod_eq_mul_iff

/-- For a prime $p$ and $a \in \mathbb{N}$, $\psi(C_{p^a}) = (p^{2a + 1} + 1) / (p + 1)$. -/
theorem cyclicElementOrderSum_prime_pow_eq {p a : ℕ} (hp : p.Prime) :
    Nat.cyclicElementOrderSum (p ^ a) = (p ^ (2 * a + 1) + 1) / (p + 1) :=
  hp.cyclicElementOrderSum_pow a

/-- Rational-valued prime-power formula: for a prime $p$ and $a \in \mathbb{N}$,
$(\psi(C_{p^a}) : \mathbb{Q}) = (p^{2a + 1} + 1) / (p + 1)$. -/
theorem cast_cyclicElementOrderSum_prime_pow_eq {p a : ℕ} (hp : p.Prime) :
    (Nat.cyclicElementOrderSum (p ^ a) : ℚ) = ((p : ℚ) ^ (2 * a + 1) + 1) / ((p : ℚ) + 1) :=
  hp.cast_cyclicElementOrderSum_pow a

/-- For a prime $p$ and $a, b \in \mathbb{N}$,
$\psi(C_{p^a}) \mid \psi(C_{p^b}) \iff (2a + 1) \mid (2b + 1)$. -/
theorem cyclicElementOrderSum_prime_pow_dvd_iff {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    Nat.cyclicElementOrderSum (p ^ a) ∣ Nat.cyclicElementOrderSum (p ^ b) ↔
      2 * a + 1 ∣ 2 * b + 1 :=
  hp.cyclicElementOrderSum_pow_dvd_iff a b

/-- For every prime $p$, $\psi(C_p)$, $\psi(C_{p^2})$, and $\psi(C_{p^3})$ are pairwise coprime. -/
theorem coprime_cyclicElementOrderSum_small_prime_pow {p : ℕ} (hp : p.Prime) :
    (Nat.cyclicElementOrderSum p).Coprime (Nat.cyclicElementOrderSum (p ^ 2)) ∧
      (Nat.cyclicElementOrderSum p).Coprime (Nat.cyclicElementOrderSum (p ^ 3)) ∧
      (Nat.cyclicElementOrderSum (p ^ 2)).Coprime (Nat.cyclicElementOrderSum (p ^ 3)) :=
  ⟨hp.coprime_cyclicElementOrderSum_one_two,
    hp.coprime_cyclicElementOrderSum_one_three,
    hp.coprime_cyclicElementOrderSum_two_three⟩

end FoundationalResults

/-! ### 3. Canonical Divisor Model for Finite Cyclic Groups -/

section CyclicDivisorModel

/-- Nontrivial positive divisors $\{d \in \mathbb{N} \mid d \mid n \land 1 < d\}$ of $n$, indexing
the nontrivial subgroups $C_d$ of a finite cyclic group of order $n$. -/
abbrev NontrivialDivisor (n : ℕ) : Type :=
  {d : ℕ // d ∣ n ∧ 1 < d}

/-- Finite enumeration of the nontrivial positive divisors of a nonzero natural number $n$. -/
instance instFintypeNontrivialDivisor (n : ℕ) [NeZero n] : Fintype (NontrivialDivisor n) :=
  Fintype.subtype (n.divisors.filter (1 < ·)) fun d ↦ by
    simp [Nat.mem_divisors, NeZero.ne n, and_comm]

/-- The $\psi$-divisibility graph on nontrivial divisors of $n$: distinct $d, e$ are adjacent iff
($d \mid e$, $d < e$, and $\psi(d) \mid \psi(e)$) or symmetrically. -/
@[expose] def cyclicDivisorPsiGraph (n : ℕ) : SimpleGraph (NontrivialDivisor n) where
  Adj d e :=
    (d.1 ∣ e.1 ∧ d.1 < e.1 ∧
        Nat.cyclicElementOrderSum d.1 ∣ Nat.cyclicElementOrderSum e.1) ∨
      (e.1 ∣ d.1 ∧ e.1 < d.1 ∧
        Nat.cyclicElementOrderSum e.1 ∣ Nat.cyclicElementOrderSum d.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.2.1.ne rfl) (fun h2 ↦ h2.2.1.ne rfl)⟩

@[simp, grind =]
theorem cyclicDivisorPsiGraph_adj {n : ℕ} (d e : NontrivialDivisor n) :
    (cyclicDivisorPsiGraph n).Adj d e ↔
      (d.1 ∣ e.1 ∧ d.1 < e.1 ∧
          Nat.cyclicElementOrderSum d.1 ∣ Nat.cyclicElementOrderSum e.1) ∨
        (e.1 ∣ d.1 ∧ e.1 < d.1 ∧
          Nat.cyclicElementOrderSum e.1 ∣ Nat.cyclicElementOrderSum d.1) := by rfl

/-- If $d \mid e$ and $d < e$, adjacency in `cyclicDivisorPsiGraph n` reduces to
$\psi(d) \mid \psi(e)$. -/
theorem cyclicDivisorPsiGraph_adj_of_dvd_lt {n : ℕ} {d e : NontrivialDivisor n}
    (hdvd : d.1 ∣ e.1) (hlt : d.1 < e.1) :
    (cyclicDivisorPsiGraph n).Adj d e ↔
      Nat.cyclicElementOrderSum d.1 ∣ Nat.cyclicElementOrderSum e.1 := by
  rw [cyclicDivisorPsiGraph_adj]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2.2) fun h2 ↦ absurd (hlt.trans h2.2.1) (lt_irrefl _),
    fun hpsi ↦ Or.inl ⟨hdvd, hlt, hpsi⟩⟩

private lemma subgroup_le_iff_card_dvd_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (H K : Subgroup G) : H ≤ K ↔ Nat.card H ∣ Nat.card K := by
  refine ⟨fun hle ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · have hsub : Nat.card (H.subgroupOf K) ∣ Nat.card K := Subgroup.card_subgroup_dvd_card _
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at hsub
  · obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    have hH_dvd : Nat.card H ∣ orderOf g := hg ▸ Subgroup.card_subgroup_dvd_card H
    have hK_dvd : Nat.card K ∣ orderOf g := hg ▸ Subgroup.card_subgroup_dvd_card K
    let H' : Subgroup G := Subgroup.zpowers (g ^ (orderOf g / Nat.card H))
    let K' : Subgroup G := Subgroup.zpowers (g ^ (orderOf g / Nat.card K))
    have hH'_card : Nat.card H' = Nat.card H := by
      rw [Nat.card_zpowers, orderOf_pow_orderOf_div (orderOf_pos g).ne' hH_dvd]
    have hK'_card : Nat.card K' = Nat.card K := by
      rw [Nat.card_zpowers, orderOf_pow_orderOf_div (orderOf_pos g).ne' hK_dvd]
    have hHH' : H = H' := IsCyclic.subgroup_eq_iff_card_eq.mpr hH'_card.symm
    have hKK' : K = K' := IsCyclic.subgroup_eq_iff_card_eq.mpr hK'_card.symm
    rw [hHH', hKK', Subgroup.zpowers_le]
    obtain ⟨t, ht⟩ := hK_dvd
    have hdiv_K : orderOf g / Nat.card K = t := by
      rw [ht, Nat.mul_div_cancel_left t Nat.card_pos]
    have hdiv_H : orderOf g / Nat.card H = m * t := by
      have heq : orderOf g = Nat.card H * (m * t) := by
        calc orderOf g = Nat.card K * t := ht
          _ = (Nat.card H * m) * t := by rw [hm]
          _ = Nat.card H * (m * t) := by ring
      rw [heq, Nat.mul_div_cancel_left _ Nat.card_pos]
    rw [hdiv_H, mul_comm m t, pow_mul, ← hdiv_K]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) m

private lemma subgroup_lt_iff_card_dvd_and_lt_of_isCyclic {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (H K : Subgroup G) :
    H < K ↔ Nat.card H ∣ Nat.card K ∧ Nat.card H < Nat.card K := by
  rw [lt_iff_le_not_ge, subgroup_le_iff_card_dvd_of_isCyclic, subgroup_le_iff_card_dvd_of_isCyclic]
  refine ⟨fun ⟨hd1, hnd2⟩ ↦ ⟨hd1, ?_⟩, fun ⟨hd1, hlt⟩ ↦ ⟨hd1, fun hd2 ↦ ?_⟩⟩
  · have hle : Nat.card H ≤ Nat.card K := Nat.le_of_dvd Nat.card_pos hd1
    exact lt_of_le_of_ne hle fun heq ↦ hnd2 (heq ▸ dvd_rfl)
  · exact absurd (Nat.le_of_dvd Nat.card_pos hd2) (not_le_of_gt hlt)

/-- For any finite cyclic group $G$ of order $n$, $\psi_G$ is canonically isomorphic to
`cyclicDivisorPsiGraph n` via $H \mapsto |H|$. -/
@[expose]
noncomputable def cyclicPsiDivisibilityGraphIso {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {n : ℕ} (hn : Nat.card G = n) :
    psiDivisibilityGraph G ≃g cyclicDivisorPsiGraph n where
  toFun H := ⟨Nat.card H.1, hn ▸ Subgroup.card_subgroup_dvd_card H.1, two_le_card_psiVertex H⟩
  invFun d := by
    classical
    have hex : ∃ H : Subgroup G, Nat.card H = d.1 := by
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
      have hdg : d.1 ∣ orderOf g := (hg.trans hn) ▸ d.2.1
      refine ⟨Subgroup.zpowers (g ^ (orderOf g / d.1)), ?_⟩
      rw [Nat.card_zpowers, orderOf_pow_orderOf_div (orderOf_pos g).ne' hdg]
    refine ⟨Classical.choose hex, fun hbot ↦ ?_⟩
    have hc := Classical.choose_spec hex
    rw [hbot, Subgroup.card_bot] at hc
    exact absurd hc.symm d.2.2.ne'
  left_inv H := by
    ext1
    apply IsCyclic.subgroup_eq_iff_card_eq.mpr
    have hex : ∃ K : Subgroup G, Nat.card K = Nat.card H.1 := ⟨H.1, rfl⟩
    exact Classical.choose_spec hex
  right_inv d := by
    ext1
    have hex : ∃ H : Subgroup G, Nat.card H = d.1 := by
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
      have hdg : d.1 ∣ orderOf g := (hg.trans hn) ▸ d.2.1
      exact ⟨Subgroup.zpowers (g ^ (orderOf g / d.1)),
        (Nat.card_zpowers _).trans (orderOf_pow_orderOf_div (orderOf_pos g).ne' hdg)⟩
    exact Classical.choose_spec hex
  map_rel_iff' {H K} := by
    have hHC : IsCyclic H.1 := Subgroup.isCyclic H.1
    have hKC : IsCyclic K.1 := Subgroup.isCyclic K.1
    simp only [Equiv.coe_fn_mk, cyclicDivisorPsiGraph_adj, psiDivisibilityGraph_adj,
      subgroup_lt_iff_card_dvd_and_lt_of_isCyclic, IsCyclic.elementOrderSum_eq, and_assoc]

@[simp]
lemma cyclicPsiDivisibilityGraphIso_apply_coe {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {n : ℕ} (hn : Nat.card G = n) (H : PsiVertex G) :
    (cyclicPsiDivisibilityGraphIso hn H : ℕ) = Nat.card H.1 := by rfl

end CyclicDivisorModel

/-! ### 4. Completeness of $\psi_G$ -/

section Completeness

/-- For a nontrivial finite group $G$, the $\psi$-divisibility graph $\psi_G$ is complete if and
only if $|G|$ is prime. -/
theorem psiDivisibilityGraph_eq_top_iff (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    psiDivisibilityGraph G = ⊤ ↔ (Nat.card G).Prime := by
  refine ⟨fun htop ↦ ?_, fun hp ↦ ?_⟩
  · have hgt1 : 1 < Nat.card G := Finite.one_lt_card
    let p := (Nat.card G).minFac
    have hp : p.Prime := Nat.minFac_prime hgt1.ne'
    have hp_dvd : p ∣ Nat.card G := Nat.minFac_dvd _
    have : Fact p.Prime := ⟨hp⟩
    have hsq : Squarefree (Nat.card G) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro q hq hq2
      have : Fact q.Prime := ⟨hq⟩
      have hq2' : q ^ 2 ∣ Nat.card G := by rwa [sq]
      obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) q hq2'
      have hq1 : q ^ 1 ∣ Nat.card K := by
        rw [hK, pow_one]
        exact dvd_pow_self q (by decide)
      obtain ⟨H₀, hH₀⟩ := Sylow.exists_subgroup_card_pow_prime (G := K) q hq1
      let H : Subgroup G := H₀.map K.subtype
      have hH_le_K : H ≤ K := Subgroup.map_subtype_le H₀
      have hH_card : Nat.card H = q := by
        have hbij : Function.Bijective (fun x : H₀ ↦ (⟨x.1.1, x.1, x.2, rfl⟩ : H)) :=
          ⟨fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : H → G) h)),
            fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
        have hmap_card : Nat.card H = Nat.card H₀ :=
          (Nat.card_congr (Equiv.ofBijective _ hbij)).symm
        rw [hmap_card, hH₀, pow_one]
      have hH_ne_bot : H ≠ ⊥ := fun hb ↦ by
        rw [hb, Subgroup.card_bot] at hH_card
        exact hq.ne_one hH_card.symm
      have hK_ne_bot : K ≠ ⊥ := fun hb ↦ by
        rw [hb, Subgroup.card_bot] at hK
        have hq4 : 4 ≤ q ^ 2 := by have := hq.two_le; nlinarith
        omega
      have hHK_lt : H < K := lt_of_le_of_ne hH_le_K fun heq ↦ by
        rw [heq, hK] at hH_card
        have := hq.two_le
        nlinarith
      let uH : PsiVertex G := ⟨H, hH_ne_bot⟩
      let uK : PsiVertex G := ⟨K, hK_ne_bot⟩
      have hadj : (psiDivisibilityGraph G).Adj uH uK := by
        rw [htop, SimpleGraph.top_adj]
        exact fun heq ↦ hHK_lt.ne (congrArg Subtype.val heq)
      have hdvd_psi := (psiDivisibilityGraph_adj_of_lt hHK_lt).mp hadj
      have hH_cyc : IsCyclic H := isCyclic_of_prime_card hH_card
      rw [IsCyclic.elementOrderSum_eq H, hH_card] at hdvd_psi
      by_cases hK_cyc : IsCyclic K
      · rw [IsCyclic.elementOrderSum_eq K, hK] at hdvd_psi
        have hcop := hq.coprime_cyclicElementOrderSum_one_two
        have hd1 : Nat.cyclicElementOrderSum q ∣ 1 :=
          hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd_psi
        have hpsi_q_eq : Nat.cyclicElementOrderSum q = q ^ 2 - q + 1 := by
          have hm := hq.add_one_mul_cyclicElementOrderSum_pow 1
          rw [pow_one] at hm
          have hq_le : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
          have hpoly : (q + 1) * (q ^ 2 - q + 1) = q ^ (2 * 1 + 1) + 1 := by
            zify [hq_le]; ring
          exact mul_left_cancel₀ (by omega : q + 1 ≠ 0) (hm.trans hpoly.symm)
        have hpsi_q : 3 ≤ Nat.cyclicElementOrderSum q := by
          rw [hpsi_q_eq]
          have hq2_le : 2 ≤ q := hq.two_le
          have hq_le : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
          zify [hq_le]
          nlinarith
        have hle1 := Nat.le_of_dvd zero_lt_one hd1
        omega
      · have hord_K : ∀ x : K, x ≠ 1 → orderOf x = q := fun x hx1 ↦ by
          obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hq).mp (hK ▸ orderOf_dvd_natCard x)
          have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hjc with rfl | rfl | rfl
          · exact absurd (orderOf_eq_one_iff.mp (by simpa using hj)) hx1
          · simpa using hj
          · exfalso
            exact hK_cyc (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x, hj.trans hK.symm⟩)
        let _ := Fintype.ofFinite K
        have hpsi_K : Monoid.elementOrderSum K = 1 + (q ^ 2 - 1) * q := by
          classical
          rw [Monoid.elementOrderSum_eq_sum,
            ← Finset.add_sum_erase Finset.univ (fun x : K ↦ orderOf x) (Finset.mem_univ (1 : K)),
            orderOf_one]
          congr 1
          rw [Finset.sum_congr rfl fun x hx ↦ hord_K x (Finset.mem_erase.mp hx).1,
            Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, ← Nat.card_eq_fintype_card, hK]
        have hpsi_q_eq : Nat.cyclicElementOrderSum q = q ^ 2 - q + 1 := by
          have hm := hq.add_one_mul_cyclicElementOrderSum_pow 1
          rw [pow_one] at hm
          have hq_le : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
          have hpoly : (q + 1) * (q ^ 2 - q + 1) = q ^ (2 * 1 + 1) + 1 := by
            zify [hq_le]; ring
          exact mul_left_cancel₀ (by omega : q + 1 ≠ 0) (hm.trans hpoly.symm)
        rw [hpsi_q_eq, hpsi_K] at hdvd_psi
        have hq_le : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
        have hq2_1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq.pos
        have hident : 1 + (q ^ 2 - 1) * q + q = (q + 1) * (q ^ 2 - q + 1) := by
          zify [hq_le, hq2_1]; ring
        have hd_q : q ^ 2 - q + 1 ∣ q := by
          have hd_sum : q ^ 2 - q + 1 ∣ (q + 1) * (q ^ 2 - q + 1) := dvd_mul_left _ _
          rw [← hident] at hd_sum
          exact (Nat.dvd_add_right hdvd_psi).mp hd_sum
        have hle_q : q ^ 2 - q + 1 ≤ q := Nat.le_of_dvd hq.pos hd_q
        have hq2_ge : 2 ≤ q := hq.two_le
        zify [hq_le] at hle_q
        nlinarith
    have hp1_dvd : p ^ 1 ∣ Nat.card G := by simpa using hp_dvd
    obtain ⟨H, hH_card⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p hp1_dvd
    have hH_card' : Nat.card H = p := by simpa using hH_card
    by_contra hnot_pr
    have hcard_ne_p : Nat.card G ≠ p := fun heq ↦ hnot_pr (heq ▸ hp)
    obtain ⟨m, hm⟩ := hp_dvd
    have hm_gt1 : 1 < m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · exfalso
        have hz : Nat.card G = 0 := by simpa using hm
        exact Nat.card_pos.ne' hz
      · rcases eq_or_ne m 1 with rfl | hm1
        · exact absurd (by simpa using hm) hcard_ne_p
        · omega
    let q := m.minFac
    have hq : q.Prime := Nat.minFac_prime hm_gt1.ne'
    have hq_dvd_G : q ∣ Nat.card G := dvd_trans (Nat.minFac_dvd m) ⟨p, hm.trans (mul_comm p m)⟩
    have hpq_ne : p ≠ q := fun hpq ↦ by
      have hp2 : p * p ∣ Nat.card G := hm ▸ Nat.mul_dvd_mul_left p (hpq ▸ Nat.minFac_dvd m)
      exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp hp2
    have : Fact q.Prime := ⟨hq⟩
    have hq1_dvd : q ^ 1 ∣ Nat.card G := by simpa using hq_dvd_G
    obtain ⟨L, hL_card⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) q hq1_dvd
    have hL_card' : Nat.card L = q := by simpa using hL_card
    let uH : PsiVertex G := ⟨H, fun hb ↦ hp.ne_one (by rw [← hH_card', hb, Subgroup.card_bot])⟩
    let uL : PsiVertex G := ⟨L, fun hb ↦ hq.ne_one (by rw [← hL_card', hb, Subgroup.card_bot])⟩
    have hne_u : uH ≠ uL := fun heq ↦ hpq_ne (by
      have hHL : H = L := congrArg Subtype.val heq
      rw [← hH_card', ← hL_card', hHL])
    have hadj : (psiDivisibilityGraph G).Adj uH uL := by rw [htop, SimpleGraph.top_adj]; exact hne_u
    rcases hadj with ⟨hlt, _⟩ | ⟨hlt, _⟩
    · have hd : p ∣ q := by
        have hd' : Nat.card (H.subgroupOf L) ∣ Nat.card L := Subgroup.card_subgroup_dvd_card _
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hlt.le).toEquiv,
          hH_card', hL_card'] at hd'
        exact hd'
      exact hpq_ne ((hq.dvd_iff_eq hp.ne_one).mp hd).symm
    · have hd : q ∣ p := by
        have hd' : Nat.card (L.subgroupOf H) ∣ Nat.card H := Subgroup.card_subgroup_dvd_card _
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hlt.le).toEquiv,
          hL_card', hH_card'] at hd'
        exact hd'
      exact hpq_ne ((hp.dvd_iff_eq hq.ne_one).mp hd)
  · have hsub : Subsingleton (PsiVertex G) := by
      refine ⟨fun u v ↦ ?_⟩
      have hu_dvd : Nat.card u.1 ∣ Nat.card G := Subgroup.card_subgroup_dvd_card u.1
      have hv_dvd : Nat.card v.1 ∣ Nat.card G := Subgroup.card_subgroup_dvd_card v.1
      have hu_ge2 := two_le_card_psiVertex u
      have hv_ge2 := two_le_card_psiVertex v
      have hu_eq : Nat.card u.1 = Nat.card G :=
        ((Nat.dvd_prime hp).mp hu_dvd).resolve_left (by omega)
      have hv_eq : Nat.card v.1 = Nat.card G :=
        ((Nat.dvd_prime hp).mp hv_dvd).resolve_left (by omega)
      have hu_top : u.1 = ⊤ := Subgroup.eq_top_of_card_eq u.1 hu_eq
      have hv_top : v.1 = ⊤ := Subgroup.eq_top_of_card_eq v.1 hv_eq
      exact Subtype.ext (hu_top.trans hv_top.symm)
    exact Subsingleton.elim _ _

/-- For a nontrivial finite group $G$, $\psi_G$ is complete if and only if $G$ is cyclic of prime
order. -/
theorem psiDivisibilityGraph_eq_top_iff_isCyclic_and_prime (G : Type*) [Group G] [Finite G]
    [Nontrivial G] :
    psiDivisibilityGraph G = ⊤ ↔ IsCyclic G ∧ (Nat.card G).Prime :=
  ⟨fun h ↦
    have hp := (psiDivisibilityGraph_eq_top_iff G).mp h
    have : Fact (Nat.card G).Prime := ⟨hp⟩
    ⟨isCyclic_of_prime_card rfl, hp⟩,
    fun ⟨_, hp⟩ ↦ (psiDivisibilityGraph_eq_top_iff G).mpr hp⟩

end Completeness

/-! ### 5. Vertex Degrees in $\psi_{C_n}$ -/

section VertexDegrees

/-- For $1 \le \beta \le \alpha$, the number of
$\gamma \in \{1, \dots, \alpha\} \setminus \{\beta\}$ with $(2\gamma + 1) \mid (2\beta + 1)$ or
$(2\beta + 1) \mid (2\gamma + 1)$ equals
$\tau(2\beta + 1) + \lfloor ((2\alpha + 1)/(2\beta + 1) - 1)/2 \rfloor - 2$. -/
private lemma card_odd_divisors_and_multiples {α β : ℕ} (hβ1 : 1 ≤ β) (hβα : β ≤ α) :
    ((Finset.Icc 1 α).filter fun γ ↦ γ ≠ β ∧
      (2 * γ + 1 ∣ 2 * β + 1 ∨ 2 * β + 1 ∣ 2 * γ + 1)).card =
      (2 * β + 1).divisors.card + ((2 * α + 1) / (2 * β + 1) - 1) / 2 - 2 := by
  let S₁ := (Finset.Icc 1 α).filter fun γ ↦ γ < β ∧ (2 * γ + 1 ∣ 2 * β + 1)
  let S₂ := (Finset.Icc 1 α).filter fun γ ↦ β < γ ∧ (2 * β + 1 ∣ 2 * γ + 1)
  have hunion : ((Finset.Icc 1 α).filter fun γ ↦ γ ≠ β ∧
      (2 * γ + 1 ∣ 2 * β + 1 ∨ 2 * β + 1 ∣ 2 * γ + 1)) = S₁ ∪ S₂ := by
    ext γ
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hI, hne, hd⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hd with hd1 | hd2
      · have hle := Nat.le_of_dvd (by omega) hd1
        exact Or.inl ⟨hI, by omega, hd1⟩
      · have hle := Nat.le_of_dvd (by omega) hd2
        exact Or.inr ⟨hI, by omega, hd2⟩
    · rcases h with ⟨hI, hlt, hd1⟩ | ⟨hI, hlt, hd2⟩
      · exact ⟨hI, hlt.ne, Or.inl hd1⟩
      · exact ⟨hI, hlt.ne', Or.inr hd2⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro γ h1 h2
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2
    omega
  have hS₁_card : S₁.card + 2 = (2 * β + 1).divisors.card := by
    have himg : (2 * β + 1).divisors =
        insert 1 (insert (2 * β + 1) (S₁.image fun γ ↦ 2 * γ + 1)) := by
      ext d
      simp only [Finset.mem_insert, Finset.mem_image, S₁, Finset.mem_filter, Finset.mem_Icc,
        Nat.mem_divisors]
      refine ⟨fun ⟨hd, _⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_ne d 1 with rfl | hd1
        · exact Or.inl rfl
        · rcases eq_or_ne d (2 * β + 1) with rfl | hdb
          · exact Or.inr (Or.inl rfl)
          · have hd_odd : Odd d := by
              have hb_odd : Odd (2 * β + 1) := ⟨β, rfl⟩
              obtain ⟨k, hk⟩ := hd
              rw [hk] at hb_odd
              exact (Nat.odd_mul.mp hb_odd).1
            obtain ⟨c, hc_eq⟩ := hd_odd
            have hc_lt : c < β := by
              have hle := Nat.le_of_dvd (by omega) hd
              omega
            have hc_ge1 : 1 ≤ c := by omega
            refine Or.inr (Or.inr ⟨(d - 1) / 2, ?_, ?_⟩)
            · have hhalf : (d - 1) / 2 = c := by omega
              rw [hhalf]
              exact ⟨⟨hc_ge1, le_trans hc_lt.le hβα⟩, hc_lt, hc_eq ▸ hd⟩
            · omega
      · rcases h with rfl | rfl | ⟨γ, ⟨_, _, hd⟩, rfl⟩
        · exact ⟨one_dvd _, by omega⟩
        · exact ⟨dvd_rfl, by omega⟩
        · exact ⟨hd, by omega⟩
    have h1_not : 1 ∉ insert (2 * β + 1) (S₁.image fun γ ↦ 2 * γ + 1) := by
      simp only [Finset.mem_insert, Finset.mem_image, S₁, Finset.mem_filter, Finset.mem_Icc]
      push Not
      refine ⟨by omega, fun γ hγ ↦ by omega⟩
    have hb_not : 2 * β + 1 ∉ S₁.image fun γ ↦ 2 * γ + 1 := by
      simp only [Finset.mem_image, S₁, Finset.mem_filter]
      rintro ⟨γ, ⟨_, hlt, _⟩, heq⟩
      omega
    have hinj : Set.InjOn (fun γ : ℕ ↦ 2 * γ + 1) (S₁ : Set ℕ) := by
      intro a _ b _ h
      dsimp at h
      omega
    rw [himg, Finset.card_insert_of_notMem h1_not, Finset.card_insert_of_notMem hb_not,
      Finset.card_image_of_injOn hinj]
  let M := ((2 * α + 1) / (2 * β + 1) - 1) / 2
  have hS₂_card : S₂.card = (Finset.Icc 1 M).card := by
    refine Finset.card_bij (fun γ _ ↦ ((2 * γ + 1) / (2 * β + 1) - 1) / 2)
      (fun γ hγ ↦ ?_) (fun γ₁ hγ₁ γ₂ hγ₂ heq ↦ ?_) (fun t ht ↦ ?_)
    · simp only [S₂, Finset.mem_filter, Finset.mem_Icc] at hγ
      obtain ⟨⟨_, hγα⟩, hβγ, k, hk⟩ := hγ
      have hk_odd : Odd k := by
        have hodd : Odd (2 * γ + 1) := ⟨γ, rfl⟩
        rw [hk] at hodd
        exact (Nat.odd_mul.mp hodd).2
      obtain ⟨c, rfl⟩ := hk_odd
      have hc_ge1 : 1 ≤ c := by nlinarith
      have hdiv_γ : (2 * γ + 1) / (2 * β + 1) = 2 * c + 1 := by
        rw [hk, Nat.mul_div_cancel_left _ (by omega)]
      have hdiv_α : 2 * c + 1 ≤ (2 * α + 1) / (2 * β + 1) := by
        rw [Nat.le_div_iff_mul_le (by omega), mul_comm, ← hk]
        omega
      rw [Finset.mem_Icc]
      change 1 ≤ ((2 * γ + 1) / (2 * β + 1) - 1) / 2 ∧
        ((2 * γ + 1) / (2 * β + 1) - 1) / 2 ≤ M
      dsimp [M]
      rw [hdiv_γ]
      omega
    · simp only [S₂, Finset.mem_filter] at hγ₁ hγ₂
      obtain ⟨_, hlt1, k₁, hk₁⟩ := hγ₁
      obtain ⟨_, hlt2, k₂, hk₂⟩ := hγ₂
      obtain ⟨c₁, rfl⟩ : Odd k₁ := by
        have hodd : Odd (2 * γ₁ + 1) := ⟨γ₁, rfl⟩
        rw [hk₁] at hodd; exact (Nat.odd_mul.mp hodd).2
      obtain ⟨c₂, rfl⟩ : Odd k₂ := by
        have hodd : Odd (2 * γ₂ + 1) := ⟨γ₂, rfl⟩
        rw [hk₂] at hodd; exact (Nat.odd_mul.mp hodd).2
      rw [hk₁, Nat.mul_div_cancel_left _ (by omega),
        hk₂, Nat.mul_div_cancel_left _ (by omega)] at heq
      have hc_eq : c₁ = c₂ := by omega
      subst hc_eq
      omega
    · simp only [Finset.mem_Icc] at ht
      let γ := ((2 * β + 1) * (2 * t + 1) - 1) / 2
      have hprod_odd : 2 * γ + 1 = (2 * β + 1) * (2 * t + 1) := by
        have hodd : Odd ((2 * β + 1) * (2 * t + 1)) := Odd.mul ⟨β, rfl⟩ ⟨t, rfl⟩
        obtain ⟨z, hz⟩ := hodd
        have hzγ : γ = z := by dsimp [γ]; omega
        omega
      have hle_α : (2 * β + 1) * (2 * t + 1) ≤ 2 * α + 1 := by
        have h2t : 2 * t + 1 ≤ (2 * α + 1) / (2 * β + 1) := by
          dsimp [M] at ht
          omega
        exact (Nat.le_div_iff_mul_le (by omega)).mp h2t |>.trans' (by rw [mul_comm])
      refine ⟨γ, ?_, ?_⟩
      · simp only [S₂, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by nlinarith, by omega⟩, by nlinarith, ⟨2 * t + 1, hprod_odd⟩⟩
      · rw [hprod_odd, Nat.mul_div_cancel_left _ (by omega)]
        omega
  rw [Nat.card_Icc, show M + 1 - 1 = M by omega] at hS₂_card
  rw [hunion, Finset.card_union_of_disjoint hdisj, hS₂_card]
  omega

/-- Let $G$ be a finite cyclic group of prime-power order $p^\alpha$ ($p$ prime, $\alpha \ge 1$).
For every $\beta \in \{1, \dots, \alpha\}$ and the unique subgroup $v \in V(\psi_G)$ of order
$p^\beta$,
$$d(v) = \tau(2\beta + 1) + \left\lfloor \frac{1}{2}\left(\frac{2\alpha + 1}{2\beta + 1}
  - 1\right)\right\rfloor - 2.$$ -/
theorem degree_primePow_cyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p α β : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ α)
    (hβ1 : 1 ≤ β) (hβα : β ≤ α) (v : PsiVertex G) (hv : Nat.card v.1 = p ^ β)
    [Fintype ((psiDivisibilityGraph G).neighborSet v)] :
    (psiDivisibilityGraph G).degree v =
      (2 * β + 1).divisors.card + ((2 * α + 1) / (2 * β + 1) - 1) / 2 - 2 := by
  classical
  have hpα_pos : 0 < p ^ α := pow_pos hp.pos α
  let _ : NeZero (p ^ α) := ⟨hpα_pos.ne'⟩
  let iso := cyclicPsiDivisibilityGraphIso hG
  let _ : Fintype (PsiVertex G) := Fintype.ofEquiv _ iso.toEquiv.symm
  let dβ : NontrivialDivisor (p ^ α) := iso v
  have hdβ_val : dβ.1 = p ^ β := hv
  have hdeg_iso : (psiDivisibilityGraph G).degree v =
      (cyclicDivisorPsiGraph (p ^ α)).degree dβ := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_congr (iso.mapNeighborSet v)
  rw [hdeg_iso, SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  have hbij : ((cyclicDivisorPsiGraph (p ^ α)).neighborSet dβ).toFinset.card =
      ((Finset.Icc 1 α).filter fun γ ↦ γ ≠ β ∧
        (2 * γ + 1 ∣ 2 * β + 1 ∨ 2 * β + 1 ∣ 2 * γ + 1)).card := by
    refine Finset.card_bij (fun w _ ↦ w.1.factorization p)
      (fun w hw ↦ ?_) (fun w₁ _ w₂ _ heq ↦ ?_) (fun γ hγ ↦ ?_)
    · rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet, cyclicDivisorPsiGraph_adj] at hw
      obtain ⟨γ, hγ_le, hw_eq⟩ := (Nat.dvd_prime_pow hp).mp w.2.1
      have hγ_ge1 : 1 ≤ γ := by
        rcases eq_or_ne γ 0 with rfl | h0
        · have hw1 := w.2.2; rw [hw_eq, pow_zero] at hw1; omega
        · omega
      have hfac : w.1.factorization p = γ := by
        rw [hw_eq, hp.factorization_pow, Finsupp.single_eq_same]
      change w.1.factorization p ∈ (Finset.Icc 1 α).filter _
      rw [hfac, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hγ_ge1, hγ_le⟩, ?_, ?_⟩
      · intro hγβ
        subst hγβ
        rcases hw with ⟨_, hlt, _⟩ | ⟨_, hlt, _⟩ <;>
          exact hlt.ne (by rw [hw_eq, hdβ_val])
      · rcases hw with ⟨_, _, hpsi⟩ | ⟨_, _, hpsi⟩
        · rw [hdβ_val, hw_eq, hp.cyclicElementOrderSum_pow_dvd_iff] at hpsi
          exact Or.inr hpsi
        · rw [hdβ_val, hw_eq, hp.cyclicElementOrderSum_pow_dvd_iff] at hpsi
          exact Or.inl hpsi
    · obtain ⟨γ₁, _, hw₁_eq⟩ := (Nat.dvd_prime_pow hp).mp w₁.2.1
      obtain ⟨γ₂, _, hw₂_eq⟩ := (Nat.dvd_prime_pow hp).mp w₂.2.1
      have hf1 : w₁.1.factorization p = γ₁ := by
        rw [hw₁_eq, hp.factorization_pow, Finsupp.single_eq_same]
      have hf2 : w₂.1.factorization p = γ₂ := by
        rw [hw₂_eq, hp.factorization_pow, Finsupp.single_eq_same]
      ext1
      rw [hw₁_eq, hw₂_eq, ← hf1, ← hf2, heq]
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hγ
      obtain ⟨⟨hγ1, hγα⟩, hγβ, hdvd_or⟩ := hγ
      have hpγ_gt1 : 1 < p ^ γ := one_lt_pow₀ hp.one_lt (by omega)
      let w : NontrivialDivisor (p ^ α) := ⟨p ^ γ, Nat.pow_dvd_pow p hγα, hpγ_gt1⟩
      refine ⟨w, ?_, ?_⟩
      · rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet, cyclicDivisorPsiGraph_adj, hdβ_val]
        rcases lt_or_gt_of_ne hγβ with hlt | hgt
        · refine Or.inr ⟨Nat.pow_dvd_pow p hlt.le, Nat.pow_lt_pow_right hp.one_lt hlt, ?_⟩
          rw [hp.cyclicElementOrderSum_pow_dvd_iff]
          refine hdvd_or.resolve_right fun hbad ↦ ?_
          have hle := Nat.le_of_dvd (by omega) hbad
          omega
        · refine Or.inl ⟨Nat.pow_dvd_pow p hgt.le, Nat.pow_lt_pow_right hp.one_lt hgt, ?_⟩
          rw [hp.cyclicElementOrderSum_pow_dvd_iff]
          refine hdvd_or.resolve_left fun hbad ↦ ?_
          have hle := Nat.le_of_dvd (by omega) hbad
          omega
      · simp [w, hp.factorization_pow]
  rw [hbij, card_odd_divisors_and_multiples hβ1 hβα]

/-- `Nat.card`-valued neighbor-set cardinality form of `degree_primePow_cyclic` requiring no
`Fintype` instance. -/
theorem natCard_neighborSet_primePow_cyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p α β : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ α)
    (hβ1 : 1 ≤ β) (hβα : β ≤ α) (v : PsiVertex G) (hv : Nat.card v.1 = p ^ β) :
    Nat.card ((psiDivisibilityGraph G).neighborSet v) =
      (2 * β + 1).divisors.card + ((2 * α + 1) / (2 * β + 1) - 1) / 2 - 2 := by
  classical
  let _ : Fintype ((psiDivisibilityGraph G).neighborSet v) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  exact degree_primePow_cyclic hp hG hβ1 hβα v hv

/-- Integer/rational-floor form of `degree_primePow_cyclic` avoiding truncated subtraction and
integer division. -/
theorem cast_degree_primePow_cyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p α β : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ α)
    (hβ1 : 1 ≤ β) (hβα : β ≤ α) (v : PsiVertex G) (hv : Nat.card v.1 = p ^ β)
    [Fintype ((psiDivisibilityGraph G).neighborSet v)] :
    ((psiDivisibilityGraph G).degree v : ℤ) =
      ((2 * β + 1).divisors.card : ℤ) +
        ⌊((1 : ℚ) / 2) * (((2 * α + 1 : ℚ) / (2 * β + 1)) - 1)⌋ - 2 := by
  rw [degree_primePow_cyclic hp hG hβ1 hβα v hv]
  have htau_ge2 : 2 ≤ (2 * β + 1).divisors.card := by
    have hsub : ({1, 2 * β + 1} : Finset ℕ) ⊆ (2 * β + 1).divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Nat.mem_divisors]
    calc 2 = ({1, 2 * β + 1} : Finset ℕ).card :=
          (Finset.card_pair (by omega : 1 ≠ 2 * β + 1)).symm
      _ ≤ (2 * β + 1).divisors.card := Finset.card_le_card hsub
  let k : ℕ := ((2 * α + 1) / (2 * β + 1) - 1) / 2
  have hfloor : ⌊((1 : ℚ) / 2) * (((2 * α + 1 : ℚ) / (2 * β + 1)) - 1)⌋ = (k : ℤ) := by
    have hq_div : (2 * β + 1) * ((2 * α + 1) / (2 * β + 1)) +
        (2 * α + 1) % (2 * β + 1) = 2 * α + 1 := Nat.div_add_mod _ _
    have hq_mod : (2 * α + 1) % (2 * β + 1) < 2 * β + 1 := Nat.mod_lt _ (by omega)
    have hq_ge1 : 1 ≤ (2 * α + 1) / (2 * β + 1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hk_div : 2 * k + ((2 * α + 1) / (2 * β + 1) - 1) % 2 =
        (2 * α + 1) / (2 * β + 1) - 1 := Nat.div_add_mod _ _
    have hk_mod : ((2 * α + 1) / (2 * β + 1) - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk_le : 2 * k + 1 ≤ (2 * α + 1) / (2 * β + 1) := by omega
    have hq_le : (2 * α + 1) / (2 * β + 1) + 1 ≤ 2 * k + 3 := by omega
    have hlo_nat : 2 * (2 * β + 1) * k + (2 * β + 1) ≤ 2 * α + 1 := by
      have hm := Nat.mul_le_mul_left (2 * β + 1) hk_le
      have hd : 2 * (2 * β + 1) * k + (2 * β + 1) = (2 * β + 1) * (2 * k + 1) := by ring
      omega
    have hhi_nat : 2 * α + 1 < 2 * (2 * β + 1) * (k + 1) + (2 * β + 1) := by
      have hm := Nat.mul_le_mul_left (2 * β + 1) hq_le
      have hd : 2 * (2 * β + 1) * (k + 1) + (2 * β + 1) = (2 * β + 1) * (2 * k + 3) := by ring
      have hd2 : (2 * β + 1) * ((2 * α + 1) / (2 * β + 1) + 1) =
          (2 * β + 1) * ((2 * α + 1) / (2 * β + 1)) + (2 * β + 1) := by ring
      omega
    have hB_pos : (0 : ℚ) < 2 * (2 * β + 1 : ℚ) := by positivity
    have hB_ne : (2 * β + 1 : ℚ) ≠ 0 := by positivity
    rw [Int.floor_eq_iff]
    constructor
    · have hlo_q : (2 : ℚ) * (2 * β + 1) * (k : ℚ) ≤ (2 * α + 1 : ℚ) - (2 * β + 1) := by
        have h := Nat.cast_le (α := ℚ).mpr hlo_nat
        push_cast at h
        linarith
      have heq_q : ((1 : ℚ) / 2) * (((2 * α + 1 : ℚ) / (2 * β + 1)) - 1) =
          ((2 * α + 1 : ℚ) - (2 * β + 1)) / (2 * (2 * β + 1)) := by
        field_simp
      rw [heq_q, le_div_iff₀ hB_pos]
      push_cast
      linarith
    · have hhi_q : (2 * α + 1 : ℚ) - (2 * β + 1) < (2 : ℚ) * (2 * β + 1) * ((k : ℚ) + 1) := by
        have h := Nat.cast_lt (α := ℚ).mpr hhi_nat
        push_cast at h
        linarith
      have heq_q : ((1 : ℚ) / 2) * (((2 * α + 1 : ℚ) / (2 * β + 1)) - 1) =
          ((2 * α + 1 : ℚ) - (2 * β + 1)) / (2 * (2 * β + 1)) := by
        field_simp
      rw [heq_q, div_lt_iff₀ hB_pos]
      push_cast
      linarith
  rw [hfloor]
  change (((2 * β + 1).divisors.card + k - 2 : ℕ) : ℤ) =
    ((2 * β + 1).divisors.card : ℤ) + (k : ℤ) - 2
  omega

/-- Let $G$ be a finite cyclic group of order $n$ with $|\pi(G)| \ge 2$, and let $p \in \pi(G)$
with $\alpha = v_p(n) \ge 1$. For the Sylow $p$-subgroup $v \in V(\psi_G)$ of order $p^\alpha$,
$$d(v) = \left(\prod_{q \in \pi(G) \setminus \{p\}} (v_q(n) + 1)\right)
  + \tau(2\alpha + 1) - 3.$$ -/
theorem degree_sylow_cyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (hπ : 2 ≤ (Nat.card G).primeFactors.card)
    {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors)
    (v : PsiVertex G) (hv : Nat.card v.1 = p ^ (Nat.card G).factorization p)
    [Fintype ((psiDivisibilityGraph G).neighborSet v)] :
    (psiDivisibilityGraph G).degree v =
      (∏ q ∈ (Nat.card G).primeFactors.erase p, ((Nat.card G).factorization q + 1)) +
        (2 * (Nat.card G).factorization p + 1).divisors.card - 3 := by
  classical
  let n := Nat.card G
  have hn_pos : 0 < n := Nat.card_pos
  let _ : NeZero n := ⟨hn_pos.ne'⟩
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  let α := n.factorization p
  have hα_ge1 : 1 ≤ α :=
    hp_pr.factorization_pos_of_dvd hn_pos.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hα_ne0 : α ≠ 0 := by omega
  let m := n / p ^ α
  have hm_mul : p ^ α * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm_mul; omega
  have hcop_pm : (p ^ α).Coprime m := by
    refine (Nat.coprime_pow_left_iff hα_ge1 p m).mpr (hp_pr.coprime_iff_not_dvd.mpr fun hdiv ↦ ?_)
    have hpow : p ^ (α + 1) ∣ n := by
      rw [pow_succ, ← hm_mul]
      exact Nat.mul_dvd_mul_left _ hdiv
    have hle := (hp_pr.pow_dvd_iff_le_factorization hn_pos.ne').mp hpow
    omega
  have hm_gt1 : 1 < m := by
    by_contra hle1
    have hm1 : m = 1 := by omega
    rw [hm1, mul_one] at hm_mul
    have hpf : n.primeFactors = {p} := by
      rw [← hm_mul, Nat.primeFactors_prime_pow hα_ne0 hp_pr]
    have hc : (Nat.card G).primeFactors.card = 1 := by
      change n.primeFactors.card = 1
      rw [hpf, Finset.card_singleton]
    omega
  let iso := cyclicPsiDivisibilityGraphIso (rfl : Nat.card G = n)
  let _ : Fintype (PsiVertex G) := Fintype.ofEquiv _ iso.toEquiv.symm
  let d₀ : NontrivialDivisor n := iso v
  have hd₀_val : d₀.1 = p ^ α := hv
  have hdeg_iso : (psiDivisibilityGraph G).degree v = (cyclicDivisorPsiGraph n).degree d₀ := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_congr (iso.mapNeighborSet v)
  rw [hdeg_iso, SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  let A₁ := ((cyclicDivisorPsiGraph n).neighborSet d₀).toFinset.filter (fun w ↦ w.1 < p ^ α)
  let A₂ := ((cyclicDivisorPsiGraph n).neighborSet d₀).toFinset.filter (fun w ↦ p ^ α < w.1)
  have hsplit : ((cyclicDivisorPsiGraph n).neighborSet d₀).toFinset = A₁ ∪ A₂ := by
    ext w
    simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter, Set.mem_toFinset,
      SimpleGraph.mem_neighborSet, cyclicDivisorPsiGraph_adj]
    refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases hadj with ⟨hd, hlt, hpsi⟩ | ⟨hd, hlt, hpsi⟩
    · have hlt' : p ^ α < w.1 := hd₀_val ▸ hlt
      exact Or.inr ⟨Or.inl ⟨hd, hlt, hpsi⟩, hlt'⟩
    · have hlt' : w.1 < p ^ α := hd₀_val ▸ hlt
      exact Or.inl ⟨Or.inr ⟨hd, hlt, hpsi⟩, hlt'⟩
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [A₁, A₂, Finset.mem_filter] at h1 h2
    omega
  have hA₁_card : A₁.card + 2 = (2 * α + 1).divisors.card := by
    have hbij1 : A₁.card =
        ((Finset.Icc 1 α).filter fun γ ↦ γ < α ∧ (2 * γ + 1 ∣ 2 * α + 1)).card := by
      refine Finset.card_bij (fun w _ ↦ w.1.factorization p)
        (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun γ hγ ↦ ?_)
      · simp only [A₁, Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborSet,
          cyclicDivisorPsiGraph_adj, hd₀_val] at hw
        rcases hw with ⟨⟨_, hlt_bad, _⟩ | ⟨hdvd_w, hlt_w, hpsi_w⟩, hlt⟩
        · omega
        · obtain ⟨γ, hγ_le, hw_eq⟩ := (Nat.dvd_prime_pow hp_pr).mp hdvd_w
          have hγ_ge1 : 1 ≤ γ := by
            rcases eq_or_ne γ 0 with rfl | h0
            · have hw1 := w.2.2; rw [hw_eq, pow_zero] at hw1; omega
            · omega
          have hγ_lt : γ < α := (Nat.pow_lt_pow_iff_right hp_pr.one_lt).mp (hw_eq ▸ hlt_w)
          change w.1.factorization p ∈ (Finset.Icc 1 α).filter _
          rw [hw_eq, hp_pr.factorization_pow, Finsupp.single_eq_same, Finset.mem_filter,
            Finset.mem_Icc]
          rw [hw_eq, hp_pr.cyclicElementOrderSum_pow_dvd_iff] at hpsi_w
          exact ⟨⟨hγ_ge1, hγ_le⟩, hγ_lt, hpsi_w⟩
      · simp only [A₁, Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborSet,
          cyclicDivisorPsiGraph_adj, hd₀_val] at hw₁ hw₂
        have hd1 : w₁.1 ∣ p ^ α := hw₁.1.elim (fun h ↦ by omega) (fun h ↦ h.1)
        have hd2 : w₂.1 ∣ p ^ α := hw₂.1.elim (fun h ↦ by omega) (fun h ↦ h.1)
        obtain ⟨γ₁, _, heq1⟩ := (Nat.dvd_prime_pow hp_pr).mp hd1
        obtain ⟨γ₂, _, heq2⟩ := (Nat.dvd_prime_pow hp_pr).mp hd2
        have hf1 : w₁.1.factorization p = γ₁ := by
          rw [heq1, hp_pr.factorization_pow, Finsupp.single_eq_same]
        have hf2 : w₂.1.factorization p = γ₂ := by
          rw [heq2, hp_pr.factorization_pow, Finsupp.single_eq_same]
        ext1
        rw [heq1, heq2, ← hf1, ← hf2, heq]
      · simp only [Finset.mem_filter, Finset.mem_Icc] at hγ
        obtain ⟨⟨hγ1, hγα⟩, hγ_lt, hdvd_odd⟩ := hγ
        have hpγ_dvd_n : p ^ γ ∣ n := dvd_trans (Nat.pow_dvd_pow p hγα) (Nat.ordProj_dvd n p)
        let w : NontrivialDivisor n := ⟨p ^ γ, hpγ_dvd_n, one_lt_pow₀ hp_pr.one_lt (by omega)⟩
        refine ⟨w, ?_, by simp [w, hp_pr.factorization_pow]⟩
        simp only [A₁, Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborSet,
          cyclicDivisorPsiGraph_adj, hd₀_val]
        refine ⟨Or.inr ⟨Nat.pow_dvd_pow p hγ_lt.le, Nat.pow_lt_pow_right hp_pr.one_lt hγ_lt, ?_⟩,
          Nat.pow_lt_pow_right hp_pr.one_lt hγ_lt⟩
        exact (hp_pr.cyclicElementOrderSum_pow_dvd_iff γ α).mpr hdvd_odd
    have hodd_div := card_odd_divisors_and_multiples hα_ge1 (le_rfl : α ≤ α)
    have hzero_mult : ((2 * α + 1) / (2 * α + 1) - 1) / 2 = 0 := by
      rw [Nat.div_self (by omega)]
    rw [hzero_mult, add_zero] at hodd_div
    have heq_filt : ((Finset.Icc 1 α).filter fun γ ↦ γ < α ∧ (2 * γ + 1 ∣ 2 * α + 1)) =
        ((Finset.Icc 1 α).filter fun γ ↦ γ ≠ α ∧
          (2 * γ + 1 ∣ 2 * α + 1 ∨ 2 * α + 1 ∣ 2 * γ + 1)) := by
      ext γ
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨hI, hlt, hd⟩ ↦ ⟨hI, hlt.ne, Or.inl hd⟩, fun ⟨hI, hne, hd⟩ ↦ ⟨hI, ?_, ?_⟩⟩
      · omega
      · refine hd.resolve_right fun hbad ↦ ?_
        have hle := Nat.le_of_dvd (by omega) hbad
        omega
    have htau_ge2 : 2 ≤ (2 * α + 1).divisors.card := by
      have hsub : ({1, 2 * α + 1} : Finset ℕ) ⊆ (2 * α + 1).divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [Nat.mem_divisors]
      calc 2 = ({1, 2 * α + 1} : Finset ℕ).card :=
            (Finset.card_pair (by omega : 1 ≠ 2 * α + 1)).symm
        _ ≤ (2 * α + 1).divisors.card := Finset.card_le_card hsub
    rw [hbij1, heq_filt, hodd_div]
    omega
  have hA₂_card : A₂.card + 1 = m.divisors.card := by
    have hbij2 : A₂.card = (m.divisors.erase 1).card := by
      refine Finset.card_bij (fun w _ ↦ w.1 / p ^ α)
        (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun t ht ↦ ?_)
      · simp only [A₂, Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborSet,
          cyclicDivisorPsiGraph_adj, hd₀_val] at hw
        have hdvd_w : p ^ α ∣ w.1 := hw.1.elim (fun h ↦ h.1) (fun h ↦ by omega)
        obtain ⟨t, ht_eq⟩ := hdvd_w
        have hdiv_t : w.1 / p ^ α = t := by
          rw [ht_eq, Nat.mul_div_cancel_left t (pow_pos hp_pr.pos α)]
        have ht_dvd_m : t ∣ m := by
          have hw_dvd_n : p ^ α * t ∣ p ^ α * m := by
            rw [← ht_eq, hm_mul]
            exact w.2.1
          exact (Nat.mul_dvd_mul_iff_left (pow_pos hp_pr.pos α)).mp hw_dvd_n
        have ht_gt1 : 1 < t := by
          have hlt := hw.2
          rw [ht_eq] at hlt
          nlinarith [pow_pos hp_pr.pos α]
        change w.1 / p ^ α ∈ m.divisors.erase 1
        rw [hdiv_t, Finset.mem_erase, Nat.mem_divisors]
        exact ⟨ht_gt1.ne', ht_dvd_m, hm_pos.ne'⟩
      · simp only [A₂, Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborSet,
          cyclicDivisorPsiGraph_adj, hd₀_val] at hw₁ hw₂
        have hd1 : p ^ α ∣ w₁.1 := hw₁.1.elim (fun h ↦ h.1) (fun h ↦ by omega)
        have hd2 : p ^ α ∣ w₂.1 := hw₂.1.elim (fun h ↦ h.1) (fun h ↦ by omega)
        ext1
        calc w₁.1 = p ^ α * (w₁.1 / p ^ α) := (Nat.mul_div_cancel' hd1).symm
          _ = p ^ α * (w₂.1 / p ^ α) := by rw [heq]
          _ = w₂.1 := Nat.mul_div_cancel' hd2
      · rw [Finset.mem_erase, Nat.mem_divisors] at ht
        obtain ⟨ht_ne1, ht_dvd_m, _⟩ := ht
        have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht_dvd_m hm_pos
        have ht_gt1 : 1 < t := by omega
        have hpt_dvd_n : p ^ α * t ∣ n := hm_mul ▸ Nat.mul_dvd_mul_left (p ^ α) ht_dvd_m
        have hpt_gt : p ^ α < p ^ α * t := lt_mul_of_one_lt_right (pow_pos hp_pr.pos α) ht_gt1
        have hpt_gt1 : 1 < p ^ α * t :=
          lt_trans (one_lt_pow₀ hp_pr.one_lt hα_ne0) hpt_gt
        let w : NontrivialDivisor n := ⟨p ^ α * t, hpt_dvd_n, hpt_gt1⟩
        have hcop_pt : (p ^ α).Coprime t := hcop_pm.coprime_dvd_right ht_dvd_m
        refine ⟨w, ?_, ?_⟩
        · simp only [A₂, Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborSet,
            cyclicDivisorPsiGraph_adj, hd₀_val]
          refine ⟨Or.inl ⟨dvd_mul_right _ _, hpt_gt, ?_⟩, hpt_gt⟩
          change (p ^ α).cyclicElementOrderSum ∣ (p ^ α * t).cyclicElementOrderSum
          rw [hcop_pt.cyclicElementOrderSum_mul]
          exact dvd_mul_right _ _
        · change p ^ α * t / p ^ α = t
          exact Nat.mul_div_cancel_left t (pow_pos hp_pr.pos α)
    have h1_mem_m : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, hm_pos.ne'⟩
    rw [hbij2, Finset.card_erase_of_mem h1_mem_m]
    have hm_div_pos : 0 < m.divisors.card := Finset.card_pos.mpr ⟨1, h1_mem_m⟩
    omega
  have hm_div_prod : m.divisors.card =
      ∏ q ∈ n.primeFactors.erase p, (n.factorization q + 1) := by
    rw [Nat.card_divisors hm_pos.ne']
    have hpf_n : n.primeFactors = insert p m.primeFactors := by
      rw [← hm_mul, Nat.primeFactors_mul (pow_pos hp_pr.pos α).ne' hm_pos.ne',
        Nat.primeFactors_prime_pow hα_ne0 hp_pr, Finset.singleton_union]
    have hp_not_m : p ∉ m.primeFactors := fun hpm ↦ by
      have hd := Nat.dvd_of_mem_primeFactors hpm
      have hc := (Nat.coprime_pow_left_iff hα_ge1 p m).mp hcop_pm
      exact hp_pr.ne_one (Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd))
    have herase : n.primeFactors.erase p = m.primeFactors := by
      rw [hpf_n, Finset.erase_insert hp_not_m]
    rw [herase]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hq_ne_p : q ≠ p := fun hqp ↦ hp_not_m (hqp ▸ hq)
    rw [← hm_mul, Nat.factorization_mul (pow_pos hp_pr.pos α).ne' hm_pos.ne', Finsupp.add_apply,
      hp_pr.factorization_pow, Finsupp.single_eq_of_ne hq_ne_p, zero_add]
  have hm_prod_ge2 : 2 ≤ m.divisors.card := by
    have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Nat.mem_divisors, hm_pos.ne']
    calc 2 = ({1, m} : Finset ℕ).card := (Finset.card_pair hm_gt1.ne).symm
      _ ≤ m.divisors.card := Finset.card_le_card hsub
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  change A₁.card + A₂.card =
    (∏ q ∈ n.primeFactors.erase p, (n.factorization q + 1)) + (2 * α + 1).divisors.card - 3
  rw [← hm_div_prod]
  omega

/-- `Nat.card`-valued neighbor-set cardinality form of `degree_sylow_cyclic` requiring no
`Fintype` instance. -/
theorem natCard_neighborSet_sylow_cyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (hπ : 2 ≤ (Nat.card G).primeFactors.card)
    {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors)
    (v : PsiVertex G) (hv : Nat.card v.1 = p ^ (Nat.card G).factorization p) :
    Nat.card ((psiDivisibilityGraph G).neighborSet v) =
      (∏ q ∈ (Nat.card G).primeFactors.erase p, ((Nat.card G).factorization q + 1)) +
        (2 * (Nat.card G).factorization p + 1).divisors.card - 3 := by
  classical
  let _ : Fintype ((psiDivisibilityGraph G).neighborSet v) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  exact degree_sylow_cyclic hπ hp v hv

/-- Integer-valued form of `degree_sylow_cyclic` avoiding truncated subtraction. -/
theorem cast_degree_sylow_cyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (hπ : 2 ≤ (Nat.card G).primeFactors.card)
    {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors)
    (v : PsiVertex G) (hv : Nat.card v.1 = p ^ (Nat.card G).factorization p)
    [Fintype ((psiDivisibilityGraph G).neighborSet v)] :
    ((psiDivisibilityGraph G).degree v : ℤ) =
      (∏ q ∈ (Nat.card G).primeFactors.erase p,
          (((Nat.card G).factorization q : ℤ) + 1)) +
        ((2 * (Nat.card G).factorization p + 1).divisors.card : ℤ) - 3 := by
  rw [degree_sylow_cyclic hπ hp v hv]
  have hn_pos : 0 < Nat.card G := Nat.card_pos
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hα_ge1 : 1 ≤ (Nat.card G).factorization p :=
    hp_pr.factorization_pos_of_dvd hn_pos.ne' (Nat.dvd_of_mem_primeFactors hp)
  have htau_ge2 : 2 ≤ (2 * (Nat.card G).factorization p + 1).divisors.card := by
    have hsub : ({1, 2 * (Nat.card G).factorization p + 1} : Finset ℕ) ⊆
        (2 * (Nat.card G).factorization p + 1).divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Nat.mem_divisors]
    calc 2 = ({1, 2 * (Nat.card G).factorization p + 1} : Finset ℕ).card :=
          (Finset.card_pair (by omega)).symm
      _ ≤ (2 * (Nat.card G).factorization p + 1).divisors.card := Finset.card_le_card hsub
  have herase_ne : ((Nat.card G).primeFactors.erase p).Nonempty := by
    have hcard_er : 1 ≤ ((Nat.card G).primeFactors.erase p).card := by
      rw [Finset.card_erase_of_mem hp]
      omega
    exact Finset.card_pos.mp hcard_er
  obtain ⟨q₀, hq₀⟩ := herase_ne
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq₀)
  have hq₀_ge1 : 1 ≤ (Nat.card G).factorization q₀ :=
    hq₀_pr.factorization_pos_of_dvd hn_pos.ne'
      (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hq₀))
  have hprod_ge2 : 2 ≤ ∏ q ∈ (Nat.card G).primeFactors.erase p,
      ((Nat.card G).factorization q + 1) := by
    rw [← Finset.mul_prod_erase _ _ hq₀]
    have hrest : 1 ≤ ∏ q ∈ ((Nat.card G).primeFactors.erase p).erase q₀,
        ((Nat.card G).factorization q + 1) :=
      Finset.one_le_prod fun _ _ ↦ by omega
    nlinarith
  have hcast_prod :
      ((∏ q ∈ (Nat.card G).primeFactors.erase p, ((Nat.card G).factorization q + 1) : ℕ) : ℤ) =
        ∏ q ∈ (Nat.card G).primeFactors.erase p, (((Nat.card G).factorization q : ℤ) + 1) := by
    push_cast
    rfl
  rw [← hcast_prod]
  omega

end VertexDegrees

/-! ### 6. Conditions $(P_1)$, $(P_2)$, and $(P_3)$ -/

section DivisibilityConditions

/-- Condition $(P_1)$ holds for $(p, q)$ when *at least one* of the four divisibility relations
$\psi(p) \mid \psi(q)$, $\psi(p) \mid \psi(q^2)$, $\psi(q) \mid \psi(p)$, or
$\psi(q) \mid \psi(p^2)$ holds (so `¬ HoldsP1 p q` expresses "none of the $(P_1)$ conditions
holds"). -/
def HoldsP1 (p q : ℕ) : Prop :=
  Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q ∨
    Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∨
    Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum p ∨
    Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2)

lemma holdsP1_def (p q : ℕ) :
    HoldsP1 p q =
      (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q ∨
        Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∨
        Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum p ∨
        Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2)) := by rfl

@[simp, grind =]
theorem holdsP1_iff (p q : ℕ) :
    HoldsP1 p q ↔
      Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q ∨
        Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∨
        Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum p ∨
        Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2) := by rfl

/-- Condition $(P_1)$ is symmetric in $(p, q)$. -/
theorem HoldsP1.symm {p q : ℕ} (h : HoldsP1 p q) : HoldsP1 q p := by
  rw [holdsP1_iff] at h ⊢
  tauto

/-- Condition $(P_2)$ holds for $(p, q)$ when *at least one* of the three simultaneous divisibility
pairs for $C_{p^3 q^2}$ holds (so `¬ HoldsP2 p q` expresses "none of the $(P_2)$ conditions
holds"). -/
def HoldsP2 (p q : ℕ) : Prop :=
  (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
      Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2)) ∨
    (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
      Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
    (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
      Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3))

lemma holdsP2_def (p q : ℕ) :
    HoldsP2 p q =
      ((Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2)) ∨
        (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
        (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3))) := by rfl

@[simp, grind =]
theorem holdsP2_iff (p q : ℕ) :
    HoldsP2 p q ↔
      (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2)) ∨
        (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
        (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3)) := by rfl

/-- Condition $(P_3)$ holds for $(p, q)$ when *at least one* of the nine simultaneous divisibility
pairs for $C_{p^3 q^3}$ holds (so `¬ HoldsP3 p q` expresses "none of the $(P_3)$ conditions
holds"). -/
def HoldsP3 (p q : ℕ) : Prop :=
  (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
      Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2)) ∨
    (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
      Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
    (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
      Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2)) ∨
    (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
      Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
    (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
      Nat.cyclicElementOrderSum (q ^ 2) ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
    (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
      Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
    (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
      Nat.cyclicElementOrderSum (q ^ 2) ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
    (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
      Nat.cyclicElementOrderSum (q ^ 2) ∣ Nat.cyclicElementOrderSum (p ^ 2)) ∨
    (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
      Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3))

lemma holdsP3_def (p q : ℕ) :
    HoldsP3 p q =
      ((Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2)) ∨
        (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
        (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2)) ∨
        (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
        (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
          Nat.cyclicElementOrderSum (q ^ 2) ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
        (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
        (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
          Nat.cyclicElementOrderSum (q ^ 2) ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
        (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
          Nat.cyclicElementOrderSum (q ^ 2) ∣ Nat.cyclicElementOrderSum (p ^ 2)) ∨
        (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3))) := by rfl

@[simp, grind =]
theorem holdsP3_iff (p q : ℕ) :
    HoldsP3 p q ↔
      (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2)) ∨
        (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
        (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2)) ∨
        (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
        (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
          Nat.cyclicElementOrderSum (q ^ 2) ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
        (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
        (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
          Nat.cyclicElementOrderSum (q ^ 2) ∣ Nat.cyclicElementOrderSum (p ^ 3)) ∨
        (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 3) ∧
          Nat.cyclicElementOrderSum (q ^ 2) ∣ Nat.cyclicElementOrderSum (p ^ 2)) ∨
        (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
          Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 3)) := by rfl

/-- Condition $(P_3)$ is symmetric in $(p, q)$. -/
theorem HoldsP3.symm {p q : ℕ} (h : HoldsP3 p q) : HoldsP3 q p := by
  rw [holdsP3_iff] at h ⊢
  tauto

/-- The prime pair $(p, q) = (2, 5)$ satisfies $(P_1)$ since $\psi(2) = 3 \mid 21 = \psi(5)$,
whereas $(p, q) = (3, 7)$ satisfies none of $(P_1)$
($\psi(3) = 7$, $\psi(9) = 61$, $\psi(7) = 43$, $\psi(49) = 2101$). -/
theorem holdsP1_two_five_and_not_holdsP1_three_seven :
    HoldsP1 2 5 ∧ ¬ HoldsP1 3 7 := by
  have h2 : Nat.cyclicElementOrderSum 2 = 3 := Nat.cyclicElementOrderSum_two
  have h3 : Nat.cyclicElementOrderSum 3 = 7 := Nat.cyclicElementOrderSum_three
  have h5 : Nat.cyclicElementOrderSum 5 = 21 := by
    have hm := (by decide : Nat.Prime 5).add_one_mul_cyclicElementOrderSum_pow 1
    simp only [pow_one] at hm
    omega
  have h7 : Nat.cyclicElementOrderSum 7 = 43 := by
    have hm := (by decide : Nat.Prime 7).add_one_mul_cyclicElementOrderSum_pow 1
    simp only [pow_one] at hm
    omega
  have h9 : Nat.cyclicElementOrderSum (3 ^ 2) = 61 := by
    have hm := (by decide : Nat.Prime 3).add_one_mul_cyclicElementOrderSum_pow 2
    omega
  have h49 : Nat.cyclicElementOrderSum (7 ^ 2) = 2101 := by
    have hm := (by decide : Nat.Prime 7).add_one_mul_cyclicElementOrderSum_pow 2
    omega
  refine ⟨Or.inl (by rw [h2, h5]; decide), ?_⟩
  rw [holdsP1_iff, h3, h7, h9, h49]
  decide

/-- The prime pair $(p, q) = (151, 33469)$ satisfies $\psi(151) \mid \psi(33469^2)$ and hence
$(P_1)$, with $\psi(151) = 22651$ dividing $\psi(33469^2) = 1254752212920269305$. -/
theorem holdsP1_151_33469 :
    Nat.Prime 151 ∧ Nat.Prime 33469 ∧
      Nat.cyclicElementOrderSum 151 ∣ Nat.cyclicElementOrderSum (33469 ^ 2) ∧
      HoldsP1 151 33469 := by
  have hp : Nat.Prime 151 := by norm_num
  have hq : Nat.Prime 33469 := by norm_num
  have h151 : Nat.cyclicElementOrderSum 151 = 22651 := by
    rw [← pow_one 151, cyclicElementOrderSum_prime_pow_eq hp]
    norm_num
  have h33469_sq : Nat.cyclicElementOrderSum (33469 ^ 2) = 1254752212920269305 := by
    rw [cyclicElementOrderSum_prime_pow_eq hq]
    norm_num
  have hdvd : Nat.cyclicElementOrderSum 151 ∣ Nat.cyclicElementOrderSum (33469 ^ 2) :=
    ⟨55395002998555, by rw [h151, h33469_sq]⟩
  exact ⟨hp, hq, hdvd, Or.inr (Or.inl hdvd)⟩

/-- The prime pair $(p, q) = (2, 7)$ satisfies both $(P_2)$ and $(P_3)$ via
$\psi(2^2) = 11 \mid 2101 = \psi(7^2)$ and $\psi(7) = 43 \mid 43 = \psi(2^3)$. -/
theorem holdsP2_and_holdsP3_two_seven : HoldsP2 2 7 ∧ HoldsP3 2 7 := by
  have h4 : Nat.cyclicElementOrderSum (2 ^ 2) = 11 := by
    have hm := (by decide : Nat.Prime 2).add_one_mul_cyclicElementOrderSum_pow 2
    omega
  have h8 : Nat.cyclicElementOrderSum (2 ^ 3) = 43 := by
    have hm := (by decide : Nat.Prime 2).add_one_mul_cyclicElementOrderSum_pow 3
    omega
  have h7 : Nat.cyclicElementOrderSum 7 = 43 := by
    have hm := (by decide : Nat.Prime 7).add_one_mul_cyclicElementOrderSum_pow 1
    simp only [pow_one] at hm
    omega
  have h49 : Nat.cyclicElementOrderSum (7 ^ 2) = 2101 := by
    have hm := (by decide : Nat.Prime 7).add_one_mul_cyclicElementOrderSum_pow 2
    omega
  have hpair : Nat.cyclicElementOrderSum (2 ^ 2) ∣ Nat.cyclicElementOrderSum (7 ^ 2) ∧
      Nat.cyclicElementOrderSum 7 ∣ Nat.cyclicElementOrderSum (2 ^ 3) := by
    rw [h4, h49, h7, h8]
    decide
  exact ⟨Or.inr (Or.inr hpair),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpair)))))))⟩

/-- Symmetrically, the prime pair $(p, q) = (7, 2)$ satisfies $\psi(7) \mid \psi(2^3)$ and
$\psi(2^2) \mid \psi(7^2)$, and hence satisfies $(P_3)$. -/
theorem holdsP3_seven_two :
    Nat.cyclicElementOrderSum 7 ∣ Nat.cyclicElementOrderSum (2 ^ 3) ∧
      Nat.cyclicElementOrderSum (2 ^ 2) ∣ Nat.cyclicElementOrderSum (7 ^ 2) ∧
      HoldsP3 7 2 := by
  have h4 : Nat.cyclicElementOrderSum (2 ^ 2) = 11 := by
    have hm := (by decide : Nat.Prime 2).add_one_mul_cyclicElementOrderSum_pow 2
    omega
  have h8 : Nat.cyclicElementOrderSum (2 ^ 3) = 43 := by
    have hm := (by decide : Nat.Prime 2).add_one_mul_cyclicElementOrderSum_pow 3
    omega
  have h7 : Nat.cyclicElementOrderSum 7 = 43 := by
    have hm := (by decide : Nat.Prime 7).add_one_mul_cyclicElementOrderSum_pow 1
    simp only [pow_one] at hm
    omega
  have h49 : Nat.cyclicElementOrderSum (7 ^ 2) = 2101 := by
    have hm := (by decide : Nat.Prime 7).add_one_mul_cyclicElementOrderSum_pow 2
    omega
  refine ⟨by rw [h7, h8], by rw [h4, h49]; decide, holdsP2_and_holdsP3_two_seven.2.symm⟩

end DivisibilityConditions

end Papers.arxiv_2203_00071
