module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "On
   Permutations Avoiding Partially Ordered Patterns Defined by Bipartite Graphs",
   arXiv:2204.08936, https://arxiv.org/abs/2204.08936, DOI: https://doi.org/10.37236/11199.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08936.DisjointChainsDefs
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Partially Ordered Patterns Defined by Disjoint Chains

Complete formalization of the enumerative theorems and classifications in Section 4 of Sergey
Kitaev and Artem Pyatkin, *On permutations avoiding partially
ordered patterns defined by bipartite graphs* (`arXiv:2204.08936`,
`main.tex`, lines 1094–1243), formalized under standard Lean axioms.

## Main declarations

- `k2k1First`, `k2k1Second`, `isBipartite_k2k1First`, `isBipartite_k2k1Second`,
  `k2k1First_eq_dcPattern`, `k2k1First_dual_eq_dcPattern`: the two canonical disconnected
  `3`-element bipartite partially ordered patterns `p₁` (`1 <_P 2`, isolated `3`) and `p₂`
  (`1 <_P 3`, isolated `2`) with comparability graph `K₂ ∪ K₁`.
- `existsUnique_lt_iff_comparabilityGraph_single_edge`, `mem_k2k1_symmetries_of_size_eq_three`,
  `isWilfEquivalent_k2k1_of_size_eq_three`, `isWilfEquivalent_k2k1_of_comparabilityGraph`:
  equivalence between having comparability graph `K₂ ∪ K₁` and having a unique strict
  comparability, symmetry-orbit classification of all six such `3`-element POPs under
  `{complement, dual}`, and reduction to two Wilf-equivalence classes.
- `avoidCount_k2k1First_zero`, `avoidCount_k2k1First_of_pos`, `avoidCount_k2k1Second`,
  `not_isWilfEquivalent_k2k1First_k2k1Second`: exact avoidance formulas `a₁(n) = n` (`n ≥ 1`) and
  `a₂(n) = F_n` (`Nat.fib (n + 1)`), and non-Wilf-equivalence of `k2k1First` and `k2k1Second`.
- `existsUnique_quasiAvoids_prefix`, `containsPosetPattern_disjointUnion_iff`,
  `avoidCount_disjointUnion`, `avoidEgf_disjointUnion`, `avoidCount_chainOfPerm_disjointUnion`,
  `avoidEgf_chainOfPerm_disjointUnion`, `avoidEgf_chainOfPerm_disjointUnion_eq_add_mul`:
  unique quasi-avoiding prefix decomposition, binomial-convolution formula
  `c(n) = a(n) + ∑_{i=0}^n C(n, i) a^★(i) b(n - i)`, and exponential generating function identity
  `C(X) = A(X) + B(X) A^★(X)` for adjoining a disjoint chain to an arbitrary POP.
- `mul_avoidEgf_dcPattern_of_isBipartite_of_size_eq`,
  `avoidEgf_dcPattern_of_isBipartite_of_size_eq`,
  `isWilfEquivalent_dcPattern_of_isBipartite_of_size_eq`, `avoidEgf_dcPattern`,
  `avoidEgf_dcPattern_eq_sum_mul_prod_quasiAvoidEgf`: closed-form exponential generating function
  `C(X) = (1 - (1 + (X - 1) e^X)^m) * (1 - X)⁻¹` and Wilf-equivalence of all bipartite DC POPs of
  length `2m`, general multi-chain product formula
  `A(X) = ∑_{i=0}^{m-1} A_i(X) ∏_{j < i} ((X - 1) A_j(X) + 1)`, and concrete witnesses on
  `[12, 43, 65]` and `[231, 54, 678, (11)9(10)]`.

## Source correspondence

Corresponds to Section 4 of `main.tex`
(`arXiv:2204.08936`):
- Introductory `K₂ ∪ K₁` classification and avoidance formulas (lines 1096–1120):
  `k2k1First`, `k2k1Second`, `isBipartite_k2k1First`, `isBipartite_k2k1Second`,
  `k2k1First_eq_dcPattern`, `k2k1First_dual_eq_dcPattern`, `k2k1Second_complement`,
  `isBipartite_of_existsUnique_lt`, `existsUnique_lt_iff_comparabilityGraph_single_edge`,
  `mem_k2k1_symmetries_of_size_eq_three`, `isWilfEquivalent_k2k1_of_size_eq_three`,
  `isWilfEquivalent_k2k1_of_comparabilityGraph`, `avoidCount_k2k1First_zero`,
  `avoidCount_k2k1First_of_pos`, `avoidCount_k2k1Second_add_two`, `avoidCount_k2k1Second`,
  `not_isWilfEquivalent_k2k1First_k2k1Second`.
- Theorem 4.2 and Equation (8) (, lines 1212–1223):
  `existsUnique_quasiAvoids_prefix`, `containsPosetPattern_disjointUnion_iff`,
  `avoidCount_disjointUnion`, `avoidEgf_disjointUnion`, `avoidCount_chainOfPerm_disjointUnion`,
  `avoidEgf_chainOfPerm_disjointUnion`, `avoidEgf_chainOfPerm_disjointUnion_eq_add_mul`.
- Corollary 4.3 and Wilf-equivalence of bipartite DC POPs (lines 1225–1233):
  `avoidEgf_dcPattern_bipartite`, `avoidEgf_dcPattern_bipartite_eq_mul_inv`,
  `mul_avoidEgf_dcPattern_of_isBipartite_of_size_eq`,
  `avoidEgf_dcPattern_of_isBipartite_of_size_eq`,
  `isWilfEquivalent_dcPattern_of_isBipartite_of_size_eq`.
- Theorem 4.4 (, lines 1237–1242):
  `avoidEgf_dcPattern`, `avoidEgf_dcPattern_eq_sum_mul_prod_quasiAvoidEgf`.
- Disjoint-chain examples `[12, 43, 65]` and `[231, 54, 678, (11)9(10)]` (lines 1121–1195):
  `witness_dcPattern_12_43_65_joint`, `witness_dcPattern_231_54_678_11910_not_isBipartite`.

## Formalization Notes

None. Note that in line 1119, $F_n$ denotes the combinatorial Fibonacci numbering $F_0 = 1$,
$F_1 = 1$, $F_2 = 2$, $F_3 = 3$, $F_4 = 5$, $\dots$, which equals `Nat.fib (n + 1)` under the
standard `0`-indexed convention `Nat.fib 0 = 0`, `Nat.fib 1 = 1`. Similarly, $a_1(n) = n$ holds
for all $n \ge 1$, while $a_1(0) = 1$ since the unique empty permutation avoids every nonempty POP.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section K2K1Patterns

/-- The disconnected `3`-element bipartite partially ordered pattern `p₁` on `Fin 3` with strict
relation `0 < 1` and isolated vertex `2` (1-indexed: `1 <_P 2` and isolated `3`). -/
def k2k1First : PosetPattern :=
  ofStrictRel (n := 3) (by decide) (fun a b ↦ a = 0 ∧ b = 1)
    (fun _ ⟨h0, h1⟩ ↦ absurd (h0.symm.trans h1) (by decide))
    (fun _ _ _ ⟨_, h1⟩ ⟨h2, _⟩ ↦ absurd (h1.symm.trans h2) (by decide))

/-- Explicit construction of `k2k1First` via `PosetPattern.ofStrictRel`. -/
theorem k2k1First_def :
    k2k1First =
      ofStrictRel (n := 3) (by decide) (fun a b ↦ a = 0 ∧ b = 1)
        (fun _ ⟨h0, h1⟩ ↦ absurd (h0.symm.trans h1) (by decide))
        (fun _ _ _ ⟨_, h1⟩ ⟨h2, _⟩ ↦ absurd (h1.symm.trans h2) (by decide)) := by
  rfl

/-- `k2k1First` has size `3`. -/
@[simp, grind =] theorem size_k2k1First : k2k1First.size = 3 :=
  size_ofStrictRel (by decide) _ _ _

/-- Strict order characterization of `k2k1First`: `a <_P b` iff `a.val = 0` and `b.val = 1`. -/
@[simp, grind =] theorem lt_k2k1First_iff (a b : Fin k2k1First.size) :
    k2k1First.lt a b ↔ a.val = 0 ∧ b.val = 1 :=
  (lt_ofStrictRel_iff (by decide) _ _ _ a b).trans
    ⟨fun ⟨ha, hb⟩ ↦ ⟨congrArg Fin.val ha, congrArg Fin.val hb⟩,
      fun ⟨ha, hb⟩ ↦ ⟨Fin.ext ha, Fin.ext hb⟩⟩

/-- The disconnected `3`-element bipartite partially ordered pattern `p₂` on `Fin 3` with strict
relation `0 < 2` and isolated vertex `1` (1-indexed: `1 <_P 3` and isolated `2`). -/
def k2k1Second : PosetPattern :=
  ofStrictRel (n := 3) (by decide) (fun a b ↦ a = 0 ∧ b = 2)
    (fun _ ⟨h0, h2⟩ ↦ absurd (h0.symm.trans h2) (by decide))
    (fun _ _ _ ⟨_, h1⟩ ⟨h2, _⟩ ↦ absurd (h1.symm.trans h2) (by decide))

/-- Explicit construction of `k2k1Second` via `PosetPattern.ofStrictRel`. -/
theorem k2k1Second_def :
    k2k1Second =
      ofStrictRel (n := 3) (by decide) (fun a b ↦ a = 0 ∧ b = 2)
        (fun _ ⟨h0, h2⟩ ↦ absurd (h0.symm.trans h2) (by decide))
        (fun _ _ _ ⟨_, h1⟩ ⟨h2, _⟩ ↦ absurd (h1.symm.trans h2) (by decide)) := by
  rfl

/-- `k2k1Second` has size `3`. -/
@[simp, grind =] theorem size_k2k1Second : k2k1Second.size = 3 :=
  size_ofStrictRel (by decide) _ _ _

/-- Strict order characterization of `k2k1Second`: `a <_P b` iff `a.val = 0` and `b.val = 2`. -/
@[simp, grind =] theorem lt_k2k1Second_iff (a b : Fin k2k1Second.size) :
    k2k1Second.lt a b ↔ a.val = 0 ∧ b.val = 2 :=
  (lt_ofStrictRel_iff (by decide) _ _ _ a b).trans
    ⟨fun ⟨ha, hb⟩ ↦ ⟨congrArg Fin.val ha, congrArg Fin.val hb⟩,
      fun ⟨ha, hb⟩ ↦ ⟨Fin.ext ha, Fin.ext hb⟩⟩

/-- The pattern `k2k1First` is bipartite. -/
theorem isBipartite_k2k1First : k2k1First.IsBipartite := by
  rw [isBipartite_iff_not_exists_chain_three]
  rintro ⟨a, b, c, hab, hbc⟩
  rw [lt_k2k1First_iff] at hab hbc
  exact absurd (hab.2.symm.trans hbc.1) (by decide)

/-- The pattern `k2k1Second` is bipartite. -/
theorem isBipartite_k2k1Second : k2k1Second.IsBipartite := by
  rw [isBipartite_iff_not_exists_chain_three]
  rintro ⟨a, b, c, hab, hbc⟩
  rw [lt_k2k1Second_iff] at hab hbc
  exact absurd (hab.2.symm.trans hbc.1) (by decide)

/-- `k2k1First` coincides with the disjoint-chains POP `[21, 3]` (`[perm21, perm1]`). -/
theorem k2k1First_eq_dcPattern :
    k2k1First = dcPattern [PatternPerm.perm21, PatternPerm.perm1] (List.cons_ne_nil _ _) := by
  rw [dcPattern_cons_cons, dcPattern_singleton]
  have hp21 : (chainOfPerm PatternPerm.perm21).size = 2 := by simp
  have hp1 : (chainOfPerm PatternPerm.perm1).size = 1 := by simp
  refine eq_of_size_eq_lt (by simp) fun a b ↦ ?_
  have ha3 : a.val < 3 := a.isLt.trans_eq size_k2k1First
  have hb3 : b.val < 3 := b.isLt.trans_eq size_k2k1First
  rw [lt_k2k1First_iff, lt_disjointUnion_iff]
  simp only [Fin.val_cast]
  constructor
  · rintro ⟨ha0, hb1⟩
    exact Or.inl ⟨by omega, by omega, (lt_chainOfPerm_perm21_iff _ _).mpr ⟨ha0, hb1⟩⟩
  · rintro (⟨ha, hb, hlt⟩ | ⟨ha, hb, hlt⟩)
    · exact (lt_chainOfPerm_perm21_iff _ _).mp hlt
    · have hab_eq : (⟨a.val - (chainOfPerm PatternPerm.perm21).size, by omega⟩ :
          Fin (chainOfPerm PatternPerm.perm1).size) =
          ⟨b.val - (chainOfPerm PatternPerm.perm21).size, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      exact absurd (hab_eq ▸ hlt) ((chainOfPerm PatternPerm.perm1).lt_irrefl _)

/-- `k2k1First.dual` coincides with the disjoint-chains POP `[12, 3]` (`[perm12, perm1]`). -/
theorem k2k1First_dual_eq_dcPattern :
    k2k1First.dual = dcPattern [PatternPerm.perm12, PatternPerm.perm1] (List.cons_ne_nil _ _) := by
  rw [dcPattern_cons_cons, dcPattern_singleton]
  have hp12 : (chainOfPerm PatternPerm.perm12).size = 2 := by simp
  have hp1 : (chainOfPerm PatternPerm.perm1).size = 1 := by simp
  refine eq_of_size_eq_lt (by simp) fun a b ↦ ?_
  have ha3 : a.val < 3 := a.isLt.trans_eq (by simp)
  have hb3 : b.val < 3 := b.isLt.trans_eq (by simp)
  rw [lt_dual_iff, lt_k2k1First_iff, lt_disjointUnion_iff]
  simp only [Fin.val_cast]
  constructor
  · rintro ⟨hb0, ha1⟩
    exact Or.inl ⟨by omega, by omega, (lt_chainOfPerm_perm12_iff _ _).mpr ⟨ha1, hb0⟩⟩
  · rintro (⟨ha, hb, hlt⟩ | ⟨ha, hb, hlt⟩)
    · exact (lt_chainOfPerm_perm12_iff _ _).mp hlt |>.symm
    · have hab_eq : (⟨a.val - (chainOfPerm PatternPerm.perm12).size, by omega⟩ :
          Fin (chainOfPerm PatternPerm.perm1).size) =
          ⟨b.val - (chainOfPerm PatternPerm.perm12).size, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      exact absurd (hab_eq ▸ hlt) ((chainOfPerm PatternPerm.perm1).lt_irrefl _)

/-- Label-complementation and order-duality coincide on `k2k1Second`. -/
theorem k2k1Second_complement : k2k1Second.complement = k2k1Second.dual := by
  refine eq_of_size_eq_lt (by simp) fun a b ↦ ?_
  have ha : a.val < 3 := a.isLt.trans_eq (by simp)
  have hb : b.val < 3 := b.isLt.trans_eq (by simp)
  rw [lt_complement_iff, lt_dual_iff, lt_k2k1Second_iff, lt_k2k1Second_iff]
  simp only [Fin.val_rev, Fin.val_cast, size_k2k1Second]
  omega

/-- Any POP whose strict order relation holds on a unique ordered pair of elements is bipartite. -/
theorem isBipartite_of_existsUnique_lt {p : PosetPattern}
    (huniq : ∃! q : Fin p.size × Fin p.size, p.lt q.1 q.2) :
     p.IsBipartite := by
  rcases huniq with ⟨q, _, hq⟩
  rw [isBipartite_iff_not_exists_chain_three]
  rintro ⟨a, b, c, hab, hbc⟩
  have h1 := hq (a, b) hab
  have h2 := hq (b, c) hbc
  have hab_eq : a = b := congrArg Prod.fst (h1.trans h2.symm)
  exact p.lt_irrefl a (hab_eq ▸ hab)

/-- A POP `p` has a unique comparable ordered pair `(u, v)` with `u <_P v` if and only if its
comparability graph has a single undirected edge `{u, v}` (for `p.size = 3`, `K₂ ∪ K₁`). -/
theorem existsUnique_lt_iff_comparabilityGraph_single_edge (p : PosetPattern) :
    (∃! q : Fin p.size × Fin p.size, p.lt q.1 q.2) ↔
      ∃ u v : Fin p.size, u ≠ v ∧
        ∀ x y : Fin p.size, p.comparabilityGraph.Adj x y ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  constructor
  · rintro ⟨⟨u, v⟩, huv, huniq⟩
    refine ⟨u, v, p.ne_of_lt huv, fun x y ↦ ?_⟩
    rw [comparabilityGraph_adj_iff]
    constructor
    · rintro (hxy | hyx)
      · have h := huniq (x, y) hxy
        exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · have h := huniq (y, x) hyx
        exact Or.inr ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl huv
      · exact Or.inr huv
  · rintro ⟨u, v, huv, hadj⟩
    have huv_adj : p.comparabilityGraph.Adj u v := (hadj u v).mpr (Or.inl ⟨rfl, rfl⟩)
    rw [comparabilityGraph_adj_iff] at huv_adj
    rcases huv_adj with hlt | hlt
    · refine ⟨(u, v), hlt, fun ⟨x, y⟩ hxy ↦ ?_⟩
      have h := (hadj x y).mp ((comparabilityGraph_adj_iff p x y).mpr (Or.inl hxy))
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hxy (p.lt_asymm hlt)
    · refine ⟨(v, u), hlt, fun ⟨x, y⟩ hxy ↦ ?_⟩
      have h := (hadj x y).mp ((comparabilityGraph_adj_iff p x y).mpr (Or.inl hxy))
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hxy (p.lt_asymm hlt)
      · rfl

private lemma eq_of_lt_iff_pair {p q : PosetPattern} (hp : p.size = 3) (hq : q.size = 3)
    (u v : ℕ)
    (hplt : ∀ a b : Fin p.size, p.lt a b ↔ a.val = u ∧ b.val = v)
    (hqlt : ∀ x y : Fin q.size, q.lt x y ↔ x.val = u ∧ y.val = v) :
    p = q := by
  refine eq_of_size_eq_lt (hp.trans hq.symm) fun a b ↦ ?_
  rw [hplt, hqlt]
  rfl

private lemma lt_k2k1First_complement_iff (x y : Fin k2k1First.complement.size) :
    k2k1First.complement.lt x y ↔ x.val = 2 ∧ y.val = 1 := by
  have hx : x.val < 3 := x.isLt.trans_eq (by simp)
  have hy : y.val < 3 := y.isLt.trans_eq (by simp)
  rw [lt_complement_iff, lt_k2k1First_iff]
  simp only [Fin.val_rev, Fin.val_cast, size_k2k1First]
  omega

private lemma lt_k2k1First_dual_iff (x y : Fin k2k1First.dual.size) :
    k2k1First.dual.lt x y ↔ x.val = 1 ∧ y.val = 0 := by
  rw [lt_dual_iff, lt_k2k1First_iff]
  simp only [Fin.val_cast]
  exact and_comm

private lemma lt_k2k1First_complement_dual_iff (x y : Fin k2k1First.complement.dual.size) :
    k2k1First.complement.dual.lt x y ↔ x.val = 1 ∧ y.val = 2 := by
  rw [lt_dual_iff, lt_k2k1First_complement_iff]
  simp only [Fin.val_cast]
  exact and_comm

private lemma lt_k2k1Second_dual_iff (x y : Fin k2k1Second.dual.size) :
    k2k1Second.dual.lt x y ↔ x.val = 2 ∧ y.val = 0 := by
  rw [lt_dual_iff, lt_k2k1Second_iff]
  simp only [Fin.val_cast]
  exact and_comm

/-- Every `3`-element POP whose strict order has a unique comparable pair (so its comparability
graph is `K₂ ∪ K₁`) belongs to the `{complement, dual}` symmetry orbit of either `k2k1First` or
`k2k1Second`. -/
theorem mem_k2k1_symmetries_of_size_eq_three {p : PosetPattern} (hsz : p.size = 3)
    (huniq : ∃! q : Fin p.size × Fin p.size, p.lt q.1 q.2) :
    p ∈ ({k2k1First, k2k1First.complement, k2k1First.dual, k2k1First.complement.dual} :
        Set PosetPattern) ∨
      p ∈ ({k2k1Second, k2k1Second.dual} : Set PosetPattern) := by
  rcases huniq with ⟨⟨a₀, b₀⟩, hlt₀, huniq₀⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin 3, a₀.cast hsz = u := ⟨a₀.cast hsz, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin 3, b₀.cast hsz = v := ⟨b₀.cast hsz, rfl⟩
  have huv : u ≠ v := by
    rw [← hu, ← hv]
    exact (Fin.cast_injective hsz).ne (p.ne_of_lt hlt₀)
  have hplt : ∀ a b : Fin p.size, p.lt a b ↔ a.val = u.val ∧ b.val = v.val := fun a b ↦ by
    rw [← hu, ← hv]
    refine ⟨fun hab ↦ ?_, fun ⟨hau, hbv⟩ ↦ ?_⟩
    · have heq := huniq₀ (a, b) hab
      exact ⟨congrArg (Fin.val ∘ Prod.fst) heq, congrArg (Fin.val ∘ Prod.snd) heq⟩
    · rw [Fin.ext hau, Fin.ext hbv]
      exact hlt₀
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · exact Or.inl (by simp [eq_of_lt_iff_pair hsz size_k2k1First 0 1 hplt lt_k2k1First_iff])
  · exact Or.inr (by simp [eq_of_lt_iff_pair hsz size_k2k1Second 0 2 hplt lt_k2k1Second_iff])
  · exact Or.inl (by simp [eq_of_lt_iff_pair hsz (by simp) 1 0 hplt lt_k2k1First_dual_iff])
  · exact absurd rfl huv
  · exact Or.inl (by
      simp [eq_of_lt_iff_pair hsz (by simp) 1 2 hplt lt_k2k1First_complement_dual_iff])
  · exact Or.inr (by simp [eq_of_lt_iff_pair hsz (by simp) 2 0 hplt lt_k2k1Second_dual_iff])
  · exact Or.inl (by simp [eq_of_lt_iff_pair hsz (by simp) 2 1 hplt lt_k2k1First_complement_iff])
  · exact absurd rfl huv

/-- Every `3`-element POP with a single strict comparability is Wilf-equivalent to either
`k2k1First` or `k2k1Second`. -/
theorem isWilfEquivalent_k2k1_of_size_eq_three {p : PosetPattern} (hsz : p.size = 3)
    (huniq : ∃! q : Fin p.size × Fin p.size, p.lt q.1 q.2) :
    p.IsWilfEquivalent k2k1First ∨ p.IsWilfEquivalent k2k1Second := by
  rcases mem_k2k1_symmetries_of_size_eq_three hsz huniq with h1 | h2
  · left
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rcases h1 with rfl | rfl | rfl | rfl
    · exact IsWilfEquivalent.refl _
    · exact (isWilfEquivalent_complement _).symm
    · exact (isWilfEquivalent_dual _).symm
    · exact (isWilfEquivalent_dual _).symm.trans (isWilfEquivalent_complement _).symm
  · right
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
    rcases h2 with rfl | rfl
    · exact IsWilfEquivalent.refl _
    · exact (isWilfEquivalent_dual _).symm

/-- Every `3`-element POP whose comparability graph is `K₂ ∪ K₁` (a single edge plus one isolated
vertex) is Wilf-equivalent to either `k2k1First` or `k2k1Second`. -/
theorem isWilfEquivalent_k2k1_of_comparabilityGraph {p : PosetPattern} (hsz : p.size = 3)
    (hgraph : ∃ u v : Fin p.size, u ≠ v ∧
      ∀ x y : Fin p.size, p.comparabilityGraph.Adj x y ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    p.IsWilfEquivalent k2k1First ∨ p.IsWilfEquivalent k2k1Second :=
  isWilfEquivalent_k2k1_of_size_eq_three hsz
    ((existsUnique_lt_iff_comparabilityGraph_single_edge p).mpr hgraph)

/-- A permutation `ω : Equiv.Perm (Fin (m + 1))` avoids `k2k1First` if and only if deleting its
last position yields the strictly decreasing permutation `Fin.revPerm`. -/
theorem avoidsPosetPattern_k2k1First_succ_iff {m : ℕ} (ω : Equiv.Perm (Fin (m + 1))) :
    ω.AvoidsPosetPattern k2k1First ↔ ω.deletePos (Fin.last m) = Fin.revPerm := by
  constructor
  · intro havoid
    have hanti : ∀ x y : Fin m, x < y → ω y.castSucc < ω x.castSucc := fun x y hxy ↦ by
      by_contra hle
      have hlt : ω x.castSucc < ω y.castSucc :=
        lt_of_le_of_ne (not_lt.mp hle)
          (ω.injective.ne ((Fin.castSucc_lt_castSucc_iff.mpr hxy).ne))
      let f : Fin k2k1First.size → Fin (m + 1) :=
        fun a ↦ if a.val = 0 then x.castSucc else if a.val = 1 then y.castSucc else Fin.last m
      have hsm : StrictMono f := fun a b hab ↦ by
        have ha : a.val < 3 := a.isLt.trans_eq size_k2k1First
        have hb : b.val < 3 := b.isLt.trans_eq size_k2k1First
        have hab_val : a.val < b.val := hab
        rcases (show (a.val = 0 ∧ b.val = 1) ∨ (a.val = 0 ∧ b.val = 2) ∨
            (a.val = 1 ∧ b.val = 2) by omega) with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
        · simp [f, h0, h1, Fin.castSucc_lt_castSucc_iff.mpr hxy]
        · simp [f, h0, h2, (Fin.castSucc_lt_castSucc_iff.mpr hxy).trans (Fin.castSucc_lt_last y)]
        · simp [f, h1, h2, Fin.castSucc_lt_last y]
      refine (ω.avoidsPosetPattern_iff k2k1First).mp havoid
        ((ω.containsPosetPattern_iff k2k1First).mpr ⟨OrderEmbedding.ofStrictMono f hsm, ?_⟩)
      rw [isEmbedding_def]
      intro a b hab
      rcases (lt_k2k1First_iff a b).mp hab with ⟨ha0, hb1⟩
      change ω (f a) < ω (f b)
      simpa [f, ha0, hb1] using hlt
    refine IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun i j ↦ ?_
    rw [Equiv.Perm.deletePos_lt_iff, Fin.succAbove_last, Fin.revPerm_apply, Fin.revPerm_apply,
      Fin.rev_lt_rev]
    refine ⟨fun hij ↦ ?_, hanti j i⟩
    rcases lt_trichotomy j i with hji | rfl | hji
    · exact hji
    · exact absurd hij (_root_.lt_irrefl _)
    · exact absurd (hanti i j hji) (_root_.lt_asymm hij)
  · intro hrev
    rw [Equiv.Perm.avoidsPosetPattern_iff, Equiv.Perm.containsPosetPattern_iff]
    rintro ⟨e, he⟩
    rw [isEmbedding_def] at he
    let z0 : Fin k2k1First.size := ⟨0, by simp⟩
    let z1 : Fin k2k1First.size := ⟨1, by simp⟩
    let z2 : Fin k2k1First.size := ⟨2, by simp⟩
    have he01 : (e z0).val < (e z1).val := e.strictMono (Fin.lt_def.mpr (by decide))
    have he12 : (e z1).val < (e z2).val := e.strictMono (Fin.lt_def.mpr (by decide))
    have he2 : (e z2).val < m + 1 := (e z2).isLt
    let i : Fin m := ⟨(e z0).val, by omega⟩
    let j : Fin m := ⟨(e z1).val, by omega⟩
    have hlt_val : ω i.castSucc < ω j.castSucc := by
      rw [show i.castSucc = e z0 from Fin.ext rfl, show j.castSucc = e z1 from Fin.ext rfl]
      exact he z0 z1 (by simp [z0, z1])
    have hdel : ω.deletePos (Fin.last m) i < ω.deletePos (Fin.last m) j := by
      rwa [Equiv.Perm.deletePos_lt_iff, Fin.succAbove_last]
    rw [hrev, Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev] at hdel
    exact _root_.lt_asymm he01 hdel

/-- The empty permutation avoids `k2k1First`. -/
theorem avoidCount_k2k1First_zero : k2k1First.avoidCount 0 = 1 :=
  avoidCount_zero k2k1First

/-- For every `n ≥ 1`, exactly `n` permutations in `Equiv.Perm (Fin n)` avoid `k2k1First`. -/
theorem avoidCount_k2k1First_of_pos {n : ℕ} (hn : 1 ≤ n) :
    k2k1First.avoidCount n = n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [avoidCount_eq_card_filter_of_iff k2k1First (m + 1) avoidsPosetPattern_k2k1First_succ_iff]
    refine Eq.trans (Finset.card_bij (fun ω _ ↦ ω (Fin.last m))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_) (by simp)
    · intro ω₁ h₁ ω₂ h₂ hval
      have hd₁ : ω₁.deletePos (Fin.last m) = Fin.revPerm := (Finset.mem_filter.mp h₁).2
      have hd₂ : ω₂.deletePos (Fin.last m) = Fin.revPerm := (Finset.mem_filter.mp h₂).2
      exact (Equiv.Perm.deletePosEquiv m (Fin.last m)).injective
        (by simp only [Equiv.Perm.deletePosEquiv_apply, hd₁, hd₂, hval])
    · intro v _
      refine ⟨Equiv.Perm.insertPosVal (Fin.last m) v Fin.revPerm, ?_,
        Equiv.Perm.insertPosVal_self _ _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.Perm.deletePos_insertPosVal]

/-- A permutation `ω : Equiv.Perm (Fin n)` avoids `k2k1Second` if and only if `ω k < ω i` whenever
`i` and `k` are separated by at least one intermediate position (`i.val + 2 ≤ k.val`). -/
theorem avoidsPosetPattern_k2k1Second_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPosetPattern k2k1Second ↔
      ∀ i k : Fin n, i.val + 2 ≤ k.val → ω k < ω i := by
  constructor
  · intro havoid i k hik
    by_contra hle
    have hik_ne : i ≠ k := fun heq ↦ by have := congrArg Fin.val heq; omega
    have hlt : ω i < ω k := lt_of_le_of_ne (not_lt.mp hle) (ω.injective.ne hik_ne)
    let j : Fin n := ⟨i.val + 1, by have := k.isLt; omega⟩
    have hij : i < j := Fin.lt_def.mpr (by dsimp only [j]; omega)
    have hjk : j < k := Fin.lt_def.mpr (by dsimp only [j]; omega)
    let f : Fin k2k1Second.size → Fin n :=
      fun a ↦ if a.val = 0 then i else if a.val = 1 then j else k
    have hsm : StrictMono f := fun a b hab ↦ by
      have ha : a.val < 3 := a.isLt.trans_eq size_k2k1Second
      have hb : b.val < 3 := b.isLt.trans_eq size_k2k1Second
      have hab_val : a.val < b.val := hab
      rcases (show (a.val = 0 ∧ b.val = 1) ∨ (a.val = 0 ∧ b.val = 2) ∨
          (a.val = 1 ∧ b.val = 2) by omega) with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
      · simp [f, h0, h1, hij]
      · simp [f, h0, h2, hij.trans hjk]
      · simp [f, h1, h2, hjk]
    refine (ω.avoidsPosetPattern_iff k2k1Second).mp havoid
      ((ω.containsPosetPattern_iff k2k1Second).mpr ⟨OrderEmbedding.ofStrictMono f hsm, ?_⟩)
    rw [isEmbedding_def]
    intro a b hab
    rcases (lt_k2k1Second_iff a b).mp hab with ⟨ha0, hb2⟩
    change ω (f a) < ω (f b)
    simpa [f, ha0, hb2] using hlt
  · intro hgap
    rw [Equiv.Perm.avoidsPosetPattern_iff, Equiv.Perm.containsPosetPattern_iff]
    rintro ⟨e, he⟩
    rw [isEmbedding_def] at he
    let z0 : Fin k2k1Second.size := ⟨0, by simp⟩
    let z1 : Fin k2k1Second.size := ⟨1, by simp⟩
    let z2 : Fin k2k1Second.size := ⟨2, by simp⟩
    have he01 : (e z0).val < (e z1).val := e.strictMono (Fin.lt_def.mpr (by decide))
    have he12 : (e z1).val < (e z2).val := e.strictMono (Fin.lt_def.mpr (by decide))
    have hlt_02 : ω (e z0) < ω (e z2) := he z0 z2 (by simp [z0, z2])
    exact _root_.lt_asymm hlt_02 (hgap (e z0) (e z2) (by omega))

private lemma k2k1Second_pos_zero_or_zero_one {m : ℕ} {ω : Equiv.Perm (Fin (m + 2))}
    (h : ω.AvoidsPosetPattern k2k1Second) :
    ω 0 = Fin.last (m + 1) ∨ (ω 0 = ⟨m, by omega⟩ ∧ ω 1 = Fin.last (m + 1)) := by
  have hgap := (avoidsPosetPattern_k2k1Second_iff ω).mp h
  let p := ω.symm (Fin.last (m + 1))
  have hp_val : ω p = Fin.last (m + 1) := ω.apply_symm_apply _
  have hp_lt2 : p.val < 2 := by
    by_contra hp2
    have hlt := hgap 0 p (by simp only [Fin.val_zero]; omega)
    rw [hp_val, Fin.lt_def, Fin.val_last] at hlt
    have := (ω 0).isLt; omega
  rcases (show p.val = 0 ∨ p.val = 1 by omega) with hp0 | hp1
  · exact Or.inl ((show p = 0 from Fin.ext hp0) ▸ hp_val)
  · right
    have hω1 : ω 1 = Fin.last (m + 1) := (show p = 1 from Fin.ext hp1) ▸ hp_val
    let q := ω.symm ⟨m, by omega⟩
    have hq_val : ω q = ⟨m, by omega⟩ := ω.apply_symm_apply _
    have hq_ne1 : q.val ≠ 1 := fun hq1 ↦ by
      have : (⟨m, by omega⟩ : Fin (m + 2)).val = (Fin.last (m + 1)).val := by
        rw [← hq_val, show q = 1 from Fin.ext hq1, hω1]
      simp only [Fin.val_last] at this; omega
    have hq_lt2 : q.val < 2 := by
      by_contra hq2
      have hlt := hgap 0 q (by simp only [Fin.val_zero]; omega)
      rw [hq_val, Fin.lt_def] at hlt
      change m < (ω 0).val at hlt
      have h0_lt := (ω 0).isLt
      have h0_eq : ω 0 = Fin.last (m + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
      have h01 : (0 : Fin (m + 2)).val = (1 : Fin (m + 2)).val :=
        congrArg Fin.val (ω.injective (h0_eq.trans hω1.symm))
      simp only [Fin.val_zero, Fin.val_one] at h01; omega
    exact ⟨(show q = 0 from Fin.ext (by change q.val = 0; omega)) ▸ hq_val, hω1⟩

private lemma avoidsPosetPattern_k2k1Second_insert_last {n : ℕ}
    (π : Equiv.Perm (Fin (n + 1))) (hπ : π.AvoidsPosetPattern k2k1Second) :
    (Equiv.Perm.insertPosVal 0 (Fin.last (n + 1)) π).AvoidsPosetPattern k2k1Second := by
  let ω := Equiv.Perm.insertPosVal 0 (Fin.last (n + 1)) π
  have hgap_π := (avoidsPosetPattern_k2k1Second_iff π).mp hπ
  rw [avoidsPosetPattern_k2k1Second_iff]
  intro i k hik
  have hk_ne : k ≠ 0 := fun hk0 ↦ by subst hk0; simp only [Fin.val_zero] at hik; omega
  obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk_ne
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : ω 0 = Fin.last (n + 1) := Equiv.Perm.insertPosVal_self _ _ _
    have hne : ω ((0 : Fin (n + 2)).succAbove k') ≠ ω 0 :=
      ω.injective.ne (Fin.succAbove_ne 0 k')
    rw [h0] at hne ⊢
    exact lt_of_le_of_ne (Fin.le_last _) hne
  · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi0
    have hdel : ω.deletePos 0 = π := Equiv.Perm.deletePos_insertPosVal _ _ _
    rw [← Equiv.Perm.deletePos_lt_iff, hdel]
    refine hgap_π i' k' ?_
    simp only [Fin.succAbove_zero, Fin.val_succ] at hik; omega

private lemma succAbove_penultimate_last (m : ℕ) :
    (⟨m, by omega⟩ : Fin (m + 2)).succAbove (Fin.last m) = Fin.last (m + 1) := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
  split_ifs with h
  · omega
  · rfl

private lemma avoidsPosetPattern_k2k1Second_insert_pair {m : ℕ}
    (τ : Equiv.Perm (Fin m)) (hτ : τ.AvoidsPosetPattern k2k1Second) :
    (Equiv.Perm.insertPosVal 0 ⟨m, by omega⟩
      (Equiv.Perm.insertPosVal 0 (Fin.last m) τ)).AvoidsPosetPattern k2k1Second := by
  let π := Equiv.Perm.insertPosVal 0 (Fin.last m) τ
  let ω := Equiv.Perm.insertPosVal 0 ⟨m, by omega⟩ π
  have hgap_τ := (avoidsPosetPattern_k2k1Second_iff τ).mp hτ
  have hω0 : ω 0 = ⟨m, by omega⟩ := Equiv.Perm.insertPosVal_self _ _ _
  have hω1 : ω 1 = Fin.last (m + 1) := by
    have h1 : (1 : Fin (m + 2)) = (0 : Fin (m + 2)).succAbove 0 := rfl
    rw [h1, Equiv.Perm.insertPosVal_succAbove, Equiv.Perm.insertPosVal_self]
    exact succAbove_penultimate_last m
  rw [avoidsPosetPattern_k2k1Second_iff]
  intro i k hik
  by_cases hi0 : i = 0
  · subst hi0
    simp only [Fin.val_zero] at hik
    have hk0 : k ≠ 0 := fun h ↦ by subst h; simp only [Fin.val_zero] at hik; omega
    have hk1 : k ≠ 1 := fun h ↦ by subst h; simp only [Fin.val_one] at hik; omega
    have hne0 : (ω k).val ≠ m := fun hm ↦ hk0 (ω.injective (Fin.ext (by rw [hm, hω0])))
    have hne1 : (ω k).val ≠ m + 1 := fun hm1 ↦
      hk1 (ω.injective (Fin.ext (by rw [hm1, hω1, Fin.val_last])))
    have hk_lt := (ω k).isLt
    rw [hω0, Fin.lt_def]; change (ω k).val < m; omega
  · by_cases hi1 : i = 1
    · subst hi1
      have hk1 : k ≠ 1 := fun h ↦ by subst h; omega
      have hne1 : ω k ≠ ω 1 := ω.injective.ne hk1
      rw [hω1] at hne1 ⊢
      exact lt_of_le_of_ne (Fin.le_last _) hne1
    · have hk0 : k ≠ 0 := fun h ↦ by subst h; simp only [Fin.val_zero] at hik; omega
      obtain ⟨i₁, rfl⟩ := Fin.exists_succAbove_eq hi0
      obtain ⟨k₁, rfl⟩ := Fin.exists_succAbove_eq hk0
      have hi₁0 : i₁ ≠ 0 := fun h ↦ hi1 (by subst h; rfl)
      have hk₁0 : k₁ ≠ 0 := fun h ↦ by
        subst h; simp only [Fin.succAbove_zero, Fin.val_succ, Fin.val_zero] at hik; omega
      obtain ⟨i₂, rfl⟩ := Fin.exists_succAbove_eq hi₁0
      obtain ⟨k₂, rfl⟩ := Fin.exists_succAbove_eq hk₁0
      have hd1 : ω.deletePos 0 = π := Equiv.Perm.deletePos_insertPosVal _ _ _
      have hd2 : π.deletePos 0 = τ := Equiv.Perm.deletePos_insertPosVal _ _ _
      rw [← Equiv.Perm.deletePos_lt_iff, hd1, ← Equiv.Perm.deletePos_lt_iff, hd2]
      refine hgap_τ i₂ k₂ ?_
      simp only [Fin.succAbove_zero, Fin.val_succ] at hik; omega

/-- Fibonacci recurrence for the number of permutations avoiding `k2k1Second`. -/
theorem avoidCount_k2k1Second_add_two (m : ℕ) :
    k2k1Second.avoidCount (m + 2) =
      k2k1Second.avoidCount (m + 1) + k2k1Second.avoidCount m := by
  classical
  let S := k2k1Second.avoidFinset (m + 2)
  let S₁ := S.filter fun ω : Equiv.Perm (Fin (m + 2)) ↦ ω 0 = Fin.last (m + 1)
  let S₂ := S.filter fun ω : Equiv.Perm (Fin (m + 2)) ↦ ω 0 ≠ Fin.last (m + 1)
  have hpart : S = S₁ ∪ S₂ := (Finset.filter_union_filter_not_eq _ S).symm
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter_filter_not S S _
  have hcard₁ : S₁.card = k2k1Second.avoidCount (m + 1) := by
    rw [avoidCount_def]
    refine Finset.card_bij (fun ω _ ↦ ω.deletePos 0) ?_ ?_ ?_
    · intro ω hω
      rw [mem_avoidFinset]
      exact (mem_avoidFinset.mp (Finset.mem_filter.mp hω).1).deletePos 0
    · intro ω₁ h₁ ω₂ h₂ hd
      have hv₁ := (Finset.mem_filter.mp h₁).2
      have hv₂ := (Finset.mem_filter.mp h₂).2
      exact (Equiv.Perm.deletePosEquiv (m + 1) 0).injective
        (by simp only [Equiv.Perm.deletePosEquiv_apply, hd, hv₁, hv₂])
    · intro π hπ
      refine ⟨Equiv.Perm.insertPosVal 0 (Fin.last (m + 1)) π, ?_,
        Equiv.Perm.deletePos_insertPosVal _ _ _⟩
      refine Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (avoidsPosetPattern_k2k1Second_insert_last π (mem_avoidFinset.mp hπ)),
        Equiv.Perm.insertPosVal_self _ _ _⟩
  have hcard₂ : S₂.card = k2k1Second.avoidCount m := by
    rw [avoidCount_def]
    refine Finset.card_bij (fun ω _ ↦ (ω.deletePos 0).deletePos 0) ?_ ?_ ?_
    · intro ω hω
      rw [mem_avoidFinset]
      exact ((mem_avoidFinset.mp (Finset.mem_filter.mp hω).1).deletePos 0).deletePos 0
    · intro ω₁ h₁ ω₂ h₂ hd
      rcases Finset.mem_filter.mp h₁ with ⟨hω₁, hne₁⟩
      rcases Finset.mem_filter.mp h₂ with ⟨hω₂, hne₂⟩
      rcases (k2k1Second_pos_zero_or_zero_one (mem_avoidFinset.mp hω₁)).resolve_left hne₁ with
        ⟨h₁0, h₁1⟩
      rcases (k2k1Second_pos_zero_or_zero_one (mem_avoidFinset.mp hω₂)).resolve_left hne₂ with
        ⟨h₂0, h₂1⟩
      have hd₁0 : (ω₁.deletePos 0) 0 = Fin.last m :=
        (Fin.strictMono_succAbove (ω₁ 0)).injective
          (by rw [Equiv.Perm.succAbove_deletePos, Fin.succAbove_zero, Fin.succ_zero_eq_one,
                h₁1, h₁0]; exact (succAbove_penultimate_last m).symm)
      have hd₂0 : (ω₂.deletePos 0) 0 = Fin.last m :=
        (Fin.strictMono_succAbove (ω₂ 0)).injective
          (by rw [Equiv.Perm.succAbove_deletePos, Fin.succAbove_zero, Fin.succ_zero_eq_one,
                h₂1, h₂0]; exact (succAbove_penultimate_last m).symm)
      have hdel_eq : ω₁.deletePos 0 = ω₂.deletePos 0 :=
        (Equiv.Perm.deletePosEquiv m 0).injective
          (by simp only [Equiv.Perm.deletePosEquiv_apply, hd, hd₁0, hd₂0])
      exact (Equiv.Perm.deletePosEquiv (m + 1) 0).injective
        (by simp only [Equiv.Perm.deletePosEquiv_apply, hdel_eq, h₁0, h₂0])
    · intro τ hτ
      let ω := Equiv.Perm.insertPosVal 0 ⟨m, by omega⟩
        (Equiv.Perm.insertPosVal 0 (Fin.last m) τ)
      refine ⟨ω, Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr
        (avoidsPosetPattern_k2k1Second_insert_pair τ (mem_avoidFinset.mp hτ)), ?_⟩, ?_⟩
      · rw [Equiv.Perm.insertPosVal_self]
        intro heq; have := congrArg Fin.val heq; simp only [Fin.val_last] at this; omega
      · simp only [ω, Equiv.Perm.deletePos_insertPosVal]
  rw [avoidCount_def, show k2k1Second.avoidFinset (m + 2) = S from rfl, hpart,
    Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂]

/-- For every `n : ℕ`, the number of `n`-permutations avoiding `k2k1Second` equals the Fibonacci
number `Nat.fib (n + 1)`. -/
theorem avoidCount_k2k1Second (n : ℕ) : k2k1Second.avoidCount n = Nat.fib (n + 1) := by
  match n with
  | 0 => simp
  | 1 => rw [avoidCount_of_lt (by simp)]; rfl
  | m + 2 =>
    rw [avoidCount_k2k1Second_add_two, avoidCount_k2k1Second m, avoidCount_k2k1Second (m + 1)]
    exact (Nat.add_comm _ _).trans (@Nat.fib_add_two (m + 1)).symm

/-- The `K₂ ∪ K₁` patterns `k2k1First` and `k2k1Second` are not Wilf-equivalent (witnessed at
length `n = 4`, where `4 ≠ 5`). -/
theorem not_isWilfEquivalent_k2k1First_k2k1Second :
    ¬ k2k1First.IsWilfEquivalent k2k1Second := by
  rw [isWilfEquivalent_def]
  intro h
  have h4 := h 4
  rw [avoidCount_k2k1First_of_pos (by decide), avoidCount_k2k1Second] at h4
  exact absurd h4 (by decide)

end K2K1Patterns

section DisjointUnionDecomposition

private lemma blockStandardize_zero_self {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.blockStandardize 0 n (by omega) = ω :=
  IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun i j ↦ by
    rw [Equiv.Perm.blockStandardize_lt_iff]
    exact iff_of_eq (congrArg₂ (· < ·)
      (congrArg ω (Fin.ext (Nat.zero_add i.val)))
      (congrArg ω (Fin.ext (Nat.zero_add j.val))))

/-- Whenever `ω : Equiv.Perm (Fin n)` contains a POP `p`, there is a unique prefix length `i`
whose prefix standardization `ω.blockStandardize 0 i _` quasi-avoids `p`. -/
theorem existsUnique_quasiAvoids_prefix {n : ℕ} {ω : Equiv.Perm (Fin n)} {p : PosetPattern}
    (h : ω.ContainsPosetPattern p) :
    ∃! i : ℕ, ∃ hi : i ≤ n, QuasiAvoidsPosetPattern (ω.blockStandardize 0 i (by omega)) p := by
  classical
  have hex : ∃ i : ℕ, ∃ hi : i ≤ n,
      (ω.blockStandardize 0 i (by omega)).ContainsPosetPattern p :=
    ⟨n, le_rfl, by simpa only [blockStandardize_zero_self] using h⟩
  let m := Nat.find hex
  rcases Nat.find_spec hex with ⟨hm_le, hm_con⟩
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    exact ((ω.blockStandardize 0 m (by omega)).avoidsPosetPattern_iff p).mp
      ((ω.blockStandardize 0 m (by omega)).avoidsPosetPattern_of_lt (hm0 ▸ p.size_pos)) hm_con
  have hm_prev : (ω.blockStandardize 0 (m - 1) (by omega)).AvoidsPosetPattern p := by
    rw [Equiv.Perm.avoidsPosetPattern_iff]
    intro hc
    have hle : m ≤ m - 1 := Nat.find_le ⟨by omega, hc⟩
    omega
  refine ⟨m, ⟨hm_le, (quasiAvoidsPosetPattern_iff _ p).mpr ⟨hm_con, ?_⟩⟩, ?_⟩
  · rw [Equiv.Perm.blockStandardize_blockStandardize]
    exact hm_prev
  · rintro i ⟨hi, hi_qa⟩
    rcases (quasiAvoidsPosetPattern_iff _ p).mp hi_qa with ⟨hi_con, hi_prev⟩
    rw [Equiv.Perm.blockStandardize_blockStandardize] at hi_prev
    have hm_le_i : m ≤ i := Nat.find_le ⟨hi, hi_con⟩
    by_contra hne
    have hm_le_prev : m ≤ i - 1 := by omega
    have hsub_m : (ω.blockStandardize 0 (i - 1) (by omega)).blockStandardize 0 m (by omega) =
        ω.blockStandardize 0 m (by omega) := by
      rw [Equiv.Perm.blockStandardize_blockStandardize]
    have hcon_prev : (ω.blockStandardize 0 (i - 1) (by omega)).ContainsPosetPattern p :=
      (hsub_m.symm ▸ hm_con).of_blockStandardize
    exact ((ω.blockStandardize 0 (i - 1) (by omega)).avoidsPosetPattern_iff p).mp
      hi_prev hcon_prev

private def joinEmbFun {p q : PosetPattern} {n k : ℕ} (hk : k ≤ n)
    (e₁ : Fin p.size ↪o Fin k) (e₂ : Fin q.size ↪o Fin (n - k))
    (x : Fin (disjointUnion p q).size) : Fin n :=
  if hx : x.val < p.size then ⟨(e₁ ⟨x.val, hx⟩).val, by omega⟩
  else
    have hx' := Nat.lt_of_lt_of_eq x.isLt (size_disjointUnion p q)
    ⟨k + (e₂ ⟨x.val - p.size, by omega⟩).val,
      by have := (e₂ ⟨x.val - p.size, by omega⟩).isLt; omega⟩

private def joinEmb {p q : PosetPattern} {n k : ℕ} (hk : k ≤ n)
    (e₁ : Fin p.size ↪o Fin k) (e₂ : Fin q.size ↪o Fin (n - k)) :
    Fin (disjointUnion p q).size ↪o Fin n :=
  let hsz := size_disjointUnion p q
  OrderEmbedding.ofStrictMono (joinEmbFun hk e₁ e₂) fun a b hab ↦ by
    have ha := Nat.lt_of_lt_of_eq a.isLt hsz
    have hb := Nat.lt_of_lt_of_eq b.isLt hsz
    have hlt : a.val < b.val := hab
    dsimp only [joinEmbFun]
    split_ifs with ha1 hb1 hb1
    · exact e₁.strictMono (Fin.lt_def.mpr hlt)
    · have := (e₁ ⟨a.val, ha1⟩).isLt; simp only [Fin.lt_def]; omega
    · omega
    · simp only [Fin.lt_def]
      have h2 := e₂.strictMono (Fin.lt_def.mpr (by dsimp only; omega) :
        (⟨a.val - p.size, by omega⟩ : Fin q.size) < ⟨b.val - p.size, by omega⟩)
      rw [Fin.lt_def] at h2; omega

private lemma contains_disjointUnion_of_split {p q : PosetPattern} {n k : ℕ} (hk : k ≤ n)
    {ω : Equiv.Perm (Fin n)}
    (hp : (ω.blockStandardize 0 k (by omega)).ContainsPosetPattern p)
    (hq : (ω.blockStandardize k (n - k) (by omega)).ContainsPosetPattern q) :
    ω.ContainsPosetPattern (disjointUnion p q) := by
  rcases (Equiv.Perm.containsPosetPattern_iff _ p).mp hp with ⟨e₁, he₁⟩
  rcases (Equiv.Perm.containsPosetPattern_iff _ q).mp hq with ⟨e₂, he₂⟩
  rw [isEmbedding_def] at he₁ he₂
  refine (ω.containsPosetPattern_iff (disjointUnion p q)).mpr
    ⟨joinEmb hk e₁ e₂, (isEmbedding_def _ ω _).mpr fun a b hab ↦ ?_⟩
  rw [lt_disjointUnion_iff] at hab
  rcases hab with ⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩
  · have h1 := he₁ ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab
    rw [Equiv.Perm.blockStandardize_lt_iff] at h1
    change ω (joinEmbFun hk e₁ e₂ a) < ω (joinEmbFun hk e₁ e₂ b)
    simpa only [joinEmbFun, ha, hb, ↓reduceDIte, Nat.zero_add] using h1
  · have hna : ¬ a.val < p.size := not_lt_of_ge ha
    have hnb : ¬ b.val < p.size := not_lt_of_ge hb
    have hsz := size_disjointUnion p q
    have ha_lt := Nat.lt_of_lt_of_eq a.isLt hsz
    have hb_lt := Nat.lt_of_lt_of_eq b.isLt hsz
    have h2 := he₂ ⟨a.val - p.size, by omega⟩ ⟨b.val - p.size, by omega⟩ hab
    rw [Equiv.Perm.blockStandardize_lt_iff] at h2
    change ω (joinEmbFun hk e₁ e₂ a) < ω (joinEmbFun hk e₁ e₂ b)
    simpa only [joinEmbFun, hna, hnb, ↓reduceDIte] using h2

private lemma split_of_contains_disjointUnion {p q : PosetPattern} {n : ℕ} {ω : Equiv.Perm (Fin n)}
    (h : ω.ContainsPosetPattern (disjointUnion p q)) :
    ∃ k : ℕ, ∃ hk : k ≤ n,
      (ω.blockStandardize 0 k (by omega)).ContainsPosetPattern p ∧
        (ω.blockStandardize k (n - k) (by omega)).ContainsPosetPattern q := by
  rcases (ω.containsPosetPattern_iff (disjointUnion p q)).mp h with ⟨e, he⟩
  rw [isEmbedding_def] at he
  have hsz : (disjointUnion p q).size = p.size + q.size := size_disjointUnion p q
  let lastP : Fin (disjointUnion p q).size := ⟨p.size - 1, by have := p.size_pos; rw [hsz]; omega⟩
  let k : ℕ := (e lastP).val + 1
  have hk : k ≤ n := (e lastP).isLt
  refine ⟨k, hk, ?_, ?_⟩
  · let g₁ : Fin p.size → Fin k := fun a ↦ ⟨(e ⟨a.val, by rw [hsz]; omega⟩).val, by
      have ha_le : (⟨a.val, by rw [hsz]; omega⟩ : Fin (disjointUnion p q).size) ≤ lastP := by
        change a.val ≤ p.size - 1; omega
      exact Nat.lt_succ_of_le (e.monotone ha_le)⟩
    let e₁ : Fin p.size ↪o Fin k :=
      OrderEmbedding.ofStrictMono g₁ fun a b hab ↦ e.strictMono (Fin.lt_def.mpr hab)
    refine (Equiv.Perm.containsPosetPattern_iff _ p).mpr
      ⟨e₁, (isEmbedding_def _ _ e₁).mpr fun a b hab ↦ ?_⟩
    rw [Equiv.Perm.blockStandardize_lt_iff]
    have hpq : (disjointUnion p q).lt ⟨a.val, by rw [hsz]; omega⟩
        ⟨b.val, by rw [hsz]; omega⟩ :=
      (lt_disjointUnion_iff p q _ _).mpr (Or.inl ⟨a.isLt, b.isLt, hab⟩)
    rw [show (⟨0 + (e₁ a).val, by omega⟩ : Fin n) = e ⟨a.val, by rw [hsz]; omega⟩ from
          Fin.ext (Nat.zero_add _),
        show (⟨0 + (e₁ b).val, by omega⟩ : Fin n) = e ⟨b.val, by rw [hsz]; omega⟩ from
          Fin.ext (Nat.zero_add _)]
    exact he _ _ hpq
  · have hkc : ∀ c : Fin q.size, k ≤ (e ⟨p.size + c.val, by rw [hsz]; omega⟩).val := fun c ↦
      e.strictMono (show lastP < ⟨p.size + c.val, by rw [hsz]; omega⟩ by
        change p.size - 1 < p.size + c.val; have := p.size_pos; omega)
    let g₂ : Fin q.size → Fin (n - k) := fun c ↦
      ⟨(e ⟨p.size + c.val, by rw [hsz]; omega⟩).val - k, by
        have := (e ⟨p.size + c.val, by rw [hsz]; omega⟩).isLt; have := hkc c; omega⟩
    let e₂ : Fin q.size ↪o Fin (n - k) :=
      OrderEmbedding.ofStrictMono g₂ fun c d hcd ↦ by
        have := hkc c; have := hkc d
        have he_lt : e ⟨p.size + c.val, by rw [hsz]; omega⟩ <
            e ⟨p.size + d.val, by rw [hsz]; omega⟩ :=
          e.strictMono (Fin.lt_def.mpr (by dsimp only; omega))
        rw [Fin.lt_def] at he_lt ⊢; dsimp only [g₂]; omega
    refine (Equiv.Perm.containsPosetPattern_iff _ q).mpr
      ⟨e₂, (isEmbedding_def _ _ e₂).mpr fun c d hcd ↦ ?_⟩
    rw [Equiv.Perm.blockStandardize_lt_iff]
    have hpq : (disjointUnion p q).lt ⟨p.size + c.val, by rw [hsz]; omega⟩
        ⟨p.size + d.val, by rw [hsz]; omega⟩ :=
      (lt_disjointUnion_iff p q _ _).mpr (Or.inr ⟨by simp, by simp, by
        simpa [Nat.add_sub_cancel_left] using hcd⟩)
    have := hkc c; have := hkc d
    rw [show (⟨k + (e₂ c).val, by omega⟩ : Fin n) = e ⟨p.size + c.val, by rw [hsz]; omega⟩ by
          ext; change k + ((e ⟨p.size + c.val, by rw [hsz]; omega⟩).val - k) = _; omega,
        show (⟨k + (e₂ d).val, by omega⟩ : Fin n) = e ⟨p.size + d.val, by rw [hsz]; omega⟩ by
          ext; change k + ((e ⟨p.size + d.val, by rw [hsz]; omega⟩).val - k) = _; omega]
    exact he _ _ hpq

/-- A permutation `ω : Equiv.Perm (Fin n)` contains `disjointUnion p q` if and only if some prefix
of length `k ≤ n` contains `p` and its complementary suffix of length `n - k` contains `q`. -/
theorem containsPosetPattern_disjointUnion_iff {n : ℕ} (ω : Equiv.Perm (Fin n))
    (p q : PosetPattern) :
    ω.ContainsPosetPattern (disjointUnion p q) ↔
      ∃ k : ℕ, ∃ hk : k ≤ n,
        (ω.blockStandardize 0 k (by omega)).ContainsPosetPattern p ∧
          (ω.blockStandardize k (n - k) (by omega)).ContainsPosetPattern q :=
  ⟨split_of_contains_disjointUnion, fun ⟨_, hk, hp, hq⟩ ↦ contains_disjointUnion_of_split hk hp hq⟩

private lemma card_filter_blockStandardize_aux (k l m : ℕ) (hm : m = l)
    (S : Finset (Equiv.Perm (Fin k))) (p : PosetPattern) :
    (Finset.univ.filter fun ω : Equiv.Perm (Fin (k + l)) ↦
        ω.blockStandardize 0 k (by omega) ∈ S ∧
          ω.blockStandardize k m (by omega) ∈ p.avoidFinset m).card =
      (k + l).choose k * S.card * p.avoidCount m := by
  subst hm
  exact PosetPattern.card_filter_blockStandardize_two S p

private lemma card_filter_blockStandardize_split {n k : ℕ} (hk : k ≤ n)
    (S : Finset (Equiv.Perm (Fin k))) (p : PosetPattern) :
    (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
        ω.blockStandardize 0 k (by omega) ∈ S ∧
          ω.blockStandardize k (n - k) (by omega) ∈ p.avoidFinset (n - k)).card =
      n.choose k * S.card * p.avoidCount (n - k) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact card_filter_blockStandardize_aux k l (k + l - k) (Nat.add_sub_cancel_left k l) S p

/-- Exact binomial-convolution avoidance formula for a disjoint union of POPs:
`(disjointUnion p q).avoidCount n =
p.avoidCount n + ∑ i ∈ range (n + 1), C(n, i) * a_p^★(i) * a_q(n - i)`. -/
theorem avoidCount_disjointUnion (p q : PosetPattern) (n : ℕ) :
    (disjointUnion p q).avoidCount n =
      p.avoidCount n +
        ∑ i ∈ Finset.range (n + 1), n.choose i * quasiAvoidCount p i * q.avoidCount (n - i) := by
  classical
  let pqFinset := (disjointUnion p q).avoidFinset n
  let A₀ := p.avoidFinset n
  let piece : ℕ → Finset (Equiv.Perm (Fin n)) := fun i ↦
    if hi : i ≤ n then
      Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
        QuasiAvoidsPosetPattern (ω.blockStandardize 0 i (by omega)) p ∧
          (ω.blockStandardize i (n - i) (by omega)).AvoidsPosetPattern q
    else ∅
  have hsub₀ : A₀ ⊆ pqFinset := fun ω hω ↦ by
    rw [mem_avoidFinset, Equiv.Perm.avoidsPosetPattern_iff] at hω ⊢
    intro hcon
    rcases (containsPosetPattern_disjointUnion_iff ω p q).mp hcon with ⟨k, _, hp, _⟩
    exact hω hp.of_blockStandardize
  have hdisj₀ : ∀ i ∈ Finset.range (n + 1), Disjoint A₀ (piece i) := fun i hi ↦ by
    rw [Finset.disjoint_left]
    intro ω hω1 hω2
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [piece, hi_le, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hω2
    exact (ω.avoidsPosetPattern_iff p).mp (mem_avoidFinset.mp hω1)
      ((quasiAvoidsPosetPattern_iff _ p).mp hω2.1).1.of_blockStandardize
  have hpair : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint piece := fun i hi j hj hij ↦ by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ω hωi hωj
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [piece, hi_le, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hωi
    simp only [piece, hj_le, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hωj
    have huniq := existsUnique_quasiAvoids_prefix
      (((quasiAvoidsPosetPattern_iff _ p).mp hωi.1).1.of_blockStandardize)
    exact hij (huniq.unique ⟨hi_le, hωi.1⟩ ⟨hj_le, hωj.1⟩)
  have hpart : pqFinset = A₀ ∪ (Finset.range (n + 1)).biUnion piece := by
    ext ω
    simp only [pqFinset, A₀, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
      mem_avoidFinset]
    constructor
    · intro hω
      by_cases hp : ω.AvoidsPosetPattern p
      · exact Or.inl hp
      · right
        have hcon : ω.ContainsPosetPattern p := not_not.mp ((ω.avoidsPosetPattern_iff p).not.mp hp)
        rcases existsUnique_quasiAvoids_prefix hcon with ⟨i, ⟨hi_le, hi_q⟩, _⟩
        refine ⟨i, Nat.lt_succ_of_le hi_le, ?_⟩
        simp only [piece, hi_le, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hi_q, (Equiv.Perm.avoidsPosetPattern_iff _ q).mpr fun hq_con ↦ ?_⟩
        exact (ω.avoidsPosetPattern_iff _).mp hω
          ((containsPosetPattern_disjointUnion_iff ω p q).mpr
            ⟨i, hi_le, ((quasiAvoidsPosetPattern_iff _ p).mp hi_q).1, hq_con⟩)
    · rintro (hp | ⟨i, hi_lt, hi_mem⟩)
      · exact mem_avoidFinset.mp (hsub₀ (mem_avoidFinset.mpr hp))
      · have hi_le : i ≤ n := Nat.lt_succ_iff.mp hi_lt
        simp only [piece, hi_le, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ,
          true_and] at hi_mem
        rw [Equiv.Perm.avoidsPosetPattern_iff]
        intro hcon
        rcases (containsPosetPattern_disjointUnion_iff ω p q).mp hcon with ⟨k, hk_le, hp_k, hq_k⟩
        rcases (quasiAvoidsPosetPattern_iff _ p).mp hi_mem.1 with ⟨_, hi_prev⟩
        have hi_le_k : i ≤ k := by
          by_contra hki
          have hsub1 : (ω.blockStandardize 0 i (by omega)).blockStandardize 0 (i - 1) (by omega) =
              ω.blockStandardize 0 (i - 1) (by omega) := by
            rw [Equiv.Perm.blockStandardize_blockStandardize]
          have hsub2 : (ω.blockStandardize 0 (i - 1) (by omega)).blockStandardize 0 k (by omega) =
              ω.blockStandardize 0 k (by omega) := by
            rw [Equiv.Perm.blockStandardize_blockStandardize]
          have hcon_prev : (ω.blockStandardize 0 (i - 1) (by omega)).ContainsPosetPattern p :=
            (hsub2.symm ▸ hp_k).of_blockStandardize
          exact ((ω.blockStandardize 0 (i - 1) (by omega)).avoidsPosetPattern_iff p).mp
            (hsub1 ▸ hi_prev) hcon_prev
        have hsuf : (ω.blockStandardize i (n - i) (by omega)).blockStandardize (k - i) (n - k)
            (by omega) = ω.blockStandardize k (n - k) (by omega) := by
          refine IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun a b ↦ ?_
          simp only [Equiv.Perm.blockStandardize_lt_iff]
          rw [show (⟨i + (k - i + a.val), by omega⟩ : Fin n) = ⟨k + a.val, by omega⟩ from
                Fin.ext (by dsimp only; omega),
              show (⟨i + (k - i + b.val), by omega⟩ : Fin n) = ⟨k + b.val, by omega⟩ from
                Fin.ext (by dsimp only; omega)]
        exact ((ω.blockStandardize i (n - i) (by omega)).avoidsPosetPattern_iff q).mp hi_mem.2
          ((hsuf.symm ▸ hq_k).of_blockStandardize)
  have hdisj_union : Disjoint A₀ ((Finset.range (n + 1)).biUnion piece) := by
    rw [Finset.disjoint_biUnion_right]
    exact hdisj₀
  have hpiece_card : ∀ i ∈ Finset.range (n + 1),
      (piece i).card = n.choose i * quasiAvoidCount p i * q.avoidCount (n - i) := fun i hi ↦ by
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfilt : piece i = Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
        ω.blockStandardize 0 i (by omega) ∈ quasiAvoidFinset p i ∧
          ω.blockStandardize i (n - i) (by omega) ∈ q.avoidFinset (n - i) := by
      simp only [piece, hi_le, ↓reduceDIte, mem_quasiAvoidFinset, mem_avoidFinset]
    rw [hfilt, card_filter_blockStandardize_split hi_le (quasiAvoidFinset p i) q,
      quasiAvoidCount_def]
  rw [avoidCount_def, show (disjointUnion p q).avoidFinset n = pqFinset from rfl, hpart,
    Finset.card_union_of_disjoint hdisj_union, Finset.card_biUnion hpair, ← avoidCount_def]
  exact congrArg _ (Finset.sum_congr rfl hpiece_card)

/-- Exponential generating function identity for a disjoint union of POPs:
`(disjointUnion p q).avoidEgf = p.avoidEgf + q.avoidEgf * quasiAvoidEgf p`. -/
theorem avoidEgf_disjointUnion (p q : PosetPattern) :
    (disjointUnion p q).avoidEgf = p.avoidEgf + q.avoidEgf * quasiAvoidEgf p := by
  ext n
  rw [coeff_avoidEgf, map_add, coeff_avoidEgf, mul_comm q.avoidEgf (quasiAvoidEgf p),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    avoidCount_disjointUnion, Nat.cast_add, add_div]
  congr 1
  rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_quasiAvoidEgf, coeff_avoidEgf]
  have hchoose : ((n.choose i : ℕ) : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hni : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hnj : ((n - i).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hch_ne : ((n.choose i : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hin).ne'
  rw [← div_eq_mul_inv, ← hchoose]
  push_cast
  field_simp

end DisjointUnionDecomposition

section DisjointChainsResults

/-- Binomial-convolution formula for the number of `n`-permutations avoiding the POP obtained by
adjoining a disjoint chain `chainOfPerm σ` before an arbitrary POP `p`. -/
theorem avoidCount_chainOfPerm_disjointUnion (σ : PatternPerm) (p : PosetPattern) (n : ℕ) :
    (disjointUnion (chainOfPerm σ) p).avoidCount n =
      (chainOfPerm σ).avoidCount n +
        ∑ i ∈ Finset.range (n + 1),
          n.choose i * quasiAvoidCount (chainOfPerm σ) i * p.avoidCount (n - i) :=
  avoidCount_disjointUnion (chainOfPerm σ) p n

/-- Exponential generating function identity for the POP obtained from `p` by increasing all labels
by `σ.size` and adding a disjoint chain labeled by `σ` from top to bottom:
`C(X) = A(X) + B(X) A^★(X)`. -/
theorem avoidEgf_chainOfPerm_disjointUnion (σ : PatternPerm) (p : PosetPattern) :
    (disjointUnion (chainOfPerm σ) p).avoidEgf =
      (chainOfPerm σ).avoidEgf + p.avoidEgf * quasiAvoidEgf (chainOfPerm σ) :=
  avoidEgf_disjointUnion (chainOfPerm σ) p

/-- Expanded exponential generating function identity for `disjointUnion (chainOfPerm σ) p` in
terms of `(chainOfPerm σ).avoidEgf` and `p.avoidEgf` alone. -/
theorem avoidEgf_chainOfPerm_disjointUnion_eq_add_mul (σ : PatternPerm) (p : PosetPattern) :
    (disjointUnion (chainOfPerm σ) p).avoidEgf =
      (chainOfPerm σ).avoidEgf +
        p.avoidEgf * ((PowerSeries.X - 1) * (chainOfPerm σ).avoidEgf + 1) := by
  rw [avoidEgf_chainOfPerm_disjointUnion, quasiAvoidEgf_eq]

/-- Polynomial identity characterizing the exponential generating function of any bipartite DC POP
`[σ₁, ..., σ_m]` with `|σ_i| = 2`: `(1 - X) C(X) = 1 - (1 + (X - 1) exp(X))^m`. -/
theorem avoidEgf_dcPattern_bipartite (l : List PatternPerm) (hl : l ≠ [])
    (hsz : ∀ σ ∈ l, σ.size = 2) :
    (1 - PowerSeries.X) * (dcPattern l hl).avoidEgf =
      1 - (1 + (PowerSeries.X - 1) * PowerSeries.exp ℚ) ^ l.length := by
  match l with
  | [] => exact absurd rfl hl
  | [σ] =>
    have hσ : σ.size = 2 := hsz σ (by simp)
    rw [dcPattern_singleton, avoidEgf_chainOfPerm_two hσ, List.length_singleton, pow_one]
    ring
  | σ :: τ :: rest =>
    have hσ : σ.size = 2 := hsz σ (by simp)
    have ih := avoidEgf_dcPattern_bipartite (τ :: rest) (List.cons_ne_nil _ _)
      fun x hx ↦ hsz x (by simp [hx])
    rw [dcPattern_cons_cons, avoidEgf_disjointUnion, avoidEgf_chainOfPerm_two hσ, quasiAvoidEgf_eq,
      avoidEgf_chainOfPerm_two hσ, List.length_cons, pow_succ]
    calc
      (1 - PowerSeries.X) *
          (PowerSeries.exp ℚ + (dcPattern (τ :: rest) (List.cons_ne_nil _ _)).avoidEgf *
            ((PowerSeries.X - 1) * PowerSeries.exp ℚ + 1))
          = (1 - PowerSeries.X) * PowerSeries.exp ℚ +
              ((1 - PowerSeries.X) * (dcPattern (τ :: rest) (List.cons_ne_nil _ _)).avoidEgf) *
                (1 + (PowerSeries.X - 1) * PowerSeries.exp ℚ) := by ring
      _ = (1 - PowerSeries.X) * PowerSeries.exp ℚ +
            (1 - (1 + (PowerSeries.X - 1) * PowerSeries.exp ℚ) ^ (τ :: rest).length) *
              (1 + (PowerSeries.X - 1) * PowerSeries.exp ℚ) := by rw [ih]
      _ = 1 - (1 + (PowerSeries.X - 1) * PowerSeries.exp ℚ) ^ (τ :: rest).length *
            (1 + (PowerSeries.X - 1) * PowerSeries.exp ℚ) := by ring

/-- Closed-form inverse-power-series formula for any bipartite DC POP `[σ₁, ..., σ_m]` with
`|σ_i| = 2`: `C(X) = (1 - (1 + (X - 1) exp(X))^m) * (1 - X)⁻¹`. -/
theorem avoidEgf_dcPattern_bipartite_eq_mul_inv (l : List PatternPerm) (hl : l ≠ [])
    (hsz : ∀ σ ∈ l, σ.size = 2) :
    (dcPattern l hl).avoidEgf =
      (1 - (1 + (PowerSeries.X - 1) * PowerSeries.exp ℚ) ^ l.length) *
        (1 - PowerSeries.X)⁻¹ := by
  have hcc : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℚ) ≠ 0 := by simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hcc, mul_comm]
  exact avoidEgf_dcPattern_bipartite l hl hsz

/-- Polynomial exponential generating function identity `(1 - X) C(X) = 1 - (1 + (X - 1) e^X)^m`
for any bipartite disjoint-chains POP `p = [σ₁, ..., σ_m]` of total length `2m`. -/
theorem mul_avoidEgf_dcPattern_of_isBipartite_of_size_eq (l : List PatternPerm) (hl : l ≠ [])
    (hbip : (dcPattern l hl).IsBipartite) (hsz : (dcPattern l hl).size = 2 * l.length) :
    (1 - PowerSeries.X) * (dcPattern l hl).avoidEgf =
      1 - (1 + (PowerSeries.X - 1) * PowerSeries.exp ℚ) ^ l.length :=
  avoidEgf_dcPattern_bipartite l hl
    ((isBipartite_and_size_dcPattern_eq_two_mul_iff l hl).mp ⟨hbip, hsz⟩)

/-- Closed-form exponential generating function
`C(X) = (1 - (1 + (X - 1) e^X)^m) * (1 - X)⁻¹` for any bipartite disjoint-chains POP
`p = [σ₁, ..., σ_m]` of total length `2m`. -/
theorem avoidEgf_dcPattern_of_isBipartite_of_size_eq (l : List PatternPerm) (hl : l ≠ [])
    (hbip : (dcPattern l hl).IsBipartite) (hsz : (dcPattern l hl).size = 2 * l.length) :
    (dcPattern l hl).avoidEgf =
      (1 - (1 + (PowerSeries.X - 1) * PowerSeries.exp ℚ) ^ l.length) *
        (1 - PowerSeries.X)⁻¹ :=
  avoidEgf_dcPattern_bipartite_eq_mul_inv l hl
    ((isBipartite_and_size_dcPattern_eq_two_mul_iff l hl).mp ⟨hbip, hsz⟩)

/-- Any two bipartite disjoint-chains POPs `[σ₁, ..., σ_m]` and `[τ₁, ..., τ_m]` of length `2m`
are Wilf-equivalent. -/
theorem isWilfEquivalent_dcPattern_of_isBipartite_of_size_eq
    (l₁ l₂ : List PatternPerm) (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ [])
    (hbip₁ : (dcPattern l₁ hl₁).IsBipartite) (hbip₂ : (dcPattern l₂ hl₂).IsBipartite)
    (hsz₁ : (dcPattern l₁ hl₁).size = 2 * l₁.length)
    (hsz₂ : (dcPattern l₂ hl₂).size = 2 * l₂.length)
    (hlen : l₁.length = l₂.length) :
    (dcPattern l₁ hl₁).IsWilfEquivalent (dcPattern l₂ hl₂) := by
  rw [isWilfEquivalent_iff_avoidEgf_eq,
    avoidEgf_dcPattern_of_isBipartite_of_size_eq l₁ hl₁ hbip₁ hsz₁,
    avoidEgf_dcPattern_of_isBipartite_of_size_eq l₂ hl₂ hbip₂ hsz₂, hlen]

/-- Exponential generating function formula for any disjoint-chains POP `p = [σ₁, ..., σ_m]`:
`A(X) = ∑_{i=0}^{m-1} A_i(X) ∏_{j=0}^{i-1} ((X - 1) A_j(X) + 1)`. -/
theorem avoidEgf_dcPattern (l : List PatternPerm) (hl : l ≠ []) :
    (dcPattern l hl).avoidEgf =
      ∑ i : Fin l.length,
        (chainOfPerm (l[i])).avoidEgf *
          ∏ j ∈ Finset.univ.filter fun j : Fin l.length ↦ j < i,
            ((PowerSeries.X - 1) * (chainOfPerm (l[j])).avoidEgf + 1) := by
  match l with
  | [] => exact absurd rfl hl
  | [σ] => simp
  | σ :: τ :: rest =>
    have ih := avoidEgf_dcPattern (τ :: rest) (List.cons_ne_nil _ _)
    rw [dcPattern_cons_cons, avoidEgf_disjointUnion, ih, quasiAvoidEgf_eq]
    change (chainOfPerm σ).avoidEgf +
        (∑ i : Fin (τ :: rest).length,
          (chainOfPerm ((τ :: rest)[i])).avoidEgf *
            ∏ j ∈ Finset.univ.filter fun j : Fin (τ :: rest).length ↦ j < i,
              ((PowerSeries.X - 1) * (chainOfPerm ((τ :: rest)[j])).avoidEgf + 1)) *
          ((PowerSeries.X - 1) * (chainOfPerm σ).avoidEgf + 1) =
      ∑ i : Fin ((τ :: rest).length + 1),
        (chainOfPerm ((σ :: τ :: rest)[i])).avoidEgf *
          ∏ j ∈ Finset.univ.filter fun j : Fin ((τ :: rest).length + 1) ↦ j < i,
            ((PowerSeries.X - 1) * (chainOfPerm ((σ :: τ :: rest)[j])).avoidEgf + 1)
    rw [Fin.sum_univ_succ]
    have hzero : (Finset.univ.filter fun j : Fin ((τ :: rest).length + 1) ↦ j < 0) = ∅ := by
      ext j; simp
    have hget0 : (σ :: τ :: rest)[(0 : Fin ((τ :: rest).length + 1))] = σ := rfl
    have hget_succ : ∀ k : Fin (τ :: rest).length,
        (σ :: τ :: rest)[k.succ] = (τ :: rest)[k] := fun _ ↦ rfl
    simp only [hzero, Finset.prod_empty, mul_one, hget0]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfilt :
        (Finset.univ.filter fun j : Fin ((τ :: rest).length + 1) ↦ j < i.succ) =
          insert 0 ((Finset.univ.filter fun j : Fin (τ :: rest).length ↦ j < i).map
            (Fin.succEmb (τ :: rest).length)) := by
      ext j
      refine Fin.cases (by simp) (fun j' ↦ ?_) j
      simp [Fin.succ_lt_succ_iff]
    rw [hfilt, Finset.prod_insert (by simp), Finset.prod_map]
    simp only [Fin.coe_succEmb, hget0, hget_succ]
    ring

/-- Quasi-avoidance product expansion of the exponential generating function for any DC POP
`p = [σ₁, ..., σ_m]`: `A(X) = ∑_{i=0}^{m-1} A_i(X) ∏_{j < i} A_j^★(X)`. -/
theorem avoidEgf_dcPattern_eq_sum_mul_prod_quasiAvoidEgf (l : List PatternPerm) (hl : l ≠ []) :
    (dcPattern l hl).avoidEgf =
      ∑ i : Fin l.length,
        (chainOfPerm (l[i])).avoidEgf *
          ∏ j ∈ Finset.univ.filter fun j : Fin l.length ↦ j < i,
            quasiAvoidEgf (chainOfPerm (l[j])) := by
  rw [avoidEgf_dcPattern]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
  exact (quasiAvoidEgf_eq (chainOfPerm (l[j]))).symm

end DisjointChainsResults

section Witnesses

/-- Intended-domain joint non-vacuity and non-tautology witness on the `3`-chain length-`6` DC POP
`[12, 43, 65]` (`[perm12, perm21, perm21]`): it jointly satisfies nonemptiness, bipartiteness, and
`size = 2 * 3`, has the closed-form e.g.f. `(1 - (1 + (X - 1) e^X)^3) * (1 - X)⁻¹`, and is
nontrivially Wilf-equivalent to the distinct length-`6` bipartite DC POP `[12, 34, 56]`. -/
theorem witness_dcPattern_12_43_65_joint :
    let l₁ : List PatternPerm := [PatternPerm.perm12, PatternPerm.perm21, PatternPerm.perm21]
    let l₂ : List PatternPerm := [PatternPerm.perm12, PatternPerm.perm12, PatternPerm.perm12]
    let hl₁ : l₁ ≠ [] := List.cons_ne_nil _ _
    let hl₂ : l₂ ≠ [] := List.cons_ne_nil _ _
    (dcPattern l₁ hl₁).IsBipartite ∧
      (dcPattern l₁ hl₁).size = 2 * l₁.length ∧
      (dcPattern l₁ hl₁).avoidEgf =
        (1 - (1 + (PowerSeries.X - 1) * PowerSeries.exp ℚ) ^ 3) * (1 - PowerSeries.X)⁻¹ ∧
      dcPattern l₁ hl₁ ≠ dcPattern l₂ hl₂ ∧
      (dcPattern l₁ hl₁).IsWilfEquivalent (dcPattern l₂ hl₂) := by
  intro l₁ l₂ hl₁ hl₂
  have hbip₁ : (dcPattern l₁ hl₁).IsBipartite :=
    (isBipartite_dcPattern_iff l₁ hl₁).mpr fun σ hσ ↦ by
      simp only [l₁, List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl <;> decide
  have hbip₂ : (dcPattern l₂ hl₂).IsBipartite :=
    (isBipartite_dcPattern_iff l₂ hl₂).mpr fun σ hσ ↦ by
      simp only [l₂, List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl <;> decide
  have hsz₁ : (dcPattern l₁ hl₁).size = 2 * l₁.length := by simp [l₁]
  have hsz₂ : (dcPattern l₂ hl₂).size = 2 * l₂.length := by simp [l₂]
  refine ⟨hbip₁, hsz₁, ?_, ?_,
    isWilfEquivalent_dcPattern_of_isBipartite_of_size_eq l₁ l₂ hl₁ hl₂ hbip₁ hbip₂ hsz₁ hsz₂ rfl⟩
  · simpa only [l₁, List.length_cons, List.length_nil] using
      avoidEgf_dcPattern_of_isBipartite_of_size_eq l₁ hl₁ hbip₁ hsz₁
  · intro heq
    have hp12 : (chainOfPerm PatternPerm.perm12).size = 2 := by simp
    have hp21 : (chainOfPerm PatternPerm.perm21).size = 2 := by simp
    have hlt₁ : (dcPattern l₁ hl₁).lt ⟨2, by simp [l₁]⟩ ⟨3, by simp [l₁]⟩ := by
      let u : Fin (disjointUnion (chainOfPerm PatternPerm.perm12)
          (disjointUnion (chainOfPerm PatternPerm.perm21)
            (chainOfPerm PatternPerm.perm21))).size := ⟨2, by simp⟩
      let v : Fin (disjointUnion (chainOfPerm PatternPerm.perm12)
          (disjointUnion (chainOfPerm PatternPerm.perm21)
            (chainOfPerm PatternPerm.perm21))).size := ⟨3, by simp⟩
      have huv : (disjointUnion (chainOfPerm PatternPerm.perm12)
          (disjointUnion (chainOfPerm PatternPerm.perm21)
            (chainOfPerm PatternPerm.perm21))).lt u v := by
        rw [lt_disjointUnion_iff]
        refine Or.inr ⟨by dsimp [u]; omega, by dsimp [v]; omega, ?_⟩
        rw [lt_disjointUnion_iff]
        refine Or.inl ⟨by dsimp [u]; omega, by dsimp [v]; omega, ?_⟩
        rw [lt_chainOfPerm_perm21_iff]
        dsimp only [u, v]
        omega
      have hd1 : dcPattern l₁ hl₁ = disjointUnion (chainOfPerm PatternPerm.perm12)
          (disjointUnion (chainOfPerm PatternPerm.perm21) (chainOfPerm PatternPerm.perm21)) := by
        simp [l₁]
      exact (PosetPattern.ext_iff.mp hd1.symm).2 u v |>.mp huv
    have hnot₂ : ¬ (dcPattern l₂ hl₂).lt ⟨2, by simp [l₂]⟩ ⟨3, by simp [l₂]⟩ := by
      let u : Fin (disjointUnion (chainOfPerm PatternPerm.perm12)
          (disjointUnion (chainOfPerm PatternPerm.perm12)
            (chainOfPerm PatternPerm.perm12))).size := ⟨2, by simp⟩
      let v : Fin (disjointUnion (chainOfPerm PatternPerm.perm12)
          (disjointUnion (chainOfPerm PatternPerm.perm12)
            (chainOfPerm PatternPerm.perm12))).size := ⟨3, by simp⟩
      have huv : ¬ (disjointUnion (chainOfPerm PatternPerm.perm12)
          (disjointUnion (chainOfPerm PatternPerm.perm12)
            (chainOfPerm PatternPerm.perm12))).lt u v := by
        rw [lt_disjointUnion_iff]
        rintro (⟨ha, _, _⟩ | ⟨_, _, h⟩)
        · dsimp [u] at ha; omega
        · rw [lt_disjointUnion_iff] at h
          rcases h with ⟨_, _, h1⟩ | ⟨ha, _, _⟩
          · rw [lt_chainOfPerm_perm12_iff] at h1
            dsimp only [u, v] at h1
            omega
          · dsimp [u] at ha; omega
      have hd2 : dcPattern l₂ hl₂ = disjointUnion (chainOfPerm PatternPerm.perm12)
          (disjointUnion (chainOfPerm PatternPerm.perm12) (chainOfPerm PatternPerm.perm12)) := by
        simp [l₂]
      intro hc
      exact huv (((PosetPattern.ext_iff.mp hd2).2 ⟨2, by simp [l₂]⟩ ⟨3, by simp [l₂]⟩).mp hc)
    rcases PosetPattern.ext_iff.mp heq with ⟨_, hlt_eq⟩
    exact hnot₂ ((hlt_eq ⟨2, by simp [l₁]⟩ ⟨3, by simp [l₁]⟩).mp hlt₁)

/-- Concrete `4`-chain length-`11` non-bipartite DC POP witness `[231, 54, 678, (11)9(10)]`: it
has total size `11` and fails `IsBipartite` because `231` has length `3 > 2`. -/
theorem witness_dcPattern_231_54_678_11910_not_isBipartite :
    let l : List PatternPerm :=
      [PatternPerm.perm231, PatternPerm.perm21, PatternPerm.perm123, PatternPerm.perm312]
    let hl : l ≠ [] := List.cons_ne_nil _ _
    (dcPattern l hl).size = 11 ∧ ¬ (dcPattern l hl).IsBipartite := by
  intro l hl
  refine ⟨by simp [l], ?_⟩
  rw [isBipartite_dcPattern_iff]
  intro hall
  exact absurd (hall PatternPerm.perm231 (by simp [l])) (by decide)

end Witnesses

end Papers.arxiv_2204_08936
