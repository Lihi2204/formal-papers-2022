module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holly Carter, N. Bradley Fox, "Odd Prime
   Graph Labelings", arXiv:2208.08488, https://arxiv.org/abs/2208.08488. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.Forest
public import PaperLib.NumberTheory.Sieve.CoprimeMatching.RobertsonSmall
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2208_08488.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Odd Prime Labelings of $t$-Toed Caterpillars

This module formalizes the reordering lemma and $t$-toed caterpillar results in Section 4 (*Trees*,
) of Holly Carter and N. Bradley Fox, *Odd Prime Graph Labelings*
(`arXiv:2208.08488v1`), under standard Lean axioms, supporting
`SimpleGraph.AllTreesOddPrimeConjecture`.

## Main declarations

* `Papers.arxiv_2208_08488.exists_perm_fin_natDist_eq_two_pow`,
  `Papers.arxiv_2208_08488.exists_perm_odd_natDist_eq_two_pow`:
  reordering lemma, permuting `{0, ..., n}` or `{m, m + 2, ..., m + 2n}`
  to place a prescribed entry `j` last while fixing all entries below `j` and making every
  consecutive difference a power of `2`.
* `Papers.arxiv_2208_08488.tToedSeq`,
  `Papers.arxiv_2208_08488.tToedCaterpillarGraph`,
  `Papers.arxiv_2208_08488.card_tToedCaterpillarGraph`,
  `Papers.arxiv_2208_08488.isTree_tToedCaterpillarGraph`,
  `Papers.arxiv_2208_08488.isCaterpillar_tToedCaterpillarGraph`,
  `Papers.arxiv_2208_08488.degree_tToedCaterpillarGraph_interior`,
  `Papers.arxiv_2208_08488.isOddPrime_tToedCaterpillarGraph`,
  `Papers.arxiv_2208_08488.isOddPrime_of_isCaterpillar_of_interior_degree_eq`:
  canonical parameterization of $t$-toed caterpillars `tToedCaterpillarGraph n t`,
  proof that every $t$-toed caterpillar is odd prime via the
  Reordering Lemma and `Nat.exists_perm_coprime_odd_block` (Robertson–Small Theorem 3), and
  transfer to any finite caterpillar whose non-leaf interior vertices all have degree `t + 2`.

## Source correspondence

* Section 4, Lemma: `exists_perm_fin_natDist_eq_two_pow`,
  `exists_perm_odd_natDist_eq_two_pow`.
* Section 4, Theorem: `tToedSeq`, `tToedCaterpillarGraph`,
  `card_tToedCaterpillarGraph`, `isTree_tToedCaterpillarGraph`,
  `isCaterpillar_tToedCaterpillarGraph`, `degree_tToedCaterpillarGraph_interior`,
  `isOddPrime_tToedCaterpillarGraph`, `isOddPrime_of_isCaterpillar_of_interior_degree_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_08488

open SimpleGraph

/-! ### 1. Power-of-two reordering lemma (Section 4, ) -/

section Reordering

private lemma natDist_two_mul_add (a b c : ℕ) :
    Nat.dist (2 * a + c) (2 * b + c) = 2 * Nat.dist a b := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.dist_eq_sub_of_le (by omega)]
    omega
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.dist_eq_sub_of_le_right (by omega)]
    omega

private def cyclicShiftFromFun {n : ℕ} (j i : Fin (n + 1)) : Fin (n + 1) :=
  if i.val < j.val then i
  else if _h : i.val < n then ⟨i.val + 1, by omega⟩
  else j

private def cyclicShiftFromInv {n : ℕ} (j i : Fin (n + 1)) : Fin (n + 1) :=
  if i.val < j.val then i
  else if i.val = j.val then Fin.last n
  else ⟨i.val - 1, by have := i.isLt; omega⟩

private def cyclicShiftFrom {n : ℕ} (j : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun := cyclicShiftFromFun j
  invFun := cyclicShiftFromInv j
  left_inv i := by
    have hi := i.isLt
    have hj := j.isLt
    by_cases h1 : i.val < j.val
    · have hf : cyclicShiftFromFun j i = i := by simp [cyclicShiftFromFun, h1]
      rw [hf]
      simp [cyclicShiftFromInv, h1]
    · by_cases h2 : i.val < n
      · have hf : cyclicShiftFromFun j i = ⟨i.val + 1, by omega⟩ := by
          simp [cyclicShiftFromFun, h1, h2]
        rw [hf]
        have hgt : ¬ i.val + 1 < j.val := by omega
        have hne : i.val + 1 ≠ j.val := by omega
        simp [cyclicShiftFromInv, hgt, hne]
      · have hin : i.val = n := by omega
        have hf : cyclicShiftFromFun j i = j := by simp [cyclicShiftFromFun, h1, h2]
        rw [hf]
        simp only [cyclicShiftFromInv, lt_irrefl, ↓reduceIte]
        ext; simp [hin]
  right_inv i := by
    have hi := i.isLt
    have hj := j.isLt
    by_cases h1 : i.val < j.val
    · have hg : cyclicShiftFromInv j i = i := by simp [cyclicShiftFromInv, h1]
      rw [hg]
      simp [cyclicShiftFromFun, h1]
    · by_cases h2 : i.val = j.val
      · have hg : cyclicShiftFromInv j i = Fin.last n := by simp [cyclicShiftFromInv, h2]
        rw [hg]
        have hn1 : ¬ n < j.val := by omega
        simp only [cyclicShiftFromFun, Fin.val_last, hn1, ↓reduceIte, lt_irrefl, ↓reduceDIte]
        ext; exact h2.symm
      · have hg : cyclicShiftFromInv j i = ⟨i.val - 1, by omega⟩ := by
          simp [cyclicShiftFromInv, h1, h2]
        rw [hg]
        have hgt : ¬ i.val - 1 < j.val := by omega
        have hlt : i.val - 1 < n := by omega
        simp only [cyclicShiftFromFun, hgt, ↓reduceIte, hlt, ↓reduceDIte]
        ext; dsimp; omega

private lemma cyclicShiftFrom_apply_of_lt {n : ℕ} (j i : Fin (n + 1)) (h : i.val < j.val) :
    cyclicShiftFrom j i = i := by
  change cyclicShiftFromFun j i = i
  dsimp only [cyclicShiftFromFun]
  split_ifs
  rfl

private lemma cyclicShiftFrom_apply_of_ge_of_lt {n : ℕ} (j i : Fin (n + 1))
    (hj : j.val ≤ i.val) (hn : i.val < n) :
    cyclicShiftFrom j i = ⟨i.val + 1, by omega⟩ := by
  change cyclicShiftFromFun j i = ⟨i.val + 1, by omega⟩
  dsimp only [cyclicShiftFromFun]
  split_ifs with h1
  · omega
  · rfl

private lemma cyclicShiftFrom_apply_last {n : ℕ} (j : Fin (n + 1)) :
    cyclicShiftFrom j (Fin.last n) = j := by
  have hj := j.isLt
  change cyclicShiftFromFun j (Fin.last n) = j
  dsimp only [cyclicShiftFromFun, Fin.val_last]
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

private lemma exists_perm_fin_natDist_aux :
    ∀ (d n : ℕ) (j : Fin (n + 1)), n - j.val ≤ d →
      ∃ σ : Equiv.Perm (Fin (n + 1)),
        σ (Fin.last n) = j ∧
        (∀ i : Fin (n + 1), i.val < j.val → σ i = i) ∧
        ∀ k : Fin n, ∃ r : ℕ, Nat.dist (σ k.castSucc).val (σ k.succ).val = 2 ^ r
  | 0, n, j, hd => by
    have hjn : j.val = n := by have := j.isLt; omega
    refine ⟨Equiv.refl _, Fin.ext hjn.symm, fun _ _ ↦ rfl, fun k ↦ ⟨0, ?_⟩⟩
    simp only [Equiv.refl_apply, Fin.val_castSucc, Fin.val_succ]
    rw [Nat.dist_eq_sub_of_le (Nat.le_succ _)]
    omega
  | d + 1, n, j, hd => by
    by_cases hjn : j.val = n
    · exact exists_perm_fin_natDist_aux 0 n j (by omega)
    · have hjlt : j.val < n := by have := j.isLt; omega
      let a := Nat.log 2 (n - j.val)
      have ha_le : 2 ^ a ≤ n - j.val := Nat.pow_log_le_self 2 (by omega)
      have ha_lt : n - j.val < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by decide) _
      have ha_pos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      let j' : Fin (n + 1) := ⟨j.val + 2 ^ a, by omega⟩
      obtain ⟨τ, hτ_last, hτ_fix, hτ_dist⟩ :=
        exists_perm_fin_natDist_aux d n j' (by dsimp [j']; omega)
      have hτ_j : τ j = j := hτ_fix j (by dsimp [j']; omega)
      have hτ_j1 : τ ⟨j.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩ := by
        by_cases hlt1 : j.val + 1 < j'.val
        · exact hτ_fix _ hlt1
        · dsimp only [j'] at hlt1
          have hpow1 : 2 ^ a = 1 := by omega
          have ha0 : a = 0 := (Nat.pow_eq_one.mp hpow1).resolve_left (by decide)
          rw [ha0] at ha_lt
          have hjn1 : j.val + 1 = n := by omega
          have hj'last : j' = Fin.last n := Fin.ext (by dsimp [j']; omega)
          have hlast_eq : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
            Fin.ext hjn1
          rw [hlast_eq, hτ_last, hj'last]
      let cyc := cyclicShiftFrom j
      refine ⟨cyc.trans τ, ?_, ?_, ?_⟩
      · rw [Equiv.trans_apply, cyclicShiftFrom_apply_last, hτ_j]
      · intro i hi
        rw [Equiv.trans_apply, cyclicShiftFrom_apply_of_lt j i hi,
          hτ_fix i (by dsimp [j']; omega)]
      · intro k
        have hk := k.isLt
        by_cases hk1 : k.val + 1 < j.val
        · have hc1 : cyc k.castSucc = k.castSucc :=
            cyclicShiftFrom_apply_of_lt j k.castSucc (by rw [Fin.val_castSucc]; omega)
          have hc2 : cyc k.succ = k.succ :=
            cyclicShiftFrom_apply_of_lt j k.succ (by rw [Fin.val_succ]; omega)
          refine ⟨0, ?_⟩
          rw [Equiv.trans_apply, Equiv.trans_apply, hc1, hc2,
            hτ_fix k.castSucc (by dsimp [j']; omega),
            hτ_fix k.succ (by dsimp [j']; omega), Fin.val_castSucc, Fin.val_succ,
            Nat.dist_eq_sub_of_le (Nat.le_succ _)]
          omega
        · by_cases hk2 : k.val + 1 = j.val
          · have hc1 : cyc k.castSucc = k.castSucc :=
              cyclicShiftFrom_apply_of_lt j k.castSucc (by rw [Fin.val_castSucc]; omega)
            have hc2 : cyc k.succ = ⟨j.val + 1, by omega⟩ := by
              rw [cyclicShiftFrom_apply_of_ge_of_lt j k.succ (by rw [Fin.val_succ]; omega)
                (by rw [Fin.val_succ]; omega)]
              exact Fin.ext (by simp [hk2])
            refine ⟨1, ?_⟩
            rw [Equiv.trans_apply, Equiv.trans_apply, hc1, hc2,
              hτ_fix k.castSucc (by dsimp [j']; omega), hτ_j1, Fin.val_castSucc]
            dsimp only
            rw [Nat.dist_eq_sub_of_le (by omega : k.val ≤ j.val + 1)]
            omega
          · by_cases hk3 : k.val + 1 < n
            · let k' : Fin n := ⟨k.val + 1, hk3⟩
              have hc1 : cyc k.castSucc = k'.castSucc :=
                cyclicShiftFrom_apply_of_ge_of_lt j k.castSucc
                  (by rw [Fin.val_castSucc]; omega) (by rw [Fin.val_castSucc]; omega)
              have hc2 : cyc k.succ = k'.succ :=
                cyclicShiftFrom_apply_of_ge_of_lt j k.succ
                  (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega)
              rw [Equiv.trans_apply, Equiv.trans_apply, hc1, hc2]
              exact hτ_dist k'
            · have hkn : k.val + 1 = n := by omega
              have hc1 : cyc k.castSucc = Fin.last n := by
                rw [cyclicShiftFrom_apply_of_ge_of_lt j k.castSucc
                  (by rw [Fin.val_castSucc]; omega) (by rw [Fin.val_castSucc]; omega)]
                exact Fin.ext (by simp [hkn])
              have hsucc_last : k.succ = Fin.last n := Fin.ext (by simp [hkn])
              have hc2 : cyc k.succ = j := by
                rw [hsucc_last]
                exact cyclicShiftFrom_apply_last j
              refine ⟨a, ?_⟩
              rw [Equiv.trans_apply, Equiv.trans_apply, hc1, hc2, hτ_last, hτ_j]
              dsimp only [j']
              rw [Nat.dist_eq_sub_of_le_right (Nat.le_add_right _ _)]
              omega

/-- For every `n : ℕ` and `j : Fin (n + 1)`, there is a permutation `σ` of `Fin (n + 1)` placing
`j` last (`σ (Fin.last n) = j`), fixing all indices strictly below `j`, and ensuring that every
consecutive pair `(σ k.castSucc, σ k.succ)` differs by a power of `2`. -/
theorem exists_perm_fin_natDist_eq_two_pow (n : ℕ) (j : Fin (n + 1)) :
    ∃ σ : Equiv.Perm (Fin (n + 1)),
      σ (Fin.last n) = j ∧
      (∀ i : Fin (n + 1), i.val < j.val → σ i = i) ∧
      ∀ k : Fin n, ∃ r : ℕ, Nat.dist (σ k.castSucc).val (σ k.succ).val = 2 ^ r :=
  exists_perm_fin_natDist_aux (n - j.val) n j le_rfl

/-- Given the sequence `{m, m + 2, ..., m + 2n}` indexed by `Fin (n + 1)` and any chosen index
`j : Fin (n + 1)`, there is a permutation `σ` of `Fin (n + 1)` placing `j` last
(`σ (Fin.last n) = j`), preserving `σ 0 = 0` whenever `0 < j.val`, and making every consecutive
difference `Nat.dist (m + 2 * (σ k.castSucc).val) (m + 2 * (σ k.succ).val)` a positive power
`2 ^ s` (`s ≥ 1`). -/
theorem exists_perm_odd_natDist_eq_two_pow (m n : ℕ) (j : Fin (n + 1)) :
    ∃ σ : Equiv.Perm (Fin (n + 1)),
      σ (Fin.last n) = j ∧
      (0 < j.val → σ 0 = 0) ∧
      ∀ k : Fin n, ∃ s ≥ 1,
        Nat.dist (m + 2 * (σ k.castSucc).val) (m + 2 * (σ k.succ).val) = 2 ^ s := by
  obtain ⟨σ, hlast, hfix, hdist⟩ := exists_perm_fin_natDist_eq_two_pow n j
  refine ⟨σ, hlast, fun h0 ↦ hfix 0 h0, fun k ↦ ?_⟩
  obtain ⟨r, hr⟩ := hdist k
  refine ⟨r + 1, Nat.succ_pos r, ?_⟩
  have hmul : Nat.dist (m + 2 * (σ k.castSucc).val) (m + 2 * (σ k.succ).val) =
      2 * Nat.dist (σ k.castSucc).val (σ k.succ).val := by
    rw [add_comm m, add_comm m (2 * _)]
    exact natDist_two_mul_add _ _ m
  rw [hmul, hr, pow_succ']

end Reordering

/-! ### 2. $t$-Toed caterpillars (Section 4, ) -/

section TToedCaterpillars

private def catGraph' {r : ℕ} (p : Fin r → ℕ) :
    SimpleGraph (Fin r ⊕ (Σ i : Fin r, Fin (p i))) where
  Adj
    | .inl i, .inl j => (pathGraph r).Adj i j
    | .inl i, .inr x => i = x.1
    | .inr x, .inl j => x.1 = j
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => fun h ↦ h.symm
    | .inl _, .inr _ => fun h ↦ h.symm
    | .inr _, .inl _ => fun h ↦ h.symm
    | .inr _, .inr _ => fun h ↦ h
  loopless.irrefl
    | .inl i => (pathGraph r).loopless.irrefl i
    | .inr _ => False.elim

@[simp]
private lemma catGraph'_adj_inl_inl {r : ℕ} {p : Fin r → ℕ} {i j : Fin r} :
    (catGraph' p).Adj (.inl i) (.inl j) ↔ (pathGraph r).Adj i j := Iff.rfl

@[simp]
private lemma catGraph'_adj_inl_inr {r : ℕ} {p : Fin r → ℕ} {i : Fin r}
    {x : Σ j : Fin r, Fin (p j)} :
    (catGraph' p).Adj (.inl i) (.inr x) ↔ i = x.1 := Iff.rfl

@[simp]
private lemma catGraph'_adj_inr_inl {r : ℕ} {p : Fin r → ℕ} {x : Σ i : Fin r, Fin (p i)}
    {j : Fin r} :
    (catGraph' p).Adj (.inr x) (.inl j) ↔ x.1 = j := Iff.rfl

@[simp]
private lemma catGraph'_adj_inr_inr {r : ℕ} {p : Fin r → ℕ} {x y : Σ i : Fin r, Fin (p i)} :
    (catGraph' p).Adj (.inr x) (.inr y) ↔ False := Iff.rfl

private instance instDecidableRelCatGraph'Adj {r : ℕ} (p : Fin r → ℕ) :
    DecidableRel (catGraph' p).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((pathGraph r).Adj i j))
  | .inl i, .inr x => inferInstanceAs (Decidable (i = x.1))
  | .inr x, .inl j => inferInstanceAs (Decidable (x.1 = j))
  | .inr _, .inr _ => isFalse False.elim

private lemma card_catGraph'_vertex {r : ℕ} (p : Fin r → ℕ) :
    Fintype.card (Fin r ⊕ (Σ i : Fin r, Fin (p i))) = r + ∑ i : Fin r, p i := by
  simp

private lemma degree_catGraph'_inr {r : ℕ} (p : Fin r → ℕ) (i : Fin r) (k : Fin (p i)) :
    (catGraph' p).degree (.inr ⟨i, k⟩) = 1 := by
  classical
  have hset : (catGraph' p).neighborFinset (.inr ⟨i, k⟩) = {.inl i} := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_singleton]
    rcases x with j | ⟨j, l⟩ <;> simp [eq_comm]
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton]

private lemma degree_catGraph'_inl {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    (catGraph' p).degree (.inl i) = (pathGraph r).degree i + p i := by
  classical
  have hdisj : Disjoint
      (((pathGraph r).neighborFinset i).image Sum.inl)
      (Finset.univ.image fun k : Fin (p i) ↦
        (Sum.inr ⟨i, k⟩ : Fin r ⊕ Σ j : Fin r, Fin (p j))) := by
    rw [Finset.disjoint_left]
    rintro x hx hy
    rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨_, _, h⟩
    cases h
  have hset : (catGraph' p).neighborFinset (.inl i) =
      (((pathGraph r).neighborFinset i).image Sum.inl) ∪
        (Finset.univ.image fun k : Fin (p i) ↦ Sum.inr ⟨i, k⟩) := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    rcases x with j | ⟨j, k⟩
    · simp only [catGraph'_adj_inl_inl, Sum.inl.injEq, reduceCtorEq, exists_false, or_false]
      exact ⟨fun h ↦ ⟨j, h, rfl⟩, fun ⟨j', hj', heq⟩ ↦ heq ▸ hj'⟩
    · simp only [catGraph'_adj_inl_inr, reduceCtorEq, and_false, exists_false, false_or,
        Sum.inr.injEq]
      refine ⟨fun (h : i = j) ↦ ?_, fun ⟨k', hk'⟩ ↦ congrArg Sigma.fst hk'⟩
      subst h
      exact ⟨k, rfl⟩
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ (fun a b h ↦ by
      cases h
      rfl),
    card_neighborFinset_eq_degree, Finset.card_univ, Fintype.card_fin]

private lemma degree_catGraph'_inl_of_eq_one {r : ℕ} (p : Fin r → ℕ) (hr : r = 1) (i : Fin r) :
    (catGraph' p).degree (.inl i) = p i := by
  subst hr
  rw [degree_catGraph'_inl]
  have h0 : (pathGraph 1).degree i = 0 := by
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [mem_neighborFinset, pathGraph_adj] at hj
    omega
  omega

private lemma degree_catGraph'_inl_of_endpoint {r : ℕ} (p : Fin r → ℕ) (hr : 2 ≤ r)
    {i : Fin r} (hi : i.val = 0 ∨ i.val + 1 = r) :
    (catGraph' p).degree (.inl i) = p i + 1 := by
  rw [degree_catGraph'_inl]
  have hdeg : (pathGraph r).degree i = 1 := by
    rw [← card_neighborFinset_eq_degree]
    rcases hi with h0 | hl
    · have hset : (pathGraph r).neighborFinset i = {⟨1, by omega⟩} := by
        ext j
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton]
    · have hset : (pathGraph r).neighborFinset i = {⟨r - 2, by omega⟩} := by
        ext j
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton]
  omega

private lemma degree_catGraph'_inl_of_interior {r : ℕ} (p : Fin r → ℕ)
    {i : Fin r} (hi0 : 0 < i.val) (hir : i.val + 1 < r) :
    (catGraph' p).degree (.inl i) = p i + 2 := by
  rw [degree_catGraph'_inl]
  have hdeg : (pathGraph r).degree i = 2 := by
    rw [← card_neighborFinset_eq_degree]
    have hset : (pathGraph r).neighborFinset i =
        {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
      ext j
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff]
      omega
    have hne : (⟨i.val - 1, by omega⟩ : Fin r) ≠ ⟨i.val + 1, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      dsimp only at this
      omega
    rw [hset, Finset.card_pair hne]
  omega

private lemma isTree_catGraph' {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r) :
    (catGraph' p).IsTree := by
  classical
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← edgeFinset_card]
  have hne0 : r ≠ 0 := by omega
  have hconn : (catGraph' p).Connected := by
    let v₀ : Fin r ⊕ (Σ i : Fin r, Fin (p i)) := .inl ⟨0, hr⟩
    have hpath := (isTree_pathGraph.mpr hne0).connected
    have hinl : ∀ i : Fin r, (catGraph' p).Reachable v₀ (.inl i) := fun i ↦
      (hpath ⟨0, hr⟩ i).map
        ({ toFun := Sum.inl, map_rel' := fun h ↦ h } : pathGraph r →g catGraph' p)
    have hreach_all : ∀ w : Fin r ⊕ (Σ i : Fin r, Fin (p i)), (catGraph' p).Reachable v₀ w := by
      rintro (i | ⟨i, k⟩)
      · exact hinl i
      · exact (hinl i).trans (Adj.reachable (by simp))
    have hne : Nonempty (Fin r ⊕ (Σ i : Fin r, Fin (p i))) := ⟨v₀⟩
    exact ⟨fun u v ↦ (hreach_all u).symm.trans (hreach_all v)⟩
  refine ⟨hconn, ?_⟩
  have hsum_deg := (catGraph' p).sum_degrees_eq_twice_card_edges
  have hsum_split : ∑ v, (catGraph' p).degree v =
      (∑ i : Fin r, (catGraph' p).degree (.inl i)) +
        ∑ i : Fin r, ∑ k : Fin (p i), (catGraph' p).degree (.inr ⟨i, k⟩) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  rw [hsum_split] at hsum_deg
  have hsum_inl : ∑ i : Fin r, (catGraph' p).degree (.inl i) =
      (∑ i : Fin r, (pathGraph r).degree i) + ∑ i : Fin r, p i := by
    simp only [degree_catGraph'_inl, Finset.sum_add_distrib]
  have hpath_edges : (pathGraph r).edgeFinset.card + 1 = r := by
    have ht := (isTree_iff_connected_and_card.mp (isTree_pathGraph.mpr hne0)).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at ht
    simpa [edgeFinset_card] using ht
  have hsum_path : ∑ i : Fin r, (pathGraph r).degree i = 2 * (pathGraph r).edgeFinset.card :=
    (pathGraph r).sum_degrees_eq_twice_card_edges
  have hsum_inr : ∑ i : Fin r, ∑ k : Fin (p i), (catGraph' p).degree (.inr ⟨i, k⟩) =
      ∑ i : Fin r, p i := by
    simp [degree_catGraph'_inr]
  rw [hsum_inl, hsum_path, hsum_inr] at hsum_deg
  rw [card_catGraph'_vertex]
  have h2eq : 2 * (pathGraph r).edgeFinset.card + ∑ i : Fin r, p i + ∑ i : Fin r, p i =
      2 * ((pathGraph r).edgeFinset.card + ∑ i : Fin r, p i) := by ring
  have hedge : (catGraph' p).edgeFinset.card =
      (pathGraph r).edgeFinset.card + ∑ i : Fin r, p i := by omega
  rw [hedge]
  omega

private lemma isCaterpillar_catGraph' {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r) :
    (catGraph' p).IsCaterpillar := by
  rw [isCaterpillar_iff, isCaterpillarForest_iff]
  refine ⟨isTree_catGraph' p hr, (isTree_catGraph' p hr).isAcyclic, ?_⟩
  intro v u₁ u₂ u₃ h1 h2 h3 hu1 hu2 hu3
  have hinl : ∀ w, (catGraph' p).neighborSet w |>.Nontrivial → ∃ i : Fin r, w = .inl i := by
    rintro (i | ⟨i, k⟩) hw
    · exact ⟨i, rfl⟩
    · exfalso
      obtain ⟨a, ha, b, hb, hab⟩ := hw
      rcases a with ja | ⟨ja, la⟩ <;> rcases b with jb | ⟨jb, lb⟩
      · rw [mem_neighborSet, catGraph'_adj_inr_inl] at ha hb
        exact hab (congrArg Sum.inl (ha.symm.trans hb))
      · exact hb
      · exact ha
      · exact ha
  rcases hinl u₁ hu1 with ⟨j₁, rfl⟩
  rcases hinl u₂ hu2 with ⟨j₂, rfl⟩
  rcases hinl u₃ hu3 with ⟨j₃, rfl⟩
  rcases v with iv | ⟨iv, kv⟩
  · simp only [catGraph'_adj_inl_inl, pathGraph_adj] at h1 h2 h3
    simp only [Sum.inl.injEq, Fin.ext_iff]
    omega
  · simp only [catGraph'_adj_inr_inl] at h1 h2 h3
    left
    exact congrArg Sum.inl (h1.symm.trans h2)

/-- Spine leaf-count profile `Fin (n + 2) → ℕ` for a $t$-toed caterpillar with `n` interior
spine vertices, assigning `0` leaves to the spine endpoints `0` and `n + 1` and `t` toes to every
interior spine vertex `1, ..., n`. -/
@[expose] def tToedSeq (n t : ℕ) (i : Fin (n + 2)) : ℕ :=
  if i.val = 0 ∨ i.val = n + 1 then 0 else t

/-- Definitional unfolding of `tToedSeq`. -/
theorem tToedSeq_def (n t : ℕ) (i : Fin (n + 2)) :
    tToedSeq n t i = if i.val = 0 ∨ i.val = n + 1 then 0 else t := rfl

/-- At the left spine endpoint `0`, `tToedSeq n t 0 = 0`. -/
theorem tToedSeq_zero (n t : ℕ) : tToedSeq n t 0 = 0 := by
  simp [tToedSeq_def]

/-- At the right spine endpoint `Fin.last (n + 1)`, `tToedSeq n t (Fin.last (n + 1)) = 0`. -/
theorem tToedSeq_last (n t : ℕ) : tToedSeq n t (Fin.last (n + 1)) = 0 := by
  simp [tToedSeq_def]

/-- At each interior spine index `i.succ.castSucc` (`i : Fin n`), `tToedSeq` equals `t`. -/
theorem tToedSeq_succ_castSucc (n t : ℕ) (i : Fin n) :
    tToedSeq n t i.succ.castSucc = t := by
  have hi := i.isLt
  simp [tToedSeq_def]
  omega

/-- Parameterized $t$-toed caterpillar on a spine of `n + 2` vertices (`n` interior vertices each
with `t` attached toes, `n * (t + 1) + 2` vertices in total). -/
def tToedCaterpillarGraph (n t : ℕ) :
    SimpleGraph (Fin (n + 2) ⊕ (Σ i : Fin (n + 2), Fin (tToedSeq n t i))) where
  Adj
    | .inl i, .inl j => (pathGraph (n + 2)).Adj i j
    | .inl i, .inr x => i = x.1
    | .inr x, .inl j => x.1 = j
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => fun h ↦ h.symm
    | .inl _, .inr _ => fun h ↦ h.symm
    | .inr _, .inl _ => fun h ↦ h.symm
    | .inr _, .inr _ => fun h ↦ h
  loopless.irrefl
    | .inl i => (pathGraph (n + 2)).loopless.irrefl i
    | .inr _ => False.elim

private lemma tToedCaterpillarGraph_eq_catGraph' (n t : ℕ) :
    tToedCaterpillarGraph n t = catGraph' (tToedSeq n t) := by
  ext (i₁ | x₁) (i₂ | x₂) <;> rfl

/-- Adjacency between spine vertices in `tToedCaterpillarGraph`. -/
@[simp]
theorem tToedCaterpillarGraph_adj_inl_inl {n t : ℕ} {i j : Fin (n + 2)} :
    (tToedCaterpillarGraph n t).Adj (.inl i) (.inl j) ↔ (pathGraph (n + 2)).Adj i j := Iff.rfl

/-- Adjacency from a spine vertex to a toe leaf in `tToedCaterpillarGraph`. -/
@[simp]
theorem tToedCaterpillarGraph_adj_inl_inr {n t : ℕ} {i : Fin (n + 2)}
    {x : Σ j : Fin (n + 2), Fin (tToedSeq n t j)} :
    (tToedCaterpillarGraph n t).Adj (.inl i) (.inr x) ↔ i = x.1 := Iff.rfl

/-- Adjacency from a toe leaf to a spine vertex in `tToedCaterpillarGraph`. -/
@[simp]
theorem tToedCaterpillarGraph_adj_inr_inl {n t : ℕ} {x : Σ i : Fin (n + 2), Fin (tToedSeq n t i)}
    {j : Fin (n + 2)} :
    (tToedCaterpillarGraph n t).Adj (.inr x) (.inl j) ↔ x.1 = j := Iff.rfl

/-- Non-adjacency between toe leaves in `tToedCaterpillarGraph`. -/
@[simp]
theorem tToedCaterpillarGraph_adj_inr_inr {n t : ℕ}
    {x y : Σ i : Fin (n + 2), Fin (tToedSeq n t i)} :
    (tToedCaterpillarGraph n t).Adj (.inr x) (.inr y) ↔ False := Iff.rfl

/-- The $t$-toed caterpillar with `n` interior spine vertices has `n * (t + 1) + 2` vertices. -/
theorem card_tToedCaterpillarGraph (n t : ℕ) :
    Fintype.card (Fin (n + 2) ⊕ (Σ i : Fin (n + 2), Fin (tToedSeq n t i))) =
      n * (t + 1) + 2 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : (∑ i : Fin (n + 2), tToedSeq n t i) = n * t := by
    rw [Fin.sum_univ_castSucc, tToedSeq_last, add_zero, Fin.sum_univ_succ]
    change tToedSeq n t 0 + ∑ i : Fin n, tToedSeq n t i.succ.castSucc = n * t
    rw [tToedSeq_zero, zero_add]
    have hrest : (∑ i : Fin n, tToedSeq n t i.succ.castSucc) = ∑ _i : Fin n, t :=
      Finset.sum_congr rfl fun i _ ↦ tToedSeq_succ_castSucc n t i
    rw [hrest, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsum]
  ring

/-- Every $t$-toed caterpillar `tToedCaterpillarGraph n t` is a tree. -/
theorem isTree_tToedCaterpillarGraph (n t : ℕ) : (tToedCaterpillarGraph n t).IsTree := by
  rw [tToedCaterpillarGraph_eq_catGraph']
  exact isTree_catGraph' _ (by omega)

/-- Every $t$-toed caterpillar `tToedCaterpillarGraph n t` satisfies `SimpleGraph.IsCaterpillar`. -/
theorem isCaterpillar_tToedCaterpillarGraph (n t : ℕ) :
    (tToedCaterpillarGraph n t).IsCaterpillar := by
  rw [tToedCaterpillarGraph_eq_catGraph']
  exact isCaterpillar_catGraph' _ (by omega)

private def tToedIsoCatGraph' {n t : ℕ} {q : Fin (n + 2) → ℕ} (hq : q = tToedSeq n t) :
    tToedCaterpillarGraph n t ≃g catGraph' q where
  toEquiv := Equiv.sumCongr (Equiv.refl _)
    (Equiv.sigmaCongrRight fun i ↦
      { toFun := Fin.cast (by rw [hq])
        invFun := Fin.cast (by rw [hq])
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })
  map_rel_iff' {u v} := by
    subst hq
    rcases u with i | ⟨i, k⟩ <;> rcases v with j | ⟨j, l⟩ <;> simp

/-- Every interior spine vertex `.inl i.succ.castSucc` (`i : Fin n`) of `tToedCaterpillarGraph n t`
has degree `t + 2`. -/
theorem degree_tToedCaterpillarGraph_interior (n t : ℕ) (i : Fin n)
    [(tToedCaterpillarGraph n t).LocallyFinite] :
    (tToedCaterpillarGraph n t).degree (.inl i.succ.castSucc) = t + 2 := by
  classical
  let hiso := tToedIsoCatGraph' (n := n) (t := t) rfl
  have h1 : (tToedCaterpillarGraph n t).degree (.inl i.succ.castSucc) =
      (catGraph' (tToedSeq n t)).degree (hiso (.inl i.succ.castSucc)) := by
    rw [← hiso.degree_eq (.inl i.succ.castSucc)]
  have happ : hiso (.inl i.succ.castSucc) = .inl i.succ.castSucc := rfl
  rw [h1, happ, degree_catGraph'_inl_of_interior _ (by simp) (by simp [i.isLt]),
    tToedSeq_succ_castSucc]

private lemma tToedSeq_one_eq_iff {t : ℕ} {i : Fin 3} (k : Fin (tToedSeq 1 t i)) :
    i = 1 ∧ k.val < t := by
  have hk := k.isLt
  have hi1 : i = 1 := by
    by_contra hne
    have h02 : i.val = 0 ∨ i.val = 2 := by
      have := i.isLt
      have : i.val ≠ 1 := fun h ↦ hne (Fin.ext h)
      omega
    have hz : tToedSeq 1 t i = 0 := by
      rw [tToedSeq_def]
      rcases h02 with hi0 | hi2
      · simp [hi0]
      · simp [hi2]
    omega
  refine ⟨hi1, ?_⟩
  subst hi1
  simpa [tToedSeq_def] using hk

private lemma isOddPrime_tToedCaterpillarGraph_one (t : ℕ) :
    (tToedCaterpillarGraph 1 t).IsOddPrime := by
  let f : Fin 3 ⊕ (Σ i : Fin 3, Fin (tToedSeq 1 t i)) → ℕ
    | .inl i =>
        if i.val = 0 then t + 1
        else if i.val = 1 then 0
        else t + 2
    | .inr ⟨_, k⟩ => k.val + 1
  refine isOddPrime_of_index f ?_ ?_ ?_
  · rintro (i₁ | ⟨i₁, k₁⟩) (i₂ | ⟨i₂, k₂⟩) h
    · fin_cases i₁ <;> fin_cases i₂ <;> dsimp only [f] at h <;> simp at h ⊢
    · obtain ⟨rfl, hk⟩ := tToedSeq_one_eq_iff k₂
      fin_cases i₁ <;> dsimp only [f] at h <;> simp at h <;> omega
    · obtain ⟨rfl, hk⟩ := tToedSeq_one_eq_iff k₁
      fin_cases i₂ <;> dsimp only [f] at h <;> simp at h <;> omega
    · obtain ⟨rfl, hk₁⟩ := tToedSeq_one_eq_iff k₁
      obtain ⟨rfl, hk₂⟩ := tToedSeq_one_eq_iff k₂
      dsimp only [f] at h
      exact congrArg Sum.inr (congrArg (Sigma.mk 1) (Fin.ext (by omega)))
  · intro u
    rw [card_tToedCaterpillarGraph]
    rcases u with i | ⟨i, k⟩
    · fin_cases i <;> simp [f]
    · obtain ⟨rfl, hk⟩ := tToedSeq_one_eq_iff k
      dsimp only [f]
      omega
  · rintro (i₁ | ⟨i₁, k₁⟩) (i₂ | ⟨i₂, k₂⟩) hadj
    · rw [tToedCaterpillarGraph_adj_inl_inl, pathGraph_adj] at hadj
      fin_cases i₁ <;> fin_cases i₂ <;> simp at hadj <;> simp [f]
    · rw [tToedCaterpillarGraph_adj_inl_inr] at hadj
      dsimp only at hadj
      subst hadj
      obtain ⟨rfl, _⟩ := tToedSeq_one_eq_iff k₂
      simp [f]
    · rw [tToedCaterpillarGraph_adj_inr_inl] at hadj
      dsimp only at hadj
      subst hadj
      obtain ⟨rfl, _⟩ := tToedSeq_one_eq_iff k₁
      simp [f]
    · exact False.elim hadj

private lemma isOddPrime_tToedCaterpillarGraph_add_two (m t : ℕ) :
    (tToedCaterpillarGraph (m + 2) t).IsOddPrime := by
  classical
  let n := m + 2
  let M := n * (t + 1)
  let L₁ := 2 * M + 1
  let rankU : ℕ := if Nat.Coprime 3 L₁ then M + 1 else M
  let rankW : ℕ := if Nat.Coprime 3 L₁ then M else M + 1
  have hw_cop3 : Nat.Coprime 3 (2 * rankW + 1) := by
    by_cases h3 : Nat.Coprime 3 L₁
    · have h2rw : 2 * rankW + 1 = L₁ := by simp [rankW, h3, L₁]
      rwa [h2rw]
    · have h3dvd : 3 ∣ L₁ := by
        by_contra hndvd
        exact h3 ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hndvd)
      have h3ndvd : ¬ 3 ∣ L₁ + 2 := by rcases h3dvd with ⟨q, hq⟩; omega
      have hcop : Nat.Coprime 3 (L₁ + 2) := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3ndvd
      have h2rw : 2 * rankW + 1 = L₁ + 2 := by simp [rankW, h3, L₁]; omega
      rwa [h2rw]
  obtain ⟨σ, hσ_last, hσ_fix, hσ_dist⟩ :=
    exists_perm_fin_natDist_eq_two_pow (m + 1) ⟨1, by omega⟩
  have hσ_zero : σ 0 = 0 := hσ_fix 0 (by simp)
  let τ : Fin t → Equiv.Perm (Fin n) := fun b ↦
    (Nat.exists_perm_coprime_odd_block n (b.val + 1)).choose
  have hτ : ∀ (b : Fin t) (x : Fin n),
      Nat.Coprime (2 * x.val + 1) (2 * ((b.val + 1) * n + (τ b x).val) + 1) := fun b x ↦ by
    have hs := (Nat.exists_perm_coprime_odd_block n (b.val + 1)).choose_spec x
    rwa [show 2 * ((b.val + 1) * n + (τ b x).val) + 1 =
      2 * (b.val + 1) * n + 2 * (τ b x).val + 1 by ring]
  let f : Fin (n + 2) ⊕ (Σ i : Fin (n + 2), Fin (tToedSeq n t i)) → ℕ
    | .inl i =>
        if _h0 : i.val = 0 then rankU
        else if _hlast : i.val = n + 1 then rankW
        else (σ ⟨i.val - 1, by have := i.isLt; omega⟩).val
    | .inr ⟨i, k⟩ =>
        if h0 : i.val = 0 then
          False.elim (by have hk := k.isLt; simp [tToedSeq_def, h0] at hk)
        else if hlast : i.val = n + 1 then
          False.elim (by have hk := k.isLt; simp [tToedSeq_def, hlast] at hk)
        else
          let j : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
          let b : Fin t := ⟨k.val, by simpa [tToedSeq_def, h0, hlast] using k.isLt⟩
          (b.val + 1) * n + (τ b (σ j)).val
  have hM_eq : M = n * (t + 1) := rfl
  have hMn : n ≤ M := Nat.le_mul_of_pos_right n (Nat.succ_pos t)
  have hrankU_ge : M ≤ rankU := by dsimp only [rankU]; split_ifs <;> omega
  have hrankW_ge : M ≤ rankW := by dsimp only [rankW]; split_ifs <;> omega
  have hrankUW_ne : rankU ≠ rankW := by dsimp only [rankU, rankW]; split_ifs <;> omega
  have hf_inr_lt : ∀ (i : Fin (n + 2)) (k : Fin (tToedSeq n t i)),
      n ≤ f (.inr ⟨i, k⟩) ∧ f (.inr ⟨i, k⟩) < M := fun i k ↦ by
    have hk := k.isLt
    by_cases h0 : i.val = 0
    · simp [tToedSeq_def, h0] at hk
    · by_cases hlast : i.val = n + 1
      · simp [tToedSeq_def, hlast] at hk
      · have hk_lt : k.val < t := by simpa [tToedSeq_def, h0, hlast] using hk
        dsimp only [f]
        simp only [h0, hlast, ↓reduceDIte]
        set b : Fin t := ⟨k.val, hk_lt⟩
        set j : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
        have hτ_lt : (τ b (σ j)).val < n := (τ b (σ j)).isLt
        have hlo : n ≤ (b.val + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos _)
        have hhi : (b.val + 1) * n + (τ b (σ j)).val < (t + 1) * n := by
          have hb1 : b.val + 2 ≤ t + 1 := by omega
          have hm := Nat.mul_le_mul_right n hb1
          rw [show (b.val + 2) * n = (b.val + 1) * n + n by ring] at hm
          omega
        change n ≤ (b.val + 1) * n + (τ b (σ j)).val ∧
          (b.val + 1) * n + (τ b (σ j)).val < n * (t + 1)
        rw [Nat.mul_comm n (t + 1)]
        exact ⟨le_trans hlo (Nat.le_add_right _ _), hhi⟩
  refine isOddPrime_of_index f ?_ ?_ ?_
  · rintro (i₁ | ⟨i₁, k₁⟩) (i₂ | ⟨i₂, k₂⟩) h
    · by_cases h10 : i₁.val = 0 <;> by_cases h20 : i₂.val = 0
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · by_cases h2l : i₂.val = n + 1
        · dsimp only [f] at h; simp only [h10, h2l, ↓reduceDIte] at h
          exact False.elim (hrankUW_ne h)
        · dsimp only [f] at h; simp only [h10, h20, h2l, ↓reduceDIte] at h
          have hσlt := (σ ⟨i₂.val - 1, by have := i₂.isLt; omega⟩).isLt
          change rankU = (σ ⟨i₂.val - 1, _⟩).val at h
          omega
      · by_cases h1l : i₁.val = n + 1
        · dsimp only [f] at h; simp only [h20, h1l, ↓reduceDIte] at h
          exact False.elim (hrankUW_ne h.symm)
        · dsimp only [f] at h; simp only [h10, h20, h1l, ↓reduceDIte] at h
          have hσlt := (σ ⟨i₁.val - 1, by have := i₁.isLt; omega⟩).isLt
          change (σ ⟨i₁.val - 1, _⟩).val = rankU at h
          omega
      · by_cases h1l : i₁.val = n + 1 <;> by_cases h2l : i₂.val = n + 1
        · exact congrArg Sum.inl (Fin.ext (by omega))
        · dsimp only [f] at h; simp only [h20, h1l, h2l, ↓reduceDIte] at h
          have hσlt := (σ ⟨i₂.val - 1, by have := i₂.isLt; omega⟩).isLt
          change rankW = (σ ⟨i₂.val - 1, _⟩).val at h
          omega
        · dsimp only [f] at h; simp only [h10, h1l, h2l, ↓reduceDIte] at h
          have hσlt := (σ ⟨i₁.val - 1, by have := i₁.isLt; omega⟩).isLt
          change (σ ⟨i₁.val - 1, _⟩).val = rankW at h
          omega
        · dsimp only [f] at h; simp only [h10, h20, h1l, h2l, ↓reduceDIte] at h
          have hinj := σ.injective (Fin.ext h)
          have hval : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val hinj
          exact congrArg Sum.inl (Fin.ext (by omega))
    · have hr2 := hf_inr_lt i₂ k₂
      by_cases h10 : i₁.val = 0
      · have h1 : f (.inl i₁) = rankU := by dsimp [f]; simp [h10]
        omega
      · by_cases h1l : i₁.val = n + 1
        · have h1 : f (.inl i₁) = rankW := by dsimp [f]; simp [h1l]
          omega
        · dsimp only [f] at h; simp only [h10, h1l, ↓reduceDIte] at h
          have hσlt := (σ ⟨i₁.val - 1, by have := i₁.isLt; omega⟩).isLt
          have h2 : n ≤ f (.inr ⟨i₂, k₂⟩) := hr2.1
          change (σ ⟨i₁.val - 1, _⟩).val = f (.inr ⟨i₂, k₂⟩) at h
          omega
    · have hr1 := hf_inr_lt i₁ k₁
      by_cases h20 : i₂.val = 0
      · have h2 : f (.inl i₂) = rankU := by dsimp [f]; simp [h20]
        omega
      · by_cases h2l : i₂.val = n + 1
        · have h2 : f (.inl i₂) = rankW := by dsimp [f]; simp [h2l]
          omega
        · dsimp only [f] at h; simp only [h20, h2l, ↓reduceDIte] at h
          have hσlt := (σ ⟨i₂.val - 1, by have := i₂.isLt; omega⟩).isLt
          have h1 : n ≤ f (.inr ⟨i₁, k₁⟩) := hr1.1
          change f (.inr ⟨i₁, k₁⟩) = (σ ⟨i₂.val - 1, _⟩).val at h
          omega
    · have h01 : i₁.val ≠ 0 := fun h0 ↦ by have hk := k₁.isLt; simp [tToedSeq_def, h0] at hk
      have hl1 : i₁.val ≠ n + 1 := fun hl ↦ by
        have hk := k₁.isLt
        have hl' : i₁.val = (m + 2) + 1 := hl
        simp [tToedSeq_def, hl'] at hk
      have h02 : i₂.val ≠ 0 := fun h0 ↦ by have hk := k₂.isLt; simp [tToedSeq_def, h0] at hk
      have hl2 : i₂.val ≠ n + 1 := fun hl ↦ by
        have hk := k₂.isLt
        have hl' : i₂.val = (m + 2) + 1 := hl
        simp [tToedSeq_def, hl'] at hk
      have hk1_lt : k₁.val < t := by
        have hk := k₁.isLt
        have hl1' : i₁.val ≠ (m + 2) + 1 := hl1
        have ht1 : tToedSeq (m + 2) t i₁ = t := by
          rw [tToedSeq_def]
          simp [h01, hl1']
        omega
      have hk2_lt : k₂.val < t := by
        have hk := k₂.isLt
        have hl2' : i₂.val ≠ (m + 2) + 1 := hl2
        have ht2 : tToedSeq (m + 2) t i₂ = t := by
          rw [tToedSeq_def]
          simp [h02, hl2']
        omega
      dsimp only [f] at h
      simp only [h01, hl1, h02, hl2, ↓reduceDIte] at h
      have hn_pos : 0 < n := Nat.succ_pos _
      set b₁ : Fin t := ⟨k₁.val, hk1_lt⟩
      set b₂ : Fin t := ⟨k₂.val, hk2_lt⟩
      set j₁ : Fin n := ⟨i₁.val - 1, by have := i₁.isLt; omega⟩
      set j₂ : Fin n := ⟨i₂.val - 1, by have := i₂.isLt; omega⟩
      have hdiv1 : ((b₁.val + 1) * n + (τ b₁ (σ j₁)).val) / n = b₁.val + 1 := by
        rw [add_comm, Nat.add_mul_div_right _ _ hn_pos,
          Nat.div_eq_of_lt (τ b₁ (σ j₁)).isLt, zero_add]
      have hdiv2 : ((b₂.val + 1) * n + (τ b₂ (σ j₂)).val) / n = b₂.val + 1 := by
        rw [add_comm, Nat.add_mul_div_right _ _ hn_pos,
          Nat.div_eq_of_lt (τ b₂ (σ j₂)).isLt, zero_add]
      have hdiv : ((b₁.val + 1) * n + (τ b₁ (σ j₁)).val) / n =
          ((b₂.val + 1) * n + (τ b₂ (σ j₂)).val) / n := congrArg (· / n) h
      rw [hdiv1, hdiv2] at hdiv
      have hb_eq : b₁ = b₂ := Fin.ext (by omega)
      have hmod1 : ((b₁.val + 1) * n + (τ b₁ (σ j₁)).val) % n = (τ b₁ (σ j₁)).val := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (τ b₁ (σ j₁)).isLt]
      have hmod2 : ((b₂.val + 1) * n + (τ b₂ (σ j₂)).val) % n = (τ b₂ (σ j₂)).val := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (τ b₂ (σ j₂)).isLt]
      have hmod : ((b₁.val + 1) * n + (τ b₁ (σ j₁)).val) % n =
          ((b₂.val + 1) * n + (τ b₂ (σ j₂)).val) % n := congrArg (· % n) h
      rw [hmod1, hmod2, hb_eq] at hmod
      have hj_eq : j₁ = j₂ := σ.injective ((τ b₂).injective (Fin.ext hmod))
      have hi_eq : i₁ = i₂ := Fin.ext (by
        have : j₁.val = j₂.val := congrArg Fin.val hj_eq
        dsimp only [j₁, j₂] at this
        omega)
      subst hi_eq
      exact congrArg Sum.inr (congrArg (Sigma.mk i₁) (Fin.ext (by
        have : b₁.val = b₂.val := congrArg Fin.val hb_eq
        exact this)))
  · intro u
    rw [card_tToedCaterpillarGraph]
    rcases u with i | ⟨i, k⟩
    · by_cases h0 : i.val = 0
      · dsimp only [f, rankU]; simp only [h0, ↓reduceDIte]
        change (if Nat.Coprime 3 L₁ then n * (t + 1) + 1 else n * (t + 1)) < n * (t + 1) + 2
        split_ifs <;> omega
      · by_cases hlast : i.val = n + 1
        · dsimp only [f, rankW]; simp only [hlast, ↓reduceDIte]
          change (if Nat.Coprime 3 L₁ then n * (t + 1) else n * (t + 1) + 1) < n * (t + 1) + 2
          split_ifs <;> omega
        · dsimp only [f]; simp only [h0, hlast, ↓reduceDIte]
          have hσlt : (σ ⟨i.val - 1, by have := i.isLt; omega⟩).val < n :=
            (σ ⟨i.val - 1, by have := i.isLt; omega⟩).isLt
          change (σ ⟨i.val - 1, _⟩).val < n * (t + 1) + 2
          omega
    · exact lt_of_lt_of_le (hf_inr_lt i k).2 (Nat.le_add_right _ _)
  · have hspine : ∀ i i' : Fin (n + 2), i.val + 1 = i'.val →
        Nat.Coprime (2 * f (.inl i) + 1) (2 * f (.inl i') + 1) := fun i i' hii' ↦ by
      by_cases hi0 : i.val = 0
      · have hi'0 : i'.val ≠ 0 := by omega
        have hi'l : i'.val ≠ n + 1 := by dsimp [n] at *; omega
        have hij : (⟨i'.val - 1, by have := i'.isLt; omega⟩ : Fin n) = 0 := Fin.ext (by simp; omega)
        dsimp only [f]
        simp only [hi0, hi'0, hi'l, ↓reduceDIte, hij, hσ_zero, Fin.val_zero, mul_zero, zero_add]
        exact Nat.coprime_one_right _
      · by_cases hi'l : i'.val = n + 1
        · have hil : i.val ≠ n + 1 := by omega
          have hij : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin n) = Fin.last (m + 1) :=
            Fin.ext (by simp [n]; omega)
          have hσl : (σ ⟨i.val - 1, by have := i.isLt; omega⟩).val = 1 := by
            rw [hij, hσ_last]
          have hi'0 : i'.val ≠ 0 := by omega
          dsimp only [f]
          simp only [hi0, hil, hi'l, ↓reduceDIte, hσl]
          exact hw_cop3
        · have hil : i.val ≠ n + 1 := by omega
          have hi'0 : i'.val ≠ 0 := by omega
          have hi_lt : i.val - 1 < m + 1 := by dsimp [n] at *; omega
          let k : Fin (m + 1) := ⟨i.val - 1, hi_lt⟩
          have hk1 : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin n) = k.castSucc :=
            Fin.ext rfl
          have hk2 : (⟨i'.val - 1, by have := i'.isLt; omega⟩ : Fin n) = k.succ :=
            Fin.ext (by simp [k]; omega)
          obtain ⟨r, hr⟩ := hσ_dist k
          dsimp only [f]
          simp only [hi0, hil, hi'0, hi'l, ↓reduceDIte, hk1, hk2]
          refine nat_coprime_of_odd_of_dist_eq_two_pow (k := r + 1) (by omega) ⟨_, rfl⟩ ?_
          rw [pow_succ']
          rcases le_total (σ k.castSucc).val (σ k.succ).val with hle | hle
          · rw [Nat.dist_eq_sub_of_le hle] at hr; exact Or.inl (by omega)
          · rw [Nat.dist_eq_sub_of_le_right hle] at hr; exact Or.inr (by omega)
    have hleaf : ∀ (i : Fin (n + 2)) (k : Fin (tToedSeq n t i)),
        Nat.Coprime (2 * f (.inl i) + 1) (2 * f (.inr ⟨i, k⟩) + 1) := fun i k ↦ by
      have hk := k.isLt
      have h0 : i.val ≠ 0 := fun h ↦ by simp [tToedSeq_def, h] at hk
      have hl : i.val ≠ n + 1 := fun h ↦ by simp [tToedSeq_def, h] at hk
      dsimp only [f]
      simp only [h0, hl, ↓reduceDIte]
      exact hτ ⟨k.val, by simpa [tToedSeq_def, h0, hl] using hk⟩
        (σ ⟨i.val - 1, by have := i.isLt; omega⟩)
    rintro (i₁ | ⟨i₁, k₁⟩) (i₂ | ⟨i₂, k₂⟩) hadj
    · rw [tToedCaterpillarGraph_adj_inl_inl, pathGraph_adj] at hadj
      rcases hadj with h | h
      · exact hspine i₁ i₂ h
      · exact (hspine i₂ i₁ h).symm
    · rw [tToedCaterpillarGraph_adj_inl_inr] at hadj
      dsimp only at hadj
      subst hadj
      exact hleaf i₁ k₂
    · rw [tToedCaterpillarGraph_adj_inr_inl] at hadj
      dsimp only at hadj
      subst hadj
      exact (hleaf i₁ k₁).symm
    · exact False.elim hadj

private lemma isEmpty_tToed_leaf {t : ℕ} (i : Fin 2) (k : Fin (tToedSeq 0 t i)) : False := by
  have hk := k.isLt
  have h01 : i.val = 0 ∨ i.val = 1 := by omega
  have hz : tToedSeq 0 t i = 0 := by
    rw [tToedSeq_def]
    rcases h01 with hi0 | hi1
    · simp [hi0]
    · simp [hi1]
  omega

/-- Every $t$-toed caterpillar `tToedCaterpillarGraph n t` admits an odd prime labeling for all
`n, t : ℕ`. -/
theorem isOddPrime_tToedCaterpillarGraph (n t : ℕ) : (tToedCaterpillarGraph n t).IsOddPrime := by
  match n with
  | 0 =>
    let f₀ : Fin 2 ⊕ (Σ i : Fin 2, Fin (tToedSeq 0 t i)) → ℕ
      | .inl i => i.val
      | .inr ⟨i, k⟩ => absurd (isEmpty_tToed_leaf i k) False.elim
    refine isOddPrime_of_index f₀ ?_ ?_ ?_
    · rintro (i₁ | ⟨i₁, k₁⟩) (i₂ | ⟨i₂, k₂⟩) h
      · exact congrArg Sum.inl (Fin.ext h)
      · exact False.elim (isEmpty_tToed_leaf i₂ k₂)
      · exact False.elim (isEmpty_tToed_leaf i₁ k₁)
      · exact False.elim (isEmpty_tToed_leaf i₁ k₁)
    · rintro (i | ⟨i, k⟩)
      · rw [card_tToedCaterpillarGraph]; change i.val < 0 * (t + 1) + 2; omega
      · exact False.elim (isEmpty_tToed_leaf i k)
    · rintro (i₁ | ⟨i₁, k₁⟩) (i₂ | ⟨i₂, k₂⟩) hadj
      · rw [tToedCaterpillarGraph_adj_inl_inl, pathGraph_adj] at hadj
        fin_cases i₁ <;> fin_cases i₂ <;> simp at hadj <;> simp [f₀]
      · exact False.elim (isEmpty_tToed_leaf i₂ k₂)
      · exact False.elim (isEmpty_tToed_leaf i₁ k₁)
      · exact False.elim hadj
  | 1 => exact isOddPrime_tToedCaterpillarGraph_one t
  | m + 2 => exact isOddPrime_tToedCaterpillarGraph_add_two m t

private def catRevIso' {r : ℕ} (p : Fin r → ℕ) :
    catGraph' (p ∘ Fin.rev) ≃g catGraph' p where
  toFun
    | .inl i => .inl i.rev
    | .inr ⟨i, k⟩ => .inr ⟨i.rev, k⟩
  invFun
    | .inl i => .inl i.rev
    | .inr ⟨i, k⟩ => .inr ⟨i.rev, Fin.cast (by simp) k⟩
  left_inv
    | .inl i => by simp
    | .inr ⟨i, k⟩ => by
      refine congrArg Sum.inr (Sigma.ext (Fin.rev_rev i) ?_)
      exact (Fin.heq_ext_iff (by simp)).mpr rfl
  right_inv
    | .inl i => by simp
    | .inr ⟨i, k⟩ => by
      refine congrArg Sum.inr (Sigma.ext (Fin.rev_rev i) ?_)
      exact (Fin.heq_ext_iff (by simp)).mpr rfl
  map_rel_iff' {u v} := by
    rcases u with i | ⟨i, k⟩ <;> rcases v with j | ⟨j, l⟩
    · change (pathGraph r).Adj i.rev j.rev ↔ (pathGraph r).Adj i j
      rw [pathGraph_adj, pathGraph_adj, Fin.val_rev, Fin.val_rev]
      have := i.isLt
      have := j.isLt
      omega
    · simp [Fin.rev_inj]
    · simp [Fin.rev_inj]
    · simp

private def catPeelSeq' {r : ℕ} (p : Fin (r + 1) → ℕ) : Fin (r + 2) → ℕ :=
  Fin.cases 0 (fun j ↦ if j = 0 then p 0 - 1 else p j)

private lemma catPeelSeq'_zero {r : ℕ} (p : Fin (r + 1) → ℕ) : catPeelSeq' p 0 = 0 := by rfl

private lemma catPeelSeq'_succ {r : ℕ} (p : Fin (r + 1) → ℕ) (j : Fin (r + 1)) :
    catPeelSeq' p j.succ = if j = 0 then p 0 - 1 else p j := by rfl

private def catPeelMap' {r : ℕ} (p : Fin (r + 1) → ℕ) (h0 : 1 ≤ p 0) :
    Fin (r + 2) ⊕ (Σ i : Fin (r + 2), Fin (catPeelSeq' p i)) →
      Fin (r + 1) ⊕ (Σ j : Fin (r + 1), Fin (p j))
  | .inl i => Fin.cases (.inr ⟨0, ⟨p 0 - 1, by omega⟩⟩) (fun j ↦ .inl j) i
  | .inr ⟨i, k⟩ =>
    Fin.cases (fun k₀ : Fin (catPeelSeq' p 0) ↦ k₀.elim0)
      (fun (j : Fin (r + 1)) (kj : Fin (catPeelSeq' p j.succ)) ↦
        if hj : j = 0 then
          .inr ⟨0, ⟨kj.val, by
            have hkj := kj.isLt
            simp only [catPeelSeq'_succ, hj, ↓reduceIte] at hkj
            omega⟩⟩
        else
          .inr ⟨j, Fin.cast (by simp [catPeelSeq'_succ, hj]) kj⟩)
      i k

private lemma catPeelMap'_inr_succ {r : ℕ} (p : Fin (r + 1) → ℕ) (h0 : 1 ≤ p 0)
    (j : Fin (r + 1)) (k : Fin (catPeelSeq' p j.succ)) :
    ∃ x : Σ m : Fin (r + 1), Fin (p m),
      catPeelMap' p h0 (.inr ⟨j.succ, k⟩) = .inr x ∧ x.1 = j ∧ x.2.val = k.val := by
  by_cases hj : j = 0
  · subst hj
    exact ⟨⟨0, _⟩, rfl, rfl, rfl⟩
  · refine ⟨⟨j, Fin.cast (by simp [catPeelSeq'_succ, hj]) k⟩, ?_, rfl, rfl⟩
    simp [catPeelMap', hj]

private noncomputable def catPeelIso' {r : ℕ} (p : Fin (r + 1) → ℕ) (h0 : 1 ≤ p 0) :
    catGraph' (catPeelSeq' p) ≃g catGraph' p := by
  have hinj : Function.Injective (catPeelMap' p h0) := by
    rintro (i₁ | ⟨i₁, k₁⟩) (i₂ | ⟨i₂, k₂⟩) heq
    · revert heq
      refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun j₂ ↦ ?_) i₂
      · intro _; rfl
      · intro h; simp [catPeelMap'] at h
      · intro h; simp [catPeelMap'] at h
      · intro h
        simp only [catPeelMap', Fin.cases_succ, Sum.inl.injEq] at h
        exact congrArg Sum.inl (congrArg Fin.succ h)
    · exfalso
      revert heq k₂
      refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁ <;>
        refine Fin.cases (fun k₂ ↦ k₂.elim0) (fun j₂ k₂ heq ↦ ?_) i₂
      · obtain ⟨⟨ym, yk⟩, hy, hyj, hyk⟩ := catPeelMap'_inr_succ p h0 j₂ k₂
        rw [hy] at heq
        simp only [catPeelMap', Fin.cases_zero, Sum.inr.injEq] at heq
        dsimp only at hyj hyk
        obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.mp heq
        obtain rfl : j₂ = 0 := hyj.symm
        have hk₂ := k₂.isLt
        simp only [catPeelSeq'_succ, ↓reduceIte] at hk₂
        have hval : p 0 - 1 = yk.val := congrArg Fin.val (eq_of_heq hh)
        omega
      · obtain ⟨_, hy, _, _⟩ := catPeelMap'_inr_succ p h0 j₂ k₂
        rw [hy] at heq; simp [catPeelMap'] at heq
    · exfalso
      revert heq k₁
      refine Fin.cases ?_ (fun j₂ ↦ ?_) i₂ <;>
        refine Fin.cases (fun k₁ ↦ k₁.elim0) (fun j₁ k₁ heq ↦ ?_) i₁
      · obtain ⟨⟨ym, yk⟩, hy, hyj, hyk⟩ := catPeelMap'_inr_succ p h0 j₁ k₁
        rw [hy] at heq
        simp only [catPeelMap', Fin.cases_zero, Sum.inr.injEq] at heq
        dsimp only at hyj hyk
        obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.mp heq
        obtain rfl : j₁ = 0 := hyj.symm
        have hk₁ := k₁.isLt
        simp only [catPeelSeq'_succ, ↓reduceIte] at hk₁
        have hval : p 0 - 1 = yk.val := congrArg Fin.val (eq_of_heq hh.symm)
        omega
      · obtain ⟨_, hy, _, _⟩ := catPeelMap'_inr_succ p h0 j₁ k₁
        rw [hy] at heq; simp [catPeelMap'] at heq
    · revert heq k₁ k₂
      refine Fin.cases (fun k₁ ↦ k₁.elim0) (fun j₁ k₁ ↦ ?_) i₁
      refine Fin.cases (fun k₂ ↦ k₂.elim0) (fun j₂ k₂ heq ↦ ?_) i₂
      obtain ⟨x, hx, hxj, hxk⟩ := catPeelMap'_inr_succ p h0 j₁ k₁
      obtain ⟨y, hy, hyj, hyk⟩ := catPeelMap'_inr_succ p h0 j₂ k₂
      rw [hx, hy, Sum.inr.injEq] at heq
      subst heq
      obtain rfl : j₁ = j₂ := hxj.symm.trans hyj
      obtain rfl : k₁ = k₂ := Fin.ext (hxk.symm.trans hyk)
      rfl
  have hcard :
      Fintype.card (Fin (r + 2) ⊕ (Σ i : Fin (r + 2), Fin (catPeelSeq' p i))) =
        Fintype.card (Fin (r + 1) ⊕ (Σ j : Fin (r + 1), Fin (p j))) := by
    rw [card_catGraph'_vertex, card_catGraph'_vertex, Fin.sum_univ_succ]
    simp only [catPeelSeq'_zero, catPeelSeq'_succ, zero_add]
    rw [Fin.sum_univ_succ (f := fun j : Fin (r + 1) ↦ if j = 0 then p 0 - 1 else p j),
      Fin.sum_univ_succ (f := p)]
    have hrest : (∑ i : Fin r, if i.succ = 0 then p 0 - 1 else p i.succ) =
        ∑ i : Fin r, p i.succ :=
      Finset.sum_congr rfl fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ (Fin.succ_ne_zero i h).elim
    simp only [↓reduceIte, hrest]
    omega
  have hbij : Function.Bijective (catPeelMap' p h0) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  refine { toEquiv := Equiv.ofBijective (catPeelMap' p h0) hbij, map_rel_iff' := ?_ }
  intro u v
  change (catGraph' p).Adj (catPeelMap' p h0 u) (catPeelMap' p h0 v) ↔
    (catGraph' (catPeelSeq' p)).Adj u v
  have hadj_inl_inr : ∀ (i₁ i₂ : Fin (r + 2)) (k₂ : Fin (catPeelSeq' p i₂)),
      (catGraph' p).Adj (catPeelMap' p h0 (.inl i₁)) (catPeelMap' p h0 (.inr ⟨i₂, k₂⟩)) ↔
        (catGraph' (catPeelSeq' p)).Adj (.inl i₁) (.inr ⟨i₂, k₂⟩) := by
    intro i₁ i₂ k₂
    revert k₂
    refine Fin.cases (fun k₂ ↦ k₂.elim0) (fun j₂ k₂ ↦ ?_) i₂
    obtain ⟨y, hy, rfl, _⟩ := catPeelMap'_inr_succ p h0 j₂ k₂
    rw [hy]
    refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁
    · simp [catPeelMap', (Fin.succ_ne_zero y.1).symm]
    · simp [catPeelMap', Fin.succ_inj]
  rcases u with i₁ | ⟨i₁, k₁⟩ <;> rcases v with i₂ | ⟨i₂, k₂⟩
  · refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun j₂ ↦ ?_) i₂
    · simp [catPeelMap']
    · simp only [catPeelMap', Fin.cases_zero, Fin.cases_succ, catGraph'_adj_inr_inl,
        catGraph'_adj_inl_inl, pathGraph_adj, Fin.val_zero, Fin.val_succ, Fin.ext_iff]; omega
    · simp only [catPeelMap', Fin.cases_zero, Fin.cases_succ, catGraph'_adj_inl_inr,
        catGraph'_adj_inl_inl, pathGraph_adj, Fin.val_zero, Fin.val_succ, Fin.ext_iff]; omega
    · simp only [catPeelMap', Fin.cases_succ, catGraph'_adj_inl_inl, pathGraph_adj, Fin.val_succ]
      omega
  · exact hadj_inl_inr i₁ i₂ k₂
  · simpa only [SimpleGraph.adj_comm] using hadj_inl_inr i₂ i₁ k₁
  · revert k₁ k₂
    refine Fin.cases (fun k₁ ↦ k₁.elim0) (fun j₁ k₁ ↦ ?_) i₁
    refine Fin.cases (fun k₂ ↦ k₂.elim0) (fun j₂ k₂ ↦ ?_) i₂
    obtain ⟨_, hx, _, _⟩ := catPeelMap'_inr_succ p h0 j₁ k₁
    obtain ⟨_, hy, _, _⟩ := catPeelMap'_inr_succ p h0 j₂ k₂
    rw [hx, hy]; simp

private lemma exists_iso_catGraph'_of_card_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsCaterpillar) (hle : Fintype.card V ≤ 2) :
    ∃ (r : ℕ) (p : Fin r → ℕ), Nonempty (G ≃g catGraph' p) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.isTree.connected.nonempty
  rcases (by omega : Fintype.card V = 1 ∨ Fintype.card V = 2) with h1 | h2
  · have hss : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let v₀ : V := hG.isTree.connected.nonempty.some
    refine ⟨1, fun _ ↦ 0, ⟨{
      toFun := fun _ ↦ .inl 0
      invFun := fun | .inl _ => v₀ | .inr ⟨_, k⟩ => k.elim0
      left_inv := fun v ↦ Subsingleton.elim v₀ v
      right_inv := fun
        | .inl i => congrArg Sum.inl (Subsingleton.elim 0 i)
        | .inr ⟨_, k⟩ => k.elim0
      map_rel_iff' := fun {a b} ↦ by rw [Subsingleton.elim a b]; simp }⟩⟩
  · let e₂ : V ≃ Fin 2 := Fintype.equivFinOfCardEq h2
    have hval1 : ∀ {z : V}, e₂ z ≠ 0 → e₂ z = 1 := fun {z} hz ↦ Fin.ext (by
      have := (e₂ z).isLt; have : (e₂ z).val ≠ 0 := fun h ↦ hz (Fin.ext h); omega)
    have hadj01 : G.Adj (e₂.symm 0) (e₂.symm 1) := by
      have hreach01 : G.Reachable (e₂.symm 0) (e₂.symm 1) :=
        hG.isTree.connected.preconnected (e₂.symm 0) (e₂.symm 1)
      have hstep : ∀ {u w : V}, G.Walk u w → u ≠ w → ∃ x : V, G.Adj u x := by
        intro u w p hne; cases p with | nil => exact absurd rfl hne | cons hx _ => exact ⟨_, hx⟩
      obtain ⟨x, hx⟩ := hstep hreach01.some fun h ↦ by
        have : (0 : Fin 2) = 1 := e₂.symm.injective h; omega
      have hne0 : e₂ x ≠ 0 := fun h ↦ G.ne_of_adj hx (e₂.injective (by simpa using h.symm))
      rwa [← (e₂.injective (by simp [hval1 hne0]) : x = e₂.symm 1)]
    refine ⟨1, fun _ ↦ 1, ⟨{
      toFun := fun v ↦ if e₂ v = 0 then .inl 0 else .inr ⟨0, ⟨0, Nat.one_pos⟩⟩
      invFun := fun | .inl _ => e₂.symm 0 | .inr _ => e₂.symm 1
      left_inv := fun v ↦ by
        by_cases h0 : e₂ v = 0
        · simp only [h0, ↓reduceIte]; exact e₂.injective (by simp [h0])
        · simp only [h0, ↓reduceIte]; exact e₂.injective (by simp [hval1 h0])
      right_inv := fun
        | .inl i => by simp [Subsingleton.elim i 0]
        | .inr ⟨i, k⟩ => by simp [Subsingleton.elim i 0, Subsingleton.elim k ⟨0, Nat.one_pos⟩]
      map_rel_iff' := fun {a b} ↦ by
        by_cases ha : e₂ a = 0 <;> by_cases hb : e₂ b = 0
        · obtain rfl : a = b := e₂.injective (ha.trans hb.symm); simp
        · obtain rfl : a = e₂.symm 0 := e₂.injective (by simp [ha])
          obtain rfl : b = e₂.symm 1 := e₂.injective (by simp [hval1 hb]); simp [hadj01]
        · obtain rfl : b = e₂.symm 0 := e₂.injective (by simp [hb])
          obtain rfl : a = e₂.symm 1 := e₂.injective (by simp [hval1 ha]); simp [hadj01.symm]
        · obtain rfl : a = b := e₂.injective ((hval1 ha).trans (hval1 hb).symm); simp }⟩⟩

private lemma exists_iso_catGraph'_of_isCaterpillar {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsCaterpillar) :
    ∃ (r : ℕ) (p : Fin r → ℕ), Nonempty (G ≃g catGraph' p) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_cases hcard3 : 3 ≤ Fintype.card V
  · let spine : Set V := {v | (G.neighborSet v).Nontrivial}
    have hnonleaf_adj : ∀ {v w : V}, G.Adj v w → ¬ (G.neighborSet w).Nontrivial →
        (G.neighborSet v).Nontrivial := by
      intro v w hvw hw
      rw [Set.not_nontrivial_iff] at hw
      by_contra hv; rw [Set.not_nontrivial_iff] at hv
      have hall : ∀ x : V, x = v ∨ x = w := by
        intro x
        obtain ⟨p⟩ := hG.isTree.connected.preconnected v x
        suffices ∀ {a b : V} (q : G.Walk a b), a ∈ ({v, w} : Set V) → b ∈ ({v, w} : Set V) from
          this p (Or.inl rfl)
        intro a b q ha
        induction q with
        | nil => exact ha
        | @cons _ _ _ hab _ ih =>
          refine ih ?_
          rcases ha with rfl | rfl
          · exact Or.inr (hv hab hvw)
          · exact Or.inl (hw hab hvw.symm)
      have hcard_le : Fintype.card V ≤ 2 := by
        calc Fintype.card V ≤ ({v, w} : Finset V).card :=
              Finset.card_le_card fun x _ ↦ by rcases hall x with rfl | rfl <;> simp
          _ ≤ 2 := Finset.card_le_two
      omega
    have hex_spine : spine.Nonempty := by
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, w, hvw⟩ := exists_pair_ne V
      obtain ⟨p⟩ := hG.isTree.connected.preconnected v w
      cases p with
      | nil => exact absurd rfl hvw
      | @cons _ u _ hvu _ =>
        by_cases hu : (G.neighborSet u).Nontrivial
        · exact ⟨u, hu⟩
        · exact ⟨v, hnonleaf_adj hvu hu⟩
    have : Nonempty spine := hex_spine.to_subtype
    have hpre : (G.induce spine).Preconnected :=
      hG.isTree.connected.preconnected.induce_of_degree_eq_one fun v hv ↦ by
        simpa [spine, Set.not_nontrivial_iff] using hv
    have hspine_tree : (G.induce spine).IsTree :=
      ⟨⟨hpre⟩, hG.isTree.isAcyclic.induce spine⟩
    have hspine_deg : ∀ v : spine, (G.induce spine).degree v ≤ 2 := fun v ↦ by
      by_contra hgt; push Not at hgt
      obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp
        (by simpa [card_neighborFinset_eq_degree] using hgt :
          2 < ((G.induce spine).neighborFinset v).card)
      rw [mem_neighborFinset] at hu₁ hu₂ hu₃
      have h := ((isCaterpillarForest_iff G).mp hG.isCaterpillarForest).2
        v.1 u₁.1 u₂.1 u₃.1 hu₁ hu₂ hu₃ u₁.2 u₂.2 u₃.2
      exact h.elim (h12 ∘ Subtype.ext) fun h' ↦ h'.elim (h13 ∘ Subtype.ext) (h23 ∘ Subtype.ext)
    obtain ⟨φ⟩ := hspine_tree.nonempty_iso_pathGraph_of_degree_le_two hspine_deg
    let r : ℕ := Fintype.card spine
    let L : Fin r → Type _ := fun i ↦ {w : V // G.Adj (φ.symm i).1 w ∧ w ∉ spine}
    let p : Fin r → ℕ := fun i ↦ Fintype.card (L i)
    let ψ : ∀ i : Fin r, L i ≃ Fin (p i) := fun i ↦ Fintype.equivFin (L i)
    let F : Fin r ⊕ (Σ i : Fin r, Fin (p i)) → V
      | .inl i => (φ.symm i).1
      | .inr ⟨i, k⟩ => ((ψ i).symm k).1
    have hw_uniq : ∀ {w : V}, w ∉ spine → ∃! u : V, G.Adj w u := fun {w} hw ↦ by
      have hsub : (G.neighborSet w).Subsingleton := Set.not_nontrivial_iff.mp hw
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, hu⟩ := exists_ne w
      obtain ⟨p⟩ := hG.isTree.connected.preconnected w u
      cases p with
      | nil => exact absurd rfl hu
      | @cons _ x _ hwx _ => exact ⟨x, hwx, fun y hy ↦ hsub hy hwx⟩
    have hinj : Function.Injective F := by
      rintro (i₁ | ⟨i₁, k₁⟩) (i₂ | ⟨i₂, k₂⟩) heq
      · exact congrArg Sum.inl (φ.symm.injective (Subtype.ext heq))
      · dsimp only [F] at heq
        exact False.elim (((ψ i₂).symm k₂).2.2 (heq ▸ (φ.symm i₁).2))
      · dsimp only [F] at heq
        exact False.elim (((ψ i₁).symm k₁).2.2 (heq.symm ▸ (φ.symm i₂).2))
      · dsimp only [F] at heq
        have h1 := ((ψ i₁).symm k₁).2
        have h2 := ((ψ i₂).symm k₂).2
        obtain ⟨_, _, huniq⟩ := hw_uniq h1.2
        have hadj1 : G.Adj ((ψ i₁).symm k₁).1 (φ.symm i₁).1 := h1.1.symm
        have hadj2 : G.Adj ((ψ i₁).symm k₁).1 (φ.symm i₂).1 := by
          rw [heq]; exact h2.1.symm
        have hsp : (φ.symm i₁).1 = (φ.symm i₂).1 :=
          (huniq _ hadj1).trans (huniq _ hadj2).symm
        obtain rfl : i₁ = i₂ := φ.symm.injective (Subtype.ext hsp)
        obtain rfl : k₁ = k₂ := (ψ i₁).symm.injective (Subtype.ext heq)
        rfl
    have hsurj : Function.Surjective F := fun w ↦ by
      by_cases hw : w ∈ spine
      · exact ⟨.inl (φ ⟨w, hw⟩), by simp [F]⟩
      · obtain ⟨u, hwu, _⟩ := hw_uniq hw
        have hu : u ∈ spine := hnonleaf_adj hwu.symm hw
        let i : Fin r := φ ⟨u, hu⟩
        have hφi : (φ.symm i).1 = u := congrArg Subtype.val (φ.symm_apply_apply ⟨u, hu⟩)
        have hmem : G.Adj (φ.symm i).1 w ∧ w ∉ spine := ⟨hφi ▸ hwu.symm, hw⟩
        exact ⟨.inr ⟨i, ψ i ⟨w, hmem⟩⟩, by simp [F]⟩
    refine ⟨r, p, ⟨({ toEquiv := Equiv.ofBijective F ⟨hinj, hsurj⟩, map_rel_iff' := ?_ } :
      catGraph' p ≃g G).symm⟩⟩
    intro x y
    change G.Adj (F x) (F y) ↔ (catGraph' p).Adj x y
    rcases x with i | ⟨i, k⟩ <;> rcases y with j | ⟨j, l⟩
    · exact φ.symm.map_adj_iff
    · simp only [F, catGraph'_adj_inl_inr]
      have hw := ((ψ j).symm l).2
      obtain ⟨_, _, huniq⟩ := hw_uniq hw.2
      exact ⟨fun hadj ↦ φ.symm.injective (Subtype.ext ((huniq _ hadj.symm).trans
        (huniq _ hw.1.symm).symm)), fun h ↦ h ▸ hw.1⟩
    · simp only [F, catGraph'_adj_inr_inl]
      have hw := ((ψ i).symm k).2
      obtain ⟨_, _, huniq⟩ := hw_uniq hw.2
      exact ⟨fun hadj ↦ φ.symm.injective (Subtype.ext ((huniq _ hw.1.symm).trans
        (huniq _ hadj).symm)), fun h ↦ h ▸ hw.1.symm⟩
    · simp only [F, catGraph'_adj_inr_inr, iff_false]
      intro hadj
      have h1 := ((ψ i).symm k).2
      have h2 := ((ψ j).symm l).2
      exact h2.2 (hnonleaf_adj hadj.symm h1.2)
  · exact exists_iso_catGraph'_of_card_le_two hG (by omega)

/-- Every finite locally finite caterpillar `G` whose non-leaf interior vertices (vertices of degree
at least `2`) all have the same degree `t + 2` admits an odd prime labeling. -/
theorem isOddPrime_of_isCaterpillar_of_interior_degree_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsCaterpillar) (t : ℕ)
    (hdeg : ∀ v : V, 2 ≤ G.degree v → G.degree v = t + 2) : G.IsOddPrime := by
  classical
  obtain ⟨r, p, ⟨e⟩⟩ := exists_iso_catGraph'_of_isCaterpillar hG
  have hdegp : ∀ w, 2 ≤ (catGraph' p).degree w → (catGraph' p).degree w = t + 2 :=
    fun w hw ↦ by
      rw [← e.symm.degree_eq w] at hw ⊢
      exact hdeg (e.symm w) hw
  refine e.isOddPrime_iff.mpr ?_
  match r with
  | 0 =>
    exfalso
    rcases hG.isTree.connected.nonempty with ⟨v₀⟩
    rcases e v₀ with i | ⟨i, _⟩ <;> exact i.elim0
  | 1 =>
    by_cases hp2 : 2 ≤ p 0
    · have hp0 : p 0 = t + 2 := by
        have hd0 : 2 ≤ (catGraph' p).degree (.inl 0) := by
          rw [degree_catGraph'_inl_of_eq_one p rfl 0]
          exact hp2
        have hd := hdegp (.inl 0) hd0
        rwa [degree_catGraph'_inl_of_eq_one p rfl 0] at hd
      have hpeel1 : 1 ≤ p 0 := by omega
      let p₁ := catPeelSeq' p
      let p₁rev := p₁ ∘ Fin.rev
      have hp₁rev0 : p₁rev 0 = t + 1 := by
        change p₁ (Fin.rev 0) = t + 1
        rw [Fin.rev_zero]
        change p₁ (0 : Fin 1).succ = t + 1
        simp only [p₁, catPeelSeq'_succ]
        simp [hp0]
      have hp₁rev1 : p₁rev 1 = 0 := by
        have h1' : (1 : Fin 2) = Fin.last 1 := rfl
        change p₁ (Fin.rev 1) = 0
        rw [h1', Fin.rev_last]
        exact catPeelSeq'_zero p
      let p₂ := catPeelSeq' p₁rev
      have hp₂_eq : p₂ = tToedSeq 1 t := by
        funext i
        fin_cases i
        · simp [p₂, catPeelSeq'_zero, tToedSeq_zero]
        · have h1 : ((⟨1, by decide⟩ : Fin 3)) = (0 : Fin 2).succ := rfl
          change p₂ (⟨1, by decide⟩ : Fin 3) = tToedSeq 1 t (⟨1, by decide⟩ : Fin 3)
          rw [h1]
          simp only [p₂, catPeelSeq'_succ]
          simp [hp₁rev0, tToedSeq_def]
        · have h2 : ((⟨2, by decide⟩ : Fin 3)) = (1 : Fin 2).succ := rfl
          change p₂ (⟨2, by decide⟩ : Fin 3) = tToedSeq 1 t (⟨2, by decide⟩ : Fin 3)
          rw [h2]
          simp only [p₂, catPeelSeq'_succ]
          simp [hp₁rev1, tToedSeq_def]
      have hiso := ((catPeelIso' p₁rev (by omega)).trans (catRevIso' p₁)).trans
        (catPeelIso' p hpeel1)
      have hiso' : tToedCaterpillarGraph 1 t ≃g catGraph' p :=
        (tToedIsoCatGraph' hp₂_eq).trans hiso
      exact hiso'.isOddPrime_iff.mp (isOddPrime_tToedCaterpillarGraph 1 t)
    · have hp1 : p 0 ≤ 1 := by omega
      refine isOddPrime_of_index (fun | .inl _ => 0 | .inr x => x.2.val + 1) ?_ ?_ ?_
      · rintro (i₁ | ⟨i₁, k₁⟩) (i₂ | ⟨i₂, k₂⟩) h
        · exact congrArg Sum.inl (Subsingleton.elim i₁ i₂)
        · dsimp only at h; omega
        · dsimp only at h; omega
        · obtain rfl : i₁ = i₂ := Subsingleton.elim i₁ i₂
          dsimp only at h; exact congrArg Sum.inr (congrArg (Sigma.mk i₁) (Fin.ext (by omega)))
      · intro v
        rw [card_catGraph'_vertex, Fin.sum_univ_one]
        rcases v with _ | ⟨i, k⟩
        · dsimp only; omega
        · obtain rfl : i = 0 := Subsingleton.elim i 0; have := k.isLt; dsimp only; omega
      · rintro (i₁ | ⟨i₁, k₁⟩) (i₂ | ⟨i₂, k₂⟩) hadj
        · rw [catGraph'_adj_inl_inl, pathGraph_adj] at hadj
          obtain rfl : i₁ = i₂ := Subsingleton.elim i₁ i₂; omega
        · exact Nat.coprime_one_left _
        · exact Nat.coprime_one_right _
        · exact False.elim hadj
  | s + 2 =>
    have hint : ∀ i : Fin (s + 2), 0 < i.val → i.val + 1 < s + 2 → p i = t := fun i hi0 hir ↦ by
      have hd2 : 2 ≤ (catGraph' p).degree (.inl i) := by
        rw [degree_catGraph'_inl_of_interior p hi0 hir]; omega
      have hd := hdegp (.inl i) hd2
      rw [degree_catGraph'_inl_of_interior p hi0 hir] at hd
      omega
    have h0_eq : p 0 = 0 ∨ p 0 = t + 1 := by
      by_cases h1 : 1 ≤ p 0
      · right
        have hd2 : 2 ≤ (catGraph' p).degree (.inl 0) := by
          rw [degree_catGraph'_inl_of_endpoint p (by omega) (Or.inl rfl)]; omega
        have hd := hdegp (.inl 0) hd2
        rw [degree_catGraph'_inl_of_endpoint p (by omega) (Or.inl rfl)] at hd
        omega
      · exact Or.inl (by omega)
    have hlast_eq : p (Fin.last (s + 1)) = 0 ∨ p (Fin.last (s + 1)) = t + 1 := by
      by_cases h1 : 1 ≤ p (Fin.last (s + 1))
      · right
        have hd2 : 2 ≤ (catGraph' p).degree (.inl (Fin.last (s + 1))) := by
          rw [degree_catGraph'_inl_of_endpoint p (by omega) (Or.inr (by simp))]; omega
        have hd := hdegp (.inl (Fin.last (s + 1))) hd2
        rw [degree_catGraph'_inl_of_endpoint p (by omega) (Or.inr (by simp))] at hd
        omega
      · exact Or.inl (by omega)
    obtain ⟨s₁, p₁, hp₁0, hp₁last, hp₁int, ⟨e₁⟩⟩ :
        ∃ (s₁ : ℕ) (p₁ : Fin (s₁ + 2) → ℕ),
          p₁ 0 = 0 ∧ (p₁ (Fin.last (s₁ + 1)) = 0 ∨ p₁ (Fin.last (s₁ + 1)) = t + 1) ∧
          (∀ i : Fin (s₁ + 2), 0 < i.val → i.val + 1 < s₁ + 2 → p₁ i = t) ∧
          Nonempty (catGraph' p₁ ≃g catGraph' p) := by
      rcases h0_eq with h0 | h0
      · exact ⟨s, p, h0, hlast_eq, hint, ⟨Iso.refl⟩⟩
      · refine ⟨s + 1, catPeelSeq' p, catPeelSeq'_zero p, ?_, ?_,
          ⟨catPeelIso' p (by omega)⟩⟩
        · have hne : (Fin.last (s + 1) : Fin (s + 2)) ≠ 0 := Fin.ext_iff.not.mpr (by simp)
          change catPeelSeq' p (Fin.last (s + 1)).succ = 0 ∨
            catPeelSeq' p (Fin.last (s + 1)).succ = t + 1
          simp only [catPeelSeq'_succ, hne, ↓reduceIte]
          exact hlast_eq
        · intro i hi0 hir
          refine Fin.cases (fun h ↦ by simp at h) (fun j _ hir' ↦ ?_) i hi0 hir
          rw [catPeelSeq'_succ]
          by_cases hj : j = 0
          · subst hj; simp [h0]
          · simp only [hj, ↓reduceIte]
            have hj0 : 0 < j.val := by have : j.val ≠ 0 := fun h ↦ hj (Fin.ext h); omega
            simp only [Fin.val_succ] at hir'
            exact hint j hj0 (by omega)
    let p₁rev := p₁ ∘ Fin.rev
    have hrev0 : p₁rev 0 = 0 ∨ p₁rev 0 = t + 1 := by
      change p₁ (Fin.rev 0) = 0 ∨ p₁ (Fin.rev 0) = t + 1
      rw [Fin.rev_zero]
      exact hp₁last
    have hrevlast : p₁rev (Fin.last (s₁ + 1)) = 0 := by
      change p₁ (Fin.rev (Fin.last (s₁ + 1))) = 0
      rw [Fin.rev_last]
      exact hp₁0
    have hrevint : ∀ i : Fin (s₁ + 2), 0 < i.val → i.val + 1 < s₁ + 2 → p₁rev i = t :=
      fun i hi0 hir ↦ hp₁int i.rev (by rw [Fin.val_rev]; omega) (by rw [Fin.val_rev]; omega)
    obtain ⟨s₂, q, hq0, hqlast, hqint, ⟨e₂⟩⟩ :
        ∃ (s₂ : ℕ) (q : Fin (s₂ + 2) → ℕ),
          q 0 = 0 ∧ q (Fin.last (s₂ + 1)) = 0 ∧
          (∀ i : Fin (s₂ + 2), 0 < i.val → i.val + 1 < s₂ + 2 → q i = t) ∧
          Nonempty (catGraph' q ≃g catGraph' p₁rev) := by
      rcases hrev0 with h0 | h0
      · exact ⟨s₁, p₁rev, h0, hrevlast, hrevint, ⟨Iso.refl⟩⟩
      · refine ⟨s₁ + 1, catPeelSeq' p₁rev, catPeelSeq'_zero p₁rev, ?_, ?_,
          ⟨catPeelIso' p₁rev (by omega)⟩⟩
        · have hne : (Fin.last (s₁ + 1) : Fin (s₁ + 2)) ≠ 0 := Fin.ext_iff.not.mpr (by simp)
          change catPeelSeq' p₁rev (Fin.last (s₁ + 1)).succ = 0
          simp only [catPeelSeq'_succ, hne, ↓reduceIte]
          exact hrevlast
        · intro i hi0 hir
          refine Fin.cases (fun h ↦ by simp at h) (fun j _ hir' ↦ ?_) i hi0 hir
          rw [catPeelSeq'_succ]
          by_cases hj : j = 0
          · subst hj; simp [h0]
          · simp only [hj, ↓reduceIte]
            have hj0 : 0 < j.val := by have : j.val ≠ 0 := fun h ↦ hj (Fin.ext h); omega
            simp only [Fin.val_succ] at hir'
            exact hrevint j hj0 (by omega)
    have hq_eq : q = tToedSeq s₂ t := by
      funext i
      by_cases hi0 : i.val = 0
      · rw [show i = 0 from Fin.ext hi0, hq0, tToedSeq_zero]
      · by_cases hil : i.val = s₂ + 1
        · rw [show i = Fin.last (s₂ + 1) from Fin.ext (by simp [hil]), hqlast, tToedSeq_last]
        · have hi_lt := i.isLt
          rw [hqint i (by omega) (by omega)]
          simp [tToedSeq_def, hi0, hil]
    have hiso_top : tToedCaterpillarGraph s₂ t ≃g catGraph' p :=
      (tToedIsoCatGraph' hq_eq).trans (e₂.trans ((catRevIso' p₁).trans e₁))
    exact hiso_top.isOddPrime_iff.mp (isOddPrime_tToedCaterpillarGraph s₂ t)

end TToedCaterpillars

end Papers.arxiv_2208_08488
