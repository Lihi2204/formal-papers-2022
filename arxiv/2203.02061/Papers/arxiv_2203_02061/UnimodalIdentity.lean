module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca, "Dyson's
   crank and unimodal compositions", arXiv:2203.02061 (v1), https://arxiv.org/abs/2203.02061.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Int
public import Papers.arxiv_2203_02061.Defs
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Analytic and Combinatorial Proofs of Theorem 1.1

This module formalizes Section 2 of Cristina Ballantine and Mircea Merca, *Dyson's crank and
unimodal compositions* (`arXiv:2203.02061v1`), proving Theorem 1.1 ($u_0(n) = u_1(n) - u_2(n)$
for all $n \ge 0$) under standard Lean axioms, both analytically and combinatorially.

## Main declarations and source correspondence

* `maxPartIndices_eq_Icc`, `lastMaxIdx_val_add_one`: contiguous maximal-part plateau.
* `card_unimodalCompositionsZero_compMaxPart_eq`, `card_unimodalCompositionsMult_compMaxPart_eq`,
  `hasSum_unimodalSeries_zero`, `hasSum_unimodalSeries_of_pos`, `unimodalSeries_one_sub_two`,
  `unimodalCount_zero_eq_sub_analytic` (`main.tex` lines 323–352, Eqs. –):
  analytic proof of Theorem 1.1 using `finiteQPoch` (`Defs.lean`).
* `phiUnimodal`, `phiUnimodal_injective`, `range_phiUnimodal`, `psiUnimodalEquiv`, `remarkOneEquiv`,
  `unimodalCount_one_eq_sum_compMaxPartCount`, `unimodalCount_zero_eq_sub` (`main.tex` lines
  154–156 & 354–366, Theorem 1.1  and Remark 1): combinatorial proof and Remark 1.
-/

public section
namespace Papers.arxiv_2203_02061

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Contiguous Maximal-Part Plateau in Unimodal Compositions -/

private theorem blocksFun_eq_getElem {n : ℕ} (c : Composition n) (i : Fin c.length) :
    c.blocksFun i = c.blocks[i.1] := rfl

/-- In a unimodal composition `c`, `i` is a mode iff `c.blocksFun i = compMaxPart c`. -/
theorem isModeOfFin_iff_blocksFun_eq_compMaxPart {n : ℕ} {c : Composition n}
    (hc : IsUnimodalFin c.blocksFun) {i : Fin c.length} :
    IsModeOfFin c.blocksFun i ↔ c.blocksFun i = compMaxPart c := by
  refine ⟨fun hi ↦ (compMaxPart_eq_of_isModeOfFin hi).symm, fun hi ↦ ?_⟩
  obtain ⟨t, ht⟩ := isUnimodalFin_iff.mp hc; rw [isModeOfFin_iff]
  refine ⟨fun u v huv hvi ↦ (le_total v t).elim (ht.mono_left huv) fun htv ↦ by
      have := ht.anti_right htv hvi; have := blocksFun_le_compMaxPart c u; omega,
    fun u v hiu huv ↦ (le_total t u).elim (fun htu ↦ ht.anti_right htu huv) fun hut ↦ by
      have := ht.mono_left hiu hut; have := blocksFun_le_compMaxPart c v; omega⟩

/-- Indices between two occurrences of `compMaxPart c` in a unimodal composition also attain it. -/
theorem blocksFun_eq_compMaxPart_of_between {n : ℕ} {c : Composition n}
    (hc : IsUnimodalFin c.blocksFun) {i j l : Fin c.length} (hij : i ≤ j) (hjl : j ≤ l)
    (hi : c.blocksFun i = compMaxPart c) (hl : c.blocksFun l = compMaxPart c) :
    c.blocksFun j = compMaxPart c := by
  have := ((isModeOfFin_iff_blocksFun_eq_compMaxPart hc).mpr hl).mono_left hij hjl
  have := blocksFun_le_compMaxPart c j; omega

/-- The finset of indices at which `c` attains `compMaxPart c`. -/
def maxPartIndices {n : ℕ} (c : Composition n) : Finset (Fin c.length) :=
  univ.filter fun i ↦ c.blocksFun i = compMaxPart c

private theorem maxPartIndices_nonempty {n : ℕ} (hn : 0 < n) (c : Composition n) :
    (maxPartIndices c).Nonempty :=
  let ⟨i, hi⟩ := exists_blocksFun_eq_compMaxPart hn c; ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩

/-- First index attaining `compMaxPart c` in a composition `c` of `n > 0`. -/
def firstMaxIdx {n : ℕ} (hn : 0 < n) (c : Composition n) : Fin c.length :=
  (maxPartIndices c).min' (maxPartIndices_nonempty hn c)

/-- Last index attaining `compMaxPart c` in a composition `c` of `n > 0`. -/
def lastMaxIdx {n : ℕ} (hn : 0 < n) (c : Composition n) : Fin c.length :=
  (maxPartIndices c).max' (maxPartIndices_nonempty hn c)

/-- `c.blocksFun` attains `compMaxPart c` at `firstMaxIdx hn c`. -/
@[simp] theorem blocksFun_firstMaxIdx {n : ℕ} (hn : 0 < n) (c : Composition n) :
    c.blocksFun (firstMaxIdx hn c) = compMaxPart c :=
  (mem_filter.mp (min'_mem (maxPartIndices c) _)).2

/-- `c.blocksFun` attains `compMaxPart c` at `lastMaxIdx hn c`. -/
@[simp] theorem blocksFun_lastMaxIdx {n : ℕ} (hn : 0 < n) (c : Composition n) :
    c.blocksFun (lastMaxIdx hn c) = compMaxPart c :=
  (mem_filter.mp (max'_mem (maxPartIndices c) _)).2

private theorem firstMaxIdx_le_of_eq {n : ℕ} (hn : 0 < n) {c : Composition n} {i : Fin c.length}
    (hi : c.blocksFun i = compMaxPart c) : firstMaxIdx hn c ≤ i :=
  min'_le _ _ (mem_filter.mpr ⟨mem_univ i, hi⟩)
private theorem le_lastMaxIdx_of_eq {n : ℕ} (hn : 0 < n) {c : Composition n} {i : Fin c.length}
    (hi : c.blocksFun i = compMaxPart c) : i ≤ lastMaxIdx hn c :=
  le_max' _ _ (mem_filter.mpr ⟨mem_univ i, hi⟩)
private theorem firstMaxIdx_le_lastMaxIdx {n : ℕ} (hn : 0 < n) (c : Composition n) :
    firstMaxIdx hn c ≤ lastMaxIdx hn c := firstMaxIdx_le_of_eq hn (blocksFun_lastMaxIdx hn c)
private theorem blocksFun_le_sub_one_of_outside {n : ℕ} (hn : 0 < n) {c : Composition n}
    {k : Fin c.length} (hk : k < firstMaxIdx hn c ∨ lastMaxIdx hn c < k) :
    c.blocksFun k ≤ compMaxPart c - 1 :=
  Nat.le_sub_one_of_lt (lt_of_le_of_ne (blocksFun_le_compMaxPart c k) fun h ↦
    hk.elim (·.not_ge (firstMaxIdx_le_of_eq hn h)) (·.not_ge (le_lastMaxIdx_of_eq hn h)))

/-- Occurrences of `compMaxPart c` in any unimodal composition of `n > 0` form `Icc`. -/
theorem maxPartIndices_eq_Icc {n : ℕ} (hn : 0 < n) {c : Composition n}
    (hc : IsUnimodalFin c.blocksFun) :
    maxPartIndices c = Icc (firstMaxIdx hn c) (lastMaxIdx hn c) := by
  ext i; simp only [maxPartIndices, mem_filter, mem_univ, true_and, mem_Icc]
  exact ⟨fun h ↦ ⟨firstMaxIdx_le_of_eq hn h, le_lastMaxIdx_of_eq hn h⟩, fun ⟨h1, h2⟩ ↦
    blocksFun_eq_compMaxPart_of_between hc h1 h2 (blocksFun_firstMaxIdx hn c)
      (blocksFun_lastMaxIdx hn c)⟩

/-- Width relation `(lastMaxIdx hn c).1 + 1 = (firstMaxIdx hn c).1 + compMaxPartCount c`. -/
theorem lastMaxIdx_val_add_one {n : ℕ} (hn : 0 < n) {c : Composition n}
    (hc : IsUnimodalFin c.blocksFun) :
    (lastMaxIdx hn c).1 + 1 = (firstMaxIdx hn c).1 + compMaxPartCount c := by
  rw [compMaxPartCount_eq_card_filter c, show #{i : Fin c.length | c.blocksFun i = compMaxPart c} =
    #(maxPartIndices c) from rfl, maxPartIndices_eq_Icc hn hc, Fin.card_Icc]
  have : (firstMaxIdx hn c).1 ≤ (lastMaxIdx hn c).1 := firstMaxIdx_le_lastMaxIdx hn c; omega

/-! ### Section 2.1: Analytic Proof and Formal $q$-Series Generating Functions -/

private theorem pairwise_rel_of_le {r : ℕ → ℕ → Prop} [Std.Refl r] {l : List ℕ} (hl : l.Pairwise r)
    {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) : r (l[i]'(lt_of_le_of_lt hij hj)) l[j] :=
  (eq_or_lt_of_le hij).elim (fun h ↦ by subst h; exact refl _)
    (List.pairwise_iff_getElem.mp hl i j (lt_of_le_of_lt hij hj) hj)
private def gluePlateau {N m M u v : ℕ} (hM : 0 < M) (huv : u + m * M + v = N)
    (p₁ : u.Partition) (p₂ : v.Partition) : Composition N where
  blocks := p₁.parts.sort (· ≤ ·) ++ List.replicate m M ++ (p₂.parts.sort (· ≤ ·)).reverse
  blocks_pos hx := by
    simp only [List.mem_append, List.mem_reverse, Multiset.mem_sort, List.mem_replicate] at hx
    rcases hx with (hx | ⟨_, rfl⟩) | hx; exacts [p₁.parts_pos hx, hM, p₂.parts_pos hx]
  blocks_sum := by
    have hs {w : ℕ} (p : w.Partition) : (p.parts.sort (· ≤ ·)).sum = w := by
      rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
    simp only [List.sum_append, List.sum_replicate, List.sum_reverse, smul_eq_mul, hs]; omega
private theorem isMode_firstMax {N : ℕ} (hN : 0 < N) {c : Composition N}
    (hc : IsUnimodalFin c.blocksFun) : IsModeOfFin c.blocksFun (firstMaxIdx hN c) :=
  (isModeOfFin_iff_blocksFun_eq_compMaxPart hc).mpr (blocksFun_firstMaxIdx hN c)
private theorem gluePlateau_props {N m M d₂ u v : ℕ} (hN : 0 < N) (hm : 0 < m) (hM : 0 < M)
    (hd₂ : d₂ ≤ M) (huv : u + m * M + v = N)
    {p₁ : u.Partition} (hp₁ : p₁ ∈ Nat.Partition.restricted u (· ≤ M - 1))
    {p₂ : v.Partition} (hp₂ : p₂ ∈ Nat.Partition.restricted v (· ≤ d₂)) :
    let c := gluePlateau hM huv p₁ p₂
    IsUnimodalFin c.blocksFun ∧ compMaxPart c = M ∧ (d₂ < M → compMaxPartCount c = m) ∧
      c.blocks.take (firstMaxIdx hN c).1 = p₁.parts.sort (· ≤ ·) ∧
      c.blocks.drop ((firstMaxIdx hN c).1 + m) = (p₂.parts.sort (· ≤ ·)).reverse := by
  intro c; set l₁ := p₁.parts.sort (· ≤ ·); set l₂ := (p₂.parts.sort (· ≤ ·)).reverse
  have hc_blk : c.blocks = l₁ ++ List.replicate m M ++ l₂ := rfl
  have hl₁ (x) (hx : x ∈ l₁) : x ≤ M - 1 := (mem_filter.mp hp₁).2 x ((Multiset.mem_sort _).mp hx)
  have hl₂ (x) (hx : x ∈ l₂) : x ≤ d₂ :=
    (mem_filter.mp hp₂).2 x ((Multiset.mem_sort _).mp (List.mem_reverse.mp hx))
  have hlen : c.length = l₁.length + m + l₂.length := by
    change c.blocks.length = _; simp [hc_blk, Nat.add_assoc]
  let idx : Fin c.length := ⟨l₁.length, by omega⟩
  have hA : (l₁ ++ List.replicate m M).Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨Multiset.pairwise_sort _ _, List.pairwise_replicate.mpr (Or.inr le_rfl), fun x hx _ hy ↦
      (hl₁ x hx).trans ((Nat.sub_le M 1).trans_eq (List.eq_of_mem_replicate hy).symm)⟩
  have hB : (List.replicate m M ++ l₂).Pairwise (· ≥ ·) := List.pairwise_append.mpr
    ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), List.pairwise_reverse.mpr
      (Multiset.pairwise_sort _ _), fun _ hx y hy ↦
        (hl₂ y hy).trans (hd₂.trans_eq (List.eq_of_mem_replicate hx).symm)⟩
  have hmode : IsModeOfFin c.blocksFun idx := isModeOfFin_iff.mpr ⟨fun i j hij hji ↦ by
      have hjA : j.1 < (l₁ ++ List.replicate m M).length := by
        simp; have : j.1 ≤ l₁.length := hji; omega
      simp only [blocksFun_eq_getElem, hc_blk]
      rw [List.getElem_append_left (lt_of_le_of_lt hij hjA), List.getElem_append_left hjA]
      exact pairwise_rel_of_le hA hij hjA,
    fun i j hij hji ↦ by
      have hiB : l₁.length ≤ i.1 := hij; simp only [blocksFun_eq_getElem, hc_blk, List.append_assoc]
      rw [List.getElem_append_right (hiB.trans hji), List.getElem_append_right hiB]
      exact pairwise_rel_of_le (r := (· ≥ ·)) hB (by omega) (by simp; omega)⟩
  have hidx_eq : c.blocksFun idx = M := by
    simp only [blocksFun_eq_getElem, hc_blk, idx]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right le_rfl]; simp
  have hmax : compMaxPart c = M := (compMaxPart_eq_of_isModeOfFin hmode).trans hidx_eq
  have hfst : (firstMaxIdx hN c).1 = l₁.length :=
    Nat.le_antisymm (firstMaxIdx_le_of_eq hN (hidx_eq.trans hmax.symm)) <| not_lt.mp fun hlt ↦ by
      have h1 := blocksFun_firstMaxIdx hN c
      have h2 : c.blocksFun (firstMaxIdx hN c) ≤ M - 1 := by
        simp only [blocksFun_eq_getElem, hc_blk]; rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left hlt]; exact hl₁ _ (List.getElem_mem _)
      omega
  refine ⟨⟨idx, hmode⟩, hmax, fun _ ↦ ?_, by simp [hc_blk, hfst, List.append_assoc], ?_⟩
  · rw [compMaxPartCount_def, hmax, hc_blk, List.count_append, List.count_append,
      List.count_replicate_self, List.count_eq_zero.mpr fun h ↦ by have := hl₁ M h; omega,
      List.count_eq_zero.mpr fun h ↦ by have := hl₂ M h; omega]; omega
  · rw [hfst, show l₁.length + m = (l₁ ++ List.replicate m M).length by simp, hc_blk,
      List.drop_left]
private theorem splitPlateau_blocks {N m M : ℕ} (hN : 0 < N) {c : Composition N}
    (hc : IsUnimodalFin c.blocksFun) (hmax : compMaxPart c = M)
    (hm_case : m = 1 ∨ compMaxPartCount c = m) :
    let a := (firstMaxIdx hN c).1
    c.blocks = c.blocks.take a ++ List.replicate m M ++ c.blocks.drop (a + m) ∧
      (c.blocks.take a).Pairwise (· ≤ ·) ∧ (∀ x ∈ c.blocks.take a, x ≤ M - 1) ∧
      (c.blocks.drop (a + m)).reverse.Pairwise (· ≤ ·) ∧ (∀ x ∈ c.blocks.drop (a + m), x ≤ M) ∧
      (compMaxPartCount c = m → ∀ x ∈ c.blocks.drop (a + m), x ≤ M - 1) := by
  intro a; have hblen : c.blocks.length = c.length := rfl; have ha_mode := isMode_firstMax hN hc
  have hm_le : m ≤ compMaxPartCount c :=
    hm_case.elim (fun h ↦ h ▸ compMaxPartCount_pos hN c) (·.symm.le)
  have hlast_eq := lastMaxIdx_val_add_one hN hc; have hlast_lt := (lastMaxIdx hN c).2
  have hrep : (c.blocks.drop a).take m = List.replicate m M := by
    apply List.ext_getElem (by simp [hblen]; omega); intro i _ hi₂
    rw [List.getElem_take, List.getElem_drop, List.getElem_replicate]
    have him : i < m := by simpa using hi₂
    have hmem : (⟨a + i, by omega⟩ : Fin c.length) ∈ Icc (firstMaxIdx hN c) (lastMaxIdx hN c) :=
      mem_Icc.mpr ⟨Nat.le_add_right a i, Fin.le_def.mpr (by dsimp; omega)⟩
    rw [← maxPartIndices_eq_Icc hN hc] at hmem
    simpa [blocksFun_eq_getElem, hmax] using (mem_filter.mp hmem).2
  have hblocks : c.blocks = c.blocks.take a ++ List.replicate m M ++ c.blocks.drop (a + m) := by
    conv_lhs => rw [← List.take_append_drop a c.blocks, ← List.take_append_drop m (c.blocks.drop a)]
    rw [hrep, List.drop_drop, ← List.append_assoc]
  refine ⟨hblocks, List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_, fun x hx ↦ ?_,
    List.pairwise_reverse.mpr (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_),
    fun x hx ↦ hmax ▸ mem_blocks_le_compMaxPart (List.mem_of_mem_drop hx), fun hcnt x hx ↦ ?_⟩
  · rw [List.length_take] at hi hj; rw [List.getElem_take, List.getElem_take]
    exact ha_mode.mono_left (a := c.blocksFun) (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩)
      hij.le (Fin.le_def.mpr (by dsimp; omega))
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; rw [List.length_take] at hi
    rw [List.getElem_take]; exact hmax ▸ blocksFun_le_sub_one_of_outside hN (k := ⟨i, by omega⟩)
      (Or.inl (Fin.lt_def.mpr (by dsimp; omega)))
  · rw [List.length_drop, hblen] at hi hj; rw [List.getElem_drop, List.getElem_drop]
    exact ha_mode.anti_right (a := c.blocksFun) (i := ⟨a + m + i, by omega⟩)
      (j := ⟨a + m + j, by omega⟩) (Fin.le_def.mpr (by dsimp; omega))
      (Fin.le_def.mpr (by dsimp; omega))
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; rw [List.length_drop, hblen] at hi
    rw [List.getElem_drop]; exact hmax ▸ blocksFun_le_sub_one_of_outside hN
      (k := ⟨a + m + i, by omega⟩) (Or.inr (Fin.lt_def.mpr (by dsimp; omega)))
private theorem card_plateau_eq_sum_antidiagonal {N m M d₂ : ℕ} (hN : 0 < N) (hm : 0 < m)
    (hM : 0 < M) (hd : d₂ = M ∧ m = 1 ∨ d₂ = M - 1) (hmM : m * M ≤ N) :
    #{c : Composition N | IsUnimodalFin c.blocksFun ∧ (d₂ < M → compMaxPartCount c = m) ∧
      compMaxPart c = M} = ∑ uv ∈ antidiagonal (N - m * M),
        #(Nat.Partition.restricted uv.1 (· ≤ M - 1)) *
          #(Nat.Partition.restricted uv.2 (· ≤ d₂)) := by
  have hd₂ : d₂ ≤ M := by rcases hd with ⟨rfl, _⟩ | rfl <;> omega
  set S := univ.filter fun c : Composition N ↦
    IsUnimodalFin c.blocksFun ∧ (d₂ < M → compMaxPartCount c = m) ∧ compMaxPart c = M
  let pairSum (c : Composition N) : ℕ × ℕ :=
    ((c.blocks.take (firstMaxIdx hN c).1).sum, (c.blocks.drop ((firstMaxIdx hN c).1 + m)).sum)
  have hcase_of {c : Composition N} (hc : c ∈ S) : m = 1 ∨ compMaxPartCount c = m :=
    hd.elim (fun h ↦ Or.inl h.2) fun h ↦ Or.inr ((mem_filter.mp hc).2.2.1 (by omega))
  have hmaps : ∀ c ∈ S, pairSum c ∈ antidiagonal (N - m * M) := fun c hc ↦ by
    obtain ⟨_, huni, _, hmax⟩ := mem_filter.mp hc
    have hb := congrArg List.sum (splitPlateau_blocks hN huni hmax (hcase_of hc)).1
    simp only [List.sum_append, List.sum_replicate, smul_eq_mul, c.blocks_sum] at hb
    rw [mem_antidiagonal]; dsimp [pairSum]; omega
  rw [card_eq_sum_card_fiberwise hmaps]; refine sum_congr rfl fun ⟨u, v⟩ huv ↦ ?_
  have huv' : u + m * M + v = N := by rw [mem_antidiagonal] at huv; omega
  have hsort {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) : (↑l : Multiset ℕ).sort (· ≤ ·) = l :=
    Multiset.coe_sort l (· ≤ ·) ▸
      (List.mergeSort_perm l _).eq_of_pairwise' (List.pairwise_mergeSort' _ l) hl
  let mkPart {w : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hs : l.sum = w) : w.Partition :=
    ⟨↑l, fun hx ↦ hpos _ (Multiset.mem_coe.mp hx), by simpa using hs⟩
  rw [← card_product]; refine card_bij' (fun c hc ↦
      have hp : pairSum c = (u, v) := (mem_filter.mp hc).2
      (mkPart _ (fun _ hx ↦ c.blocks_pos (List.mem_of_mem_take hx)) (congrArg Prod.fst hp),
       mkPart _ (fun _ hx ↦ c.blocks_pos (List.mem_of_mem_drop (List.mem_reverse.mp hx)))
         ((List.sum_reverse _).trans (congrArg Prod.snd hp))))
    (fun p _ ↦ gluePlateau hM huv' p.1 p.2) ?_ ?_ ?_ ?_
  · intro c hc; have hcS := (mem_filter.mp hc).1; obtain ⟨_, huni, hcnt, hmax⟩ := mem_filter.mp hcS
    have hsp := splitPlateau_blocks hN huni hmax (hcase_of hcS)
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun x hx ↦
      hsp.2.2.1 x (Multiset.mem_coe.mp hx)⟩, mem_filter.mpr ⟨mem_univ _, fun x hx ↦ ?_⟩⟩
    have hxd := List.mem_reverse.mp (Multiset.mem_coe.mp hx); rcases hd with ⟨rfl, _⟩ | rfl
    exacts [hsp.2.2.2.2.1 x hxd, hsp.2.2.2.2.2 (hcnt (by omega)) x hxd]
  · intro ⟨p₁, p₂⟩ hp; have hpr := gluePlateau_props hN hm hM hd₂ huv'
      (mem_product.mp hp).1 (mem_product.mp hp).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpr.1, hpr.2.2.1, hpr.2.1⟩, ?_⟩
    dsimp [pairSum]; rw [hpr.2.2.2.1, hpr.2.2.2.2, List.sum_reverse, ← Multiset.sum_coe,
      Multiset.sort_eq, p₁.parts_sum, ← Multiset.sum_coe, Multiset.sort_eq, p₂.parts_sum]
  · intro c hc; have hcS := (mem_filter.mp hc).1; obtain ⟨_, huni, _, hmax⟩ := mem_filter.mp hcS
    have hsp := splitPlateau_blocks hN huni hmax (hcase_of hcS); ext1; simp only [gluePlateau]
    rw [hsort hsp.2.1, hsort hsp.2.2.2.1, List.reverse_reverse]; exact hsp.1.symm
  · intro ⟨p₁, p₂⟩ hp; have hpr := gluePlateau_props hN hm hM hd₂ huv'
      (mem_product.mp hp).1 (mem_product.mp hp).2
    refine Prod.ext (Nat.Partition.ext ?_) (Nat.Partition.ext ?_) <;> dsimp [mkPart]
    exacts [by rw [hpr.2.2.2.1, Multiset.sort_eq],
      by rw [hpr.2.2.2.2, List.reverse_reverse, Multiset.sort_eq]]

/-- `[X^n]` of `X^k / ((X; X)_{k-1}(X; X)_k)` counts unimodal compositions of `n` with max `k`. -/
theorem card_unimodalCompositionsZero_compMaxPart_eq {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (#({c ∈ unimodalCompositionsZero n | compMaxPart c = k}) : ℤ) = coeff n
      ((X : ℤ⟦X⟧) ^ k * Ring.inverse (finiteQPoch (k - 1)) * Ring.inverse (finiteQPoch k)) := by
  rw [mul_assoc, coeff_X_pow_mul']; split_ifs with hkn
  · rw [coeff_mul]; simp only [coeff_ringInverse_finiteQPoch, ← Nat.cast_mul, ← Nat.cast_sum]
    have hcard := card_plateau_eq_sum_antidiagonal (N := n) (m := 1) (M := k) (d₂ := k)
      (lt_of_lt_of_le hk hkn) Nat.one_pos hk (Or.inl ⟨rfl, rfl⟩) (by simpa using hkn)
    rw [one_mul] at hcard; congr 1; rw [← hcard]; congr 1
    ext c; simp [mem_unimodalCompositionsZero_iff]
  · rw [filter_eq_empty_iff.mpr fun c _ _ ↦ by have := compMaxPart_le c; omega]; simp

private theorem hasSum_of_card_fiber {m : ℕ} {f : ℕ → ℤ⟦X⟧} {N B : ℕ → ℕ}
    (S : ∀ n, Finset (Composition (N n))) (hcnt : ∀ n, unimodalCount m n = #(S n))
    (hvan : ∀ n k, B n ≤ k → coeff n (f k) = 0)
    (hbnd : ∀ n, ∀ c ∈ S n, 0 < compMaxPart c ∧ compMaxPart c - 1 < B n)
    (hfib : ∀ n k, (#({c ∈ S n | compMaxPart c = k + 1}) : ℤ) = coeff n (f k)) :
    HasSum f (unimodalSeries m) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [coeff_unimodalSeries, hcnt n]
  have hfin : HasSum (fun k ↦ coeff n (f k)) (∑ k ∈ range (B n), coeff n (f k)) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ hvan n k (by rw [mem_range] at hk; omega)
  suffices hsum : ∑ k ∈ range (B n), coeff n (f k) = (#(S n) : ℤ) by rwa [hsum] at hfin
  rw [card_eq_sum_card_fiberwise (fun c hc ↦ mem_range.mpr (hbnd n c hc).2), Nat.cast_sum]
  refine sum_congr rfl fun k _ ↦ ?_; rw [← hfib n k]; congr 2; ext c; simp only [mem_filter]
  exact and_congr_right fun hc ↦ by have := (hbnd n c hc).1; omega

/-- Convergent generating-series expansion (`HasSum` form) for $u_0(n)$:
$\sum_{n=0}^\infty u_0(n) X^n = \sum_{k=0}^\infty X^{k+1} (X; X)_k^{-1} (X; X)_{k+1}^{-1}$. -/
theorem hasSum_unimodalSeries_zero : HasSum (fun k : ℕ ↦ (X : ℤ⟦X⟧) ^ (k + 1) *
    Ring.inverse (finiteQPoch k) * Ring.inverse (finiteQPoch (k + 1))) (unimodalSeries 0) :=
  hasSum_of_card_fiber (B := id) unimodalCompositionsZero unimodalCount_zero_left
    (fun _ _ hk ↦ by rw [mul_assoc, coeff_X_pow_mul', ite_eq_right (by dsimp at hk; omega)])
    (fun n c hc ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn; · simp at hc
      have h1 := compMaxPart_pos hn c; have h2 := compMaxPart_le c; exact ⟨h1, by dsimp; omega⟩)
    fun n k ↦ by simpa using card_unimodalCompositionsZero_compMaxPart_eq (Nat.le_add_left 1 k) n

/-- Generating-series expansion (`tsum` form) for $u_0(n)$:
$\sum_{n=0}^\infty u_0(n) X^n = \sum_{k=0}^\infty X^{k+1} (X; X)_k^{-1} (X; X)_{k+1}^{-1}$. -/
theorem unimodalSeries_zero_eq_tsum : unimodalSeries 0 = ∑' k : ℕ,
    (X : ℤ⟦X⟧) ^ (k + 1) * Ring.inverse (finiteQPoch k) * Ring.inverse (finiteQPoch (k + 1)) :=
  hasSum_unimodalSeries_zero.tsum_eq.symm

/-- `[X^n]` of `X^(m*k) / (X; X)_k^2` counts `c ∈ unimodalCompositionsMult m n` with max `k + 1`. -/
theorem card_unimodalCompositionsMult_compMaxPart_eq {m : ℕ} (hm : 0 < m) (k n : ℕ) :
    (#({c ∈ unimodalCompositionsMult m n | compMaxPart c = k + 1}) : ℤ) =
      coeff n ((X : ℤ⟦X⟧) ^ (m * k) * Ring.inverse (finiteQPoch k) ^ 2) := by
  rw [coeff_X_pow_mul']; split_ifs with hmk
  · rw [sq, coeff_mul]; simp only [coeff_ringInverse_finiteQPoch, ← Nat.cast_mul, ← Nat.cast_sum]
    have hcard := card_plateau_eq_sum_antidiagonal (N := n + m) (m := m) (M := k + 1) (d₂ := k)
      (by omega) hm (Nat.succ_pos k) (Or.inr rfl) (by rw [Nat.mul_add, mul_one]; omega)
    rw [show n + m - m * (k + 1) = n - m * k by rw [Nat.mul_add, mul_one]; omega,
      Nat.add_sub_cancel] at hcard
    congr 1; rw [← hcard]; congr 1; ext c; simp [mem_unimodalCompositionsMult_iff, and_assoc]
  · rw [filter_eq_empty_iff.mpr fun c hc hmax ↦ by
      have hle := compMaxPartCount_mul_le c
      rw [(mem_unimodalCompositionsMult_iff.mp hc).2, hmax, Nat.mul_add, mul_one] at hle; omega]
    simp

/-- Convergent generating-series expansion (`HasSum` form) for $u_m(n)$ when $m > 0$:
$\sum_{n=0}^\infty u_m(n) X^n = \sum_{k=0}^\infty X^{mk} (X; X)_k^{-2}$. -/
theorem hasSum_unimodalSeries_of_pos {m : ℕ} (hm : 0 < m) : HasSum
    (fun k : ℕ ↦ (X : ℤ⟦X⟧) ^ (m * k) * Ring.inverse (finiteQPoch k) ^ 2) (unimodalSeries m) :=
  hasSum_of_card_fiber (B := (· + 1)) (unimodalCompositionsMult m)
    (fun _ ↦ unimodalCount_of_pos hm _)
    (fun _ _ hk ↦ by rw [coeff_X_pow_mul', ite_eq_right (by nlinarith)])
    (fun n c hc ↦ by
      have hle := compMaxPartCount_mul_le c; rw [(mem_unimodalCompositionsMult_iff.mp hc).2] at hle
      have : compMaxPart c ≤ n + 1 := by nlinarith
      exact ⟨compMaxPart_pos (by omega) c, by omega⟩)
    fun n k ↦ card_unimodalCompositionsMult_compMaxPart_eq hm k n

/-- Generating-series expansion (`tsum` form) for $u_m(n)$ when $m > 0$:
$\sum_{n=0}^\infty u_m(n) X^n = \sum_{k=0}^\infty X^{mk} (X; X)_k^{-2}$. -/
theorem unimodalSeries_eq_tsum_of_pos {m : ℕ} (hm : 0 < m) :
    unimodalSeries m = ∑' k : ℕ, (X : ℤ⟦X⟧) ^ (m * k) * Ring.inverse (finiteQPoch k) ^ 2 :=
  (hasSum_unimodalSeries_of_pos hm).tsum_eq.symm

/-- Generating-series subtraction identity
$\sum_{n=0}^\infty u_1(n) X^n - \sum_{n=0}^\infty u_2(n) X^n = \sum_{n=0}^\infty u_0(n) X^n$. -/
theorem unimodalSeries_one_sub_two : unimodalSeries 1 - unimodalSeries 2 = unimodalSeries 0 := by
  have hdiff := (hasSum_unimodalSeries_of_pos Nat.one_pos).sub
    (hasSum_unimodalSeries_of_pos Nat.two_pos)
  have hcancel (k : ℕ) : (1 - (X : ℤ⟦X⟧) ^ (k + 1)) * Ring.inverse (finiteQPoch (k + 1)) =
      Ring.inverse (finiteQPoch k) := (isUnit_finiteQPoch k).mul_left_cancel (by
    rw [← mul_assoc, ← finiteQPoch_succ, Ring.mul_inverse_cancel _ (isUnit_finiteQPoch _),
      Ring.mul_inverse_cancel _ (isUnit_finiteQPoch _)])
  let f (k : ℕ) : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ (1 * k) * Ring.inverse (finiteQPoch k) ^ 2 -
    (X : ℤ⟦X⟧) ^ (2 * k) * Ring.inverse (finiteQPoch k) ^ 2
  have hf_succ : (fun k ↦ f (k + 1)) = fun k : ℕ ↦
      (X : ℤ⟦X⟧) ^ (k + 1) * Ring.inverse (finiteQPoch k) *
        Ring.inverse (finiteQPoch (k + 1)) := by
    ext1 k; dsimp [f]; rw [one_mul, two_mul, pow_add, sq, ← hcancel k]; ring
  have hz := HasSum.zero_add (hf_succ ▸ hasSum_unimodalSeries_zero)
  rw [show f 0 = 0 by simp [f], zero_add] at hz; exact hdiff.unique hz

/-- Analytic coefficient deduction that $u_0(n) = u_1(n) - u_2(n)$ for all $n \ge 0$. -/
theorem unimodalCount_zero_eq_sub_analytic (n : ℕ) :
    (unimodalCount 0 n : ℤ) = (unimodalCount 1 n : ℤ) - (unimodalCount 2 n : ℤ) := by
  simpa using (congrArg (coeff n) unimodalSeries_one_sub_two).symm

/-! ### Section 2.2: Combinatorial Proof and Remark 1 -/

private theorem isModeOfFin_update_self {L : ℕ} {a : Fin L → ℕ} {k : Fin L} {v : ℕ}
    (ha : IsModeOfFin a k) (htop : ∀ r ≠ k, a r ≤ v) : IsModeOfFin (Function.update a k v) k := by
  rw [isModeOfFin_iff]; refine ⟨fun u r hur hrk ↦ ?_, fun u r hku hur ↦ ?_⟩
  · rcases eq_or_lt_of_le hrk with rfl | hlt
    · by_cases hu : u = r; · rw [hu]
      rw [Function.update_self, Function.update_of_ne hu]; exact htop u hu
    · rw [Function.update_of_ne (lt_of_le_of_lt hur hlt).ne, Function.update_of_ne hlt.ne]
      exact ha.mono_left hur hlt.le
  · rcases eq_or_lt_of_le hku with rfl | hgt
    · by_cases hr : r = k; · rw [hr]
      rw [Function.update_self, Function.update_of_ne hr]; exact htop r hr
    · rw [Function.update_of_ne (lt_of_lt_of_le hgt hur).ne', Function.update_of_ne hgt.ne']
      exact ha.anti_right hgt.le hur
private theorem isModeOfFin_update_succ {L : ℕ} {a : Fin L → ℕ} {j j' : Fin L} {v : ℕ}
    (ha : IsModeOfFin a j) (hjj' : j'.1 = j.1 + 1) (hv : v ≤ a j)
    (hafter : ∀ r, j' < r → a r ≤ v) : IsModeOfFin (Function.update a j' v) j := by
  rw [isModeOfFin_iff]; refine ⟨fun u r hur hrj ↦ ?_, fun u r hjr hur ↦ ?_⟩
  · rw [Function.update_of_ne (Fin.ne_of_val_ne (by have : r.1 ≤ j.1 := hrj; omega)),
      Function.update_of_ne (Fin.ne_of_val_ne (by have : r.1 ≤ j.1 := hrj; omega))]
    exact ha.mono_left hur hrj
  · by_cases hr : r = j'
    · subst r; rw [Function.update_self]
      rcases eq_or_lt_of_le (show j.1 ≤ u.1 from hjr) with h | h
      · rw [show u = j from Fin.ext h.symm, Function.update_of_ne (Fin.ne_of_val_ne (by omega))]
        exact hv
      · rw [show u = j' from Fin.ext (by have : u.1 ≤ j'.1 := hur; omega), Function.update_self]
    · by_cases hu : u = j'
      · subst u; rw [Function.update_self, Function.update_of_ne hr]
        exact hafter r (lt_of_le_of_ne hur (Ne.symm hr))
      · rw [Function.update_of_ne hr, Function.update_of_ne hu]; exact ha.anti_right hjr hur
private theorem sum_set_add_getElem : ∀ (l : List ℕ) (i : ℕ) (_ : i < l.length) (v : ℕ),
    (l.set i v).sum + l[i] = l.sum + v
  | [], _, hi, _ => by simp at hi
  | _ :: _, 0, _, _ => by simp; omega
  | _ :: tl, i + 1, hi, v => by
    simp only [List.length_cons, List.set_cons_succ, List.sum_cons, List.getElem_cons_succ] at hi ⊢
    have := sum_set_add_getElem tl i (by omega) v; omega
private def compSet {N M : ℕ} (c : Composition N) (idx : Fin c.length) (v : ℕ) (hv : 0 < v)
    (hsum : N + v = M + c.blocksFun idx) : Composition M where
  blocks := c.blocks.set idx.1 v
  blocks_pos hx := (List.mem_or_eq_of_mem_set hx).elim c.blocks_pos (by omega)
  blocks_sum := by
    have hs := sum_set_add_getElem c.blocks idx.1 idx.2 v
    rw [c.blocks_sum, ← blocksFun_eq_getElem] at hs; omega
private abbrev compAddOne {N : ℕ} (c : Composition N) (idx : Fin c.length) : Composition (N + 1) :=
  compSet c idx (c.blocksFun idx + 1) (Nat.succ_pos _) (by omega)
private abbrev compSubOne {N : ℕ} (c : Composition (N + 1)) (idx : Fin c.length)
    (h2 : 2 ≤ c.blocksFun idx) : Composition N :=
  compSet c idx (c.blocksFun idx - 1) (by omega) (by omega)
private theorem blocksFun_compSet_cast {N M : ℕ} {c : Composition N} {idx : Fin c.length}
    {v : ℕ} {hv : 0 < v} {hsum : N + v = M + c.blocksFun idx} (r : Fin c.length) :
    (compSet c idx v hv hsum).blocksFun (r.cast List.length_set.symm) =
      Function.update c.blocksFun idx v r := by
  change (c.blocks.set idx.1 v)[r.1] = Function.update c.blocksFun idx v r
  rw [List.getElem_set, Function.update_apply]; by_cases h : r = idx; · subst h; simp
  simp [h, show idx.1 ≠ r.1 from fun he ↦ h (Fin.ext he.symm), blocksFun_eq_getElem]
private theorem mode_stats_of_len_eq {M L : ℕ} (c' : Composition M) (hlen : c'.length = L)
    (b : Fin L → ℕ) (hb : ∀ r : Fin L, c'.blocksFun (r.cast hlen.symm) = b r) (k : Fin L)
    (hmode : IsModeOfFin b k) : IsUnimodalFin c'.blocksFun ∧ compMaxPart c' = b k ∧
      compMaxPartCount c' = #{r : Fin L | b r = b k} ∧
      ∀ (hM : 0 < M), (∀ r < k, b r < b k) → (firstMaxIdx hM c').1 = k.1 := by
  subst hlen; simp only [Fin.cast_refl, id_eq] at hb; have hfn : c'.blocksFun = b := funext hb
  have hmax : compMaxPart c' = b k := (compMaxPart_eq_of_isModeOfFin (hfn ▸ hmode)).trans (hb k)
  refine ⟨⟨k, hfn ▸ hmode⟩, hmax, by rw [compMaxPartCount_eq_card_filter, hfn, hmax],
    fun hM hlt ↦ Nat.le_antisymm (firstMaxIdx_le_of_eq hM ((hb k).trans hmax.symm)) ?_⟩
  by_contra! h; exact (hlt _ h).ne ((hb _).symm.trans ((blocksFun_firstMaxIdx hM c').trans hmax))
private theorem compSet_stats {N M : ℕ} (hM : 0 < M) (c : Composition N) (idx : Fin c.length)
    (v : ℕ) (hv : 0 < v) (hsum : N + v = M + c.blocksFun idx) (k : Fin c.length)
    (K : Finset (Fin c.length)) (hmode : IsModeOfFin (Function.update c.blocksFun idx v) k)
    (hK : ∀ r, r ∈ K ↔ Function.update c.blocksFun idx v r = Function.update c.blocksFun idx v k)
    (hlt : ∀ r < k, Function.update c.blocksFun idx v r < Function.update c.blocksFun idx v k) :
    let μ := compSet c idx v hv hsum
    IsUnimodalFin μ.blocksFun ∧ compMaxPart μ = Function.update c.blocksFun idx v k ∧
      compMaxPartCount μ = #K ∧ (firstMaxIdx hM μ).1 = k.1 := by
  intro μ; have hms := mode_stats_of_len_eq μ List.length_set _ blocksFun_compSet_cast k hmode
  have hflt : univ.filter (fun r ↦ Function.update c.blocksFun idx v r =
      Function.update c.blocksFun idx v k) = K := by ext r; simp [hK]
  exact ⟨hms.1, hms.2.1, hms.2.2.1.trans (congrArg card hflt), hms.2.2.2 hM hlt⟩
private theorem exists_succ_blocksFun_iff {n L : ℕ} (μ : Composition (n + 1)) (hlen : μ.length = L)
    (b : Fin L → ℕ) (hb : ∀ r : Fin L, μ.blocksFun (r.cast hlen.symm) = b r) (a : ℕ)
    (ha : (firstMaxIdx (Nat.succ_pos n) μ).1 = a) :
    (∃ hlt : (firstMaxIdx (Nat.succ_pos n) μ).1 + 1 < μ.length,
      μ.blocksFun ⟨(firstMaxIdx (Nat.succ_pos n) μ).1 + 1, hlt⟩ = compMaxPart μ - 1) ↔
      ∃ hlt : a + 1 < L, b ⟨a + 1, hlt⟩ = compMaxPart μ - 1 := by
  subst hlen; simp only [Fin.cast_refl, id_eq] at hb; simp only [funext hb, ha]
private theorem compSubOne_compAddOne {N : ℕ} (c : Composition N) (i : Fin c.length)
    (i' : Fin (compAddOne c i).length) (hi : i'.1 = i.1) (h2 : 2 ≤ (compAddOne c i).blocksFun i') :
    compSubOne (compAddOne c i) i' h2 = c := by
  ext1; change (c.blocks.set i.1 _).set i'.1 ((c.blocks.set i.1 _)[i'.1] - 1) = c.blocks
  simp [hi, blocksFun_eq_getElem]
private theorem compAddOne_compSubOne {N : ℕ} (c : Composition (N + 1)) (i : Fin c.length)
    (h2 : 2 ≤ c.blocksFun i) :
    compAddOne (compSubOne c i h2) (i.cast List.length_set.symm) = c := by
  ext1; change (c.blocks.set i.1 _).set i.1 ((c.blocks.set i.1 _)[i.1] + 1) = c.blocks
  have : 2 ≤ c.blocks[i.1] := h2; simp [blocksFun_eq_getElem]
private theorem two_le_compMaxPart_of_mult {m n : ℕ} (hn : 0 < n) {c : Composition (n + m)}
    (hc : c ∈ unimodalCompositionsMult m n) : 2 ≤ compMaxPart c := by
  rw [mem_unimodalCompositionsMult_iff] at hc; by_contra! hlt
  have hall (i : Fin c.length) : c.blocksFun i = 1 :=
    le_antisymm ((blocksFun_le_compMaxPart c i).trans (by omega)) (c.one_le_blocksFun i)
  have h1 : compMaxPart c = 1 := le_antisymm (by omega) (compMaxPart_pos (by omega) c)
  have hcnt : compMaxPartCount c = c.length := by simp [compMaxPartCount_eq_card_filter, hall, h1]
  have hsum := c.sum_blocksFun; simp [hall] at hsum; omega
private theorem lastMaxIdx_mult_two {n : ℕ} {c : Composition (n + 2)}
    (hc : c ∈ unimodalCompositionsMult 2 n) :
    (lastMaxIdx (Nat.succ_pos _) c).1 = (firstMaxIdx (Nat.succ_pos _) c).1 + 1 := by
  have := lastMaxIdx_val_add_one (Nat.succ_pos _) (mem_unimodalCompositionsMult_iff.mp hc).1
  have := (mem_unimodalCompositionsMult_iff.mp hc).2; omega
private theorem blocksFun_le_sub_one_of_mult_one {n : ℕ} {μ : Composition (n + 1)}
    (hμ : μ ∈ unimodalCompositionsMult 1 n) {r : Fin μ.length}
    (hr : r ≠ firstMaxIdx (Nat.succ_pos n) μ) : μ.blocksFun r ≤ compMaxPart μ - 1 := by
  obtain ⟨h1, h2⟩ := mem_unimodalCompositionsMult_iff.mp hμ
  have := lastMaxIdx_val_add_one (Nat.succ_pos n) h1; have := Fin.val_ne_of_ne hr
  exact blocksFun_le_sub_one_of_outside (Nat.succ_pos n) (by rw [Fin.lt_def, Fin.lt_def]; omega)
private theorem two_le_lastMax {n : ℕ} (hn : 0 < n) {c : Composition (n + 2)}
    (hc : c ∈ unimodalCompositionsMult 2 n) : 2 ≤ c.blocksFun (lastMaxIdx (Nat.succ_pos _) c) :=
  (blocksFun_lastMaxIdx (Nat.succ_pos _) c).symm ▸ two_le_compMaxPart_of_mult hn hc
private theorem two_le_firstMax {n : ℕ} (hn : 0 < n) {μ : Composition (n + 1)}
    (hμ : μ ∈ unimodalCompositionsMult 1 n) : 2 ≤ μ.blocksFun (firstMaxIdx (Nat.succ_pos n) μ) :=
  (blocksFun_firstMaxIdx (Nat.succ_pos n) μ).symm ▸ two_le_compMaxPart_of_mult hn hμ
private theorem phiRaw_props {n : ℕ} (hn : 0 < n) {c : Composition (n + 2)}
    (hc : c ∈ unimodalCompositionsMult 2 n) :
    let μ := compSubOne c (lastMaxIdx (Nat.succ_pos _) c) (two_le_lastMax hn hc)
    μ ∈ unimodalCompositionsMult 1 n ∧ compMaxPart μ = compMaxPart c ∧
      (firstMaxIdx (Nat.succ_pos n) μ).1 = (firstMaxIdx (Nat.succ_pos _) c).1 := by
  have h2 := two_le_lastMax hn hc; have h2M := two_le_compMaxPart_of_mult hn hc
  set j := firstMaxIdx (Nat.succ_pos _) c; set j' := lastMaxIdx (Nat.succ_pos _) c
  have hjj' := lastMaxIdx_mult_two hc
  have hj_mode := isMode_firstMax (Nat.succ_pos _) (mem_unimodalCompositionsMult_iff.mp hc).1
  have hbj : Function.update c.blocksFun j' (c.blocksFun j' - 1) j = compMaxPart c := by
    rw [Function.update_of_ne (Fin.ne_of_val_ne (by omega)), blocksFun_firstMaxIdx]
  have hout (r : Fin c.length) (hr : r ≠ j) (hr' : r ≠ j') : c.blocksFun r ≤ compMaxPart c - 1 := by
    have := Fin.val_ne_of_ne hr; have := Fin.val_ne_of_ne hr'
    exact blocksFun_le_sub_one_of_outside (Nat.succ_pos _) (by rw [Fin.lt_def, Fin.lt_def]; omega)
  have hlt (r : Fin c.length) (hr : r ≠ j) :
      Function.update c.blocksFun j' (c.blocksFun j' - 1) r < compMaxPart c := by
    by_cases hr' : r = j'
    · rw [hr', Function.update_self, blocksFun_lastMaxIdx]; omega
    · rw [Function.update_of_ne hr']; have := hout r hr hr'; omega
  have hp := compSet_stats (Nat.succ_pos n) c j' (c.blocksFun j' - 1) (by omega) (by omega) j {j}
    (isModeOfFin_update_succ hj_mode hjj'
      (by rw [blocksFun_lastMaxIdx, blocksFun_firstMaxIdx]; omega) fun r hr ↦ by
        rw [blocksFun_lastMaxIdx]
        exact hout r (Fin.ne_of_val_ne (by have : j'.1 < r.1 := hr; omega)) hr.ne')
    (fun r ↦ ⟨fun hr ↦ mem_singleton.mp hr ▸ rfl,
      fun hr ↦ mem_singleton.mpr (by by_contra hne; exact (hlt r hne).ne (hr.trans hbj))⟩)
    fun r hr ↦ hbj ▸ hlt r hr.ne
  exact ⟨mem_unimodalCompositionsMult_iff.mpr ⟨hp.1, hp.2.2.1⟩, hp.2.1.trans hbj, hp.2.2.2⟩

/-- Combinatorial map $\varphi : \mathcal{U}_2(n) \to \mathcal{U}_1(n)$ for $n > 0$ obtained by
decrementing the second of the two maximal parts by $1$. -/
def phiUnimodal {n : ℕ} (hn : 0 < n) (c : unimodalCompositionsMult 2 n) :
    unimodalCompositionsMult 1 n :=
  ⟨compSubOne c.1 (lastMaxIdx (Nat.succ_pos _) c.1) (two_le_lastMax hn c.2),
   (phiRaw_props hn c.2).1⟩

/-- The combinatorial map `phiUnimodal hn` is injective for every $n > 0$. -/
theorem phiUnimodal_injective {n : ℕ} (hn : 0 < n) : Function.Injective (phiUnimodal hn) := by
  intro c₁ c₂ heq; have hval : (phiUnimodal hn c₁).1 = (phiUnimodal hn c₂).1 := congrArg (·.1) heq
  have hj'_eq : (lastMaxIdx (Nat.succ_pos _) c₁.1).1 = (lastMaxIdx (Nat.succ_pos _) c₂.1).1 := by
    rw [lastMaxIdx_mult_two c₁.2, lastMaxIdx_mult_two c₂.2, (phiRaw_props hn c₁.2).2.2.symm.trans
      ((congrArg (fun μ ↦ (firstMaxIdx (Nat.succ_pos n) μ).1) hval).trans
        (phiRaw_props hn c₂.2).2.2)]
  have hcongr {μ₁ μ₂ : Composition (n + 1)} (hμ : μ₁ = μ₂) {i₁ : Fin μ₁.length}
      {i₂ : Fin μ₂.length} (hi : i₁.1 = i₂.1) : compAddOne μ₁ i₁ = compAddOne μ₂ i₂ := by
    subst hμ; exact congrArg (compAddOne μ₁) (Fin.ext hi)
  refine Subtype.ext ?_; rw [← compAddOne_compSubOne c₁.1 _ (two_le_lastMax hn c₁.2),
    ← compAddOne_compSubOne c₂.1 _ (two_le_lastMax hn c₂.2)]
  exact hcongr hval hj'_eq

/-- Image characterization of `phiUnimodal hn` for $n > 0$: compositions in $\mathcal{U}_1(n)$
whose part immediately following the unique maximum equals one less than that maximum. -/
theorem range_phiUnimodal {n : ℕ} (hn : 0 < n) :
    Set.range (phiUnimodal hn) = {μ : unimodalCompositionsMult 1 n |
      ∃ hlt : (firstMaxIdx (Nat.succ_pos n) μ.1).1 + 1 < μ.1.length,
        μ.1.blocksFun ⟨(firstMaxIdx (Nat.succ_pos n) μ.1).1 + 1, hlt⟩ = compMaxPart μ.1 - 1} := by
  ext μ; simp only [Set.mem_range, Set.mem_ofPred]; constructor
  · rintro ⟨c, rfl⟩; dsimp only [phiUnimodal]
    have hp := phiRaw_props hn c.2; have hjj' := lastMaxIdx_mult_two c.2
    rw [exists_succ_blocksFun_iff _ List.length_set _ blocksFun_compSet_cast _ hp.2.2]
    exact ⟨hjj' ▸ (lastMaxIdx (Nat.succ_pos _) c.1).2, by
      rw [show (⟨_, _⟩ : Fin c.1.length) = lastMaxIdx (Nat.succ_pos _) c.1 from
        Fin.ext hjj'.symm, Function.update_self, hp.2.1, blocksFun_lastMaxIdx]⟩
  · rintro ⟨hlt, hnext⟩; set j := firstMaxIdx (Nat.succ_pos n) μ.1
    let j1 : Fin μ.1.length := ⟨j.1 + 1, hlt⟩
    have hj1_eq : μ.1.blocksFun j1 = compMaxPart μ.1 - 1 := hnext
    have hj_ne : j ≠ j1 := Fin.ne_of_val_ne (by dsimp [j1]; omega)
    have h2M := two_le_compMaxPart_of_mult hn μ.2
    let b := Function.update μ.1.blocksFun j1 (μ.1.blocksFun j1 + 1)
    have hbj : b j = compMaxPart μ.1 :=
      (Function.update_of_ne hj_ne _ _).trans (blocksFun_firstMaxIdx (Nat.succ_pos n) μ.1)
    have hbj1 : b j1 = compMaxPart μ.1 := by dsimp [b]; rw [Function.update_self]; omega
    have hble (r : Fin μ.1.length) (hr₁ : r ≠ j) (hr₂ : r ≠ j1) : b r ≤ compMaxPart μ.1 - 1 := by
      dsimp [b]; rw [Function.update_of_ne hr₂]; exact blocksFun_le_sub_one_of_mult_one μ.2 hr₁
    have hp := compSet_stats (Nat.succ_pos (n + 1)) μ.1 j1 (μ.1.blocksFun j1 + 1) (Nat.succ_pos _)
      (by omega) j {j, j1}
      (isModeOfFin_update_succ (isMode_firstMax (Nat.succ_pos n)
        (mem_unimodalCompositionsMult_iff.mp μ.2).1) rfl (by rw [blocksFun_firstMaxIdx]; omega)
        fun r hr ↦ (blocksFun_le_sub_one_of_mult_one μ.2
          (Fin.ne_of_val_ne (by have : j1.1 < r.1 := hr; dsimp [j1] at this; omega))).trans
          (by omega))
      (fun r ↦ by
        simp only [mem_insert, mem_singleton]; change _ ↔ b r = b j; rw [hbj]
        exact ⟨fun hr ↦ by rcases hr with rfl | rfl <;> simp [hbj, hbj1],
          fun hr ↦ by by_contra! hne; have := hble r hne.1 hne.2; omega⟩)
      fun r hr ↦ by
        change b r < b j; rw [hbj]
        have := hble r hr.ne (Fin.ne_of_val_ne (by dsimp [j1]; have : r.1 < j.1 := hr; omega))
        omega
    have hc_mem : compAddOne μ.1 j1 ∈ unimodalCompositionsMult 2 n :=
      mem_unimodalCompositionsMult_iff.mpr ⟨hp.1, hp.2.2.1.trans (card_pair hj_ne)⟩
    exact ⟨⟨compAddOne μ.1 j1, hc_mem⟩, Subtype.ext (compSubOne_compAddOne μ.1 j1 _
      ((lastMaxIdx_mult_two hc_mem).trans (congrArg (· + 1) hp.2.2.2))
      (two_le_lastMax hn hc_mem))⟩

private theorem compAddOne_at_max_props {n : ℕ} {c : Composition n}
    (hc : c ∈ unimodalCompositionsZero n) {i : Fin c.length} (hi : c.blocksFun i = compMaxPart c) :
    compAddOne c i ∈ unimodalCompositionsMult 1 n ∧
      compMaxPart (compAddOne c i) = compMaxPart c + 1 ∧
      (firstMaxIdx (Nat.succ_pos n) (compAddOne c i)).1 = i.1 := by
  have hi_mode := (isModeOfFin_iff_blocksFun_eq_compMaxPart
    (mem_unimodalCompositionsZero_iff.mp hc)).mpr hi
  have hlt (r : Fin c.length) (hr : r ≠ i) : Function.update c.blocksFun i (c.blocksFun i + 1) r <
      Function.update c.blocksFun i (c.blocksFun i + 1) i := by
    rw [Function.update_self, Function.update_of_ne hr, hi]
    exact Nat.lt_succ_of_le (blocksFun_le_compMaxPart c r)
  have hp := compSet_stats (Nat.succ_pos n) c i (c.blocksFun i + 1) (Nat.succ_pos _) (by omega)
    i {i} (isModeOfFin_update_self hi_mode fun r _ ↦
      hi ▸ (blocksFun_le_compMaxPart c r).trans (Nat.le_succ _))
    (fun r ↦ ⟨fun hr ↦ mem_singleton.mp hr ▸ rfl,
      fun hr ↦ mem_singleton.mpr (by by_contra hne; exact (hlt r hne).ne hr)⟩)
    fun r hr ↦ hlt r hr.ne
  exact ⟨mem_unimodalCompositionsMult_iff.mpr ⟨hp.1, hp.2.2.1⟩,
    hp.2.1.trans (by rw [Function.update_self, hi]), hp.2.2.2⟩
private theorem psiRaw_props {n : ℕ} (hn : 0 < n) {μ : Composition (n + 1)}
    (hμ : μ ∈ unimodalCompositionsMult 1 n) :
    let ν := compSubOne μ (firstMaxIdx (Nat.succ_pos n) μ) (two_le_firstMax hn hμ)
    ν ∈ unimodalCompositionsZero n ∧
      ν.blocksFun ((firstMaxIdx (Nat.succ_pos n) μ).cast List.length_set.symm) = compMaxPart ν := by
  intro ν; set j := firstMaxIdx (Nat.succ_pos n) μ
  have hms := mode_stats_of_len_eq ν List.length_set _ blocksFun_compSet_cast j
    (isModeOfFin_update_self (isMode_firstMax (Nat.succ_pos n)
      (mem_unimodalCompositionsMult_iff.mp hμ).1) fun r hr ↦
        blocksFun_firstMaxIdx (Nat.succ_pos n) μ ▸ blocksFun_le_sub_one_of_mult_one hμ hr)
  exact ⟨mem_unimodalCompositionsZero_iff.mpr hms.1, (blocksFun_compSet_cast j).trans hms.2.1.symm⟩
private theorem sigma_maxIdx_ext {n : ℕ}
    {p q : Σ c : unimodalCompositionsZero n,
      {i : Fin c.1.length // c.1.blocksFun i = compMaxPart c.1}}
    (hc : p.1 = q.1) (hi : p.2.1.1 = q.2.1.1) : p = q := by
  rcases p with ⟨c, ⟨i, _⟩⟩; rcases q with ⟨d, ⟨k, _⟩⟩
  dsimp at hc hi; subst hc; exact congrArg (Sigma.mk c) (Subtype.ext (Fin.ext hi))

/-- Bijection between pointed unimodal compositions $(c, i)$ of $n > 0$ at a maximal part $c_i$
and $\mathcal{U}_1(n)$, given by incrementing $c_i$ by $1$. -/
def remarkOneEquiv {n : ℕ} (hn : 0 < n) :
    (Σ c : unimodalCompositionsZero n, {i : Fin c.1.length // c.1.blocksFun i = compMaxPart c.1}) ≃
      unimodalCompositionsMult 1 n where
  toFun p := ⟨compAddOne p.1.1 p.2.1, (compAddOne_at_max_props p.1.2 p.2.2).1⟩
  invFun μ :=
    let hp := psiRaw_props hn μ.2
    ⟨⟨_, hp.1⟩, ⟨(firstMaxIdx (Nat.succ_pos n) μ.1).cast List.length_set.symm, hp.2⟩⟩
  left_inv := by
    rintro ⟨c, ⟨i, hi⟩⟩; dsimp only; have hp := compAddOne_at_max_props c.2 hi
    exact sigma_maxIdx_ext
      (Subtype.ext (compSubOne_compAddOne c.1 i _ hp.2.2 (two_le_firstMax hn hp.1))) hp.2.2
  right_inv μ := Subtype.ext (compAddOne_compSubOne μ.1 _ (two_le_firstMax hn μ.2))

private theorem remarkOneEquiv_mem_range_iff {n : ℕ} (hn : 0 < n) (c : unimodalCompositionsZero n)
    (i : {k : Fin c.1.length // c.1.blocksFun k = compMaxPart c.1}) :
    remarkOneEquiv hn ⟨c, i⟩ ∈ Set.range (phiUnimodal hn) ↔ i.1 ≠ lastMaxIdx hn c.1 := by
  rw [range_phiUnimodal hn, Set.mem_ofPred]; simp only [remarkOneEquiv, Equiv.coe_fn_mk]
  have hp := compAddOne_at_max_props c.2 i.2
  rw [exists_succ_blocksFun_iff _ List.length_set _ blocksFun_compSet_cast _ hp.2.2,
    hp.2.1, Nat.add_sub_cancel]; constructor
  · rintro ⟨_, heq⟩ hlast
    rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)] at heq
    have : i.1.1 + 1 ≤ (lastMaxIdx hn c.1).1 := le_lastMaxIdx_of_eq hn heq
    rw [← hlast] at this; omega
  · intro hne; have hi_lt : i.1.1 < (lastMaxIdx hn c.1).1 :=
      lt_of_le_of_ne (le_lastMaxIdx_of_eq hn i.2) fun h ↦ hne (Fin.ext h)
    refine ⟨lt_of_le_of_lt hi_lt (lastMaxIdx hn c.1).2, ?_⟩
    rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
    exact blocksFun_eq_compMaxPart_of_between (mem_unimodalCompositionsZero_iff.mp c.2)
      (show i.1.1 ≤ i.1.1 + 1 from Nat.le_succ _) hi_lt i.2 (blocksFun_lastMaxIdx hn c.1)

/-- Explicit bijection $\psi : \mathcal{U}_1(n) \setminus \varphi(\mathcal{U}_2(n)) \simeq
\mathcal{U}_0(n)$ for $n > 0$ given by decrementing the unique maximal part by $1$. -/
def psiUnimodalEquiv {n : ℕ} (hn : 0 < n) :
    {μ : unimodalCompositionsMult 1 n // μ ∉ Set.range (phiUnimodal hn)} ≃
      unimodalCompositionsZero n where
  toFun μ := ((remarkOneEquiv hn).symm μ.1).1
  invFun η := ⟨remarkOneEquiv hn ⟨η, ⟨lastMaxIdx hn η.1, blocksFun_lastMaxIdx hn η.1⟩⟩,
    by rw [remarkOneEquiv_mem_range_iff hn, not_ne_iff]⟩
  left_inv := by
    rintro ⟨μ, hnot⟩; dsimp only; ext1; set p := (remarkOneEquiv hn).symm μ
    have hp_eq : remarkOneEquiv hn p = μ := (remarkOneEquiv hn).apply_symm_apply μ
    have hi : p.2.1 = lastMaxIdx hn p.1.1 := by
      by_contra hne; exact hnot (hp_eq ▸ (remarkOneEquiv_mem_range_iff hn p.1 p.2).mpr hne)
    exact (congrArg (remarkOneEquiv hn)
      (sigma_maxIdx_ext (p := ⟨p.1, ⟨_, blocksFun_lastMaxIdx hn p.1.1⟩⟩) (q := p) rfl
        (congrArg Fin.val hi.symm))).trans hp_eq
  right_inv η := congrArg Sigma.fst ((remarkOneEquiv hn).symm_apply_apply _)

/-- Combinatorial additive identity $u_0(n) + u_2(n) = u_1(n)$ for all $n \ge 0$. -/
theorem unimodalCount_zero_add_two (n : ℕ) :
    unimodalCount 0 n + unimodalCount 2 n = unimodalCount 1 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [unimodalCount_zero_zero, unimodalCount_pos_zero Nat.two_pos,
      unimodalCount_pos_zero Nat.one_pos]
  · classical
    rw [unimodalCount_zero_left, unimodalCount_of_pos Nat.two_pos, unimodalCount_of_pos Nat.one_pos]
    have h1 := Fintype.card_congr
      (Equiv.sumCompl (fun μ : unimodalCompositionsMult 1 n ↦ μ ∈ Set.range (phiUnimodal hn)))
    rw [Fintype.card_sum, Fintype.card_congr (Equiv.ofInjective _ (phiUnimodal_injective hn)).symm,
      Fintype.card_congr (psiUnimodalEquiv hn)] at h1
    simp only [Fintype.card_coe] at h1; omega

/-- Unimodal composition identity $u_0(n) = u_1(n) - u_2(n)$ for all $n \ge 0$. -/
theorem unimodalCount_zero_eq_sub (n : ℕ) :
    (unimodalCount 0 n : ℤ) = (unimodalCount 1 n : ℤ) - (unimodalCount 2 n : ℤ) := by
  have := unimodalCount_zero_add_two n; omega

/-- For $n > 0$, $u_1(n)$ equals the total number of maximal parts across all unimodal
compositions of $n$. -/
theorem unimodalCount_one_eq_sum_compMaxPartCount {n : ℕ} (hn : 0 < n) :
    unimodalCount 1 n = ∑ c ∈ unimodalCompositionsZero n, compMaxPartCount c := by
  rw [unimodalCount_of_pos Nat.one_pos, ← Fintype.card_coe,
    Fintype.card_congr (remarkOneEquiv hn).symm, Fintype.card_sigma,
    sum_coe_sort (unimodalCompositionsZero n)
      (fun c ↦ Fintype.card {i : Fin c.length // c.blocksFun i = compMaxPart c})]
  refine sum_congr rfl fun c _ ↦ ?_; rw [compMaxPartCount_eq_card_filter, Fintype.card_subtype]

end Papers.arxiv_2203_02061
