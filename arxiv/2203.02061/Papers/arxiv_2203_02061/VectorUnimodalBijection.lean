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

public import Papers.arxiv_2203_02061.Defs
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Vector Partition Reduction and Unimodal Composition Bijections

This module formalizes the combinatorial reductions and bijections of Section 5 of
Cristina Ballantine and Mircea Merca, *Dyson's crank and unimodal compositions*
(`arXiv:2203.02061v1`), under standard Lean axioms:

* Pentagonal partitions $G_j$ (`pentagonalPartition`) and **Franklin's sign-reversing involution**
  (`franklinInvolution`), inducing the parity-reversing bijection $\mathcal{V}_o(n) \simeq
  \mathcal{V}_e(n)$ (`oddEvenVectorEquiv`) and reducing $N_V(k, n)$ to generalized pentagonal
  shifts (`weightedVectorCount_eq_finsum_pentagonal`).
* Descending and ascending conjugate compositions $\lambda'$ (`conjugateDescComp`) and $\lambda^*$
  (`conjugateAscComp`) of an integer partition $\lambda$, with equivalences to antitone and
  monotone compositions (`conjugateDescCompEquiv`, `conjugateAscCompEquiv`).
* The three explicit Section 5 bijections (`pairEqLenEquivUnimodalTwo`,
  `pairGtLenEquivUnimodalZero`, `pairGeLenEquivUnimodalOne`) and their cardinality corollaries.

## Main declarations

* `Papers.arxiv_2203_02061.pentagonalPartition`, `pentagonalPartition_mem_distincts`,
  `neg_one_pow_card_pentagonalPartition`: pentagonal partitions $G_j$ of size $j(3j - 1)/2$.
* `Papers.arxiv_2203_02061.franklinInvolution`, `franklinInvolution_involutive`,
  `neg_one_pow_franklinInvolution`, `oddEvenVectorEquiv`: Franklin's involution and
  $\mathcal{V}_o(n) \simeq \mathcal{V}_e(n)$.
* `Papers.arxiv_2203_02061.PartitionPair`, `weightedVectorCount_eq_finsum_pentagonal`: reduction
  of $N_V(k, n)$ to unrestricted partition pairs over pentagonal shifts.
* `Papers.arxiv_2203_02061.conjugateDescComp`, `conjugateAscComp`, `conjugateDescCompEquiv`,
  `conjugateAscCompEquiv`: conjugate compositions $\lambda'$ and $\lambda^*$.
* `Papers.arxiv_2203_02061.pairEqLenEquivUnimodalTwo`, `pairGtLenEquivUnimodalZero`,
  `pairGeLenEquivUnimodalOne`, `card_pairEqLen_eq_unimodalCount_two`,
  `card_pairGtLen_eq_unimodalCount_zero`, `card_pairGeLen_eq_unimodalCount_one`: Section 5
  bijections and counting identities for $m = 2, 0, 1$.

## Source correspondence

* `main.tex` lines 496–499: `pentagonalPartition`, `franklinInvolution`, `oddEvenVectorEquiv`,
  `weightedVectorCount_eq_finsum_pentagonal`.
* `main.tex` line 501: `conjugateDescComp`, `conjugateAscComp`.
* `main.tex` lines 503–512: `pairEqLenEquivUnimodalTwo`, `pairGtLenEquivUnimodalZero`,
  `pairGeLenEquivUnimodalOne`, and cardinality corollaries.

## Formalization Notes

* Follows the crank convention $r(\pi) = \ell(\pi_2) - \ell(\pi_3)$ of `Defs.lean` (used in
  `main.tex` line 499; see `README.md#formalization-notes`). Note also that `main.tex` lines 494–499
  write $N_V(n, k)$
  with arguments transposed relative to $N_V(k, n)$ in line 379; `weightedVectorCount` takes
  `(k : ℤ) (n : ℕ)`.
-/

public section

namespace Papers.arxiv_2203_02061

open Finset

/-! ### Pentagonal partitions $G_j$ and Franklin's involution -/

private theorem two_mul_sum_Icc_add (a m : ℕ) :
    2 * ∑ x ∈ Finset.Icc a (a + m), x = (m + 1) * (2 * a + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hins : Finset.Icc a (a + (m + 1)) = insert (a + m + 1) (Finset.Icc a (a + m)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : a + m + 1 ∉ Finset.Icc a (a + m) := by simp only [Finset.mem_Icc]; omega
    rw [hins, Finset.sum_insert hnot, mul_add, ih]; ring

private theorem finset_val_sum_eq_sum (s : Finset ℕ) : s.val.sum = ∑ x ∈ s, x := by
  change s.val.sum = (s.val.map id).sum; rw [Multiset.map_id]

private theorem sum_Icc_pentagonal_pos (m : ℕ) :
    (Finset.Icc (m + 1) (2 * m + 1)).val.sum = pentagonal ((m + 1 : ℕ) : ℤ) := by
  have hsum : 2 * (Finset.Icc (m + 1) (2 * m + 1)).val.sum = (m + 1) * (3 * m + 2) := by
    rw [finset_val_sum_eq_sum, show 2 * m + 1 = (m + 1) + m by omega, two_mul_sum_Icc_add]; ring
  have hp := two_mul_natCast_pentagonal ((m + 1 : ℕ) : ℤ)
  have hcast : (2 * (Finset.Icc (m + 1) (2 * m + 1)).val.sum : ℤ) =
      ((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) - 1) :=
    (by exact_mod_cast hsum : _ = ((m + 1 : ℕ) : ℤ) * (3 * (m : ℤ) + 2)).trans (by push_cast; ring)
  omega

private theorem sum_Icc_pentagonal_neg (m : ℕ) :
    (Finset.Icc (m + 2) (2 * m + 2)).val.sum = pentagonal (Int.negSucc m) := by
  have hsum : 2 * (Finset.Icc (m + 2) (2 * m + 2)).val.sum = (m + 1) * (3 * m + 4) := by
    rw [finset_val_sum_eq_sum, show 2 * m + 2 = (m + 2) + m by omega, two_mul_sum_Icc_add]; ring
  have hp : 2 * (pentagonal (Int.negSucc m) : ℤ) =
      ((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) + 1) :=
    two_mul_natCast_pentagonal_neg ((m + 1 : ℕ) : ℤ)
  have hcast : (2 * (Finset.Icc (m + 2) (2 * m + 2)).val.sum : ℤ) =
      ((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) + 1) :=
    (by exact_mod_cast hsum : _ = ((m + 1 : ℕ) : ℤ) * (3 * (m : ℤ) + 4)).trans (by push_cast; ring)
  omega

/-- The pentagonal partition $G_j$ of `pentagonal j`: $G_0 = \emptyset$,
$G_j = (2j - 1, \dots, j)$ for $j > 0$, and $G_j = (2|j|, \dots, |j| + 1)$ for $j < 0$. -/
def pentagonalPartition : (j : ℤ) → (pentagonal j).Partition
  | (0 : ℕ) => default
  | (m + 1 : ℕ) =>
    { parts := (Finset.Icc (m + 1) (2 * m + 1)).val
      parts_pos := fun hx ↦ by have h := Finset.mem_Icc.mp (Finset.mem_def.mpr hx); omega
      parts_sum := sum_Icc_pentagonal_pos m }
  | Int.negSucc m =>
    { parts := (Finset.Icc (m + 2) (2 * m + 2)).val
      parts_pos := fun hx ↦ by have h := Finset.mem_Icc.mp (Finset.mem_def.mpr hx); omega
      parts_sum := sum_Icc_pentagonal_neg m }

@[simp]
theorem pentagonalPartition_zero_parts : (pentagonalPartition 0).parts = 0 := by
  change (default : (pentagonal 0).Partition).parts = 0
  have h0 : pentagonal 0 = 0 := by simp [pentagonal_def]
  rcases (default : (pentagonal 0).Partition) with ⟨parts, hpos, hsum⟩
  rw [h0] at hsum
  exact Multiset.eq_zero_of_forall_notMem fun x hx ↦
    (hpos hx).ne' (Multiset.sum_eq_zero_iff.mp hsum x hx)

@[simp]
theorem pentagonalPartition_ofNat_succ_parts (m : ℕ) :
    (pentagonalPartition ((m : ℤ) + 1)).parts = (Finset.Icc (m + 1) (2 * m + 1)).val := by
  change (pentagonalPartition ((m + 1 : ℕ) : ℤ)).parts = _; rfl

@[simp]
theorem pentagonalPartition_negSucc_parts (m : ℕ) :
    (pentagonalPartition (Int.negSucc m)).parts = (Finset.Icc (m + 2) (2 * m + 2)).val := by rfl

/-- Every pentagonal partition $G_j$ has distinct parts. -/
theorem pentagonalPartition_mem_distincts (j : ℤ) :
    pentagonalPartition j ∈ Nat.Partition.distincts (pentagonal j) := by
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases j with (_ | m) | m
  · change (pentagonalPartition 0).parts.Nodup
    rw [pentagonalPartition_zero_parts]; exact Multiset.nodup_zero
  · exact (Finset.Icc (m + 1) (2 * m + 1)).nodup
  · exact (Finset.Icc (m + 2) (2 * m + 2)).nodup

@[simp]
theorem card_pentagonalPartition_parts (j : ℤ) :
    (pentagonalPartition j).parts.card = j.natAbs := by
  rcases j with (_ | m) | m
  · change (pentagonalPartition 0).parts.card = 0; rw [pentagonalPartition_zero_parts]; rfl
  · change #(Finset.Icc (m + 1) (2 * m + 1)) = m + 1; simp; omega
  · change #(Finset.Icc (m + 2) (2 * m + 2)) = m + 1; simp; omega

/-- The sign $(-1)^{\ell(G_j)}$ of the pentagonal partition $G_j$ equals $(-1)^j$. -/
theorem neg_one_pow_card_pentagonalPartition (j : ℤ) :
    (-1 : ℤ) ^ (pentagonalPartition j).parts.card = (j.negOnePow : ℤ) := by
  rw [card_pentagonalPartition_parts]
  rcases j with k | m
  · simp [Int.coe_negOnePow_natCast]
  · change _ = ((-((m + 1 : ℕ) : ℤ)).negOnePow : ℤ)
    rw [Int.negOnePow_neg, Int.coe_negOnePow_natCast]; rfl

private def isPentagonalFinset (S : Finset ℕ) : Prop :=
  ∃ j : ℤ, (pentagonalPartition j).parts.toFinset = S

private theorem exists_pentagonal_iff_toFinset {n : ℕ} {p : n.Partition}
    (hp : p ∈ Nat.Partition.distincts n) :
    (∃ j : ℤ, ∃ h : pentagonal j = n,
      p = Equiv.cast (congrArg Nat.Partition h) (pentagonalPartition j)) ↔
      isPentagonalFinset p.parts.toFinset := by
  have hnodup : p.parts.Nodup := (Finset.mem_filter.mp hp).2
  have hp_val : p.parts.toFinset.val = p.parts := by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  refine ⟨fun ⟨j, h, hp_eq⟩ ↦ ⟨j, by subst hp_eq; rw [TauCeti.parts_equivCast h]⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  have hd : (pentagonalPartition j).parts.Nodup :=
    (Finset.mem_filter.mp (pentagonalPartition_mem_distincts j)).2
  have hparts : (pentagonalPartition j).parts = p.parts := by
    rw [← Multiset.dedup_eq_self.mpr hd, ← Multiset.toFinset_val, hj, hp_val]
  have hsum : pentagonal j = n := by rw [← (pentagonalPartition j).parts_sum, hparts, p.parts_sum]
  exact ⟨j, hsum, Nat.Partition.ext (by rw [TauCeti.parts_equivCast hsum, hparts])⟩

private def franklinS (S : Finset ℕ) : ℕ := S.min.getD 0
private def franklinL (S : Finset ℕ) : ℕ := S.max.getD 0
private def franklinGap (S : Finset ℕ) : ℕ := ((Finset.Iic (franklinL S)) \ S).max.getD 0
private def franklinSigma (S : Finset ℕ) : ℕ := franklinL S - franklinGap S

private theorem franklinS_eq_min' {S : Finset ℕ} (hS : S.Nonempty) :
    franklinS S = S.min' hS := by rw [franklinS, ← Finset.coe_min' hS]; rfl

private theorem franklinL_eq_max' {S : Finset ℕ} (hS : S.Nonempty) :
    franklinL S = S.max' hS := by rw [franklinL, ← Finset.coe_max' hS]; rfl

private theorem franklinGap_nonempty {S : Finset ℕ} (hpos : ∀ x ∈ S, 0 < x) :
    ((Finset.Iic (franklinL S)) \ S).Nonempty :=
  ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _), fun h0 ↦ (hpos 0 h0).false⟩⟩

private theorem franklinGap_eq_max' {S : Finset ℕ} (hpos : ∀ x ∈ S, 0 < x) :
    franklinGap S = ((Finset.Iic (franklinL S)) \ S).max' (franklinGap_nonempty hpos) := by
  rw [franklinGap, ← Finset.coe_max' (franklinGap_nonempty hpos)]; rfl

private theorem franklin_basic {S : Finset ℕ} (hS : S.Nonempty) (hpos : ∀ x ∈ S, 0 < x) :
    franklinS S ∈ S ∧ 1 ≤ franklinS S ∧ (∀ x ∈ S, franklinS S ≤ x) ∧
    franklinL S ∈ S ∧ (∀ x ∈ S, x ≤ franklinL S) ∧
    franklinGap S ∉ S ∧ franklinGap S < franklinL S ∧
    (∀ x, franklinGap S < x → x ≤ franklinL S → x ∈ S) ∧
    (franklinS S < franklinGap S ∨ franklinS S = franklinGap S + 1) := by
  have hs_mem : franklinS S ∈ S := franklinS_eq_min' hS ▸ Finset.min'_mem S hS
  have hs_le : ∀ x ∈ S, franklinS S ≤ x := fun x hx ↦ franklinS_eq_min' hS ▸ Finset.min'_le S x hx
  have hL_mem : franklinL S ∈ S := franklinL_eq_max' hS ▸ Finset.max'_mem S hS
  have hL_ge : ∀ x ∈ S, x ≤ franklinL S := fun x hx ↦ franklinL_eq_max' hS ▸ Finset.le_max' S x hx
  have hg_mem := Finset.max'_mem _ (franklinGap_nonempty hpos)
  rw [← franklinGap_eq_max' hpos, Finset.mem_sdiff, Finset.mem_Iic] at hg_mem
  have hg_lt : franklinGap S < franklinL S :=
    lt_of_le_of_ne hg_mem.1 fun heq ↦ hg_mem.2 (heq ▸ hL_mem)
  have hrun : ∀ x, franklinGap S < x → x ≤ franklinL S → x ∈ S := fun x hgx hxL ↦ by
    by_contra hxS
    have hx_le : x ≤ franklinGap S := franklinGap_eq_max' hpos ▸
      Finset.le_max' _ x (Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr hxL, hxS⟩)
    omega
  have hs_le_g1 : franklinS S ≤ franklinGap S + 1 := hs_le _ (hrun _ (by omega) (by omega))
  have hs_ne_g : franklinS S ≠ franklinGap S := fun heq ↦ hg_mem.2 (heq ▸ hs_mem)
  exact ⟨hs_mem, hpos _ hs_mem, hs_le, hL_mem, hL_ge, hg_mem.2, hg_lt, hrun, by omega⟩

private theorem franklin_Icc {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    franklinS (Finset.Icc a b) = a ∧ franklinL (Finset.Icc a b) = b ∧
      franklinGap (Finset.Icc a b) = a - 1 ∧ franklinSigma (Finset.Icc a b) = b + 1 - a := by
  have hne : (Finset.Icc a b).Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  have hpos : ∀ x ∈ Finset.Icc a b, 0 < x := fun x hx ↦ by have := (Finset.mem_Icc.mp hx).1; omega
  have hs : franklinS (Finset.Icc a b) = a := by
    rw [franklinS_eq_min' hne]
    exact le_antisymm (Finset.min'_le _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
      (Finset.le_min' _ _ _ fun x hx ↦ (Finset.mem_Icc.mp hx).1)
  have hL : franklinL (Finset.Icc a b) = b := by
    rw [franklinL_eq_max' hne]
    exact le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ (Finset.mem_Icc.mp hx).2)
      (Finset.le_max' _ _ (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))
  have hg : franklinGap (Finset.Icc a b) = a - 1 := by
    rw [franklinGap_eq_max' hpos]
    refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_)
      (Finset.le_max' _ (a - 1) (Finset.mem_sdiff.mpr ?_))
    · rw [Finset.mem_sdiff, Finset.mem_Iic, hL, Finset.mem_Icc] at hx; omega
    · rw [Finset.mem_Iic, hL, Finset.mem_Icc]; omega
  exact ⟨hs, hL, hg, by dsimp [franklinSigma]; omega⟩

private theorem franklin_dichotomy_of_not_pentagonal {S : Finset ℕ}
    (hpos : ∀ x ∈ S, 0 < x) (hnp : ¬ isPentagonalFinset S) :
    S.Nonempty ∧
      ((franklinS S ≤ franklinSigma S ∧ 2 * franklinS S ≤ franklinL S) ∨
        (franklinSigma S < franklinS S ∧ franklinSigma S < franklinGap S)) := by
  have hS : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl
    exact hnp ⟨0, by rw [pentagonalPartition_zero_parts, Multiset.toFinset_zero]⟩
  obtain ⟨_, hs1, hs_le, _, hL_ge, _, hg_lt, hrun, hsg⟩ := franklin_basic hS hpos
  have hIcc (h : franklinS S = franklinGap S + 1) : S = Finset.Icc (franklinS S) (franklinL S) := by
    ext x; rw [Finset.mem_Icc]
    exact ⟨fun hx ↦ ⟨hs_le x hx, hL_ge x hx⟩, fun ⟨h1, h2⟩ ↦ hrun x (by omega) h2⟩
  refine ⟨hS, ?_⟩
  rcases le_or_gt (franklinS S) (franklinSigma S) with hA | hB
  · refine Or.inl ⟨hA, ?_⟩; by_contra! hlt
    rcases hsg with hsg_lt | hsg_eq
    · dsimp [franklinSigma] at hA; omega
    · set m := franklinS S - 1
      have hI := hIcc hsg_eq
      rw [show franklinS S = m + 1 by omega,
        show franklinL S = 2 * m + 1 by dsimp [franklinSigma] at hA; omega] at hI
      exact hnp ⟨(m : ℤ) + 1, by
        rw [pentagonalPartition_ofNat_succ_parts, Finset.val_toFinset, hI]⟩
  · refine Or.inr ⟨hB, ?_⟩; by_contra! hge
    rcases hsg with hsg_lt | hsg_eq
    · omega
    · have hsig_pos : 1 ≤ franklinSigma S := by dsimp [franklinSigma]; omega
      set m := franklinSigma S - 1
      have hsig_eq : franklinSigma S = franklinGap S := by omega
      have hI := hIcc hsg_eq
      rw [show franklinS S = m + 2 by omega,
        show franklinL S = 2 * m + 2 by dsimp [franklinSigma] at hsig_eq; omega] at hI
      exact hnp ⟨Int.negSucc m, by rw [pentagonalPartition_negSucc_parts, Finset.val_toFinset, hI]⟩

private theorem not_isPentagonalFinset_of_bounds {S : Finset ℕ} (hS : S.Nonempty)
    (hb : (franklinS S ≤ franklinSigma S ∧ 2 * franklinS S ≤ franklinL S) ∨
      (franklinSigma S < franklinS S ∧ franklinSigma S < franklinGap S)) :
    ¬ isPentagonalFinset S := by
  rintro ⟨j, rfl⟩
  rcases j with (_ | m) | m
  · change (pentagonalPartition 0).parts.toFinset.Nonempty at hS
    rw [pentagonalPartition_zero_parts, Multiset.toFinset_zero] at hS
    exact Finset.not_nonempty_empty hS
  · rw [show (pentagonalPartition (Int.ofNat (m + 1))).parts.toFinset =
        Finset.Icc (m + 1) (2 * m + 1) from Finset.val_toFinset _] at hb
    obtain ⟨hs, hL, hg, hsig⟩ := franklin_Icc (a := m + 1) (b := 2 * m + 1) (by omega) (by omega)
    omega
  · simp only [pentagonalPartition_negSucc_parts, Finset.val_toFinset] at hb
    obtain ⟨hs, hL, hg, hsig⟩ := franklin_Icc (a := m + 2) (b := 2 * m + 2) (by omega) (by omega)
    omega

private def franklinStep (S : Finset ℕ) : Finset ℕ :=
  if franklinS S ≤ franklinSigma S then
    insert (franklinL S + 1) ((S.erase (franklinS S)).erase (franklinL S + 1 - franklinS S))
  else
    insert (franklinSigma S) (insert (franklinGap S) (S.erase (franklinL S)))

private theorem franklinStep_of_le {S : Finset ℕ} (h : franklinS S ≤ franklinSigma S) :
    franklinStep S =
      insert (franklinL S + 1) ((S.erase (franklinS S)).erase (franklinL S + 1 - franklinS S)) := by
  rw [franklinStep]; split_ifs; rfl

private theorem franklinStep_of_not_le {S : Finset ℕ} (h : ¬ franklinS S ≤ franklinSigma S) :
    franklinStep S =
      insert (franklinSigma S) (insert (franklinGap S) (S.erase (franklinL S))) := by
  rw [franklinStep]; split_ifs; rfl

private theorem franklinStep_caseA {S : Finset ℕ} (hS : S.Nonempty) (hpos : ∀ x ∈ S, 0 < x)
    (hA : franklinS S ≤ franklinSigma S) (h2s : 2 * franklinS S ≤ franklinL S) :
    let S' := franklinStep S
    S'.Nonempty ∧ (∀ x ∈ S', 0 < x) ∧ ∑ x ∈ S', x = ∑ x ∈ S, x ∧ #S' + 1 = #S ∧
      franklinSigma S' < franklinS S' ∧ franklinSigma S' < franklinGap S' ∧
      franklinStep S' = S := by
  obtain ⟨hs_mem, hs1, hs_le, hL_mem, hL_ge, _, _, hrun, _⟩ := franklin_basic hS hpos
  set s := franklinS S; set L := franklinL S; set σ := franklinSigma S
  have htop_mem : L + 1 - s ∈ S :=
    hrun (L + 1 - s) (by dsimp [σ, franklinSigma] at hA; omega) (by omega)
  have hs_lt_top : s < L + 1 - s := by omega
  have htop_er : L + 1 - s ∈ S.erase s := Finset.mem_erase.mpr ⟨hs_lt_top.ne', htop_mem⟩
  have hL1_not : L + 1 ∉ (S.erase s).erase (L + 1 - s) := fun h ↦ by
    have := hL_ge _ (Finset.erase_subset _ _ (Finset.erase_subset _ _ h)); omega
  have hS'_eq : franklinStep S = insert (L + 1) ((S.erase s).erase (L + 1 - s)) :=
    franklinStep_of_le hA
  set S' := franklinStep S
  have hS'_ne : S'.Nonempty := hS'_eq ▸ Finset.insert_nonempty _ _
  have hS'_pos : ∀ x ∈ S', 0 < x := fun x hx ↦ by
    rcases Finset.mem_insert.mp (hS'_eq ▸ hx) with rfl | hx
    · omega
    · exact hpos x (Finset.erase_subset _ _ (Finset.erase_subset _ _ hx))
  have hsum : ∑ x ∈ S', x = ∑ x ∈ S, x := by
    rw [hS'_eq, Finset.sum_insert hL1_not]
    have h1 := Finset.add_sum_erase (S.erase s) id htop_er
    have h2 := Finset.add_sum_erase S id hs_mem
    dsimp at h1 h2; omega
  have hcard : #S' + 1 = #S := by
    rw [hS'_eq, Finset.card_insert_of_notMem hL1_not, Finset.card_erase_of_mem htop_er,
      Finset.card_erase_of_mem hs_mem]
    have := Finset.one_lt_card.mpr ⟨s, hs_mem, L + 1 - s, htop_mem, hs_lt_top.ne⟩; omega
  have hL' : franklinL S' = L + 1 := by
    rw [franklinL_eq_max' hS'_ne]
    refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_)
      (Finset.le_max' _ _ (hS'_eq ▸ Finset.mem_insert_self _ _))
    rcases Finset.mem_insert.mp (hS'_eq ▸ hx) with rfl | hx
    · exact le_rfl
    · exact (hL_ge x (Finset.erase_subset _ _ (Finset.erase_subset _ _ hx))).trans (by omega)
  have hg' : franklinGap S' = L + 1 - s := by
    rw [franklinGap_eq_max' hS'_pos]
    refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_)
      (Finset.le_max' _ (L + 1 - s) (Finset.mem_sdiff.mpr ⟨by rw [Finset.mem_Iic, hL']; omega, ?_⟩))
    · rw [Finset.mem_sdiff, Finset.mem_Iic, hL'] at hx
      by_contra! hgt; apply hx.2; rw [hS'_eq, Finset.mem_insert]
      rcases eq_or_lt_of_le hx.1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega,
          hrun x (by dsimp [σ, franklinSigma] at hA; omega) (by omega)⟩⟩)
    · rw [hS'_eq, Finset.mem_insert]; rintro (heq | hm); · omega
      exact (Finset.mem_erase.mp hm).1 rfl
  have hsig' : franklinSigma S' = s := by dsimp [franklinSigma]; rw [hL', hg']; omega
  have hs' : s < franklinS S' := by
    rw [franklinS_eq_min' hS'_ne]
    refine (Finset.lt_min'_iff _ _).mpr fun x hx ↦ ?_
    rcases Finset.mem_insert.mp (hS'_eq ▸ hx) with rfl | hx
    · omega
    · have hx_er := Finset.erase_subset _ _ hx
      exact lt_of_le_of_ne (hs_le x (Finset.erase_subset _ _ hx_er))
        (Ne.symm (Finset.mem_erase.mp hx_er).1)
  have hinv : franklinStep S' = S := by
    rw [franklinStep_of_not_le (by omega), hsig', hg', hL', hS'_eq,
      Finset.erase_insert hL1_not, Finset.insert_erase htop_er, Finset.insert_erase hs_mem]
  exact ⟨hS'_ne, hS'_pos, hsum, hcard, by omega, by omega, hinv⟩

private theorem franklinStep_caseB {S : Finset ℕ} (hS : S.Nonempty) (hpos : ∀ x ∈ S, 0 < x)
    (hB : franklinSigma S < franklinS S) (hsg : franklinSigma S < franklinGap S) :
    let S' := franklinStep S
    S'.Nonempty ∧ (∀ x ∈ S', 0 < x) ∧ ∑ x ∈ S', x = ∑ x ∈ S, x ∧ #S' = #S + 1 ∧
      franklinS S' ≤ franklinSigma S' ∧ 2 * franklinS S' ≤ franklinL S' ∧ franklinStep S' = S := by
  obtain ⟨_, _, hs_le, hL_mem, hL_ge, hg_not, hg_lt, hrun, _⟩ := franklin_basic hS hpos
  set s := franklinS S; set L := franklinL S; set g := franklinGap S; set σ := franklinSigma S
  have hsig_pos : 1 ≤ σ := by dsimp [σ, franklinSigma]; omega
  have hg_not_er : g ∉ S.erase L := fun h ↦ hg_not (Finset.erase_subset _ _ h)
  have hsig_not : σ ∉ insert g (S.erase L) := by
    rw [Finset.mem_insert]; rintro (heq | hmem); · omega
    have := hs_le σ (Finset.erase_subset _ _ hmem); omega
  have hS'_eq : franklinStep S = insert σ (insert g (S.erase L)) :=
    franklinStep_of_not_le (by omega)
  set S' := franklinStep S
  have hS'_ne : S'.Nonempty := hS'_eq ▸ Finset.insert_nonempty _ _
  have hS'_pos : ∀ x ∈ S', 0 < x := fun x hx ↦ by
    rcases Finset.mem_insert.mp (hS'_eq ▸ hx) with rfl | hx
    · omega
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · exact hpos x (Finset.erase_subset _ _ hx)
  have hsum : ∑ x ∈ S', x = ∑ x ∈ S, x := by
    rw [hS'_eq, Finset.sum_insert hsig_not, Finset.sum_insert hg_not_er]
    have h1 := Finset.add_sum_erase S id hL_mem; dsimp at h1; dsimp [σ, franklinSigma]; omega
  have hcard : #S' = #S + 1 := by
    rw [hS'_eq, Finset.card_insert_of_notMem hsig_not, Finset.card_insert_of_notMem hg_not_er,
      Finset.card_erase_of_mem hL_mem]
    have := Finset.card_pos.mpr hS; omega
  have hs' : franklinS S' = σ := by
    rw [franklinS_eq_min' hS'_ne]
    refine le_antisymm (Finset.min'_le _ _ (hS'_eq ▸ Finset.mem_insert_self _ _))
      (Finset.le_min' _ _ _ fun x hx ↦ ?_)
    rcases Finset.mem_insert.mp (hS'_eq ▸ hx) with rfl | hx
    · exact le_rfl
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · exact hB.le.trans (hs_le x (Finset.erase_subset _ _ hx))
  have hLm1_mem : L - 1 ∈ S' := by
    rw [hS'_eq, Finset.mem_insert, Finset.mem_insert]
    rcases eq_or_lt_of_le hsig_pos with h1 | hgt
    · right; left; dsimp [σ, franklinSigma] at h1; omega
    · exact Or.inr (Or.inr (Finset.mem_erase.mpr
        ⟨by omega, hrun (L - 1) (by dsimp [σ, franklinSigma] at hgt; omega) (by omega)⟩))
  have hL' : franklinL S' = L - 1 := by
    rw [franklinL_eq_max' hS'_ne]
    refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) (Finset.le_max' _ _ hLm1_mem)
    rcases Finset.mem_insert.mp (hS'_eq ▸ hx) with rfl | hx
    · dsimp [σ, franklinSigma]; omega
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · obtain ⟨_, hmem⟩ := Finset.mem_erase.mp hx; have := hL_ge x hmem; omega
  have hg'_lt : franklinGap S' < g := by
    set g' := franklinGap S'
    have hg'_mem := Finset.max'_mem _ (franklinGap_nonempty hS'_pos)
    rw [← franklinGap_eq_max' hS'_pos, Finset.mem_sdiff, Finset.mem_Iic, hL'] at hg'_mem
    change g' ≤ L - 1 ∧ g' ∉ S' at hg'_mem
    by_contra! hge; apply hg'_mem.2; rw [hS'_eq, Finset.mem_insert, Finset.mem_insert]
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact Or.inr (Or.inl heq.symm)
    · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨by omega, hrun g' hgt (by omega)⟩))
  have hsig'_ge : franklinS S' ≤ franklinSigma S' := by
    rw [hs']; dsimp [franklinSigma]; rw [hL']; dsimp [σ, franklinSigma]; omega
  have h2s' : 2 * franklinS S' ≤ franklinL S' := by
    rw [hs', hL']; dsimp [σ, franklinSigma] at hsg ⊢; omega
  have hinv : franklinStep S' = S := by
    rw [franklinStep_of_le hsig'_ge, hs', hL', show L - 1 + 1 = L by omega,
      show L - σ = g by dsimp [σ, franklinSigma]; omega, hS'_eq,
      Finset.erase_insert hsig_not, Finset.erase_insert hg_not_er, Finset.insert_erase hL_mem]
  exact ⟨hS'_ne, hS'_pos, hsum, hcard, hsig'_ge, h2s', hinv⟩

private theorem franklinStep_props {S : Finset ℕ}
    (hpos : ∀ x ∈ S, 0 < x) (hnp : ¬ isPentagonalFinset S) :
    let S' := franklinStep S
    (∀ x ∈ S', 0 < x) ∧ ∑ x ∈ S', x = ∑ x ∈ S, x ∧ ¬ isPentagonalFinset S' ∧
      franklinStep S' = S ∧ (-1 : ℤ) ^ #S' = -((-1 : ℤ) ^ #S) := by
  obtain ⟨hS, hdic⟩ := franklin_dichotomy_of_not_pentagonal hpos hnp
  rcases hdic with ⟨hA, h2s⟩ | ⟨hB, hsg⟩
  · obtain ⟨hne, hp', hsum, hc, hb1, hb2, hinv⟩ := franklinStep_caseA hS hpos hA h2s
    exact ⟨hp', hsum, not_isPentagonalFinset_of_bounds hne (Or.inr ⟨hb1, hb2⟩), hinv,
      by rw [← hc, pow_succ]; ring⟩
  · obtain ⟨hne, hp', hsum, hc, hb1, hb2, hinv⟩ := franklinStep_caseB hS hpos hB hsg
    exact ⟨hp', hsum, not_isPentagonalFinset_of_bounds hne (Or.inl ⟨hb1, hb2⟩), hinv,
      by rw [hc, pow_succ]; ring⟩

private theorem franklin_input_props {n : ℕ}
    (x : {p : n.Partition // p ∈ Nat.Partition.distincts n ∧
      ¬ ∃ j : ℤ, ∃ h : pentagonal j = n,
        p = Equiv.cast (congrArg Nat.Partition h) (pentagonalPartition j)}) :
    x.1.parts.Nodup ∧ (∀ a ∈ x.1.parts.toFinset, 0 < a) ∧
      ¬ isPentagonalFinset x.1.parts.toFinset :=
  ⟨(Finset.mem_filter.mp x.2.1).2, fun _ ha ↦ x.1.parts_pos (Multiset.mem_toFinset.mp ha),
    fun h ↦ x.2.2 ((exists_pentagonal_iff_toFinset x.2.1).mpr h)⟩

/-- Franklin's parity-reversing involution on non-pentagonal distinct partitions of $n$. -/
def franklinInvolution {n : ℕ}
    (x : {p : n.Partition // p ∈ Nat.Partition.distincts n ∧
      ¬ ∃ j : ℤ, ∃ h : pentagonal j = n,
        p = Equiv.cast (congrArg Nat.Partition h) (pentagonalPartition j)}) :
    {p : n.Partition // p ∈ Nat.Partition.distincts n ∧
      ¬ ∃ j : ℤ, ∃ h : pentagonal j = n,
        p = Equiv.cast (congrArg Nat.Partition h) (pentagonalPartition j)} := by
  let S := x.1.parts.toFinset
  obtain ⟨hnodup, hpos, hnp⟩ := franklin_input_props x
  obtain ⟨hp', hsum, hnp', _, _⟩ := franklinStep_props hpos hnp
  let p' : n.Partition :=
    ⟨(franklinStep S).val, fun ha ↦ hp' _ (Finset.mem_def.mpr ha), by
      rw [finset_val_sum_eq_sum, hsum, ← finset_val_sum_eq_sum, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hnodup, x.1.parts_sum]⟩
  have hd : p' ∈ Nat.Partition.distincts n :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (franklinStep S).nodup⟩
  exact ⟨p', hd, fun h ↦ hnp' (by simpa [p'] using (exists_pentagonal_iff_toFinset hd).mp h)⟩

/-- Franklin's map is an involution on non-pentagonal distinct partitions of $n$. -/
theorem franklinInvolution_involutive (n : ℕ) :
    Function.Involutive (franklinInvolution (n := n)) := fun x ↦ by
  obtain ⟨hnodup, hpos, hnp⟩ := franklin_input_props x
  ext1; apply Nat.Partition.ext
  change (franklinStep (franklinStep x.1.parts.toFinset).val.toFinset).val = x.1.parts
  rw [Finset.val_toFinset, (franklinStep_props hpos hnp).2.2.2.1, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr hnodup]

/-- Franklin's involution reverses the sign $(-1)^{\ell(\pi_1)}$ of the part count. -/
theorem neg_one_pow_franklinInvolution {n : ℕ}
    (x : {p : n.Partition // p ∈ Nat.Partition.distincts n ∧
      ¬ ∃ j : ℤ, ∃ h : pentagonal j = n,
        p = Equiv.cast (congrArg Nat.Partition h) (pentagonalPartition j)}) :
    (-1 : ℤ) ^ (franklinInvolution x).1.parts.card = -((-1 : ℤ) ^ x.1.parts.card) := by
  obtain ⟨hnodup, hpos, hnp⟩ := franklin_input_props x
  have hc : (franklinInvolution x).1.parts.card = #(franklinStep x.1.parts.toFinset) := rfl
  rw [hc, ← Multiset.toFinset_card_of_nodup hnodup]
  exact (franklinStep_props hpos hnp).2.2.2.2

/-- Franklin's involution has no fixed points. -/
theorem franklinInvolution_ne_self {n : ℕ}
    (x : {p : n.Partition // p ∈ Nat.Partition.distincts n ∧
      ¬ ∃ j : ℤ, ∃ h : pentagonal j = n,
        p = Equiv.cast (congrArg Nat.Partition h) (pentagonalPartition j)}) :
    franklinInvolution x ≠ x := fun heq ↦ by
  have h := neg_one_pow_franklinInvolution x
  rw [heq] at h
  have hne : (-1 : ℤ) ^ x.1.parts.card ≠ 0 := pow_ne_zero _ (by decide)
  omega

/-- Predicate testing whether the distinct-parts component $\pi_1$ of a vector partition is a
pentagonal partition $G_j$. -/
def IsPentagonalVector {n : ℕ} (π : VectorPartition n) : Prop :=
  ∃ j : ℤ, ∃ h : pentagonal j = π.size₁,
    π.part₁ = Equiv.cast (congrArg Nat.Partition h) (pentagonalPartition j)

theorem isPentagonalVector_def {n : ℕ} (π : VectorPartition n) :
    IsPentagonalVector π =
      (∃ j : ℤ, ∃ h : pentagonal j = π.size₁,
        π.part₁ = Equiv.cast (congrArg Nat.Partition h) (pentagonalPartition j)) := by rfl

private def franklinVectorStep {n : ℕ}
    (x : {π : VectorPartition n // ¬ IsPentagonalVector π}) :
    {π : VectorPartition n // ¬ IsPentagonalVector π} :=
  let p₁' := franklinInvolution ⟨x.1.part₁, x.1.part₁_distinct, x.2⟩
  ⟨{ x.1 with part₁ := p₁'.1, part₁_distinct := p₁'.2.1 }, p₁'.2.2⟩

private theorem franklinVectorStep_involutive (n : ℕ) :
    Function.Involutive (franklinVectorStep (n := n)) := by
  rintro ⟨⟨s₁, s₂, s₃, p₁, p₂, p₃, hd, hsum⟩, hnp⟩
  ext1
  have hi := congrArg Subtype.val (franklinInvolution_involutive s₁ ⟨p₁, hd, hnp⟩)
  dsimp [franklinVectorStep] at hi ⊢
  congr

private theorem franklinVectorStep_sign {n : ℕ}
    (x : {π : VectorPartition n // ¬ IsPentagonalVector π}) :
    (-1 : ℤ) ^ (franklinVectorStep x).1.part₁.parts.card = -((-1 : ℤ) ^ x.1.part₁.parts.card) :=
  neg_one_pow_franklinInvolution ⟨x.1.part₁, x.1.part₁_distinct, x.2⟩

/-- Bijection $\mathcal{V}_o(n) \simeq \mathcal{V}_e(n)$ between non-pentagonal vector
partitions of $n$ with $\ell(\pi_1)$ odd and those with $\ell(\pi_1)$ even, preserving
`vectorCrank`. -/
def oddEvenVectorEquiv (n : ℕ) :
    {π : VectorPartition n // ¬ IsPentagonalVector π ∧ Odd π.part₁.parts.card} ≃
      {π : VectorPartition n // ¬ IsPentagonalVector π ∧ Even π.part₁.parts.card} where
  toFun x :=
    let y := franklinVectorStep ⟨x.1, x.2.1⟩
    ⟨y.1, y.2, by
      have hs := franklinVectorStep_sign ⟨x.1, x.2.1⟩
      rw [x.2.2.neg_one_pow] at hs
      by_contra hnot; rw [(Nat.not_even_iff_odd.mp hnot).neg_one_pow] at hs; omega⟩
  invFun y :=
    let x := franklinVectorStep ⟨y.1, y.2.1⟩
    ⟨x.1, x.2, by
      have hs := franklinVectorStep_sign ⟨y.1, y.2.1⟩
      rw [y.2.2.neg_one_pow] at hs
      by_contra hnot; rw [(Nat.not_odd_iff_even.mp hnot).neg_one_pow] at hs; omega⟩
  left_inv x := Subtype.ext (by
    change (franklinVectorStep (franklinVectorStep ⟨x.1, x.2.1⟩)).1 = x.1
    exact congrArg Subtype.val (franklinVectorStep_involutive n ⟨x.1, x.2.1⟩))
  right_inv y := Subtype.ext (by
    change (franklinVectorStep (franklinVectorStep ⟨y.1, y.2.1⟩)).1 = y.1
    exact congrArg Subtype.val (franklinVectorStep_involutive n ⟨y.1, y.2.1⟩))

@[simp]
theorem vectorCrank_oddEvenVectorEquiv {n : ℕ}
    (x : {π : VectorPartition n // ¬ IsPentagonalVector π ∧ Odd π.part₁.parts.card}) :
    vectorCrank (oddEvenVectorEquiv n x).1 = vectorCrank x.1 := by
  simp [oddEvenVectorEquiv, franklinVectorStep, vectorCrank_def]

/-- Pair of unrestricted partitions $(\pi_2, \pi_3)$ whose sizes sum to $N$. -/
abbrev PartitionPair (N : ℕ) : Type :=
  Σ ab : {ab : ℕ × ℕ // ab.1 + ab.2 = N}, ab.1.1.Partition × ab.1.2.Partition

/-- Canonical `Fintype` instance on `{ab : ℕ × ℕ // ab.1 + ab.2 = N}` via
`Finset.antidiagonal N`. -/
scoped instance instFintypeAntidiagSubtype (N : ℕ) :
    Fintype {ab : ℕ × ℕ // ab.1 + ab.2 = N} :=
  Fintype.ofEquiv (Finset.antidiagonal N)
    (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_antidiagonal)

private def pentagonalFiberEquiv (n : ℕ) (k : ℤ) (j : ℤ) (hj : pentagonal j ≤ n) :
    {x : PartitionPair (n - pentagonal j) //
      (x.2.1.parts.card : ℤ) - (x.2.2.parts.card : ℤ) = k} ≃
      {π : VectorPartition n //
        vectorCrank π = k ∧
          ∃ h : pentagonal j = π.size₁,
            π.part₁ = Equiv.cast (congrArg Nat.Partition h) (pentagonalPartition j)} where
  toFun x :=
    ⟨{ size₁ := pentagonal j, size₂ := x.1.1.1.1, size₃ := x.1.1.1.2
       part₁ := pentagonalPartition j, part₂ := x.1.2.1, part₃ := x.1.2.2
       part₁_distinct := pentagonalPartition_mem_distincts j
       size_sum := by have := x.1.1.2; omega },
     by rw [vectorCrank_def]; exact x.2, rfl, rfl⟩
  invFun π :=
    ⟨⟨⟨(π.1.size₂, π.1.size₃), by obtain ⟨_, h, _⟩ := π.2; have := π.1.size_sum; omega⟩,
      (π.1.part₂, π.1.part₃)⟩,
     by have hk := π.2.1; rwa [vectorCrank_def] at hk⟩
  left_inv x := by rcases x with ⟨⟨⟨⟨a, b⟩, hab⟩, ⟨p₂, p₃⟩⟩, hk⟩; rfl
  right_inv π := by
    rcases π with ⟨⟨s₁, s₂, s₃, p₁, p₂, p₃, hd, hsum⟩, hk, h, hp₁⟩
    dsimp at h hp₁; subst h; have hp₁' : p₁ = pentagonalPartition j := hp₁; subst hp₁'; rfl

/-- Pentagonal reduction of $N_V(k, n)$: Franklin's involution cancels all non-pentagonal vector
partitions, leaving the signed sum over pentagonal partitions $G_j$. -/
theorem weightedVectorCount_eq_finsum_pentagonal (k : ℤ) (n : ℕ) :
    weightedVectorCount k n = ∑ᶠ j : ℤ, (j.negOnePow : ℤ) *
      Int.extendZero (fun N ↦ (#(Finset.univ.filter fun x : PartitionPair N ↦
        (x.2.1.parts.card : ℤ) - (x.2.2.parts.card : ℤ) = k) : ℤ))
        ((n : ℤ) - j * (3 * j - 1) / 2) := by
  classical
  rw [weightedVectorCount_def]
  set S := Finset.univ.filter (fun π : VectorPartition n ↦ vectorCrank π = k)
  set Sp := S.filter IsPentagonalVector; set Snp := S.filter (fun π ↦ ¬ IsPentagonalVector π)
  have hsplit : ∑ π ∈ S, (-1 : ℤ) ^ π.part₁.parts.card =
      (∑ π ∈ Sp, (-1 : ℤ) ^ π.part₁.parts.card) + ∑ π ∈ Snp, (-1 : ℤ) ^ π.part₁.parts.card :=
    (Finset.sum_filter_add_sum_filter_not S IsPentagonalVector _).symm
  have hcancel : ∑ π ∈ Snp, (-1 : ℤ) ^ π.part₁.parts.card = 0 := by
    let stepSnp : {π // π ∈ Snp} → {π // π ∈ Snp} := fun x ↦
      let y := franklinVectorStep ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hk := (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2
        simpa [y, franklinVectorStep, vectorCrank_def] using hk⟩, y.2⟩⟩
    have hinv : Function.Involutive stepSnp := fun x ↦ Subtype.ext (by
      change (franklinVectorStep (franklinVectorStep ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)).1 = x.1
      exact congrArg Subtype.val
        (franklinVectorStep_involutive n ⟨x.1, (Finset.mem_filter.mp x.2).2⟩))
    have hneg : ∑ x : {π // π ∈ Snp}, (-1 : ℤ) ^ x.1.part₁.parts.card =
        -∑ x : {π // π ∈ Snp}, (-1 : ℤ) ^ x.1.part₁.parts.card := by
      rw [← Finset.sum_neg_distrib]; symm
      exact Fintype.sum_equiv hinv.toPerm (fun x ↦ -((-1 : ℤ) ^ x.1.part₁.parts.card))
        (fun x ↦ (-1 : ℤ) ^ x.1.part₁.parts.card)
        (fun x ↦ (franklinVectorStep_sign ⟨x.1, (Finset.mem_filter.mp x.2).2⟩).symm)
    have hcoe := Finset.sum_coe_sort Snp (fun π ↦ (-1 : ℤ) ^ π.part₁.parts.card)
    omega
  rw [hsplit, hcancel, add_zero]
  set J := (Finset.Icc (-(n : ℤ)) n).filter (fun j ↦ pentagonal j ≤ n)
  let F : ℕ → ℤ := fun N ↦ (#(Finset.univ.filter fun x : PartitionPair N ↦
    (x.2.1.parts.card : ℤ) - (x.2.2.parts.card : ℤ) = k) : ℤ)
  have hfinsum : ∑ᶠ j : ℤ, (j.negOnePow : ℤ) * Int.extendZero F ((n : ℤ) - j * (3 * j - 1) / 2) =
      ∑ j ∈ J, (j.negOnePow : ℤ) * F (n - pentagonal j) := by
    rw [Int.finsum_eq_sum_Icc (a := -(n : ℤ)) (b := n)]
    · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← natCast_pentagonal j]
      by_cases hj : pentagonal j ≤ n
      · simp only [hj, ↓reduceIte]
        rw [show (n : ℤ) - (pentagonal j : ℤ) = ((n - pentagonal j : ℕ) : ℤ) by omega,
          Int.extendZero_natCast]
      · simp only [hj, ↓reduceIte]; rw [Int.extendZero_of_neg F (by omega), mul_zero]
    · intro j hj; rw [← natCast_pentagonal j]
      have hgt : n < pentagonal j := by
        by_contra! hle; exact hj (Finset.mem_Icc.mpr (neg_le_and_le_of_pentagonal_le hle))
      rw [Int.extendZero_of_neg F (by omega), mul_zero]
  rw [hfinsum]
  let P (j : ℤ) (π : VectorPartition n) : Prop :=
    ∃ h : pentagonal j = π.size₁,
      π.part₁ = Equiv.cast (congrArg Nat.Partition h) (pentagonalPartition j)
  have hpart : Sp = J.biUnion (fun j ↦ S.filter (P j)) := by
    ext π; simp only [Sp, J, P, isPentagonalVector_def, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_Icc]
    exact ⟨fun ⟨hS_mem, j, h, hp₁⟩ ↦
      let hle : pentagonal j ≤ n := by have := π.size_sum; omega
      ⟨j, ⟨neg_le_and_le_of_pentagonal_le hle, hle⟩, hS_mem, h, hp₁⟩,
      fun ⟨j, _, hS_mem, h, hp₁⟩ ↦ ⟨hS_mem, j, h, hp₁⟩⟩
  have hdisj : (J : Set ℤ).PairwiseDisjoint (fun j ↦ S.filter (P j)) := fun j₁ _ j₂ _ hne ↦
    Finset.disjoint_filter.mpr fun _ _ ⟨h₁, _⟩ ⟨h₂, _⟩ ↦
      hne (pentagonal_injective (h₁.trans h₂.symm))
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : pentagonal j ≤ n := (Finset.mem_filter.mp hj).2
  have hconst : ∑ π ∈ S.filter (P j), (-1 : ℤ) ^ π.part₁.parts.card =
      ∑ _π ∈ S.filter (P j), (j.negOnePow : ℤ) := by
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    obtain ⟨_, h, hp₁⟩ := Finset.mem_filter.mp hπ
    rw [hp₁, TauCeti.parts_equivCast h, neg_one_pow_card_pentagonalPartition]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard_eq : #(S.filter (P j)) =
      #(Finset.univ.filter fun x : PartitionPair (n - pentagonal j) ↦
        (x.2.1.parts.card : ℤ) - (x.2.2.parts.card : ℤ) = k) := by
    rw [Finset.filter_filter, ← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (pentagonalFiberEquiv n k j hj_le).symm
  dsimp [F]; exact congrArg Nat.cast hcard_eq

/-! ### Conjugate compositions $\lambda'$, $\lambda^*$ and Section 5 bijections -/

/-- The non-increasing conjugate composition $\lambda'$ of an integer partition $\lambda$, whose
blocks are the parts of `p.conjugate` in non-increasing order. -/
def conjugateDescComp {n : ℕ} (p : n.Partition) : Composition n where
  blocks := p.conjugate.parts.sort (· ≥ ·)
  blocks_pos hx := p.conjugate.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
  blocks_sum := Nat.Partition.sum_sort_parts p.conjugate

theorem conjugateDescComp_blocks {n : ℕ} (p : n.Partition) :
    (conjugateDescComp p).blocks = p.conjugate.parts.sort (· ≥ ·) := by rfl

/-- The non-decreasing conjugate composition $\lambda^*$ of an integer partition $\lambda$,
obtained by reversing $\lambda'$. -/
def conjugateAscComp {n : ℕ} (p : n.Partition) : Composition n := (conjugateDescComp p).reverse

theorem conjugateAscComp_def {n : ℕ} (p : n.Partition) :
    conjugateAscComp p = (conjugateDescComp p).reverse := by rfl

theorem conjugateAscComp_blocks {n : ℕ} (p : n.Partition) :
    (conjugateAscComp p).blocks = (conjugateDescComp p).blocks.reverse := by rfl

theorem sortedGE_blocks_conjugateDescComp {n : ℕ} (p : n.Partition) :
    (conjugateDescComp p).blocks.SortedGE :=
  conjugateDescComp_blocks p ▸ (Multiset.pairwise_sort p.conjugate.parts (· ≥ ·)).sortedGE

theorem antitone_blocksFun_conjugateDescComp {n : ℕ} (p : n.Partition) :
    Antitone (conjugateDescComp p).blocksFun := by
  rw [← List.sortedGE_ofFn_iff, (conjugateDescComp p).ofFn_blocksFun]
  exact sortedGE_blocks_conjugateDescComp p

theorem sortedLE_blocks_conjugateAscComp {n : ℕ} (p : n.Partition) :
    (conjugateAscComp p).blocks.SortedLE := by
  rw [conjugateAscComp_blocks, List.sortedLE_reverse]; exact sortedGE_blocks_conjugateDescComp p

theorem monotone_blocksFun_conjugateAscComp {n : ℕ} (p : n.Partition) :
    Monotone (conjugateAscComp p).blocksFun := by
  rw [← List.sortedLE_ofFn_iff, (conjugateAscComp p).ofFn_blocksFun]
  exact sortedLE_blocks_conjugateAscComp p

theorem conjugateDescComp_blocks_eq_nil {n : ℕ} (p : n.Partition) :
    (conjugateDescComp p).blocks = [] ↔ n = 0 := (conjugateDescComp p).blocks_eq_nil

theorem conjugateAscComp_blocks_eq_nil {n : ℕ} (p : n.Partition) :
    (conjugateAscComp p).blocks = [] ↔ n = 0 := (conjugateAscComp p).blocks_eq_nil

theorem mem_blocks_conjugateDescComp_le {n : ℕ} (p : n.Partition) {x : ℕ}
    (hx : x ∈ (conjugateDescComp p).blocks) : x ≤ p.parts.card := by
  rw [conjugateDescComp_blocks, Multiset.mem_sort] at hx
  exact Nat.Partition.largestPart_conjugate p ▸ Nat.Partition.le_largestPart_of_mem hx

theorem mem_blocks_conjugateAscComp_le {n : ℕ} (p : n.Partition) {x : ℕ}
    (hx : x ∈ (conjugateAscComp p).blocks) : x ≤ p.parts.card :=
  mem_blocks_conjugateDescComp_le p (List.mem_reverse.mp (conjugateAscComp_blocks p ▸ hx))

theorem head_blocks_conjugateDescComp {n : ℕ} (p : n.Partition)
    (h : (conjugateDescComp p).blocks ≠ []) :
    (conjugateDescComp p).blocks.head h = p.parts.card := by
  have hn : 0 < n := Nat.pos_of_ne_zero (mt (conjugateDescComp p).blocks_eq_nil.mpr h)
  have hmem : p.parts.card ∈ (conjugateDescComp p).blocks := by
    rw [conjugateDescComp_blocks, Multiset.mem_sort, ← Nat.Partition.largestPart_conjugate]
    exact Nat.Partition.largestPart_mem_parts hn p.conjugate
  have hge := sortedGE_blocks_conjugateDescComp p
  obtain ⟨a, tl, hcons⟩ := List.exists_cons_of_ne_nil h
  have ha_le : a ≤ p.parts.card := mem_blocks_conjugateDescComp_le p (hcons ▸ List.mem_cons_self)
  have hhead : (conjugateDescComp p).blocks.head h = a := by revert h; rw [hcons]; intro _; rfl
  rw [hcons] at hge hmem; rw [hhead]
  rcases List.mem_cons.mp hmem with rfl | hmem_tl
  · rfl
  · exact le_antisymm ha_le ((List.sortedGE_cons.mp hge).1 _ hmem_tl)

private theorem card_parts_eq_of_blocks_cons {K M : ℕ} {α : K.Partition} {tl : List ℕ}
    (hbl : (conjugateDescComp α).blocks = M :: tl) : α.parts.card = M := by
  have hne : (conjugateDescComp α).blocks ≠ [] := by rw [hbl]; simp
  have hc : (conjugateDescComp α).blocks.head hne = M := by revert hne; rw [hbl]; intro _; rfl
  have hh := head_blocks_conjugateDescComp α hne
  omega

theorem getLast_blocks_conjugateAscComp {n : ℕ} (p : n.Partition)
    (h : (conjugateAscComp p).blocks ≠ []) :
    (conjugateAscComp p).blocks.getLast h = p.parts.card := by
  have h' : (conjugateDescComp p).blocks ≠ [] := by
    rwa [conjugateAscComp_blocks, ne_eq, List.reverse_eq_nil_iff] at h
  have hrev : (conjugateAscComp p).blocks.getLast h = (conjugateDescComp p).blocks.head h' := by
    simp [conjugateAscComp_blocks]
  rw [hrev, head_blocks_conjugateDescComp]

/-- Bijection between partitions of $n$ and antitone compositions of $n$ via $\lambda \mapsto
\lambda'$. -/
def conjugateDescCompEquiv (n : ℕ) :
    n.Partition ≃ {c : Composition n // Antitone c.blocksFun} where
  toFun p := ⟨conjugateDescComp p, antitone_blocksFun_conjugateDescComp p⟩
  invFun c := (Nat.Partition.ofComposition n c.1).conjugate
  left_inv p := by
    dsimp
    have h : Nat.Partition.ofComposition n (conjugateDescComp p) = p.conjugate := by
      ext1; rw [Nat.Partition.ofComposition_parts, conjugateDescComp_blocks, Multiset.sort_eq]
    rw [h, Nat.Partition.conjugate_conjugate]
  right_inv c := by
    ext1; ext1; dsimp
    have hs : c.1.blocks.SortedGE := by
      rw [← c.1.ofFn_blocksFun, List.sortedGE_ofFn_iff]; exact c.2
    rw [conjugateDescComp_blocks, Nat.Partition.conjugate_conjugate,
      Nat.Partition.ofComposition_parts, Multiset.coe_sort,
      List.mergeSort_eq_self (· ≥ ·) hs.pairwise]

/-- Bijection between partitions of $n$ and monotone compositions of $n$ via $\lambda \mapsto
\lambda^*$. -/
def conjugateAscCompEquiv (n : ℕ) :
    n.Partition ≃ {c : Composition n // Monotone c.blocksFun} where
  toFun p := ⟨conjugateAscComp p, monotone_blocksFun_conjugateAscComp p⟩
  invFun c := (Nat.Partition.ofComposition n c.1.reverse).conjugate
  left_inv p := by
    dsimp
    rw [conjugateAscComp_def, Composition.reverse_reverse]
    exact (conjugateDescCompEquiv n).left_inv p
  right_inv c := by
    ext1; dsimp
    have hs : c.1.reverse.blocks.SortedGE := by
      rw [Composition.reverse_blocks, List.sortedGE_reverse, ← c.1.ofFn_blocksFun,
        List.sortedLE_ofFn_iff]
      exact c.2
    have h := congrArg Subtype.val ((conjugateDescCompEquiv n).right_inv
      ⟨c.1.reverse, by rw [← List.sortedGE_ofFn_iff, c.1.reverse.ofFn_blocksFun]; exact hs⟩)
    dsimp [conjugateDescCompEquiv] at h
    rw [conjugateAscComp_def, h, Composition.reverse_reverse]

private theorem conjugate_parts_eq_of_parts_eq {m a : ℕ} {q : m.Partition} {r : a.Partition}
    (h : q.parts = r.parts) : q.conjugate.parts = r.conjugate.parts := by
  have hma : m = a := by rw [← q.parts_sum, h, r.parts_sum]
  subst hma; rw [Nat.Partition.ext h]

private def partitionOfDescList (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) : l.sum.Partition :=
  (Nat.Partition.ofComposition l.sum ⟨l, fun hx ↦ hpos _ hx, rfl⟩).conjugate

private def partitionOfAscList (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) : l.sum.Partition :=
  (Nat.Partition.ofComposition l.sum
    ⟨l.reverse, fun hx ↦ hpos _ (List.mem_reverse.mp hx), by simp⟩).conjugate

private theorem blocks_partitionOfDescList {l : List ℕ} {hpos : ∀ x ∈ l, 0 < x}
    (hge : l.SortedGE) : (conjugateDescComp (partitionOfDescList l hpos)).blocks = l := by
  rw [conjugateDescComp_blocks, partitionOfDescList, Nat.Partition.conjugate_conjugate,
    Nat.Partition.ofComposition_parts, Multiset.coe_sort,
    List.mergeSort_eq_self (· ≥ ·) hge.pairwise]

private theorem blocks_partitionOfAscList {l : List ℕ} {hpos : ∀ x ∈ l, 0 < x}
    (hle : l.SortedLE) : (conjugateAscComp (partitionOfAscList l hpos)).blocks = l := by
  rw [conjugateAscComp_blocks, conjugateDescComp_blocks, partitionOfAscList,
    Nat.Partition.conjugate_conjugate, Nat.Partition.ofComposition_parts, Multiset.coe_sort,
    List.mergeSort_eq_self (· ≥ ·) (List.sortedGE_reverse.mpr hle).pairwise, List.reverse_reverse]

private theorem parts_partitionOfDescList_eq {a : ℕ} {p : a.Partition} {l : List ℕ}
    (hl : l = (conjugateDescComp p).blocks) (hpos : ∀ x ∈ l, 0 < x) :
    (partitionOfDescList l hpos).parts = p.parts := by
  have hc : (Nat.Partition.ofComposition l.sum ⟨l, fun hx ↦ hpos _ hx, rfl⟩).parts =
      p.conjugate.parts := by
    rw [Nat.Partition.ofComposition_parts]; dsimp
    rw [hl, conjugateDescComp_blocks, Multiset.sort_eq]
  simpa [partitionOfDescList] using conjugate_parts_eq_of_parts_eq hc

private theorem parts_partitionOfAscList_eq {a : ℕ} {p : a.Partition} {l : List ℕ}
    (hl : l = (conjugateAscComp p).blocks) (hpos : ∀ x ∈ l, 0 < x) :
    (partitionOfAscList l hpos).parts = p.parts := by
  have hc : (Nat.Partition.ofComposition l.sum
      ⟨l.reverse, fun hx ↦ hpos _ (List.mem_reverse.mp hx), by simp⟩).parts =
      p.conjugate.parts := by
    rw [Nat.Partition.ofComposition_parts]; dsimp
    rw [hl, conjugateAscComp_blocks, List.reverse_reverse, conjugateDescComp_blocks,
      Multiset.sort_eq]
  simpa [partitionOfAscList] using conjugate_parts_eq_of_parts_eq hc

private theorem card_partitionOfAscList_lt {M : ℕ} {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (hle : l.SortedLE) (hlt : ∀ x ∈ l, x < M) (hM : 0 < M) :
    (partitionOfAscList l hpos).parts.card < M := by
  set p := partitionOfAscList l hpos
  have hbl : (conjugateAscComp p).blocks = l := blocks_partitionOfAscList hle
  by_cases hnil : l = []
  · have hs0 : l.sum = 0 := by simp [hnil]
    have hp0 : p.parts = 0 := by
      rcases p with ⟨parts, hp, hs⟩; rw [hs0] at hs
      exact Multiset.eq_zero_of_forall_notMem fun y hy ↦
        (hp hy).ne' (Multiset.sum_eq_zero_iff.mp hs y hy)
    have hc0 : p.parts.card = 0 := by rw [hp0]; rfl
    omega
  · have hne : (conjugateAscComp p).blocks ≠ [] := by rwa [hbl]
    have hmem : (conjugateAscComp p).blocks.getLast hne ∈ l :=
      Eq.mp (congrArg (_ ∈ ·) hbl) (List.getLast_mem hne)
    rw [← getLast_blocks_conjugateAscComp p hne]
    exact hlt _ hmem

private def insertOne {a : ℕ} (p : a.Partition) : (a + 1).Partition where
  parts := 1 ::ₘ p.parts
  parts_pos hx := by
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact Nat.one_pos
    · exact p.parts_pos hx
  parts_sum := by rw [Multiset.sum_cons, p.parts_sum, add_comm]

private def eraseOne {K : ℕ} (α : K.Partition) (h1 : 1 ∈ α.parts) : (K - 1).Partition where
  parts := α.parts.erase 1
  parts_pos hx := α.parts_pos (Multiset.mem_of_mem_erase hx)
  parts_sum := by
    have hs := congrArg Multiset.sum (Multiset.cons_erase h1)
    simp only [Multiset.sum_cons, α.parts_sum] at hs; omega

private theorem blocks_conjugateDescComp_eq_map_range {m : ℕ} (q : m.Partition) :
    (conjugateDescComp q).blocks =
      (List.range q.largestPart).map fun j ↦ (q.parts.filter (j < ·)).card := by
  rw [conjugateDescComp_blocks, Nat.Partition.conjugate_parts_sort, YoungDiagram.rowLens,
    YoungDiagram.colLen_transpose, ← Nat.Partition.largestPart_eq_rowLen_zero]
  simp [YoungDiagram.colLen_ofPartition]

private theorem blocks_conjugateDescComp_insertOne {a : ℕ} (p : a.Partition) :
    (conjugateDescComp (insertOne p)).blocks =
      (p.parts.card + 1) :: (conjugateDescComp p).blocks.tail := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hnil : (conjugateDescComp p).blocks = [] := (conjugateDescComp p).blocks_eq_nil.mpr rfl
    have hL1 : (insertOne p).largestPart = 1 := by
      rw [Nat.Partition.largestPart_eq_iff Nat.one_pos]; simp [insertOne]
    rw [blocks_conjugateDescComp_eq_map_range (insertOne p), hL1, hnil]
    simp only [insertOne, Nat.Partition.partition_zero_parts, Multiset.card_zero, zero_add,
      List.tail_nil]
    decide
  · have hLp_pos : 0 < p.largestPart := Nat.Partition.largestPart_pos ha p
    have hL_eq : (insertOne p).largestPart = p.largestPart := by
      rw [Nat.Partition.largestPart_eq_iff hLp_pos]
      refine ⟨Multiset.mem_cons_of_mem (Nat.Partition.largestPart_mem_parts ha p), fun x hx ↦ ?_⟩
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hLp_pos
      · exact Nat.Partition.le_largestPart_of_mem hx
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hLp_pos.ne'
    rw [blocks_conjugateDescComp_eq_map_range (insertOne p),
      blocks_conjugateDescComp_eq_map_range p, hL_eq, hk, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.tail_cons, insertOne]
    congr 1
    · rw [Multiset.filter_cons_of_pos _ Nat.one_pos, Multiset.card_cons,
        Nat.Partition.filter_pos_parts, add_comm]
    · refine List.map_congr_left fun j _ ↦ ?_
      simp only [Function.comp_apply]; rw [Multiset.filter_cons_of_neg _ (by omega)]

private theorem mem_tail_conjugateDescComp_lt {a : ℕ} (p : a.Partition) (x : ℕ)
    (hx : x ∈ (conjugateDescComp p).blocks.tail) : x < p.parts.card + 1 :=
  Nat.lt_succ_of_le (mem_blocks_conjugateDescComp_le p (List.mem_of_mem_tail hx))

private theorem one_mem_partitionOfDescList {M : ℕ} {tl : List ℕ}
    (hpos : ∀ x ∈ M :: tl, 0 < x) (hge : (M :: tl).SortedGE) (htl : ∀ x ∈ tl, x < M) :
    1 ∈ (partitionOfDescList (M :: tl) hpos).parts := by
  set α := partitionOfDescList (M :: tl) hpos
  have hbl : (conjugateDescComp α).blocks = M :: tl := blocks_partitionOfDescList hge
  have hM_pos : 0 < M := hpos M List.mem_cons_self
  have hK : 0 < (M :: tl).sum := by simp only [List.sum_cons]; omega
  have hcard : α.parts.card = M := card_parts_eq_of_blocks_cons hbl
  by_contra h1
  have hL_mem := Nat.Partition.largestPart_mem_parts hK α
  have hL2 : 2 ≤ α.largestPart := by
    have := α.parts_pos hL_mem
    have : α.largestPart ≠ 1 := fun heq ↦ h1 (heq ▸ hL_mem)
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α.largestPart - 1 ≠ 0)
  have hm : (α.parts.filter (1 < ·)).card ∈ (conjugateDescComp α).blocks.tail := by
    rw [blocks_conjugateDescComp_eq_map_range α, show α.largestPart = k + 2 by omega,
      List.range_succ_eq_map, List.range_succ_eq_map]
    simp
  rw [hbl, List.tail_cons] at hm
  have hflt : α.parts.filter (1 < ·) = α.parts :=
    Multiset.filter_eq_self.mpr fun x hx ↦ by
      have := α.parts_pos hx; have : x ≠ 1 := fun heq ↦ h1 (heq ▸ hx); omega
  have hlt := htl _ hm
  rw [hflt, hcard] at hlt
  exact lt_irrefl _ hlt

private def eraseOneDesc (M : ℕ) (tl : List ℕ) (hpos : ∀ x ∈ M :: tl, 0 < x)
    (hge : (M :: tl).SortedGE) (htl : ∀ x ∈ tl, x < M) : ((M :: tl).sum - 1).Partition :=
  eraseOne (partitionOfDescList (M :: tl) hpos) (one_mem_partitionOfDescList hpos hge htl)

private theorem eraseOneDesc_spec {M : ℕ} {tl : List ℕ} {hpos : ∀ x ∈ M :: tl, 0 < x}
    {hge : (M :: tl).SortedGE} {htl : ∀ x ∈ tl, x < M} :
    (eraseOneDesc M tl hpos hge htl).parts.card + 1 = M ∧
      (conjugateDescComp (insertOne (eraseOneDesc M tl hpos hge htl))).blocks = M :: tl := by
  set α := partitionOfDescList (M :: tl) hpos
  have hbl : (conjugateDescComp α).blocks = M :: tl := blocks_partitionOfDescList hge
  have hcard : α.parts.card = M := card_parts_eq_of_blocks_cons hbl
  have h1 := one_mem_partitionOfDescList hpos hge htl
  refine ⟨?_, ?_⟩
  · have hc := congrArg Multiset.card (Multiset.cons_erase h1)
    rw [Multiset.card_cons, hcard] at hc
    simpa [eraseOneDesc, eraseOne] using hc
  · have hconj := conjugate_parts_eq_of_parts_eq (q := insertOne (eraseOne α h1)) (r := α)
      (Multiset.cons_erase h1)
    rw [eraseOneDesc, conjugateDescComp_blocks, hconj, ← conjugateDescComp_blocks, hbl]

private theorem partitionPair_ext {N : ℕ} {x y : PartitionPair N}
    (ha : x.1.1.1 = y.1.1.1) (hb : x.1.1.2 = y.1.1.2)
    (h₂ : x.2.1.parts = y.2.1.parts) (h₃ : x.2.2.parts = y.2.2.parts) : x = y := by
  rcases x with ⟨⟨⟨a₁, b₁⟩, hab₁⟩, ⟨p₂, p₃⟩⟩
  rcases y with ⟨⟨⟨a₂, b₂⟩, hab₂⟩, ⟨q₂, q₃⟩⟩
  dsimp at ha hb h₂ h₃; subst ha; subst hb
  congr 1; exact Prod.ext (Nat.Partition.ext h₂) (Nat.Partition.ext h₃)

/-! ### Unimodal composition plateau decomposition and Section 5 bijections -/

private theorem takeWhile_lt_append_cons {M : ℕ} {init rest : List ℕ}
    (hinit : ∀ x ∈ init, x < M) :
    (init ++ M :: rest).takeWhile (fun x ↦ decide (x < M)) = init ∧
      (init ++ M :: rest).dropWhile (fun x ↦ decide (x < M)) = M :: rest := by
  induction init with
  | nil => simp
  | cons a l ih =>
    have ha : a < M := hinit a List.mem_cons_self
    have hl : ∀ x ∈ l, x < M := fun x hx ↦ hinit x (List.mem_cons_of_mem _ hx)
    exact ⟨by simp only [List.cons_append, List.takeWhile_cons, ha, decide_true, ↓reduceIte,
      (ih hl).1], by simp only [List.cons_append, List.dropWhile_cons, ha, decide_true,
      ↓reduceIte, (ih hl).2]⟩

private theorem sortedLE_split_lt_max {M : ℕ} :
    ∀ {l : List ℕ}, l.SortedLE → (∀ x ∈ l, x ≤ M) →
      ∃ init : List ℕ, l = init ++ List.replicate (l.count M) M ∧
        init.SortedLE ∧ ∀ x ∈ init, x < M
  | [], _, _ => ⟨[], by simp, List.sortedLE_nil, by simp⟩
  | a :: t, hsort, hle => by
    obtain ⟨hat, htsort⟩ := List.sortedLE_cons.mp hsort
    rcases lt_or_eq_of_le (hle a List.mem_cons_self) with hlt | rfl
    · obtain ⟨init, hteq, hisort, hilt⟩ := sortedLE_split_lt_max htsort
        (fun x hx ↦ hle x (List.mem_cons_of_mem _ hx))
      refine ⟨a :: init, by rw [List.count_cons_of_ne hlt.ne, List.cons_append, ← hteq],
        List.sortedLE_cons.mpr ⟨fun b hb ↦ hat b (hteq ▸ List.mem_append_left _ hb), hisort⟩,
        fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hlt
      · exact hilt x hx
    · have ht_rep : t = List.replicate t.length a :=
        List.eq_replicate_iff.mpr
          ⟨rfl, fun x hx ↦ le_antisymm (hle x (List.mem_cons_of_mem _ hx)) (hat x hx)⟩
      exact ⟨[], by rw [List.nil_append, List.count_cons_self, ht_rep, List.count_replicate_self,
        List.replicate_succ], List.sortedLE_nil, by simp⟩

private theorem sortedGE_split_max {M : ℕ} {l : List ℕ}
    (hsort : l.SortedGE) (hle : ∀ x ∈ l, x ≤ M) :
    ∃ after : List ℕ, l = List.replicate (l.count M) M ++ after ∧
      after.SortedGE ∧ ∀ x ∈ after, x < M := by
  obtain ⟨init, hrev, hisort, hilt⟩ := sortedLE_split_lt_max (M := M)
    (List.sortedLE_reverse.mpr hsort) (fun x hx ↦ hle x (List.mem_reverse.mp hx))
  exact ⟨init.reverse, by simpa [List.count_reverse] using congrArg List.reverse hrev,
    List.sortedGE_reverse.mpr hisort, fun x hx ↦ hilt x (List.mem_reverse.mp hx)⟩

private def splitLeft {K : ℕ} (c : Composition K) : List ℕ :=
  c.blocks.takeWhile (fun x ↦ decide (x < compMaxPart c))

private def splitRight (m : ℕ) {K : ℕ} (c : Composition K) : List ℕ :=
  (c.blocks.dropWhile (fun x ↦ decide (x < compMaxPart c))).drop m

private theorem mem_of_mem_splitLeft {K : ℕ} {c : Composition K} {x : ℕ} (hx : x ∈ splitLeft c) :
    x ∈ c.blocks := by
  rw [← List.takeWhile_append_dropWhile (p := fun y ↦ decide (y < compMaxPart c)) (l := c.blocks)]
  exact List.mem_append_left _ hx

private theorem mem_of_mem_splitRight {m K : ℕ} {c : Composition K} {x : ℕ}
    (hx : x ∈ splitRight m c) : x ∈ c.blocks := by
  rw [← List.takeWhile_append_dropWhile (p := fun y ↦ decide (y < compMaxPart c)) (l := c.blocks)]
  exact List.mem_append_right _ (List.mem_of_mem_drop hx)

private theorem pos_splitLeft {K : ℕ} (c : Composition K) :
    ∀ x ∈ splitLeft c, 0 < x := fun _ hx ↦ c.blocks_pos (mem_of_mem_splitLeft hx)

private theorem pos_splitRight (m : ℕ) {K : ℕ} (c : Composition K) :
    ∀ x ∈ splitRight m c, 0 < x := fun _ hx ↦ c.blocks_pos (mem_of_mem_splitRight hx)

private theorem pos_cons_splitRight (m : ℕ) {K : ℕ} (hK : 0 < K) (c : Composition K) :
    ∀ x ∈ compMaxPart c :: splitRight m c, 0 < x :=
  List.forall_mem_cons.mpr ⟨compMaxPart_pos hK c, pos_splitRight m c⟩

private theorem pos_cons_splitLeft_rev {K : ℕ} (hK : 0 < K) (c : Composition K) :
    ∀ x ∈ compMaxPart c :: (splitLeft c).reverse, 0 < x :=
  List.forall_mem_cons.mpr ⟨compMaxPart_pos hK c, fun _ hx ↦
    pos_splitLeft c _ (List.mem_reverse.mp hx)⟩

private theorem compMaxPartCount_of_split {K M m : ℕ} {c : Composition K} {init after : List ℕ}
    (hmax : compMaxPart c = M) (hb : c.blocks = init ++ List.replicate m M ++ after)
    (hi_lt : ∀ y ∈ init, y < M) (ha_lt : ∀ y ∈ after, y < M) :
    compMaxPartCount c = m := by
  conv_lhs => rw [compMaxPartCount_def, hmax, hb]
  rw [List.count_append, List.count_append, List.count_replicate_self,
    List.count_eq_zero.mpr fun h ↦ (hi_lt M h).ne rfl,
    List.count_eq_zero.mpr fun h ↦ (ha_lt M h).ne rfl]
  omega

private theorem unimodal_of_split_blocks {K M : ℕ} {c : Composition K} {init rest : List ℕ}
    (hb : c.blocks = init ++ M :: rest) (hi_sort : init.SortedLE)
    (hr_sort : (M :: rest).SortedGE) (hi_lt : ∀ y ∈ init, y < M) :
    IsUnimodalFin c.blocksFun ∧ compMaxPart c = M ∧ splitLeft c = init ∧
      c.blocks.dropWhile (fun x ↦ decide (x < compMaxPart c)) = M :: rest := by
  have hlen : c.length = init.length + (rest.length + 1) := by
    have := congrArg List.length hb; simpa [Composition.blocks_length] using this
  have hget : ∀ i : Fin c.length, c.blocksFun i =
      (init ++ M :: rest)[i.1]'(by rw [List.length_append, List.length_cons]; omega) := fun i ↦ by
    have h1 : (List.ofFn c.blocksFun)[i.1]'(by simp) = c.blocksFun i := List.getElem_ofFn _
    rw [← h1]; simp [c.ofFn_blocksFun, hb]
  have hu : IsUnimodalFin c.blocksFun := by
    rw [isUnimodalFin_iff]
    refine ⟨⟨init.length, by omega⟩,
      isModeOfFin_iff.mpr ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩⟩
    · rw [hget i, hget j]; rw [Fin.le_iff_val_le_val] at hij hjk; dsimp at hjk
      rcases lt_or_eq_of_le hjk with hj_lt | hj_eq
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hj_lt]
        exact hi_sort.getElem_le_getElem_of_le hij
      · rcases lt_or_eq_of_le hij with hi_lt' | hi_eq
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simpa [show j.1 - init.length = 0 by omega] using
            (hi_lt _ (List.getElem_mem (by omega))).le
        · simp [hi_eq]
    · rw [hget i, hget j]; rw [Fin.le_iff_val_le_val] at hki hij; dsimp at hki
      rw [List.getElem_append_right hki, List.getElem_append_right (hki.trans hij)]
      exact hr_sort.getElem_ge_getElem_of_le (Nat.sub_le_sub_right hij _)
  have hM_mem : M ∈ c.blocks := hb ▸ List.mem_append_right _ List.mem_cons_self
  have hmax : compMaxPart c = M := by
    rw [compMaxPart_eq_iff (c.blocks_pos hM_mem), hb]
    refine ⟨List.mem_append_right _ List.mem_cons_self, fun y hy ↦ ?_⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact (hi_lt y hy).le
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact (List.sortedGE_cons.mp hr_sort).1 y hy
  have htw := takeWhile_lt_append_cons (rest := rest) hi_lt
  exact ⟨hu, hmax, by rw [splitLeft, hmax, hb, htw.1], by rw [hmax, hb, htw.2]⟩

private theorem unimodal_plateau_decomp {K : ℕ} (hK : 0 < K) {c : Composition K}
    (hu : IsUnimodalFin c.blocksFun) :
    c.blocks = splitLeft c ++ List.replicate (compMaxPartCount c) (compMaxPart c) ++
        splitRight (compMaxPartCount c) c ∧
      (splitLeft c).SortedLE ∧ (∀ x ∈ splitLeft c, x < compMaxPart c) ∧
      (splitRight (compMaxPartCount c) c).SortedGE ∧
      (∀ x ∈ splitRight (compMaxPartCount c) c, x < compMaxPart c) := by
  obtain ⟨t, ht⟩ := isUnimodalFin_iff.mp hu
  set M := compMaxPart c; set m := compMaxPartCount c
  have hbl : c.blocks.length = c.length := rfl
  have hget : ∀ i : Fin c.length, c.blocks[i.1]'(by omega) = c.blocksFun i := fun i ↦ by
    conv_lhs => simp only [← c.ofFn_blocksFun, List.getElem_ofFn]
  have hL_sort : (c.blocks.take t.1).SortedLE := by
    refine List.sortedLE_of_getElem_le_getElem_of_le fun i j hi hj hij ↦ ?_
    rw [List.length_take] at hi hj
    rw [List.getElem_take, List.getElem_take, hget ⟨i, by omega⟩, hget ⟨j, by omega⟩]
    exact (isModeOfFin_iff.mp ht).1 ⟨i, by omega⟩ ⟨j, by omega⟩ hij (Fin.mk_le_mk.mpr (by omega))
  have hR_sort : (c.blocks.drop t.1).SortedGE := by
    refine List.sortedGE_of_getElem_ge_getElem_of_le fun i j hi hj hji ↦ ?_
    rw [List.length_drop] at hi hj
    rw [List.getElem_drop, List.getElem_drop, hget ⟨t.1 + i, by omega⟩, hget ⟨t.1 + j, by omega⟩]
    exact (isModeOfFin_iff.mp ht).2 ⟨t.1 + j, by omega⟩ ⟨t.1 + i, by omega⟩
      (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))
  obtain ⟨init₀, hL_eq, hi_sort, hi_lt⟩ := sortedLE_split_lt_max (M := M) hL_sort
    (fun x hx ↦ mem_blocks_le_compMaxPart (List.mem_of_mem_take hx))
  obtain ⟨after₀, hR_eq, ha_sort, ha_lt⟩ := sortedGE_split_max (M := M) hR_sort
    (fun x hx ↦ mem_blocks_le_compMaxPart (List.mem_of_mem_drop hx))
  have hblocks : c.blocks =
      init₀ ++ List.replicate ((c.blocks.take t.1).count M + (c.blocks.drop t.1).count M) M ++
        after₀ := by
    conv_lhs => rw [← List.take_append_drop t.1 c.blocks, hL_eq, hR_eq]
    rw [List.replicate_add]; simp only [List.append_assoc]
  have hm_eq : m = (c.blocks.take t.1).count M + (c.blocks.drop t.1).count M :=
    compMaxPartCount_of_split rfl hblocks hi_lt ha_lt
  rw [← hm_eq] at hblocks
  have hm_pos : 1 ≤ m := compMaxPartCount_pos hK c
  let k := m - 1
  have hk : m = k + 1 := by omega
  have htw := takeWhile_lt_append_cons (rest := List.replicate k M ++ after₀) hi_lt
  have hblocks' : c.blocks = init₀ ++ M :: (List.replicate k M ++ after₀) := by
    rw [hblocks, hk, List.replicate_succ, List.append_assoc, List.cons_append]
  have hinit_eq : splitLeft c = init₀ := by rw [splitLeft, hblocks', htw.1]
  have hafter_eq : splitRight m c = after₀ := by
    rw [splitRight, hblocks', htw.2, hk, ← List.cons_append, ← List.replicate_succ,
      List.drop_left' (List.length_replicate (n := k + 1) (a := M))]
  rw [hinit_eq, hafter_eq]
  exact ⟨hblocks, hi_sort, hi_lt, ha_sort, ha_lt⟩

private theorem mult_plateau {m N : ℕ} (hm : 0 < m) (c : unimodalCompositionsMult m N) :
    c.1.blocks = splitLeft c.1 ++ List.replicate m (compMaxPart c.1) ++ splitRight m c.1 ∧
      (splitLeft c.1).SortedLE ∧ (∀ x ∈ splitLeft c.1, x < compMaxPart c.1) ∧
      (splitRight m c.1).SortedGE ∧ ∀ x ∈ splitRight m c.1, x < compMaxPart c.1 := by
  obtain ⟨hu, hcnt⟩ := mem_unimodalCompositionsMult_iff.mp c.2
  have hd := unimodal_plateau_decomp (by omega) hu; rwa [hcnt] at hd

private theorem pairEqLen_split {N a b : ℕ} (hab : a + b = N) (π₂ : a.Partition) (π₃ : b.Partition)
    (heq : π₂.parts.card = π₃.parts.card) :
    let c : Composition (N + 2) := ((conjugateAscComp (insertOne π₃)).append
      (conjugateDescComp (insertOne π₂))).cast (by omega)
    let M := π₂.parts.card + 1
    let init := (conjugateDescComp π₃).blocks.tail.reverse
    let after := (conjugateDescComp π₂).blocks.tail
    IsUnimodalFin c.blocksFun ∧ compMaxPart c = M ∧ compMaxPartCount c = 2 ∧
      splitLeft c = init ∧ splitRight 2 c = after := by
  intro c M init after
  have hl₃ : (conjugateAscComp (insertOne π₃)).blocks = init ++ [M] := by
    rw [conjugateAscComp_blocks, blocks_conjugateDescComp_insertOne, List.reverse_cons]
    dsimp [init, M]; rw [heq]
  have hl₂ : (conjugateDescComp (insertOne π₂)).blocks = M :: after :=
    blocks_conjugateDescComp_insertOne π₂
  have hc : c.blocks = init ++ M :: (M :: after) := by simp [c, hl₃, hl₂]
  have hi_sort : init.SortedLE :=
    (List.sortedLE_append.mp (hl₃ ▸ sortedLE_blocks_conjugateAscComp (insertOne π₃))).1
  have hr_sort : (M :: M :: after).SortedGE :=
    List.sortedGE_cons.mpr ⟨fun y hy ↦ by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact (mem_tail_conjugateDescComp_lt π₂ y hy).le,
      hl₂ ▸ sortedGE_blocks_conjugateDescComp (insertOne π₂)⟩
  have hi_lt : ∀ y ∈ init, y < M := fun y hy ↦ by
    dsimp [M]; rw [heq]; exact mem_tail_conjugateDescComp_lt π₃ y (List.mem_reverse.mp hy)
  obtain ⟨hu, hmax, hinit_eq, hdrop⟩ := unimodal_of_split_blocks hc hi_sort hr_sort hi_lt
  exact ⟨hu, hmax, compMaxPartCount_of_split hmax
    (by simpa [List.replicate, List.append_assoc] using hc) hi_lt
    (mem_tail_conjugateDescComp_lt π₂), hinit_eq, by rw [splitRight, hdrop]; rfl⟩

private def invRightPart (m : ℕ) (hm : 0 < m) {N : ℕ} (c : unimodalCompositionsMult m N) :
    ((compMaxPart c.1 :: splitRight m c.1).sum - 1).Partition :=
  eraseOneDesc (compMaxPart c.1) (splitRight m c.1) (pos_cons_splitRight m (by omega) c.1)
    (by have hd := mult_plateau hm c
        exact List.sortedGE_cons.mpr ⟨fun x hx ↦ (hd.2.2.2.2 x hx).le, hd.2.2.2.1⟩)
    (mult_plateau hm c).2.2.2.2

private def invLeftPart {m N : ℕ} (hm : 0 < m) (c : unimodalCompositionsMult m N) :
    ((compMaxPart c.1 :: (splitLeft c.1).reverse).sum - 1).Partition :=
  eraseOneDesc (compMaxPart c.1) (splitLeft c.1).reverse (pos_cons_splitLeft_rev (by omega) c.1)
    (by have hd := mult_plateau hm c
        exact List.sortedGE_cons.mpr ⟨fun x hx ↦ (hd.2.2.1 x (List.mem_reverse.mp hx)).le,
          List.sortedGE_reverse.mpr hd.2.1⟩)
    (fun x hx ↦ (mult_plateau hm c).2.2.1 x (List.mem_reverse.mp hx))

private theorem invRightPart_spec (m : ℕ) (hm : 0 < m) {N : ℕ}
    (c : unimodalCompositionsMult m N) :
    (invRightPart m hm c).parts.card + 1 = compMaxPart c.1 ∧
      (conjugateDescComp (insertOne (invRightPart m hm c))).blocks =
        compMaxPart c.1 :: splitRight m c.1 :=
  eraseOneDesc_spec

private theorem invLeftPart_spec {m N : ℕ} (hm : 0 < m) (c : unimodalCompositionsMult m N) :
    (invLeftPart hm c).parts.card + 1 = compMaxPart c.1 ∧
      (conjugateDescComp (insertOne (invLeftPart hm c))).blocks =
        compMaxPart c.1 :: (splitLeft c.1).reverse :=
  eraseOneDesc_spec

/-- Explicit bijection for $m = 2$: unrestricted partition pairs $(\pi_2, \pi_3)$ of total size
$N$ with $\ell(\pi_2) = \ell(\pi_3)$ correspond bijectively to $\mathcal{U}_2(N)$ via
$(\pi_2, \pi_3) \mapsto (\pi_3 \cup \{1\})^* \mathbin{+\!\!+} (\pi_2 \cup \{1\})'$. -/
def pairEqLenEquivUnimodalTwo (N : ℕ) :
    {x : PartitionPair N // x.2.1.parts.card = x.2.2.parts.card} ≃
      unimodalCompositionsMult 2 N where
  toFun x :=
    ⟨((conjugateAscComp (insertOne x.1.2.2)).append
        (conjugateDescComp (insertOne x.1.2.1))).cast (by have := x.1.1.2; omega), by
      have hs := pairEqLen_split x.1.1.2 x.1.2.1 x.1.2.2 x.2
      exact mem_unimodalCompositionsMult_iff.mpr ⟨hs.1, hs.2.2.1⟩⟩
  invFun c :=
    ⟨⟨⟨((compMaxPart c.1 :: splitRight 2 c.1).sum - 1,
        (compMaxPart c.1 :: (splitLeft c.1).reverse).sum - 1), by
        have hs := c.1.blocks_sum; rw [(mult_plateau (by omega) c).1] at hs
        have hM := compMaxPart_pos (by omega) c.1
        simp only [List.sum_append, List.sum_replicate, smul_eq_mul, List.sum_cons,
          List.sum_reverse] at hs ⊢
        omega⟩,
      (invRightPart 2 (by omega) c, invLeftPart (by omega) c)⟩,
     by
      dsimp
      have h₂ := (invRightPart_spec 2 (by omega) c).1
      have h₃ := (invLeftPart_spec (by omega) c).1
      omega⟩
  left_inv x := by
    rcases x with ⟨⟨⟨⟨a, b⟩, hab⟩, ⟨π₂, π₃⟩⟩, heq⟩
    dsimp at hab π₂ π₃ heq
    obtain ⟨_, hmax, _, hinit_eq, hafter_eq⟩ := pairEqLen_split hab π₂ π₃ heq
    set c : Composition (N + 2) := ((conjugateAscComp (insertOne π₃)).append
      (conjugateDescComp (insertOne π₂))).cast (by omega)
    have hr : compMaxPart c :: splitRight 2 c = (conjugateDescComp (insertOne π₂)).blocks := by
      rw [hmax, hafter_eq, blocks_conjugateDescComp_insertOne]
    have hl : compMaxPart c :: (splitLeft c).reverse =
        (conjugateDescComp (insertOne π₃)).blocks := by
      rw [hmax, hinit_eq, List.reverse_reverse, heq, blocks_conjugateDescComp_insertOne]
    ext1; refine partitionPair_ext ?_ ?_ ?_ ?_
    · change (compMaxPart c :: splitRight 2 c).sum - 1 = a
      rw [hr, (conjugateDescComp (insertOne π₂)).blocks_sum]; omega
    · change (compMaxPart c :: (splitLeft c).reverse).sum - 1 = b
      rw [hl, (conjugateDescComp (insertOne π₃)).blocks_sum]; omega
    · change ((partitionOfDescList (compMaxPart c :: splitRight 2 c) _).parts).erase 1 = π₂.parts
      rw [parts_partitionOfDescList_eq hr]; exact Multiset.erase_cons_head 1 π₂.parts
    · change ((partitionOfDescList (compMaxPart c :: (splitLeft c).reverse) _).parts).erase 1 =
        π₃.parts
      rw [parts_partitionOfDescList_eq hl]; exact Multiset.erase_cons_head 1 π₃.parts
  right_inv c := by
    ext1; ext1
    change (conjugateAscComp (insertOne (invLeftPart (by omega) c))).blocks ++
      (conjugateDescComp (insertOne (invRightPart 2 (by omega) c))).blocks = c.1.blocks
    rw [conjugateAscComp_blocks, (invLeftPart_spec (by omega) c).2,
      (invRightPart_spec 2 (by omega) c).2, List.reverse_cons, List.reverse_reverse]
    simpa [List.replicate, List.append_assoc] using (mult_plateau (by omega) c).1.symm

private theorem splitRight_zero_props {N : ℕ} (c : unimodalCompositionsZero N) :
    0 < N ∧ (splitLeft c.1).SortedLE ∧ (∀ x ∈ splitLeft c.1, x < compMaxPart c.1) ∧
      (splitRight 0 c.1).SortedGE ∧
      (partitionOfDescList (splitRight 0 c.1) (pos_splitRight 0 c.1)).parts.card =
        compMaxPart c.1 := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact absurd c.2 (by simp)
    · exact hN
  obtain ⟨hblocks, hi_sort, hi_lt, ha_sort, ha_lt⟩ :=
    unimodal_plateau_decomp hN (mem_unimodalCompositionsZero_iff.mp c.2)
  set M := compMaxPart c.1; set m := compMaxPartCount c.1
  have hm_pos : 1 ≤ m := compMaxPartCount_pos hN c.1
  let k := m - 1; have hk : m = k + 1 := by omega
  have htw := takeWhile_lt_append_cons (rest := List.replicate k M ++ splitRight m c.1) hi_lt
  have hl₂_eq : splitRight 0 c.1 = M :: (List.replicate k M ++ splitRight m c.1) := by
    have hb' : c.1.blocks = splitLeft c.1 ++ M :: (List.replicate k M ++ splitRight m c.1) := by
      simpa [hk, List.replicate_succ, List.append_assoc] using hblocks
    rw [splitRight, List.drop_zero, hb', htw.2]
  have hl₂_sort : (splitRight 0 c.1).SortedGE := by
    have hrep : (List.replicate m M ++ splitRight m c.1).SortedGE :=
      List.sortedGE_append.mpr ⟨((List.pairwise_replicate (R := (· ≥ ·))).mpr
        (Or.inr le_rfl)).sortedGE, ha_sort, fun a ha b hb ↦ by
          rw [List.eq_of_mem_replicate ha]; exact (ha_lt b hb).le⟩
    simpa [hl₂_eq, hk, List.replicate_succ] using hrep
  have hbl := (blocks_partitionOfDescList (hpos := pos_splitRight 0 c.1) hl₂_sort).trans hl₂_eq
  exact ⟨hN, hi_sort, hi_lt, hl₂_sort, card_parts_eq_of_blocks_cons hbl⟩

private theorem pairGtLen_split {N a b : ℕ} (hab : a + b = N) (π₂ : a.Partition) (π₃ : b.Partition)
    (hlt : π₃.parts.card < π₂.parts.card) :
    let c : Composition N := ((conjugateAscComp π₃).append (conjugateDescComp π₂)).cast (by omega)
    IsUnimodalFin c.blocksFun ∧ splitLeft c = (conjugateAscComp π₃).blocks ∧
      splitRight 0 c = (conjugateDescComp π₂).blocks := by
  intro c
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [Nat.Partition.partition_zero_parts π₂] at hlt; simp at hlt
    · exact ha
  have hne₂ : (conjugateDescComp π₂).blocks ≠ [] :=
    mt (conjugateDescComp π₂).blocks_eq_nil.mp ha_pos.ne'
  obtain ⟨M, tl₂, hcons₂⟩ := List.exists_cons_of_ne_nil hne₂
  have hM_eq : π₂.parts.card = M := card_parts_eq_of_blocks_cons hcons₂
  have hc : c.blocks = (conjugateAscComp π₃).blocks ++ M :: tl₂ := by simp [c, hcons₂]
  obtain ⟨hu, _, hl₃_eq, hdrop⟩ := unimodal_of_split_blocks hc
    (sortedLE_blocks_conjugateAscComp π₃) (hcons₂ ▸ sortedGE_blocks_conjugateDescComp π₂)
    (fun y hy ↦ (mem_blocks_conjugateAscComp_le π₃ hy).trans_lt (hM_eq ▸ hlt))
  exact ⟨hu, hl₃_eq, by rw [splitRight, List.drop_zero, hdrop, hcons₂]⟩

/-- Explicit bijection for $m = 0$: unrestricted partition pairs $(\pi_2, \pi_3)$ of total size
$N$ with $\ell(\pi_2) > \ell(\pi_3)$ correspond bijectively to $\mathcal{U}_0(N)$ via
$(\pi_2, \pi_3) \mapsto \pi_3^* \mathbin{+\!\!+} \pi_2'$. -/
def pairGtLenEquivUnimodalZero (N : ℕ) :
    {x : PartitionPair N // x.2.2.parts.card < x.2.1.parts.card} ≃
      unimodalCompositionsZero N where
  toFun x :=
    ⟨((conjugateAscComp x.1.2.2).append (conjugateDescComp x.1.2.1)).cast
        (by have := x.1.1.2; omega),
      mem_unimodalCompositionsZero_iff.mpr (pairGtLen_split x.1.1.2 x.1.2.1 x.1.2.2 x.2).1⟩
  invFun c :=
    ⟨⟨⟨((splitRight 0 c.1).sum, (splitLeft c.1).sum), by
        have hs := c.1.blocks_sum
        have htw := List.takeWhile_append_dropWhile (p := fun y ↦ decide (y < compMaxPart c.1))
          (l := c.1.blocks)
        rw [← htw, List.sum_append] at hs
        change (splitLeft c.1).sum + (splitRight 0 c.1).sum = N at hs; omega⟩,
      (partitionOfDescList (splitRight 0 c.1) (pos_splitRight 0 c.1),
       partitionOfAscList (splitLeft c.1) (pos_splitLeft c.1))⟩,
     by
      dsimp
      obtain ⟨hN, hi_sort, hi_lt, _, hcard₂⟩ := splitRight_zero_props c
      rw [hcard₂]
      exact card_partitionOfAscList_lt (pos_splitLeft c.1) hi_sort hi_lt (compMaxPart_pos hN c.1)⟩
  left_inv x := by
    rcases x with ⟨⟨⟨⟨a, b⟩, hab⟩, ⟨π₂, π₃⟩⟩, hlt⟩
    dsimp at hab π₂ π₃ hlt
    obtain ⟨_, hl₃_eq, hl₂_eq⟩ := pairGtLen_split hab π₂ π₃ hlt
    set c : Composition N := ((conjugateAscComp π₃).append (conjugateDescComp π₂)).cast (by omega)
    ext1; refine partitionPair_ext ?_ ?_ ?_ ?_
    · change (splitRight 0 c).sum = a; rw [hl₂_eq, (conjugateDescComp π₂).blocks_sum]
    · change (splitLeft c).sum = b; rw [hl₃_eq, (conjugateAscComp π₃).blocks_sum]
    · exact parts_partitionOfDescList_eq hl₂_eq (pos_splitRight 0 c)
    · exact parts_partitionOfAscList_eq hl₃_eq (pos_splitLeft c)
  right_inv c := by
    ext1; ext1
    obtain ⟨_, hi_sort, _, hl₂_sort, _⟩ := splitRight_zero_props c
    change (conjugateAscComp (partitionOfAscList (splitLeft c.1) (pos_splitLeft c.1))).blocks ++
      (conjugateDescComp (partitionOfDescList (splitRight 0 c.1) (pos_splitRight 0 c.1))).blocks =
      c.1.blocks
    rw [blocks_partitionOfAscList hi_sort, blocks_partitionOfDescList hl₂_sort,
      splitLeft, splitRight, List.drop_zero]
    exact List.takeWhile_append_dropWhile

private theorem pairGeLen_split {N a b : ℕ} (hab : a + b = N) (π₂ : a.Partition) (π₃ : b.Partition)
    (hle : π₃.parts.card ≤ π₂.parts.card) :
    let c : Composition (N + 1) := ((conjugateAscComp π₃).append
      (conjugateDescComp (insertOne π₂))).cast (by omega)
    IsUnimodalFin c.blocksFun ∧ compMaxPart c = π₂.parts.card + 1 ∧ compMaxPartCount c = 1 ∧
      splitLeft c = (conjugateAscComp π₃).blocks ∧
      splitRight 1 c = (conjugateDescComp π₂).blocks.tail := by
  intro c
  set M := π₂.parts.card + 1
  have hl₂ : (conjugateDescComp (insertOne π₂)).blocks = M :: (conjugateDescComp π₂).blocks.tail :=
    blocks_conjugateDescComp_insertOne π₂
  have hc : c.blocks = (conjugateAscComp π₃).blocks ++ M :: (conjugateDescComp π₂).blocks.tail :=
    by simp [c, hl₂]
  have hl₃_lt : ∀ y ∈ (conjugateAscComp π₃).blocks, y < M := fun y hy ↦
    Nat.lt_succ_of_le ((mem_blocks_conjugateAscComp_le π₃ hy).trans hle)
  obtain ⟨hu, hmax, hl₃_eq, hdrop⟩ := unimodal_of_split_blocks hc
    (sortedLE_blocks_conjugateAscComp π₃)
    (hl₂ ▸ sortedGE_blocks_conjugateDescComp (insertOne π₂)) hl₃_lt
  exact ⟨hu, hmax, compMaxPartCount_of_split hmax
    (by simpa [List.replicate, List.append_assoc] using hc) hl₃_lt
    (mem_tail_conjugateDescComp_lt π₂), hl₃_eq, by rw [splitRight, hdrop]; rfl⟩

/-- Explicit bijection for $m = 1$: unrestricted partition pairs $(\pi_2, \pi_3)$ of total size
$N$ with $\ell(\pi_2) \ge \ell(\pi_3)$ correspond bijectively to $\mathcal{U}_1(N)$ via
$(\pi_2, \pi_3) \mapsto \pi_3^* \mathbin{+\!\!+} (\pi_2 \cup \{1\})'$. -/
def pairGeLenEquivUnimodalOne (N : ℕ) :
    {x : PartitionPair N // x.2.2.parts.card ≤ x.2.1.parts.card} ≃
      unimodalCompositionsMult 1 N where
  toFun x :=
    ⟨((conjugateAscComp x.1.2.2).append
        (conjugateDescComp (insertOne x.1.2.1))).cast (by have := x.1.1.2; omega), by
      have hs := pairGeLen_split x.1.1.2 x.1.2.1 x.1.2.2 x.2
      exact mem_unimodalCompositionsMult_iff.mpr ⟨hs.1, hs.2.2.1⟩⟩
  invFun c :=
    ⟨⟨⟨((compMaxPart c.1 :: splitRight 1 c.1).sum - 1, (splitLeft c.1).sum), by
        have hs := c.1.blocks_sum; rw [(mult_plateau (by omega) c).1] at hs
        have hM := compMaxPart_pos (by omega) c.1
        simp only [List.sum_append, List.replicate, List.sum_cons, List.sum_nil, add_zero] at hs ⊢
        omega⟩,
      (invRightPart 1 (by omega) c, partitionOfAscList (splitLeft c.1) (pos_splitLeft c.1))⟩,
     by
      dsimp
      have hd := mult_plateau (by omega) c
      have h₂ := (invRightPart_spec 1 (by omega) c).1
      have h₃ := card_partitionOfAscList_lt (pos_splitLeft c.1) hd.2.1 hd.2.2.1
        (compMaxPart_pos (by omega) c.1)
      omega⟩
  left_inv x := by
    rcases x with ⟨⟨⟨⟨a, b⟩, hab⟩, ⟨π₂, π₃⟩⟩, hle⟩
    dsimp at hab π₂ π₃ hle
    obtain ⟨_, hmax, _, hl₃_eq, hafter_eq⟩ := pairGeLen_split hab π₂ π₃ hle
    set c : Composition (N + 1) := ((conjugateAscComp π₃).append
      (conjugateDescComp (insertOne π₂))).cast (by omega)
    have hr : compMaxPart c :: splitRight 1 c = (conjugateDescComp (insertOne π₂)).blocks := by
      rw [hmax, hafter_eq, blocks_conjugateDescComp_insertOne]
    ext1; refine partitionPair_ext ?_ ?_ ?_ ?_
    · change (compMaxPart c :: splitRight 1 c).sum - 1 = a
      rw [hr, (conjugateDescComp (insertOne π₂)).blocks_sum]; omega
    · change (splitLeft c).sum = b; rw [hl₃_eq, (conjugateAscComp π₃).blocks_sum]
    · change ((partitionOfDescList (compMaxPart c :: splitRight 1 c) _).parts).erase 1 = π₂.parts
      rw [parts_partitionOfDescList_eq hr]; exact Multiset.erase_cons_head 1 π₂.parts
    · exact parts_partitionOfAscList_eq hl₃_eq (pos_splitLeft c)
  right_inv c := by
    ext1; ext1
    have hd := mult_plateau (by omega) c
    change (conjugateAscComp (partitionOfAscList (splitLeft c.1) (pos_splitLeft c.1))).blocks ++
      (conjugateDescComp (insertOne (invRightPart 1 (by omega) c))).blocks = c.1.blocks
    rw [blocks_partitionOfAscList hd.2.1, (invRightPart_spec 1 (by omega) c).2]
    simpa [List.append_assoc] using hd.1.symm

/-! ### Cardinality corollaries (`main.tex` lines 505, 509, 511) -/

/-- The number of unrestricted partition pairs $(\pi_2, \pi_3)$ of total size $N$ with
$\ell(\pi_2) = \ell(\pi_3)$ equals $u_2(N)$. -/
theorem card_pairEqLen_eq_unimodalCount_two (N : ℕ) :
    #(Finset.univ.filter fun x : PartitionPair N ↦ x.2.1.parts.card = x.2.2.parts.card) =
      unimodalCount 2 N := by
  rw [unimodalCount_succ_left, ← Fintype.card_subtype, ← Fintype.card_coe]
  exact Fintype.card_congr (pairEqLenEquivUnimodalTwo N)

/-- The number of unrestricted partition pairs $(\pi_2, \pi_3)$ of total size $N$ with
$\ell(\pi_2) > \ell(\pi_3)$ equals $u_0(N)$. -/
theorem card_pairGtLen_eq_unimodalCount_zero (N : ℕ) :
    #(Finset.univ.filter fun x : PartitionPair N ↦ x.2.2.parts.card < x.2.1.parts.card) =
      unimodalCount 0 N := by
  rw [unimodalCount_zero_left, ← Fintype.card_subtype, ← Fintype.card_coe]
  exact Fintype.card_congr (pairGtLenEquivUnimodalZero N)

/-- The number of unrestricted partition pairs $(\pi_2, \pi_3)$ of total size $N$ with
$\ell(\pi_2) \ge \ell(\pi_3)$ equals $u_1(N)$. -/
theorem card_pairGeLen_eq_unimodalCount_one (N : ℕ) :
    #(Finset.univ.filter fun x : PartitionPair N ↦ x.2.2.parts.card ≤ x.2.1.parts.card) =
      unimodalCount 1 N := by
  rw [unimodalCount_succ_left, ← Fintype.card_subtype, ← Fintype.card_coe]
  exact Fintype.card_congr (pairGeLenEquivUnimodalOne N)

end Papers.arxiv_2203_02061
