module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Baker, Bhumika Mittal, Haran Mouli,
   Eric Tang, "On the existence of balanced generalized de Bruijn sequences", arXiv:2201.11863,
   https://arxiv.org/abs/2201.11863, DOI: https://doi.org/10.1016/j.disc.2023.113487. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11863.BalancedCircuits

import Papers.arxiv_2201_11863.Motivation

/-!
# Main Characterization Theorems for Balanced and Almost-Balanced Generalized de Bruijn Sequences

This module proves the main characterization theorems and supporting corollaries for balanced and
almost-balanced binary generalized de Bruijn sequences from
`template.tex` (`arXiv:2201.11863v1`, Sections 1–2):

1. **Classical de Bruijn sequences ( preliminaries)**:
   `Cycle.IsClassicalDeBruijnSeq.isBalancedSeq` shows that every classical binary de Bruijn
   sequence of order `m ≥ 1` (parameters `(2 ^ m, m, 1)`) is automatically balanced, while
   `exists_classicalDeBruijn_zero_not_isBalancedSeq` documents the boundary `m = 0` (`↑[0]` is
   classical of order `0` yet unbalanced).
2. **Pigeonhole necessary condition**: `Cycle.IsGenDeBruijnSeq.length_le_mul_two_pow` and
   `Cycle.IsGenDeBruijnSeq.div_two_pow_le` prove that any generalized binary de Bruijn sequence
   with parameters `(n, l, k)` satisfies `n ≤ k * 2 ^ l` (equivalently `(n : ℚ) / 2 ^ l ≤ k`).
3. **Unconditional splicing and alternating construction**: `cyclicVertexList_append` splits the
   cyclic windows of `w ++ w'` cleanly even when `w.length < l`; together with balanced
   `(2 ^ l, l, 1)` sequences rotated to align at `w.cyclicFactor 0 l` and alternating binary words
   for `l = 1`, this supplies the induction step `(n, l, k) → (n + 2 ^ l, l, k + 1)`.
4. **Main characterization theorems**:
   * `exists_almostBalancedGenDeBruijnSeq_iff` and `exists_almostBalancedGenDeBruijnSeq_iff_nat`:
     for positive integers `n, l, k`, an almost-balanced generalized binary de Bruijn sequence with
     parameters `(n, l, k)` exists iff `(n : ℚ) / 2 ^ l ≤ k` (iff `n ≤ k * 2 ^ l`).
   * `exists_balancedGenDeBruijnSeq_iff` and `exists_balancedGenDeBruijnSeq_iff_nat`:
     for positive integers `n, l, k`, a balanced generalized binary de Bruijn sequence with
     parameters `(n, l, k)` exists iff `Even n ∧ (n : ℚ) / 2 ^ l ≤ k`
     (iff `Even n ∧ n ≤ k * 2 ^ l`).
5. **Intended-domain joint non-vacuity and sharpness**:
   `exists_balancedGenDeBruijnSeq_intended_witness` verifies joint satisfiability on the paper's
   concrete `(52, 5, 2)` sequence `motivationCycle`, wraparound `(2, 4, 1)` (`n < l`), odd
   almost-balanced non-balanced `(3, 2, 1)`, mixed-induction `(9, 3, 2)`, and Pigeonhole sharpness
   at `(6, 2, 1)`.

## Main declarations

* `Cycle.IsClassicalDeBruijnSeq.isBalancedSeq`
* `exists_classicalDeBruijn_zero_not_isBalancedSeq`
* `Cycle.IsGenDeBruijnSeq.length_le_mul_two_pow`
* `Cycle.IsGenDeBruijnSeq.div_two_pow_le`
* `exists_almostBalancedGenDeBruijnSeq_iff_nat`
* `exists_almostBalancedGenDeBruijnSeq_iff`
* `exists_balancedGenDeBruijnSeq_iff_nat`
* `exists_balancedGenDeBruijnSeq_iff`
* `exists_balancedGenDeBruijnSeq_intended_witness`

## Source correspondence

Corresponds to `template.tex` (`arXiv:2201.11863v1`,
Sections 1–2):

* Order-`m` classical remark (line 110): `Cycle.IsClassicalDeBruijnSeq.isBalancedSeq`,
  `exists_classicalDeBruijn_zero_not_isBalancedSeq`.
* Theorem  (lines 116–118, proved lines 223–231):
  `exists_balancedGenDeBruijnSeq_iff`, `exists_balancedGenDeBruijnSeq_iff_nat`.
* Theorem  (lines 233–240):
  `exists_almostBalancedGenDeBruijnSeq_iff`, `exists_almostBalancedGenDeBruijnSeq_iff_nat`.
* Cross-section `(52, 5, 2)` domain witness (Section 3, line 260):
  `exists_balancedGenDeBruijnSeq_intended_witness`.

## Formalization Notes

In `template.tex` (`arXiv:2201.11863v1`, line 110), automatic
balance of a classical de Bruijn sequence of order `m` implicitly requires `1 ≤ m` (consistent
with the enumeration formula on line 101 and Theorem hypotheses on lines 117 and 239): at `m = 0`,
`↑[(0 : Fin 2)]` is a classical de Bruijn sequence of order `0` (`(2 ^ 0, 0, 1)`) yet is not
balanced (`exists_classicalDeBruijn_zero_not_isBalancedSeq`). See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2201_11863

/-! ### Classical binary de Bruijn sequences are balanced (`1 ≤ m`) -/

section ClassicalDeBruijnBalanced

private theorem toMultiset_cyclicWordToVertices (m : ℕ) (c : Cycle (Fin 2)) :
    (c.cyclicWordToVertices m).toMultiset = c.cyclicSubwords m := by
  induction c using Quotient.inductionOn' with
  | _ w =>
    rw [Cycle.mk''_eq_coe, Cycle.cyclicWordToVertices_coe, Cycle.cyclicSubwords_coe,
      Cycle.coe_toMultiset]

private theorem toMultiset_map_cycle {α β : Type*} (c : Cycle α) (f : α → β) :
    (c.map f).toMultiset = c.toMultiset.map f := by
  induction c using Quotient.inductionOn' with
  | _ w => rfl

/-- Every classical binary de Bruijn sequence of order `m ≥ 1` (`IsClassicalDeBruijnSeq m`)
is balanced. -/
theorem Cycle.IsClassicalDeBruijnSeq.isBalancedSeq {m : ℕ} (hm : 1 ≤ m)
    {s : Cycle (Fin 2)} (hs : Cycle.IsClassicalDeBruijnSeq m s) : Cycle.IsBalancedSeq s := by
  have hs_cnt := (Cycle.isClassicalDeBruijnSeq_iff.mp hs).2
  have hflip_sub : (Cycle.bitFlip s).cyclicSubwords m = s.cyclicSubwords m := by
    refine Multiset.ext.mpr fun w ↦ ?_
    conv_lhs => rw [← deBruijnBitFlipEquiv_self m w, Cycle.count_cyclicSubwords_bitFlip]
    rw [hs_cnt (deBruijnBitFlipEquiv m w), hs_cnt w]
  let hd : DeBruijnVertex (Fin 2) m → Fin 2 := fun v ↦ v.val[0]'(by rw [v.length_val]; exact hm)
  have hmap_self : s.toMultiset = (s.cyclicSubwords m).map hd := by
    calc
      s.toMultiset = ((s.cyclicWordToVertices m).map hd).toMultiset := by
        rw [Cycle.map_head_cyclicWordToVertices hm s]
      _ = (s.cyclicWordToVertices m).toMultiset.map hd := toMultiset_map_cycle _ hd
      _ = (s.cyclicSubwords m).map hd := by rw [toMultiset_cyclicWordToVertices]
  have hmap_flip :
      (Cycle.bitFlip s).toMultiset = ((Cycle.bitFlip s).cyclicSubwords m).map hd := by
    calc
      (Cycle.bitFlip s).toMultiset =
          (((Cycle.bitFlip s).cyclicWordToVertices m).map hd).toMultiset := by
        rw [Cycle.map_head_cyclicWordToVertices hm (Cycle.bitFlip s)]
      _ = ((Cycle.bitFlip s).cyclicWordToVertices m).toMultiset.map hd :=
        toMultiset_map_cycle _ hd
      _ = ((Cycle.bitFlip s).cyclicSubwords m).map hd := by rw [toMultiset_cyclicWordToVertices]
  have htm : (Cycle.bitFlip s).toMultiset = s.toMultiset := by
    rw [hmap_flip, hflip_sub, ← hmap_self]
  rw [Cycle.isBalancedSeq_iff, ← Cycle.zeroCount_bitFlip, Cycle.zeroCount_def, Cycle.zeroCount_def,
    htm]

/-- At `m = 0`, `↑[(0 : Fin 2)]` satisfies `IsClassicalDeBruijnSeq 0` yet is not balanced,
showing that `1 ≤ m` is sharp for automatic balance. -/
theorem exists_classicalDeBruijn_zero_not_isBalancedSeq :
    Cycle.IsClassicalDeBruijnSeq 0 (↑[(0 : Fin 2)] : Cycle (Fin 2)) ∧
      ¬ Cycle.IsBalancedSeq (↑[(0 : Fin 2)] : Cycle (Fin 2)) := by
  let s : Cycle (Fin 2) := ↑[(0 : Fin 2)]
  have hcl : Cycle.IsClassicalDeBruijnSeq 0 s := by
    refine (Cycle.isClassicalDeBruijnSeq_iff).mpr ⟨rfl, fun w ↦ ?_⟩
    have hw : w = DeBruijnVertex.mk [] rfl :=
      DeBruijnVertex.ext (List.eq_nil_of_length_eq_zero w.length_val)
    subst hw
    have hsub : s.cyclicSubwords 0 =
        (↑([DeBruijnVertex.mk ([] : List (Fin 2)) rfl] : List (DeBruijnVertex (Fin 2) 0)) :
          Multiset (DeBruijnVertex (Fin 2) 0)) := by
      rw [Cycle.cyclicSubwords_coe, List.cyclicVertexList_def]
      simp [List.cyclicFactor_def]
    rw [hsub, Multiset.coe_count, List.count_cons, List.count_nil]
    simp
  have hnb : ¬ Cycle.IsBalancedSeq s := by
    rw [Cycle.isBalancedSeq_iff, Cycle.zeroCount_coe, Cycle.oneCount_coe]
    decide
  exact ⟨hcl, hnb⟩

end ClassicalDeBruijnBalanced

/-! ### Pigeonhole necessary conditions -/

section NecessaryConditions

/-- Pigeonhole Principle: any generalized binary de Bruijn sequence with parameters `(n, l, k)`
satisfies `n ≤ k * 2 ^ l`. -/
theorem Cycle.IsGenDeBruijnSeq.length_le_mul_two_pow {n l k : ℕ} {s : Cycle (Fin 2)}
    (hs : Cycle.IsGenDeBruijnSeq n l k s) : n ≤ k * 2 ^ l := by
  rcases (Cycle.isGenDeBruijnSeq_iff.mp hs) with ⟨hlen, hcnt⟩
  calc
    n = s.length := hlen.symm
    _ = (s.cyclicSubwords l).card := (Cycle.card_cyclicSubwords l s).symm
    _ = ∑ w : DeBruijnVertex (Fin 2) l, (s.cyclicSubwords l).count w :=
      (Multiset.sum_count_eq_card (fun a _ ↦ Finset.mem_univ a)).symm
    _ ≤ ∑ _w : DeBruijnVertex (Fin 2) l, k := Finset.sum_le_sum fun w _ ↦ hcnt w
    _ = k * 2 ^ l := by
      rw [Finset.sum_const, Finset.card_univ, DeBruijnVertex.card, Fintype.card_fin, smul_eq_mul,
        mul_comm]

/-- Rational-division form of the Pigeonhole necessary condition: any generalized binary de Bruijn
sequence with parameters `(n, l, k)` satisfies `(n : ℚ) / (2 : ℚ) ^ l ≤ k`. -/
theorem Cycle.IsGenDeBruijnSeq.div_two_pow_le {n l k : ℕ} {s : Cycle (Fin 2)}
    (hs : Cycle.IsGenDeBruijnSeq n l k s) : (n : ℚ) / (2 : ℚ) ^ l ≤ k := by
  have hpos : (0 : ℚ) < (2 : ℚ) ^ l := by positivity
  rw [div_le_iff₀ hpos]
  exact_mod_cast Cycle.IsGenDeBruijnSeq.length_le_mul_two_pow hs

end NecessaryConditions

/-! ### Length-`1` construction and unconditional cyclic splicing -/

section Constructions

private def altList (n : ℕ) : List (Fin 2) :=
  (List.range n).map fun i ↦ ⟨i % 2, Nat.mod_lt i (by decide)⟩

private theorem length_altList (n : ℕ) : (altList n).length = n := by
  simp [altList]

private theorem count_altList (n : ℕ) :
    (altList n).count 0 = (n + 1) / 2 ∧ (altList n).count 1 = n / 2 := by
  induction n with
  | zero => simp [altList]
  | succ m ih =>
    have hsplit : altList (m + 1) =
        altList m ++ [(⟨m % 2, Nat.mod_lt m (by decide)⟩ : Fin 2)] := by
      simp [altList, List.range_succ]
    rw [hsplit, List.count_append, List.count_append]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have h0 : ([⟨m % 2, Nat.mod_lt m (by decide)⟩] : List (Fin 2)).count 0 = 1 := by
        simp [hm]
      have h1 : ([⟨m % 2, Nat.mod_lt m (by decide)⟩] : List (Fin 2)).count 1 = 0 := by
        simp [hm]
      rw [h0, h1, ih.1, ih.2]
      constructor <;> omega
    · have h0 : ([⟨m % 2, Nat.mod_lt m (by decide)⟩] : List (Fin 2)).count 0 = 0 := by
        simp [hm]
      have h1 : ([⟨m % 2, Nat.mod_lt m (by decide)⟩] : List (Fin 2)).count 1 = 1 := by
        simp [hm]
      rw [h0, h1, ih.1, ih.2]
      constructor <;> omega

private theorem altList_spec {n k : ℕ} (hle : n ≤ k * 2 ^ 1) :
    let s : Cycle (Fin 2) := ↑(altList n)
    Cycle.IsAlmostBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq n 1 k s := by
  let s : Cycle (Fin 2) := ↑(altList n)
  have hcnt := count_altList n
  have halm : Cycle.IsAlmostBalancedSeq s := by
    rw [Cycle.isAlmostBalancedSeq_iff_le, Cycle.zeroCount_coe, Cycle.oneCount_coe, hcnt.1, hcnt.2]
    omega
  have hgen : Cycle.IsGenDeBruijnSeq n 1 k s := by
    rw [Cycle.isGenDeBruijnSeq_iff, Cycle.length_coe, length_altList]
    refine ⟨rfl, fun w ↦ ?_⟩
    let f : Fin 2 → DeBruijnVertex (Fin 2) 1 := fun a ↦ DeBruijnVertex.mk [a] rfl
    have hf : Function.Injective f := fun a b h ↦ by
      have hv := congrArg DeBruijnVertex.val h
      simpa [f] using hv
    have hw : w = f (w.val[0]'(by rw [w.length_val]; decide)) := by
      apply DeBruijnVertex.ext
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp w.length_val
      simp [f, hb]
    rw [Cycle.cyclicSubwords_one_map, hw, Multiset.count_map_eq_count' f _ hf]
    rcases Fin.exists_fin_two.mp ⟨w.val[0]'(by rw [w.length_val]; decide), rfl⟩ with hb | hb <;>
      rw [hb, Cycle.coe_toMultiset, Multiset.coe_count]
    · rw [hcnt.1]; omega
    · rw [hcnt.2]; omega
  exact ⟨halm, hgen⟩

private theorem getElem_cyclicWindow_take_eq {α : Type*} {w w' : List α} {l : ℕ}
    (hw : 0 < w.length) (hw' : l ≤ w'.length)
    (halign : w'.take l = w.cyclicFactor 0 l) (r : ℕ) (hr : r < l) :
    w'[r]'(lt_of_lt_of_le hr hw') = w[r % w.length]'(Nat.mod_lt r hw) := by
  have hget := congrArg (fun t : List α ↦ t[r]?) halign
  rw [List.getElem?_eq_getElem (by rw [List.length_take, Nat.min_eq_left hw']; exact hr),
    List.getElem?_eq_getElem (by rw [List.length_cyclicFactor w hw]; exact hr),
    Option.some_inj, List.getElem_take,
    List.getElem_cyclicFactor w hw 0 l r hr,
    Nat.zero_add] at hget
  exact hget

private theorem cyclicVertexList_append {α : Type*} {w w' : List α} {l : ℕ}
    (hw : 0 < w.length) (hw' : l ≤ w'.length) (hw'_pos : 0 < w'.length)
    (halign : w'.take l = w.cyclicFactor 0 l) :
    (w ++ w').cyclicVertexList l = w.cyclicVertexList l ++ w'.cyclicVertexList l := by
  have hww' : 0 < (w ++ w').length := by rw [List.length_append]; omega
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  rw [List.getElem_cyclicVertexList hww' l i h₁]
  by_cases hiN : i < w.length
  · rw [List.getElem_append_left (by rw [List.length_cyclicVertexList]; exact hiN),
      List.getElem_cyclicVertexList hw l i (by rw [List.length_cyclicVertexList]; exact hiN)]
    refine DeBruijnVertex.ext (List.ext_getElem
      (by simp only [DeBruijnVertex.val_mk, List.length_cyclicFactor _ hww',
        List.length_cyclicFactor _ hw]) fun j hj₁ hj₂ ↦ ?_)
    simp only [DeBruijnVertex.val_mk]
    have hj1' : j < ((w ++ w').cyclicFactor i l).length := by simpa using hj₁
    have hjl : j < l := by rwa [List.length_cyclicFactor _ hww'] at hj1'
    rw [List.getElem_cyclicFactor _ hww' i l j hjl, List.getElem_cyclicFactor _ hw i l j hjl]
    have hmod_tot : (i + j) % (w ++ w').length = i + j := by
      rw [List.length_append]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [hmod_tot]
    by_cases hij : i + j < w.length
    · rw [List.getElem_append_left hij]
      congr 1
      exact (Nat.mod_eq_of_lt hij).symm
    · let r := i + j - w.length
      have hrl : r < l := by omega
      have hrij : i + j = w.length + r := by omega
      rw [List.getElem_append_right (by omega), getElem_cyclicWindow_take_eq hw hw' halign r hrl]
      congr 1
      rw [hrij, Nat.add_mod_left]
  · let t := i - w.length
    have htM : t < w'.length := by
      rw [List.length_cyclicVertexList, List.length_append] at h₁
      omega
    have hit : i = w.length + t := by omega
    have hle_c : (w.cyclicVertexList l).length ≤ i := by
      rw [List.length_cyclicVertexList]
      omega
    rw [List.getElem_append_right hle_c]
    have hidx : i - (w.cyclicVertexList l).length = t := by
      rw [List.length_cyclicVertexList]
    have hsub : (w'.cyclicVertexList l)[i - (w.cyclicVertexList l).length]'(by
        simpa [List.length_cyclicVertexList] using htM) =
        (w'.cyclicVertexList l)[t]'(by rw [List.length_cyclicVertexList]; exact htM) := by
      congr 1
    rw [hsub,
      List.getElem_cyclicVertexList hw'_pos l t (by rw [List.length_cyclicVertexList]; exact htM)]
    refine DeBruijnVertex.ext (List.ext_getElem
      (by simp only [DeBruijnVertex.val_mk, List.length_cyclicFactor _ hww',
        List.length_cyclicFactor _ hw'_pos]) fun j hj₁ hj₂ ↦ ?_)
    simp only [DeBruijnVertex.val_mk]
    have hj1' : j < ((w ++ w').cyclicFactor i l).length := by simpa using hj₁
    have hjl : j < l := by rwa [List.length_cyclicFactor _ hww'] at hj1'
    rw [List.getElem_cyclicFactor _ hww' i l j hjl, List.getElem_cyclicFactor _ hw'_pos t l j hjl]
    by_cases htj : t + j < w'.length
    · have hmod_tot : (i + j) % (w ++ w').length = i + j := by
        rw [List.length_append]
        exact Nat.mod_eq_of_lt (by omega)
      have hmod_t : (t + j) % w'.length = t + j := Nat.mod_eq_of_lt htj
      simp only [hmod_tot, hmod_t]
      rw [List.getElem_append_right (by omega)]
      congr 1
      omega
    · let s := t + j - w'.length
      have hsl : s < l := by omega
      have hsM : s < w'.length := lt_of_lt_of_le hsl hw'
      have hmod_tot : (i + j) % (w ++ w').length = s := by
        rw [List.length_append, show i + j = (w.length + w'.length) + s by omega,
          Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      have hmod_t : (t + j) % w'.length = s := by
        rw [show t + j = w'.length + s by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt hsM
      simp only [hmod_tot, hmod_t]
      by_cases hsN : s < w.length
      · rw [List.getElem_append_left hsN, getElem_cyclicWindow_take_eq hw hw' halign s hsl]
        congr 1
        exact (Nat.mod_eq_of_lt hsN).symm
      · rw [List.getElem_append_right (by omega),
          getElem_cyclicWindow_take_eq hw hw' halign (s - w.length) (by omega),
          getElem_cyclicWindow_take_eq hw hw' halign s hsl]
        congr 1
        conv_rhs => rw [show s = w.length + (s - w.length) by omega, Nat.add_mod_left]

private theorem exists_almostBalanced_splice {l m k : ℕ} (hl : 2 ≤ l) (hm : 0 < m)
    {s : Cycle (Fin 2)} (hs_alm : Cycle.IsAlmostBalancedSeq s)
    (hs_gen : Cycle.IsGenDeBruijnSeq m l k s) :
    ∃ s' : Cycle (Fin 2),
      Cycle.IsAlmostBalancedSeq s' ∧ Cycle.IsGenDeBruijnSeq (m + 2 ^ l) l (k + 1) s' := by
  have h2pos : 0 < 2 ^ l := pow_pos (by decide) l
  obtain ⟨C, hC_bal, hC_len⟩ :=
    exists_balancedCircuit hl h2pos le_rfl (even_two.pow_of_ne_zero (by omega))
  let s₀ := (balancedCircuitEquivBalancedGenDeBruijnSeq hl h2pos) ⟨C, hC_bal, hC_len⟩
  have hs₀_bal : Cycle.IsBalancedSeq s₀.1 := s₀.2.1
  have hs₀_cl : Cycle.IsClassicalDeBruijnSeq l s₀.1 :=
    Cycle.isClassicalDeBruijnSeq_iff_count_le_one.mpr s₀.2.2
  have hs₀_cnt : ∀ v : DeBruijnVertex (Fin 2) l, (s₀.1.cyclicSubwords l).count v = 1 :=
    (Cycle.isClassicalDeBruijnSeq_iff.mp hs₀_cl).2
  obtain ⟨w, hw_coe⟩ := Quotient.exists_rep s
  change (w : Cycle (Fin 2)) = s at hw_coe
  obtain ⟨w₀, hw₀_coe⟩ := Quotient.exists_rep s₀.1
  change (w₀ : Cycle (Fin 2)) = s₀.1 at hw₀_coe
  have hw_len : w.length = m := by
    have := (Cycle.isGenDeBruijnSeq_iff.mp hs_gen).1
    rwa [← hw_coe, Cycle.length_coe] at this
  have hw_pos : 0 < w.length := hw_len ▸ hm
  have hw₀_len : w₀.length = 2 ^ l := by
    have := (Cycle.isClassicalDeBruijnSeq_iff.mp hs₀_cl).1
    rwa [← hw₀_coe, Cycle.length_coe] at this
  have hl_le : l ≤ 2 ^ l := (Nat.lt_pow_self (by decide : 1 < 2) (n := l)).le
  let target : DeBruijnVertex (Fin 2) l :=
    DeBruijnVertex.mk (w.cyclicFactor 0 l) (List.length_cyclicFactor w hw_pos 0 l)
  have hmem : target ∈ w₀.cyclicVertexList l := by
    have hpos : 0 < ((w₀.cyclicVertexList l : Multiset _)).count target := by
      rw [← Cycle.cyclicSubwords_coe, hw₀_coe, hs₀_cnt target]
      exact Nat.zero_lt_one
    exact Multiset.mem_coe.mp (Multiset.count_pos.mp hpos)
  obtain ⟨r, hr_len, hr_eq⟩ := List.getElem_of_mem hmem
  have hw₀_pos : 0 < w₀.length := hw₀_len ▸ h2pos
  rw [List.getElem_cyclicVertexList hw₀_pos l r hr_len] at hr_eq
  let w' := w₀.rotate r
  have hrot : (w₀ : Cycle (Fin 2)) = (w' : Cycle (Fin 2)) := Quotient.sound ⟨r, rfl⟩
  have hw'_coe : (w' : Cycle (Fin 2)) = s₀.1 := by rw [← hrot, hw₀_coe]
  have hw'_len : l ≤ w'.length := by simp [w', hw₀_len, hl_le]
  have hw'_pos : 0 < w'.length := lt_of_lt_of_le (by omega) hw'_len
  have halign : w'.take l = w.cyclicFactor 0 l := by
    have hwin : w'.take l = w'.cyclicFactor 0 l := by
      refine List.ext_getElem (by
        rw [List.length_take, Nat.min_eq_left hw'_len, List.length_cyclicFactor w' hw'_pos])
        fun j hj₁ _ ↦ ?_
      have hjl : j < l := by
        rw [List.length_take, Nat.min_eq_left hw'_len] at hj₁
        exact hj₁
      rw [List.getElem_take, List.getElem_cyclicFactor w' hw'_pos 0 l j hjl]
      congr 1
      rw [Nat.zero_add, Nat.mod_eq_of_lt (lt_of_lt_of_le hjl hw'_len)]
    rw [hwin]
    change (w₀.rotate r).cyclicFactor 0 l = w.cyclicFactor 0 l
    rw [List.cyclicFactor_rotate, Nat.zero_add]
    exact congrArg DeBruijnVertex.val hr_eq
  let s' : Cycle (Fin 2) := ↑(w ++ w')
  have hzero : Cycle.zeroCount s' = Cycle.zeroCount s + Cycle.zeroCount s₀.1 := by
    rw [← hw_coe, ← hw'_coe, Cycle.zeroCount_coe, Cycle.zeroCount_coe, Cycle.zeroCount_coe,
      List.count_append]
  have hone : Cycle.oneCount s' = Cycle.oneCount s + Cycle.oneCount s₀.1 := by
    rw [← hw_coe, ← hw'_coe, Cycle.oneCount_coe, Cycle.oneCount_coe, Cycle.oneCount_coe,
      List.count_append]
  have halm' : Cycle.IsAlmostBalancedSeq s' := by
    rw [Cycle.isAlmostBalancedSeq_iff_le] at hs_alm ⊢
    rw [hzero, hone]
    have hbal0 : Cycle.zeroCount s₀.1 = Cycle.oneCount s₀.1 := Cycle.isBalancedSeq_iff.mp hs₀_bal
    omega
  have hsub : s'.cyclicSubwords l = s.cyclicSubwords l + s₀.1.cyclicSubwords l := by
    rw [← hw_coe, ← hw'_coe]
    simp only [s', Cycle.cyclicSubwords_coe]
    rw [cyclicVertexList_append hw_pos hw'_len hw'_pos halign, Multiset.coe_add]
  have hgen' : Cycle.IsGenDeBruijnSeq (m + 2 ^ l) l (k + 1) s' := by
    rw [Cycle.isGenDeBruijnSeq_iff]
    refine ⟨?_, fun u ↦ ?_⟩
    · rw [Cycle.length_coe, List.length_append, hw_len, List.length_rotate, hw₀_len]
    · rw [hsub, Multiset.count_add, hs₀_cnt u]
      have hle := (Cycle.isGenDeBruijnSeq_iff.mp hs_gen).2 u
      omega
  exact ⟨s', halm', hgen'⟩

end Constructions

/-! ### Main characterization theorems -/

section MainTheorems

/-- A binary almost-balanced generalized de Bruijn sequence with parameters `(n, l, k)`
(`n, l, k > 0`) exists if and only if `n ≤ k * 2 ^ l`. -/
theorem exists_almostBalancedGenDeBruijnSeq_iff_nat {n l k : ℕ}
    (hn : 0 < n) (hl : 0 < l) (hk : 0 < k) :
    (∃ s : Cycle (Fin 2), Cycle.IsAlmostBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq n l k s) ↔
      n ≤ k * 2 ^ l := by
  refine ⟨fun ⟨_, _, hs⟩ ↦ Cycle.IsGenDeBruijnSeq.length_le_mul_two_pow hs, fun hlen ↦ ?_⟩
  rcases l with _ | _ | l'
  · exact False.elim (Nat.not_lt_zero 0 hl)
  · exact ⟨↑(altList n), altList_spec hlen⟩
  · let l := l' + 2
    have hl2 : 2 ≤ l := by omega
    change n ≤ k * 2 ^ l at hlen
    change ∃ s : Cycle (Fin 2), Cycle.IsAlmostBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq n l k s
    induction k, hk using Nat.le_induction generalizing n with
    | base =>
      have hlen1 : n ≤ 2 ^ l := by simpa using hlen
      obtain ⟨C, hC_alm, hC_len⟩ := exists_almostBalancedCircuit hl2 hn hlen1
      let s := (almostBalancedCircuitEquivAlmostBalancedGenDeBruijnSeq hl2 hn) ⟨C, hC_alm, hC_len⟩
      exact ⟨s.1, s.2.1, s.2.2⟩
    | succ k' hk' ih =>
      by_cases hle : n ≤ k' * 2 ^ l
      · obtain ⟨s, hs_alm, hs_gen⟩ := ih hn hle
        exact ⟨s, hs_alm, Cycle.IsGenDeBruijnSeq.mono (Nat.le_succ k') hs_gen⟩
      · have hk1 : 1 ≤ k' := hk'
        have h2le : 2 ^ l ≤ k' * 2 ^ l := Nat.le_mul_of_pos_left (2 ^ l) hk1
        let m := n - 2 ^ l
        have hm_pos : 0 < m := by omega
        have hm_le : m ≤ k' * 2 ^ l := by
          have : (k' + 1) * 2 ^ l = k' * 2 ^ l + 2 ^ l := Nat.succ_mul k' (2 ^ l)
          omega
        have hmn : m + 2 ^ l = n := by omega
        obtain ⟨s, hs_alm, hs_gen⟩ := ih hm_pos hm_le
        obtain ⟨s', hs'_alm, hs'_gen⟩ := exists_almostBalanced_splice hl2 hm_pos hs_alm hs_gen
        exact ⟨s', hs'_alm, hmn ▸ hs'_gen⟩

/-- A binary almost-balanced generalized de Bruijn sequence with parameters `(n, l, k)`
(`n, l, k > 0`) exists if and only if `(n : ℚ) / (2 : ℚ) ^ l ≤ k`. -/
theorem exists_almostBalancedGenDeBruijnSeq_iff {n l k : ℕ}
    (hn : 0 < n) (hl : 0 < l) (hk : 0 < k) :
    (∃ s : Cycle (Fin 2), Cycle.IsAlmostBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq n l k s) ↔
      (n : ℚ) / (2 : ℚ) ^ l ≤ k := by
  have hpos : (0 : ℚ) < (2 : ℚ) ^ l := by positivity
  rw [exists_almostBalancedGenDeBruijnSeq_iff_nat hn hl hk, div_le_iff₀ hpos]
  exact_mod_cast Iff.rfl

/-- A binary balanced generalized de Bruijn sequence with parameters `(n, l, k)` (`n, l, k > 0`)
exists if and only if `n` is even and `n ≤ k * 2 ^ l`. -/
theorem exists_balancedGenDeBruijnSeq_iff_nat {n l k : ℕ}
    (hn : 0 < n) (hl : 0 < l) (hk : 0 < k) :
    (∃ s : Cycle (Fin 2), Cycle.IsBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq n l k s) ↔
      Even n ∧ n ≤ k * 2 ^ l := by
  constructor
  · rintro ⟨s, hs_bal, hs_gen⟩
    have hlen : s.length = n := (Cycle.isGenDeBruijnSeq_iff.mp hs_gen).1
    exact ⟨hlen ▸ Cycle.IsBalancedSeq.even_length hs_bal,
      Cycle.IsGenDeBruijnSeq.length_le_mul_two_pow hs_gen⟩
  · rintro ⟨heven, hlen⟩
    obtain ⟨s, hs_alm, hs_gen⟩ :=
      (exists_almostBalancedGenDeBruijnSeq_iff_nat hn hl hk).mpr hlen
    have hslen : s.length = n := (Cycle.isGenDeBruijnSeq_iff.mp hs_gen).1
    exact ⟨s, Cycle.isBalancedSeq_of_almost_of_even hs_alm (hslen ▸ heven), hs_gen⟩

/-- A binary balanced generalized de Bruijn sequence with parameters `(n, l, k)` (`n, l, k > 0`)
exists if and only if `n` is even and `(n : ℚ) / (2 : ℚ) ^ l ≤ k`. -/
theorem exists_balancedGenDeBruijnSeq_iff {n l k : ℕ}
    (hn : 0 < n) (hl : 0 < l) (hk : 0 < k) :
    (∃ s : Cycle (Fin 2), Cycle.IsBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq n l k s) ↔
      Even n ∧ (n : ℚ) / (2 : ℚ) ^ l ≤ k := by
  have hpos : (0 : ℚ) < (2 : ℚ) ^ l := by positivity
  rw [exists_balancedGenDeBruijnSeq_iff_nat hn hl hk, div_le_iff₀ hpos]
  exact and_congr_right fun _ ↦ by exact_mod_cast Iff.rfl

end MainTheorems

/-! ### Joint intended-domain non-vacuity and sharpness witnesses -/

section Witnesses

/-- Intended-domain joint non-vacuity and sharpness witness:
1. Joint satisfaction of all theorem hypotheses `(52, 5, 2)` witnessed by `motivationCycle`
   (`0 < 52`, `0 < 5`, `0 < 2`, `Even 52`, `(52 : ℚ) / 2 ^ 5 ≤ 2`).
2. Wraparound `n < l` parameters `(2, 4, 1)` realized by `↑[(0 : Fin 2), 1]`.
3. Mixed-induction parameters `(9, 3, 2)` (`2 ^ 3 < 9`) admitting an almost-balanced sequence yet no
   balanced one (and separating `(3, 2, 1)` almost-balanced vs. balanced).
4. Sharpness of `n / 2 ^ l ≤ k` even when `Even n` holds: `(6, 2, 1)` admits neither a balanced
   nor an almost-balanced generalized de Bruijn sequence. -/
theorem exists_balancedGenDeBruijnSeq_intended_witness :
    (0 < 52 ∧ 0 < 5 ∧ 0 < 2 ∧ Even 52 ∧ (52 : ℚ) / (2 : ℚ) ^ 5 ≤ 2 ∧
      ∃ s : Cycle (Fin 2), Cycle.IsBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq 52 5 2 s) ∧
      (Cycle.IsBalancedSeq (↑[(0 : Fin 2), 1] : Cycle (Fin 2)) ∧
        Cycle.IsGenDeBruijnSeq 2 4 1 (↑[(0 : Fin 2), 1] : Cycle (Fin 2))) ∧
      (∃ s : Cycle (Fin 2), Cycle.IsAlmostBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq 9 3 2 s) ∧
      (¬ ∃ s : Cycle (Fin 2), Cycle.IsBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq 9 3 2 s) ∧
      (∃ s : Cycle (Fin 2), Cycle.IsAlmostBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq 3 2 1 s) ∧
      (¬ ∃ s : Cycle (Fin 2), Cycle.IsBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq 3 2 1 s) ∧
      (Even 6 ∧
        ¬ ∃ s : Cycle (Fin 2), Cycle.IsAlmostBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq 6 2 1 s) ∧
      (¬ ∃ s : Cycle (Fin 2), Cycle.IsBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq 6 2 1 s) := by
  have hm_hyp : 0 < 52 ∧ 0 < 5 ∧ 0 < 2 ∧ Even 52 ∧ (52 : ℚ) / (2 : ℚ) ^ 5 ≤ 2 :=
    ⟨by decide, by decide, by decide, ⟨26, rfl⟩, by norm_num⟩
  have h52 : ∃ s : Cycle (Fin 2), Cycle.IsBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq 52 5 2 s :=
    ⟨motivationCycle, motivationCycle_isBalancedSeq, motivationCycle_isGenDeBruijnSeq⟩
  have h241 : Cycle.IsBalancedSeq (↑[(0 : Fin 2), 1] : Cycle (Fin 2)) ∧
      Cycle.IsGenDeBruijnSeq 2 4 1 (↑[(0 : Fin 2), 1] : Cycle (Fin 2)) := by
    have hw := exists_fin_two_seq_witnesses
    exact ⟨hw.1, hw.2.2.1⟩
  have h932_alm :
      ∃ s : Cycle (Fin 2), Cycle.IsAlmostBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq 9 3 2 s :=
    (exists_almostBalancedGenDeBruijnSeq_iff (by decide : 0 < 9) (by decide : 0 < 3)
      (by decide : 0 < 2)).mpr (by norm_num)
  have h932_not :
      ¬ ∃ s : Cycle (Fin 2), Cycle.IsBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq 9 3 2 s := by
    rw [exists_balancedGenDeBruijnSeq_iff_nat (by decide : 0 < 9) (by decide : 0 < 3)
      (by decide : 0 < 2)]
    rintro ⟨⟨r, hr⟩, -⟩
    omega
  have h321_alm :
      ∃ s : Cycle (Fin 2), Cycle.IsAlmostBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq 3 2 1 s :=
    ⟨↑[(0 : Fin 2), 0, 1], exists_fin_two_seq_witnesses.2.2.2.1,
      exists_fin_two_seq_witnesses.2.2.2.2.2⟩
  have h321_not :
      ¬ ∃ s : Cycle (Fin 2), Cycle.IsBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq 3 2 1 s := by
    rw [exists_balancedGenDeBruijnSeq_iff_nat (by decide : 0 < 3) (by decide : 0 < 2)
      (by decide : 0 < 1)]
    rintro ⟨⟨r, hr⟩, -⟩
    omega
  have h621_not_alm :
      ¬ ∃ s : Cycle (Fin 2), Cycle.IsAlmostBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq 6 2 1 s := by
    rw [exists_almostBalancedGenDeBruijnSeq_iff_nat (by decide : 0 < 6) (by decide : 0 < 2)
      (by decide : 0 < 1)]
    decide
  have h621_not_bal :
      ¬ ∃ s : Cycle (Fin 2), Cycle.IsBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq 6 2 1 s :=
    fun ⟨s, hs_bal, hs_gen⟩ ↦
      h621_not_alm ⟨s, Cycle.IsBalancedSeq.isAlmostBalancedSeq hs_bal, hs_gen⟩
  exact ⟨⟨hm_hyp.1, hm_hyp.2.1, hm_hyp.2.2.1, hm_hyp.2.2.2.1, hm_hyp.2.2.2.2, h52⟩,
    h241, h932_alm, h932_not, h321_alm, h321_not, ⟨⟨3, rfl⟩, h621_not_alm⟩, h621_not_bal⟩

end Witnesses

end Papers.arxiv_2201_11863
