module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Taylor Jones, "Box-counting
   dimension and differentiability of box-like statistically self-affine functions",
   arXiv:2208.00035v1, https://arxiv.org/abs/2208.00035v1, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126909. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00035.Symbolic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite Stopping Cuts, Scale Stopping Sets, and Interval Overlap Bounds

This module formalizes finite stopping cuts on the $m$-ary symbolic tree, the scale stopping sets
$Q_n$ associated to a partition of $[0, 1]$, their level-$n$ sub-stopping sets $Q_n(w)$ and suffix
cuts, the ancestor and longest-common-prefix pair decompositions $W(w)$ and $U(\gamma)$, and the
cardinality and horizontal interval-overlap bounds used in box-counting dimension estimates for
statistically self-affine functions.

## Main declarations

* `Papers.«arxiv-2208.00035».IsStoppingCut`: predicate stating that every infinite word
  $\omega : \mathbb{N} \to \mathrm{Fin}\, m$ has a unique prefix in a finite word set $Q$.
* `Papers.«arxiv-2208.00035».sum_prod_of_isStoppingCut`,
  `Papers.«arxiv-2208.00035».sum_fin_prod_of_isStoppingCut`: probability-product sum
  identity $\sum_{w \in Q} \prod_{i=1}^{|w|} p_{w_i} = 1$ over any finite stopping cut.
* `Papers.«arxiv-2208.00035».suffixCut`: suffix set $\{w.\mathrm{drop}\,|u| : w \in Q,\,
  u \prec w\}$ under an ancestor prefix $u$, which forms a stopping cut whenever $u$ has a
  descendant in $Q$.
* `Papers.«arxiv-2208.00035».UnitPartition.scaleMaxDepth`,
  `Papers.«arxiv-2208.00035».UnitPartition.scaleStoppingSet`: the scale stopping set $Q_n$
  satisfying $\delta^{n+1} < l_w \le \delta^n$ for $\delta = \min_i l_i$.
* `Papers.«arxiv-2208.00035».UnitPartition.subStoppingSet`,
  `Papers.«arxiv-2208.00035».UnitPartition.ancestorSet`,
  `Papers.«arxiv-2208.00035».UnitPartition.lcpPairs`: sub-stopping sets $Q_n(w)$, ancestor
  sets $W(w)$, and longest-common-prefix pair sets $U(\gamma)$ partitioning off-diagonal pairs in
  $Q_n(w) \times Q_n(w)$.
* `Papers.«arxiv-2208.00035».UnitPartition.card_scaleStoppingSet_le`,
  `Papers.«arxiv-2208.00035».UnitPartition.card_scaleStoppingSet_inter_Icc_le`: cardinality
  bound $\# Q_n \le \delta^{-(n+1)}$ and horizontal interval-overlap bound $\le \delta^{-1} + 2$.

## Source correspondence

* `random-self-affine-functions.tex`:
  - `\label{sec:box-dimension}` (scale stopping set $Q_n$ and bounds
    $\delta^{n+1} < l_\omega \le \delta^n$, $|\omega| \ge n$): `UnitPartition.scaleStoppingSet`,
    `UnitPartition.isStoppingCut_scaleStoppingSet`,
    `UnitPartition.le_length_of_mem_scaleStoppingSet`,
    `UnitPartition.pow_succ_minLen_lt_wordLen`, `UnitPartition.wordLen_le_pow_minLen`.
  - `\label{key identity}` and `\label{key id equation}` (product sum identity over finite stopping
    cuts): `IsStoppingCut`, `sum_prod_of_isStoppingCut`, `sum_fin_prod_of_isStoppingCut`.
  - `\label{key id 2}` (sub-stopping sets $Q_n(\omega)$ and suffix stopping cuts):
    `UnitPartition.subStoppingSet`, `suffixCut`, `isStoppingCut_suffixCut`,
    `UnitPartition.scaleStoppingSet_eq_biUnion`.
  - `\label{estimation}` (ancestor set $W(\omega)$ and LCP pair decomposition $U(\gamma)$):
    `UnitPartition.ancestorSet`, `UnitPartition.lcpPairs`,
    `UnitPartition.filter_ne_product_subStoppingSet_eq_biUnion`.
  - `\label{counting of boxes}` (cardinality bound $\# Q_n \le \delta^{-(n+1)}$ and horizontal
    box-overlap bound): `UnitPartition.card_scaleStoppingSet_le`,
    `UnitPartition.card_scaleStoppingSet_inter_Icc_le`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2208_00035

/-! ### Private word-extension and product helpers -/

private def prependWord {m : ℕ} (u : List (Fin m)) (η : ℕ → Fin m) (k : ℕ) : Fin m :=
  if hk : k < u.length then u[k] else η (k - u.length)

private lemma infPrefix_prependWord_of_le {m : ℕ} (u : List (Fin m)) (η : ℕ → Fin m) {k : ℕ}
    (hk : k ≤ u.length) :
    infPrefix (prependWord u η) k = u.take k := by
  refine List.ext_getElem (by simp [Nat.min_eq_left hk]) fun i hi1 _ ↦ ?_
  rw [getElem_infPrefix, List.getElem_take]
  have hiu : i < u.length := lt_of_lt_of_le (by simpa using hi1) hk
  simp [prependWord, hiu]

private lemma infPrefix_prependWord_length {m : ℕ} (u : List (Fin m)) (η : ℕ → Fin m) :
    infPrefix (prependWord u η) u.length = u := by
  simpa using infPrefix_prependWord_of_le u η le_rfl

private lemma infPrefix_prependWord_of_isPrefix {m : ℕ} {w u : List (Fin m)} (h : w <+: u)
    (η : ℕ → Fin m) :
    infPrefix (prependWord u η) w.length = w := by
  rw [infPrefix_prependWord_of_le u η h.length_le]
  rcases h with ⟨t, rfl⟩
  exact List.take_left

private lemma infPrefix_prependWord_of_ge {m : ℕ} (u : List (Fin m)) (η : ℕ → Fin m) {k : ℕ}
    (hk : u.length ≤ k) :
    infPrefix (prependWord u η) k = u ++ infPrefix η (k - u.length) := by
  refine List.ext_getElem (by simp; omega) fun i hi1 _ ↦ ?_
  rw [getElem_infPrefix]
  by_cases hiu : i < u.length
  · rw [List.getElem_append_left hiu]
    simp [prependWord, hiu]
  · have hle : u.length ≤ i := not_lt.mp hiu
    rw [List.getElem_append_right hle, getElem_infPrefix]
    simp [prependWord, hiu]

private lemma infPrefix_prependWord_add {m : ℕ} (u : List (Fin m)) (η : ℕ → Fin m) (j : ℕ) :
    infPrefix (prependWord u η) (u.length + j) = u ++ infPrefix η j := by
  simpa using infPrefix_prependWord_of_ge u η (Nat.le_add_right u.length j)

private lemma list_map_prod_eq_fin_prod {α β : Type*} [CommMonoid β] (p : α → β) (w : List α) :
    (w.map p).prod = ∏ k : Fin w.length, p w[k.1] := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp only [List.length_cons]
    rw [Fin.prod_univ_succ]
    simp

/-! ### Finite stopping cuts and product-sum identity -/

/-- A finite set $Q$ of words over $\mathrm{Fin}\, m$ is a stopping cut if every infinite word
$\omega : \mathbb{N} \to \mathrm{Fin}\, m$ has a unique prefix length $k \in \mathbb{N}$ such that
$\omega|_k \in Q$. -/
def IsStoppingCut (m : ℕ) (Q : Finset (List (Fin m))) : Prop :=
  ∀ ω : ℕ → Fin m, ∃! k : ℕ, infPrefix ω k ∈ Q

theorem isStoppingCut_def (m : ℕ) (Q : Finset (List (Fin m))) :
    IsStoppingCut m Q = ∀ ω : ℕ → Fin m, ∃! k : ℕ, infPrefix ω k ∈ Q := rfl

@[simp, grind =]
theorem isStoppingCut_iff {m : ℕ} {Q : Finset (List (Fin m))} :
    IsStoppingCut m Q ↔ ∀ ω : ℕ → Fin m, ∃! k : ℕ, infPrefix ω k ∈ Q := Iff.rfl

/-- The singleton `{[]}` consisting of the empty word is a stopping cut. -/
theorem isStoppingCut_singleton_nil (m : ℕ) : IsStoppingCut m {[]} := fun ω ↦
  ⟨0, by simp, fun _ hk ↦ by simpa using congrArg List.length (Finset.mem_singleton.mp hk)⟩

/-- For every $n \in \mathbb{N}$, the uniform-depth set $\mathcal{I}_n$ (`wordsOfLength m n`) is a
stopping cut. -/
theorem isStoppingCut_wordsOfLength (m n : ℕ) : IsStoppingCut m (wordsOfLength m n) := fun _ ↦
  ⟨n, by simp, fun _ hk ↦ by simpa using hk⟩

/-- Every stopping cut over a nonempty alphabet ($m > 0$) is nonempty. -/
theorem IsStoppingCut.nonempty {m : ℕ} (hm : 0 < m) {Q : Finset (List (Fin m))}
    (hQ : IsStoppingCut m Q) : Q.Nonempty :=
  let ⟨k, hk, _⟩ := hQ fun _ ↦ ⟨0, hm⟩; ⟨infPrefix (fun _ ↦ ⟨0, hm⟩) k, hk⟩

/-- Antichain (prefix-free) property of stopping cuts: if $u, v \in Q$ and $u$ is a prefix of $v$,
then $u = v$. -/
theorem IsStoppingCut.eq_of_isPrefix {m : ℕ} (hm : 0 < m) {Q : Finset (List (Fin m))}
    (hQ : IsStoppingCut m Q) {u v : List (Fin m)} (hu : u ∈ Q) (hv : v ∈ Q) (hpre : u <+: v) :
    u = v := by
  let ω : ℕ → Fin m := prependWord v fun _ ↦ ⟨0, hm⟩
  have hu_mem : infPrefix ω u.length ∈ Q := by rwa [infPrefix_prependWord_of_isPrefix hpre]
  have hv_mem : infPrefix ω v.length ∈ Q := by rwa [infPrefix_prependWord_length]
  by_contra hne
  exact not_isPrefix_of_length_eq_of_ne ((hQ ω).unique hu_mem hv_mem) hne hpre

/-- Distinct elements of a stopping cut over a nonempty alphabet cannot be prefixes of one
another. -/
theorem IsStoppingCut.not_isPrefix_of_ne {m : ℕ} (hm : 0 < m) {Q : Finset (List (Fin m))}
    (hQ : IsStoppingCut m Q) {u v : List (Fin m)} (hu : u ∈ Q) (hv : v ∈ Q) (hne : u ≠ v) :
    ¬ u <+: v :=
  fun hpre ↦ hne (hQ.eq_of_isPrefix hm hu hv hpre)

/-- A stopping cut over a nonempty alphabet whose maximum word length is $0$ equals `{[]}`. -/
theorem IsStoppingCut.eq_singleton_nil_of_sup_length_eq_zero {m : ℕ} (hm : 0 < m)
    {Q : Finset (List (Fin m))} (hQ : IsStoppingCut m Q) (hsup : Q.sup List.length = 0) :
    Q = {[]} := by
  ext w
  simp only [Finset.mem_singleton]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · have hle : w.length ≤ Q.sup List.length := Finset.le_sup (f := List.length) hw
    exact List.eq_nil_of_length_eq_zero (by omega)
  · rintro rfl
    obtain ⟨k, hk, _⟩ := hQ fun _ ↦ ⟨0, hm⟩
    have hle : (infPrefix (fun _ ↦ ⟨0, hm⟩) k).length ≤ Q.sup List.length :=
      Finset.le_sup (f := List.length) hk
    rw [length_infPrefix, hsup] at hle
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hle
    simpa [hk0] using hk

/-- Sibling completeness at maximum depth: if $u \mathbin{+\!+} [i] \in Q$ attains the maximum word
length in a stopping cut $Q$, then $u \mathbin{+\!+} [j] \in Q$ for every $j \in \mathrm{Fin}\, m$.
-/
theorem IsStoppingCut.append_singleton_mem_of_max_length {m : ℕ} {Q : Finset (List (Fin m))}
    (hQ : IsStoppingCut m Q) {u : List (Fin m)} {i : Fin m} (hui : u ++ [i] ∈ Q)
    (hmax : (u ++ [i]).length = Q.sup List.length) (j : Fin m) :
    u ++ [j] ∈ Q := by
  have hm : 0 < m := i.pos
  let ω : ℕ → Fin m := prependWord (u ++ [j]) fun _ ↦ i
  obtain ⟨k, hk, _⟩ := hQ ω
  have hk_le : k ≤ u.length + 1 := by
    have h1 : (infPrefix ω k).length ≤ Q.sup List.length := Finset.le_sup (f := List.length) hk
    rw [length_infPrefix, ← hmax, List.length_append, List.length_singleton] at h1
    exact h1
  have hk_gt : ¬ k ≤ u.length := fun hle ↦ by
    have hpref_ω : infPrefix ω k = u.take k := by
      rw [infPrefix_prependWord_of_le (u ++ [j]) _ (by simp; omega),
        List.take_append_of_le_length hle]
    have heq := hQ.eq_of_isPrefix hm hk hui (hpref_ω ▸ (List.take_prefix k u).trans ⟨[i], rfl⟩)
    have hlen := congrArg List.length heq
    simp only [length_infPrefix, List.length_append, List.length_singleton] at hlen
    omega
  have hk_eq : k = (u ++ [j]).length := by simp; omega
  rwa [hk_eq, infPrefix_prependWord_length] at hk

/-- Product-sum identity over a finite stopping cut: if $\sum_{i=0}^{m-1} p_i = 1$ with $m > 0$,
then $\sum_{w \in Q} \prod_{k=0}^{|w|-1} p_{w_k} = 1$ for every stopping cut $Q$. -/
theorem sum_prod_of_isStoppingCut {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∑ i : Fin m, p i = 1) {Q : Finset (List (Fin m))} (hQ : IsStoppingCut m Q) :
    ∑ w ∈ Q, (w.map p).prod = 1 := by
  suffices h : ∀ (N : ℕ) (S : Finset (List (Fin m))),
      IsStoppingCut m S → S.sup List.length ≤ N → ∑ w ∈ S, (w.map p).prod = 1 from
    h (Q.sup List.length) Q hQ le_rfl
  intro N
  induction N with
  | zero =>
    intro S hS hsup
    rw [hS.eq_singleton_nil_of_sup_length_eq_zero hm (Nat.eq_zero_of_le_zero hsup)]
    simp
  | succ N ih =>
    intro S hS hsup
    by_cases hleN : S.sup List.length ≤ N
    · exact ih S hS hleN
    have hsup_eq : S.sup List.length = N + 1 := by omega
    let Smax : Finset (List (Fin m)) := S.filter fun w ↦ w.length = N + 1
    let Srest : Finset (List (Fin m)) := S.filter fun w ↦ ¬ w.length = N + 1
    let S' : Finset (List (Fin m)) := Smax.image List.dropLast
    let S'' : Finset (List (Fin m)) := Srest ∪ S'
    have hS'_spec : ∀ u ∈ S', u.length = N ∧ ∀ j : Fin m, u ++ [j] ∈ Smax := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      obtain ⟨hwS, hwlen⟩ := Finset.mem_filter.mp hw
      have hne : w ≠ [] := by intro h; simp [h] at hwlen
      have hw_eq : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
      exact ⟨by simp [hwlen], fun j ↦ Finset.mem_filter.mpr ⟨hS.append_singleton_mem_of_max_length
        (hw_eq ▸ hwS) (by rw [hw_eq, hwlen, hsup_eq]) j, by simp [hwlen]⟩⟩
    have hSmax_eq : Smax = S'.biUnion fun u ↦ Finset.univ.image fun j : Fin m ↦ u ++ [j] := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun hw ↦ ?_, fun ⟨u, hu, j, heq⟩ ↦ heq ▸ (hS'_spec u hu).2 j⟩
      have hwlen : w.length = N + 1 := (Finset.mem_filter.mp hw).2
      have hne : w ≠ [] := by intro h; simp [h] at hwlen
      exact ⟨w.dropLast, Finset.mem_image_of_mem _ hw, w.getLast hne,
        List.dropLast_append_getLast hne⟩
    have hsum_Smax : ∑ w ∈ Smax, (w.map p).prod = ∑ u ∈ S', (u.map p).prod := by
      rw [hSmax_eq, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_image fun _ _ _ _ h ↦ by simpa using h]
        simp_rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
          ← Finset.mul_sum, hp, mul_one]
      · intro u₁ _ u₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image, Finset.mem_univ,
          true_and]
        rintro _ ⟨j₁, rfl⟩ ⟨j₂, heq⟩
        exact hne (List.append_inj_left' heq.symm rfl)
    have hdisj : Disjoint Srest S' := Finset.disjoint_left.mpr fun u hu_rest hu' ↦ by
      have heq := hS.eq_of_isPrefix hm (Finset.mem_filter.mp hu_rest).1
        (Finset.mem_filter.mp ((hS'_spec u hu').2 ⟨0, hm⟩)).1 ⟨[⟨0, hm⟩], rfl⟩
      simpa using congrArg List.length heq
    have hsup_S'' : S''.sup List.length ≤ N := Finset.sup_le fun w hw ↦ by
      rcases Finset.mem_union.mp hw with hw_rest | hw'
      · obtain ⟨hwS, hwne⟩ := Finset.mem_filter.mp hw_rest
        have hwle : w.length ≤ N + 1 := hsup_eq ▸ Finset.le_sup (f := List.length) hwS
        omega
      · exact (hS'_spec w hw').1.le
    have hcut_S'' : IsStoppingCut m S'' := fun ω ↦ by
      obtain ⟨k, hk, hk_uniq⟩ := hS ω
      by_cases hkN : k = N + 1
      · subst hkN
        have hdrop : (infPrefix ω (N + 1)).dropLast = infPrefix ω N := by
          rw [infPrefix_succ, List.dropLast_concat]
        have hN_mem : infPrefix ω N ∈ S' := hdrop ▸ Finset.mem_image_of_mem List.dropLast
          (Finset.mem_filter.mpr ⟨hk, length_infPrefix ω (N + 1)⟩)
        refine ⟨N, Finset.mem_union_right _ hN_mem, fun k' hk' ↦ ?_⟩
        rcases Finset.mem_union.mp hk' with hk'_rest | hk'S'
        · obtain ⟨hk'S, hk'ne⟩ := Finset.mem_filter.mp hk'_rest
          rw [length_infPrefix] at hk'ne
          exact absurd (hk_uniq k' hk'S) hk'ne
        · simpa using (hS'_spec _ hk'S').1
      · refine ⟨k, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, by simpa using hkN⟩),
          fun k' hk' ↦ ?_⟩
        rcases Finset.mem_union.mp hk' with hk'_rest | hk'S'
        · exact hk_uniq k' (Finset.mem_filter.mp hk'_rest).1
        · have hk'len : k' = N := by simpa using (hS'_spec _ hk'S').1
          subst k'
          have hsucc_mem : infPrefix ω (N + 1) ∈ S := by
            rw [infPrefix_succ]
            exact (Finset.mem_filter.mp ((hS'_spec _ hk'S').2 (ω N))).1
          exact absurd (hk_uniq (N + 1) hsucc_mem).symm hkN
    calc ∑ w ∈ S, (w.map p).prod
        = ∑ w ∈ Smax, (w.map p).prod + ∑ w ∈ Srest, (w.map p).prod := by
          simpa [Smax, Srest, add_comm] using
            (Finset.sum_filter_add_sum_filter_not S (fun w : List (Fin m) ↦ w.length = N + 1)
              (fun w ↦ (w.map p).prod)).symm
      _ = ∑ w ∈ Srest, (w.map p).prod + ∑ u ∈ S', (u.map p).prod := by rw [hsum_Smax, add_comm]
      _ = ∑ w ∈ S'', (w.map p).prod := (Finset.sum_union hdisj).symm
      _ = 1 := ih S'' hcut_S'' hsup_S''

/-- Indexed-product companion to `sum_prod_of_isStoppingCut`: if $\sum_{i=0}^{m-1} p_i = 1$ with
$m > 0$, then $\sum_{w \in Q} \prod_{k \in \mathrm{Fin}\,|w|} p_{w_k} = 1$ for every stopping cut
$Q$. -/
theorem sum_fin_prod_of_isStoppingCut {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∑ i : Fin m, p i = 1) {Q : Finset (List (Fin m))} (hQ : IsStoppingCut m Q) :
    ∑ w ∈ Q, (∏ k : Fin w.length, p w[k.1]) = 1 := by
  simp_rw [← list_map_prod_eq_fin_prod]
  exact sum_prod_of_isStoppingCut hm hp hQ

/-! ### Suffix stopping cuts under an ancestor prefix -/

/-- The suffix set obtained from $Q$ under prefix $u$, formed by dropping the initial $|u|$ letters
from every word $w \in Q$ having $u$ as a prefix. -/
def suffixCut {m : ℕ} (Q : Finset (List (Fin m))) (u : List (Fin m)) : Finset (List (Fin m)) :=
  (Q.filter fun w ↦ u <+: w).image fun w ↦ w.drop u.length

theorem suffixCut_def {m : ℕ} (Q : Finset (List (Fin m))) (u : List (Fin m)) :
    suffixCut Q u = (Q.filter fun w ↦ u <+: w).image fun w ↦ w.drop u.length := rfl

@[simp, grind =]
theorem mem_suffixCut_iff {m : ℕ} {Q : Finset (List (Fin m))} {u v : List (Fin m)} :
    v ∈ suffixCut Q u ↔ u ++ v ∈ Q := by
  simp only [suffixCut, Finset.mem_image, Finset.mem_filter]
  refine ⟨?_, fun h ↦ ⟨u ++ v, ⟨h, ⟨v, rfl⟩⟩, List.drop_left⟩⟩
  rintro ⟨w, ⟨hwQ, ⟨t, rfl⟩⟩, rfl⟩
  simpa [List.drop_left] using hwQ

/-- For every suffix $v \in \mathrm{suffixCut}(Q, u)$, prepending $u$ recovers an element of $Q$. -/
theorem append_mem_of_mem_suffixCut {m : ℕ} {Q : Finset (List (Fin m))} {u v : List (Fin m)}
    (hv : v ∈ suffixCut Q u) : u ++ v ∈ Q :=
  mem_suffixCut_iff.mp hv

@[simp, grind =]
theorem suffixCut_nil {m : ℕ} (Q : Finset (List (Fin m))) : suffixCut Q [] = Q := by ext v; simp

/-- Dropping $|u|$ letters defines a bijection between $\{w \in Q \mid u \prec w\}$ and
`suffixCut Q u`. -/
theorem bijOn_drop_suffixCut {m : ℕ} (Q : Finset (List (Fin m))) (u : List (Fin m)) :
    BijOn (fun w : List (Fin m) ↦ w.drop u.length)
      (↑(Q.filter fun w ↦ u <+: w)) (↑(suffixCut Q u)) := by
  refine ⟨fun w hw ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hw)),
    fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun v hv ↦ ⟨u ++ v, Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨mem_suffixCut_iff.mp (Finset.mem_coe.mp hv), ⟨v, rfl⟩⟩),
      List.drop_left⟩⟩
  rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).2 with ⟨t₁, rfl⟩
  rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hw₂)).2 with ⟨t₂, rfl⟩
  simpa only [List.drop_left] using congrArg (u ++ ·) heq

/-- Reindexing a sum over $\{w \in Q \mid u \prec w\}$ via `suffixCut Q u`. -/
theorem sum_filter_isPrefix_eq_sum_suffixCut {m : ℕ} {β : Type*} [AddCommMonoid β]
    (Q : Finset (List (Fin m))) (u : List (Fin m)) (f : List (Fin m) → β) :
    ∑ w ∈ Q with u <+: w, f w = ∑ v ∈ suffixCut Q u, f (u ++ v) := by
  refine Finset.sum_bij (fun w _ ↦ w.drop u.length) (fun w hw ↦ Finset.mem_image_of_mem _ hw)
    (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
    (fun v hv ↦ ⟨u ++ v, Finset.mem_filter.mpr ⟨mem_suffixCut_iff.mp hv, ⟨v, rfl⟩⟩, List.drop_left⟩)
    (fun w hw ↦ by rcases (Finset.mem_filter.mp hw).2 with ⟨t, rfl⟩; simp)
  rcases (Finset.mem_filter.mp hw₁).2 with ⟨t₁, rfl⟩
  rcases (Finset.mem_filter.mp hw₂).2 with ⟨t₂, rfl⟩
  simpa only [List.drop_left] using congrArg (u ++ ·) heq

/-- Whenever $u$ is a prefix of at least one word in a stopping cut $Q$ over a nonempty alphabet,
`suffixCut Q u` is itself a stopping cut. -/
theorem isStoppingCut_suffixCut {m : ℕ} (hm : 0 < m) {Q : Finset (List (Fin m))}
    (hQ : IsStoppingCut m Q) {u : List (Fin m)} (hu : ∃ w₀ ∈ Q, u <+: w₀) :
    IsStoppingCut m (suffixCut Q u) := by
  rcases hu with ⟨w₀, hw₀Q, huw₀⟩
  intro η
  let ω : ℕ → Fin m := prependWord u η
  obtain ⟨K, hK, hK_uniq⟩ := hQ ω
  have hK_ge : u.length ≤ K := by
    by_contra! hlt
    have hpref_u : infPrefix ω K <+: u := by
      rw [infPrefix_prependWord_of_le u η hlt.le]
      exact List.take_prefix K u
    have heq := hQ.eq_of_isPrefix hm hK hw₀Q (hpref_u.trans huw₀)
    have hlen := congrArg List.length heq
    have hw₀_len : u.length ≤ w₀.length := huw₀.length_le
    rw [length_infPrefix] at hlen
    omega
  refine ⟨K - u.length, ?_, fun k hk ↦ ?_⟩
  · dsimp only
    rw [mem_suffixCut_iff, ← infPrefix_prependWord_of_ge u η hK_ge]
    exact hK
  · dsimp only at hk
    have hmem : infPrefix ω (u.length + k) ∈ Q := by
      rw [infPrefix_prependWord_add]
      exact mem_suffixCut_iff.mp hk
    have heq : u.length + k = K := hK_uniq (u.length + k) hmem
    omega

namespace UnitPartition

section StoppingCutIntervals

variable {m : ℕ} (P : UnitPartition m)

/-- Distinct words in a stopping cut have disjoint half-open basic intervals $[b_u, b_{u'})$ and
$[b_v, b_{v'})$. -/
theorem disjoint_wordIco_of_isStoppingCut {Q : Finset (List (Fin m))} (hQ : IsStoppingCut m Q)
    {u v : List (Fin m)} (hu : u ∈ Q) (hv : v ∈ Q) (hne : u ≠ v) :
    Disjoint (Ico (P.wordLeftPt u) (P.wordRightPt u))
      (Ico (P.wordLeftPt v) (P.wordRightPt v)) :=
  P.disjoint_wordIco_of_incomparable (hQ.not_isPrefix_of_ne P.pos hu hv hne)
    (hQ.not_isPrefix_of_ne P.pos hv hu hne.symm)

/-- Distinct words in a stopping cut have disjoint open basic intervals $(b_u, b_{u'})$ and
$(b_v, b_{v'})$. -/
theorem disjoint_wordIoo_of_isStoppingCut {Q : Finset (List (Fin m))} (hQ : IsStoppingCut m Q)
    {u v : List (Fin m)} (hu : u ∈ Q) (hv : v ∈ Q) (hne : u ≠ v) :
    Disjoint (Ioo (P.wordLeftPt u) (P.wordRightPt u))
      (Ioo (P.wordLeftPt v) (P.wordRightPt v)) :=
  (P.disjoint_wordIco_of_isStoppingCut hQ hu hv hne).mono Ioo_subset_Ico_self Ioo_subset_Ico_self

/-- For any stopping cut $Q$, the half-open basic intervals $[b_w, b_{w'})$ ($w \in Q$) partition
$[0, 1)$. -/
theorem biUnion_wordIco_of_isStoppingCut {Q : Finset (List (Fin m))} (hQ : IsStoppingCut m Q) :
    (⋃ w ∈ Q, Ico (P.wordLeftPt w) (P.wordRightPt w)) = Ico 0 1 := by
  ext x
  simp only [mem_iUnion, exists_prop]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨w, _, hxw⟩
    exact ⟨(P.wordLeftPt_nonneg w).trans hxw.1, hxw.2.trans_le (P.wordRightPt_le_one w)⟩
  · obtain ⟨k, hk, _⟩ := hQ (P.digitCode x)
    exact ⟨infPrefix (P.digitCode x) k, hk,
      (P.infPrefix_digitCode_eq_iff_of_length hx (length_infPrefix _ k)).mp rfl⟩

/-- For any stopping cut $Q$, the closed basic intervals $[b_w, b_{w'}]$ ($w \in Q$) cover
$[0, 1]$. -/
theorem biUnion_wordIcc_of_isStoppingCut {Q : Finset (List (Fin m))} (hQ : IsStoppingCut m Q) :
    (⋃ w ∈ Q, Icc (P.wordLeftPt w) (P.wordRightPt w)) = Icc 0 1 := by
  ext x
  simp only [mem_iUnion, exists_prop]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨w, _, hxw⟩
    exact ⟨(P.wordLeftPt_nonneg w).trans hxw.1, hxw.2.trans (P.wordRightPt_le_one w)⟩
  · obtain ⟨k, hk, _⟩ := hQ (P.digitCode x)
    exact ⟨infPrefix (P.digitCode x) k, hk, P.mem_wordIcc_infPrefix hx k⟩

/-- Over any stopping cut $Q$, the basic interval lengths sum to $1$: $\sum_{w \in Q} l_w = 1$. -/
theorem sum_wordLen_of_isStoppingCut {Q : Finset (List (Fin m))} (hQ : IsStoppingCut m Q) :
    ∑ w ∈ Q, P.wordLen w = 1 := by
  simp_rw [P.wordLen_def]
  exact sum_prod_of_isStoppingCut P.pos P.sum_len hQ

end StoppingCutIntervals

/-! ### Scale stopping set $Q_n$, sub-stopping sets $Q_n(w)$, and LCP decomposition -/

section ScaleStoppingSet

variable {m : ℕ}

/-- Because $\max_i l_i < 1$ and $\min_i l_i > 0$, some power $(\max_i l_i)^K$ lies below
$(\min_i l_i)^n$. -/
theorem exists_pow_maxLen_le_pow_minLen (P : UnitPartition m) (n : ℕ) :
    ∃ K : ℕ, P.maxLen ^ K ≤ P.minLen ^ n := by
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one P.maxLen_nonneg
    P.maxLen_lt_one).eventually (gt_mem_nhds (pow_pos P.minLen_pos n))).exists
  exact ⟨K, hK.le⟩

/-- Explicit upper bound on the length of any word whose proper prefixes all have basic interval
length strictly exceeding $(\min_i l_i)^n$, chosen as the least $K \in \mathbb{N}$ satisfying
$(\max_i l_i)^K \le (\min_i l_i)^n$. -/
noncomputable def scaleMaxDepth (P : UnitPartition m) (n : ℕ) : ℕ :=
  by classical exact Nat.find (P.exists_pow_maxLen_le_pow_minLen n)

/-- The scale stopping set $Q_n$ of finite words $w$ satisfying $l_w \le \delta^n$ while every
strict prefix satisfies $\delta^n < l_{w|_j}$, where $\delta = \min_i l_i$. -/
noncomputable def scaleStoppingSet (P : UnitPartition m) (n : ℕ) : Finset (List (Fin m)) :=
  ((Finset.range (P.scaleMaxDepth n + 1)).biUnion (wordsOfLength m)).filter
    fun w ↦ P.wordLen w ≤ P.minLen ^ n ∧ ∀ j < w.length, P.minLen ^ n < P.wordLen (w.take j)

/-- Sub-stopping set $Q_n(w) = \{\gamma \in Q_n \mid w \prec \gamma\}$ consisting of all words in
$Q_n$ extending the finite prefix $w$. -/
noncomputable def subStoppingSet (P : UnitPartition m) (n : ℕ) (w : List (Fin m)) :
    Finset (List (Fin m)) :=
  (P.scaleStoppingSet n).filter fun γ ↦ w <+: γ

/-- Ancestor set $W(w) = \{\gamma \mid |\gamma| \ge n \text{ and } \exists \gamma' \in Q_n(w),\,
\gamma \prec \gamma'\}$. -/
noncomputable def ancestorSet (P : UnitPartition m) (n : ℕ) (w : List (Fin m)) :
    Finset (List (Fin m)) :=
  (P.subStoppingSet n w).biUnion fun γ' ↦ (Finset.Icc n γ'.length).image fun k ↦ γ'.take k

/-- Set $U(\gamma)$ of distinct pairs $(\sigma, \tau) \in Q_n(w) \times Q_n(w)$ whose longest common
prefix $\sigma \wedge \tau$ equals $\gamma$. -/
noncomputable def lcpPairs (P : UnitPartition m) (n : ℕ) (w γ : List (Fin m)) :
    Finset (List (Fin m) × List (Fin m)) :=
  (P.subStoppingSet n w ×ˢ P.subStoppingSet n w).filter
    fun st ↦ st.1 ≠ st.2 ∧ longestCommonPrefix st.1 st.2 = γ

variable (P : UnitPartition m)

theorem scaleMaxDepth_def (n : ℕ) :
    P.scaleMaxDepth n = by classical exact Nat.find (P.exists_pow_maxLen_le_pow_minLen n) := rfl

/-- Defining decay estimate $(\max_i l_i)^{\mathrm{scaleMaxDepth}(n)} \le (\min_i l_i)^n$. -/
theorem pow_maxLen_scaleMaxDepth_le (n : ℕ) :
    P.maxLen ^ P.scaleMaxDepth n ≤ P.minLen ^ n := by
  classical
  exact Nat.find_spec (P.exists_pow_maxLen_le_pow_minLen n)

/-- Any finite word $w$ whose strict prefixes all satisfy $(\min_i l_i)^n < l_{w|_j}$ has length at
most `P.scaleMaxDepth n`. -/
theorem length_le_scaleMaxDepth {n : ℕ} {w : List (Fin m)}
    (hw : ∀ j < w.length, P.minLen ^ n < P.wordLen (w.take j)) :
    w.length ≤ P.scaleMaxDepth n := by
  by_contra! hlt
  have hj : P.minLen ^ n < P.wordLen (w.take (P.scaleMaxDepth n)) := hw _ hlt
  have hmax : P.wordLen (w.take (P.scaleMaxDepth n)) ≤ P.maxLen ^ P.scaleMaxDepth n := by
    simpa [List.length_take_of_le hlt.le] using
      P.wordLen_le_pow_maxLen (w.take (P.scaleMaxDepth n))
  linarith [P.pow_maxLen_scaleMaxDepth_le n]

theorem scaleStoppingSet_def (n : ℕ) :
    P.scaleStoppingSet n =
      ((Finset.range (P.scaleMaxDepth n + 1)).biUnion (wordsOfLength m)).filter
        fun w ↦ P.wordLen w ≤ P.minLen ^ n ∧
          ∀ j < w.length, P.minLen ^ n < P.wordLen (w.take j) := rfl

@[simp, grind =]
theorem mem_scaleStoppingSet_iff {n : ℕ} {w : List (Fin m)} :
    w ∈ P.scaleStoppingSet n ↔
      P.wordLen w ≤ P.minLen ^ n ∧ ∀ j < w.length, P.minLen ^ n < P.wordLen (w.take j) := by
  simp only [scaleStoppingSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    mem_wordsOfLength]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨w.length, ?_, rfl⟩, h⟩⟩
  exact Nat.lt_succ_of_le (P.length_le_scaleMaxDepth h.2)

@[simp, grind =]
theorem scaleStoppingSet_zero : P.scaleStoppingSet 0 = {[]} := by
  ext w
  simp only [mem_scaleStoppingSet_iff, pow_zero, Finset.mem_singleton]
  refine ⟨fun ⟨_, hpre⟩ ↦ ?_, fun h ↦ h ▸ by simp⟩
  by_contra hne
  simpa using hpre 0 (List.length_pos_of_ne_nil hne)

/-- For every scale $n \in \mathbb{N}$, $Q_n$ (`P.scaleStoppingSet n`) is a stopping cut. -/
theorem isStoppingCut_scaleStoppingSet (n : ℕ) : IsStoppingCut m (P.scaleStoppingSet n) := by
  classical
  intro ω
  have hne : ∃ k : ℕ, P.wordLen (infPrefix ω k) ≤ P.minLen ^ n := by
    refine ⟨P.scaleMaxDepth n, ?_⟩
    calc P.wordLen (infPrefix ω (P.scaleMaxDepth n))
        ≤ P.maxLen ^ (infPrefix ω (P.scaleMaxDepth n)).length := P.wordLen_le_pow_maxLen _
      _ = P.maxLen ^ P.scaleMaxDepth n := by rw [length_infPrefix]
      _ ≤ P.minLen ^ n := P.pow_maxLen_scaleMaxDepth_le n
  let k₀ : ℕ := Nat.find hne
  refine ⟨k₀, ?_, fun k hk ↦ ?_⟩
  · dsimp only
    rw [mem_scaleStoppingSet_iff]
    refine ⟨Nat.find_spec hne, fun j hj ↦ ?_⟩
    rw [length_infPrefix] at hj
    rw [take_infPrefix, Nat.min_eq_left hj.le]
    exact lt_of_not_ge (Nat.find_min hne hj)
  · dsimp only at hk
    rw [mem_scaleStoppingSet_iff] at hk
    have hk₀_le : k₀ ≤ k := Nat.find_min' hne hk.1
    by_contra hne_k
    have hlt : k₀ < k := lt_of_le_of_ne hk₀_le (Ne.symm hne_k)
    have hgt : P.minLen ^ n < P.wordLen (infPrefix ω k₀) := by
      have hj := hk.2 k₀ (by simpa using hlt)
      rwa [take_infPrefix, Nat.min_eq_left hlt.le] at hj
    linarith [Nat.find_spec hne]

/-- Every word in the scale stopping set $Q_n$ has length at least $n$. -/
theorem le_length_of_mem_scaleStoppingSet {n : ℕ} {w : List (Fin m)}
    (hw : w ∈ P.scaleStoppingSet n) : n ≤ w.length := by
  by_contra! hlt
  have hpow : P.minLen ^ n < P.minLen ^ w.length :=
    pow_lt_pow_right_of_lt_one₀ P.minLen_pos P.minLen_lt_one hlt
  linarith [P.pow_minLen_le_wordLen w, (P.mem_scaleStoppingSet_iff.mp hw).1]

/-- Every word in $Q_n$ has basic interval length at most $(\min_i l_i)^n$. -/
theorem wordLen_le_pow_minLen {n : ℕ} {w : List (Fin m)} (hw : w ∈ P.scaleStoppingSet n) :
    P.wordLen w ≤ P.minLen ^ n :=
  (P.mem_scaleStoppingSet_iff.mp hw).1

/-- Every word in $Q_n$ has basic interval length strictly exceeding $(\min_i l_i)^{n+1}$. -/
theorem pow_succ_minLen_lt_wordLen {n : ℕ} {w : List (Fin m)} (hw : w ∈ P.scaleStoppingSet n) :
    P.minLen ^ (n + 1) < P.wordLen w := by
  rcases w.eq_nil_or_concat with rfl | ⟨u, i, hconcat⟩
  · have hn0 : n = 0 := Nat.eq_zero_of_le_zero (P.le_length_of_mem_scaleStoppingSet hw)
    subst hn0
    simpa using P.minLen_lt_one
  · rw [List.concat_eq_append] at hconcat
    subst hconcat
    have hlt_u : P.minLen ^ n < P.wordLen u := by
      have hj := (P.mem_scaleStoppingSet_iff.mp hw).2 u.length (by simp)
      simpa using hj
    calc P.minLen ^ (n + 1)
        = P.minLen ^ n * P.minLen := pow_succ P.minLen n
      _ < P.wordLen u * P.minLen := mul_lt_mul_of_pos_right hlt_u P.minLen_pos
      _ ≤ P.wordLen u * P.len i :=
          mul_le_mul_of_nonneg_left (P.minLen_le_len i) (P.wordLen_nonneg u)
      _ = P.wordLen (u ++ [i]) := by simp [P.wordLen_singleton]

theorem subStoppingSet_def (n : ℕ) (w : List (Fin m)) :
    P.subStoppingSet n w = (P.scaleStoppingSet n).filter fun γ ↦ w <+: γ := rfl

@[simp, grind =]
theorem mem_subStoppingSet_iff {n : ℕ} {w γ : List (Fin m)} :
    γ ∈ P.subStoppingSet n w ↔ γ ∈ P.scaleStoppingSet n ∧ w <+: γ :=
  Finset.mem_filter

/-- For $w \in \mathcal{I}_n$, membership $\gamma \in Q_n(w)$ is equivalent to $\gamma \in Q_n$ and
$\gamma|_n = w$. -/
theorem mem_subStoppingSet_iff_take_eq {n : ℕ} {w γ : List (Fin m)}
    (hw : w ∈ wordsOfLength m n) :
    γ ∈ P.subStoppingSet n w ↔ γ ∈ P.scaleStoppingSet n ∧ γ.take n = w := by
  rw [mem_subStoppingSet_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ h ▸ List.take_prefix n γ⟩
  rintro ⟨t, rfl⟩
  have hlen : w.length = n := mem_wordsOfLength.mp hw
  subst hlen
  exact List.take_left

/-- Distinct prefixes $w_1, w_2 \in \mathcal{I}_n$ yield disjoint sub-stopping sets $Q_n(w_1)$ and
$Q_n(w_2)$. -/
theorem disjoint_subStoppingSet {n : ℕ} {w₁ w₂ : List (Fin m)}
    (hw₁ : w₁ ∈ wordsOfLength m n) (hw₂ : w₂ ∈ wordsOfLength m n) (hne : w₁ ≠ w₂) :
    Disjoint (P.subStoppingSet n w₁) (P.subStoppingSet n w₂) := by
  rw [Finset.disjoint_left]
  intro γ h₁ h₂
  have ht₁ := (P.mem_subStoppingSet_iff_take_eq hw₁).mp h₁
  have ht₂ := (P.mem_subStoppingSet_iff_take_eq hw₂).mp h₂
  exact hne (ht₁.2.symm.trans ht₂.2)

/-- The scale stopping set $Q_n$ partitions across $w \in \mathcal{I}_n$ into the sub-stopping sets
$Q_n(w)$. -/
theorem scaleStoppingSet_eq_biUnion (n : ℕ) :
    P.scaleStoppingSet n = (wordsOfLength m n).biUnion (P.subStoppingSet n) := by
  ext γ
  simp only [Finset.mem_biUnion, mem_wordsOfLength, mem_subStoppingSet_iff]
  refine ⟨fun hγ ↦ ⟨γ.take n, ?_, hγ, List.take_prefix n γ⟩, fun ⟨_, _, hγ, _⟩ ↦ hγ⟩
  exact List.length_take_of_le (P.le_length_of_mem_scaleStoppingSet hγ)

/-- Summing over $Q_n$ decomposes across level-$n$ prefixes $w \in \mathcal{I}_n$ and their
sub-stopping sets $Q_n(w)$. -/
theorem sum_scaleStoppingSet_eq_sum_wordsOfLength {β : Type*} [AddCommMonoid β] (n : ℕ)
    (f : List (Fin m) → β) :
    ∑ γ ∈ P.scaleStoppingSet n, f γ =
      ∑ w ∈ wordsOfLength m n, ∑ γ ∈ P.subStoppingSet n w, f γ := by
  conv_lhs => rw [P.scaleStoppingSet_eq_biUnion n]
  exact Finset.sum_biUnion fun w₁ hw₁ w₂ hw₂ hne ↦ P.disjoint_subStoppingSet hw₁ hw₂ hne

/-- Reindexing a sum over $Q_n(u)$ via `suffixCut (P.scaleStoppingSet n) u`. -/
theorem sum_subStoppingSet_eq_sum_suffixCut {β : Type*} [AddCommMonoid β] (n : ℕ)
    (u : List (Fin m)) (f : List (Fin m) → β) :
    ∑ γ ∈ P.subStoppingSet n u, f γ =
      ∑ v ∈ suffixCut (P.scaleStoppingSet n) u, f (u ++ v) :=
  sum_filter_isPrefix_eq_sum_suffixCut (P.scaleStoppingSet n) u f

/-- For every level-$n$ word $w \in \mathcal{I}_n$, the sub-stopping set $Q_n(w)$ is nonempty. -/
theorem subStoppingSet_nonempty {n : ℕ} {w : List (Fin m)} (hw : w ∈ wordsOfLength m n) :
    (P.subStoppingSet n w).Nonempty := by
  let ω : ℕ → Fin m := prependWord w fun _ ↦ ⟨0, P.pos⟩
  obtain ⟨k, hk, _⟩ := P.isStoppingCut_scaleStoppingSet n ω
  have hlen_w : w.length = n := mem_wordsOfLength.mp hw
  have hnk : w.length ≤ k := by
    have h := P.le_length_of_mem_scaleStoppingSet hk
    rw [length_infPrefix, ← hlen_w] at h
    exact h
  refine ⟨infPrefix ω k, P.mem_subStoppingSet_iff.mpr ⟨hk, ?_⟩⟩
  rw [infPrefix_prependWord_of_ge w _ hnk]
  exact ⟨infPrefix (fun _ ↦ ⟨0, P.pos⟩) (k - w.length), rfl⟩

/-- For every $w \in \mathcal{I}_n$, the suffix set `suffixCut (P.scaleStoppingSet n) w` of $Q_n(w)$
is a stopping cut. -/
theorem isStoppingCut_suffixCut_scaleStoppingSet {n : ℕ} {w : List (Fin m)}
    (hw : w ∈ wordsOfLength m n) :
    IsStoppingCut m (suffixCut (P.scaleStoppingSet n) w) := by
  obtain ⟨γ, hγ⟩ := P.subStoppingSet_nonempty hw
  exact isStoppingCut_suffixCut P.pos (P.isStoppingCut_scaleStoppingSet n)
    ⟨γ, (P.mem_subStoppingSet_iff.mp hγ).1, (P.mem_subStoppingSet_iff.mp hγ).2⟩

theorem ancestorSet_def (n : ℕ) (w : List (Fin m)) :
    P.ancestorSet n w =
      (P.subStoppingSet n w).biUnion fun γ' ↦
        (Finset.Icc n γ'.length).image fun k ↦ γ'.take k := rfl

@[simp, grind =]
theorem mem_ancestorSet_iff {n : ℕ} {w γ : List (Fin m)} :
    γ ∈ P.ancestorSet n w ↔ n ≤ γ.length ∧ ∃ γ' ∈ P.subStoppingSet n w, γ <+: γ' := by
  simp only [ancestorSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨γ', hγ', k, ⟨hnk, hklen⟩, rfl⟩
    rw [List.length_take_of_le hklen]
    exact ⟨hnk, γ', hγ', List.take_prefix k γ'⟩
  · rintro ⟨hn, γ', hγ', hpre⟩
    refine ⟨γ', hγ', γ.length, ⟨hn, hpre.length_le⟩, ?_⟩
    rcases hpre with ⟨t, rfl⟩
    exact List.take_left

/-- Every $w \in \mathcal{I}_n$ belongs to its own ancestor set $W(w)$. -/
theorem self_mem_ancestorSet {n : ℕ} {w : List (Fin m)} (hw : w ∈ wordsOfLength m n) :
    w ∈ P.ancestorSet n w := by
  obtain ⟨γ', hγ'⟩ := P.subStoppingSet_nonempty hw
  exact P.mem_ancestorSet_iff.mpr ⟨(mem_wordsOfLength.mp hw).ge, γ', hγ',
    (P.mem_subStoppingSet_iff.mp hγ').2⟩

/-- For $w \in \mathcal{I}_n$, every ancestor $\gamma \in W(w)$ extends $w$. -/
theorem isPrefix_of_mem_ancestorSet {n : ℕ} {w γ : List (Fin m)}
    (hw : w ∈ wordsOfLength m n) (hγ : γ ∈ P.ancestorSet n w) :
    w <+: γ := by
  rcases P.mem_ancestorSet_iff.mp hγ with ⟨hn, γ', hγ', ⟨t, rfl⟩⟩
  have htake : (γ ++ t).take n = w := ((P.mem_subStoppingSet_iff_take_eq hw).mp hγ').2
  rw [List.take_append_of_le_length hn] at htake
  exact htake ▸ List.take_prefix n γ

/-- Every ancestor $\gamma \in W(w)$ has length bounded by `P.scaleMaxDepth n`. -/
theorem length_le_scaleMaxDepth_of_mem_ancestorSet {n : ℕ} {w γ : List (Fin m)}
    (hγ : γ ∈ P.ancestorSet n w) :
    γ.length ≤ P.scaleMaxDepth n := by
  rcases P.mem_ancestorSet_iff.mp hγ with ⟨_, γ', hγ', hpre⟩
  have hγ'Q : γ' ∈ P.scaleStoppingSet n := (P.mem_subStoppingSet_iff.mp hγ').1
  exact hpre.length_le.trans (P.length_le_scaleMaxDepth (P.mem_scaleStoppingSet_iff.mp hγ'Q).2)

/-- For every ancestor $\gamma \in W(w)$, the sub-stopping set $Q_n(\gamma)$ is nonempty. -/
theorem subStoppingSet_nonempty_of_mem_ancestorSet {n : ℕ} {w γ : List (Fin m)}
    (hγ : γ ∈ P.ancestorSet n w) :
    (P.subStoppingSet n γ).Nonempty := by
  rcases P.mem_ancestorSet_iff.mp hγ with ⟨_, γ', hγ', hpre⟩
  exact ⟨γ', P.mem_subStoppingSet_iff.mpr ⟨(P.mem_subStoppingSet_iff.mp hγ').1, hpre⟩⟩

/-- For every ancestor $\gamma \in W(w)$, `suffixCut (P.scaleStoppingSet n) γ` is a stopping cut. -/
theorem isStoppingCut_suffixCut_of_mem_ancestorSet {n : ℕ} {w γ : List (Fin m)}
    (hγ : γ ∈ P.ancestorSet n w) :
    IsStoppingCut m (suffixCut (P.scaleStoppingSet n) γ) := by
  obtain ⟨γ', hγ'⟩ := P.subStoppingSet_nonempty_of_mem_ancestorSet hγ
  exact isStoppingCut_suffixCut P.pos (P.isStoppingCut_scaleStoppingSet n)
    ⟨γ', (P.mem_subStoppingSet_iff.mp hγ').1, (P.mem_subStoppingSet_iff.mp hγ').2⟩

theorem lcpPairs_def (n : ℕ) (w γ : List (Fin m)) :
    P.lcpPairs n w γ =
      (P.subStoppingSet n w ×ˢ P.subStoppingSet n w).filter
        fun st ↦ st.1 ≠ st.2 ∧ longestCommonPrefix st.1 st.2 = γ := rfl

@[simp, grind =]
theorem mem_lcpPairs_iff {n : ℕ} {w γ : List (Fin m)} {st : List (Fin m) × List (Fin m)} :
    st ∈ P.lcpPairs n w γ ↔
      st.1 ∈ P.subStoppingSet n w ∧ st.2 ∈ P.subStoppingSet n w ∧
        st.1 ≠ st.2 ∧ longestCommonPrefix st.1 st.2 = γ := by
  simp [lcpPairs, and_assoc]

/-- For $(\sigma, \tau) \in U(\gamma)$, the first word $\sigma$ lies in $Q_n(\gamma)$. -/
theorem fst_mem_subStoppingSet_of_mem_lcpPairs {n : ℕ} {w γ σ τ : List (Fin m)}
    (h : (σ, τ) ∈ P.lcpPairs n w γ) :
    σ ∈ P.subStoppingSet n γ := by
  rcases P.mem_lcpPairs_iff.mp h with ⟨hσ, _, _, hlcp⟩
  exact P.mem_subStoppingSet_iff.mpr
    ⟨(P.mem_subStoppingSet_iff.mp hσ).1, hlcp ▸ longestCommonPrefix_isPrefix_left σ τ⟩

/-- For $(\sigma, \tau) \in U(\gamma)$, the second word $\tau$ lies in $Q_n(\gamma)$. -/
theorem snd_mem_subStoppingSet_of_mem_lcpPairs {n : ℕ} {w γ σ τ : List (Fin m)}
    (h : (σ, τ) ∈ P.lcpPairs n w γ) :
    τ ∈ P.subStoppingSet n γ := by
  rcases P.mem_lcpPairs_iff.mp h with ⟨_, hτ, _, hlcp⟩
  exact P.mem_subStoppingSet_iff.mpr
    ⟨(P.mem_subStoppingSet_iff.mp hτ).1, hlcp ▸ longestCommonPrefix_isPrefix_right σ τ⟩

/-- Every pair in $U(\gamma)$ belongs to $Q_n(\gamma) \times Q_n(\gamma)$. -/
theorem lcpPairs_subset_product_subStoppingSet (n : ℕ) (w γ : List (Fin m)) :
    P.lcpPairs n w γ ⊆ P.subStoppingSet n γ ×ˢ P.subStoppingSet n γ :=
  fun ⟨_, _⟩ h ↦ Finset.mem_product.mpr
    ⟨P.fst_mem_subStoppingSet_of_mem_lcpPairs h, P.snd_mem_subStoppingSet_of_mem_lcpPairs h⟩

private lemma incomp_of_mem_lcpPairs {n : ℕ} {w γ σ τ : List (Fin m)}
    (h : (σ, τ) ∈ P.lcpPairs n w γ) :
    ¬ σ <+: τ ∧ ¬ τ <+: σ ∧ longestCommonPrefix σ τ = γ := by
  rcases P.mem_lcpPairs_iff.mp h with ⟨hσ, hτ, hne, hlcp⟩
  have hcut := P.isStoppingCut_scaleStoppingSet n
  exact ⟨hcut.not_isPrefix_of_ne P.pos (P.mem_subStoppingSet_iff.mp hσ).1
      (P.mem_subStoppingSet_iff.mp hτ).1 hne,
    hcut.not_isPrefix_of_ne P.pos (P.mem_subStoppingSet_iff.mp hτ).1
      (P.mem_subStoppingSet_iff.mp hσ).1 hne.symm, hlcp⟩

/-- For $(\sigma, \tau) \in U(\gamma)$, $|\gamma| < |\sigma|$. -/
theorem length_lt_fst_of_mem_lcpPairs {n : ℕ} {w γ σ τ : List (Fin m)}
    (h : (σ, τ) ∈ P.lcpPairs n w γ) : γ.length < σ.length := by
  rcases P.incomp_of_mem_lcpPairs h with ⟨h₁, _, rfl⟩
  exact length_longestCommonPrefix_lt_left h₁

/-- For $(\sigma, \tau) \in U(\gamma)$, $|\gamma| < |\tau|$. -/
theorem length_lt_snd_of_mem_lcpPairs {n : ℕ} {w γ σ τ : List (Fin m)}
    (h : (σ, τ) ∈ P.lcpPairs n w γ) : γ.length < τ.length := by
  rcases P.incomp_of_mem_lcpPairs h with ⟨_, h₂, rfl⟩
  exact length_longestCommonPrefix_lt_right h₂

/-- For $(\sigma, \tau) \in U(\gamma)$, $\sigma$ and $\tau$ disagree at index $|\gamma|$. -/
theorem getElem_fst_ne_getElem_snd_of_mem_lcpPairs {n : ℕ} {w γ σ τ : List (Fin m)}
    (h : (σ, τ) ∈ P.lcpPairs n w γ) :
    σ[γ.length]'(P.length_lt_fst_of_mem_lcpPairs h) ≠
      τ[γ.length]'(P.length_lt_snd_of_mem_lcpPairs h) := by
  rcases P.incomp_of_mem_lcpPairs h with ⟨h₁, h₂, rfl⟩
  exact getElem_length_longestCommonPrefix_ne h₁ h₂

/-- Distinct common ancestors $\gamma_1 \ne \gamma_2$ define disjoint LCP pair sets $U(\gamma_1)$
and $U(\gamma_2)$. -/
theorem disjoint_lcpPairs {n : ℕ} {w γ₁ γ₂ : List (Fin m)} (hne : γ₁ ≠ γ₂) :
    Disjoint (P.lcpPairs n w γ₁) (P.lcpPairs n w γ₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((P.mem_lcpPairs_iff.mp h₁).2.2.2.symm.trans (P.mem_lcpPairs_iff.mp h₂).2.2.2)

/-- For $w \in \mathcal{I}_n$, the off-diagonal pairs in $Q_n(w) \times Q_n(w)$ partition across
$\gamma \in W(w)$ into the sets $U(\gamma)$. -/
theorem filter_ne_product_subStoppingSet_eq_biUnion {n : ℕ} {w : List (Fin m)}
    (hw : w ∈ wordsOfLength m n) :
    (P.subStoppingSet n w ×ˢ P.subStoppingSet n w).filter (fun st ↦ st.1 ≠ st.2) =
      (P.ancestorSet n w).biUnion (P.lcpPairs n w) := by
  ext ⟨σ, τ⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, mem_lcpPairs_iff]
  refine ⟨fun ⟨⟨hσ, hτ⟩, hne⟩ ↦ ⟨longestCommonPrefix σ τ, P.mem_ancestorSet_iff.mpr
    ⟨?_, σ, hσ, longestCommonPrefix_isPrefix_left σ τ⟩, hσ, hτ, hne, rfl⟩,
    fun ⟨_, _, hσ, hτ, hne, _⟩ ↦ ⟨⟨hσ, hτ⟩, hne⟩⟩
  have hw_lcp := isPrefix_longestCommonPrefix (P.mem_subStoppingSet_iff.mp hσ).2
    (P.mem_subStoppingSet_iff.mp hτ).2
  simpa [mem_wordsOfLength.mp hw] using hw_lcp.length_le

/-- Summing over distinct pairs $(\sigma, \tau) \in Q_n(w) \times Q_n(w)$ ($w \in \mathcal{I}_n$)
decomposes across $\gamma \in W(w)$ and $(\sigma, \tau) \in U(\gamma)$. -/
theorem sum_offDiag_subStoppingSet_eq_sum_ancestorSet {β : Type*} [AddCommMonoid β]
    {n : ℕ} {w : List (Fin m)} (hw : w ∈ wordsOfLength m n)
    (f : List (Fin m) × List (Fin m) → β) :
    ∑ st ∈ (P.subStoppingSet n w ×ˢ P.subStoppingSet n w).filter (fun st ↦ st.1 ≠ st.2), f st =
      ∑ γ ∈ P.ancestorSet n w, ∑ st ∈ P.lcpPairs n w γ, f st := by
  rw [P.filter_ne_product_subStoppingSet_eq_biUnion hw, Finset.sum_biUnion]
  exact fun _ _ _ _ hne ↦ P.disjoint_lcpPairs hne

end ScaleStoppingSet

/-! ### Cardinality and horizontal interval-overlap bounds -/

section OverlapBounds

variable {m : ℕ} (P : UnitPartition m)

private lemma le_or_le_of_disjoint_Ioo {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (hd : Disjoint (Ioo a₁ b₁) (Ioo a₂ b₂)) :
    b₁ ≤ a₂ ∨ b₂ ≤ a₁ := by
  by_contra! h
  have hlt : max a₁ a₂ < min b₁ b₂ := lt_min (max_lt h₁ h.1) (max_lt h.2 h₂)
  have hmid₁ : (max a₁ a₂ + min b₁ b₂) / 2 ∈ Ioo a₁ b₁ :=
    ⟨by linarith [le_max_left a₁ a₂], by linarith [min_le_left b₁ b₂]⟩
  have hmid₂ : (max a₁ a₂ + min b₁ b₂) / 2 ∈ Ioo a₂ b₂ :=
    ⟨by linarith [le_max_right a₁ a₂], by linarith [min_le_right b₁ b₂]⟩
  exact Set.disjoint_left.mp hd hmid₁ hmid₂

private lemma sum_wordLen_le_of_subset {F : Finset (List (Fin m))}
    (hd : ∀ u ∈ F, ∀ v ∈ F, u ≠ v →
      Disjoint (Ioo (P.wordLeftPt u) (P.wordRightPt u))
        (Ioo (P.wordLeftPt v) (P.wordRightPt v)))
    {a b : ℝ} (hab : a ≤ b)
    (hsub : ∀ w ∈ F, a ≤ P.wordLeftPt w ∧ P.wordRightPt w ≤ b) :
    ∑ w ∈ F, P.wordLen w ≤ b - a := by
  classical
  induction hcard : F.card generalizing F b with
  | zero =>
    rw [Finset.card_eq_zero.mp hcard]
    simp [hab]
  | succ k ih =>
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w₁, hw₁, hw₁_max⟩ := F.exists_max_image P.wordLeftPt hne
    have herase_sub : ∀ w ∈ F.erase w₁,
        a ≤ P.wordLeftPt w ∧ P.wordRightPt w ≤ P.wordLeftPt w₁ := by
      intro w hw
      have hwF : w ∈ F := Finset.mem_of_mem_erase hw
      have hwne : w ≠ w₁ := Finset.ne_of_mem_erase hw
      refine ⟨(hsub w hwF).1, ?_⟩
      rcases le_or_le_of_disjoint_Ioo (P.wordLeftPt_lt_wordRightPt w)
        (P.wordLeftPt_lt_wordRightPt w₁) (hd w hwF w₁ hw₁ hwne) with hle | hle
      · exact hle
      · linarith [hw₁_max w hwF, P.wordLeftPt_lt_wordRightPt w₁]
    have herase_hd : ∀ u ∈ F.erase w₁, ∀ v ∈ F.erase w₁, u ≠ v →
        Disjoint (Ioo (P.wordLeftPt u) (P.wordRightPt u))
          (Ioo (P.wordLeftPt v) (P.wordRightPt v)) :=
      fun u hu v hv huv ↦ hd u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) huv
    have herase_card : (F.erase w₁).card = k := by
      rw [Finset.card_erase_of_mem hw₁, hcard]
      rfl
    have hsum_erase := ih herase_hd (hsub w₁ hw₁).1 herase_sub herase_card
    rw [← Finset.add_sum_erase F P.wordLen hw₁]
    linarith [P.wordRightPt_def w₁, (hsub w₁ hw₁).2]

/-- Cardinality bound $\# Q_n \le \delta^{-(n+1)}$ for the scale stopping set $Q_n$, where
$\delta = \min_i l_i$. -/
theorem card_scaleStoppingSet_le (n : ℕ) :
    ((P.scaleStoppingSet n).card : ℝ) ≤ (P.minLen ^ (n + 1))⁻¹ := by
  have hsum : ((P.scaleStoppingSet n).card : ℝ) * P.minLen ^ (n + 1) ≤ 1 := by
    calc ((P.scaleStoppingSet n).card : ℝ) * P.minLen ^ (n + 1)
        = ∑ _w ∈ P.scaleStoppingSet n, P.minLen ^ (n + 1) := by simp
      _ ≤ ∑ w ∈ P.scaleStoppingSet n, P.wordLen w :=
          Finset.sum_le_sum fun w hw ↦ (P.pow_succ_minLen_lt_wordLen hw).le
      _ = 1 := P.sum_wordLen_of_isStoppingCut (P.isStoppingCut_scaleStoppingSet n)
  have hpos : 0 < P.minLen ^ (n + 1) := pow_pos P.minLen_pos (n + 1)
  rw [← one_div]
  exact (le_div_iff₀ hpos).mpr hsum

/-- Horizontal interval-overlap bound: for every scale $n \in \mathbb{N}$ and every $u \in
\mathbb{R}$, any closed interval $[u, u + \delta^n]$ of width $\delta^n = (\min_i l_i)^n$ meets at
most $\delta^{-1} + 2$ closed basic intervals $[b_w, b_{w'}]$ with $w \in Q_n$. -/
theorem card_scaleStoppingSet_inter_Icc_le (n : ℕ) (u : ℝ)
    [DecidablePred fun w ↦
      (Icc (P.wordLeftPt w) (P.wordRightPt w) ∩ Icc u (u + P.minLen ^ n)).Nonempty] :
    (((P.scaleStoppingSet n).filter
      (fun w ↦ (Icc (P.wordLeftPt w) (P.wordRightPt w) ∩
        Icc u (u + P.minLen ^ n)).Nonempty)).card : ℝ) ≤
      (P.minLen)⁻¹ + 2 := by
  set F := (P.scaleStoppingSet n).filter
    fun w ↦ (Icc (P.wordLeftPt w) (P.wordRightPt w) ∩ Icc u (u + P.minLen ^ n)).Nonempty
  rcases F.eq_empty_or_nonempty with hF_emp | hF_ne
  · simp only [hF_emp, Finset.card_empty, Nat.cast_zero]
    positivity [P.minLen_pos]
  obtain ⟨w_min, hw_min, hw_min_le⟩ := F.exists_min_image P.wordLeftPt hF_ne
  obtain ⟨w_max, hw_max, hw_max_ge⟩ := F.exists_max_image P.wordRightPt hF_ne
  let F' : Finset (List (Fin m)) := (F.erase w_min).erase w_max
  have hQ := P.isStoppingCut_scaleStoppingSet n
  have hF'_Q : ∀ w ∈ F', w ∈ P.scaleStoppingSet n := fun w hw ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))).1
  have hF'_sub : ∀ w ∈ F', u ≤ P.wordLeftPt w ∧ P.wordRightPt w ≤ u + P.minLen ^ n := by
    intro w hw
    have hw_er1 : w ∈ F.erase w_min := Finset.mem_of_mem_erase hw
    have hwF : w ∈ F := Finset.mem_of_mem_erase hw_er1
    have hwQ : w ∈ P.scaleStoppingSet n := hF'_Q w hw
    refine ⟨?_, ?_⟩
    · rcases (Finset.mem_filter.mp hw_min).2 with ⟨x, hx₁, hx₂⟩
      rcases le_or_le_of_disjoint_Ioo (P.wordLeftPt_lt_wordRightPt w)
        (P.wordLeftPt_lt_wordRightPt w_min) (P.disjoint_wordIoo_of_isStoppingCut hQ hwQ
          (Finset.mem_filter.mp hw_min).1 (Finset.ne_of_mem_erase hw_er1)) with hle | hle
      · linarith [hw_min_le w hwF, P.wordLeftPt_lt_wordRightPt w]
      · linarith [hx₁.2, hx₂.1]
    · rcases (Finset.mem_filter.mp hw_max).2 with ⟨y, hy₁, hy₂⟩
      rcases le_or_le_of_disjoint_Ioo (P.wordLeftPt_lt_wordRightPt w)
        (P.wordLeftPt_lt_wordRightPt w_max) (P.disjoint_wordIoo_of_isStoppingCut hQ hwQ
          (Finset.mem_filter.mp hw_max).1 (Finset.ne_of_mem_erase hw)) with hle | hle
      · linarith [hy₁.1, hy₂.2]
      · linarith [hw_max_ge w hwF, P.wordLeftPt_lt_wordRightPt w]
  have hsum_F' : ∑ w ∈ F', P.wordLen w ≤ P.minLen ^ n := by
    have h := P.sum_wordLen_le_of_subset
      (fun w₁ hw₁ w₂ hw₂ hne ↦ P.disjoint_wordIoo_of_isStoppingCut hQ (hF'_Q w₁ hw₁)
        (hF'_Q w₂ hw₂) hne)
      (le_add_of_nonneg_right (pow_nonneg P.minLen_nonneg n)) hF'_sub
    linarith
  have hcard_F' : (F'.card : ℝ) ≤ (P.minLen)⁻¹ := by
    have hmul : (F'.card : ℝ) * P.minLen ^ (n + 1) ≤ P.minLen ^ n :=
      (by simp : (F'.card : ℝ) * P.minLen ^ (n + 1) = ∑ _w ∈ F', P.minLen ^ (n + 1)).trans_le
        ((Finset.sum_le_sum fun w hw ↦
          (P.pow_succ_minLen_lt_wordLen (hF'_Q w hw)).le).trans hsum_F')
    have hmul' : (F'.card : ℝ) * P.minLen ≤ 1 := by
      rw [pow_succ, ← mul_assoc, mul_comm (F'.card : ℝ), mul_assoc] at hmul
      exact le_of_mul_le_mul_left (by simpa using hmul) (pow_pos P.minLen_pos n)
    exact one_div P.minLen ▸ (le_div_iff₀ P.minLen_pos).mpr hmul'
  have hF_subset : F ⊆ insert w_min (insert w_max F') := fun w hw ↦ by
    by_cases h₁ : w = w_min; · simp [h₁]
    by_cases h₂ : w = w_max; · simp [h₂]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨h₂, Finset.mem_erase.mpr ⟨h₁, hw⟩⟩))
  have hcard_nat : F.card ≤ F'.card + 2 :=
    (Finset.card_le_card hF_subset).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
  have hcard_real : (F.card : ℝ) ≤ (F'.card : ℝ) + 2 := by exact_mod_cast hcard_nat
  linarith

end OverlapBounds

end UnitPartition

/-- For the uniform partition into $m \ge 2$ equal subintervals, the scale stopping set $Q_n$
coincides with the uniform-depth word set $\mathcal{I}_n$. -/
@[simp, grind =]
theorem uniformPartition_scaleStoppingSet {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (uniformPartition m hm).scaleStoppingSet n = wordsOfLength m n := by
  have hlen : ∀ w : List (Fin m),
      (uniformPartition m hm).wordLen w = (1 / (m : ℝ)) ^ w.length := fun w ↦ by
    induction w with
    | nil => simp
    | cons i u ih => simp [ih, pow_succ']
  have hm0 : 0 < 1 / (m : ℝ) := by positivity
  have hm1 : 1 / (m : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hm)
  ext w
  refine ⟨fun hw ↦ mem_wordsOfLength.mpr ?_, fun hw ↦ ?_⟩
  · have hge := (uniformPartition m hm).le_length_of_mem_scaleStoppingSet hw
    by_contra hne
    have hlt : n < w.length := lt_of_le_of_ne hge (Ne.symm hne)
    have hn := ((uniformPartition m hm).mem_scaleStoppingSet_iff.mp hw).2 n hlt
    rw [uniformPartition_minLen, hlen, List.length_take_of_le hlt.le] at hn
    exact lt_irrefl _ hn
  · rw [mem_wordsOfLength] at hw
    subst hw
    rw [UnitPartition.mem_scaleStoppingSet_iff, uniformPartition_minLen]
    refine ⟨by simp [hlen], fun j hj ↦ ?_⟩
    rw [hlen, List.length_take_of_le hj.le]
    exact pow_lt_pow_right_of_lt_one₀ hm0 hm1 hj

end Papers.arxiv_2208_00035
