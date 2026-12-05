module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Domokos, Botond Miklósi, "Symmetric
   polynomials over finite fields", arXiv:2211.08124, https://arxiv.org/abs/2211.08124v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08124.Defs
public import Papers.arxiv_2211_08124.SeparatingEsymm
public import PaperLib.RingTheory.Invariant.SeparatingSet
public import Mathlib.Algebra.Polynomial.Splits

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Minimality Theory for Separating Sets of Elementary Symmetric Polynomials

This module formalizes Section 4 of Domokos and Miklósi, *Symmetric polynomials over finite
fields* (`arXiv:2211.08124v1`), together with the univariate polynomial characterization from
Section 6:

* Monotonicity in variable count (`lemma_monotonity`), descent to subfields (`lemma_subfield`),
  and persistence of irreplaceability under enlarging variable counts and field extensions
  (`cor_overfield`).
* Characterization of irreplaceability via vectors agreeing on all elementary symmetric
  polynomials except `k` (`lemma_characterization`, `isIrreplaceable_iff_exists`), and the
  equivalent lacunary split-polynomial formulation (`isIrreplaceable_iff_exists_poly`).
* Power-of-`p` propagation (`lemma_irreplaceable_for_all`) and the general minimality criterion
  (`cor_minimality`).
* Sufficient conditions for `IsIrreplaceable F k k`: divisors `k ∣ Nat.card F - 1`
  (`isIrreplaceable_of_dvd_card_sub_one`) and the pigeonhole bound `k! - k + 1 ≤ Nat.card F`
  (`isIrreplaceable_of_factorial_le_card`, specializing to
  `isIrreplaceable_three_of_four_le_card`).
* Minimum separating-set cardinality (`minSeparatingCard`, `minSeparatingCard_eq_clog`) via the
  Kemper–Lopatin–Reimers formula, the gap `distanceFromMinimal`, and Proposition 4.13
  (`prop_distanceFromMinimal_le`, `exists_isSymmMinimalSeparating_subset_sepEsymm_diff_le`)
  showing `d_p(n) ≤ p - 2` over prime fields.

Problems 4.11 and 4.12 of the paper (whether for every prime `p` and `1 ≤ k ≤ p - 1` there
exists `n` making `s_k^{(n)}` irreplaceable over `𝔽_p`, and determining the minimal fields
`𝔽_q` of characteristic `p` over which `s_k^{(n)}` is irreplaceable) are open research
questions and are not formalized here.

## Source correspondence

* `main.tex` (`arXiv:2211.08124v1`):
  * Section 4: `lemma_monotonity`, `lemma_subfield`, `mem_sepEsymmIndices_of_isIrreplaceable`
    (Remark 4.4(ii)),
    `cor_overfield`, `lemma_characterization`, `lemma_irreplaceable_for_all`, `cor_minimality`.
  * Subsection 4.2: `isIrreplaceable_of_dvd_card_sub_one`.
  * Subsection 4.3: `isIrreplaceable_of_factorial_le_card`,
    `isIrreplaceable_three_of_four_le_card`.
  * Subsection 4.7: `minSeparatingCard`, `distanceFromMinimal`, `prop_distanceFromMinimal_le`,
    `exists_isSymmMinimalSeparating_subset_sepEsymm_diff_le`.
  * Section 6: `isIrreplaceable_iff_exists_poly`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_08124

section MonotonicityAndSubfield

/-- Over any nontrivial commutative ring `R`, the elementary symmetric polynomials
`MvPolynomial.esymm (Fin n) R m` for `m ∈ Set.Icc 0 n` are pairwise distinct. -/
theorem esymm_injOn_Icc {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    Set.InjOn (fun m ↦ MvPolynomial.esymm (Fin n) R m) (Set.Icc 0 n) := by
  classical
  intro a ha b hb heq
  have heq' : MvPolynomial.esymm (Fin n) R a = MvPolynomial.esymm (Fin n) R b := heq
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (by simpa using ha.2)
  have ht_mem : t ∈ Finset.powersetCard a (Finset.univ : Finset (Fin n)) :=
    Finset.mem_powersetCard.mpr ⟨ht_sub, ht_card⟩
  have hsupp : (∑ i ∈ t, Finsupp.single i 1) ∈ (MvPolynomial.esymm (Fin n) R a).support := by
    rw [MvPolynomial.support_esymm]
    exact Finset.mem_image_of_mem _ ht_mem
  rw [heq', MvPolynomial.support_esymm] at hsupp
  obtain ⟨t', ht'_mem, ht'_eq⟩ := Finset.mem_image.mp hsupp
  have ht'_card : t'.card = b := (Finset.mem_powersetCard.mp ht'_mem).2
  have hsum : ∀ s : Finset (Fin n),
      ∑ j : Fin n, (∑ i ∈ s, Finsupp.single i 1) j = s.card := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      simp only [Finset.sum_cons, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib,
        Finset.card_cons, ih, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      omega
  have hlen := congrArg (fun f : Fin n →₀ ℕ ↦ ∑ j : Fin n, f j) ht'_eq
  rw [hsum t', hsum t, ht'_card, ht_card] at hlen
  exact hlen.symm

private lemma multiset_esymm_cons {R : Type*} [CommRing R] (a : R) (s : Multiset R) (j : ℕ) :
    (a ::ₘ s).esymm (j + 1) = s.esymm (j + 1) + a * s.esymm j := by
  rw [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def]
  simp only [Multiset.prod_cons, Multiset.sum_map_mul_left]
  rfl

private lemma multiset_esymm_zero_cons {R : Type*} [CommRing R] (s : Multiset R) (j : ℕ) :
    ((0 : R) ::ₘ s).esymm j = s.esymm j := by
  cases j with
  | zero => simp [Multiset.esymm_zero]
  | succ j => rw [multiset_esymm_cons, zero_mul, add_zero]

private lemma multiset_esymm_add_replicate_zero {R : Type*} [CommRing R]
    (s : Multiset R) (d j : ℕ) :
    (s + Multiset.replicate d (0 : R)).esymm j = s.esymm j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Multiset.replicate_succ, Multiset.add_cons, multiset_esymm_zero_cons, ih]

private lemma map_pad_fin_eq {F : Type*} [Field F] {m n : ℕ} (hmn : m ≤ n) (u : Fin m → F) :
    Finset.univ.val.map
        (fun i : Fin n ↦ if hi : (i : ℕ) < m then u ⟨i, hi⟩ else 0) =
      Finset.univ.val.map u + Multiset.replicate (n - m) (0 : F) := by
  classical
  let pad : Fin n → F := fun i ↦ if hi : (i : ℕ) < m then u ⟨i, hi⟩ else 0
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hmn)).toEquiv
  have hpad_inl : ∀ j : Fin m, pad (e (Sum.inl j)) = u j := fun j ↦ by
    have hj : ((e (Sum.inl j) : Fin n) : ℕ) = (j : ℕ) := by simp [e]
    dsimp only [pad]
    split_ifs with hlt
    · exact congrArg u (Fin.ext hj)
    · exact absurd (hj ▸ j.isLt) hlt
  have hpad_inr : ∀ k : Fin (n - m), pad (e (Sum.inr k)) = 0 := fun k ↦ by
    have hk : ((e (Sum.inr k) : Fin n) : ℕ) = m + (k : ℕ) := by simp [e]
    dsimp only [pad]
    split_ifs with hlt
    · omega
    · rfl
  have huniv : (Finset.univ : Finset (Fin n)).val =
      (Finset.univ : Finset (Fin m ⊕ Fin (n - m))).val.map e := by
    have hs := Finset.map_univ_equiv e
    have hs' := congrArg Finset.val hs.symm
    simp only [Finset.map_val, Equiv.coe_toEmbedding] at hs'
    exact hs'
  have hsum_univ : (Finset.univ : Finset (Fin m ⊕ Fin (n - m))).val =
      (Finset.univ : Finset (Fin m)).val.map Sum.inl +
        (Finset.univ : Finset (Fin (n - m))).val.map Sum.inr := by
    rw [← Finset.univ_disjSum_univ]
    rfl
  change Finset.univ.val.map pad = _
  rw [huniv, Multiset.map_map, hsum_univ, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  have hl : (Finset.univ : Finset (Fin m)).val.map ((pad ∘ ⇑e) ∘ Sum.inl) =
      (Finset.univ : Finset (Fin m)).val.map u :=
    Multiset.map_congr rfl fun j _ ↦ hpad_inl j
  have hr : (Finset.univ : Finset (Fin (n - m))).val.map ((pad ∘ ⇑e) ∘ Sum.inr) =
      Multiset.replicate (n - m) (0 : F) := by
    have hc : (Finset.univ : Finset (Fin (n - m))).val.map ((pad ∘ ⇑e) ∘ Sum.inr) =
        (Finset.univ : Finset (Fin (n - m))).val.map (fun _ ↦ (0 : F)) :=
      Multiset.map_congr rfl fun k _ ↦ hpad_inr k
    rw [hc, Multiset.map_const']
    simp
  rw [hl, hr]

/-- **Lemma 4.1 (`lemma:monotonity`)**: if `{s_i^{(n)} | i ∈ A}` is separating in
`F[x_1, ..., x_n]^{S_n}` with `A ⊆ {1, ..., n}` and `m ≤ n`, then
`{s_j^{(m)} | j ∈ A ∩ {1, ..., m}}` is separating in `F[x_1, ..., x_m]^{S_m}`. -/
theorem lemma_monotonity {F : Type*} [Field F] {n m : ℕ} {A : Set ℕ}
    (hA : A ⊆ Set.Icc 1 n) (hmn : m ≤ n)
    (hsep : MvPolynomial.IsSymmSeparating (Fin n) F
      ((fun i ↦ MvPolynomial.esymm (Fin n) F i) '' A)) :
    MvPolynomial.IsSymmSeparating (Fin m) F
      ((fun j ↦ MvPolynomial.esymm (Fin m) F j) '' (A ∩ Set.Icc 1 m)) := by
  refine MvPolynomial.isSymmSeparating_iff.mpr ⟨?_, fun v w heq ↦ ?_⟩
  · rintro _ ⟨j, _, rfl⟩
    exact MvPolynomial.esymm_isSymmetric (Fin m) F j
  · let pad : (Fin m → F) → (Fin n → F) :=
      fun u i ↦ if hi : (i : ℕ) < m then u ⟨i, hi⟩ else 0
    have haeval_pad : ∀ (u : Fin m → F) (j : ℕ),
        MvPolynomial.aeval (pad u) (MvPolynomial.esymm (Fin n) F j) =
          MvPolynomial.aeval u (MvPolynomial.esymm (Fin m) F j) := fun u j ↦ by
      rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.aeval_esymm_eq_multiset_esymm,
        map_pad_fin_eq hmn u, multiset_esymm_add_replicate_zero]
    have heq_n : ∀ f ∈ (fun i ↦ MvPolynomial.esymm (Fin n) F i) '' A,
        MvPolynomial.aeval (pad v) f = MvPolynomial.aeval (pad w) f := by
      rintro _ ⟨i, hiA, rfl⟩
      rw [haeval_pad v i, haeval_pad w i]
      by_cases him : i ≤ m
      · exact heq (MvPolynomial.esymm (Fin m) F i) ⟨i, ⟨hiA, (hA hiA).1, him⟩, rfl⟩
      · have hlt : m < i := Nat.lt_of_not_ge him
        have hcard_v : (Finset.univ.val.map v).card < i := by
          simpa [Finset.card_def] using hlt
        have hcard_w : (Finset.univ.val.map w).card < i := by
          simpa [Finset.card_def] using hlt
        rw [MvPolynomial.aeval_esymm_eq_multiset_esymm,
          MvPolynomial.aeval_esymm_eq_multiset_esymm,
          Multiset.esymm_of_card_lt hcard_v, Multiset.esymm_of_card_lt hcard_w]
    obtain ⟨π, hπ⟩ := (MvPolynomial.isSymmSeparating_iff.mp hsep).2 (pad v) (pad w) heq_n
    have hsym_n : (Sym.ofFn (pad v) : Multiset F) = (Sym.ofFn (pad w) : Multiset F) :=
      congrArg (fun s : Sym F n ↦ (s : Multiset F)) (Sym.ofFn_eq_ofFn_iff.mpr ⟨π, hπ⟩)
    have hm_n : Finset.univ.val.map (pad v) = Finset.univ.val.map (pad w) := by
      have hsv : Finset.univ.val.map (pad v) = (Sym.ofFn (pad v) : Multiset F) := by
        rw [Sym.coe_ofFn, Finset.val_univ_fin, Multiset.map_coe, List.ofFn_eq_map]
      have hsw : Finset.univ.val.map (pad w) = (Sym.ofFn (pad w) : Multiset F) := by
        rw [Sym.coe_ofFn, Finset.val_univ_fin, Multiset.map_coe, List.ofFn_eq_map]
      exact hsv.trans (hsym_n.trans hsw.symm)
    rw [map_pad_fin_eq hmn v, map_pad_fin_eq hmn w] at hm_n
    have hm_m : Finset.univ.val.map v = Finset.univ.val.map w := add_right_cancel hm_n
    have hsv_m : Finset.univ.val.map v = (Sym.ofFn v : Multiset F) := by
      rw [Sym.coe_ofFn, Finset.val_univ_fin, Multiset.map_coe, List.ofFn_eq_map]
    have hsw_m : Finset.univ.val.map w = (Sym.ofFn w : Multiset F) := by
      rw [Sym.coe_ofFn, Finset.val_univ_fin, Multiset.map_coe, List.ofFn_eq_map]
    exact Sym.ofFn_eq_ofFn_iff.mp (Sym.coe_injective (hsv_m.symm.trans (hm_m.trans hsw_m)))

/-- **Lemma 4.2 (`lemma:subfield`)**: if `{s_i^{(n)} | i ∈ A}` is separating in
`K[x_1, ..., x_n]^{S_n}` for an overfield `K` of `F`, then it is also separating in
`F[x_1, ..., x_n]^{S_n}`. -/
theorem lemma_subfield {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ} {A : Set ℕ}
    (hsep : MvPolynomial.IsSymmSeparating (Fin n) K
      ((fun i ↦ MvPolynomial.esymm (Fin n) K i) '' A)) :
    MvPolynomial.IsSymmSeparating (Fin n) F
      ((fun i ↦ MvPolynomial.esymm (Fin n) F i) '' A) := by
  refine MvPolynomial.isSymmSeparating_iff.mpr ⟨?_, fun v w heq ↦ ?_⟩
  · rintro _ ⟨i, _, rfl⟩
    exact MvPolynomial.esymm_isSymmetric (Fin n) F i
  · have heq_K : ∀ f ∈ (fun i ↦ MvPolynomial.esymm (Fin n) K i) '' A,
        MvPolynomial.aeval (algebraMap F K ∘ v) f =
          MvPolynomial.aeval (algebraMap F K ∘ w) f := by
      rintro _ ⟨i, hiA, rfl⟩
      have hcomm : ∀ u : Fin n → F,
          MvPolynomial.aeval (algebraMap F K ∘ u) (MvPolynomial.esymm (Fin n) K i) =
            algebraMap F K (MvPolynomial.aeval u (MvPolynomial.esymm (Fin n) F i)) := fun u ↦ by
        rw [MvPolynomial.aeval_esymm_eq_multiset_esymm,
          MvPolynomial.aeval_esymm_eq_multiset_esymm, ← Multiset.map_map]
        rw [Multiset.esymm, Multiset.esymm, Multiset.powersetCard_map, map_multiset_sum,
          Multiset.map_map, Multiset.map_map]
        refine congrArg Multiset.sum (Multiset.map_congr rfl fun s _ ↦ ?_)
        simp only [Function.comp_apply, map_multiset_prod]
      rw [hcomm v, hcomm w, heq (MvPolynomial.esymm (Fin n) F i) ⟨i, hiA, rfl⟩]
    obtain ⟨π, hπ⟩ := (MvPolynomial.isSymmSeparating_iff.mp hsep).2
      (algebraMap F K ∘ v) (algebraMap F K ∘ w) heq_K
    refine ⟨π, funext fun j ↦ (algebraMap F K).injective ?_⟩
    exact congrFun hπ j

/-- **Remark 4.4(ii)**: if `s_m^{(n)}` is irreplaceable over a finite field `F`, then
`m ∈ sepEsymmIndices F n`. -/
theorem mem_sepEsymmIndices_of_isIrreplaceable {F : Type*} [Field F] [Finite F] {n m : ℕ}
    (h : IsIrreplaceable F n m) : m ∈ sepEsymmIndices F n := by
  rw [isIrreplaceable_def] at h
  exact h.2.2 (sepEsymmIndices F n) (sepEsymmIndices_subset_Icc F n) (thm_main F n)

/-- **Corollary 4.5 (`cor:overfield`)**: if `s_k^{(n)}` is irreplaceable over `F`, then
`s_k^{(m)}` is irreplaceable over any overfield `K` of `F` for all `m ≥ n`. -/
theorem cor_overfield {F K : Type*} [Field F] [Field K] [Algebra F K] {n m k : ℕ}
    (hk : IsIrreplaceable F n k) (hnm : n ≤ m) :
    IsIrreplaceable K m k := by
  rw [isIrreplaceable_def] at hk ⊢
  refine ⟨hk.1, hk.2.1.trans hnm, fun A hA hsepK ↦ ?_⟩
  have hsepF : MvPolynomial.IsSymmSeparating (Fin m) F
      ((fun i ↦ MvPolynomial.esymm (Fin m) F i) '' A) := lemma_subfield hsepK
  have hsep_n := lemma_monotonity hA hnm hsepF
  exact (hk.2.2 (A ∩ Set.Icc 1 n) Set.inter_subset_right hsep_n).1

end MonotonicityAndSubfield

section Characterization

open Polynomial

private lemma aeval_eq_of_isSymmetric_of_comp {σ R : Type*} [CommRing R]
    {f : MvPolynomial σ R} (hf : f.IsSymmetric) {v w : σ → R} {π : Equiv.Perm σ}
    (hπ : v ∘ ⇑π = w) :
    MvPolynomial.aeval v f = MvPolynomial.aeval w f := by
  rw [← hπ, ← MvPolynomial.aeval_rename, hf π]

/-- **Lemma 4.6 (`lemma:characterization`)**: for `1 ≤ k ≤ n`, `s_k^{(n)}` is irreplaceable
over `F` iff there exist `v, w : Fin n → F` on which all `s_j^{(n)}` (`1 ≤ j ≤ n`, `j ≠ k`)
agree while `s_k^{(n)}(v) ≠ s_k^{(n)}(w)`. -/
theorem lemma_characterization {F : Type*} [Field F] {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    IsIrreplaceable F n k ↔
      ∃ v w : Fin n → F,
        (∀ j ∈ Set.Icc 1 n, j ≠ k →
          MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) F j) =
            MvPolynomial.aeval w (MvPolynomial.esymm (Fin n) F j)) ∧
        MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) F k) ≠
          MvPolynomial.aeval w (MvPolynomial.esymm (Fin n) F k) := by
  rw [isIrreplaceable_def]
  refine ⟨fun h ↦ ?_, fun ⟨v, w, heq, hne⟩ ↦ ⟨hk1, hkn, fun A hA hsep ↦ ?_⟩⟩
  · have hnot : ¬ MvPolynomial.IsSymmSeparating (Fin n) F
        ((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' (Set.Icc 1 n \ {k})) := fun hsep ↦
      (h.2.2 (Set.Icc 1 n \ {k}) Set.sdiff_subset hsep).2 rfl
    rw [MvPolynomial.isSymmSeparating_iff] at hnot
    push Not at hnot
    have hsym_all : ∀ f ∈ (fun m ↦ MvPolynomial.esymm (Fin n) F m) '' (Set.Icc 1 n \ {k}),
        f.IsSymmetric := by
      rintro _ ⟨m, _, rfl⟩
      exact MvPolynomial.esymm_isSymmetric (Fin n) F m
    obtain ⟨v, w, hv, hnorb⟩ := hnot hsym_all
    refine ⟨v, w, fun j hj hjk ↦ hv _ ⟨j, ⟨hj, hjk⟩, rfl⟩, fun hkeq ↦ ?_⟩
    obtain ⟨π, hπ⟩ := (MvPolynomial.isSymmSeparating_iff.mp
      (MvPolynomial.isSymmSeparating_esymm_Icc F n)).2 v w fun _ ⟨j, hj, hfj⟩ ↦ by
        rw [← hfj]
        by_cases hjk : j = k
        · exact hjk ▸ hkeq
        · exact hv _ ⟨j, ⟨hj, hjk⟩, rfl⟩
    exact hnorb π hπ
  · by_contra hkA
    have heqA : ∀ f ∈ (fun m ↦ MvPolynomial.esymm (Fin n) F m) '' A,
        MvPolynomial.aeval v f = MvPolynomial.aeval w f := by
      rintro _ ⟨j, hjA, rfl⟩
      exact heq j (hA hjA) fun hjk ↦ hkA (hjk ▸ hjA)
    obtain ⟨π, hπ⟩ := (MvPolynomial.isSymmSeparating_iff.mp hsep).2 v w heqA
    exact hne (aeval_eq_of_isSymmetric_of_comp (MvPolynomial.esymm_isSymmetric (Fin n) F k) hπ)

/-- Unconstrained version of `lemma_characterization` keeping `1 ≤ k ∧ k ≤ n` in the
equivalence. -/
theorem isIrreplaceable_iff_exists {F : Type*} [Field F] {n k : ℕ} :
    IsIrreplaceable F n k ↔
      1 ≤ k ∧ k ≤ n ∧
        ∃ v w : Fin n → F,
          (∀ j ∈ Set.Icc 1 n, j ≠ k →
            MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) F j) =
              MvPolynomial.aeval w (MvPolynomial.esymm (Fin n) F j)) ∧
          MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) F k) ≠
            MvPolynomial.aeval w (MvPolynomial.esymm (Fin n) F k) := by
  refine ⟨fun h ↦ ?_, fun ⟨hk1, hkn, hex⟩ ↦ (lemma_characterization hk1 hkn).mpr hex⟩
  have hbounds : 1 ≤ k ∧ k ≤ n := by
    rw [isIrreplaceable_def] at h
    exact ⟨h.1, h.2.1⟩
  exact ⟨hbounds.1, hbounds.2, (lemma_characterization hbounds.1 hbounds.2).mp h⟩

private lemma coeff_prod_one_add_C_mul_X {R : Type*} [CommRing R] (s : Multiset R) (j : ℕ) :
    (s.map fun x : R ↦ 1 + C x * X).prod.coeff j = s.esymm j := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero]
    cases j with
    | zero => simp [Multiset.esymm_zero]
    | succ j =>
      simp only [coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      exact (Multiset.esymm_of_card_lt (Multiset.card_zero.symm ▸ Nat.succ_pos j)).symm
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    cases j with
    | zero =>
      simp [mul_coeff_zero, ih 0, Multiset.esymm_zero]
    | succ j =>
      have hmul : ((1 + C a * X) * (s.map fun x : R ↦ 1 + C x * X).prod).coeff (j + 1) =
          (s.map fun x : R ↦ 1 + C x * X).prod.coeff (j + 1) +
            a * (s.map fun x : R ↦ 1 + C x * X).prod.coeff j := by
        rw [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]
      rw [hmul, ih (j + 1), ih j, multiset_esymm_cons]

private lemma prod_one_add_C_mul_X_natDegree_le {R : Type*} [CommRing R] (s : Multiset R) :
    (s.map fun x : R ↦ 1 + C x * X).prod.natDegree ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hdeg1 : (1 + C a * X : R[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le a X).trans natDegree_X_le))
    calc
      ((1 + C a * X) * (s.map fun x : R ↦ 1 + C x * X).prod).natDegree
          ≤ (1 + C a * X).natDegree + (s.map fun x : R ↦ 1 + C x * X).prod.natDegree :=
        natDegree_mul_le
      _ ≤ 1 + s.card := Nat.add_le_add hdeg1 ih
      _ = s.card + 1 := add_comm 1 s.card

private lemma prod_one_add_C_mul_X_splits {F : Type*} [Field F] (s : Multiset F) :
    (s.map fun x : F ↦ 1 + C x * X).prod.Splits := by
  refine Splits.multisetProd fun p hp ↦ ?_
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hp
  by_cases hx : x = 0
  · subst hx
    simp
  · have hlin : 1 + C x * X = C x * (X - C (-x⁻¹)) := by
      rw [map_neg, sub_neg_eq_add, mul_add, ← map_mul, mul_inv_cancel₀ hx, map_one, add_comm]
    rw [hlin]
    exact (Splits.X_sub_C _).C_mul _

private lemma exists_vec_of_splits_coeff_zero {F : Type*} [Field F] {n : ℕ} {f : F[X]}
    (hdeg : f.natDegree ≤ n) (hc0 : f.coeff 0 = 1) (hsp : f.Splits) :
    ∃ v : Fin n → F, ∀ j : ℕ,
      MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) F j) = f.coeff j := by
  let s₀ : Multiset F := f.roots.map (fun r ↦ -r⁻¹)
  let s : Multiset F := s₀ + Multiset.replicate (n - f.natDegree) (0 : F)
  have hcard : s.card = n := by
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate,
      ← hsp.natDegree_eq_card_roots]
    exact Nat.add_sub_cancel' hdeg
  obtain ⟨v, hv⟩ := Sym.ofFn_surjective (⟨s, hcard⟩ : Sym F n)
  have hmap_v : Finset.univ.val.map v = s := by
    have hcoe := congrArg (fun sym : Sym F n ↦ (sym : Multiset F)) hv
    rw [Sym.coe_ofFn, List.ofFn_eq_map] at hcoe
    simpa [Finset.val_univ_fin, Multiset.map_coe] using hcoe
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    rw [h0, coeff_zero] at hc0
    exact zero_ne_one hc0
  have hroot_ne : ∀ r ∈ f.roots, r ≠ 0 := by
    intro r hr h0
    subst h0
    have hev : f.eval 0 = 0 := (mem_roots hf_ne).mp hr
    rw [← coeff_zero_eq_eval_zero, hc0] at hev
    exact one_ne_zero hev
  have hev0 : f.leadingCoeff * (f.roots.map fun r : F ↦ -r).prod = 1 := by
    have h := hsp.eval_eq_prod_roots (0 : F)
    simp only [zero_sub] at h
    rw [← coeff_zero_eq_eval_zero, hc0] at h
    exact h.symm
  have hprod_inv : (f.roots.map fun r : F ↦ -r⁻¹).prod *
      (f.roots.map fun r : F ↦ -r).prod = 1 := by
    rw [← Multiset.prod_map_mul]
    have h1 : f.roots.map (fun r : F ↦ -r⁻¹ * -r) = f.roots.map (fun _ ↦ (1 : F)) := by
      refine Multiset.map_congr rfl fun r hr ↦ ?_
      rw [neg_mul_neg, inv_mul_cancel₀ (hroot_ne r hr)]
    rw [h1, Multiset.map_const', Multiset.prod_replicate, one_pow]
  have hprod_ne : (f.roots.map fun r : F ↦ -r).prod ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hev0
    exact zero_ne_one hev0
  have hlc : f.leadingCoeff = (f.roots.map fun r : F ↦ -r⁻¹).prod :=
    mul_right_cancel₀ hprod_ne (hev0.trans hprod_inv.symm)
  have hprod_f : (s.map fun x : F ↦ 1 + C x * X).prod = f := by
    rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, map_zero, zero_mul,
      add_zero, Multiset.prod_replicate, one_pow, mul_one]
    have hs0 : (s₀.map fun x : F ↦ 1 + C x * X).prod =
        (f.roots.map fun r : F ↦ C (-r⁻¹) * (X - C r)).prod := by
      rw [Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [mul_sub, ← map_mul, neg_mul, inv_mul_cancel₀ (hroot_ne r hr)]
      simp only [map_neg, map_one, sub_neg_eq_add, add_comm]
    rw [hs0, Multiset.prod_map_mul]
    have hc : (f.roots.map fun r : F ↦ C (-r⁻¹)).prod = C f.leadingCoeff := by
      rw [hlc, map_multiset_prod, Multiset.map_map]
      rfl
    rw [hc]
    exact hsp.eq_prod_roots.symm
  refine ⟨v, fun j ↦ ?_⟩
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hmap_v, ← coeff_prod_one_add_C_mul_X s j,
    hprod_f]

/-- **Section 6 polynomial characterization**: `s_k^{(n)}` is irreplaceable over `F` iff there
exist split polynomials `f, g : F[X]` of degree at most `n` with constant term `1` whose
degree-`k` coefficients differ while all other coefficients coincide. -/
theorem isIrreplaceable_iff_exists_poly {F : Type*} [Field F] {n k : ℕ} :
    IsIrreplaceable F n k ↔
      ∃ f g : F[X], f.natDegree ≤ n ∧ g.natDegree ≤ n ∧
        f.coeff 0 = 1 ∧ g.coeff 0 = 1 ∧ f.Splits ∧ g.Splits ∧
        (∀ j, j ≠ k → f.coeff j = g.coeff j) ∧ f.coeff k ≠ g.coeff k := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hk1, hkn, v, w, heq, hne⟩ := isIrreplaceable_iff_exists.mp h
    let sv : Multiset F := Finset.univ.val.map v
    let sw : Multiset F := Finset.univ.val.map w
    let f : F[X] := (sv.map fun x : F ↦ 1 + C x * X).prod
    let g : F[X] := (sw.map fun x : F ↦ 1 + C x * X).prod
    have hcard_v : sv.card = n := by
      rw [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin]
    have hcard_w : sw.card = n := by
      rw [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin]
    refine ⟨f, g, hcard_v ▸ prod_one_add_C_mul_X_natDegree_le sv,
      hcard_w ▸ prod_one_add_C_mul_X_natDegree_le sw, ?_, ?_,
      prod_one_add_C_mul_X_splits sv, prod_one_add_C_mul_X_splits sw, fun j hjk ↦ ?_, ?_⟩
    · rw [coeff_prod_one_add_C_mul_X, Multiset.esymm_zero]
    · rw [coeff_prod_one_add_C_mul_X, Multiset.esymm_zero]
    · rw [coeff_prod_one_add_C_mul_X, coeff_prod_one_add_C_mul_X]
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · simp [Multiset.esymm_zero]
      · by_cases hjn : j ≤ n
        · have hjIcc : j ∈ Set.Icc 1 n := ⟨hj1, hjn⟩
          have hes := heq j hjIcc hjk
          simpa only [sv, sw, MvPolynomial.aeval_esymm_eq_multiset_esymm] using hes
        · have hlt : n < j := Nat.lt_of_not_ge hjn
          rw [Multiset.esymm_of_card_lt (hcard_v ▸ hlt),
            Multiset.esymm_of_card_lt (hcard_w ▸ hlt)]
    · rw [coeff_prod_one_add_C_mul_X, coeff_prod_one_add_C_mul_X]
      simpa only [sv, sw, MvPolynomial.aeval_esymm_eq_multiset_esymm] using hne
  · rintro ⟨f, g, hfd, hgd, hfc0, hgc0, hfsp, hgsp, heq, hne⟩
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0
      exact hne (hfc0.trans hgc0.symm)
    have hkn : k ≤ n := by
      by_contra hlt
      have hnk : n < k := Nat.lt_of_not_ge hlt
      have hfk : f.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (hfd.trans_lt hnk)
      have hgk : g.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (hgd.trans_lt hnk)
      exact hne (hfk.trans hgk.symm)
    obtain ⟨v, hv⟩ := exists_vec_of_splits_coeff_zero hfd hfc0 hfsp
    obtain ⟨w, hw⟩ := exists_vec_of_splits_coeff_zero hgd hgc0 hgsp
    refine (lemma_characterization hk1 hkn).mpr ⟨v, w, fun j _ hjk ↦ ?_, ?_⟩
    · rw [hv j, hw j]
      exact heq j hjk
    · rw [hv k, hw k]
      exact hne

/-- Generating-polynomial characterization over a finite field `F`: `IsIrreplaceable F n k` iff
there exist `O, P : OrbitWeight F n` whose `genPoly` polynomials agree on all degrees `≠ k`
and differ at degree `k`. -/
theorem isIrreplaceable_iff_exists_genPoly {F : Type*} [Field F] [Finite F] {n k : ℕ} :
    IsIrreplaceable F n k ↔
      1 ≤ k ∧ k ≤ n ∧
        ∃ O P : OrbitWeight F n,
          (∀ j ∈ Set.Icc 1 n, j ≠ k → (genPoly O).coeff j = (genPoly P).coeff j) ∧
          (genPoly O).coeff k ≠ (genPoly P).coeff k := by
  rw [isIrreplaceable_iff_exists]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, w, heq, hne⟩
    refine ⟨orbitWeightOfVec v, orbitWeightOfVec w, fun j hj hjk ↦ ?_, ?_⟩
    · simp only [coeff_genPoly, orbitEsymm_orbitWeightOfVec]
      exact heq j hj hjk
    · simp only [coeff_genPoly, orbitEsymm_orbitWeightOfVec]
      exact hne
  · rintro ⟨O, P, heq, hne⟩
    refine ⟨orbitWeightRep O, orbitWeightRep P, fun j hj hjk ↦ ?_, ?_⟩
    · rw [aeval_esymm_orbitWeightRep, aeval_esymm_orbitWeightRep, ← coeff_genPoly,
        ← coeff_genPoly]
      exact heq j hj hjk
    · rw [aeval_esymm_orbitWeightRep, aeval_esymm_orbitWeightRep, ← coeff_genPoly,
        ← coeff_genPoly]
      exact hne

end Characterization

section PowerAndMinimality

open Polynomial

/-- **Lemma 4.7 (`lemma:irreplaceable for all`)**: if `s_k^{(n)}` is irreplaceable over `F`, then
`s_{p^j k}^{(m)}` is irreplaceable over `F` for all `j ≥ 0` and `m ≥ p^j n`. -/
theorem lemma_irreplaceable_for_all {F : Type*} [Field F] [Finite F] {n k : ℕ}
    (hk : IsIrreplaceable F n k) (j : ℕ) {m : ℕ} (hm : cardPrime F ^ j * n ≤ m) :
    IsIrreplaceable F m (cardPrime F ^ j * k) := by
  have _ : CharP F (cardPrime F) := charP_cardPrime F
  have _ : Fact (cardPrime F).Prime := ⟨prime_cardPrime F⟩
  obtain ⟨f₀, g₀, hf0d, hg0d, hf0c, hg0c, hf0sp, hg0sp, heq0, hne0⟩ :=
    isIrreplaceable_iff_exists_poly.mp hk
  let qpow : ℕ := cardPrime F ^ j
  have hqpow_pos : 0 < qpow := pow_pos (prime_cardPrime F).pos j
  let f : F[X] := f₀ ^ qpow
  let g : F[X] := g₀ ^ qpow
  have hcoeff_pow : ∀ (h : F[X]) (i : ℕ),
      (h ^ qpow).coeff i =
        if qpow ∣ i then iterateFrobenius F (cardPrime F) j (h.coeff (i / qpow)) else 0 := by
    intro h i
    rw [← Polynomial.map_iterateFrobenius_expand (R := F) (p := cardPrime F) h j, coeff_map,
      Polynomial.coeff_expand hqpow_pos]
    split_ifs <;> simp
  refine isIrreplaceable_iff_exists_poly.mpr
    ⟨f, g, (natDegree_pow_le.trans (Nat.mul_le_mul_left qpow hf0d)).trans hm,
      (natDegree_pow_le.trans (Nat.mul_le_mul_left qpow hg0d)).trans hm, ?_, ?_,
      hf0sp.pow qpow, hg0sp.pow qpow, fun i hik ↦ ?_, ?_⟩
  · rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hf0c, one_pow]
  · rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hg0c, one_pow]
  · rw [hcoeff_pow f₀ i, hcoeff_pow g₀ i]
    split_ifs with hdvd
    · have hdiv_ne : i / qpow ≠ k := fun hdiv ↦ hik (by
        rw [← hdiv, Nat.mul_div_cancel' hdvd])
      rw [heq0 (i / qpow) hdiv_ne]
    · rfl
  · have hdvd : qpow ∣ qpow * k := dvd_mul_right qpow k
    change (f₀ ^ qpow).coeff (qpow * k) ≠ (g₀ ^ qpow).coeff (qpow * k)
    rw [hcoeff_pow f₀ (qpow * k), hcoeff_pow g₀ (qpow * k)]
    simp only [hdvd, ↓reduceIte, Nat.mul_div_cancel_left k hqpow_pos]
    intro hfro
    exact hne0 (iterateFrobenius_inj F (cardPrime F) j hfro)

/-- **Corollary 4.8 (`cor:minimality`)**: if `s_k^{(k)}` is irreplaceable over `F` for every
`1 ≤ k ≤ Nat.card F - 1`, then for every `n : ℕ`, the separating set
`{ s_m^{(n)} | m ∈ sepEsymmIndices F n }` given by `thm_main` is minimal with respect to
inclusion. -/
theorem cor_minimality (F : Type*) [Field F] [Finite F]
    (hdiag : ∀ k ∈ Set.Icc 1 (Nat.card F - 1), IsIrreplaceable F k k) (n : ℕ) :
    MvPolynomial.IsSymmMinimalSeparating (Fin n) F
      ((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' sepEsymmIndices F n) := by
  refine MvPolynomial.isSymmMinimalSeparating_iff_sdiff_singleton.mpr ⟨thm_main F n, ?_⟩
  rintro _ ⟨m, hm, rfl⟩ hsep
  obtain ⟨j, hj, k, rfl, hmn⟩ := (mem_sepEsymmIndices_iff F).mp hm
  have hirr : IsIrreplaceable F n (j * cardPrime F ^ k) := by
    rw [mul_comm]
    exact lemma_irreplaceable_for_all (hdiag j hj) k (by simpa [mul_comm] using hmn)
  have himg : ((fun t ↦ MvPolynomial.esymm (Fin n) F t) ''
        (sepEsymmIndices F n \ {j * cardPrime F ^ k})) =
      ((fun t ↦ MvPolynomial.esymm (Fin n) F t) '' sepEsymmIndices F n) \
        {MvPolynomial.esymm (Fin n) F (j * cardPrime F ^ k)} := by
    ext p
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ⟨ht, htn⟩, rfl⟩
      refine ⟨⟨t, ht, rfl⟩, fun heq ↦ htn ?_⟩
      have htIcc : t ∈ Set.Icc 0 n :=
        ⟨Nat.zero_le t, (sepEsymmIndices_subset_Icc F n ht).2⟩
      have hmIcc : j * cardPrime F ^ k ∈ Set.Icc 0 n :=
        ⟨Nat.zero_le _, (sepEsymmIndices_subset_Icc F n hm).2⟩
      exact esymm_injOn_Icc (R := F) n htIcc hmIcc heq
    · rintro ⟨⟨t, ht, rfl⟩, hne⟩
      exact ⟨t, ⟨ht, fun htm ↦ hne (congrArg _ htm)⟩, rfl⟩
  rw [← himg] at hsep
  rw [isIrreplaceable_def] at hirr
  have hmem := hirr.2.2 (sepEsymmIndices F n \ {j * cardPrime F ^ k})
    (Set.sdiff_subset.trans (sepEsymmIndices_subset_Icc F n)) hsep
  exact hmem.2 rfl

end PowerAndMinimality

section SufficientConditions

open Polynomial

/-- **Subsection 4.2 (`subsec:k|p-1`)**: if `k ∣ Nat.card F - 1`, then `s_k^{(k)}` is
irreplaceable over `F`. -/
theorem isIrreplaceable_of_dvd_card_sub_one {F : Type*} [Field F] [Finite F] {k : ℕ}
    (hdvd : k ∣ Nat.card F - 1) :
    IsIrreplaceable F k k := by
  let _ := Fintype.ofFinite F
  have hq : 1 < Nat.card F := one_lt_natCard F
  have hq1_pos : 0 < Nat.card F - 1 := Nat.sub_pos_of_lt hq
  have hk_ne : k ≠ 0 := fun h0 ↦ by
    subst h0
    rw [zero_dvd_iff] at hdvd
    omega
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk_ne
  obtain ⟨t, ht⟩ := hdvd
  have hsplits_q : (X ^ Nat.card F - X : F[X]).Splits := by
    rw [splits_iff_card_roots]
    have hroots : (X ^ Nat.card F - X : F[X]).roots = Finset.univ.val := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.roots_X_pow_card_sub_X F
    rw [hroots, ← Finset.card_def, Finset.card_univ, ← Nat.card_eq_fintype_card,
      natDegree_X_pow_sub_X hq]
  have hfac_X : (X ^ Nat.card F - X : F[X]) = X * (X ^ (Nat.card F - 1) - 1) := by
    have hpow : X * X ^ (Nat.card F - 1) = (X ^ Nat.card F : F[X]) := by
      conv_rhs => rw [← Nat.sub_add_cancel hq.le, pow_succ']
    rw [mul_sub, mul_one, hpow]
  have hsplits_q1 : (X ^ (Nat.card F - 1) - 1 : F[X]).Splits := by
    rw [hfac_X, splits_X_mul] at hsplits_q
    exact hsplits_q
  have hq1_ne : (X ^ (Nat.card F - 1) - 1 : F[X]) ≠ 0 := by
    intro h0
    have hev := congrArg (eval (0 : F)) h0
    rw [eval_sub, eval_pow, eval_X, eval_one, zero_pow hq1_pos.ne', zero_sub, eval_zero] at hev
    exact zero_ne_one (neg_eq_zero.mp hev).symm
  have hdvd_poly : (X ^ k - 1 : F[X]) ∣ X ^ (Nat.card F - 1) - 1 := by
    have hsub := sub_dvd_pow_sub_pow (X ^ k) (1 : F[X]) t
    rw [← pow_mul, ← ht, one_pow] at hsub
    exact hsub
  have hsplits_k : (1 - X ^ k : F[X]).Splits := by
    have h : (X ^ k - 1 : F[X]).Splits := hsplits_q1.of_dvd hq1_ne hdvd_poly
    rw [← neg_sub (X ^ k : F[X]) 1, splits_neg_iff]
    exact h
  refine isIrreplaceable_iff_exists_poly.mpr ⟨1 - X ^ k, 1, ?_, by simp, ?_, by simp,
    hsplits_k, Splits.one, fun j hjk ↦ ?_, ?_⟩
  · exact (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_X_pow_le k))
  · simp [coeff_X_pow, hk_ne.symm]
  · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simp [coeff_X_pow, hk_ne.symm]
    · simp [coeff_one, coeff_X_pow, hj_pos.ne', hjk]
  · simp [coeff_one, coeff_X_pow, hk_ne]

private lemma add_choose_mul_factorial (a k : ℕ) :
    (a + k).choose k * Nat.factorial k = ∏ j ∈ Finset.range k, (a + 1 + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ, ← mul_assoc, ← Nat.add_assoc a k 1,
      ← Nat.add_one_mul_choose_eq (a + k) k]
    ring

private lemma prod_Ico_add_gt {q k : ℕ} (hq : 1 < q) (hk : 3 ≤ k) :
    q ^ (k - 2) * (q + ∑ j ∈ Finset.Ico 1 k, j) < ∏ j ∈ Finset.Ico 1 k, (q + j) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hsum : ∑ j ∈ Finset.Ico 1 3, j = 3 := by decide
    have hprod : ∏ j ∈ Finset.Ico 1 3, (q + j) = (q + 1) * (q + 2) := by
      rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.prod_pair (by decide)]
    rw [hsum, hprod, show (3 - 2 : ℕ) = 1 by decide, pow_one]
    nlinarith
  | succ k hk ih =>
    have hco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : k ∉ Finset.Ico 1 k := by simp
    rw [hco, Finset.sum_insert hnot, Finset.prod_insert hnot, mul_comm (q + k)]
    have hsum_pos : 0 < ∑ j ∈ Finset.Ico 1 k, j := by
      refine Finset.sum_pos (fun j hj ↦ (Finset.mem_Ico.mp hj).1) ⟨1, ?_⟩
      simp [show 1 < k by omega]
    have hpow : q ^ (k + 1 - 2) = q ^ (k - 2) * q := by
      rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]
    rw [hpow, mul_assoc]
    have hmul : q ^ (k - 2) * (q * (q + (k + ∑ j ∈ Finset.Ico 1 k, j))) <
        (q ^ (k - 2) * (q + ∑ j ∈ Finset.Ico 1 k, j)) * (q + k) := by
      rw [mul_assoc (q ^ (k - 2))]
      refine Nat.mul_lt_mul_of_pos_left ?_ (pow_pos (by omega) _)
      nlinarith
    exact hmul.trans (Nat.mul_lt_mul_of_pos_right ih (by omega))

private lemma factorial_mul_pow_lt_choose {q k : ℕ} (hq1 : 1 < q) (hk1 : 1 ≤ k)
    (hq : Nat.factorial k - k + 1 ≤ q) :
    q ^ (k - 1) < (q + k - 1).choose k := by
  have hdesc : (q + k - 1).choose k * Nat.factorial k = ∏ j ∈ Finset.range k, (q + j) := by
    have hq_sub : q + k - 1 = (q - 1) + k := by omega
    rw [hq_sub, add_choose_mul_factorial]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    omega
  suffices h : Nat.factorial k * q ^ (k - 1) < ∏ j ∈ Finset.range k, (q + j) by
    rw [← hdesc, mul_comm (Nat.factorial k) _] at h
    exact Nat.lt_of_mul_lt_mul_right h
  rcases Nat.lt_trichotomy k 2 with hk_lt | rfl | hk_gt
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    simp [hq1]
  · simp only [Nat.factorial_two, show (2 - 1 : ℕ) = 1 by decide, pow_one,
      Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero]
    nlinarith
  · have hk3 : 3 ≤ k := hk_gt
    have hrange : Finset.range k = insert 0 (Finset.Ico 1 k) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0_not : (0 : ℕ) ∉ Finset.Ico 1 k := by simp
    rw [hrange, Finset.prod_insert h0_not, add_zero]
    have hsum_ge : k - 1 ≤ ∑ j ∈ Finset.Ico 1 k, j := by
      have h12 : ({1, k - 1} : Finset ℕ) ⊆ Finset.Ico 1 k := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      calc
        k - 1 ≤ 1 + (k - 1) := Nat.le_add_left _ _
        _ = ∑ j ∈ ({1, k - 1} : Finset ℕ), j := by
          rw [Finset.sum_pair (by omega)]
        _ ≤ ∑ j ∈ Finset.Ico 1 k, j := Finset.sum_le_sum_of_subset h12
    have hfac_ge : k ≤ Nat.factorial k := by
      calc
        k = k * 1 := (mul_one k).symm
        _ ≤ k * Nat.factorial (k - 1) := Nat.mul_le_mul_left k (Nat.factorial_pos _)
        _ = Nat.factorial k := by
          conv_rhs => rw [← Nat.sub_add_cancel hk1, Nat.factorial_succ, Nat.sub_add_cancel hk1]
    have hq_ge : Nat.factorial k ≤ q + ∑ j ∈ Finset.Ico 1 k, j := by omega
    have hpow_ge : q ^ (k - 2) * Nat.factorial k < ∏ j ∈ Finset.Ico 1 k, (q + j) :=
      (Nat.mul_le_mul_left _ hq_ge).trans_lt (prod_Ico_add_gt hq1 hk3)
    have hmul := Nat.mul_lt_mul_of_pos_left hpow_ge (lt_trans zero_lt_one hq1)
    have hpow_eq : q * (q ^ (k - 2) * Nat.factorial k) = Nat.factorial k * q ^ (k - 1) := by
      have h : q * q ^ (k - 2) = q ^ (k - 1) := by
        rw [← pow_succ', show (k - 2) + 1 = k - 1 by omega]
      rw [← mul_assoc, h, mul_comm]
    rwa [hpow_eq] at hmul

/-- **Subsection 4.3**: for any `k ≥ 1` and any finite field `F` with
`Nat.card F ≥ k! - k + 1`, `s_k^{(k)}` is irreplaceable over `F`. -/
theorem isIrreplaceable_of_factorial_le_card {F : Type*} [Field F] [Finite F] {k : ℕ}
    (hk1 : 1 ≤ k) (hq : Nat.factorial k - k + 1 ≤ Nat.card F) :
    IsIrreplaceable F k k := by
  let Ω := Quotient (MulAction.orbitRel (Equiv.Perm (Fin k))ᵈᵐᵃ (Fin k → F))
  let Φ : Ω → (Fin (k - 1) → F) := Quotient.lift
    (fun v i ↦ MvPolynomial.aeval v (MvPolynomial.esymm (Fin k) F (i.1 + 1)))
    fun v w h ↦ by
      obtain ⟨g, hg⟩ := (MulAction.orbitRel_apply (G := (Equiv.Perm (Fin k))ᵈᵐᵃ)).mp h
      ext i
      symm
      refine aeval_eq_of_isSymmetric_of_comp
        (MvPolynomial.esymm_isSymmetric (Fin k) F (i.1 + 1)) (π := DomMulAct.mk.symm g)
        (funext fun x ↦ ?_)
      simpa [DomMulAct.smul_apply] using congrFun hg x
  have hlt : Nat.card (Fin (k - 1) → F) < Nat.card Ω := by
    rw [Nat.card_fun, Nat.card_fin, Equiv.Perm.natCard_orbitRelQuotient_domMulAct]
    exact factorial_mul_pow_lt_choose (one_lt_natCard F) hk1 hq
  let _ : Fintype Ω := @Fintype.ofFinite Ω (Finite.of_surjective _ Quotient.mk_surjective)
  let _ := Fintype.ofFinite (Fin (k - 1) → F)
  have hflt : Fintype.card (Fin (k - 1) → F) < Fintype.card Ω := by
    simpa only [Nat.card_eq_fintype_card] using hlt
  obtain ⟨q₁, q₂, hqne, hΦeq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hflt
  induction q₁ using Quotient.inductionOn with
  | h v =>
    induction q₂ using Quotient.inductionOn with
    | h w =>
      have heq : ∀ j ∈ Set.Icc 1 k, j ≠ k →
          MvPolynomial.aeval v (MvPolynomial.esymm (Fin k) F j) =
            MvPolynomial.aeval w (MvPolynomial.esymm (Fin k) F j) := by
        intro j hj hjk
        have hjlt : j - 1 < k - 1 := by
          have := hj.1
          have := hj.2
          omega
        have hi := congrFun hΦeq ⟨j - 1, hjlt⟩
        have hj_eq : (j - 1) + 1 = j := Nat.sub_add_cancel hj.1
        simpa only [Φ, Quotient.lift_mk, hj_eq] using hi
      have hne : MvPolynomial.aeval v (MvPolynomial.esymm (Fin k) F k) ≠
          MvPolynomial.aeval w (MvPolynomial.esymm (Fin k) F k) := by
        intro hkeq
        apply hqne
        have hsep : ∃ π : Equiv.Perm (Fin k), v ∘ ⇑π = w := by
          refine (MvPolynomial.isSymmSeparating_iff.mp
            (MvPolynomial.isSymmSeparating_esymm_Icc F k)).2 v w ?_
          rintro _ ⟨j, hj, rfl⟩
          by_cases hjk : j = k
          · exact hjk ▸ hkeq
          · exact heq j hj hjk
        obtain ⟨π, hπ⟩ := hsep
        refine Quotient.sound ((MulAction.orbitRel_apply (G := (Equiv.Perm (Fin k))ᵈᵐᵃ)).mpr
          ⟨DomMulAct.mk π⁻¹, funext fun i ↦ ?_⟩)
        simpa [DomMulAct.smul_apply] using (congrFun hπ (π⁻¹ i)).symm
      exact (lemma_characterization hk1 le_rfl).mpr ⟨v, w, heq, hne⟩

/-- Specialization of `isIrreplaceable_of_factorial_le_card` at `k = 3`: `s_3^{(3)}` is
irreplaceable over every finite field `F` with `Nat.card F ≥ 4`. -/
theorem isIrreplaceable_three_of_four_le_card {F : Type*} [Field F] [Finite F]
    (hq : 4 ≤ Nat.card F) :
    IsIrreplaceable F 3 3 :=
  isIrreplaceable_of_factorial_le_card (by decide) hq

end SufficientConditions

section DistanceFromMinimal

/-- Minimum cardinality of a finite symmetric separating set in `F[x_1, ..., x_n]^{S_n}`. -/
@[expose] noncomputable def minSeparatingCard (F : Type*) [Field F] (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ T : Set (MvPolynomial (Fin n) F),
    T.Finite ∧ MvPolynomial.IsSymmSeparating (Fin n) F T ∧ T.ncard = k}

/-- Definitional unfolding of `minSeparatingCard`. -/
theorem minSeparatingCard_def (F : Type*) [Field F] (n : ℕ) :
    minSeparatingCard F n =
      sInf {k : ℕ | ∃ T : Set (MvPolynomial (Fin n) F),
        T.Finite ∧ MvPolynomial.IsSymmSeparating (Fin n) F T ∧ T.ncard = k} := rfl

section KLRBridge
open scoped MvPolynomial.PermAction

/-- Exact formula `minSeparatingCard F n = Nat.clog (Nat.card F) ((Nat.card F + n - 1).choose n)`
via the Kemper–Lopatin–Reimers theorem (`FiniteField.sInf_ncard_isSeparating_eq_clog`). -/
theorem minSeparatingCard_eq_clog (F : Type*) [Field F] [Finite F] (n : ℕ) :
    minSeparatingCard F n =
      Nat.clog (Nat.card F) ((Nat.card F + n - 1).choose n) := by
  have _ : Finite (Equiv.Perm (Fin n))ᵈᵐᵃ := Finite.of_equiv _ DomMulAct.mk
  have hklr := FiniteField.sInf_ncard_isSeparating_eq_clog (F := F) (ι := Fin n)
    (G := (Equiv.Perm (Fin n))ᵈᵐᵃ)
    (fun g v f ↦ MvPolynomial.PermAction.aeval_domMulAct_smul g v f)
  have hset :
      {k : ℕ | ∃ T : Set (MvPolynomial (Fin n) F),
        T.Finite ∧ MvPolynomial.IsSymmSeparating (Fin n) F T ∧ T.ncard = k} =
      {k : ℕ | ∃ T : Set (MvPolynomial (Fin n) F), T.Finite ∧
        T ⊆ (FixedPoints.subalgebra F (MvPolynomial (Fin n) F)
          (Equiv.Perm (Fin n))ᵈᵐᵃ : Set (MvPolynomial (Fin n) F)) ∧
        MulAction.IsSeparating (Equiv.Perm (Fin n))ᵈᵐᵃ
          (fun (v : Fin n → F) (f : MvPolynomial (Fin n) F) ↦ MvPolynomial.aeval v f) T ∧
        T.ncard = k} := by
    ext k
    refine ⟨?_, ?_⟩
    · rintro ⟨T, hTfin, hTsep, rfl⟩
      rw [MvPolynomial.isSymmSeparating_iff_isSeparating] at hTsep
      refine ⟨T, hTfin, fun f hfT ↦ ?_, hTsep.2, rfl⟩
      exact (MvPolynomial.PermAction.mem_fixedPoints_subalgebra_domMulAct_iff f).mpr
        (hTsep.1 f hfT)
    · rintro ⟨T, hTfin, hTsub, hTsep, rfl⟩
      refine ⟨T, hTfin,
        MvPolynomial.isSymmSeparating_iff_isSeparating.mpr ⟨fun f hfT ↦ ?_, hTsep⟩, rfl⟩
      exact (MvPolynomial.PermAction.mem_fixedPoints_subalgebra_domMulAct_iff f).mp (hTsub hfT)
  rw [minSeparatingCard_def, hset, hklr, Equiv.Perm.natCard_orbitRelQuotient_domMulAct]

end KLRBridge

/-- Difference `d_q(n) = |[n]_q| - minSeparatingCard F n` between the separating set of `thm_main`
and the minimum possible cardinality of a symmetric separating set. -/
@[expose] noncomputable def distanceFromMinimal (F : Type*) [Field F] (n : ℕ) : ℕ :=
  (sepEsymmIndices F n).ncard - minSeparatingCard F n

/-- Definitional unfolding of `distanceFromMinimal`. -/
theorem distanceFromMinimal_def (F : Type*) [Field F] (n : ℕ) :
    distanceFromMinimal F n =
      (sepEsymmIndices F n).ncard - minSeparatingCard F n := rfl

private lemma ncard_image_esymm_sepEsymmIndices (F : Type*) [Field F] [Finite F] (n : ℕ) :
    ((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' sepEsymmIndices F n).ncard =
      (sepEsymmIndices F n).ncard := by
  refine (esymm_injOn_Icc (R := F) n |>.mono ?_).ncard_image
  intro m hm
  exact ⟨Nat.zero_le m, (sepEsymmIndices_subset_Icc F n hm).2⟩

/-- `minSeparatingCard F n ≤ (sepEsymmIndices F n).ncard`. -/
theorem minSeparatingCard_le_ncard_sepEsymmIndices (F : Type*) [Field F] [Finite F] (n : ℕ) :
    minSeparatingCard F n ≤ (sepEsymmIndices F n).ncard := by
  let T : Set (MvPolynomial (Fin n) F) :=
    (fun m ↦ MvPolynomial.esymm (Fin n) F m) '' sepEsymmIndices F n
  have hT_fin : T.Finite := (sepEsymmIndices_finite F n).image _
  rw [minSeparatingCard_def, ← ncard_image_esymm_sepEsymmIndices F n]
  exact Nat.sInf_le ⟨T, hT_fin, thm_main F n, rfl⟩

/-- Exact cardinality of `sepEsymmIndices F n` over a prime field (`Nat.card F = cardPrime F`)
for `1 ≤ n`: `Nat.log p n * (p - 1) + n / p ^ Nat.log p n`. -/
theorem ncard_sepEsymmIndices_prime (F : Type*) [Field F] [Finite F]
    (hp : Nat.card F = cardPrime F) {n : ℕ} (hn : 1 ≤ n) :
    (sepEsymmIndices F n).ncard =
      Nat.log (cardPrime F) n * (cardPrime F - 1) +
        n / cardPrime F ^ Nat.log (cardPrime F) n := by
  classical
  let p : ℕ := cardPrime F
  have hp1 : 1 < p := one_lt_cardPrime F
  have hp_pos : 0 < p := Nat.zero_lt_of_lt hp1
  let k₀ : ℕ := Nat.log p n
  let m₀ : ℕ := n / p ^ k₀
  have hpow_le : p ^ k₀ ≤ n := Nat.pow_log_le_self p (Nat.pos_iff_ne_zero.mp hn)
  have hlt_pow : n < p ^ (k₀ + 1) := Nat.lt_pow_succ_log_self hp1 n
  have hm0_ge : 1 ≤ m₀ := Nat.div_pos hpow_le (pow_pos hp_pos k₀)
  have hm0_lt : m₀ < p := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp_pos k₀), ← pow_succ']
    exact hlt_pow
  let S₁ : Finset (ℕ × ℕ) := Finset.Icc 1 (p - 1) ×ˢ Finset.range k₀
  let S₂ : Finset (ℕ × ℕ) := Finset.Icc 1 m₀ ×ˢ {k₀}
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    rintro ⟨j, k⟩ h1 h2
    simp only [S₁, S₂, Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at h1 h2
    omega
  let φ : ℕ × ℕ → ℕ := fun jk ↦ jk.1 * p ^ jk.2
  have hinj : Set.InjOn φ (S₁ ∪ S₂ : Finset (ℕ × ℕ)) := by
    rintro ⟨j₁, k₁⟩ h1 ⟨j₂, k₂⟩ h2 heq
    have hj_lt : ∀ jk ∈ (S₁ ∪ S₂ : Finset (ℕ × ℕ)), 1 ≤ jk.1 ∧ jk.1 < p := by
      rintro ⟨j, k⟩ hjk
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_product, Finset.mem_Icc] at hjk
      rcases hjk with ⟨⟨hj1, hjp⟩, _⟩ | ⟨⟨hj1, hjm⟩, _⟩ <;> omega
    have h1j := hj_lt (j₁, k₁) h1
    have h2j := hj_lt (j₂, k₂) h2
    have hndvd₁ : ¬ p ∣ j₁ := Nat.not_dvd_of_pos_of_lt h1j.1 h1j.2
    have hndvd₂ : ¬ p ∣ j₂ := Nat.not_dvd_of_pos_of_lt h2j.1 h2j.2
    have hk_eq : k₁ = k₂ := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hdvd : p ∣ j₁ := by
          have hpow : p ∣ j₂ * p ^ (k₂ - k₁) :=
            dvd_mul_of_dvd_right (dvd_pow_self p (Nat.sub_ne_zero_of_lt hlt)) j₂
          have hmul : j₁ * p ^ k₁ = (j₂ * p ^ (k₂ - k₁)) * p ^ k₁ := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]
            exact heq
          exact (Nat.mul_right_cancel (pow_pos hp_pos k₁) hmul) ▸ hpow
        exact hndvd₁ hdvd
      · have hdvd : p ∣ j₂ := by
          have hpow : p ∣ j₁ * p ^ (k₁ - k₂) :=
            dvd_mul_of_dvd_right (dvd_pow_self p (Nat.sub_ne_zero_of_lt hgt)) j₁
          have hmul : j₂ * p ^ k₂ = (j₁ * p ^ (k₁ - k₂)) * p ^ k₂ := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hgt.le]
            exact heq.symm
          exact (Nat.mul_right_cancel (pow_pos hp_pos k₂) hmul) ▸ hpow
        exact hndvd₂ hdvd
    subst hk_eq
    have hj_eq : j₁ = j₂ := Nat.mul_right_cancel (pow_pos hp_pos k₁) heq
    exact Prod.ext hj_eq rfl
  have himg : ((S₁ ∪ S₂).image φ : Set ℕ) = sepEsymmIndices F n := by
    ext x
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_union, S₁, S₂,
      Finset.mem_product, Finset.mem_Icc, Finset.mem_range, Finset.mem_singleton,
      mem_sepEsymmIndices_iff, hp]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨j, k⟩, hjk, rfl⟩
      rcases hjk with ⟨⟨hj1, hjp⟩, hk_lt⟩ | ⟨⟨hj1, hjm⟩, rfl⟩
      · refine ⟨j, ⟨hj1, hjp⟩, k, rfl, ?_⟩
        calc
          j * p ^ k ≤ (p - 1) * p ^ k := Nat.mul_le_mul_right _ hjp
          _ ≤ p * p ^ k := Nat.mul_le_mul_right _ (Nat.sub_le p 1)
          _ = p ^ (k + 1) := (pow_succ' p k).symm
          _ ≤ p ^ k₀ := Nat.pow_le_pow_right hp_pos hk_lt
          _ ≤ n := hpow_le
      · refine ⟨j, ⟨hj1, by omega⟩, k₀, rfl, ?_⟩
        exact (Nat.le_div_iff_mul_le (pow_pos hp_pos k₀)).mp hjm
    · rintro ⟨j, ⟨hj1, hjp⟩, k, rfl, hxn⟩
      change j * p ^ k ≤ n at hxn
      rcases lt_trichotomy k k₀ with hk_lt | rfl | hk_gt
      · exact ⟨(j, k), Or.inl ⟨⟨hj1, hjp⟩, hk_lt⟩, rfl⟩
      · exact ⟨(j, k₀), Or.inr ⟨⟨hj1, (Nat.le_div_iff_mul_le (pow_pos hp_pos k₀)).mpr hxn⟩,
          rfl⟩, rfl⟩
      · exfalso
        have h1 : n < p ^ (k₀ + 1) := hlt_pow
        have h2 : p ^ (k₀ + 1) ≤ p ^ k := Nat.pow_le_pow_right hp_pos hk_gt
        have h3 : p ^ k ≤ j * p ^ k := Nat.le_mul_of_pos_left _ hj1
        omega
  rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj,
    Finset.card_union_of_disjoint hdisj]
  simp only [S₁, S₂, Finset.card_product, Nat.card_Icc, Finset.card_range, Finset.card_singleton,
    Nat.add_sub_cancel, mul_one]
  ring

private lemma factorial_pred_le_mul_pow {p m : ℕ} (hm1 : 1 ≤ m) (hmp : m ≤ p - 1) :
    Nat.factorial (p - 1) ≤ m ^ (p - 1) * p ^ (p - 1 - m) := by
  have hfac : Nat.factorial (p - 1) = ∏ i ∈ Finset.Icc 1 (p - 1), i := by
    rw [← Finset.prod_Ico_id_eq_factorial (p - 1)]
    congr 1
  have hpart : Finset.Icc 1 (p - 1) = Finset.Icc 1 m ∪ Finset.Ioc m (p - 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Ioc m (p - 1)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hi1 hi2
    omega
  rw [hfac, hpart, Finset.prod_union hdisj]
  have h1 : ∏ i ∈ Finset.Icc 1 m, i ≤ m ^ m := by
    calc
      ∏ i ∈ Finset.Icc 1 m, i ≤ ∏ _i ∈ Finset.Icc 1 m, m :=
        Finset.prod_le_prod fun i hi ↦ (Finset.mem_Icc.mp hi).2
      _ = m ^ m := by simp [Finset.prod_const, Nat.card_Icc]
  have h2 : ∏ i ∈ Finset.Ioc m (p - 1), i ≤ (m * p) ^ (p - 1 - m) := by
    calc
      ∏ i ∈ Finset.Ioc m (p - 1), i ≤ ∏ _i ∈ Finset.Ioc m (p - 1), (m * p) := by
        refine Finset.prod_le_prod fun i hi ↦ ?_
        have hip : i ≤ p - 1 := (Finset.mem_Ioc.mp hi).2
        have hpm : p ≤ m * p := Nat.le_mul_of_pos_left p hm1
        omega
      _ = (m * p) ^ (p - 1 - m) := by
        simp [Finset.prod_const, Nat.card_Ioc]
  calc
    (∏ i ∈ Finset.Icc 1 m, i) * ∏ i ∈ Finset.Ioc m (p - 1), i
        ≤ m ^ m * (m * p) ^ (p - 1 - m) := Nat.mul_le_mul h1 h2
    _ = (m ^ m * m ^ (p - 1 - m)) * p ^ (p - 1 - m) := by
      rw [mul_pow, ← mul_assoc]
    _ = m ^ (p - 1) * p ^ (p - 1 - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hmp]

/-- **Proposition 4.13 (`prop:d(n)`)**: for any prime field `F` (`Nat.card F = cardPrime F`) and
any `n : ℕ`, `distanceFromMinimal F n ≤ cardPrime F - 2`. -/
theorem prop_distanceFromMinimal_le (F : Type*) [Field F] [Finite F]
    (hp : Nat.card F = cardPrime F) (n : ℕ) :
    distanceFromMinimal F n ≤ cardPrime F - 2 := by
  set p : ℕ := cardPrime F
  have hp1 : 1 < p := one_lt_cardPrime F
  have hp2 : 2 ≤ p := hp1
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hemp : sepEsymmIndices F 0 = ∅ :=
      Set.eq_empty_of_subset (sepEsymmIndices_subset_Icc F 0) (by simp)
    rw [distanceFromMinimal_def, hemp, Set.ncard_empty, Nat.zero_sub]
    exact Nat.zero_le _
  · rw [distanceFromMinimal_def, ncard_sepEsymmIndices_prime F hp hn_pos,
      minSeparatingCard_eq_clog, hp]
    change Nat.log p n * (p - 1) + n / p ^ Nat.log p n -
      Nat.clog p ((p + n - 1).choose n) ≤ p - 2
    set k : ℕ := Nat.log p n
    set m : ℕ := n / p ^ k
    have hpow_le : p ^ k ≤ n := Nat.pow_log_le_self p hn_pos.ne'
    have hlt_pow : n < p ^ (k + 1) := Nat.lt_pow_succ_log_self hp1 n
    have hm1 : 1 ≤ m := Nat.div_pos hpow_le (pow_pos (by omega) k)
    have hmp : m ≤ p - 1 := by
      have hlt : m < p := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) k), ← pow_succ']
        exact hlt_pow
      omega
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · have hclog_pos : 1 ≤ Nat.clog p ((p + n - 1).choose n) := by
        rw [Nat.one_le_iff_ne_zero]
        intro h0
        have hle1 : (p + n - 1).choose n ≤ 1 := by
          have := (Nat.clog_le_iff_le_pow hp1).mp (le_of_eq h0)
          simpa using this
        have hsym : (p + n - 1).choose (p - 1) = (p + n - 1).choose n := by
          have h := Nat.choose_symm (show n ≤ p + n - 1 by omega)
          rwa [show p + n - 1 - n = p - 1 by omega] at h
        have hgep : p ≤ (p + n - 1).choose n := by
          rw [← hsym]
          calc
            p = p.choose (p - 1) := by
              nth_rw 1 2 [← Nat.sub_add_cancel (show 1 ≤ p by omega)]
              exact (Nat.choose_succ_self_right (p - 1)).symm
            _ ≤ (p + n - 1).choose (p - 1) :=
              Nat.choose_le_choose (p - 1) (by omega)
        omega
      have hk_m : k * (p - 1) + m ≤ p - 1 := by
        rw [hk0, zero_mul, zero_add]
        exact hmp
      omega
    · have hmn : m * p ^ k ≤ n := Nat.div_mul_le_self n (p ^ k)
      have hchoose_symm : (p + n - 1).choose n = (n + p - 1).choose (p - 1) := by
        have hsym := Nat.choose_symm (show n ≤ p + n - 1 by omega)
        rw [show p + n - 1 - n = p - 1 by omega] at hsym
        rw [← hsym, add_comm p n]
      have hdesc : (n + p - 1).choose (p - 1) * Nat.factorial (p - 1) =
          ∏ j ∈ Finset.Icc 1 (p - 1), (n + j) := by
        rw [show n + p - 1 = n + (p - 1) by omega, add_choose_mul_factorial]
        refine Finset.prod_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_range] at hi
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro i₁ _ i₂ _ heq
          omega
        · intro j hj
          rw [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _
          ring
      have hprod_gt : m ^ (p - 1) * p ^ (k * (p - 1)) <
          ∏ j ∈ Finset.Icc 1 (p - 1), (n + j) := by
        have hIcc : Finset.Icc 1 (p - 1) = insert 1 (Finset.Icc 2 (p - 1)) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 (p - 1) := by simp
        rw [hIcc, Finset.prod_insert hnot1]
        have htail_ge : (m * p ^ k) ^ (p - 2) ≤ ∏ j ∈ Finset.Icc 2 (p - 1), (n + j) := by
          calc
            (m * p ^ k) ^ (p - 2) = ∏ _j ∈ Finset.Icc 2 (p - 1), (m * p ^ k) := by
              rw [Finset.prod_const, Nat.card_Icc, show p - 1 + 1 - 2 = p - 2 by omega]
            _ ≤ ∏ j ∈ Finset.Icc 2 (p - 1), (n + j) := by
              refine Finset.prod_le_prod fun j hj ↦ ?_
              have := (Finset.mem_Icc.mp hj).1
              omega
        have hpos_pow : 0 < (m * p ^ k) ^ (p - 2) :=
          pow_pos (Nat.mul_pos hm1 (pow_pos (by omega) k)) _
        have hhead_lt : m * p ^ k < n + 1 := by omega
        calc
          m ^ (p - 1) * p ^ (k * (p - 1)) = (m * p ^ k) ^ (p - 1) := by
            rw [mul_pow, ← pow_mul, mul_comm k (p - 1)]
          _ = (m * p ^ k) * (m * p ^ k) ^ (p - 2) := by
            conv_lhs => rw [show p - 1 = (p - 2) + 1 by omega, pow_succ']
          _ < (n + 1) * (m * p ^ k) ^ (p - 2) :=
            Nat.mul_lt_mul_of_pos_right hhead_lt hpos_pow
          _ ≤ (n + 1) * ∏ j ∈ Finset.Icc 2 (p - 1), (n + j) :=
            Nat.mul_le_mul_left (n + 1) htail_ge
      have hfac_le : Nat.factorial (p - 1) * p ^ ((k - 1) * (p - 1) + m) ≤
          m ^ (p - 1) * p ^ (k * (p - 1)) := by
        have hfac := factorial_pred_le_mul_pow hm1 hmp
        have hmul := Nat.mul_le_mul_right (p ^ ((k - 1) * (p - 1) + m)) hfac
        have hexp : (p - 1 - m) + ((k - 1) * (p - 1) + m) = k * (p - 1) := by
          have hk1 : 1 ≤ k := hk_pos
          calc
            (p - 1 - m) + ((k - 1) * (p - 1) + m) = (p - 1 - m + m) + (k - 1) * (p - 1) := by
              ring
            _ = (p - 1) + (k - 1) * (p - 1) := by rw [Nat.sub_add_cancel hmp]
            _ = (1 + (k - 1)) * (p - 1) := by ring
            _ = k * (p - 1) := by rw [Nat.add_sub_cancel' hk1]
        rwa [mul_assoc, ← pow_add, hexp] at hmul
      have hpow_lt : p ^ ((k - 1) * (p - 1) + m) < (p + n - 1).choose n := by
        rw [hchoose_symm]
        have h1 : Nat.factorial (p - 1) * p ^ ((k - 1) * (p - 1) + m) <
            Nat.factorial (p - 1) * (n + p - 1).choose (p - 1) := by
          conv_rhs => rw [mul_comm, hdesc]
          exact hfac_le.trans_lt hprod_gt
        exact Nat.lt_of_mul_lt_mul_left h1
      have hlt_clog : (k - 1) * (p - 1) + m < Nat.clog p ((p + n - 1).choose n) :=
        (Nat.lt_clog_iff_pow_lt hp1).mpr hpow_lt
      have hkm_eq : k * (p - 1) + m = (k - 1) * (p - 1) + m + (p - 1) := by
        calc
          k * (p - 1) + m = (k - 1 + 1) * (p - 1) + m := by rw [Nat.sub_add_cancel hk_pos]
          _ = (k - 1) * (p - 1) + m + (p - 1) := by ring
      omega

/-- **Corollary in Proposition 4.13 (`prop:d(n)`)**: over a prime field `F`
(`Nat.card F = cardPrime F`), one can obtain a minimal symmetric separating set in
`F[x_1, ..., x_n]^{S_n}` by removing at most `cardPrime F - 2` elements from the separating set
of `thm_main`. -/
theorem exists_isSymmMinimalSeparating_subset_sepEsymm_diff_le (F : Type*) [Field F]
    [Finite F] (hp : Nat.card F = cardPrime F) (n : ℕ) :
    ∃ T' : Set (MvPolynomial (Fin n) F),
      T' ⊆ ((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' sepEsymmIndices F n) ∧
      MvPolynomial.IsSymmMinimalSeparating (Fin n) F T' ∧
      (((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' sepEsymmIndices F n) \ T').ncard ≤
        cardPrime F - 2 := by
  let T : Set (MvPolynomial (Fin n) F) :=
    (fun m ↦ MvPolynomial.esymm (Fin n) F m) '' sepEsymmIndices F n
  have hT_fin : T.Finite := (sepEsymmIndices_finite F n).image _
  obtain ⟨T', hT'sub, hT'min⟩ := MvPolynomial.exists_isSymmMinimalSeparating_subset (thm_main F n)
  have hT'_fin : T'.Finite := hT_fin.subset hT'sub
  have hmin_le : minSeparatingCard F n ≤ T'.ncard := by
    rw [minSeparatingCard_def]
    exact Nat.sInf_le ⟨T', hT'_fin, hT'min.1, rfl⟩
  have hdiff_add : (T \ T').ncard + T'.ncard = T.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hT'sub hT_fin
  have hdiff_le : (T \ T').ncard ≤ T.ncard - minSeparatingCard F n := by
    omega
  rw [ncard_image_esymm_sepEsymmIndices F n, ← distanceFromMinimal_def] at hdiff_le
  exact ⟨T', hT'sub, hT'min, hdiff_le.trans (prop_distanceFromMinimal_le F hp n)⟩

end DistanceFromMinimal

end Papers.arxiv_2211_08124
