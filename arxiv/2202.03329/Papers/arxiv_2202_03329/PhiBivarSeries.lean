module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Hannah E. Burson,
   Amanda Folsom, Chi-Yun Hsu, Isabella Negrini, Boya Wen, "Mock theta functions and related
   combinatorics", arXiv:2202.03329, https://arxiv.org/abs/2202.03329. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03329.NuSeries
public import Papers.arxiv_2202_03329.OmegaSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 5 Combinatorial Generating Series Interpretations for $\phi$

This module formalizes in Lean under standard Lean axioms the combinatorial generating-series
identifications for Ramanujan's third-order mock theta function $\phi(q)$ and its bivariate
extensions $B_\phi(z; q)$ and $A_\phi(z; q)$ from Section 5 of `arXiv:2202.03329v1`.

## Main declarations

- `bPhiBivarSeries_eq_tsum_bPhiBivar`: bivariate expansion of $B_\phi(z; q)$ in terms of signed
  counts $b_\phi(m, n)$ of partitions into distinct odd parts with largest part $2m + 1$.
- `bPhiBivarSeries_neg_one_eq_tsum_doEven_sub_doOdd`: specialization at $z = -1$ relating
  $B_\phi(-1; q)$ to the $M_2$-rank parity difference $do_e(n) - do_o(n)$.
- `mockThetaPhi_eq_tsum_scEven_sub_scOdd`: Durfee-square expansion of $\phi(q)$ in terms of the
  self-conjugate Durfee-excess parity difference $sc_e(n) - sc_o(n)$.
- `aPhiBivarSeries_eq_tsum_aPhiBivar`: bivariate expansion of $A_\phi(z; q)$ in terms of counts
  $a_\phi(m, n)$ of zero-allowed distinct partitions whose even parts are at most twice the
  smallest part.

## Source correspondence

Source file: `main.tex` (`arXiv:2202.03329v1`), Section 5
(, lines 552--568):

- `\eqref{phi_defn}` (line 554): `mockThetaPhi_eq_tsum_scEven_sub_scOdd`.
- Display equation for $B_\phi(z; q)$ (lines 558--561): `bPhiBivarSeries_eq_tsum_bPhiBivar`.
- Combinatorial interpretation of $B_\phi(-1; q)$ via $do_e(n) - do_o(n)$ (line 562):
  `bPhiBivarSeries_neg_one_eq_tsum_doEven_sub_doOdd`.
- Display equation for $A_\phi(z; q)$ (lines 567--568): `aPhiBivarSeries_eq_tsum_aPhiBivar`.

## Formalization Notes

None (see `Papers/arxiv_2202_03329/Defs.lean` for the zero-allowed part convention on $A_\phi$).
-/

public section

open scoped BigOperators Finset
open Finset Filter Real
open TauCeti (qPochhammer qPochhammerInf qPochhammer_zero qPochhammer_succ qPochhammer_def
  tendsto_qPochhammer)

namespace Papers.arxiv_2202_03329

private abbrev mulLeL := @mul_le_mul_of_nonneg_left
private abbrev mulLeR := @mul_le_mul_of_nonneg_right
private abbrev mulLe1 := @mul_le_of_le_one_right
private abbrev Frge := Finset.range

/-! ### Common Analytic and Combinatorial Helpers -/

private lemma nsq_lt1 {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]

private lemma prod_1add_sum {R : Type*} [CommSemiring R] {k : ℕ} (f : ℕ → R) :
    (∏ j ∈ Frge k, (1 + f j)) =
      ∑ A : {A : Finset ℕ // A ∈ (Frge k).powerset}, ∏ j ∈ A.1, f j := by
  rw [prod_one_add, univ_eq_attach, sum_attach _ (fun A ↦ ∏ j ∈ A, f j)]

private lemma qP_neg_sum (w Q : ℂ) (k : ℕ) :
    qPochhammer (-w) Q k =
      ∑ A : {A : Finset ℕ // A ∈ (Frge k).powerset}, ∏ j ∈ A.1, (w * Q ^ j) := by
  rw [← prod_1add_sum]
  induction k with
  | zero => simp [qPochhammer_zero]
  | succ k ih => rw [qPochhammer_succ, prod_range_succ, ih]; ring

private lemma prod_1add_le {q : ℂ} (hq : ‖q‖ < 1) (c : ℝ) (hc : 0 ≤ c) (f : ℕ → ℕ)
    (hf : StrictMono f) (k : ℕ) :
    (∏ j ∈ Frge k, (1 + c * ‖q‖ ^ f j)) ≤ exp (c * ∑' j : ℕ, ‖q‖ ^ j) := by
  have hle : (∏ j ∈ Frge k, (1 + c * ‖q‖ ^ f j)) ≤ exp (∑ j ∈ Frge k, c * ‖q‖ ^ f j) := by
    rw [exp_sum]
    exact Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ by
      linarith [add_one_le_exp (c * ‖q‖ ^ f j)]
  refine hle.trans (exp_le_exp.mpr ?_)
  rw [← mul_sum]
  refine mulLeL ((sum_le_sum fun j _ ↦ pow_le_pow_of_le_one (norm_nonneg q) hq.le
    (hf.id_le j)).trans ((summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum _
    fun _ _ ↦ by positivity)) hc

private lemma hasSum_qPI {Q : ℂ} (hQ : ‖Q‖ < 1) (w : ℂ) :
    (Summable (fun S : Finset ℕ ↦ ‖∏ j ∈ S, (w * Q ^ j)‖) ∧
        (∑' S : Finset ℕ, ‖∏ j ∈ S, (w * Q ^ j)‖) ≤ exp (‖w‖ * ∑' j : ℕ, ‖Q‖ ^ j)) ∧
      HasSum (fun S : Finset ℕ ↦ ∏ j ∈ S, (w * Q ^ j)) (qPochhammerInf (-w) Q) := by
  let B := exp (‖w‖ * ∑' j : ℕ, ‖Q‖ ^ j)
  have hmem (𝓕 : Finset (Finset ℕ)) {M : ℕ} (hM : (𝓕.biUnion id).sup id < M) :
      𝓕 ⊆ (Frge M).powerset := fun S hS ↦ mem_powerset.mpr fun j hj ↦
    Finset.mem_range.mpr <| lt_of_le_of_lt (le_sup (f := id) (mem_biUnion.mpr ⟨S, hS, hj⟩)) hM
  have hB (𝓕 : Finset (Finset ℕ)) : (∑ S ∈ 𝓕, ‖∏ j ∈ S, (w * Q ^ j)‖) ≤ B :=
    ((sum_le_sum_of_subset_of_nonneg (hmem 𝓕 (Nat.lt_succ_self _)) fun _ _ _ ↦
        norm_nonneg _).trans_eq
      ((sum_congr rfl fun _ _ ↦ by simp [norm_prod, norm_pow]).trans (prod_one_add _).symm)).trans
      (prod_1add_le hQ ‖w‖ (norm_nonneg w) id strictMono_id _)
  have hn : Summable fun S : Finset ℕ ↦ ‖∏ j ∈ S, (w * Q ^ j)‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hB
  have hs := hn.of_norm
  have ht := hs.hasSum.comp <| tendsto_atTop_atTop.mpr fun 𝓕 : Finset (Finset ℕ) ↦
    ⟨(𝓕.biUnion id).sup id + 1, fun M hM ↦ hmem 𝓕 hM⟩
  change Tendsto (fun M ↦ ∑ S ∈ (Frge M).powerset, ∏ j ∈ S, (w * Q ^ j)) _ _ at ht
  simp only [show ∀ M, (∑ S ∈ (Frge M).powerset, ∏ j ∈ S, (w * Q ^ j)) = qPochhammer (-w) Q M from
    fun M ↦ by rw [qP_neg_sum, univ_eq_attach, sum_attach _ (fun S ↦ ∏ j ∈ S, (w * Q ^ j))]] at ht
  exact ⟨⟨hn, hn.tsum_le_of_sum_le hB⟩,
    tendsto_nhds_unique ht (tendsto_qPochhammer hQ (-w)) ▸ hs.hasSum⟩

private lemma sum_filt_mul {α R : Type*} [CommSemiring R] (S : Finset α) (f : α → ℕ)
    {M : ℕ} (hM : ∀ x ∈ S, f x < M) (φ : ℕ → R) :
    (∑ m ∈ Frge M, (((S.filter fun x ↦ f x = m).card : ℕ) : R) * φ m) = ∑ x ∈ S, φ (f x) := by
  rw [← sum_fiberwise_of_maps_to fun x hx ↦ Finset.mem_range.mpr (hM x hx)]
  exact sum_congr rfl fun _ _ ↦ by
    rw [sum_congr rfl fun _ hx ↦ by rw [(Finset.mem_filter.mp hx).2], sum_const, nsmul_eq_mul]

private lemma sum_neg_one_pow_eq_card_sub_card {α R : Type*} [Ring R] (S : Finset α)
    (f : α → ℕ) :
    (∑ x ∈ S, (-1 : R) ^ f x) =
      ((S.filter fun x ↦ Even (f x)).card : R) - ((S.filter fun x ↦ Odd (f x)).card : R) := by
  classical
  have hpart : S = S.filter (fun x ↦ Even (f x)) ∪ S.filter (fun x ↦ Odd (f x)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hx ↦ (Nat.even_or_odd (f x)).imp (And.intro hx) (And.intro hx),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (S.filter fun x ↦ Even (f x)) (S.filter fun x ↦ Odd (f x)) := by
    rw [Finset.disjoint_left]
    intro x hxe hxo
    exact (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp hxe).2) (Finset.mem_filter.mp hxo).2
  have hev : (∑ x ∈ S.filter (fun x ↦ Even (f x)), (-1 : R) ^ f x) =
      ∑ _ ∈ S.filter (fun x ↦ Even (f x)), (1 : R) :=
    Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2.neg_one_pow
  have hodd : (∑ x ∈ S.filter (fun x ↦ Odd (f x)), (-1 : R) ^ f x) =
      ∑ _ ∈ S.filter (fun x ↦ Odd (f x)), (-1 : R) :=
    Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2.neg_one_pow
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj, hev, hodd, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, mul_neg_one, sub_eq_add_neg]

/-! ### Bivariate Generating Series $B_\phi(z; q)$ and $M_2$-Rank Parity -/

private abbrev BPhiP := Σ m : ℕ, {S : Finset ℕ // S ∈ (Frge m).powerset}

private def bPhiParts (m : ℕ) (S : Finset ℕ) : Finset ℕ :=
  insert (2 * m + 1) (S.image (2 * · + 1))

private lemma bPhiParts_props {m : ℕ} {S : Finset ℕ} (hSm : ∀ i ∈ S, i < m) :
    let P := bPhiParts m S
    (∀ a ∈ P, 0 < a ∧ Odd a ∧ a ≤ 2 * m + 1) ∧
      2 * m + 1 ∈ P ∧
      P.card = S.card + 1 ∧
      (∑ a ∈ P, a) = (2 * m + 1) + ∑ i ∈ S, (2 * i + 1) := by
  have hm_not : 2 * m + 1 ∉ S.image (2 * · + 1) := by
    simp only [Finset.mem_image]
    rintro ⟨i, hi, heq⟩
    have := hSm i hi; omega
  have hinj : Set.InjOn (2 * · + 1) S := fun _ _ _ _ h ↦ by dsimp at h; omega
  refine ⟨fun a ha ↦ ?_, Finset.mem_insert_self _ _, ?_, ?_⟩
  · simp only [bPhiParts, Finset.mem_insert, Finset.mem_image] at ha
    rcases ha with rfl | ⟨i, hi, rfl⟩
    · exact ⟨by omega, ⟨m, by ring⟩, le_rfl⟩
    · have := hSm i hi; exact ⟨by omega, ⟨i, by ring⟩, by omega⟩
  · rw [bPhiParts, Finset.card_insert_of_notMem hm_not, Finset.card_image_of_injOn hinj]
  · rw [bPhiParts, Finset.sum_insert hm_not, Finset.sum_image hinj]

private lemma bPhiSig_ext {u v : Σ n : ℕ, distinctOddPartitions (n + 1)} (h1 : u.1 = v.1)
    (h2 : u.2.1.parts = v.2.1.parts) : u = v := by
  rcases u with ⟨_, _, _⟩; rcases v with ⟨_, _, _⟩
  dsimp at h1 h2; subst h1
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Nat.Partition.ext h2)))

private def bPhiSig : BPhiP ≃ Σ n : ℕ, distinctOddPartitions (n + 1) where
  toFun x :=
    let hSm : ∀ i ∈ x.2.1, i < x.1 := fun _ hi ↦ Finset.mem_range.mp (mem_powerset.mp x.2.2 hi)
    let hp := bPhiParts_props hSm
    let p : (2 * x.1 + ∑ i ∈ x.2.1, (2 * i + 1) + 1).Partition :=
      { parts := (bPhiParts x.1 x.2.1).val
        parts_pos := fun {a} ha ↦ (hp.1 a ha).1
        parts_sum := by
          have hs : (bPhiParts x.1 x.2.1).val.sum = ∑ a ∈ bPhiParts x.1 x.2.1, a := by
            rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
          rw [hs, hp.2.2.2]; omega }
    ⟨2 * x.1 + ∑ i ∈ x.2.1, (2 * i + 1),
      ⟨p, mem_distinctOddPartitions_iff.mpr
        ⟨(bPhiParts x.1 x.2.1).nodup, fun a ha ↦ (hp.1 a ha).2.1⟩⟩⟩
  invFun y :=
    let m := (y.2.1.largestPart - 1) / 2
    ⟨m, ⟨(Frge m).filter fun i ↦ 2 * i + 1 ∈ y.2.1.parts,
      mem_powerset.mpr (filter_subset _ _)⟩⟩
  left_inv := fun ⟨m, ⟨S, hS⟩⟩ ↦ by
    have hSm : ∀ i ∈ S, i < m := fun _ hi ↦ Finset.mem_range.mp (mem_powerset.mp hS hi)
    have hp := bPhiParts_props hSm
    let p : (2 * m + ∑ i ∈ S, (2 * i + 1) + 1).Partition :=
      { parts := (bPhiParts m S).val
        parts_pos := fun {a} ha ↦ (hp.1 a ha).1
        parts_sum := by
          have hs : (bPhiParts m S).val.sum = ∑ a ∈ bPhiParts m S, a := by
            rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
          rw [hs, hp.2.2.2]; omega }
    have hlp : p.largestPart = 2 * m + 1 :=
      (Nat.Partition.largestPart_eq_iff (by omega)).mpr ⟨hp.2.1, fun a ha ↦ (hp.1 a ha).2.2⟩
    have hm : (p.largestPart - 1) / 2 = m := by rw [hlp]; omega
    have hSe : ((Frge ((p.largestPart - 1) / 2)).filter fun i ↦ 2 * i + 1 ∈ p.parts) = S := by
      rw [hm]
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, p, Finset.mem_val, bPhiParts,
        Finset.mem_insert, Finset.mem_image]
      refine ⟨fun ⟨hil, hi'⟩ ↦ ?_, fun hi ↦ ⟨hSm i hi, Or.inr ⟨i, hi, rfl⟩⟩⟩
      rcases hi' with heq | ⟨j, hj, heq⟩
      · omega
      · exact (by omega : j = i) ▸ hj
    have hpe {x y : BPhiP} (hk : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
      rcases x with ⟨_, _, _⟩; rcases y with ⟨_, _, _⟩; dsimp at hk h2; subst hk
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext h2))
    exact hpe hm hSe
  right_inv := fun ⟨n, ⟨p, hp⟩⟩ ↦ by
    obtain ⟨hnd, hodd⟩ := mem_distinctOddPartitions_iff.mp hp
    have hlp_mem : p.largestPart ∈ p.parts := p.largestPart_mem_parts (Nat.succ_pos n)
    obtain ⟨m0, hm0⟩ := hodd p.largestPart hlp_mem
    set m := (p.largestPart - 1) / 2
    have hlp : p.largestPart = 2 * m + 1 := by omega
    set S := (Frge m).filter fun i ↦ 2 * i + 1 ∈ p.parts
    have hSm : ∀ i ∈ S, i < m := fun i hi ↦ Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hparts : (bPhiParts m S).val = p.parts := by
      refine (Multiset.Nodup.ext (bPhiParts m S).nodup hnd).mpr fun a ↦ ?_
      change a ∈ bPhiParts m S ↔ a ∈ p.parts
      simp only [bPhiParts, Finset.mem_insert, Finset.mem_image, S, Finset.mem_filter,
        Finset.mem_range]
      refine ⟨?_, fun ha ↦ ?_⟩
      · rintro (rfl | ⟨i, ⟨_, him⟩, rfl⟩)
        · exact hlp ▸ hlp_mem
        · exact him
      · obtain ⟨k, rfl⟩ := hodd a ha
        have hle := p.le_largestPart_of_mem ha
        rcases eq_or_lt_of_le (show k ≤ m by omega) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨k, ⟨hlt, ha⟩, rfl⟩
    have hsum : 2 * m + ∑ i ∈ S, (2 * i + 1) = n := by
      have h1 := (bPhiParts_props hSm).2.2.2
      rw [Finset.sum_eq_multiset_sum, Multiset.map_id', hparts, p.parts_sum] at h1
      omega
    exact bPhiSig_ext hsum hparts

private lemma bPhiBivar_eq_sum_filter {n m : ℕ} (hn : 0 < n) :
    bPhiBivar m n =
      ∑ p ∈ (distinctOddPartitions n).filter (fun p ↦ p.largestPart = 2 * m + 1),
        (-1 : ℤ) ^ (p.parts.card - 1) := by
  rw [bPhiBivar_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hn.ne',
    sum_neg_one_pow_eq_card_sub_card]
  have hpos {p : n.Partition} : 1 ≤ p.parts.card := by
    have hm := p.largestPart_mem_parts hn
    exact Multiset.card_pos.mpr fun h ↦ by simp [h] at hm
  have hev : ((distinctOddPartitions n).filter (fun p ↦ p.largestPart = 2 * m + 1)).filter
      (fun p ↦ Even (p.parts.card - 1)) =
      (distinctOddPartitions n).filter fun p ↦ p.largestPart = 2 * m + 1 ∧ Odd p.parts.card := by
    ext p
    simp only [Finset.mem_filter, and_assoc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have hc : 1 ≤ p.parts.card := hpos
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
  have hodd : ((distinctOddPartitions n).filter (fun p ↦ p.largestPart = 2 * m + 1)).filter
      (fun p ↦ Odd (p.parts.card - 1)) =
      (distinctOddPartitions n).filter fun p ↦ p.largestPart = 2 * m + 1 ∧ Even p.parts.card := by
    ext p
    simp only [Finset.mem_filter, and_assoc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have hc : 1 ≤ p.parts.card := hpos
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
    · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  rw [hev, hodd]

private lemma sum_bPhiBivar_mul_pos {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n) (φ : ℕ → R) :
    (∑ m ∈ Frge (n + 1), (bPhiBivar m n : R) * φ m) =
      ∑ p ∈ distinctOddPartitions n,
        (-1 : R) ^ (p.parts.card - 1) * φ ((p.largestPart - 1) / 2) := by
  have hmaps : ∀ p ∈ distinctOddPartitions n, (p.largestPart - 1) / 2 ∈ Frge (n + 1) := fun p _ ↦ by
    have := p.largestPart_le
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hflt : (distinctOddPartitions n).filter (fun p ↦ (p.largestPart - 1) / 2 = m) =
      (distinctOddPartitions n).filter (fun p ↦ p.largestPart = 2 * m + 1) := by
    ext p
    simp only [Finset.mem_filter]
    refine and_congr_right fun hp ↦ ?_
    obtain ⟨_, hodd⟩ := mem_distinctOddPartitions_iff.mp hp
    obtain ⟨k, hk⟩ := hodd p.largestPart (p.largestPart_mem_parts hn)
    omega
  rw [hflt, bPhiBivar_eq_sum_filter hn, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hlp := (Finset.mem_filter.mp hp).2
  rw [show (p.largestPart - 1) / 2 = m by omega]
  push_cast
  rfl

/-- Combinatorial generating-series expansion
$B_\phi(z; q) = \sum_{n=0}^\infty \left(\sum_{m=0}^n b_\phi(m, n) z^m\right) q^n$
for $\lVert q \rVert < 1$ and $\lVert z q^2 \rVert < 1$, together with summability in $n$. -/
theorem bPhiBivarSeries_eq_tsum_bPhiBivar {q z : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q ^ 2‖ < 1) :
    Summable (fun n : ℕ ↦ (∑ m ∈ Finset.range (n + 1), (bPhiBivar m n : ℂ) * z ^ m) * q ^ n) ∧
      bPhiBivarSeries z q =
        ∑' n : ℕ, (∑ m ∈ Finset.range (n + 1), (bPhiBivar m n : ℂ) * z ^ m) * q ^ n := by
  let g : BPhiP → ℂ := fun x ↦
    z ^ x.1 * q ^ (2 * x.1 + 1) * ((-1 : ℂ) ^ x.2.1.card * q ^ (∑ i ∈ x.2.1, (2 * i + 1)))
  have hnorm (x : BPhiP) : ‖g x‖ =
      ‖z * q ^ 2‖ ^ x.1 * ‖q‖ * ∏ i ∈ x.2.1, ‖q‖ ^ (2 * i + 1) := by
    rcases x with ⟨m, ⟨S, _⟩⟩
    dsimp only [g]
    rw [show z ^ m * q ^ (2 * m + 1) * ((-1 : ℂ) ^ S.card * q ^ (∑ i ∈ S, (2 * i + 1))) =
        (z * q ^ 2) ^ m * q * (-1 : ℂ) ^ S.card * ∏ i ∈ S, q ^ (2 * i + 1) by
      rw [Finset.prod_pow_eq_pow_sum, mul_pow, ← pow_mul, pow_add, pow_one]; ring]
    simp [norm_prod, norm_pow]
  have hgn : Summable fun x : BPhiP ↦ ‖g x‖ := by
    rw [summable_sigma_of_nonneg fun _ ↦ norm_nonneg _]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable,
      ((summable_geometric_of_lt_one (norm_nonneg _) hzq).mul_right
        (‖q‖ * exp (1 * ∑' j : ℕ, ‖q‖ ^ j))).of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_⟩
    rw [tsum_fintype, show (∑ S : {S // S ∈ (Frge m).powerset}, ‖g ⟨m, S⟩‖) =
        ‖z * q ^ 2‖ ^ m * (‖q‖ * ∏ i ∈ Frge m, (1 + 1 * ‖q‖ ^ (2 * i + 1))) by
      rw [prod_1add_sum, mul_sum, mul_sum]
      exact sum_congr rfl fun S _ ↦ by
        rw [hnorm ⟨m, S⟩, show (∏ i ∈ S.1, (1 * ‖q‖ ^ (2 * i + 1))) =
          ∏ i ∈ S.1, ‖q‖ ^ (2 * i + 1) by simp]; ring]
    exact mulLeL (mulLeL (prod_1add_le hq 1 zero_le_one (2 * · + 1)
      (fun _ _ h ↦ by dsimp; omega) m) (norm_nonneg q)) (by positivity)
  have hsum_BPhiP : (∑' x : BPhiP, g x) =
      ∑' m : ℕ, z ^ m * q ^ (2 * m + 1) * qPochhammer q (q ^ 2) m := by
    rw [hgn.of_norm.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
    refine tsum_congr fun m ↦ ?_
    rw [tsum_fintype, show qPochhammer q (q ^ 2) m = qPochhammer (-(-q)) (q ^ 2) m by rw [neg_neg],
      qP_neg_sum (-q) (q ^ 2) m, mul_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    dsimp only [g]; congr 1
    rw [show (∏ j ∈ S.1, (-q * (q ^ 2) ^ j)) = ∏ j ∈ S.1, ((-1 : ℂ) * q ^ (2 * j + 1)) from
        prod_congr rfl fun j _ ↦ by ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  have hgw (x : BPhiP) : g x =
      (-1 : ℂ) ^ ((bPhiSig x).2.1.parts.card - 1) *
        z ^ (((bPhiSig x).2.1.largestPart - 1) / 2) * q ^ ((bPhiSig x).1 + 1) := by
    rcases x with ⟨m, ⟨S, hS⟩⟩
    have hSm : ∀ i ∈ S, i < m := fun _ hi ↦ Finset.mem_range.mp (mem_powerset.mp hS hi)
    have hp := bPhiParts_props hSm
    have hcard : (bPhiSig ⟨m, ⟨S, hS⟩⟩).2.1.parts.card = S.card + 1 := hp.2.2.1
    have hlp : (bPhiSig ⟨m, ⟨S, hS⟩⟩).2.1.largestPart = 2 * m + 1 :=
      (Nat.Partition.largestPart_eq_iff (by omega)).mpr ⟨hp.2.1, fun a ha ↦ (hp.1 a ha).2.2⟩
    have hm_eq : ((bPhiSig ⟨m, ⟨S, hS⟩⟩).2.1.largestPart - 1) / 2 = m := by rw [hlp]; omega
    rw [hcard, Nat.add_sub_cancel, hm_eq]
    change z ^ m * q ^ (2 * m + 1) * ((-1 : ℂ) ^ S.card * q ^ (∑ i ∈ S, (2 * i + 1))) =
      (-1 : ℂ) ^ S.card * z ^ m * q ^ (2 * m + (∑ i ∈ S, (2 * i + 1)) + 1)
    rw [show 2 * m + (∑ i ∈ S, (2 * i + 1)) + 1 = (2 * m + 1) + ∑ i ∈ S, (2 * i + 1) by omega,
      pow_add]
    ring
  have hgs_sig : Summable fun y : Σ n : ℕ, distinctOddPartitions (n + 1) ↦ g (bPhiSig.symm y) :=
    (bPhiSig.symm.summable_iff (f := g)).mpr hgn.of_norm
  have hgn_sig : Summable fun y : Σ n : ℕ, distinctOddPartitions (n + 1) ↦ ‖g (bPhiSig.symm y)‖ :=
    (bPhiSig.symm.summable_iff (f := fun x ↦ ‖g x‖)).mpr hgn
  have hfiber (n : ℕ) : (∑ y : distinctOddPartitions (n + 1), g (bPhiSig.symm ⟨n, y⟩)) =
      (∑ m ∈ Frge (n + 2), (bPhiBivar m (n + 1) : ℂ) * z ^ m) * q ^ (n + 1) := by
    rw [sum_bPhiBivar_mul_pos (Nat.succ_pos n) (z ^ ·), Finset.sum_mul,
      ← Finset.sum_coe_sort (distinctOddPartitions (n + 1))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have h := hgw (bPhiSig.symm ⟨n, y⟩)
    rwa [bPhiSig.apply_symm_apply] at h
  have hsum_shift : Summable fun n : ℕ ↦
      (∑ m ∈ Frge (n + 2), (bPhiBivar m (n + 1) : ℂ) * z ^ m) * q ^ (n + 1) := by
    have h1 := ((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp hgn_sig).2
    refine Summable.of_norm_bounded h1 fun n ↦ ?_
    rw [tsum_fintype, ← hfiber n]
    exact norm_sum_le _ _
  have hsum_all : Summable fun n : ℕ ↦
      (∑ m ∈ Frge (n + 1), (bPhiBivar m n : ℂ) * z ^ m) * q ^ n :=
    (summable_nat_add_iff 1).mp hsum_shift
  refine ⟨hsum_all, ?_⟩
  rw [bPhiBivarSeries_def, ← hsum_BPhiP, ← bPhiSig.symm.tsum_eq g,
    hgs_sig.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable, hsum_all.tsum_eq_zero_add]
  have h0 : (∑ m ∈ Frge 1, (bPhiBivar m 0 : ℂ) * z ^ m) * q ^ 0 = 1 := by
    simp [bPhiBivar_zero_zero]
  rw [h0]
  congr 1
  exact tsum_congr fun n ↦ by rw [tsum_fintype, hfiber n]

/-- Specialization of $B_\phi(z; q)$ at $z = -1$:
$B_\phi(-1; q) = \sum_{n=0}^\infty (do_e(n) - do_o(n)) q^n$ for $\lVert q \rVert < 1$. -/
theorem bPhiBivarSeries_neg_one_eq_tsum_doEven_sub_doOdd {q : ℂ} (hq : ‖q‖ < 1) :
    bPhiBivarSeries (-1) q =
      ∑' n : ℕ, ((doEvenCount n : ℂ) - (doOddCount n : ℂ)) * q ^ n := by
  have hzq : ‖(-1 : ℂ) * q ^ 2‖ < 1 := by
    rw [norm_mul, norm_neg, norm_one, one_mul]; exact nsq_lt1 hq
  rw [(bPhiBivarSeries_eq_tsum_bPhiBivar hq hzq).2]
  refine tsum_congr fun n ↦ ?_
  congr 1
  have hint : (∑ m ∈ Frge (n + 1), bPhiBivar m n * (-1 : ℤ) ^ m) =
      (doEvenCount n : ℤ) - (doOddCount n : ℤ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hev : doEvenSet 0 = Finset.univ := Finset.ext fun p ↦ by
        simp only [mem_doEvenSet, Finset.mem_univ, iff_true, m2Rank_zero,
          mem_distinctOddPartitions_iff, Subsingleton.elim p default]
        exact ⟨by simp, Even.zero⟩
      have hodd : doOddSet 0 = ∅ := Finset.ext fun p ↦ by
        simp [mem_doOddSet, m2Rank_zero]
      rw [doEvenCount_def, doOddCount_def, hev, hodd, Finset.card_univ, Fintype.card_unique,
        Finset.card_empty]
      simp [bPhiBivar_zero_zero]
    · have hsum_z : (∑ m ∈ Frge (n + 1), bPhiBivar m n * (-1 : ℤ) ^ m) =
          ∑ p ∈ distinctOddPartitions n,
            (-1 : ℤ) ^ (p.parts.card - 1) * (-1 : ℤ) ^ ((p.largestPart - 1) / 2) := by
        simpa only [Int.cast_id] using sum_bPhiBivar_mul_pos (R := ℤ) hn ((-1 : ℤ) ^ ·)
      rw [hsum_z, doEvenCount_def, doOddCount_def, doEvenSet_def, doOddSet_def]
      have hterm : ∀ p ∈ distinctOddPartitions n,
          (-1 : ℤ) ^ (p.parts.card - 1) * (-1 : ℤ) ^ ((p.largestPart - 1) / 2) =
            if Even (m2Rank p) then 1 else -1 := fun p hp ↦ by
        obtain ⟨_, hodd⟩ := mem_distinctOddPartitions_iff.mp hp
        have hlp_mem := p.largestPart_mem_parts hn
        obtain ⟨m, hm⟩ := hodd p.largestPart hlp_mem
        have hc : 1 ≤ p.parts.card := Multiset.card_pos.mpr fun h ↦ by simp [h] at hlp_mem
        have hrk : m2Rank p = (m + 1 : ℤ) - (p.parts.card : ℤ) := by
          rw [m2Rank_def, hm, twoModRowLen_two_mul_add_one]; push_cast; ring
        have hdiv : (p.largestPart - 1) / 2 = m := by omega
        rw [hdiv, ← pow_add]
        have hpar : Even (m2Rank p) ↔ Even (p.parts.card - 1 + m) := by
          rw [hrk]
          constructor
          · rintro ⟨k, hk⟩
            refine ⟨m - k |>.toNat, ?_⟩
            have h1 : (p.parts.card - 1 + m : ℤ) = 2 * (m - k) := by omega
            have h2 : 0 ≤ m - k := by omega
            omega
          · rintro ⟨k, hk⟩
            refine ⟨(m : ℤ) - (k : ℤ), by omega⟩
        split_ifs with he
        · exact (hpar.mp he).neg_one_pow
        · exact (Nat.not_even_iff_odd.mp (mt hpar.mpr he)).neg_one_pow
      rw [Finset.sum_congr rfl hterm]
      have hpart : distinctOddPartitions n =
          (distinctOddPartitions n).filter (fun p ↦ Even (m2Rank p)) ∪
            (distinctOddPartitions n).filter (fun p ↦ Odd (m2Rank p)) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hp ↦ (Int.even_or_odd (m2Rank p)).imp (And.intro hp) (And.intro hp),
          fun h ↦ h.elim And.left And.left⟩
      have hdisj : Disjoint ((distinctOddPartitions n).filter fun p ↦ Even (m2Rank p))
          ((distinctOddPartitions n).filter fun p ↦ Odd (m2Rank p)) := by
        rw [Finset.disjoint_left]
        intro p hpe hpo
        exact (Int.not_odd_iff_even.mpr (Finset.mem_filter.mp hpe).2) (Finset.mem_filter.mp hpo).2
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj,
        Finset.sum_congr rfl (fun p hp ↦ ite_eq_left_iff.mpr fun h ↦
          absurd (Finset.mem_filter.mp hp).2 h),
        Finset.sum_congr rfl (fun p hp ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (Finset.mem_filter.mp hp).2 (Int.not_odd_iff_even.mpr h)),
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg_one,
        sub_eq_add_neg]
  have hcast := congrArg (Int.cast (R := ℂ)) hint
  simpa using hcast

/-! ### Self-Conjugate Durfee-Square Expansion of $\phi(q)$ -/

private def evenPartsUpTo (k : ℕ) : Finset ℕ := (Frge k).image fun j ↦ 2 * (j + 1)

private lemma evenPartsUpTo_props {k a : ℕ} (ha : a ∈ evenPartsUpTo k) :
    0 < a ∧ Even a ∧ a ≤ 2 * k := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
  have := Finset.mem_range.mp hj
  exact ⟨by omega, ⟨j + 1, by ring⟩, by omega⟩

private lemma prod_even_inv_eq_qP_inv {α : Type*} [Field α] (c Q : α) (k : ℕ) :
    (∏ a ∈ evenPartsUpTo k, (1 - c * Q ^ a)⁻¹) = (qPochhammer (c * Q ^ 2) (Q ^ 2) k)⁻¹ := by
  rw [evenPartsUpTo, Finset.prod_image fun _ _ _ _ h ↦ by omega,
    Finset.prod_inv_distrib, qPochhammer_def]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by ring

private lemma colLen_zero_eq_durfee_add_bottomLeg (μ : YoungDiagram) :
    μ.colLen 0 = μ.durfee + μ.durfeeBottomLeg.colLen 0 := by
  have hiff (i : ℕ) : i < μ.colLen 0 ↔ i < μ.durfee + μ.durfeeBottomLeg.colLen 0 := by
    rw [← YoungDiagram.mem_iff_lt_colLen]
    conv_lhs => rw [← YoungDiagram.ofDurfeeDecomp_durfee μ]
    rw [YoungDiagram.mem_ofDurfeeDecomp]
    dsimp only
    rcases Nat.eq_zero_or_pos μ.durfee with hd | hd
    · simp only [hd, Nat.not_lt_zero, false_and, false_or, Nat.zero_le, Nat.sub_zero, true_and,
        zero_add]
      have hbot_of_row0 {ν : YoungDiagram} (hν : ν.rowLen 0 = 0) : ν = ⊥ := by
        ext c
        simp only [YoungDiagram.cells_bot, Finset.notMem_empty, iff_false, YoungDiagram.mem_cells]
        intro hc
        have h0 := YoungDiagram.mem_iff_lt_rowLen.mp (ν.up_left_mem (Nat.zero_le _) le_rfl hc)
        omega
      have harm : μ.durfeeRightArm = ⊥ := hbot_of_row0 (by
        have := μ.durfeeRightArm_rowLen_zero_le; omega)
      have hleg : μ.durfeeBottomLeg = ⊥ := hbot_of_row0 (by
        have := μ.durfeeBottomLeg_rowLen_zero_le; omega)
      simp [harm, hleg]
    · constructor
      · rintro (⟨hi, _⟩ | ⟨h0, _⟩ | ⟨hdi, hmem⟩)
        · omega
        · omega
        · have := YoungDiagram.mem_iff_lt_colLen.mp hmem; omega
      · intro hi
        rcases lt_or_ge i μ.durfee with hlt | hge
        · exact Or.inl ⟨hlt, hd⟩
        · exact Or.inr (Or.inr ⟨hge, YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩)
  exact le_antisymm
    (Nat.le_of_not_lt fun h ↦ (lt_irrefl _) ((hiff _).mp h))
    (Nat.le_of_not_lt fun h ↦ (lt_irrefl _) ((hiff _).mpr h))

private lemma isSelfConjugate_ofDurfeeDecomp_self (d : ℕ) (β : YoungDiagram)
    (hβ : β.rowLen 0 ≤ d) : (YoungDiagram.ofDurfeeDecomp d β β hβ hβ).IsSelfConjugate := by
  rw [YoungDiagram.isSelfConjugate_iff]
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk,
    YoungDiagram.mem_ofDurfeeDecomp, YoungDiagram.mem_ofDurfeeDecomp]
  tauto

private lemma mem_restrictedParts {S : Finset ℕ} {n : ℕ} {p : n.Partition} :
    p ∈ restrictedParts S n ↔ ∀ a ∈ p.parts, a ∈ S := by
  rw [restrictedParts_def]
  simp

private lemma parts_toPartition_ofPartition {m : ℕ} (q : m.Partition) :
    ((YoungDiagram.ofPartition q).toPartition rfl).parts = q.parts := by
  rw [YoungDiagram.toPartition_parts,
    ← YoungDiagram.toPartition_parts _ (YoungDiagram.card_ofPartition q),
    YoungDiagram.toPartition_ofPartition]

private def scDurfeeToFun {n k : ℕ} (hkn : k ^ 2 ≤ n)
    (p : {p : n.Partition // p.IsSelfConjugate ∧ p.durfee = k}) :
    restrictedParts (evenPartsUpTo k) (n - k ^ 2) :=
  let μ := YoungDiagram.ofPartition p.1
  let β := μ.durfeeBottomLeg
  have hμsc : μ.IsSelfConjugate := Nat.Partition.isSelfConjugate_iff_ofPartition.mp p.2.1
  have hμd : μ.durfee = k := (Nat.Partition.durfee_ofPartition p.1).trans p.2.2
  have hcard : 2 * β.card = n - k ^ 2 := by
    have h1 := YoungDiagram.card_eq_durfee_sq_add μ
    have h2 : μ.durfeeRightArm = μ.durfeeBottomLeg := by
      rw [← YoungDiagram.durfeeRightArm_transpose, YoungDiagram.isSelfConjugate_iff.mp hμsc]
    rw [YoungDiagram.card_ofPartition, hμd, h2] at h1
    dsimp only [β]
    omega
  let q := β.toPartition rfl
  ⟨{ parts := q.parts.map (2 * ·)
     parts_pos := fun {a} ha ↦ by
       obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
       have := q.parts_pos hb; omega
     parts_sum := by
       rw [show (q.parts.map (2 * ·)).sum = 2 * q.parts.sum by
         induction q.parts using Multiset.induction_on with
         | empty => simp
         | cons x s ih => simp [ih]; ring, q.parts_sum, hcard] },
   mem_restrictedParts.mpr fun a ha ↦ by
     dsimp only at ha
     obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
     have hbpos : 0 < b := q.parts_pos hb
     have hble : b ≤ k := by
       have h1 : b ≤ q.largestPart := q.le_largestPart_of_mem hb
       have h2 : q.largestPart = β.rowLen 0 := by
         rw [q.largestPart_eq_rowLen_zero, YoungDiagram.ofPartition_toPartition]
       have h3 : β.rowLen 0 ≤ k := hμd ▸ μ.durfeeBottomLeg_rowLen_zero_le
       omega
     exact Finset.mem_image.mpr ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩⟩

private def scDurfeeInvFun {n k : ℕ} (hkn : k ^ 2 ≤ n)
    (r : restrictedParts (evenPartsUpTo k) (n - k ^ 2)) :
    {p : n.Partition // p.IsSelfConjugate ∧ p.durfee = k} :=
  have hr : ∀ a ∈ r.1.parts, 0 < a ∧ Even a ∧ a ≤ 2 * k := fun a ha ↦
    evenPartsUpTo_props (mem_restrictedParts.mp r.2 a ha)
  have hsum2 : 2 * (r.1.parts.map (· / 2)).sum = r.1.parts.sum := by
    have hmap : (r.1.parts.map (· / 2)).map (2 * ·) = r.1.parts := by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun a ha ↦ by
        obtain ⟨_, ⟨j, rfl⟩, _⟩ := hr a ha; dsimp; omega).trans (Multiset.map_id' _)
    have hmul (m : Multiset ℕ) : (m.map (2 * ·)).sum = 2 * m.sum := by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons x s ih => simp [ih]; ring
    rw [← hmul, hmap]
  let q : ((n - k ^ 2) / 2).Partition :=
    { parts := r.1.parts.map (· / 2)
      parts_pos := fun {a} ha ↦ by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
        obtain ⟨hbp, ⟨j, rfl⟩, _⟩ := hr b hb; omega
      parts_sum := by have := r.1.parts_sum; omega }
  let β := YoungDiagram.ofPartition q
  have hβ : β.rowLen 0 ≤ k := by
    rw [← q.largestPart_eq_rowLen_zero]
    rcases Nat.eq_zero_or_pos ((n - k ^ 2) / 2) with h0 | hpos
    · rw [Nat.Partition.largestPart_eq_zero_iff.mpr h0]; exact Nat.zero_le _
    · obtain ⟨b, hb, heq⟩ := Multiset.mem_map.mp (q.largestPart_mem_parts hpos)
      obtain ⟨_, _, hle⟩ := hr b hb; omega
  let μ := YoungDiagram.ofDurfeeDecomp k β β hβ hβ
  have hcard : μ.card = n := by
    rw [YoungDiagram.card_ofDurfeeDecomp, YoungDiagram.card_ofPartition]
    have := r.1.parts_sum
    omega
  let p := μ.toPartition hcard
  have hofp : YoungDiagram.ofPartition p = μ := YoungDiagram.ofPartition_toPartition hcard
  ⟨p, Nat.Partition.isSelfConjugate_iff_ofPartition.mpr
        (hofp.symm ▸ isSelfConjugate_ofDurfeeDecomp_self k β hβ),
    by rw [← Nat.Partition.durfee_ofPartition, hofp, YoungDiagram.durfee_ofDurfeeDecomp]⟩

private lemma scDurfeeToFun_parts {n k : ℕ} (hkn : k ^ 2 ≤ n)
    (p : {p : n.Partition // p.IsSelfConjugate ∧ p.durfee = k}) :
    (scDurfeeToFun hkn p).1.parts =
      (((YoungDiagram.ofPartition p.1).durfeeBottomLeg).toPartition rfl).parts.map (2 * ·) := rfl

private lemma ofPartition_scDurfeeInvFun {n k : ℕ} (hkn : k ^ 2 ≤ n)
    (r : restrictedParts (evenPartsUpTo k) (n - k ^ 2)) :
    ∃ (q : ((n - k ^ 2) / 2).Partition) (hβ : (YoungDiagram.ofPartition q).rowLen 0 ≤ k),
      q.parts = r.1.parts.map (· / 2) ∧
        YoungDiagram.ofPartition (scDurfeeInvFun hkn r).1 =
          YoungDiagram.ofDurfeeDecomp k (YoungDiagram.ofPartition q) (YoungDiagram.ofPartition q)
            hβ hβ := by
  dsimp only [scDurfeeInvFun]
  exact ⟨_, _, rfl, YoungDiagram.ofPartition_toPartition _⟩

private def scDurfeeEquiv {n k : ℕ} (hkn : k ^ 2 ≤ n) :
    {p : n.Partition // p.IsSelfConjugate ∧ p.durfee = k} ≃
      restrictedParts (evenPartsUpTo k) (n - k ^ 2) where
  toFun := scDurfeeToFun hkn
  invFun := scDurfeeInvFun hkn
  left_inv := fun ⟨p, hsc, hd⟩ ↦ by
    apply Subtype.ext
    apply YoungDiagram.ofPartition_injective
    set μ := YoungDiagram.ofPartition p
    have hμsc : μ.IsSelfConjugate := Nat.Partition.isSelfConjugate_iff_ofPartition.mp hsc
    have hμd : μ.durfee = k := (Nat.Partition.durfee_ofPartition p).trans hd
    have harm : μ.durfeeRightArm = μ.durfeeBottomLeg := by
      rw [← YoungDiagram.durfeeRightArm_transpose, YoungDiagram.isSelfConjugate_iff.mp hμsc]
    obtain ⟨q, hβ, hq_parts, hofp⟩ :=
      ofPartition_scDurfeeInvFun hkn (scDurfeeToFun hkn ⟨p, hsc, hd⟩)
    rw [scDurfeeToFun_parts, Multiset.map_map] at hq_parts
    have hq_eq : q.parts = (μ.durfeeBottomLeg.toPartition rfl).parts :=
      hq_parts.trans <|
        (Multiset.map_congr rfl fun a _ ↦ by dsimp; omega).trans (Multiset.map_id' _)
    have hcard_eq : μ.durfeeBottomLeg.card = (n - k ^ 2) / 2 := by
      have h1 := YoungDiagram.card_eq_durfee_sq_add μ
      rw [YoungDiagram.card_ofPartition, hμd, harm] at h1; omega
    have hβ_eq : YoungDiagram.ofPartition q = μ.durfeeBottomLeg := by
      have hpe : q = μ.durfeeBottomLeg.toPartition hcard_eq := by
        apply Nat.Partition.ext
        rw [hq_eq, YoungDiagram.toPartition_parts, YoungDiagram.toPartition_parts]
      rw [hpe, YoungDiagram.ofPartition_toPartition]
    rw [hofp]
    conv_rhs => rw [← YoungDiagram.ofDurfeeDecomp_durfee μ]
    have hμ_eq : ∀ (d : ℕ) (hdeq : d = μ.durfee) (α β : YoungDiagram)
        (hαe : α = μ.durfeeRightArm) (hβe : β = μ.durfeeBottomLeg)
        (hα : α.rowLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d),
        YoungDiagram.ofDurfeeDecomp d α β hα hβ =
          YoungDiagram.ofDurfeeDecomp μ.durfee μ.durfeeRightArm μ.durfeeBottomLeg
            μ.durfeeRightArm_rowLen_zero_le μ.durfeeBottomLeg_rowLen_zero_le := by
      rintro _ rfl _ _ rfl rfl _ _; rfl
    exact hμ_eq k hμd.symm _ _ (hβ_eq.trans harm.symm) hβ_eq _ _
  right_inv := fun ⟨r, hr⟩ ↦ by
    apply Subtype.ext
    apply Nat.Partition.ext
    obtain ⟨q, hβ, hq_parts, hofp⟩ := ofPartition_scDurfeeInvFun hkn ⟨r, hr⟩
    rw [scDurfeeToFun_parts, hofp, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp,
      parts_toPartition_ofPartition, hq_parts, Multiset.map_map]
    exact (Multiset.map_congr rfl fun a ha ↦ by
      obtain ⟨_, ⟨j, rfl⟩, _⟩ := evenPartsUpTo_props (mem_restrictedParts.mp hr a ha)
      dsimp; omega).trans (Multiset.map_id' _)

private lemma scDurfeeEquiv_card {n k : ℕ} (hkn : k ^ 2 ≤ n)
    (p : {p : n.Partition // p.IsSelfConjugate ∧ p.durfee = k}) :
    (scDurfeeEquiv hkn p).1.parts.card = durfeeExcess p.1 := by
  change (scDurfeeToFun hkn p).1.parts.card = durfeeExcess p.1
  rw [scDurfeeToFun_parts, Multiset.card_map, ← YoungDiagram.colLen_zero_ofPartition,
    YoungDiagram.ofPartition_toPartition, durfeeExcess_def,
    ← YoungDiagram.colLen_zero_ofPartition,
    colLen_zero_eq_durfee_add_bottomLeg (YoungDiagram.ofPartition p.1),
    Nat.Partition.durfee_ofPartition, Nat.add_sub_cancel_left]

/-- Combinatorial generating-series expansion
$\phi(q) = \sum_{n=0}^\infty (sc_e(n) - sc_o(n)) q^n$ for $\lVert q \rVert < 1$. -/
theorem mockThetaPhi_eq_tsum_scEven_sub_scOdd {q : ℂ} (hq : ‖q‖ < 1) :
    mockThetaPhi q = ∑' n : ℕ, ((scEvenCount n : ℂ) - (scOddCount n : ℂ)) * q ^ n := by
  have hq2 : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
  have hpos_ev (k : ℕ) : ∀ a ∈ evenPartsUpTo k, 0 < a := fun _ ha ↦ (evenPartsUpTo_props ha).1
  have hwt_c (k : ℕ) : ∀ a ∈ evenPartsUpTo k, ‖(-1 : ℂ) * q ^ a‖ < 1 := fun a ha ↦ by
    rw [norm_mul, norm_neg, norm_one, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (hpos_ev k a ha).ne'
  have hwt_r (k : ℕ) : ∀ a ∈ evenPartsUpTo k, ‖(1 : ℝ)‖ * ‖q‖ ^ a < 1 := fun a ha ↦ by
    rw [norm_one, one_mul]
    exact pow_lt_one₀ (norm_nonneg q) hq (hpos_ev k a ha).ne'
  let P : ℕ → ℕ → ℂ := fun k n ↦
    (if k ^ 2 ≤ n then
      (1 : ℂ) * ∑ r ∈ restrictedParts (evenPartsUpTo k) (n - k ^ 2),
        (r.parts.map fun _ ↦ (-1 : ℂ)).prod
    else 0) * q ^ n
  let R : ℕ → ℕ → ℝ := fun k n ↦
    (if k ^ 2 ≤ n then
      (1 : ℝ) * ∑ r ∈ restrictedParts (evenPartsUpTo k) (n - k ^ 2),
        (r.parts.map fun _ ↦ (1 : ℝ)).prod
    else 0) * ‖q‖ ^ n
  have hP_row (k : ℕ) : (∑' n : ℕ, P k n) = q ^ (k ^ 2) / qPochhammer (-q ^ 2) (q ^ 2) k := by
    have h1 := (tsum_restrictedParts (evenPartsUpTo k) (hpos_ev k) (fun _ ↦ (-1 : ℂ)) (hwt_c k)
      (k ^ 2) 1).2
    rw [one_mul, prod_even_inv_eq_qP_inv (-1 : ℂ) q k, neg_one_mul, ← div_eq_mul_inv] at h1
    exact h1
  have hR_row (k : ℕ) := real_tsum_restrictedParts (evenPartsUpTo k) (hpos_ev k) (fun _ ↦ (1 : ℝ))
    (norm_nonneg q) (hwt_r k) (fun _ _ ↦ zero_le_one) (k ^ 2) zero_le_one
  have hR_col : Summable fun k : ℕ ↦ ∑' n : ℕ, R k n := by
    have hc := qPInf_pos (by positivity : (0 : ℝ) ≤ ‖q‖ ^ 2) hq2 (by positivity) hq2
    refine ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right
      (qPochhammerInf (‖q‖ ^ 2) (‖q‖ ^ 2))⁻¹).of_nonneg_of_le
      (fun k ↦ tsum_nonneg fun n ↦ by
        dsimp only [R]
        split_ifs
        · exact mul_nonneg (mul_nonneg zero_le_one (Finset.sum_nonneg fun r _ ↦
            Multiset.prod_nonneg fun x hx ↦ by
              obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx; exact zero_le_one)) (by positivity)
        · exact mul_nonneg le_rfl (by positivity)) fun k ↦ ?_
    rw [(hR_row k).2, one_mul, prod_even_inv_eq_qP_inv (1 : ℝ) ‖q‖ k, one_mul, ← div_eq_mul_inv,
      ← div_eq_mul_inv]
    refine (div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_self_pow two_ne_zero k))
        (TauCeti.qPochhammer_pos hq2 (by positivity) hq2.le k).le).trans
      (div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) k) hc
        (qP_real_ge_inf (by positivity) hq2 (by positivity) hq2 le_rfl k))
  have hcomm := (double_tsum_comm (P := P) (R := R)
    (fun k n ↦ by
      dsimp only [R]
      split_ifs
      · exact mul_nonneg (mul_nonneg zero_le_one (Finset.sum_nonneg fun r _ ↦
          Multiset.prod_nonneg fun x hx ↦ by
            obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx; exact zero_le_one)) (by positivity)
      · exact mul_nonneg le_rfl (by positivity))
    (fun k n ↦ by
      dsimp only [P, R]
      rw [norm_mul, norm_pow]
      refine mulLeR ?_ (by positivity)
      split_ifs
      · rw [one_mul, one_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [norm_multiset_map_prod]
        simp
      · simp)
    (fun k ↦ (hR_row k).1) hR_col).2
  rw [mockThetaPhi_def, ← tsum_congr hP_row, hcomm]
  refine tsum_congr fun n ↦ ?_
  have hfin : (∑' k : ℕ, P k n) = ∑ k ∈ Frge (n + 1), P k n :=
    tsum_eq_sum fun k hk ↦ by
      rw [Finset.mem_range] at hk
      dsimp only [P]
      have hgt : ¬ k ^ 2 ≤ n := fun h ↦ by
        have := Nat.le_self_pow two_ne_zero k; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt, zero_mul]
  rw [hfin, ← Finset.sum_mul]
  congr 1
  have hfib : (∑ k ∈ Frge (n + 1),
      if k ^ 2 ≤ n then
        (1 : ℂ) * ∑ r ∈ restrictedParts (evenPartsUpTo k) (n - k ^ 2),
          (r.parts.map fun _ ↦ (-1 : ℂ)).prod
      else 0) =
      ∑ p ∈ (Finset.univ : Finset n.Partition).filter Nat.Partition.IsSelfConjugate,
        (-1 : ℂ) ^ durfeeExcess p := by
    have hmaps : ∀ p ∈ (Finset.univ : Finset n.Partition).filter Nat.Partition.IsSelfConjugate,
        p.durfee ∈ Frge (n + 1) := fun p _ ↦
      Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
        (Nat.le_self_pow two_ne_zero p.durfee).trans p.durfee_sq_le
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkn : k ^ 2 ≤ n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkn h, one_mul]
      refine (Finset.sum_bij
        (fun r hr ↦ ((scDurfeeEquiv hkn).symm ⟨r, hr⟩).1)
        (fun r hr ↦ by
          have hp := ((scDurfeeEquiv hkn).symm ⟨r, hr⟩).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hp)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by
          have := (scDurfeeEquiv hkn).symm.injective (Subtype.ext h)
          exact congrArg Subtype.val this)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨(scDurfeeEquiv hkn ⟨p, hp⟩).1, (scDurfeeEquiv hkn ⟨p, hp⟩).2,
            congrArg Subtype.val ((scDurfeeEquiv hkn).symm_apply_apply ⟨p, hp⟩)⟩)
        (fun r hr ↦ by
          have hcard := scDurfeeEquiv_card hkn ((scDurfeeEquiv hkn).symm ⟨r, hr⟩)
          rw [(scDurfeeEquiv hkn).apply_symm_apply] at hcard
          rw [Multiset.map_const', Multiset.prod_replicate, hcard]))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn, eq_comm]
      exact Finset.sum_eq_zero fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact absurd (hp.2 ▸ p.durfee_sq_le) hkn
  rw [hfib, sum_neg_one_pow_eq_card_sub_card, scEvenCount_def, scOddCount_def,
    scEvenSet_def, scOddSet_def]
  have hev_set : ((Finset.univ : Finset n.Partition).filter Nat.Partition.IsSelfConjugate).filter
      (fun p ↦ Even (durfeeExcess p)) =
      Finset.univ.filter fun p ↦ p.IsSelfConjugate ∧ Even (durfeeExcess p) := by
    ext p; simp
  have hodd_set : ((Finset.univ : Finset n.Partition).filter Nat.Partition.IsSelfConjugate).filter
      (fun p ↦ Odd (durfeeExcess p)) =
      Finset.univ.filter fun p ↦ p.IsSelfConjugate ∧ Odd (durfeeExcess p) := by
    ext p; simp
  rw [hev_set, hodd_set]

/-! ### Bivariate Generating Series $A_\phi(z; q)$ -/

private abbrev APhiBase := Σ k : ℕ, {A : Finset ℕ // A ∈ (Frge k).powerset}
private abbrev APhiP := Σ _ : APhiBase, Finset ℕ

private def aPhiP (k : ℕ) (A S : Finset ℕ) : Finset ℕ :=
  insert k (A.image (k + 1 + ·) ∪ S.image (2 * k + 1 + 2 * ·))

private lemma aPhiP_pr {k : ℕ} {A : Finset ℕ} (hAk : ∀ i ∈ A, i < k) (S : Finset ℕ) :
    let P := aPhiP k A S
    P.Nonempty ∧ P.card = 1 + A.card + S.card ∧
      (∑ x ∈ P, x) = k + (∑ i ∈ A, (k + 1 + i)) + (∑ j ∈ S, (2 * k + 1 + 2 * j)) ∧
      (∀ x ∈ P, k ≤ x) ∧ (∀ a ∈ P, Even a → a ≤ 2 * k) := by
  have hk : k ∉ A.image (k + 1 + ·) ∪ S.image (2 * k + 1 + 2 * ·) := by
    simp only [Finset.mem_union, Finset.mem_image, not_or]
    constructor <;> rintro ⟨_, _, _⟩ <;> omega
  have hd : Disjoint (A.image (k + 1 + ·)) (S.image (2 * k + 1 + 2 * ·)) := by
    rw [Finset.disjoint_left]
    rintro x hx hy
    simp only [Finset.mem_image] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx; obtain ⟨_, _, _⟩ := hy; have := hAk i hi; omega
  have hA : Set.InjOn (k + 1 + ·) A := fun _ _ _ _ h ↦ by dsimp at h; omega
  have hS : Set.InjOn (2 * k + 1 + 2 * ·) S := fun _ _ _ _ h ↦ by dsimp at h; omega
  refine ⟨insert_nonempty _ _,
    by dsimp only [aPhiP]; rw [card_insert_of_notMem hk, card_union_of_disjoint hd,
      card_image_of_injOn hA, card_image_of_injOn hS]; ring,
    by dsimp only [aPhiP]; rw [sum_insert hk, Finset.sum_union hd, sum_image hA, sum_image hS,
      add_assoc],
    fun x hx ↦ ?_, fun a ha ⟨_, _⟩ ↦ ?_⟩ <;>
    (simp only [aPhiP, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at *
     rcases ‹_› with rfl | ⟨i, hi, rfl⟩ | ⟨_, _, rfl⟩ <;>
       [(try omega); (try (have := hAk i hi; omega)); omega])

private lemma aPhiSig_ext {u v : Σ n : ℕ, aPhiSet n} (h1 : u.1 = v.1)
    (h2 : u.2.1.parts = v.2.1.parts) : u = v := by
  rcases u with ⟨_, _, _⟩; rcases v with ⟨_, _, _⟩
  dsimp at h1 h2; subst h1
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (ZeroAllowedDistinctPartition.ext h2)))

private def aPhiSig : APhiP ≃ Σ n : ℕ, aPhiSet n where
  toFun x :=
    let hp := aPhiP_pr (fun _ hi ↦ Finset.mem_range.mp (mem_powerset.mp x.1.2.2 hi)) x.2
    let p : ZeroAllowedDistinctPartition _ := ⟨aPhiP x.1.1 x.1.2.1 x.2, hp.1, hp.2.2.1⟩
    have hm : p.smallestPart = x.1.1 := le_antisymm
      (p.smallestPart_le_of_mem (Finset.mem_insert_self _ _)) (hp.2.2.2.1 _ p.smallestPart_mem)
    ⟨_, ⟨p, mem_aPhiSet.mpr fun a ha he ↦ by rw [hm]; exact hp.2.2.2.2 a ha he⟩⟩
  invFun y :=
    let k := y.2.1.smallestPart
    ⟨⟨k, ⟨(Frge k).filter (k + 1 + · ∈ y.2.1.parts), mem_powerset.mpr (filter_subset _ _)⟩⟩,
      (y.2.1.parts.filter (2 * k + 1 ≤ ·)).image fun x ↦ (x - (2 * k + 1)) / 2⟩
  left_inv := fun ⟨⟨k, ⟨A, hA⟩⟩, S⟩ ↦ by
    have hAk : ∀ i ∈ A, i < k := fun _ hi ↦ Finset.mem_range.mp (mem_powerset.mp hA hi)
    have hp := aPhiP_pr hAk S
    let p : ZeroAllowedDistinctPartition _ := ⟨aPhiP k A S, hp.1, hp.2.2.1⟩
    have hm : p.smallestPart = k := le_antisymm
      (p.smallestPart_le_of_mem (Finset.mem_insert_self k _)) (hp.2.2.2.1 _ p.smallestPart_mem)
    have hAe : ((Frge p.smallestPart).filter fun i ↦ p.smallestPart + 1 + i ∈ aPhiP k A S) =
        A := by
      rw [hm]; ext i
      simp only [Finset.mem_filter, Finset.mem_range, aPhiP, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image]
      refine ⟨fun ⟨_, hm'⟩ ↦ ?_, fun hi ↦ ⟨hAk i hi, Or.inr (Or.inl ⟨i, hi, rfl⟩)⟩⟩
      rcases hm' with _ | ⟨i', hi', _⟩ | ⟨_, _, _⟩ <;>
        [omega; exact (by omega : i' = i) ▸ hi'; omega]
    have hpe {x y : APhiBase} (hk : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
      rcases x with ⟨_, _, _⟩; rcases y with ⟨_, _, _⟩; dsimp at hk h2; subst hk
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext h2))
    refine Sigma.ext (hpe hm hAe) (heq_of_eq ?_)
    change ((aPhiP k A S).filter (2 * p.smallestPart + 1 ≤ ·)).image
      (fun u ↦ (u - (2 * p.smallestPart + 1)) / 2) = S
    rw [hm]; ext j
    simp only [Finset.mem_image, Finset.mem_filter, aPhiP, Finset.mem_insert, Finset.mem_union]
    refine ⟨?_, fun hj ↦ ⟨2 * k + 1 + 2 * j, ⟨Or.inr (Or.inr ⟨j, hj, rfl⟩), by omega⟩, by omega⟩⟩
    rintro ⟨u, ⟨hu, _⟩, rfl⟩
    rcases hu with rfl | ⟨i, hi, rfl⟩ | ⟨j', hj', rfl⟩ <;>
      [omega; (have := hAk i hi; omega);
        rwa [show (2 * k + 1 + 2 * j' - (2 * k + 1)) / 2 = j' by omega]]
  right_inv := fun ⟨n, p⟩ ↦ by
    set k := p.1.smallestPart
    set A := (Frge k).filter (k + 1 + · ∈ p.1.parts)
    set S := (p.1.parts.filter (2 * k + 1 ≤ ·)).image fun x ↦ (x - (2 * k + 1)) / 2
    have hodd {u : ℕ} (hu : u ∈ p.1.parts) (hg : 2 * k + 1 ≤ u) : Odd u := by
      by_contra hne
      have := mem_aPhiSet.mp p.2 u hu (Nat.not_odd_iff_even.mp hne); omega
    have hP : aPhiP k A S = p.1.parts := Finset.ext fun x ↦ by
      simp only [aPhiP, Finset.mem_insert, Finset.mem_union, Finset.mem_image, A, S,
        Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro (rfl | ⟨_, ⟨_, hm⟩, rfl⟩ | ⟨_, ⟨u, ⟨hu, _⟩, rfl⟩, rfl⟩)
        · exact p.1.smallestPart_mem
        · exact hm
        · obtain ⟨m, rfl⟩ := hodd hu (by omega)
          rwa [show 2 * k + 1 + 2 * ((2 * m + 1 - (2 * k + 1)) / 2) = 2 * m + 1 by omega]
      · rcases eq_or_lt_of_le (p.1.smallestPart_le_of_mem hx) with rfl | _
        · exact Or.inl rfl
        · rcases le_or_gt x (2 * k) with _ | _
          · exact Or.inr (Or.inl ⟨x - (k + 1), ⟨by omega,
              by rwa [show k + 1 + (x - (k + 1)) = x by omega]⟩, by omega⟩)
          · obtain ⟨m, rfl⟩ := hodd hx (by omega)
            exact Or.inr (Or.inr ⟨(2 * m + 1 - (2 * k + 1)) / 2,
              ⟨2 * m + 1, ⟨hx, by omega⟩, rfl⟩, by omega⟩)
    have hs := (aPhiP_pr (k := k) (A := A)
      (fun _ hi ↦ Finset.mem_range.mp (Finset.mem_filter.mp hi).1) S).2.2.1
    exact aPhiSig_ext (by rwa [hP, p.1.sum_eq, eq_comm] at hs) hP

private lemma sum_aPhiB_mul {R : Type*} [CommSemiring R] (n : ℕ) (φ : ℕ → R) :
    (∑ m ∈ Frge (n + 2), (aPhiBivar m n : R) * φ m) = ∑ p ∈ aPhiSet n, φ p.numParts := by
  simp_rw [aPhiBivar_def]
  exact sum_filt_mul (aPhiSet n) (·.numParts) (fun p _ ↦ Nat.lt_succ_of_le (nParts_le p)) φ

/-- Combinatorial generating-series expansion
$A_\phi(z; q) = \sum_{n=0}^\infty \left(\sum_{m=0}^{n+1} a_\phi(m, n) z^m\right) q^{n+1}$
for $\lVert q \rVert < 1$ and $z \in \mathbb{C}$, together with summability in $n$. -/
theorem aPhiBivarSeries_eq_tsum_aPhiBivar {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable (fun n : ℕ ↦ (∑ m ∈ Finset.range (n + 2), (aPhiBivar m n : ℂ) * z ^ m) *
        q ^ (n + 1)) ∧
      aPhiBivarSeries z q =
        ∑' n : ℕ, (∑ m ∈ Finset.range (n + 2), (aPhiBivar m n : ℂ) * z ^ m) * q ^ (n + 1) := by
  have hq2 := nsq_lt1 hq
  let g : APhiP → ℂ := fun x ↦ z ^ (1 + x.1.2.1.card + x.2.card) *
    q ^ (x.1.1 + (∑ i ∈ x.1.2.1, (x.1.1 + 1 + i)) + (∑ j ∈ x.2, (2 * x.1.1 + 1 + 2 * j)))
  have hgp (x : APhiBase) (S : Finset ℕ) : g ⟨x, S⟩ = z * q ^ x.1 *
      (∏ i ∈ x.2.1, (z * q ^ (x.1 + 1 + i))) *
      (∏ j ∈ S, (z * q ^ (2 * x.1 + 1) * (q ^ 2) ^ j)) := by
    rcases x with ⟨k, ⟨A, _⟩⟩; dsimp only [g]
    rw [show (∏ i ∈ A, (z * q ^ (k + 1 + i))) = z ^ A.card * q ^ (∑ i ∈ A, (k + 1 + i)) by
        rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum],
      show (∏ j ∈ S, (z * q ^ (2 * k + 1) * (q ^ 2) ^ j)) = z ^ S.card *
          q ^ (∑ j ∈ S, (2 * k + 1 + 2 * j)) by rw [prod_congr rfl fun j _ ↦ (by ring :
            z * q ^ (2 * k + 1) * (q ^ 2) ^ j = z * q ^ (2 * k + 1 + 2 * j)), prod_mul_distrib,
          prod_const, prod_pow_eq_pow_sum],
      pow_add, pow_add, pow_add, pow_add, pow_one]
    ring
  have hgn : Summable (fun x : APhiP ↦ ‖g x‖) := by
    rw [summable_sigma_of_nonneg fun _ ↦ norm_nonneg _]
    let E₂ := exp (‖z‖ * ∑' j : ℕ, ‖q ^ 2‖ ^ j)
    have hSb (x : APhiBase) : Summable (fun S : Finset ℕ ↦ ‖g ⟨x, S⟩‖) ∧
        (∑' S : Finset ℕ, ‖g ⟨x, S⟩‖) ≤
          ‖z * q ^ x.1 * ∏ i ∈ x.2.1, (z * q ^ (x.1 + 1 + i))‖ * E₂ := by
      have h1 := (hasSum_qPI hq2 (z * q ^ (2 * x.1 + 1))).1
      have hf (S : Finset ℕ) : ‖g ⟨x, S⟩‖ =
          ‖z * q ^ x.1 * ∏ i ∈ x.2.1, (z * q ^ (x.1 + 1 + i))‖ *
            ‖∏ j ∈ S, (z * q ^ (2 * x.1 + 1) * (q ^ 2) ^ j)‖ := by rw [hgp, norm_mul]
      refine ⟨(h1.1.mul_left _).congr fun S ↦ (hf S).symm, ?_⟩
      rw [tsum_congr hf, tsum_mul_left]
      exact mulLeL (h1.2.trans (exp_le_exp.mpr <| mulLeR (nrm_mul_pow_le hq z (2 * x.1 + 1))
        (tsum_nonneg fun _ ↦ by positivity))) (norm_nonneg _)
    refine ⟨fun x ↦ (hSb x).1, ?_⟩
    rw [summable_sigma_of_nonneg fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ((summable_geometric_of_lt_one (norm_nonneg q)
      hq).mul_left (‖z‖ * exp (‖z‖ * ∑' j : ℕ, ‖q‖ ^ j) * E₂)).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_⟩
    rw [tsum_fintype]
    refine (sum_le_sum fun A _ ↦ (hSb ⟨k, A⟩).2).trans ?_
    rw [← sum_mul, show (∑ A : {A // A ∈ (Frge k).powerset},
        ‖z * q ^ k * ∏ i ∈ A.1, (z * q ^ (k + 1 + i))‖) =
        ‖z‖ * ‖q‖ ^ k * ∏ i ∈ Frge k, (1 + ‖z‖ * ‖q‖ ^ (k + 1 + i)) by
      rw [prod_1add_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by simp [norm_pow, norm_prod],
      show ‖z‖ * exp (‖z‖ * ∑' j : ℕ, ‖q‖ ^ j) * E₂ * ‖q‖ ^ k =
        ‖z‖ * ‖q‖ ^ k * exp (‖z‖ * ∑' j : ℕ, ‖q‖ ^ j) * E₂ by ring]
    gcongr
    exact prod_1add_le hq ‖z‖ (norm_nonneg z) (k + 1 + ·) (fun _ _ h ↦ by dsimp; omega) k
  have hgw (x : APhiP) : g x = z ^ (aPhiSig x).2.1.numParts * q ^ (aPhiSig x).1 := by
    have hc := (aPhiP_pr (fun _ hi ↦ Finset.mem_range.mp (mem_powerset.mp x.1.2.2 hi)) x.2).2.1
    rw [ZeroAllowedDistinctPartition.numParts_def]
    dsimp only [aPhiSig, Equiv.coe_fn_mk, g]
    rw [hc]
  have hgs_sig : Summable fun y : Σ n : ℕ, aPhiSet n ↦ g (aPhiSig.symm y) :=
    (aPhiSig.symm.summable_iff (f := g)).mpr hgn.of_norm
  have hgn_sig : Summable fun y : Σ n : ℕ, aPhiSet n ↦ ‖g (aPhiSig.symm y)‖ :=
    (aPhiSig.symm.summable_iff (f := fun x ↦ ‖g x‖)).mpr hgn
  have hfiber (n : ℕ) : (∑ y : aPhiSet n, g (aPhiSig.symm ⟨n, y⟩)) =
      (∑ m ∈ Frge (n + 2), (aPhiBivar m n : ℂ) * z ^ m) * q ^ n := by
    rw [sum_aPhiB_mul n (z ^ ·), Finset.sum_mul, ← Finset.sum_coe_sort (aPhiSet n)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have h := hgw (aPhiSig.symm ⟨n, y⟩)
    rwa [aPhiSig.apply_symm_apply] at h
  have hsn : Summable fun n : ℕ ↦
      (∑ m ∈ Frge (n + 2), (aPhiBivar m n : ℂ) * z ^ m) * q ^ n := by
    have h1 := ((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp hgn_sig).2
    refine Summable.of_norm_bounded h1 fun n ↦ ?_
    rw [tsum_fintype, ← hfiber n]
    exact norm_sum_le _ _
  have hts : (∑' x : APhiP, g x) =
      ∑' n : ℕ, (∑ m ∈ Frge (n + 2), (aPhiBivar m n : ℂ) * z ^ m) * q ^ n := by
    rw [← aPhiSig.symm.tsum_eq g, hgs_sig.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
    exact tsum_congr fun n ↦ by rw [tsum_fintype, hfiber n]
  have h1 : (∑' x : APhiP, g x) =
      ∑' k : ℕ, z * q ^ k * qPochhammer (-z * q ^ (k + 1)) q k *
        qPochhammerInf (-z * q ^ (2 * k + 1)) (q ^ 2) := by
    have hn := (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp hgn
    have hx : Summable (fun x : APhiBase ↦ ∑' S : Finset ℕ, g ⟨x, S⟩) :=
      Summable.of_norm_bounded hn.2 fun x ↦ norm_tsum_le_tsum_norm (hn.1 x)
    rw [hgn.of_norm.tsum_sigma' (fun x ↦ (hn.1 x).of_norm),
      hx.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_fintype, show -z * q ^ (k + 1) = -(z * q ^ (k + 1)) by ring,
      qP_neg_sum (z * q ^ (k + 1)) q k, mul_sum, sum_mul]
    refine sum_congr rfl fun A _ ↦ ?_
    have hS := (hasSum_qPI hq2 (z * q ^ (2 * k + 1))).2.tsum_eq
    simp_rw [hgp ⟨k, A⟩]
    rw [tsum_mul_left, show -z * q ^ (2 * k + 1) = -(z * q ^ (2 * k + 1)) by ring, ← hS]
    congr 2
    exact prod_congr rfl fun _ _ ↦ by ring
  refine ⟨(hsn.mul_left q).congr fun n ↦ by ring, ?_⟩
  rw [aPhiBivarSeries_def, ← h1, hts, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

end Papers.arxiv_2202_03329
