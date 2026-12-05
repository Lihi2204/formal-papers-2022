module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reuben Wheeler, "Root structures of
   polynomials with sparse exponents", arXiv:2204.05046, https://arxiv.org/abs/2204.05046.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RingTheory.Polynomial.RootEnumeration

import PaperLib.RingTheory.MvPolynomial.CompleteSymmetric
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Sparse Polynomials, Signed Elementary Symmetric Functions, and Reference Heights

Definitions, norm bounds, and Vieta identities for sparse polynomials (`arXiv:2204.05046`,
Secs. 1--3, 5): `esymmNeg` (`S_j`, `main.tex` L230--232), `sparsePoly` / `sparsePolyReal`
(L103, L224--226, L259--260), `gapDeg` / `cumGapDeg` / `criticalIndexSet` (`eq:dDef`), and
`refHeight` (`def:hj` L273). Source discrepancies: none.
-/

public section

namespace Papers.arxiv_2204_05046

open Finset Polynomial

section EsymmNeg

/-- Signed elementary symmetric function `S_j(s) = (-1)^j * e_j(s)` on `s : Multiset ℂ`. -/
def esymmNeg (s : Multiset ℂ) (j : ℕ) : ℂ := (-1 : ℂ) ^ j * s.esymm j

theorem esymmNeg_def (s : Multiset ℂ) (j : ℕ) :
    esymmNeg s j = (-1 : ℂ) ^ j * s.esymm j := by rfl

theorem esymmNeg_eq_esymm_neg (s : Multiset ℂ) (j : ℕ) :
    esymmNeg s j = (s.map (-·)).esymm j := by rw [esymmNeg_def, Multiset.esymm_neg]

@[simp] theorem esymmNeg_zero (s : Multiset ℂ) : esymmNeg s 0 = 1 := by simp [esymmNeg_def]

@[simp] theorem esymmNeg_empty (j : ℕ) : esymmNeg 0 j = if j = 0 then 1 else 0 := by
  rcases j with _ | j
  · simp [esymmNeg_def]
  · rw [esymmNeg_def, Multiset.esymm_of_card_lt (by simp), mul_zero]; simp

theorem esymmNeg_one (s : Multiset ℂ) : esymmNeg s 1 = -s.sum := by
  rw [esymmNeg_eq_esymm_neg, Multiset.esymm_one, Multiset.sum_map_neg, Multiset.map_id']

theorem esymmNeg_of_card_lt {s : Multiset ℂ} {j : ℕ} (h : s.card < j) : esymmNeg s j = 0 := by
  rw [esymmNeg_def, Multiset.esymm_of_card_lt h, mul_zero]

/-- Top-degree signed symmetric function `S_{|s|}(s) = ∏_{z ∈ s} (-z)`. -/
theorem esymmNeg_card (s : Multiset ℂ) : esymmNeg s s.card = (s.map (-·)).prod := by
  rw [esymmNeg_eq_esymm_neg, Multiset.esymm, ← Multiset.card_map (-·) s,
    Multiset.powersetCard_self, Multiset.map_singleton, Multiset.sum_singleton]

theorem esymmNeg_cons (a : ℂ) (s : Multiset ℂ) (j : ℕ) :
    esymmNeg (a ::ₘ s) (j + 1) = esymmNeg s (j + 1) - a * esymmNeg s j := by
  simp only [esymmNeg_eq_esymm_neg, Multiset.map_cons, Multiset.esymm_cons]; ring

/-- Convolution identity for `esymmNeg` on a sum of two multisets. -/
theorem esymmNeg_add (s t : Multiset ℂ) (j : ℕ) :
    esymmNeg (s + t) j = ∑ l ∈ Finset.range (j + 1), esymmNeg s l * esymmNeg t (j - l) := by
  rw [esymmNeg_def, PaperLib.Multiset.esymm_add_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [esymmNeg_def, esymmNeg_def, show (-1 : ℂ) ^ j = (-1 : ℂ) ^ l * (-1 : ℂ) ^ (j - l) by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]]; ring

/-- Subset-splitting convolution for `esymmNeg` on `u ⊆ v`. -/
theorem esymmNeg_finset_split {ι : Type*} [DecidableEq ι] {u v : Finset ι} (huv : u ⊆ v)
    (f : ι → ℂ) (j : ℕ) : esymmNeg (v.val.map f) j = ∑ l ∈ Finset.range (j + 1),
      esymmNeg (u.val.map f) l * esymmNeg ((v \ u).val.map f) (j - l) := by
  have hv : v = u.disjUnion (v \ u) disjoint_sdiff_self_right := by
    rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset huv]
  conv_lhs => rw [hv, Finset.disjUnion_val, Multiset.map_add, esymmNeg_add]

theorem esymmNeg_map_smul (c : ℂ) (s : Multiset ℂ) (j : ℕ) :
    esymmNeg (s.map (c * ·)) j = c ^ j * esymmNeg s j := by
  have h : (s.map (c * ·)).esymm j = c ^ j * s.esymm j := by
    simpa [smul_eq_mul] using (Multiset.pow_smul_esymm c j s).symm
  rw [esymmNeg_def, esymmNeg_def, h]; ring

theorem esymmNeg_map_finset_eq_sum_powersetCard {ι : Type*} (u : Finset ι) (f : ι → ℂ)
    (j : ℕ) : esymmNeg (u.val.map f) j = ∑ t ∈ u.powersetCard j, ∏ i ∈ t, (-f i) := by
  rw [esymmNeg_eq_esymm_neg, Multiset.map_map]
  simpa [Function.comp_def] using Finset.esymm_map_val (fun i ↦ -f i) u j

/-- Powerset-card expansion of `esymmNeg` for a `Fintype`-indexed family `f`. -/
theorem esymmNeg_map_eq_sum_powersetCard {ι : Type*} [Fintype ι] (f : ι → ℂ) (j : ℕ) :
    esymmNeg ((Finset.univ : Finset ι).val.map f) j =
      ∑ t ∈ (Finset.univ : Finset ι).powersetCard j, ∏ i ∈ t, (-f i) :=
  esymmNeg_map_finset_eq_sum_powersetCard Finset.univ f j

private lemma norm_multiset_sum_le (m : Multiset ℂ) : ‖m.sum‖ ≤ (m.map norm).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simpa using (norm_add_le a s.sum).trans (add_le_add_right ih _)

private lemma norm_multiset_prod_le_pow {t : Multiset ℂ} {R : ℝ} (ht : ∀ z ∈ t, ‖z‖ ≤ R)
    (htne : t ≠ 0) : ‖t.prod‖ ≤ R ^ t.card := by
  induction t using Multiset.induction_on with
  | empty => exact (htne rfl).elim
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
    have ha : ‖a‖ ≤ R := ht a (Multiset.mem_cons_self a s)
    by_cases hs : s = 0
    · subst hs; simp [ha]
    · exact mul_le_mul ha (ih (fun z hz ↦ ht z (Multiset.mem_cons_of_mem hz)) hs)
        (norm_nonneg _) ((norm_nonneg a).trans ha)

/-- Uniform norm bound `‖S_j(s)‖ ≤ binom(|s|, j) * R^j` when `∀ z ∈ s, ‖z‖ ≤ R`. -/
theorem norm_esymmNeg_le {s : Multiset ℂ} {R : ℝ} (hs : ∀ z ∈ s, ‖z‖ ≤ R) (j : ℕ) :
    ‖esymmNeg s j‖ ≤ (s.card.choose j : ℝ) * R ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | _; · simp
  by_cases hcard : s.card < j
  · rw [esymmNeg_of_card_lt hcard, norm_zero, Nat.choose_eq_zero_of_lt hcard]; simp
  rw [esymmNeg_eq_esymm_neg, Multiset.esymm]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_map_le_sum_map _ (fun _ ↦ R ^ j) fun t ht ↦ ?_).trans
    (by simp [Multiset.card_powersetCard])
  obtain ⟨htsub, htcard⟩ := Multiset.mem_powersetCard.mp ht
  have htne : t ≠ 0 := fun h0 ↦ by rw [h0, Multiset.card_zero] at htcard; omega
  rw [← htcard]
  exact norm_multiset_prod_le_pow (fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le htsub hw)
    simpa [norm_neg] using hs z hz) htne

private lemma orderEmbOfFin_ge_aux {n m : ℕ} (t : Finset (Fin n)) (ht : t.card = m) :
    ∀ k (hk : k < m), k ≤ (t.orderEmbOfFin ht ⟨k, hk⟩).1
  | 0, _ => Nat.zero_le _
  | k + 1, hk => Nat.succ_le_of_lt (lt_of_le_of_lt
    (orderEmbOfFin_ge_aux t ht k (Nat.lt_of_succ_lt hk))
    ((t.orderEmbOfFin ht).strictMono (by simp [Fin.lt_def])))

/-- For norm-antitone `z : Fin n → ℂ` and `t.card = m`, `‖∏ i ∈ t, (-z i)‖` is bounded by
the product of the top `m` norms. -/
theorem norm_prod_neg_le_of_antitone {n : ℕ} {z : Fin n → ℂ} (hz : Antitone fun i ↦ ‖z i‖)
    {t : Finset (Fin n)} {m : ℕ} (ht : t.card = m) : ‖∏ i ∈ t, (-z i)‖ ≤
      ∏ r : Fin m, ‖z (Fin.castLE (by simpa [ht] using Finset.card_le_univ t) r)‖ := by
  let e := t.orderEmbOfFin ht
  have himg : (Finset.univ : Finset (Fin m)).image e = t := Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ let ⟨r, _, hr⟩ := Finset.mem_image.mp hx; hr ▸ Finset.orderEmbOfFin_mem t ht r)
    (by rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin, ht])
  rw [norm_prod, show (∏ i ∈ t, ‖-z i‖) = ∏ r : Fin m, ‖z (e r)‖ by
    conv_lhs => rw [← himg]
    rw [Finset.prod_image fun _ _ _ _ h ↦ e.injective h]; simp only [norm_neg]]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    fun r _ ↦ hz (orderEmbOfFin_ge_aux t ht r.1 r.2)

private lemma norm_sum_neg_prod_le {n : ℕ} (z : Fin n → ℂ) (S : Finset (Finset (Fin n)))
    {B : ℝ} (hS : ∀ t ∈ S, ‖∏ i ∈ t, (-z i)‖ ≤ B) :
    ‖∑ t ∈ S, ∏ i ∈ t, (-z i)‖ ≤ (S.card : ℝ) * B :=
  (norm_sum_le _ _).trans <| (Finset.sum_le_sum hS).trans (by simp)

/-- Ordered norm bound on `esymmNeg (Finset.univ.val.map z) m` when `i ↦ ‖z i‖` is antitone. -/
theorem norm_esymmNeg_le_of_antitone {n : ℕ} {z : Fin n → ℂ} (hz : Antitone fun i ↦ ‖z i‖)
    {m : ℕ} (hm : m ≤ n) : ‖esymmNeg (Finset.univ.val.map z) m‖ ≤
      (n.choose m : ℝ) * ∏ r : Fin m, ‖z (Fin.castLE hm r)‖ := by
  rw [esymmNeg_map_eq_sum_powersetCard]
  simpa [Finset.card_powersetCard] using norm_sum_neg_prod_le z
    ((Finset.univ : Finset (Fin n)).powersetCard m) (B := ∏ r : Fin m, ‖z (Fin.castLE hm r)‖)
    fun t ht ↦ norm_prod_neg_le_of_antitone hz (Finset.mem_powersetCard.mp ht).2

/-- Sharper ordered bound when `t` has cardinality `m` and contains an index `i ≥ D`. -/
theorem norm_prod_neg_le_of_antitone_of_exists_ge {n : ℕ} {z : Fin n → ℂ}
    (hz : Antitone fun i ↦ ‖z i‖) {t : Finset (Fin n)} {m D : ℕ} (ht : t.card = m)
    (hD : D < n) (hex : ∃ i ∈ t, D ≤ i.1) : ‖∏ i ∈ t, (-z i)‖ ≤ (∏ r : Fin (m - 1),
      ‖z (Fin.castLE (by have h := Finset.card_le_univ t; simp at h; omega) r)‖) *
      ‖z ⟨D, hD⟩‖ := by
  classical
  obtain ⟨i₀, hi₀, hi₀D⟩ := hex
  have herase : (t.erase i₀).card = m - 1 := by rw [Finset.card_erase_of_mem hi₀, ht]
  rw [show ∏ i ∈ t, (-z i) = (∏ i ∈ t.erase i₀, (-z i)) * (-z i₀) by
    rw [← Finset.mul_prod_erase t (fun i ↦ -z i) hi₀, mul_comm], norm_mul, norm_neg]
  exact mul_le_mul (by simpa using norm_prod_neg_le_of_antitone hz herase) (hz hi₀D)
    (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- Bounds the sum of `∏ i ∈ t, (-z i)` over `m`-subsets containing an index `≥ D`. -/
theorem norm_sum_powersetCard_of_exists_ge_le {n : ℕ} {z : Fin n → ℂ}
    (hz : Antitone fun i ↦ ‖z i‖) {m D : ℕ} (hm : m ≤ n) (hD : D < n) :
    ‖∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).filter
          (fun t ↦ ∃ i ∈ t, D ≤ i.1), ∏ i ∈ t, (-z i)‖ ≤ (n.choose m : ℝ) *
        ((∏ r : Fin (m - 1), ‖z (Fin.castLE (by omega) r)‖) * ‖z ⟨D, hD⟩‖) := by
  set S := ((Finset.univ : Finset (Fin n)).powersetCard m).filter (fun t ↦ ∃ i ∈ t, D ≤ i.1)
  have hcard : (S.card : ℝ) ≤ (n.choose m : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [Finset.card_powersetCard])
  refine (norm_sum_neg_prod_le z S fun t ht ↦ ?_).trans (mul_le_mul_of_nonneg_right hcard
    (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)))
  exact norm_prod_neg_le_of_antitone_of_exists_ge hz
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2 hD (Finset.mem_filter.mp ht).2

/-- Separating `∏_{r < j} (-z_r)` from `esymmNeg (univ.val.map z) j` bounds the remainder by
`(binom(n, j) - 1) * (∏_{r < j - 1} ‖z_r‖) * ‖z_j‖`. -/
theorem norm_esymmNeg_sub_prod_le_of_antitone {n : ℕ} {z : Fin n → ℂ}
    (hz : Antitone fun i ↦ ‖z i‖) {j : ℕ} (hjn : j < n) :
    ‖esymmNeg (Finset.univ.val.map z) j - ∏ r : Fin j, (-z (Fin.castLE hjn.le r))‖ ≤
      ((n.choose j : ℝ) - 1) *
        ((∏ r : Fin (j - 1), ‖z (Fin.castLE (by omega) r)‖) * ‖z ⟨j, hjn⟩‖) := by
  classical
  let top : Finset (Fin n) := (Finset.univ : Finset (Fin j)).image (Fin.castLE hjn.le)
  have htop_card : top.card = j := by
    rw [card_image_of_injective _ (Fin.castLE_injective hjn.le), card_fin]
  have htop_mem : top ∈ (Finset.univ : Finset (Fin n)).powersetCard j :=
    mem_powersetCard.mpr ⟨subset_univ top, htop_card⟩
  have htop_prod : ∏ i ∈ top, (-z i) = ∏ r : Fin j, (-z (Fin.castLE hjn.le r)) :=
    prod_image fun _ _ _ _ hab ↦ Fin.castLE_injective hjn.le hab
  rw [esymmNeg_map_eq_sum_powersetCard, ← htop_prod, ← sum_erase_eq_sub htop_mem]
  have hle := norm_sum_neg_prod_le z (((Finset.univ : Finset (Fin n)).powersetCard j).erase top)
    (B := (∏ r : Fin (j - 1), ‖z (Fin.castLE (by omega) r)‖) * ‖z ⟨j, hjn⟩‖) fun t ht ↦ by
      obtain ⟨ht_ne, ht_mem⟩ := mem_erase.mp ht
      have ht_card : t.card = j := (mem_powersetCard.mp ht_mem).2
      have hex : ∃ i ∈ t, j ≤ i.1 := by
        by_contra hno; push Not at hno
        exact ht_ne (eq_of_subset_of_card_le (fun i hi ↦ mem_image.mpr
          ⟨⟨i.1, hno i hi⟩, mem_univ _, rfl⟩) (by rw [ht_card, htop_card]))
      exact norm_prod_neg_le_of_antitone_of_exists_ge hz ht_card hjn hex
  simpa [card_erase_of_mem htop_mem, card_powersetCard, Nat.cast_sub (Nat.choose_pos hjn.le)]
    using hle

end EsymmNeg

section SparsePoly

/-- Complex polynomial with sparse exponents `k : Fin (L + 1) → ℕ` and coefficients `c`. -/
noncomputable def sparsePoly {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ) : ℂ[X] :=
  ∑ j : Fin (L + 1), C (c j) * X ^ k j

theorem sparsePoly_def {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ) :
    sparsePoly k c = ∑ j : Fin (L + 1), C (c j) * X ^ k j := by rfl

@[simp] theorem eval_sparsePoly {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ) (w : ℂ) :
    (sparsePoly k c).eval w = ∑ j : Fin (L + 1), c j * w ^ k j := by
  simp [sparsePoly_def, Polynomial.eval_finsetSum]

/-- Real polynomial with sparse exponents `k : Fin (L + 1) → ℕ` and coefficients `c`. -/
noncomputable def sparsePolyReal {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℝ) : ℝ[X] :=
  ∑ j : Fin (L + 1), C (c j) * X ^ k j

theorem sparsePolyReal_def {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℝ) :
    sparsePolyReal k c = ∑ j : Fin (L + 1), C (c j) * X ^ k j := by rfl

@[simp] theorem eval_sparsePolyReal {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℝ) (t : ℝ) :
    (sparsePolyReal k c).eval t = ∑ j : Fin (L + 1), c j * t ^ k j := by
  simp [sparsePolyReal_def, Polynomial.eval_finsetSum]

theorem map_ofReal_sparsePolyReal {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℝ) :
    (sparsePolyReal k c).map Complex.ofRealHom = sparsePoly k (fun j ↦ (c j : ℂ)) := by
  simp [sparsePolyReal_def, sparsePoly_def, Polynomial.map_sum]

theorem map_algebraMap_sparsePolyReal {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℝ) :
    (sparsePolyReal k c).map (algebraMap ℝ ℂ) = sparsePoly k (fun j ↦ (c j : ℂ)) :=
  map_ofReal_sparsePolyReal k c

@[simp] theorem isRootEnumeration_sparsePolyReal_iff {L : ℕ} (k : Fin (L + 1) → ℕ)
    (c : Fin (L + 1) → ℝ) {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    Polynomial.IsRootEnumeration (sparsePolyReal k c) z ↔
      Polynomial.IsRootEnumeration (sparsePoly k (fun j ↦ (c j : ℂ))) z := by
  rw [Polynomial.isRootEnumeration_iff, Polynomial.isRootEnumeration_iff,
    map_algebraMap_sparsePolyReal, Algebra.algebraMap_self, Polynomial.map_id]

theorem coeff_sparsePoly_eq_sum {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ) (m : ℕ) :
    (sparsePoly k c).coeff m = ∑ j : Fin (L + 1), if m = k j then c j else 0 := by
  rw [sparsePoly_def, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_C_mul_X_pow]

@[simp] theorem coeff_sparsePoly_apply {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (c : Fin (L + 1) → ℂ) (j : Fin (L + 1)) : (sparsePoly k c).coeff (k j) = c j := by
  rw [coeff_sparsePoly_eq_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp
  · exact fun i _ hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hk.injective h.symm) hij

theorem coeff_sparsePoly_eq_zero {L : ℕ} {k : Fin (L + 1) → ℕ} (c : Fin (L + 1) → ℂ) {m : ℕ}
    (hm : ∀ j, k j ≠ m) : (sparsePoly k c).coeff m = 0 := by
  rw [coeff_sparsePoly_eq_sum]
  exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm (hm j)

/-- Characterization of all coefficients of `sparsePoly k c` when `k` is strictly monotone. -/
theorem coeff_sparsePoly_eq {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (c : Fin (L + 1) → ℂ) (m : ℕ) :
    (sparsePoly k c).coeff m = if h : ∃ j, m = k j then c (Classical.choose h) else 0 := by
  by_cases h : ∃ j, m = k j
  · rw [dite_eq_left h]; conv_lhs => rw [Classical.choose_spec h]
    exact coeff_sparsePoly_apply hk c _
  · rw [dite_eq_right h]; push Not at h; exact coeff_sparsePoly_eq_zero c (fun j ↦ (h j).symm)

theorem coeff_sparsePoly_zero {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) (c : Fin (L + 1) → ℂ) : (sparsePoly k c).coeff 0 = c 0 := by
  simpa [hk0] using coeff_sparsePoly_apply hk c 0

theorem sparsePoly_ne_zero {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hc : c (Fin.last L) ≠ 0) : sparsePoly k c ≠ 0 := by
  intro h0; have h := congrArg (fun p : ℂ[X] ↦ p.coeff (k (Fin.last L))) h0
  rw [coeff_sparsePoly_apply hk, coeff_zero] at h; exact hc h

/-- When `k` is strictly monotone and `c (Fin.last L) ≠ 0`, `natDegree (sparsePoly k c) = k L`. -/
theorem natDegree_sparsePoly {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hc : c (Fin.last L) ≠ 0) :
    (sparsePoly k c).natDegree = k (Fin.last L) := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ coeff_sparsePoly_eq_zero c fun j ↦ ?_)
    (by rw [coeff_sparsePoly_apply hk]; exact hc)
  have := hk.monotone (Fin.le_last j); omega

theorem leadingCoeff_sparsePoly {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hc : c (Fin.last L) ≠ 0) :
    (sparsePoly k c).leadingCoeff = c (Fin.last L) := by
  rw [Polynomial.leadingCoeff, natDegree_sparsePoly hk hc, coeff_sparsePoly_apply hk]

@[simp] theorem coeff_sparsePolyReal_apply {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (c : Fin (L + 1) → ℝ) (j : Fin (L + 1)) : (sparsePolyReal k c).coeff (k j) = c j := by
  have h := congrArg (fun p : ℂ[X] ↦ p.coeff (k j)) (map_ofReal_sparsePolyReal k c)
  rw [coeff_map, coeff_sparsePoly_apply hk] at h; exact Complex.ofReal_inj.mp h

theorem natDegree_sparsePolyReal {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℝ} (hc : c (Fin.last L) ≠ 0) :
    (sparsePolyReal k c).natDegree = k (Fin.last L) := by
  have h := natDegree_sparsePoly (c := fun j ↦ (c j : ℂ)) hk (Complex.ofReal_ne_zero.mpr hc)
  rwa [← map_ofReal_sparsePolyReal,
    Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective] at h

private lemma exists_sorted_of_splits {R : Type*} [CommRing R] [Algebra R ℂ] {p : R[X]}
    (hsplit : (p.map (algebraMap R ℂ)).Splits)
    (hdeg : (p.map (algebraMap R ℂ)).natDegree = Fintype.card (Fin p.natDegree)) :
    ∃ z : Fin p.natDegree → ℂ, Polynomial.IsRootEnumeration p z ∧ Antitone (fun i ↦ ‖z i‖) := by
  obtain ⟨w, hw⟩ := (Polynomial.exists_isRootEnumeration_iff_splits hdeg).mpr hsplit
  let σ := Tuple.sortDesc (fun i ↦ ‖w i‖)
  exact ⟨w ∘ σ, (Polynomial.isRootEnumeration_comp_equiv_iff σ).mpr hw,
    by simpa [Function.comp_def] using Tuple.antitone_sortDesc (fun i ↦ ‖w i‖)⟩

/-- Every complex polynomial `p` admits a norm-antitone root enumeration. -/
theorem exists_sorted_isRootEnumeration (p : ℂ[X]) :
    ∃ z : Fin p.natDegree → ℂ, Polynomial.IsRootEnumeration p z ∧ Antitone (fun i ↦ ‖z i‖) :=
  exists_sorted_of_splits (by simpa using IsAlgClosed.splits p) (by simp)

/-- Every real polynomial `p` admits a norm-antitone complex root enumeration. -/
theorem exists_sorted_isRootEnumeration_real (p : ℝ[X]) :
    ∃ z : Fin p.natDegree → ℂ, Polynomial.IsRootEnumeration p z ∧ Antitone (fun i ↦ ‖z i‖) :=
  exists_sorted_of_splits (IsAlgClosed.splits _) (by
    rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℝ ℂ)]; simp)

/-- A sparse polynomial with `StrictMono k` and `c L ≠ 0` admits a norm-antitone root enumeration
indexed by `Fin (k (Fin.last L))`. -/
theorem exists_sorted_isRootEnumeration_sparsePoly {L : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) {c : Fin (L + 1) → ℂ} (hc : c (Fin.last L) ≠ 0) :
    ∃ z : Fin (k (Fin.last L)) → ℂ,
      Polynomial.IsRootEnumeration (sparsePoly k c) z ∧ Antitone (fun i ↦ ‖z i‖) := by
  obtain ⟨w, hw, hanti⟩ := exists_sorted_isRootEnumeration (sparsePoly k c)
  let e := (Fin.castOrderIso (natDegree_sparsePoly hk hc).symm).toEquiv
  exact ⟨w ∘ e, (Polynomial.isRootEnumeration_comp_equiv_iff e).mpr hw, fun _ _ hij ↦ hanti hij⟩

theorem root_ne_zero_of_coeff_zero_ne_zero {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) {ι : Type*} [Fintype ι]
    {z : ι → ℂ} (hz : Polynomial.IsRootEnumeration (sparsePoly k c) z) (i : ι) : z i ≠ 0 := by
  intro hzi
  have hmem : z i ∈ (sparsePoly k c).rootSet ℂ := hz.range_eq_rootSet ▸ Set.mem_range_self i
  have heval : (sparsePoly k c).eval 0 = 0 := by
    simpa [hzi] using (Polynomial.mem_rootSet'.mp hmem).2
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_sparsePoly_zero hk hk0] at heval; exact hc0 heval

theorem norm_root_pos_of_coeff_zero_ne_zero {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) {ι : Type*} [Fintype ι]
    {z : ι → ℂ} (hz : Polynomial.IsRootEnumeration (sparsePoly k c) z) (i : ι) :
    0 < ‖z i‖ := norm_pos_iff.mpr (root_ne_zero_of_coeff_zero_ne_zero hk hk0 hc0 hz i)

/-- Master Vieta identity for `sparsePoly k c`. -/
theorem esymmNeg_sparsePoly_eq_coeff_div {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) ≠ 0) {z : Fin (k (Fin.last L)) → ℂ}
    (hz : Polynomial.IsRootEnumeration (sparsePoly k c) z) {j : ℕ} (hj : j ≤ k (Fin.last L)) :
    esymmNeg (Finset.univ.val.map z) j =
      (sparsePoly k c).coeff (k (Fin.last L) - j) / c (Fin.last L) := by
  have hdeg := natDegree_sparsePoly hk hcL
  have hcard : Multiset.card (sparsePoly k c).roots = (sparsePoly k c).natDegree := by
    simpa [Algebra.algebraMap_self, hdeg] using hz.card_roots
  have hvieta := Polynomial.coeff_eq_esymm_roots_of_card hcard
    (k := k (Fin.last L) - j) (hdeg ▸ Nat.sub_le _ _)
  have hroots : (sparsePoly k c).roots = Finset.univ.val.map z := by
    simpa [Algebra.algebraMap_self] using Polynomial.isRootEnumeration_iff.mp hz
  rw [hdeg, leadingCoeff_sparsePoly hk hcL, Nat.sub_sub_self hj, hroots, mul_assoc,
    ← esymmNeg_def] at hvieta
  exact eq_div_of_mul_eq hcL (by rw [mul_comm, hvieta])

/-- Vieta formula at a critical exponent difference `j = k (Fin.last L) - k idx`. -/
theorem esymmNeg_sparsePoly_eq_div {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) ≠ 0) {z : Fin (k (Fin.last L)) → ℂ}
    (hz : Polynomial.IsRootEnumeration (sparsePoly k c) z) (idx : Fin (L + 1)) :
    esymmNeg (Finset.univ.val.map z) (k (Fin.last L) - k idx) = c idx / c (Fin.last L) := by
  rw [esymmNeg_sparsePoly_eq_coeff_div hk hcL hz (Nat.sub_le _ _),
    Nat.sub_sub_self (hk.monotone (Fin.le_last idx)), coeff_sparsePoly_apply hk]

/-- Vanishing of `esymmNeg` away from the exponent differences `k (Fin.last L) - k idx`. -/
theorem esymmNeg_sparsePoly_eq_zero {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) ≠ 0) {z : Fin (k (Fin.last L)) → ℂ}
    (hz : Polynomial.IsRootEnumeration (sparsePoly k c) z) {j : ℕ}
    (hj : j ≤ k (Fin.last L)) (hnot : ∀ idx : Fin (L + 1), j ≠ k (Fin.last L) - k idx) :
    esymmNeg (Finset.univ.val.map z) j = 0 := by
  rw [esymmNeg_sparsePoly_eq_coeff_div hk hcL hz hj, coeff_sparsePoly_eq_zero c, zero_div]
  intro idx hidx; have := hk.monotone (Fin.le_last idx); exact hnot idx (by omega)

end SparsePoly

section CriticalIndices

/-- Gap degrees `d_j = k_{L - j + 1} - k_{L - j}` for `1 ≤ j ≤ L`, and `0` otherwise. -/
def gapDeg {L : ℕ} (k : Fin (L + 1) → ℕ) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ L then k ⟨L - j + 1, by omega⟩ - k ⟨L - j, by omega⟩ else 0

theorem gapDeg_def {L : ℕ} (k : Fin (L + 1) → ℕ) (j : ℕ) : gapDeg k j =
    if h : 1 ≤ j ∧ j ≤ L then k ⟨L - j + 1, by omega⟩ - k ⟨L - j, by omega⟩ else 0 := by rfl

@[simp] theorem gapDeg_zero {L : ℕ} (k : Fin (L + 1) → ℕ) : gapDeg k 0 = 0 := by simp [gapDeg_def]

theorem gapDeg_of_gt {L : ℕ} (k : Fin (L + 1) → ℕ) {j : ℕ} (hj : L < j) : gapDeg k j = 0 := by
  rw [gapDeg_def, dite_eq_right (by omega)]

theorem gapDeg_apply {L : ℕ} (k : Fin (L + 1) → ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjL : j ≤ L) :
    gapDeg k j = k ⟨L - j + 1, by omega⟩ - k ⟨L - j, by omega⟩ := by
  rw [gapDeg_def, dite_eq_left ⟨hj1, hjL⟩]

theorem gapDeg_pos {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k) {j : ℕ}
    (hj1 : 1 ≤ j) (hjL : j ≤ L) : 0 < gapDeg k j := by
  rw [gapDeg_apply k hj1 hjL]; exact Nat.sub_pos_of_lt (hk (by simp [Fin.lt_def]))

/-- Cumulative gap degrees `D_j = k_L - k_{L - j}` for `j ≤ L`, and `k_L` for `j > L`. -/
def cumGapDeg {L : ℕ} (k : Fin (L + 1) → ℕ) (j : ℕ) : ℕ :=
  if h : j ≤ L then k (Fin.last L) - k ⟨L - j, by omega⟩ else k (Fin.last L)

theorem cumGapDeg_def {L : ℕ} (k : Fin (L + 1) → ℕ) (j : ℕ) : cumGapDeg k j =
    if h : j ≤ L then k (Fin.last L) - k ⟨L - j, by omega⟩ else k (Fin.last L) := by rfl

@[simp] theorem cumGapDeg_zero {L : ℕ} (k : Fin (L + 1) → ℕ) : cumGapDeg k 0 = 0 := by
  simp [cumGapDeg_def, Fin.last]

theorem cumGapDeg_of_le {L : ℕ} (k : Fin (L + 1) → ℕ) {j : ℕ} (hj : j ≤ L) :
    cumGapDeg k j = k (Fin.last L) - k ⟨L - j, by omega⟩ := by rw [cumGapDeg_def, dite_eq_left hj]

theorem cumGapDeg_of_gt {L : ℕ} (k : Fin (L + 1) → ℕ) {j : ℕ} (hj : L < j) :
    cumGapDeg k j = k (Fin.last L) := by rw [cumGapDeg_def, dite_eq_right (by omega)]

theorem cumGapDeg_last {L : ℕ} {k : Fin (L + 1) → ℕ} (hk0 : k 0 = 0) :
    cumGapDeg k L = k (Fin.last L) := by rw [cumGapDeg_of_le k le_rfl]; simp [hk0]

theorem cumGapDeg_le_last {L : ℕ} (k : Fin (L + 1) → ℕ) (j : ℕ) :
    cumGapDeg k j ≤ k (Fin.last L) := by
  by_cases hj : j ≤ L
  · rw [cumGapDeg_of_le k hj]; exact Nat.sub_le _ _
  · rw [cumGapDeg_of_gt k (Nat.lt_of_not_le hj)]

theorem cumGapDeg_lt_last {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k) {j : ℕ}
    (hj : j < L) : cumGapDeg k j < k (Fin.last L) := by
  rw [cumGapDeg_of_le k hj.le]
  have := hk (Fin.mk_lt_mk.mpr (Nat.sub_pos_of_lt hj) : (0 : Fin _) < ⟨L - j, by omega⟩)
  have := hk.monotone (Fin.le_last (⟨L - j, by omega⟩ : Fin (L + 1))); omega

/-- Recurrence `cumGapDeg k (j + 1) = cumGapDeg k j + gapDeg k (j + 1)` for `j < L`. -/
theorem cumGapDeg_succ {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : Monotone k) {j : ℕ} (hj : j < L) :
    cumGapDeg k (j + 1) = cumGapDeg k j + gapDeg k (j + 1) := by
  rw [cumGapDeg_of_le k (Nat.succ_le_of_lt hj), cumGapDeg_of_le k hj.le,
    gapDeg_apply k (Nat.succ_pos j) (Nat.succ_le_of_lt hj)]
  simp only [Nat.succ_eq_add_one]
  rw [show (⟨L - (j + 1) + 1, by omega⟩ : Fin _) = ⟨L - j, by omega⟩ by ext; dsimp; omega]
  have := hk (Fin.mk_le_mk.mpr (by omega) :
    (⟨L - (j + 1), by omega⟩ : Fin (L + 1)) ≤ ⟨L - j, by omega⟩)
  have := hk (Fin.le_last (⟨L - j, by omega⟩ : Fin (L + 1))); omega

/-- Cumulative sum identity `cumGapDeg k j = ∑ i ∈ Icc 1 j, gapDeg k i` for `j ≤ L`. -/
theorem cumGapDeg_eq_sum_gapDeg {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : Monotone k) {j : ℕ}
    (hj : j ≤ L) : cumGapDeg k j = ∑ i ∈ Finset.Icc 1 j, gapDeg k i := by
  induction j with
  | zero => simp
  | succ m ih => rw [cumGapDeg_succ hk hj, ih (Nat.le_of_succ_le hj),
      show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext; simp; omega,
      Finset.sum_insert (by simp), add_comm]

theorem cumGapDeg_eq_sum_range_gapDeg {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : Monotone k)
    {j : ℕ} (hj : j ≤ L) : cumGapDeg k j = ∑ i ∈ Finset.range (j + 1), gapDeg k i := by
  rw [cumGapDeg_eq_sum_gapDeg hk hj,
    show Finset.range (j + 1) = insert 0 (Finset.Icc 1 j) by ext; simp; omega,
    Finset.sum_insert (by simp), gapDeg_zero, zero_add]

theorem cumGapDeg_monotone {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : Monotone k) :
    Monotone (cumGapDeg k) := by
  intro i j hij; by_cases hj : j ≤ L
  · rw [cumGapDeg_of_le k (hij.trans hj), cumGapDeg_of_le k hj]
    exact Nat.sub_le_sub_left (hk (Fin.mk_le_mk.mpr (by omega))) _
  · exact (cumGapDeg_le_last k i).trans (cumGapDeg_of_gt k (Nat.lt_of_not_le hj)).ge

/-- `cumGapDeg k` is strictly monotone on `Set.Iic L` when `k` is strictly monotone. -/
theorem cumGapDeg_strictMono {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k) :
    StrictMonoOn (cumGapDeg k) (Set.Iic L) := by
  intro i _ j hj hij; rw [cumGapDeg_of_le k (hij.le.trans hj), cumGapDeg_of_le k hj]
  have := hk (Fin.mk_lt_mk.mpr (by have : j ≤ L := hj; omega) :
    (⟨L - j, by omega⟩ : Fin (L + 1)) < ⟨L - i, by omega⟩)
  have := hk.monotone (Fin.le_last (⟨L - i, by omega⟩ : Fin (L + 1))); omega

/-- The set `D(R) = {0, D_1, …, D_L}` of critical symmetric-function indices. -/
def criticalIndexSet {L : ℕ} (k : Fin (L + 1) → ℕ) : Finset ℕ :=
  (Finset.range (L + 1)).image (cumGapDeg k)

theorem criticalIndexSet_def {L : ℕ} (k : Fin (L + 1) → ℕ) :
    criticalIndexSet k = (Finset.range (L + 1)).image (cumGapDeg k) := by rfl

theorem mem_criticalIndexSet_iff {L : ℕ} (k : Fin (L + 1) → ℕ) (m : ℕ) :
    m ∈ criticalIndexSet k ↔ ∃ j ≤ L, cumGapDeg k j = m := by simp [criticalIndexSet_def]

theorem mem_criticalIndexSet_iff_exists_sub {L : ℕ} (k : Fin (L + 1) → ℕ) (m : ℕ) :
    m ∈ criticalIndexSet k ↔ ∃ idx : Fin (L + 1), k (Fin.last L) - k idx = m := by
  rw [mem_criticalIndexSet_iff]
  refine ⟨fun ⟨j, hj, hm⟩ ↦ ⟨⟨L - j, by omega⟩, hm ▸ (cumGapDeg_of_le k hj).symm⟩, ?_⟩
  rintro ⟨idx, h⟩; refine ⟨L - idx.1, Nat.sub_le _ _, ?_⟩
  rw [cumGapDeg_of_le k (Nat.sub_le _ _), ← h]; congr 2; ext; dsimp; have := idx.isLt; omega

@[simp] theorem zero_mem_criticalIndexSet {L : ℕ} (k : Fin (L + 1) → ℕ) :
    0 ∈ criticalIndexSet k :=
  (mem_criticalIndexSet_iff k 0).mpr ⟨0, Nat.zero_le L, cumGapDeg_zero k⟩

theorem cumGapDeg_mem_criticalIndexSet {L : ℕ} (k : Fin (L + 1) → ℕ) {j : ℕ} (hj : j ≤ L) :
    cumGapDeg k j ∈ criticalIndexSet k := (mem_criticalIndexSet_iff k _).mpr ⟨j, hj, rfl⟩

theorem card_criticalIndexSet {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k) :
    (criticalIndexSet k).card = L + 1 := by
  rw [criticalIndexSet_def, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact (cumGapDeg_strictMono hk).injOn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hij

theorem le_last_of_mem_criticalIndexSet {L : ℕ} {k : Fin (L + 1) → ℕ} {m : ℕ}
    (hm : m ∈ criticalIndexSet k) : m ≤ k (Fin.last L) := by
  obtain ⟨j, _, rfl⟩ := (mem_criticalIndexSet_iff k m).mp hm; exact cumGapDeg_le_last k j

/-- Signed elementary symmetric functions vanish off `criticalIndexSet k`. -/
theorem esymmNeg_eq_zero_of_notMem_criticalIndexSet {L : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) ≠ 0)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : Polynomial.IsRootEnumeration (sparsePoly k c) z)
    {j : ℕ} (hj : j ≤ k (Fin.last L)) (hnot : j ∉ criticalIndexSet k) :
    esymmNeg (Finset.univ.val.map z) j = 0 :=
  esymmNeg_sparsePoly_eq_zero hk hcL hz hj
    fun idx hidx ↦ hnot ((mem_criticalIndexSet_iff_exists_sub k j).mpr ⟨idx, hidx.symm⟩)

/-- At a critical index `cumGapDeg k j` (`j ≤ L`), `esymmNeg` equals `c_{L - j} / c_L`. -/
theorem esymmNeg_cumGapDeg_eq_div {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) ≠ 0)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : Polynomial.IsRootEnumeration (sparsePoly k c) z)
    {j : ℕ} (hj : j ≤ L) : esymmNeg (Finset.univ.val.map z) (cumGapDeg k j) =
      c ⟨L - j, by omega⟩ / c (Fin.last L) := by
  rw [cumGapDeg_of_le k hj]; exact esymmNeg_sparsePoly_eq_div hk hcL hz ⟨L - j, by omega⟩

end CriticalIndices

section RefHeights

/-- Reference height `h_j = ‖z_{D(j-1)+1}‖` (0-indexed: `‖z ⟨cumGapDeg k (j - 1), _⟩‖`) for
`1 ≤ j ≤ L` when `cumGapDeg k (j - 1) < k (Fin.last L)`, and `0` otherwise. -/
noncomputable def refHeight {L : ℕ} (k : Fin (L + 1) → ℕ) (z : Fin (k (Fin.last L)) → ℂ)
    (j : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ j ≤ L ∧ cumGapDeg k (j - 1) < k (Fin.last L) then
    ‖z ⟨cumGapDeg k (j - 1), h.2.2⟩‖
  else 0

theorem refHeight_def {L : ℕ} (k : Fin (L + 1) → ℕ) (z : Fin (k (Fin.last L)) → ℂ) (j : ℕ) :
    refHeight k z j = if h : 1 ≤ j ∧ j ≤ L ∧ cumGapDeg k (j - 1) < k (Fin.last L) then
      ‖z ⟨cumGapDeg k (j - 1), h.2.2⟩‖ else 0 := by rfl

@[simp] theorem refHeight_zero {L : ℕ} (k : Fin (L + 1) → ℕ) (z : Fin (k (Fin.last L)) → ℂ) :
    refHeight k z 0 = 0 := by simp [refHeight_def]

theorem refHeight_of_gt {L : ℕ} (k : Fin (L + 1) → ℕ) (z : Fin (k (Fin.last L)) → ℂ)
    {j : ℕ} (hj : L < j) : refHeight k z j = 0 := by rw [refHeight_def, dite_eq_right (by omega)]

theorem refHeight_apply {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (z : Fin (k (Fin.last L)) → ℂ) {j : ℕ} (hj1 : 1 ≤ j) (hjL : j ≤ L) :
    refHeight k z j = ‖z ⟨cumGapDeg k (j - 1), cumGapDeg_lt_last hk (by omega)⟩‖ := by
  rw [refHeight_def, dite_eq_left ⟨hj1, hjL, cumGapDeg_lt_last hk (by omega)⟩]

/-- Positivity of `refHeight k z j` for a sparse polynomial with nonzero constant term `c 0`. -/
theorem refHeight_pos {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) {z : Fin (k (Fin.last L)) → ℂ}
    (hz : Polynomial.IsRootEnumeration (sparsePoly k c) z) {j : ℕ} (hj1 : 1 ≤ j)
    (hjL : j ≤ L) : 0 < refHeight k z j := by
  rw [refHeight_apply hk z hj1 hjL]; exact norm_root_pos_of_coeff_zero_ne_zero hk hk0 hc0 hz _

/-- Reference heights are antitone on `{1, …, L}` when `i ↦ ‖z i‖` is antitone. -/
theorem refHeight_antitone {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : Antitone fun i ↦ ‖z i‖) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i ≤ j) (hj : j ≤ L) : refHeight k z j ≤ refHeight k z i := by
  rw [refHeight_apply hk z hi (hij.trans hj), refHeight_apply hk z (hi.trans hij) hj]
  exact hz (Fin.mk_le_mk.mpr (cumGapDeg_monotone hk.monotone (Nat.sub_le_sub_right hij 1)))

theorem refHeight_antitoneOn {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : Antitone fun i ↦ ‖z i‖) :
    AntitoneOn (refHeight k z) (Set.Icc 1 L) :=
  fun _ hi _ hj hij ↦ refHeight_antitone hk hz hi.1 hij hj.2

/-- Every root at index `i ≥ cumGapDeg k (j - 1)` has norm at most `refHeight k z j`. -/
theorem norm_root_le_refHeight_of_ge {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : Antitone fun m ↦ ‖z m‖) {j : ℕ} (hj1 : 1 ≤ j)
    (hjL : j ≤ L) {i : Fin (k (Fin.last L))} (hi : cumGapDeg k (j - 1) ≤ i.1) :
    ‖z i‖ ≤ refHeight k z j := by rw [refHeight_apply hk z hj1 hjL]; exact hz (Fin.mk_le_mk.mpr hi)

/-- Every root at index `i ≤ cumGapDeg k (j - 1)` has norm at least `refHeight k z j`. -/
theorem refHeight_le_norm_root_of_le {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : Antitone fun m ↦ ‖z m‖) {j : ℕ} (hj1 : 1 ≤ j)
    (hjL : j ≤ L) {i : Fin (k (Fin.last L))} (hi : i.1 ≤ cumGapDeg k (j - 1)) :
    refHeight k z j ≤ ‖z i‖ := by rw [refHeight_apply hk z hj1 hjL]; exact hz (Fin.mk_le_mk.mpr hi)

end RefHeights

end Papers.arxiv_2204_05046
