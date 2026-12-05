module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter van Melkebeek and Andrew Morgan,
   "Polynomial Identity Testing via Evaluation of Rational Functions", lipics-itcs-2022-119, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.119. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_119.Defs
public import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinear
import Papers.lipics_itcs_2022_119.ZoomLemma
import Papers.lipics_itcs_2022_119.MembershipTest
import Mathlib.LinearAlgebra.Lagrange

/-!
# Set-Multilinear Lower Bound and ESMVC

This module formalizes the set-multilinearity corollaries of Section 1:

* `rfeVanishingIdeal_setMultilinear_min_block_card`: every nonzero set-multilinear polynomial of
  degree `l + 1` in `Van[RFE_l^k]` requires every partition class to have size at least `k + 2`.
* `esmvc`: explicit construction of Elementary Set-Multilinear Vandermonde Circulations
  (`ESMVC_l^k`), shown to be set-multilinear with full support (`esmvc_isSetMultilinear`,
  `esmvcCoeff_ne_zero`) and to lie in `Van[RFE_l^k]` (`esmvc_mem_rfeVanishingIdeal`).
* `esmvc_unique_up_to_smul`: when every partition class has size `k + 2`, `ESMVC_l^k` is the unique
  set-multilinear polynomial in `Van[RFE_l^k]` for that partition up to a scalar multiple.
-/

public section

namespace Papers.lipics_itcs_2022_119

open scoped Polynomial

section SetMultilinear

variable {F : Type*} [Field F] {n : ℕ}

private theorem poly_finset_sum_coeff_sm {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Polynomial.coeff_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- The set of variables belonging to block `b` under a block assignment `blk`. -/
def blockFinset {d : ℕ} (blk : Fin n → Fin d) (b : Fin d) : Finset (Fin n) :=
  Finset.univ.filter fun i => blk i = b

private theorem mem_blockFinset {d : ℕ} {blk : Fin n → Fin d} {b : Fin d} {i : Fin n} :
    i ∈ blockFinset blk b ↔ blk i = b := by
  simp only [blockFinset, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem card_blockFinset {d : ℕ} (blk : Fin n → Fin d) (b : Fin d) :
    (blockFinset blk b).card = Fintype.card {i : Fin n // blk i = b} := by
  rw [blockFinset, Fintype.card_subtype]

private theorem blockMonomial_univ_support {d : ℕ} (blk : Fin n → Fin d)
    (x : MvPolynomial.BlockChoice blk Finset.univ) :
    (MvPolynomial.blockMonomial blk Finset.univ x).support =
      Finset.univ.image fun b : Fin d => (x ⟨b, Finset.mem_univ b⟩ : Fin n) := by
  classical
  ext i
  rw [Finsupp.mem_support_iff, MvPolynomial.blockMonomial_apply, dite_eq_left (Finset.mem_univ _)]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hne
    split_ifs at hne with h
    · exact ⟨blk i, h⟩
    · exact absurd rfl hne
  · rintro ⟨b, hb⟩
    have hblk : blk i = b := hb ▸ (x ⟨b, Finset.mem_univ b⟩).2
    subst hblk
    rw [ite_eq_left hb]
    exact one_ne_zero

private theorem blockMonomial_univ_isHomogeneous {d : ℕ} {blk : Fin n → Fin d}
    {p : MvPolynomial (Fin n) F} (hp : MvPolynomial.IsSetMultilinear blk Finset.univ p) :
    p.IsHomogeneous d := by
  intro m hm
  rcases hp m (MvPolynomial.mem_support_iff.mpr hm) with ⟨x, rfl⟩
  rw [Finsupp.weight_apply, Finsupp.sum]
  have h1 : ∀ i ∈ (MvPolynomial.blockMonomial blk Finset.univ x).support,
      (MvPolynomial.blockMonomial blk Finset.univ x) i • (1 : Fin n → ℕ) i = 1 := fun i hi => by
    classical
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    rw [MvPolynomial.blockMonomial_apply, dite_eq_left (Finset.mem_univ _)]
    rw [Finsupp.mem_support_iff, MvPolynomial.blockMonomial_apply,
      dite_eq_left (Finset.mem_univ _)] at hi
    split_ifs at hi ⊢ with h
    · rfl
    · exact absurd rfl hi
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
    blockMonomial_univ_support, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_fin]
  · intro b₁ b₂ heq
    dsimp only at heq
    have h1 := (x ⟨b₁, Finset.mem_univ b₁⟩).2
    have h2 := (x ⟨b₂, Finset.mem_univ b₂⟩).2
    rw [heq] at h1
    exact h1.symm.trans h2

private theorem isMultilinear_of_isSetMultilinear {d : ℕ} {blk : Fin n → Fin d}
    {p : MvPolynomial (Fin n) F} (hp : MvPolynomial.IsSetMultilinear blk Finset.univ p) :
    IsMultilinear p := fun i => hp.degreeOf_le_one i

/-- Update a single block coordinate `b` of a `BlockChoice` to a chosen element `i` in block `b`. -/
private def updateChoice {d : ℕ} {blk : Fin n → Fin d}
    (x : MvPolynomial.BlockChoice blk Finset.univ) (b : Fin d)
    (i : Fin n) (hi : blk i = b) : MvPolynomial.BlockChoice blk Finset.univ :=
  fun b' => if h : b'.1 = b then ⟨i, hi.trans h.symm⟩ else x b'

private theorem updateChoice_coe_eq {d : ℕ} {blk : Fin n → Fin d}
    (x : MvPolynomial.BlockChoice blk Finset.univ) (b : Fin d) (i : Fin n) (hi : blk i = b)
    (b' : (Finset.univ : Finset (Fin d))) (h : b'.1 = b) :
    (updateChoice x b i hi b' : Fin n) = i := by
  simp only [updateChoice, dite_eq_left h]

private theorem updateChoice_coe_ne {d : ℕ} {blk : Fin n → Fin d}
    (x : MvPolynomial.BlockChoice blk Finset.univ) (b : Fin d) (i : Fin n) (hi : blk i = b)
    (b' : (Finset.univ : Finset (Fin d))) (h : b'.1 ≠ b) :
    (updateChoice x b i hi b' : Fin n) = (x b' : Fin n) := by
  simp only [updateChoice, dite_eq_right h]

private theorem updateChoice_self {d : ℕ} {blk : Fin n → Fin d}
    (x : MvPolynomial.BlockChoice blk Finset.univ) (b : Fin d) :
    updateChoice x b (x ⟨b, Finset.mem_univ b⟩ : Fin n) (x ⟨b, Finset.mem_univ b⟩).2 = x := by
  funext b'
  apply Subtype.ext
  rcases b' with ⟨b', hb'⟩
  by_cases h : b' = b
  · subst h; exact updateChoice_coe_eq x _ _ _ ⟨_, hb'⟩ rfl
  · exact updateChoice_coe_ne x b _ _ ⟨b', hb'⟩ h

/-- For a set-multilinear polynomial `p` of degree `l + 1`, evaluating `(∂p/∂L)|_{K ← 0}` at
`zoomPoint a K L 1` when `L` selects one variable from every block except `b` reduces to a
single linear sum over `i ∈ blockFinset blk b \ K`. -/
private theorem eval_setMultilinear_zoom {l : ℕ} {a : Fin n → F}
    {blk : Fin n → Fin (l + 1)} {p : MvPolynomial (Fin n) F}
    (hp : MvPolynomial.IsSetMultilinear blk Finset.univ p)
    (x : MvPolynomial.BlockChoice blk Finset.univ) (b : Fin (l + 1))
    (K : Finset (Fin n)) :
    let L := (Finset.univ.erase b).image fun b' : Fin (l + 1) =>
      (x ⟨b', Finset.mem_univ b'⟩ : Fin n)
    MvPolynomial.eval (zoomPoint a K L 1) (evalZeroOn K (pderivFinset L p)) =
      ∑ i ∈ (blockFinset blk b) \ K,
        (if hi : blk i = b then
          p.coeff (MvPolynomial.blockMonomial blk Finset.univ (updateChoice x b i hi)) *
            zoomPoint a K L 1 i
        else 0) := by
  classical
  intro L
  have hp_ml : IsMultilinear p := isMultilinear_of_isSetMultilinear hp
  rw [evalZeroOn_pderivFinset_eq_proj hp_ml, proj_eq_sum, map_sum]
  have hsingle : ∀ j : Fin n, (∑ r ∈ L, Finsupp.single r (1 : ℕ)) j = if j ∈ L then 1 else 0 := by
    intro j
    rw [Finsupp.finsetSum_apply]
    by_cases hj : j ∈ L
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · exact Finsupp.single_eq_same
      · intro r _ hr; exact Finsupp.single_eq_of_ne hr.symm
      · intro hnot; exact absurd hj hnot
    · rw [ite_eq_right hj]
      exact Finset.sum_eq_zero fun r hr => Finsupp.single_eq_of_ne fun h => hj (h ▸ hr)
  have hL_blk : ∀ j ∈ L, blk j ≠ b := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨b', hb', rfl⟩
    rw [(x ⟨b', Finset.mem_univ b'⟩).2]
    exact (Finset.mem_erase.mp hb').1
  let T := ((blockFinset blk b) \ K).filter fun i =>
    if hi : blk i = b then
      MvPolynomial.blockMonomial blk Finset.univ (updateChoice x b i hi) ∈ p.support
    else False
  have hT_sum :
      ∑ i ∈ (blockFinset blk b) \ K,
        (if hi : blk i = b then
          p.coeff (MvPolynomial.blockMonomial blk Finset.univ (updateChoice x b i hi)) *
            zoomPoint a K L 1 i
        else 0) =
      ∑ i ∈ T,
        (if hi : blk i = b then
          p.coeff (MvPolynomial.blockMonomial blk Finset.univ (updateChoice x b i hi)) *
            zoomPoint a K L 1 i
        else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
    have hbi : blk i = b := mem_blockFinset.mp (Finset.mem_sdiff.mp hi).1
    rw [dite_eq_left hbi]
    have hns : MvPolynomial.blockMonomial blk Finset.univ (updateChoice x b i hbi) ∉ p.support := by
      intro hmem
      exact hnot (Finset.mem_filter.mpr ⟨hi, by rw [dite_eq_left hbi]; exact hmem⟩)
    rw [MvPolynomial.notMem_support_iff.mp hns, zero_mul]
  rw [hT_sum]
  symm
  refine Finset.sum_bij (fun i hi =>
      MvPolynomial.blockMonomial blk Finset.univ
        (updateChoice x b i (mem_blockFinset.mp (Finset.mem_sdiff.mp
          (Finset.mem_filter.mp hi).1).1))) ?_ ?_ ?_ ?_
  · intro i hi
    have hi_sd := (Finset.mem_filter.mp hi).1
    have hbi : blk i = b := mem_blockFinset.mp (Finset.mem_sdiff.mp hi_sd).1
    have hi_supp :
        MvPolynomial.blockMonomial blk Finset.univ (updateChoice x b i hbi) ∈ p.support := by
      have h2 := (Finset.mem_filter.mp hi).2
      rwa [dite_eq_left hbi] at h2
    refine Finset.mem_filter.mpr ⟨hi_supp, fun j hj => ?_⟩
    rw [hsingle j, MvPolynomial.blockMonomial_apply, dite_eq_left (Finset.mem_univ _)]
    by_cases hjL : j ∈ L
    · rw [ite_eq_left hjL]
      rcases Finset.mem_image.mp hjL with ⟨b', hb', rfl⟩
      have hbb' : b' ≠ b := (Finset.mem_erase.mp hb').1
      have hblk' : blk (x ⟨b', Finset.mem_univ b'⟩ : Fin n) = b' :=
        (x ⟨b', Finset.mem_univ b'⟩).2
      have hsub : (⟨blk (x ⟨b', Finset.mem_univ b'⟩ : Fin n), Finset.mem_univ _⟩ :
          (Finset.univ : Finset (Fin (l + 1)))) = ⟨b', Finset.mem_univ b'⟩ :=
        Subtype.ext hblk'
      have hupd :
          (updateChoice x b i hbi ⟨blk (x ⟨b', Finset.mem_univ b'⟩ : Fin n),
            Finset.mem_univ _⟩ : Fin n) = (x ⟨b', Finset.mem_univ b'⟩ : Fin n) := by
        rw [hsub, updateChoice_coe_ne x b i hbi ⟨b', Finset.mem_univ b'⟩ hbb']
      rw [ite_eq_left hupd]
    · rw [ite_eq_right hjL]
      have hjK : j ∈ K := (Finset.mem_union.mp hj).resolve_right hjL
      have hne_val : (updateChoice x b i hbi ⟨blk j, Finset.mem_univ _⟩ : Fin n) ≠ j := by
        intro heq
        by_cases hjb : blk j = b
        · rw [updateChoice_coe_eq x b i hbi ⟨blk j, Finset.mem_univ _⟩ hjb] at heq
          exact (Finset.mem_sdiff.mp hi_sd).2 (heq ▸ hjK)
        · rw [updateChoice_coe_ne x b i hbi ⟨blk j, Finset.mem_univ _⟩ hjb] at heq
          exact hjL (Finset.mem_image.mpr ⟨blk j, Finset.mem_erase.mpr ⟨hjb, Finset.mem_univ _⟩,
            heq⟩)
      rw [ite_eq_right hne_val]
  · intro i₁ hi₁ i₂ hi₂ heq
    have hch := MvPolynomial.blockMonomial_injective blk Finset.univ heq
    have hb₁ := mem_blockFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi₁).1).1
    have hb₂ := mem_blockFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi₂).1).1
    have hval := congrArg (fun f : MvPolynomial.BlockChoice blk Finset.univ =>
      (f ⟨b, Finset.mem_univ b⟩ : Fin n)) hch
    rw [updateChoice_coe_eq x b i₁ hb₁ ⟨b, Finset.mem_univ b⟩ rfl,
      updateChoice_coe_eq x b i₂ hb₂ ⟨b, Finset.mem_univ b⟩ rfl] at hval
    exact hval
  · intro m hm
    have hm_supp := (Finset.mem_filter.mp hm).1
    have hm_ag := (Finset.mem_filter.mp hm).2
    rcases hp m hm_supp with ⟨y, rfl⟩
    let i : Fin n := (y ⟨b, Finset.mem_univ b⟩ : Fin n)
    have hbi : blk i = b := (y ⟨b, Finset.mem_univ b⟩).2
    have hy_eq : ∀ b' : Fin (l + 1), b' ≠ b →
        (y ⟨b', Finset.mem_univ b'⟩ : Fin n) = (x ⟨b', Finset.mem_univ b'⟩ : Fin n) := by
      intro b' hb'
      let j : Fin n := (x ⟨b', Finset.mem_univ b'⟩ : Fin n)
      have hjL : j ∈ L := Finset.mem_image.mpr
        ⟨b', Finset.mem_erase.mpr ⟨hb', Finset.mem_univ _⟩, rfl⟩
      have h1 := hm_ag j (Finset.mem_union_right K hjL)
      rw [hsingle j, ite_eq_left hjL, MvPolynomial.blockMonomial_apply,
        dite_eq_left (Finset.mem_univ _)] at h1
      have hblkj : blk j = b' := (x ⟨b', Finset.mem_univ b'⟩).2
      have hsub : (⟨blk j, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (l + 1)))) =
          ⟨b', Finset.mem_univ b'⟩ := Subtype.ext hblkj
      rw [hsub] at h1
      by_contra hne
      rw [ite_eq_right hne] at h1
      exact zero_ne_one h1
    have hy_upd : y = updateChoice x b i hbi := by
      funext b'
      apply Subtype.ext
      rcases b' with ⟨b', hb'⟩
      by_cases hbb' : b' = b
      · subst hbb'
        exact (updateChoice_coe_eq x _ i hbi ⟨_, hb'⟩ rfl).symm
      · rw [updateChoice_coe_ne x b i hbi ⟨b', hb'⟩ hbb']
        exact hy_eq b' hbb'
    have hi_notK : i ∉ K := by
      intro hiK
      have hiL : i ∉ L := fun h => hL_blk i h hbi
      have h0 := hm_ag i (Finset.mem_union_left L hiK)
      rw [hsingle i, ite_eq_right hiL, MvPolynomial.blockMonomial_apply,
        dite_eq_left (Finset.mem_univ _)] at h0
      have hsub : (⟨blk i, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (l + 1)))) =
          ⟨b, Finset.mem_univ b⟩ := Subtype.ext hbi
      rw [hsub, ite_eq_left (rfl : (y ⟨b, Finset.mem_univ b⟩ : Fin n) = i)] at h0
      exact one_ne_zero h0
    have hiT : i ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_blockFinset.mpr hbi, hi_notK⟩, ?_⟩
      rw [dite_eq_left hbi, ← hy_upd]
      exact hm_supp
    refine ⟨i, hiT, ?_⟩
    rw [← hy_upd]
  · intro i hi
    have hi_sd := (Finset.mem_filter.mp hi).1
    have hbi : blk i = b := mem_blockFinset.mp (Finset.mem_sdiff.mp hi_sd).1
    have hi_notK : i ∉ K := (Finset.mem_sdiff.mp hi_sd).2
    have hi_notL : i ∉ L := fun h => hL_blk i h hbi
    rw [dite_eq_left hbi, MvPolynomial.eval_monomial]
    congr 1
    have hfilt :
        (MvPolynomial.blockMonomial blk Finset.univ (updateChoice x b i hbi)).filter
          (· ∉ K ∪ L) = Finsupp.single i 1 := by
      ext j
      by_cases hj : j ∈ K ∪ L
      · rw [Finsupp.filter_apply_neg (fun r => r ∉ K ∪ L) _ (not_not.mpr hj)]
        have hij : j ≠ i := by
          intro h; subst h
          rcases Finset.mem_union.mp hj with hjK | hjL
          · exact hi_notK hjK
          · exact hi_notL hjL
        exact (Finsupp.single_eq_of_ne hij).symm
      · rw [Finsupp.filter_apply_pos (fun r => r ∉ K ∪ L) _ hj,
          MvPolynomial.blockMonomial_apply, dite_eq_left (Finset.mem_univ _)]
        by_cases hji : j = i
        · subst hji
          rw [Finsupp.single_eq_same,
            ite_eq_left (updateChoice_coe_eq x b j hbi ⟨blk j, Finset.mem_univ _⟩ hbi)]
        · rw [Finsupp.single_eq_of_ne hji]
          have hne_val : (updateChoice x b i hbi ⟨blk j, Finset.mem_univ _⟩ : Fin n) ≠ j := by
            intro heq
            by_cases hjb : blk j = b
            · rw [updateChoice_coe_eq x b i hbi ⟨blk j, Finset.mem_univ _⟩ hjb] at heq
              exact hji heq.symm
            · rw [updateChoice_coe_ne x b i hbi ⟨blk j, Finset.mem_univ _⟩ hjb] at heq
              exact hj (Finset.mem_union_right K (Finset.mem_image.mpr
                ⟨blk j, Finset.mem_erase.mpr ⟨hjb, Finset.mem_univ _⟩, heq⟩))
          rw [ite_eq_right hne_val]
    simp only [hfilt, Finsupp.prod_single_index, pow_zero, pow_one]

/-- Minimum block size for set-multilinear polynomials in `Van[RFE_l^k]` (Section 1):
if `p` is a nonzero set-multilinear polynomial on `l + 1` blocks belonging to `Van[RFE_l^k]`,
then every block has size at least `k + 2`. -/
theorem rfeVanishingIdeal_setMultilinear_min_block_card {k l : ℕ} {a : Fin n → F}
    (ha : Function.Injective a) {blk : Fin n → Fin (l + 1)} {p : MvPolynomial (Fin n) F}
    (hp_ne : p ≠ 0) (hp_sm : MvPolynomial.IsSetMultilinear blk Finset.univ p)
    (hp_van : p ∈ rfeVanishingIdeal a k l) (b : Fin (l + 1)) :
    k + 2 ≤ Fintype.card {i : Fin n // blk i = b} := by
  classical
  rw [← card_blockFinset]
  have hp_hom : p.IsHomogeneous (l + 1) := blockMonomial_univ_isHomogeneous hp_sm
  have hp_ml : IsMultilinear p := isMultilinear_of_isSetMultilinear hp_sm
  have hmem := (lemma14_homogeneous_multilinear_mem_iff ha hp_ne hp_hom hp_ml).mp hp_van
  have hdnk : l + 1 < n - k := hmem.1.2
  by_contra hlt
  push Not at hlt
  rcases MvPolynomial.support_nonempty.mpr hp_ne with ⟨m₀, hm₀⟩
  rcases hp_sm m₀ hm₀ with ⟨x, rfl⟩
  let i₀ : Fin n := (x ⟨b, Finset.mem_univ b⟩ : Fin n)
  have hi₀_b : blk i₀ = b := (x ⟨b, Finset.mem_univ b⟩).2
  let L : Finset (Fin n) := (Finset.univ.erase b).image fun b' : Fin (l + 1) =>
    (x ⟨b', Finset.mem_univ b'⟩ : Fin n)
  have hL_card : L.card = l := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
      omega
    · intro b₁ _ b₂ _ heq
      dsimp only at heq
      have h1 := (x ⟨b₁, Finset.mem_univ b₁⟩).2
      have h2 := (x ⟨b₂, Finset.mem_univ b₂⟩).2
      rw [heq] at h1
      exact h1.symm.trans h2
  let B₀ : Finset (Fin n) := (blockFinset blk b).erase i₀
  have hB₀_card : B₀.card ≤ k := by
    rw [Finset.card_erase_of_mem (mem_blockFinset.mpr hi₀_b)]; omega
  let R : Finset (Fin n) := (L ∪ {i₀})ᶜ
  have hB₀_sub : B₀ ⊆ R := by
    intro j hj
    rw [Finset.mem_compl, Finset.mem_union, Finset.mem_singleton]
    rintro (hjL | rfl)
    · rcases Finset.mem_image.mp hjL with ⟨b', hb', rfl⟩
      have h1 := (x ⟨b', Finset.mem_univ b'⟩).2
      have h2 := mem_blockFinset.mp (Finset.mem_erase.mp hj).2
      exact (Finset.mem_erase.mp hb').1 (h1.symm.trans h2)
    · exact (Finset.mem_erase.mp hj).1 rfl
  have hi₀_notL : i₀ ∉ L := by
    intro h
    rcases Finset.mem_image.mp h with ⟨b', hb', heq⟩
    have h1 := (x ⟨b', Finset.mem_univ b'⟩).2
    rw [heq] at h1
    exact (Finset.mem_erase.mp hb').1 (h1.symm.trans hi₀_b)
  have hR_card : R.card = n - (l + 1) := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint
      (Finset.disjoint_singleton_right.mpr hi₀_notL), hL_card, Finset.card_singleton]
  have hneed : k - B₀.card ≤ (R \ B₀).card := by
    have hsum := Finset.card_sdiff_add_card_eq_card hB₀_sub
    omega
  rcases Finset.exists_subset_card_eq hneed with ⟨E, hEsub, hEcard⟩
  let K : Finset (Fin n) := B₀ ∪ E
  have hdisj_BE : Disjoint B₀ E := Finset.disjoint_left.mpr fun j hjB hjE =>
    (Finset.mem_sdiff.mp (hEsub hjE)).2 hjB
  have hK_card : K.card = k := by
    rw [Finset.card_union_of_disjoint hdisj_BE, hEcard]; omega
  have hK_sub_R : K ⊆ R := Finset.union_subset hB₀_sub (hEsub.trans Finset.sdiff_subset)
  have hdisj_KL : Disjoint K L := Finset.disjoint_left.mpr fun j hjK hjL =>
    Finset.mem_compl.mp (hK_sub_R hjK) (Finset.mem_union_left _ hjL)
  have hi₀_notK : i₀ ∉ K := fun h =>
    Finset.mem_compl.mp (hK_sub_R h) (Finset.mem_union_right _ (Finset.mem_singleton_self i₀))
  have hB_sdiff_K : blockFinset blk b \ K = {i₀} := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hjb, hjnotK⟩
      by_contra hne
      exact hjnotK (Finset.mem_union_left E (Finset.mem_erase.mpr ⟨hne, hjb⟩))
    · rintro rfl
      exact ⟨mem_blockFinset.mpr hi₀_b, hi₀_notK⟩
  have hev0 := hmem.2 K L hdisj_KL hK_card hL_card
  rw [eval_setMultilinear_zoom hp_sm x b K, hB_sdiff_K, Finset.sum_singleton, dite_eq_left hi₀_b,
    updateChoice_self x b] at hev0
  have hzp_ne : zoomPoint a K L (1 : F) i₀ ≠ 0 := by
    rw [zoomPoint_apply]
    exact div_ne_zero (mul_ne_zero one_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun h => hi₀_notK (ha h ▸ (Finset.mem_sdiff.mp hj).1)))
      (Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun h => hi₀_notL (ha h ▸ (Finset.mem_sdiff.mp hj).1))
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm₀) hzp_ne hev0

/-- The coefficient of `blockMonomial blk Finset.univ x` in `ESMVC_l^k`:
`(∏_{r < s} (a (x r) - a (x s))) / (∏_b ∏_{u ∈ block b \ {x b}} (a (x b) - a u))`. -/
noncomputable def esmvcCoeff {d : ℕ} (a : Fin n → F) (blk : Fin n → Fin d)
    (x : MvPolynomial.BlockChoice blk Finset.univ) : F :=
  (∏ r : Fin d, ∏ s ∈ Finset.univ.filter (fun s : Fin d => r < s),
    (a (x ⟨r, Finset.mem_univ r⟩ : Fin n) - a (x ⟨s, Finset.mem_univ s⟩ : Fin n))) /
  (∏ b : Fin d, ∏ u ∈ (blockFinset blk b).erase (x ⟨b, Finset.mem_univ b⟩ : Fin n),
    (a (x ⟨b, Finset.mem_univ b⟩ : Fin n) - a u))

/-- Elementary Set-Multilinear Vandermonde Circulation (`ESMVC_l^k`) for distinct abscissas `a`
and a partition `blk : Fin n → Fin (l + 1)` into `l + 1` variable blocks. -/
noncomputable def esmvc {d : ℕ} (a : Fin n → F) (blk : Fin n → Fin d) :
    MvPolynomial (Fin n) F :=
  ∑ x : MvPolynomial.BlockChoice blk Finset.univ,
    MvPolynomial.monomial (MvPolynomial.blockMonomial blk Finset.univ x) (esmvcCoeff a blk x)

/-- Coefficient of any set-multilinear monomial in `esmvc`. -/
theorem esmvc_coeff_blockMonomial {d : ℕ} (a : Fin n → F) (blk : Fin n → Fin d)
    (x : MvPolynomial.BlockChoice blk Finset.univ) :
    (esmvc a blk).coeff (MvPolynomial.blockMonomial blk Finset.univ x) = esmvcCoeff a blk x := by
  rw [esmvc, MvPolynomial.coeff_sum, Finset.sum_eq_single x]
  · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
  · intro y _ hy
    rw [MvPolynomial.coeff_monomial,
      ite_eq_right fun h => hy (MvPolynomial.blockMonomial_injective blk Finset.univ h)]
  · intro hnot; exact absurd (Finset.mem_univ x) hnot

/-- `esmvc a blk` is set-multilinear on `Finset.univ`. -/
theorem esmvc_isSetMultilinear {d : ℕ} (a : Fin n → F) (blk : Fin n → Fin d) :
    MvPolynomial.IsSetMultilinear blk Finset.univ (esmvc a blk) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, esmvc, MvPolynomial.coeff_sum] at hm
  by_contra hnone
  push Not at hnone
  apply hm
  exact Finset.sum_eq_zero fun x _ => by
    rw [MvPolynomial.coeff_monomial, ite_eq_right (hnone x)]

/-- Every set-multilinear monomial has a nonzero coefficient in `esmvc a blk` when `a` is
injective. -/
theorem esmvcCoeff_ne_zero {d : ℕ} {a : Fin n → F} (ha : Function.Injective a)
    (blk : Fin n → Fin d) (x : MvPolynomial.BlockChoice blk Finset.univ) :
    esmvcCoeff a blk x ≠ 0 := by
  rw [esmvcCoeff]
  refine div_ne_zero ?_ ?_
  · refine Finset.prod_ne_zero_iff.mpr fun r _ =>
      Finset.prod_ne_zero_iff.mpr fun s hs => sub_ne_zero.mpr fun heq => ?_
    have hlt : r < s := (Finset.mem_filter.mp hs).2
    have h1 := (x ⟨r, Finset.mem_univ r⟩).2
    have h2 := (x ⟨s, Finset.mem_univ s⟩).2
    rw [ha heq] at h1
    exact ne_of_lt hlt (h1.symm.trans h2)
  · refine Finset.prod_ne_zero_iff.mpr fun b _ =>
      Finset.prod_ne_zero_iff.mpr fun u hu => sub_ne_zero.mpr fun heq => ?_
    exact (Finset.mem_erase.mp hu).1 (ha heq).symm

/-- Lagrange interpolation leading-coefficient identity: for any finite set `S` of distinct points
and any polynomial `P` of degree `< S.card - 1`, the sum
`∑ i ∈ S, P(a i) / ∏ u ∈ S.erase i, (a i - a u)` vanishes over every field `F`. -/
private theorem lagrange_leading_sum_eq_zero {a : Fin n → F} (ha : Function.Injective a)
    {S : Finset (Fin n)} (hS : 2 ≤ S.card) {P : F[X]} (hP : P.natDegree + 1 < S.card) :
    ∑ i ∈ S, P.eval (a i) / ∏ u ∈ S.erase i, (a i - a u) = 0 := by
  classical
  have hlt : P.degree < S.card := by
    by_cases hP0 : P = 0
    · rw [hP0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hP0]
      exact Nat.cast_lt.mpr (by omega)
  have hinterp : P = Lagrange.interpolate S a (fun i => P.eval (a i)) :=
    Lagrange.eq_interpolate (Set.injOn_of_injective ha) hlt
  have hcoeffP : P.coeff (S.card - 1) = 0 := by
    by_cases hP0 : P = 0
    · rw [hP0, Polynomial.coeff_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [← hcoeffP]
  conv_rhs => rw [hinterp, Lagrange.interpolate_apply, poly_finset_sum_coeff_sm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.coeff_C_mul, Lagrange.basis]
  have hprod_eq :
      (∏ u ∈ S.erase i, Lagrange.basisDivisor (a i) (a u)) =
        Polynomial.C (∏ u ∈ S.erase i, (a i - a u))⁻¹ *
          ∏ u ∈ S.erase i, (Polynomial.X - Polynomial.C (a u)) := by
    simp only [Lagrange.basisDivisor]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib]
  rw [hprod_eq, Polynomial.coeff_C_mul]
  have hmonic : (∏ u ∈ S.erase i, (Polynomial.X - Polynomial.C (a u))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun u _ => Polynomial.monic_X_sub_C (a u)
  have hdeg : (∏ u ∈ S.erase i, (Polynomial.X - Polynomial.C (a u))).natDegree = S.card - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun u _ => Polynomial.monic_X_sub_C (a u)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hi]
  rw [← hdeg, hmonic.coeff_natDegree, mul_one, div_eq_mul_inv]

/-- Dependence of `esmvcCoeff` on a single block coordinate `b`: fixing all blocks `b' ≠ b`,
`esmvcCoeff a blk (updateChoice x b i hi)` equals a nonzero constant `C_L` (independent of `i`)
times `(∏_{j ∈ L} (a i - a j)) / (∏_{u ∈ block b \ {i}} (a i - a u))`. -/
private theorem esmvcCoeff_updateChoice_factor {d : ℕ} {a : Fin n → F}
    (ha : Function.Injective a) (blk : Fin n → Fin d)
    (x : MvPolynomial.BlockChoice blk Finset.univ) (b : Fin d) :
    let L := (Finset.univ.erase b).image fun b' : Fin d =>
      (x ⟨b', Finset.mem_univ b'⟩ : Fin n)
    ∃ C : F, C ≠ 0 ∧ ∀ (i : Fin n) (hi : blk i = b),
      esmvcCoeff a blk (updateChoice x b i hi) =
        C * ((∏ j ∈ L, (a i - a j)) / ∏ u ∈ (blockFinset blk b).erase i, (a i - a u)) := by
  classical
  intro L
  let x' : Fin d → Fin n := fun r => (x ⟨r, Finset.mem_univ r⟩ : Fin n)
  let numRest : F :=
    ∏ r ∈ Finset.univ.erase b, ∏ s ∈ (Finset.univ.erase b).filter (fun s => r < s),
      (a (x' r) - a (x' s))
  let denRest : F :=
    ∏ b' ∈ Finset.univ.erase b, ∏ u ∈ (blockFinset blk b').erase (x' b'), (a (x' b') - a u)
  let signB : F := (-1 : F) ^ (Finset.univ.filter fun r : Fin d => r < b).card
  let C : F := signB * numRest / denRest
  have hC_ne : C ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_) ?_
    · refine Finset.prod_ne_zero_iff.mpr fun r _ =>
        Finset.prod_ne_zero_iff.mpr fun s hs => sub_ne_zero.mpr fun heq => ?_
      have hlt : r < s := (Finset.mem_filter.mp hs).2
      have h1 := (x ⟨r, Finset.mem_univ r⟩).2
      have h2 := (x ⟨s, Finset.mem_univ s⟩).2
      have heq' : (x ⟨r, Finset.mem_univ r⟩ : Fin n) = (x ⟨s, Finset.mem_univ s⟩ : Fin n) :=
        ha heq
      rw [heq'] at h1
      exact ne_of_lt hlt (h1.symm.trans h2)
    · refine Finset.prod_ne_zero_iff.mpr fun b' _ =>
        Finset.prod_ne_zero_iff.mpr fun u hu => sub_ne_zero.mpr fun heq => ?_
      exact (Finset.mem_erase.mp hu).1 (ha heq).symm
  refine ⟨C, hC_ne, fun i hi => ?_⟩
  let y := updateChoice x b i hi
  have hy_b : (y ⟨b, Finset.mem_univ b⟩ : Fin n) = i :=
    updateChoice_coe_eq x b i hi ⟨b, Finset.mem_univ b⟩ rfl
  have hy_ne : ∀ r : Fin d, r ≠ b → (y ⟨r, Finset.mem_univ r⟩ : Fin n) = x' r := fun r hr =>
    updateChoice_coe_ne x b i hi ⟨r, Finset.mem_univ r⟩ hr
  -- Split denominator at `b`.
  have hden :
      (∏ b' : Fin d, ∏ u ∈ (blockFinset blk b').erase (y ⟨b', Finset.mem_univ b'⟩ : Fin n),
        (a (y ⟨b', Finset.mem_univ b'⟩ : Fin n) - a u)) =
      (∏ u ∈ (blockFinset blk b).erase i, (a i - a u)) * denRest := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), hy_b]
    congr 1
    refine Finset.prod_congr rfl fun b' hb' => ?_
    rw [hy_ne b' (Finset.mem_erase.mp hb').1]
  -- Split numerator into pairs involving `b` and pairs not involving `b`.
  have hnum :
      (∏ r : Fin d, ∏ s ∈ Finset.univ.filter (fun s : Fin d => r < s),
        (a (y ⟨r, Finset.mem_univ r⟩ : Fin n) - a (y ⟨s, Finset.mem_univ s⟩ : Fin n))) =
      signB * numRest * (∏ j ∈ L, (a i - a j)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), hy_b]
    have hgt_prod :
        (∏ s ∈ Finset.univ.filter (fun s : Fin d => b < s),
          (a i - a (y ⟨s, Finset.mem_univ s⟩ : Fin n))) =
        ∏ s ∈ Finset.univ.filter (fun s : Fin d => b < s), (a i - a (x' s)) :=
      Finset.prod_congr rfl fun s hs => by
        rw [hy_ne s (ne_of_gt (Finset.mem_filter.mp hs).2)]
    rw [hgt_prod]
    have hinner :
        ∀ r ∈ Finset.univ.erase b,
          (∏ s ∈ Finset.univ.filter (fun s : Fin d => r < s),
            (a (y ⟨r, Finset.mem_univ r⟩ : Fin n) - a (y ⟨s, Finset.mem_univ s⟩ : Fin n))) =
          (if r < b then (a (x' r) - a i) else 1) *
            ∏ s ∈ (Finset.univ.erase b).filter (fun s => r < s), (a (x' r) - a (x' s)) := by
      intro r hr
      have hrb : r ≠ b := (Finset.mem_erase.mp hr).1
      by_cases hlt : r < b
      · rw [ite_eq_left hlt]
        have hb_mem : b ∈ Finset.univ.filter (fun s : Fin d => r < s) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt⟩
        rw [← Finset.mul_prod_erase _ _ hb_mem, hy_ne r hrb, hy_b]
        congr 1
        have hset : (Finset.univ.filter (fun s : Fin d => r < s)).erase b =
            (Finset.univ.erase b).filter (fun s => r < s) := by
          ext s; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hset]
        exact Finset.prod_congr rfl fun s hs => by
          rw [hy_ne s (Finset.mem_erase.mp (Finset.mem_filter.mp hs).1).1]
      · rw [ite_eq_right hlt, one_mul]
        have hset : Finset.univ.filter (fun s : Fin d => r < s) =
            (Finset.univ.erase b).filter (fun s => r < s) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
          exact ⟨fun h => ⟨fun hsb => hlt (hsb ▸ h), h⟩, fun h => h.2⟩
        rw [hset]
        exact Finset.prod_congr rfl fun s hs => by
          rw [hy_ne r hrb, hy_ne s (Finset.mem_erase.mp (Finset.mem_filter.mp hs).1).1]
    rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib]
    have hlt_prod :
        (∏ r ∈ Finset.univ.erase b, if r < b then a (x' r) - a i else 1) =
          signB * ∏ r ∈ Finset.univ.filter (fun r : Fin d => r < b), (a i - a (x' r)) := by
      rw [← Finset.prod_filter]
      have hset : (Finset.univ.erase b).filter (fun r : Fin d => r < b) =
          Finset.univ.filter (fun r : Fin d => r < b) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
      rw [hset, show signB = ∏ _r ∈ Finset.univ.filter (fun r : Fin d => r < b), (-1 : F) by
        rw [Finset.prod_const]]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ => by ring
    have hL_prod :
        (∏ j ∈ L, (a i - a j)) =
          (∏ r ∈ Finset.univ.filter (fun r : Fin d => r < b), (a i - a (x' r))) *
            (∏ s ∈ Finset.univ.filter (fun s : Fin d => b < s), (a i - a (x' s))) := by
      have hinj : Set.InjOn x' (Finset.univ.erase b) := fun r₁ _ r₂ _ heq => by
        have h1 := (x ⟨r₁, Finset.mem_univ r₁⟩).2
        have h2 := (x ⟨r₂, Finset.mem_univ r₂⟩).2
        have heq' : (x ⟨r₁, Finset.mem_univ r₁⟩ : Fin n) = (x ⟨r₂, Finset.mem_univ r₂⟩ : Fin n) :=
          heq
        rw [heq'] at h1
        exact h1.symm.trans h2
      rw [Finset.prod_image hinj]
      have hsplit : Finset.univ.erase b =
          Finset.univ.filter (fun r : Fin d => r < b) ∪
            Finset.univ.filter (fun s : Fin d => b < s) := by
        ext r
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint (Finset.univ.filter (fun r : Fin d => r < b))
          (Finset.univ.filter (fun s : Fin d => b < s)) :=
        Finset.disjoint_left.mpr fun r h1 h2 =>
          not_lt.mpr (le_of_lt (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
      rw [hsplit, Finset.prod_union hdisj]
    rw [hlt_prod, hL_prod]; ring
  rw [esmvcCoeff, hnum, hden]
  dsimp only [C]
  ring

/-- `ESMVC_l^k` belongs to `Van[RFE_l^k]` whenever every block has size at least `k + 2`. -/
theorem esmvc_mem_rfeVanishingIdeal {k l : ℕ} {a : Fin n → F} (ha : Function.Injective a)
    {blk : Fin n → Fin (l + 1)}
    (hcard : ∀ b : Fin (l + 1), k + 2 ≤ Fintype.card {i : Fin n // blk i = b}) :
    esmvc a blk ∈ rfeVanishingIdeal a k l := by
  classical
  have hsm := esmvc_isSetMultilinear a blk
  have hhom : (esmvc a blk).IsHomogeneous (l + 1) := blockMonomial_univ_isHomogeneous hsm
  have hml : IsMultilinear (esmvc a blk) := isMultilinear_of_isSetMultilinear hsm
  have hne : esmvc a blk ≠ 0 := by
    have hnonempty : ∀ b : Fin (l + 1), Nonempty {i : Fin n // blk i = b} := fun b =>
      Fintype.card_pos_iff.mp (by have := hcard b; omega)
    let x : MvPolynomial.BlockChoice blk Finset.univ := fun b => Classical.choice (hnonempty b.1)
    intro h0
    have h1 := esmvcCoeff_ne_zero ha blk x
    rw [← esmvc_coeff_blockMonomial a blk x, h0] at h1
    exact h1 (by simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply])
  rw [lemma14_homogeneous_multilinear_mem_iff ha hne hhom hml]
  have hn_ge : (l + 1) * (k + 2) ≤ n := by
    have hsum : ∑ b : Fin (l + 1), (blockFinset blk b).card = n := by
      have hunion : Finset.univ.biUnion (blockFinset blk) = (Finset.univ : Finset (Fin n)) := by
        ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_blockFinset, iff_true]
        exact ⟨blk i, rfl⟩
      have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (l + 1)))) (blockFinset blk) :=
        fun b₁ _ b₂ _ hne => Finset.disjoint_left.mpr fun i h1 h2 =>
          hne ((mem_blockFinset.mp h1).symm.trans (mem_blockFinset.mp h2))
      rw [← Finset.card_biUnion hpw, hunion, Finset.card_univ, Fintype.card_fin]
    have hle : ∑ _b : Fin (l + 1), (k + 2) ≤ ∑ b : Fin (l + 1), (blockFinset blk b).card :=
      Finset.sum_le_sum fun b _ => by rw [card_blockFinset]; exact hcard b
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  have hdnk : l + 1 < n - k := by
    have h1 : l + 1 + k < n := by nlinarith
    omega
  refine ⟨⟨Nat.lt_succ_self l, hdnk⟩, fun K L hdisj hK hL => ?_⟩
  by_cases hL_inj : Set.InjOn blk L
  · have himg_card : (L.image blk).card = l := by
      rw [Finset.card_image_of_injOn hL_inj, hL]
    have hcompl_card : (L.image blk)ᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, himg_card]; omega
    rcases Finset.card_eq_one.mp hcompl_card with ⟨b, hb⟩
    have hb_not : b ∉ L.image blk :=
      Finset.mem_compl.mp (hb ▸ Finset.mem_singleton_self b)
    have hall_other : ∀ b' : Fin (l + 1), b' ≠ b → ∃ j ∈ L, blk j = b' := by
      intro b' hb'
      have hmem : b' ∈ L.image blk := by
        by_contra hnot
        have : b' ∈ (L.image blk)ᶜ := Finset.mem_compl.mpr hnot
        rw [hb, Finset.mem_singleton] at this
        exact hb' this
      exact Finset.mem_image.mp hmem
    have hnonempty : Nonempty {i : Fin n // blk i = b} :=
      Fintype.card_pos_iff.mp (by have := hcard b; omega)
    let x : MvPolynomial.BlockChoice blk Finset.univ := fun b' =>
      if h : b'.1 = b then
        let i₀ := Classical.choice hnonempty
        ⟨i₀.1, i₀.2.trans h.symm⟩
      else
        let hEx := hall_other b'.1 h
        ⟨Classical.choose hEx, (Classical.choose_spec hEx).2⟩
    have hL_eq : L = (Finset.univ.erase b).image fun b' : Fin (l + 1) =>
        (x ⟨b', Finset.mem_univ b'⟩ : Fin n) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hjL
        have hjb : blk j ≠ b := fun h => hb_not (Finset.mem_image.mpr ⟨j, hjL, h⟩)
        refine ⟨blk j, hjb, ?_⟩
        simp only [x, dite_eq_right hjb]
        have hEx := hall_other (blk j) hjb
        exact hL_inj (Classical.choose_spec hEx).1 hjL (Classical.choose_spec hEx).2
      · rintro ⟨b', hb', rfl⟩
        simp only [x, dite_eq_right hb']
        exact (Classical.choose_spec (hall_other b' hb')).1
    have hdisj' : Disjoint K ((Finset.univ.erase b).image fun b' : Fin (l + 1) =>
        (x ⟨b', Finset.mem_univ b'⟩ : Fin n)) := hL_eq ▸ hdisj
    rw [hL_eq, eval_setMultilinear_zoom hsm x b K]
    rcases esmvcCoeff_updateChoice_factor ha blk x b with ⟨C, _, hfac⟩
    let L' := (Finset.univ.erase b).image fun b' : Fin (l + 1) =>
      (x ⟨b', Finset.mem_univ b'⟩ : Fin n)
    have hsum_eq :
        (∑ i ∈ blockFinset blk b \ K,
          if hi : blk i = b then
            (esmvc a blk).coeff
                (MvPolynomial.blockMonomial blk Finset.univ (updateChoice x b i hi)) *
              zoomPoint a K L' 1 i
          else 0) =
        C * ∑ i ∈ blockFinset blk b,
          (∏ r ∈ K, (Polynomial.X - Polynomial.C (a r))).eval (a i) /
            ∏ u ∈ (blockFinset blk b).erase i, (a i - a u) := by
      rw [Finset.mul_sum]
      have hzero_K :
          ∑ i ∈ blockFinset blk b \ K,
            C * ((∏ r ∈ K, (Polynomial.X - Polynomial.C (a r))).eval (a i) /
              ∏ u ∈ (blockFinset blk b).erase i, (a i - a u)) =
          ∑ i ∈ blockFinset blk b,
            C * ((∏ r ∈ K, (Polynomial.X - Polynomial.C (a r))).eval (a i) /
              ∏ u ∈ (blockFinset blk b).erase i, (a i - a u)) := by
        refine Finset.sum_subset Finset.sdiff_subset fun i hi hnot => ?_
        have hiK : i ∈ K := by
          by_contra hnK; exact hnot (Finset.mem_sdiff.mpr ⟨hi, hnK⟩)
        rw [Polynomial.eval_prod, Finset.prod_eq_zero hiK (by simp), zero_div, mul_zero]
      rw [← hzero_K]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hbi : blk i = b := mem_blockFinset.mp (Finset.mem_sdiff.mp hi).1
      rw [dite_eq_left hbi, esmvc_coeff_blockMonomial, hfac i hbi, zoomPoint_apply, one_mul,
        Finset.sdiff_eq_self_of_disjoint hdisj', Finset.sdiff_eq_self_of_disjoint hdisj'.symm,
        Polynomial.eval_prod]
      have hL'_ne : (∏ j ∈ L', (a i - a j)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun heq => ?_
        rcases Finset.mem_image.mp hj with ⟨b', hb', rfl⟩
        have h1 := (x ⟨b', Finset.mem_univ b'⟩).2
        rw [← ha heq, hbi] at h1
        exact (Finset.mem_erase.mp hb').1 h1.symm
      have hev : (∏ r ∈ K, (Polynomial.X - Polynomial.C (a r)).eval (a i)) =
          ∏ r ∈ K, (a i - a r) :=
        Finset.prod_congr rfl fun r _ => by simp
      rw [hev]
      dsimp only [L'] at hL'_ne ⊢
      field_simp [hL'_ne]
    rw [hsum_eq]
    have hPdeg : (∏ r ∈ K, (Polynomial.X - Polynomial.C (a r))).natDegree + 1 <
        (blockFinset blk b).card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C (a r)]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, hK,
        card_blockFinset]
      have := hcard b; omega
    have hSge : 2 ≤ (blockFinset blk b).card := by
      rw [card_blockFinset]; have := hcard b; omega
    rw [lagrange_leading_sum_eq_zero ha hSge hPdeg, mul_zero]
  · rw [evalZeroOn_pderivFinset_eq_proj hml, proj_eq_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    exfalso
    have hm_supp := (Finset.mem_filter.mp hm).1
    have hm_ag := (Finset.mem_filter.mp hm).2
    rcases hsm m hm_supp with ⟨x, rfl⟩
    have hnot_inj := hL_inj
    rw [Set.InjOn] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨j₁, hj₁, j₂, hj₂, hblk_eq, hjne⟩
    have h1 := hm_ag j₁ (Finset.mem_union_right K hj₁)
    have h2 := hm_ag j₂ (Finset.mem_union_right K hj₂)
    have hsingle : ∀ j ∈ L, (∑ r ∈ L, Finsupp.single r (1 : ℕ)) j = 1 := fun j hj => by
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
      · exact Finsupp.single_eq_same
      · intro r _ hr; exact Finsupp.single_eq_of_ne hr.symm
      · intro hnot; exact absurd hj hnot
    rw [hsingle j₁ hj₁, MvPolynomial.blockMonomial_apply, dite_eq_left (Finset.mem_univ _)] at h1
    rw [hsingle j₂ hj₂, MvPolynomial.blockMonomial_apply, dite_eq_left (Finset.mem_univ _)] at h2
    split_ifs at h1 with hx1
    split_ifs at h2 with hx2
    have hsub : (⟨blk j₁, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (l + 1)))) =
        ⟨blk j₂, Finset.mem_univ _⟩ := Subtype.ext hblk_eq
    rw [hsub] at hx1
    exact hjne (hx1.symm.trans hx2)

/-- Uniqueness of `ESMVC_l^k` up to a scalar multiple (Section 1): if every block of
`blk : Fin n → Fin (l + 1)` has size exactly `k + 2`, then every set-multilinear polynomial in
`Van[RFE_l^k]` with that variable partition is a scalar multiple of `esmvc a blk`. -/
theorem esmvc_unique_up_to_smul {k l : ℕ} {a : Fin n → F} (ha : Function.Injective a)
    {blk : Fin n → Fin (l + 1)}
    (hcard : ∀ b : Fin (l + 1), Fintype.card {i : Fin n // blk i = b} = k + 2)
    {p : MvPolynomial (Fin n) F}
    (hp_sm : MvPolynomial.IsSetMultilinear blk Finset.univ p)
    (hp_van : p ∈ rfeVanishingIdeal a k l) :
    ∃ c : F, p = c • esmvc a blk := by
  classical
  by_cases hp0 : p = 0
  · exact ⟨0, by rw [hp0, zero_smul]⟩
  have hhom : p.IsHomogeneous (l + 1) := blockMonomial_univ_isHomogeneous hp_sm
  have hml : IsMultilinear p := isMultilinear_of_isSetMultilinear hp_sm
  have hmem := (lemma14_homogeneous_multilinear_mem_iff ha hp0 hhom hml).mp hp_van
  let ratio : MvPolynomial.BlockChoice blk Finset.univ → F := fun x =>
    p.coeff (MvPolynomial.blockMonomial blk Finset.univ x) / esmvcCoeff a blk x
  have hstep : ∀ (x : MvPolynomial.BlockChoice blk Finset.univ) (b : Fin (l + 1))
      (i : Fin n) (hi : blk i = b), ratio (updateChoice x b i hi) = ratio x := by
    intro x b i hi
    let i₀ : Fin n := (x ⟨b, Finset.mem_univ b⟩ : Fin n)
    have hi₀ : blk i₀ = b := (x ⟨b, Finset.mem_univ b⟩).2
    by_cases heq : i = i₀
    · subst heq
      rw [updateChoice_self x b]
    · let K : Finset (Fin n) := (blockFinset blk b \ {i, i₀})
      let L : Finset (Fin n) := (Finset.univ.erase b).image fun b' : Fin (l + 1) =>
        (x ⟨b', Finset.mem_univ b'⟩ : Fin n)
      have hpair_sub : ({i, i₀} : Finset (Fin n)) ⊆ blockFinset blk b := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact mem_blockFinset.mpr hi
        · rw [Finset.mem_singleton.mp hu']; exact mem_blockFinset.mpr hi₀
      have hK_card : K.card = k := by
        have hsum := Finset.card_sdiff_add_card_eq_card hpair_sub
        have hpcard : ({i, i₀} : Finset (Fin n)).card = 2 := Finset.card_pair heq
        have hBcard : (blockFinset blk b).card = k + 2 := by rw [card_blockFinset, hcard b]
        dsimp only [K]
        omega
      have hL_card : L.card = l := by
        rw [Finset.card_image_of_injOn]
        · rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
          omega
        · intro b₁ _ b₂ _ h12
          dsimp only at h12
          have h1 := (x ⟨b₁, Finset.mem_univ b₁⟩).2
          have h2 := (x ⟨b₂, Finset.mem_univ b₂⟩).2
          rw [h12] at h1
          exact h1.symm.trans h2
      have hdisj : Disjoint K L := Finset.disjoint_left.mpr fun u huK huL => by
        rcases Finset.mem_image.mp huL with ⟨b', hb', rfl⟩
        have h1 := (x ⟨b', Finset.mem_univ b'⟩).2
        have h2 := mem_blockFinset.mp (Finset.mem_sdiff.mp huK).1
        exact (Finset.mem_erase.mp hb').1 (h1.symm.trans h2)
      have hB_sdiff_K : blockFinset blk b \ K = {i, i₀} := by
        ext u
        simp only [K, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hub, hnot⟩
          by_contra hne2; exact hnot ⟨hub, hne2⟩
        · rintro (rfl | rfl)
          · exact ⟨mem_blockFinset.mpr hi, fun h => h.2 (Or.inl rfl)⟩
          · exact ⟨mem_blockFinset.mpr hi₀, fun h => h.2 (Or.inr rfl)⟩
      have hev0 := hmem.2 K L hdisj hK_card hL_card
      rw [eval_setMultilinear_zoom hp_sm x b K, hB_sdiff_K, Finset.sum_pair heq,
        dite_eq_left hi, dite_eq_left hi₀, updateChoice_self x b] at hev0
      rcases esmvcCoeff_updateChoice_factor ha blk x b with ⟨C, hC_ne, hfac⟩
      have hfac_i := hfac i hi
      have hfac_i₀ := hfac i₀ hi₀
      rw [updateChoice_self x b] at hfac_i₀
      have hden_i :
          (∏ u ∈ (blockFinset blk b).erase i, (a i - a u)) =
            (a i - a i₀) * ∏ u ∈ K, (a i - a u) := by
        have hi₀_mem : i₀ ∈ (blockFinset blk b).erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm heq, mem_blockFinset.mpr hi₀⟩
        rw [← Finset.mul_prod_erase _ _ hi₀_mem]
        congr 1
        refine Finset.prod_congr ?_ fun _ _ => rfl
        ext u
        simp only [K, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hden_i₀ :
          (∏ u ∈ (blockFinset blk b).erase i₀, (a i₀ - a u)) =
            -(a i - a i₀) * ∏ u ∈ K, (a i₀ - a u) := by
        have hi_mem : i ∈ (blockFinset blk b).erase i₀ :=
          Finset.mem_erase.mpr ⟨heq, mem_blockFinset.mpr hi⟩
        rw [← Finset.mul_prod_erase _ _ hi_mem, show a i₀ - a i = -(a i - a i₀) by ring]
        congr 1
        refine Finset.prod_congr ?_ fun _ _ => rfl
        ext u
        simp only [K, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hzp_i : zoomPoint a K L 1 i =
          (a i - a i₀)⁻¹ * (C / esmvcCoeff a blk (updateChoice x b i hi)) := by
        rw [zoomPoint_apply, one_mul, Finset.sdiff_eq_self_of_disjoint hdisj,
          Finset.sdiff_eq_self_of_disjoint hdisj.symm, hfac_i, hden_i]
        have hdiff_ne : a i - a i₀ ≠ 0 := sub_ne_zero.mpr fun h => heq (ha h)
        have hK_ne : (∏ u ∈ K, (a i - a u)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun u hu => sub_ne_zero.mpr fun h =>
            (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_self i _ |> fun hm => ha h ▸ hm)
        have hL_ne : (∏ j ∈ L, (a i - a j)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h => by
            rcases Finset.mem_image.mp hj with ⟨b', hb', rfl⟩
            have h1 := (x ⟨b', Finset.mem_univ b'⟩).2
            rw [← ha h, hi] at h1
            exact (Finset.mem_erase.mp hb').1 h1.symm
        dsimp only [L] at hL_ne ⊢
        field_simp [hC_ne, hdiff_ne, hK_ne, hL_ne]
      have hzp_i₀ :
          zoomPoint a K L 1 i₀ = -(a i - a i₀)⁻¹ * (C / esmvcCoeff a blk x) := by
        rw [zoomPoint_apply, one_mul, Finset.sdiff_eq_self_of_disjoint hdisj,
          Finset.sdiff_eq_self_of_disjoint hdisj.symm, hfac_i₀, hden_i₀]
        have hdiff_ne : a i - a i₀ ≠ 0 := sub_ne_zero.mpr fun h => heq (ha h)
        have hK_ne : (∏ u ∈ K, (a i₀ - a u)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun u hu => sub_ne_zero.mpr fun h =>
            (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self i₀)
              |> fun hm => ha h ▸ hm)
        have hL_ne : (∏ j ∈ L, (a i₀ - a j)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h => by
            rcases Finset.mem_image.mp hj with ⟨b', hb', rfl⟩
            have h1 := (x ⟨b', Finset.mem_univ b'⟩).2
            rw [← ha h, hi₀] at h1
            exact (Finset.mem_erase.mp hb').1 h1.symm
        dsimp only [L] at hL_ne ⊢
        field_simp [hC_ne, hdiff_ne, hK_ne, hL_ne]
      rw [hzp_i, hzp_i₀] at hev0
      have hdiff_ne : a i - a i₀ ≠ 0 := sub_ne_zero.mpr fun h => heq (ha h)
      have hcomb :
          (a i - a i₀)⁻¹ * C * (ratio (updateChoice x b i hi) - ratio x) = 0 := by
        dsimp only [ratio]
        calc (a i - a i₀)⁻¹ * C *
              (p.coeff (MvPolynomial.blockMonomial blk Finset.univ (updateChoice x b i hi)) /
                esmvcCoeff a blk (updateChoice x b i hi) -
                p.coeff (MvPolynomial.blockMonomial blk Finset.univ x) / esmvcCoeff a blk x)
            = p.coeff (MvPolynomial.blockMonomial blk Finset.univ (updateChoice x b i hi)) *
                ((a i - a i₀)⁻¹ * (C / esmvcCoeff a blk (updateChoice x b i hi))) +
              p.coeff (MvPolynomial.blockMonomial blk Finset.univ x) *
                (-(a i - a i₀)⁻¹ * (C / esmvcCoeff a blk x)) := by ring
          _ = 0 := hev0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left
        (mul_ne_zero (inv_ne_zero hdiff_ne) hC_ne))
  have hconst : ∀ x y : MvPolynomial.BlockChoice blk Finset.univ, ratio x = ratio y := by
    have hham : ∀ r : ℕ, ∀ x y : MvPolynomial.BlockChoice blk Finset.univ,
        (Finset.univ.filter fun b : Fin (l + 1) =>
          (x ⟨b, Finset.mem_univ b⟩ : Fin n) ≠ (y ⟨b, Finset.mem_univ b⟩ : Fin n)).card ≤ r →
        ratio x = ratio y := by
      intro r
      induction r with
      | zero =>
        intro x y hle
        have hempty : (Finset.univ.filter fun b : Fin (l + 1) =>
            (x ⟨b, Finset.mem_univ b⟩ : Fin n) ≠ (y ⟨b, Finset.mem_univ b⟩ : Fin n)) = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
        have hxy : x = y := by
          funext b
          apply Subtype.ext
          rcases b with ⟨b, hb⟩
          by_contra hne
          have hmem : b ∈ Finset.univ.filter fun b' : Fin (l + 1) =>
              (x ⟨b', Finset.mem_univ b'⟩ : Fin n) ≠ (y ⟨b', Finset.mem_univ b'⟩ : Fin n) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty _ hmem
        rw [hxy]
      | succ r ih =>
        intro x y hle
        let D := Finset.univ.filter fun b : Fin (l + 1) =>
          (x ⟨b, Finset.mem_univ b⟩ : Fin n) ≠ (y ⟨b, Finset.mem_univ b⟩ : Fin n)
        by_cases hD : D = ∅
        · have hle0 : D.card ≤ r := by rw [hD, Finset.card_empty]; exact Nat.zero_le r
          exact ih x y hle0
        · rcases Finset.nonempty_iff_ne_empty.mpr hD with ⟨b, hb⟩
          let x' := updateChoice x b (y ⟨b, Finset.mem_univ b⟩ : Fin n)
            (y ⟨b, Finset.mem_univ b⟩).2
          have hstep1 : ratio x' = ratio x := hstep x b _ _
          have hD'_sub : (Finset.univ.filter fun b' : Fin (l + 1) =>
              (x' ⟨b', Finset.mem_univ b'⟩ : Fin n) ≠ (y ⟨b', Finset.mem_univ b'⟩ : Fin n)) ⊆
              D.erase b := by
            intro b' hb'
            have hne' := (Finset.mem_filter.mp hb').2
            by_cases hbb' : b' = b
            · subst hbb'
              have hsame : (x' ⟨b', Finset.mem_univ b'⟩ : Fin n) =
                  (y ⟨b', Finset.mem_univ b'⟩ : Fin n) :=
                updateChoice_coe_eq x b' _ _ ⟨b', Finset.mem_univ b'⟩ rfl
              exact absurd hsame hne'
            · have hsame : (x' ⟨b', Finset.mem_univ b'⟩ : Fin n) =
                  (x ⟨b', Finset.mem_univ b'⟩ : Fin n) :=
                updateChoice_coe_ne x b _ _ ⟨b', Finset.mem_univ b'⟩ hbb'
              rw [hsame] at hne'
              exact Finset.mem_erase.mpr ⟨hbb', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩⟩
          have hD'_card : (Finset.univ.filter fun b' : Fin (l + 1) =>
              (x' ⟨b', Finset.mem_univ b'⟩ : Fin n) ≠ (y ⟨b', Finset.mem_univ b'⟩ : Fin n)).card ≤
              r := by
            have h1 := Finset.card_le_card hD'_sub
            rw [Finset.card_erase_of_mem hb] at h1
            dsimp only [D] at h1
            omega
          exact hstep1.symm.trans (ih x' y hD'_card)
    exact fun x y => hham (l + 1) x y (by
      calc _ ≤ (Finset.univ : Finset (Fin (l + 1))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = l + 1 := by rw [Finset.card_univ, Fintype.card_fin])
  have hnonempty : ∀ b : Fin (l + 1), Nonempty {i : Fin n // blk i = b} := fun b =>
    Fintype.card_pos_iff.mp (by rw [hcard b]; omega)
  let x₀ : MvPolynomial.BlockChoice blk Finset.univ := fun b => Classical.choice (hnonempty b.1)
  refine ⟨ratio x₀, ?_⟩
  ext m
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  by_cases hm : ∃ x : MvPolynomial.BlockChoice blk Finset.univ,
      MvPolynomial.blockMonomial blk Finset.univ x = m
  · rcases hm with ⟨x, rfl⟩
    rw [esmvc_coeff_blockMonomial, hconst x₀ x]
    dsimp only [ratio]
    exact (div_mul_cancel₀ _ (esmvcCoeff_ne_zero ha blk x)).symm
  · have hpm0 : p.coeff m = 0 := by
      by_contra hne
      exact hm (hp_sm m (MvPolynomial.mem_support_iff.mpr hne))
    have he0 : (esmvc a blk).coeff m = 0 := by
      by_contra hne
      exact hm (esmvc_isSetMultilinear a blk m (MvPolynomial.mem_support_iff.mpr hne))
    rw [hpm0, he0, mul_zero]

end SetMultilinear

end Papers.lipics_itcs_2022_119
