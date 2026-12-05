module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.KolmogorovGaussian
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2205_00708.BooleanSliceMoments
public import Papers.arxiv_2205_00708.BooleanSliceVariance
public import Papers.arxiv_2205_00708.Defs

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2205_00708.MainBerryEsseen
import Papers.arxiv_2205_00708.VarianceFormula
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Section 3.3 & 12.3: Boolean Polynomial Helpers, Main-Regime Bound, and Remark `r3.3`

Provides the combinatorial projection identities and regime bounds linking boolean polynomial
coefficients `a : Finset (Fin n) → ℝ` and their symmetrized coefficient tensor
`sliceCoeffTensor n d a`, proves the main-regime Berry–Esseen to Lévy concentration bound
(`boolPoly_levy_main_regime`, `\label{e12.50}`–`\label{e12.52}`), and proves the i.i.d.
Bernoulli variance comparison in Remark `r3.3`, using standard Lean axioms only.

## Main declarations

- `sum_sq_cube_le_card_mul_sum_cube_sq`: Hölder/Cauchy–Schwarz inequality
  `(∑ v_j^2)^3 ≤ |s| * (∑ |v_j|^3)^2`.
- `boolPolySeminorm_one_sq_eq`: explicit formula `‖a‖₁² = ∑_j (∑_{j ∈ F} a_F)²`.
- `sum_sliceCoeffTensor_first_coord_eq`: fiber sum identity
  `∑_{i(0) = j} θ_i = (1 / d) ∑_{j ∈ F} a_F`.
- `sigma_add_err_le_four_mul`: upper bound `Σ_s + 16 d² 2^d / n ≤ 4 p^{2d-s} (1 - p)^s`.
- `boolPoly_levy_main_regime`: main-regime Lévy concentration bound (`\label{e3.17}` when
  `(κ / n)^(1/2) ≤ δ₁`).
- `bernoulliBoolMeasure`, `iidBernoulliMeasure`, `boolPoly_iidBernoulli_variance_eq`,
  `boolPoly_slice_variance_sub_bernoulli_eq`: Remark `r3.3`.
-/

public section

namespace Papers.arxiv_2205_00708

open MeasureTheory ProbabilityTheory

section SlicePolyHelpers

/-- Hölder-type inequality `(∑ j ∈ s, v j ^ 2) ^ 3 ≤ s.card * (∑ j ∈ s, |v j| ^ 3) ^ 2`. -/
theorem sum_sq_cube_le_card_mul_sum_cube_sq {ι : Type*} (s : Finset ι) (v : ι → ℝ) :
    (∑ j ∈ s, v j ^ 2) ^ 3 ≤ (s.card : ℝ) * (∑ j ∈ s, |v j| ^ 3) ^ 2 := by
  by_cases hs0 : ∑ j ∈ s, v j ^ 2 = 0
  · rw [hs0, zero_pow (by norm_num)]; positivity
  · have hs_pos : 0 < ∑ j ∈ s, v j ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hs0)
    have hcs1 : (∑ j ∈ s, v j ^ 2) ^ 2 ≤ (∑ j ∈ s, |v j|) * (∑ j ∈ s, |v j| ^ 3) := by
      have h1 : ∑ j ∈ s, v j ^ 2 = ∑ j ∈ s, Real.sqrt (|v j|) * (|v j| ^ (3 / 2 : ℝ)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add' (abs_nonneg _)] <;> norm_num
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
        (fun j ↦ Real.sqrt (|v j|)) (fun j ↦ |v j| ^ (3 / 2 : ℝ))
      rw [← h1] at hcs
      refine hcs.trans_eq ?_
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg _)
      · exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
    have hcs2 : (∑ j ∈ s, |v j|) ^ 2 ≤ (s.card : ℝ) * (∑ j ∈ s, v j ^ 2) := by
      simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun j ↦ |v j|)
    have hpow4 : (∑ j ∈ s, v j ^ 2) ^ 4 ≤
        (s.card : ℝ) * (∑ j ∈ s, v j ^ 2) * (∑ j ∈ s, |v j| ^ 3) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hcs1 2
      rw [← pow_mul, mul_pow] at hsq
      calc (∑ j ∈ s, v j ^ 2) ^ 4
          ≤ (∑ j ∈ s, |v j|) ^ 2 * (∑ j ∈ s, |v j| ^ 3) ^ 2 := hsq
        _ ≤ ((s.card : ℝ) * (∑ j ∈ s, v j ^ 2)) * (∑ j ∈ s, |v j| ^ 3) ^ 2 :=
            mul_le_mul_of_nonneg_right hcs2 (sq_nonneg _)
        _ = (s.card : ℝ) * (∑ j ∈ s, v j ^ 2) * (∑ j ∈ s, |v j| ^ 3) ^ 2 := by ring
    rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_succ] at hpow4
    have hrhs : (s.card : ℝ) * (∑ j ∈ s, v j ^ 2) * (∑ j ∈ s, |v j| ^ 3) ^ 2 =
        ((s.card : ℝ) * (∑ j ∈ s, |v j| ^ 3) ^ 2) * (∑ j ∈ s, v j ^ 2) := by ring
    rw [hrhs] at hpow4
    exact le_of_mul_le_mul_right hpow4 hs_pos

/-- Explicit expression for the degree-1 boolean polynomial seminorm squared. -/
theorem boolPolySeminorm_one_sq_eq (n d : ℕ) (a : Finset (Fin n) → ℝ) :
    boolPolySeminorm n d 1 a ^ 2 =
      ∑ j : Fin n, (∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·),
        a F) ^ 2 := by
  rw [boolPolySeminorm_sq, Finset.powersetCard_one, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; ext F; simp

private lemma card_filter_inj_image_first_eq {n d : ℕ} (hd : 1 ≤ d) (j : Fin n)
    (F : Finset (Fin n)) (hF : F.card = d) (hj : j ∈ F) :
    (Finset.univ.filter (fun i : Fin d → Fin n ↦
      Function.Injective i ∧ i ⟨0, hd⟩ = j ∧ Finset.univ.image i = F)).card =
      (d - 1).factorial := by
  have hFe : (F.erase j).card = d - 1 := by rw [Finset.card_erase_of_mem hj, hF]
  let e0 : Fin (d - 1) → Fin n := fun r ↦ (F.erase j).orderEmbOfFin hFe r
  have he0_inj : Function.Injective e0 := (F.erase j).orderEmbOfFin hFe |>.injective
  have he0_img : Finset.univ.image e0 = F.erase j := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ Finset.orderEmbOfFin_mem (F.erase j) hFe r, fun hx ↦ ?_⟩
    exact ⟨(F.erase j).orderIsoOfFin hFe |>.symm ⟨x, hx⟩,
      congrArg Subtype.val ((F.erase j).orderIsoOfFin hFe |>.apply_symm_apply ⟨x, hx⟩)⟩
  have he0_ne : ∀ r : Fin (d - 1), e0 r ≠ j := fun r ↦
    (Finset.mem_erase.mp (he0_img ▸ Finset.mem_image_of_mem e0 (Finset.mem_univ r))).1
  let lift : Equiv.Perm (Fin (d - 1)) → (Fin d → Fin n) :=
    fun τ r ↦ if hr : r.1 = 0 then j else e0 (τ ⟨r.1 - 1, by omega⟩)
  have hbij : (Finset.univ.filter (fun i : Fin d → Fin n ↦
      Function.Injective i ∧ i ⟨0, hd⟩ = j ∧ Finset.univ.image i = F)).card =
      (Finset.univ : Finset (Equiv.Perm (Fin (d - 1)))).card := by
    symm
    refine Finset.card_bij (fun τ _ ↦ lift τ) (fun τ _ ↦ ?_) (fun τ₁ _ τ₂ _ hEq ↦ ?_)
      (fun i hi ↦ ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨fun a b hab ↦ ?_, by simp [lift], ?_⟩⟩
      · by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
        · exact Fin.ext (by omega)
        · simp only [lift, ha, hb, ↓reduceDIte] at hab; exact absurd hab.symm (he0_ne _)
        · simp only [lift, ha, hb, ↓reduceDIte] at hab; exact absurd hab (he0_ne _)
        · simp only [lift, ha, hb, ↓reduceDIte] at hab
          have hv := congrArg Fin.val (τ.injective (he0_inj hab)); dsimp only at hv
          exact Fin.ext (by omega)
      · ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, rfl⟩
          by_cases hr : r.1 = 0
          · simpa [lift, hr] using hj
          · simp only [lift, hr, ↓reduceDIte]
            exact Finset.erase_subset _ _
              (he0_img ▸ Finset.mem_image_of_mem e0 (Finset.mem_univ _))
        · intro hx
          by_cases hxj : x = j
          · exact ⟨⟨0, hd⟩, by simp [lift, hxj]⟩
          · have hx' : x ∈ F.erase j := Finset.mem_erase.mpr ⟨hxj, hx⟩
            rw [← he0_img, Finset.mem_image] at hx'
            obtain ⟨r, _, hr⟩ := hx'
            exact ⟨⟨(τ.symm r).1 + 1, by omega⟩, by simp [lift, ← hr]⟩
    · ext r
      have h1 := congrFun hEq ⟨r.1 + 1, by omega⟩
      simp only [lift, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel] at h1
      exact congrArg Fin.val (he0_inj h1)
    · rw [Finset.mem_filter] at hi; rcases hi with ⟨_, hi_inj, hi0, hi_img⟩
      have hi_mem : ∀ r : Fin (d - 1), i ⟨r.1 + 1, by omega⟩ ∈ F.erase j := fun r ↦ by
        refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, ?_⟩
        · have hv := congrArg Fin.val (hi_inj (hEq.trans hi0.symm))
          simp at hv
        · have hmem : i ⟨r.1 + 1, by omega⟩ ∈ Finset.univ.image i :=
            Finset.mem_image_of_mem i (Finset.mem_univ _)
          rwa [hi_img] at hmem
      let f1 : Fin (d - 1) ≃ F.erase j := Equiv.ofBijective
        (fun r ↦ ⟨e0 r, by rw [← he0_img]; exact Finset.mem_image_of_mem e0 (Finset.mem_univ r)⟩)
        ⟨fun _ _ hab ↦ he0_inj (Subtype.ext_iff.mp hab), fun ⟨y, hy⟩ ↦ by
          rw [← he0_img] at hy; obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hy
          exact ⟨r, Subtype.ext hr⟩⟩
      let f2 : Fin (d - 1) ≃ F.erase j := Equiv.ofBijective
        (fun r ↦ ⟨i ⟨r.1 + 1, by omega⟩, hi_mem r⟩)
        ⟨fun a b hab ↦ by
          have hv := congrArg Fin.val (hi_inj (Subtype.ext_iff.mp hab)); dsimp only at hv
          exact Fin.ext (by omega),
          fun ⟨y, hy⟩ ↦ by
            have hyF := Finset.erase_subset _ _ hy
            rw [← hi_img, Finset.mem_image] at hyF
            obtain ⟨r, _, hr⟩ := hyF
            have hr0 : r.1 ≠ 0 := fun h0 ↦ by
              have hr' : r = ⟨0, hd⟩ := Fin.ext h0
              have hyj : y = j := hr.symm.trans (by rw [hr', hi0])
              exact (Finset.mem_erase.mp hy).1 hyj
            refine ⟨⟨r.1 - 1, by omega⟩, Subtype.ext ?_⟩
            have hidx : (⟨r.1 - 1 + 1, by omega⟩ : Fin d) = r := Fin.ext (by dsimp only; omega)
            exact (congrArg i hidx).trans hr⟩
      refine ⟨f2.trans f1.symm, Finset.mem_univ _, funext fun r ↦ ?_⟩
      by_cases hr : r.1 = 0
      · have hr' : r = ⟨0, hd⟩ := Fin.ext hr
        simp [lift, hr', hi0]
      · simp only [lift, hr, ↓reduceDIte]
        change (f1 (f1.symm (f2 ⟨r.1 - 1, by omega⟩))).1 = i r
        rw [f1.apply_symm_apply]
        change i ⟨r.1 - 1 + 1, by omega⟩ = i r
        congr 1; exact Fin.ext (by dsimp only; omega)
  rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- First-coordinate fiber sum identity for the symmetrized coefficient tensor
`sliceCoeffTensor n d a`. -/
theorem sum_sliceCoeffTensor_first_coord_eq {n d : ℕ} (hd : 1 ≤ d)
    (a : Finset (Fin n) → ℝ) (j : Fin n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j),
        sliceCoeffTensor n d a i =
      (1 / (d : ℝ)) *
        ∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·), a F := by
  let Ij := (injTupleSet n d).filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j)
  let Fj := ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·)
  have hsub : (∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j),
      sliceCoeffTensor n d a i) = ∑ i ∈ Ij, a (Finset.univ.image i) / (d.factorial : ℝ) := by
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j),
        sliceCoeffTensor n d a i) = ∑ i ∈ Ij, sliceCoeffTensor n d a i := by
      symm; refine Finset.sum_subset (fun i hi ↦ by
        rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩) fun i hi hni ↦ by
          rw [Finset.mem_filter] at hi
          simp only [Ij, Finset.mem_filter, mem_injTupleSet] at hni
          simp [sliceCoeffTensor_apply, show ¬Function.Injective i from fun h ↦ hni ⟨h, hi.2⟩]
    rw [h1]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp [sliceCoeffTensor_apply, mem_injTupleSet.mp (Finset.mem_filter.mp hi).1]
  have hmaps : ∀ i ∈ Ij, Finset.univ.image i ∈ Fj := fun i hi ↦ by
    rw [Finset.mem_filter, mem_injTupleSet] at hi
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ hi.1, Finset.card_univ, Fintype.card_fin]⟩,
      hi.2 ▸ Finset.mem_image_of_mem i (Finset.mem_univ (⟨0, hd⟩ : Fin d))⟩
  rw [hsub, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hF
  have hconst : ∀ i ∈ Ij.filter (fun i ↦ Finset.univ.image i = F),
      a (Finset.univ.image i) / (d.factorial : ℝ) = a F / (d.factorial : ℝ) := fun i hi ↦ by
    rw [(Finset.mem_filter.mp hi).2]
  have hfilt : Ij.filter (fun i ↦ Finset.univ.image i = F) =
      Finset.univ.filter (fun i : Fin d → Fin n ↦
        Function.Injective i ∧ i ⟨0, hd⟩ = j ∧ Finset.univ.image i = F) := by
    ext i; simp only [Ij, Finset.mem_filter, Finset.mem_univ, true_and, mem_injTupleSet]
    tauto
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfilt,
    card_filter_inj_image_first_eq hd j F hF.1.2 hF.2]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hfac_pos : (0 : ℝ) < ((d - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac_eq : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : d ≠ 0)).symm
  rw [hfac_eq]
  field_simp [hd_pos.ne', hfac_pos.ne']

/-- Regime upper bound on `Σ_s + 16 d² 2^d / n` for `2 ≤ s ≤ d` on the boolean slice. -/
theorem sigma_add_err_le_four_mul {n k d s : ℕ} (hd : 1 ≤ d) (hs1 : 2 ≤ s) (hs : s ≤ d)
    (hn : ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ))
    (hk_low : 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ))
    (hk_high : (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ)))) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    let h := regime_p_bounds hd hn hk_low hk_high
    tensorSigma h.2.2.1 s hs (sliceBoolMeasure n k) (sliceTensor n k d) +
        16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ) ≤
      4 * (p ^ (2 * d - s) * (1 - p) ^ s) := by
  intro p h
  obtain ⟨hk1, hk_le_n, h2d, hp_pos, hp_lt_one, hp_low, h1p_low⟩ :=
    regime_p_bounds hd hn hk_low hk_high
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkap_pos : 0 < tensorKappa d := tensorKappa_pos hd
  have hkap_ge := tensorKappa_ge d hd
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd_r
  have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hsig := boolPoly_tensorSigma_sub_le hd (by omega : 1 ≤ s) hs hk1 hk_le_n h2d
  dsimp only at hsig
  have h1 : tensorSigma h2d s hs (sliceBoolMeasure n k) (sliceTensor n k d) ≤
      p ^ (2 * d - s) * (1 - p) ^ s +
        p ^ (2 * d - s) * (1 + p) ^ s * (12 * (d : ℝ) ^ 2 / (k : ℝ)) := by
    linarith [(abs_le.mp hsig).2]
  have hc1 := regime_variance_ratio_le_half hd hn hk_low hk_high
  dsimp only at hc1
  have hk_eq : (k : ℝ) = p * (n : ℝ) := by dsimp only [p]; field_simp [hn_pos.ne']
  have h1p_s_le : (1 + p) ^ s / (1 - p) ^ s ≤ (2 / (1 - p)) ^ d := by
    rw [← div_pow]
    exact (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by linarith) h1p_pos.le) s).trans
      (pow_le_pow_right₀ (by rw [one_le_div h1p_pos]; linarith) hs)
  have hterm2 : p ^ (2 * d - s) * (1 + p) ^ s * (12 * (d : ℝ) ^ 2 / (k : ℝ)) ≤
      p ^ (2 * d - s) * (1 - p) ^ s := by
    have hrew : p ^ (2 * d - s) * (1 + p) ^ s * (12 * (d : ℝ) ^ 2 / (k : ℝ)) =
        (12 * (d : ℝ) ^ 2 / (p * (n : ℝ)) * ((1 + p) ^ s / (1 - p) ^ s)) *
          (p ^ (2 * d - s) * (1 - p) ^ s) := by
      rw [hk_eq]; field_simp [hp_pos.ne', hn_pos.ne', h1p_pos.ne']
    rw [hrew]
    have hfac_le : 12 * (d : ℝ) ^ 2 / (p * (n : ℝ)) * ((1 + p) ^ s / (1 - p) ^ s) ≤ 1 := by
      calc 12 * (d : ℝ) ^ 2 / (p * (n : ℝ)) * ((1 + p) ^ s / (1 - p) ^ s)
          ≤ 12 * (d : ℝ) ^ 2 / (p * (n : ℝ)) * (2 / (1 - p)) ^ d :=
            mul_le_mul_of_nonneg_left h1p_s_le (by positivity)
        _ = 2 * (6 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p) ^ d * (n : ℝ))) := by
            rw [div_pow]; ring
        _ ≤ 2 * (1 / 2) := by linarith
        _ = 1 := by norm_num
    exact mul_le_of_le_one_left
      (mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg h1p_pos.le _)) hfac_le
  have hmin_le : min p (1 - p) ^ (2 * d) ≤ p ^ (2 * d - s) * (1 - p) ^ s := by
    have hpow_split : min p (1 - p) ^ (2 * d) =
        min p (1 - p) ^ (2 * d - s) * min p (1 - p) ^ s := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_split]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (min_le_left _ _) _)
      (pow_le_pow_left₀ (by positivity) (min_le_right _ _) _) (by positivity) (by positivity)
  have hmin_ge : (2 * tensorKappa d) ^ (2 * d) / (n : ℝ) ≤ min p (1 - p) ^ (2 * d) := by
    have hn_exp : ((n : ℝ) ^ (-(1 / (2 * (d : ℝ))))) ^ (2 * d) = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Nat.cast_mul, Nat.cast_ofNat,
        neg_mul, one_div_mul_cancel h2d_pos.ne', Real.rpow_neg_one]
    calc (2 * tensorKappa d) ^ (2 * d) / (n : ℝ)
        = (2 * tensorKappa d * (n : ℝ) ^ (-(1 / (2 * (d : ℝ))))) ^ (2 * d) := by
          conv_rhs => rw [mul_pow, hn_exp, ← div_eq_mul_inv]
      _ ≤ min p (1 - p) ^ (2 * d) := pow_le_pow_left₀ (by positivity) (le_min hp_low h1p_low) _
  have h16_le : 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d ≤ (2 * tensorKappa d) ^ (2 * d) := by
    have h2_le_k : (2 : ℝ) ^ d ≤ tensorKappa d ^ d :=
      pow_le_pow_left₀ (by norm_num) (by linarith) d
    have h16 : 16 * (d : ℝ) ^ 2 ≤ tensorKappa d ^ d := by
      have hkd : tensorKappa d ^ 1 ≤ tensorKappa d ^ d :=
        pow_le_pow_right₀ (by linarith) hd
      have hd2 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith
      rw [pow_one] at hkd; linarith
    calc 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d ≤ tensorKappa d ^ d * tensorKappa d ^ d :=
          mul_le_mul h16 h2_le_k (by positivity) (by positivity)
      _ = tensorKappa d ^ (2 * d) := by rw [← pow_add, show d + d = 2 * d by omega]
      _ ≤ (2 * tensorKappa d) ^ (2 * d) := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hterm3 : 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ) ≤ p ^ (2 * d - s) * (1 - p) ^ s :=
    (div_le_div_of_nonneg_right h16_le hn_pos.le).trans (hmin_ge.trans hmin_le)
  have hgoal_eq : tensorSigma h.2.2.1 s hs (sliceBoolMeasure n k) (sliceTensor n k d) =
      tensorSigma h2d s hs (sliceBoolMeasure n k) (sliceTensor n k d) := rfl
  have hnn : 0 ≤ p ^ (2 * d - s) * (1 - p) ^ s := by positivity
  rw [hgoal_eq]
  linarith

end SlicePolyHelpers

/-! ## Main Regime Berry–Esseen to Lévy Concentration (`e12.50`–`e12.52`) -/

section LevyMainRegime

private lemma boolPoly_tensorSeminorm_one_eq {n d : ℕ} (hd : 1 ≤ d) (a : Finset (Fin n) → ℝ) :
    tensorSeminorm 1 hd (sliceCoeffTensor n d a) = (1 / (d : ℝ)) * boolPolySeminorm n d 1 a := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [boolPoly_tensorSeminorm_eq hd a]
  have hfac : ((d - 1).factorial : ℝ) / (d.factorial : ℝ) = 1 / (d : ℝ) := by
    have : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : d ≠ 0)).symm
    have hfp : ((d - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [this]; field_simp [hd_pos.ne', hfp]
  rw [hfac, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, mul_one]

private lemma boolPoly_levy_main_E1 {n k d : ℕ} (hd : 1 ≤ d)
    (hn : ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ))
    (hk_low : 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ))
    (hk_high : (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))))
    (a : Finset (Fin n) → ℝ) (ha1 : 0 < boolPolySeminorm n d 1 a) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    let h2d := (regime_p_bounds hd hn hk_low hk_high).2.2.1
    let μ := sliceBoolMeasure n k
    let X := sliceTensor n k d
    let θ := sliceCoeffTensor n d a
    let δ₀ := tensorDelta h2d 0 (Nat.zero_le d) μ X
    let δ₁ := tensorDelta h2d 1 hd μ X
    2 * (5 * tensorOsc hd h2d μ X ^ (1 - (1 / 2 : ℝ)) +
      5 * |δ₀| ^ (1 - (1 / 2 : ℝ)) +
      |δ₀ / ((d : ℝ) ^ 2 * δ₁) * ((tensorSeminorm 0 (Nat.zero_le d) θ /
        tensorSeminorm 1 hd θ) ^ 2 - 1)| +
      6 * tensorKappa d / (n : ℝ) ^ (1 - (1 / 2 : ℝ)) +
      4 * ((tensorSeminorm 0 (Nat.zero_le d) θ / tensorSeminorm 1 hd θ) ^ 2 / (n : ℝ))) ≤
    16 * tensorKappa d / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) +
      12 * (d : ℝ) ^ 2 / ((1 - p) * boolPolySeminorm n d 1 a ^ 2) *
        (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ)) := by
  intro p h2d μ X θ δ₀ δ₁
  obtain ⟨hk1, hk_le_n, _, hp_pos, hp_lt_one, _, _⟩ := regime_p_bounds hd hn hk_low hk_high
  obtain ⟨_, hn_20d⟩ := regime_n_ge_four_kappa_sq hd hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hkap_pos : 0 < tensorKappa d := tensorKappa_pos hd
  have hkap_ge := tensorKappa_ge d hd
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd_r
  have hd_le_d3 : (d : ℝ) ≤ (d : ℝ) ^ 3 := by
    have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hθ1_eq : tensorSeminorm 1 hd θ = (1 / (d : ℝ)) * boolPolySeminorm n d 1 a :=
    boolPoly_tensorSeminorm_one_eq hd a
  have hθ0_eq : tensorSeminorm 0 (Nat.zero_le d) θ = boolPolySeminorm n d 0 a := by
    rw [boolPoly_tensorSeminorm_eq (Nat.zero_le d) a, Nat.sub_zero,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), Nat.factorial_zero,
      Nat.cast_one, Real.sqrt_one, one_mul, one_mul]
  have hratio_sq : (tensorSeminorm 0 (Nat.zero_le d) θ / tensorSeminorm 1 hd θ) ^ 2 =
      (d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a / boolPolySeminorm n d 1 a) ^ 2 := by
    rw [hθ0_eq, hθ1_eq]; field_simp [hd_pos.ne', ha1.ne']
  have hδ₁_low : (9 / 10 : ℝ) * p ^ (2 * d - 1) * (1 - p) ≤ δ₁ :=
    slice_tensorDelta_one_ge hd hn hk_low hk_high
  have hδ₁_pos : 0 < δ₁ := lt_of_lt_of_le (by positivity) hδ₁_low
  have hδ₀_bnd : |δ₀| ≤ (7 / 4 : ℝ) * (d : ℝ) ^ 2 * p ^ (2 * d - 1) * (1 - p) / (n : ℝ) :=
    (slice_tensorDelta_zero_nonpos_and_abs_le hd hk_le_n h2d hn_20d).2
  have hosc_bnd : tensorOsc hd h2d μ X ≤ p ^ (2 * d - 1) * (15 * (d : ℝ) ^ 2 / (k : ℝ)) :=
    boolPoly_tensorOsc_le hd hk1 hk_le_n h2d
  have hsqrt_p : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsqrt_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_p_le1 : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr hp_lt_one.le
  have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [hhalf, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hosc_s : 10 * Real.sqrt (tensorOsc hd h2d μ X) ≤
      40 * (d : ℝ) / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) := by
    have h1 : tensorOsc hd h2d μ X ≤ 16 * (d : ℝ) ^ 2 / (p * (n : ℝ)) := by
      have hk_eq : (k : ℝ) = p * (n : ℝ) := by dsimp only [p]; field_simp [hn_pos.ne']
      have hp_le1 : p ^ (2 * d - 1) ≤ 1 := pow_le_one₀ hp_pos.le hp_lt_one.le
      calc tensorOsc hd h2d μ X
          ≤ p ^ (2 * d - 1) * (15 * (d : ℝ) ^ 2 / (k : ℝ)) := hosc_bnd
        _ ≤ 1 * (15 * (d : ℝ) ^ 2 / (p * (n : ℝ))) := by
            rw [hk_eq]
            exact mul_le_mul_of_nonneg_right hp_le1 (by positivity)
        _ ≤ 16 * (d : ℝ) ^ 2 / (p * (n : ℝ)) := by
            have : 0 ≤ (d : ℝ) ^ 2 / (p * (n : ℝ)) := by positivity
            linarith [show 1 * (15 * (d : ℝ) ^ 2 / (p * (n : ℝ))) =
                15 * ((d : ℝ) ^ 2 / (p * (n : ℝ))) by ring,
              show 16 * (d : ℝ) ^ 2 / (p * (n : ℝ)) =
                16 * ((d : ℝ) ^ 2 / (p * (n : ℝ))) by ring]
    have hsq : Real.sqrt (tensorOsc hd h2d μ X) ≤
        4 * (d : ℝ) / (Real.sqrt p * Real.sqrt (n : ℝ)) := by
      calc Real.sqrt (tensorOsc hd h2d μ X)
          ≤ Real.sqrt (16 * (d : ℝ) ^ 2 / (p * (n : ℝ))) := Real.sqrt_le_sqrt h1
        _ = 4 * (d : ℝ) / (Real.sqrt p * Real.sqrt (n : ℝ)) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul hp_pos.le,
              show (16 : ℝ) * (d : ℝ) ^ 2 = (4 * (d : ℝ)) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
    calc 10 * Real.sqrt (tensorOsc hd h2d μ X)
        ≤ 10 * (4 * (d : ℝ) / (Real.sqrt p * Real.sqrt (n : ℝ))) := by linarith
      _ = 40 * (d : ℝ) / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) := by ring
  have hdel0_s : 10 * Real.sqrt |δ₀| ≤ 15 * (d : ℝ) / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) := by
    have h1 : |δ₀| ≤ 2 * (d : ℝ) ^ 2 / (n : ℝ) := by
      have hp_le1 : p ^ (2 * d - 1) ≤ 1 := pow_le_one₀ hp_pos.le hp_lt_one.le
      have h1p_le1 : 1 - p ≤ 1 := by linarith
      have : 0 ≤ (d : ℝ) ^ 2 / (n : ℝ) := by positivity
      calc |δ₀| ≤ (7 / 4 : ℝ) * (d : ℝ) ^ 2 * p ^ (2 * d - 1) * (1 - p) / (n : ℝ) := hδ₀_bnd
        _ ≤ (7 / 4 : ℝ) * (d : ℝ) ^ 2 * 1 * 1 / (n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hp_le1
              (by positivity)) h1p_le1 h1p_pos.le (by positivity)) hn_pos.le
        _ ≤ 2 * (d : ℝ) ^ 2 / (n : ℝ) := by
            linarith [show (7 / 4 : ℝ) * (d : ℝ) ^ 2 * 1 * 1 / (n : ℝ) =
                (7 / 4 : ℝ) * ((d : ℝ) ^ 2 / (n : ℝ)) by ring,
              show 2 * (d : ℝ) ^ 2 / (n : ℝ) = 2 * ((d : ℝ) ^ 2 / (n : ℝ)) by ring]
    have h2 : 10 * Real.sqrt |δ₀| ≤ 15 * (d : ℝ) / Real.sqrt (n : ℝ) := by
      calc 10 * Real.sqrt |δ₀|
          ≤ 10 * Real.sqrt (2 * (d : ℝ) ^ 2 / (n : ℝ)) := by linarith [Real.sqrt_le_sqrt h1]
        _ = (10 * Real.sqrt 2) * (d : ℝ) / Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
              Real.sqrt_sq hd_pos.le]; ring
        _ ≤ 15 * (d : ℝ) / Real.sqrt (n : ℝ) := by
            have hs2 : 10 * Real.sqrt 2 ≤ 15 := by
              rw [show (10 : ℝ) * Real.sqrt 2 = Real.sqrt 200 by
                rw [show (200 : ℝ) = 10 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
                  Real.sqrt_sq (by norm_num)]]
              exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs2 hd_pos.le)
              hsqrt_n.le
    calc 10 * Real.sqrt |δ₀| ≤ 15 * (d : ℝ) / Real.sqrt (n : ℝ) := h2
      _ ≤ 15 * (d : ℝ) / (Real.sqrt p * Real.sqrt (n : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_of_le_one_left hsqrt_n.le hsqrt_p_le1)
      _ = 15 * (d : ℝ) / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) := by ring
  have hratio_del : |δ₀| / ((d : ℝ) ^ 2 * δ₁) ≤ (35 / 18 : ℝ) / (n : ℝ) := by
    have hden_pos : 0 < (d : ℝ) ^ 2 * ((9 / 10 : ℝ) * p ^ (2 * d - 1) * (1 - p)) := by
      positivity
    calc |δ₀| / ((d : ℝ) ^ 2 * δ₁)
        ≤ ((7 / 4 : ℝ) * (d : ℝ) ^ 2 * p ^ (2 * d - 1) * (1 - p) / (n : ℝ)) /
            ((d : ℝ) ^ 2 * ((9 / 10 : ℝ) * p ^ (2 * d - 1) * (1 - p))) :=
          div_le_div₀ (by positivity) hδ₀_bnd hden_pos
            (mul_le_mul_of_nonneg_left hδ₁_low (sq_nonneg _))
      _ = (35 / 18 : ℝ) / (n : ℝ) := by
          have hp_pow_ne : p ^ (2 * d - 1) ≠ 0 := (pow_pos hp_pos _).ne'
          field_simp [hd_pos.ne', hp_pow_ne, h1p_pos.ne', hn_pos.ne']; ring
  have hterm3 :
      2 * |δ₀ / ((d : ℝ) ^ 2 * δ₁) * ((tensorSeminorm 0 (Nat.zero_le d) θ /
        tensorSeminorm 1 hd θ) ^ 2 - 1)| ≤
        (35 / 9 : ℝ) * (d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a ^ 2 /
          (boolPolySeminorm n d 1 a ^ 2 * (n : ℝ))) +
        (35 / 9 : ℝ) / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) := by
    have htri1 : |(tensorSeminorm 0 (Nat.zero_le d) θ / tensorSeminorm 1 hd θ) ^ 2 - 1| ≤
        (tensorSeminorm 0 (Nat.zero_le d) θ / tensorSeminorm 1 hd θ) ^ 2 + 1 :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg _), abs_one])
    have hmul1 : |δ₀ / ((d : ℝ) ^ 2 * δ₁) * ((tensorSeminorm 0 (Nat.zero_le d) θ /
          tensorSeminorm 1 hd θ) ^ 2 - 1)| ≤
        (|δ₀| / ((d : ℝ) ^ 2 * δ₁)) * ((d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a /
          boolPolySeminorm n d 1 a) ^ 2 + 1) := by
      rw [abs_mul, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hd_pos) hδ₁_pos), ← hratio_sq]
      exact mul_le_mul_of_nonneg_left htri1 (by positivity)
    have hmul2 : (|δ₀| / ((d : ℝ) ^ 2 * δ₁)) * ((d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a /
          boolPolySeminorm n d 1 a) ^ 2 + 1) ≤
        ((35 / 18 : ℝ) / (n : ℝ)) * ((d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a /
          boolPolySeminorm n d 1 a) ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right hratio_del (by positivity)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h1n : (1 : ℝ) / (n : ℝ) ≤ 1 / (Real.sqrt p * Real.sqrt (n : ℝ)) := by
      have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        ((mul_le_of_le_one_left hsqrt_n.le hsqrt_p_le1).trans hsqrt_le_n)
    calc 2 * |δ₀ / ((d : ℝ) ^ 2 * δ₁) * ((tensorSeminorm 0 (Nat.zero_le d) θ /
            tensorSeminorm 1 hd θ) ^ 2 - 1)|
        ≤ 2 * (((35 / 18 : ℝ) / (n : ℝ)) * ((d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a /
            boolPolySeminorm n d 1 a) ^ 2 + 1)) := by linarith [hmul1.trans hmul2]
      _ = (35 / 9 : ℝ) * (d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a ^ 2 /
            (boolPolySeminorm n d 1 a ^ 2 * (n : ℝ))) + (35 / 9 : ℝ) * (1 / (n : ℝ)) := by
          rw [div_pow]; ring
      _ ≤ (35 / 9 : ℝ) * (d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a ^ 2 /
            (boolPolySeminorm n d 1 a ^ 2 * (n : ℝ))) +
          (35 / 9 : ℝ) / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) := by
          have : (35 / 9 : ℝ) * (1 / (n : ℝ)) ≤
              (35 / 9 : ℝ) / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) := by
            rw [show (35 / 9 : ℝ) / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) =
                (35 / 9 : ℝ) * (1 / (Real.sqrt p * Real.sqrt (n : ℝ))) by ring]
            exact mul_le_mul_of_nonneg_left h1n (by norm_num)
          linarith
  have hterm4 : 2 * (6 * tensorKappa d / Real.sqrt (n : ℝ)) ≤
      12 * tensorKappa d / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) := by
    calc 2 * (6 * tensorKappa d / Real.sqrt (n : ℝ))
        = 12 * tensorKappa d / Real.sqrt (n : ℝ) := by ring
      _ ≤ 12 * tensorKappa d / (Real.sqrt p * Real.sqrt (n : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_of_le_one_left hsqrt_n.le hsqrt_p_le1)
      _ = 12 * tensorKappa d / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) := by ring
  have hterm5 : 2 * (4 * ((tensorSeminorm 0 (Nat.zero_le d) θ /
        tensorSeminorm 1 hd θ) ^ 2 / (n : ℝ))) =
      8 * (d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a ^ 2 /
        (boolPolySeminorm n d 1 a ^ 2 * (n : ℝ))) := by
    rw [hratio_sq, div_pow]; ring
  have hsum_a : (40 * (d : ℝ) + 15 * (d : ℝ) + (35 / 9 : ℝ) + 12 * tensorKappa d) *
        (1 / (Real.sqrt p * Real.sqrt (n : ℝ))) ≤
      16 * tensorKappa d / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) := by
    rw [show 16 * tensorKappa d / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) =
        (16 * tensorKappa d) * (1 / (Real.sqrt p * Real.sqrt (n : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hsum_b : ((35 / 9 : ℝ) + 8) * ((d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a ^ 2 /
        (boolPolySeminorm n d 1 a ^ 2 * (n : ℝ)))) ≤
      12 * (d : ℝ) ^ 2 / ((1 - p) * boolPolySeminorm n d 1 a ^ 2) *
        (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ)) := by
    have h12_le : (35 / 9 : ℝ) + 8 ≤ 12 / (1 - p) := by
      rw [le_div_iff₀ h1p_pos]; linarith
    calc ((35 / 9 : ℝ) + 8) * ((d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a ^ 2 /
            (boolPolySeminorm n d 1 a ^ 2 * (n : ℝ))))
        ≤ (12 / (1 - p)) * ((d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a ^ 2 /
            (boolPolySeminorm n d 1 a ^ 2 * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right h12_le (by positivity)
      _ = 12 * (d : ℝ) ^ 2 / ((1 - p) * boolPolySeminorm n d 1 a ^ 2) *
            (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ)) := by
          field_simp [h1p_pos.ne', ha1.ne', hn_pos.ne']
  linarith [
    show 40 * (d : ℝ) / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) +
        15 * (d : ℝ) / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) +
        (35 / 9 : ℝ) / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) +
        12 * tensorKappa d / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) =
      (40 * (d : ℝ) + 15 * (d : ℝ) + (35 / 9 : ℝ) + 12 * tensorKappa d) *
        (1 / (Real.sqrt p * Real.sqrt (n : ℝ))) by ring,
    show (35 / 9 : ℝ) * (d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a ^ 2 /
          (boolPolySeminorm n d 1 a ^ 2 * (n : ℝ))) +
        8 * (d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a ^ 2 /
          (boolPolySeminorm n d 1 a ^ 2 * (n : ℝ))) =
      ((35 / 9 : ℝ) + 8) * ((d : ℝ) ^ 2 * (boolPolySeminorm n d 0 a ^ 2 /
        (boolPolySeminorm n d 1 a ^ 2 * (n : ℝ)))) by ring]

private lemma boolPoly_levy_main_E2 {n k d : ℕ} (hd : 1 ≤ d)
    (hn : ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ))
    (hk_low : 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ))
    (hk_high : (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))))
    (a : Finset (Fin n) → ℝ) (ha1 : 0 < boolPolySeminorm n d 1 a) :
    2 * ((2 : ℝ) ^ 36 *
        ((∫ ω, |sliceTensor n k d (canonIdx₀ (regime_p_bounds hd hn hk_low hk_high).2.2.1) ω| ^ 3
            ∂(sliceBoolMeasure n k)) /
          tensorDelta (regime_p_bounds hd hn hk_low hk_high).2.2.1 1 hd
            (sliceBoolMeasure n k) (sliceTensor n k d) ^ (3 / 2 : ℝ)) *
      ((∑ j : Fin n,
        |∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j),
          sliceCoeffTensor n d a i| ^ 3) /
        tensorSeminorm 1 hd (sliceCoeffTensor n d a) ^ 3)) ≤
    2 ^ 39 * ((k : ℝ) / (n : ℝ)) ^ (3 / 2 : ℝ) /
        (((k : ℝ) / (n : ℝ)) ^ (3 * d) * (1 - (k : ℝ) / (n : ℝ)) ^ (3 / 2 : ℝ) *
          boolPolySeminorm n d 1 a ^ 3) *
      (∑ j : Fin n, |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·),
        a F| ^ 3) := by
  let p : ℝ := (k : ℝ) / (n : ℝ)
  let h2d := (regime_p_bounds hd hn hk_low hk_high).2.2.1
  let μ := sliceBoolMeasure n k
  let X := sliceTensor n k d
  let θ := sliceCoeffTensor n d a
  let δ₁ := tensorDelta h2d 1 hd μ X
  change 2 * ((2 : ℝ) ^ 36 * ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂μ) / δ₁ ^ (3 / 2 : ℝ)) *
      ((∑ j : Fin n,
        |∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i| ^ 3) /
        tensorSeminorm 1 hd θ ^ 3)) ≤
    2 ^ 39 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) *
        boolPolySeminorm n d 1 a ^ 3) *
      (∑ j : Fin n, |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·),
        a F| ^ 3)
  obtain ⟨_, hk_le_n, _, hp_pos, hp_lt_one, _, _⟩ := regime_p_bounds hd hn hk_low hk_high
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_sliceBoolMeasure hk_le_n
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hδ₁_low : (9 / 10 : ℝ) * p ^ (2 * d - 1) * (1 - p) ≤ δ₁ :=
    slice_tensorDelta_one_ge hd hn hk_low hk_high
  have hθ1_eq : tensorSeminorm 1 hd θ = (1 / (d : ℝ)) * boolPolySeminorm n d 1 a :=
    boolPoly_tensorSeminorm_one_eq hd a
  have hint3_le : ∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂μ ≤ 1 := by
    calc ∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂μ
        ≤ ∫ _ω, (1 : ℝ) ∂μ := by
          refine integral_mono Integrable.of_finite (integrable_const 1) fun ω ↦ ?_
          exact pow_le_one₀ (abs_nonneg _) (abs_sliceTensor_le_one hk_le_n _ ω)
      _ = 1 := by simp
  have hδ₁_32_low : (1 / 4 : ℝ) * (p ^ (3 * d) / p ^ (3 / 2 : ℝ) * (1 - p) ^ (3 / 2 : ℝ)) ≤
      δ₁ ^ (3 / 2 : ℝ) := by
    have h910 : (1 / 4 : ℝ) ≤ (9 / 10 : ℝ) ^ (3 / 2 : ℝ) := by
      have hsq : (9 / 10 : ℝ) ^ 2 ≤ (9 / 10 : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      linarith [show (9 / 10 : ℝ) ^ 2 = 81 / 100 by norm_num]
    have hp_exp : (p ^ (2 * d - 1)) ^ (3 / 2 : ℝ) = p ^ (3 * d) / p ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
        eq_div_iff (Real.rpow_pos_of_pos hp_pos _).ne', ← Real.rpow_add hp_pos,
        ← Real.rpow_natCast]
      congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hr := Real.rpow_le_rpow (by positivity) hδ₁_low (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [Real.mul_rpow (by positivity) h1p_pos.le, Real.mul_rpow (by norm_num) (by positivity),
      hp_exp] at hr
    have hpos : 0 ≤ p ^ (3 * d) / p ^ (3 / 2 : ℝ) * (1 - p) ^ (3 / 2 : ℝ) := by positivity
    calc (1 / 4 : ℝ) * (p ^ (3 * d) / p ^ (3 / 2 : ℝ) * (1 - p) ^ (3 / 2 : ℝ))
        ≤ (9 / 10 : ℝ) ^ (3 / 2 : ℝ) *
            (p ^ (3 * d) / p ^ (3 / 2 : ℝ) * (1 - p) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h910 hpos
      _ ≤ δ₁ ^ (3 / 2 : ℝ) := by linarith
  have hsum3_eq :
      (∑ j : Fin n,
        |∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i| ^ 3) /
        tensorSeminorm 1 hd θ ^ 3 =
      (∑ j : Fin n, |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·),
        a F| ^ 3) / boolPolySeminorm n d 1 a ^ 3 := by
    have hnum : (∑ j : Fin n,
        |∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j), θ i| ^ 3) =
        (1 / (d : ℝ)) ^ 3 * ∑ j : Fin n,
          |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·), a F| ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_sliceCoeffTensor_first_coord_eq hd a j, abs_mul,
        abs_of_pos (div_pos one_pos hd_pos), mul_pow]
    rw [hnum, hθ1_eq, mul_pow]
    have hd3_ne : ((1 / (d : ℝ)) ^ 3) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hd3_ne]
  rw [hsum3_eq]
  have hfrac : (∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂μ) / δ₁ ^ (3 / 2 : ℝ) ≤
      4 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ)) := by
    have hden_pos : 0 < (1 / 4 : ℝ) * (p ^ (3 * d) / p ^ (3 / 2 : ℝ) *
        (1 - p) ^ (3 / 2 : ℝ)) := by positivity
    calc (∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂μ) / δ₁ ^ (3 / 2 : ℝ)
        ≤ 1 / ((1 / 4 : ℝ) * (p ^ (3 * d) / p ^ (3 / 2 : ℝ) * (1 - p) ^ (3 / 2 : ℝ))) :=
          div_le_div₀ (by norm_num) hint3_le hden_pos hδ₁_32_low
      _ = 4 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ)) := by
          have hp32 : p ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
          have hp3d : p ^ (3 * d) ≠ 0 := (pow_pos hp_pos _).ne'
          have h1p32 : (1 - p) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1p_pos _).ne'
          field_simp [hp32, hp3d, h1p32]
  have hsum_nn : 0 ≤ (∑ j : Fin n,
      |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·), a F| ^ 3) /
      boolPolySeminorm n d 1 a ^ 3 :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 3) (by positivity)
  calc 2 * ((2 : ℝ) ^ 36 * ((∫ ω, |X (canonIdx₀ h2d) ω| ^ 3 ∂μ) / δ₁ ^ (3 / 2 : ℝ)) *
          ((∑ j : Fin n,
            |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·), a F| ^ 3) /
            boolPolySeminorm n d 1 a ^ 3))
      ≤ 2 * ((2 : ℝ) ^ 36 * (4 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ))) *
          ((∑ j : Fin n,
            |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·), a F| ^ 3) /
            boolPolySeminorm n d 1 a ^ 3)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfrac (by positivity)) hsum_nn)
          (by norm_num)
    _ = 2 ^ 39 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) *
          boolPolySeminorm n d 1 a ^ 3) *
        (∑ j : Fin n, |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·),
          a F| ^ 3) := by ring

private lemma boolPoly_levy_main_E3 {n k d : ℕ} (hd : 1 ≤ d)
    (hn : ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ))
    (hk_low : 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ))
    (hk_high : (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))))
    (a : Finset (Fin n) → ℝ) (ha1 : 0 < boolPolySeminorm n d 1 a) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    let h2d := (regime_p_bounds hd hn hk_low hk_high).2.2.1
    let μ := sliceBoolMeasure n k
    let X := sliceTensor n k d
    let θ := sliceCoeffTensor n d a
    let δ₁ := tensorDelta h2d 1 hd μ X
    2 * (3 * tensorKappa d * (1 / ((d : ℝ) * Real.sqrt δ₁)) *
      ∑ s ∈ Finset.Icc 2 d,
        if hsd : s ≤ d then
          (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
            Real.sqrt (tensorSigma h2d s hsd μ X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
            (tensorSeminorm s hsd θ / tensorSeminorm 1 hd θ)
        else 0) ≤
    16 * tensorKappa d * p ^ (1 / 2 : ℝ) / (p ^ d * (1 - p) ^ (1 / 2 : ℝ) *
        boolPolySeminorm n d 1 a) *
      ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
        boolPolySeminorm n d s a := by
  intro p h2d μ X θ δ₁
  obtain ⟨_, _, _, hp_pos, hp_lt_one, _, _⟩ := regime_p_bounds hd hn hk_low hk_high
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hkap_pos : 0 < tensorKappa d := tensorKappa_pos hd
  have hδ₁_low : (9 / 10 : ℝ) * p ^ (2 * d - 1) * (1 - p) ≤ δ₁ :=
    slice_tensorDelta_one_ge hd hn hk_low hk_high
  have hδ₁_pos : 0 < δ₁ := lt_of_lt_of_le (by positivity) hδ₁_low
  have hθ1_eq : tensorSeminorm 1 hd θ = (1 / (d : ℝ)) * boolPolySeminorm n d 1 a :=
    boolPoly_tensorSeminorm_one_eq hd a
  have hsum_le :
      (∑ s ∈ Finset.Icc 2 d,
        if hsd : s ≤ d then
          (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
            Real.sqrt (tensorSigma h2d s hsd μ X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
            (tensorSeminorm s hsd θ / tensorSeminorm 1 hd θ)
        else 0) ≤
      2 * (d : ℝ) / boolPolySeminorm n d 1 a *
        ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
          boolPolySeminorm n d s a := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs_mem := Finset.mem_Icc.mp hs
    have hsd : s ≤ d := hs_mem.2
    simp only [hsd, ↓reduceDIte]
    have hsig_le := sigma_add_err_le_four_mul hd hs_mem.1 hsd hn hk_low hk_high
    have hsqrt_sig :
        Real.sqrt (tensorSigma h2d s hsd μ X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) ≤
          2 * Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) := by
      calc Real.sqrt (tensorSigma h2d s hsd μ X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ))
          ≤ Real.sqrt (4 * (p ^ (2 * d - s) * (1 - p) ^ s)) := Real.sqrt_le_sqrt hsig_le
        _ = 2 * Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hbin_cancel :
        (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
          (tensorSeminorm s hsd θ / tensorSeminorm 1 hd θ) =
        (d : ℝ) / boolPolySeminorm n d 1 a * boolPolySeminorm n d s a := by
      rw [boolPoly_tensorSeminorm_eq hsd a, hθ1_eq]
      have hbin : (Nat.choose d s : ℝ) * (s.factorial : ℝ) * ((d - s).factorial : ℝ) =
          (d.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsd
      have hfac0 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hsq : Real.sqrt (s.factorial : ℝ) * Real.sqrt (s.factorial : ℝ) = (s.factorial : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      calc (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
            (((d - s).factorial : ℝ) / (d.factorial : ℝ) * Real.sqrt (s.factorial : ℝ) *
              boolPolySeminorm n d s a / ((1 / (d : ℝ)) * boolPolySeminorm n d 1 a))
          = ((Nat.choose d s : ℝ) * (Real.sqrt (s.factorial : ℝ) * Real.sqrt (s.factorial : ℝ)) *
              ((d - s).factorial : ℝ) / (d.factorial : ℝ)) *
            ((d : ℝ) / boolPolySeminorm n d 1 a * boolPolySeminorm n d s a) := by
            field_simp [hfac0, hd_pos.ne', ha1.ne']
        _ = (d : ℝ) / boolPolySeminorm n d 1 a * boolPolySeminorm n d s a := by
            rw [hsq, hbin, div_self hfac0, one_mul]
    calc (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
            Real.sqrt (tensorSigma h2d s hsd μ X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
            (tensorSeminorm s hsd θ / tensorSeminorm 1 hd θ)
        = ((Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
            (tensorSeminorm s hsd θ / tensorSeminorm 1 hd θ)) *
          Real.sqrt (tensorSigma h2d s hsd μ X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) := by
          ring
      _ = ((d : ℝ) / boolPolySeminorm n d 1 a * boolPolySeminorm n d s a) *
          Real.sqrt (tensorSigma h2d s hsd μ X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) := by
          rw [hbin_cancel]
      _ ≤ ((d : ℝ) / boolPolySeminorm n d 1 a * boolPolySeminorm n d s a) *
          (2 * Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s)) :=
          mul_le_mul_of_nonneg_left hsqrt_sig
            (mul_nonneg (div_nonneg hd_pos.le ha1.le) (boolPolySeminorm_nonneg n d s a))
      _ = 2 * (d : ℝ) / boolPolySeminorm n d 1 a *
          (Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) * boolPolySeminorm n d s a) := by ring
  have hsqrt_δ₁ : (3 / 4 : ℝ) * (p ^ d * (1 - p) ^ (1 / 2 : ℝ) / p ^ (1 / 2 : ℝ)) ≤
      Real.sqrt δ₁ := by
    have h910_sq : (3 / 4 : ℝ) ≤ Real.sqrt (9 / 10 : ℝ) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hp_sqrt : Real.sqrt (p ^ (2 * d - 1) * (1 - p)) =
        p ^ d * (1 - p) ^ (1 / 2 : ℝ) / p ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (pow_nonneg hp_pos.le _), Real.sqrt_eq_rpow (1 - p)]
      have hp_eq : Real.sqrt (p ^ (2 * d - 1)) = p ^ d / p ^ (1 / 2 : ℝ) := by
        rw [eq_div_iff (Real.rpow_pos_of_pos hp_pos _).ne', ← Real.sqrt_eq_rpow,
          ← Real.sqrt_mul (pow_nonneg hp_pos.le _),
          show p ^ (2 * d - 1) * p = (p ^ d) ^ 2 by
            rw [← pow_succ, show 2 * d - 1 + 1 = 2 * d by omega, show 2 * d = d * 2 by omega,
              pow_mul],
          Real.sqrt_sq (pow_nonneg hp_pos.le d)]
      rw [hp_eq]; ring
    calc (3 / 4 : ℝ) * (p ^ d * (1 - p) ^ (1 / 2 : ℝ) / p ^ (1 / 2 : ℝ))
        ≤ Real.sqrt (9 / 10 : ℝ) * Real.sqrt (p ^ (2 * d - 1) * (1 - p)) := by
          rw [hp_sqrt]; exact mul_le_mul_of_nonneg_right h910_sq (by positivity)
      _ = Real.sqrt ((9 / 10 : ℝ) * p ^ (2 * d - 1) * (1 - p)) := by
          rw [← Real.sqrt_mul (by norm_num), mul_assoc]
      _ ≤ Real.sqrt δ₁ := Real.sqrt_le_sqrt hδ₁_low
  have hcoeff :
      2 * (3 * tensorKappa d * (1 / ((d : ℝ) * Real.sqrt δ₁))) *
        (2 * (d : ℝ) / boolPolySeminorm n d 1 a) ≤
      16 * tensorKappa d * p ^ (1 / 2 : ℝ) /
        (p ^ d * (1 - p) ^ (1 / 2 : ℝ) * boolPolySeminorm n d 1 a) := by
    have hden_pos : 0 < (3 / 4 : ℝ) * (p ^ d * (1 - p) ^ (1 / 2 : ℝ) / p ^ (1 / 2 : ℝ)) := by
      positivity
    have hinv : 1 / Real.sqrt δ₁ ≤
        (4 / 3 : ℝ) * p ^ (1 / 2 : ℝ) / (p ^ d * (1 - p) ^ (1 / 2 : ℝ)) := by
      calc 1 / Real.sqrt δ₁
          ≤ 1 / ((3 / 4 : ℝ) * (p ^ d * (1 - p) ^ (1 / 2 : ℝ) / p ^ (1 / 2 : ℝ))) :=
            div_le_div_of_nonneg_left (by norm_num) hden_pos hsqrt_δ₁
        _ = (4 / 3 : ℝ) * p ^ (1 / 2 : ℝ) / (p ^ d * (1 - p) ^ (1 / 2 : ℝ)) := by
            have hp12 : p ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
            have hpd : p ^ d ≠ 0 := (pow_pos hp_pos _).ne'
            have h1p12 : (1 - p) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1p_pos _).ne'
            field_simp [hp12, hpd, h1p12]
    calc 2 * (3 * tensorKappa d * (1 / ((d : ℝ) * Real.sqrt δ₁))) *
          (2 * (d : ℝ) / boolPolySeminorm n d 1 a)
        = (12 * tensorKappa d / boolPolySeminorm n d 1 a) * (1 / Real.sqrt δ₁) := by
          field_simp [hd_pos.ne', ha1.ne', (Real.sqrt_pos.mpr hδ₁_pos).ne']; ring
      _ ≤ (12 * tensorKappa d / boolPolySeminorm n d 1 a) *
            ((4 / 3 : ℝ) * p ^ (1 / 2 : ℝ) / (p ^ d * (1 - p) ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 16 * tensorKappa d * p ^ (1 / 2 : ℝ) /
            (p ^ d * (1 - p) ^ (1 / 2 : ℝ) * boolPolySeminorm n d 1 a) := by ring
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
      boolPolySeminorm n d s a :=
    Finset.sum_nonneg fun s _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (boolPolySeminorm_nonneg n d s a)
  calc 2 * (3 * tensorKappa d * (1 / ((d : ℝ) * Real.sqrt δ₁)) *
          ∑ s ∈ Finset.Icc 2 d,
            if hsd : s ≤ d then
              (Nat.choose d s : ℝ) * Real.sqrt (s.factorial : ℝ) *
                Real.sqrt (tensorSigma h2d s hsd μ X + 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (n : ℝ)) *
                (tensorSeminorm s hsd θ / tensorSeminorm 1 hd θ)
            else 0)
      ≤ 2 * (3 * tensorKappa d * (1 / ((d : ℝ) * Real.sqrt δ₁))) *
          (2 * (d : ℝ) / boolPolySeminorm n d 1 a *
            ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
              boolPolySeminorm n d s a) := by
        rw [mul_assoc (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by norm_num)
    _ = (2 * (3 * tensorKappa d * (1 / ((d : ℝ) * Real.sqrt δ₁))) *
          (2 * (d : ℝ) / boolPolySeminorm n d 1 a)) *
        ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
          boolPolySeminorm n d s a := by ring
    _ ≤ 16 * tensorKappa d * p ^ (1 / 2 : ℝ) / (p ^ d * (1 - p) ^ (1 / 2 : ℝ) *
          boolPolySeminorm n d 1 a) *
        ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
          boolPolySeminorm n d s a :=
        mul_le_mul_of_nonneg_right hcoeff hsum_nn

/-- Main-regime Lévy concentration bound (`\label{e3.17}`) when `(κ / n)^(1 / 2) ≤ δ₁`,
`0 < ‖a‖₁`, and `0 < σ`. -/
theorem boolPoly_levy_main_regime {n k d : ℕ} (hd : 1 ≤ d)
    (hn : ((4 * tensorKappa d) ^ (2 * d) : ℝ) ≤ (n : ℝ))
    (hk_low : 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) ≤ (k : ℝ))
    (hk_high : (k : ℝ) ≤ (n : ℝ) - 2 * tensorKappa d * (n : ℝ) ^ (1 - 1 / (2 * (d : ℝ))))
    (a : Finset (Fin n) → ℝ) (ha1 : 0 < boolPolySeminorm n d 1 a)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hσ_pos : 0 < Real.sqrt
      (variance (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ)) (sliceBoolMeasure n k)))
    (hkap_del : (tensorKappa d / (n : ℝ)) ^ (1 / 2 : ℝ) ≤
      tensorDelta (regime_p_bounds hd hn hk_low hk_high).2.2.1 1 hd
        (sliceBoolMeasure n k) (sliceTensor n k d)) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    let σ : ℝ := Real.sqrt
      (variance (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ)) (sliceBoolMeasure n k))
    levyConcentrationIcc
        ((sliceBoolMeasure n k).map (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ))) ε ≤
      ε / (Real.sqrt (2 * Real.pi) * σ) +
      16 * tensorKappa d / Real.sqrt p * (1 / Real.sqrt (n : ℝ)) +
      12 * (d : ℝ) ^ 2 / ((1 - p) * boolPolySeminorm n d 1 a ^ 2) *
        (boolPolySeminorm n d 0 a ^ 2 / (n : ℝ)) +
      2 ^ 39 * p ^ (3 / 2 : ℝ) / (p ^ (3 * d) * (1 - p) ^ (3 / 2 : ℝ) *
          boolPolySeminorm n d 1 a ^ 3) *
        (∑ j : Fin n, |∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (j ∈ ·),
          a F| ^ 3) +
      16 * tensorKappa d * p ^ (1 / 2 : ℝ) / (p ^ d * (1 - p) ^ (1 / 2 : ℝ) *
          boolPolySeminorm n d 1 a) *
        ∑ s ∈ Finset.Icc 2 d, Real.sqrt (p ^ (2 * d - s) * (1 - p) ^ s) *
          boolPolySeminorm n d s a := by
  intro p σ
  obtain ⟨_, hk_le_n, _, hp_pos, hp_lt_one, _, _⟩ := regime_p_bounds hd hn hk_low hk_high
  let h2d := (regime_p_bounds hd hn hk_low hk_high).2.2.1
  have hprob : IsProbabilityMeasure (sliceBoolMeasure n k) :=
    isProbabilityMeasure_sliceBoolMeasure hk_le_n
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let μ := sliceBoolMeasure n k
  let X := sliceTensor n k d
  let θ := sliceCoeffTensor n d a
  let m0 : ℝ := ∫ ζ, boolPolyEval d a (boolToZeroOne ζ) ∂μ
  have hinner_eq : (fun ξ ↦ tensorInner θ (fun i ↦ X i ξ)) =
      fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ) - m0 := by
    funext ξ; exact tensorInner_sliceCoeffTensor_sliceTensor hk_le_n a ξ
  have hvar_eq : variance (fun ξ ↦ tensorInner θ (fun i ↦ X i ξ)) μ = σ ^ 2 := by
    rw [hinner_eq, show (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ) - m0) =
        fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ) + (-m0) by rfl,
      variance_add_const Measurable.of_discrete.aestronglyMeasurable _,
      Real.sq_sqrt (variance_nonneg _ _)]
  have hlevy_eq : levyConcentrationIcc (μ.map (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ))) ε =
      levyConcentrationIcc (μ.map (fun ξ ↦ tensorInner θ (fun i ↦ X i ξ))) ε := by
    have hmap_eq : μ.map (fun ξ ↦ tensorInner θ (fun i ↦ X i ξ)) =
        (μ.map (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ))).map (fun x : ℝ ↦ x + (-m0)) := by
      rw [hinner_eq, show (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ) - m0) =
          (fun x : ℝ ↦ x + (-m0)) ∘ (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ)) by rfl]
      exact (Measure.map_map (μ := μ) (measurable_add_const (-m0)) Measurable.of_discrete).symm
    rw [hmap_eq]
    exact (levyConcentrationIcc_map_add_const _ (-m0) ε).symm
  have hθ1_pos : 0 < tensorSeminorm 1 hd θ := by
    rw [boolPoly_tensorSeminorm_one_eq hd a]; positivity
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hnondeg : max (max (tensorOsc hd h2d μ X ^ (1 / 2 : ℝ)) (tensorB μ X ^ (1 / 2 : ℝ)))
      ((tensorKappa d / (n : ℝ)) ^ (1 / 2 : ℝ)) ≤ tensorDelta h2d 1 hd μ X := by
    refine max_le (max_le ?_ ?_) hkap_del
    · rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨(slice_tensorDelta_one_ge hd hn hk_low hk_high).trans'
        (by positivity), slice_tensorOsc_le_delta_one_sq hd hn hk_low hk_high⟩
    · rw [boolPoly_tensorB_eq_zero hk_le_n, Real.zero_rpow (by norm_num)]
      exact (slice_tensorDelta_one_ge hd hn hk_low hk_high).trans' (by positivity)
  have hBE := main_berry_esseen_of_seminorm_pos hd h2d (isTensorA1_sliceTensor hk_le_n)
    isTensorA2_sliceTensor (isTensorA3_sliceCoeffTensor n d a) hθ1_pos
    (α := 1 / 2) ⟨by norm_num, by norm_num⟩ hnondeg
  have hmap_prob : IsProbabilityMeasure (μ.map (fun ξ ↦ tensorInner θ (fun i ↦ X i ξ))) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr hprob
  have hlevy_kol := levyConcentrationIcc_le_gaussianReal_add_two_mul_kolmogorovSmirnovDist
    (μ.map (fun ξ ↦ tensorInner θ (fun i ↦ X i ξ))) 0 hσ_pos hε
  have hgauss_eq : gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ =
      gaussianReal 0 ⟨variance (fun ξ ↦ tensorInner θ (fun i ↦ X i ξ)) μ,
        variance_nonneg _ _⟩ := by
    congr 1; exact Subtype.ext hvar_eq.symm
  rw [hgauss_eq, ← hlevy_eq] at hlevy_kol
  have h2E1 := boolPoly_levy_main_E1 hd hn hk_low hk_high a ha1
  have h2E2 := boolPoly_levy_main_E2 hd hn hk_low hk_high a ha1
  have h2E3 := boolPoly_levy_main_E3 hd hn hk_low hk_high a ha1
  dsimp only at hBE h2E1 h2E2 h2E3
  linarith [hlevy_kol, hBE, h2E1, h2E2, h2E3]

end LevyMainRegime


/-! ## Remark `r3.3`: Comparison with I.I.D. Bernoulli Variance -/

section RemarkR33

/-- Single-coordinate Bernoulli(`p`) probability measure on `Bool` (`true` with probability `p`,
`false` with probability `1 - p`). -/
@[expose] noncomputable def bernoulliBoolMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure Bool :=
  bernoulliMeasure true false ⟨p, hp0, hp1⟩

theorem bernoulliBoolMeasure_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliBoolMeasure p hp0 hp1 = bernoulliMeasure true false ⟨p, hp0, hp1⟩ :=
  rfl

/-- Product i.i.d. Bernoulli(`p`) probability measure on `Fin n → Bool`. -/
@[expose] noncomputable def iidBernoulliMeasure (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ bernoulliBoolMeasure p hp0 hp1

theorem iidBernoulliMeasure_def (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    iidBernoulliMeasure n p hp0 hp1 =
      Measure.pi fun _ : Fin n ↦ bernoulliBoolMeasure p hp0 hp1 := rfl

theorem isProbabilityMeasure_bernoulliBoolMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p hp0 hp1) := by
  rw [bernoulliBoolMeasure_def]
  infer_instance

theorem isProbabilityMeasure_iidBernoulliMeasure (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (iidBernoulliMeasure n p hp0 hp1) := by
  have : ∀ _ : Fin n, IsProbabilityMeasure (bernoulliBoolMeasure p hp0 hp1) :=
    fun _ ↦ isProbabilityMeasure_bernoulliBoolMeasure p hp0 hp1
  rw [iidBernoulliMeasure_def]
  infer_instance

private lemma integral_bernoulliBoolMeasure_bool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ x : Bool, (if x then (1 : ℝ) else 0) ∂(bernoulliBoolMeasure p hp0 hp1) = p := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure p hp0 hp1) :=
    isProbabilityMeasure_bernoulliBoolMeasure p hp0 hp1
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero,
    bernoulliBoolMeasure_def]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem ⟨p, hp0, hp1⟩
    (MeasurableSet.singleton true) rfl (by decide)

private lemma integral_iidBernoulliMeasure_prod_finset {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Finset (Fin n)) :
    ∫ b : Fin n → Bool, (∏ j ∈ A, boolToZeroOne b j) ∂(iidBernoulliMeasure n p hp0 hp1) =
      p ^ A.card := by
  have : ∀ _ : Fin n, IsProbabilityMeasure (bernoulliBoolMeasure p hp0 hp1) :=
    fun _ ↦ isProbabilityMeasure_bernoulliBoolMeasure p hp0 hp1
  have hprod : (fun b : Fin n → Bool ↦ ∏ j ∈ A, boolToZeroOne b j) =
      fun b ↦ ∏ j : Fin n, (fun j x ↦ if j ∈ A then (if x then (1 : ℝ) else 0) else 1) j (b j) := by
    funext b
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [boolToZeroOne_def]
  rw [hprod, iidBernoulliMeasure_def,
    integral_fintype_prod_eq_prod
      (f := fun (j : Fin n) (x : Bool) ↦ if j ∈ A then (if x then (1 : ℝ) else 0) else 1)]
  have hterm : ∀ j : Fin n,
      (∫ x : Bool, (if j ∈ A then (if x then (1 : ℝ) else 0) else 1)
        ∂(bernoulliBoolMeasure p hp0 hp1)) = if j ∈ A then p else 1 := fun j ↦ by
    have : IsProbabilityMeasure (bernoulliBoolMeasure p hp0 hp1) :=
      isProbabilityMeasure_bernoulliBoolMeasure p hp0 hp1
    by_cases hj : j ∈ A
    · simp only [hj, ↓reduceIte]
      exact integral_bernoulliBoolMeasure_bool p hp0 hp1
    · simp only [hj, ↓reduceIte, integral_const, probReal_univ, one_smul]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Exact variance of a homogeneous multilinear boolean polynomial under i.i.d. Bernoulli(`p`)
inputs (Proposition `p1.2` applied in Remark `r3.3`). -/
theorem boolPoly_iidBernoulli_variance_eq {n d : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a : Finset (Fin n) → ℝ) :
    variance (fun b ↦ boolPolyEval d a (boolToZeroOne b)) (iidBernoulliMeasure n p hp0 hp1) =
      ∑ s ∈ Finset.Icc 1 d, p ^ (2 * d - s) * (1 - p) ^ s * boolPolySeminorm n d s a ^ 2 := by
  have : IsProbabilityMeasure (iidBernoulliMeasure n p hp0 hp1) :=
    isProbabilityMeasure_iidBernoulliMeasure n p hp0 hp1
  let μ := iidBernoulliMeasure n p hp0 hp1
  let X : (Fin d → Fin n) → (Fin n → Bool) → ℝ := fun i b ↦
    if Function.Injective i then (∏ r : Fin d, boolToZeroOne b (i r)) - p ^ d else 0
  let θ := sliceCoeffTensor n d a
  let c₀ : ℝ := p ^ d * ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d, a F
  have hinner : (fun b ↦ boolPolyEval d a (boolToZeroOne b)) =
      fun b ↦ (∑ i : Fin d → Fin n, θ i * X i b) + c₀ := by
    funext b
    have hprod_img : ∀ i : Fin d → Fin n, Function.Injective i →
        (∏ r : Fin d, boolToZeroOne b (i r)) =
          ∏ x ∈ Finset.univ.image i, boolToZeroOne b x := fun i hi ↦
      (Finset.prod_image (fun _ _ _ _ h ↦ hi h)).symm
    have hsum_eq : (∑ i : Fin d → Fin n, θ i * X i b) =
        boolPolyEval d a (boolToZeroOne b) - c₀ := by
      have h1 : (∑ i : Fin d → Fin n, θ i * X i b) =
          ∑ i ∈ injTupleSet n d,
            (a (Finset.univ.image i) / (d.factorial : ℝ)) *
              ((∏ x ∈ Finset.univ.image i, boolToZeroOne b x) - p ^ d) := by
        rw [← Finset.sum_subset (Finset.subset_univ (injTupleSet n d)) fun i _ hni ↦ by
          have hnot : ¬Function.Injective i := fun hi ↦ hni (mem_injTupleSet.mpr hi)
          simp only [X, hnot, ↓reduceIte, mul_zero]]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hinj := mem_injTupleSet.mp hi
        simp only [θ, sliceCoeffTensor_apply, X, hinj, ↓reduceIte, hprod_img i hinj]
      rw [h1]
      have hmaps : ∀ i ∈ injTupleSet n d,
          Finset.univ.image i ∈ (Finset.univ : Finset (Fin n)).powersetCard d := fun i hi ↦ by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by
          rw [Finset.card_image_of_injective _ (mem_injTupleSet.mp hi), Finset.card_univ,
            Fintype.card_fin]⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, boolPolyEval_def, show c₀ =
          ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d, a F * p ^ d by
            dsimp only [c₀]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun F hF ↦ ?_
      have hconst : ∀ i ∈ (injTupleSet n d).filter (fun i ↦ Finset.univ.image i = F),
          (a (Finset.univ.image i) / (d.factorial : ℝ)) *
            ((∏ x ∈ Finset.univ.image i, boolToZeroOne b x) - p ^ d) =
          (a F / (d.factorial : ℝ)) * ((∏ x ∈ F, boolToZeroOne b x) - p ^ d) := fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((injTupleSet n d).filter (fun i ↦ Finset.univ.image i = F)).card =
          d.factorial := by
        have hFc : F.card = d := (Finset.mem_powersetCard.mp hF).2
        let e : Fin d ≃ F := (F.orderIsoOfFin hFc).toEquiv
        have hbij : ((injTupleSet n d).filter (fun i ↦ Finset.univ.image i = F)).card =
            (Finset.univ : Finset (Equiv.Perm (Fin d))).card := by
          symm
          refine Finset.card_bij (fun τ _ r ↦ (e (τ r)).1) (fun τ _ ↦ ?_)
            (fun τ₁ _ τ₂ _ hEq ↦ ?_) (fun i hi ↦ ?_)
          · rw [Finset.mem_filter, mem_injTupleSet]
            refine ⟨fun r₁ r₂ h ↦ τ.injective (e.injective (Subtype.ext h)), ?_⟩
            ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (e (τ r)).2,
              fun hx ↦ ⟨τ.symm (e.symm ⟨x, hx⟩), by simp⟩⟩
          · ext r
            have h1 := congrFun hEq r
            exact congrArg Fin.val (e.injective (Subtype.ext h1))
          · rw [Finset.mem_filter, mem_injTupleSet] at hi
            let f : Fin d ≃ F := Equiv.ofBijective
              (fun r ↦ ⟨i r, by rw [← hi.2]; exact Finset.mem_image_of_mem i (Finset.mem_univ r)⟩)
              ⟨fun _ _ h ↦ hi.1 (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ ↦ by
                rw [← hi.2] at hy; obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hy
                exact ⟨r, Subtype.ext hr⟩⟩
            refine ⟨f.trans e.symm, Finset.mem_univ _, funext fun r ↦ ?_⟩
            change (e (e.symm (f r))).1 = i r
            rw [Equiv.apply_symm_apply]; rfl
        rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rw [hcard]
      have hfac0 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      field_simp [hfac0]
    rw [hsum_eq]; ring
  rw [hinner, variance_add_const Measurable.of_discrete.aestronglyMeasurable _]
  have hLp : ∀ i : Fin d → Fin n, MemLp (X i) 2 μ := fun _ ↦ MemLp.of_discrete
  have hmean : ∀ i : Fin d → Fin n, ∫ b, X i b ∂μ = 0 := fun i ↦ by
    dsimp only [X]
    by_cases hi : Function.Injective i
    · simp only [hi, ↓reduceIte]
      rw [integral_sub Integrable.of_finite (integrable_const _), integral_const,
        probReal_univ, one_smul]
      have hprod : (fun b : Fin n → Bool ↦ ∏ r : Fin d, boolToZeroOne b (i r)) =
          fun b ↦ ∏ x ∈ Finset.univ.image i, boolToZeroOne b x := by
        funext b; exact (Finset.prod_image (fun _ _ _ _ h ↦ hi h)).symm
      rw [hprod, integral_iidBernoulliMeasure_prod_finset p hp0 hp1,
        Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin, sub_self]
    · simp only [hi, ↓reduceIte, integral_zero]
  let δ : (s : ℕ) → s ≤ d → ℝ := fun s _ ↦ p ^ (2 * d - s) * (1 - p ^ s)
  have hcorr : ∀ i j : Fin d → Fin n, Function.Injective i → Function.Injective j →
      ∫ b, X i b * X j b ∂μ =
        δ ((Finset.univ.image i ∩ Finset.univ.image j).card)
          ((Finset.card_le_card Finset.inter_subset_left).trans
            (Finset.card_image_le.trans (by simp))) := fun i j hi hj ↦ by
    set A := Finset.univ.image i
    set B := Finset.univ.image j
    set s := (A ∩ B).card
    have hAc : A.card = d := by rw [Finset.card_image_of_injective _ hi, Finset.card_univ,
      Fintype.card_fin]
    have hBc : B.card = d := by rw [Finset.card_image_of_injective _ hj, Finset.card_univ,
      Fintype.card_fin]
    have hs_le : s ≤ d := by
      calc s = (A ∩ B).card := rfl
        _ ≤ A.card := Finset.card_le_card Finset.inter_subset_left
        _ = d := hAc
    have hAB : (A ∪ B).card = 2 * d - s := by
      have := Finset.card_union_add_card_inter A B; omega
    have hmul_prod : ∀ b : Fin n → Bool,
        (∏ r : Fin d, boolToZeroOne b (i r)) * (∏ r : Fin d, boolToZeroOne b (j r)) =
          ∏ x ∈ A ∪ B, boolToZeroOne b x := fun b ↦ by
      rw [← Finset.prod_image (fun _ _ _ _ h ↦ hi h),
        ← Finset.prod_image (fun _ _ _ _ h ↦ hj h)]
      have hsq_b : ∀ x : Fin n, boolToZeroOne b x * boolToZeroOne b x = boolToZeroOne b x :=
        fun x ↦ by rw [boolToZeroOne_def]; cases b x <;> norm_num
      have h1 : (∏ x ∈ A, boolToZeroOne b x) * (∏ x ∈ B, boolToZeroOne b x) =
          (∏ x ∈ A ∪ B, boolToZeroOne b x) * (∏ x ∈ A ∩ B, boolToZeroOne b x) :=
        (Finset.prod_union_inter (f := fun x ↦ boolToZeroOne b x)).symm
      have h2 : (∏ x ∈ A ∪ B, boolToZeroOne b x) * (∏ x ∈ A ∩ B, boolToZeroOne b x) =
          ∏ x ∈ A ∪ B, boolToZeroOne b x := by
        rw [← Finset.prod_sdiff (Finset.inter_subset_left.trans Finset.subset_union_left),
          mul_assoc, ← Finset.prod_mul_distrib]
        congr 1; exact Finset.prod_congr rfl fun x _ ↦ hsq_b x
      exact h1.trans h2
    have hfun : (fun b : Fin n → Bool ↦ X i b * X j b) = fun b ↦
        (∏ x ∈ A ∪ B, boolToZeroOne b x) - p ^ d * (∏ x ∈ A, boolToZeroOne b x) -
          p ^ d * (∏ x ∈ B, boolToZeroOne b x) + p ^ (2 * d) := by
      funext b
      simp only [X, hi, hj, ↓reduceIte]
      have hA : (∏ r : Fin d, boolToZeroOne b (i r)) = ∏ x ∈ A, boolToZeroOne b x :=
        (Finset.prod_image (fun _ _ _ _ h ↦ hi h)).symm
      have hB : (∏ r : Fin d, boolToZeroOne b (j r)) = ∏ x ∈ B, boolToZeroOne b x :=
        (Finset.prod_image (fun _ _ _ _ h ↦ hj h)).symm
      have h2p : p ^ d * p ^ d = p ^ (2 * d) := by rw [← pow_add, show d + d = 2 * d by omega]
      calc ((∏ r : Fin d, boolToZeroOne b (i r)) - p ^ d) *
              ((∏ r : Fin d, boolToZeroOne b (j r)) - p ^ d)
          = (∏ r : Fin d, boolToZeroOne b (i r)) * (∏ r : Fin d, boolToZeroOne b (j r)) -
              p ^ d * (∏ r : Fin d, boolToZeroOne b (i r)) -
              p ^ d * (∏ r : Fin d, boolToZeroOne b (j r)) + p ^ d * p ^ d := by ring
        _ = (∏ x ∈ A ∪ B, boolToZeroOne b x) - p ^ d * (∏ x ∈ A, boolToZeroOne b x) -
              p ^ d * (∏ x ∈ B, boolToZeroOne b x) + p ^ (2 * d) := by rw [hmul_prod, hA, hB, h2p]
    dsimp only [δ]
    rw [hfun,
      integral_add Integrable.of_finite (integrable_const _),
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_iidBernoulliMeasure_prod_finset p hp0 hp1 (A ∪ B),
      integral_iidBernoulliMeasure_prod_finset p hp0 hp1 A,
      integral_iidBernoulliMeasure_prod_finset p hp0 hp1 B,
      hAB, hAc, hBc]
    have hp2d : p ^ (2 * d - s) * p ^ s = p ^ (2 * d) := by
      rw [← pow_add, show 2 * d - s + s = 2 * d by omega]
    have hpd2 : p ^ d * p ^ d = p ^ (2 * d) := by rw [← pow_add, show d + d = 2 * d by omega]
    rw [hpd2, mul_sub, mul_one, hp2d]; ring
  have hA3 := isTensorA3_iff.mp (isTensorA3_sliceCoeffTensor n d a)
  rw [variance_tensorInner_eq_of_corr hLp hmean δ hcorr hA3.1 hA3.2]
  have hrange : (∑ s ∈ Finset.range (d + 1),
      if hsd : s ≤ d then
        (Nat.choose d s : ℝ) ^ 2 * (s.factorial : ℝ) *
          (∑ t ∈ Finset.range (s + 1),
            if hts : t ≤ s then (Nat.choose s t : ℝ) * (-1 : ℝ) ^ (s - t) * δ t (hts.trans hsd)
            else 0) *
          (∑ q : Fin s → Fin n,
            (∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
              ∀ r : Fin s, i (Fin.castLE hsd r) = q r), θ i) ^ 2)
      else 0) =
      ∑ s ∈ Finset.Icc 1 d, p ^ (2 * d - s) * (1 - p) ^ s * boolPolySeminorm n d s a ^ 2 := by
    rw [Finset.sum_range_succ']
    have h0 : (if h0d : 0 ≤ d then
        (Nat.choose d 0 : ℝ) ^ 2 * ((0 : ℕ).factorial : ℝ) *
          (∑ t ∈ Finset.range 1,
            if ht0 : t ≤ 0 then (Nat.choose 0 t : ℝ) * (-1 : ℝ) ^ (0 - t) * δ t (ht0.trans h0d)
            else 0) *
          (∑ q : Fin 0 → Fin n,
            (∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
              ∀ r : Fin 0, i (Fin.castLE h0d r) = q r), θ i) ^ 2)
      else 0) = 0 := by simp [δ]
    rw [h0, add_zero]
    refine Finset.sum_nbij' (fun i ↦ i + 1) (fun s ↦ s - 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
      (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
      (fun i _ ↦ by omega) (fun s hs ↦ by have := Finset.mem_Icc.mp hs; omega) (fun i hi ↦ ?_)
    have hsd : i + 1 ≤ d := by have := Finset.mem_range.mp hi; omega
    set s := i + 1
    simp only [hsd, ↓reduceDIte]
    have hsig_eq :
        (∑ t ∈ Finset.range (s + 1),
          if hts : t ≤ s then (Nat.choose s t : ℝ) * (-1 : ℝ) ^ (s - t) * δ t (hts.trans hsd)
          else 0) = p ^ (2 * d - s) * (1 - p) ^ s := by
      have hsplit :
          (∑ t ∈ Finset.range (s + 1),
            if hts : t ≤ s then (Nat.choose s t : ℝ) * (-1 : ℝ) ^ (s - t) * δ t (hts.trans hsd)
            else 0) =
          p ^ (2 * d - s) *
            (∑ t ∈ Finset.range (s + 1), (1 : ℝ) ^ t * (-p) ^ (s - t) * (Nat.choose s t : ℝ)) -
          p ^ (2 * d) *
            (∑ t ∈ Finset.range (s + 1),
              (1 : ℝ) ^ t * (-1 : ℝ) ^ (s - t) * (Nat.choose s t : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hts : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        simp only [hts, ↓reduceDIte, δ]
        have hp_t : p ^ (2 * d - t) = p ^ (2 * d - s) * p ^ (s - t) := by
          rw [← pow_add, show (2 * d - s) + (s - t) = 2 * d - t by omega]
        have hp_2d : p ^ (2 * d - t) * p ^ t = p ^ (2 * d) := by
          rw [← pow_add, show (2 * d - t) + t = 2 * d by omega]
        rw [mul_sub, mul_one, hp_2d, hp_t, neg_pow]; ring
      rw [hsplit, ← add_pow (1 : ℝ) (-p) s, ← add_pow (1 : ℝ) (-1 : ℝ) s, add_neg_cancel,
        zero_pow (by omega : s ≠ 0), mul_zero, sub_zero, ← sub_eq_add_neg]
    rw [hsig_eq]
    have hsem_eq : (∑ q : Fin s → Fin n,
        (∑ j ∈ Finset.univ.filter (fun j : Fin d → Fin n ↦
          ∀ r : Fin s, j (Fin.castLE hsd r) = q r), θ j) ^ 2) =
        tensorSeminorm s hsd θ ^ 2 := by
      rw [tensorSeminorm_sq]; rfl
    rw [hsem_eq, boolPoly_tensorSeminorm_eq hsd a, mul_pow, mul_pow, div_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    have hbin : (Nat.choose d s : ℝ) * (s.factorial : ℝ) * ((d - s).factorial : ℝ) =
        (d.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsd
    have hfac0 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    calc (Nat.choose d s : ℝ) ^ 2 * (s.factorial : ℝ) * (p ^ (2 * d - s) * (1 - p) ^ s) *
          (((d - s).factorial : ℝ) ^ 2 / (d.factorial : ℝ) ^ 2 * (s.factorial : ℝ) *
            boolPolySeminorm n d s a ^ 2)
        = ((Nat.choose d s : ℝ) * (s.factorial : ℝ) * ((d - s).factorial : ℝ) /
            (d.factorial : ℝ)) ^ 2 *
          (p ^ (2 * d - s) * (1 - p) ^ s * boolPolySeminorm n d s a ^ 2) := by
          field_simp [hfac0]
      _ = p ^ (2 * d - s) * (1 - p) ^ s * boolPolySeminorm n d s a ^ 2 := by
          rw [hbin, div_self hfac0, one_pow, one_mul]
  exact hrange

/-- Remark `r3.3`: the left-hand side of `\label{e3.16}` equals
`|Var(f(ξ)) - Var(f(b))|` where `b` has i.i.d. Bernoulli(`p`) entries. -/
theorem boolPoly_slice_variance_sub_bernoulli_eq {n k d : ℕ} (hk : k ≤ n)
    (a : Finset (Fin n) → ℝ) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)
    have hp1 : p ≤ 1 := by
      by_cases hn0 : n = 0
      · subst hn0; simp [p]
      · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))).mpr (by exact_mod_cast hk)
    |variance (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ)) (sliceBoolMeasure n k) -
        ∑ s ∈ Finset.Icc 1 d, p ^ (2 * d - s) * (1 - p) ^ s * boolPolySeminorm n d s a ^ 2| =
      |variance (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ)) (sliceBoolMeasure n k) -
        variance (fun b ↦ boolPolyEval d a (boolToZeroOne b))
          (iidBernoulliMeasure n p hp0 hp1)| := by
  intro p hp0 hp1
  rw [boolPoly_iidBernoulli_variance_eq p hp0 hp1 a]

end RemarkR33

end Papers.arxiv_2205_00708
