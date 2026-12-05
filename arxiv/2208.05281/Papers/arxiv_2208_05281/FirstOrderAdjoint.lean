module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Huang, Hansol Park, "Optimal consensus
   control models on the sphere", arXiv:2208.05281, https://arxiv.org/abs/2208.05281. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05281.Defs
public import Papers.arxiv_2208_05281.VariationalTools
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Papers.arxiv_2208_05281.WeakL2Compactness
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# First-Order Backward Adjoint System and Linearized Operator

Well-posedness of the corrected backward adjoint system `(2.12)` and the linearized forward
operator `A(t)` with its Hilbert-space adjoint `A(t)^*` for Hui Huang and Hansol Park,
*Optimal consensus control models on the sphere* (`arXiv:2208.05281`, Section 2.2).

## Main declarations

* `Papers.arxiv_2208_05281.firstOrderLinMap`, `Papers.arxiv_2208_05281.firstOrderLinCLM`:
  linearized first-order dynamics operator and its bounded linear realization on `StateHilbert`.
* `Papers.arxiv_2208_05281.firstOrderAdjointLin`,
  `Papers.arxiv_2208_05281.adjoint_firstOrderLinCLM_apply`: homogeneous adjoint linear map and
  identification with `(firstOrderLinCLM κ x u t).adjoint`.
* `Papers.arxiv_2208_05281.IsFirstOrderAdjointSol`,
  `Papers.arxiv_2208_05281.firstOrder_adjoint_existsUnique`: Carathéodory backward adjoint
  predicate and global existence and uniqueness on `[0, T]`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2208_05281

/-! ### Hilbert inner-product preservation for `toHilbert` -/

section HilbertInner

private def boolFlipEquiv {N : ℕ} (i : Fin N) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun σ := Function.update σ i (!(σ i))
  invFun σ := Function.update σ i (!(σ i))
  left_inv σ := by ext j; by_cases hj : j = i <;> simp [Function.update, hj]
  right_inv σ := by ext j; by_cases hj : j = i <;> simp [Function.update, hj]

private lemma boolFlipEquiv_self {N : ℕ} (i : Fin N) (σ : Fin N → Bool) :
    boolFlipEquiv i σ i = !(σ i) := by
  simp [boolFlipEquiv]

private lemma boolFlipEquiv_of_ne {N : ℕ} {i j : Fin N} (hji : j ≠ i) (σ : Fin N → Bool) :
    boolFlipEquiv i σ j = σ j := by
  simp [boolFlipEquiv, Function.update_of_ne hji]

private lemma sum_bool_flip_eq_zero {N : ℕ} (i : Fin N) (f : (Fin N → Bool) → ℝ)
    (hf : ∀ σ : Fin N → Bool, f (boolFlipEquiv i σ) = -f σ) :
    ∑ σ : Fin N → Bool, f σ = 0 := by
  have h1 : ∑ σ : Fin N → Bool, f σ = ∑ σ : Fin N → Bool, f (boolFlipEquiv i σ) :=
    (Equiv.sum_comp (boolFlipEquiv i) f).symm
  have h2 : ∑ σ : Fin N → Bool, f (boolFlipEquiv i σ) = -∑ σ : Fin N → Bool, f σ := by
    simp_rw [hf, Finset.sum_neg_distrib]
  linarith

private lemma norm_toHilbert_single_unit {N d : ℕ} (hd : 0 < d) (k : Fin N)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ‖toHilbert (Pi.single k v)‖ = 1 := by
  let u₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀]
  let w : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ if j = k then v else u₀
  have hw : ∀ j : Fin N, ‖w j‖ = 1 := fun j ↦ by
    by_cases hj : j = k <;> simp [w, hj, hv, hu₀]
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let e : Fin N → StateHilbert N d := fun j ↦ toHilbert (Pi.single j (w j))
  let xσ : (Fin N → Bool) → StateVec N d := fun σ j ↦ sgn (σ j) • w j
  have hxσ_sum : ∀ σ : Fin N → Bool, xσ σ = ∑ j : Fin N, sgn (σ j) • Pi.single j (w j) := by
    intro σ; funext m; simp [xσ, Finset.sum_apply, Pi.single_apply]
  have hxσ_norm : ∀ σ : Fin N → Bool, ‖toHilbert (xσ σ)‖ ^ 2 ≤ N := fun σ ↦ by
    have hnorm : ‖xσ σ‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      rw [norm_smul, hw j, mul_one, Real.norm_eq_abs]; cases σ j <;> simp [sgn]
    have hle : ‖toHilbert (xσ σ)‖ ≤ Real.sqrt N :=
      (norm_toHilbert_le (xσ σ)).trans (mul_le_of_le_one_right (Real.sqrt_nonneg N) hnorm)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg N)] at hsq
  have hsum_ub : ∑ σ : Fin N → Bool, ‖toHilbert (xσ σ)‖ ^ 2 ≤ (2 ^ N : ℝ) * N := by
    calc ∑ σ : Fin N → Bool, ‖toHilbert (xσ σ)‖ ^ 2
      _ ≤ ∑ _σ : Fin N → Bool, (N : ℝ) := Finset.sum_le_sum fun σ _ ↦ hxσ_norm σ
      _ = (2 ^ N : ℝ) * N := by
          simp [Finset.sum_const, Fintype.card_bool]
  have hsum_expand :
      ∑ σ : Fin N → Bool, ‖toHilbert (xσ σ)‖ ^ 2 = (2 ^ N : ℝ) * ∑ j : Fin N, ‖e j‖ ^ 2 := by
    have hpt : ∀ σ : Fin N → Bool,
        ‖toHilbert (xσ σ)‖ ^ 2 =
          ∑ j : Fin N, ∑ l : Fin N, (sgn (σ j) * sgn (σ l)) * ⟪e j, e l⟫_ℝ := by
      intro σ
      rw [hxσ_sum σ, map_sum, ← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      simp only [e]; ring
    have hdiag : ∀ j l : Fin N,
        (∑ σ : Fin N → Bool, (sgn (σ j) * sgn (σ l)) * ⟪e j, e l⟫_ℝ) =
          if j = l then (2 ^ N : ℝ) * ‖e j‖ ^ 2 else 0 := fun j l ↦ by
      by_cases hjl : j = l
      · subst hjl
        have hs : ∀ σ : Fin N → Bool, sgn (σ j) * sgn (σ j) = 1 := fun σ ↦ by
          cases σ j <;> simp [sgn]
        simp [hs, Finset.sum_const, Fintype.card_bool]
      · simp only [hjl, ↓reduceIte]
        refine sum_bool_flip_eq_zero j _ fun σ ↦ ?_
        have hfl : boolFlipEquiv j σ l = σ l := boolFlipEquiv_of_ne (Ne.symm hjl) σ
        have hfj : sgn (boolFlipEquiv j σ j) = -sgn (σ j) := by
          rw [boolFlipEquiv_self]; cases σ j <;> simp [sgn]
        rw [hfl, hfj]; ring
    simp_rw [hpt]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    simp [hdiag j]
  have he_ge : ∀ j : Fin N, 1 ≤ ‖e j‖ ^ 2 := fun j ↦ by
    let ej : StateVec N d := Pi.single j (w j)
    have h1 : (1 : ℝ) ≤ ‖e j‖ := by
      calc (1 : ℝ) = ‖w j‖ := (hw j).symm
        _ = ‖ej j‖ := by simp [ej]
        _ ≤ ‖ej‖ := norm_le_pi_norm ej j
        _ = ‖toHilbert.symm (e j)‖ := by simp [e, ej]
        _ ≤ ‖e j‖ := norm_toHilbert_symm_le (e j)
    nlinarith
  have hsum_lb : (2 ^ N : ℝ) * N ≤ (2 ^ N : ℝ) * ∑ j : Fin N, ‖e j‖ ^ 2 := by
    have hle : (N : ℝ) ≤ ∑ j : Fin N, ‖e j‖ ^ 2 := by
      calc (N : ℝ) = ∑ _j : Fin N, (1 : ℝ) := by simp
        _ ≤ ∑ j : Fin N, ‖e j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ he_ge j
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hsum_eq : ∑ j : Fin N, (‖e j‖ ^ 2 - 1) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have hpow : (0 : ℝ) < 2 ^ N := by positivity
    nlinarith [hsum_ub, hsum_expand, hsum_lb]
  have hek : ‖e k‖ ^ 2 - 1 = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.mpr (he_ge j)) |>.mp hsum_eq k
      (Finset.mem_univ k)
  have hek_norm : ‖e k‖ = 1 := by nlinarith [norm_nonneg (e k)]
  simpa [e, w] using hek_norm

private lemma norm_toHilbert_single {N d : ℕ} (k : Fin N) (v : EuclideanSpace ℝ (Fin d)) :
    ‖toHilbert (Pi.single k v)‖ = ‖v‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hv0 : v = 0 := Subsingleton.elim v 0
    simp [hv0]
  · by_cases hv : v = 0
    · simp [hv]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ‖(‖v‖⁻¹ • v)‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne']
      have h1 := norm_toHilbert_single_unit hd k hu
      have hsmul : toHilbert (Pi.single k v) = ‖v‖ • toHilbert (Pi.single k (‖v‖⁻¹ • v)) := by
        rw [← map_smul, Pi.single_smul, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
      rw [hsmul, norm_smul, Real.norm_of_nonneg hnv.le, h1, mul_one]

private lemma inner_toHilbert_single_ne_unit {N d : ℕ} (hd : 0 < d) {i j : Fin N} (hij : i ≠ j)
    {v z : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) :
    ⟪toHilbert (Pi.single i v), toHilbert (Pi.single j z)⟫_ℝ = 0 := by
  let u₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀]
  let w : Fin N → EuclideanSpace ℝ (Fin d) := fun m ↦
    if m = i then v else if m = j then z else u₀
  have hw : ∀ m : Fin N, ‖w m‖ = 1 := fun m ↦ by
    by_cases hmi : m = i
    · simp [w, hmi, hv]
    · by_cases hmj : m = j
      · simp [w, hmj, hij.symm, hz]
      · simp [w, hmi, hmj, hu₀]
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let e : Fin N → StateHilbert N d := fun m ↦ toHilbert (Pi.single m (w m))
  let xσ : (Fin N → Bool) → StateVec N d := fun σ m ↦ sgn (σ m) • w m
  have hxσ_sum : ∀ σ : Fin N → Bool, xσ σ = ∑ m : Fin N, sgn (σ m) • Pi.single m (w m) := by
    intro σ; funext m; simp [xσ, Finset.sum_apply, Pi.single_apply]
  have hxσ_norm : ∀ σ : Fin N → Bool, ‖toHilbert (xσ σ)‖ ^ 2 ≤ N := fun σ ↦ by
    have hnorm : ‖xσ σ‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun m ↦ by
      rw [norm_smul, hw m, mul_one, Real.norm_eq_abs]; cases σ m <;> simp [sgn]
    have hle : ‖toHilbert (xσ σ)‖ ≤ Real.sqrt N :=
      (norm_toHilbert_le (xσ σ)).trans (mul_le_of_le_one_right (Real.sqrt_nonneg N) hnorm)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg N)] at hsq
  have he_norm : ∀ m : Fin N, ‖e m‖ ^ 2 = 1 := fun m ↦ by
    dsimp only [e]; rw [norm_toHilbert_single, hw m, one_pow]
  have hsum_expand :
      ∑ σ : Fin N → Bool, ‖toHilbert (xσ σ)‖ ^ 2 = (2 ^ N : ℝ) * N := by
    have hpt : ∀ σ : Fin N → Bool,
        ‖toHilbert (xσ σ)‖ ^ 2 =
          ∑ k : Fin N, ∑ l : Fin N, (sgn (σ k) * sgn (σ l)) * ⟪e k, e l⟫_ℝ := by
      intro σ
      rw [hxσ_sum σ, map_sum, ← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hdiag : ∀ k : Fin N,
        (∑ σ : Fin N → Bool, ∑ l : Fin N, (sgn (σ k) * sgn (σ l)) * ⟪e k, e l⟫_ℝ) =
          (2 ^ N : ℝ) := fun k ↦ by
      rw [Finset.sum_comm]
      have hterm : ∀ l : Fin N,
          (∑ σ : Fin N → Bool, (sgn (σ k) * sgn (σ l)) * ⟪e k, e l⟫_ℝ) =
            if k = l then (2 ^ N : ℝ) else 0 := fun l ↦ by
        by_cases hkl : k = l
        · subst hkl
          have hs : ∀ σ : Fin N → Bool, sgn (σ k) * sgn (σ k) = 1 := fun σ ↦ by
            cases σ k <;> simp [sgn]
          simp [hs, he_norm k, Finset.sum_const, Fintype.card_bool]
        · simp only [hkl, ↓reduceIte]
          refine sum_bool_flip_eq_zero k _ fun σ ↦ ?_
          have hfl : boolFlipEquiv k σ l = σ l := boolFlipEquiv_of_ne (Ne.symm hkl) σ
          have hfk : sgn (boolFlipEquiv k σ k) = -sgn (σ k) := by
            rw [boolFlipEquiv_self]; cases σ k <;> simp [sgn]
          rw [hfl, hfk]; ring
      simp [hterm]
    simp [hdiag, mul_comm]
  have hconst_N : ∀ σ : Fin N → Bool, ‖toHilbert (xσ σ)‖ ^ 2 = N := fun σ ↦ by
    have hdiff : ∑ τ : Fin N → Bool, ((N : ℝ) - ‖toHilbert (xσ τ)‖ ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, nsmul_eq_mul, hsum_expand]
      simp [mul_comm]
    have h0 := Finset.sum_eq_zero_iff_of_nonneg
      (fun τ _ ↦ sub_nonneg.mpr (hxσ_norm τ)) |>.mp hdiff σ (Finset.mem_univ σ)
    linarith
  have hzero :
      ∑ σ : Fin N → Bool, (sgn (σ i) * sgn (σ j)) * ‖toHilbert (xσ σ)‖ ^ 2 = 0 := by
    simp_rw [hconst_N]
    refine sum_bool_flip_eq_zero i _ fun σ ↦ ?_
    have hfj : boolFlipEquiv i σ j = σ j := boolFlipEquiv_of_ne hij.symm σ
    have hfi : sgn (boolFlipEquiv i σ i) = -sgn (σ i) := by
      rw [boolFlipEquiv_self]; cases σ i <;> simp [sgn]
    rw [hfj, hfi]; ring
  have hkill : ∀ k l : Fin N, (k, l) ≠ (i, j) → (k, l) ≠ (j, i) →
      (∑ σ : Fin N → Bool,
        (sgn (σ i) * sgn (σ j) * sgn (σ k) * sgn (σ l)) * ⟪e k, e l⟫_ℝ) = 0 := by
    intro k l h1 h2
    have hflip_sgn : ∀ (m : Fin N) (σ : Fin N → Bool),
        sgn (boolFlipEquiv m σ m) = -sgn (σ m) := fun m σ ↦ by
      rw [boolFlipEquiv_self]; cases σ m <;> simp [sgn]
    by_cases hkl : k = l
    · have hs : ∀ σ : Fin N → Bool,
          sgn (σ i) * sgn (σ j) * sgn (σ k) * sgn (σ l) = sgn (σ i) * sgn (σ j) := fun σ ↦ by
        subst hkl
        have hkk : sgn (σ k) * sgn (σ k) = 1 := by cases σ k <;> simp [sgn]
        calc sgn (σ i) * sgn (σ j) * sgn (σ k) * sgn (σ k)
          _ = (sgn (σ i) * sgn (σ j)) * (sgn (σ k) * sgn (σ k)) := by ring
          _ = sgn (σ i) * sgn (σ j) := by rw [hkk, mul_one]
      simp_rw [hs]
      refine sum_bool_flip_eq_zero i _ fun σ ↦ ?_
      rw [boolFlipEquiv_of_ne hij.symm σ, hflip_sgn i σ]; ring
    · by_cases hk : k ≠ i ∧ k ≠ j
      · refine sum_bool_flip_eq_zero k _ fun σ ↦ ?_
        rw [boolFlipEquiv_of_ne hk.1.symm σ, boolFlipEquiv_of_ne hk.2.symm σ,
          boolFlipEquiv_of_ne (Ne.symm hkl) σ, hflip_sgn k σ]; ring
      · by_cases hl : l ≠ i ∧ l ≠ j
        · refine sum_bool_flip_eq_zero l _ fun σ ↦ ?_
          rw [boolFlipEquiv_of_ne hl.1.symm σ, boolFlipEquiv_of_ne hl.2.symm σ,
            boolFlipEquiv_of_ne hkl σ, hflip_sgn l σ]; ring
        · exfalso
          by_cases hki : k = i
          · have hli : l ≠ i := fun h ↦ hkl (hki.trans h.symm)
            have hlj : l ≠ j := fun h ↦ h1 (Prod.ext hki h)
            exact hl ⟨hli, hlj⟩
          · have hkj : k = j := by_contra fun h ↦ hk ⟨hki, h⟩
            have hli : l ≠ i := fun h ↦ h2 (Prod.ext hkj h)
            have hlj : l ≠ j := fun h ↦ hkl (hkj.trans h.symm)
            exact hl ⟨hli, hlj⟩
  have hdiag_ij : ∀ σ : Fin N → Bool,
      sgn (σ i) * sgn (σ j) * sgn (σ i) * sgn (σ j) = 1 := fun σ ↦ by
    have hi1 : sgn (σ i) * sgn (σ i) = 1 := by cases σ i <;> simp [sgn]
    have hj1 : sgn (σ j) * sgn (σ j) = 1 := by cases σ j <;> simp [sgn]
    calc sgn (σ i) * sgn (σ j) * sgn (σ i) * sgn (σ j)
      _ = (sgn (σ i) * sgn (σ i)) * (sgn (σ j) * sgn (σ j)) := by ring
      _ = 1 := by rw [hi1, hj1, mul_one]
  have hquad :
      (∑ σ : Fin N → Bool, (sgn (σ i) * sgn (σ j)) * ‖toHilbert (xσ σ)‖ ^ 2) =
        2 * (2 ^ N : ℝ) * ⟪e i, e j⟫_ℝ := by
    have hpt : ∀ σ : Fin N → Bool,
        (sgn (σ i) * sgn (σ j)) * ‖toHilbert (xσ σ)‖ ^ 2 =
          ∑ k : Fin N, ∑ l : Fin N,
            (sgn (σ i) * sgn (σ j) * sgn (σ k) * sgn (σ l)) * ⟪e k, e l⟫_ℝ := by
      intro σ
      rw [hxσ_sum σ, map_sum, ← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hterm_kl : ∀ k l : Fin N,
        (∑ σ : Fin N → Bool,
          (sgn (σ i) * sgn (σ j) * sgn (σ k) * sgn (σ l)) * ⟪e k, e l⟫_ℝ) =
          (if k = i ∧ l = j then (2 ^ N : ℝ) * ⟪e k, e l⟫_ℝ else 0) +
            if k = j ∧ l = i then (2 ^ N : ℝ) * ⟪e k, e l⟫_ℝ else 0 := fun k l ↦ by
      by_cases h1 : (k, l) = (i, j)
      · obtain ⟨hki, hlj⟩ := Prod.mk.inj h1
        rw [hki, hlj]
        simp [hij, hdiag_ij, Finset.sum_const, Fintype.card_bool]
      · by_cases h2 : (k, l) = (j, i)
        · obtain ⟨hkj, hli⟩ := Prod.mk.inj h2
          rw [hkj, hli]
          have hji : ∀ σ : Fin N → Bool,
              sgn (σ i) * sgn (σ j) * sgn (σ j) * sgn (σ i) = 1 := fun σ ↦ by
            have := hdiag_ij σ; linarith
          simp [hij.symm, hji, Finset.sum_const, Fintype.card_bool]
        · have hne1 : ¬(k = i ∧ l = j) := fun ⟨a, b⟩ ↦ h1 (Prod.ext a b)
          have hne2 : ¬(k = j ∧ l = i) := fun ⟨a, b⟩ ↦ h2 (Prod.ext a b)
          simp [hne1, hne2, hkill k l h1 h2]
    have hswap : ∀ k : Fin N,
        (∑ σ : Fin N → Bool, ∑ l : Fin N,
          (sgn (σ i) * sgn (σ j) * sgn (σ k) * sgn (σ l)) * ⟪e k, e l⟫_ℝ) =
          ∑ l : Fin N,
            ((if k = i ∧ l = j then (2 ^ N : ℝ) * ⟪e k, e l⟫_ℝ else 0) +
              if k = j ∧ l = i then (2 ^ N : ℝ) * ⟪e k, e l⟫_ℝ else 0) := fun k ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ hterm_kl k l
    simp_rw [hswap, Finset.sum_add_distrib]
    have hs1 : (∑ k : Fin N, ∑ l : Fin N,
        if k = i ∧ l = j then (2 ^ N : ℝ) * ⟪e k, e l⟫_ℝ else 0) =
        (2 ^ N : ℝ) * ⟪e i, e j⟫_ℝ := by
      trans ∑ k : Fin N, if k = i then (2 ^ N : ℝ) * ⟪e k, e j⟫_ℝ else 0
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hki : k = i <;> simp [hki]
      · simp
    have hs2 : (∑ k : Fin N, ∑ l : Fin N,
        if k = j ∧ l = i then (2 ^ N : ℝ) * ⟪e k, e l⟫_ℝ else 0) =
        (2 ^ N : ℝ) * ⟪e j, e i⟫_ℝ := by
      trans ∑ k : Fin N, if k = j then (2 ^ N : ℝ) * ⟪e k, e i⟫_ℝ else 0
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkj : k = j <;> simp [hkj]
      · simp
    rw [hs1, hs2, real_inner_comm (e j) (e i)]
    ring
  have hpow : (0 : ℝ) < 2 * (2 ^ N : ℝ) := by positivity
  have hprod : 2 * (2 ^ N : ℝ) * ⟪e i, e j⟫_ℝ = 0 := hquad.symm.trans hzero
  have heij : ⟪e i, e j⟫_ℝ = 0 := (mul_eq_zero.mp hprod).resolve_left hpow.ne'
  simpa [e, w, hij.symm] using heij

private lemma inner_toHilbert_single_ne {N d : ℕ} {i j : Fin N} (hij : i ≠ j)
    (v z : EuclideanSpace ℝ (Fin d)) :
    ⟪toHilbert (Pi.single i v), toHilbert (Pi.single j z)⟫_ℝ = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hv0 : v = 0 := Subsingleton.elim v 0; simp [hv0]
  · by_cases hv : v = 0
    · simp [hv]
    · by_cases hz : z = 0
      · simp [hz]
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hv1 : ‖(‖v‖⁻¹ • v)‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne']
        have hz1 : ‖(‖z‖⁻¹ • z)‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnz.le), inv_mul_cancel₀ hnz.ne']
        have h0 := inner_toHilbert_single_ne_unit hd hij hv1 hz1
        have hvi : toHilbert (Pi.single i v) = ‖v‖ • toHilbert (Pi.single i (‖v‖⁻¹ • v)) := by
          rw [← map_smul, Pi.single_smul, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
        have hzj : toHilbert (Pi.single j z) = ‖z‖ • toHilbert (Pi.single j (‖z‖⁻¹ • z)) := by
          rw [← map_smul, Pi.single_smul, smul_smul, mul_inv_cancel₀ hnz.ne', one_smul]
        rw [hvi, hzj, inner_smul_left, inner_smul_right, conj_trivial, h0, mul_zero, mul_zero]

private lemma inner_toHilbert_single_same {N d : ℕ} (k : Fin N)
    (v z : EuclideanSpace ℝ (Fin d)) :
    ⟪toHilbert (Pi.single k v), toHilbert (Pi.single k z)⟫_ℝ = ⟪v, z⟫_ℝ := by
  have hnorm : ∀ w : EuclideanSpace ℝ (Fin d), ‖toHilbert (Pi.single k w)‖ ^ 2 = ‖w‖ ^ 2 :=
    fun w ↦ by rw [norm_toHilbert_single]
  have hp := norm_add_sq_real (toHilbert (Pi.single k v)) (toHilbert (Pi.single k z))
  have hm := norm_sub_sq_real (toHilbert (Pi.single k v)) (toHilbert (Pi.single k z))
  have hvzp : toHilbert (Pi.single k v) + toHilbert (Pi.single k z) =
      toHilbert (Pi.single k (v + z)) := by rw [← map_add, Pi.single_add]
  have hvzm : toHilbert (Pi.single k v) - toHilbert (Pi.single k z) =
      toHilbert (Pi.single k (v - z)) := by rw [← map_sub, Pi.single_sub]
  rw [hvzp] at hp
  rw [hvzm] at hm
  rw [hnorm, hnorm, hnorm] at hp hm
  have hp0 := norm_add_sq_real v z
  have hm0 := norm_sub_sq_real v z
  linarith

/-- Inner-product preservation for `toHilbert : StateVec N d ≃L[ℝ] StateHilbert N d`. -/
theorem inner_toHilbert {N d : ℕ} (p y : StateVec N d) :
    inner ℝ (toHilbert p) (toHilbert y) = ∑ i : Fin N, ⟪p i, y i⟫_ℝ := by
  have hp : p = ∑ i : Fin N, Pi.single i (p i) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  have hy : y = ∑ j : Fin N, Pi.single j (y j) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hp, hy, map_sum, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  have hterm : ∀ j : Fin N,
      ⟪toHilbert (Pi.single i (p i)), toHilbert (Pi.single j (y j))⟫_ℝ =
        if i = j then ⟪p i, y i⟫_ℝ else 0 := fun j ↦ by
    by_cases hij : i = j
    · subst hij; simp [inner_toHilbert_single_same]
    · simp [hij, inner_toHilbert_single_ne hij]
  simp [hterm]

end HilbertInner

/-! ### Linearized dynamics, adjoint operator, and backward adjoint well-posedness -/

section FirstOrderAdjoint

/-- Fréchet derivative `D_x (firstOrderRHS κ u t)(x t)` applied to `y`. -/
noncomputable def firstOrderLinMap {N d : ℕ} (κ : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (y : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  (κ / N) • ∑ k : Fin N,
      (y k - ⟪y i, x t k⟫_ℝ • x t i - ⟪x t i, y k⟫_ℝ • x t i - ⟪x t i, x t k⟫_ℝ • y i) -
    ⟪u i t, y i⟫_ℝ • x t i - ⟪u i t, x t i⟫_ℝ • y i

theorem firstOrderLinMap_def {N d : ℕ} (κ : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (y : Fin N → EuclideanSpace ℝ (Fin d)) :
    firstOrderLinMap κ x u t y = fun i ↦
      (κ / N) • ∑ k : Fin N,
          (y k - ⟪y i, x t k⟫_ℝ • x t i - ⟪x t i, y k⟫_ℝ • x t i - ⟪x t i, x t k⟫_ℝ • y i) -
        ⟪u i t, y i⟫_ℝ • x t i - ⟪u i t, x t i⟫_ℝ • y i := by
  rfl

@[simp]
theorem firstOrderLinMap_apply {N d : ℕ} (κ : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (y : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    firstOrderLinMap κ x u t y i =
      (κ / N) • ∑ k : Fin N,
          (y k - ⟪y i, x t k⟫_ℝ • x t i - ⟪x t i, y k⟫_ℝ • x t i - ⟪x t i, x t k⟫_ℝ • y i) -
        ⟪u i t, y i⟫_ℝ • x t i - ⟪u i t, x t i⟫_ℝ • y i := by
  rfl

/-- Homogeneous adjoint linear map `A(t)^* p` for the first-order dynamics. -/
noncomputable def firstOrderAdjointLin {N d : ℕ} (κ : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (p : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  (κ / N) • ∑ j : Fin N,
      (p j - ⟪x t i, p i⟫_ℝ • x t j - ⟪x t j, p j⟫_ℝ • x t j - ⟪x t i, x t j⟫_ℝ • p i) -
    ⟪u i t, x t i⟫_ℝ • p i - ⟪x t i, p i⟫_ℝ • u i t

theorem firstOrderAdjointLin_def {N d : ℕ} (κ : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (p : Fin N → EuclideanSpace ℝ (Fin d)) :
    firstOrderAdjointLin κ x u t p = fun i ↦
      (κ / N) • ∑ j : Fin N,
          (p j - ⟪x t i, p i⟫_ℝ • x t j - ⟪x t j, p j⟫_ℝ • x t j - ⟪x t i, x t j⟫_ℝ • p i) -
        ⟪u i t, x t i⟫_ℝ • p i - ⟪x t i, p i⟫_ℝ • u i t := by
  rfl

theorem firstOrderAdjointLin_apply {N d : ℕ} (κ : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (p : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    firstOrderAdjointLin κ x u t p i =
      (κ / N) • ∑ j : Fin N,
          (p j - ⟪x t i, p i⟫_ℝ • x t j - ⟪x t j, p j⟫_ℝ • x t j - ⟪x t i, x t j⟫_ℝ • p i) -
        ⟪u i t, x t i⟫_ℝ • p i - ⟪x t i, p i⟫_ℝ • u i t := by
  rfl

/-- Spatial gradient `2/N (x_i(t) - x̄(t))` of the first-order consensus running cost. -/
noncomputable def firstOrderCostGradX {N d : ℕ}
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ((2 : ℝ) / N) • (x t i - meanPos (x t))

theorem firstOrderCostGradX_def {N d : ℕ}
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    firstOrderCostGradX x t = fun i ↦ ((2 : ℝ) / N) • (x t i - meanPos (x t)) := by
  rfl

theorem firstOrderCostGradX_apply {N d : ℕ}
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (i : Fin N) :
    firstOrderCostGradX x t i = ((2 : ℝ) / N) • (x t i - meanPos (x t)) := by
  rfl

lemma firstOrderAdjointNegRHS_eq_add {N d : ℕ} (κ : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (p : Fin N → EuclideanSpace ℝ (Fin d)) :
    firstOrderAdjointNegRHS κ x u t p =
      fun i ↦ firstOrderAdjointLin κ x u t p i + firstOrderCostGradX x t i := by
  ext i; rw [firstOrderAdjointNegRHS_def]; rfl

private lemma inner_firstOrderLinMap_eq {N d : ℕ} (κ : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (p y : Fin N → EuclideanSpace ℝ (Fin d)) :
    inner ℝ (toHilbert p) (toHilbert (firstOrderLinMap κ x u t y)) =
      inner ℝ (toHilbert (firstOrderAdjointLin κ x u t p)) (toHilbert y) := by
  rw [inner_toHilbert, inner_toHilbert]
  have h1 : (∑ i : Fin N, ∑ k : Fin N, ⟪p i, y k⟫_ℝ) =
      ∑ i : Fin N, ∑ j : Fin N, ⟪p j, y i⟫_ℝ := Finset.sum_comm
  have h2 : (∑ i : Fin N, ∑ k : Fin N, ⟪y i, x t k⟫_ℝ * ⟪p i, x t i⟫_ℝ) =
      ∑ i : Fin N, ∑ j : Fin N, ⟪x t i, p i⟫_ℝ * ⟪x t j, y i⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (y i) (x t j), real_inner_comm (p i) (x t i), mul_comm]
  have h3 : (∑ i : Fin N, ∑ k : Fin N, ⟪x t i, y k⟫_ℝ * ⟪p i, x t i⟫_ℝ) =
      ∑ i : Fin N, ∑ j : Fin N, ⟪x t j, p j⟫_ℝ * ⟪x t j, y i⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (p j) (x t j), mul_comm]
  have hctrl : (∑ i : Fin N, ⟪u i t, y i⟫_ℝ * ⟪p i, x t i⟫_ℝ) =
      ∑ i : Fin N, ⟪x t i, p i⟫_ℝ * ⟪u i t, y i⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (p i) (x t i), mul_comm]
  simp only [firstOrderLinMap_apply, firstOrderAdjointLin_apply,
    inner_sub_right, inner_smul_right, inner_sum, sum_inner, inner_sub_left, inner_smul_left,
    conj_trivial, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib]
  rw [h1, h2, h3, hctrl]
  abel

private noncomputable def termLinCLM {N d : ℕ} (κ : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (i : Fin N) :
    (Fin N → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let projCLM := fun j : Fin N ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) j
  (κ / N) • ∑ k : Fin N,
      (projCLM k -
        ((innerSL ℝ (x t k)).smulRight (x t i)).comp (projCLM i) -
        ((innerSL ℝ (x t i)).smulRight (x t i)).comp (projCLM k) -
        (⟪x t i, x t k⟫_ℝ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).comp
          (projCLM i)) -
    ((innerSL ℝ (u i t)).smulRight (x t i)).comp (projCLM i) -
    (⟪u i t, x t i⟫_ℝ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).comp
      (projCLM i)

/-- Bounded linear operator on `StateHilbert N d` realizing `firstOrderLinMap κ x u t`. -/
noncomputable def firstOrderLinCLM {N d : ℕ} (κ : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    StateHilbert N d →L[ℝ] StateHilbert N d :=
  let singleCLM := fun i : Fin N ↦
    ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i
  toHilbert.toContinuousLinearMap.comp
    ((∑ i : Fin N, (singleCLM i).comp (termLinCLM κ x u t i)).comp
      toHilbert.symm.toContinuousLinearMap)

lemma firstOrderLinCLM_apply {N d : ℕ} (κ : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (z : StateHilbert N d) :
    firstOrderLinCLM κ x u t z = toHilbert (firstOrderLinMap κ x u t (toHilbert.symm z)) := by
  let singleCLM := fun i : Fin N ↦
    ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i
  have hraw :
      (∑ j : Fin N, (singleCLM j).comp (termLinCLM κ x u t j)) (toHilbert.symm z) =
        firstOrderLinMap κ x u t (toHilbert.symm z) := by
    funext i
    rw [sum_apply, Finset.sum_apply]
    have hterm : ∀ j : Fin N,
        ((singleCLM j).comp (termLinCLM κ x u t j)) (toHilbert.symm z) i =
          if i = j then termLinCLM κ x u t j (toHilbert.symm z) else 0 := fun j ↦ by
      simp [singleCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
        Pi.single_apply]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    dsimp only [termLinCLM]
    simp only [firstOrderLinMap_apply, sub_apply, smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply]
    have hcomm : ∀ k : Fin N,
        ⟪x t k, (toHilbert.symm z) i⟫_ℝ = ⟪(toHilbert.symm z) i, x t k⟫_ℝ := fun k ↦
      real_inner_comm _ _
    simp_rw [hcomm]
  dsimp only [firstOrderLinCLM]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  exact congrArg toHilbert hraw

lemma adjoint_firstOrderLinCLM_apply {N d : ℕ} (κ : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (q : StateHilbert N d) :
    (firstOrderLinCLM κ x u t).adjoint q =
      toHilbert (firstOrderAdjointLin κ x u t (toHilbert.symm q)) := by
  have hinner : ∀ w : StateHilbert N d,
      inner ℝ ((firstOrderLinCLM κ x u t).adjoint q -
        toHilbert (firstOrderAdjointLin κ x u t (toHilbert.symm q))) w = 0 := by
    intro w
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, firstOrderLinCLM_apply]
    have h1 := inner_firstOrderLinMap_eq κ x u t (toHilbert.symm q) (toHilbert.symm w)
    rw [toHilbert.apply_symm_apply q, toHilbert.apply_symm_apply w] at h1
    linarith
  have hself := hinner ((firstOrderLinCLM κ x u t).adjoint q -
    toHilbert (firstOrderAdjointLin κ x u t (toHilbert.symm q)))
  rw [real_inner_self_eq_norm_sq] at hself
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith))

lemma aestronglyMeasurable_firstOrderLinCLM {N d : ℕ} (κ : ℝ) {T : ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} (hx : ContinuousOn x (Icc 0 T))
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsAdmissibleControl T u) :
    AEStronglyMeasurable (firstOrderLinCLM κ x u) (volume.restrict (Icc 0 T)) := by
  let projCLM := fun j : Fin N ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) j
  let singleCLM := fun i : Fin N ↦
    ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i
  have hu' := (isAdmissibleControl_iff T u).mp hu
  have hxm : ∀ i : Fin N,
      AEStronglyMeasurable (fun t ↦ x t i) (volume.restrict (Icc 0 T)) := fun i ↦
    ((continuous_apply i).comp_continuousOn hx).aestronglyMeasurable measurableSet_Icc
  let smulOp :=
    ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  have hsr : ∀ {f g : ℝ → EuclideanSpace ℝ (Fin d)},
      AEStronglyMeasurable f (volume.restrict (Icc 0 T)) →
      AEStronglyMeasurable g (volume.restrict (Icc 0 T)) →
      AEStronglyMeasurable (fun t ↦ (innerSL ℝ (f t)).smulRight (g t))
        (volume.restrict (Icc 0 T)) := fun {f g} hf hg ↦
    smulOp.continuous₂.comp_aestronglyMeasurable₂
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).continuous.comp_aestronglyMeasurable hf) hg
  have hcomp_r : ∀ {B : (Fin N → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d)}
      {F : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)},
      AEStronglyMeasurable F (volume.restrict (Icc 0 T)) →
      AEStronglyMeasurable (fun t ↦ (F t).comp B) (volume.restrict (Icc 0 T)) := fun {B F} hF ↦
    let op := (ContinuousLinearMap.compL ℝ (Fin N → EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).flip B
    op.continuous.comp_aestronglyMeasurable hF
  have hcomp_l : ∀ {B : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin N → EuclideanSpace ℝ (Fin d))}
      {F : ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d)},
      AEStronglyMeasurable F (volume.restrict (Icc 0 T)) →
      AEStronglyMeasurable (fun t ↦ B.comp (F t)) (volume.restrict (Icc 0 T)) := fun {B F} hF ↦
    let op := (ContinuousLinearMap.compL ℝ (Fin N → EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (Fin N → EuclideanSpace ℝ (Fin d))) B
    op.continuous.comp_aestronglyMeasurable hF
  have hid_meas : AEStronglyMeasurable
      (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
      (volume.restrict (Icc 0 T)) := aestronglyMeasurable_const
  have hterm : ∀ i : Fin N,
      AEStronglyMeasurable (fun t ↦ termLinCLM κ x u t i) (volume.restrict (Icc 0 T)) := by
    intro i
    have hsum : AEStronglyMeasurable (fun t ↦ ∑ k : Fin N,
        (projCLM k -
          ((innerSL ℝ (x t k)).smulRight (x t i)).comp (projCLM i) -
          ((innerSL ℝ (x t i)).smulRight (x t i)).comp (projCLM k) -
          (⟪x t i, x t k⟫_ℝ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).comp
            (projCLM i))) (volume.restrict (Icc 0 T)) := by
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
      have h1 : AEStronglyMeasurable (fun _ : ℝ ↦ projCLM k) (volume.restrict (Icc 0 T)) :=
        aestronglyMeasurable_const
      have h4 := hcomp_r (B := projCLM i)
        (((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable₂ (hxm i) (hxm k)).smul hid_meas)
      exact ((h1.sub (hcomp_r (hsr (hxm k) (hxm i)))).sub (hcomp_r (hsr (hxm i) (hxm i)))).sub h4
    have h6 := hcomp_r (B := projCLM i)
      (((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable₂ (hu' i).aestronglyMeasurable
        (hxm i)).smul hid_meas)
    exact ((hsum.const_smul (κ / N)).sub
      (hcomp_r (hsr (hu' i).aestronglyMeasurable (hxm i)))).sub h6
  have htot : AEStronglyMeasurable
      (fun t ↦ ∑ i : Fin N, (singleCLM i).comp (termLinCLM κ x u t i))
      (volume.restrict (Icc 0 T)) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hcomp_l (hterm i)
  have hpre := ((ContinuousLinearMap.compL ℝ (StateHilbert N d)
    (Fin N → EuclideanSpace ℝ (Fin d)) (Fin N → EuclideanSpace ℝ (Fin d))).flip
    toHilbert.symm.toContinuousLinearMap).continuous.comp_aestronglyMeasurable htot
  exact ((ContinuousLinearMap.compL ℝ (StateHilbert N d)
    (Fin N → EuclideanSpace ℝ (Fin d)) (StateHilbert N d))
    toHilbert.toContinuousLinearMap).continuous.comp_aestronglyMeasurable hpre

lemma norm_firstOrderLinMap_le {N d : ℕ} (κ : ℝ) {Mx : ℝ} (hMx : 0 ≤ Mx)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin N, ‖x i‖ ≤ Mx)
    (ut : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → EuclideanSpace ℝ (Fin d)) :
    ‖firstOrderLinMap κ (fun _ ↦ x) (fun i _ ↦ ut i) 0 y‖ ≤
      ((1 + 3 * Mx ^ 2) * |κ| + 2 * Mx * ∑ j : Fin N, ‖ut j‖) * ‖y‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  dsimp only [firstOrderLinMap]
  have hk_term : ∀ k : Fin N,
      ‖y k - ⟪y i, x k⟫_ℝ • x i - ⟪x i, y k⟫_ℝ • x i - ⟪x i, x k⟫_ℝ • y i‖ ≤
        (1 + 3 * Mx ^ 2) * ‖y‖ := fun k ↦ by
    have t1 := norm_le_pi_norm y k
    have t2 := norm_inner_smul_le (y i) (x k) (x i) (norm_le_pi_norm y i) (hx k) (hx i)
    have t3 := norm_inner_smul_le (x i) (y k) (x i) (hx i) (norm_le_pi_norm y k) (hx i)
    have t4 := norm_inner_smul_le (x i) (x k) (y i) (hx i) (hx k) (norm_le_pi_norm y i)
    calc _ ≤ ‖y k - ⟪y i, x k⟫_ℝ • x i - ⟪x i, y k⟫_ℝ • x i‖ + ‖⟪x i, x k⟫_ℝ • y i‖ :=
          norm_sub_le _ _
      _ ≤ ‖y k - ⟪y i, x k⟫_ℝ • x i‖ + ‖⟪x i, y k⟫_ℝ • x i‖ + ‖⟪x i, x k⟫_ℝ • y i‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ‖y k‖ + ‖⟪y i, x k⟫_ℝ • x i‖ + ‖⟪x i, y k⟫_ℝ • x i‖ + ‖⟪x i, x k⟫_ℝ • y i‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ‖y‖ + ‖y‖ * Mx * Mx + Mx * ‖y‖ * Mx + Mx * Mx * ‖y‖ := by linarith
      _ = (1 + 3 * Mx ^ 2) * ‖y‖ := by ring
  have hpart1 :
      ‖(κ / N) • ∑ k : Fin N,
          (y k - ⟪y i, x k⟫_ℝ • x i - ⟪x i, y k⟫_ℝ • x i - ⟪x i, x k⟫_ℝ • y i)‖ ≤
        (1 + 3 * Mx ^ 2) * |κ| * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |κ / (N : ℝ)| * ‖∑ k : Fin N,
          (y k - ⟪y i, x k⟫_ℝ • x i - ⟪x i, y k⟫_ℝ • x i - ⟪x i, x k⟫_ℝ • y i)‖
      _ ≤ |κ / (N : ℝ)| * ∑ k : Fin N,
            ‖y k - ⟪y i, x k⟫_ℝ • x i - ⟪x i, y k⟫_ℝ • x i - ⟪x i, x k⟫_ℝ • y i‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ |κ / (N : ℝ)| * ∑ _k : Fin N, ((1 + 3 * Mx ^ 2) * ‖y‖) := by
          gcongr with k _; exact hk_term k
      _ = (|κ / (N : ℝ)| * (N : ℝ)) * ((1 + 3 * Mx ^ 2) * ‖y‖) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ |κ| * ((1 + 3 * Mx ^ 2) * ‖y‖) := by gcongr; exact abs_div_nat_mul_le κ N
      _ = (1 + 3 * Mx ^ 2) * |κ| * ‖y‖ := by ring
  have hu1 := norm_inner_smul_le (ut i) (y i) (x i) le_rfl (norm_le_pi_norm y i) (hx i)
  have hu2 := norm_inner_smul_le (ut i) (x i) (y i) le_rfl (hx i) (norm_le_pi_norm y i)
  have hui_sum : ‖ut i‖ ≤ ∑ j : Fin N, ‖ut j‖ :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (ut j)) (Finset.mem_univ i)
  calc _ ≤ ‖(κ / N) • ∑ k : Fin N,
            (y k - ⟪y i, x k⟫_ℝ • x i - ⟪x i, y k⟫_ℝ • x i - ⟪x i, x k⟫_ℝ • y i) -
          ⟪ut i, y i⟫_ℝ • x i‖ + ‖⟪ut i, x i⟫_ℝ • y i‖ := norm_sub_le _ _
    _ ≤ ‖(κ / N) • ∑ k : Fin N,
            (y k - ⟪y i, x k⟫_ℝ • x i - ⟪x i, y k⟫_ℝ • x i - ⟪x i, x k⟫_ℝ • y i)‖ +
          ‖⟪ut i, y i⟫_ℝ • x i‖ + ‖⟪ut i, x i⟫_ℝ • y i‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ (1 + 3 * Mx ^ 2) * |κ| * ‖y‖ + ‖ut i‖ * ‖y‖ * Mx + ‖ut i‖ * Mx * ‖y‖ := by linarith
    _ ≤ (1 + 3 * Mx ^ 2) * |κ| * ‖y‖ + (∑ j : Fin N, ‖ut j‖) * ‖y‖ * Mx +
          (∑ j : Fin N, ‖ut j‖) * Mx * ‖y‖ := by gcongr
    _ = ((1 + 3 * Mx ^ 2) * |κ| + 2 * Mx * ∑ j : Fin N, ‖ut j‖) * ‖y‖ := by ring

lemma integrableOn_norm_firstOrderLinCLM {N d : ℕ} (κ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} (hx : ContinuousOn x (Icc 0 T))
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsAdmissibleControl T u) :
    IntegrableOn (fun t ↦ ‖firstOrderLinCLM κ x u t‖) (Icc 0 T) := by
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  set Mx : ℝ := max Rx 0
  have hMx : 0 ≤ Mx := le_max_right Rx 0
  have hu' := (isAdmissibleControl_iff T u).mp hu
  have hu_int : ∀ j : Fin N, IntegrableOn (u j) (Icc 0 T) := fun j ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
      (intervalIntegrable_of_memLp_two hT (hu' j))
  let dom : ℝ → ℝ := fun t ↦
    Real.sqrt N * ((1 + 3 * Mx ^ 2) * |κ| + 2 * Mx * ∑ j : Fin N, ‖u j t‖)
  have hdom_int : IntegrableOn dom (Icc 0 T) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((integrable_finsetSum Finset.univ fun j _ ↦ (hu_int j).norm).const_mul (2 * Mx))).const_mul
      (Real.sqrt N)
  refine hdom_int.mono' (aestronglyMeasurable_firstOrderLinCLM κ hx hu).norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [firstOrderLinCLM_apply]
  have h1 := norm_toHilbert_le (firstOrderLinMap κ x u t (toHilbert.symm z))
  have h2 := norm_firstOrderLinMap_le κ hMx
    (fun i ↦ (norm_le_pi_norm (x t) i).trans ((hRx t ht).trans (le_max_left Rx 0)))
    (fun i ↦ u i t) (toHilbert.symm z)
  have h3 := norm_toHilbert_symm_le z
  calc ‖toHilbert (firstOrderLinMap κ x u t (toHilbert.symm z))‖
    _ ≤ Real.sqrt N * ‖firstOrderLinMap κ x u t (toHilbert.symm z)‖ := h1
    _ ≤ Real.sqrt N * (((1 + 3 * Mx ^ 2) * |κ| + 2 * Mx * ∑ j : Fin N, ‖u j t‖) *
          ‖toHilbert.symm z‖) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg N)
    _ ≤ Real.sqrt N * (((1 + 3 * Mx ^ 2) * |κ| + 2 * Mx * ∑ j : Fin N, ‖u j t‖) * ‖z‖) := by
        gcongr
    _ = dom t * ‖z‖ := by dsimp only [dom]; ring

lemma continuousOn_costGradX_hilbert {N d : ℕ} {T : ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} (hx : ContinuousOn x (Icc 0 T)) :
    ContinuousOn (fun t ↦ toHilbert (firstOrderCostGradX x t)) (Icc 0 T) := by
  have hmean : Continuous (meanPos (N := N) (d := d)) := by
    rw [show (meanPos (N := N) (d := d)) = fun y ↦ (N : ℝ)⁻¹ • ∑ j : Fin N, y j by
      ext y; rw [meanPos_def]]
    exact (continuous_const (y := (N : ℝ)⁻¹)).smul (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_apply (ι := Fin N) (A := fun _ ↦ EuclideanSpace ℝ (Fin d)) j)
  have hgrad : ContinuousOn (fun t i ↦ ((2 : ℝ) / N) • (x t i - meanPos (x t))) (Icc 0 T) :=
    continuousOn_pi.mpr fun i ↦ (continuousOn_const (c := (2 : ℝ) / N)).smul
      (((continuous_apply i).comp_continuousOn hx).sub (hmean.comp_continuousOn hx))
  have hgrad_eq : (fun t ↦ toHilbert (firstOrderCostGradX x t)) =
      fun t ↦ toHilbert (fun i ↦ ((2 : ℝ) / N) • (x t i - meanPos (x t))) := by
    funext t; rw [firstOrderCostGradX_def]
  rw [hgrad_eq]
  exact toHilbert.continuous.comp_continuousOn hgrad

/-- Carathéodory backward adjoint solution `p` to `(2.12)` on `[0, T]` with terminal condition
`p(T) = 0`. -/
def IsFirstOrderAdjointSol {N d : ℕ} (κ T : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (p : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  AbsolutelyContinuousOnInterval p 0 T ∧
  p T = 0 ∧
  ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt p (-firstOrderAdjointNegRHS κ x u t (p t)) t

theorem isFirstOrderAdjointSol_def {N d : ℕ} (κ T : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (p : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderAdjointSol κ T x u p =
      (AbsolutelyContinuousOnInterval p 0 T ∧
       p T = 0 ∧
       ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
         HasDerivAt p (-firstOrderAdjointNegRHS κ x u t (p t)) t) := by
  rfl

@[simp]
theorem isFirstOrderAdjointSol_iff {N d : ℕ} (κ T : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (p : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderAdjointSol κ T x u p ↔
      AbsolutelyContinuousOnInterval p 0 T ∧
      p T = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        HasDerivAt p (-firstOrderAdjointNegRHS κ x u t (p t)) t := by
  rfl

/-- Global existence and pathwise uniqueness on `[0, T]` for the corrected backward adjoint
equation `(2.12)` with terminal condition `p(T) = 0`. -/
theorem firstOrder_adjoint_existsUnique {N d : ℕ} {κ T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} (hx : ContinuousOn x (Icc 0 T))
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsAdmissibleControl T u) :
    ∃ p : ℝ → Fin N → EuclideanSpace ℝ (Fin d),
      IsFirstOrderAdjointSol κ T x u p ∧
      ∀ q : ℝ → Fin N → EuclideanSpace ℝ (Fin d),
        IsFirstOrderAdjointSol κ T x u q →
        EqOn q p (Icc (0 : ℝ) T) := by
  let A : ℝ → StateHilbert N d →L[ℝ] StateHilbert N d := firstOrderLinCLM κ x u
  let gH : ℝ → StateHilbert N d := fun t ↦ toHilbert (firstOrderCostGradX x t)
  have hA_meas := aestronglyMeasurable_firstOrderLinCLM κ hx hu
  have hA_norm := integrableOn_norm_firstOrderLinCLM κ hT hx hu
  have hg_int : IntegrableOn gH (Icc 0 T) :=
    (continuousOn_costGradX_hilbert hx).integrableOn_Icc
  obtain ⟨pH, hpH_ac, hpHT, _, hpH_deriv, hpH_uniq⟩ :=
    ODE.existsUnique_backwardAdjointSol (A := A) (g := gH) hT hA_meas hA_norm hg_int 0
  let p : ℝ → Fin N → EuclideanSpace ℝ (Fin d) := fun t ↦ toHilbert.symm (pH t)
  have hp_ac : AbsolutelyContinuousOnInterval p 0 T :=
    toHilbert.symm.lipschitzWith.comp_absolutelyContinuousOnInterval hpH_ac
  have hpT : p T = 0 := by simp [p, hpHT]
  have hp_deriv :
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt p (-firstOrderAdjointNegRHS κ x u t (p t)) t := by
    filter_upwards [hpH_deriv] with t ht
    have hd := hasDerivAt_toHilbert_symm ht
    have hrhs : toHilbert.symm (-(A t).adjoint (pH t) - gH t) =
        -firstOrderAdjointNegRHS κ x u t (p t) := by
      dsimp only [A, gH, p]
      rw [adjoint_firstOrderLinCLM_apply, ← map_neg, ← map_sub, toHilbert.symm_apply_apply,
        firstOrderAdjointNegRHS_eq_add]
      funext i
      simp only [Pi.neg_apply, Pi.sub_apply]
      abel
    rwa [hrhs] at hd
  refine ⟨p, (isFirstOrderAdjointSol_iff κ T x u p).mpr ⟨hp_ac, hpT, hp_deriv⟩, fun q hq ↦ ?_⟩
  obtain ⟨hq_ac, hqT, hq_deriv⟩ := (isFirstOrderAdjointSol_iff κ T x u q).mp hq
  let qH : ℝ → StateHilbert N d := fun t ↦ toHilbert (q t)
  have hqH_ac : AbsolutelyContinuousOnInterval qH 0 T :=
    toHilbert.lipschitzWith.comp_absolutelyContinuousOnInterval hq_ac
  have hqH_cont : ContinuousOn qH (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn' hqH_ac; rwa [uIcc_of_le hT] at h
  have hqH_deriv :
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt qH (-(A t).adjoint (qH t) - gH t) t := by
    filter_upwards [hq_deriv] with t ht
    have hd := hasDerivAt_toHilbert ht
    have hrhs : toHilbert (-firstOrderAdjointNegRHS κ x u t (q t)) =
        -(A t).adjoint (qH t) - gH t := by
      dsimp only [A, gH, qH]
      rw [adjoint_firstOrderLinCLM_apply, toHilbert.symm_apply_apply, ← map_neg, ← map_sub]
      refine congrArg toHilbert ?_
      rw [firstOrderAdjointNegRHS_eq_add]
      funext i
      simp only [Pi.neg_apply, Pi.sub_apply]
      abel
    rwa [hrhs] at hd
  have hneg_lip := ODE.isCaratheodoryLipschitzOn_neg_adjoint (A := A) (g := gH)
    hT hA_meas hA_norm hg_int
  have hqH_sol : ∀ t ∈ Icc 0 T, qH t = 0 + ∫ s in t..T, ((A s).adjoint (qH s) + gH s) := by
    have hiff :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        hT (hneg_lip.integrableOn_comp hqH_cont)).mp ⟨hqH_ac, hqH_deriv⟩
    intro t ht
    have h1 := hiff t ht
    have hneg : -(∫ s in t..T, (-(A s).adjoint (qH s) - gH s)) =
        ∫ s in t..T, ((A s).adjoint (qH s) + gH s) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by abel
    rw [show qH T = 0 by simp [qH, hqT]] at h1
    rw [h1, sub_eq_add_neg, hneg]
  intro t ht
  exact toHilbert.injective
    ((hpH_uniq qH hqH_cont hqH_sol ht).trans (toHilbert.apply_symm_apply (pH t)).symm)

end FirstOrderAdjoint

end Papers.arxiv_2208_05281
