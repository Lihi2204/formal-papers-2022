module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa M. Bednarczuk and Giovanni Bruccola, "Finding global solutions for a class of possibly
nonconvex QCQP problems through the S-lemma", arXiv:2206.00618 (v1),
https://arxiv.org/abs/2206.00618. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_00618.Defs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Brickman's Spherical Joint-Range Convexity Theorem

Formalization of Brickman's theorem on the convexity of the joint numerical range of two real
symmetric quadratic forms on the unit sphere in dimension at least 3 (`convex_sphere_quadFormPair`),
used in Section 6 of Bednarczuk and Bruccola (`arXiv:2206.00618v1`) to establish Polyak's
homogeneous joint-range convexity lemma.

## Main declarations

- `Papers.arxiv_2206_00618.convex_sphere_quadFormPair`: for any symmetric matrices
  `A, B : Matrix N N ℝ` with `3 ≤ Fintype.card N`, the spherical joint range
  `{(w ⬝ᵥ A *ᵥ w, w ⬝ᵥ B *ᵥ w) | w ⬝ᵥ w = 1}` is convex in `ℝ × ℝ`.
- `Papers.arxiv_2206_00618.exists_brickman_sphere_pair_witness`: non-degenerate witness exhibiting
  two non-diagonal, linearly independent symmetric `3 × 3` matrices whose spherical joint range is
  convex and contains two distinct points and their midpoint.
-/

public section

namespace Papers.arxiv_2206_00618

noncomputable section

open Filter Set Topology
open scoped Matrix MatrixOrder Pointwise

section Brickman

private lemma dotProduct_self_pos_of_ne_zero {N : Type*} [Fintype N] {v : N → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  by_contra! hle
  exact hv (dotProduct_self_eq_zero.mp (le_antisymm hle (dotProduct_self_star_nonneg v)))

private lemma exists_mem_finset_ne_zero {N : Type*} {S : Finset N} {v : N → ℝ}
    (hsupp : ∀ i ∉ S, v i = 0) (hne : v ≠ 0) : ∃ i ∈ S, v i ≠ 0 := by
  by_contra! hall
  apply hne; ext i
  by_cases hi : i ∈ S <;> [exact hall i hi; exact hsupp i hi]

private lemma pos_weighted_sq_sum {N : Type*} {S : Finset N} {w v : N → ℝ}
    (hw : ∀ i ∈ S, 0 < w i) (hsupp : ∀ i ∉ S, v i = 0) (hne : v ≠ 0) :
    0 < ∑ i ∈ S, w i * v i ^ 2 := by
  obtain ⟨i, hi, hvi⟩ := exists_mem_finset_ne_zero hsupp hne
  exact Finset.sum_pos' (fun j hj ↦ mul_nonneg (hw j hj).le (sq_nonneg _))
    ⟨i, hi, mul_pos (hw i hi) (sq_pos_of_ne_zero hvi)⟩

private lemma pm_one_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ ^ 2 = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

private lemma smul_pm_one_dot_self {N : Type*} [Fintype N] {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {z : N → ℝ} (hz : z ⬝ᵥ z = 1) : (σ • z) ⬝ᵥ (σ • z) = 1 := by
  have hsq := pm_one_sq hσ
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hz]
  nlinarith

private lemma pm_one_of_smul_unit {N : Type*} [Fintype N] {z e : N → ℝ} {τ : ℝ}
    (hz : z ⬝ᵥ z = 1) (he : e ⬝ᵥ e = 1) (h : z = τ • e) : τ = 1 ∨ τ = -1 := by
  apply sq_eq_one_iff.mp
  rw [h, smul_dotProduct, dotProduct_smul, he, smul_eq_mul, smul_eq_mul, mul_one] at hz
  nlinarith

private lemma continuousOn_normalize_dot {N : Type*} [Fintype N] {α : ℝ → N → ℝ} {s : Set ℝ}
    (hα : ContinuousOn α s) (hne : ∀ t ∈ s, α t ≠ 0) :
    ContinuousOn (fun t ↦ (Real.sqrt (α t ⬝ᵥ α t))⁻¹ • α t) s := by
  have hdot_cont : ContinuousOn (fun t ↦ α t ⬝ᵥ α t) s := by
    dsimp [dotProduct]
    fun_prop
  have hsqrt_cont : ContinuousOn (fun t ↦ Real.sqrt (α t ⬝ᵥ α t)) s :=
    Real.continuous_sqrt.comp_continuousOn hdot_cont
  have hsqrt_ne : ∀ t ∈ s, Real.sqrt (α t ⬝ᵥ α t) ≠ 0 := fun t ht ↦
    ne_of_gt (Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero (hne t ht)))
  exact (hsqrt_cont.inv₀ hsqrt_ne).smul hα

private lemma normalize_dot_self {N : Type*} [Fintype N] {v : N → ℝ} (hv : v ≠ 0) :
    ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) ⬝ᵥ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) = 1 := by
  have hpos := dotProduct_self_pos_of_ne_zero hv
  have hsq : Real.sqrt (v ⬝ᵥ v) ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (v ⬝ᵥ v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp [hne]
  linarith

private lemma clamp_continuousOn_to_continuous {N : Type*} {γ : ℝ → N → ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) :
    Continuous (fun t ↦ γ (max 0 (min 1 t))) :=
  hγ.comp_continuous (by fun_prop) fun t ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma exists_continuous_nonzero_path_of_two_le {N : Type*} {S : Finset N} (hS : 2 ≤ S.card)
    {u₁ u₂ : N → ℝ} (hu₁_ne : u₁ ≠ 0) (hu₂_ne : u₂ ≠ 0)
    (hu₁_supp : ∀ i ∉ S, u₁ i = 0) (hu₂_supp : ∀ i ∉ S, u₂ i = 0) :
    ∃ p : ℝ → N → ℝ, Continuous p ∧ p 0 = u₁ ∧ p 1 = u₂ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, p t ≠ 0 ∧ ∀ i ∉ S, p t i = 0 := by
  classical
  by_cases hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u₁ + t • u₂ ≠ 0
  · refine ⟨fun t ↦ (1 - t) • u₁ + t • u₂, by fun_prop, by simp, by simp, fun t ht ↦ ?_⟩
    exact ⟨hseg t ht, fun i hi ↦ by simp [hu₁_supp i hi, hu₂_supp i hi]⟩
  · push Not at hseg
    obtain ⟨t₀, ht₀, hcomb⟩ := hseg
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h0 ↦ by
      rw [← h0, sub_zero, one_smul, zero_smul, add_zero] at hcomb
      exact hu₁_ne hcomb
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀.2 fun h1 ↦ by
      rw [h1, sub_self, zero_smul, zero_add, one_smul] at hcomb
      exact hu₂_ne hcomb
    have hu₂_eq : u₂ = (-((1 - t₀) / t₀)) • u₁ := by
      ext i
      have hi := congr_fun hcomb i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      field_simp [ne_of_gt ht₀_pos]
      linarith
    obtain ⟨i₀, _, hi₀_ne⟩ := exists_mem_finset_ne_zero hu₁_supp hu₁_ne
    obtain ⟨i₁, hi₁_S, hi₁_ne⟩ := Finset.exists_mem_ne hS i₀
    let v : N → ℝ := Pi.single i₁ 1
    have hv_ne : v ≠ 0 := fun h0 ↦ by simpa [v] using congr_fun h0 i₁
    have hv_supp : ∀ i ∉ S, v i = 0 := fun i hi ↦ by
      simp [v, show i ≠ i₁ from fun h ↦ hi (h ▸ hi₁_S)]
    have hv_not_smul : ∀ r : ℝ, v ≠ r • u₁ := fun r hEq ↦ by
      have h0 : (0 : ℝ) = r * u₁ i₀ := by
        simpa [v, Pi.single_apply, hi₁_ne.symm] using congr_fun hEq i₀
      rcases mul_eq_zero.mp h0.symm with hr0 | hu0
      · rw [hr0, zero_smul] at hEq; exact hv_ne hEq
      · exact hi₀_ne hu0
    let p : ℝ → N → ℝ := fun t ↦
      if t ≤ 1 / 2 then (1 - 2 * t) • u₁ + (2 * t) • v
      else (2 - 2 * t) • v + (2 * t - 1) • u₂
    have hp_cont : Continuous p :=
      Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht ↦ by
        rw [ht]; norm_num
    have hp1 : p 1 = u₂ := by
      dsimp [p]; rw [ite_eq_right (by norm_num)]; norm_num
    refine ⟨p, hp_cont, by simp [p], hp1, fun t ht ↦ ?_⟩
    by_cases ht12 : t ≤ 1 / 2
    · have hpt : p t = (1 - 2 * t) • u₁ + (2 * t) • v := by dsimp [p]; rw [ite_eq_left ht12]
      rw [hpt]
      refine ⟨fun h0 ↦ ?_, fun i hi ↦ by simp [hu₁_supp i hi, hv_supp i hi]⟩
      by_cases h2 : t = 1 / 2
      · rw [h2] at h0; norm_num at h0; exact hv_ne h0
      · by_cases ht0 : t = 0
        · rw [ht0] at h0; norm_num at h0; exact hu₁_ne h0
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          apply hv_not_smul (-(1 - 2 * t) / (2 * t))
          ext i
          have hi := congr_fun h0 i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          field_simp [ne_of_gt ht_pos]; linarith
    · have hpt : p t = (2 - 2 * t) • v + (2 * t - 1) • u₂ := by dsimp [p]; rw [ite_eq_right ht12]
      rw [hpt]
      refine ⟨fun h0 ↦ ?_, fun i hi ↦ by simp [hv_supp i hi, hu₂_supp i hi]⟩
      by_cases ht1 : t = 1
      · rw [ht1] at h0; norm_num at h0; exact hu₂_ne h0
      · have h2sub : 2 - 2 * t ≠ 0 := by linarith [show t < 1 from lt_of_le_of_ne ht.2 ht1]
        apply hv_not_smul ((2 * t - 1) * ((1 - t₀) / t₀) / (2 - 2 * t))
        ext i
        have hi := congr_fun h0 i
        have hu₂i := congr_fun hu₂_eq i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi hu₂i ⊢
        rw [hu₂i] at hi
        field_simp [h2sub, ne_of_gt ht₀_pos] at hi ⊢
        linarith

private lemma exists_path_diag_quad_zero_of_one_pos {N : Type*} [Fintype N]
    (hcard : 3 ≤ Fintype.card N) (lam : N → ℝ) (hlam_ne : ∀ i : N, lam i ≠ 0)
    (Ip Im : Finset N) [DecidablePred (· ∈ Ip)] [DecidablePred (· ∈ Im)]
    (hIp : Ip = Finset.univ.filter fun i ↦ 0 < lam i)
    (hIm : Im = Finset.univ.filter fun i ↦ lam i < 0)
    (hIp1 : Ip.card = 1) {z₁ z₂ : N → ℝ}
    (hz₁_norm : z₁ ⬝ᵥ z₁ = 1) (hz₂_norm : z₂ ⬝ᵥ z₂ = 1)
    (hz₁_quad : ∑ i : N, lam i * z₁ i ^ 2 = 0) (hz₂_quad : ∑ i : N, lam i * z₂ i ^ 2 = 0)
    (hbuild : ∀ (σ : ℝ) (pP pM : ℝ → N → ℝ),
      (σ = 1 ∨ σ = -1) → Continuous pP → Continuous pM →
      pP 0 = (fun i ↦ if i ∈ Ip then z₁ i else 0) →
      pP 1 = σ • (fun i ↦ if i ∈ Ip then z₂ i else 0) →
      pM 0 = (fun i ↦ if i ∈ Im then z₁ i else 0) →
      pM 1 = σ • (fun i ↦ if i ∈ Im then z₂ i else 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, pP t ≠ 0 ∧ ∀ i ∉ Ip, pP t i = 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, pM t ≠ 0 ∧ ∀ i ∉ Im, pM t i = 0) →
      ∃ (σ' : ℝ) (γ : ℝ → N → ℝ), (σ' = 1 ∨ σ' = -1) ∧ Continuous γ ∧
        γ 0 = z₁ ∧ γ 1 = σ' • z₂ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, γ t ⬝ᵥ γ t = 1 ∧ ∑ i : N, lam i * (γ t i) ^ 2 = 0) :
    ∃ (σ : ℝ) (γ : ℝ → N → ℝ), (σ = 1 ∨ σ = -1) ∧ Continuous γ ∧
      γ 0 = z₁ ∧ γ 1 = σ • z₂ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ⬝ᵥ γ t = 1 ∧ ∑ i : N, lam i * (γ t i) ^ 2 = 0 := by
  classical
  have hdisj : Disjoint Ip Im := by
    rw [hIp, hIm]
    exact Finset.disjoint_filter.mpr fun i _ hp hm ↦ lt_asymm hp hm
  have hunion : Ip ∪ Im = Finset.univ := by
    rw [hIp, hIm]; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (Ne.symm (hlam_ne i))
  have hcard_sum : Ip.card + Im.card = Fintype.card N := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hIm2 : 2 ≤ Im.card := by omega
  obtain ⟨ip, hip⟩ := Finset.card_eq_one.mp hIp1
  have hip_mem : ip ∈ Ip := by simp [hip]
  have hlam_ip : 0 < lam ip := by
    rw [hIp] at hip_mem; exact (Finset.mem_filter.mp hip_mem).2
  have hnot_zero_ip : ∀ z : N → ℝ, z ⬝ᵥ z = 1 → (∑ i : N, lam i * z i ^ 2 = 0) → z ip ≠ 0 :=
    fun z hzn hzq hzip ↦ by
      have hneg_sum : ∑ i ∈ Im, lam i * z i ^ 2 = 0 := by
        have h0 := hzq
        rw [← hunion, Finset.sum_union hdisj, hip, Finset.sum_singleton, hzip, zero_pow two_ne_zero,
          mul_zero, zero_add] at h0
        exact h0
      have hz_zero : ∀ i : N, z i = 0 := fun i ↦ by
        by_cases him : i ∈ Im
        · have him_lt : lam i < 0 := by rw [hIm] at him; exact (Finset.mem_filter.mp him).2
          have hpos_sum : ∑ j ∈ Im, (-lam j) * z j ^ 2 = 0 := by
            simp only [neg_mul, Finset.sum_neg_distrib, hneg_sum, neg_zero]
          have hj0 := Finset.sum_eq_zero_iff_of_nonneg (fun j hj ↦ by
            have hj_lt : lam j < 0 := by rw [hIm] at hj; exact (Finset.mem_filter.mp hj).2
            exact mul_nonneg (neg_nonneg.mpr hj_lt.le) (sq_nonneg _)) |>.mp hpos_sum i him
          exact sq_eq_zero_iff.mp
            ((mul_eq_zero.mp hj0).resolve_left (ne_of_gt (neg_pos.mpr him_lt)))
        · have hi_mem : i ∈ Ip :=
            (Finset.mem_union.mp (hunion ▸ Finset.mem_univ i)).resolve_right him
          rw [hip, Finset.mem_singleton] at hi_mem
          exact hi_mem ▸ hzip
      have hdot0 : z ⬝ᵥ z = 0 := by simp [dotProduct, hz_zero]
      linarith
  have hz₁_ip : z₁ ip ≠ 0 := hnot_zero_ip z₁ hz₁_norm hz₁_quad
  have hz₂_ip : z₂ ip ≠ 0 := hnot_zero_ip z₂ hz₂_norm hz₂_quad
  have hzm_ne : ∀ z : N → ℝ, z ⬝ᵥ z = 1 → (∑ i : N, lam i * z i ^ 2 = 0) →
      (fun i ↦ if i ∈ Im then z i else 0) ≠ 0 := fun z hzn hzq hm0 ↦ by
    have hP_pos : 0 < lam ip * z ip ^ 2 :=
      mul_pos hlam_ip (sq_pos_of_ne_zero (hnot_zero_ip z hzn hzq))
    have hsum := hzq
    rw [← hunion, Finset.sum_union hdisj, hip, Finset.sum_singleton] at hsum
    have hIm0 : ∑ i ∈ Im, lam i * z i ^ 2 = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hi0 := congr_fun hm0 i
      simp [hi] at hi0
      simp [hi0]
    linarith
  let σ : ℝ := if 0 < z₁ ip * z₂ ip then 1 else -1
  have hσ_pm : σ = 1 ∨ σ = -1 := by by_cases h : 0 < z₁ ip * z₂ ip <;> simp [σ, h]
  have hσ_pos : 0 < z₁ ip * (σ * z₂ ip) := by
    by_cases h : 0 < z₁ ip * z₂ ip
    · simp [σ, h]
    · have hlt : z₁ ip * z₂ ip < 0 := lt_of_le_of_ne (not_lt.mp h) (mul_ne_zero hz₁_ip hz₂_ip)
      simp only [σ, h, ↓reduceIte]; linarith
  have hz₁m_ne := hzm_ne z₁ hz₁_norm hz₁_quad
  have hσz₂m_ne : σ • (fun i ↦ if i ∈ Im then z₂ i else 0) ≠ 0 := fun h0 ↦ by
    have hσ_ne : σ ≠ 0 := by rcases hσ_pm with h1 | h1 <;> rw [h1] <;> norm_num
    exact hzm_ne z₂ hz₂_norm hz₂_quad ((smul_eq_zero.mp h0).resolve_left hσ_ne)
  obtain ⟨pM, hpM_cont, hpM0, hpM1, hpM_prop⟩ :=
    exists_continuous_nonzero_path_of_two_le hIm2 hz₁m_ne hσz₂m_ne
      (fun i hi ↦ by simp [hi]) (fun i hi ↦ by simp [hi])
  let pP : ℝ → N → ℝ := fun t ↦
    (1 - t) • (fun i ↦ if i ∈ Ip then z₁ i else 0) +
      t • (σ • (fun i ↦ if i ∈ Ip then z₂ i else 0))
  have hpP_prop : ∀ t ∈ Icc (0 : ℝ) 1, pP t ≠ 0 ∧ ∀ i ∉ Ip, pP t i = 0 := fun t ht ↦ by
    refine ⟨fun h0 ↦ ?_, fun i hi ↦ by simp [pP, hi]⟩
    have h0i := congr_fun h0 ip
    simp only [pP, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0i
    rw [ite_eq_left hip_mem, ite_eq_left hip_mem] at h0i
    have hmul : z₁ ip * ((1 - t) * z₁ ip + t * (σ * z₂ ip)) = 0 := by rw [h0i, mul_zero]
    have hpos : 0 < (1 - t) * (z₁ ip * z₁ ip) + t * (z₁ ip * (σ * z₂ ip)) := by
      have h1 : 0 < z₁ ip * z₁ ip := mul_self_pos.mpr hz₁_ip
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa using h1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) h1.le)
          (mul_pos ht_pos hσ_pos)
    linarith
  exact hbuild σ pP pM hσ_pm (by dsimp [pP]; fun_prop) hpM_cont (by simp [pP]) (by simp [pP])
    hpM0 hpM1 hpP_prop hpM_prop

private lemma exists_continuous_path_diagonal_quad_zero {N : Type*} [Fintype N]
    (hcard : 3 ≤ Fintype.card N) (lam : N → ℝ) {z₁ z₂ : N → ℝ}
    (hz₁_norm : z₁ ⬝ᵥ z₁ = 1) (hz₂_norm : z₂ ⬝ᵥ z₂ = 1)
    (hz₁_quad : ∑ i : N, lam i * z₁ i ^ 2 = 0) (hz₂_quad : ∑ i : N, lam i * z₂ i ^ 2 = 0) :
    ∃ (σ : ℝ) (γ : ℝ → N → ℝ), (σ = 1 ∨ σ = -1) ∧ Continuous γ ∧
      γ 0 = z₁ ∧ γ 1 = σ • z₂ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ⬝ᵥ γ t = 1 ∧ ∑ i : N, lam i * (γ t i) ^ 2 = 0 := by
  classical
  let I₀ : Finset N := Finset.univ.filter fun i ↦ lam i = 0
  by_cases hI₀ : I₀.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hI₀
    have hlam0 : lam i₀ = 0 := (Finset.mem_filter.mp hi₀).2
    let e₀ : N → ℝ := Pi.single i₀ 1
    have he₀_norm : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀, dotProduct, Pi.single_apply]
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congr_fun h0 i₀
    have hconnect : ∀ z : N → ℝ, z ⬝ᵥ z = 1 → (∑ i : N, lam i * z i ^ 2 = 0) →
        (¬ ∃ τ : ℝ, z = τ • e₀) →
        ∃ γ : ℝ → N → ℝ, Continuous γ ∧ γ 0 = z ∧ γ 1 = e₀ ∧
          ∀ t ∈ Icc (0 : ℝ) 1, γ t ⬝ᵥ γ t = 1 ∧ ∑ i : N, lam i * (γ t i) ^ 2 = 0 := by
      intro z hz_norm hz_quad hz_ne
      let u : N → ℝ := Function.update z i₀ 0
      have hu_ne : u ≠ 0 := fun h0 ↦ hz_ne ⟨z i₀, by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [e₀]
        · have hui := congr_fun h0 i
          simp only [u, Function.update_of_ne hi, Pi.zero_apply] at hui
          simp [e₀, hi, hui]⟩
      have hu_quad : ∑ i : N, lam i * u i ^ 2 = 0 := by
        rw [← hz_quad]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = i₀
        · subst hi; simp [hlam0]
        · simp [u, Function.update_of_ne hi]
      let α : ℝ → N → ℝ := fun t ↦ (1 - t) • u + ((1 - t) * z i₀ + t) • e₀
      have hα_cont : ContinuousOn α (Icc 0 1) := by dsimp [α]; fun_prop
      have hα_ne : ∀ t ∈ Icc (0 : ℝ) 1, α t ≠ 0 := fun t _ h0 ↦ by
        by_cases ht1 : t = 1
        · have h1 : α 1 = e₀ := by ext i; simp [α]
          rw [ht1, h1] at h0; exact he₀_ne h0
        · have h1sub : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
          apply hu_ne; ext i
          by_cases hi : i = i₀
          · subst hi; simp [u]
          · have h0i : (1 - t) * u i = 0 := by
              simpa [α, e₀, Pi.single_apply, hi] using congr_fun h0 i
            exact (mul_eq_zero.mp h0i).resolve_left h1sub
      let γ₀ : ℝ → N → ℝ := fun t ↦ (Real.sqrt (α t ⬝ᵥ α t))⁻¹ • α t
      have hγ₀_cont : ContinuousOn γ₀ (Icc 0 1) := continuousOn_normalize_dot hα_cont hα_ne
      let γ : ℝ → N → ℝ := fun t ↦ γ₀ (max 0 (min 1 t))
      refine ⟨γ, clamp_continuousOn_to_continuous hγ₀_cont, ?_, ?_, fun t ht ↦ ?_⟩
      · have hα0 : α 0 = z := by
          ext i
          by_cases hi : i = i₀
          · subst hi; simp [α, u, e₀]
          · simp [α, u, e₀, hi]
        rw [show γ 0 = γ₀ 0 by simp [γ]]; simp [γ₀, hα0, hz_norm]
      · have hα1 : α 1 = e₀ := by ext i; simp [α]
        rw [show γ 1 = γ₀ 1 by simp [γ]]; simp [γ₀, hα1, he₀_norm]
      · have hclamp : max 0 (min 1 t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]
        rw [show γ t = γ₀ t by simp [γ, hclamp]]
        refine ⟨normalize_dot_self (hα_ne t ht), ?_⟩
        have hsum0 : ∑ i : N, lam i * (α t i) ^ 2 = 0 := by
          have hterm : ∀ i : N, lam i * (α t i) ^ 2 = (1 - t) ^ 2 * (lam i * u i ^ 2) := fun i ↦ by
            by_cases hi : i = i₀
            · subst hi; simp [hlam0]
            · have hαi : α t i = (1 - t) * u i := by simp [α, e₀, hi]
              rw [hαi]; ring
          simp_rw [hterm, ← Finset.mul_sum, hu_quad, mul_zero]
        have hscale : ∀ i : N, lam i * (γ₀ t i) ^ 2 =
            (Real.sqrt (α t ⬝ᵥ α t))⁻¹ ^ 2 * (lam i * (α t i) ^ 2) := fun i ↦ by
          simp only [γ₀, Pi.smul_apply, smul_eq_mul]; ring
        simp_rw [hscale, ← Finset.mul_sum, hsum0, mul_zero]
    have hconnect_to_smul : ∀ {w₁ w₂ : N → ℝ} {τ : ℝ},
        w₁ ⬝ᵥ w₁ = 1 → w₂ ⬝ᵥ w₂ = 1 → (∑ i : N, lam i * w₁ i ^ 2 = 0) →
        (¬ ∃ τ' : ℝ, w₁ = τ' • e₀) → w₂ = τ • e₀ →
        ∃ (σ : ℝ) (γ : ℝ → N → ℝ), (σ = 1 ∨ σ = -1) ∧ Continuous γ ∧
          γ 0 = w₁ ∧ γ 1 = σ • w₂ ∧
          ∀ t ∈ Icc (0 : ℝ) 1, γ t ⬝ᵥ γ t = 1 ∧ ∑ i : N, lam i * (γ t i) ^ 2 = 0 := by
      intro w₁ w₂ τ hw₁n hw₂n hw₁q hw₁_ne hτ
      have hτ_pm := pm_one_of_smul_unit hw₂n he₀_norm hτ
      obtain ⟨γ₁, hcont₁, h0₁, h1₁, hprop₁⟩ := hconnect w₁ hw₁n hw₁q hw₁_ne
      have hτ_inv : τ • w₂ = e₀ := by
        rw [hτ, smul_smul, show τ * τ = 1 by rcases hτ_pm with rfl | rfl <;> norm_num, one_smul]
      exact ⟨τ, γ₁, hτ_pm, hcont₁, h0₁, h1₁.trans hτ_inv.symm, hprop₁⟩
    by_cases hz₁_e : ∃ τ : ℝ, z₁ = τ • e₀
    · obtain ⟨τ₁, hτ₁⟩ := hz₁_e
      have hτ₁_pm := pm_one_of_smul_unit hz₁_norm he₀_norm hτ₁
      by_cases hz₂_e : ∃ τ : ℝ, z₂ = τ • e₀
      · obtain ⟨τ₂, hτ₂⟩ := hz₂_e
        have hτ₂_pm := pm_one_of_smul_unit hz₂_norm he₀_norm hτ₂
        have hσ_pm : τ₁ * τ₂ = 1 ∨ τ₁ * τ₂ = -1 := by
          rcases hτ₁_pm with rfl | rfl <;> rcases hτ₂_pm with rfl | rfl <;> simp
        have hz_eq : z₁ = (τ₁ * τ₂) • z₂ := by
          rw [hτ₁, hτ₂, smul_smul]; congr 1; rcases hτ₂_pm with rfl | rfl <;> ring
        exact ⟨τ₁ * τ₂, fun _ ↦ z₁, hσ_pm, continuous_const, rfl, hz_eq,
          fun _ _ ↦ ⟨hz₁_norm, hz₁_quad⟩⟩
      · obtain ⟨σ, γ₂, hσ, hcont₂, h0₂, h1₂, hprop₂⟩ :=
          hconnect_to_smul hz₂_norm hz₁_norm hz₂_quad hz₂_e hτ₁
        refine ⟨σ, fun t ↦ σ • γ₂ (1 - t), hσ, by fun_prop, ?_, by simp [h0₂], fun t ht ↦ ?_⟩
        · simp only [sub_zero, h1₂, smul_smul,
            show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_smul]
        · have hp := hprop₂ (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
          refine ⟨smul_pm_one_dot_self hσ hp.1, ?_⟩
          have hs : ∀ i : N, lam i * (σ • γ₂ (1 - t)) i ^ 2 =
              σ ^ 2 * (lam i * γ₂ (1 - t) i ^ 2) := fun i ↦ by
            simp only [Pi.smul_apply, smul_eq_mul]; ring
          simp_rw [hs, ← Finset.mul_sum, hp.2, mul_zero]
    · by_cases hz₂_e : ∃ τ : ℝ, z₂ = τ • e₀
      · obtain ⟨τ₂, hτ₂⟩ := hz₂_e
        exact hconnect_to_smul hz₁_norm hz₂_norm hz₁_quad hz₁_e hτ₂
      · obtain ⟨γ₁, hcont₁, h0₁, h1₁, hprop₁⟩ := hconnect z₁ hz₁_norm hz₁_quad hz₁_e
        obtain ⟨γ₂, hcont₂, h0₂, h1₂, hprop₂⟩ := hconnect z₂ hz₂_norm hz₂_quad hz₂_e
        let γ : ℝ → N → ℝ := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 - 2 * t)
        have hγ_cont : Continuous γ :=
          Continuous.if_le (hcont₁.comp (continuous_const.mul continuous_id))
            (hcont₂.comp (continuous_const.sub (continuous_const.mul continuous_id)))
            continuous_id continuous_const fun t ht ↦ by rw [ht]; norm_num [h1₁, h1₂]
        have hγ_1 : γ 1 = (1 : ℝ) • z₂ := by
          dsimp [γ]; rw [ite_eq_right (by norm_num)]; norm_num [h0₂]
        refine ⟨1, γ, Or.inl rfl, hγ_cont, by simp [γ, h0₁], hγ_1, fun t ht ↦ ?_⟩
        by_cases ht12 : t ≤ 1 / 2
        · have hγt : γ t = γ₁ (2 * t) := by dsimp [γ]; rw [ite_eq_left ht12]
          rw [hγt]; exact hprop₁ (2 * t) ⟨by linarith [ht.1], by linarith⟩
        · have hγt : γ t = γ₂ (2 - 2 * t) := by dsimp [γ]; rw [ite_eq_right ht12]
          rw [hγt]; exact hprop₂ (2 - 2 * t) ⟨by linarith [ht.2], by linarith [not_le.mp ht12]⟩
  · have hlam_ne : ∀ i : N, lam i ≠ 0 := fun i hi ↦
      hI₀ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let Ip : Finset N := Finset.univ.filter fun i ↦ 0 < lam i
    let Im : Finset N := Finset.univ.filter fun i ↦ lam i < 0
    have hdisj : Disjoint Ip Im := Finset.disjoint_filter.mpr fun i _ hp hm ↦ lt_asymm hp hm
    have hunion : Ip ∪ Im = Finset.univ := by
      ext i
      simp only [Ip, Im, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_gt_of_ne (Ne.symm (hlam_ne i))
    let projP (z : N → ℝ) : N → ℝ := fun i ↦ if i ∈ Ip then z i else 0
    let projM (z : N → ℝ) : N → ℝ := fun i ↦ if i ∈ Im then z i else 0
    let Pquad (v : N → ℝ) : ℝ := ∑ i ∈ Ip, lam i * v i ^ 2
    let Qquad (v : N → ℝ) : ℝ := ∑ i ∈ Im, (-lam i) * v i ^ 2
    have hsplit : ∀ z : N → ℝ, (∑ i : N, lam i * z i ^ 2 = 0) →
        Pquad (projP z) = Qquad (projM z) := fun z hz ↦ by
      have hsum : ∑ i ∈ Ip ∪ Im, lam i * z i ^ 2 = 0 := by rwa [hunion]
      rw [Finset.sum_union hdisj] at hsum
      have hP : ∑ i ∈ Ip, lam i * z i ^ 2 = Pquad (projP z) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [projP, hi]
      have hQ : ∑ i ∈ Im, lam i * z i ^ 2 = -Qquad (projM z) := by
        simp only [Qquad, projM, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      linarith
    have hproj_sum : ∀ z : N → ℝ, projP z + projM z = z := fun z ↦ by
      ext i
      rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ i) with hip | him
      · simp [projP, projM, hip, Finset.disjoint_left.mp hdisj hip]
      · simp [projP, projM, him, Finset.disjoint_right.mp hdisj him]
    have hproj_ne : ∀ z : N → ℝ, z ⬝ᵥ z = 1 → (∑ i : N, lam i * z i ^ 2 = 0) →
        projP z ≠ 0 ∧ projM z ≠ 0 ∧ 0 < Pquad (projP z) := by
      intro z hzn hzq
      have hpq := hsplit z hzq
      have hP_pos_of_ne : ∀ v : N → ℝ, (∀ i ∉ Ip, v i = 0) → v ≠ 0 → 0 < Pquad v := fun v ↦
        pos_weighted_sq_sum (S := Ip) fun j hj ↦ (Finset.mem_filter.mp hj).2
      have hQ_pos_of_ne : ∀ v : N → ℝ, (∀ i ∉ Im, v i = 0) → v ≠ 0 → 0 < Qquad v := fun v ↦
        pos_weighted_sq_sum (S := Im) fun j hj ↦ neg_pos.mpr (Finset.mem_filter.mp hj).2
      have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hzn
      have hp_ne : projP z ≠ 0 := fun hp0 ↦ by
        have hq0 : Qquad (projM z) = 0 := by rw [← hpq, hp0]; simp [Pquad]
        have hm0 : projM z = 0 := by
          by_contra hm_ne
          linarith [hQ_pos_of_ne (projM z) (fun i hi ↦ by simp [projM, hi]) hm_ne]
        apply hz_ne; rw [← hproj_sum z, hp0, hm0, add_zero]
      have hPpos : 0 < Pquad (projP z) :=
        hP_pos_of_ne (projP z) (fun i hi ↦ by simp [projP, hi]) hp_ne
      have hm_ne : projM z ≠ 0 := fun hm0 ↦ by
        have hq0 : Qquad (projM z) = 0 := by simp [Qquad, hm0]
        linarith
      exact ⟨hp_ne, hm_ne, hPpos⟩
    obtain ⟨hz₁p_ne, hz₁m_ne, hP₁_pos⟩ := hproj_ne z₁ hz₁_norm hz₁_quad
    obtain ⟨hz₂p_ne, hz₂m_ne, _⟩ := hproj_ne z₂ hz₂_norm hz₂_quad
    have hIp_ne : Ip.Nonempty := by
      by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      apply hz₁p_ne; ext i; simp [projP, hEmp]
    have hIm_ne : Im.Nonempty := by
      by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      apply hz₁m_ne; ext i; simp [projM, hEmp]
    have hbuild : ∀ (σ : ℝ) (pP pM : ℝ → N → ℝ),
        (σ = 1 ∨ σ = -1) → Continuous pP → Continuous pM →
        pP 0 = projP z₁ → pP 1 = σ • projP z₂ →
        pM 0 = projM z₁ → pM 1 = σ • projM z₂ →
        (∀ t ∈ Icc (0 : ℝ) 1, pP t ≠ 0 ∧ ∀ i ∉ Ip, pP t i = 0) →
        (∀ t ∈ Icc (0 : ℝ) 1, pM t ≠ 0 ∧ ∀ i ∉ Im, pM t i = 0) →
        ∃ (σ' : ℝ) (γ : ℝ → N → ℝ), (σ' = 1 ∨ σ' = -1) ∧ Continuous γ ∧
          γ 0 = z₁ ∧ γ 1 = σ' • z₂ ∧
          ∀ t ∈ Icc (0 : ℝ) 1, γ t ⬝ᵥ γ t = 1 ∧ ∑ i : N, lam i * (γ t i) ^ 2 = 0 := by
      intro σ pP pM hσ hpP_cont hpM_cont hpP0 hpP1 hpM0 hpM1 hpP_prop hpM_prop
      let α : ℝ → N → ℝ := fun t ↦
        Real.sqrt (Qquad (pM t)) • pP t + Real.sqrt (Pquad (pP t)) • pM t
      have hP_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Pquad (pP t) := fun t ht ↦
        pos_weighted_sq_sum (fun j hj ↦ (Finset.mem_filter.mp hj).2)
          (hpP_prop t ht).2 (hpP_prop t ht).1
      have hQ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Qquad (pM t) := fun t ht ↦
        pos_weighted_sq_sum (fun j hj ↦ neg_pos.mpr (Finset.mem_filter.mp hj).2)
          (hpM_prop t ht).2 (hpM_prop t ht).1
      have hα_cont : Continuous α := by dsimp [α, Pquad, Qquad]; fun_prop
      have hα_ne : ∀ t ∈ Icc (0 : ℝ) 1, α t ≠ 0 := fun t ht h0 ↦ by
        obtain ⟨i, hi, hpi⟩ := exists_mem_finset_ne_zero (hpP_prop t ht).2 (hpP_prop t ht).1
        have h0i := congr_fun h0 i
        simp only [α, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          (hpM_prop t ht).2 i (Finset.disjoint_left.mp hdisj hi), mul_zero, add_zero,
          Pi.zero_apply] at h0i
        rcases mul_eq_zero.mp h0i with hrt | hp0
        · exact (ne_of_gt (Real.sqrt_pos.mpr (hQ_pos t ht))) hrt
        · exact hpi hp0
      let γ₀ : ℝ → N → ℝ := fun t ↦ (Real.sqrt (α t ⬝ᵥ α t))⁻¹ • α t
      have hγ₀_cont : ContinuousOn γ₀ (Icc 0 1) :=
        continuousOn_normalize_dot hα_cont.continuousOn hα_ne
      let γ : ℝ → N → ℝ := fun t ↦ γ₀ (max 0 (min 1 t))
      have hnorm_smul_eq : ∀ {c : ℝ} {z : N → ℝ}, 0 < c → z ⬝ᵥ z = 1 →
          (Real.sqrt ((c • z) ⬝ᵥ (c • z)))⁻¹ • (c • z) = z := fun {c z} hc hz ↦ by
        have hdot : (c • z) ⬝ᵥ (c • z) = c ^ 2 := by
          simp [smul_dotProduct, dotProduct_smul, hz, sq]
        rw [hdot, Real.sqrt_sq hc.le, smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
      refine ⟨σ, γ, hσ, clamp_continuousOn_to_continuous hγ₀_cont, ?_, ?_, fun t ht ↦ ?_⟩
      · have h0eq : α 0 = Real.sqrt (Pquad (projP z₁)) • z₁ := by
          dsimp [α]; rw [hpP0, hpM0, hsplit z₁ hz₁_quad, ← smul_add, hproj_sum]
        rw [show γ 0 = γ₀ 0 by simp [γ]]; dsimp [γ₀]; rw [h0eq]
        exact hnorm_smul_eq (Real.sqrt_pos.mpr hP₁_pos) hz₁_norm
      · have hσ_sq := pm_one_sq hσ
        have hpq2 : Pquad (σ • projP z₂) = Qquad (σ • projM z₂) := by
          have hP2 : Pquad (σ • projP z₂) = Pquad (projP z₂) := by
            simp only [Pquad, Pi.smul_apply, smul_eq_mul, mul_pow, hσ_sq, one_mul]
          have hQ2 : Qquad (σ • projM z₂) = Qquad (projM z₂) := by
            simp only [Qquad, Pi.smul_apply, smul_eq_mul, mul_pow, hσ_sq, one_mul]
          rw [hP2, hQ2, hsplit z₂ hz₂_quad]
        have h1eq : α 1 = Real.sqrt (Pquad (σ • projP z₂)) • (σ • z₂) := by
          dsimp [α]; rw [hpP1, hpM1, hpq2, ← smul_add, ← smul_add, hproj_sum]
        have hP2_pos : 0 < Pquad (σ • projP z₂) := by
          rw [← hpP1]; exact hP_pos 1 ⟨zero_le_one, le_rfl⟩
        rw [show γ 1 = γ₀ 1 by simp [γ]]; dsimp [γ₀]; rw [h1eq]
        exact hnorm_smul_eq (Real.sqrt_pos.mpr hP2_pos) (smul_pm_one_dot_self hσ hz₂_norm)
      · have hclamp : max 0 (min 1 t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]
        rw [show γ t = γ₀ t by simp [γ, hclamp]]
        refine ⟨normalize_dot_self (hα_ne t ht), ?_⟩
        have hterm : ∀ i : N, lam i * α t i ^ 2 =
            if i ∈ Ip then Qquad (pM t) * (lam i * pP t i ^ 2)
            else Pquad (pP t) * (lam i * pM t i ^ 2) := fun i ↦ by
          rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ i) with hip | him
          · rw [ite_eq_left hip]
            simp only [α, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              (hpM_prop t ht).2 i (Finset.disjoint_left.mp hdisj hip), mul_zero, add_zero]
            rw [mul_pow, Real.sq_sqrt (hQ_pos t ht).le]; ring
          · have hnot : i ∉ Ip := Finset.disjoint_right.mp hdisj him
            rw [ite_eq_right hnot]
            simp only [α, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              (hpP_prop t ht).2 i hnot, mul_zero, zero_add]
            rw [mul_pow, Real.sq_sqrt (hP_pos t ht).le]; ring
        have hα_quad : ∑ i : N, lam i * α t i ^ 2 = 0 := by
          simp_rw [hterm]
          rw [← hunion, Finset.sum_union hdisj,
            Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi,
            Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.disjoint_right.mp hdisj hi)]
          dsimp [Pquad, Qquad]
          simp only [← Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
          ring
        have hscale : ∀ i : N, lam i * (γ₀ t i) ^ 2 =
            (Real.sqrt (α t ⬝ᵥ α t))⁻¹ ^ 2 * (lam i * (α t i) ^ 2) := fun i ↦ by
          simp only [γ₀, Pi.smul_apply, smul_eq_mul]; ring
        simp_rw [hscale, ← Finset.mul_sum, hα_quad, mul_zero]
    by_cases hIp2 : 2 ≤ Ip.card
    · by_cases hIm2 : 2 ≤ Im.card
      · obtain ⟨pP, hpP_cont, hpP0, hpP1, hpP_prop⟩ :=
          exists_continuous_nonzero_path_of_two_le hIp2 hz₁p_ne hz₂p_ne
            (fun i hi ↦ by simp [projP, hi]) (fun i hi ↦ by simp [projP, hi])
        obtain ⟨pM, hpM_cont, hpM0, hpM1, hpM_prop⟩ :=
          exists_continuous_nonzero_path_of_two_le hIm2 hz₁m_ne hz₂m_ne
            (fun i hi ↦ by simp [projM, hi]) (fun i hi ↦ by simp [projM, hi])
        exact hbuild 1 pP pM (Or.inl rfl) hpP_cont hpM_cont hpP0 (by simpa using hpP1)
          hpM0 (by simpa using hpM1) hpP_prop hpM_prop
      · have hIm1 : Im.card = 1 := by have := hIm_ne.card_pos; omega
        obtain ⟨σ, γ, hσ, hcont, h0, h1, hprop⟩ :=
          exists_path_diag_quad_zero_of_one_pos hcard (-lam)
            (fun i h ↦ hlam_ne i (neg_eq_zero.mp h))
            Im Ip (by ext i; simp [Im]) (by ext i; simp [Ip]) hIm1 hz₁_norm hz₂_norm
            (by simp [neg_mul, Finset.sum_neg_distrib, hz₁_quad])
            (by simp [neg_mul, Finset.sum_neg_distrib, hz₂_quad])
            (fun σ pM pP hσ hpM hpP hpM0 hpM1 hpP0 hpP1 hpM_prop hpP_prop ↦ by
              obtain ⟨σ', γ, hσ', hc, h0', h1', hp⟩ :=
                hbuild σ pP pM hσ hpP hpM hpP0 hpP1 hpM0 hpM1 hpP_prop hpM_prop
              refine ⟨σ', γ, hσ', hc, h0', h1', fun t ht ↦ ⟨(hp t ht).1, ?_⟩⟩
              simp [neg_mul, Finset.sum_neg_distrib, (hp t ht).2])
        refine ⟨σ, γ, hσ, hcont, h0, h1, fun t ht ↦ ⟨(hprop t ht).1, ?_⟩⟩
        have hq := (hprop t ht).2
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_eq_zero] at hq
        exact hq
    · have hIp1 : Ip.card = 1 := by have := hIp_ne.card_pos; omega
      exact exists_path_diag_quad_zero_of_one_pos hcard lam hlam_ne Ip Im rfl rfl hIp1
        hz₁_norm hz₂_norm hz₁_quad hz₂_quad hbuild

private lemma quad_shift_id {N : Type*} [Fintype N] [DecidableEq N] {M : Matrix N N ℝ} {c : ℝ}
    {w : N → ℝ} (hw : w ⬝ᵥ w = 1) :
    w ⬝ᵥ (M - c • (1 : Matrix N N ℝ)) *ᵥ w = w ⬝ᵥ M *ᵥ w - c := by
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hw, mul_one]

private lemma quad_lin_comb {N : Type*} [Fintype N] {M₁ M₂ : Matrix N N ℝ} {c₁ c₂ : ℝ} {w : N → ℝ} :
    w ⬝ᵥ (c₁ • M₁ + c₂ • M₂) *ᵥ w = c₁ * (w ⬝ᵥ M₁ *ᵥ w) + c₂ * (w ⬝ᵥ M₂ *ᵥ w) := by
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

private lemma exists_sphere_quadFormPair_root {N : Type*} [Fintype N]
    {A B : Matrix N N ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (hcard : 3 ≤ Fintype.card N)
    {p₁ p₂ : ℝ × ℝ} {w₁ w₂ : N → ℝ}
    (hw₁_n : w₁ ⬝ᵥ w₁ = 1) (hw₁_A : w₁ ⬝ᵥ A *ᵥ w₁ = p₁.1) (hw₁_B : w₁ ⬝ᵥ B *ᵥ w₁ = p₁.2)
    (hw₂_n : w₂ ⬝ᵥ w₂ = 1) (hw₂_A : w₂ ⬝ᵥ A *ᵥ w₂ = p₂.1) (hw₂_B : w₂ ⬝ᵥ B *ᵥ w₂ = p₂.2)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hp_ne : p₁ ≠ p₂) :
    ∃ w : N → ℝ, w ⬝ᵥ w = 1 ∧
      w ⬝ᵥ A *ᵥ w = (a • p₁ + b • p₂).1 ∧ w ⬝ᵥ B *ᵥ w = (a • p₁ + b • p₂).2 := by
  classical
  let p : ℝ × ℝ := a • p₁ + b • p₂
  let d₁ : ℝ := p₁.1 - p₂.1
  let d₂ : ℝ := p₁.2 - p₂.2
  have hd_pos : 0 < d₁ ^ 2 + d₂ ^ 2 := by
    by_contra! hle
    apply hp_ne
    ext <;> nlinarith [sq_nonneg d₁, sq_nonneg d₂]
  let M₁ : Matrix N N ℝ := A - p.1 • (1 : Matrix N N ℝ)
  let M₂ : Matrix N N ℝ := B - p.2 • (1 : Matrix N N ℝ)
  let R₁ : Matrix N N ℝ := d₁ • M₁ + d₂ • M₂
  let R₂ : Matrix N N ℝ := (-d₂) • M₁ + d₁ • M₂
  have hR₂_herm : R₂.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (((hA.sub (Matrix.isSymm_one.smul p.1)).smul (-d₂)).add
      ((hB.sub (Matrix.isSymm_one.smul p.2)).smul d₁))
  have hw₁_M₁ : w₁ ⬝ᵥ M₁ *ᵥ w₁ = b * d₁ := by
    rw [quad_shift_id hw₁_n, hw₁_A]; dsimp [p, d₁]; rw [show a = 1 - b by linarith]; ring
  have hw₁_M₂ : w₁ ⬝ᵥ M₂ *ᵥ w₁ = b * d₂ := by
    rw [quad_shift_id hw₁_n, hw₁_B]; dsimp [p, d₂]; rw [show a = 1 - b by linarith]; ring
  have hw₂_M₁ : w₂ ⬝ᵥ M₁ *ᵥ w₂ = -a * d₁ := by
    rw [quad_shift_id hw₂_n, hw₂_A]; dsimp [p, d₁]; rw [show b = 1 - a by linarith]; ring
  have hw₂_M₂ : w₂ ⬝ᵥ M₂ *ᵥ w₂ = -a * d₂ := by
    rw [quad_shift_id hw₂_n, hw₂_B]; dsimp [p, d₂]; rw [show b = 1 - a by linarith]; ring
  have hw₁_R₂ : w₁ ⬝ᵥ R₂ *ᵥ w₁ = 0 := by rw [quad_lin_comb, hw₁_M₁, hw₁_M₂]; ring
  have hw₂_R₂ : w₂ ⬝ᵥ R₂ *ᵥ w₂ = 0 := by rw [quad_lin_comb, hw₂_M₁, hw₂_M₂]; ring
  have hw₁_R₁ : w₁ ⬝ᵥ R₁ *ᵥ w₁ = b * (d₁ ^ 2 + d₂ ^ 2) := by
    rw [quad_lin_comb, hw₁_M₁, hw₁_M₂]; ring
  have hw₂_R₁ : w₂ ⬝ᵥ R₁ *ᵥ w₂ = -(a * (d₁ ^ 2 + d₂ ^ 2)) := by
    rw [quad_lin_comb, hw₂_M₁, hw₂_M₂]; ring
  let U : Matrix N N ℝ := (hR₂_herm.eigenvectorUnitary : Matrix N N ℝ)
  have hU_orth : Uᵀ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hR₂_herm.eigenvectorUnitary
  have hUU_orth : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hR₂_herm.eigenvectorUnitary
  have hU_diag : Uᵀ * R₂ * U = Matrix.diagonal hR₂_herm.eigenvalues := by
    have h := hR₂_herm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h
  have hU_dot : ∀ z : N → ℝ, (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = z ⬝ᵥ z := fun z ↦ by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU_orth, Matrix.vecMul_one]
  have hUt_dot : ∀ w : N → ℝ, (Uᵀ *ᵥ w) ⬝ᵥ (Uᵀ *ᵥ w) = w ⬝ᵥ w := fun w ↦ by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.transpose_transpose, hUU_orth,
      Matrix.vecMul_one]
  have hU_quad : ∀ z : N → ℝ, (U *ᵥ z) ⬝ᵥ R₂ *ᵥ (U *ᵥ z) =
      ∑ i : N, hR₂_herm.eigenvalues i * z i ^ 2 := fun z ↦ by
    calc (U *ᵥ z) ⬝ᵥ R₂ *ᵥ (U *ᵥ z)
        = z ⬝ᵥ (Uᵀ * R₂ * U) *ᵥ z := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
              Matrix.mulVec_mulVec]
      _ = z ⬝ᵥ Matrix.diagonal hR₂_herm.eigenvalues *ᵥ z := by rw [hU_diag]
      _ = ∑ i : N, hR₂_herm.eigenvalues i * z i ^ 2 := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
  let z₁ : N → ℝ := Uᵀ *ᵥ w₁
  let z₂ : N → ℝ := Uᵀ *ᵥ w₂
  have hz₁_back : U *ᵥ z₁ = w₁ := by
    dsimp [z₁]; rw [Matrix.mulVec_mulVec, hUU_orth, Matrix.one_mulVec]
  have hz₂_back : U *ᵥ z₂ = w₂ := by
    dsimp [z₂]; rw [Matrix.mulVec_mulVec, hUU_orth, Matrix.one_mulVec]
  have hz₁_n : z₁ ⬝ᵥ z₁ = 1 := by rw [hUt_dot, hw₁_n]
  have hz₂_n : z₂ ⬝ᵥ z₂ = 1 := by rw [hUt_dot, hw₂_n]
  have hz₁_q : ∑ i : N, hR₂_herm.eigenvalues i * z₁ i ^ 2 = 0 := by
    rw [← hU_quad z₁, hz₁_back, hw₁_R₂]
  have hz₂_q : ∑ i : N, hR₂_herm.eigenvalues i * z₂ i ^ 2 = 0 := by
    rw [← hU_quad z₂, hz₂_back, hw₂_R₂]
  obtain ⟨σ, γ, hσ, hγ_cont, hγ0, hγ1, hγ_prop⟩ :=
    exists_continuous_path_diagonal_quad_zero hcard hR₂_herm.eigenvalues hz₁_n hz₂_n hz₁_q hz₂_q
  let η : ℝ → N → ℝ := fun t ↦ U *ᵥ γ t
  let g : ℝ → ℝ := fun t ↦ η t ⬝ᵥ R₁ *ᵥ η t
  have hg_cont : Continuous g := by dsimp [g, η, dotProduct, Matrix.mulVec]; fun_prop
  have hg0 : g 0 = b * (d₁ ^ 2 + d₂ ^ 2) := by simp only [g, η, hγ0, hz₁_back, hw₁_R₁]
  have hg1 : g 1 = -(a * (d₁ ^ 2 + d₂ ^ 2)) := by
    have hη1 : η 1 = σ • w₂ := by simp only [η, hγ1, Matrix.mulVec_smul, hz₂_back]
    have hval : (σ • w₂) ⬝ᵥ R₁ *ᵥ (σ • w₂) = σ ^ 2 * (w₂ ⬝ᵥ R₁ *ᵥ w₂) := by
      simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    rw [show g 1 = η 1 ⬝ᵥ R₁ *ᵥ η 1 from rfl, hη1, hval, pm_one_sq hσ, one_mul, hw₂_R₁]
  have hg_zero_mem : (0 : ℝ) ∈ Icc (g 1) (g 0) :=
    ⟨by rw [hg1]; nlinarith [ha, hd_pos], by rw [hg0]; nlinarith [hb, hd_pos]⟩
  obtain ⟨tStar, htStar, hg_eq⟩ :=
    intermediate_value_Icc' zero_le_one hg_cont.continuousOn hg_zero_mem
  have hwStar_n : η tStar ⬝ᵥ η tStar = 1 := by
    rw [show η tStar = U *ᵥ γ tStar from rfl, hU_dot, (hγ_prop tStar htStar).1]
  have hwStar_R₁ : η tStar ⬝ᵥ R₁ *ᵥ η tStar = 0 := hg_eq
  have hwStar_R₂ : η tStar ⬝ᵥ R₂ *ᵥ η tStar = 0 := by
    rw [show η tStar = U *ᵥ γ tStar from rfl, hU_quad, (hγ_prop tStar htStar).2]
  obtain ⟨wStar, hwStar_eq⟩ : ∃ w : N → ℝ, w = η tStar := ⟨η tStar, rfl⟩
  rw [← hwStar_eq] at hwStar_n hwStar_R₁ hwStar_R₂
  have hsolve : ∀ x y : ℝ, d₁ * x + d₂ * y = 0 → (-d₂) * x + d₁ * y = 0 → x = 0 ∧ y = 0 :=
    fun x y h1 h2 ↦ by
      have hx : (d₁ ^ 2 + d₂ ^ 2) * x = 0 := by
        calc (d₁ ^ 2 + d₂ ^ 2) * x = d₁ * (d₁ * x + d₂ * y) - d₂ * ((-d₂) * x + d₁ * y) := by ring
          _ = 0 := by rw [h1, h2]; ring
      have hy : (d₁ ^ 2 + d₂ ^ 2) * y = 0 := by
        calc (d₁ ^ 2 + d₂ ^ 2) * y = d₂ * (d₁ * x + d₂ * y) + d₁ * ((-d₂) * x + d₁ * y) := by ring
          _ = 0 := by rw [h1, h2]; ring
      exact ⟨(mul_eq_zero.mp hx).resolve_left (ne_of_gt hd_pos),
        (mul_eq_zero.mp hy).resolve_left (ne_of_gt hd_pos)⟩
  have hlin1 : d₁ * (wStar ⬝ᵥ M₁ *ᵥ wStar) + d₂ * (wStar ⬝ᵥ M₂ *ᵥ wStar) = 0 :=
    quad_lin_comb.symm.trans hwStar_R₁
  have hlin2 : (-d₂) * (wStar ⬝ᵥ M₁ *ᵥ wStar) + d₁ * (wStar ⬝ᵥ M₂ *ᵥ wStar) = 0 :=
    quad_lin_comb.symm.trans hwStar_R₂
  obtain ⟨hwStar_M₁, hwStar_M₂⟩ := hsolve _ _ hlin1 hlin2
  have hwStar_A : wStar ⬝ᵥ A *ᵥ wStar = p.1 := by
    have hM := quad_shift_id (M := A) (c := p.1) hwStar_n
    linarith
  have hwStar_B : wStar ⬝ᵥ B *ᵥ wStar = p.2 := by
    have hM := quad_shift_id (M := B) (c := p.2) hwStar_n
    linarith
  exact ⟨wStar, hwStar_n, hwStar_A, hwStar_B⟩

/-- **Brickman's Theorem**: for any two symmetric matrices `A, B : Matrix N N ℝ` with
`3 ≤ Fintype.card N`, the spherical joint range
`{(w ⬝ᵥ A *ᵥ w, w ⬝ᵥ B *ᵥ w) | w ⬝ᵥ w = 1}` is convex in `ℝ × ℝ`. -/
theorem convex_sphere_quadFormPair {N : Type*} [Fintype N]
    {A B : Matrix N N ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (hcard : 3 ≤ Fintype.card N) :
    Convex ℝ {p : ℝ × ℝ | ∃ w : N → ℝ, w ⬝ᵥ w = 1 ∧ w ⬝ᵥ A *ᵥ w = p.1 ∧ w ⬝ᵥ B *ᵥ w = p.2} := by
  rintro p₁ ⟨w₁, hw₁_n, hw₁_A, hw₁_B⟩ p₂ ⟨w₂, hw₂_n, hw₂_A, hw₂_B⟩ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_smul, zero_add, one_smul]
    exact ⟨w₂, hw₂_n, hw₂_A, hw₂_B⟩
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    rw [ha1, zero_smul, add_zero, one_smul]
    exact ⟨w₁, hw₁_n, hw₁_A, hw₁_B⟩
  by_cases hp_eq : p₁ = p₂
  · rw [hp_eq]
    have hsm : a • p₂ + b • p₂ = p₂ := by rw [← add_smul, hab, one_smul]
    rw [hsm]
    exact ⟨w₂, hw₂_n, hw₂_A, hw₂_B⟩
  exact exists_sphere_quadFormPair_root hA hB hcard hw₁_n hw₁_A hw₁_B hw₂_n hw₂_A hw₂_B
    ha_pos hb_pos hab hp_eq

/-- Non-degenerate witness for `convex_sphere_quadFormPair`: two non-diagonal, linearly
independent symmetric `3 × 3` matrices whose spherical joint range is convex and contains two
distinct points together with their midpoint. -/
theorem exists_brickman_sphere_pair_witness :
    ∃ (A B : Matrix (Fin 3) (Fin 3) ℝ),
      A.IsSymm ∧ B.IsSymm ∧
      (∀ d : Fin 3 → ℝ, A ≠ Matrix.diagonal d) ∧
      (∀ d : Fin 3 → ℝ, B ≠ Matrix.diagonal d) ∧
      LinearIndependent ℝ ![A, B] ∧
      let S : Set (ℝ × ℝ) :=
        {p | ∃ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 ∧ w ⬝ᵥ A *ᵥ w = p.1 ∧ w ⬝ᵥ B *ᵥ w = p.2}
      Convex ℝ S ∧
      ∃ (w₁ w₂ : Fin 3 → ℝ),
        w₁ ⬝ᵥ w₁ = 1 ∧ w₂ ⬝ᵥ w₂ = 1 ∧
        (w₁ ⬝ᵥ A *ᵥ w₁, w₁ ⬝ᵥ B *ᵥ w₁) ≠ (w₂ ⬝ᵥ A *ᵥ w₂, w₂ ⬝ᵥ B *ᵥ w₂) ∧
        ((1 / 2 : ℝ) • (w₁ ⬝ᵥ A *ᵥ w₁, w₁ ⬝ᵥ B *ᵥ w₁) +
          (1 / 2 : ℝ) • (w₂ ⬝ᵥ A *ᵥ w₂, w₂ ⬝ᵥ B *ᵥ w₂)) ∈ S := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]
  let B : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, 1], ![0, 0, 0], ![1, 0, 0]]
  have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA_ndiag : ∀ d : Fin 3 → ℝ, A ≠ Matrix.diagonal d := fun d h ↦ by
    simpa [A] using congr_fun (congr_fun h 0) 1
  have hB_ndiag : ∀ d : Fin 3 → ℝ, B ≠ Matrix.diagonal d := fun d h ↦ by
    simpa [B] using congr_fun (congr_fun h 0) 2
  have hlin : LinearIndependent ℝ ![A, B] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h01 : (∑ k : Fin 2, g k • ![A, B] k) 0 1 = 0 := congr_fun (congr_fun hg 0) 1
    have h02 : (∑ k : Fin 2, g k • ![A, B] k) 0 2 = 0 := congr_fun (congr_fun hg 0) 2
    rw [Fin.sum_univ_two] at h01 h02
    change g 0 * A 0 1 + g 1 * B 0 1 = 0 at h01
    change g 0 * A 0 2 + g 1 * B 0 2 = 0 at h02
    norm_num [A, B] at h01 h02
    fin_cases i
    · exact h01
    · exact h02
  have hconv := convex_sphere_quadFormPair hA hB (by simp)
  let s : ℝ := 1 / Real.sqrt 2
  have hs2 : s * s = 1 / 2 := by
    dsimp [s]; rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (by norm_num)]
  let w₁ : Fin 3 → ℝ := ![s, s, 0]
  let w₂ : Fin 3 → ℝ := ![s, 0, s]
  have hw₁_n : w₁ ⬝ᵥ w₁ = 1 := by simp [w₁, dotProduct, Fin.sum_univ_three]; linarith
  have hw₂_n : w₂ ⬝ᵥ w₂ = 1 := by simp [w₂, dotProduct, Fin.sum_univ_three]; linarith
  have hw₁_A : w₁ ⬝ᵥ A *ᵥ w₁ = 1 := by
    simp [w₁, A, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; linarith
  have hw₁_B : w₁ ⬝ᵥ B *ᵥ w₁ = 0 := by simp [w₁, B, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  have hw₂_A : w₂ ⬝ᵥ A *ᵥ w₂ = 0 := by simp [w₂, A, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  have hw₂_B : w₂ ⬝ᵥ B *ᵥ w₂ = 1 := by
    simp [w₂, B, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; linarith
  have hp_ne : (w₁ ⬝ᵥ A *ᵥ w₁, w₁ ⬝ᵥ B *ᵥ w₁) ≠ (w₂ ⬝ᵥ A *ᵥ w₂, w₂ ⬝ᵥ B *ᵥ w₂) := by
    rw [hw₁_A, hw₁_B, hw₂_A, hw₂_B]; norm_num
  exact ⟨A, B, hA, hB, hA_ndiag, hB_ndiag, hlin, hconv, w₁, w₂, hw₁_n, hw₂_n, hp_ne,
    hconv ⟨w₁, hw₁_n, rfl, rfl⟩ ⟨w₂, hw₂_n, rfl, rfl⟩ (by norm_num) (by norm_num) (by norm_num)⟩

end Brickman

end

end Papers.arxiv_2206_00618
