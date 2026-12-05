module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Casadio Tarabusi, Massimo A.
   Picardello, "Spherical functions and spectrum of the Laplacian on semi-homogeneous trees",
   arXiv:2208.00910, https://arxiv.org/abs/2208.00910, DOI:
   https://doi.org/10.1007/s11118-025-10244-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00910.GreenKernelAndSubdivision
public import Papers.arxiv_2208_00910.SphericalLpBehavior
public import Papers.arxiv_2208_00910.ResolventSeries
public import Papers.arxiv_2208_00910.SphericalFunctions
public import Papers.arxiv_2208_00910.GeneralizedHittingAsymptotics
public import Papers.arxiv_2208_00910.GeneralizedHitting
public import Papers.arxiv_2208_00910.RadialWalk
public import PaperLib.Combinatorics.SimpleGraph.SemiHomogeneousTree

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# $\ell^2$-Spectral Bands of $\mu_1$ via Weyl Sequences

Formalization of the $\ell^2$ spectral inclusion
`[-b, -a] ∪ {0} ∪ [a, b] ⊆ spectrum ℂ (laplacianCLM h 2)`
and exact equality (`cor:0_is_in_the_l^2_spectrum`, `theo:the_spectrum_of_M1` at `p = 2`) using
truncated spherical-function Weyl sequences on semi-homogeneous trees.

## Source correspondence

`ArxiV-Semihomogeneous_spectra_2022-12-18.tex`:
Section 9 (`theo:the_spectrum_of_M1`, `p = 2` Weyl truncation argument).
-/

public section

namespace Papers.arxiv_2208_00910

open SimpleGraph Filter Topology
open scoped ENNReal NNReal

section WeylBandSpectrum

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}

private lemma one_lt_qmean {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus) :
    1 < qmean qPlus qMinus := by
  rw [qmean_def, Real.lt_sqrt zero_le_one, one_pow]
  exact_mod_cast lt_of_lt_of_le hp (Nat.le_mul_of_pos_right qPlus (zero_lt_one.trans hm))

private lemma bandInner_lt_bandOuter {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) :
    bandInner qPlus qMinus < bandOuter qPlus qMinus := by
  rw [bandInner_def, bandOuter_def]
  refine div_lt_div_of_pos_right ?_ (Real.sqrt_pos.mpr (by positivity))
  have hsp : 0 < Real.sqrt (qPlus : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
  have hsm : 0 < Real.sqrt (qMinus : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

private lemma norm_radialCoeff_band_le {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    {γ : ℂ} (hγ : γ ≠ 0) (hBn : ‖hitProdB qPlus qMinus γ‖ = 1)
    (hBsq : hitProdB qPlus qMinus γ ^ 2 ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖radialCoeff qPlus qMinus γ n‖ ≤
      C * ((qmean qPlus qMinus)⁻¹) ^ (n / 2) := by
  have hq0 := qmean_pos hp hm
  have hmul := hitProdB_mul_tilde hp hm γ
  have hBtn : ‖hitProdBTilde qPlus qMinus γ‖ = 1 := by
    have := congrArg norm hmul; rw [norm_mul, hBn, one_mul, norm_one] at this; exact this
  set C₁ := max ‖spherKappa qPlus qMinus γ true‖ ‖spherKappa qPlus qMinus γ false‖
  set C₂ := max ‖spherKappaTilde qPlus qMinus γ true‖ ‖spherKappaTilde qPlus qMinus γ false‖
  refine ⟨C₁ + C₂, by positivity, fun n ↦ ?_⟩
  rw [radialCoeff_eq_nondegenerate hp hm hγ hBsq n]
  have h1 : ‖spherKappa qPlus qMinus γ (decide (Even n))‖ ≤ C₁ := by
    cases decide (Even n) <;> [exact le_max_right _ _; exact le_max_left _ _]
  have h2 : ‖spherKappaTilde qPlus qMinus γ (decide (Even n))‖ ≤ C₂ := by
    cases decide (Even n) <;> [exact le_max_right _ _; exact le_max_left _ _]
  have hn1 : ‖(hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) ^ (n / 2)‖ =
      ((qmean qPlus qMinus)⁻¹) ^ (n / 2) := by
    rw [norm_pow, norm_div, hBn, Complex.norm_real, Real.norm_of_nonneg hq0.le, one_div]
  have hn2 : ‖(hitProdBTilde qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) ^ (n / 2)‖ =
      ((qmean qPlus qMinus)⁻¹) ^ (n / 2) := by
    rw [norm_pow, norm_div, hBtn, Complex.norm_real, Real.norm_of_nonneg hq0.le, one_div]
  calc ‖_ + _‖ ≤ ‖spherKappa qPlus qMinus γ (decide (Even n)) *
            (hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) ^ (n / 2)‖ +
          ‖spherKappaTilde qPlus qMinus γ (decide (Even n)) *
            (hitProdBTilde qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) ^ (n / 2)‖ := norm_add_le _ _
    _ = ‖spherKappa qPlus qMinus γ (decide (Even n))‖ * ((qmean qPlus qMinus)⁻¹) ^ (n / 2) +
          ‖spherKappaTilde qPlus qMinus γ (decide (Even n))‖ *
            ((qmean qPlus qMinus)⁻¹) ^ (n / 2) := by rw [norm_mul, norm_mul, hn1, hn2]
    _ ≤ (C₁ + C₂) * ((qmean qPlus qMinus)⁻¹) ^ (n / 2) := by
        rw [add_mul]; exact add_le_add (by gcongr) (by gcongr)

/-- Every interior point of the real bands `(-b, -a) ∪ (a, b)` belongs to
`spectrum ℂ (laplacianCLM h 2)` via truncated spherical-function Weyl sequences. -/
theorem mem_spectrum_laplacianCLM_two_of_mem_band_Ioo
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus) (hm : 1 < qMinus) {γ : ℝ}
    (hγ : |γ| ∈ Set.Ioo (bandInner qPlus qMinus) (bandOuter qPlus qMinus)) :
    (γ : ℂ) ∈ spectrum ℂ (laplacianCLM h 2) := by
  classical
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hqm_gt1 : 1 < qmean qPlus qMinus := one_lt_qmean hp hm
  have hqm_pos : 0 < qmean qPlus qMinus := zero_lt_one.trans hqm_gt1
  have hγ_abs_pos : 0 < |γ| := lt_of_le_of_lt (bandInner_nonneg qPlus qMinus) hγ.1
  have hγ_ne : γ ≠ 0 := abs_pos.mp hγ_abs_pos
  have hγc_ne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_ne
  have hIcc : |γ| ∈ Set.Icc (bandInner qPlus qMinus) (bandOuter qPlus qMinus) :=
    ⟨hγ.1.le, hγ.2.le⟩
  have hBn : ‖hitProdB qPlus qMinus (γ : ℂ)‖ = 1 :=
    (norm_hitProdB_eq_one_iff hp0 hm0).mpr ⟨rfl, by simpa using hIcc⟩
  have hBsq : hitProdB qPlus qMinus (γ : ℂ) ^ 2 ≠ 1 := by
    rw [hitProdB_sq_ne_one_iff hp0 hm0]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
      have hre := congrArg Complex.re heq <;> simp only [Complex.ofReal_re, Complex.neg_re] at hre
    · rw [hre, abs_of_nonneg (bandOuter_nonneg qPlus qMinus)] at hγ; exact hγ.2.ne rfl
    · rw [hre, abs_neg, abs_of_nonneg (bandOuter_nonneg qPlus qMinus)] at hγ; exact hγ.2.ne rfl
    · rw [hre, abs_of_nonneg (bandInner_nonneg qPlus qMinus)] at hγ; exact hγ.1.ne' rfl
    · rw [hre, abs_neg, abs_of_nonneg (bandInner_nonneg qPlus qMinus)] at hγ; exact hγ.1.ne' rfl
  obtain ⟨C, hC0, hCbd⟩ := norm_radialCoeff_band_le hp0 hm0 hγc_ne hBn hBsq
  rw [spectrum.mem_iff]; rintro ⟨u, hu⟩
  let R : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 := u⁻¹.val
  let C' : ℝ := (|γ| + qmean qPlus qMinus) * C
  have hC'0 : 0 ≤ C' := by dsimp [C']; positivity
  let K : ℝ := ((qPlus + 1 : ℕ) : ℝ) * ((qMinus : ℝ) + (qPlus : ℝ) * (qMinus : ℝ)) *
    C' ^ 2 * ((qmean qPlus qMinus) ^ 2)⁻¹
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hA_bd : ∀ k : ℕ, ∃ f : lp (fun _ : V ↦ ℂ) 2,
      (∀ v : V, G.dist o v ≤ 2 * (k + 1) → f v = sphericalFunc h (γ : ℂ) v) ∧
      ‖((algebraMap ℂ (lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) (γ : ℂ) -
        laplacianCLM h 2) f)‖ ^ 2 ≤ K := fun k ↦ by
    let N : ℕ := k + 1
    let ψ : V → ℂ := fun v ↦ if G.dist o v ≤ 2 * N then sphericalFunc h (γ : ℂ) v else 0
    have hψ_supp : ∀ v, v ∉ h.isTree.ballFinset o (2 * N) → ψ v = 0 := fun v hv ↦ by
      rw [h.isTree.mem_ballFinset_iff, G.vertexLength_def] at hv
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hle hv
    have hmem : Memℓp ψ 2 := (memℓp_gen_iff'' h2pos).mpr ⟨∑ v ∈ h.isTree.ballFinset o (2 * N),
      ‖ψ v‖ ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun s ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      calc ∑ v ∈ s, ‖ψ v‖ ^ 2
          = ∑ v ∈ s ∩ h.isTree.ballFinset o (2 * N), ‖ψ v‖ ^ 2 :=
            (Finset.sum_subset Finset.inter_subset_left fun v hv hn ↦ by
              simp [hψ_supp v fun hb ↦ hn (Finset.mem_inter.mpr ⟨hv, hb⟩)]).symm
        _ ≤ ∑ v ∈ h.isTree.ballFinset o (2 * N), ‖ψ v‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              fun _ _ _ ↦ sq_nonneg _⟩
    let f : lp (fun _ : V ↦ ℂ) 2 := ⟨ψ, hmem⟩
    let A := algebraMap ℂ (lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) (γ : ℂ) -
      laplacianCLM h 2
    have hAf_eval : ∀ v : V, A f v = (γ : ℂ) * ψ v - laplacianAvg G ψ v := fun v ↦ by
      dsimp [A]
      rw [sub_apply, ContinuousLinearMap.algebraMap_apply,
        lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        laplacianCLM_apply]
    have hAf_supp : ∀ v : V, G.dist o v ≠ 2 * N ∧ G.dist o v ≠ 2 * N + 1 → A f v = 0 :=
      fun v ⟨hne0, hne1⟩ ↦ by
      rw [hAf_eval v]
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have hle1 : G.dist o v + 1 ≤ 2 * N := by omega
        have hfv : ψ v = sphericalFunc h (γ : ℂ) v :=
          ite_eq_left_iff.mpr fun hn ↦ absurd (by omega) hn
        have hnb : ∀ w ∈ G.neighborFinset v, ψ w = sphericalFunc h (γ : ℂ) w := fun w hw ↦ by
          have hadj := (mem_neighborFinset G v w).mp hw
          have hdw : G.dist o w ≤ G.dist o v + 1 :=
            (h.isTree.connected.dist_triangle (v := v)).trans
              (by rw [dist_eq_one_iff_adj.mpr hadj])
          exact ite_eq_left_iff.mpr fun hn ↦ absurd (hdw.trans hle1) hn
        rw [hfv, laplacianAvg_def, Finset.sum_congr rfl hnb, ← laplacianAvg_def,
          isEigenfunction_sphericalFunc h hp.le hm.le (γ : ℂ) v, sub_self]
      · have hge2 : 2 * N + 2 ≤ G.dist o v := by omega
        have hfv : ψ v = 0 := ite_eq_right_iff.mpr fun hn ↦ by omega
        have hnb : ∑ w ∈ G.neighborFinset v, ψ w = 0 := Finset.sum_eq_zero fun w hw ↦ by
          have hadj := (mem_neighborFinset G v w).mp hw
          have hdw : G.dist o v ≤ G.dist o w + 1 :=
            (h.isTree.connected.dist_triangle (v := w)).trans
              (by rw [dist_eq_one_iff_adj.mpr hadj.symm])
          exact ite_eq_right_iff.mpr fun hn ↦ by omega
        rw [hfv, mul_zero, laplacianAvg_def, hnb, mul_zero, sub_zero]
    let Bshell : Finset V := h.isTree.levelFinset o (2 * N) ∪ h.isTree.levelFinset o (2 * N + 1)
    have hψ_bd : ∀ w : V, ‖ψ w‖ ≤ C * ((qmean qPlus qMinus)⁻¹) ^ (G.dist o w / 2) := fun w ↦ by
      dsimp [ψ]; split_ifs
      · rw [sphericalFunc_def]; exact hCbd (G.dist o w)
      · rw [norm_zero]; positivity
    have hpt : ∀ v ∈ Bshell, ‖A f v‖ ≤ C' * ((qmean qPlus qMinus)⁻¹) ^ N := fun v hv ↦ by
      have hdv_ge : 2 * N ≤ G.dist o v := by
        simp only [Bshell, Finset.mem_union, h.isTree.mem_levelFinset_iff] at hv
        rcases hv with h0 | h1 <;> omega
      have hnv : ‖(γ : ℂ) * ψ v‖ ≤ |γ| * C * ((qmean qPlus qMinus)⁻¹) ^ N := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hpow : ((qmean qPlus qMinus)⁻¹) ^ (G.dist o v / 2) ≤ ((qmean qPlus qMinus)⁻¹) ^ N :=
          pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hqm_gt1.le) (by omega)
        calc |γ| * ‖ψ v‖ ≤ |γ| * (C * ((qmean qPlus qMinus)⁻¹) ^ (G.dist o v / 2)) :=
              mul_le_mul_of_nonneg_left (hψ_bd v) (abs_nonneg _)
          _ ≤ |γ| * (C * ((qmean qPlus qMinus)⁻¹) ^ N) := by gcongr
          _ = |γ| * C * ((qmean qPlus qMinus)⁻¹) ^ N := by ring
      have hnb_bd : ∀ w ∈ G.neighborFinset v,
          ‖ψ w‖ ≤ qmean qPlus qMinus * C * ((qmean qPlus qMinus)⁻¹) ^ N := fun w hw ↦ by
        have hadj := (mem_neighborFinset G v w).mp hw
        have hdw : G.dist o v ≤ G.dist o w + 1 :=
          (h.isTree.connected.dist_triangle (v := w)).trans
            (by rw [dist_eq_one_iff_adj.mpr hadj.symm])
        have hdiv : k ≤ G.dist o w / 2 := by dsimp [N] at hdv_ge; omega
        have hpow : ((qmean qPlus qMinus)⁻¹) ^ (G.dist o w / 2) ≤ ((qmean qPlus qMinus)⁻¹) ^ k :=
          pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hqm_gt1.le) hdiv
        have hsc : qmean qPlus qMinus * ((qmean qPlus qMinus)⁻¹) ^ N =
            ((qmean qPlus qMinus)⁻¹) ^ k := by
          dsimp [N]; rw [pow_succ _ k]; field_simp [hqm_pos.ne']
        calc ‖ψ w‖ ≤ C * ((qmean qPlus qMinus)⁻¹) ^ (G.dist o w / 2) := hψ_bd w
          _ ≤ C * ((qmean qPlus qMinus)⁻¹) ^ k := by gcongr
          _ = qmean qPlus qMinus * C * ((qmean qPlus qMinus)⁻¹) ^ N := by rw [← hsc]; ring
      have havg_bd :
          ‖laplacianAvg G ψ v‖ ≤ qmean qPlus qMinus * C * ((qmean qPlus qMinus)⁻¹) ^ N := by
        rw [laplacianAvg_def, norm_mul, norm_inv, Complex.norm_natCast]
        have hdeg_pos : (0 : ℝ) < G.degree v := by
          rw [h.degree_eq_degAt_add_one]; exact_mod_cast Nat.succ_pos _
        calc ((G.degree v : ℝ))⁻¹ * ‖∑ w ∈ G.neighborFinset v, ψ w‖
            ≤ ((G.degree v : ℝ))⁻¹ * ∑ w ∈ G.neighborFinset v, ‖ψ w‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ ((G.degree v : ℝ))⁻¹ * ∑ _w ∈ G.neighborFinset v,
                (qmean qPlus qMinus * C * ((qmean qPlus qMinus)⁻¹) ^ N) := by
              gcongr with w hw; exact hnb_bd w hw
          _ = qmean qPlus qMinus * C * ((qmean qPlus qMinus)⁻¹) ^ N := by
              rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hdeg_pos.ne', one_mul]
      rw [hAf_eval v]
      calc ‖(γ : ℂ) * ψ v - laplacianAvg G ψ v‖
          ≤ ‖(γ : ℂ) * ψ v‖ + ‖laplacianAvg G ψ v‖ := norm_sub_le _ _
        _ ≤ |γ| * C * ((qmean qPlus qMinus)⁻¹) ^ N +
              qmean qPlus qMinus * C * ((qmean qPlus qMinus)⁻¹) ^ N := add_le_add hnv havg_bd
        _ = C' * ((qmean qPlus qMinus)⁻¹) ^ N := by dsimp [C']; ring
    have htsum : ‖A f‖ ^ 2 = ∑' v : V, ‖A f v‖ ^ 2 := by
      simpa using lp.norm_rpow_eq_tsum h2pos (A f)
    have hcard_le : (Bshell.card : ℝ) ≤ ((qPlus + 1 : ℕ) : ℝ) *
        ((qMinus : ℝ) + (qPlus : ℝ) * (qMinus : ℝ)) * (qmean qPlus qMinus ^ 2) ^ k := by
      have hc0 := h.card_levelFinset_two_mul_succ k
      have hc1 := h.card_levelFinset_two_mul_add_one (k + 1)
      have hqm2 : (qPlus : ℝ) * (qMinus : ℝ) = qmean qPlus qMinus ^ 2 :=
        (qmean_sq qPlus qMinus).symm
      calc (Bshell.card : ℝ) ≤
            ((h.isTree.levelFinset o (2 * N)).card : ℝ) +
              ((h.isTree.levelFinset o (2 * N + 1)).card : ℝ) := by
            exact_mod_cast Finset.card_union_le _ _
        _ = ((qPlus + 1 : ℕ) : ℝ) * (qmean qPlus qMinus ^ 2) ^ k * (qMinus : ℝ) +
              ((qPlus + 1 : ℕ) : ℝ) * (qmean qPlus qMinus ^ 2) ^ (k + 1) := by
            dsimp [N]; rw [hc0, hc1]; push_cast; rw [hqm2]
        _ = ((qPlus + 1 : ℕ) : ℝ) * ((qMinus : ℝ) + (qPlus : ℝ) * (qMinus : ℝ)) *
              (qmean qPlus qMinus ^ 2) ^ k := by
            rw [pow_succ _ k, ← hqm2]; ring
    have hAf_sq : ‖A f‖ ^ 2 ≤ K := by
      rw [htsum, tsum_eq_sum (s := Bshell) fun v hv ↦ by
        have hnot : G.dist o v ≠ 2 * N ∧ G.dist o v ≠ 2 * N + 1 := by
          simp only [Bshell, Finset.mem_union, h.isTree.mem_levelFinset_iff, not_or] at hv; exact hv
        simp [hAf_supp v hnot]]
      calc ∑ v ∈ Bshell, ‖A f v‖ ^ 2
          ≤ ∑ _v ∈ Bshell, (C' * ((qmean qPlus qMinus)⁻¹) ^ N) ^ 2 :=
            Finset.sum_le_sum fun v hv ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt v hv) 2
        _ = (Bshell.card : ℝ) * (C' ^ 2 * ((qmean qPlus qMinus ^ 2) ^ N)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_pow, ← inv_pow, ← pow_mul, mul_comm N 2,
              pow_mul, ← inv_pow]
        _ ≤ (((qPlus + 1 : ℕ) : ℝ) * ((qMinus : ℝ) + (qPlus : ℝ) * (qMinus : ℝ)) *
              (qmean qPlus qMinus ^ 2) ^ k) * (C' ^ 2 * ((qmean qPlus qMinus ^ 2) ^ N)⁻¹) := by
            gcongr
        _ = K := by
            dsimp [K, N]; rw [pow_succ _ k, mul_inv]
            field_simp [hqm_pos.ne', pow_ne_zero k (sq_pos_of_pos hqm_pos).ne']
    exact ⟨f, fun v hv ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hv hn, hAf_sq⟩
  have hmem_two : Memℓp (sphericalFunc h (γ : ℂ)) 2 := by
    refine (memℓp_gen_iff'' h2pos).mpr ⟨‖R‖ ^ 2 * K, by positivity, fun s ↦ ?_⟩
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    obtain ⟨f, hf_eq, hAf_sq⟩ := hA_bd (s.sup (G.dist o))
    have hf_sub : ∀ v ∈ s, sphericalFunc h (γ : ℂ) v = f v := fun v hv ↦
      (hf_eq v (le_trans (Finset.le_sup (f := G.dist o) hv) (by omega))).symm
    have hbound : ‖f‖ ≤ ‖R‖ * ‖(algebraMap ℂ (lp (fun _ : V ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : V ↦ ℂ) 2) (γ : ℂ) - laplacianCLM h 2) f‖ := by
      have hu' : (u : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) =
          algebraMap ℂ (lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) (γ : ℂ) -
            laplacianCLM h 2 := hu
      have hinv := congrArg (fun B : _ →L[ℂ] _ ↦ B f) u.inv_mul
      change (R ∘L (u : _)) f = f at hinv
      rw [ContinuousLinearMap.comp_apply, hu'] at hinv
      conv_lhs => rw [← hinv]
      exact R.le_opNorm _
    have hfsq : ‖f‖ ^ 2 ≤ ‖R‖ ^ 2 * K := by
      calc ‖f‖ ^ 2 ≤ (‖R‖ * ‖(algebraMap ℂ _ (γ : ℂ) - laplacianCLM h 2) f‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hbound 2
        _ = ‖R‖ ^ 2 * ‖(algebraMap ℂ _ (γ : ℂ) - laplacianCLM h 2) f‖ ^ 2 := mul_pow _ _ _
        _ ≤ ‖R‖ ^ 2 * K := mul_le_mul_of_nonneg_left hAf_sq (sq_nonneg _)
    have hsumm_f : Summable fun v : V ↦ ‖f v‖ ^ 2 := by
      simpa using (memℓp_gen_iff h2pos).mp (lp.memℓp f)
    calc ∑ v ∈ s, ‖sphericalFunc h (γ : ℂ) v‖ ^ 2 = ∑ v ∈ s, ‖f v‖ ^ 2 :=
          Finset.sum_congr rfl fun v hv ↦ by rw [hf_sub v hv]
      _ ≤ ∑' v : V, ‖f v‖ ^ 2 := hsumm_f.sum_le_tsum s fun _ _ ↦ sq_nonneg _
      _ = ‖f‖ ^ 2 := by simpa using (lp.norm_rpow_eq_tsum h2pos f).symm
      _ ≤ ‖R‖ ^ 2 * K := hfsq
  exact sphericalFunc_not_memℓp_two_of_ne_zero h hp hm hγc_ne hmem_two

/-- Every point of the real bands `[-b, -a] ∪ [a, b]` lies in `spectrum ℂ (laplacianCLM h 2)`. -/
theorem mem_spectrum_laplacianCLM_two_of_mem_band
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus) (hm : 1 < qMinus) {γ : ℝ}
    (hγ : |γ| ∈ Set.Icc (bandInner qPlus qMinus) (bandOuter qPlus qMinus)) :
    (γ : ℂ) ∈ spectrum ℂ (laplacianCLM h 2) := by
  have hab : bandInner qPlus qMinus < bandOuter qPlus qMinus :=
    bandInner_lt_bandOuter (by omega) (by omega)
  have hpos_spec : ∀ x : ℝ, x ∈ Set.Icc (bandInner qPlus qMinus) (bandOuter qPlus qMinus) →
      (x : ℂ) ∈ spectrum ℂ (laplacianCLM h 2) := fun x hx ↦ by
    have hx_cl : x ∈ closure (Set.Ioo (bandInner qPlus qMinus) (bandOuter qPlus qMinus)) := by
      rwa [closure_Ioo hab.ne]
    refine ((spectrum.isClosed (laplacianCLM h 2)).closure_subset_iff.mpr ?_)
      (image_closure_subset_closure_image Complex.continuous_ofReal
        (Set.mem_image_of_mem Complex.ofReal hx_cl))
    rintro _ ⟨t, ht, rfl⟩
    have ht_nonneg : 0 ≤ t := (bandInner_nonneg qPlus qMinus).trans ht.1.le
    exact mem_spectrum_laplacianCLM_two_of_mem_band_Ioo h hp hm
      (by rwa [abs_of_nonneg ht_nonneg])
  rcases le_total 0 γ with hge | hle
  · exact hpos_spec γ (by rwa [abs_of_nonneg hge] at hγ)
  · rw [mem_spectrum_laplacianCLM_neg_iff h 2, ← Complex.ofReal_neg]
    exact hpos_spec (-γ) (by rwa [abs_of_nonpos hle] at hγ)

/-- Exact `ℓ²`-spectrum of `laplacianCLM h 2` (`cor:0_is_in_the_l^2_spectrum`,
`theo:the_spectrum_of_M1`): `[-b, -a] ∪ {0} ∪ [a, b]` (where `0 ∈ [a, b]` when `q_+ = q_-`). -/
theorem spectrum_laplacianCLM_two_eq (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 < qPlus) (hm : 1 < qMinus) :
    spectrum ℂ (laplacianCLM h 2) =
      {γ : ℂ | γ.im = 0 ∧ |γ.re| ∈ Set.Icc (bandInner qPlus qMinus) (bandOuter qPlus qMinus)} ∪
        {0} := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  refine Set.Subset.antisymm ?_ ?_
  · refine (spectrum_laplacianCLM_subset h hp hm 2).trans ?_
    rintro γ (hsq | rfl)
    · left
      change γ ^ 2 ∈ sigmaEllipse qPlus qMinus 2 at hsq
      rw [sq_mem_sigmaEllipse_iff_norm_hitProdB hp0 hm0, tauExp_two, neg_zero,
        Real.rpow_zero] at hsq
      exact (norm_hitProdB_eq_one_iff hp0 hm0).mp
        (le_antisymm (norm_hitProdB_le_one hp0 hm0 γ) hsq)
    · exact Or.inr rfl
  · rintro γ (⟨him0, hmem⟩ | rfl)
    · rw [show γ = (γ.re : ℂ) from Complex.ext rfl him0]
      exact mem_spectrum_laplacianCLM_two_of_mem_band h hp hm hmem
    · exact zero_mem_spectrum_laplacianCLM_two h hp.le hm.le

end WeylBandSpectrum

end Papers.arxiv_2208_00910
