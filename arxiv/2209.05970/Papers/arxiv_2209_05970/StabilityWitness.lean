module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Roberto C. Budzinski,
   Federico W. Pasini, Robin Delabays, Ján Mináč, Lyle E. Muller, "Broadcasting solutions on
   networked systems of phase oscillators", arXiv:2209.05970 (v2),
   https://arxiv.org/abs/2209.05970, DOI: https://doi.org/10.1016/j.chaos.2023.113166. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2209_05970.Stability

import Mathlib.Topology.Algebra.Polynomial

/-!
# Linear-Stability Witnesses and Asymmetric Counterexample for Multi-Level Kuramoto Networks

This module provides concrete non-vacuity and sharpness witnesses for the multi-level Kuramoto
linear-stability theory formalized in `Papers.«arxiv-2209.05970».Stability` from
Tung T. Nguyen, Roberto C. Budzinski, Federico W. Pasini, Robin Delabays, Ján Mináč, and
Lyle E. Muller, *Broadcasting solutions on networked systems of phase oscillators*
(`arXiv:2209.05970v2`), Section III. All declarations reside in
`namespace Papers.«arxiv-2209.05970»`.

## Main declarations (`Papers.«arxiv-2209.05970»`)

- `exists_meanFieldMultilayer_linearlyStable_witness`: non-degenerate symmetric $3$-layer,
  $3$-nodes-per-layer ($9$-oscillator) witness verifying joint satisfiability of
  `IsLinearlyStableKuramotoEquilibrium` on both the reduced and broadcasted multilayer Kuramoto
  systems with explicit multilayer spectrum `{0, -9, -12}`.
- `exists_pos_asymmetric_meanField_reduced_stable_broadcast_unstable`: concrete $5$-layer,
  $3$-nodes-per-layer ($15$-oscillator) counterexample with strictly positive asymmetric
  inter-layer couplings $\varepsilon_{lk} > 0$ ($l \ne k$), loopless undirected connected
  positively weighted intra-layer $3$-cycles, common natural frequency $\omega = 24 / 25$, and
  reduced phases in $(-\pi, \pi]$, demonstrating that a linearly stable reduced Kuramoto
  equilibrium with $\lambda_0 < 0$ can broadcast to an unstable multilayer equilibrium.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2209.05970v2`),
Section `\label{sec:stability_analysis}` (unlabelled linear-stability proposition on lines
510–523):
- `exists_meanFieldMultilayer_linearlyStable_witness`
- `exists_pos_asymmetric_meanField_reduced_stable_broadcast_unstable`

## Formalization notes

In `arXiv:2209.05970v2`, Section III (`\label{sec:stability_analysis}`), lines 356–359 require each
intra-area block $A_{ll}$ to be undirected, connected, and positively weighted, while allowing
uniform inter-area blocks $A_{lk} = \varepsilon_{lk} \mathbf{1}_N$ ($l \ne k$) without requiring
symmetry $\varepsilon_{lk} = \varepsilon_{kl}$. On lines 510–523, the proof of the forward
implication treats the reduced Jacobian $J_{\bar{A}}(\bar{\theta}^\ast)$ as symmetric
negative-semidefinite; `exists_pos_asymmetric_meanField_reduced_stable_broadcast_unstable` shows
that without inter-layer symmetry $\varepsilon_{lk} = \varepsilon_{kl}$, stability of the reduced
equilibrium does not imply stability of the broadcasted multilayer equilibrium.
-/

public section

namespace Papers.arxiv_2209_05970

open scoped Polynomial Matrix
open Matrix

/-- Non-degenerate symmetric 3-layer, 3-nodes-per-layer ($9$-oscillator) witness verifying joint
satisfiability of `IsLinearlyStableKuramotoEquilibrium` on both the reduced and broadcasted
multilayer Kuramoto systems. -/
theorem exists_meanFieldMultilayer_linearlyStable_witness :
    ∃ (A_intra : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ)
      (θbar : Fin 3 → ℝ),
      (∀ l : Fin 3, IsUndirectedConnectedWeighted (A_intra l)) ∧
      ε.IsSymm ∧
      (∀ l k : Fin 3, l ≠ k → 0 < ε l k) ∧
      IsLinearlyStableKuramotoEquilibrium 0 (reducedMeanFieldMatrix 3 ε) θbar ∧
      IsLinearlyStableKuramotoEquilibrium 0
        (meanFieldMultilayerMatrix A_intra ε) (broadcastProd θbar) ∧
      complexSpectrum
        (kuramotoJacobian (meanFieldMultilayerMatrix A_intra ε) (broadcastProd θbar)) =
        {0, -9, -12} := by
  let A_intra : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ (2 : ℝ) • undirectedCycle3
  let ε : Matrix (Fin 3) (Fin 3) ℝ := undirectedCycle3
  let θbar : Fin 3 → ℝ := 0
  obtain ⟨hA, hQ_stab, _, hM_spec⟩ := joinedLaplacianMatrix_threeByThree_witness
  have hε_symm : ε.IsSymm := isUndirectedConnectedWeighted_undirectedCycle3.isSymm
  have hlam : kuramotoLambda (reducedMeanFieldMatrix 3 ε) θbar = fun _ ↦ 6 := by
    ext l
    rw [kuramotoLambda_apply]
    have h1 : (∑ j ∈ Finset.univ.erase l,
        reducedMeanFieldMatrix 3 ε l j * Real.cos (θbar j - θbar l)) =
        ∑ j ∈ Finset.univ.erase l, (3 : ℝ) * undirectedCycle3 l j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [θbar, ε, (Finset.ne_of_mem_erase hj).symm]
    rw [h1]
    fin_cases l <;>
      simp [Finset.sum_erase_eq_sub, Fin.sum_univ_three, undirectedCycle3_apply] <;>
      norm_num
  have hC : (Matrix.of fun l k : Fin 3 ↦ ε l k * Real.cos (θbar k - θbar l)) =
      undirectedCycle3 := by ext l k; simp [ε, θbar]
  have hred_stab : IsLinearlyStableKuramotoEquilibrium 0
      (reducedMeanFieldMatrix 3 ε) θbar := by
    rw [isLinearlyStableKuramotoEquilibrium_iff]
    refine ⟨isKuramotoEquilibrium_const _ 0, ?_⟩
    rw [← joinedLaplacianQuotient_eq_kuramotoJacobian_reducedMeanFieldMatrix, hlam, hC]
    exact hQ_stab
  have hmult_stab : IsLinearlyStableKuramotoEquilibrium 0
      (meanFieldMultilayerMatrix A_intra ε) (broadcastProd θbar) :=
    (isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff_isSymm
      (by omega) hA hε_symm 0 θbar).mpr hred_stab
  refine ⟨A_intra, ε, θbar, hA, hε_symm, fun l k hlk ↦ ?_, hred_stab, hmult_stab, ?_⟩
  · simp [ε, undirectedCycle3_apply, hlk]
  · rw [kuramotoJacobian_meanFieldMultilayerMatrix_broadcastProd, hlam, hC]
    exact hM_spec

private lemma exists_eq_mul_X_sub_C_of_monic_natDegree_four_sign_changes {p : ℝ[X]}
    (hmonic : p.Monic) (hdeg : p.natDegree = 4) {a b c d e : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e ≤ 0)
    (ha : 0 < p.eval a) (hb : p.eval b < 0) (hc : 0 < p.eval c) (hd : p.eval d < 0)
    (he_val : 0 < p.eval e) :
    ∃ r₁ r₂ r₃ r₄ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧ r₄ < 0 ∧
      p = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃) * (Polynomial.X - Polynomial.C r₄) := by
  have hcont : Continuous fun x : ℝ ↦ p.eval x := p.continuous
  have hcont_neg : Continuous fun x : ℝ ↦ -p.eval x := hcont.neg
  obtain ⟨r₁, ⟨_, hr₁b⟩, hr₁_neg⟩ := intermediate_value_Ioo hab.le hcont_neg.continuousOn
    ⟨neg_lt_zero.mpr ha, neg_pos.mpr hb⟩
  obtain ⟨r₂, ⟨hbr₂, hr₂c⟩, hr₂_ev⟩ := intermediate_value_Ioo hbc.le hcont.continuousOn ⟨hb, hc⟩
  obtain ⟨r₃, ⟨hcr₃, hr₃d⟩, hr₃_neg⟩ := intermediate_value_Ioo hcd.le hcont_neg.continuousOn
    ⟨neg_lt_zero.mpr hc, neg_pos.mpr hd⟩
  obtain ⟨r₄, ⟨hdr₄, hr₄e⟩, hr₄_ev⟩ := intermediate_value_Ioo hde.le hcont.continuousOn
    ⟨hd, he_val⟩
  dsimp only at hr₂_ev hr₄_ev
  have hr₁_ev : p.eval r₁ = 0 := neg_eq_zero.mp hr₁_neg
  have hr₃_ev : p.eval r₃ = 0 := neg_eq_zero.mp hr₃_neg
  have hr₁₂ : r₁ < r₂ := hr₁b.trans hbr₂
  have hr₂₃ : r₂ < r₃ := hr₂c.trans hcr₃
  have hr₃₄ : r₃ < r₄ := hr₃d.trans hdr₄
  have hr₄0 : r₄ < 0 := hr₄e.trans_le he
  obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁_ev
  have hq₁_r₂ : q₁.eval r₂ = 0 := by
    have hev := congrArg (Polynomial.eval r₂) hq₁
    rw [hr₂_ev, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (sub_ne_zero.mpr hr₁₂.ne')
  obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hq₁_r₂
  have hq₂_r₃ : q₂.eval r₃ = 0 := by
    have hev := congrArg (Polynomial.eval r₃) (hq₁.trans (congrArg (_ * ·) hq₂))
    simp only [hr₃_ev, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_left
      (sub_ne_zero.mpr (hr₁₂.trans hr₂₃).ne'))).resolve_left (sub_ne_zero.mpr hr₂₃.ne')
  obtain ⟨q₃, hq₃⟩ := Polynomial.dvd_iff_isRoot.mpr hq₂_r₃
  have hq₃_r₄ : q₃.eval r₄ = 0 := by
    have hev := congrArg (Polynomial.eval r₄)
      (hq₁.trans (congrArg (_ * ·) (hq₂.trans (congrArg (_ * ·) hq₃))))
    simp only [hr₄_ev, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    have h1 := (mul_eq_zero.mp hev.symm).resolve_left
      (sub_ne_zero.mpr ((hr₁₂.trans hr₂₃).trans hr₃₄).ne')
    have h2 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (hr₂₃.trans hr₃₄).ne')
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hr₃₄.ne')
  obtain ⟨q₄, hq₄⟩ := Polynomial.dvd_iff_isRoot.mpr hq₃_r₄
  let P₄ : ℝ[X] := (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
    (Polynomial.X - Polynomial.C r₃) * (Polynomial.X - Polynomial.C r₄)
  have hp_fac : p = P₄ * q₄ := by dsimp [P₄]; rw [hq₁, hq₂, hq₃, hq₄]; ring
  have hP₄_monic : P₄.Monic :=
    (((Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)).mul
      (Polynomial.monic_X_sub_C r₃)).mul (Polynomial.monic_X_sub_C r₄)
  have hP₄_deg : P₄.natDegree = 4 := by
    dsimp [P₄]
    rw [(((Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)).mul
        (Polynomial.monic_X_sub_C r₃)).natDegree_mul (Polynomial.monic_X_sub_C r₄),
      ((Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)).natDegree_mul
        (Polynomial.monic_X_sub_C r₃),
      (Polynomial.monic_X_sub_C r₁).natDegree_mul (Polynomial.monic_X_sub_C r₂)]
    simp
  have hq₄_ne : q₄ ≠ 0 := fun h0 ↦ hmonic.ne_zero (by rw [hp_fac, h0, mul_zero])
  have hq₄_deg : q₄.natDegree = 0 := by
    have hnd := congrArg Polynomial.natDegree hp_fac
    rw [hdeg, Polynomial.natDegree_mul hP₄_monic.ne_zero hq₄_ne, hP₄_deg] at hnd
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hq₄_deg] at hp_fac
  have hc₀ : q₄.coeff 0 = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hp_fac
    rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul, hP₄_monic.leadingCoeff,
      Polynomial.leadingCoeff_C, one_mul] at hlc
    exact hlc.symm
  rw [hc₀, map_one, mul_one] at hp_fac
  exact ⟨r₁, r₂, r₃, r₄, hr₁₂, hr₂₃, hr₃₄, hr₄0, hp_fac⟩

private lemma isTransverselyStable_fin5_of_mulVec_one_det_signs {J : Matrix (Fin 5) (Fin 5) ℝ}
    (hrow : J *ᵥ (fun _ : Fin 5 ↦ (1 : ℝ)) = 0)
    {a b c d e : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 0)
    (ha : (Matrix.scalar (Fin 5) a - J).det < 0)
    (hb : 0 < (Matrix.scalar (Fin 5) b - J).det)
    (hc : (Matrix.scalar (Fin 5) c - J).det < 0)
    (hd : 0 < (Matrix.scalar (Fin 5) d - J).det)
    (he_det : (Matrix.scalar (Fin 5) e - J).det < 0) :
    IsTransverselyStable J := by
  have h0_mem : ((0 : ℝ) : ℂ) ∈ complexSpectrum J := by
    simpa using zero_mem_complexSpectrum_of_mulVec_one_eq_zero hrow
  have hroot0 : J.charpoly.IsRoot 0 := mem_complexSpectrum_ofReal_iff.mp h0_mem
  obtain ⟨p, hp⟩ := (Polynomial.dvd_iff_isRoot.mpr hroot0).imp fun q hq ↦ by simpa using hq
  have hp_ne : p ≠ 0 := fun h0 ↦ J.charpoly_monic.ne_zero (by rw [hp, h0, mul_zero])
  have hmonic : p.Monic := by
    rw [Polynomial.Monic]
    calc
      p.leadingCoeff = Polynomial.X.leadingCoeff * p.leadingCoeff := by
        rw [(Polynomial.monic_X (R := ℝ)).leadingCoeff, one_mul]
      _ = (Polynomial.X * p).leadingCoeff := (Polynomial.leadingCoeff_mul _ _).symm
      _ = J.charpoly.leadingCoeff := by rw [hp]
      _ = 1 := J.charpoly_monic.leadingCoeff
  have hdeg : p.natDegree = 4 := by
    have hnd := congrArg Polynomial.natDegree hp
    rw [J.charpoly_natDegree_eq_dim, Fintype.card_fin,
      Polynomial.natDegree_mul Polynomial.X_ne_zero hp_ne, Polynomial.natDegree_X] at hnd
    omega
  have heval : ∀ x : ℝ, (Matrix.scalar (Fin 5) x - J).det = x * p.eval x := fun x ↦ by
    rw [← Matrix.eval_charpoly, hp, Polynomial.eval_mul, Polynomial.eval_X]
  have ha_lt0 : a < 0 := (((hab.trans hbc).trans hcd).trans hde).trans he
  have hb_lt0 : b < 0 := ((hbc.trans hcd).trans hde).trans he
  have hc_lt0 : c < 0 := (hcd.trans hde).trans he
  have hd_lt0 : d < 0 := hde.trans he
  obtain ⟨r₁, r₂, r₃, r₄, hr₁₂, hr₂₃, hr₃₄, hr₄0, hp_eq⟩ :=
    exists_eq_mul_X_sub_C_of_monic_natDegree_four_sign_changes hmonic hdeg hab hbc hcd hde he.le
      (by rw [heval] at ha; nlinarith) (by rw [heval] at hb; nlinarith)
      (by rw [heval] at hc; nlinarith) (by rw [heval] at hd; nlinarith)
      (by rw [heval] at he_det; nlinarith)
  have hr₃0 : r₃ < 0 := hr₃₄.trans hr₄0
  have hr₂0 : r₂ < 0 := hr₂₃.trans hr₃0
  have hr₁0 : r₁ < 0 := hr₁₂.trans hr₂0
  have hp0_ne : p.eval 0 ≠ 0 := by
    rw [hp_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr₁0.ne) (neg_ne_zero.mpr hr₂0.ne))
        (neg_ne_zero.mpr hr₃0.ne))
      (neg_ne_zero.mpr hr₄0.ne)
  have hX_mult : Polynomial.rootMultiplicity (0 : ℝ) Polynomial.X = 1 := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := (0 : ℝ))
  rw [isTransverselyStable_iff]
  refine ⟨?_, fun z hz hzne ↦ ?_⟩
  · rw [hp, Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero hmonic.ne_zero),
      hX_mult, Polynomial.rootMultiplicity_eq_zero hp0_ne]
  · rw [mem_complexSpectrum_iff, hp, hp_eq] at hz
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      RCLike.algebraMap_eq_ofReal, mul_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | (((rfl | rfl) | rfl) | rfl)
    · exact absurd rfl hzne
    · simpa using hr₁0
    · simpa using hr₂0
    · simpa using hr₃0
    · simpa using hr₄0

private def minor4 (M : Matrix (Fin 5) (Fin 5) ℝ) (c₀ c₁ c₂ c₃ : Fin 5) : ℝ :=
  M 1 c₀ * (M 2 c₁ * (M 3 c₂ * M 4 c₃ - M 3 c₃ * M 4 c₂) -
    M 2 c₂ * (M 3 c₁ * M 4 c₃ - M 3 c₃ * M 4 c₁) +
    M 2 c₃ * (M 3 c₁ * M 4 c₂ - M 3 c₂ * M 4 c₁)) -
  M 1 c₁ * (M 2 c₀ * (M 3 c₂ * M 4 c₃ - M 3 c₃ * M 4 c₂) -
    M 2 c₂ * (M 3 c₀ * M 4 c₃ - M 3 c₃ * M 4 c₀) +
    M 2 c₃ * (M 3 c₀ * M 4 c₂ - M 3 c₂ * M 4 c₀)) +
  M 1 c₂ * (M 2 c₀ * (M 3 c₁ * M 4 c₃ - M 3 c₃ * M 4 c₁) -
    M 2 c₁ * (M 3 c₀ * M 4 c₃ - M 3 c₃ * M 4 c₀) +
    M 2 c₃ * (M 3 c₀ * M 4 c₁ - M 3 c₁ * M 4 c₀)) -
  M 1 c₃ * (M 2 c₀ * (M 3 c₁ * M 4 c₂ - M 3 c₂ * M 4 c₁) -
    M 2 c₁ * (M 3 c₀ * M 4 c₂ - M 3 c₂ * M 4 c₀) +
    M 2 c₂ * (M 3 c₀ * M 4 c₁ - M 3 c₁ * M 4 c₀))

private lemma det_submatrix_succ_eq_minor4 (M : Matrix (Fin 5) (Fin 5) ℝ) (f : Fin 4 → Fin 5) :
    (M.submatrix Fin.succ f).det = minor4 M (f 0) (f 1) (f 2) (f 3) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hs2 : Fin.succ (2 : Fin 4) = 3 := rfl
  have ha0 : ∀ k : Fin 3, Fin.succAbove (0 : Fin 4) k = k.succ := fun _ ↦ rfl
  have ha1_0 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have ha1_1 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have ha1_2 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have ha2_0 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have ha2_1 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have ha2_2 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have ha3_0 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
  have ha3_1 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have ha3_2 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  simp only [Fin.isValue, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, hs2, ha0, ha1_0, ha1_1, ha1_2, ha2_0, ha2_1, ha2_2, ha3_0, ha3_1,
    ha3_2, Fin.coe_ofNat_eq_mod]
  norm_num [minor4]
  ring

private lemma det_fin5_eq_minor4 (M : Matrix (Fin 5) (Fin 5) ℝ) :
    M.det =
      M 0 0 * minor4 M 1 2 3 4 - M 0 1 * minor4 M 0 2 3 4 +
      M 0 2 * minor4 M 0 1 3 4 - M 0 3 * minor4 M 0 1 2 4 +
      M 0 4 * minor4 M 0 1 2 3 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Fin.isValue, det_submatrix_succ_eq_minor4]
  dsimp [Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def]
  ring

/-- **All-positive asymmetric mean-field counterexample**: on $M = 5$ layers of $N = 3$
oscillators with loopless undirected connected positively weighted intra-layer $3$-cycles,
strictly positive inter-layer couplings $\varepsilon_{lk} > 0$ for all $l \ne k$, common natural
frequency $\omega = 24 / 25$, and reduced phases in $(-\pi, \pi]$, there exists a linearly stable
reduced Kuramoto equilibrium whose broadcasted multilayer equilibrium has $\lambda_0 < 0$ and a
strictly positive Jacobian eigenvalue and is therefore not linearly stable. -/
theorem exists_pos_asymmetric_meanField_reduced_stable_broadcast_unstable :
    ∃ (A_intra : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ)
      (ε : Matrix (Fin 5) (Fin 5) ℝ) (ω : ℝ) (θbar : Fin 5 → ℝ),
      (∀ l : Fin 5, IsUndirectedConnectedWeighted (A_intra l) ∧
        (∀ i : Fin 3, A_intra l i i = 0) ∧ ∀ i j : Fin 3, i ≠ j → 0 < A_intra l i j) ∧
      (∀ l : Fin 5, ε l l = 0) ∧
      (∀ l k : Fin 5, l ≠ k → 0 < ε l k) ∧
      (∀ l : Fin 5, θbar l ∈ Set.Ioc (-Real.pi) Real.pi) ∧
      IsLinearlyStableKuramotoEquilibrium ω (reducedMeanFieldMatrix 3 ε) θbar ∧
      kuramotoLambda (reducedMeanFieldMatrix 3 ε) θbar 0 < 0 ∧
      ¬ IsLinearlyStableKuramotoEquilibrium ω
        (meanFieldMultilayerMatrix A_intra ε) (broadcastProd θbar) := by
  let α : ℝ := Real.arccos (7 / 25)
  have hcos1 : Real.cos α = 7 / 25 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin1 : Real.sin α = 24 / 25 := by
    rw [Real.sin_arccos, show (1 : ℝ) - (7 / 25) ^ 2 = (24 / 25) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hcos2 : Real.cos (2 * α) = -(527 / 625) := by
    rw [show (2 : ℝ) * α = α + α by ring, Real.cos_add, hcos1, hsin1]; norm_num
  have hsin2 : Real.sin (2 * α) = 336 / 625 := by
    rw [show (2 : ℝ) * α = α + α by ring, Real.sin_add, hcos1, hsin1]; norm_num
  have hcos3 : Real.cos (3 * α) = -(11753 / 15625) := by
    rw [show (3 : ℝ) * α = 2 * α + α by ring, Real.cos_add, hcos2, hsin2, hcos1, hsin1]; norm_num
  have hsin3 : Real.sin (3 * α) = -(10296 / 15625) := by
    rw [show (3 : ℝ) * α = 2 * α + α by ring, Real.sin_add, hcos2, hsin2, hcos1, hsin1]; norm_num
  have hcos4 : Real.cos (4 * α) = 164833 / 390625 := by
    rw [show (4 : ℝ) * α = 2 * α + 2 * α by ring, Real.cos_add, hcos2, hsin2]; norm_num
  have hsin4 : Real.sin (4 * α) = -(354144 / 390625) := by
    rw [show (4 : ℝ) * α = 2 * α + 2 * α by ring, Real.sin_add, hcos2, hsin2]; norm_num
  have hα_lt : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
  have hα_gt : Real.pi / 3 < α := by
    have h1 : Real.arccos (1 / 2) = Real.pi / 3 :=
      Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos])
        Real.cos_pi_div_three.symm
    rw [← h1]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  let θbar : Fin 5 → ℝ := ![0, α, 2 * α, 3 * α - 2 * Real.pi, 4 * α - 2 * Real.pi]
  let R : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![0, 1 / 100, 1 / 100, 1572119 / 1072500, 1 / 100],
      ![374921 / 62500, 0, 5, 1 / 100, 1 / 100],
      ![1 / 100, 11, 0, 10, 1 / 100],
      ![1 / 100, 1 / 100, 1312579 / 62500, 0, 20],
      ![40, 1 / 100, 1 / 100, 2423539 / 62500, 0]]
  let ε : Matrix (Fin 5) (Fin 5) ℝ := (1 / 3 : ℝ) • R
  let ω : ℝ := 24 / 25
  let A_intra : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ (1 / 4 : ℝ) • undirectedCycle3
  have hR_eq : reducedMeanFieldMatrix 3 ε = R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ε, R]
  let cVal : Fin 5 → ℝ := ![1, 7 / 25, -(527 / 625), -(11753 / 15625), 164833 / 390625]
  let sVal : Fin 5 → ℝ := ![0, 24 / 25, 336 / 625, -(10296 / 15625), -(354144 / 390625)]
  have htrig : ∀ k : Fin 5,
      Real.cos ((k.1 : ℝ) * α) = cVal k ∧ Real.sin ((k.1 : ℝ) * α) = sVal k := by
    intro k
    fin_cases k <;> simp [cVal, sVal, hcos1, hsin1, hcos2, hsin2, hcos3, hsin3, hcos4, hsin4]
  have hθ : ∀ k : Fin 5,
      θbar k = (k.1 : ℝ) * α - (if 3 ≤ k.1 then 1 else 0 : ℤ) * (2 * Real.pi) :=
    fun k ↦ by fin_cases k <;> simp [θbar]
  have hdiff_trig : ∀ i j : Fin 5,
      Real.cos (θbar j - θbar i) =
        (if h : i.1 ≤ j.1 then cVal ⟨j.1 - i.1, by omega⟩ else cVal ⟨i.1 - j.1, by omega⟩) ∧
      Real.sin (θbar j - θbar i) =
        (if h : i.1 ≤ j.1 then sVal ⟨j.1 - i.1, by omega⟩ else -sVal ⟨i.1 - j.1, by omega⟩) := by
    intro i j
    rw [hθ j, hθ i]
    let m : ℤ := (if 3 ≤ i.1 then 1 else 0) - (if 3 ≤ j.1 then 1 else 0)
    have hsh : ((j.1 : ℝ) * α - ((if 3 ≤ j.1 then 1 else 0 : ℤ) : ℝ) * (2 * Real.pi)) -
        ((i.1 : ℝ) * α - ((if 3 ≤ i.1 then 1 else 0 : ℤ) : ℝ) * (2 * Real.pi)) =
        ((j.1 : ℝ) - (i.1 : ℝ)) * α + (m : ℝ) * (2 * Real.pi) := by
      dsimp [m]; push_cast; ring
    rw [hsh, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    split_ifs with hij
    · have hsub : (j.1 : ℝ) - (i.1 : ℝ) = ((j.1 - i.1 : ℕ) : ℝ) := (Nat.cast_sub hij).symm
      obtain ⟨hc, hs⟩ := htrig ⟨j.1 - i.1, by omega⟩
      dsimp at hc hs
      rw [hsub]
      exact ⟨hc, hs⟩
    · have hji : j.1 ≤ i.1 := by omega
      have hsub : ((j.1 : ℝ) - (i.1 : ℝ)) * α = -(((i.1 - j.1 : ℕ) : ℝ) * α) := by
        rw [← neg_sub, ← Nat.cast_sub hji, neg_mul]
      obtain ⟨hc, hs⟩ := htrig ⟨i.1 - j.1, by omega⟩
      dsimp at hc hs
      rw [hsub, Real.cos_neg, Real.sin_neg, hc, hs]
      exact ⟨rfl, rfl⟩
  have hred_eq : IsKuramotoEquilibrium ω (reducedMeanFieldMatrix 3 ε) θbar := by
    rw [hR_eq, isKuramotoEquilibrium_iff_forall]
    intro i
    rw [Fin.sum_univ_five]
    simp only [(hdiff_trig _ _).2]
    fin_cases i <;> dsimp [ω, R, sVal] <;> norm_num
  let J₀ : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![23681 / 21450, 7 / 2500, -(527 / 62500), -(18477114607 / 16757812500), 164833 / 39062500],
      ![2624447 / 1562500, -(4787019 / 1562500), 7 / 5, -(527 / 62500), -(11753 / 1562500)],
      ![-(527 / 62500), 77 / 25, -(183223 / 31250), 14 / 5, -(527 / 62500)],
      ![-(11753 / 1562500), -(527 / 62500), 9188053 / 1562500, -(28661 / 2500), 28 / 5],
      ![1318664 / 78125, -(11753 / 1562500), -(527 / 62500), 16964773 / 1562500, -(69301 / 2500)]]
  have hJ_eq : kuramotoJacobian (reducedMeanFieldMatrix 3 ε) θbar = J₀ := by
    rw [hR_eq]
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [kuramotoJacobian_apply_same, kuramotoLambda_apply]
      fin_cases i <;>
        simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five,
          (hdiff_trig _ _).1] <;>
        dsimp [R, J₀, cVal] <;> norm_num
    · rw [kuramotoJacobian_apply_ne _ _ hij, (hdiff_trig _ _).1]
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      all_goals dsimp [R, J₀, cVal]; norm_num
  have hJ_stab :
      IsTransverselyStable (kuramotoJacobian (reducedMeanFieldMatrix 3 ε) θbar) := by
    have hrow0 : J₀ *ᵥ (fun _ : Fin 5 ↦ (1 : ℝ)) = 0 := by
      rw [← hJ_eq]; exact kuramotoJacobian_mulVec_one _ _
    rw [hJ_eq]
    refine isTransverselyStable_fin5_of_mulVec_one_det_signs hrow0
      (a := -32) (b := -31) (c := -10) (d := -4) (e := -1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_
    all_goals
      rw [det_fin5_eq_minor4]
      dsimp [minor4, J₀]
      norm_num
  have hA : ∀ l : Fin 5, IsUndirectedConnectedWeighted (A_intra l) := by
    intro _
    rw [isUndirectedConnectedWeighted_iff]
    have hC := isUndirectedConnectedWeighted_undirectedCycle3
    refine ⟨hC.isSymm.smul (1 / 4), fun i j hij ↦ by simp [A_intra, hij], ⟨fun i j ↦ ?_⟩⟩
    by_cases hij : i = j
    · subst hij; exact SimpleGraph.Reachable.refl i
    · refine SimpleGraph.Adj.reachable ?_
      simp [A_intra, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hij]
  have hlam0 : kuramotoLambda (reducedMeanFieldMatrix 3 ε) θbar 0 = -(23681 / 21450) := by
    have hdiag : J₀ 0 0 = -kuramotoLambda (reducedMeanFieldMatrix 3 ε) θbar 0 := by
      rw [← hJ_eq, kuramotoJacobian_apply_same]
    have hJ00 : J₀ 0 0 = 23681 / 21450 := rfl
    linarith
  have hz_mem : ((3 / 4 : ℝ) : ℂ) ∈ complexSpectrum (A_intra 0).outLaplacian := by
    rw [mem_complexSpectrum_iff_exists_eigenvector]
    refine ⟨![1, -1, 0], fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
    ext i
    have hL : (A_intra 0).outLaplacian =
        Matrix.of
          ![![1 / 2, -(1 / 4), -(1 / 4)],
            ![-(1 / 4), 1 / 2, -(1 / 4)],
            ![-(1 / 4), -(1 / 4), 1 / 2]] := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [A_intra, Matrix.outLaplacian_apply, Matrix.outWeight_def, Fin.sum_univ_three,
          undirectedCycle3_apply] <;> norm_num
    rw [hL]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  refine ⟨A_intra, ε, ω, θbar, ?_, ?_, ?_, ?_,
    isLinearlyStableKuramotoEquilibrium_iff.mpr ⟨hred_eq, hJ_stab⟩, by linarith [hlam0], ?_⟩
  · intro l
    refine ⟨hA l, fun i ↦ by simp [A_intra], fun i j hij ↦ ?_⟩
    simp [A_intra, undirectedCycle3_apply, hij]
  · intro l; fin_cases l <;> simp [ε, R]
  · intro l k hlk
    fin_cases l <;> fin_cases k <;> try exact absurd rfl hlk
    all_goals dsimp [ε, R]; norm_num
  · intro l
    fin_cases l <;> dsimp [θbar] <;> rw [Set.mem_Ioc] <;> constructor <;> linarith [Real.pi_pos]
  · rw [isLinearlyStableKuramotoEquilibrium_broadcastProd_meanField_iff
      (by omega) hA ω ε θbar]
    rintro ⟨_, hall⟩
    have hpos := hall 0 ((3 / 4 : ℝ) : ℂ) hz_mem (by norm_num)
    simp only [Complex.ofReal_re, hlam0] at hpos
    norm_num at hpos

end Papers.arxiv_2209_05970
