module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlong Bao, Fangqin Ye, "A Carleson type
   measure and a family of M\"obius invariant function spaces", arXiv:2208.03706v2,
   https://arxiv.org/abs/2208.03706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03706.InterpolatingBlaschke

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle

/-!
# Earl's Constructive Interpolation Theorem for $H^\infty(\mathbb{D})$

Formalization under standard Lean axioms of J. Earl's constructive interpolation theorem
(*"On the interpolation of bounded sequences by bounded functions"*, J. London Math. Soc. (2) 2
(1970), 544–548), as invoked in Section 4 (lines 577–589) of Guanlong Bao and Fangqin Ye,
*"A Carleson type measure and a family of Möbius invariant function spaces"* (`arXiv:2208.03706v2`).

## Main declarations
- `earl_interpolation`: given $\gamma_1 \in (0, 1)$, there exists a constant $c \in \mathbb{C}$
  depending only on $\gamma_1$ such that for any uniformly separated sequence
  $(z_n)_{n \in \mathbb{N}}$ in $\mathbb{D}$ satisfying
  $\inf_n \prod_{m \ne n} \rho(z_m, z_n) \ge \gamma_1$ and any bounded sequence
  $(\zeta_n)_{n \in \mathbb{N}} \subset \mathbb{C}$, there exist a sequence
  $(\eta_n)_{n \in \mathbb{N}}$ in $\mathbb{D}$ with $\rho(z_n, \eta_n) \le \gamma_1 / 3$ for all
  $n$ and a Blaschke product $J_1$ with zeros $(\eta_n)$ satisfying
  $c (\sup_k \|\zeta_k\|) J_1(z_n) = \zeta_n$ for all $n \in \mathbb{N}$.

## Source correspondence
`main.tex`, Section 4 (lines 577–589).

## Formalization notes
None.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2208_03706

/-! ### 1. Reverse Strong Hyperbolic Triangle Bound and Earl Product Estimate -/

section EarlProductEstimates

private lemma priv_earl_factor_lower_bound {a b c : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) (hc : c ∈ ball (0 : ℂ) 1)
    {r : ℝ} (hdist : TauCeti.pseudoHyperbolicExpr a b ≤ r) (_hr1 : r < 1) :
    (TauCeti.pseudoHyperbolicExpr a c - r) / (1 - r * TauCeti.pseudoHyperbolicExpr a c) ≤
      TauCeti.pseudoHyperbolicExpr b c := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  have hc1 : ‖c‖ < 1 := mem_ball_zero_iff.mp hc
  have hrev := TauCeti.abs_sub_div_one_sub_mul_le_pseudoHyperbolicExpr hb1 hc1 ha1
  rw [TauCeti.pseudoHyperbolicExpr_comm b a] at hrev
  set x : ℝ := TauCeti.pseudoHyperbolicExpr a c
  set y : ℝ := TauCeti.pseudoHyperbolicExpr a b
  have hx0 : 0 ≤ x := TauCeti.pseudoHyperbolicExpr_nonneg a c
  have hx1 : x < 1 := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball ha hc
  have hy0 : 0 ≤ y := TauCeti.pseudoHyperbolicExpr_nonneg a b
  have hden_y : 0 < 1 - y * x := by
    nlinarith [TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball ha hb]
  have hden_r : 0 < 1 - r * x := by
    have : r * x < 1 := by
      rcases le_or_gt 0 r with hr0 | hr0
      · nlinarith
      · nlinarith
    linarith
  have hmono : (x - r) / (1 - r * x) ≤ (x - y) / (1 - y * x) := by
    rw [div_le_div_iff₀ hden_r hden_y]
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith
    nlinarith [show (x - y) * (1 - r * x) - (x - r) * (1 - y * x) = (r - y) * (1 - x ^ 2) by ring]
  have hsub : (x - y) / (1 - y * x) ≤ |y - x| / (1 - y * x) :=
    div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _) hden_y.le
  exact hmono.trans (hsub.trans hrev)

private lemma priv_earl_factor_sq_ge {p r γ : ℝ} (hp : γ ≤ p) (hp1 : p ≤ 1)
    (hr : r ≤ γ / 3) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    p ^ 2 ≤ (p - r) / (1 - r * p) := by
  have hrp_lt : r * p < 1 := by
    rcases le_or_gt 0 r with hr0 | hr0
    · have : r ≤ 1 / 3 := by linarith
      nlinarith
    · nlinarith [hγ0.trans_le hp]
  have hden : 0 < 1 - r * p := sub_pos.mpr hrp_lt
  rw [le_div_iff₀ hden]
  have halg : p - r - p ^ 2 * (1 - r * p) = (1 - p) * (p - r * (1 + p + p ^ 2)) := by ring
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1pp : 1 + p + p ^ 2 ≤ 3 := by nlinarith [hγ0.trans_le hp]
  have hbr : r * (1 + p + p ^ 2) ≤ p := by
    rcases le_or_gt 0 r with hr0 | hr0
    · have : r * (1 + p + p ^ 2) ≤ r * 3 := mul_le_mul_of_nonneg_left h1pp hr0
      linarith
    · have : r * (1 + p + p ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hr0.le (by nlinarith [hγ0.trans_le hp])
      linarith
  nlinarith

private lemma priv_earl_tprod_ge {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {z η : ℕ → ℂ} (hz : ∀ k, z k ∈ ball (0 : ℂ) 1)
    (hsep : ∀ k, γ ≤ ∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z k) (z j.1))
    (hz_bl : Complex.IsBlaschkeSeq z) (hη_ball : ∀ k, η k ∈ ball (0 : ℂ) 1)
    (hη_dist : ∀ k, TauCeti.pseudoHyperbolicExpr (z k) (η k) ≤ γ / 3)
    (hη_bl : Complex.IsBlaschkeSeq η) (k : ℕ) :
    γ ^ 2 ≤ ∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (η j.1) (z k) := by
  have hmult_z :
      Multipliable (fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z k) (z j.1)) :=
    Complex.multipliable_pseudoHyperbolicExpr (hz_bl.subtype {j : ℕ | j ≠ k}) (hz k)
  have hmult_z_sq :
      Multipliable (fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z k) (z j.1) ^ 2) :=
    (hmult_z.mul hmult_z).congr fun j ↦ (sq _).symm
  have hmult_η :
      Multipliable (fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (η j.1) (z k)) :=
    (Complex.multipliable_pseudoHyperbolicExpr (hη_bl.subtype {j : ℕ | j ≠ k}) (hz k)).congr
      fun j ↦ TauCeti.pseudoHyperbolicExpr_comm (z k) (η j.1)
  have hr1 : γ / 3 < 1 := by linarith
  have hterm : ∀ j : {j : ℕ // j ≠ k},
      TauCeti.pseudoHyperbolicExpr (z k) (z j.1) ^ 2 ≤
        TauCeti.pseudoHyperbolicExpr (η j.1) (z k) := fun j ↦ by
    have hp_ge : γ ≤ TauCeti.pseudoHyperbolicExpr (z k) (z j.1) := by
      refine (hsep k).trans (le_of_tendsto hmult_z.hasProd ?_)
      filter_upwards [Filter.eventually_ge_atTop ({j} : Finset {j : ℕ // j ≠ k})] with s hs
      have h1 := Finset.prod_le_prod_of_subset_of_le_one₀ hs
        (fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
        (fun m _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hz k) (hz m.1)).le)
      simpa using h1
    have hp_le : TauCeti.pseudoHyperbolicExpr (z k) (z j.1) ≤ 1 :=
      (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hz k) (hz j.1)).le
    have hsq := priv_earl_factor_sq_ge hp_ge hp_le le_rfl hγ0 hγ1
    have hfac := priv_earl_factor_lower_bound (hz j.1) (hη_ball j.1) (hz k) (hη_dist j.1) hr1
    rw [TauCeti.pseudoHyperbolicExpr_comm (z j.1) (z k)] at hfac
    exact hsq.trans hfac
  have hsq_eq :
      (∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z k) (z j.1) ^ 2) =
        (∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z k) (z j.1)) ^ 2 := by
    rw [sq, ← hmult_z.tprod_mul hmult_z]
    exact tprod_congr fun j ↦ sq _
  have hprod_le :
      (∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z k) (z j.1) ^ 2) ≤
        ∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (η j.1) (z k) := by
    refine le_of_tendsto_of_tendsto hmult_z_sq.hasProd hmult_η.hasProd
      (Eventually.of_forall fun s ↦ Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _)
        fun j _ ↦ hterm j)
  calc γ ^ 2 ≤ (∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z k) (z j.1)) ^ 2 :=
        pow_le_pow_left₀ hγ0.le (hsep k) 2
    _ = ∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z k) (z j.1) ^ 2 := hsq_eq.symm
    _ ≤ ∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (η j.1) (z k) := hprod_le

end EarlProductEstimates

/-! ### 2. Fixed-Anchor Blaschke Factors, Uniform Convergence, and Tychonoff Fixed Point -/

section EarlFixedPoint

private noncomputable def earlAnchorPhase (a : ℂ) : Circle :=
  if ha0 : a = 0 then 1
  else ⟨star a / (‖a‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    rw [norm_div, norm_star, Complex.norm_of_nonneg hapos.le, div_self hapos.ne'])⟩

private noncomputable def earlEta (z : ℕ → ℂ) (τ : ℕ → ℂ) (k : ℕ) : ℂ :=
  Complex.mobiusInvolution (z k) (τ k)

private noncomputable def earlFactor (z : ℕ → ℂ) (τ : ℕ → ℂ) (k : ℕ) (w : ℂ) : ℂ :=
  (earlAnchorPhase (z k) : ℂ) * Complex.mobiusInvolution (earlEta z τ k) w

private lemma priv_earl_star_mul_self (a : ℂ) : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  have h : Complex.normSq a = ‖a‖ ^ 2 := Complex.normSq_eq_norm_sq a
  have hmul : star a * a = (Complex.normSq a : ℂ) := by
    rw [Complex.star_def, mul_comm]; exact Complex.mul_conj a
  rw [hmul, h]

private lemma priv_earl_mul_star_self (a : ℂ) : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, priv_earl_star_mul_self]

private lemma priv_earl_one_sub_norm_le_of_dist {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {r : ℝ} (hr1 : r < 1) (hdist : TauCeti.pseudoHyperbolicExpr z w ≤ r)
    (hw : w ∈ ball (0 : ℂ) 1) :
    1 - ‖w‖ ≤ ((1 + r) / (1 - r)) * 2 * (1 - ‖z‖) := by
  have hhi : 1 - ‖w‖ ^ 2 ≤ ((1 + r) / (1 - r)) * (1 - ‖z‖ ^ 2) := by
    let φ : ℝ → ℝ := fun ε ↦ (1 + (r + ε)) / (1 - (r + ε)) * (1 - ‖z‖ ^ 2)
    have hge_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 - r), 1 - ‖w‖ ^ 2 ≤ φ ε := fun ε ⟨_, hε1⟩ ↦
      (pseudoHyperbolicDisk_radial_bounds hz (by linarith)
        ⟨hw, hdist.trans_lt (by linarith)⟩).2.1
    have hcont : ContinuousAt φ 0 := by
      have hne : 1 - (r + (0 : ℝ)) ≠ 0 := by linarith
      dsimp [φ]; fun_prop (disch := assumption)
    have hlim : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hmem : Set.Ioo (0 : ℝ) (1 - r) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (sub_pos.mpr hr1)
    simpa [φ] using ge_of_tendsto hlim (Filter.eventually_of_mem hmem hge_eps)
  have h1w : 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 := by
    have : ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]
    linarith
  have h1z : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by
    nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  have hpos : 0 ≤ (1 + r) / (1 - r) :=
    div_nonneg (by linarith [(TauCeti.pseudoHyperbolicExpr_nonneg z w).trans hdist])
      (sub_nonneg.mpr hr1.le)
  calc 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 := h1w
    _ ≤ ((1 + r) / (1 - r)) * (1 - ‖z‖ ^ 2) := hhi
    _ ≤ ((1 + r) / (1 - r)) * (2 * (1 - ‖z‖)) := mul_le_mul_of_nonneg_left h1z hpos
    _ = ((1 + r) / (1 - r)) * 2 * (1 - ‖z‖) := by ring

private lemma priv_earl_isBlaschkeSeq_of_dist {z η : ℕ → ℂ} (hz : Complex.IsBlaschkeSeq z)
    {r : ℝ} (hr1 : r < 1) (hη : ∀ k, η k ∈ ball (0 : ℂ) 1)
    (hdist : ∀ k, TauCeti.pseudoHyperbolicExpr (z k) (η k) ≤ r) :
    Complex.IsBlaschkeSeq η := by
  refine ⟨hη, ?_⟩
  refine (hz.2.mul_left (((1 + r) / (1 - r)) * 2)).of_nonneg_of_le
    (fun k ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hη k)).le)
    (fun k ↦ priv_earl_one_sub_norm_le_of_dist (hz.1 k) hr1 (hdist k) (hη k))

private lemma priv_earl_eta_mem_ball {z₀ τ₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    {r : ℝ} (hr1 : r < 1) (hτ₀ : τ₀ ∈ closedBall (0 : ℂ) r) :
    Complex.mobiusInvolution z₀ τ₀ ∈ ball (0 : ℂ) 1 ∧
      TauCeti.pseudoHyperbolicExpr z₀ (Complex.mobiusInvolution z₀ τ₀) ≤ r := by
  have hτ_ball : τ₀ ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hτ₀).trans_lt hr1)
  refine ⟨Complex.mapsTo_mobiusInvolution_ball hz₀ hτ_ball, ?_⟩
  rw [pseudoHyperbolicExpr_eq_norm_mobiusInvolution,
    Complex.mobiusInvolution_involutive (mem_ball_zero_iff.mp hz₀)
      (mem_ball_zero_iff.mp hτ_ball).le]
  exact mem_closedBall_zero_iff.mp hτ₀

private lemma priv_earl_norm_eta_sub_le {z₀ τ₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    {r : ℝ} (hr1 : r < 1) (hτ₀ : τ₀ ∈ closedBall (0 : ℂ) r) :
    ‖Complex.mobiusInvolution z₀ τ₀ - z₀‖ ≤ (2 * r / (1 - r)) * (1 - ‖z₀‖) := by
  have hz1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hτ_le : ‖τ₀‖ ≤ r := mem_closedBall_zero_iff.mp hτ₀
  have hr0 : 0 ≤ r := (norm_nonneg τ₀).trans hτ_le
  have hden_ne : 1 - star z₀ * τ₀ ≠ 0 :=
    Complex.one_sub_star_mul_ne_zero hz1 (hτ_le.trans hr1.le)
  have hdiff : Complex.mobiusInvolution z₀ τ₀ - z₀ =
      (-τ₀ * ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ)) / (1 - star z₀ * τ₀) := by
    rw [Complex.mobiusInvolution_def, eq_div_iff hden_ne, sub_mul, div_mul_cancel₀ _ hden_ne]
    have hzz : star z₀ * z₀ = ((‖z₀‖ ^ 2 : ℝ) : ℂ) := priv_earl_star_mul_self z₀
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination τ₀ * hzz
  have hden_ge : 1 - r ≤ ‖1 - star z₀ * τ₀‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (star z₀ * τ₀)
    rw [norm_one, norm_mul, norm_star] at htri
    have hprod : ‖z₀‖ * ‖τ₀‖ ≤ r := by nlinarith [norm_nonneg z₀, norm_nonneg τ₀]
    linarith
  have hden_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1z : 1 - ‖z₀‖ ^ 2 ≤ 2 * (1 - ‖z₀‖) := by nlinarith [norm_nonneg z₀]
  rw [hdiff, norm_div, norm_mul, norm_neg, Complex.norm_of_nonneg
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1).le]
  calc ‖τ₀‖ * (1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * τ₀‖
      ≤ (r * (2 * (1 - ‖z₀‖))) / (1 - r) :=
        div_le_div₀ (mul_nonneg hr0 (mul_nonneg zero_le_two (sub_nonneg.mpr hz1.le)))
          (mul_le_mul hτ_le h1z (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1).le hr0)
          hden_pos hden_ge
    _ = (2 * r / (1 - r)) * (1 - ‖z₀‖) := by ring

private lemma priv_earl_norm_anchor_mul_mobius_sub_one_le {z₀ w : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖(earlAnchorPhase z₀ : ℂ) * Complex.mobiusInvolution z₀ w - 1‖ ≤
      ((1 + ‖w‖) / (1 - ‖w‖)) * (1 - ‖z₀‖) := by
  by_cases hz₀0 : z₀ = 0
  · subst hz₀0
    have h1 : (earlAnchorPhase (0 : ℂ) : ℂ) = 1 := by simp [earlAnchorPhase]
    rw [h1, one_mul, Complex.mobiusInvolution_zero_left, norm_zero, sub_zero, mul_one]
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w
    have htri : ‖-w - 1‖ ≤ ‖w‖ + 1 := (norm_sub_le (-w) 1).trans_eq (by rw [norm_neg, norm_one])
    exact htri.trans ((le_div_iff₀ (sub_pos.mpr hw1)).mpr (by nlinarith))
  · have hEq : (earlAnchorPhase z₀ : ℂ) * Complex.mobiusInvolution z₀ w =
        Complex.normalizedBlaschkeFactor z₀ w := by
      have hp : (earlAnchorPhase z₀ : ℂ) = star z₀ / (‖z₀‖ : ℂ) := by
        simp [earlAnchorPhase, hz₀0]
      rw [hp, Complex.normalizedBlaschkeFactor_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hz₀0, Complex.mobiusInvolution_def, Complex.star_def]
    rw [hEq]
    have hz1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw1.le hz1
    have hden_ge : 1 - ‖w‖ ≤ ‖1 - starRingEnd ℂ z₀ * w‖ := by
      have htri := norm_sub_le (1 - starRingEnd ℂ z₀ * w) (-(starRingEnd ℂ z₀ * w))
      rw [show (1 - starRingEnd ℂ z₀ * w) - (-(starRingEnd ℂ z₀ * w)) = 1 by ring,
        norm_one, norm_neg, norm_mul, norm_conj] at htri
      linarith [mul_le_mul hz1.le (le_refl ‖w‖) (norm_nonneg w) zero_le_one]
    have hzpos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀0
    have hunit : ‖starRingEnd ℂ z₀ / (‖z₀‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_conj, Complex.norm_of_nonneg hzpos.le, div_self hzpos.ne']
    have hnum_le : ‖1 + (starRingEnd ℂ z₀ / (‖z₀‖ : ℂ)) * w‖ ≤ 1 + ‖w‖ :=
      (norm_add_le 1 _).trans (by rw [norm_one, norm_mul, hunit, one_mul])
    have hz_nn : 0 ≤ 1 - ‖z₀‖ := sub_nonneg.mpr hz1.le
    rw [norm_sub_rev,
      Complex.one_sub_normalizedBlaschkeFactor hz₀0 (norm_ne_zero_iff.mp hden_pos.ne'),
      norm_div, norm_mul, Complex.norm_of_nonneg hz_nn, div_le_iff₀ hden_pos]
    calc (1 - ‖z₀‖) * ‖1 + (starRingEnd ℂ z₀ / (‖z₀‖ : ℂ)) * w‖
        ≤ (1 - ‖z₀‖) * (1 + ‖w‖) := mul_le_mul_of_nonneg_left hnum_le hz_nn
      _ = (((1 + ‖w‖) / (1 - ‖w‖)) * (1 - ‖z₀‖)) * (1 - ‖w‖) := by
          field_simp [(sub_pos.mpr hw1).ne']
      _ ≤ (((1 + ‖w‖) / (1 - ‖w‖)) * (1 - ‖z₀‖)) * ‖1 - starRingEnd ℂ z₀ * w‖ :=
          mul_le_mul_of_nonneg_left hden_ge
            (mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr hw1.le)) hz_nn)

private lemma priv_earl_norm_factor_sub_one_le {z₀ τ₀ w : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    {r : ℝ} (hr1 : r < 1) (hτ₀ : τ₀ ∈ closedBall (0 : ℂ) r) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖(earlAnchorPhase z₀ : ℂ) *
        Complex.mobiusInvolution (Complex.mobiusInvolution z₀ τ₀) w - 1‖ ≤
      (((1 + ‖w‖) / (1 - ‖w‖)) +
        (2 * (1 + ‖w‖) / (1 - ‖w‖) ^ 2) * (2 * r / (1 - r))) * (1 - ‖z₀‖) := by
  have hz1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  set η₀ : ℂ := Complex.mobiusInvolution z₀ τ₀
  have hη1 : ‖η₀‖ < 1 := mem_ball_zero_iff.mp (priv_earl_eta_mem_ball hz₀ hr1 hτ₀).1
  have hden_η : 1 - star η₀ * w ≠ 0 := Complex.one_sub_star_mul_ne_zero hη1 hw1.le
  have hden_z : 1 - star z₀ * w ≠ 0 := Complex.one_sub_star_mul_ne_zero hz1 hw1.le
  have hden_η_ge : 1 - ‖w‖ ≤ ‖1 - star η₀ * w‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (star η₀ * w)
    rw [norm_one, norm_mul, norm_star] at htri; nlinarith [norm_nonneg w]
  have hden_z_ge : 1 - ‖w‖ ≤ ‖1 - star z₀ * w‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (star z₀ * w)
    rw [norm_one, norm_mul, norm_star] at htri; nlinarith [norm_nonneg w]
  have h1w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw1
  have hmob_diff :
      ‖Complex.mobiusInvolution η₀ w - Complex.mobiusInvolution z₀ w‖ ≤
        (2 * (1 + ‖w‖) / (1 - ‖w‖) ^ 2) * ‖η₀ - z₀‖ := by
    have hnum_eq :
        Complex.mobiusInvolution η₀ w - Complex.mobiusInvolution z₀ w =
          ((η₀ - z₀) * (1 - star z₀ * w) + (z₀ - w) * (star (η₀ - z₀) * w)) /
            ((1 - star η₀ * w) * (1 - star z₀ * w)) := by
      rw [Complex.mobiusInvolution_def, Complex.mobiusInvolution_def, div_sub_div _ _ hden_η hden_z]
      congr 1; simp only [star_sub]; ring
    rw [hnum_eq, norm_div, norm_mul]
    have hnum_le :
        ‖(η₀ - z₀) * (1 - star z₀ * w) + (z₀ - w) * (star (η₀ - z₀) * w)‖ ≤
          2 * (1 + ‖w‖) * ‖η₀ - z₀‖ := by
      have h1 : ‖(η₀ - z₀) * (1 - star z₀ * w)‖ ≤ ‖η₀ - z₀‖ * (1 + ‖w‖) := by
        rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact (norm_sub_le 1 (star z₀ * w)).trans
          (by rw [norm_one, norm_mul, norm_star]; nlinarith [norm_nonneg w])
      have h2 : ‖(z₀ - w) * (star (η₀ - z₀) * w)‖ ≤ (1 + ‖w‖) * (‖η₀ - z₀‖ * ‖w‖) := by
        rw [norm_mul, norm_mul, norm_star]
        refine mul_le_mul ((norm_sub_le z₀ w).trans (by linarith))
          (mul_le_mul_of_nonneg_right le_rfl (norm_nonneg w))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      have h3 : (1 + ‖w‖) * (‖η₀ - z₀‖ * ‖w‖) ≤ (1 + ‖w‖) * ‖η₀ - z₀‖ :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hw1.le) (by positivity)
      exact (norm_add_le _ _).trans (by linarith)
    have hden_ge_sq : (1 - ‖w‖) ^ 2 ≤ ‖1 - star η₀ * w‖ * ‖1 - star z₀ * w‖ := by
      rw [sq]; exact mul_le_mul hden_η_ge hden_z_ge h1w_pos.le (norm_nonneg _)
    calc ‖(η₀ - z₀) * (1 - star z₀ * w) + (z₀ - w) * (star (η₀ - z₀) * w)‖ /
            (‖1 - star η₀ * w‖ * ‖1 - star z₀ * w‖)
        ≤ (2 * (1 + ‖w‖) * ‖η₀ - z₀‖) / (1 - ‖w‖) ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos h1w_pos) hden_ge_sq
      _ = (2 * (1 + ‖w‖) / (1 - ‖w‖) ^ 2) * ‖η₀ - z₀‖ := by ring
  have h1 : ‖(earlAnchorPhase z₀ : ℂ) * Complex.mobiusInvolution η₀ w -
      (earlAnchorPhase z₀ : ℂ) * Complex.mobiusInvolution z₀ w‖ ≤
        (2 * (1 + ‖w‖) / (1 - ‖w‖) ^ 2) * (2 * r / (1 - r)) * (1 - ‖z₀‖) := by
    rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul]
    have h2 := hmob_diff.trans (mul_le_mul_of_nonneg_left
      (priv_earl_norm_eta_sub_le hz₀ hr1 hτ₀) (by positivity))
    linarith [h2]
  have h2 := priv_earl_norm_anchor_mul_mobius_sub_one_le hz₀ hw
  have htri := norm_add_le
    ((earlAnchorPhase z₀ : ℂ) * Complex.mobiusInvolution η₀ w -
      (earlAnchorPhase z₀ : ℂ) * Complex.mobiusInvolution z₀ w)
    ((earlAnchorPhase z₀ : ℂ) * Complex.mobiusInvolution z₀ w - 1)
  rw [sub_add_sub_cancel] at htri
  exact htri.trans (by linarith)

private lemma priv_earl_continuous_factor {z : ℕ → ℂ} (hz : ∀ k, z k ∈ ball (0 : ℂ) 1)
    {r : ℝ} (hr1 : r < 1) (k : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ContinuousOn (fun τ : ℕ → ℂ ↦ earlFactor z τ k w)
      (Set.univ.pi fun _ ↦ closedBall (0 : ℂ) r) := by
  intro τ hτ
  have hτk : ‖τ k‖ ≤ r := mem_closedBall_zero_iff.mp (hτ k (Set.mem_univ k))
  have hτ_ball : ‖τ k‖ < 1 := hτk.trans_lt hr1
  have hzk1 : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz k)
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hden1_ne : 1 - star (z k) * τ k ≠ 0 := Complex.one_sub_star_mul_ne_zero hzk1 hτ_ball.le
  have hηk : ‖earlEta z τ k‖ < 1 := mem_ball_zero_iff.mp
    (priv_earl_eta_mem_ball (hz k) hr1 (hτ k (Set.mem_univ k))).1
  have hden2_ne : 1 - star (earlEta z τ k) * w ≠ 0 := Complex.one_sub_star_mul_ne_zero hηk hw1.le
  have heta_cont : ContinuousAt (fun x : ℕ → ℂ ↦ earlEta z x k) τ := by
    have heval : Continuous (fun x : ℕ → ℂ ↦ x k) := continuous_apply k
    have hsub : ContinuousAt (fun x : ℕ → ℂ ↦ z k - x k) τ :=
      (continuous_const.sub heval).continuousAt
    have hden : ContinuousAt (fun x : ℕ → ℂ ↦ 1 - star (z k) * x k) τ :=
      (continuous_const.sub (continuous_const.mul heval)).continuousAt
    exact hsub.div hden hden1_ne
  have hmob_cont : ContinuousAt (fun x : ℕ → ℂ ↦ Complex.mobiusInvolution (earlEta z x k) w) τ :=
    (heta_cont.sub continuousAt_const).div
      (continuousAt_const.sub (heta_cont.star.mul continuousAt_const)) hden2_ne
  exact (continuousAt_const.mul hmob_cont).continuousWithinAt

private lemma priv_earl_continuousOn_punctured_prod {z : ℕ → ℂ} (hz_bl : Complex.IsBlaschkeSeq z)
    {r : ℝ} (hr1 : r < 1) (k : ℕ) :
    ContinuousOn
      (fun τ : ℕ → ℂ ↦ ∏' j : {j : ℕ // j ≠ k}, earlFactor z τ j.1 (z k))
      (Set.univ.pi fun _ ↦ closedBall (0 : ℂ) r) := by
  let K : Set (ℕ → ℂ) := Set.univ.pi fun _ ↦ closedBall (0 : ℂ) r
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
  let bound : {j : ℕ // j ≠ k} → ℝ := fun j ↦
    (((1 + ‖z k‖) / (1 - ‖z k‖)) +
      (2 * (1 + ‖z k‖) / (1 - ‖z k‖) ^ 2) * (2 * r / (1 - r))) * (1 - ‖z j.1‖)
  have hsum_sub : Summable (fun j : {j : ℕ // j ≠ k} ↦ 1 - ‖z j.1‖) :=
    hz_bl.2.comp_injective Subtype.val_injective
  have hsum_bound : Summable bound := hsum_sub.mul_left _
  have hlim : Tendsto (fun τ : K ↦ ∏' j : {j : ℕ // j ≠ k},
      (1 + (earlFactor z τ.1 j.1 (z k) - 1))) (𝓝 τ₀)
      (𝓝 (∏' j : {j : ℕ // j ≠ k}, (1 + (earlFactor z τ₀.1 j.1 (z k) - 1)))) := by
    refine tendsto_tprod_one_add_of_dominated_convergence hsum_bound (fun j ↦ ?_) ?_
    · have hc : Continuous (K.domRestrict fun τ ↦ earlFactor z τ j.1 (z k)) :=
        continuousOn_iff_continuous_domRestrict.mp
          (priv_earl_continuous_factor hz_bl.1 hr1 j.1 (hz_bl.1 k))
      exact ((hc.continuousAt).sub continuousAt_const).tendsto
    · filter_upwards with τ
      intro j
      exact priv_earl_norm_factor_sub_one_le (hz_bl.1 j.1) hr1
        (τ.2 j.1 (Set.mem_univ j.1)) (hz_bl.1 k)
  change ContinuousAt (fun τ : K ↦ ∏' j : {j : ℕ // j ≠ k}, earlFactor z τ.1 j.1 (z k)) τ₀
  simpa only [ContinuousAt, add_sub_cancel] using hlim

private lemma priv_earl_factor_self_apply {z₀ τ₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hτ₀ : ‖τ₀‖ < 1) :
    Complex.mobiusInvolution (Complex.mobiusInvolution z₀ τ₀) z₀ =
      -τ₀ * ((1 - z₀ * star τ₀) / (1 - star z₀ * τ₀)) := by
  have hz1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hden1 : 1 - star z₀ * τ₀ ≠ 0 := Complex.one_sub_star_mul_ne_zero hz1 hτ₀.le
  have hconj_den : 1 - z₀ * star τ₀ ≠ 0 := by
    have hst : star (1 - star z₀ * τ₀) = 1 - z₀ * star τ₀ := by simp [mul_comm]
    rw [← hst]; exact star_ne_zero.mpr hden1
  have hstar_eq : star ((z₀ - τ₀) / (1 - star z₀ * τ₀)) =
      (star z₀ - star τ₀) / (1 - z₀ * star τ₀) := by
    rw [star_div₀, star_sub, star_sub, star_one, star_mul, star_star, mul_comm z₀]
  have hnz_1zz : (1 - star z₀ * z₀ : ℂ) ≠ 0 := by
    rw [priv_earl_star_mul_self]
    exact sub_ne_zero.mpr (by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.one_re, Complex.ofReal_re] at this
      nlinarith [norm_nonneg z₀])
  rw [Complex.mobiusInvolution_def, Complex.mobiusInvolution_def, hstar_eq]
  have hden2 : 1 - ((star z₀ - star τ₀) / (1 - z₀ * star τ₀)) * z₀ ≠ 0 := by
    rw [ne_eq, div_mul_eq_mul_div, one_sub_div hconj_den, div_eq_zero_iff]
    push Not
    refine ⟨?_, hconj_den⟩
    rw [show 1 - z₀ * star τ₀ - (star z₀ - star τ₀) * z₀ = 1 - star z₀ * z₀ by ring]
    exact hnz_1zz
  have h1 : (z₀ - τ₀) / (1 - star z₀ * τ₀) - z₀ =
      -τ₀ * (1 - star z₀ * z₀) / (1 - star z₀ * τ₀) := by
    rw [eq_div_iff hden1, sub_mul, div_mul_cancel₀ _ hden1]; ring
  have h2 : 1 - (star z₀ - star τ₀) / (1 - z₀ * star τ₀) * z₀ =
      (1 - star z₀ * z₀) / (1 - z₀ * star τ₀) := by
    rw [div_mul_eq_mul_div, one_sub_div hconj_den]; ring
  rw [h1, h2]
  field_simp [hden1, hconj_den, hnz_1zz]

private lemma priv_earl_blaschke_identity {z : ℕ → ℂ} (hz_bl : Complex.IsBlaschkeSeq z)
    {r : ℝ} (hr1 : r < 1) {τ : ℕ → ℂ} (hτ : ∀ k, τ k ∈ closedBall (0 : ℂ) r) :
    ∃ (u : Circle) (η : ℕ → ℂ),
      (∀ k, η k = earlEta z τ k) ∧
      (∀ k, TauCeti.pseudoHyperbolicExpr (z k) (η k) ≤ r) ∧
      Complex.IsBlaschkeSeq η ∧
      ∀ w ∈ ball (0 : ℂ) 1,
        (∏' k : ℕ, earlFactor z τ k w) = Complex.blaschkeSeqMap u η w := by
  let η : ℕ → ℂ := earlEta z τ
  have hη_ball : ∀ k, η k ∈ ball (0 : ℂ) 1 :=
    fun k ↦ (priv_earl_eta_mem_ball (hz_bl.1 k) hr1 (hτ k)).1
  have hη_dist : ∀ k, TauCeti.pseudoHyperbolicExpr (z k) (η k) ≤ r :=
    fun k ↦ (priv_earl_eta_mem_ball (hz_bl.1 k) hr1 (hτ k)).2
  have hη_bl : Complex.IsBlaschkeSeq η := priv_earl_isBlaschkeSeq_of_dist hz_bl hr1 hη_ball hη_dist
  let v : ℕ → Circle := fun k ↦
    if hη0 : η k = 0 then -(earlAnchorPhase (z k))
    else earlAnchorPhase (z k) *
      ⟨η k / (‖η k‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
        have hpos : 0 < ‖η k‖ := norm_pos_iff.mpr hη0
        rw [norm_div, Complex.norm_of_nonneg hpos.le, div_self hpos.ne'])⟩
  have hv_mul : ∀ k (w : ℂ),
      earlFactor z τ k w = (v k : ℂ) * Complex.normalizedBlaschkeFactor (η k) w := fun k w ↦ by
    by_cases hη0 : η k = 0
    · simp only [earlFactor, v, hη0, ↓reduceDIte, Circle.coe_neg,
        Complex.normalizedBlaschkeFactor_zero]
      change (earlAnchorPhase (z k) : ℂ) * Complex.mobiusInvolution (η k) w =
        -(earlAnchorPhase (z k) : ℂ) * w
      rw [hη0, Complex.mobiusInvolution_zero_left]; ring
    · have hpos : 0 < ‖η k‖ := norm_pos_iff.mpr hη0
      have hsq : η k * starRingEnd ℂ (η k) = ((‖η k‖ ^ 2 : ℝ) : ℂ) := priv_earl_mul_star_self (η k)
      have hdiv_eq : (η k / (‖η k‖ : ℂ)) * (starRingEnd ℂ (η k) / (‖η k‖ : ℂ)) = 1 := by
        rw [div_mul_div_comm, ← Complex.ofReal_mul, ← sq, hsq, div_self]
        exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hpos.ne')
      have hvk_val : (v k : ℂ) = (earlAnchorPhase (z k) : ℂ) * (η k / (‖η k‖ : ℂ)) := by
        simp [v, hη0]; rfl
      have hnb_val : Complex.normalizedBlaschkeFactor (η k) w =
          (starRingEnd ℂ (η k) / (‖η k‖ : ℂ)) * Complex.mobiusInvolution (η k) w := by
        rw [Complex.normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hη0,
          Complex.mobiusInvolution_def, Complex.star_def]
      rw [earlFactor, hvk_val, hnb_val]
      calc (earlAnchorPhase (z k) : ℂ) * Complex.mobiusInvolution (earlEta z τ k) w
          = (earlAnchorPhase (z k) : ℂ) * ((η k / ↑‖η k‖) * (starRingEnd ℂ (η k) / ↑‖η k‖)) *
              Complex.mobiusInvolution (η k) w := by rw [hdiv_eq, mul_one]
        _ = (earlAnchorPhase (z k) : ℂ) * (η k / ↑‖η k‖) *
              ((starRingEnd ℂ (η k) / ↑‖η k‖) * Complex.mobiusInvolution (η k) w) := by ring
  have hv_sum : Summable (fun k : ℕ ↦ ‖(v k : ℂ) - 1‖) := by
    have hz_tend : Tendsto (fun k ↦ ‖z k‖) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k ↦ 1 - ‖z k‖) atTop (𝓝 0) := hz_bl.2.tendsto_atTop_zero
      simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).congr fun k ↦
        by ring
    have hη_tend : Tendsto (fun k ↦ ‖η k‖) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k ↦ 1 - ‖η k‖) atTop (𝓝 0) := hη_bl.2.tendsto_atTop_zero
      simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).congr fun k ↦
        by ring
    have hev : ∀ᶠ k in atTop,
        ‖(v k : ℂ) - 1‖ ≤ 4 * (2 * r / (1 - r)) * (1 - ‖z k‖) := by
      filter_upwards [hz_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        hη_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hzk hηk
      have hzk_ne : z k ≠ 0 := norm_pos_iff.mp (by linarith)
      have hηk_ne : η k ≠ 0 := norm_pos_iff.mp (by linarith)
      have hvk_eq : (v k : ℂ) = (star (z k) / (‖z k‖ : ℂ)) * (η k / (‖η k‖ : ℂ)) := by
        simp [v, hηk_ne, earlAnchorPhase, hzk_ne]; rfl
      have hzz_eq : (star (z k) / (‖z k‖ : ℂ)) * (z k / (‖z k‖ : ℂ)) = 1 := by
        rw [div_mul_div_comm, priv_earl_star_mul_self, ← Complex.ofReal_mul, ← sq, div_self]
        exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hzk_ne))
      have hunit_z : ‖star (z k) / (‖z k‖ : ℂ)‖ = 1 := by
        rw [norm_div, norm_star, Complex.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hzk_ne)]
      have hnorm_sub : ‖(v k : ℂ) - 1‖ = ‖η k / (‖η k‖ : ℂ) - z k / (‖z k‖ : ℂ)‖ := by
        rw [hvk_eq, ← hzz_eq, ← mul_sub, norm_mul, hunit_z, one_mul]
      have hunit_diff : ‖η k / (‖η k‖ : ℂ) - z k / (‖z k‖ : ℂ)‖ ≤ 4 * ‖η k - z k‖ := by
        have hnum_eq : η k / (‖η k‖ : ℂ) - z k / (‖z k‖ : ℂ) =
            ((η k - z k) * (‖z k‖ : ℂ) + z k * ((‖z k‖ : ℂ) - (‖η k‖ : ℂ))) /
              ((‖η k‖ : ℂ) * (‖z k‖ : ℂ)) := by
          rw [div_sub_div _ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hηk_ne))
            (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzk_ne))]
          congr 1; ring
        rw [hnum_eq, norm_div, norm_mul, Complex.norm_of_nonneg (norm_nonneg _),
          Complex.norm_of_nonneg (norm_nonneg _)]
        have h1 : ‖(η k - z k) * (‖z k‖ : ℂ)‖ ≤ ‖η k - z k‖ * ‖z k‖ := by
          rw [norm_mul, Complex.norm_of_nonneg (norm_nonneg _)]
        have h2 : ‖z k * ((‖z k‖ : ℂ) - (‖η k‖ : ℂ))‖ ≤ ‖z k‖ * ‖η k - z k‖ := by
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (η k) (z k)) (norm_nonneg _)
        have hzk_pos : 0 < ‖z k‖ := norm_pos_iff.mpr hzk_ne
        have hηk_pos : 0 < ‖η k‖ := norm_pos_iff.mpr hηk_ne
        calc ‖(η k - z k) * ↑‖z k‖ + z k * (↑‖z k‖ - ↑‖η k‖)‖ / (‖η k‖ * ‖z k‖)
            ≤ (2 * ‖z k‖ * ‖η k - z k‖) / (‖η k‖ * ‖z k‖) :=
              div_le_div_of_nonneg_right ((norm_add_le _ _).trans (by linarith)) (by positivity)
          _ = 2 * ‖η k - z k‖ / ‖η k‖ := by field_simp [hzk_pos.ne', hηk_pos.ne']
          _ ≤ 2 * ‖η k - z k‖ / (1 / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
          _ = 4 * ‖η k - z k‖ := by ring
      rw [hnorm_sub]
      calc ‖η k / ↑‖η k‖ - z k / ↑‖z k‖‖ ≤ 4 * ‖η k - z k‖ := hunit_diff
        _ ≤ 4 * ((2 * r / (1 - r)) * (1 - ‖z k‖)) :=
            mul_le_mul_of_nonneg_left (priv_earl_norm_eta_sub_le (hz_bl.1 k) hr1 (hτ k))
              (by norm_num)
        _ = 4 * (2 * r / (1 - r)) * (1 - ‖z k‖) := by ring
    exact Summable.of_norm_bounded_eventually_nat (hz_bl.2.mul_left _)
      (hev.mono fun k hk ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hk)
  have hv_mult : Multipliable (fun k : ℕ ↦ (v k : ℂ)) := by
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable hv_sum
  have hv_prod_norm : ‖∏' k : ℕ, (v k : ℂ)‖ = 1 := by
    have hnorm : HasProd (fun k : ℕ ↦ ‖(v k : ℂ)‖) ‖∏' k : ℕ, (v k : ℂ)‖ := by
      refine (continuous_norm.continuousAt.tendsto.comp hv_mult.hasProd).congr fun s ↦ ?_
      exact norm_prod s (fun k ↦ (v k : ℂ))
    simp only [Circle.norm_coe] at hnorm
    exact (hasProd_one.unique hnorm).symm
  let u : Circle := ⟨∏' k : ℕ, (v k : ℂ), mem_sphere_zero_iff_norm.mpr hv_prod_norm⟩
  refine ⟨u, η, fun _ ↦ rfl, hη_dist, hη_bl, fun w hw ↦ ?_⟩
  have hnb_mult := Complex.multipliable_normalizedBlaschkeFactor hη_bl hw
  rw [Complex.blaschkeSeqMap_def, show (u : ℂ) = ∏' k : ℕ, (v k : ℂ) from rfl,
    ← hv_mult.tprod_mul hnb_mult]
  exact tprod_congr fun k ↦ hv_mul k w

private lemma priv_earl_tprod_split (f : ℕ → ℂ) (n : ℕ)
    (hsum : Summable (fun k : ℕ ↦ ‖f k - 1‖)) :
    (∏' k : ℕ, f k) = f n * ∏' j : {j : ℕ // j ≠ n}, f j.1 := by
  have hsub_sum : Summable (fun j : {j : ℕ // j ≠ n} ↦ ‖f j.1 - 1‖) :=
    hsum.comp_injective Subtype.val_injective
  have hsub : Multipliable (fun j : {j : ℕ // j ≠ n} ↦ f j.1) := by
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsub_sum
  have hhas : HasProd f (f n * ∏' j : {j : ℕ // j ≠ n}, f j.1) := by
    rw [HasProd, SummationFilter.unconditional_filter, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp hsub.hasProd (ε / (‖f n‖ + 1)) (by positivity))
    refine Filter.eventually_atTop.mpr ⟨insert n (s₀.image Subtype.val), fun s hs ↦ ?_⟩
    have hn_mem : n ∈ s := hs (Finset.mem_insert_self n _)
    let emb : {x : ℕ // x ∈ s.erase n} ↪ {j : ℕ // j ≠ n} :=
      ⟨fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩,
        fun _ _ hab ↦ Subtype.ext (congrArg (fun p : {j : ℕ // j ≠ n} ↦ p.1) hab)⟩
    let t : Finset {j : ℕ // j ≠ n} := (s.erase n).attach.map emb
    have ht_sub : s₀ ⊆ t := fun j hj ↦ by
      rw [Finset.mem_map]
      have hj_mem : j.1 ∈ s.erase n := Finset.mem_erase.mpr
        ⟨j.2, hs (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj))⟩
      exact ⟨⟨j.1, hj_mem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    have hprod_eq : (∏ k ∈ s, f k) = f n * ∏ j ∈ t, f j.1 := by
      rw [← Finset.mul_prod_erase s f hn_mem, Finset.prod_map]
      congr 1
      exact (Finset.prod_attach (s.erase n) f).symm
    rw [dist_eq_norm, hprod_eq, ← mul_sub, norm_mul]
    have h1 : ‖(∏ j ∈ t, f j.1) - ∏' j : {j : ℕ // j ≠ n}, f j.1‖ < ε / (‖f n‖ + 1) := by
      simpa [dist_eq_norm] using hs₀ t ht_sub
    have h2 : ‖f n‖ ≤ ‖f n‖ + 1 := by linarith
    have h3 : ‖f n‖ * ‖(∏ j ∈ t, f j.1) - ∏' j : {j : ℕ // j ≠ n}, f j.1‖ <
        (‖f n‖ + 1) * (ε / (‖f n‖ + 1)) := by
      rcases eq_or_lt_of_le (norm_nonneg (f n)) with h0 | hpos
      · rw [← h0, zero_mul]; positivity
      · exact mul_lt_mul' h2 h1 (norm_nonneg _) (by positivity)
    simpa [mul_div_cancel₀ _ (by positivity : (‖f n‖ + 1 : ℝ) ≠ 0)] using h3
  exact hhas.tprod_eq

/-- **Earl's constructive interpolation theorem** (J. Earl, 1970): for any $\gamma \in (0, 1)$,
there exists $c \in \mathbb{C}$ depending only on $\gamma$ (namely $c = 3 / \gamma^3$) such that
for every Blaschke sequence $(z_n)_{n \in \mathbb{N}}$ in $\mathbb{D}$ satisfying the Carleson
uniform separation bound $\inf_m \prod_{n \ne m} \rho(z_n, z_m) \ge \gamma$ and every bounded
sequence $(\zeta_n)_{n \in \mathbb{N}}$ in $\mathbb{C}$, there exist a sequence
$(\eta_n)_{n \in \mathbb{N}}$ in $\mathbb{D}$ and a Blaschke product $J_1$ with zero sequence
$(\eta_n)$ such that $\rho(z_n, \eta_n) \le \gamma / 3$ and
$c (\sup_k \|\zeta_k\|) J_1(z_n) = \zeta_n$ for all $n \in \mathbb{N}$. -/
theorem earl_interpolation {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ c : ℂ, ∀ {z : ℕ → ℂ}, Complex.IsBlaschkeSeq z →
      (∀ m : ℕ, γ ≤ ∏' n : {n : ℕ // n ≠ m}, TauCeti.pseudoHyperbolicExpr (z m) (z n.1)) →
      ∀ {ζ : ℕ → ℂ}, BddAbove (Set.range fun k ↦ ‖ζ k‖) →
      ∃ (η : ℕ → ℂ) (J₁ : ℂ → ℂ),
        Complex.IsDiskBlaschkeProductWithZeros J₁ η ∧
        (∀ n, η n ∈ ball (0 : ℂ) 1) ∧
        (∀ n, TauCeti.pseudoHyperbolicExpr (z n) (η n) ≤ γ / 3) ∧
        (∀ n, c * ((⨆ k : ℕ, ‖ζ k‖ : ℝ) : ℂ) * J₁ (z n) = ζ n) := by
  set r : ℝ := γ / 3
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  set c₀ : ℝ := 1 / (r * γ ^ 2)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  refine ⟨(c₀ : ℂ), fun {z} hz_bl hsep {ζ} hζ_bdd ↦ ?_⟩
  set S : ℝ := ⨆ k : ℕ, ‖ζ k‖
  have hS_nn : 0 ≤ S := Real.iSup_nonneg fun k ↦ norm_nonneg (ζ k)
  by_cases hS0 : S = 0
  · have hζ0 : ∀ k : ℕ, ζ k = 0 := fun k ↦ by
      have hk_le : ‖ζ k‖ ≤ S := le_ciSup hζ_bdd k
      rw [hS0] at hk_le
      exact norm_le_zero_iff.mp hk_le
    refine ⟨z, Complex.blaschkeSeqMap 1 z,
      isDiskBlaschkeProductWithZeros_blaschkeSeqMap 1 hz_bl, hz_bl.1,
      fun n ↦ by rw [TauCeti.pseudoHyperbolicExpr_self]; exact hr0.le,
      fun n ↦ by simp [hS0, hζ0 n]⟩
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    let wζ : ℕ → ℂ := fun k ↦ ζ k / (S : ℂ)
    have hwζ_le : ∀ k : ℕ, ‖wζ k‖ ≤ 1 := fun k ↦ by
      dsimp [wζ]
      rw [norm_div, Complex.norm_of_nonneg hS_nn, div_le_one hS_pos]
      exact le_ciSup hζ_bdd k
    let K : Set (ℕ → ℂ) := Set.univ.pi fun _ ↦ closedBall (0 : ℂ) r
    let P : ℕ → (ℕ → ℂ) → ℂ := fun k τ ↦
      ∏' j : {j : ℕ // j ≠ k}, earlFactor z τ j.1 (z k)
    let Ck : ℕ → ℝ := fun k ↦
      ((1 + ‖z k‖) / (1 - ‖z k‖)) +
        (2 * (1 + ‖z k‖) / (1 - ‖z k‖) ^ 2) * (2 * r / (1 - r))
    have hP_norm : ∀ τ ∈ K, ∀ k : ℕ, γ ^ 2 ≤ ‖P k τ‖ := fun τ hτ k ↦ by
      let η : ℕ → ℂ := earlEta z τ
      have hη_ball : ∀ j, η j ∈ ball (0 : ℂ) 1 :=
        fun j ↦ (priv_earl_eta_mem_ball (hz_bl.1 j) hr1 (hτ j (Set.mem_univ j))).1
      have hη_dist : ∀ j, TauCeti.pseudoHyperbolicExpr (z j) (η j) ≤ r :=
        fun j ↦ (priv_earl_eta_mem_ball (hz_bl.1 j) hr1 (hτ j (Set.mem_univ j))).2
      have hη_bl : Complex.IsBlaschkeSeq η :=
        priv_earl_isBlaschkeSeq_of_dist hz_bl hr1 hη_ball hη_dist
      have hmult_fac : Multipliable (fun j : {j : ℕ // j ≠ k} ↦ earlFactor z τ j.1 (z k)) := by
        have hsum : Summable (fun j : {j : ℕ // j ≠ k} ↦ ‖earlFactor z τ j.1 (z k) - 1‖) := by
          have hsub : Summable (fun j : {j : ℕ // j ≠ k} ↦ 1 - ‖z j.1‖) :=
            hz_bl.2.comp_injective Subtype.val_injective
          refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun j ↦ ?_) (hsub.mul_left (Ck k))
          exact priv_earl_norm_factor_sub_one_le (hz_bl.1 j.1) hr1
            (hτ j.1 (Set.mem_univ j.1)) (hz_bl.1 k)
        simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum
      have hnorm_prod :
          ‖P k τ‖ = ∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (η j.1) (z k) := by
        have hhas :
            HasProd (fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (η j.1) (z k))
              ‖P k τ‖ := by
          refine (continuous_norm.continuousAt.tendsto.comp hmult_fac.hasProd).congr fun s ↦ ?_
          change ‖∏ j ∈ s, earlFactor z τ j.1 (z k)‖ =
            ∏ j ∈ s, TauCeti.pseudoHyperbolicExpr (η j.1) (z k)
          rw [norm_prod]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [earlFactor, norm_mul, Circle.norm_coe, one_mul,
            ← pseudoHyperbolicExpr_eq_norm_mobiusInvolution]
        exact hhas.tprod_eq.symm
      rw [hnorm_prod]
      exact priv_earl_tprod_ge hγ0 hγ1 hz_bl.1 hsep hz_bl hη_ball hη_dist hη_bl k
    let F : (ℕ → ℂ) → (ℕ → ℂ) := fun τ k ↦
      -(star (earlAnchorPhase (z k) : ℂ)) * (wζ k / (c₀ : ℂ)) *
        ((1 - star (z k) * τ k) / (1 - z k * star (τ k))) / P k τ
    have hF_maps : Set.MapsTo F K K := fun τ hτ k _ ↦ by
      rw [mem_closedBall_zero_iff]
      have hzk1 : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz_bl.1 k)
      have hτk : ‖τ k‖ ≤ r := mem_closedBall_zero_iff.mp (hτ k (Set.mem_univ k))
      have hden_ne : 1 - z k * star (τ k) ≠ 0 := by
        have h1 : 1 - star (z k) * τ k ≠ 0 :=
          Complex.one_sub_star_mul_ne_zero hzk1 (hτk.trans hr1.le)
        have hst : star (1 - star (z k) * τ k) = 1 - z k * star (τ k) := by simp [mul_comm]
        rw [← hst]; exact star_ne_zero.mpr h1
      have hunit_ratio : ‖(1 - star (z k) * τ k) / (1 - z k * star (τ k))‖ = 1 := by
        have hst : star (1 - z k * star (τ k)) = 1 - star (z k) * τ k := by simp [mul_comm]
        rw [norm_div, ← hst, norm_star, div_self (norm_ne_zero_iff.mpr hden_ne)]
      have hP_ge : γ ^ 2 ≤ ‖P k τ‖ := hP_norm τ hτ k
      have hw_le : ‖wζ k / (c₀ : ℂ)‖ ≤ r * γ ^ 2 := by
        rw [norm_div, Complex.norm_of_nonneg hc₀_pos.le]
        calc ‖wζ k‖ / c₀ ≤ 1 / c₀ := div_le_div_of_nonneg_right (hwζ_le k) hc₀_pos.le
          _ = r * γ ^ 2 := by dsimp [c₀]; field_simp [hr0.ne', hγ0.ne']
      have hstar_coe : ‖star (earlAnchorPhase (z k) : ℂ)‖ = 1 := by
        rw [norm_star, Circle.norm_coe]
      have hnum_norm :
          ‖-(star (earlAnchorPhase (z k) : ℂ)) * (wζ k / (c₀ : ℂ)) *
              ((1 - star (z k) * τ k) / (1 - z k * star (τ k)))‖ = ‖wζ k / (c₀ : ℂ)‖ := by
        rw [norm_mul, norm_mul, norm_neg, hstar_coe, one_mul, hunit_ratio, mul_one]
      change ‖(-(star (earlAnchorPhase (z k) : ℂ)) * (wζ k / (c₀ : ℂ)) *
          ((1 - star (z k) * τ k) / (1 - z k * star (τ k)))) / P k τ‖ ≤ r
      rw [norm_div, hnum_norm]
      calc ‖wζ k / ↑c₀‖ / ‖P k τ‖
          ≤ (r * γ ^ 2) / γ ^ 2 := div_le_div₀ (by positivity) hw_le (pow_pos hγ0 2) hP_ge
        _ = r := by field_simp [hγ0.ne']
    have hF_cont : ContinuousOn F K := by
      rw [continuousOn_pi]
      intro k
      have hP_cont : ContinuousOn (P k) K := priv_earl_continuousOn_punctured_prod hz_bl hr1 k
      have hτk_cont : ContinuousOn (fun τ : ℕ → ℂ ↦ τ k) K := (continuous_apply k).continuousOn
      have hden_cont : ContinuousOn (fun τ : ℕ → ℂ ↦ 1 - z k * star (τ k)) K :=
        continuousOn_const.sub (continuousOn_const.mul hτk_cont.star)
      have hnum_cont : ContinuousOn (fun τ : ℕ → ℂ ↦
          -(star (earlAnchorPhase (z k) : ℂ)) * (wζ k / (c₀ : ℂ)) *
            ((1 - star (z k) * τ k) / (1 - z k * star (τ k)))) K := by
        refine (continuousOn_const.mul ((continuousOn_const.sub
          (continuousOn_const.mul hτk_cont)).div hden_cont fun τ hτ ↦ ?_))
        have hzk1 : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz_bl.1 k)
        have hτk : ‖τ k‖ ≤ r := mem_closedBall_zero_iff.mp (hτ k (Set.mem_univ k))
        have h1 : 1 - star (z k) * τ k ≠ 0 :=
          Complex.one_sub_star_mul_ne_zero hzk1 (hτk.trans hr1.le)
        have hst : star (1 - star (z k) * τ k) = 1 - z k * star (τ k) := by simp [mul_comm]
        rw [← hst]; exact star_ne_zero.mpr h1
      exact hnum_cont.div hP_cont fun τ hτ ↦
        norm_pos_iff.mp ((pow_pos hγ0 2).trans_le (hP_norm τ hτ k))
    have hK_ne : K.Nonempty := ⟨0, fun k _ ↦ mem_closedBall_zero_iff.mpr (by simpa using hr0.le)⟩
    have hK_cpt : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 r
    have hK_conv : Convex ℝ K := convex_pi fun _ _ ↦ convex_closedBall 0 r
    obtain ⟨τ, hτK, hτ_fix⟩ :=
      exists_isFixedPt_of_locallyConvexSpace hK_ne hK_cpt hK_conv hF_cont hF_maps
    obtain ⟨u, η, _, hη_dist, hη_bl, hprod_eq⟩ :=
      priv_earl_blaschke_identity hz_bl hr1 (fun k ↦ hτK k (Set.mem_univ k))
    refine ⟨η, Complex.blaschkeSeqMap u η,
      isDiskBlaschkeProductWithZeros_blaschkeSeqMap u hη_bl, hη_bl.1, hη_dist, fun n ↦ ?_⟩
    rw [← hprod_eq (z n) (hz_bl.1 n)]
    have hsum_all : Summable (fun k : ℕ ↦ ‖earlFactor z τ k (z n) - 1‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ priv_earl_norm_factor_sub_one_le (hz_bl.1 k) hr1 (hτK k (Set.mem_univ k))
          (hz_bl.1 n))
        (hz_bl.2.mul_left (Ck n))
    have hsplit := priv_earl_tprod_split (fun k ↦ earlFactor z τ k (z n)) n hsum_all
    have hfix_n : τ n = F τ n := (congrFun hτ_fix.eq n).symm
    have hzk1 : ‖z n‖ < 1 := mem_ball_zero_iff.mp (hz_bl.1 n)
    have hτn_lt : ‖τ n‖ < 1 := (mem_closedBall_zero_iff.mp (hτK n (Set.mem_univ n))).trans_lt hr1
    have hden_ne : 1 - star (z n) * τ n ≠ 0 := Complex.one_sub_star_mul_ne_zero hzk1 hτn_lt.le
    have hconj_ne : 1 - z n * star (τ n) ≠ 0 := by
      have hst : star (1 - star (z n) * τ n) = 1 - z n * star (τ n) := by simp [mul_comm]
      rw [← hst]; exact star_ne_zero.mpr hden_ne
    have hP_ne : P n τ ≠ 0 := norm_pos_iff.mp ((pow_pos hγ0 2).trans_le (hP_norm τ hτK n))
    have hfac_n : earlFactor z τ n (z n) =
        -(earlAnchorPhase (z n) : ℂ) * τ n * ((1 - z n * star (τ n)) / (1 - star (z n) * τ n)) := by
      rw [earlFactor, earlEta, priv_earl_factor_self_apply (hz_bl.1 n) hτn_lt]
      ring
    have hunit_phase : (earlAnchorPhase (z n) : ℂ) * star (earlAnchorPhase (z n) : ℂ) = 1 := by
      rw [priv_earl_mul_star_self, Circle.norm_coe, one_pow, Complex.ofReal_one]
    have hprod_eval : (∏' k : ℕ, earlFactor z τ k (z n)) = wζ n / (c₀ : ℂ) := by
      rw [hsplit, hfac_n]
      change -(earlAnchorPhase (z n) : ℂ) * τ n *
          ((1 - z n * star (τ n)) / (1 - star (z n) * τ n)) * P n τ = wζ n / (c₀ : ℂ)
      have hF_eval : τ n =
          -(star (earlAnchorPhase (z n) : ℂ)) * (wζ n / (c₀ : ℂ)) *
            ((1 - star (z n) * τ n) / (1 - z n * star (τ n))) / P n τ := hfix_n
      let q : ℂ := ((1 - z n * star (τ n)) / (1 - star (z n) * τ n))
      let r_val : ℂ := ((1 - star (z n) * τ n) / (1 - z n * star (τ n)))
      calc -(earlAnchorPhase (z n) : ℂ) * τ n * q * P n τ
          = -(earlAnchorPhase (z n) : ℂ) *
              (-(star (earlAnchorPhase (z n) : ℂ)) * (wζ n / (c₀ : ℂ)) * r_val / P n τ) *
              q * P n τ := congrArg (fun x ↦ -(earlAnchorPhase (z n) : ℂ) * x * q * P n τ) hF_eval
        _ = ((earlAnchorPhase (z n) : ℂ) * star (earlAnchorPhase (z n) : ℂ)) * (wζ n / (c₀ : ℂ)) *
              ((r_val * q) * (P n τ / P n τ)) := by ring
        _ = wζ n / (c₀ : ℂ) := by
              have hqr : r_val * q = 1 := by
                dsimp [r_val, q]
                field_simp [hden_ne, hconj_ne]
                exact div_self (mul_ne_zero hden_ne hconj_ne)
              rw [hunit_phase, hqr, div_self hP_ne]
              ring
    rw [hprod_eval]
    dsimp [wζ]
    field_simp [Complex.ofReal_ne_zero.mpr hc₀_pos.ne', Complex.ofReal_ne_zero.mpr hS_pos.ne']

end EarlFixedPoint

end Papers.arxiv_2208_03706
