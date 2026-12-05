module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, Saurabh
   Verma, "Vector-valued fractal functions: Fractal dimension and Fractional calculus",
   arXiv:2205.00892, https://arxiv.org/abs/2205.00892. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00892.FractionalDerivativeAndMeasure

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Section 4: Differentiability and Invariant-Measure Dimension of Fractional FIFs

Formalizes the final statements of Section 4, Theorem 4.5 (parts `(2ii)` and `(3)`, lines
969–982) of Manuj Verma, Amit Priyadarshi, and Saurabh Verma, *"Vector-valued fractal functions:
Fractal dimension and Fractional calculus"* (`arXiv:2205.00892`):

- `theorem_4_5_part2ii`, `theorem_4_5_part2ii_endpoint_counterexample`, and
  `theorem_4_5_part2ii_beta_ge_one_counterexample` (Theorem 4.5(2ii), L969): under
  $q_k \in \mathcal{HC}^\sigma(J)$ ($0 < \sigma < 1$), $|\alpha_k| / a_k^\sigma < 1$,
  $0 < \beta < 1$, and $\beta + \sigma > 1$:
  - Unconditionally on $J$, ${}_{x_0}\mathfrak{I}^\beta h$ is continuous and of bounded variation
    with $\dim_H = \underline{\dim}_B = \overline{\dim}_B = 1$, and is differentiable within $J$
    at every $t \in (x_0, x_N]$, with derivative $(\beta + \sigma - 1)$-Hölder continuous on every
    compact subinterval $[c, x_N]$ ($c \in (x_0, x_N)$) and coordinate graph dimensions
    $1 \le \dim_H \le \overline{\dim}_B \le 3 - \beta - \sigma$ on $[c, x_N]$.
  - When $h(x_0) = \mathbf{0}$, differentiability within $J$, $(\beta + \sigma - 1)$-Hölder
    continuity of the derivative, and coordinate graph bounds
    $1 \le \dim_H \le \overline{\dim}_B \le 3 - \beta - \sigma$ hold on all of $J$; for
    $h \equiv \mathbf{1}$ (`example44Setup`), differentiability at $x_0$ fails, and without
    $\beta < 1$ (e.g. $\beta = 2, \sigma = 1/2$ on `linearZeroSetup` with $h(0) = 0$), both
    $(\beta + \sigma - 1)$-Hölder regularity and $3 - \beta - \sigma \ge 1$ fail.
- `theorem_4_5_part3` and `theorem_4_5_part3_euclidean` (Theorem 4.5(3), L973): for $N \ge 2$,
  $\beta > 0$, and any probability vector $p$, the unique invariant Borel probability measure
  $\mu^*$ on `(S.rlSetup β hβ).shearedSpace` (and its Euclidean graph analogue under Euclidean
  contractivity $s_k$) satisfies $\overline{\dim}_{\mathrm{H}}(\mu^*) \le$
  `ifsLyapunovDim p s` $= (\sum_k p_k \log p_k) / (\sum_k p_k \log s_k)$ with
  $s_k = \max\{|a_k|, |a_k^\beta \alpha_k|\}$.

## Source correspondence

- `main.tex`, Section 4, Theorem (lines 969–982).

## Formalization notes

- In Theorem 4.5(2ii) (L969–L971), the paper writes only $\beta + \sigma > 1$, omitting both:
  (a) the upper bound $\beta < 1$ (scoped only to `(2i)` at L967; more generally
  $\beta + \sigma \le 2$ is necessary since for $\beta = 2, \sigma = 1/2$ on `linearZeroSetup`
  with $h(0) = 0$, $3 - \beta - \sigma = 1/2 < 1 \le \dim_H$ and any non-constant derivative
  fails to be $(3/2)$-Hölder on $[0, 1]$), and
  (b) the initial condition $h(x_0) = \mathbf{0}$ required for differentiability at $x_0$ and
  global $(\beta + \sigma - 1)$-Hölder regularity of
  $\frac{\mathrm{d}}{\mathrm{d}t}({}_{x_0}\mathfrak{I}^\beta h)$ on $J$ (since
  ${}_0\mathfrak{I}^\beta \mathbf{1}(t) = t^\beta / \Gamma(\beta + 1)$ has unbounded derivative
  at $t = 0$). We prove the unconditional results on $(x_0, x_N]$ and $[c, x_N]$ under
  $0 < \beta < 1$, the full-$J$ statement under $h(x_0) = \mathbf{0}$, and explicit counterexamples
  on `example44Setup` and `linearZeroSetup`.
- In Theorem 4.5(3) (L973), as in Theorems 3.6 and `\ref{dimM}`, the contraction factor
  $s_k = \max\{|a_k|, |a_k^\beta \alpha_k|\}$ holds with respect to the sheared metric $d_0$ on
  `(S.rlSetup β hβ).shearedSpace` without Lipschitz hypotheses on $Q_k$, and on Euclidean graphs
  whenever the rescaled branch maps satisfy Euclidean contractivity bounds $s_k$.
-/

public section

namespace Papers.arxiv_2205_00892

open Dynamics Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

private lemma boundedVariationOn_add_of_congr {E : Type*} [NormedAddCommGroup E]
    {f f₁ f₂ : ℝ → E} {s : Set ℝ} (heq : EqOn f (fun t ↦ f₁ t + f₂ t) s)
    (h1 : BoundedVariationOn f₁ s) (h2 : BoundedVariationOn f₂ s) :
    BoundedVariationOn f s :=
  (h1.add h2).congr heq.symm

private lemma holderOnWith_of_lipschitzOnWith_Icc {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {c b : ℝ} {K₁ : ℝ≥0} {η : ℝ≥0} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hf : LipschitzOnWith K₁ f (Icc c b)) :
    HolderOnWith (Real.toNNReal ((K₁ : ℝ) * max 1 (b - c) ^ (1 - (η : ℝ)))) η f (Icc c b) := by
  let M : ℝ := max 1 (b - c) ^ (1 - (η : ℝ))
  have hM_nn : 0 ≤ M := by
    have h1 : (0 : ℝ) ≤ max 1 (b - c) := zero_le_one.trans (le_max_left _ _)
    exact Real.rpow_nonneg h1 _
  have hK_nn : 0 ≤ (K₁ : ℝ) * M := mul_nonneg K₁.coe_nonneg hM_nn
  intro x hx y hy
  rw [edist_dist, edist_dist]
  have hd_le : dist x y ≤ max 1 (b - c) := by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.1, hy.2, le_max_right (1 : ℝ) (b - c)],
      by linarith [hx.2, hy.1, le_max_right (1 : ℝ) (b - c)]⟩
  have hdist_pow : dist x y ≤ M * dist x y ^ (η : ℝ) := by
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hd_pos
    · rw [← hd0, Real.zero_rpow (NNReal.coe_pos.mpr hη0).ne', mul_zero]
    · conv_lhs =>
        rw [← Real.rpow_one (dist x y),
          show (1 : ℝ) = (1 - (η : ℝ)) + (η : ℝ) by ring, Real.rpow_add hd_pos]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hd_pos.le hd_le (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hη1)))
        (Real.rpow_pos_of_pos hd_pos _).le
  have hlip := hf.dist_le_mul x hx y hy
  have hhd : dist (f x) (f y) ≤ ((K₁ : ℝ) * M) * dist x y ^ (η : ℝ) :=
    hlip.trans (by
      calc (K₁ : ℝ) * dist x y ≤ (K₁ : ℝ) * (M * dist x y ^ (η : ℝ)) :=
            mul_le_mul_of_nonneg_left hdist_pow K₁.coe_nonneg
        _ = ((K₁ : ℝ) * M) * dist x y ^ (η : ℝ) := by ring)
  refine (ENNReal.ofReal_le_ofReal hhd).trans_eq ?_
  rw [ENNReal.ofReal_mul hK_nn, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ hK_nn, ENNReal.ofReal_rpow_of_nonneg dist_nonneg η.coe_nonneg]

/-- **Section 4, Theorem 4.5(2ii)** (L969): if $0 < \sigma < 1$, each perturbation $q_k$ is
$\sigma$-Hölder continuous on $J = [x_0, x_N]$, $|\alpha_k| / a_k^\sigma < 1$ for all
$k \in \mathrm{Fin}\,N$, $0 < \beta < 1$, and $\beta + \sigma > 1$, then:
1. Unconditionally on $J$, ${}_{x_0}\mathfrak{I}^\beta h$ is continuous and of bounded variation
   with $\dim_H(G({}_{x_0}\mathfrak{I}^\beta h)) =
   \underline{\dim}_B(G({}_{x_0}\mathfrak{I}^\beta h)) =
   \overline{\dim}_B(G({}_{x_0}\mathfrak{I}^\beta h)) = 1$.
2. Unconditionally at every $t \in (x_0, x_N]$, ${}_{x_0}\mathfrak{I}^\beta h$ is
   differentiable within $J$.
3. Unconditionally on every compact subinterval $[c, x_N]$ ($c \in (x_0, x_N)$),
   $\frac{\mathrm{d}}{\mathrm{d}t}({}_{x_0}\mathfrak{I}^\beta h)$ is
   $(\beta + \sigma - 1)$-Hölder continuous and every coordinate graph satisfies
   $1 \le \dim_H \le \overline{\dim}_B \le 3 - \beta - \sigma$.
4. When $h(x_0) = \mathbf{0}$, differentiability within $J$,
   $(\beta + \sigma - 1)$-Hölder continuity of the derivative, and the coordinate graph dimension
   bounds $1 \le \dim_H \le \overline{\dim}_B \le 3 - \beta - \sigma$ hold on all of $J$. -/
theorem theorem_4_5_part2ii {N M : ℕ} [NeZero N] (S : FIFSetup N M)
    {C_q σ : ℝ≥0} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hq : ∀ k : Fin N, HolderOnWith C_q σ (S.q k) S.domain)
    (hcontr : ∀ k : Fin N, |S.α k| / S.a k ^ (σ : ℝ) < 1)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβσ : 1 < β + (σ : ℝ)) :
    (ContinuousOn (rlIntegral β (S.x 0) S.h) S.domain ∧
      BoundedVariationOn (rlIntegral β (S.x 0) S.h) S.domain ∧
      dimH (Set.graphOn (rlIntegral β (S.x 0) S.h) S.domain) = 1 ∧
      Metric.lowerBoxDim (Set.graphOn (rlIntegral β (S.x 0) S.h) S.domain) = 1 ∧
      Metric.upperBoxDim (Set.graphOn (rlIntegral β (S.x 0) S.h) S.domain) = 1) ∧
    (∀ t ∈ Ioc (S.x 0) (S.x (Fin.last N)),
      DifferentiableWithinAt ℝ (rlIntegral β (S.x 0) S.h) S.domain t) ∧
    (∀ c ∈ Ioo (S.x 0) (S.x (Fin.last N)),
      (∃ K : ℝ≥0, HolderOnWith K (Real.toNNReal (β + (σ : ℝ) - 1))
        (derivWithin (rlIntegral β (S.x 0) S.h) S.domain) (Icc c (S.x (Fin.last N)))) ∧
      (∀ i : Fin M,
        1 ≤ dimH (Set.graphOn
          (fun t ↦ derivWithin (rlIntegral β (S.x 0) S.h) S.domain t i)
          (Icc c (S.x (Fin.last N)))) ∧
        dimH (Set.graphOn
          (fun t ↦ derivWithin (rlIntegral β (S.x 0) S.h) S.domain t i)
          (Icc c (S.x (Fin.last N)))) ≤
          Metric.upperBoxDim (Set.graphOn
            (fun t ↦ derivWithin (rlIntegral β (S.x 0) S.h) S.domain t i)
            (Icc c (S.x (Fin.last N)))) ∧
        Metric.upperBoxDim (Set.graphOn
          (fun t ↦ derivWithin (rlIntegral β (S.x 0) S.h) S.domain t i)
          (Icc c (S.x (Fin.last N)))) ≤
          ENNReal.ofReal (3 - β - (σ : ℝ)))) ∧
    (S.h (S.x 0) = 0 →
      (∀ t ∈ S.domain,
        DifferentiableWithinAt ℝ (rlIntegral β (S.x 0) S.h) S.domain t) ∧
      (∃ K : ℝ≥0, HolderOnWith K (Real.toNNReal (β + (σ : ℝ) - 1))
        (derivWithin (rlIntegral β (S.x 0) S.h) S.domain) S.domain) ∧
      (∀ i : Fin M,
        1 ≤ dimH (Set.graphOn
          (fun t ↦ derivWithin (rlIntegral β (S.x 0) S.h) S.domain t i) S.domain) ∧
        dimH (Set.graphOn
          (fun t ↦ derivWithin (rlIntegral β (S.x 0) S.h) S.domain t i) S.domain) ≤
          Metric.upperBoxDim (Set.graphOn
            (fun t ↦ derivWithin (rlIntegral β (S.x 0) S.h) S.domain t i) S.domain) ∧
        Metric.upperBoxDim (Set.graphOn
          (fun t ↦ derivWithin (rlIntegral β (S.x 0) S.h) S.domain t i) S.domain) ≤
          ENNReal.ofReal (3 - β - (σ : ℝ)))) := by
  let a := S.x 0
  let b := S.x (Fin.last N)
  have hab : a < b := S.x_zero_lt_last
  have hσ0_r : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ0
  have hσ1_r : (σ : ℝ) < 1 := NNReal.coe_lt_one.mpr hσ1
  have hη_pos : 0 < β + (σ : ℝ) - 1 := sub_pos.mpr hβσ
  have hη_lt1 : β + (σ : ℝ) - 1 < 1 := by linarith
  let η : ℝ≥0 := Real.toNNReal (β + (σ : ℝ) - 1)
  have hη0 : 0 < η := Real.toNNReal_pos.mpr hη_pos
  have hη1 : η ≤ 1 := Real.toNNReal_le_one.mpr hη_lt1.le
  have hη_coe : (η : ℝ) = β + (σ : ℝ) - 1 := Real.coe_toNNReal _ hη_pos.le
  obtain ⟨C_h, hCh⟩ := theorem_BBVL3 S hσ0 hσ1.le hq hcontr
  let g : ℝ → EuclideanSpace ℝ (Fin M) := fun t ↦ S.h t - S.h a
  have hg_cont : ContinuousOn g (Icc a b) := S.continuousOn_h.sub continuousOn_const
  have hga : g a = 0 := sub_self _
  have hg_hold : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖g s - g t‖ ≤ (C_h : ℝ) * |s - t| ^ (σ : ℝ) := by
    intro s hs t ht
    have h := hCh.dist_le hs ht
    simpa [g, sub_sub_sub_cancel_right, dist_eq_norm, Real.dist_eq] using h
  obtain ⟨K_m, hKm⟩ := holderOnWith_marchaudDeriv_of_zero_left hβ0 hβ1 hσ0_r hσ1_r hβσ
    hg_cont hga C_h.coe_nonneg hg_hold
  have hftc := hasDerivWithinAt_rlIntegral_of_zero_left hβ0 hβ1 hσ0_r hσ1_r hβσ hab
    hg_cont hga C_h.coe_nonneg hg_hold
  let b_vec : ℝ → EuclideanSpace ℝ (Fin M) :=
    fun t ↦ ((t - a) ^ β / Real.Gamma (β + 1)) • S.h a
  have hdecomp : EqOn (rlIntegral β a S.h) (fun t ↦ b_vec t + rlIntegral β a g t) (Icc a b) := by
    intro t ht
    have h1 : RiemannLiouvilleIntegrable β a (fun _ ↦ S.h a) t :=
      ContinuousOn.riemannLiouvilleIntegrable hβ0 continuousOn_const
    have h2 : RiemannLiouvilleIntegrable β a g t :=
      ContinuousOn.riemannLiouvilleIntegrable hβ0 (hg_cont.mono (Icc_subset_Icc_right ht.2))
    calc rlIntegral β a S.h t
        = riemannLiouvilleIntegral β a ((fun _ ↦ S.h a) + g) t :=
            riemannLiouvilleIntegral_congr fun s _ ↦ by simp [g]
      _ = b_vec t + rlIntegral β a g t := by
          rw [riemannLiouvilleIntegral_add h1 h2,
            riemannLiouvilleIntegral_const hβ0 ht.1 (S.h a), rlIntegral_def]
  have hrl_cont : ContinuousOn (rlIntegral β a S.h) (Icc a b) :=
    continuousOn_riemannLiouvilleIntegral hβ0 hab.le S.continuousOn_h
  have hb_bv : BoundedVariationOn b_vec (Icc a b) := by
    let sc : ℝ → ℝ := fun t ↦ (t - a) ^ β / Real.Gamma (β + 1)
    have hG1 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hmono : MonotoneOn sc (Icc a b) := fun x hx y _ hxy ↦
      div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (sub_nonneg.mpr hx.1) (sub_le_sub_right hxy a) hβ0.le) hG1.le
    have hbdd : ∀ x ∈ Icc a b, |sc x| ≤ (b - a) ^ β / Real.Gamma (β + 1) := fun x hx ↦ by
      dsimp [sc]
      rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.1) β) hG1.le)]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (sub_nonneg.mpr hx.1) (sub_le_sub_right hx.2 a) hβ0.le) hG1.le
    have hlip : LipschitzWith (‖S.h a‖₊) (fun r : ℝ ↦ r • S.h a) :=
      LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ by
        rw [dist_eq_norm, Real.dist_eq, ← sub_smul, norm_smul, Real.norm_eq_abs, coe_nnNorm,
          mul_comm]
    exact hlip.comp_boundedVariationOn (hmono.boundedVariationOn hbdd)
  have hg_rl_bv : BoundedVariationOn (rlIntegral β a g) (Icc a b) := by
    have hm_cont : ContinuousOn (marchaudDeriv β a g) (Icc a b) :=
      hKm.continuousOn hη0
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
    let B₀ : ℝ≥0 := Real.toNNReal (max 0 B)
    have hlip : LipschitzOnWith B₀ (rlIntegral β a g) (Icc a b) :=
      (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun t ht ↦ hftc.2 t ht) fun t ht ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_left 0 B)]
        exact (hB t ht).trans (le_max_right 0 B)
    have hid_bv : BoundedVariationOn (id : ℝ → ℝ) (Icc a b) := by
      rw [BoundedVariationOn, eVariationOn_id_Icc]; exact ENNReal.ofReal_ne_top
    exact hlip.comp_boundedVariationOn (mapsTo_id _) hid_bv
  have hrl_bv : BoundedVariationOn (rlIntegral β a S.h) (Icc a b) :=
    boundedVariationOn_add_of_congr hdecomp hb_bv hg_rl_bv
  have hpart1 : ContinuousOn (rlIntegral β a S.h) S.domain ∧
      BoundedVariationOn (rlIntegral β a S.h) S.domain ∧
      dimH (Set.graphOn (rlIntegral β a S.h) S.domain) = 1 ∧
      Metric.lowerBoxDim (Set.graphOn (rlIntegral β a S.h) S.domain) = 1 ∧
      Metric.upperBoxDim (Set.graphOn (rlIntegral β a S.h) S.domain) = 1 :=
    ⟨hrl_cont, hrl_bv,
      dimH_graphOn_Icc_eq_one_of_boundedVariationOn hab hrl_bv,
      lowerBoxDim_graphOn_Icc_eq_one_of_boundedVariationOn hab hrl_bv,
      upperBoxDim_graphOn_Icc_eq_one_of_boundedVariationOn hab hrl_bv⟩
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  have hG1_eq : Real.Gamma (β + 1) = β * Real.Gamma β := Real.Gamma_add_one hβ0.ne'
  let b_deriv : ℝ → EuclideanSpace ℝ (Fin M) :=
    fun t ↦ ((t - a) ^ (β - 1) / Real.Gamma β) • S.h a
  let full_deriv : ℝ → EuclideanSpace ℝ (Fin M) := fun t ↦ b_deriv t + marchaudDeriv β a g t
  have hderiv_Ioc : ∀ t ∈ Ioc a b,
      HasDerivWithinAt (rlIntegral β a S.h) (full_deriv t) (Icc a b) t := by
    intro t ht
    have hta_pos : 0 < t - a := sub_pos.mpr ht.1
    have hb_at : HasDerivAt b_vec (b_deriv t) t := by
      have hs : HasDerivAt (fun u : ℝ ↦ (u - a) ^ β / Real.Gamma (β + 1))
          ((t - a) ^ (β - 1) / Real.Gamma β) t := by
        have h1 := ((hasDerivAt_id' t).sub_const a).rpow_const (p := β) (Or.inl hta_pos.ne')
        have h2 := h1.div_const (Real.Gamma (β + 1))
        refine h2.congr_deriv ?_
        rw [one_mul, hG1_eq]
        field_simp [hβ0.ne', hG.ne']
      simpa [b_vec, b_deriv] using hs.smul_const (S.h a)
    have hadd := hb_at.hasDerivWithinAt.add (hftc.2 t ⟨ht.1.le, ht.2⟩)
    exact hadd.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun y hy ↦ hdecomp hy)
      (hdecomp ⟨ht.1.le, ht.2⟩)
  have hderivWithin_Ioc : ∀ t ∈ Ioc a b,
      derivWithin (rlIntegral β a S.h) (Icc a b) t = full_deriv t := fun t ht ↦
    (hderiv_Ioc t ht).derivWithin (uniqueDiffOn_Icc hab t ⟨ht.1.le, ht.2⟩)
  refine ⟨hpart1, fun t ht ↦ (hderiv_Ioc t ht).differentiableWithinAt, fun c hc ↦ ?_,
    fun hh0 ↦ ?_⟩
  · let K_b_lip : ℝ≥0 := Real.toNNReal ((1 - β) * (c - a) ^ (β - 2) / Real.Gamma β * ‖S.h a‖)
    have hca_pos : 0 < c - a := sub_pos.mpr hc.1
    have hKb_nn : 0 ≤ (1 - β) * (c - a) ^ (β - 2) / Real.Gamma β * ‖S.h a‖ := by
      have : 0 ≤ 1 - β := by linarith
      positivity
    have hbd_lip : LipschitzOnWith K_b_lip b_deriv (Icc c b) := by
      have hderiv_bd : ∀ t ∈ Icc c b, HasDerivWithinAt b_deriv
          (((β - 1) * (t - a) ^ (β - 2) / Real.Gamma β) • S.h a) (Icc c b) t := by
        intro t ht
        have hta_pos : 0 < t - a := hca_pos.trans_le (sub_le_sub_right ht.1 a)
        have h1 := ((hasDerivAt_id' t).sub_const a).rpow_const (p := β - 1) (Or.inl hta_pos.ne')
        have h2 := h1.div_const (Real.Gamma β)
        have h3 := (h2.smul_const (S.h a)).hasDerivWithinAt (s := Icc c b)
        refine h3.congr_deriv ?_
        congr 1
        rw [show β - 1 - 1 = β - 2 by ring]
        ring
      refine (convex_Icc c b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hderiv_bd fun t ht ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hKb_nn]
      have hta_ge : c - a ≤ t - a := sub_le_sub_right ht.1 a
      have hrpow_le : (t - a) ^ (β - 2) ≤ (c - a) ^ (β - 2) :=
        Real.rpow_le_rpow_of_nonpos hca_pos hta_ge (by linarith)
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hG,
        abs_of_pos (Real.rpow_pos_of_pos (hca_pos.trans_le hta_ge) _),
        abs_of_nonpos (by linarith : β - 1 ≤ 0), neg_sub]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le (by linarith)) hG.le)
        (norm_nonneg _)
    let K_b : ℝ≥0 := Real.toNNReal ((K_b_lip : ℝ) * max 1 (b - c) ^ (1 - (η : ℝ)))
    have hKb : HolderOnWith K_b η b_deriv (Icc c b) :=
      holderOnWith_of_lipschitzOnWith_Icc hη0 hη1 hbd_lip
    have hKm_sub : HolderOnWith K_m η (marchaudDeriv β a g) (Icc c b) :=
      hKm.mono (Icc_subset_Icc_left hc.1.le)
    have hfull_hold : HolderOnWith (K_b + K_m) η full_deriv (Icc c b) := by
      intro x hx y hy
      rw [edist_dist, dist_eq_norm]
      have htri : ENNReal.ofReal
          ‖(b_deriv x - b_deriv y) + (marchaudDeriv β a g x - marchaudDeriv β a g y)‖ ≤
          edist (b_deriv x) (b_deriv y) +
            edist (marchaudDeriv β a g x) (marchaudDeriv β a g y) := by
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
          ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
      have heq_sub : full_deriv x - full_deriv y =
          (b_deriv x - b_deriv y) + (marchaudDeriv β a g x - marchaudDeriv β a g y) := by
        dsimp [full_deriv]; abel
      rw [heq_sub]
      calc ENNReal.ofReal
            ‖(b_deriv x - b_deriv y) + (marchaudDeriv β a g x - marchaudDeriv β a g y)‖
          ≤ edist (b_deriv x) (b_deriv y) +
              edist (marchaudDeriv β a g x) (marchaudDeriv β a g y) := htri
        _ ≤ (K_b : ℝ≥0∞) * edist x y ^ (η : ℝ) +
              (K_m : ℝ≥0∞) * edist x y ^ (η : ℝ) :=
            add_le_add (hKb x hx y hy) (hKm_sub x hx y hy)
        _ = ↑(K_b + K_m) * edist x y ^ (η : ℝ) := by rw [ENNReal.coe_add, add_mul]
    have hderiv_hold : HolderOnWith (K_b + K_m) η
        (derivWithin (rlIntegral β a S.h) S.domain) (Icc c b) := by
      intro x hx y hy
      have hx' : x ∈ Ioc a b := ⟨hc.1.trans_le hx.1, hx.2⟩
      have hy' : y ∈ Ioc a b := ⟨hc.1.trans_le hy.1, hy.2⟩
      rw [show S.domain = Icc a b from rfl, hderivWithin_Ioc x hx', hderivWithin_Ioc y hy']
      exact hfull_hold x hx y hy
    refine ⟨⟨K_b + K_m, hderiv_hold⟩, ?_⟩
    intro i
    have hcoord_hold : HolderOnWith (K_b + K_m) η
        (fun t ↦ derivWithin (rlIntegral β a S.h) S.domain t i) (Icc c b) := by
      intro x hx y hy
      have hc_le : edist (derivWithin (rlIntegral β a S.h) S.domain x i)
          (derivWithin (rlIntegral β a S.h) S.domain y i) ≤
          edist (derivWithin (rlIntegral β a S.h) S.domain x)
            (derivWithin (rlIntegral β a S.h) S.domain y) := by
        rw [edist_dist, edist_dist]
        exact ENNReal.ofReal_le_ofReal
          (by simpa [Real.dist_eq, dist_eq_norm] using
            PiLp.norm_apply_le (derivWithin (rlIntegral β a S.h) S.domain x -
              derivWithin (rlIntegral β a S.h) S.domain y) i)
      exact hc_le.trans (hderiv_hold x hx y hy)
    have hub := upperBoxDim_graphOn_Icc_le_of_holderOnWith hη0 hη1 hcoord_hold
    rw [hη_coe, show 2 - (β + (σ : ℝ) - 1) = 3 - β - (σ : ℝ) by ring] at hub
    exact ⟨one_le_dimH_graphOn_Icc hc.2, Metric.dimH_le_upperBoxDim _, hub⟩
  · have hEq_g : EqOn (rlIntegral β a S.h) (rlIntegral β a g) (Icc a b) := fun t ht ↦ by
      rw [hdecomp ht]
      dsimp [b_vec, a]
      rw [hh0, smul_zero, zero_add]
    have hderiv_all : ∀ t ∈ Icc a b,
        HasDerivWithinAt (rlIntegral β a S.h) (marchaudDeriv β a g t) (Icc a b) t := fun t ht ↦
      (hftc.2 t ht).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun y hy ↦ hEq_g hy) (hEq_g ht)
    have hdw_eq : ∀ t ∈ Icc a b,
        derivWithin (rlIntegral β a S.h) (Icc a b) t = marchaudDeriv β a g t := fun t ht ↦
      (hderiv_all t ht).derivWithin (uniqueDiffOn_Icc hab t ht)
    have hdw_hold : HolderOnWith K_m η (derivWithin (rlIntegral β a S.h) S.domain) S.domain := by
      intro x hx y hy
      rw [show S.domain = Icc a b from rfl] at hx hy ⊢
      rw [hdw_eq x hx, hdw_eq y hy]
      exact hKm x hx y hy
    refine ⟨fun t ht ↦ (hderiv_all t ht).differentiableWithinAt, ⟨K_m, hdw_hold⟩, fun i ↦ ?_⟩
    have hcoord_hold : HolderOnWith K_m η
        (fun t ↦ derivWithin (rlIntegral β a S.h) S.domain t i) S.domain := by
      intro x hx y hy
      have hc_le : edist (derivWithin (rlIntegral β a S.h) S.domain x i)
          (derivWithin (rlIntegral β a S.h) S.domain y i) ≤
          edist (derivWithin (rlIntegral β a S.h) S.domain x)
            (derivWithin (rlIntegral β a S.h) S.domain y) := by
        rw [edist_dist, edist_dist]
        exact ENNReal.ofReal_le_ofReal
          (by simpa [Real.dist_eq, dist_eq_norm] using
            PiLp.norm_apply_le (derivWithin (rlIntegral β a S.h) S.domain x -
              derivWithin (rlIntegral β a S.h) S.domain y) i)
      exact hc_le.trans (hdw_hold x hx y hy)
    have hub := upperBoxDim_graphOn_Icc_le_of_holderOnWith hη0 hη1 hcoord_hold
    rw [hη_coe, show 2 - (β + (σ : ℝ) - 1) = 3 - β - (σ : ℝ) by ring] at hub
    exact ⟨one_le_dimH_graphOn_Icc hab, Metric.dimH_le_upperBoxDim _, hub⟩

/-- **Endpoint counterexample for Theorem 4.5(2ii)**: on `example44Setup` ($h \equiv 1$ on $[0, 1]$,
which satisfies every hypothesis of Theorem 4.5(2) with $C_q = 0$ and $\alpha_k = 0$), for every
$0 < \beta < 1$, ${}_0\mathfrak{I}^\beta h(t) = t^\beta / \Gamma(\beta + 1)$ is **not**
differentiable within $[0, 1]$ at the left endpoint $x_0 = 0$. -/
theorem theorem_4_5_part2ii_endpoint_counterexample {β : ℝ} {σ : ℝ≥0}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσ0 : 0 < σ) :
    (∀ k : Fin 2, HolderOnWith 0 σ (example44Setup.q k) example44Setup.domain) ∧
    (∀ k : Fin 2, |example44Setup.α k| / example44Setup.a k ^ (σ : ℝ) < 1) ∧
    ¬ DifferentiableWithinAt ℝ (rlIntegral β (example44Setup.x 0) example44Setup.h)
        example44Setup.domain (example44Setup.x 0) := by
  have _ : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ0
  refine ⟨fun k x _ y _ ↦ by simp [example44Setup_q], fun k ↦ ?_, fun hdiff ↦ ?_⟩
  · have ha : 0 < example44Setup.a k ^ (σ : ℝ) :=
      Real.rpow_pos_of_pos (example44Setup.a_pos k) _
    rw [example44Setup_α_zero k, abs_zero, zero_div]; exact zero_lt_one
  · have hx0 : example44Setup.x 0 = 0 := rfl
    rw [example44Setup_domain, hx0] at hdiff
    let f' := derivWithin (rlIntegral β 0 example44Setup.h) (Icc (0 : ℝ) 1) 0
    have hsl := hasDerivWithinAt_iff_tendsto_slope.mp hdiff.hasDerivWithinAt
    have hball : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, 0 < t → t < δ →
        ‖t⁻¹ • (rlIntegral β 0 example44Setup.h t - 0) - f'‖ < 1 := by
      have hev := hsl.eventually (Metric.ball_mem_nhds f' zero_lt_one)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨δ, hδ, h⟩
      refine ⟨δ, hδ, fun t ht0 ht_pos ht_lt ↦ ?_⟩
      have hmem := h (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt) ⟨ht0, ht_pos.ne'⟩
      simpa [slope, vsub_eq_sub, rlIntegral_same, dist_eq_norm] using hmem
    rcases hball with ⟨δ, hδ, hbd⟩
    have hG1 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
    let M : ℝ := (‖f'‖ + 1) * Real.Gamma (β + 1) + 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hexp_pos : 0 < 1 - β := sub_pos.mpr hβ1
    let t : ℝ := min (min (1 / 2) (δ / 2)) ((M ^ (-(1 / (1 - β)))) / 2)
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_mem : t ∈ Icc (0 : ℝ) 1 :=
      ⟨ht_pos.le, ((min_le_left _ _).trans (min_le_left _ _)).trans (by norm_num)⟩
    have ht_lt_δ : t < δ :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
    have hnorm_lt := hbd t ht_mem ht_pos ht_lt_δ
    have hnorm_slope : ‖t⁻¹ • (rlIntegral β 0 example44Setup.h t - 0)‖ ≤ ‖f'‖ + 1 := by
      have htri := norm_add_le (t⁻¹ • (rlIntegral β 0 example44Setup.h t - 0) - f') f'
      rw [sub_add_cancel] at htri
      linarith
    have hrl_eq := example_4_4.1 hβ0 ht_mem
    have hnorm_val :
        ‖t⁻¹ • (rlIntegral β 0 example44Setup.h t - 0)‖ = t ^ (β - 1) / Real.Gamma (β + 1) := by
      rw [sub_zero, hrl_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
      have hx_nn : 0 ≤ t ^ β / Real.Gamma (β + 1) :=
        (div_pos (Real.rpow_pos_of_pos ht_pos β) hG1).le
      have hnorm_vec :
          ‖(WithLp.toLp 2 ![t ^ β / Real.Gamma (β + 1)] : EuclideanSpace ℝ (Fin 1))‖ =
            t ^ β / Real.Gamma (β + 1) := by
        rw [PiLp.norm_eq_of_L2]
        simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Real.norm_eq_abs]
        rw [abs_of_nonneg hx_nn, Real.sqrt_sq hx_nn]
      rw [hnorm_vec, show β - 1 = -1 + β by ring, Real.rpow_add ht_pos, Real.rpow_neg_one]
      ring
    rw [hnorm_val, div_le_iff₀ hG1] at hnorm_slope
    have ht_le : t ≤ M ^ (-(1 / (1 - β))) := by
      have : 0 < M ^ (-(1 / (1 - β))) := Real.rpow_pos_of_pos hM_pos _
      exact (min_le_right _ _).trans (by linarith)
    have ht_pow_ge : M ≤ t ^ (β - 1) := by
      have h1 : (M ^ (-(1 / (1 - β)))) ^ (β - 1) ≤ t ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos ht_pos ht_le (by linarith)
      have h2 : (M ^ (-(1 / (1 - β)))) ^ (β - 1) = M := by
        rw [← Real.rpow_mul hM_pos.le,
          show -(1 / (1 - β)) * (β - 1) = 1 by field_simp [hexp_pos.ne']; ring,
          Real.rpow_one]
      linarith
    dsimp [M] at ht_pow_ge
    linarith

/-- Two-branch `FIFSetup` on $[0, 1]$ with vanishing scalings $\alpha_k = 0$ generating the linear
function $h(t) = (t)$ in $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`), with $h(0) = 0$. -/
noncomputable def linearZeroSetup : FIFSetup 2 1 where
  x := ![0, 1 / 2, 1]
  y := fun k ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (![0, 1 / 2, 1] : Fin 3 → ℝ) k)
  α := ![0, 0]
  q := fun k t ↦
    WithLp.toLp 2 (fun _ : Fin 1 ↦ fifSubMap (![0, 1 / 2, 1] : Fin 3 → ℝ) k t)
  hx_strict := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  hα_contr := by
    rw [isRBVerticallyContractive_iff]; intro k; fin_cases k <;> norm_num
  hq_cont := by
    intro k
    refine Continuous.continuousOn ?_
    have hpi : Continuous (fun t : ℝ ↦ fun _ : Fin 1 ↦
        fifSubMap (![0, 1 / 2, 1] : Fin 3 → ℝ) k t) :=
      continuous_pi fun _ ↦ continuous_fifSubMap _ k
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp hpi
  hq_join := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> ext j <;> fin_cases k <;> fin_cases j <;>
      simp [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply, Fin.last]

@[simp]
lemma linearZeroSetup_domain : linearZeroSetup.domain = Icc (0 : ℝ) 1 := by
  rw [linearZeroSetup.domain_def]; simp [linearZeroSetup, Fin.last]

lemma linearZeroSetup_x_zero : linearZeroSetup.x 0 = 0 := by
  simp [linearZeroSetup]

lemma linearZeroSetup_x_last : linearZeroSetup.x (Fin.last 2) = 1 := by
  simp [linearZeroSetup, Fin.last]

lemma linearZeroSetup_α_zero (k : Fin 2) : linearZeroSetup.α k = 0 := by
  fin_cases k <;> rfl

lemma eqOn_linearZeroSetup_h :
    EqOn linearZeroSetup.h (fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) (Icc (0 : ℝ) 1) := by
  symm
  have hcont : ContinuousOn (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t))
      linearZeroSetup.domain := by
    refine Continuous.continuousOn ?_
    have hpi : Continuous (fun t : ℝ ↦ fun _ : Fin 1 ↦ t) := continuous_pi fun _ ↦ continuous_id
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp hpi
  rw [← linearZeroSetup_domain, linearZeroSetup.eqOn_h_iff hcont]
  intro k t _
  have ha : linearZeroSetup.α k = 0 := linearZeroSetup_α_zero k
  rw [ha, zero_smul, zero_add]
  ext i
  fin_cases i
  rw [FIFSetup.P_apply]
  simp [linearZeroSetup]

/-- **Counterexample for missing upper bound $\beta < 1$ in Theorem 4.5(2ii)**: on
`linearZeroSetup` ($h(t) = t$ on $[0, 1]$, so $h(x_0) = 0$) with $\sigma = 1/2$ and $\beta = 2$,
every printed hypothesis of Theorem 4.5(2ii) holds ($\beta + \sigma > 1$,
$q_k \in \mathcal{HC}^\sigma(J)$, $|\alpha_k| / a_k^\sigma < 1$, and even $h(x_0) = 0$), yet:
1. $3 - \beta - \sigma = 1/2 < 1 \le
   \dim_H(G(\frac{\mathrm{d}}{\mathrm{d}t}({}_0\mathfrak{I}^2 h)_0))$, refuting
   $\dim_H \le 3 - \beta - \sigma$; and
2. $\frac{\mathrm{d}}{\mathrm{d}t}({}_0\mathfrak{I}^2 h)(t) = (t^2 / 2)$ fails to be
   $(\beta + \sigma - 1) = (3/2)$-Hölder continuous on $[0, 1]$. -/
theorem theorem_4_5_part2ii_beta_ge_one_counterexample :
    linearZeroSetup.h (linearZeroSetup.x 0) = 0 ∧
    (∀ k : Fin 2, HolderOnWith 1 (1 / 2 : ℝ≥0) (linearZeroSetup.q k) linearZeroSetup.domain) ∧
    (∀ k : Fin 2, |linearZeroSetup.α k| / linearZeroSetup.a k ^ ((1 / 2 : ℝ≥0) : ℝ) < 1) ∧
    (1 : ℝ) < 2 + ((1 / 2 : ℝ≥0) : ℝ) ∧
    ¬ (2 : ℝ) < 1 ∧
    (¬ ∃ K : ℝ≥0, HolderOnWith K (Real.toNNReal ((2 : ℝ) + ((1 / 2 : ℝ≥0) : ℝ) - 1))
      (derivWithin (rlIntegral 2 (linearZeroSetup.x 0) linearZeroSetup.h)
        linearZeroSetup.domain)
      linearZeroSetup.domain) ∧
    ENNReal.ofReal (3 - (2 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ)) < 1 ∧
    1 ≤ dimH (Set.graphOn
      (fun t ↦ derivWithin (rlIntegral 2 (linearZeroSetup.x 0) linearZeroSetup.h)
        linearZeroSetup.domain t 0)
      linearZeroSetup.domain) := by
  have hh0 : linearZeroSetup.h (linearZeroSetup.x 0) = 0 := by
    rw [linearZeroSetup_x_zero, eqOn_linearZeroSetup_h ⟨le_rfl, zero_le_one⟩]
    ext i; fin_cases i; rfl
  have hq_hold :
      ∀ k : Fin 2, HolderOnWith 1 (1 / 2 : ℝ≥0) (linearZeroSetup.q k) linearZeroSetup.domain := by
    intro k s hs t ht
    rw [linearZeroSetup_domain] at hs ht
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg (1 / 2 : ℝ≥0))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm : dist (linearZeroSetup.q k s) (linearZeroSetup.q k t) =
        |fifSubMap (![0, 1 / 2, 1] : Fin 3 → ℝ) k s -
          fifSubMap (![0, 1 / 2, 1] : Fin 3 → ℝ) k t| := by
      rw [dist_eq_norm, PiLp.norm_eq_of_L2]
      simp [linearZeroSetup, Real.sqrt_sq_eq_abs]
    have hsub_eq : fifSubMap (![0, 1 / 2, 1] : Fin 3 → ℝ) k s -
        fifSubMap (![0, 1 / 2, 1] : Fin 3 → ℝ) k t = (1 / 2 : ℝ) * (s - t) := by
      fin_cases k <;> simp [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply,
        Fin.last] <;> ring
    rw [hnorm, hsub_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.dist_eq,
      show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
    have hle1 : |s - t| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
    have hpow : |s - t| ≤ |s - t| ^ (1 / 2 : ℝ) := by
      rcases eq_or_lt_of_le (abs_nonneg (s - t)) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by norm_num)]
      · conv_lhs => rw [← Real.rpow_one |s - t|]
        exact Real.rpow_le_rpow_of_exponent_ge hpos hle1 (by norm_num)
    linarith [abs_nonneg (s - t)]
  have hcontr : ∀ k : Fin 2,
      |linearZeroSetup.α k| / linearZeroSetup.a k ^ ((1 / 2 : ℝ≥0) : ℝ) < 1 := by
    intro k
    have ha : 0 < linearZeroSetup.a k ^ ((1 / 2 : ℝ≥0) : ℝ) :=
      Real.rpow_pos_of_pos (linearZeroSetup.a_pos k) _
    rw [linearZeroSetup_α_zero k, abs_zero, zero_div]
    exact zero_lt_one
  let v₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [v₀]
  have hrl_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      rlIntegral 2 (linearZeroSetup.x 0) linearZeroSetup.h t = (t ^ 3 / 6) • v₀ := by
    intro t ht
    rw [linearZeroSetup_x_zero]
    ext i
    rcases Fin.eq_zero i with rfl
    have hcont_t : ContinuousOn linearZeroSetup.h (Icc 0 t) :=
      linearZeroSetup.continuousOn_h.mono
        (by rw [linearZeroSetup_domain]; exact Icc_subset_Icc_right ht.2)
    rw [rlIntegral_apply (by norm_num : (0 : ℝ) < 2) hcont_t 0]
    have hcongr : riemannLiouvilleIntegral 2 0 (fun s ↦ linearZeroSetup.h s 0) t =
        riemannLiouvilleIntegral 2 0 (fun s : ℝ ↦ s) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦ by
        have hs_dom : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        rw [eqOn_linearZeroSetup_h hs_dom]
    rw [hcongr, riemannLiouvilleIntegral_def]
    have hG2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    have hcongr_fun : ∫ s in Ioo (0 : ℝ) t,
        ((t - s) ^ ((2 : ℝ) - 1) / Real.Gamma 2) • s =
        ∫ s in Ioo (0 : ℝ) t, (t - s) * s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hG2, div_one, smul_eq_mul]
    rw [hcongr_fun, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
    have hint : ∫ s in (0 : ℝ)..t, (t - s) * s =
        (t * t ^ 2 / 2 - t ^ 3 / 3) - (t * (0 : ℝ) ^ 2 / 2 - (0 : ℝ) ^ 3 / 3) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ t * s ^ 2 / 2 - s ^ 3 / 3) (fun s _ ↦ ?_) ?_
      · have h1 := ((hasDerivAt_pow 2 s).const_mul t).div_const 2
        have h2 := (hasDerivAt_pow 3 s).div_const 3
        refine (h1.sub h2).congr_deriv ?_
        simp only [Nat.cast_ofNat]; ring
      · exact (Continuous.mul (continuous_const.sub continuous_id) continuous_id).intervalIntegrable
          _ _
    rw [hint]
    simp only [PiLp.smul_apply, smul_eq_mul, v₀, mul_one]
    ring
  have hderiv_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (rlIntegral 2 (linearZeroSetup.x 0) linearZeroSetup.h)
        (Icc (0 : ℝ) 1) t = (t ^ 2 / 2) • v₀ := by
    intro t ht
    have hg_at : HasDerivWithinAt (fun u : ℝ ↦ (u ^ 3 / 6) • v₀) ((t ^ 2 / 2) • v₀)
        (Icc (0 : ℝ) 1) t := by
      have hs : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (t ^ 2 / 2) t :=
        ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
      exact (hs.smul_const v₀).hasDerivWithinAt
    have hrl_at : HasDerivWithinAt (rlIntegral 2 (linearZeroSetup.x 0) linearZeroSetup.h)
        ((t ^ 2 / 2) • v₀) (Icc (0 : ℝ) 1) t :=
      hg_at.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun u hu ↦ hrl_eq u hu) (hrl_eq t ht)
    exact hrl_at.derivWithin (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) t ht)
  have hnot_holder : ¬ ∃ K : ℝ≥0,
      HolderOnWith K (Real.toNNReal ((2 : ℝ) + ((1 / 2 : ℝ≥0) : ℝ) - 1))
        (derivWithin (rlIntegral 2 (linearZeroSetup.x 0) linearZeroSetup.h)
          linearZeroSetup.domain)
        linearZeroSetup.domain := by
    rintro ⟨K, hK⟩
    rw [linearZeroSetup_domain] at hK
    have hexp_eq : (Real.toNNReal ((2 : ℝ) + ((1 / 2 : ℝ≥0) : ℝ) - 1) : ℝ) = 3 / 2 := by
      rw [Real.coe_toNNReal _ (by norm_num)]; norm_num
    let f : ℝ → EuclideanSpace ℝ (Fin 1) :=
      derivWithin (rlIntegral 2 (linearZeroSetup.x 0) linearZeroSetup.h) (Icc (0 : ℝ) 1)
    let m : ℕ := Nat.ceil (2 * (K : ℝ)) + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm_gt : 2 * (K : ℝ) < (m : ℝ) := by
      have hceil : 2 * (K : ℝ) ≤ (Nat.ceil (2 * (K : ℝ)) : ℝ) := Nat.le_ceil _
      dsimp [m]; push_cast; linarith
    let N_s : ℕ := m ^ 2
    have hNs_pos : (0 : ℝ) < (N_s : ℝ) := by dsimp [N_s]; positivity
    let u : ℕ → ℝ := fun k ↦ (k : ℝ) / (N_s : ℝ)
    have hu_mem : ∀ k ≤ N_s, u k ∈ Icc (0 : ℝ) 1 := fun k hk ↦ by
      dsimp [u]
      refine ⟨div_nonneg (Nat.cast_nonneg k) hNs_pos.le,
        (div_le_one hNs_pos).mpr (Nat.cast_le.mpr hk)⟩
    have hstep_le : ∀ k ∈ Finset.range N_s,
        ‖f (u (k + 1)) - f (u k)‖ ≤ (K : ℝ) / (m : ℝ) ^ 3 := by
      intro k hk
      have hk_lt : k < N_s := Finset.mem_range.mp hk
      have hdist := hK.dist_le (hu_mem (k + 1) hk_lt) (hu_mem k hk_lt.le)
      rw [hexp_eq, dist_eq_norm] at hdist
      have hdu : dist (u (k + 1)) (u k) = (1 / (m : ℝ)) ^ 2 := by
        dsimp [u, N_s]
        rw [Real.dist_eq, abs_of_nonneg]
        · push_cast; ring
        · push_cast
          exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))
      have hpow : ((1 / (m : ℝ)) ^ 2) ^ (3 / 2 : ℝ) = 1 / (m : ℝ) ^ 3 := by
        have h1m : 0 < (1 / (m : ℝ)) := one_div_pos.mpr hm_pos
        rw [← Real.rpow_natCast (1 / (m : ℝ)) 2, ← Real.rpow_mul h1m.le,
          show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          one_div_pow]
      rw [hdu, hpow, mul_one_div] at hdist
      exact hdist
    have htele : f 1 - f 0 = ∑ k ∈ Finset.range N_s, (f (u (k + 1)) - f (u k)) := by
      rw [Finset.sum_range_sub (fun k ↦ f (u k)) N_s]
      have hu0 : u 0 = 0 := by simp [u]
      have huN : u N_s = 1 := by simp [u, hNs_pos.ne']
      rw [hu0, huN]
    have hnorm_sum : ‖f 1 - f 0‖ ≤ (K : ℝ) / (m : ℝ) := by
      rw [htele]
      calc ‖∑ k ∈ Finset.range N_s, (f (u (k + 1)) - f (u k))‖
          ≤ ∑ k ∈ Finset.range N_s, ‖f (u (k + 1)) - f (u k)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range N_s, ((K : ℝ) / (m : ℝ) ^ 3) := Finset.sum_le_sum hstep_le
        _ = (N_s : ℝ) * ((K : ℝ) / (m : ℝ) ^ 3) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (K : ℝ) / (m : ℝ) := by
            dsimp [N_s]; push_cast; field_simp [hm_pos.ne']
    have hnorm_exact : ‖f 1 - f 0‖ = 1 / 2 := by
      dsimp [f]
      rw [hderiv_eq 1 ⟨zero_le_one, le_rfl⟩, hderiv_eq 0 ⟨le_rfl, zero_le_one⟩]
      norm_num
      rw [norm_smul, hv₀_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have hlt_half : (K : ℝ) / (m : ℝ) < 1 / 2 := by
      rw [div_lt_iff₀ hm_pos]; linarith
    linarith
  have hdim_lt : ENNReal.ofReal (3 - (2 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ)) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    norm_num
  have hdim_ge : 1 ≤ dimH (Set.graphOn
      (fun t ↦ derivWithin (rlIntegral 2 (linearZeroSetup.x 0) linearZeroSetup.h)
        linearZeroSetup.domain t 0)
      linearZeroSetup.domain) := by
    rw [linearZeroSetup_domain]
    exact one_le_dimH_graphOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  exact ⟨hh0, hq_hold, hcontr, by norm_num, by norm_num, hnot_holder, hdim_lt, hdim_ge⟩

/-- **Section 4, Theorem 4.5(3)** (sheared graph space `(S.rlSetup β hβ).shearedSpace`, L973):
for $N \ge 2$, $\beta > 0$, and any probability vector $p$, the invariant Borel probability measure
$\mu^*$ on `(S.rlSetup β hβ).shearedSpace` (whose Euclidean projection has support
$G({}_{x_0}\mathfrak{I}^\beta h)$ when $p_k > 0$) satisfies
$\overline{\dim}_{\mathrm{H}}(\mu^*) \le \mathrm{ifsLyapunovDim}(p, s) =
(\sum_k p_k \log p_k) / (\sum_k p_k \log s_k)$ with
$s_k = \max\{|a_k|, |a_k^\beta \alpha_k|\}$. -/
theorem theorem_4_5_part3 {N M : ℕ} [NeZero N] (S : FIFSetup N M) {β : ℝ} (hβ : 0 < β)
    (hN : 2 ≤ N) {p : Fin N → ℝ} :
    let S' := S.rlSetup β hβ
    let _ : MeasurableSpace S'.shearedSpace := borel S'.shearedSpace
    let s : Fin N → ℝ := fun k ↦ max |S.a k| |(S.a k) ^ β * S.α k|
    ∀ μ : Measure S'.shearedSpace, IsIFSInvariantMeasure S'.shearedW p μ →
      lowerMeasureHausdorffDim μ ≤ upperMeasureHausdorffDim μ ∧
        upperMeasureHausdorffDim μ ≤ ENNReal.ofReal (ifsLyapunovDim p s) ∧
        upperMeasureHausdorffDim μ ≤
          ENNReal.ofReal ((∑ k : Fin N, p k * Real.log (p k)) /
            (∑ k : Fin N, p k * Real.log (s k))) := by
  intro S' _ s μ hμ
  let _ : BorelSpace S'.shearedSpace := ⟨rfl⟩
  have _ : Nonempty (Icc (S'.x 0) (S'.x (Fin.last N))) :=
    ⟨⟨S'.x 0, left_mem_Icc.mpr S'.x_zero_lt_last.le⟩⟩
  have hs0 : ∀ k : Fin N, 0 < s k := fun k ↦
    (abs_pos.mpr (S.a_pos k).ne').trans_le (le_max_left _ _)
  have hs1 : ∀ k : Fin N, s k < 1 := fun k ↦ by
    have ha1 : |S'.a k| < 1 := by
      rw [S.rlSetup_a β hβ k, abs_of_pos (S.a_pos k)]
      exact S.a_lt_one hN k
    have hα1 : |S'.α k| < 1 := S'.hα_contr.abs_lt_one k
    exact max_lt ha1 hα1
  have hlip : ∀ k : Fin N, LipschitzWith (Real.toNNReal (s k)) (S'.shearedW k) :=
    fun k ↦ (S'.theorem_W_K hN k).2
  obtain ⟨hlo, hup, heq⟩ := theorem_dimM_general hs0 hs1 hlip hμ
  exact ⟨hlo, hup, heq ▸ hup⟩

/-- **Section 4, Theorem 4.5(3)** (Euclidean graph ambient space $\mathbb{R} \times \mathbb{R}^M$,
L973): whenever the rescaled branch maps $H_k = (S.\mathrm{rlSetup}\,\beta\,h\beta).W\,k$ satisfy
Euclidean contraction bounds $\mathrm{dist}(H_k(p), H_k(q)) \le s_k\,\mathrm{dist}(p, q)$ on
$J \times \mathbb{R}^M$ with $0 < s_k < 1$, any invariant Borel probability measure $\mu^*$
concentrated on $G({}_{x_0}\mathfrak{I}^\beta h)$ satisfies
$\overline{\dim}_{\mathrm{H}}(\mu^*) \le \mathrm{ifsLyapunovDim}(p, s) =
(\sum_k p_k \log p_k) / (\sum_k p_k \log s_k)$. -/
theorem theorem_4_5_part3_euclidean {N M : ℕ} [NeZero N] (S : FIFSetup N M) {β : ℝ} (hβ : 0 < β)
    {s : Fin N → ℝ} (hs0 : ∀ k, 0 < s k) (hs1 : ∀ k, s k < 1)
    (hhi : ∀ k : Fin N, ∀ p ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))),
      ∀ q ∈ S.domain ×ˢ (univ : Set (EuclideanSpace ℝ (Fin M))),
        dist ((S.rlSetup β hβ).W k p) ((S.rlSetup β hβ).W k q) ≤ s k * dist p q)
    {p : Fin N → ℝ} {μ : Measure (ℝ × EuclideanSpace ℝ (Fin M))}
    (hμ_compl : μ (Set.graphOn (rlIntegral β (S.x 0) S.h) S.domain)ᶜ = 0)
    (hμ_inv : IsIFSInvariantMeasure (S.rlSetup β hβ).W p μ) :
    lowerMeasureHausdorffDim μ ≤ upperMeasureHausdorffDim μ ∧
      upperMeasureHausdorffDim μ ≤ ENNReal.ofReal (ifsLyapunovDim p s) ∧
      upperMeasureHausdorffDim μ ≤
        ENNReal.ofReal ((∑ k : Fin N, p k * Real.log (p k)) /
          (∑ k : Fin N, p k * Real.log (s k))) := by
  let S' := S.rlSetup β hβ
  have heq := (theorem_4_3 S hβ).1
  have hgraph_eq : S'.graph = Set.graphOn (rlIntegral β (S.x 0) S.h) S.domain := by
    rw [S'.graph_def, S.rlSetup_domain β hβ]
    ext ⟨t, z⟩
    simp only [Set.mem_graphOn]
    exact and_congr_right fun ht ↦ by rw [heq ht]
  rw [← hgraph_eq] at hμ_compl
  exact theorem_dimM S' hs0 hs1 hhi hμ_compl hμ_inv

end Papers.arxiv_2205_00892
