module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Global existence and
   Blow-up for the 1D damped compressible Euler equations with time and space dependent
   perturbation", arXiv:2212.11072v2, https://arxiv.org/abs/2212.11072, DOI:
   https://doi.org/10.1016/j.na.2024.113658. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11072.PerturbedEstimates

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Inner-Region Maximum Principle and Global Slab Bootstrap (`arXiv:2212.11072v2`)

Inner characteristic wedge domain $I(t)$ and maximum principle (Lemma 4.1 `\label{es-in}`),
together with the global slab continuity/bootstrap bounds (Lemma 5.1 `\label{s-es}`) for
`arXiv:2212.11072v2` under standard Lean axioms (`main.tex:1352–1444`).
Repairs: Lemma 4.1 requires $a \ge 0$ on $[0, T] \times \mathbb{R}$; Lemma 5.1 closes for all
$\mu_0 \ge 0$ and $a \ge 0$ on $[0, \infty) \times \mathbb{R}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11072

open Filter Function intervalIntegral MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Inner-Region Maximum Principle (`v2` Section 4, Lemma 4.1 `\label{es-in}`) -/

section InnerRegionMaximumPrinciple

/-- Inner characteristic wedge domain $I(t) = [x_-(t; 0, 0), x_+(t; 0, 0)]$ between the backward
and forward characteristics issued from $(0, 0)$. -/
def innerDomain (γ : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : Set ℝ :=
  Icc (charCurveMinus γ u 0 0 t) (charCurvePlus γ u 0 0 t)

/-- Defining equation for `innerDomain`. -/
theorem innerDomain_def (γ : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    innerDomain γ u t = Icc (charCurveMinus γ u 0 0 t) (charCurvePlus γ u 0 0 t) := by rfl

@[simp, grind =]
theorem mem_innerDomain_iff {γ : ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ} :
    x ∈ innerDomain γ u t ↔ charCurveMinus γ u 0 0 t ≤ x ∧ x ≤ charCurvePlus γ u 0 0 t := by
  rfl

@[simp, grind =]
theorem innerDomain_zero (γ : ℝ) (u : ℝ → ℝ → ℝ) : innerDomain γ u 0 = {0} := by
  simp [innerDomain_def]

/-- Partition of $\mathbb{R}$ into the two-sided exterior domain $\Omega(t)$ and the inner
characteristic wedge $I(t)$: $\Omega(t) \cup I(t) = \mathbb{R}$. -/
theorem union_exteriorDomain_innerDomain (γ : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    exteriorDomain γ u t ∪ innerDomain γ u t = univ := by
  ext x; simp only [mem_union, mem_exteriorDomain_iff, mem_innerDomain_iff, mem_univ, iff_true]
  rcases le_total (charCurvePlus γ u 0 0 t) x with h1 | h1
  · exact Or.inl (Or.inl h1)
  · exact (le_total x (charCurveMinus γ u 0 0 t)).imp Or.inr fun h2 ↦ ⟨h2, h1⟩

/-- Origin $0$ belongs to `innerDomain γ u t` for every $t \in [0, T]$ under
`IsSeparatedVacuumEulerSolOn`. -/
theorem zero_mem_innerDomain {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {T : ℝ}
    {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    {t : ℝ} (ht : t ∈ Icc 0 T) : (0 : ℝ) ∈ innerDomain γ u t := by
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩
  have hnn (Φ : ℝ → ℝ) : 0 ≤ ∫ σ in (0 : ℝ)..t, lagrangianSoundSpeed γ (u σ (Φ σ)) :=
    intervalIntegral.integral_nonneg ht.1 fun σ hσ ↦
      (lagrangianSoundSpeed_pos
        (hsol.isClassicalEulerDampedSolOn.u_pos ⟨hσ.1, hσ.2.trans ht.2⟩ _)).le
  exact ⟨by rw [charCurveMinus_eq_integral hsol h0T ht 0, zero_add, intervalIntegral.integral_neg]
            exact neg_nonpos.mpr (hnn _),
    by rw [charCurvePlus_eq_integral hsol h0T ht 0, zero_add]; exact hnn _⟩

/-- Nonemptiness of `innerDomain γ u t` for $t \in [0, T]$ under `IsSeparatedVacuumEulerSolOn`. -/
theorem innerDomain_nonempty {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {T : ℝ}
    {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    {t : ℝ} (ht : t ∈ Icc 0 T) : (innerDomain γ u t).Nonempty :=
  ⟨0, zero_mem_innerDomain hsol ht⟩

private lemma inner_wedge_max_contradiction {a : ℝ → ℝ → ℝ} {T δ t₀ x₀ lam : ℝ}
    (hδ : 0 < δ) (ht₀ : t₀ ∈ Ioc 0 T) (f₁ f₂ : ℝ → ℝ → ℝ) {W : Set (ℝ × ℝ)}
    (hW_x : ∃ a₀ b₀ : ℝ, a₀ < x₀ ∧ x₀ < b₀ ∧ ∀ x ∈ Ioo a₀ b₀, (t₀, x) ∈ W)
    (hW_t : ∃ η > 0, ∀ τ ∈ Ico (t₀ - η) t₀, (τ, x₀) ∈ W)
    (hmax : ∀ p ∈ W, Real.exp (-δ * p.1) * |f₁ p.1 p.2| ≤ Real.exp (-δ * t₀) * |f₁ t₀ x₀|)
    (hpos : 0 < Real.exp (-δ * t₀) * |f₁ t₀ x₀|) (hcmp : |f₂ t₀ x₀| ≤ |f₁ t₀ x₀|)
    (hf₁_t : ∃ f₁t f₁x : ℝ, HasDerivWithinAt (fun τ ↦ f₁ τ x₀) f₁t (Icc 0 T) t₀ ∧
      HasDerivAt (fun y ↦ f₁ t₀ y) f₁x x₀ ∧
      f₁t + lam * f₁x = -(a t₀ x₀ / 2) * (f₁ t₀ x₀ + f₂ t₀ x₀))
    (ha_nn : 0 ≤ a t₀ x₀) : False := by
  have hE_pos := Real.exp_pos (-δ * t₀); have hf₁_pos := pos_of_mul_pos_right hpos hE_pos.le
  let sgn : ℝ := if 0 ≤ f₁ t₀ x₀ then 1 else -1
  have hsgn_abs : sgn * f₁ t₀ x₀ = |f₁ t₀ x₀| := by
    dsimp [sgn]; split_ifs with h <;> [rw [one_mul, abs_of_nonneg h]; rw [neg_one_mul,
      abs_of_neg (not_le.mp h)]]
  have hsgn_bd (r : ℝ) : -|r| ≤ sgn * r ∧ sgn * r ≤ |r| := by
    dsimp [sgn]; split_ifs
    · rw [one_mul]; exact ⟨neg_abs_le r, le_abs_self r⟩
    · rw [neg_one_mul]; exact ⟨neg_le_neg (le_abs_self r), neg_le_abs r⟩
  let g (τ y : ℝ) : ℝ := sgn * Real.exp (-δ * τ) * f₁ τ y
  have hg_max : ∀ p ∈ W, g p.1 p.2 ≤ g t₀ x₀ := fun p hp ↦
    ((show g p.1 p.2 = Real.exp (-δ * p.1) * (sgn * f₁ p.1 p.2) by dsimp [g]; ring).trans_le
      (mul_le_mul_of_nonneg_left (hsgn_bd _).2 (Real.exp_pos _).le)).trans ((hmax p hp).trans_eq
        (by dsimp [g]; rw [← hsgn_abs]; ring))
  obtain ⟨f₁t, f₁x, hf₁t, hf₁x, hpde⟩ := hf₁_t
  obtain ⟨a₀, b₀, ha₀, hb₀, hIoo⟩ := hW_x; obtain ⟨η, _, hη_mem⟩ := hW_t
  have hf₁x_zero : f₁x = 0 := (mul_eq_zero.mp (IsLocalMax.hasDerivAt_eq_zero
    (Eventually.mono (Ioo_mem_nhds ha₀ hb₀) fun y hy ↦ hg_max (t₀, y) (hIoo y hy))
    (by simpa only [g] using hf₁x.const_mul (sgn * Real.exp (-δ * t₀))))).resolve_left
    (mul_ne_zero (by dsimp [sgn]; split_ifs <;> norm_num) hE_pos.ne')
  rw [hf₁x_zero, mul_zero, add_zero] at hpde
  have hg_t_deriv : HasDerivWithinAt (fun τ ↦ g τ x₀) (Real.exp (-δ * t₀) *
      (-δ * |f₁ t₀ x₀| - (a t₀ x₀ / 2) * (|f₁ t₀ x₀| + sgn * f₂ t₀ x₀))) (Icc 0 T) t₀ :=
    (((((Real.hasDerivAt_exp _).comp t₀ (((hasDerivAt_id t₀).const_mul (-δ)).congr_deriv
      (mul_one (-δ)))).congr_deriv (mul_comm _ _)).const_mul sgn).hasDerivWithinAt.mul
      hf₁t).congr_deriv (by simp only [comp_apply, id_eq]; rw [hpde, ← hsgn_abs]; ring)
  have hmem : Ioo (t₀ - η) t₀ ∈ 𝓝[<] t₀ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Ioo (t₀ - η) (t₀ + η), Ioo_mem_nhds (by linarith) (by linarith), fun _ h ↦ ⟨h.1.1, h.2⟩⟩
  have hg_t_nn := ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hg_t_deriv).mono_left
    (nhdsWithin_le_iff.mpr <| mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Ioo 0 (t₀ + 1),
      Ioo_mem_nhds ht₀.1 (by linarith), fun τ ⟨h1, h2⟩ ↦
        ⟨⟨h1.1.le, (mem_Iio.mp h2).le.trans ht₀.2⟩, ne_of_lt h2⟩⟩))
    (Eventually.mono hmem fun τ hτ ↦ by
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (hg_max (τ, x₀) (hη_mem τ ⟨hτ.1.le, hτ.2⟩)))
        (sub_neg.mpr hτ.2).le)
  have hterm_nn : 0 ≤ (a t₀ x₀ / 2) * (|f₁ t₀ x₀| + sgn * f₂ t₀ x₀) :=
    mul_nonneg (div_nonneg ha_nn two_pos.le) (by linarith [(hsgn_bd (f₂ t₀ x₀)).1, hcmp])
  linarith [mul_neg_of_pos_of_neg hE_pos (by
    linarith [mul_neg_of_neg_of_pos (neg_neg_of_pos hδ) hf₁_pos] :
      -δ * |f₁ t₀ x₀| - (a t₀ x₀ / 2) * (|f₁ t₀ x₀| + sgn * f₂ t₀ x₀) < 0)]

/-- Inner-region maximum principle (`v2` Section 4, Lemma 4.1 `\label{es-in}`): if $a \ge 0$ on
$[0, T] \times \mathbb{R}$ and $B$ bounds $|r|$ and $|s|$ along both wedge boundaries
$x_\pm(t; 0, 0)$ for $t \in [0, T]$, then $|r(t, x)| \le B$ and $|s(t, x)| \le B$ for all
$t \in [0, T]$ and $x \in I(t)$. -/
theorem innerDomain_riemann_le {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {T : ℝ} {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ha_nn : ∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 ≤ a t x) {B : ℝ}
    (hB_plus : ∀ t ∈ Icc 0 T,
      |riemannR γ (u t (charCurvePlus γ u 0 0 t)) (v t (charCurvePlus γ u 0 0 t))| ≤ B ∧
        |riemannS γ (u t (charCurvePlus γ u 0 0 t)) (v t (charCurvePlus γ u 0 0 t))| ≤ B)
    (hB_minus : ∀ t ∈ Icc 0 T,
      |riemannR γ (u t (charCurveMinus γ u 0 0 t)) (v t (charCurveMinus γ u 0 0 t))| ≤ B ∧
        |riemannS γ (u t (charCurveMinus γ u 0 0 t)) (v t (charCurveMinus γ u 0 0 t))| ≤ B) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ innerDomain γ u t,
      |riemannR γ (u t x) (v t x)| ≤ B ∧ |riemannS γ (u t x) (v t x)| ≤ B := by
  have hcl := hsol.isClassicalEulerDampedSolOn; have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hcl.nonneg⟩
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB_plus 0 h0T).1
  rcases eq_or_lt_of_le hcl.nonneg with hT0 | _
  · intro t ht x hx; obtain rfl : t = 0 := le_antisymm (ht.2.trans_eq hT0.symm) ht.1
    rw [innerDomain_zero, mem_singleton_iff] at hx; subst hx
    simpa only [charCurvePlus_self γ u le_rfl 0] using hB_plus 0 h0T
  have hdiag := isClassicalDiagSolOn_riemannField hγ hcl
  obtain ⟨hr_c1, hs_c1⟩ := contDiffOn_riemannRS_slab hγ hcl
  let Rfn (τ y : ℝ) := riemannR γ (u τ y) (v τ y); let Sfn (τ y : ℝ) := riemannS γ (u τ y) (v τ y)
  have hr_slab : ContinuousOn (Function.uncurry Rfn) (Icc 0 T ×ˢ univ) :=
    DiagonalHyperbolic.spaceTimeSlab_def 0 T ▸ hr_c1.continuousOn
  have hs_slab : ContinuousOn (Function.uncurry Sfn) (Icc 0 T ×ˢ univ) :=
    DiagonalHyperbolic.spaceTimeSlab_def 0 T ▸ hs_c1.continuousOn
  let xm := charCurveMinus γ u 0 0; let xp := charCurvePlus γ u 0 0
  have hxm_c := continuousOn_charCurveMinus hsol h0T 0
  have hxp_c := continuousOn_charCurvePlus hsol h0T 0
  let W : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc 0 T ∧ xm p.1 ≤ p.2 ∧ p.2 ≤ xp p.1}
  have hW_sub : W ⊆ Icc 0 T ×ˢ univ := fun _ hp ↦ ⟨hp.1, mem_univ _⟩
  have hW_comp : IsCompact W := by
    obtain ⟨Rm, hRm⟩ := isCompact_Icc.exists_bound_of_continuousOn hxm_c
    obtain ⟨Rp, hRp⟩ := isCompact_Icc.exists_bound_of_continuousOn hxp_c
    have hcl_W : IsClosed W := by
      have hc (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 T)) :
          ContinuousOn (fun p : ℝ × ℝ ↦ f p.1) (Icc 0 T ×ˢ univ) :=
        hf.comp continuousOn_fst fun _ (h : _ ∈ Icc 0 T ×ˢ univ) ↦ h.1
      have hm := (continuousOn_snd.sub (hc _ hxm_c)).preimage_isClosed_of_isClosed
        (isClosed_Icc.prod isClosed_univ) (isClosed_Ici (a := (0 : ℝ)))
      have hp := ((hc _ hxp_c).sub continuousOn_snd).preimage_isClosed_of_isClosed
        (isClosed_Icc.prod isClosed_univ) (isClosed_Ici (a := (0 : ℝ)))
      convert hm.inter hp using 1; ext p
      simp only [W, xm, xp, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod, mem_univ,
        mem_Ici, Pi.sub_apply, sub_nonneg, and_true]; tauto
    refine (isCompact_Icc.prod (isCompact_Icc (a := -max Rm Rp)
      (b := max Rm Rp))).of_isClosed_subset hcl_W fun p hp ↦ ⟨hp.1,
      by have := Real.norm_eq_abs _ ▸ hRm p.1 hp.1
         linarith [neg_abs_le (xm p.1), le_max_left Rm Rp, hp.2.1],
      by have := Real.norm_eq_abs _ ▸ hRp p.1 hp.1
         linarith [le_abs_self (xp p.1), le_max_right Rm Rp, hp.2.2]⟩
  have hdelta_bound : ∀ δ > 0, ∀ p ∈ W,
      Real.exp (-δ * p.1) * |Rfn p.1 p.2| ≤ B ∧ Real.exp (-δ * p.1) * |Sfn p.1 p.2| ≤ B :=
      fun δ hδ ↦ by
    let Fδ (p : ℝ × ℝ) := max (Real.exp (-δ * p.1) * |Rfn p.1 p.2|)
      (Real.exp (-δ * p.1) * |Sfn p.1 p.2|)
    have hE : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-δ * p.1)) W :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mono
        (subset_univ W)
    have hFδ_c : ContinuousOn Fδ W :=
      (hE.mul (hr_slab.mono hW_sub).abs).sup (hE.mul (hs_slab.mono hW_sub).abs)
    obtain ⟨⟨t₀, x₀⟩, hp₀_W, hp₀_max⟩ := hW_comp.exists_isMaxOn ⟨(0, 0), h0T,
      by rw [show xm 0 = 0 from charCurveMinus_self γ u le_rfl 0],
      by rw [show xp 0 = 0 from charCurvePlus_self γ u le_rfl 0]⟩ hFδ_c
    have h_not_gt : Fδ (t₀, x₀) ≤ B := by
      by_contra hgt; push Not at hgt; dsimp only [W, mem_ofPred_eq, xm, xp] at hp₀_W
      have hp₀_t : t₀ ∈ Icc 0 T := hp₀_W.1
      have hE_le1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) hp₀_t.1)
      have hbd_le {y : ℝ} (h : |Rfn t₀ y| ≤ B ∧ |Sfn t₀ y| ≤ B) : Fδ (t₀, y) ≤ B := max_le
        ((mul_le_mul_of_nonneg_right hE_le1 (abs_nonneg _)).trans (by simpa using h.1))
        ((mul_le_mul_of_nonneg_right hE_le1 (abs_nonneg _)).trans (by simpa using h.2))
      have ht₀_pos : 0 < t₀ := by
        rcases eq_or_lt_of_le hp₀_t.1 with rfl | hpos
        · have hm := hp₀_W.2.1; have hp := hp₀_W.2.2
          rw [charCurveMinus_self γ u le_rfl 0] at hm; rw [charCurvePlus_self γ u le_rfl 0] at hp
          obtain rfl : x₀ = 0 := by linarith
          linarith [hbd_le (by simpa only [charCurvePlus_self γ u le_rfl 0] using hB_plus 0 h0T)]
        · exact hpos
      have hx₀_gt : charCurveMinus γ u 0 0 t₀ < x₀ :=
        lt_of_le_of_ne hp₀_W.2.1 fun h ↦ by linarith [hbd_le (h ▸ hB_minus t₀ hp₀_t)]
      have hx₀_lt : x₀ < charCurvePlus γ u 0 0 t₀ :=
        lt_of_le_of_ne hp₀_W.2.2 fun h ↦ by linarith [hbd_le (h ▸ hB_plus t₀ hp₀_t)]
      have hW_t : ∃ η > 0, ∀ τ ∈ Ico (t₀ - η) t₀, (τ, x₀) ∈ W := by
        obtain ⟨δ₁, hδ₁, hm_δ⟩ := Metric.continuousOn_iff.mp hxm_c t₀ hp₀_t
          ((x₀ - xm t₀) / 2) (half_pos (sub_pos.mpr hx₀_gt))
        obtain ⟨δ₂, hδ₂, hp_δ⟩ := Metric.continuousOn_iff.mp hxp_c t₀ hp₀_t
          ((xp t₀ - x₀) / 2) (half_pos (sub_pos.mpr hx₀_lt))
        refine ⟨min t₀ (min δ₁ δ₂) / 2, half_pos (lt_min ht₀_pos (lt_min hδ₁ hδ₂)), fun τ hτ ↦ ?_⟩
        have hτ_m : τ ∈ Icc 0 T :=
          ⟨by linarith [hτ.1, ht₀_pos, min_le_left t₀ (min δ₁ δ₂)], hτ.2.le.trans hp₀_t.2⟩
        have hdist : dist τ t₀ < min δ₁ δ₂ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hτ.2), neg_sub]
          linarith [hτ.1, lt_min hδ₁ hδ₂, min_le_right t₀ (min δ₁ δ₂)]
        exact ⟨hτ_m,
          by linarith [(abs_lt.mp
            (Real.dist_eq _ _ ▸ hm_δ τ hτ_m (hdist.trans_le (min_le_left _ _)))).2],
          by linarith [(abs_lt.mp
            (Real.dist_eq _ _ ▸ hp_δ τ hτ_m (hdist.trans_le (min_le_right _ _)))).1]⟩
      have hpde_all := (DiagonalHyperbolic.isClassicalDiagSolOn_iff.mp hdiag).2.2.2.2 t₀ hp₀_t x₀
      have hcontra (f₁ f₂ : ℝ → ℝ → ℝ) {lam : ℝ}
          (hF : Fδ (t₀, x₀) = Real.exp (-δ * t₀) * |f₁ t₀ x₀|)
          (hle_bd : ∀ p ∈ W, Real.exp (-δ * p.1) * |f₁ p.1 p.2| ≤ Fδ p)
          (hcmp : |f₂ t₀ x₀| ≤ |f₁ t₀ x₀|)
          (hpde : ∃ wt wx : ℝ, HasDerivWithinAt (fun τ ↦ f₁ τ x₀) wt (Icc 0 T) t₀ ∧
            HasDerivAt (fun y ↦ f₁ t₀ y) wx x₀ ∧
            wt + lam * wx = -(a t₀ x₀ / 2) * (f₁ t₀ x₀ + f₂ t₀ x₀)) : False :=
        inner_wedge_max_contradiction hδ ⟨ht₀_pos, hp₀_t.2⟩ f₁ f₂
          ⟨_, _, hx₀_gt, hx₀_lt, fun x hx ↦ show (t₀, x) ∈ W from ⟨hp₀_t, hx.1.le, hx.2.le⟩⟩
          hW_t (fun p hp ↦ (hle_bd p hp).trans ((hp₀_max hp).trans_eq hF))
          (hB_nn.trans_lt (hF ▸ hgt)) hcmp hpde (ha_nn t₀ hp₀_t x₀)
      rcases le_or_gt |Sfn t₀ x₀| |Rfn t₀ x₀| with hc | hc
      · obtain ⟨wt, wx, hwt, hwx, hpde⟩ := hpde_all 0
        simp only [riemannField_zero, riemannField_one, eulerDiagSpeed_zero,
          eulerDiagSource_apply] at hwt hwx hpde
        exact hcontra Rfn Sfn (max_eq_left (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le))
          (fun _ _ ↦ le_max_left _ _) hc ⟨wt, wx, hwt, hwx, hpde⟩
      · obtain ⟨wt, wx, hwt, hwx, hpde⟩ := hpde_all 1
        simp only [riemannField_zero, riemannField_one, eulerDiagSpeed_one,
          eulerDiagSource_apply] at hwt hwx hpde
        exact hcontra Sfn Rfn (max_eq_right (mul_le_mul_of_nonneg_left hc.le (Real.exp_pos _).le))
          (fun _ _ ↦ le_max_right _ _) hc.le ⟨wt, wx, hwt, hwx,
            by rw [add_comm (riemannR _ _ _) (riemannS _ _ _)] at hpde; exact hpde⟩
    exact fun p hp ↦ ⟨(le_max_left _ _).trans ((hp₀_max hp).trans h_not_gt),
      (le_max_right _ _).trans ((hp₀_max hp).trans h_not_gt)⟩
  intro t ht x hx
  have hp_mem : (t, x) ∈ W := ⟨ht, (mem_innerDomain_iff.mp hx).1, (mem_innerDomain_iff.mp hx).2⟩
  have h0 : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1)) * t) atTop (𝓝 0) := by
    simpa only [neg_zero, zero_mul] using ((tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).neg).mul_const t
  have htend_e : Tendsto (fun n : ℕ ↦ Real.exp (-((1 : ℝ) / ((n : ℝ) + 1)) * t)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
  exact ⟨le_of_tendsto (by simpa only [one_mul] using htend_e.mul_const _) (Eventually.of_forall
      fun n : ℕ ↦ (hdelta_bound (1 / ((n : ℝ) + 1)) (by positivity) (t, x) hp_mem).1),
    le_of_tendsto (by simpa only [one_mul] using htend_e.mul_const _) (Eventually.of_forall
      fun n : ℕ ↦ (hdelta_bound (1 / ((n : ℝ) + 1)) (by positivity) (t, x) hp_mem).2)⟩

/-- Exact `setSupNorm` form (`\eqref{es-in-con}`, Lemma 4.1) of the inner-region maximum principle:
for any $a \ge 0$ on $[0, T] \times \mathbb{R}$, the supremum of $|r|, |s|$ on the inner wedge
$\{(t, x) : t \in [0, T], x \in I(t)\}$ is bounded by the maximum of the four boundary suprema
along $x_\pm(t; 0, 0)$ for $t \in [0, T]$. -/
theorem innerDomain_riemann_setSupNorm_le {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {T : ℝ} {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ha_nn : ∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 ≤ a t x) :
    max
      (setSupNorm (Icc 0 T)
        (fun t ↦ setSupNorm (innerDomain γ u t) (fun x ↦ riemannR γ (u t x) (v t x))))
      (setSupNorm (Icc 0 T)
        (fun t ↦ setSupNorm (innerDomain γ u t) (fun x ↦ riemannS γ (u t x) (v t x)))) ≤
    max
      (max
        (setSupNorm (Icc 0 T) (fun t ↦ riemannR γ (u t (charCurvePlus γ u 0 0 t))
          (v t (charCurvePlus γ u 0 0 t))))
        (setSupNorm (Icc 0 T) (fun t ↦ riemannS γ (u t (charCurvePlus γ u 0 0 t))
          (v t (charCurvePlus γ u 0 0 t)))))
      (max
        (setSupNorm (Icc 0 T) (fun t ↦ riemannR γ (u t (charCurveMinus γ u 0 0 t))
          (v t (charCurveMinus γ u 0 0 t))))
        (setSupNorm (Icc 0 T) (fun t ↦ riemannS γ (u t (charCurveMinus γ u 0 0 t))
          (v t (charCurveMinus γ u 0 0 t))))) := by
  obtain ⟨Mr, _, hMr, _⟩ := riemannField_bdd_and_lip_slab hγ hsol 0
  obtain ⟨Ms, _, hMs, _⟩ := riemannField_bdd_and_lip_slab hγ hsol 1
  simp_rw [riemannField_zero] at hMr; simp_rw [riemannField_one] at hMs
  have hbd {f : ℝ → ℝ} {M : ℝ} (hM : ∀ τ ∈ Icc 0 T, |f τ| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :=
    abs_le_setSupNorm (bddAbove_abs_image_of_forall_le hM) ht
  have hinner := innerDomain_riemann_le hγ hsol ha_nn
    (fun t ht ↦ ⟨(hbd (fun τ hτ ↦ hMr τ hτ _) ht).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hbd (fun τ hτ ↦ hMs τ hτ _) ht).trans ((le_max_right _ _).trans (le_max_left _ _))⟩)
    (fun t ht ↦
      ⟨(hbd (fun τ hτ ↦ hMr τ hτ _) ht).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hbd (fun τ hτ ↦ hMs τ hτ _) ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩)
  have hIcc_ne : (Icc 0 T).Nonempty := ⟨0, le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩
  refine max_le (setSupNorm_le_of_forall_le hIcc_ne fun t ht ↦ ?_)
    (setSupNorm_le_of_forall_le hIcc_ne fun t ht ↦ ?_) <;>
    rw [abs_of_nonneg (setSupNorm_nonneg _ _)]
  · exact setSupNorm_le_of_forall_le (innerDomain_nonempty hsol ht) fun x hx ↦ (hinner t ht x hx).1
  · exact setSupNorm_le_of_forall_le (innerDomain_nonempty hsol ht) fun x hx ↦ (hinner t ht x hx).2

end InnerRegionMaximumPrinciple

/-! ### 2. Exterior and Global Continuity / Bootstrap Bounds (`v2` Lemma 5.1 `\label{s-es}`) -/

section GlobalSlabBootstrap

/-- Explicit $T$-independent smallness threshold $\varepsilon_0(\gamma, C_a, \|\varphi\|_{L^\infty},
\|\psi\|_{L^\infty}) > 0$ closing the global slab bootstrap under $\mu_0 \ge 0$, $a \ge 0$. -/
def globalBootstrapEps0 (γ Ca normPhiLinf normPsiLinf : ℝ) : ℝ :=
  bootstrapEps0 γ Ca normPhiLinf normPsiLinf

/-- Explicit $T$-independent constant $C(\gamma, C_a, \|\varphi\|_{L^\infty},
\|\psi\|_{L^\infty}) > 0$ controlling $|u - 1|$, $|v|$, and $|r| + |s|$ by $C\varepsilon$. -/
def globalBootstrapConst (γ Ca normPhiLinf normPsiLinf : ℝ) : ℝ :=
  bootstrapConst γ Ca normPhiLinf normPsiLinf

/-- Defining equation for `globalBootstrapEps0`. -/
theorem globalBootstrapEps0_def (γ Ca normPhiLinf normPsiLinf : ℝ) :
    globalBootstrapEps0 γ Ca normPhiLinf normPsiLinf =
      bootstrapEps0 γ Ca normPhiLinf normPsiLinf := by rfl

/-- Defining equation for `globalBootstrapConst`. -/
theorem globalBootstrapConst_def (γ Ca normPhiLinf normPsiLinf : ℝ) :
    globalBootstrapConst γ Ca normPhiLinf normPsiLinf =
      bootstrapConst γ Ca normPhiLinf normPsiLinf := by rfl

/-- Strict positivity of `globalBootstrapEps0` for $\gamma > 1$ and nonnegative bounds. -/
theorem globalBootstrapEps0_pos {γ normPhiLinf normPsiLinf : ℝ} (hγ : 1 < γ) (Ca : ℝ)
    (hφ : 0 ≤ normPhiLinf) (hψ : 0 ≤ normPsiLinf) :
    0 < globalBootstrapEps0 γ Ca normPhiLinf normPsiLinf :=
  bootstrapEps0_pos hγ Ca hφ hψ

/-- Strict positivity of `globalBootstrapConst` for nonnegative $L^\infty$ bounds. -/
theorem globalBootstrapConst_pos (γ Ca : ℝ) {normPhiLinf normPsiLinf : ℝ}
    (hφ : 0 ≤ normPhiLinf) (hψ : 0 ≤ normPsiLinf) :
    0 < globalBootstrapConst γ Ca normPhiLinf normPsiLinf :=
  bootstrapConst_pos γ Ca hφ hψ

private lemma soundSpeed_time_lip_on_slab {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) :
    ∃ L ≥ 0, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ y : ℝ,
      |lagrangianSoundSpeed γ (u t y) - lagrangianSoundSpeed γ (u s y)| ≤ L * |t - s| := by
  have hcl := hsol.isClassicalEulerDampedSolOn
  obtain ⟨δ₁, hδ₁, hlo⟩ := hsol.exists_lower_bound; obtain ⟨M₀, hM₀_nn, hM₀⟩ := hcl.exists_bound
  let Lc : ℝ := (γ + 1) / 2 * δ₁ ^ (-(γ + 3) / 2)
  have hLc_nn : 0 ≤ Lc :=
    mul_nonneg (div_nonneg (by linarith) two_pos.le) (Real.rpow_nonneg hδ₁.le _)
  refine ⟨Lc * M₀, mul_nonneg hLc_nn hM₀_nn, fun t ht s hs y ↦ ?_⟩
  have hlip_c := by
    simpa only [Real.norm_eq_abs] using (convex_Ici δ₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ξ hξ ↦ (hasDerivAt_lagrangianSoundSpeed (hδ₁.trans_le hξ)).hasDerivWithinAt)
      (fun ξ hξ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos (by linarith : 0 < γ + 1),
          show |(2 : ℝ)| = 2 by norm_num, abs_of_pos (Real.rpow_pos_of_pos (hδ₁.trans_le hξ) _)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ₁ hξ (by linarith))
          (div_nonneg (by linarith) two_pos.le)) (hlo s hs y) (hlo t ht y)
  have hlip_u : |u t y - u s y| ≤ M₀ * |t - s| := by
    rcases eq_or_lt_of_le hcl.nonneg with rfl | hT_pos
    · rw [le_antisymm ht.2 ht.1, le_antisymm hs.2 hs.1]; simp
    · simpa only [Real.norm_eq_abs] using
        (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun τ hτ ↦ hcl.hasDerivWithinAt_u_time hT_pos hτ y)
          (fun τ hτ ↦ by simpa only [Real.norm_eq_abs] using (hM₀ τ hτ y).2.2.1) hs ht
  exact hlip_c.trans ((mul_le_mul_of_nonneg_left hlip_u hLc_nn).trans_eq (by ring))

private lemma soundSpeed_continuity_bootstrap {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {D : ℝ → Set ℝ}
    (hD_anti : ∀ {s t}, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t → D t ⊆ D s)
    (hinit : ∀ y ∈ D 0, lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (u 0 y) ∧
        lagrangianSoundSpeed γ (u 0 y) ≤ 2 * lagrangianSoundSpeed γ 1)
    (hupgrade : ∀ T₁ ∈ Icc 0 T,
      (∀ τ ∈ Icc 0 T₁, ∀ y ∈ D τ,
        lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u τ y) ∧
          lagrangianSoundSpeed γ (u τ y) ≤ 4 * lagrangianSoundSpeed γ 1) →
      ∀ τ ∈ Icc 0 T₁, ∀ y ∈ D τ,
        lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (u τ y) ∧
          lagrangianSoundSpeed γ (u τ y) ≤ 2 * lagrangianSoundSpeed γ 1) :
    ∀ τ ∈ Icc 0 T, ∀ y ∈ D τ, lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u τ y) ∧
        lagrangianSoundSpeed γ (u τ y) ≤ 4 * lagrangianSoundSpeed γ 1 := by
  have hc1_pos := lagrangianSoundSpeed_pos (γ := γ) one_pos
  obtain ⟨L, hL_nn, hlip⟩ := soundSpeed_time_lip_on_slab hγ hsol
  have hlip_eps {t₁ t₂ ε : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (hε : 0 ≤ ε)
      (hle : |t₁ - t₂| ≤ ε / (L + 1)) (y : ℝ) :=
    (hlip t₁ ht₁ t₂ ht₂ y).trans ((mul_le_mul_of_nonneg_left hle hL_nn).trans
      ((mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε (by linarith))).trans_eq
        (mul_div_cancel₀ ε (by linarith : (L + 1) ≠ 0))))
  let S : Set ℝ := {t₁ ∈ Icc 0 T | ∀ τ ∈ Icc 0 t₁, ∀ y ∈ D τ,
    lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u τ y) ∧
      lagrangianSoundSpeed γ (u τ y) ≤ 4 * lagrangianSoundSpeed γ 1}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩, fun τ hτ y hy ↦ by
    obtain rfl : τ = 0 := le_antisymm hτ.2 hτ.1
    exact ⟨by linarith [(hinit y hy).1], by linarith [(hinit y hy).2]⟩⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩; have hS_bdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
  let T₁ : ℝ := sSup S
  have hT₁_mem : T₁ ∈ Icc 0 T := ⟨le_csSup hS_bdd h0S, csSup_le hS_ne fun _ ht ↦ ht.1.2⟩
  have hT₁_in_S : T₁ ∈ S := ⟨hT₁_mem, fun τ hτ y hy ↦ by
    rcases lt_or_eq_of_le hτ.2 with hlt | rfl
    · obtain ⟨s, hsS, hτs⟩ := exists_lt_of_lt_csSup hS_ne hlt; exact hsS.2 τ ⟨hτ.1, hτs.le⟩ y hy
    · rcases eq_or_lt_of_le hT₁_mem.1 with h0eq | hT₁_pos
      · rw [← h0eq] at hy ⊢; exact h0S.2 0 ⟨le_rfl, le_rfl⟩ y hy
      · have hc (ε : ℝ) (hε : 0 < ε) : lagrangianSoundSpeed γ 1 / 4 - ε ≤
            lagrangianSoundSpeed γ (u T₁ y) ∧
            lagrangianSoundSpeed γ (u T₁ y) ≤ 4 * lagrangianSoundSpeed γ 1 + ε := by
          obtain ⟨s, hsS, _⟩ := exists_lt_of_lt_csSup hS_ne (by
            linarith [lt_min hT₁_pos (div_pos hε (by linarith : (0 : ℝ) < L + 1))] :
              T₁ - min T₁ (ε / (L + 1)) < T₁)
          have hs_b := hsS.2 s ⟨hsS.1.1, le_rfl⟩ y (hD_anti hsS.1 hT₁_mem (le_csSup hS_bdd hsS) hy)
          have hts : |T₁ - s| ≤ ε / (L + 1) := by
            rw [abs_of_nonneg (by linarith [le_csSup hS_bdd hsS])]
            exact (by linarith : T₁ - s ≤ min T₁ (ε / (L + 1))).trans (min_le_right _ _)
          obtain ⟨hlo, hhi⟩ :=
            abs_le.mp (hlip_eps hT₁_mem hsS.1 hε.le hts y); exact ⟨by linarith, by linarith⟩
        exact ⟨le_of_forall_pos_le_add fun ε hε ↦ by linarith [(hc ε hε).1],
          le_of_forall_pos_le_add fun ε hε ↦ (hc ε hε).2⟩⟩
  have hT₁_eq : T₁ = T := by
    by_contra hne; have hstrict := hupgrade T₁ hT₁_mem hT₁_in_S.2
    let η : ℝ := min ((T - T₁) / 2) (lagrangianSoundSpeed γ 1 / 4 / (L + 1))
    have hη_pos : 0 < η := lt_min (half_pos (sub_pos.mpr (lt_of_le_of_ne hT₁_mem.2 hne)))
      (div_pos (by positivity) (by linarith))
    have hη_le : η ≤ (T - T₁) / 2 := min_le_left _ _
    have hT₂_mem : T₁ + η ∈ Icc 0 T := ⟨by linarith [hT₁_mem.1], by linarith⟩
    have hT₂_in_S : T₁ + η ∈ S := ⟨hT₂_mem, fun τ hτ y hy ↦ by
      rcases le_or_gt τ T₁ with hle | hgt
      · exact hT₁_in_S.2 τ ⟨hτ.1, hle⟩ y hy
      · have hτ_mem : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hT₂_mem.2⟩
        have hT₁_b := hstrict T₁ ⟨hT₁_mem.1, le_rfl⟩ y (hD_anti hT₁_mem hτ_mem hgt.le hy)
        have hts : |τ - T₁| ≤ lagrangianSoundSpeed γ 1 / 4 / (L + 1) := by
          rw [abs_of_nonneg (by linarith)]
          exact (by linarith [hτ.2] : τ - T₁ ≤ η).trans (min_le_right _ _)
        obtain ⟨hlo, hhi⟩ := abs_le.mp (hlip_eps hτ_mem hT₁_mem (by positivity) hts y)
        exact ⟨by linarith, by linarith⟩⟩
    linarith [le_csSup hS_bdd hT₂_in_S]
  exact hT₁_eq ▸ hT₁_in_S.2

private lemma state_bounds_of_riemann_small {γ u v δ : ℝ} (hγ : 1 < γ) (hu_pos : 0 < u)
    (hrs_le : |riemannR γ u v| + |riemannS γ u v| ≤ δ) (hδ : δ ≤ smallRiemannDelta γ) :
    lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ u ∧
      lagrangianSoundSpeed γ u ≤ 2 * lagrangianSoundSpeed γ 1 ∧ u ∈ Icc (1 / 2 : ℝ) 2 ∧
      |u - 1| ≤ smallRiemannLipConst γ * δ ∧ |v| ≤ δ ∧ |riemannR γ u v| + |riemannS γ u v| ≤ δ := by
  have hsm := hrs_le.trans hδ
  have hc := lagrangianSoundSpeed_bounds_of_abs_add_le_smallRiemannDelta hγ hsm
  have hu_icc := specificVolumeOfRiemann_mem_Icc_of_abs_add_le_smallRiemannDelta hγ hsm
  have hu_dev := abs_specificVolumeOfRiemann_sub_one_le_of_abs_add_le_smallRiemannDelta hγ hsm
  rw [specificVolumeOfRiemann_riemann hγ hu_pos v] at hc hu_icc hu_dev
  refine ⟨hc.1, hc.2, hu_icc,
    hu_dev.trans (mul_le_mul_of_nonneg_left hrs_le (smallRiemannLipConst_pos γ).le), ?_, hrs_le⟩
  rw [show v = (riemannR γ u v + riemannS γ u v) / 2 by linarith [riemannR_add_riemannS γ u v],
    abs_div, show |(2 : ℝ)| = 2 by norm_num]
  linarith [abs_add_le (riemannR γ u v) (riemannS γ u v),
    abs_nonneg (riemannR γ u v), abs_nonneg (riemannS γ u v)]

private lemma bootstrapEps0_le_initPerturbEps0' {γ Ca normPhiLinf normPsiLinf : ℝ}
    (hγ : 1 < γ) (hCa : 0 ≤ Ca) (hφ : 0 ≤ normPhiLinf) (hψ : 0 ≤ normPsiLinf) :
    bootstrapEps0 γ Ca normPhiLinf normPsiLinf ≤ initPerturbEps0 γ normPhiLinf normPsiLinf := by
  rw [bootstrapEps0_def, initPerturbEps0_def]
  have hC_ge1 := one_le_riemannBoundConst γ hCa; have hI_pos := initRiemannConst_pos γ hφ hψ
  exact min_le_min_left _
    (div_le_div_of_nonneg_left (smallRiemannDelta_pos hγ).le hI_pos (by nlinarith))

private lemma bootstrap_bounds_scale_of_perturbedInit' {γ Ca ε normPhi normPsi Φ₀ u_val v_val : ℝ}
    (hφ : 0 ≤ normPhi) (hψ : 0 ≤ normPsi) (hε0 : 0 < ε)
    (hε : ε ≤ bootstrapEps0 γ Ca normPhi normPsi)
    (hΦ₀ : Φ₀ ≤ initRiemannConst γ normPhi normPsi * ε)
    (hb : Φ₀ ≤ smallInitRiemannDelta γ Ca →
      lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ u_val ∧
      lagrangianSoundSpeed γ u_val ≤ 2 * lagrangianSoundSpeed γ 1 ∧ u_val ∈ Icc (1 / 2 : ℝ) 2 ∧
      |u_val - 1| ≤ smallRiemannLipConst γ * (riemannBoundConst γ Ca * Φ₀) ∧
      |v_val| ≤ riemannBoundConst γ Ca * Φ₀ ∧
      |riemannR γ u_val v_val| + |riemannS γ u_val v_val| ≤ riemannBoundConst γ Ca * Φ₀) :
    lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ u_val ∧
    lagrangianSoundSpeed γ u_val ≤ 2 * lagrangianSoundSpeed γ 1 ∧ u_val ∈ Icc (1 / 2 : ℝ) 2 ∧
    |u_val - 1| ≤ bootstrapConst γ Ca normPhi normPsi * ε ∧
    |v_val| ≤ bootstrapConst γ Ca normPhi normPsi * ε ∧
    |riemannR γ u_val v_val| + |riemannS γ u_val v_val| ≤
      bootstrapConst γ Ca normPhi normPsi * ε := by
  have hC_pos := riemannBoundConst_pos γ Ca; have hI_pos := initRiemannConst_pos γ hφ hψ
  rw [bootstrapEps0_def] at hε
  obtain ⟨hc1, hc2, hu_icc, hu_dev, hv_b, hrs_b⟩ := hb (by
    rw [smallInitRiemannDelta_def]
    exact hΦ₀.trans ((mul_le_mul_of_nonneg_left (hε.trans (min_le_right _ _)) hI_pos.le).trans_eq
      (by field_simp [hI_pos.ne', hC_pos.ne'])))
  have hCI_nn : 0 ≤ riemannBoundConst γ Ca * initRiemannConst γ normPhi normPsi * ε := by positivity
  have hprod : riemannBoundConst γ Ca * Φ₀ ≤
      riemannBoundConst γ Ca * initRiemannConst γ normPhi normPsi * ε := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hΦ₀ hC_pos.le
  have hprod_boot : riemannBoundConst γ Ca * Φ₀ ≤ bootstrapConst γ Ca normPhi normPsi * ε := by
    rw [bootstrapConst_def, mul_assoc]
    exact hprod.trans (le_mul_of_one_le_left hCI_nn (le_max_left _ _))
  exact ⟨hc1, hc2, hu_icc, hu_dev.trans ((mul_le_mul_of_nonneg_left hprod
      (smallRiemannLipConst_pos γ).le).trans ((mul_le_mul_of_nonneg_right (le_max_right _ _)
      hCI_nn).trans_eq (by rw [bootstrapConst_def]; ring))),
    hv_b.trans hprod_boot, hrs_b.trans hprod_boot⟩

private lemma exteriorDomain_antitone {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {T : ℝ} {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (x₀ : ℝ) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    exteriorDomainPlus γ u x₀ t ⊆ exteriorDomainPlus γ u x₀ s ∧
      exteriorDomainMinus γ u x₀ t ⊆ exteriorDomainMinus γ u x₀ s := by
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [mem_exteriorDomainPlus_iff] at hy ⊢; rw [← charCurvePlus_comp hsol h0T ht hs x₀]
    exact (charCurvePlus_le_self_of_le hsol hs.1 hst ht.2 _).trans hy
  · rw [mem_exteriorDomainMinus_iff] at hy ⊢; rw [← charCurveMinus_comp hsol h0T ht hs x₀]
    exact hy.trans (self_le_charCurveMinus_of_le hsol hs.1 hst ht.2 _)

private lemma bootstrap_on_domain {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {Ca : ℝ} (hCa : 0 ≤ Ca) {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {D : ℝ → Set ℝ} {Φ₀ : ℝ}
    (hD_anti : ∀ {s t}, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t → D t ⊆ D s)
    (hinit_le : Φ₀ ≤ smallInitRiemannDelta γ Ca)
    (hinit_pt : ∀ y ∈ D 0, |riemannR γ (u 0 y) (v 0 y)| + |riemannS γ (u 0 y) (v 0 y)| ≤ Φ₀)
    (hstep : ∀ {T₁ : ℝ}, T₁ ∈ Icc 0 T →
      (∀ σ ∈ Icc 0 T₁, ∀ y ∈ D σ,
        lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y)) →
      ∀ τ ∈ Icc 0 T₁, ∀ y ∈ D τ,
        |riemannR γ (u τ y) (v τ y)| + |riemannS γ (u τ y) (v τ y)| ≤
          riemannBoundConst γ Ca * Φ₀) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ D t,
      lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (u t x) ∧
      lagrangianSoundSpeed γ (u t x) ≤ 2 * lagrangianSoundSpeed γ 1 ∧ u t x ∈ Icc (1 / 2 : ℝ) 2 ∧
      |u t x - 1| ≤ smallRiemannLipConst γ * (riemannBoundConst γ Ca * Φ₀) ∧
      |v t x| ≤ riemannBoundConst γ Ca * Φ₀ ∧
      |riemannR γ (u t x) (v t x)| + |riemannS γ (u t x) (v t x)| ≤
        riemannBoundConst γ Ca * Φ₀ := by
  have hcl := hsol.isClassicalEulerDampedSolOn; have hC_pos := riemannBoundConst_pos γ Ca
  rw [smallInitRiemannDelta_def] at hinit_le
  have hδ_le : riemannBoundConst γ Ca * Φ₀ ≤ smallRiemannDelta γ :=
    (mul_le_mul_of_nonneg_left hinit_le hC_pos.le).trans_eq (by field_simp [hC_pos.ne'])
  have hbo1 := soundSpeed_continuity_bootstrap hγ hsol hD_anti
    (fun y hy ↦ (fun hb ↦ ⟨hb.1, hb.2.1⟩) (state_bounds_of_riemann_small hγ
      (hcl.u_pos ⟨le_rfl, hcl.nonneg⟩ y) ((hinit_pt y hy).trans (hinit_le.trans
        (div_le_self (smallRiemannDelta_pos hγ).le (one_le_riemannBoundConst γ hCa)))) le_rfl))
    (fun T₁ hT₁ hloc τ hτ y hy ↦ (fun hb ↦ ⟨hb.1, hb.2.1⟩) (state_bounds_of_riemann_small hγ
      (hcl.u_pos ⟨hτ.1, hτ.2.trans hT₁.2⟩ y)
      (hstep hT₁ (fun σ hσ z hz ↦ (hloc σ hσ z hz).1) τ hτ y hy) hδ_le))
  exact fun t ht x hx ↦ state_bounds_of_riemann_small hγ (hcl.u_pos ht x)
    (hstep ⟨hcl.nonneg, le_rfl⟩ (fun σ hσ y hy ↦ (hbo1 σ hσ y hy).1) t ht x hx) hδ_le

/-- Slab-independent two-sided exterior bootstrap estimates on $\Omega(t)$ for perturbed initial
data $(1 + \varepsilon\varphi, \varepsilon\psi)$ under `IsPerturbedDampingBound` ($\mu_0 \ge 0$). -/
theorem bootstrap_estimates_slab_zero_of_isPerturbedDampingBound {γ μ₀ ε : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} {φ ψ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ bootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ))
    (hu : IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ exteriorDomain γ u t,
      lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (u t x) ∧
      lagrangianSoundSpeed γ (u t x) ≤ 2 * lagrangianSoundSpeed γ 1 ∧ u t x ∈ Icc (1 / 2 : ℝ) 2 ∧
      |u t x - 1| ≤ bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
      |v t x| ≤ bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
      |riemannR γ (u t x) (v t x)| + |riemannS γ (u t x) (v t x)| ≤
        bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε := by
  have hcl := hu.isClassicalEulerDampedSolOn
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hcl.nonneg⟩
  have hε_init := hε.trans (bootstrapEps0_le_initPerturbEps0' hγ ha.ca_nonneg
    (linfRealNorm_nonneg φ) (linfRealNorm_nonneg ψ))
  intro t ht x hx; rw [exteriorDomain_eq_union] at hx
  refine hx.elim (fun hxp ↦ bootstrap_bounds_scale_of_perturbedInit' (linfRealNorm_nonneg φ)
      (linfRealNorm_nonneg ψ) hε0 hε (riemannPhiPlus_zero_le_of_perturbedInit hγ hφ hψ hε0 hε_init
        (funext hcl.init_u) (funext hcl.init_v) 0)
      (fun hsm ↦ bootstrap_on_domain hγ ha.ca_nonneg hu
        (fun hs ht hst ↦ (exteriorDomain_antitone hu 0 hs ht hst).1) hsm
        (fun y hy ↦ abs_riemannR_add_abs_riemannS_le_riemannPhiPlus hγ hu h0_mem hy)
        (fun {T₁} hT₁ hloc τ hτ y hy ↦ (abs_riemannR_add_abs_riemannS_le_riemannPhiPlus hγ
            (hu.mono hT₁.1 hT₁.2) hτ hy).trans
          (riemannPhiPlus_le_on_exteriorDomainPlus_of_isPerturbedDampingBound hγ ha
            (hu.mono hT₁.1 hT₁.2) le_rfl hloc hτ)) t ht x hxp))
    (fun hxm ↦ bootstrap_bounds_scale_of_perturbedInit' (linfRealNorm_nonneg φ)
      (linfRealNorm_nonneg ψ) hε0 hε (riemannPhiMinus_zero_le_of_perturbedInit hγ hφ hψ hε0 hε_init
        (funext hcl.init_u) (funext hcl.init_v) 0)
      (fun hsm ↦ bootstrap_on_domain hγ ha.ca_nonneg hu
        (fun hs ht hst ↦ (exteriorDomain_antitone hu 0 hs ht hst).2) hsm
        (fun y hy ↦ abs_riemannR_add_abs_riemannS_le_riemannPhiMinus hγ hu h0_mem hy)
        (fun {T₁} hT₁ hloc τ hτ y hy ↦ (abs_riemannR_add_abs_riemannS_le_riemannPhiMinus hγ
            (hu.mono hT₁.1 hT₁.2) hτ hy).trans
          (riemannPhiMinus_le_on_exteriorDomainMinus_of_isPerturbedDampingBound hγ ha
            (hu.mono hT₁.1 hT₁.2) le_rfl hloc hτ)) t ht x hxm))

/-- Global slab continuity/bootstrap bounds (`v2` Lemma 5.1 `\label{s-es}`) for small initial
Riemann invariants: under `IsPerturbedDampingBound μ₀ a a₁ a₂ Ca` ($\mu_0 \ge 0$), $a \ge 0$ on
$[0, \infty) \times \mathbb{R}$, and $\Phi(0) \le \mathrm{smallInitRiemannDelta}\,\gamma\,C_a$,
all six bootstrap bounds hold for all $t \in [0, T]$ and $x \in \mathbb{R}$. -/
theorem bootstrap_estimates_global_slab_of_small_riemann_init {γ μ₀ : ℝ} (hγ : 1 < γ)
    {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ}
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) (ha_nn : ∀ t ≥ 0, ∀ x : ℝ, 0 ≤ a t x)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hinit : riemannPhi γ u v 0 ≤ smallInitRiemannDelta γ Ca) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (u t x) ∧
      lagrangianSoundSpeed γ (u t x) ≤ 2 * lagrangianSoundSpeed γ 1 ∧ u t x ∈ Icc (1 / 2 : ℝ) 2 ∧
      |u t x - 1| ≤ smallRiemannLipConst γ * (riemannBoundConst γ Ca * riemannPhi γ u v 0) ∧
      |v t x| ≤ riemannBoundConst γ Ca * riemannPhi γ u v 0 ∧
      |riemannR γ (u t x) (v t x)| + |riemannS γ (u t x) (v t x)| ≤
        riemannBoundConst γ Ca * riemannPhi γ u v 0 := by
  have hcl := hsol.isClassicalEulerDampedSolOn
  have hK_nn : 0 ≤ riemannBoundConst γ Ca / 2 :=
    div_nonneg (riemannBoundConst_pos γ Ca).le two_pos.le
  have hslab_step : ∀ {T₁ : ℝ}, T₁ ∈ Icc 0 T →
      (∀ σ ∈ Icc 0 T₁, ∀ y ∈ (univ : Set ℝ),
        lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y)) →
      ∀ τ ∈ Icc 0 T₁, ∀ y ∈ (univ : Set ℝ),
        |riemannR γ (u τ y) (v τ y)| + |riemannS γ (u τ y) (v τ y)| ≤
          riemannBoundConst γ Ca * riemannPhi γ u v 0 := by
    intro T₁ hT₁ hloc τ hτ y _
    have hsub := hsol.mono hT₁.1 hT₁.2
    have hp (σ) (hσ : σ ∈ Icc 0 T₁) :=
      (riemannPhiPlus_le_half_on_exteriorDomainPlus_of_isPerturbedDampingBound hγ ha hsub le_rfl
        (fun s hs z _ ↦ hloc s hs z (mem_univ z)) hσ).trans
        (mul_le_mul_of_nonneg_left (riemannPhiPlus_zero_le_riemannPhi hγ hsub 0) hK_nn)
    have hm (σ) (hσ : σ ∈ Icc 0 T₁) :=
      (riemannPhiMinus_le_half_on_exteriorDomainMinus_of_isPerturbedDampingBound hγ ha hsub le_rfl
        (fun s hs z _ ↦ hloc s hs z (mem_univ z)) hσ).trans
        (mul_le_mul_of_nonneg_left (riemannPhiMinus_zero_le_riemannPhi hγ hsub 0) hK_nn)
    have hhalf : riemannBoundConst γ Ca / 2 * riemannPhi γ u v 0 ≤
        riemannBoundConst γ Ca * riemannPhi γ u v 0 := by
      linarith [mul_nonneg hK_nn (riemannPhi_nonneg γ u v 0)]
    rcases (union_exteriorDomain_innerDomain γ u τ).symm ▸ mem_univ y with hy_ext | hy_in
    · rw [exteriorDomain_eq_union] at hy_ext; rcases hy_ext with hy_p | hy_m
      · exact ((abs_riemannR_add_abs_riemannS_le_riemannPhiPlus hγ hsub hτ hy_p).trans
          (hp τ hτ)).trans hhalf
      · exact ((abs_riemannR_add_abs_riemannS_le_riemannPhiMinus hγ hsub hτ hy_m).trans
          (hm τ hτ)).trans hhalf
    · have hpair : ∀ {a b B : ℝ}, |a| + |b| ≤ B → |a| ≤ B ∧ |b| ≤ B := fun {a b B} h ↦
        ⟨by linarith [abs_nonneg b], by linarith [abs_nonneg a]⟩
      have hinner := innerDomain_riemann_le hγ hsub (fun s hs z ↦ ha_nn s hs.1 z)
        (fun σ hσ ↦ hpair ((abs_riemannR_add_abs_riemannS_le_riemannPhiPlus hγ hsub hσ
          (mem_exteriorDomainPlus_iff.mpr le_rfl)).trans (hp σ hσ)))
        (fun σ hσ ↦ hpair ((abs_riemannR_add_abs_riemannS_le_riemannPhiMinus hγ hsub hσ
          (mem_exteriorDomainMinus_iff.mpr le_rfl)).trans (hm σ hσ))) τ hτ y hy_in
      linarith [hinner.1, hinner.2]
  exact fun t ht x ↦ bootstrap_on_domain hγ ha.ca_nonneg hsol (D := fun _ ↦ univ)
    (fun _ _ _ ↦ Subset.rfl) hinit (fun y _ ↦ abs_riemannR_add_abs_riemannS_le_riemannPhi hγ hsol
      ⟨le_rfl, hcl.nonneg⟩
        (by rw [exteriorDomain_zero]; exact mem_univ y)) hslab_step t ht x (mem_univ x)

/-- Global slab continuity/bootstrap bounds (`v2` Lemma 5.1 `\label{s-es}`) for perturbed initial
data $(1 + \varepsilon\varphi, \varepsilon\psi)$ under `IsPerturbedDampingBound` ($\mu_0 \ge 0$)
and $a \ge 0$ on $[0, \infty) \times \mathbb{R}$. -/
theorem bootstrap_estimates_global_slab {γ μ₀ ε : ℝ} {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ}
    {φ ψ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    (ha_nn : ∀ t ≥ 0, ∀ x : ℝ, 0 ≤ a t x)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ globalBootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ))
    (hu : IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (u t x) ∧
      lagrangianSoundSpeed γ (u t x) ≤ 2 * lagrangianSoundSpeed γ 1 ∧ u t x ∈ Icc (1 / 2 : ℝ) 2 ∧
      |u t x - 1| ≤ globalBootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
      |v t x| ≤ globalBootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
      |riemannR γ (u t x) (v t x)| + |riemannS γ (u t x) (v t x)| ≤
        globalBootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε := by
  have hcl := hu.isClassicalEulerDampedSolOn; rw [globalBootstrapEps0_def] at hε
  have hPhi0 := riemannPhi_zero_le_of_perturbedInit hγ hφ hψ hε0
    (hε.trans (bootstrapEps0_le_initPerturbEps0' hγ ha.ca_nonneg
      (linfRealNorm_nonneg φ) (linfRealNorm_nonneg ψ))) (funext hcl.init_u) (funext hcl.init_v)
  rw [globalBootstrapConst_def]
  exact fun t ht x ↦ bootstrap_bounds_scale_of_perturbedInit' (linfRealNorm_nonneg φ)
    (linfRealNorm_nonneg ψ) hε0 hε hPhi0
    (fun hsm ↦ bootstrap_estimates_global_slab_of_small_riemann_init hγ ha ha_nn hu hsm t ht x)

end GlobalSlabBootstrap

end Papers.arxiv_2212_11072
