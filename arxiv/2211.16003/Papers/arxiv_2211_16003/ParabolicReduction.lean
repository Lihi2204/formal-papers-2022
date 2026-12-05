module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weili Meng, Chao Zhang, "Asymptotic mean
   value properties for the elliptic and parabolic double phase equations", arXiv:2211.16003,
   https://arxiv.org/abs/2211.16003, DOI: https://doi.org/10.1007/s00030-023-00884-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16003.ParabolicOperators
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Reduced Test-Function Characterization for the Parabolic Double Phase Equation

Formalizes the reduced test-function characterization of viscosity solutions to the normalized
parabolic double phase equation
$u_t = |\nabla u|^{2-p}\mathrm{div}(|\nabla u|^{p-2}\nabla u + a(x,t)|\nabla u|^{q-2}\nabla u)$
on $\Omega_T = \Omega \times (0, T)$ under standard Lean axioms, assuming only that $a(x, t)$ and
its spatial gradient $\nabla_x a(x, t)$ are continuous on $\Omega_T$ (without requiring time
differentiability $\partial_t a$): when $1 < p < q$ (or $1 < p \le q$ and $a = 0$ on $\Omega_T$),
test functions $\phi \in C^2(\Omega_T)$ with $\nabla_x \phi(x, t) = 0$ may be restricted to those
also satisfying $D^2_x \phi(x, t) = 0$, yielding the simplified inequality $\phi_t(x, t) \ge 0$
for supersolutions and $\phi_t(x, t) \le 0$ for subsolutions.

## Main declarations

* `Papers.arxiv_2211_16003.isParabolicDoublePhaseViscositySolution_iff_reduced`: equivalence
  between viscosity solutions and reduced viscosity solutions for $1 < p < q$ via quartic
  penalization and doubling of spatial variables.
* `Papers.arxiv_2211_16003.isParabolicDoublePhaseViscositySolution_iff_reduced_of_pq_or_zero`:
  sharp extension covering $1 < p \le q$ whenever either $p < q$ or $a = 0$ on $\Omega_T$.
* `Papers.arxiv_2211_16003.isParabolicDoublePhaseViscositySolution_iff_reduced_zero`:
  specialization to $a \equiv 0$ (the normalized parabolic $p$-Laplace equation) for $1 < p \le q$.
* `Papers.arxiv_2211_16003.isRepairedParabolicDoublePhaseViscositySolution_iff_reduced`:
  full-domain equivalence for $1 < p \le q$ and $a \ge 0$ when the $(1 + a(x, t))$ factor is
  included in the $\nabla_x \phi(x, t) = 0$ branch at $p = q$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.16003`):
*  (`main.tex:507-520`): `IsParabolicDoublePhaseViscositySolution`,
  `IsRepairedParabolicDoublePhaseViscositySolution`.
*  (`main.tex:524-542`, `[MPR2, Lemma 2]`):
  `isParabolicDoublePhaseViscositySolution_iff_reduced`,
  `isParabolicDoublePhaseViscositySolution_iff_reduced_of_pq_or_zero`,
  `isParabolicDoublePhaseViscositySolution_iff_reduced_zero`, and
  `isRepairedParabolicDoublePhaseViscositySolution_iff_reduced`.

## Formalization notes

In `main.tex`, Definition 4.1 (, lines 507--520) and
Lemma 4.2 (, lines 524--542) are stated for $1 < p \le q < \infty$ with the
$\nabla\phi(x, t) = 0$ branch written without the factor $(1 + a(x, t))$. When $p = q$ and
$a(x, t) > 0$, the weight $|\nabla\phi|^{q-p} = 1$ does not vanish as $\nabla\phi \to 0$, so the
limit of the $\nabla\phi \neq 0$ operator picks up an extra $(1 + a(x, t))$ factor relative to the
$\nabla\phi = 0$ branch; under the sharp hypothesis $p < q$ (or $a = 0$ on $\Omega_T$), the literal
Lemma 4.2 holds verbatim, while `isRepairedParabolicDoublePhaseViscositySolution_iff_reduced`
establishes the repaired equivalence for all $1 < p \le q$ and $a \ge 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_16003

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff Gradient Laplacian

section MainReduction

variable {N : ℕ}

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

private def IsReducedParabolicSupersolution (Ω : Set (Euc N)) (T p q : ℝ)
    (a : Euc N × ℝ → ℝ) (u : Euc N × ℝ → ℝ) : Prop :=
  ContinuousOn u (spaceTimeCylinder Ω T) ∧
    ∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
      ∀ φ : Euc N × ℝ → ℝ,
        ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
        TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u φ (x, t) →
        (spaceGrad φ x t ≠ 0 →
          parabolicDoublePhaseRHS p q (a (x, t)) (spaceGrad a x t) φ x t ≤ timeDeriv φ x t) ∧
        (spaceGrad φ x t = 0 → spaceHessian φ x t = 0 → 0 ≤ timeDeriv φ x t)

private lemma isParabolicSupersolution_to_reduced {Ω : Set (Euc N)} {T p q : ℝ}
    {a u : Euc N × ℝ → ℝ}
    (hsup : IsParabolicDoublePhaseViscositySupersolution Ω T p q a u) :
    IsReducedParabolicSupersolution Ω T p q a u := by
  rw [isParabolicDoublePhaseViscositySupersolution_def] at hsup
  refine ⟨hsup.1, fun x t hxt φ hφ htouch ↦ ?_⟩
  have hbr := hsup.2 x t hxt φ hφ htouch
  refine ⟨fun hgrad ↦ ?_, fun hgrad0 hhess0 ↦ ?_⟩
  · rwa [ite_eq_left_iff.mpr (fun hn ↦ absurd hgrad hn)] at hbr
  · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hgrad0 hn), hhess0, smul_zero,
      TauCeti.PDE.symmMinEigenvalue_zero,
      spaceLaplacian_eq_zero_of_spaceHessian_eq_zero hhess0, zero_add] at hbr
    exact hbr

private lemma reduced_supersolution_approx_seq {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    {T p q : ℝ} {a u : Euc N × ℝ → ℝ}
    (hred : IsReducedParabolicSupersolution Ω T p q a u)
    {x : Euc N} {t : ℝ} (hxt : (x, t) ∈ spaceTimeCylinder Ω T)
    {φ : Euc N × ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T))
    (htouch : TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u φ (x, t))
    (_hgrad : spaceGrad φ x t = 0) (_hN : N ≠ 0) :
    ∃ w : ℕ → Euc N × Euc N × ℝ,
      Tendsto w atTop (𝓝 (x, x, t)) ∧
      (∀ n : ℕ, ((w n).1, (w n).2.2) ∈ spaceTimeCylinder Ω T ∧
        ((w n).2.1, (w n).2.2) ∈ spaceTimeCylinder Ω T) ∧
      ∀ᶠ n : ℕ in atTop,
        ((∀ v : Euc N, ⟪spaceHessian φ (w n).2.1 (w n).2.2 v, v⟫_ℝ ≤ 0) ∧
          0 ≤ timeDeriv φ (w n).2.1 (w n).2.2) ∨
        (spaceGrad φ (w n).2.1 (w n).2.2 ≠ 0 ∧
          parabolicDoublePhaseRHS p q (a ((w n).1, (w n).2.2))
            (spaceGrad a (w n).1 (w n).2.2) φ (w n).2.1 (w n).2.2 ≤
            timeDeriv φ (w n).2.1 (w n).2.2) := by
      have hU_open : IsOpen (spaceTimeCylinder Ω T) := by
        rw [spaceTimeCylinder_def]; exact hΩ.prod isOpen_Ioo
      rw [TauCeti.PDE.strictTouchesFromBelowOn_iff] at htouch
      obtain ⟨_, huφ_eq, hstrict_ev⟩ := htouch
      rw [nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds hxt)] at hstrict_ev
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU_open (x, t) hxt
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hstrict_ev
      set r : ℝ := min (r₁ / 2) (r₂ / 2)
      have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hr₂)
      have hsub_U : Metric.closedBall (x, t) r ⊆ spaceTimeCylinder Ω T := fun p hp_mem ↦
        hball₁ (lt_of_le_of_lt (Metric.mem_closedBall.mp hp_mem)
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁)))
      have hstrict_ball : ∀ p ∈ Metric.closedBall (x, t) r, p ≠ (x, t) → φ p < u p :=
        fun p hp_mem hp_ne ↦ hball₂ (lt_of_le_of_lt (Metric.mem_closedBall.mp hp_mem)
          (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂))) hp_ne
      let K₃ : Set (Euc N × Euc N × ℝ) :=
        Metric.closedBall x r ×ˢ Metric.closedBall x r ×ˢ Metric.closedBall t r
      have hK₃_comp : IsCompact K₃ :=
        (isCompact_closedBall x r).prod ((isCompact_closedBall x r).prod (isCompact_closedBall t r))
      have hK₃_ne : K₃.Nonempty :=
        ⟨(x, x, t), mem_closedBall_self hr.le, mem_closedBall_self hr.le, mem_closedBall_self hr.le⟩
      have hmem_ball : ∀ w ∈ K₃, (w.1, w.2.2) ∈ Metric.closedBall (x, t) r ∧
          (w.2.1, w.2.2) ∈ Metric.closedBall (x, t) r := by
        rintro ⟨y, z, s⟩ ⟨hy, hz, hs⟩
        simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hy hz hs ⊢
        exact ⟨⟨hy, hs⟩, ⟨hz, hs⟩⟩
      let F : ℕ → Euc N × Euc N × ℝ → ℝ := fun n w ↦
        u (w.1, w.2.2) - φ (w.2.1, w.2.2) + (((n : ℝ) + 1) / 4) * ‖w.1 - w.2.1‖ ^ 4
      have hF_cont : ∀ n : ℕ, ContinuousOn (F n) K₃ := fun n ↦
        ((hred.1.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
            fun w hw ↦ hsub_U (hmem_ball w hw).1).sub
          (hφ.continuousOn.comp (continuous_snd.fst.prodMk continuous_snd.snd).continuousOn
            fun w hw ↦ hsub_U (hmem_ball w hw).2)).add (by fun_prop)
      choose w hw_mem hw_min using fun n : ℕ ↦ hK₃_comp.exists_isMinOn hK₃_ne (hF_cont n)
      have hF_nonpos : ∀ n : ℕ, F n (w n) ≤ 0 := fun n ↦ by
        have h0 : F n (x, x, t) = 0 := by simp [F, huφ_eq]
        calc F n (w n) ≤ F n (x, x, t) := hw_min n ⟨mem_closedBall_self hr.le,
              mem_closedBall_self hr.le, mem_closedBall_self hr.le⟩
          _ = 0 := h0
      obtain ⟨p_u, _, hp_u⟩ :=
        (isCompact_closedBall (x, t) r).exists_isMinOn
          ⟨(x, t), mem_closedBall_self hr.le⟩ (hred.1.mono hsub_U)
      obtain ⟨p_φ, _, hp_φ⟩ :=
        (isCompact_closedBall (x, t) r).exists_isMaxOn
          ⟨(x, t), mem_closedBall_self hr.le⟩ (hφ.continuousOn.mono hsub_U)
      set M₀ : ℝ := u p_u - φ p_φ
      have hM₀_le : ∀ p₁ ∈ Metric.closedBall (x, t) r, ∀ p₂ ∈ Metric.closedBall (x, t) r,
          M₀ ≤ u p₁ - φ p₂ := fun p₁ hp₁ p₂ hp₂ ↦ by
        have hu1 : u p_u ≤ u p₁ := hp_u hp₁
        have hφ2 : φ p₂ ≤ φ p_φ := hp_φ hp₂
        dsimp only [M₀]; linarith
      have hnorm_tendsto : Tendsto (fun n : ℕ ↦ ‖(w n).1 - (w n).2.1‖) atTop (𝓝 0) := by
        have hpow_le : ∀ n : ℕ, ‖(w n).1 - (w n).2.1‖ ^ 4 ≤ 4 * |M₀| / ((n : ℝ) + 1) := by
          intro n
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hlb := hM₀_le _ (hmem_ball (w n) (hw_mem n)).1 _ (hmem_ball (w n) (hw_mem n)).2
          have hub := hF_nonpos n; dsimp only [F] at hub
          have hmul : (((n : ℝ) + 1) / 4) * ‖(w n).1 - (w n).2.1‖ ^ 4 ≤ |M₀| := by
            linarith [neg_abs_le M₀]
          rw [le_div_iff₀ hn1]; linarith
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hlim0 : Tendsto (fun n : ℕ ↦ 4 * |M₀| / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim0) (ε ^ 4) (pow_pos hε 4)
        refine ⟨N₀, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        have hlt4 : ‖(w n).1 - (w n).2.1‖ ^ 4 < ε ^ 4 := by
          have := hN₀ n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
          exact lt_of_le_of_lt (hpow_le n) this
        exact lt_of_pow_lt_pow_left₀ 4 hε.le hlt4
      have hw_tendsto : Tendsto w atTop (𝓝 (x, x, t)) := by
        by_contra hnot
        rw [Filter.not_tendsto_iff_exists_frequently_notMem] at hnot
        obtain ⟨U₀, hU₀, hfreq⟩ := hnot
        obtain ⟨sub, hsub_mono, hsub_notMem⟩ := Filter.extraction_of_frequently_atTop hfreq
        obtain ⟨w₀, hw₀_mem, sub₂, hsub₂_mono, hsub₂_lim⟩ :=
          hK₃_comp.isSeqCompact fun k ↦ hw_mem (sub k)
        rcases w₀ with ⟨y₀, z₀, s₀⟩
        have hw₀_ne : (y₀, z₀, s₀) ≠ (x, x, t) := fun heq ↦ by
          rw [heq] at hsub₂_lim
          obtain ⟨k, hk⟩ := (hsub₂_lim.eventually hU₀).exists
          exact hsub_notMem (sub₂ k) hk
        have hlim_diff := ((continuous_fst.sub continuous_snd.fst).norm.continuousAt.tendsto).comp
          hsub₂_lim
        have hlim_diff0 := hnorm_tendsto.comp (hsub_mono.comp hsub₂_mono).tendsto_atTop
        have hyz_eq : y₀ = z₀ :=
          sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hlim_diff hlim_diff0))
        have hw₀_pt_ne : (y₀, s₀) ≠ (x, t) := fun hpt ↦ hw₀_ne <| by
          obtain ⟨h1, h2⟩ := Prod.mk.inj hpt
          rw [h1, h2, ← hyz_eq, h1]
        have hle_seq : ∀ k : ℕ,
            u ((w (sub (sub₂ k))).1, (w (sub (sub₂ k))).2.2) -
              φ ((w (sub (sub₂ k))).2.1, (w (sub (sub₂ k))).2.2) ≤ 0 := fun k ↦ by
          have hFn := hF_nonpos (sub (sub₂ k)); dsimp only [F] at hFn
          have : 0 ≤ (((sub (sub₂ k) : ℝ) + 1) / 4) *
              ‖(w (sub (sub₂ k))).1 - (w (sub (sub₂ k))).2.1‖ ^ 4 := by positivity
          linarith
        have hlim_u : Tendsto (fun k ↦ u ((w (sub (sub₂ k))).1, (w (sub (sub₂ k))).2.2))
            atTop (𝓝 (u (y₀, s₀))) :=
          (hred.1.continuousWithinAt (hsub_U (hmem_ball _ hw₀_mem).1)).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr
              ⟨(continuous_fst.prodMk continuous_snd.snd).continuousAt.tendsto.comp hsub₂_lim,
                Filter.Eventually.of_forall fun k ↦ hsub_U (hmem_ball _ (hw_mem _)).1⟩)
        have hlim_φ : Tendsto (fun k ↦ φ ((w (sub (sub₂ k))).2.1, (w (sub (sub₂ k))).2.2))
            atTop (𝓝 (φ (y₀, s₀))) := by
          have h1 := (hφ.continuousOn.continuousWithinAt
            (hsub_U (hmem_ball _ hw₀_mem).2)).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr
              ⟨(continuous_snd.fst.prodMk continuous_snd.snd).continuousAt.tendsto.comp hsub₂_lim,
                Filter.Eventually.of_forall fun k ↦ hsub_U (hmem_ball _ (hw_mem _)).2⟩)
          rwa [← hyz_eq] at h1
        have hlim_sub := le_of_tendsto_of_tendsto (hlim_u.sub hlim_φ) tendsto_const_nhds
          (Filter.Eventually.of_forall hle_seq)
        linarith [hstrict_ball (y₀, s₀) (hmem_ball _ hw₀_mem).1 hw₀_pt_ne]
      have hev_close : ∀ᶠ n : ℕ in atTop,
          dist (w n).1 x < r / 4 ∧ dist (w n).2.1 x < r / 4 ∧ dist (w n).2.2 t < r / 4 :=
        ((continuous_fst.continuousAt.tendsto.comp hw_tendsto).eventually
          (Metric.ball_mem_nhds x (by positivity))).and
          (((continuous_snd.fst.continuousAt.tendsto.comp hw_tendsto).eventually
            (Metric.ball_mem_nhds x (by positivity))).and
            ((continuous_snd.snd.continuousAt.tendsto.comp hw_tendsto).eventually
              (Metric.ball_mem_nhds t (by positivity))))
      have hev_out : ∀ᶠ n : ℕ in atTop,
          ((∀ v : Euc N, ⟪spaceHessian φ (w n).2.1 (w n).2.2 v, v⟫_ℝ ≤ 0) ∧
            0 ≤ timeDeriv φ (w n).2.1 (w n).2.2) ∨
          (spaceGrad φ (w n).2.1 (w n).2.2 ≠ 0 ∧
            parabolicDoublePhaseRHS p q (a ((w n).1, (w n).2.2))
              (spaceGrad a (w n).1 (w n).2.2) φ (w n).2.1 (w n).2.2 ≤
              timeDeriv φ (w n).2.1 (w n).2.2) := by
        filter_upwards [hev_close] with n ⟨hy_close, hz_close, hs_close⟩
        set yₙ : Euc N := (w n).1
        set zₙ : Euc N := (w n).2.1
        set sₙ : ℝ := (w n).2.2
        set j : ℝ := (n : ℝ) + 1
        have hj_pos : 0 < j := by positivity
        have hy_ball : yₙ ∈ Metric.ball x r := lt_trans hy_close (by linarith)
        have hz_ball : zₙ ∈ Metric.ball x r := lt_trans hz_close (by linarith)
        have hs_ball : sₙ ∈ Metric.ball t r := lt_trans hs_close (by linarith)
        have hys_U : (yₙ, sₙ) ∈ spaceTimeCylinder Ω T := hsub_U (hmem_ball (w n) (hw_mem n)).1
        have hzs_U : (zₙ, sₙ) ∈ spaceTimeCylinder Ω T := hsub_U (hmem_ball (w n) (hw_mem n)).2
        let gₙ : Euc N → ℝ := fun z ↦ spaceSlice φ sₙ z - (j / 4) * ‖z - yₙ‖ ^ 4
        have hgₙ_max : ∀ᶠ z in 𝓝 zₙ, gₙ z ≤ gₙ zₙ := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with z hz
          have hw_in : (yₙ, z, sₙ) ∈ K₃ :=
            ⟨Metric.ball_subset_closedBall hy_ball,
              Metric.ball_subset_closedBall hz, Metric.ball_subset_closedBall hs_ball⟩
          have hle : u (yₙ, sₙ) - φ (zₙ, sₙ) + (j / 4) * ‖yₙ - zₙ‖ ^ 4 ≤
              u (yₙ, sₙ) - φ (z, sₙ) + (j / 4) * ‖yₙ - z‖ ^ 4 := hw_min n hw_in
          dsimp only [gₙ]
          rw [spaceSlice_def, spaceSlice_def, norm_sub_rev z yₙ, norm_sub_rev zₙ yₙ]
          linarith
        have hφ_slice_c2 : ContDiffAt ℝ 2 (spaceSlice φ sₙ) zₙ := by
          rw [spaceSlice_eq]
          exact (hφ.contDiffAt (hU_open.mem_nhds hzs_U)).comp zₙ
            (contDiffAt_id.prodMk contDiffAt_const)
        have hpen_c2 : ContDiff ℝ ∞ (fun z : Euc N ↦ (j / 4) * ‖z - yₙ‖ ^ 4) :=
          contDiff_const.mul (contDiff_quarticNorm.comp (contDiff_id.sub contDiff_const))
        have hgₙ_c2 : ContDiffAt ℝ 2 gₙ zₙ :=
          hφ_slice_c2.sub ((hpen_c2.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt)
        obtain ⟨hgₙ_grad, hgₙ_hess⟩ := gradient_and_hessianOperator_of_isLocalMax hgₙ_c2 hgₙ_max
        have hgrad_zₙ : spaceGrad φ zₙ sₙ = -((j * ‖yₙ - zₙ‖ ^ 2) • (yₙ - zₙ)) := by
          have hsub_grad : ∇ gₙ zₙ =
              spaceGrad φ zₙ sₙ - ∇ (fun z : Euc N ↦ (j / 4) * ‖z - yₙ‖ ^ 4) zₙ := by
            rw [spaceGrad_def]
            exact TauCeti.gradient_sub (hφ_slice_c2.differentiableAt (by simp))
              (((hpen_c2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt (x := zₙ)).differentiableAt
                (by simp))
          rw [hgₙ_grad, gradient_const_mul_quarticNorm_sub, norm_sub_rev,
            ← neg_sub yₙ zₙ, smul_neg] at hsub_grad
          have h4 : 4 * (j / 4) * ‖yₙ - zₙ‖ ^ 2 = j * ‖yₙ - zₙ‖ ^ 2 := by ring
          rw [h4] at hsub_grad
          rw [sub_neg_eq_add] at hsub_grad
          exact add_eq_zero_iff_eq_neg.mp hsub_grad.symm
        by_cases hyz : yₙ = zₙ
        · -- Case yₙ = zₙ: test function ψₙ touching u from below at (yₙ, sₙ).
          have hhess_zₙ_nonpos : ∀ v : Euc N, ⟪spaceHessian φ zₙ sₙ v, v⟫_ℝ ≤ 0 := by
            intro v
            have hpen_hess0 :
                TauCeti.hessianOperator (fun z : Euc N ↦ (j / 4) * ‖z - yₙ‖ ^ 4) zₙ = 0 := by
              rw [hyz]; exact hessianOperator_const_mul_quarticNorm_sub_self (j / 4) zₙ
            have hgrad_ev : ∇ gₙ =ᶠ[𝓝 zₙ]
                ∇ (spaceSlice φ sₙ) - ∇ (fun z : Euc N ↦ (j / 4) * ‖z - yₙ‖ ^ 4) := by
              have hnhds : ∀ᶠ z in 𝓝 zₙ, (z, sₙ) ∈ spaceTimeCylinder Ω T :=
                (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
                  (hU_open.mem_nhds hzs_U)
              filter_upwards [hnhds] with z hzs
              have hφz : DifferentiableAt ℝ (spaceSlice φ sₙ) z := by
                rw [spaceSlice_eq]
                exact ((hφ.contDiffAt (hU_open.mem_nhds hzs)).comp z
                  (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
              exact TauCeti.gradient_sub hφz
                (((hpen_c2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt (x := z)).differentiableAt
                  (by simp))
            have hsub_hess : TauCeti.hessianOperator gₙ zₙ = spaceHessian φ zₙ sₙ := by
              have hφ_g1 : ContDiffAt ℝ 1 (∇ (spaceSlice φ sₙ)) zₙ :=
                hφ_slice_c2.gradient_right (by decide)
              have hpen_g1 :
                  ContDiffAt ℝ 1 (∇ (fun z : Euc N ↦ (j / 4) * ‖z - yₙ‖ ^ 4)) zₙ :=
                ((hpen_c2.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
                  (x := zₙ)).gradient_right (by decide)
              rw [← TauCeti.fderiv_gradient, hgrad_ev.fderiv_eq,
                fderiv_sub (hφ_g1.differentiableAt (by simp)) (hpen_g1.differentiableAt (by simp)),
                TauCeti.fderiv_gradient, TauCeti.fderiv_gradient, hpen_hess0, sub_zero,
                spaceHessian_def]
            have hv := hgₙ_hess v; rwa [hsub_hess] at hv
          let ψₙ : Euc N × ℝ → ℝ := fun p ↦
            u (yₙ, sₙ) + φ (zₙ, p.2) - φ (zₙ, sₙ) - (j / 4) * ‖p.1 - zₙ‖ ^ 4 -
              (‖p.1 - yₙ‖ ^ 4 + (p.2 - sₙ) ^ 2)
          have hψₙ_c2 : ContDiffOn ℝ 2 ψₙ (spaceTimeCylinder Ω T) := by
            have hzₙ_Ω : zₙ ∈ Ω := by rw [spaceTimeCylinder_def] at hzs_U; exact hzs_U.1
            have hφ_t : ContDiffOn ℝ 2 (fun p : Euc N × ℝ ↦ φ (zₙ, p.2)) (spaceTimeCylinder Ω T) :=
              hφ.comp (contDiff_const.prodMk contDiff_snd).contDiffOn fun p hp ↦ by
                rw [spaceTimeCylinder_def] at hp ⊢; exact ⟨hzₙ_Ω, hp.2⟩
            have hrest : ContDiff ℝ ∞ (fun p : Euc N × ℝ ↦
                u (yₙ, sₙ) - φ (zₙ, sₙ) - (j / 4) * ‖p.1 - zₙ‖ ^ 4 -
                  (‖p.1 - yₙ‖ ^ 4 + (p.2 - sₙ) ^ 2)) :=
              ((contDiff_const.sub (contDiff_const.mul
                (contDiff_quarticNorm.comp (contDiff_fst.sub contDiff_const)))).sub
                ((contDiff_quarticNorm.comp (contDiff_fst.sub contDiff_const)).add
                  ((contDiff_snd.sub contDiff_const).pow 2)))
            have hsum : ψₙ = (fun p : Euc N × ℝ ↦ φ (zₙ, p.2)) +
                (fun p : Euc N × ℝ ↦ u (yₙ, sₙ) - φ (zₙ, sₙ) - (j / 4) * ‖p.1 - zₙ‖ ^ 4 -
                  (‖p.1 - yₙ‖ ^ 4 + (p.2 - sₙ) ^ 2)) := by ext p; simp [ψₙ]; ring
            rw [hsum]; exact hφ_t.add (hrest.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffOn
          have hψₙ_touch :
              TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u ψₙ (yₙ, sₙ) := by
            rw [TauCeti.PDE.strictTouchesFromBelowOn_iff]
            refine ⟨hys_U, by simp [ψₙ, hyz], ?_⟩
            rw [nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds hys_U), Metric.eventually_nhds_iff]
            refine ⟨r / 2, by positivity, fun {p} hp hp_ne ↦ ?_⟩
            rw [← Metric.mem_ball, Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
            have hp_K₃ : (p.1, zₙ, p.2) ∈ K₃ := by
              refine ⟨?_, Metric.ball_subset_closedBall hz_ball, ?_⟩
              · rw [Metric.mem_closedBall]
                calc dist p.1 x ≤ dist p.1 yₙ + dist yₙ x := dist_triangle _ _ _
                  _ ≤ r / 2 + r / 4 := add_le_add hp.1.le hy_close.le
                  _ ≤ r := by linarith
              · rw [Metric.mem_closedBall]
                calc dist p.2 t ≤ dist p.2 sₙ + dist sₙ t := dist_triangle _ _ _
                  _ ≤ r / 2 + r / 4 := add_le_add hp.2.le hs_close.le
                  _ ≤ r := by linarith
            have hle_min : u (yₙ, sₙ) - φ (zₙ, sₙ) + (j / 4) * ‖yₙ - zₙ‖ ^ 4 ≤
                u (p.1, p.2) - φ (zₙ, p.2) + (j / 4) * ‖p.1 - zₙ‖ ^ 4 := hw_min n hp_K₃
            have hle_min' : u (yₙ, sₙ) - φ (zₙ, sₙ) ≤
                u (p.1, p.2) - φ (zₙ, p.2) + (j / 4) * ‖p.1 - zₙ‖ ^ 4 := by
              have h0 : (j / 4) * ‖yₙ - zₙ‖ ^ 4 = 0 := by
                rw [hyz, sub_self, norm_zero, zero_pow (by decide), mul_zero]
              linarith
            have hpos_pen : 0 < ‖p.1 - yₙ‖ ^ 4 + (p.2 - sₙ) ^ 2 := by
              by_cases h1 : p.1 = yₙ
              · have h2 : p.2 ≠ sₙ := fun h2 ↦ hp_ne (Prod.ext h1 h2)
                have : 0 < (p.2 - sₙ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h2)
                have : 0 ≤ ‖p.1 - yₙ‖ ^ 4 := by positivity
                linarith
              · have : 0 < ‖p.1 - yₙ‖ ^ 4 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1)) 4
                have : 0 ≤ (p.2 - sₙ) ^ 2 := sq_nonneg _
                linarith
            dsimp only [ψₙ]; linarith
          have hψₙ_slice : spaceSlice ψₙ sₙ =
              fun y : Euc N ↦ u (yₙ, sₙ) - (j / 4 + 1) * ‖y - yₙ‖ ^ 4 := by
            ext y; simp [spaceSlice_def, ψₙ, hyz]; ring
          have hψₙ_grad0 : spaceGrad ψₙ yₙ sₙ = 0 := by
            rw [spaceGrad_def, hψₙ_slice]
            have hsub : ∇ (fun y : Euc N ↦ u (yₙ, sₙ) - (j / 4 + 1) * ‖y - yₙ‖ ^ 4) yₙ =
                ∇ (fun _ : Euc N ↦ u (yₙ, sₙ)) yₙ -
                  ∇ (fun y : Euc N ↦ (j / 4 + 1) * ‖y - yₙ‖ ^ 4) yₙ :=
              TauCeti.gradient_sub (differentiableAt_const _)
                (((contDiff_const.mul (contDiff_quarticNorm.comp (contDiff_id.sub contDiff_const))
                  |>.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt (x := yₙ)).differentiableAt
                  (by simp))
            have hgc : ∇ (fun _ : Euc N ↦ u (yₙ, sₙ)) yₙ = 0 :=
              (hasGradientAt_const yₙ (u (yₙ, sₙ))).gradient
            rw [hsub, hgc, gradient_const_mul_quarticNorm_sub]
            simp
          have hψₙ_hess0 : spaceHessian ψₙ yₙ sₙ = 0 := by
            rw [spaceHessian_def, hψₙ_slice, ← TauCeti.fderiv_gradient]
            have hg_eq : ∇ (fun y : Euc N ↦ u (yₙ, sₙ) - (j / 4 + 1) * ‖y - yₙ‖ ^ 4) =
                -∇ (fun y : Euc N ↦ (j / 4 + 1) * ‖y - yₙ‖ ^ 4) := by
              funext y
              have hsub : ∇ (fun y : Euc N ↦ u (yₙ, sₙ) - (j / 4 + 1) * ‖y - yₙ‖ ^ 4) y =
                  ∇ (fun _ : Euc N ↦ u (yₙ, sₙ)) y -
                    ∇ (fun y : Euc N ↦ (j / 4 + 1) * ‖y - yₙ‖ ^ 4) y :=
                TauCeti.gradient_sub (differentiableAt_const (c := u (yₙ, sₙ)) (x := y))
                  (((contDiff_const.mul (contDiff_quarticNorm.comp (contDiff_id.sub contDiff_const))
                    |>.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt (x := y)).differentiableAt
                    (by simp))
              simpa [gradient_const] using hsub
            rw [hg_eq, fderiv_neg, TauCeti.fderiv_gradient,
              hessianOperator_const_mul_quarticNorm_sub_self, neg_zero]
          have hψₙ_tderiv : timeDeriv ψₙ yₙ sₙ = timeDeriv φ zₙ sₙ := by
            rw [timeDeriv_def, timeDeriv_def]
            have hts : timeSlice ψₙ yₙ =
                fun s : ℝ ↦ (u (yₙ, sₙ) - φ (zₙ, sₙ)) + timeSlice φ zₙ s - (s - sₙ) ^ 2 := by
              ext s; simp [timeSlice_def, ψₙ, hyz]; ring
            rw [hts]
            have hφt : DifferentiableAt ℝ (timeSlice φ zₙ) sₙ := by
              rw [timeSlice_eq]
              exact ((hφ.contDiffAt (hU_open.mem_nhds hzs_U)).comp sₙ
                (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
            have hquad : HasDerivAt (fun s : ℝ ↦ (s - sₙ) ^ 2) 0 sₙ := by
              have h := ((hasDerivAt_id sₙ).sub_const sₙ).fun_pow 2
              simpa using h
            have htot : HasDerivAt
                (fun s : ℝ ↦ (u (yₙ, sₙ) - φ (zₙ, sₙ)) + timeSlice φ zₙ s - (s - sₙ) ^ 2)
                (deriv (timeSlice φ zₙ) sₙ) sₙ := by
              have h :=
                ((hasDerivAt_const sₙ (u (yₙ, sₙ) - φ (zₙ, sₙ))).fun_add
                  hφt.hasDerivAt).fun_sub hquad
              simpa using h
            exact htot.deriv
          have htd_nonneg : 0 ≤ timeDeriv φ zₙ sₙ := by
            rw [← hψₙ_tderiv]
            exact (hred.2 yₙ sₙ hys_U ψₙ hψₙ_c2 hψₙ_touch).2 hψₙ_grad0 hψₙ_hess0
          exact Or.inl ⟨hhess_zₙ_nonpos, htd_nonneg⟩
        · -- Case yₙ ≠ zₙ: translated test function ηₙ touching u from below at (yₙ, sₙ).
          have hgrad_zₙ_ne : spaceGrad φ zₙ sₙ ≠ 0 := by
            rw [hgrad_zₙ, neg_ne_zero, smul_ne_zero_iff]
            have : 0 < ‖yₙ - zₙ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
            exact ⟨by positivity, sub_ne_zero.mpr hyz⟩
          let χ_x : ContDiffBump (0 : Euc N) := ⟨r / 4, r / 2, by positivity, by linarith⟩
          let χ_t : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
          let ηₙ : Euc N × ℝ → ℝ := fun p ↦
            u (yₙ, sₙ) +
              χ_x (p.1 - yₙ) * χ_t (p.2 - sₙ) * (φ (zₙ + (p.1 - yₙ), p.2) - φ (zₙ, sₙ)) -
              (‖p.1 - yₙ‖ ^ 4 + (p.2 - sₙ) ^ 2)
          have hηₙ_ev : ηₙ =ᶠ[𝓝 (yₙ, sₙ)] fun p : Euc N × ℝ ↦
              u (yₙ, sₙ) + φ (zₙ + (p.1 - yₙ), p.2) - φ (zₙ, sₙ) -
                (‖p.1 - yₙ‖ ^ 4 + (p.2 - sₙ) ^ 2) := by
            rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
            refine ⟨r / 4, by positivity, fun {p} hp ↦ ?_⟩
            rw [← Metric.mem_ball, Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
            have hx1 : χ_x (p.1 - yₙ) = 1 :=
              χ_x.one_of_mem_closedBall
                (by rw [Metric.mem_closedBall, dist_zero_right]; exact hp.1.le)
            have ht1 : χ_t (p.2 - sₙ) = 1 :=
              χ_t.one_of_mem_closedBall
                (by rw [Metric.mem_closedBall, dist_zero_right]; exact hp.2.le)
            simp only [ηₙ, hx1, ht1, one_mul]; ring
          have hηₙ_c2 : ContDiffOn ℝ 2 ηₙ (spaceTimeCylinder Ω T) := by
            intro p hp
            refine ContDiffAt.contDiffWithinAt ?_
            by_cases hp_near : dist p (yₙ, sₙ) < r * 3 / 4
            · have hshift_mem : (zₙ + (p.1 - yₙ), p.2) ∈ spaceTimeCylinder Ω T := by
                apply hsub_U
                rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
                rw [Prod.dist_eq, max_lt_iff] at hp_near
                refine ⟨?_, ?_⟩
                · calc dist (zₙ + (p.1 - yₙ)) x
                      = ‖(zₙ - x) + (p.1 - yₙ)‖ := by rw [dist_eq_norm]; congr 1; abel
                    _ ≤ dist zₙ x + dist p.1 yₙ := by
                        simp only [dist_eq_norm]; exact norm_add_le _ _
                    _ ≤ r / 4 + r * 3 / 4 := add_le_add hz_close.le hp_near.1.le
                    _ = r := by ring
                · calc dist p.2 t ≤ dist p.2 sₙ + dist sₙ t := dist_triangle _ _ _
                    _ ≤ r * 3 / 4 + r / 4 := add_le_add hp_near.2.le hs_close.le
                    _ = r := by ring
              have hφ_c2 : ContDiffAt ℝ 2 (fun q : Euc N × ℝ ↦ φ (zₙ + (q.1 - yₙ), q.2)) p :=
                (hφ.contDiffAt (hU_open.mem_nhds hshift_mem)).comp p
                  ((contDiffAt_const.add
                    (contDiffAt_fst.sub contDiffAt_const)).prodMk contDiffAt_snd)
              have hχx_c2 : ContDiffAt ℝ 2 (fun q : Euc N × ℝ ↦ χ_x (q.1 - yₙ)) p :=
                (χ_x.contDiff (n := ⊤)).of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞)) |>.contDiffAt.comp p
                  (contDiffAt_fst.sub contDiffAt_const)
              have hχt_c2 : ContDiffAt ℝ 2 (fun q : Euc N × ℝ ↦ χ_t (q.2 - sₙ)) p :=
                (χ_t.contDiff (n := ⊤)).of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞)) |>.contDiffAt.comp p
                  (contDiffAt_snd.sub contDiffAt_const)
              have hq1_c2 : ContDiffAt ℝ 2 (fun q : Euc N × ℝ ↦ ‖q.1 - yₙ‖ ^ 4) p :=
                (contDiff_quarticNorm.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt.comp p
                  (contDiffAt_fst.sub contDiffAt_const)
              have hq2_c2 : ContDiffAt ℝ 2 (fun q : Euc N × ℝ ↦ (q.2 - sₙ) ^ 2) p :=
                (contDiffAt_snd.sub contDiffAt_const).pow 2
              exact (contDiffAt_const.add
                ((hχx_c2.mul hχt_c2).mul (hφ_c2.sub contDiffAt_const))).sub
                (hq1_c2.add hq2_c2)
            · push Not at hp_near
              have hzero_ev : ηₙ =ᶠ[𝓝 p]
                  fun q : Euc N × ℝ ↦ u (yₙ, sₙ) - (‖q.1 - yₙ‖ ^ 4 + (q.2 - sₙ) ^ 2) := by
                rw [Prod.dist_eq, le_max_iff] at hp_near
                rcases hp_near with hx_far | ht_far
                · have hball_x : ∀ᶠ q : Euc N × ℝ in 𝓝 p, r / 2 ≤ dist (q.1 - yₙ) 0 := by
                    have hcont : ContinuousAt (fun q : Euc N × ℝ ↦ dist (q.1 - yₙ) 0) p := by
                      fun_prop
                    have hgt : r / 2 < dist (p.1 - yₙ) 0 := by
                      rw [dist_zero_right, ← dist_eq_norm]; linarith
                    exact hcont.eventually (Ioi_mem_nhds hgt) |>.mono fun _ h ↦ h.le
                  filter_upwards [hball_x] with q hq
                  simp [ηₙ, χ_x.zero_of_le_dist hq]
                · have hball_t : ∀ᶠ q : Euc N × ℝ in 𝓝 p, r / 2 ≤ dist (q.2 - sₙ) 0 := by
                    have hcont : ContinuousAt (fun q : Euc N × ℝ ↦ dist (q.2 - sₙ) 0) p := by
                      fun_prop
                    have hgt : r / 2 < dist (p.2 - sₙ) 0 := by
                      rw [dist_zero_right, ← dist_eq_norm]; linarith
                    exact hcont.eventually (Ioi_mem_nhds hgt) |>.mono fun _ h ↦ h.le
                  filter_upwards [hball_t] with q hq
                  simp [ηₙ, χ_t.zero_of_le_dist hq]
              have hbase : ContDiffAt ℝ 2
                  (fun q : Euc N × ℝ ↦ u (yₙ, sₙ) - (‖q.1 - yₙ‖ ^ 4 + (q.2 - sₙ) ^ 2)) p :=
                contDiffAt_const.sub
                  (((contDiff_quarticNorm.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt.comp p
                    (contDiffAt_fst.sub contDiffAt_const)).add
                    ((contDiffAt_snd.sub contDiffAt_const).pow 2))
              exact hbase.congr_of_eventuallyEq hzero_ev
          have hηₙ_touch :
              TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) u ηₙ (yₙ, sₙ) := by
            rw [TauCeti.PDE.strictTouchesFromBelowOn_iff]
            have hval : ηₙ (yₙ, sₙ) = u (yₙ, sₙ) := by rw [hηₙ_ev.eq_of_nhds]; simp
            refine ⟨hys_U, hval.symm, ?_⟩
            rw [nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds hys_U)]
            have hball_ev : ∀ᶠ p : Euc N × ℝ in 𝓝 (yₙ, sₙ), dist p (yₙ, sₙ) < r / 4 :=
              Metric.ball_mem_nhds (yₙ, sₙ) (by positivity)
            filter_upwards [hηₙ_ev, hball_ev] with p hp_eq hp_dist hp_ne
            rw [hp_eq]
            rw [← Metric.mem_ball, Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp_dist
            have hp_K₃ : (p.1, zₙ + (p.1 - yₙ), p.2) ∈ K₃ := by
              refine ⟨?_, ?_, ?_⟩
              · rw [Metric.mem_closedBall]
                calc dist p.1 x ≤ dist p.1 yₙ + dist yₙ x := dist_triangle _ _ _
                  _ ≤ r / 4 + r / 4 := add_le_add hp_dist.1.le hy_close.le
                  _ ≤ r := by linarith
              · rw [Metric.mem_closedBall]
                calc dist (zₙ + (p.1 - yₙ)) x
                    = ‖(zₙ - x) + (p.1 - yₙ)‖ := by rw [dist_eq_norm]; congr 1; abel
                  _ ≤ dist zₙ x + dist p.1 yₙ := by
                      simp only [dist_eq_norm]; exact norm_add_le _ _
                  _ ≤ r / 4 + r / 4 := add_le_add hz_close.le hp_dist.1.le
                  _ ≤ r := by linarith
              · rw [Metric.mem_closedBall]
                calc dist p.2 t ≤ dist p.2 sₙ + dist sₙ t := dist_triangle _ _ _
                  _ ≤ r / 4 + r / 4 := add_le_add hp_dist.2.le hs_close.le
                  _ ≤ r := by linarith
            have hle_min : u (yₙ, sₙ) - φ (zₙ, sₙ) + (j / 4) * ‖yₙ - zₙ‖ ^ 4 ≤
                u (p.1, p.2) - φ (zₙ + (p.1 - yₙ), p.2) +
                  (j / 4) * ‖p.1 - (zₙ + (p.1 - yₙ))‖ ^ 4 :=
              hw_min n hp_K₃
            have hsub_eq : p.1 - (zₙ + (p.1 - yₙ)) = yₙ - zₙ := by abel
            rw [hsub_eq] at hle_min
            have hpos_pen : 0 < ‖p.1 - yₙ‖ ^ 4 + (p.2 - sₙ) ^ 2 := by
              by_cases h1 : p.1 = yₙ
              · have h2 : p.2 ≠ sₙ := fun h2 ↦ hp_ne (Prod.ext h1 h2)
                have : 0 < (p.2 - sₙ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h2)
                have : 0 ≤ ‖p.1 - yₙ‖ ^ 4 := by positivity
                linarith
              · have : 0 < ‖p.1 - yₙ‖ ^ 4 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1)) 4
                have : 0 ≤ (p.2 - sₙ) ^ 2 := sq_nonneg _
                linarith
            linarith
          have hηₙ_space_ev : spaceSlice ηₙ sₙ =ᶠ[𝓝 yₙ]
              fun y : Euc N ↦ (u (yₙ, sₙ) - φ (zₙ, sₙ)) +
                spaceSlice φ sₙ (zₙ + (y - yₙ)) - (1 : ℝ) * ‖y - yₙ‖ ^ 4 := by
            have hslice := hηₙ_ev.comp_tendsto
              ((continuous_id.prodMk continuous_const).continuousAt.tendsto (x := yₙ))
            filter_upwards [hslice] with y hy
            dsimp only [Function.comp_apply, id_eq] at hy
            rw [spaceSlice_def, spaceSlice_def, one_mul]; linarith
          have hηₙ_grad_ev : ∇ (spaceSlice ηₙ sₙ) =ᶠ[𝓝 yₙ]
              fun y : Euc N ↦ ∇ (spaceSlice φ sₙ) (zₙ + (y - yₙ)) -
                ∇ (fun w : Euc N ↦ (1 : ℝ) * ‖w - yₙ‖ ^ 4) y := by
            have hnhds_z : ∀ᶠ y in 𝓝 yₙ, (zₙ + (y - yₙ), sₙ) ∈ spaceTimeCylinder Ω T := by
              have hc : ContinuousAt (fun y : Euc N ↦ (zₙ + (y - yₙ), sₙ)) yₙ := by fun_prop
              refine hc.preimage_mem_nhds (hU_open.mem_nhds ?_)
              simpa using hzs_U
            filter_upwards [hηₙ_space_ev.eventuallyEq_nhds, hnhds_z] with y hy hzy
            rw [hy.gradient_eq]
            have hφ_y :
                DifferentiableAt ℝ (fun w : Euc N ↦ spaceSlice φ sₙ (zₙ + (w - yₙ))) y := by
              have h1 : ContDiffAt ℝ 2 (spaceSlice φ sₙ) (zₙ + (y - yₙ)) := by
                rw [spaceSlice_eq]
                exact (hφ.contDiffAt (hU_open.mem_nhds hzy)).comp (zₙ + (y - yₙ))
                  (contDiffAt_id.prodMk contDiffAt_const)
              exact (h1.comp y
                (contDiffAt_const.add (contDiffAt_id.sub contDiffAt_const))).differentiableAt
                (by simp)
            have hq_y : DifferentiableAt ℝ (fun w : Euc N ↦ (1 : ℝ) * ‖w - yₙ‖ ^ 4) y :=
              (((contDiff_const.mul (contDiff_quarticNorm.comp (contDiff_id.sub contDiff_const))
                |>.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt (x := y)).differentiableAt
                (by simp))
            have hsub_eq :
                ∇ (fun y_1 : Euc N ↦ (u (yₙ, sₙ) - φ (zₙ, sₙ)) +
                    spaceSlice φ sₙ (zₙ + (y_1 - yₙ)) - (1 : ℝ) * ‖y_1 - yₙ‖ ^ 4) y =
                ∇ (fun y_1 : Euc N ↦ (u (yₙ, sₙ) - φ (zₙ, sₙ)) +
                    spaceSlice φ sₙ (zₙ + (y_1 - yₙ))) y -
                  ∇ (fun w : Euc N ↦ (1 : ℝ) * ‖w - yₙ‖ ^ 4) y :=
              TauCeti.gradient_sub ((differentiableAt_const _).add hφ_y) hq_y
            have hadd_eq :
                ∇ (fun y_1 : Euc N ↦ (u (yₙ, sₙ) - φ (zₙ, sₙ)) +
                    spaceSlice φ sₙ (zₙ + (y_1 - yₙ))) y =
                ∇ (fun _ : Euc N ↦ u (yₙ, sₙ) - φ (zₙ, sₙ)) y +
                  ∇ (fun w : Euc N ↦ spaceSlice φ sₙ (zₙ + (w - yₙ))) y :=
              TauCeti.gradient_add (differentiableAt_const _) hφ_y
            have hgc : ∇ (fun _ : Euc N ↦ u (yₙ, sₙ) - φ (zₙ, sₙ)) y = 0 :=
              (hasGradientAt_const y (u (yₙ, sₙ) - φ (zₙ, sₙ))).gradient
            rw [hsub_eq, hadd_eq, hgc, zero_add]
            congr 1
            have hφ_diff : DifferentiableAt ℝ (spaceSlice φ sₙ) (zₙ + (y - yₙ)) := by
              rw [spaceSlice_eq]
              exact ((hφ.contDiffAt (hU_open.mem_nhds hzy)).comp (zₙ + (y - yₙ))
                (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
            have htr : HasFDerivAt (fun w : Euc N ↦ zₙ + (w - yₙ))
                (ContinuousLinearMap.id ℝ (Euc N)) y := by
              simpa using (hasFDerivAt_const zₙ y).fun_add ((hasFDerivAt_id y).sub_const yₙ)
            have hcomp : HasFDerivAt (fun w : Euc N ↦ spaceSlice φ sₙ (zₙ + (w - yₙ)))
                (fderiv ℝ (spaceSlice φ sₙ) (zₙ + (y - yₙ))) y := by
              have h := hφ_diff.hasFDerivAt.comp y htr; rwa [ContinuousLinearMap.comp_id] at h
            rw [gradient, hcomp.fderiv, gradient]
          have hηₙ_grad : spaceGrad ηₙ yₙ sₙ = spaceGrad φ zₙ sₙ := by
            rw [spaceGrad_def, hηₙ_grad_ev.eq_of_nhds, spaceGrad_def,
              gradient_const_mul_quarticNorm_sub]
            simp
          have hηₙ_hess : spaceHessian ηₙ yₙ sₙ = spaceHessian φ zₙ sₙ := by
            rw [spaceHessian_def, ← TauCeti.fderiv_gradient, hηₙ_grad_ev.fderiv_eq,
              spaceHessian_def, ← TauCeti.fderiv_gradient]
            have hφ_g_diff : DifferentiableAt ℝ
                (fun y : Euc N ↦ ∇ (spaceSlice φ sₙ) (zₙ + (y - yₙ))) yₙ := by
              have hg1 : ContDiffAt ℝ 1 (∇ (spaceSlice φ sₙ)) zₙ :=
                hφ_slice_c2.gradient_right (by decide)
              have htr : ContDiffAt ℝ 1 (fun y : Euc N ↦ zₙ + (y - yₙ)) yₙ :=
                contDiffAt_const.add (contDiffAt_id.sub contDiffAt_const)
              have hg1' : ContDiffAt ℝ 1 (∇ (spaceSlice φ sₙ)) (zₙ + (yₙ - yₙ)) := by
                simpa using hg1
              exact (hg1'.comp yₙ htr).differentiableAt (by simp)
            have hq_g_diff :
                DifferentiableAt ℝ (∇ (fun w : Euc N ↦ (1 : ℝ) * ‖w - yₙ‖ ^ 4)) yₙ := by
              have hq1 : ContDiff ℝ 1 (∇ (fun w : Euc N ↦ (1 : ℝ) * ‖w - yₙ‖ ^ 4)) :=
                ((contDiff_const.mul (contDiff_quarticNorm.comp
                  (contDiff_id.sub contDiff_const))).gradient_right (by decide))
              exact (hq1.contDiffAt (x := yₙ)).differentiableAt (by simp)
            have hfun_sub :
                (fun y : Euc N ↦ ∇ (spaceSlice φ sₙ) (zₙ + (y - yₙ)) -
                  ∇ (fun w : Euc N ↦ (1 : ℝ) * ‖w - yₙ‖ ^ 4) y) =
                (fun y : Euc N ↦ ∇ (spaceSlice φ sₙ) (zₙ + (y - yₙ))) -
                  (∇ (fun w : Euc N ↦ (1 : ℝ) * ‖w - yₙ‖ ^ 4)) := rfl
            rw [hfun_sub, fderiv_sub hφ_g_diff hq_g_diff, TauCeti.fderiv_gradient,
              hessianOperator_const_mul_quarticNorm_sub_self, sub_zero]
            have htr : HasFDerivAt (fun y : Euc N ↦ zₙ + (y - yₙ))
                (ContinuousLinearMap.id ℝ (Euc N)) yₙ := by
              simpa using (hasFDerivAt_const zₙ yₙ).fun_add ((hasFDerivAt_id yₙ).sub_const yₙ)
            have hc : HasFDerivAt (∇ (spaceSlice φ sₙ))
                (fderiv ℝ (∇ (spaceSlice φ sₙ)) zₙ) (zₙ + (yₙ - yₙ)) := by
              simpa using
                ((hφ_slice_c2.gradient_right (by decide) :
                  ContDiffAt ℝ 1 (∇ (spaceSlice φ sₙ)) zₙ).differentiableAt (by simp)).hasFDerivAt
            have hcomp : HasFDerivAt (fun y : Euc N ↦ ∇ (spaceSlice φ sₙ) (zₙ + (y - yₙ)))
                (fderiv ℝ (∇ (spaceSlice φ sₙ)) zₙ) yₙ := by
              have h := hc.comp yₙ htr
              rwa [ContinuousLinearMap.comp_id] at h
            exact hcomp.fderiv
          have hηₙ_lap : spaceLaplacian ηₙ yₙ sₙ = spaceLaplacian φ zₙ sₙ := by
            rw [spaceLaplacian_eq_sum_stdOrthonormalBasis,
              spaceLaplacian_eq_sum_stdOrthonormalBasis, hηₙ_hess]
          have hηₙ_inf :
              spaceNormalizedInfLaplacian ηₙ yₙ sₙ = spaceNormalizedInfLaplacian φ zₙ sₙ := by
            rw [spaceNormalizedInfLaplacian_def, spaceNormalizedInfLaplacian_def,
              EllipticPDE.normalizedInfinityLaplacian_def,
              EllipticPDE.normalizedInfinityLaplacian_def,
              TauCeti.PDE.infinityLaplacian_def, TauCeti.PDE.infinityLaplacian_def,
              ← spaceGrad_def, ← spaceGrad_def, ← spaceHessian_def, ← spaceHessian_def,
              hηₙ_grad, hηₙ_hess]
          have hηₙ_tderiv : timeDeriv ηₙ yₙ sₙ = timeDeriv φ zₙ sₙ := by
            have hts : timeSlice ηₙ yₙ =ᶠ[𝓝 sₙ]
                fun s : ℝ ↦ (u (yₙ, sₙ) - φ (zₙ, sₙ)) + timeSlice φ zₙ s - (s - sₙ) ^ 2 := by
              have hslice := hηₙ_ev.comp_tendsto
                ((continuous_const.prodMk continuous_id).continuousAt.tendsto (x := sₙ))
              filter_upwards [hslice] with s hs
              dsimp only [Function.comp_apply, id_eq] at hs
              rw [timeSlice_def, timeSlice_def, hs, sub_self, add_zero, norm_zero,
                zero_pow (by decide)]
              ring
            rw [timeDeriv_def, timeDeriv_def, hts.deriv_eq]
            have hφt : DifferentiableAt ℝ (timeSlice φ zₙ) sₙ := by
              rw [timeSlice_eq]
              exact ((hφ.contDiffAt (hU_open.mem_nhds hzs_U)).comp sₙ
                (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
            have hquad : HasDerivAt (fun s : ℝ ↦ (s - sₙ) ^ 2) 0 sₙ := by
              have h := ((hasDerivAt_id sₙ).sub_const sₙ).fun_pow 2
              simpa using h
            have htot : HasDerivAt
                (fun s : ℝ ↦ (u (yₙ, sₙ) - φ (zₙ, sₙ)) + timeSlice φ zₙ s - (s - sₙ) ^ 2)
                (deriv (timeSlice φ zₙ) sₙ) sₙ := by
              have h :=
                ((hasDerivAt_const sₙ (u (yₙ, sₙ) - φ (zₙ, sₙ))).fun_add
                  hφt.hasDerivAt).fun_sub hquad
              simpa using h
            exact htot.deriv
          have hηₙ_grad_ne : spaceGrad ηₙ yₙ sₙ ≠ 0 := by rwa [hηₙ_grad]
          have hrhs_le : parabolicDoublePhaseRHS p q (a (yₙ, sₙ)) (spaceGrad a yₙ sₙ) φ zₙ sₙ ≤
              timeDeriv φ zₙ sₙ := by
            have h := (hred.2 yₙ sₙ hys_U ηₙ hηₙ_c2 hηₙ_touch).1 hηₙ_grad_ne
            rw [parabolicDoublePhaseRHS_def, hηₙ_inf, hηₙ_lap, hηₙ_grad,
              ← parabolicDoublePhaseRHS_def, hηₙ_tderiv] at h
            exact h
          exact Or.inr ⟨hgrad_zₙ_ne, hrhs_le⟩
      exact ⟨w, hw_tendsto, fun n ↦
        ⟨hsub_U (hmem_ball (w n) (hw_mem n)).1, hsub_U (hmem_ball (w n) (hw_mem n)).2⟩, hev_out⟩

private lemma reduced_to_isParabolicSupersolution {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    {T p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {a u : Euc N × ℝ → ℝ}
    (hdeg : p < q ∨ ∀ z ∈ spaceTimeCylinder Ω T, a z = 0)
    (ha_cont : ContinuousOn a (spaceTimeCylinder Ω T))
    (ha_grad_cont : ContinuousOn (fun z ↦ spaceGrad a z.1 z.2) (spaceTimeCylinder Ω T))
    (hred : IsReducedParabolicSupersolution Ω T p q a u) :
    IsParabolicDoublePhaseViscositySupersolution Ω T p q a u := by
  rw [isParabolicDoublePhaseViscositySupersolution_def]
  refine ⟨hred.1, fun x t hxt φ hφ htouch ↦ ?_⟩
  by_cases hgrad : spaceGrad φ x t ≠ 0
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hgrad hn)]
    exact (hred.2 x t hxt φ hφ htouch).1 hgrad
  · push Not at hgrad
    rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hgrad hn)]
    by_cases hN : N = 0
    · subst hN
      have hH0 : spaceHessian φ x t = 0 := Subsingleton.elim _ 0
      rw [hH0, smul_zero, TauCeti.PDE.symmMinEigenvalue_zero,
        spaceLaplacian_eq_zero_of_spaceHessian_eq_zero hH0, zero_add]
      exact (hred.2 x t hxt φ hφ htouch).2 hgrad hH0
    · have hU_open : IsOpen (spaceTimeCylinder Ω T) := by
        rw [spaceTimeCylinder_def]; exact hΩ.prod isOpen_Ioo
      obtain ⟨w, hw_tendsto, hw_U, hev_branch⟩ :=
        reduced_supersolution_approx_seq hΩ hred hxt hφ htouch hgrad hN
      have hev_ineq : ∀ᶠ n : ℕ in atTop,
          TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ (w n).2.1 (w n).2.2) +
            spaceLaplacian φ (w n).2.1 (w n).2.2 ≤
            timeDeriv φ (w n).2.1 (w n).2.2 +
              |a ((w n).1, (w n).2.2)| * ‖spaceGrad φ (w n).2.1 (w n).2.2‖ ^ (q - p) *
                (|q - 2| * ‖spaceHessian φ (w n).2.1 (w n).2.2‖ +
                  |spaceLaplacian φ (w n).2.1 (w n).2.2|) +
              ‖spaceGrad φ (w n).2.1 (w n).2.2‖ ^ (q - p) *
                ‖spaceGrad a (w n).1 (w n).2.2‖ * ‖spaceGrad φ (w n).2.1 (w n).2.2‖ := by
        filter_upwards [hev_branch] with n hbranch
        set yₙ : Euc N := (w n).1
        set zₙ : Euc N := (w n).2.1
        set sₙ : ℝ := (w n).2.2
        have herr_nonneg :
            0 ≤ |a (yₙ, sₙ)| * ‖spaceGrad φ zₙ sₙ‖ ^ (q - p) *
                  (|q - 2| * ‖spaceHessian φ zₙ sₙ‖ + |spaceLaplacian φ zₙ sₙ|) +
                ‖spaceGrad φ zₙ sₙ‖ ^ (q - p) *
                  ‖spaceGrad a yₙ sₙ‖ * ‖spaceGrad φ zₙ sₙ‖ := by
          have : 0 ≤ ‖spaceGrad φ zₙ sₙ‖ ^ (q - p) := Real.rpow_nonneg (norm_nonneg _) _
          positivity
        rcases hbranch with ⟨hhess_zₙ_nonpos, htd_nonneg⟩ | ⟨hgrad_zₙ_ne, hrhs_le⟩
        · linarith [symmMinEigenvalue_add_spaceLaplacian_le_of_nonpos hp hhess_zₙ_nonpos]
        · have heig_le :=
            symmMinEigenvalue_add_spaceLaplacian_le_of_grad_ne_zero (p := p) hgrad_zₙ_ne
          have hinf_bound : |spaceNormalizedInfLaplacian φ zₙ sₙ| ≤ ‖spaceHessian φ zₙ sₙ‖ := by
            have hgnorm : ‖spaceGrad φ zₙ sₙ‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad_zₙ_ne
            set e : Euc N := ‖spaceGrad φ zₙ sₙ‖⁻¹ • spaceGrad φ zₙ sₙ
            have he : ‖e‖ = 1 := by
              rw [norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hgnorm]
            have hinf_eq : spaceNormalizedInfLaplacian φ zₙ sₙ = ⟪spaceHessian φ zₙ sₙ e, e⟫_ℝ := by
              rw [spaceNormalizedInfLaplacian_def, EllipticPDE.normalizedInfinityLaplacian_def,
                TauCeti.PDE.infinityLaplacian_def, div_eq_inv_mul, ← spaceGrad_def,
                ← spaceHessian_def]
              simp only [e, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
              field_simp [hgnorm]
            rw [hinf_eq]
            calc |⟪spaceHessian φ zₙ sₙ e, e⟫_ℝ|
                ≤ ‖spaceHessian φ zₙ sₙ e‖ * ‖e‖ := abs_real_inner_le_norm _ _
              _ ≤ (‖spaceHessian φ zₙ sₙ‖ * ‖e‖) * ‖e‖ :=
                  mul_le_mul_of_nonneg_right ((spaceHessian φ zₙ sₙ).le_opNorm e) (norm_nonneg e)
              _ = ‖spaceHessian φ zₙ sₙ‖ := by rw [he]; ring
          have hq_term_bound :
              -(|a (yₙ, sₙ)| * ‖spaceGrad φ zₙ sₙ‖ ^ (q - p) *
                (|q - 2| * ‖spaceHessian φ zₙ sₙ‖ + |spaceLaplacian φ zₙ sₙ|)) ≤
              a (yₙ, sₙ) * ‖spaceGrad φ zₙ sₙ‖ ^ (q - p) *
                ((q - 2) * spaceNormalizedInfLaplacian φ zₙ sₙ + spaceLaplacian φ zₙ sₙ) := by
            have hrpow : 0 ≤ ‖spaceGrad φ zₙ sₙ‖ ^ (q - p) :=
              Real.rpow_nonneg (norm_nonneg _) _
            have hinner_abs :
                |(q - 2) * spaceNormalizedInfLaplacian φ zₙ sₙ + spaceLaplacian φ zₙ sₙ| ≤
                  |q - 2| * ‖spaceHessian φ zₙ sₙ‖ + |spaceLaplacian φ zₙ sₙ| := by
              calc |(q - 2) * spaceNormalizedInfLaplacian φ zₙ sₙ + spaceLaplacian φ zₙ sₙ|
                  ≤ |(q - 2) * spaceNormalizedInfLaplacian φ zₙ sₙ| +
                      |spaceLaplacian φ zₙ sₙ| :=
                    abs_add_le _ _
                _ = |q - 2| * |spaceNormalizedInfLaplacian φ zₙ sₙ| +
                      |spaceLaplacian φ zₙ sₙ| := by
                    rw [abs_mul]
                _ ≤ |q - 2| * ‖spaceHessian φ zₙ sₙ‖ + |spaceLaplacian φ zₙ sₙ| := by gcongr
            have hprod_abs :
                |a (yₙ, sₙ) * ‖spaceGrad φ zₙ sₙ‖ ^ (q - p) *
                  ((q - 2) * spaceNormalizedInfLaplacian φ zₙ sₙ + spaceLaplacian φ zₙ sₙ)| ≤
                |a (yₙ, sₙ)| * ‖spaceGrad φ zₙ sₙ‖ ^ (q - p) *
                  (|q - 2| * ‖spaceHessian φ zₙ sₙ‖ + |spaceLaplacian φ zₙ sₙ|) := by
              rw [abs_mul, abs_mul, abs_of_nonneg hrpow]
              exact mul_le_mul_of_nonneg_left hinner_abs (by positivity)
            exact neg_le_of_abs_le hprod_abs
          have hda_term_bound :
              -(‖spaceGrad φ zₙ sₙ‖ ^ (q - p) *
                ‖spaceGrad a yₙ sₙ‖ * ‖spaceGrad φ zₙ sₙ‖) ≤
              ‖spaceGrad φ zₙ sₙ‖ ^ (q - p) * ⟪spaceGrad a yₙ sₙ, spaceGrad φ zₙ sₙ⟫_ℝ := by
            have hrpow : 0 ≤ ‖spaceGrad φ zₙ sₙ‖ ^ (q - p) :=
              Real.rpow_nonneg (norm_nonneg _) _
            have hprod_abs :
                |‖spaceGrad φ zₙ sₙ‖ ^ (q - p) * ⟪spaceGrad a yₙ sₙ, spaceGrad φ zₙ sₙ⟫_ℝ| ≤
                ‖spaceGrad φ zₙ sₙ‖ ^ (q - p) * ‖spaceGrad a yₙ sₙ‖ * ‖spaceGrad φ zₙ sₙ‖ := by
              rw [abs_mul, abs_of_nonneg hrpow, mul_assoc]
              exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hrpow
            exact neg_le_of_abs_le hprod_abs
          rw [parabolicDoublePhaseRHS_def] at hrhs_le
          linarith
      -- Pass to the limit n → ∞ in the unified inequality.
      have hφ_c1 : ContDiffOn ℝ 1 φ (spaceTimeCylinder Ω T) := hφ.of_le (by decide)
      have hy_lim : Tendsto (fun n ↦ ((w n).1, (w n).2.2)) atTop (𝓝 (x, t)) :=
        ((continuous_fst.prodMk continuous_snd.snd).continuousAt.tendsto).comp hw_tendsto
      have hz_lim : Tendsto (fun n ↦ ((w n).2.1, (w n).2.2)) atTop (𝓝 (x, t)) :=
        ((continuous_snd.fst.prodMk continuous_snd.snd).continuousAt.tendsto).comp hw_tendsto
      have hy_lim_U :
          Tendsto (fun n ↦ ((w n).1, (w n).2.2)) atTop (𝓝[spaceTimeCylinder Ω T] (x, t)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hy_lim, Filter.Eventually.of_forall fun n ↦ (hw_U n).1⟩
      have hz_lim_U :
          Tendsto (fun n ↦ ((w n).2.1, (w n).2.2)) atTop (𝓝[spaceTimeCylinder Ω T] (x, t)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hz_lim, Filter.Eventually.of_forall fun n ↦ (hw_U n).2⟩
      have hH_lim : Tendsto (fun n ↦ spaceHessian φ (w n).2.1 (w n).2.2) atTop
          (𝓝 (spaceHessian φ x t)) :=
        ((continuousOn_spaceHessian hU_open hφ).continuousWithinAt hxt).tendsto.comp hz_lim_U
      have heig_lim : Tendsto
          (fun n ↦ TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ (w n).2.1 (w n).2.2))
          atTop
          (𝓝 (TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ x t))) :=
        (TauCeti.PDE.continuous_symmMinEigenvalue.tendsto _).comp
          ((tendsto_const_nhds (x := p - 2)).smul hH_lim)
      have hlap_lim : Tendsto (fun n ↦ spaceLaplacian φ (w n).2.1 (w n).2.2) atTop
          (𝓝 (spaceLaplacian φ x t)) :=
        ((continuousOn_spaceLaplacian hU_open hφ).continuousWithinAt hxt).tendsto.comp hz_lim_U
      have htd_lim : Tendsto (fun n ↦ timeDeriv φ (w n).2.1 (w n).2.2) atTop
          (𝓝 (timeDeriv φ x t)) :=
        ((continuousOn_timeDeriv hU_open hφ_c1).continuousWithinAt hxt).tendsto.comp hz_lim_U
      have hgrad_lim : Tendsto (fun n ↦ ‖spaceGrad φ (w n).2.1 (w n).2.2‖) atTop (𝓝 0) := by
        have hg :=
          ((continuousOn_spaceGrad hU_open hφ_c1).continuousWithinAt hxt).tendsto.comp hz_lim_U
        simpa [hgrad] using hg.norm
      have ha_lim : Tendsto (fun n ↦ |a ((w n).1, (w n).2.2)|) atTop (𝓝 |a (x, t)|) :=
        ((ha_cont.continuousWithinAt hxt).tendsto.comp hy_lim_U).abs
      have hda_lim : Tendsto (fun n ↦ ‖spaceGrad a (w n).1 (w n).2.2‖) atTop
          (𝓝 ‖spaceGrad a x t‖) :=
        ((ha_grad_cont.continuousWithinAt hxt).tendsto.comp hy_lim_U).norm
      have herr_lim : Tendsto
          (fun n ↦
            |a ((w n).1, (w n).2.2)| * ‖spaceGrad φ (w n).2.1 (w n).2.2‖ ^ (q - p) *
              (|q - 2| * ‖spaceHessian φ (w n).2.1 (w n).2.2‖ +
                |spaceLaplacian φ (w n).2.1 (w n).2.2|) +
            ‖spaceGrad φ (w n).2.1 (w n).2.2‖ ^ (q - p) *
              ‖spaceGrad a (w n).1 (w n).2.2‖ * ‖spaceGrad φ (w n).2.1 (w n).2.2‖)
          atTop (𝓝 0) := by
        have hbox_lim := ((tendsto_const_nhds (x := |q - 2|)).mul hH_lim.norm).add hlap_lim.abs
        rcases hdeg with hpq_lt | ha_zero
        · have hqp_pos : 0 < q - p := sub_pos.mpr hpq_lt
          have hrpow_lim : Tendsto (fun n ↦ ‖spaceGrad φ (w n).2.1 (w n).2.2‖ ^ (q - p)) atTop
              (𝓝 0) := by
            have hc : ContinuousAt (fun r : ℝ ↦ r ^ (q - p)) 0 :=
              Real.continuousAt_rpow_const 0 (q - p) (Or.inr hqp_pos.le)
            have hcomp : Tendsto ((fun r : ℝ ↦ r ^ (q - p)) ∘
                fun n ↦ ‖spaceGrad φ (w n).2.1 (w n).2.2‖) atTop (𝓝 (0 ^ (q - p))) :=
              hc.tendsto.comp hgrad_lim
            simpa [Function.comp_def, Real.zero_rpow hqp_pos.ne'] using hcomp
          have ht1 := (ha_lim.mul hrpow_lim).mul hbox_lim
          have ht2 := (hrpow_lim.mul hda_lim).mul hgrad_lim
          simpa using ht1.add ht2
        · have ht1 : Tendsto
              (fun n ↦ |a ((w n).1, (w n).2.2)| * ‖spaceGrad φ (w n).2.1 (w n).2.2‖ ^ (q - p) *
                (|q - 2| * ‖spaceHessian φ (w n).2.1 (w n).2.2‖ +
                  |spaceLaplacian φ (w n).2.1 (w n).2.2|)) atTop (𝓝 0) :=
            tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ by
              simp [ha_zero _ (hw_U n).1])
          have hqp1_pos : 0 < q - p + 1 := by linarith
          have hrpow1_lim : Tendsto (fun n ↦ ‖spaceGrad φ (w n).2.1 (w n).2.2‖ ^ (q - p + 1))
              atTop (𝓝 0) := by
            have hc : ContinuousAt (fun r : ℝ ↦ r ^ (q - p + 1)) 0 :=
              Real.continuousAt_rpow_const 0 (q - p + 1) (Or.inr hqp1_pos.le)
            have hcomp : Tendsto ((fun r : ℝ ↦ r ^ (q - p + 1)) ∘
                fun n ↦ ‖spaceGrad φ (w n).2.1 (w n).2.2‖) atTop (𝓝 (0 ^ (q - p + 1))) :=
              hc.tendsto.comp hgrad_lim
            simpa [Function.comp_def, Real.zero_rpow hqp1_pos.ne'] using hcomp
          have ht2 : Tendsto
              (fun n ↦ ‖spaceGrad φ (w n).2.1 (w n).2.2‖ ^ (q - p) *
                ‖spaceGrad a (w n).1 (w n).2.2‖ * ‖spaceGrad φ (w n).2.1 (w n).2.2‖) atTop
              (𝓝 0) := by
            have heq :
                (fun n ↦ ‖spaceGrad φ (w n).2.1 (w n).2.2‖ ^ (q - p) *
                  ‖spaceGrad a (w n).1 (w n).2.2‖ * ‖spaceGrad φ (w n).2.1 (w n).2.2‖) =
                (fun n ↦ ‖spaceGrad φ (w n).2.1 (w n).2.2‖ ^ (q - p + 1) *
                  ‖spaceGrad a (w n).1 (w n).2.2‖) := by
              ext n; rw [Real.rpow_add_one' (norm_nonneg _) hqp1_pos.ne']; ring
            rw [heq]; simpa using hrpow1_lim.mul hda_lim
          simpa using ht1.add ht2
      have h_rhs_lim : Tendsto
          (fun n ↦ timeDeriv φ (w n).2.1 (w n).2.2 +
            (|a ((w n).1, (w n).2.2)| * ‖spaceGrad φ (w n).2.1 (w n).2.2‖ ^ (q - p) *
              (|q - 2| * ‖spaceHessian φ (w n).2.1 (w n).2.2‖ +
                |spaceLaplacian φ (w n).2.1 (w n).2.2|) +
            ‖spaceGrad φ (w n).2.1 (w n).2.2‖ ^ (q - p) *
              ‖spaceGrad a (w n).1 (w n).2.2‖ * ‖spaceGrad φ (w n).2.1 (w n).2.2‖))
          atTop (𝓝 (timeDeriv φ x t)) := by
        simpa using htd_lim.add herr_lim
      exact le_of_tendsto_of_tendsto (heig_lim.add hlap_lim) h_rhs_lim
        (hev_ineq.mono fun n hn ↦ by linarith)

private lemma isParabolicSupersolution_iff_reduced {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    {T p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {a u : Euc N × ℝ → ℝ}
    (hdeg : p < q ∨ ∀ z ∈ spaceTimeCylinder Ω T, a z = 0)
    (ha_cont : ContinuousOn a (spaceTimeCylinder Ω T))
    (ha_grad_cont : ContinuousOn (fun z ↦ spaceGrad a z.1 z.2) (spaceTimeCylinder Ω T)) :
    IsParabolicDoublePhaseViscositySupersolution Ω T p q a u ↔
      IsReducedParabolicSupersolution Ω T p q a u :=
  ⟨isParabolicSupersolution_to_reduced,
    reduced_to_isParabolicSupersolution hΩ hp hpq hdeg ha_cont ha_grad_cont⟩

private def IsReducedParabolicSubsolution (Ω : Set (Euc N)) (T p q : ℝ)
    (a : Euc N × ℝ → ℝ) (u : Euc N × ℝ → ℝ) : Prop :=
  ContinuousOn u (spaceTimeCylinder Ω T) ∧
    ∀ x t, (x, t) ∈ spaceTimeCylinder Ω T →
      ∀ φ : Euc N × ℝ → ℝ,
        ContDiffOn ℝ 2 φ (spaceTimeCylinder Ω T) →
        TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u φ (x, t) →
        (spaceGrad φ x t ≠ 0 →
          timeDeriv φ x t ≤ parabolicDoublePhaseRHS p q (a (x, t)) (spaceGrad a x t) φ x t) ∧
        (spaceGrad φ x t = 0 → spaceHessian φ x t = 0 → timeDeriv φ x t ≤ 0)

private lemma isParabolicSubsolution_iff_neg_supersolution {Ω : Set (Euc N)} {T p q : ℝ}
    {a u : Euc N × ℝ → ℝ} :
    IsParabolicDoublePhaseViscositySubsolution Ω T p q a u ↔
      IsParabolicDoublePhaseViscositySupersolution Ω T p q a (-u) := by
  rw [isParabolicDoublePhaseViscositySubsolution_def,
    isParabolicDoublePhaseViscositySupersolution_def]
  refine and_congr ⟨fun h ↦ h.neg, fun h ↦ by simpa using h.neg⟩ ?_
  refine ⟨fun hsub x t hxt φ hφ htouch ↦ ?_, fun hsup x t hxt φ hφ htouch ↦ ?_⟩
  · have htouch' : TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u (-φ) (x, t) := by
      simpa using TauCeti.PDE.strictTouchesFromBelowOn_iff_neg.mp htouch
    have hbr := hsub x t hxt (-φ) hφ.neg htouch'
    by_cases hg : spaceGrad φ x t ≠ 0
    · have hg' : spaceGrad (-φ) x t ≠ 0 := by rw [spaceGrad_neg]; exact neg_ne_zero.mpr hg
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hg' hn)] at hbr
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hg hn)]
      rw [parabolicDoublePhaseRHS_neg, timeDeriv_neg] at hbr; linarith
    · push Not at hg
      have hg' : spaceGrad (-φ) x t = 0 := by rw [spaceGrad_neg, hg, neg_zero]
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hg' hn)] at hbr
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hg hn)]
      rw [spaceHessian_neg, smul_neg, spaceLaplacian_neg, timeDeriv_neg] at hbr
      rw [← neg_neg ((p - 2) • spaceHessian φ x t), TauCeti.PDE.symmMinEigenvalue_neg]
      linarith
  · have htouch' :
        TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) (-u) (-φ) (x, t) :=
      TauCeti.PDE.strictTouchesFromBelowOn_iff_neg.mpr (by simpa using htouch)
    have hbr := hsup x t hxt (-φ) hφ.neg htouch'
    by_cases hg : spaceGrad φ x t ≠ 0
    · have hg' : spaceGrad (-φ) x t ≠ 0 := by rw [spaceGrad_neg]; exact neg_ne_zero.mpr hg
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hg' hn)] at hbr
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hg hn)]
      rw [parabolicDoublePhaseRHS_neg, timeDeriv_neg] at hbr; linarith
    · push Not at hg
      have hg' : spaceGrad (-φ) x t = 0 := by rw [spaceGrad_neg, hg, neg_zero]
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hg' hn)] at hbr
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hg hn)]
      rw [spaceHessian_neg, smul_neg, TauCeti.PDE.symmMinEigenvalue_neg, spaceLaplacian_neg,
        timeDeriv_neg] at hbr
      linarith

private lemma isReducedParabolicSubsolution_iff_neg_reducedSupersolution {Ω : Set (Euc N)}
    {T p q : ℝ} {a u : Euc N × ℝ → ℝ} :
    IsReducedParabolicSubsolution Ω T p q a u ↔
      IsReducedParabolicSupersolution Ω T p q a (-u) := by
  refine and_congr ⟨fun h ↦ h.neg, fun h ↦ by simpa using h.neg⟩ ?_
  refine ⟨fun hsub x t hxt φ hφ htouch ↦ ?_, fun hsup x t hxt φ hφ htouch ↦ ?_⟩
  · have htouch' : TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u (-φ) (x, t) := by
      simpa using TauCeti.PDE.strictTouchesFromBelowOn_iff_neg.mp htouch
    have hbr := hsub x t hxt (-φ) hφ.neg htouch'
    refine ⟨fun hg ↦ ?_, fun hg0 hh0 ↦ ?_⟩
    · have hg' : spaceGrad (-φ) x t ≠ 0 := by rw [spaceGrad_neg]; exact neg_ne_zero.mpr hg
      have h1 := hbr.1 hg'; rw [parabolicDoublePhaseRHS_neg, timeDeriv_neg] at h1; linarith
    · have hg' : spaceGrad (-φ) x t = 0 := by rw [spaceGrad_neg, hg0, neg_zero]
      have hh' : spaceHessian (-φ) x t = 0 := by rw [spaceHessian_neg, hh0, neg_zero]
      have h2 := hbr.2 hg' hh'; rw [timeDeriv_neg] at h2; linarith
  · have htouch' :
        TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) (-u) (-φ) (x, t) :=
      TauCeti.PDE.strictTouchesFromBelowOn_iff_neg.mpr (by simpa using htouch)
    have hbr := hsup x t hxt (-φ) hφ.neg htouch'
    refine ⟨fun hg ↦ ?_, fun hg0 hh0 ↦ ?_⟩
    · have hg' : spaceGrad (-φ) x t ≠ 0 := by rw [spaceGrad_neg]; exact neg_ne_zero.mpr hg
      have h1 := hbr.1 hg'; rw [parabolicDoublePhaseRHS_neg, timeDeriv_neg] at h1; linarith
    · have hg' : spaceGrad (-φ) x t = 0 := by rw [spaceGrad_neg, hg0, neg_zero]
      have hh' : spaceHessian (-φ) x t = 0 := by rw [spaceHessian_neg, hh0, neg_zero]
      have h2 := hbr.2 hg' hh'; rw [timeDeriv_neg] at h2; linarith

/-- Sharp reduced test-function characterization of viscosity solutions to the normalized
parabolic double phase equation for $1 < p \le q$ whenever either $p < q$ or $a = 0$ on
$\Omega_T$, assuming continuity of $a$ and $\nabla_x a$ on $\Omega_T$. -/
theorem isParabolicDoublePhaseViscositySolution_iff_reduced_of_pq_or_zero
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {T p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (ha_cont : ContinuousOn a (spaceTimeCylinder Ω T))
    (ha_grad_cont : ContinuousOn (fun z ↦ spaceGrad a z.1 z.2) (spaceTimeCylinder Ω T))
    (hdeg : p < q ∨ ∀ z ∈ spaceTimeCylinder Ω T, a z = 0)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    IsParabolicDoublePhaseViscositySolution Ω T p q a u ↔
      IsReducedParabolicDoublePhaseViscositySolution Ω T p q a u := by
  rw [isParabolicDoublePhaseViscositySolution_def,
    isReducedParabolicDoublePhaseViscositySolution_def]
  have hsup := isParabolicSupersolution_iff_reduced (u := u) hΩ hp hpq hdeg ha_cont ha_grad_cont
  have hsub_neg :=
    isParabolicSupersolution_iff_reduced (u := -u) hΩ hp hpq hdeg ha_cont ha_grad_cont
  have hsub : IsParabolicDoublePhaseViscositySubsolution Ω T p q a u ↔
      IsReducedParabolicSubsolution Ω T p q a u :=
    isParabolicSubsolution_iff_neg_supersolution.trans
      (hsub_neg.trans isReducedParabolicSubsolution_iff_neg_reducedSupersolution.symm)
  exact ⟨fun ⟨hs1, hs2⟩ ↦ ⟨(hsup.mp hs1).1, (hsup.mp hs1).2, (hsub.mp hs2).2⟩,
    fun ⟨hc, hr1, hr2⟩ ↦ ⟨hsup.mpr ⟨hc, hr1⟩, hsub.mpr ⟨hc, hr2⟩⟩⟩

/-- Reduced test-function characterization of viscosity solutions to the normalized parabolic
double phase equation for $1 < p < q$, assuming continuity of $a$ and $\nabla_x a$ on
$\Omega_T$. -/
theorem isParabolicDoublePhaseViscositySolution_iff_reduced
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {T p q : ℝ} (hp : 1 < p) (hpq : p < q)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (ha_cont : ContinuousOn a (spaceTimeCylinder Ω T))
    (ha_grad_cont : ContinuousOn (fun z ↦ spaceGrad a z.1 z.2) (spaceTimeCylinder Ω T))
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    IsParabolicDoublePhaseViscositySolution Ω T p q a u ↔
      IsReducedParabolicDoublePhaseViscositySolution Ω T p q a u :=
  isParabolicDoublePhaseViscositySolution_iff_reduced_of_pq_or_zero
    hΩ hp hpq.le ha_cont ha_grad_cont (Or.inl hpq) u

/-- Reduced test-function characterization of viscosity solutions to the normalized parabolic
$p$-Laplace equation ($a \equiv 0$) for $1 < p \le q$. -/
theorem isParabolicDoublePhaseViscositySolution_iff_reduced_zero
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {T p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    IsParabolicDoublePhaseViscositySolution Ω T p q (fun _ ↦ 0) u ↔
      IsReducedParabolicDoublePhaseViscositySolution Ω T p q (fun _ ↦ 0) u := by
  have hgrad0 : (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      spaceGrad (fun _ : EuclideanSpace ℝ (Fin N) × ℝ ↦ (0 : ℝ)) z.1 z.2) = fun _ ↦ 0 := by
    funext z
    rw [spaceGrad_def, spaceSlice_eq]
    simp [gradient]
  refine isParabolicDoublePhaseViscositySolution_iff_reduced_of_pq_or_zero
    hΩ hp hpq continuousOn_const ?_ (Or.inr fun _ _ ↦ rfl) u
  rw [hgrad0]
  exact continuousOn_const

private lemma isRepairedParabolicSupersolution_to_reduced {Ω : Set (Euc N)} {T p q : ℝ}
    {a u : Euc N × ℝ → ℝ}
    (hsup : IsRepairedParabolicDoublePhaseViscositySupersolution Ω T p q a u) :
    IsReducedParabolicSupersolution Ω T p q a u := by
  rw [isRepairedParabolicDoublePhaseViscositySupersolution_def] at hsup
  refine ⟨hsup.1, fun x t hxt φ hφ htouch ↦ ?_⟩
  have hbr := hsup.2 x t hxt φ hφ htouch
  refine ⟨fun hgrad ↦ ?_, fun hgrad0 hhess0 ↦ ?_⟩
  · rwa [ite_eq_left_iff.mpr (fun hn ↦ absurd hgrad hn)] at hbr
  · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hgrad0 hn), hhess0, smul_zero,
      TauCeti.PDE.symmMinEigenvalue_zero,
      spaceLaplacian_eq_zero_of_spaceHessian_eq_zero hhess0, add_zero, mul_zero] at hbr
    exact hbr

private lemma reduced_to_isRepairedParabolicSupersolution {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    {T p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {a u : Euc N × ℝ → ℝ}
    (ha_nonneg : ∀ z ∈ spaceTimeCylinder Ω T, 0 ≤ a z)
    (ha_cont : ContinuousOn a (spaceTimeCylinder Ω T))
    (ha_grad_cont : ContinuousOn (fun z ↦ spaceGrad a z.1 z.2) (spaceTimeCylinder Ω T))
    (hred : IsReducedParabolicSupersolution Ω T p q a u) :
    IsRepairedParabolicDoublePhaseViscositySupersolution Ω T p q a u := by
  by_cases hpq_eq : p = q
  · subst hpq_eq
    rw [isRepairedParabolicDoublePhaseViscositySupersolution_def]
    refine ⟨hred.1, fun x t hxt φ hφ htouch ↦ ?_⟩
    by_cases hgrad : spaceGrad φ x t ≠ 0
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hgrad hn)]
      exact (hred.2 x t hxt φ hφ htouch).1 hgrad
    · push Not at hgrad
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hgrad hn)]
      simp only [↓reduceIte]
      by_cases hN : N = 0
      · subst hN
        have hH0 : spaceHessian φ x t = 0 := Subsingleton.elim _ 0
        rw [hH0, smul_zero, TauCeti.PDE.symmMinEigenvalue_zero,
          spaceLaplacian_eq_zero_of_spaceHessian_eq_zero hH0, add_zero, mul_zero]
        exact (hred.2 x t hxt φ hφ htouch).2 hgrad hH0
      · have hU_open : IsOpen (spaceTimeCylinder Ω T) := by
          rw [spaceTimeCylinder_def]; exact hΩ.prod isOpen_Ioo
        obtain ⟨w, hw_tendsto, hw_U, hev_branch⟩ :=
          reduced_supersolution_approx_seq hΩ hred hxt hφ htouch hgrad hN
        have hev_ineq : ∀ᶠ n : ℕ in atTop,
            (1 + a ((w n).1, (w n).2.2)) *
              (TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ (w n).2.1 (w n).2.2) +
                spaceLaplacian φ (w n).2.1 (w n).2.2) ≤
              timeDeriv φ (w n).2.1 (w n).2.2 +
                ‖spaceGrad a (w n).1 (w n).2.2‖ * ‖spaceGrad φ (w n).2.1 (w n).2.2‖ := by
          filter_upwards [hev_branch] with n hbranch
          set yₙ : Euc N := (w n).1
          set zₙ : Euc N := (w n).2.1
          set sₙ : ℝ := (w n).2.2
          have hc_nonneg : 0 ≤ 1 + a (yₙ, sₙ) := by linarith [ha_nonneg (yₙ, sₙ) (hw_U n).1]
          rcases hbranch with ⟨hhess_zₙ_nonpos, htd_nonneg⟩ | ⟨hgrad_zₙ_ne, hrhs_le⟩
          · have hmul0 := mul_nonpos_of_nonneg_of_nonpos hc_nonneg
              (symmMinEigenvalue_add_spaceLaplacian_le_of_nonpos hp hhess_zₙ_nonpos)
            have hnn : 0 ≤ ‖spaceGrad a yₙ sₙ‖ * ‖spaceGrad φ zₙ sₙ‖ := by positivity
            linarith
          · have heig_le := mul_le_mul_of_nonneg_left
              (symmMinEigenvalue_add_spaceLaplacian_le_of_grad_ne_zero (p := p) hgrad_zₙ_ne)
              hc_nonneg
            rw [parabolicDoublePhaseRHS_def] at hrhs_le
            simp only [sub_self, Real.rpow_zero, one_mul] at hrhs_le
            have hda_bound : -(‖spaceGrad a yₙ sₙ‖ * ‖spaceGrad φ zₙ sₙ‖) ≤
                ⟪spaceGrad a yₙ sₙ, spaceGrad φ zₙ sₙ⟫_ℝ :=
              neg_le_of_abs_le (abs_real_inner_le_norm _ _)
            linarith
        have hφ_c1 : ContDiffOn ℝ 1 φ (spaceTimeCylinder Ω T) := hφ.of_le (by decide)
        have hy_lim : Tendsto (fun n ↦ ((w n).1, (w n).2.2)) atTop (𝓝 (x, t)) :=
          ((continuous_fst.prodMk continuous_snd.snd).continuousAt.tendsto).comp hw_tendsto
        have hz_lim : Tendsto (fun n ↦ ((w n).2.1, (w n).2.2)) atTop (𝓝 (x, t)) :=
          ((continuous_snd.fst.prodMk continuous_snd.snd).continuousAt.tendsto).comp hw_tendsto
        have hy_lim_U :
            Tendsto (fun n ↦ ((w n).1, (w n).2.2)) atTop (𝓝[spaceTimeCylinder Ω T] (x, t)) :=
          tendsto_nhdsWithin_iff.mpr ⟨hy_lim, Filter.Eventually.of_forall fun n ↦ (hw_U n).1⟩
        have hz_lim_U :
            Tendsto (fun n ↦ ((w n).2.1, (w n).2.2)) atTop (𝓝[spaceTimeCylinder Ω T] (x, t)) :=
          tendsto_nhdsWithin_iff.mpr ⟨hz_lim, Filter.Eventually.of_forall fun n ↦ (hw_U n).2⟩
        have ha_lim : Tendsto (fun n ↦ a ((w n).1, (w n).2.2)) atTop (𝓝 (a (x, t))) :=
          (ha_cont.continuousWithinAt hxt).tendsto.comp hy_lim_U
        have hH_lim : Tendsto (fun n ↦ spaceHessian φ (w n).2.1 (w n).2.2) atTop
            (𝓝 (spaceHessian φ x t)) :=
          ((continuousOn_spaceHessian hU_open hφ).continuousWithinAt hxt).tendsto.comp hz_lim_U
        have heig_lim : Tendsto
            (fun n ↦ TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ (w n).2.1 (w n).2.2))
            atTop
            (𝓝 (TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ x t))) :=
          (TauCeti.PDE.continuous_symmMinEigenvalue.tendsto _).comp
            ((tendsto_const_nhds (x := p - 2)).smul hH_lim)
        have hlap_lim : Tendsto (fun n ↦ spaceLaplacian φ (w n).2.1 (w n).2.2) atTop
            (𝓝 (spaceLaplacian φ x t)) :=
          ((continuousOn_spaceLaplacian hU_open hφ).continuousWithinAt hxt).tendsto.comp hz_lim_U
        have htd_lim : Tendsto (fun n ↦ timeDeriv φ (w n).2.1 (w n).2.2) atTop
            (𝓝 (timeDeriv φ x t)) :=
          ((continuousOn_timeDeriv hU_open hφ_c1).continuousWithinAt hxt).tendsto.comp hz_lim_U
        have hgrad_lim : Tendsto (fun n ↦ ‖spaceGrad φ (w n).2.1 (w n).2.2‖) atTop (𝓝 0) := by
          have hg :=
            ((continuousOn_spaceGrad hU_open hφ_c1).continuousWithinAt hxt).tendsto.comp hz_lim_U
          simpa [hgrad] using hg.norm
        have hda_lim : Tendsto (fun n ↦ ‖spaceGrad a (w n).1 (w n).2.2‖) atTop
            (𝓝 ‖spaceGrad a x t‖) :=
          ((ha_grad_cont.continuousWithinAt hxt).tendsto.comp hy_lim_U).norm
        have h_lhs_lim : Tendsto
            (fun n ↦ (1 + a ((w n).1, (w n).2.2)) *
              (TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ (w n).2.1 (w n).2.2) +
                spaceLaplacian φ (w n).2.1 (w n).2.2))
            atTop
            (𝓝 ((1 + a (x, t)) *
              (TauCeti.PDE.symmMinEigenvalue ((p - 2) • spaceHessian φ x t) +
                spaceLaplacian φ x t))) :=
          (tendsto_const_nhds.add ha_lim).mul (heig_lim.add hlap_lim)
        have h_rhs_lim : Tendsto
            (fun n ↦ timeDeriv φ (w n).2.1 (w n).2.2 +
              ‖spaceGrad a (w n).1 (w n).2.2‖ * ‖spaceGrad φ (w n).2.1 (w n).2.2‖)
            atTop (𝓝 (timeDeriv φ x t)) := by
          simpa using htd_lim.add (hda_lim.mul hgrad_lim)
        exact le_of_tendsto_of_tendsto h_lhs_lim h_rhs_lim hev_ineq
  · have hsub := reduced_to_isParabolicSupersolution hΩ hp hpq
      (Or.inl (lt_of_le_of_ne hpq hpq_eq)) ha_cont ha_grad_cont hred
    rw [isParabolicDoublePhaseViscositySupersolution_def] at hsub
    rw [isRepairedParabolicDoublePhaseViscositySupersolution_def]
    refine ⟨hsub.1, fun x t hxt φ hφ htouch ↦ ?_⟩
    have hbr := hsub.2 x t hxt φ hφ htouch
    by_cases hg : spaceGrad φ x t ≠ 0
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hg hn)] at hbr ⊢
      exact hbr
    · push Not at hg
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hg hn)] at hbr
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hg hn)]
      simp only [hpq_eq, ↓reduceIte, one_mul]
      exact hbr

private lemma isRepairedParabolicSupersolution_iff_reduced {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    {T p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {a u : Euc N × ℝ → ℝ}
    (ha_nonneg : ∀ z ∈ spaceTimeCylinder Ω T, 0 ≤ a z)
    (ha_cont : ContinuousOn a (spaceTimeCylinder Ω T))
    (ha_grad_cont : ContinuousOn (fun z ↦ spaceGrad a z.1 z.2) (spaceTimeCylinder Ω T)) :
    IsRepairedParabolicDoublePhaseViscositySupersolution Ω T p q a u ↔
      IsReducedParabolicSupersolution Ω T p q a u :=
  ⟨isRepairedParabolicSupersolution_to_reduced,
    reduced_to_isRepairedParabolicSupersolution hΩ hp hpq ha_nonneg ha_cont ha_grad_cont⟩

private lemma isRepairedParabolicSubsolution_iff_neg_supersolution {Ω : Set (Euc N)} {T p q : ℝ}
    {a u : Euc N × ℝ → ℝ} :
    IsRepairedParabolicDoublePhaseViscositySubsolution Ω T p q a u ↔
      IsRepairedParabolicDoublePhaseViscositySupersolution Ω T p q a (-u) := by
  rw [isRepairedParabolicDoublePhaseViscositySubsolution_def,
    isRepairedParabolicDoublePhaseViscositySupersolution_def]
  refine and_congr ⟨fun h ↦ h.neg, fun h ↦ by simpa using h.neg⟩ ?_
  refine ⟨fun hsub x t hxt φ hφ htouch ↦ ?_, fun hsup x t hxt φ hφ htouch ↦ ?_⟩
  · have htouch' : TauCeti.PDE.StrictTouchesFromAboveOn (spaceTimeCylinder Ω T) u (-φ) (x, t) := by
      simpa using TauCeti.PDE.strictTouchesFromBelowOn_iff_neg.mp htouch
    have hbr := hsub x t hxt (-φ) hφ.neg htouch'
    by_cases hg : spaceGrad φ x t ≠ 0
    · have hg' : spaceGrad (-φ) x t ≠ 0 := by rw [spaceGrad_neg]; exact neg_ne_zero.mpr hg
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hg' hn)] at hbr
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hg hn)]
      rw [parabolicDoublePhaseRHS_neg, timeDeriv_neg] at hbr; linarith
    · push Not at hg
      have hg' : spaceGrad (-φ) x t = 0 := by rw [spaceGrad_neg, hg, neg_zero]
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hg' hn)] at hbr
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hg hn)]
      rw [spaceHessian_neg, smul_neg, TauCeti.PDE.symmMaxEigenvalue_neg, spaceLaplacian_neg,
        timeDeriv_neg, ← neg_add, mul_neg] at hbr
      linarith
  · have htouch' :
        TauCeti.PDE.StrictTouchesFromBelowOn (spaceTimeCylinder Ω T) (-u) (-φ) (x, t) :=
      TauCeti.PDE.strictTouchesFromBelowOn_iff_neg.mpr (by simpa using htouch)
    have hbr := hsup x t hxt (-φ) hφ.neg htouch'
    by_cases hg : spaceGrad φ x t ≠ 0
    · have hg' : spaceGrad (-φ) x t ≠ 0 := by rw [spaceGrad_neg]; exact neg_ne_zero.mpr hg
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hg' hn)] at hbr
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hg hn)]
      rw [parabolicDoublePhaseRHS_neg, timeDeriv_neg] at hbr; linarith
    · push Not at hg
      have hg' : spaceGrad (-φ) x t = 0 := by rw [spaceGrad_neg, hg, neg_zero]
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hg' hn)] at hbr
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hg hn)]
      rw [spaceHessian_neg, smul_neg, TauCeti.PDE.symmMinEigenvalue_neg, spaceLaplacian_neg,
        timeDeriv_neg, ← neg_add, mul_neg] at hbr
      linarith

/-- Full-domain reduced test-function characterization of viscosity solutions to the normalized
parabolic double phase equation for all $1 < p \le q$ and $a \ge 0$ when the $(1 + a(x, t))$
multiplier is included in the $\nabla_x \phi(x, t) = 0$ branch at $p = q$. -/
theorem isRepairedParabolicDoublePhaseViscositySolution_iff_reduced
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {T p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (ha_nonneg : ∀ z ∈ spaceTimeCylinder Ω T, 0 ≤ a z)
    (ha_cont : ContinuousOn a (spaceTimeCylinder Ω T))
    (ha_grad_cont : ContinuousOn (fun z ↦ spaceGrad a z.1 z.2) (spaceTimeCylinder Ω T))
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    IsRepairedParabolicDoublePhaseViscositySolution Ω T p q a u ↔
      IsReducedParabolicDoublePhaseViscositySolution Ω T p q a u := by
  rw [isRepairedParabolicDoublePhaseViscositySolution_def,
    isReducedParabolicDoublePhaseViscositySolution_def]
  have hsup := isRepairedParabolicSupersolution_iff_reduced (u := u) hΩ hp hpq ha_nonneg ha_cont
    ha_grad_cont
  have hsub_neg := isRepairedParabolicSupersolution_iff_reduced (u := -u) hΩ hp hpq ha_nonneg
    ha_cont ha_grad_cont
  have hsub : IsRepairedParabolicDoublePhaseViscositySubsolution Ω T p q a u ↔
      IsReducedParabolicSubsolution Ω T p q a u :=
    isRepairedParabolicSubsolution_iff_neg_supersolution.trans
      (hsub_neg.trans isReducedParabolicSubsolution_iff_neg_reducedSupersolution.symm)
  exact ⟨fun ⟨hs1, hs2⟩ ↦ ⟨(hsup.mp hs1).1, (hsup.mp hs1).2, (hsub.mp hs2).2⟩,
    fun ⟨hc, hr1, hr2⟩ ↦ ⟨hsup.mpr ⟨hc, hr1⟩, hsub.mpr ⟨hc, hr2⟩⟩⟩

end MainReduction

end Papers.arxiv_2211_16003
