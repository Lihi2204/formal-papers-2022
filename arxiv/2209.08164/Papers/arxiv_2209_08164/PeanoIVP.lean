module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin L. Jeffers, Jeffery W. Lyons,
   "Solutions of the Variational Equation for an nth Order Boundary Value Problem with an
   Integral Boundary Condition", arXiv:2209.08164, https://arxiv.org/abs/2209.08164. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08164.CompanionFlow
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Peano's Variational Theorem (, `main.tex:132-152`)

Smoothness of IVP trajectories in initial conditions and Peano's variational theorem for
`arXiv:2209.08164`:
- `contDiffAt_jetVec_ivpSol`: $C^1$ dependence of `γ ↦ jetVec n (ivpSol n f a b x₀ γ) x` on
  initial jets `γ ∈ Fin n → ℝ`.
- `alphaSol` and `betaSol`: partial derivatives `α_j(x) = ∂y/∂c_j(x)` (`0 ≤ j ≤ n - 1`) and
  `β(x) = ∂y/∂x₀(x)` of the canonical IVP solution `y(x; x₀, c)`.
- `peano_part_a`, `peano_part_b`, and `peano_part_c`: proof that `α_j` and `β` exist on `(a, b)`,
  solve the variational equation `(\ref{var})` along `y`, satisfy `α_j^{(i)}(x₀) = δ_{ij}` and
  `β^{(i)}(x₀) = -y^{(i+1)}(x₀)`, and obey `β(x) = -∑_{i=0}^{n-1} y^{(i+1)}(x₀) α_i(x)`.

## Main declarations

- `Papers.arxiv_2209_08164.contDiffAt_jetVec_ivpSol`
- `Papers.arxiv_2209_08164.alphaSol`, `Papers.arxiv_2209_08164.betaSol`
- `Papers.arxiv_2209_08164.peano_part_a`, `Papers.arxiv_2209_08164.peano_part_b`,
  `Papers.arxiv_2209_08164.peano_part_c`

## Source correspondence

- `main.tex` (`arXiv:2209.08164`):
  - Theorem (, `main.tex:132-152`): `peano_part_a` (part `(a)`),
    `peano_part_b` (part `(b)`), `peano_part_c` (part `(c)`).

## Formalization Notes

- In Theorem `\ref{peano}` (`main.tex:147, 149`), parts `(b)` and `(c)` print `-y^{(i)}(x_0)`
  instead of `-y^{(i+1)}(x_0)` for the initial jet of `β(x) = ∂y/∂x₀(x)` and the linear
  combination formula `∂y/∂x₀(x) = -∑_{i=0}^{n-1} y^{(i+1)}(x_0) ∂y/∂c_i(x)`. Both
  `peano_part_b` and `peano_part_c` formalize the mathematically valid
  `-iteratedDeriv (i + 1) y x₀` coefficients (see `README.md#formalization-notes` and
  `ErrataWitnesses.lean`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2209_08164

/-! ### 1. Smooth Dependence of IVP Jets on Initial Data -/

section SmoothDependence

private lemma mid_sub_Ioo {a b x₀ x : ℝ} (hx₀ : x₀ ∈ Ioo a b) (hx : x ∈ Ioo a b) :
    let α := (a + min x₀ x) / 2
    let β := (max x₀ x + b) / 2
    Icc α β ⊆ Ioo a b ∧ x₀ ∈ Ioo α β ∧ x ∈ Ioo α β := by
  dsimp only
  have hmin : a < min x₀ x := lt_min hx₀.1 hx.1
  have hmax : max x₀ x < b := max_lt hx₀.2 hx.2
  refine ⟨fun s ⟨hs1, hs2⟩ ↦ ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · exact ⟨by linarith [min_le_left x₀ x], by linarith [le_max_left x₀ x]⟩
  · exact ⟨by linarith [min_le_right x₀ x], by linarith [le_max_right x₀ x]⟩

/-- Smoothness (`ContDiffAt ℝ 1`) of `γ ↦ jetVec n (ivpSol n f a b x₀ γ) x` at every `c`. -/
theorem contDiffAt_jetVec_ivpSol {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) {x₀ x : ℝ} (hx₀ : x₀ ∈ Ioo a b) (hx : x ∈ Ioo a b)
    (c : Fin n → ℝ) :
    ContDiffAt ℝ 1 (fun γ : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ) x) c := by
  let α : ℝ := (a + min x₀ x) / 2
  let β : ℝ := (max x₀ x + b) / 2
  obtain ⟨hαβ, hx₀_oo, hx_oo⟩ := mid_sub_Ioo hx₀ hx
  have hx_cc : x ∈ Icc α β := Ioo_subset_Icc_self hx_oo
  obtain ⟨R, _, _, hev⟩ :=
    jetVec_ivpSol_eventually_eq_nonautFlow hn hI hII hIII hαβ hx₀_oo c
  obtain ⟨_, hF_smooth, hF_iter, _, hF_lip⟩ :=
    cutoffCompanionField_regular hI hII hαβ
  have hflow_cd : ContDiff ℝ 1 (fun γ : Fin n → ℝ ↦
      ODE.nonautFlow (cutoffCompanionField n f R) α β x₀ γ x) := by
    simpa using ODE.contDiff_nonautFlow (n := 0) (Ioo_subset_Icc_self hx₀_oo) hx_cc
      (fun τ hτ ↦ by simpa using hF_smooth τ hτ)
      (fun k hk ↦ hF_iter k (by simpa using hk)) hF_lip
  have hev_γ : (fun γ : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ) x) =ᶠ[𝓝 c]
      fun γ : Fin n → ℝ ↦ ODE.nonautFlow (cutoffCompanionField n f R) α β x₀ γ x := by
    have hslice : Tendsto (fun γ : Fin n → ℝ ↦ (x₀, γ)) (𝓝 c) (𝓝 (x₀, c)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hslice.eventually hev] with γ hγ
    exact hγ.2 x hx_cc
  exact hflow_cd.contDiffAt.congr_of_eventuallyEq hev_γ

end SmoothDependence

/-! ### 2. Peano's Variational Theorem (, `main.tex:132-152`) -/

section PeanoTheorem

/-- Partial derivative `α_j(x) := ∂y/∂c_j(x)` of the IVP solution `y(x; x₀, c)` with respect to
the `j`-th initial value `c_j` (`0 ≤ j ≤ n - 1`). -/
noncomputable def alphaSol (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b x₀ : ℝ) (c : Fin n → ℝ)
    (j : Fin n) (x : ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ ivpSol n f a b x₀ (Function.update c j s) x) (c j)

/-- Partial derivative `β(x) := ∂y/∂x₀(x)` of the IVP solution `y(x; x₀, c)` with respect to
the initial point `x₀`. -/
noncomputable def betaSol (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b x₀ : ℝ) (c : Fin n → ℝ)
    (x : ℝ) : ℝ :=
  deriv (fun t₀ : ℝ ↦ ivpSol n f a b t₀ c x) x₀

/-- **Theorem `\ref{peano}` Part (a)** (`main.tex:139-142`): for each `0 ≤ j ≤ n - 1`,
`α_j(x) = ∂y/∂c_j(x)` exists on `(a, b)`, solves the variational equation `(\ref{var})` along `y`,
and satisfies the initial conditions `α_j^{(i)}(x₀) = δ_{ij}` (`0 ≤ i ≤ n - 1`). -/
theorem peano_part_a {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) (c : Fin n → ℝ)
    (j : Fin n) :
    (∀ x ∈ Ioo a b,
      HasDerivAt (fun s : ℝ ↦ ivpSol n f a b x₀ (Function.update c j s) x)
        (alphaSol n f a b x₀ c j x) (c j)) ∧
    IsVariationalSol n f a b (ivpSol n f a b x₀ c) (alphaSol n f a b x₀ c j) ∧
    ∀ i : Fin n,
      iteratedDeriv (i : ℕ) (alphaSol n f a b x₀ c j) x₀ =
        (Pi.single j (1 : ℝ) : Fin n → ℝ) i := by
  let Φ : ℝ → Fin n → ℝ := fun x ↦
    fderiv ℝ (fun γ : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ) x) c (Pi.single j 1)
  have hΦ_deriv : ∀ x ∈ Ioo a b,
      HasDerivAt (fun s : ℝ ↦ jetVec n (ivpSol n f a b x₀ (Function.update c j s)) x)
        (Φ x) (c j) := by
    intro x hx
    have hcd := contDiffAt_jetVec_ivpSol hn hI hII hIII hx₀ hx c
    have hfd := (hcd.differentiableAt one_ne_zero).hasFDerivAt
    have hfd' : HasFDerivAt (fun γ : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ) x)
        (fderiv ℝ (fun γ : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ) x) c)
        (Function.update c j (c j)) := by
      simpa only [Function.update_eq_self] using hfd
    have hupd : HasDerivAt (fun s : ℝ ↦ Function.update c j s) (Pi.single j 1) (c j) := by
      rw [hasDerivAt_pi]
      intro i
      simp only [Function.update_apply, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp [hasDerivAt_id']
      · simp [hij, hasDerivAt_const]
    simpa only [Φ, Function.comp_def] using hfd'.comp_hasDerivAt (c j) hupd
  have hα_eq_Φ0 : ∀ x ∈ Ioo a b, alphaSol n f a b x₀ c j x = Φ x ⟨0, hn⟩ := by
    intro x hx
    have hd0 := (hasDerivAt_pi.mp (hΦ_deriv x hx)) ⟨0, hn⟩
    simpa only [alphaSol, jetVec_apply, Fin.val_zero, iteratedDeriv_zero] using hd0.deriv
  have hΦ_ode : ∀ x ∈ Ioo a b,
      HasDerivAt Φ
        (fderiv ℝ (companionField n f x) (jetVec n (ivpSol n f a b x₀ c) x) (Φ x)) x := by
    intro x hx
    let α : ℝ := (a + min x₀ x) / 2
    let β : ℝ := (max x₀ x + b) / 2
    obtain ⟨hαβ, hx₀_oo, hx_oo⟩ := mid_sub_Ioo hx₀ hx
    have hab_le : α ≤ β := (hx₀_oo.1.trans hx₀_oo.2).le
    obtain ⟨R, hR_pos, htube, hev⟩ :=
      jetVec_ivpSol_eventually_eq_nonautFlow hn hI hII hIII hαβ hx₀_oo c
    obtain ⟨hF_cont, hF_smooth, hF_iter, _, hF_lip⟩ :=
      cutoffCompanionField_regular hI hII hαβ
    let F_cut := cutoffCompanionField n f R
    have hpath : ContDiff ℝ (0 + 1 : ℕ) (fun γ : Fin n → ℝ ↦
        (⟨fun s : Icc α β ↦ ODE.nonautFlow F_cut α β x₀ γ s,
          ContinuousOn.comp_continuous
            (ODE.continuousOn_nonautFlow (Ioo_subset_Icc_self hx₀_oo) hF_cont hF_lip γ)
            continuous_subtype_val fun s ↦ s.2⟩ : C(Icc α β, Fin n → ℝ))) :=
      ODE.contDiff_nonautFlow_path (n := 0) (Ioo_subset_Icc_self hx₀_oo)
        hF_cont (fun τ hτ ↦ by simpa using hF_smooth τ hτ)
        (fun k hk ↦ hF_iter k (by simpa using hk)) hF_lip
    have hslice : Tendsto (fun γ : Fin n → ℝ ↦ (x₀, γ)) (𝓝 c) (𝓝 (x₀, c)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hev_all : ∀ᶠ γ : Fin n → ℝ in 𝓝 c, ∀ t ∈ Icc α β,
        jetVec n (ivpSol n f a b x₀ γ) t = ODE.nonautFlow F_cut α β x₀ γ t := by
      filter_upwards [hslice.eventually hev] with γ hγ
      exact hγ.2
    have hΦ_eq_flow : ∀ t ∈ Icc α β,
        Φ t =
          fderiv ℝ (fun γ : Fin n → ℝ ↦ ODE.nonautFlow F_cut α β x₀ γ t) c (Pi.single j 1) := by
      intro t ht
      have hev_t : (fun γ : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ) t) =ᶠ[𝓝 c]
          fun γ : Fin n → ℝ ↦ ODE.nonautFlow F_cut α β x₀ γ t := by
        filter_upwards [hev_all] with γ hγ
        exact hγ t ht
      simp only [Φ, hev_t.fderiv_eq]
    let ray : ℝ → Fin n → ℝ := fun r ↦ c + r • Pi.single j 1
    have hray_deriv : ∀ r : ℝ, HasDerivAt ray (Pi.single j 1) r := by
      intro r
      have h1 : HasDerivAt (fun r' : ℝ ↦ c + r' • Pi.single j 1)
          (0 + (1 : ℝ) • Pi.single j 1) r :=
        (hasDerivAt_const r c).add ((hasDerivAt_id' r).smul_const (Pi.single j 1))
      simpa [ray] using h1
    let Ψ_path : ℝ → C(Icc α β, Fin n → ℝ) := fun r ↦
      fderiv ℝ (fun γ ↦ (⟨fun s : Icc α β ↦ ODE.nonautFlow F_cut α β x₀ γ s,
        ContinuousOn.comp_continuous
          (ODE.continuousOn_nonautFlow (Ioo_subset_Icc_self hx₀_oo) hF_cont hF_lip γ)
          continuous_subtype_val fun s ↦ s.2⟩ : C(Icc α β, Fin n → ℝ)))
        (ray r) (Pi.single j 1)
    have hΨ_path_cont : Continuous Ψ_path := by
      have hfd_cont := (hpath.fderiv_right (m := 0) le_rfl).continuous
      exact (hfd_cont.comp (by fun_prop : Continuous ray)).clm_apply continuous_const
    let Y_ray : ℝ → ℝ → Fin n → ℝ := fun r s ↦
      ODE.nonautFlow F_cut α β x₀ (ray r) (projIcc α β hab_le s)
    let Ψ_pt : ℝ → ℝ → Fin n → ℝ := fun r s ↦ Ψ_path r (projIcc α β hab_le s)
    have hY_ray_cont : Continuous (uncurry Y_ray) := by
      have hcomp : Continuous (fun p : ℝ × Icc α β ↦
          (⟨fun s : Icc α β ↦ ODE.nonautFlow F_cut α β x₀ (ray p.1) s,
            ContinuousOn.comp_continuous
              (ODE.continuousOn_nonautFlow (Ioo_subset_Icc_self hx₀_oo) hF_cont hF_lip (ray p.1))
              continuous_subtype_val fun s ↦ s.2⟩ :
            C(Icc α β, Fin n → ℝ)) p.2) :=
        continuous_eval.comp ((hpath.continuous.comp (by fun_prop : Continuous ray)).comp
          continuous_fst |>.prodMk continuous_snd)
      exact hcomp.comp (continuous_fst.prodMk
        ((continuous_projIcc (h := hab_le)).comp continuous_snd))
    have hΨ_pt_cont : Continuous (uncurry Ψ_pt) :=
      continuous_eval.comp ((hΨ_path_cont.comp continuous_fst).prodMk
        ((continuous_projIcc (h := hab_le)).comp continuous_snd))
    have hDF_cont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ (F_cut p.1) p.2)
        (Icc α β ×ˢ univ) := by
      have heq : EqOn (fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ (F_cut p.1) p.2)
          ((continuousMultilinearCurryFin1 ℝ (Fin n → ℝ) (Fin n → ℝ)) ∘
            fun p : ℝ × (Fin n → ℝ) ↦ iteratedFDeriv ℝ 1 (F_cut p.1) p.2) (Icc α β ×ˢ univ) := by
        intro p _; ext v; simp [continuousMultilinearCurryFin1_apply]
      exact ContinuousOn.congr
        ((continuousMultilinearCurryFin1 ℝ (Fin n → ℝ) (Fin n → ℝ)).continuous
          |>.comp_continuousOn (hF_iter 1 le_rfl)) heq
    let G_int : ℝ → ℝ → Fin n → ℝ := fun r s ↦
      F_cut (projIcc α β hab_le s) (Y_ray r s)
    let G'_int : ℝ → ℝ → Fin n → ℝ := fun r s ↦
      fderiv ℝ (F_cut (projIcc α β hab_le s)) (Y_ray r s) (Ψ_pt r s)
    have hG_cont : Continuous (uncurry G_int) :=
      ContinuousOn.comp_continuous hF_cont
        ((continuous_subtype_val.comp (continuous_projIcc (h := hab_le))).comp continuous_snd
          |>.prodMk hY_ray_cont)
        fun p ↦ ⟨(projIcc α β hab_le p.2).2, mem_univ _⟩
    have hG'_cont : Continuous (uncurry G'_int) := by
      have h1 : Continuous (fun p : ℝ × ℝ ↦
          fderiv ℝ (F_cut (projIcc α β hab_le p.2)) (Y_ray p.1 p.2)) :=
        ContinuousOn.comp_continuous hDF_cont
          ((continuous_subtype_val.comp (continuous_projIcc (h := hab_le))).comp continuous_snd
            |>.prodMk hY_ray_cont)
          fun p ↦ ⟨(projIcc α β hab_le p.2).2, mem_univ _⟩
      exact h1.clm_apply hΨ_pt_cont
    have hY_ray_deriv : ∀ r s : ℝ, HasDerivAt (fun r' ↦ Y_ray r' s) (Ψ_pt r s) r := by
      intro r s
      let s₀ : Icc α β := projIcc α β hab_le s
      have hfd_comp := (ContinuousMap.evalCLM (R := ℝ) s₀).hasFDerivAt.comp (ray r)
        (hpath.differentiable one_ne_zero (ray r)).hasFDerivAt
      have hfd := hfd_comp.comp_hasDerivAt r (hray_deriv r)
      exact hfd
    have hG_deriv : ∀ r s : ℝ, HasDerivAt (fun r' ↦ G_int r' s) (G'_int r s) r := by
      intro r s
      have hf1 := (ContDiff.differentiable
        (hF_smooth (projIcc α β hab_le s) (projIcc α β hab_le s).2)
        one_ne_zero (Y_ray r s)).hasFDerivAt
      exact hf1.comp_hasDerivAt r (hY_ray_deriv r s)
    have hΦ_int : ∀ t ∈ Icc α β,
        Φ t = Pi.single j 1 + ∫ s in x₀..t,
          fderiv ℝ (F_cut s) (ODE.nonautFlow F_cut α β x₀ c s) (Φ s) := by
      intro t ht
      obtain ⟨M_g, hM_g⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
        (isCompact_uIcc (a := x₀) (b := t))).exists_bound_of_continuousOn hG'_cont.continuousOn
      have h_int_deriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume) (F := G_int) (F' := G'_int) (x₀ := (0 : ℝ)) (a := x₀) (b := t)
        (s := Ioo (-1 : ℝ) 1) (bound := fun _ ↦ max M_g 0)
        (Ioo_mem_nhds (by norm_num) (by norm_num))
        (Filter.Eventually.of_forall fun r ↦
          (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable x₀ t)
        (hG'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun s hs r hr ↦
          (hM_g (r, s) ⟨Ioo_subset_Icc_self hr, uIoc_subset_uIcc hs⟩).trans (le_max_left _ _))
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun s _ r _ ↦ hG_deriv r s)
      have h_lhs_eq : (fun r : ℝ ↦ ODE.nonautFlow F_cut α β x₀ (ray r) t) =
          fun r : ℝ ↦ ray r + ∫ s in x₀..t, G_int r s := by
        ext r
        rw [ODE.nonautFlow_eq_integral (Ioo_subset_Icc_self hx₀_oo) hF_cont hF_lip (ray r) ht]
        have hint_eq : (∫ s in x₀..t, F_cut s (ODE.nonautFlow F_cut α β x₀ (ray r) s)) =
            ∫ s in x₀..t, G_int r s :=
          intervalIntegral.integral_congr fun s hs ↦ by
            simp [G_int, Y_ray,
              projIcc_of_mem hab_le (uIcc_subset_Icc (Ioo_subset_Icc_self hx₀_oo) ht hs)]
        rw [hint_eq]
      have hd_lhs : HasDerivAt (fun r : ℝ ↦ ODE.nonautFlow F_cut α β x₀ (ray r) t) (Φ t) 0 := by
        have hd := (ODE.contDiff_nonautFlow (n := 0) (Ioo_subset_Icc_self hx₀_oo) ht
          (fun τ hτ ↦ by simpa using hF_smooth τ hτ)
          (fun k hk ↦ hF_iter k (by simpa using hk)) hF_lip).differentiable one_ne_zero (ray 0)
        have h1 := hd.hasFDerivAt.comp_hasDerivAt 0 (hray_deriv 0)
        have hray0 : ray 0 = c := by simp [ray]
        rw [hray0] at h1
        rwa [← hΦ_eq_flow t ht] at h1
      have hd_rhs : HasDerivAt (fun r : ℝ ↦ ray r + ∫ s in x₀..t, G_int r s)
          (Pi.single j 1 + ∫ s in x₀..t, G'_int 0 s) 0 :=
        (hray_deriv 0).add h_int_deriv.2
      rw [h_lhs_eq] at hd_lhs
      have heq_deriv := hd_lhs.unique hd_rhs
      refine heq_deriv.trans ?_
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_cc := uIcc_subset_Icc (Ioo_subset_Icc_self hx₀_oo) ht hs
      have hΨ0 : Ψ_pt 0 s = Φ s := by
        have h_pt := hY_ray_deriv 0 s
        have h_pt' :
            HasDerivAt (fun r' : ℝ ↦ ODE.nonautFlow F_cut α β x₀ (ray r') s) (Φ s) 0 := by
          have hd := (ODE.contDiff_nonautFlow (n := 0) (Ioo_subset_Icc_self hx₀_oo) hs_cc
            (fun τ hτ ↦ by simpa using hF_smooth τ hτ)
            (fun k hk ↦ hF_iter k (by simpa using hk)) hF_lip).differentiable one_ne_zero (ray 0)
          have h1 := hd.hasFDerivAt.comp_hasDerivAt 0 (hray_deriv 0)
          have hray0 : ray 0 = c := by simp [ray]
          rw [hray0] at h1
          rwa [← hΦ_eq_flow s hs_cc] at h1
        have h_congr : (fun r' : ℝ ↦ Y_ray r' s) =
            fun r' : ℝ ↦ ODE.nonautFlow F_cut α β x₀ (ray r') s := by
          ext r'; simp [Y_ray, projIcc_of_mem hab_le hs_cc]
        rw [h_congr] at h_pt
        exact h_pt.unique h_pt'
      simp [G'_int, Y_ray, ray, projIcc_of_mem hab_le hs_cc, hΨ0]
    have hΦ_cont_cc : ContinuousOn Φ (Icc α β) := by
      have heq : EqOn Φ (Ψ_pt 0) (Icc α β) := by
        intro t ht
        have h_pt := hY_ray_deriv 0 t
        have h_pt' :
            HasDerivAt (fun r' : ℝ ↦ ODE.nonautFlow F_cut α β x₀ (ray r') t) (Φ t) 0 := by
          have hd := (ODE.contDiff_nonautFlow (n := 0) (Ioo_subset_Icc_self hx₀_oo) ht
            (fun τ hτ ↦ by simpa using hF_smooth τ hτ)
            (fun k hk ↦ hF_iter k (by simpa using hk)) hF_lip).differentiable one_ne_zero (ray 0)
          have h1 := hd.hasFDerivAt.comp_hasDerivAt 0 (hray_deriv 0)
          have hray0 : ray 0 = c := by simp [ray]
          rw [hray0] at h1
          rwa [← hΦ_eq_flow t ht] at h1
        have h_congr : (fun r' : ℝ ↦ Y_ray r' t) =
            fun r' : ℝ ↦ ODE.nonautFlow F_cut α β x₀ (ray r') t := by
          ext r'; simp [Y_ray, projIcc_of_mem hab_le ht]
        rw [h_congr] at h_pt
        exact (h_pt.unique h_pt').symm
      exact ((Ψ_path 0).continuous.comp (continuous_projIcc (h := hab_le))).continuousOn.congr heq
    let integrand : ℝ → Fin n → ℝ := fun s ↦
      fderiv ℝ (F_cut (projIcc α β hab_le s))
        (ODE.nonautFlow F_cut α β x₀ c (projIcc α β hab_le s))
        (Φ (projIcc α β hab_le s))
    have hint_cont : Continuous integrand := by
      have h1 : Continuous (fun s : ℝ ↦
          fderiv ℝ (F_cut (projIcc α β hab_le s))
            (ODE.nonautFlow F_cut α β x₀ c (projIcc α β hab_le s))) :=
        ContinuousOn.comp_continuous hDF_cont
          ((continuous_subtype_val.comp (continuous_projIcc (h := hab_le)))
            |>.prodMk (ContinuousOn.comp_continuous
              (ODE.continuousOn_nonautFlow (Ioo_subset_Icc_self hx₀_oo) hF_cont hF_lip c)
              (continuous_subtype_val.comp (continuous_projIcc (h := hab_le)))
              fun s ↦ (projIcc α β hab_le s).2))
          fun s ↦ ⟨(projIcc α β hab_le s).2, mem_univ _⟩
      have h2 : Continuous (fun s : ℝ ↦ Φ (projIcc α β hab_le s)) :=
        ContinuousOn.comp_continuous hΦ_cont_cc
          (continuous_subtype_val.comp (continuous_projIcc (h := hab_le)))
          fun s ↦ (projIcc α β hab_le s).2
      exact h1.clm_apply h2
    have hprim := ((hint_cont.integral_hasStrictDerivAt x₀ x).hasDerivAt).const_add (Pi.single j 1)
    have hprim_congr : HasDerivAt Φ (integrand x) x := by
      refine hprim.congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hx_oo.1 hx_oo.2] with t ht
      rw [hΦ_int t ht]
      refine congrArg (fun v : Fin n → ℝ ↦ Pi.single j 1 + v)
        (intervalIntegral.integral_congr fun s hs ↦ ?_)
      simp [integrand,
        projIcc_of_mem hab_le (uIcc_subset_Icc (Ioo_subset_Icc_self hx₀_oo) ht hs)]
    have hc_mem : (x₀, c) ∈ {p : ℝ × (Fin n → ℝ) | p.1 ∈ Ioo α β ∧
        ∀ t ∈ Icc α β, jetVec n (ivpSol n f a b p.1 p.2) t =
          ODE.nonautFlow F_cut α β p.1 p.2 t} := mem_of_mem_nhds hev
    have hY_x : ODE.nonautFlow F_cut α β x₀ c x = jetVec n (ivpSol n f a b x₀ c) x :=
      (hc_mem.2 x (Ioo_subset_Icc_self hx_oo)).symm
    have hnorm_x : ‖jetVec n (ivpSol n f a b x₀ c) x‖ ≤ R - 2 :=
      htube x (Ioo_subset_Icc_self hx_oo)
    have hev_cut : F_cut x =ᶠ[𝓝 (jetVec n (ivpSol n f a b x₀ c) x)] companionField n f x := by
      filter_upwards [Metric.ball_mem_nhds (jetVec n (ivpSol n f a b x₀ c) x) zero_lt_one]
        with u hu
      rw [Metric.mem_ball, dist_eq_norm] at hu
      have hu_norm : ‖u‖ ≤ R := by
        have htri : ‖u‖ ≤ ‖jetVec n (ivpSol n f a b x₀ c) x‖ +
            ‖u - jetVec n (ivpSol n f a b x₀ c) x‖ := norm_le_insert' _ _
        linarith
      exact cutoffCompanionField_eq_of_norm_le hR_pos.le x hu_norm
    refine hprim_congr.congr_deriv ?_
    simp only [integrand, projIcc_of_mem hab_le (Ioo_subset_Icc_self hx_oo), hY_x,
      hev_cut.fderiv_eq]
  let f_var : ℝ → (Fin n → ℝ) → ℝ := fun s v ↦
    ∑ r : Fin n, partialDerivF n f r s (jetVec n (ivpSol n f a b x₀ c) s) * v r
  have hf_var_cont : SatisfiesCondI n f_var a b := by
    have hy_cont : ContinuousOn (jetVec n (ivpSol n f a b x₀ c)) (Ioo a b) := fun s hs ↦
      (hasDerivAt_jetVec_of_isNthOrderODESol (isNthOrderODESol_ivpSol hIII hx₀ c) hs)
        |>.continuousAt.continuousWithinAt
    rw [satisfiesCondI_iff]
    unfold uncurry f_var
    refine Finset.induction_on Finset.univ ?_ ?_
    · simp [continuousOn_const]
    · intro r s hr ih
      simp only [Finset.sum_insert hr]
      have h1 : ContinuousOn
          (fun p : ℝ × (Fin n → ℝ) ↦ partialDerivF n f r p.1 (jetVec n (ivpSol n f a b x₀ c) p.1))
          (Ioo a b ×ˢ univ) :=
        (continuousOn_partialDerivF hII r).comp
          (continuousOn_fst.prodMk
            (hy_cont.comp continuousOn_fst fun p (hp : p ∈ Ioo a b ×ˢ (univ : Set (Fin n → ℝ))) ↦
              hp.1))
          fun p (hp : p ∈ Ioo a b ×ˢ (univ : Set (Fin n → ℝ))) ↦ ⟨hp.1, mem_univ _⟩
      have h2 : ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ p.2 r) (Ioo a b ×ˢ univ) :=
        ((continuous_apply r).comp continuous_snd).continuousOn
      exact (h1.mul h2).add ih
  have hΦ_var_ode : ∀ x ∈ Ioo a b, HasDerivAt Φ (companionField n f_var x (Φ x)) x := by
    intro x hx
    refine (hΦ_ode x hx).congr_deriv ?_
    have hfd_comp : HasFDerivAt (companionField n f x)
        (ContinuousLinearMap.pi fun i : Fin n ↦
          if hlt : (i : ℕ) + 1 < n then
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨(i : ℕ) + 1, hlt⟩
          else fderivFLinear n f x (jetVec n (ivpSol n f a b x₀ c) x))
        (jetVec n (ivpSol n f a b x₀ c) x) := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      simp only [companionField_apply]
      split_ifs with hlt
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          ⟨(i : ℕ) + 1, hlt⟩).hasFDerivAt
      · exact hasFDerivAt_of_satisfiesCondII hII hx _
    rw [hfd_comp.fderiv]
    ext i
    simp only [ContinuousLinearMap.pi_apply, companionField_apply, f_var]
    split_ifs <;> simp [fderivFLinear_apply]
  obtain ⟨hΦ0_sol, hΦ0_jet⟩ :=
    isNthOrderODESol_of_hasDerivAt_companionField hn hf_var_cont hΦ_var_ode
  have hα_var : IsVariationalSol n f a b (ivpSol n f a b x₀ c) (alphaSol n f a b x₀ c j) := by
    rw [isVariationalSol_iff, isOpen_Ioo.contDiffOn_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hev_x : alphaSol n f a b x₀ c j =ᶠ[𝓝 x] fun s ↦ Φ s ⟨0, hn⟩ :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun s hs ↦ hα_eq_Φ0 s hs
      exact ((isOpen_Ioo.contDiffOn_iff.mp hΦ0_sol.1) hx).congr_of_eventuallyEq hev_x
    · have hev_x : alphaSol n f a b x₀ c j =ᶠ[𝓝 x] fun s ↦ Φ s ⟨0, hn⟩ :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun s hs ↦ hα_eq_Φ0 s hs
      rw [(hev_x.iteratedDeriv n).eq_of_nhds, hΦ0_sol.2 x hx]
      simp only [f_var]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [(hev_x.iteratedDeriv (r : ℕ)).eq_of_nhds]
      have hjet_r : iteratedDeriv (r : ℕ) (fun s ↦ Φ s ⟨0, hn⟩) x = Φ x r :=
        congrFun (hΦ0_jet x hx) r
      simp [hjet_r]
  have hα_init : ∀ i : Fin n,
      iteratedDeriv (i : ℕ) (alphaSol n f a b x₀ c j) x₀ =
        (Pi.single j (1 : ℝ) : Fin n → ℝ) i := by
    intro i
    have hev_x₀ : alphaSol n f a b x₀ c j =ᶠ[𝓝 x₀] fun s ↦ Φ s ⟨0, hn⟩ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx₀.1 hx₀.2) fun s hs ↦ hα_eq_Φ0 s hs
    rw [(hev_x₀.iteratedDeriv (i : ℕ)).eq_of_nhds]
    have hji : iteratedDeriv (i : ℕ) (fun s ↦ Φ s ⟨0, hn⟩) x₀ = Φ x₀ i :=
      congrFun (hΦ0_jet x₀ hx₀) i
    rw [hji]
    have hΦx₀ : Φ x₀ = Pi.single j 1 := by
      have hid : (fun γ : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ) x₀) = id :=
        funext fun γ ↦ jetVec_ivpSol_self hIII hx₀ γ
      simp [Φ, hid]
    rw [hΦx₀]
  refine ⟨fun x hx ↦ ?_, hα_var, hα_init⟩
  have hd0 := (hasDerivAt_pi.mp (hΦ_deriv x hx)) ⟨0, hn⟩
  simpa only [jetVec_apply, Fin.val_zero, iteratedDeriv_zero, hα_eq_Φ0 x hx] using hd0

/-- **Theorem `\ref{peano}` Part (c)** (`main.tex:149-150`, with repaired `y^{(i+1)}(x₀)`
coefficients; see `README.md#formalization-notes`):
`∂y/∂x₀(x) = -∑_{i=0}^{n-1} y^{(i+1)}(x₀) ∂y/∂c_i(x)` on `(a, b)`. -/
theorem peano_part_c {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) {x₀ x : ℝ} (hx₀ : x₀ ∈ Ioo a b) (hx : x ∈ Ioo a b)
    (c : Fin n → ℝ) :
    HasDerivAt (fun t₀ : ℝ ↦ ivpSol n f a b t₀ c x) (betaSol n f a b x₀ c x) x₀ ∧
      betaSol n f a b x₀ c x =
        -∑ i : Fin n,
          iteratedDeriv ((i : ℕ) + 1) (ivpSol n f a b x₀ c) x₀ * alphaSol n f a b x₀ c i x := by
  let α : ℝ := (a + min x₀ x) / 2
  let β : ℝ := (max x₀ x + b) / 2
  obtain ⟨hαβ, hx₀_oo, hx_oo⟩ := mid_sub_Ioo hx₀ hx
  have hx_cc : x ∈ Icc α β := Ioo_subset_Icc_self hx_oo
  obtain ⟨R, hR_pos, htube, hev⟩ :=
    jetVec_ivpSol_eventually_eq_nonautFlow hn hI hII hIII hαβ hx₀_oo c
  obtain ⟨hF_cont, hF_smooth, hF_iter, _, hF_lip⟩ :=
    cutoffCompanionField_regular hI hII hαβ
  let F_cut := cutoffCompanionField n f R
  have hslice_t₀ : Tendsto (fun t₀ : ℝ ↦ (t₀, c)) (𝓝 x₀) (𝓝 (x₀, c)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hev_t₀ : (fun t₀ : ℝ ↦ jetVec n (ivpSol n f a b t₀ c) x) =ᶠ[𝓝 x₀]
      fun t₀ : ℝ ↦ ODE.nonautFlow F_cut α β t₀ c x := by
    filter_upwards [hslice_t₀.eventually hev] with t₀ ht₀
    exact ht₀.2 x hx_cc
  have hflow_cd : ContDiff ℝ 1 (fun γ : Fin n → ℝ ↦ ODE.nonautFlow F_cut α β x₀ γ x) := by
    simpa using ODE.contDiff_nonautFlow (n := 0) (Ioo_subset_Icc_self hx₀_oo) hx_cc
      (fun τ hτ ↦ by simpa using hF_smooth τ hτ)
      (fun k hk ↦ hF_iter k (by simpa using hk)) hF_lip
  have hinit_deriv := (ODE.hasDerivWithinAt_nonautFlow_initTime
    (Ioo_subset_Icc_self hx₀_oo) hx_cc hF_cont hF_lip
    (hflow_cd.differentiable one_ne_zero c)).hasDerivAt (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2)
  have hinit_ivp : HasDerivAt (fun t₀ : ℝ ↦ jetVec n (ivpSol n f a b t₀ c) x)
      (fderiv ℝ (fun γ : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ) x) c
        (-F_cut x₀ c)) x₀ := by
    have hslice_γ : Tendsto (fun γ : Fin n → ℝ ↦ (x₀, γ)) (𝓝 c) (𝓝 (x₀, c)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hev_γ : (fun γ : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ) x) =ᶠ[𝓝 c]
        fun γ : Fin n → ℝ ↦ ODE.nonautFlow F_cut α β x₀ γ x := by
      filter_upwards [hslice_γ.eventually hev] with γ hγ
      exact hγ.2 x hx_cc
    rw [hev_γ.fderiv_eq]
    exact hinit_deriv.congr_of_eventuallyEq hev_t₀
  have hF_cut_x₀ : F_cut x₀ c = companionField n f x₀ c := by
    have hc_norm : ‖c‖ ≤ R := by
      rw [← jetVec_ivpSol_self hIII hx₀ c]
      exact (htube x₀ (Ioo_subset_Icc_self hx₀_oo)).trans (by linarith)
    exact cutoffCompanionField_eq_of_norm_le hR_pos.le x₀ hc_norm
  rw [hF_cut_x₀] at hinit_ivp
  have hd0 := (hasDerivAt_pi.mp hinit_ivp) ⟨0, hn⟩
  simp only [jetVec_apply, iteratedDeriv_zero] at hd0
  have hβ_eq : betaSol n f a b x₀ c x =
      (fderiv ℝ (fun γ : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ) x) c
        (-companionField n f x₀ c)) ⟨0, hn⟩ := hd0.deriv
  refine ⟨by rwa [hβ_eq], ?_⟩
  rw [hβ_eq]
  have hcomp_expand : -companionField n f x₀ c =
      -∑ i : Fin n, iteratedDeriv ((i : ℕ) + 1) (ivpSol n f a b x₀ c) x₀ • Pi.single i 1 := by
    congr 1
    ext k
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, companionField_apply]
    split_ifs with hlt
    · have hjet_k : iteratedDeriv ((k : ℕ) + 1) (ivpSol n f a b x₀ c) x₀ =
          c ⟨(k : ℕ) + 1, hlt⟩ := by
        simpa [jetVec_apply] using congrFun (jetVec_ivpSol_self hIII hx₀ c) ⟨(k : ℕ) + 1, hlt⟩
      exact hjet_k.symm
    · have heq : (k : ℕ) + 1 = n := by omega
      rw [heq, (isNthOrderODESol_ivpSol hIII hx₀ c).2 x₀ hx₀, jetVec_ivpSol_self hIII hx₀ c]
  rw [hcomp_expand, map_neg, map_sum, Pi.neg_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  have hα_i := (peano_part_a hn hI hII hIII hx₀ c i).1 x hx
  have hα_i' : HasDerivAt (fun s : ℝ ↦ ivpSol n f a b x₀ (Function.update c i s) x)
      ((fderiv ℝ (fun γ : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ) x) c (Pi.single i 1))
        ⟨0, hn⟩) (c i) := by
    have hcd := contDiffAt_jetVec_ivpSol hn hI hII hIII hx₀ hx c
    have hfd := (hcd.differentiableAt one_ne_zero).hasFDerivAt
    have hfd' : HasFDerivAt (fun γ : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ) x)
        (fderiv ℝ (fun γ : Fin n → ℝ ↦ jetVec n (ivpSol n f a b x₀ γ) x) c)
        (Function.update c i (c i)) := by
      simpa only [Function.update_eq_self] using hfd
    have hupd : HasDerivAt (fun s : ℝ ↦ Function.update c i s) (Pi.single i 1) (c i) := by
      rw [hasDerivAt_pi]
      intro r
      simp only [Function.update_apply, Pi.single_apply]
      by_cases hri : r = i
      · subst hri; simp [hasDerivAt_id']
      · simp [hri, hasDerivAt_const]
    have hpi0 := (hasDerivAt_pi.mp (hfd'.comp_hasDerivAt (c i) hupd)) ⟨0, hn⟩
    simpa only [Function.comp_def, jetVec_apply, Fin.val_zero, iteratedDeriv_zero] using hpi0
  exact hα_i'.unique hα_i

/-- **Theorem `\ref{peano}` Part (b)** (`main.tex:144-147`, with repaired `-y^{(i+1)}(x₀)`
initial conditions; see `README.md#formalization-notes`): `β(x) = ∂y/∂x₀(x)` exists on `(a, b)`,
solves the
variational equation `(\ref{var})` along `y`, and satisfies `β^{(i)}(x₀) = -y^{(i+1)}(x₀)`
(`0 ≤ i ≤ n - 1`). -/
theorem peano_part_b {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) (c : Fin n → ℝ) :
    (∀ x ∈ Ioo a b,
      HasDerivAt (fun t₀ : ℝ ↦ ivpSol n f a b t₀ c x) (betaSol n f a b x₀ c x) x₀) ∧
    IsVariationalSol n f a b (ivpSol n f a b x₀ c) (betaSol n f a b x₀ c) ∧
    ∀ i : Fin n,
      iteratedDeriv (i : ℕ) (betaSol n f a b x₀ c) x₀ =
        -iteratedDeriv ((i : ℕ) + 1) (ivpSol n f a b x₀ c) x₀ := by
  let linComb : ℝ → ℝ :=
    -∑ i : Fin n,
      iteratedDeriv ((i : ℕ) + 1) (ivpSol n f a b x₀ c) x₀ • alphaSol n f a b x₀ c i
  have hβ_eq : EqOn (betaSol n f a b x₀ c) linComb (Ioo a b) := fun x hx ↦ by
    simp only [linComb, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (peano_part_c hn hI hII hIII hx₀ hx c).2
  have hlin_var : IsVariationalSol n f a b (ivpSol n f a b x₀ c) linComb := by
    have hsum : IsVariationalSol n f a b (ivpSol n f a b x₀ c)
        (∑ i : Fin n,
          iteratedDeriv ((i : ℕ) + 1) (ivpSol n f a b x₀ c) x₀ • alphaSol n f a b x₀ c i) :=
      IsVariationalSol.sum Finset.univ fun i _ ↦
        ((peano_part_a hn hI hII hIII hx₀ c i).2.1).smul _
    simpa only [linComb, neg_one_smul] using hsum.smul (-1)
  have hev_x₀ : betaSol n f a b x₀ c =ᶠ[𝓝 x₀] linComb :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx₀.1 hx₀.2) hβ_eq
  refine ⟨fun x hx ↦ (peano_part_c hn hI hII hIII hx₀ hx c).1, ?_, fun i ↦ ?_⟩
  · rw [isVariationalSol_iff, isOpen_Ioo.contDiffOn_iff] at hlin_var ⊢
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hev_x : betaSol n f a b x₀ c =ᶠ[𝓝 x] linComb :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hβ_eq
      exact (hlin_var.1 hx).congr_of_eventuallyEq hev_x
    · have hev_x : betaSol n f a b x₀ c =ᶠ[𝓝 x] linComb :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hβ_eq
      rw [(hev_x.iteratedDeriv n).eq_of_nhds, hlin_var.2 x hx]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [(hev_x.iteratedDeriv (r : ℕ)).eq_of_nhds]
  · rw [(hev_x₀.iteratedDeriv (i : ℕ)).eq_of_nhds]
    simp only [linComb, iteratedDeriv_neg]
    congr 1
    have hdiff_i : ∀ r ∈ (Finset.univ : Finset (Fin n)),
        ContDiffAt ℝ (i : ℕ)
          (iteratedDeriv ((r : ℕ) + 1) (ivpSol n f a b x₀ c) x₀ • alphaSol n f a b x₀ c r) x₀ :=
      fun r _ ↦ ((isOpen_Ioo.contDiffOn_iff.mp
        (peano_part_a hn hI hII hIII hx₀ c r).2.1.1) hx₀).of_le
        (Nat.cast_le.mpr (Nat.le_of_lt i.isLt)) |>.const_smul
        (iteratedDeriv ((r : ℕ) + 1) (ivpSol n f a b x₀ c) x₀)
    rw [iteratedDeriv_sum hdiff_i]
    simp only [iteratedDeriv_const_smul_field, (peano_part_a hn hI hII hIII hx₀ c _).2.2 i,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end PeanoTheorem

end Papers.arxiv_2209_08164
