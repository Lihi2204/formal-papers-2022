module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.PVStationaryPhase

/-!
# Shifted-Origin and Weak-Remainder Corollaries of `Lemma 4`

Splits out the shifted-origin version and printed-exponent corollary of `pvStationaryPhase_asymp`
(`Lemma 4`, display `(\ref{stat-phase2})`) of M. N. Demchenko, *Asymptotic
properties of solutions to a certain ultrahyperbolic equation* (`arXiv:2210.17413`):

- `pvStationaryPhase_asymp_pos_pow`: corollary with the weaker $O(s^{(n+1)/2})$ bound printed in
  display `(\ref{stat-phase2})` of `arXiv:2210.17413` (`README.md`).
- `pvStationaryPhase_asymp_at`: shifted-origin version centered at an arbitrary critical point
  $q_0 = (x'_0, y_0) \in E' \times \mathbb{R}$.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 580–605.

## Formalization notes

See `Papers/arxiv_2210_17413/README.md` under `## Formalization Notes` for the sign note in the
exponent of the remainder term in display `(\ref{stat-phase2})` of `arXiv:2210.17413`.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Asymptotics Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace SchwartzMap

section Lemma4Corollaries

/-- Corollary of `pvStationaryPhase_asymp` with the weaker $O(s^{(n+1)/2})$ bound printed in
display `(\ref{stat-phase2})` of `arXiv:2210.17413` (`n = \dim E' + 1`, so
$(n + 1)/2 = (\dim E' + 2)/2$). -/
theorem pvStationaryPhase_asymp_pos_pow {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (F : 𝓢(E' × ℝ, ℂ)) (hF_supp : HasCompactSupport (F : E' × ℝ → ℂ))
    {Φ : E' × ℝ → ℝ} (hΦ : HasPolyDerivativeBound Φ)
    {V : Set (E' × ℝ)} (hV : IsOpen V) (hFV : tsupport (F : E' × ℝ → ℂ) ∪ {0} ⊆ V)
    (hfd_ne : ∀ q ∈ V, fderiv ℝ Φ q ≠ 0)
    (hgrad'_ne : ∀ x' : E', (x', (0 : ℝ)) ∈ V → x' ≠ 0 → ∇ (fun y' : E' ↦ Φ (y', 0)) x' ≠ 0)
    (hgrad'_0 : ∇ (fun y' : E' ↦ Φ (y', 0)) 0 = 0)
    (hhess'_nondeg : (fderiv ℝ (fderiv ℝ (fun y' : E' ↦ Φ (y', 0))) 0).IsInvertible) :
    (fun s : ℝ ↦
      pvIntegral (fun q : E' × ℝ ↦ F q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) -
        Complex.I * (Real.pi : ℂ) * (realSignInt (deriv (fun t : ℝ ↦ Φ (0, t)) 0) : ℂ) *
          ((2 * Real.pi / s : ℝ) : ℂ) ^ ((Module.finrank ℝ E' : ℂ) / 2) *
          ((|hessianDet (fun y' : E' ↦ Φ (y', 0)) 0| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((s * Φ 0 +
              Real.pi * (hessianSignature (fun y' : E' ↦ Φ (y', 0)) 0 : ℝ) / 4 : ℝ) : ℂ)) *
          F 0) =O[atTop]
      (fun s : ℝ ↦ s ^ (((Module.finrank ℝ E' + 2 : ℕ) : ℝ) / 2)) := by
  refine (pvStationaryPhase_asymp F hF_supp hΦ hV hFV hfd_ne hgrad'_ne hgrad'_0
    hhess'_nondeg).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hs_pos : 0 < s := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  refine Real.rpow_le_rpow_of_exponent_le hs ?_
  have : (0 : ℝ) ≤ ((Module.finrank ℝ E' + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- Shifted-origin version of `pvStationaryPhase_asymp` (`Lemma 4`)
centered at an arbitrary critical point $q_0 = (x'_0, y_0) \in E' \times \mathbb{R}$. -/
theorem pvStationaryPhase_asymp_at {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (q₀ : E' × ℝ) (F : 𝓢(E' × ℝ, ℂ)) (hF_supp : HasCompactSupport (F : E' × ℝ → ℂ))
    {Φ : E' × ℝ → ℝ} (hΦ : HasPolyDerivativeBound Φ)
    {V : Set (E' × ℝ)} (hV : IsOpen V) (hFV : tsupport (F : E' × ℝ → ℂ) ∪ {q₀} ⊆ V)
    (hfd_ne : ∀ q ∈ V, fderiv ℝ Φ q ≠ 0)
    (hgrad'_ne : ∀ x' : E', (x', q₀.2) ∈ V → x' ≠ q₀.1 →
      ∇ (fun y' : E' ↦ Φ (y', q₀.2)) x' ≠ 0)
    (hgrad'_0 : ∇ (fun y' : E' ↦ Φ (y', q₀.2)) q₀.1 = 0)
    (hhess'_nondeg : (fderiv ℝ (fderiv ℝ (fun y' : E' ↦ Φ (y', q₀.2))) q₀.1).IsInvertible) :
    (fun s : ℝ ↦
      pvIntegral (fun q : E' × ℝ ↦
        F (q₀ + q) * Complex.exp (Complex.I * ((s * Φ (q₀ + q) : ℝ) : ℂ))) -
        Complex.I * (Real.pi : ℂ) *
          (realSignInt (deriv (fun t : ℝ ↦ Φ (q₀.1, t)) q₀.2) : ℂ) *
          ((2 * Real.pi / s : ℝ) : ℂ) ^ ((Module.finrank ℝ E' : ℂ) / 2) *
          ((|hessianDet (fun y' : E' ↦ Φ (y', q₀.2)) q₀.1| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((s * Φ q₀ +
              Real.pi * (hessianSignature (fun y' : E' ↦ Φ (y', q₀.2)) q₀.1 : ℝ) / 4 : ℝ) : ℂ)) *
          F q₀) =O[atTop]
      (fun s : ℝ ↦ s ^ (-((Module.finrank ℝ E' + 2 : ℕ) : ℝ) / 2)) := by
  let F_sh : 𝓢(E' × ℝ, ℂ) :=
    SchwartzMap.compCLMOfAntilipschitz ℂ (K := 1) (g := fun q : E' × ℝ ↦ q₀ + q)
      ((Function.HasTemperateGrowth.const q₀).add Function.HasTemperateGrowth.id')
      (AntilipschitzWith.of_le_mul_dist fun q₁ q₂ ↦ by simp [dist_add_left])
      F
  have hF_sh_supp : HasCompactSupport (F_sh : E' × ℝ → ℂ) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hF_supp.image (continuous_const_add (-q₀))) fun q hq ↦ ?_
    refine ⟨q₀ + q, subset_tsupport _ hq, ?_⟩
    simp
  let Φ_sh : E' × ℝ → ℝ := fun q ↦ Φ (q₀ + q)
  have hΦ_sh : HasPolyDerivativeBound Φ_sh := by
    obtain ⟨hΦ_cd, hb_fn⟩ := hΦ
    choose C M hC hb using hb_fn
    refine ⟨hΦ_cd.comp (contDiff_const.add contDiff_id), fun k ↦
      ⟨C k * (1 + ‖q₀‖) ^ M k, M k, mul_pos (hC k) (by positivity), fun q ↦ ?_⟩⟩
    rw [iteratedFDeriv_comp_add_left (𝕜 := ℝ) k q₀ q]
    have h1q : 1 + ‖q₀ + q‖ ≤ (1 + ‖q₀‖) * (1 + ‖q‖) := by
      have hnorm : ‖q₀ + q‖ ≤ ‖q₀‖ + ‖q‖ := norm_add_le q₀ q
      nlinarith [norm_nonneg q₀, norm_nonneg q]
    have hCk : 0 ≤ C k := (hC k).le
    calc ‖iteratedFDeriv ℝ k Φ (q₀ + q)‖
        ≤ C k * (1 + ‖q₀ + q‖) ^ M k := hb k (q₀ + q)
      _ ≤ C k * ((1 + ‖q₀‖) * (1 + ‖q‖)) ^ M k := by gcongr
      _ = C k * (1 + ‖q₀‖) ^ M k * (1 + ‖q‖) ^ M k := by rw [mul_pow]; ring
  let V_sh : Set (E' × ℝ) := (fun q ↦ q₀ + q) ⁻¹' V
  have hV_sh : IsOpen V_sh := hV.preimage (continuous_const.add continuous_id)
  have hFV_sh : tsupport (F_sh : E' × ℝ → ℂ) ∪ {0} ⊆ V_sh := by
    rintro q (hq | h0)
    · have hmem : q₀ + q ∈ tsupport (F : E' × ℝ → ℂ) := by
        by_contra hnot
        have hev : (F_sh : E' × ℝ → ℂ) =ᶠ[𝓝 q] 0 := by
          filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually
            (notMem_tsupport_iff_eventuallyEq.mp hnot)] with r hr
          simpa [F_sh, SchwartzMap.compCLMOfAntilipschitz_apply] using hr
        exact notMem_tsupport_iff_eventuallyEq.mpr hev hq
      exact hFV (Or.inl hmem)
    · rw [mem_singleton_iff] at h0
      subst h0
      simpa [V_sh] using hFV (Or.inr rfl)
  have hfderiv_Φ_sh : ∀ q : E' × ℝ, fderiv ℝ Φ_sh q = fderiv ℝ Φ (q₀ + q) := by
    intro q
    have hd : DifferentiableAt ℝ Φ (q₀ + q) :=
      (hΦ.1.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)
    have hc := HasFDerivAt.comp q hd.hasFDerivAt ((hasFDerivAt_id q).const_add q₀)
    simpa [Φ_sh, Function.comp_def] using hc.fderiv
  have hfderiv_Φ₀_sh : ∀ x' : E',
      fderiv ℝ (fun y' : E' ↦ Φ_sh (y', 0)) x' =
        fderiv ℝ (fun y' : E' ↦ Φ (y', q₀.2)) (q₀.1 + x') := by
    intro x'
    have hcd : ContDiff ℝ ∞ (fun y' : E' ↦ Φ (y', q₀.2)) :=
      hΦ.1.comp (contDiff_id.prodMk contDiff_const)
    have hd : DifferentiableAt ℝ (fun y' : E' ↦ Φ (y', q₀.2)) (q₀.1 + x') :=
      (hcd.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)
    have hc := HasFDerivAt.comp x' hd.hasFDerivAt ((hasFDerivAt_id x').const_add q₀.1)
    have heq : (fun y' : E' ↦ Φ_sh (y', 0)) =
        (fun y' : E' ↦ Φ (y', q₀.2)) ∘ (fun y' : E' ↦ q₀.1 + y') := by
      ext y'; simp [Φ_sh, Prod.add_def]
    rw [heq]
    exact hc.fderiv
  have hfderiv2_Φ₀_sh :
      fderiv ℝ (fderiv ℝ (fun y' : E' ↦ Φ_sh (y', 0))) 0 =
        fderiv ℝ (fderiv ℝ (fun y' : E' ↦ Φ (y', q₀.2))) q₀.1 := by
    rw [funext hfderiv_Φ₀_sh]
    have hcd : ContDiff ℝ ∞ (fderiv ℝ (fun y' : E' ↦ Φ (y', q₀.2))) :=
      (hΦ.1.comp (contDiff_id.prodMk contDiff_const)).fderiv_right
        (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
    have hd : DifferentiableAt ℝ (fderiv ℝ (fun y' : E' ↦ Φ (y', q₀.2))) (q₀.1 + 0) :=
      (hcd.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)
    have hc := HasFDerivAt.comp (0 : E') hd.hasFDerivAt ((hasFDerivAt_id (0 : E')).const_add q₀.1)
    simpa [Function.comp_def] using hc.fderiv
  have hhess_det_eq :
      hessianDet (fun y' : E' ↦ Φ_sh (y', 0)) 0 =
        hessianDet (fun y' : E' ↦ Φ (y', q₀.2)) q₀.1 := by
    rw [hessianDet_def, hessianDet_def, hessianOp_congr_sndFDeriv hfderiv2_Φ₀_sh]
  have hhess_sig_eq :
      hessianSignature (fun y' : E' ↦ Φ_sh (y', 0)) 0 =
        hessianSignature (fun y' : E' ↦ Φ (y', q₀.2)) q₀.1 :=
    hessianSignature_congr_sndFDeriv hfderiv2_Φ₀_sh
  have hderiv_y_eq :
      deriv (fun t : ℝ ↦ Φ_sh (0, t)) 0 = deriv (fun t : ℝ ↦ Φ (q₀.1, t)) q₀.2 := by
    have hcd : ContDiff ℝ ∞ (fun t : ℝ ↦ Φ (q₀.1, t)) :=
      hΦ.1.comp (contDiff_const.prodMk contDiff_id)
    have hd : DifferentiableAt ℝ (fun t : ℝ ↦ Φ (q₀.1, t)) (q₀.2 + 0) :=
      (hcd.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)
    have hc := HasDerivAt.comp (0 : ℝ) hd.hasDerivAt ((hasDerivAt_id (0 : ℝ)).const_add q₀.2)
    have heq : (fun t : ℝ ↦ Φ_sh (0, t)) =
        (fun t : ℝ ↦ Φ (q₀.1, t)) ∘ (fun t : ℝ ↦ q₀.2 + t) := by
      ext t; simp [Φ_sh, Prod.add_def]
    rw [heq]
    simpa using hc.deriv
  have hbase := pvStationaryPhase_asymp F_sh hF_sh_supp hΦ_sh hV_sh hFV_sh
    (fun q hq ↦ by rw [hfderiv_Φ_sh q]; exact hfd_ne (q₀ + q) hq)
    (fun x' hx' hne ↦ by
      simp only [gradient, hfderiv_Φ₀_sh x']
      apply hgrad'_ne (q₀.1 + x') (by simpa [V_sh, Prod.add_def] using hx')
      intro h0
      apply hne
      simpa using congrArg (fun u : E' ↦ -q₀.1 + u) h0)
    (by
      simp only [gradient, hfderiv_Φ₀_sh 0, add_zero]
      exact hgrad'_0)
    (by
      rw [hfderiv2_Φ₀_sh]
      exact hhess'_nondeg)
  refine hbase.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  rw [hderiv_y_eq, hhess_det_eq, hhess_sig_eq]
  simp only [F_sh, Φ_sh, SchwartzMap.compCLMOfAntilipschitz_apply, Function.comp_apply, add_zero]

end Lemma4Corollaries

end Papers.arxiv_2210_17413
