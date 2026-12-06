module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishant Shah, Kalpesh Bharvad, Dipsha
   Bhadrecha, Aashi Maratha, Jaita Sharma, Dhanesh Patel, "T-Controllability of Evolution
   Systems having Non-instantaneous Impulses", arXiv:2202.06267,
   https://arxiv.org/abs/2202.06267. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06267.System
public import TauCeti.Analysis.Semigroups.GrowthBound

import PaperLib.Analysis.ODE.LebesgueGronwall
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Subinterval Duhamel Formula, Feedback Controls, and Grönwall Estimates

Subinterval variation-of-constants identity, explicit trajectory-tracking feedback controls, and
single-subinterval Grönwall estimates for non-instantaneous impulsive semilinear evolution systems.

## Main declarations

* `Papers.arxiv_2202_06267.duhamel_eq_of_hasDerivWithinAt`: Duhamel variation-of-constants
  identity on `[a, b]` for classical inhomogeneous trajectories of a `C₀`-semigroup.
* `Papers.arxiv_2202_06267.IsImpulsiveClassicalSolution.isImpulsiveMildSolution`,
  `IsImpulsiveClassicalSolutionNonlocal.isImpulsiveMildSolutionNonlocal`: classical impulsive
  solutions are mild solutions.
* `Papers.arxiv_2202_06267.feedbackControl₁`, `feedbackControl₂`: explicit trajectory-tracking
  feedback controls `W₁ = u' - A u - F(·, u)` and `W₂ = u' - A u - G(·, u)` realizing an
  admissible trajectory `u` as a mild solution.
* `Papers.arxiv_2202_06267.exists_norm_realOperator_le_on_Icc`: uniform semigroup operator-norm
  bound on `[0, T₀]`.
* `Papers.arxiv_2202_06267.norm_sub_le_add_integral_of_duhamel_sub`,
  `norm_sub_le_mul_exp_of_integral_ineq`: subinterval difference Duhamel bound and continuous
  Grönwall estimate.

## Source correspondence

* `main.tex` (`arXiv:2202.06267v1`):
  - Section 3: feedback controls and subinterval Grönwall argument
  - Section 4: nonlocal feedback reduction and subinterval estimates
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2202_06267

open TauCeti.Semigroups

section SubintervalAnalysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Subinterval Duhamel variation-of-constants identity.** If `x` is continuous on `[a, b]`,
takes values in `S.domain`, and satisfies `HasDerivWithinAt x (A (x s) + f s) (Set.Icc a b) s`
for every `s ∈ [a, b]` with `f` continuous on `[a, b]`, then for all `τ ∈ [a, b]`,
`x τ = S.realOperator (τ - a) (x a) + ∫ ζ in a..τ, S.realOperator (τ - ζ) (f ζ)`. -/
theorem duhamel_eq_of_hasDerivWithinAt [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {a b : ℝ} {x f : ℝ → X}
    (hf : ContinuousOn f (Set.Icc a b)) (hx_cont : ContinuousOn x (Set.Icc a b))
    (hderiv : ∀ s ∈ Set.Icc a b, ∃ hs : x s ∈ S.domain,
      HasDerivWithinAt x (S.generator ⟨x s, S.generator_domain.symm ▸ hs⟩ + f s)
        (Set.Icc a b) s)
    {τ : ℝ} (hτ : τ ∈ Set.Icc a b) :
    x τ = S.realOperator (τ - a) (x a) + ∫ ζ in a..τ, S.realOperator (τ - ζ) (f ζ) := by
  rcases hτ.1.eq_or_lt with rfl | haτ
  · simp
  let g : ℝ → X := fun s ↦ S.realOperator (τ - s) (x s)
  have hg_cont : ContinuousOn g (Set.Icc a τ) :=
    S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      (hx_cont.mono (Set.Icc_subset_Icc_right hτ.2))
  have hg_deriv : ∀ s ∈ Set.Ioo a τ, HasDerivWithinAt g (S.realOperator (τ - s) (f s))
      (Set.Ioi s) s := fun s hs ↦ by
    have hsab : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.le.trans hτ.2⟩
    obtain ⟨hdom, hdx⟩ := hderiv s hsab
    have hτs : 0 < τ - s := sub_pos.mpr hs.2
    have hfull := S.realOperator_hasDerivWithinAt_Ici ⟨x s, hdom⟩ hτs.le
    rw [S.realOperator_generator_map ⟨x s, hdom⟩] at hfull
    have hback : HasDerivWithinAt (fun r ↦ S.realOperator (τ - r) (x s))
        (-S.realOperator (τ - s) (S.generator ⟨x s, S.generator_domain.symm ▸ hdom⟩))
        (Set.Ioi s) s :=
      (((hfull.hasDerivAt (Ici_mem_nhds hτs)).comp_const_sub τ s).hasDerivWithinAt).mono
        Ioi_subset_Ici_self
    have hIoo_sub : Set.Ioo s τ ⊆ Set.Icc a b :=
      fun r hr ↦ ⟨hs.1.le.trans hr.1.le, hr.2.le.trans hτ.2⟩
    have hquot : HasDerivWithinAt x
        (S.generator ⟨x s, S.generator_domain.symm ▸ hdom⟩ + f s) (Set.Ioi s) s :=
      (hdx.mono hIoo_sub).mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT hs.2)
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (lt_irrefl s)]
      at hquot hback ⊢
    have htime : Tendsto (fun r : ℝ ↦ τ - r) (𝓝[Set.Ioi s] s) (𝓝 (τ - s)) :=
      ((continuous_sub_left τ).tendsto s).mono_left nhdsWithin_le_nhds
    have hlim := S.tendsto_realOperator_apply htime hquot
    have hsum := hlim.add hback
    rw [map_add, add_neg_cancel_comm] at hsum
    refine hsum.congr fun r ↦ ?_
    simp only [g, slope_def_module, map_smul, map_sub, smul_sub]
    abel
  have hint : IntervalIntegrable (fun ζ ↦ S.realOperator (τ - ζ) (f ζ)) volume a τ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le haτ.le]
    exact S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      (hf.mono (Set.Icc_subset_Icc_right hτ.2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le haτ.le hg_cont
    hg_deriv hint
  have hgτ : g τ = x τ := by simp [g]
  have hga : g a = S.realOperator (τ - a) (x a) := rfl
  rw [hgτ, hga] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- Every impulsive classical solution (`IsImpulsiveClassicalSolution`) is an impulsive mild
solution (`IsImpulsiveMildSolution`). -/
theorem IsImpulsiveClassicalSolution.isImpulsiveMildSolution
    {S : StronglyContinuousSemigroup X} {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} {W₁ W₂ : ℝ → X} {x₀ : X} {x : ℝ → X}
    (hp : IsImpulsePartition T₀ p s t)
    (hF : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hW : IsPiecewiseContinuousControl p s t W₁ W₂)
    (hx : IsImpulsiveClassicalSolution S F G T₀ p s t W₁ W₂ x₀ x) :
    IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ x := by
  rw [isImpulsiveClassicalSolution_iff] at hx
  rw [isPiecewiseContinuousControl_iff] at hW
  rw [isImpulsiveMildSolution_iff]
  obtain ⟨hcomp, hx_cont, hx0, hFsol, hGsol⟩ := hx
  refine ⟨hcomp, hx_cont, hx0, fun k hk τ hτ ↦ ?_, fun k hk1 hkp τ hτ ↦ ?_⟩
  · have hsub := hp.Icc_F_subset_Icc hk
    have hf_cont : ContinuousOn (fun ζ ↦ F ζ (x ζ) + W₁ ζ) (Set.Icc (s k) (t (k + 1))) :=
      (hF.comp (continuousOn_id.prodMk (hx_cont.mono hsub)) fun ζ hζ ↦
        ⟨hsub hζ, trivial⟩).add (hW.1 k hk)
    obtain ⟨x', _, hx'⟩ := hFsol k hk
    exact duhamel_eq_of_hasDerivWithinAt S hf_cont (hx_cont.mono hsub) (fun ζ hζ ↦ by
      obtain ⟨hdom, hd, heq⟩ := hx' ζ hζ
      exact ⟨hdom, by rwa [heq, add_assoc] at hd⟩) hτ
  · have hsub := hp.Icc_G_subset_Icc hk1 hkp
    have hg_cont : ContinuousOn (fun ζ ↦ G ζ (x ζ) + W₂ ζ) (Set.Icc (t k) (s k)) :=
      (hG.comp (continuousOn_id.prodMk (hx_cont.mono hsub)) fun ζ hζ ↦
        ⟨hsub hζ, trivial⟩).add (hW.2 k hk1 hkp)
    obtain ⟨x', _, hx'⟩ := hGsol k hk1 hkp
    exact duhamel_eq_of_hasDerivWithinAt S hg_cont (hx_cont.mono hsub) (fun ζ hζ ↦ by
      obtain ⟨hdom, hd, heq⟩ := hx' ζ hζ
      exact ⟨hdom, by rwa [heq, add_assoc] at hd⟩) hτ

/-- Every nonlocal impulsive classical solution (`IsImpulsiveClassicalSolutionNonlocal`) is a
nonlocal impulsive mild solution (`IsImpulsiveMildSolutionNonlocal`). -/
theorem IsImpulsiveClassicalSolutionNonlocal.isImpulsiveMildSolutionNonlocal
    {S : StronglyContinuousSemigroup X} {F G : ℝ → X → X}
    {T₀ : ℝ} {h : C(Set.Icc (0 : ℝ) T₀, X) → X} {p : ℕ} {s t : ℕ → ℝ}
    {W₁ W₂ : ℝ → X} {x : ℝ → X}
    (hp : IsImpulsePartition T₀ p s t)
    (hF : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hW : IsPiecewiseContinuousControl p s t W₁ W₂)
    (hx : IsImpulsiveClassicalSolutionNonlocal S F G T₀ h p s t W₁ W₂ x) :
    IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ x := by
  rw [isImpulsiveClassicalSolutionNonlocal_iff] at hx
  rw [isImpulsiveMildSolutionNonlocal_iff]
  obtain ⟨hx_cont, hcl⟩ := hx
  exact ⟨hx_cont, hcl.isImpulsiveMildSolution hp hF hG hW⟩

/-- Explicit trajectory-tracking control `W₁(τ) = u'(τ) - A u(τ) - F(τ, u(τ))` on the
`F`-active subintervals `[s k, t (k + 1)]` (`k ≤ p`). -/
@[nolint defsWithUnderscore]
def feedbackControl₁ (S : StronglyContinuousSemigroup X) (F : ℝ → X → X)
    (p : ℕ) (s t : ℕ → ℝ) (u : ℝ → X) (τ : ℝ) : X := by
  classical
  exact if h : ∃ k ≤ p, τ ∈ Set.Icc (s k) (t (k + 1)) then
    let k := h.choose
    let hsub := Set.Icc (s k) (t (k + 1))
    if hdom : u τ ∈ S.domain then
      derivWithin u hsub τ - S.generator ⟨u τ, S.generator_domain.symm ▸ hdom⟩ - F τ (u τ)
    else 0
  else 0

/-- Explicit trajectory-tracking control `W₂(τ) = u'(τ) - A u(τ) - G(τ, u(τ))` on the
`G`-active subintervals `[t k, s k]` (`1 ≤ k ≤ p`). -/
@[nolint defsWithUnderscore]
def feedbackControl₂ (S : StronglyContinuousSemigroup X) (G : ℝ → X → X)
    (p : ℕ) (s t : ℕ → ℝ) (u : ℝ → X) (τ : ℝ) : X := by
  classical
  exact if h : ∃ k, 1 ≤ k ∧ k ≤ p ∧ τ ∈ Set.Icc (t k) (s k) then
    let k := h.choose
    let hsub := Set.Icc (t k) (s k)
    if hdom : u τ ∈ S.domain then
      derivWithin u hsub τ - S.generator ⟨u τ, S.generator_domain.symm ▸ hdom⟩ - G τ (u τ)
    else 0
  else 0

/-- Pointwise formula for `feedbackControl₁` on `[s k, t (k + 1)]` (`k ≤ p`) given a subinterval
derivative `u'` and generator value `Au`. -/
theorem feedbackControl₁_apply_of_mem {S : StronglyContinuousSemigroup X} {F : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    {u : ℝ → X} {k : ℕ} (hk : k ≤ p) {τ : ℝ} (hτ : τ ∈ Set.Icc (s k) (t (k + 1)))
    {u' Au : X} (hdom : u τ ∈ S.domain)
    (hd : HasDerivWithinAt u u' (Set.Icc (s k) (t (k + 1))) τ)
    (hA : Au = S.generator ⟨u τ, S.generator_domain.symm ▸ hdom⟩) :
    feedbackControl₁ S F p s t u τ = u' - Au - F τ (u τ) := by
  unfold feedbackControl₁
  split_ifs with hex
  · dsimp only
    have hj_eq : hex.choose = k := by
      by_contra hne
      exact Set.disjoint_left.mp (hp.disjoint_Icc_F hk hex.choose_spec.1 (Ne.symm hne)) hτ
        hex.choose_spec.2
    have hderiv_eq : derivWithin u (Set.Icc (s hex.choose) (t (hex.choose + 1))) τ = u' := by
      rw [hj_eq]
      exact hd.derivWithin (uniqueDiffOn_Icc (hp.s_lt_t k hk) τ hτ)
    rw [hderiv_eq, hA]
  · exact absurd ⟨k, hk, hτ⟩ hex

/-- Pointwise formula for `feedbackControl₂` on `[t k, s k]` (`1 ≤ k ≤ p`) given a subinterval
derivative `u'` and generator value `Au`. -/
theorem feedbackControl₂_apply_of_mem {S : StronglyContinuousSemigroup X} {G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    {u : ℝ → X} {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p) {τ : ℝ} (hτ : τ ∈ Set.Icc (t k) (s k))
    {u' Au : X} (hdom : u τ ∈ S.domain)
    (hd : HasDerivWithinAt u u' (Set.Icc (t k) (s k)) τ)
    (hA : Au = S.generator ⟨u τ, S.generator_domain.symm ▸ hdom⟩) :
    feedbackControl₂ S G p s t u τ = u' - Au - G τ (u τ) := by
  unfold feedbackControl₂
  split_ifs with hex
  · dsimp only
    have hj_eq : hex.choose = k := by
      by_contra hne
      exact Set.disjoint_left.mp
        (hp.disjoint_Icc_G hk1 hkp hex.choose_spec.1 hex.choose_spec.2.1 (Ne.symm hne)) hτ
        hex.choose_spec.2.2
    have hderiv_eq : derivWithin u (Set.Icc (t hex.choose) (s hex.choose)) τ = u' := by
      rw [hj_eq]
      exact hd.derivWithin (uniqueDiffOn_Icc (hp.t_lt_s k hk1 hkp) τ hτ)
    rw [hderiv_eq, hA]
  · exact absurd ⟨k, hk1, hkp, hτ⟩ hex

/-- The feedback controls `(feedbackControl₁, feedbackControl₂)` associated with an admissible
trajectory `u` satisfy `IsPiecewiseContinuousControl`. -/
theorem isPiecewiseContinuousControl_feedback
    {S : StronglyContinuousSemigroup X} {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (hF : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {x₀ x₁ : X} {u : ℝ → X} (hu : IsAdmissibleTrajectory S T₀ p s t x₀ x₁ u) :
    IsPiecewiseContinuousControl p s t (feedbackControl₁ S F p s t u)
      (feedbackControl₂ S G p s t u) := by
  rw [isAdmissibleTrajectory_iff] at hu
  rw [isPiecewiseContinuousControl_iff]
  refine ⟨fun k hk ↦ ?_, fun k hk1 hkp ↦ ?_⟩
  · obtain ⟨u', hu'_cont, Au, hAu_cont, hderiv⟩ := hu.2.2.2.1 k hk
    have hsub := hp.Icc_F_subset_Icc hk
    have hFu : ContinuousOn (fun τ ↦ F τ (u τ)) (Set.Icc (s k) (t (k + 1))) :=
      hF.comp (continuousOn_id.prodMk (hu.1.mono hsub)) fun _ hτ ↦ ⟨hsub hτ, trivial⟩
    refine ((hu'_cont.sub hAu_cont).sub hFu).congr fun τ hτ ↦ ?_
    obtain ⟨hdom, hd, hA⟩ := hderiv τ hτ
    exact feedbackControl₁_apply_of_mem hp hk hτ hdom hd hA
  · obtain ⟨u', hu'_cont, Au, hAu_cont, hderiv⟩ := hu.2.2.2.2 k hk1 hkp
    have hsub := hp.Icc_G_subset_Icc hk1 hkp
    have hGu : ContinuousOn (fun τ ↦ G τ (u τ)) (Set.Icc (t k) (s k)) :=
      hG.comp (continuousOn_id.prodMk (hu.1.mono hsub)) fun _ hτ ↦ ⟨hsub hτ, trivial⟩
    refine ((hu'_cont.sub hAu_cont).sub hGu).congr fun τ hτ ↦ ?_
    obtain ⟨hdom, hd, hA⟩ := hderiv τ hτ
    exact feedbackControl₂_apply_of_mem hp hk1 hkp hτ hdom hd hA

/-- Every admissible trajectory `u` is an impulsive mild solution of the classical system under its
explicit feedback controls `(feedbackControl₁, feedbackControl₂)`. -/
theorem isImpulsiveMildSolution_feedback [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (hF : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {x₀ x₁ : X} {u : ℝ → X} (hu : IsAdmissibleTrajectory S T₀ p s t x₀ x₁ u) :
    IsImpulsiveMildSolution S F G T₀ p s t (feedbackControl₁ S F p s t u)
      (feedbackControl₂ S G p s t u) x₀ u := by
  have hW := isPiecewiseContinuousControl_feedback hp hF hG hu
  rw [isAdmissibleTrajectory_iff] at hu
  refine IsImpulsiveClassicalSolution.isImpulsiveMildSolution hp hF hG hW ?_
  rw [isImpulsiveClassicalSolution_iff]
  refine ⟨inferInstance, hu.1, hu.2.1, fun k hk ↦ ?_, fun k hk1 hkp ↦ ?_⟩
  · obtain ⟨u', hu'_cont, Au, _, hderiv⟩ := hu.2.2.2.1 k hk
    refine ⟨u', hu'_cont, fun τ hτ ↦ ?_⟩
    obtain ⟨hdom, hd, hA⟩ := hderiv τ hτ
    refine ⟨hdom, hd, ?_⟩
    have hfb := feedbackControl₁_apply_of_mem (F := F) hp hk hτ hdom hd hA
    rw [hfb, ← hA]
    abel
  · obtain ⟨u', hu'_cont, Au, _, hderiv⟩ := hu.2.2.2.2 k hk1 hkp
    refine ⟨u', hu'_cont, fun τ hτ ↦ ?_⟩
    obtain ⟨hdom, hd, hA⟩ := hderiv τ hτ
    refine ⟨hdom, hd, ?_⟩
    have hfb := feedbackControl₂_apply_of_mem (G := G) hp hk1 hkp hτ hdom hd hA
    rw [hfb, ← hA]
    abel

/-- Every admissible nonlocal trajectory `u` is an impulsive mild solution of the nonlocal system
under its explicit feedback controls `(feedbackControl₁, feedbackControl₂)`. -/
theorem isImpulsiveMildSolutionNonlocal_feedback [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {F G : ℝ → X → X}
    {T₀ : ℝ} {h : C(Set.Icc (0 : ℝ) T₀, X) → X} {p : ℕ} {s t : ℕ → ℝ}
    (hp : IsImpulsePartition T₀ p s t)
    (hF : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {x₁ : X} {u : ℝ → X} (hu : IsAdmissibleTrajectoryNonlocal S T₀ h p s t x₁ u) :
    IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t (feedbackControl₁ S F p s t u)
      (feedbackControl₂ S G p s t u) u := by
  rw [isAdmissibleTrajectoryNonlocal_iff] at hu
  rw [isImpulsiveMildSolutionNonlocal_iff]
  obtain ⟨hu_cont, hu_adm⟩ := hu
  exact ⟨hu_cont, isImpulsiveMildSolution_feedback hp hF hG hu_adm⟩

/-- On a Banach space `X`, every `C₀`-semigroup `S` admits a uniform operator-norm bound
`1 ≤ M` and `∀ τ ∈ [0, T₀], ‖S.realOperator τ‖ ≤ M` on any bounded interval `[0, T₀]`. -/
theorem exists_norm_realOperator_le_on_Icc [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ τ ∈ Set.Icc 0 T₀, ‖S.realOperator τ‖ ≤ M := by
  obtain ⟨ω, M₀, hb⟩ := S.existsGrowthBound
  refine ⟨M₀ * Real.exp (max ω 0 * T₀), ?_, fun τ hτ ↦
    hb.norm_le_mul_exp_max_zero_mul_of_le hτ.1 hτ.2⟩
  exact one_le_mul_of_one_le_of_one_le hb.one_le
    (Real.one_le_exp (mul_nonneg (le_max_right ω 0) hT₀))

/-- Subinterval integral inequality for the difference of two Duhamel trajectories sharing the
same control: if `x` and `u` solve the same inhomogeneous Duhamel equation with forcing `H` on
`[a, b]`, `‖S.realOperator r‖ ≤ M` on `[0, b - a]`, and `H` is Lipschitz with constant `L` along
`(x, u)` on `[a, b]`, then `‖x τ - u τ‖ ≤ M * ‖x a - u a‖ + (M * L) * ∫ ζ in a..τ, ‖x ζ - u ζ‖`. -/
theorem norm_sub_le_add_integral_of_duhamel_sub [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {a b : ℝ}
    {H : ℝ → X → X} {W x u : ℝ → X}
    (hx_cont : ContinuousOn x (Set.Icc a b)) (hu_cont : ContinuousOn u (Set.Icc a b))
    (hH_cont : ContinuousOn (fun p : ℝ × X ↦ H p.1 p.2) (Set.Icc a b ×ˢ Set.univ))
    {M L : ℝ} (hM : 0 ≤ M)
    (hS_bound : ∀ r ∈ Set.Icc 0 (b - a), ‖S.realOperator r‖ ≤ M)
    (hH_lip : ∀ ζ ∈ Set.Icc a b, ‖H ζ (x ζ) - H ζ (u ζ)‖ ≤ L * ‖x ζ - u ζ‖)
    (hx_duh : ∀ τ ∈ Set.Icc a b,
      x τ = S.realOperator (τ - a) (x a) + ∫ ζ in a..τ, S.realOperator (τ - ζ) (H ζ (x ζ) + W ζ))
    (hu_duh : ∀ τ ∈ Set.Icc a b,
      u τ = S.realOperator (τ - a) (u a) + ∫ ζ in a..τ, S.realOperator (τ - ζ) (H ζ (u ζ) + W ζ))
    (hW_cont : ContinuousOn W (Set.Icc a b))
    {τ : ℝ} (hτ : τ ∈ Set.Icc a b) :
    ‖x τ - u τ‖ ≤ M * ‖x a - u a‖ + (M * L) * ∫ ζ in a..τ, ‖x ζ - u ζ‖ := by
  have haτ : a ≤ τ := hτ.1
  have hsub : Set.Icc a τ ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hτ.2
  have hHx_cont : ContinuousOn (fun ζ ↦ H ζ (x ζ) + W ζ) (Set.Icc a τ) :=
    ((hH_cont.comp (continuousOn_id.prodMk hx_cont) fun _ hζ ↦ ⟨hζ, trivial⟩).add hW_cont).mono
      hsub
  have hHu_cont : ContinuousOn (fun ζ ↦ H ζ (u ζ) + W ζ) (Set.Icc a τ) :=
    ((hH_cont.comp (continuousOn_id.prodMk hu_cont) fun _ hζ ↦ ⟨hζ, trivial⟩).add hW_cont).mono
      hsub
  have hint_x : IntervalIntegrable (fun ζ ↦ S.realOperator (τ - ζ) (H ζ (x ζ) + W ζ))
      volume a τ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le haτ]
    exact S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      hHx_cont
  have hint_u : IntervalIntegrable (fun ζ ↦ S.realOperator (τ - ζ) (H ζ (u ζ) + W ζ))
      volume a τ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le haτ]
    exact S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      hHu_cont
  have hdiff : x τ - u τ = S.realOperator (τ - a) (x a - u a) +
      ∫ ζ in a..τ, S.realOperator (τ - ζ) (H ζ (x ζ) - H ζ (u ζ)) := by
    rw [hx_duh τ hτ, hu_duh τ hτ, map_sub]
    have hsub_int : (∫ ζ in a..τ, S.realOperator (τ - ζ) (H ζ (x ζ) + W ζ)) -
        (∫ ζ in a..τ, S.realOperator (τ - ζ) (H ζ (u ζ) + W ζ)) =
        ∫ ζ in a..τ, S.realOperator (τ - ζ) (H ζ (x ζ) - H ζ (u ζ)) := by
      rw [← intervalIntegral.integral_sub hint_x hint_u]
      refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
      rw [← map_sub]
      congr 1
      abel
    calc (S.realOperator (τ - a) (x a) +
          ∫ ζ in a..τ, S.realOperator (τ - ζ) (H ζ (x ζ) + W ζ)) -
        (S.realOperator (τ - a) (u a) +
          ∫ ζ in a..τ, S.realOperator (τ - ζ) (H ζ (u ζ) + W ζ))
        = (S.realOperator (τ - a) (x a) - S.realOperator (τ - a) (u a)) +
          ((∫ ζ in a..τ, S.realOperator (τ - ζ) (H ζ (x ζ) + W ζ)) -
            ∫ ζ in a..τ, S.realOperator (τ - ζ) (H ζ (u ζ) + W ζ)) := by abel
      _ = S.realOperator (τ - a) (x a) - S.realOperator (τ - a) (u a) +
          ∫ ζ in a..τ, S.realOperator (τ - ζ) (H ζ (x ζ) - H ζ (u ζ)) := by rw [hsub_int]
  have h1 : ‖S.realOperator (τ - a) (x a - u a)‖ ≤ M * ‖x a - u a‖ :=
    ((S.realOperator (τ - a)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right
        (hS_bound (τ - a) ⟨sub_nonneg.mpr hτ.1, sub_le_sub_right hτ.2 a⟩) (norm_nonneg _))
  have hint_diff : IntervalIntegrable
      (fun ζ ↦ ‖S.realOperator (τ - ζ) (H ζ (x ζ) - H ζ (u ζ))‖) volume a τ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le haτ]
    have hcont_sub : ContinuousOn (fun ζ ↦ H ζ (x ζ) - H ζ (u ζ)) (Set.Icc a τ) :=
      ((hH_cont.comp (continuousOn_id.prodMk hx_cont) fun _ hζ ↦ ⟨hζ, trivial⟩).sub
        (hH_cont.comp (continuousOn_id.prodMk hu_cont) fun _ hζ ↦ ⟨hζ, trivial⟩)).mono hsub
    exact (S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      hcont_sub).norm
  have hint_rhs : IntervalIntegrable (fun ζ ↦ (M * L) * ‖x ζ - u ζ‖) volume a τ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le haτ]
    exact continuousOn_const.mul ((hx_cont.sub hu_cont).mono hsub).norm
  have h2 : ‖∫ ζ in a..τ, S.realOperator (τ - ζ) (H ζ (x ζ) - H ζ (u ζ))‖ ≤
      (M * L) * ∫ ζ in a..τ, ‖x ζ - u ζ‖ := by
    calc ‖∫ ζ in a..τ, S.realOperator (τ - ζ) (H ζ (x ζ) - H ζ (u ζ))‖
        ≤ ∫ ζ in a..τ, ‖S.realOperator (τ - ζ) (H ζ (x ζ) - H ζ (u ζ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm haτ
      _ ≤ ∫ ζ in a..τ, (M * L) * ‖x ζ - u ζ‖ := by
            refine intervalIntegral.integral_mono_on haτ hint_diff hint_rhs fun ζ hζ ↦ ?_
            have hζab : ζ ∈ Set.Icc a b := hsub hζ
            have hSζ : ‖S.realOperator (τ - ζ)‖ ≤ M :=
              hS_bound (τ - ζ) ⟨sub_nonneg.mpr hζ.2, by linarith [hτ.2, hζ.1]⟩
            calc ‖S.realOperator (τ - ζ) (H ζ (x ζ) - H ζ (u ζ))‖
                ≤ ‖S.realOperator (τ - ζ)‖ * ‖H ζ (x ζ) - H ζ (u ζ)‖ :=
                    (S.realOperator _).le_opNorm _
              _ ≤ M * (L * ‖x ζ - u ζ‖) :=
                    mul_le_mul hSζ (hH_lip ζ hζab) (norm_nonneg _) hM
              _ = (M * L) * ‖x ζ - u ζ‖ := (mul_assoc _ _ _).symm
      _ = (M * L) * ∫ ζ in a..τ, ‖x ζ - u ζ‖ := intervalIntegral.integral_const_mul _ _
  rw [hdiff]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

omit [NormedSpace ℝ X] in
/-- **Single-subinterval Grönwall inequality for Duhamel differences.** If `x, u` are continuous on
`[a, b]` and satisfy `‖x τ - u τ‖ ≤ C + (M * L) * ∫ ζ in a..τ, ‖x ζ - u ζ‖` for all `τ ∈ [a, b]`
with `C ≥ 0`, `M ≥ 0`, `L ≥ 0`, then `‖x τ - u τ‖ ≤ C * Real.exp (M * L * (τ - a))` for all
`τ ∈ [a, b]`. -/
theorem norm_sub_le_mul_exp_of_integral_ineq {x u : ℝ → X} {a b C M L : ℝ} (hab : a ≤ b)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hx_cont : ContinuousOn x (Set.Icc a b)) (hu_cont : ContinuousOn u (Set.Icc a b))
    (hineq : ∀ τ ∈ Set.Icc a b, ‖x τ - u τ‖ ≤ C + (M * L) * ∫ ζ in a..τ, ‖x ζ - u ζ‖) :
    ∀ τ ∈ Set.Icc a b, ‖x τ - u τ‖ ≤ C * Real.exp (M * L * (τ - a)) := by
  intro τ hτ
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hτa : τ = a := le_antisymm hτ.2 hτ.1
    subst hτa
    have h0 := hineq τ ⟨le_rfl, le_rfl⟩
    simp only [intervalIntegral.integral_same, mul_zero, add_zero, sub_self, Real.exp_zero,
      mul_one] at h0 ⊢
    exact h0
  let y : ℝ → ℝ := fun r ↦ ‖x r - u r‖
  let w : ℝ → ℝ := fun _ ↦ M * L
  have hy_cont : ContinuousOn y (Set.Icc a b) := (hx_cont.sub hu_cont).norm
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  have hy_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo a b)] y :=
    ae_of_all _ fun _ ↦ norm_nonneg _
  have hy_bdd : ∃ K, ∀ᵐ r ∂volume.restrict (Set.Ioo a b), y r ≤ K :=
    ⟨B, (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB r (Set.Ioo_subset_Icc_self hr))⟩
  have hw_int : IntegrableOn w (Set.Ioo a b) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hineq_ae : ∀ᵐ r ∂volume.restrict (Set.Ioo a b), y r ≤ C + ∫ s in Set.Ioo a r, w s * y s := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
    have h1 := hineq r (Set.Ioo_subset_Icc_self hr)
    rwa [intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul] at h1
  have hae := ae_le_mul_exp_of_ae_le_add_setIntegral hC hy_nn hy_bdd hw_int hineq_ae
  have hae_eval : ∀ᵐ r ∂volume.restrict (Set.Ioo a b),
      y r ≤ C * Real.exp (M * L * (r - a)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with r hr hle
    have hmax : ∀ s, max (w s) 0 = M * L := fun _ ↦ max_eq_left (mul_nonneg hM hL)
    simp_rw [hmax, setIntegral_const, Real.volume_real_Ioo_of_le hr.1.le, smul_eq_mul,
      mul_comm (r - a) (M * L)] at hle
    exact hle
  have hcl : Set.Icc a b ⊆ closure (Set.Ioo a b) := by
    rw [closure_Ioo hab_lt.ne]
  have hrhs_cont : ContinuousOn (fun r ↦ C * Real.exp (M * L * (r - a))) (Set.Icc a b) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))) |>.continuousOn
  have hnull : volume {r ∈ Set.Ioo a b | ¬ y r ≤ C * Real.exp (M * L * (r - a))} = 0 := by
    have hset : {r ∈ Set.Ioo a b | ¬ y r ≤ C * Real.exp (M * L * (r - a))} =
        {r | ¬ y r ≤ C * Real.exp (M * L * (r - a))} ∩ Set.Ioo a b := by
      ext r; exact and_comm
    rw [hset, ← Measure.restrict_apply₀' measurableSet_Ioo.nullMeasurableSet]
    exact ae_iff.mp hae_eval
  have hmem_pt : ∀ n : ℕ, ∃ r ∈ Set.Ioo a b, dist r τ < 1 / ((n : ℝ) + 1) ∧
      y r ≤ C * Real.exp (M * L * (r - a)) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨p, hp_Ioo, hp_ball⟩ := Metric.mem_closure_iff.mp (hcl hτ) (1 / ((n : ℝ) + 1)) hpos
    have hopen : IsOpen (Set.Ioo a b ∩ Metric.ball τ (1 / ((n : ℝ) + 1))) :=
      isOpen_Ioo.inter Metric.isOpen_ball
    have hne : (Set.Ioo a b ∩ Metric.ball τ (1 / ((n : ℝ) + 1))).Nonempty :=
      ⟨p, hp_Ioo, Metric.mem_ball_comm.mp hp_ball⟩
    have hvol : 0 < volume (Set.Ioo a b ∩ Metric.ball τ (1 / ((n : ℝ) + 1))) :=
      hopen.measure_pos volume hne
    have hdiff_ne :
        ((Set.Ioo a b ∩ Metric.ball τ (1 / ((n : ℝ) + 1))) \
          {r ∈ Set.Ioo a b | ¬ y r ≤ C * Real.exp (M * L * (r - a))}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hvol.ne' (measure_mono_null hempty hnull)
    obtain ⟨r, ⟨hr_Ioo, hr_ball⟩, hr_ok⟩ := hdiff_ne
    refine ⟨r, hr_Ioo, hr_ball, ?_⟩
    by_contra hbad
    exact hr_ok ⟨hr_Ioo, hbad⟩
  choose seq hseq_Ioo hseq_dist hseq_le using hmem_pt
  have hseq_lim : Tendsto seq atTop (𝓝 τ) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hseq_dist n).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le
  have hseq_within : Tendsto seq atTop (𝓝[Set.Icc a b] τ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
      (Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hseq_Ioo n))
  exact le_of_tendsto_of_tendsto' ((hy_cont τ hτ).tendsto.comp hseq_within)
    ((hrhs_cont τ hτ).tendsto.comp hseq_within) hseq_le

end SubintervalAnalysis

end Papers.arxiv_2202_06267
