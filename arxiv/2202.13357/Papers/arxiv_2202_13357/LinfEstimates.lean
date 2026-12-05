module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Kopteva, Martin Stynes, "A
   Posteriori Error Analysis for Variable-Coefficient Multiterm Time-Fractional Subdiffusion
   Equations", arXiv:2202.13357, https://arxiv.org/abs/2202.13357, DOI:
   https://doi.org/10.1007/s10915-022-01936-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13357.L2HypergeometricBounds
public import Papers.arxiv_2202_13357.LinfMaxPrinciple

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Section 4 (Part II): $L_\infty(\Omega)$ A Posteriori Error Estimates

Formalizes the $L_\infty(\Omega)$ a posteriori error theorem and corollaries in Section 4
(`\label{sec:Linf}`) of Kopteva and Stynes (`arXiv:2202.13357`, DOI
`10.1007/s10915-022-01936-2`), using `MeasureTheory.eLpNorm · ⊤ (volume.restrict Ω)`:

1. **$L_\infty(\Omega)$ barrier error bounds**: `ellipticPdeResidual`,
   `the_Linf_of_timeLimZeroLipOn`, and `the_Linf` (Section 4 Theorem, `L595–600`).
2. **$L_\infty(\Omega)$ versions of Corollaries 3.3, 3.4, and 3.5** (`L605–607`):
   `cor_LinfBoundEE0_ennreal`, `cor_LinfBoundEE0`, `cor_LinfBoundEE1_ennreal_barrier`,
   `cor_LinfBoundEE1_ennreal`, `cor_LinfBoundEE1_barrier`, `cor_LinfBoundEE1`,
   `cor_LinfBoundEE1_of_alpha_one`, `cor1_Linf`, `cor1_Linf_constCoeff`, and
   `cor1_Linf_of_alpha_one`.

## Main declarations

- `Papers.«arxiv-2202.13357».ellipticPdeResidual`,
  `Papers.«arxiv-2202.13357».the_Linf_of_timeLimZeroLipOn`,
  `Papers.«arxiv-2202.13357».the_Linf`
- `Papers.«arxiv-2202.13357».cor_LinfBoundEE0_ennreal`,
  `Papers.«arxiv-2202.13357».cor_LinfBoundEE0`,
  `Papers.«arxiv-2202.13357».cor_LinfBoundEE1_ennreal_barrier`,
  `Papers.«arxiv-2202.13357».cor_LinfBoundEE1_ennreal`,
  `Papers.«arxiv-2202.13357».cor_LinfBoundEE1_barrier`,
  `Papers.«arxiv-2202.13357».cor_LinfBoundEE1`,
  `Papers.«arxiv-2202.13357».cor_LinfBoundEE1_of_alpha_one`,
  `Papers.«arxiv-2202.13357».cor1_Linf`,
  `Papers.«arxiv-2202.13357».cor1_Linf_constCoeff`,
  `Papers.«arxiv-2202.13357».cor1_Linf_of_alpha_one`

## Source correspondence

* `MultitermL1_apostR3.tex` (`arXiv:2202.13357v2`, `L602–613`):
  Theorem 4.2 on `L602–606` (`the_Linf_of_timeLimZeroLipOn`, `the_Linf`) and `L611–613`
  (`cor_LinfBoundEE0*`, `cor_LinfBoundEE1*`, `cor1_Linf*`).
* See `LinfMaxPrinciple.lean` and `LinfWitnesses.lean` for formalization notes on `L581` and
  `L588–595`.
-/

public section

namespace Papers.arxiv_2202_13357

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

section LinfNormHelpers

private lemma eq_zero_on_closure_of_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X}
    {f : X → ℝ} (hf : ContinuousOn f (closure s)) (hs : ∀ x ∈ s, f x = 0) :
    ∀ x ∈ closure s, f x = 0 := fun x hx ↦ by
  have hne : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact isClosed_singleton.mem_of_tendsto ((hf x hx).mono subset_closure)
    (eventually_nhdsWithin_of_forall hs)

private lemma ofReal_abs_le_eLpNorm_top_of_continuousOn {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ENNReal.ofReal |g x| ≤
      eLpNorm g ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  by_cases htop : eLpNorm g ⊤ μ = ⊤
  · rw [htop]; exact le_top
  · have hle : |g x| ≤ (eLpNorm g ⊤ μ).toReal := by
      by_contra hlt
      push Not at hlt
      let r : ℝ := (eLpNorm g ⊤ μ).toReal
      have hr_eq : ENNReal.ofReal r = eLpNorm g ⊤ μ := ENNReal.ofReal_toReal htop
      let U : Set (EuclideanSpace ℝ (Fin d)) :=
        (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ (fun y ↦ |g y|) ⁻¹' Ioi r
      have hU_open : IsOpen U := hg.norm.isOpen_inter_preimage Ω.isOpen isOpen_Ioi
      have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x, hx, hlt⟩
      have hae : ∀ᵐ y ∂μ, |g y| ≤ r := by
        filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with y hy
        have h1 : ENNReal.ofReal |g y| ≤ ENNReal.ofReal r := by
          rw [hr_eq]
          calc ENNReal.ofReal |g y| = ‖g y‖ₑ := by rw [Real.eNorm_eq_ofReal_abs]
            _ ≤ eLpNormEssSup g μ := hy
            _ ≤ eLpNorm g ⊤ μ := eLpNormEssSup_le_eLpNorm_top
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
      have hnull : volume U = 0 := by
        have hsub : U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ {y | ¬ |g y| ≤ r} :=
          fun y hy ↦ ⟨hy.1, not_le.mpr hy.2⟩
        have hzero := ae_iff.mp hae
        rw [Measure.restrict_apply' Ω.isOpen.measurableSet, inter_comm] at hzero
        exact measure_mono_null hsub hzero
      exact hU_pos.ne' hnull
    calc ENNReal.ofReal |g x| ≤ ENNReal.ofReal (eLpNorm g ⊤ μ).toReal :=
          ENNReal.ofReal_le_ofReal hle
      _ = eLpNorm g ⊤ μ := ENNReal.ofReal_toReal htop

private lemma abs_le_eLpNorm_top_toReal_of_continuousOn {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (htop : eLpNorm g ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    |g x| ≤ (eLpNorm g ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal := by
  have h1 := ENNReal.toReal_mono htop (ofReal_abs_le_eLpNorm_top_of_continuousOn hg hx)
  rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h1

/-- Upper `ENNReal` bound on `eLpNorm g ⊤` on `Ω` from a uniform pointwise bound on `Ω`. -/
theorem eLpNorm_top_le_ofReal_of_forall {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M : ℝ} (hbd : ∀ x ∈ Ω, |g x| ≤ M) :
    eLpNorm g ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤ ENNReal.ofReal M := by
  rw [eLpNorm_exponent_top hg]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  simpa [Real.norm_eq_abs] using hbd x hx

/-- Upper `ℝ` bound on `(eLpNorm g ⊤).toReal` on `Ω` from a uniform pointwise bound on `Ω`. -/
theorem eLpNorm_top_toReal_le_of_forall {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x ∈ Ω, |g x| ≤ M) :
    (eLpNorm g ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ M := by
  have hle := eLpNorm_top_le_ofReal_of_forall hg hbd
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal hM] at h1

/-- Finiteness of `eLpNorm g ⊤` on `Ω` from a uniform pointwise bound on `Ω`. -/
theorem eLpNorm_top_ne_top_of_forall {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {M : ℝ} (hbd : ∀ x ∈ Ω, |g x| ≤ M) :
    eLpNorm g ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eLpNorm_top_le_ofReal_of_forall hg hbd)

end LinfNormHelpers

section LinfPosterioriBounds

/-- Pointwise PDE residual for the explicit second-order elliptic operator `ellipticOp a b c`:
`R_h(x, t) = D_t^{\bar\alpha} u_h(x, t) + \mathcal{L} u_h(x, t) - f(x, t)`. -/
noncomputable def ellipticPdeResidual {m d : ℕ} (α : Fin m → ℝ) (q : Fin m → ℝ → ℝ)
    (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (uh f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  multitermCaputoDeriv α q (uh x) t + ellipticOp a b c (fun y ↦ uh y t) x - f x t

lemma ellipticPdeResidual_def {m d : ℕ} (α : Fin m → ℝ) (q : Fin m → ℝ → ℝ)
    (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (uh f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    ellipticPdeResidual α q a b c uh f = fun x t ↦
      multitermCaputoDeriv α q (uh x) t + ellipticOp a b c (fun y ↦ uh y t) x - f x t := by
  unfold ellipticPdeResidual; rfl

@[simp, grind =] theorem ellipticPdeResidual_apply {m d : ℕ} (α : Fin m → ℝ)
    (q : Fin m → ℝ → ℝ) (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (uh f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ellipticPdeResidual α q a b c uh f x t =
      multitermCaputoDeriv α q (uh x) t + ellipticOp a b c (fun y ↦ uh y t) x - f x t := by
  unfold ellipticPdeResidual; rfl

/-- **$L_\infty(\Omega)$ a posteriori error theorem with discontinuous-at-$0$ barrier**
(Section 4 theorem with Remark L437 barrier regularity): if $\|R_h(\cdot, t)\|_{L_\infty(\Omega)}
\le (D_t^{\bar\alpha} + \lambda)\mathcal{E}(t)$ on $(0, T]$ with $c \ge \lambda \ge 0$, then
$\|(u_h - u)(\cdot, t)\|_{L_\infty(\Omega)} \le \mathcal{E}(t)$ (and pointwise $\lvert u_h(x, t)
- u(x, t)\rvert \le \mathcal{E}(t)$) for all $t \in [0, T]$. -/
theorem the_Linf_of_timeLimZeroLipOn {n d : ℕ} {T : ℝ} (hT : 0 < T)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_nn : ∀ k, ∀ x ∈ Ω, 0 ≤ a k x) {lam : ℝ} (hlam : 0 ≤ lam) (hc_lam : ∀ x ∈ Ω, lam ≤ c x)
    {u uh f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (u x))
    (hu_joint : ContinuousOn (Function.uncurry u) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (huh_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ uh y t) x)
    (huh_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (uh x))
    (huh_joint : ContinuousOn (Function.uncurry uh) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (hinit : ∀ x ∈ Ω, uh x 0 = u x 0)
    (hbdy : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Ioc 0 T, uh x t = u x t)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      multitermCaputoDeriv α q (u x) t + ellipticOp a b c (fun y ↦ u y t) x = f x t)
    (hres_cont : ∀ t ∈ Ioc 0 T,
      ContinuousOn (fun x ↦ ellipticPdeResidual α q a b c uh f x t) (Ω : Set _))
    (hres_top : ∀ t ∈ Ioc 0 T, eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤)
    {EE : ℝ → ℝ} (hEE : TimeLimZeroLipOn T (α 0) EE) (hEE0 : 0 ≤ EE 0)
    (hEE_lim : ∃ L_EE ≥ 0, Tendsto EE (𝓝[>] 0) (𝓝 L_EE))
    (hres : ∀ t ∈ Ioc 0 T, (eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        multitermCaputoDeriv α q EE t + lam * EE t) :
    (∀ x ∈ Ω, ∀ t ∈ Icc 0 T, |uh x t - u x t| ≤ EE t) ∧
      (∀ t ∈ Icc 0 T, eLpNorm (fun x ↦ uh x t - u x t) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤ ENNReal.ofReal (EE t)) ∧
      (∀ t ∈ Icc 0 T, (eLpNorm (fun x ↦ uh x t - u x t) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ EE t) := by
  have hc_nn : ∀ x ∈ Ω, 0 ≤ c x := fun x hx ↦ hlam.trans (hc_lam x hx)
  let e : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ uh x t - u x t
  have he_joint : ContinuousOn (Function.uncurry e) (closure (Ω : Set _) ×ˢ Icc 0 T) :=
    huh_joint.sub hu_joint
  have he0_cont : ContinuousOn (fun x ↦ |e x 0|) (closure (Ω : Set _)) :=
    (he_joint.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, left_mem_Icc.mpr hT.le⟩).abs
  have he0_cl : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), |e x 0| = 0 :=
    eq_zero_on_closure_of_continuousOn he0_cont fun x hx ↦ by simp [e, hinit x hx]
  have he_abs_unif0 : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ t ∈ Ioo 0 δ, |e x t| < ε := by
    intro ε hε
    let K : Set (EuclideanSpace ℝ (Fin d)) := closure (Ω : Set (EuclideanSpace ℝ (Fin d)))
    have hK : IsCompact K := hΩ_bdd.isCompact_closure
    have hlocal : ∀ x : EuclideanSpace ℝ (Fin d), ∃ r : ℝ, 0 < r ∧
        (x ∈ K → ∀ y ∈ K, ∀ t ∈ Icc 0 T, dist y x < r → t < r → |e y t| < ε) := fun x ↦ by
      by_cases hx : x ∈ K
      · obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousWithinAt_iff.mp
          (he_joint.abs (x, 0) ⟨hx, left_mem_Icc.mpr hT.le⟩) ε hε
        refine ⟨r, hr_pos, fun _ y hy t ht hdy htr ↦ ?_⟩
        have hdist : dist (y, t) (x, (0 : ℝ)) < r := by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨hdy, ?_⟩
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        have hgd := hr_ball ⟨hy, ht⟩ hdist
        rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair,
          he0_cl x hx, sub_zero, abs_abs] at hgd
        exact hgd
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hx⟩
    choose r hr_pos hr_prop using hlocal
    have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x (r x) := fun x hx ↦
      mem_biUnion hx (Metric.mem_ball_self (hr_pos x))
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
      (fun _ _ ↦ Metric.isOpen_ball) hcov
    let S : Finset (EuclideanSpace ℝ (Fin d)) := hs_fin.toFinset
    rcases S.eq_empty_or_nonempty with hS | hS_ne
    · refine ⟨1, zero_lt_one, fun x hx _ _ ↦ ?_⟩
      have hmem := hs_cov hx
      simp only [mem_iUnion, exists_prop] at hmem
      rcases hmem with ⟨y, hy, _⟩
      have hyS : y ∈ S := hs_fin.mem_toFinset.mpr hy
      simp [hS] at hyS
    · let δ : ℝ := min T (S.inf' hS_ne r)
      have hδ_pos : 0 < δ := lt_min hT ((Finset.lt_inf'_iff hS_ne).mpr fun x _ ↦ hr_pos x)
      refine ⟨δ, hδ_pos, fun y hy t ht ↦ ?_⟩
      obtain ⟨x, hx_s, hxy⟩ := mem_iUnion₂.mp (hs_cov hy)
      have hx_S : x ∈ S := hs_fin.mem_toFinset.mpr hx_s
      have ht_cc : t ∈ Icc 0 T := ⟨ht.1.le, (ht.2.trans_le (min_le_left _ _)).le⟩
      have htr : t < r x := ht.2.trans_le ((min_le_right _ _).trans (Finset.inf'_le r hx_S))
      exact hr_prop x (hs_sub hx_s) y hy t ht_cc hxy htr
  obtain ⟨L_EE, hL_EE_nn, hL_EE⟩ := hEE_lim
  have hEE_cont : ContinuousOn EE (Ioc 0 T) := continuousOn_Ioc_of_timeLimZeroLipOn hEE
  have hEE_unif0 : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 δ, -ε < EE t := fun ε hε ↦ by
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hL_EE.eventually (Ioi_mem_nhds (by linarith : L_EE - ε < L_EE)))
    refine ⟨r, hr_pos, fun t ht ↦ ?_⟩
    have ht_lt : L_EE - ε < EE t := hr_ball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2, ht.1⟩
    linarith
  have hEE_nn_ioc : ∀ t ∈ Ioc 0 T, 0 ≤ EE t := fun t ht ↦ by
    exact cor_wnotcont_le hα_anti hα_pos hα_le hq_nn hq_sum hlam hEE hEE0
      ⟨L_EE, hL_EE_nn, hL_EE⟩ (fun s hs ↦ ENNReal.toReal_nonneg.trans (hres s hs)) t ht
  have hEE_nn_icc : ∀ t ∈ Icc 0 T, 0 ≤ EE t := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact hEE0
    · exact hEE_nn_ioc t ⟨ht0, ht.2⟩
  have hsign : ∀ sg : ℝ, (sg = -1 ∨ sg = 1) → ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      0 ≤ EE t + sg * e x t := fun sg hsg x hx t ht ↦ by
    let w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y s ↦ EE s + sg * (uh y s - u y s)
    have hw_space : ∀ s ∈ Ioc 0 T, ∀ y ∈ Ω, ContDiffAt ℝ 2 (fun z ↦ w z s) y := fun s hs y hy ↦
      contDiffAt_const.add (contDiffAt_const.mul ((huh_space s hs y hy).sub (hu_space s hs y hy)))
    have hw_time : ∀ y ∈ Ω, TimeLimZeroLipOn T (α 0) (w y) := fun y hy ↦ by
      have he_y : TimeLimZeroLipOn T (α 0) (sg • (uh y - u y)) :=
        (((huh_time y hy).sub (hu_time y hy)).smul sg).toTimeLimZeroLipOn hT
      have hadd := hEE.add he_y
      convert hadd using 1
    have hw_joint : ContinuousOn (Function.uncurry w) (closure (Ω : Set _) ×ˢ Ioc 0 T) := by
      have hc1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ EE p.2)
          (closure (Ω : Set _) ×ˢ Ioc 0 T) :=
        hEE_cont.comp continuousOn_snd fun _ hp ↦ hp.2
      exact hc1.add
        (continuousOn_const.mul (he_joint.mono (prod_mono Subset.rfl Ioc_subset_Icc_self)))
    have hw_unif0 : ∀ ε > 0, ∃ δ > 0, ∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∀ s ∈ Ioo 0 δ, -ε < w y s := fun ε hε ↦ by
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hEE_unif0 (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := he_abs_unif0 (ε / 2) (half_pos hε)
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun y hy s hs ↦ ?_⟩
      have h1 : -ε / 2 < EE s := by linarith [hδ₁ s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩]
      have h2 : |e y s| < ε / 2 := hδ₂ y hy s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
      have hsg_mul : -ε / 2 < sg * e y s := by
        rcases hsg with rfl | rfl <;> linarith [(abs_lt.mp h2).1, (abs_lt.mp h2).2]
      dsimp only [w]
      linarith
    have hw_init : ∀ y ∈ Ω, 0 ≤ w y 0 := fun y hy ↦ by
      dsimp only [w]; rw [hinit y hy, sub_self, mul_zero, add_zero]; exact hEE0
    have hw_bdy : ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ s ∈ Ioc 0 T, 0 ≤ w y s :=
      fun y hy s hs ↦ by
        dsimp only [w]; rw [hbdy y hy s hs, sub_self, mul_zero, add_zero]
        exact hEE_nn_ioc s hs
    have hw_ineq : ∀ y ∈ Ω, ∀ s ∈ Ioc 0 T,
        0 ≤ multitermCaputoDeriv α q (w y) s + ellipticOp a b c (fun z ↦ w z s) y := by
      intro y hy s hs
      have hEE_bdd : TimeBoundedLipOn T (α 0) EE := hEE.toTimeBoundedLipOn hT
      have he_bdd : TimeBoundedLipOn T (α 0) (sg • (uh y - u y)) :=
        (((huh_time y hy).sub (hu_time y hy)).smul sg).toTimeBoundedLipOn hT
      have h_time_sum : multitermCaputoDeriv α q (w y) s =
          multitermCaputoDeriv α q EE s +
            sg * (multitermCaputoDeriv α q (uh y) s - multitermCaputoDeriv α q (u y) s) := by
        have hwy_eq : w y = EE + sg • (uh y - u y) := by ext r; simp [w]
        have hu_bdd := (hu_time y hy).toTimeBoundedLipOn hT
        have huh_bdd := (huh_time y hy).toTimeBoundedLipOn hT
        rw [hwy_eq, hEE_bdd.multitermCaputoDeriv_add hα_anti hα_pos hα_le q he_bdd hs,
          multitermCaputoDeriv_smul, smul_eq_mul,
          huh_bdd.multitermCaputoDeriv_sub hα_anti hα_pos hα_le q hu_bdd hs]
      have h_space_sum : ellipticOp a b c (fun z ↦ w z s) y =
          c y * EE s + sg * (ellipticOp a b c (fun z ↦ uh z s) y -
            ellipticOp a b c (fun z ↦ u z s) y) := by
        have hfun_eq : (fun z ↦ w z s) =
            (fun _ ↦ EE s) + sg • ((fun z ↦ uh z s) - (fun z ↦ u z s)) := by
          ext z; simp [w]
        have huh_s := huh_space s hs y hy
        have hu_s := hu_space s hs y hy
        have hdiff_s : ContDiffAt ℝ 2 ((fun z ↦ uh z s) - (fun z ↦ u z s)) y := huh_s.sub hu_s
        have hsm_s : ContDiffAt ℝ 2 (sg • ((fun z ↦ uh z s) - (fun z ↦ u z s))) y :=
          hdiff_s.const_smul sg
        rw [hfun_eq, ellipticOp_add a b c contDiffAt_const hsm_s,
          ellipticOp_const, ellipticOp_smul a b c sg hdiff_s,
          ellipticOp_sub a b c huh_s hu_s]
      have hres_pt : |ellipticPdeResidual α q a b c uh f y s| ≤
          (eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x s) ⊤
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal :=
        abs_le_eLpNorm_top_toReal_of_continuousOn (hres_cont s hs) (hres_top s hs) hy
      have hres_le : |ellipticPdeResidual α q a b c uh f y s| ≤
          multitermCaputoDeriv α q EE s + lam * EE s := hres_pt.trans (hres s hs)
      have hsg_res : -(multitermCaputoDeriv α q EE s + lam * EE s) ≤
          sg * ellipticPdeResidual α q a b c uh f y s := by
        rcases hsg with rfl | rfl
        · linarith [(abs_le.mp hres_le).2]
        · linarith [(abs_le.mp hres_le).1]
      have h_ell_id : ellipticPdeResidual α q a b c uh f y s =
          (multitermCaputoDeriv α q (uh y) s - multitermCaputoDeriv α q (u y) s) +
            (ellipticOp a b c (fun z ↦ uh z s) y - ellipticOp a b c (fun z ↦ u z s) y) := by
        rw [ellipticPdeResidual_apply, ← hpde y hy s hs]; ring
      have hsg_exp : sg * ellipticPdeResidual α q a b c uh f y s =
          sg * (multitermCaputoDeriv α q (uh y) s - multitermCaputoDeriv α q (u y) s) +
            sg * (ellipticOp a b c (fun z ↦ uh z s) y -
              ellipticOp a b c (fun z ↦ u z s) y) := by
        rw [h_ell_id, mul_add]
      have hc_ee : lam * EE s ≤ c y * EE s :=
        mul_le_mul_of_nonneg_right (hc_lam y hy) (hEE_nn_ioc s hs)
      rw [h_time_sum, h_space_sum]
      linarith [hsg_res, hc_ee, hsg_exp]
    exact lem_max_pr_of_timeLimZero hΩ_bdd hα_anti hα_pos hα_le hq_nn hq_sum a b c ha_nn hc_nn
      hw_space hw_time hw_joint hw_unif0 hw_init hw_bdy hw_ineq x hx t ht
  have hpt : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, |uh x t - u x t| ≤ EE t := fun x hx t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp [hinit x hx, hEE0]
    · have hpos := hsign 1 (Or.inr rfl) x hx t ⟨ht0, ht.2⟩
      have hneg := hsign (-1) (Or.inl rfl) x hx t ⟨ht0, ht.2⟩
      exact abs_le.mpr ⟨by dsimp only [e] at hpos; linarith, by dsimp only [e] at hneg; linarith⟩
  have hmeas_t : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun x ↦ uh x t - u x t)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun t ht ↦ by
    have hc : ContinuousOn (fun x ↦ uh x t - u x t) (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (he_joint.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨subset_closure hx, ht⟩)
    exact hc.aestronglyMeasurable Ω.isOpen.measurableSet
  refine ⟨hpt, fun t ht ↦ eLpNorm_top_le_ofReal_of_forall (hmeas_t t ht) fun x hx ↦ hpt x hx t ht,
    fun t ht ↦ eLpNorm_top_toReal_le_of_forall (hmeas_t t ht) (hEE_nn_icc t ht)
      fun x hx ↦ hpt x hx t ht⟩

/-- **$L_\infty(\Omega)$ a posteriori error theorem** (Section 4 theorem,
`MultitermL1_apostR3.tex`, `L602–606`): if $u, u_h \in C(\overline{\Omega} \times [0, T])$
satisfy the regularity of `\ref{lem_max_pr}`, $u_h(\cdot, 0) = u(\cdot, 0)$ on $\Omega$,
$u_h = u$ on $\partial\Omega \times (0, T]$, $c \ge \lambda \ge 0$, and a nonnegative barrier
$\mathcal{E} \in C[0, T] \cap W^{1, \infty}(\varepsilon, t)$ satisfies
$\|R_h(\cdot, t)\|_{L_\infty(\Omega)} \le (D_t^{\bar\alpha} + \lambda)\mathcal{E}(t)$ on
$(0, T]$, then $\|(u_h - u)(\cdot, t)\|_{L_\infty(\Omega)} \le \mathcal{E}(t)$ for all
$t \in [0, T]$. -/
theorem the_Linf {n d : ℕ} {T : ℝ} (hT : 0 < T)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_nn : ∀ k, ∀ x ∈ Ω, 0 ≤ a k x) {lam : ℝ} (hlam : 0 ≤ lam) (hc_lam : ∀ x ∈ Ω, lam ≤ c x)
    {u uh f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (u x))
    (hu_joint : ContinuousOn (Function.uncurry u) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (huh_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ uh y t) x)
    (huh_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (uh x))
    (huh_joint : ContinuousOn (Function.uncurry uh) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (hinit : ∀ x ∈ Ω, uh x 0 = u x 0)
    (hbdy : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Ioc 0 T, uh x t = u x t)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      multitermCaputoDeriv α q (u x) t + ellipticOp a b c (fun y ↦ u y t) x = f x t)
    (hres_cont : ∀ t ∈ Ioc 0 T,
      ContinuousOn (fun x ↦ ellipticPdeResidual α q a b c uh f x t) (Ω : Set _))
    (hres_top : ∀ t ∈ Ioc 0 T, eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤)
    {EE : ℝ → ℝ} (hEE : TimeContLipOn T (α 0) EE) (hEE_nn : ∀ t ∈ Icc 0 T, 0 ≤ EE t)
    (hres : ∀ t ∈ Ioc 0 T, (eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        multitermCaputoDeriv α q EE t + lam * EE t) :
    (∀ x ∈ Ω, ∀ t ∈ Icc 0 T, |uh x t - u x t| ≤ EE t) ∧
      (∀ t ∈ Icc 0 T, eLpNorm (fun x ↦ uh x t - u x t) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤ ENNReal.ofReal (EE t)) ∧
      (∀ t ∈ Icc 0 T, (eLpNorm (fun x ↦ uh x t - u x t) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ EE t) := by
  have hc := (timeContLipOn_iff.mp hEE).1 0 ⟨le_rfl, hT.le⟩
  exact the_Linf_of_timeLimZeroLipOn hT hΩ_bdd hα_anti hα_pos hα_le hq_nn hq_sum a b c ha_nn
    hlam hc_lam hu_space hu_time hu_joint huh_space huh_time huh_joint hinit hbdy hpde hres_cont
    hres_top (hEE.toTimeLimZeroLipOn hT) (hEE_nn 0 ⟨le_rfl, hT.le⟩)
    ⟨EE 0, hEE_nn 0 ⟨le_rfl, hT.le⟩, hc.mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hT) Ioc_subset_Icc_self))⟩
    hres

/-- **`ENNReal` form of Corollary 3.3 in $L_\infty(\Omega)$** (`L605–607`):
for every $t \in (0, T]$,
$$\|(u_h - u)(\cdot, t)\|_{L_\infty(\Omega)} \le \sup_{0 < s \le t}
\frac{\|R_h(\cdot, s)\|_{L_\infty(\Omega)}}{\mathcal{R}_0(s)}$$
in $[0, \infty]$. -/
theorem cor_LinfBoundEE0_ennreal {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_nn : ∀ k, ∀ x ∈ Ω, 0 ≤ a k x) {lam : ℝ} (hlam : 0 ≤ lam) (hc_lam : ∀ x ∈ Ω, lam ≤ c x)
    {u uh f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (u x))
    (hu_joint : ContinuousOn (Function.uncurry u) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (huh_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ uh y t) x)
    (huh_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (uh x))
    (huh_joint : ContinuousOn (Function.uncurry uh) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (hinit : ∀ x ∈ Ω, uh x 0 = u x 0)
    (hbdy : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Ioc 0 T, uh x t = u x t)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      multitermCaputoDeriv α q (u x) t + ellipticOp a b c (fun y ↦ u y t) x = f x t)
    (hres_cont : ∀ t ∈ Ioc 0 T,
      ContinuousOn (fun x ↦ ellipticPdeResidual α q a b c uh f x t) (Ω : Set _))
    (hres_top : ∀ t ∈ Ioc 0 T, eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    (∀ x ∈ Ω, ENNReal.ofReal |uh x t - u x t| ≤ ⨆ s ∈ Ioc 0 t,
      eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
        ENNReal.ofReal (R0 α q lam s)) ∧
    eLpNorm (fun x ↦ uh x t - u x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤ ⨆ s ∈ Ioc 0 t,
        eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
          ENNReal.ofReal (R0 α q lam s) := by
  let κ : ℝ≥0∞ := ⨆ s ∈ Ioc 0 t,
    eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) / ENNReal.ofReal (R0 α q lam s)
  by_cases hκ_top : κ = ⊤
  · change (∀ x ∈ Ω, ENNReal.ofReal |uh x t - u x t| ≤ κ) ∧
      eLpNorm (fun x ↦ uh x t - u x t) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤ κ
    rw [hκ_top]
    exact ⟨fun _ _ ↦ le_top, le_top⟩
  · let κℝ : ℝ := κ.toReal
    let EE : ℝ → ℝ := fun s ↦ κℝ * EE0 s
    have hEE_lim : Tendsto EE (𝓝[>] 0) (𝓝 κℝ) :=
      (tendsto_const_nhds (x := κℝ)).congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT ht.1)
        fun s hs ↦ by simp [EE, EE0_apply, hs.1])
    have hEE_reg : TimeLimZeroLipOn t (α 0) EE := by
      have h1 := (EE0_timeLimZeroLipOn t (α 0)).smul κℝ
      convert h1 using 1
    have hEE_res : ∀ s ∈ Ioc 0 t, (eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
          multitermCaputoDeriv α q EE s + lam * EE s := fun s hs ↦ by
      have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hle_κ : eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
          ENNReal.ofReal (R0 α q lam s) ≤ κ :=
        le_iSup₂ (f := fun s _ ↦ eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
          ENNReal.ofReal (R0 α q lam s)) s hs
      have hmul_enn : eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
          κ * ENNReal.ofReal (R0 α q lam s) :=
        (ENNReal.div_le_iff_le_mul (Or.inr hκ_top) (Or.inl ENNReal.ofReal_ne_top)).mp hle_κ
      have hR0_nn : 0 ≤ R0 α q lam s :=
        R0_nonneg (fun i ↦ (hα_anti.antitone (Fin.zero_le i)).trans hα_le) hq_nn hlam hsT
      have hmul_real : (eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
          κℝ * R0 α q lam s := by
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hκ_top ENNReal.ofReal_ne_top) hmul_enn
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR0_nn] at h1
      have hEE_op : multitermCaputoDeriv α q EE s + lam * EE s = κℝ * R0 α q lam s := by
        have hm : EE = κℝ • EE0 := by ext r; simp [EE]
        rw [hm, multitermCaputoDeriv_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_left_comm lam κℝ, ← mul_add, multitermCaputoDeriv_EE0 hα_le hα_anti q lam hs.1]
      exact hEE_op ▸ hmul_real
    have hsub_cc : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Icc 0 t ⊆
        closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Icc 0 T :=
      prod_mono Subset.rfl (Icc_subset_Icc_right ht.2)
    obtain ⟨hpt, hnorm, _⟩ := the_Linf_of_timeLimZeroLipOn ht.1 hΩ_bdd hα_anti hα_pos hα_le
      (fun i s hs ↦ hq_nn i s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ hq_sum s ⟨hs.1, hs.2.trans ht.2⟩) a b c ha_nn hlam hc_lam
      (fun s hs ↦ hu_space s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun y hy ↦ (hu_time y hy).mono ht.2) (hu_joint.mono hsub_cc)
      (fun s hs ↦ huh_space s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun y hy ↦ (huh_time y hy).mono ht.2) (huh_joint.mono hsub_cc) hinit
      (fun y hy s hs ↦ hbdy y hy s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun y hy s hs ↦ hpde y hy s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ hres_cont s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ hres_top s ⟨hs.1, hs.2.trans ht.2⟩)
      hEE_reg (by simp [EE]) ⟨κℝ, ENNReal.toReal_nonneg, hEE_lim⟩ hEE_res
    have hEE_t : EE t = κℝ := by simp [EE, EE0_apply, ht.1]
    have hκ_eq : ENNReal.ofReal κℝ = κ := ENNReal.ofReal_toReal hκ_top
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have hpt_t := hpt x hx t ⟨ht.1.le, le_rfl⟩
      rw [hEE_t] at hpt_t
      exact (ENNReal.ofReal_le_ofReal hpt_t).trans hκ_eq.le
    · have hnorm_t := hnorm t ⟨ht.1.le, le_rfl⟩
      rwa [hEE_t, hκ_eq] at hnorm_t

/-- **Real `sSup` form of Corollary 3.3 in $L_\infty(\Omega)$** (`L605–607`). -/
theorem cor_LinfBoundEE0 {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_nn : ∀ k, ∀ x ∈ Ω, 0 ≤ a k x) {lam : ℝ} (hlam : 0 ≤ lam) (hc_lam : ∀ x ∈ Ω, lam ≤ c x)
    {u uh f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (u x))
    (hu_joint : ContinuousOn (Function.uncurry u) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (huh_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ uh y t) x)
    (huh_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (uh x))
    (huh_joint : ContinuousOn (Function.uncurry uh) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (hinit : ∀ x ∈ Ω, uh x 0 = u x 0)
    (hbdy : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Ioc 0 T, uh x t = u x t)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      multitermCaputoDeriv α q (u x) t + ellipticOp a b c (fun y ↦ u y t) x = f x t)
    (hres_cont : ∀ t ∈ Ioc 0 T,
      ContinuousOn (fun x ↦ ellipticPdeResidual α q a b c uh f x t) (Ω : Set _))
    (hres_top : ∀ t ∈ Ioc 0 T, eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (hR0_pos : ∀ s ∈ Ioc 0 t, 0 < R0 α q lam s)
    (hbdd : BddAbove ((fun s ↦ (eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal /
        R0 α q lam s) '' Ioc 0 t)) :
    (∀ x ∈ Ω, |uh x t - u x t| ≤ sSup ((fun s ↦ (eLpNorm (fun y ↦ ellipticPdeResidual α q a b c
      uh f y s) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal /
        R0 α q lam s) '' Ioc 0 t)) ∧
    (eLpNorm (fun x ↦ uh x t - u x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        sSup ((fun s ↦ (eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal /
            R0 α q lam s) '' Ioc 0 t) := by
  let M : ℝ := sSup ((fun s ↦ (eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal / R0 α q lam s) '' Ioc 0 t)
  have hM_nn : 0 ≤ M :=
    (div_nonneg ENNReal.toReal_nonneg (hR0_pos t ⟨ht.1, le_rfl⟩).le).trans
      (le_csSup hbdd ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩)
  obtain ⟨hpt_enn, hnorm_enn⟩ := cor_LinfBoundEE0_ennreal hΩ_bdd hα_anti hα_pos hα_le hq_nn hq_sum
    a b c ha_nn hlam hc_lam hu_space hu_time hu_joint huh_space huh_time huh_joint hinit hbdy
    hpde hres_cont hres_top ht
  have hsup_le : (⨆ s ∈ Ioc 0 t, eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
        ENNReal.ofReal (R0 α q lam s)) ≤ ENNReal.ofReal M := by
    refine iSup₂_le fun s hs ↦ ?_
    rw [← ENNReal.ofReal_toReal (hres_top s ⟨hs.1, hs.2.trans ht.2⟩),
      ← ENNReal.ofReal_div_of_pos (hR0_pos s hs)]
    exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨s, hs, rfl⟩)
  refine ⟨fun x hx ↦ (ENNReal.ofReal_le_ofReal_iff hM_nn).mp ((hpt_enn x hx).trans hsup_le), ?_⟩
  have hnorm_le := hnorm_enn.trans hsup_le
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_le
  rwa [ENNReal.toReal_ofReal hM_nn] at h1

/-- **`ENNReal` form of Corollary 3.4 in $L_\infty(\Omega)$ with $\mathcal{E}_1(t)$ front factor**
(`L505, L605–607`). -/
theorem cor_LinfBoundEE1_ennreal_barrier {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα0 : α 0 < 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_nn : ∀ k, ∀ x ∈ Ω, 0 ≤ a k x) {lam : ℝ} (hlam : 0 ≤ lam) (hc_lam : ∀ x ∈ Ω, lam ≤ c x)
    {u uh f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (u x))
    (hu_joint : ContinuousOn (Function.uncurry u) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (huh_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ uh y t) x)
    (huh_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (uh x))
    (huh_joint : ContinuousOn (Function.uncurry uh) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (hinit : ∀ x ∈ Ω, uh x 0 = u x 0)
    (hbdy : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Ioc 0 T, uh x t = u x t)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      multitermCaputoDeriv α q (u x) t + ellipticOp a b c (fun y ↦ u y t) x = f x t)
    (hres_cont : ∀ t ∈ Ioc 0 T,
      ContinuousOn (fun x ↦ ellipticPdeResidual α q a b c uh f x t) (Ω : Set _))
    (hres_top : ∀ t ∈ Ioc 0 T, eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤)
    {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Ioc 0 T) :
    (∀ x ∈ Ω, ENNReal.ofReal |uh x t - u x t| ≤ ENNReal.ofReal (EE1 τ (α 0) t) *
      ⨆ s ∈ Ioc 0 t,
        eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
          ENNReal.ofReal (R1 α q lam τ s)) ∧
    eLpNorm (fun x ↦ uh x t - u x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤ ENNReal.ofReal (EE1 τ (α 0) t) *
        ⨆ s ∈ Ioc 0 t,
          eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
            ENNReal.ofReal (R1 α q lam τ s) := by
  let κ : ℝ≥0∞ := ⨆ s ∈ Ioc 0 t,
    eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) / ENNReal.ofReal (R1 α q lam τ s)
  have hEE1_pos : 0 < EE1 τ (α 0) t := by
    simp only [EE1_apply, ht.1, ↓reduceIte]
    exact Real.rpow_pos_of_pos (lt_max_of_lt_left hτ) _
  by_cases hκ_top : κ = ⊤
  · change (∀ x ∈ Ω, ENNReal.ofReal |uh x t - u x t| ≤ ENNReal.ofReal (EE1 τ (α 0) t) * κ) ∧
      eLpNorm (fun x ↦ uh x t - u x t) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
          ENNReal.ofReal (EE1 τ (α 0) t) * κ
    rw [hκ_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hEE1_pos).ne']
    exact ⟨fun _ _ ↦ le_top, le_top⟩
  · let κℝ : ℝ := κ.toReal
    let EE : ℝ → ℝ := fun s ↦ κℝ * EE1 τ (α 0) s
    have hEE_base := EE1_timeLimZeroLipOn hτ t (α 0)
    obtain ⟨L1, hL1⟩ := (timeLimZeroLipOn_iff.mp hEE_base).1
    have hL1_eq : L1 = τ ^ (α 0 - 1) := by
      have hconst : Tendsto (EE1 τ (α 0)) (𝓝[>] 0) (𝓝 (τ ^ (α 0 - 1))) :=
        (tendsto_const_nhds (x := τ ^ (α 0 - 1))).congr'
          (eventuallyEq_of_mem (Ioc_mem_nhdsGT hτ) fun s hs ↦ (EE1_eq_const_of_le hs.1 hs.2).symm)
      exact tendsto_nhds_unique hL1 hconst
    have hEE_lim : ∃ L_EE ≥ 0, Tendsto EE (𝓝[>] 0) (𝓝 L_EE) := by
      rw [hL1_eq] at hL1
      exact ⟨κℝ * τ ^ (α 0 - 1), mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hτ.le _),
        hL1.const_mul κℝ⟩
    have hEE_reg : TimeLimZeroLipOn t (α 0) EE := by
      have h1 := hEE_base.smul κℝ
      convert h1 using 1
    have hEE_res : ∀ s ∈ Ioc 0 t, (eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
          multitermCaputoDeriv α q EE s + lam * EE s := fun s hs ↦ by
      have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hle_κ : eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
          ENNReal.ofReal (R1 α q lam τ s) ≤ κ :=
        le_iSup₂ (f := fun s _ ↦ eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
          ENNReal.ofReal (R1 α q lam τ s)) s hs
      have hmul_enn : eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
          κ * ENNReal.ofReal (R1 α q lam τ s) :=
        (ENNReal.div_le_iff_le_mul (Or.inr hκ_top) (Or.inl ENNReal.ofReal_ne_top)).mp hle_κ
      have hR1_nn : 0 ≤ R1 α q lam τ s := R1_nonneg hα_anti hα_pos hα0 hq_nn hlam hτ hsT
      have hmul_real : (eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
          κℝ * R1 α q lam τ s := by
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hκ_top ENNReal.ofReal_ne_top) hmul_enn
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR1_nn] at h1
      have hEE_op : multitermCaputoDeriv α q EE s + lam * EE s = κℝ * R1 α q lam τ s := by
        have hm : EE = κℝ • EE1 τ (α 0) := by ext r; simp [EE]
        rw [hm, multitermCaputoDeriv_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_left_comm lam κℝ, ← mul_add,
          multitermCaputoDeriv_EE1 hα_anti hα_pos hα0 q lam τ hτ hs.1]
      exact hEE_op ▸ hmul_real
    have hsub_cc : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Icc 0 t ⊆
        closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Icc 0 T :=
      prod_mono Subset.rfl (Icc_subset_Icc_right ht.2)
    obtain ⟨hpt, hnorm, _⟩ := the_Linf_of_timeLimZeroLipOn ht.1 hΩ_bdd hα_anti hα_pos hα0.le
      (fun i s hs ↦ hq_nn i s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ hq_sum s ⟨hs.1, hs.2.trans ht.2⟩) a b c ha_nn hlam hc_lam
      (fun s hs ↦ hu_space s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun y hy ↦ (hu_time y hy).mono ht.2) (hu_joint.mono hsub_cc)
      (fun s hs ↦ huh_space s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun y hy ↦ (huh_time y hy).mono ht.2) (huh_joint.mono hsub_cc) hinit
      (fun y hy s hs ↦ hbdy y hy s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun y hy s hs ↦ hpde y hy s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ hres_cont s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ hres_top s ⟨hs.1, hs.2.trans ht.2⟩)
      hEE_reg (by simp [EE]) hEE_lim hEE_res
    have hprod_eq : ENNReal.ofReal (EE t) = ENNReal.ofReal (EE1 τ (α 0) t) * κ := by
      dsimp only [EE]
      rw [mul_comm κℝ (EE1 τ (α 0) t), ENNReal.ofReal_mul (EE1_nonneg hτ.le _ _),
        ENNReal.ofReal_toReal hκ_top]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · exact (ENNReal.ofReal_le_ofReal (hpt x hx t ⟨ht.1.le, le_rfl⟩)).trans hprod_eq.le
    · exact (hnorm t ⟨ht.1.le, le_rfl⟩).trans hprod_eq.le

/-- **`ENNReal` form of Corollary 3.4 in $L_\infty(\Omega)$** (`L605–607`):
for $\alpha_1 < 1$, $\tau > 0$, and $t \in (0, T]$,
$$\|(u_h - u)(\cdot, t)\|_{L_\infty(\Omega)} \le t^{\alpha_1 - 1} \sup_{0 < s \le t}
\frac{\|R_h(\cdot, s)\|_{L_\infty(\Omega)}}{\mathcal{R}_1(s)}$$
in $[0, \infty]$. -/
theorem cor_LinfBoundEE1_ennreal {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα0 : α 0 < 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_nn : ∀ k, ∀ x ∈ Ω, 0 ≤ a k x) {lam : ℝ} (hlam : 0 ≤ lam) (hc_lam : ∀ x ∈ Ω, lam ≤ c x)
    {u uh f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (u x))
    (hu_joint : ContinuousOn (Function.uncurry u) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (huh_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ uh y t) x)
    (huh_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (uh x))
    (huh_joint : ContinuousOn (Function.uncurry uh) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (hinit : ∀ x ∈ Ω, uh x 0 = u x 0)
    (hbdy : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Ioc 0 T, uh x t = u x t)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      multitermCaputoDeriv α q (u x) t + ellipticOp a b c (fun y ↦ u y t) x = f x t)
    (hres_cont : ∀ t ∈ Ioc 0 T,
      ContinuousOn (fun x ↦ ellipticPdeResidual α q a b c uh f x t) (Ω : Set _))
    (hres_top : ∀ t ∈ Ioc 0 T, eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤)
    {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Ioc 0 T) :
    (∀ x ∈ Ω, ENNReal.ofReal |uh x t - u x t| ≤ ENNReal.ofReal (t ^ (α 0 - 1)) *
      ⨆ s ∈ Ioc 0 t,
        eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
          ENNReal.ofReal (R1 α q lam τ s)) ∧
    eLpNorm (fun x ↦ uh x t - u x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤ ENNReal.ofReal (t ^ (α 0 - 1)) *
        ⨆ s ∈ Ioc 0 t,
          eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
            ENNReal.ofReal (R1 α q lam τ s) := by
  obtain ⟨hpt, hnorm⟩ := cor_LinfBoundEE1_ennreal_barrier hΩ_bdd hα_anti hα_pos hα0 hq_nn hq_sum
    a b c ha_nn hlam hc_lam hu_space hu_time hu_joint huh_space huh_time huh_joint hinit hbdy
    hpde hres_cont hres_top hτ ht
  have hle : ENNReal.ofReal (EE1 τ (α 0) t) ≤ ENNReal.ofReal (t ^ (α 0 - 1)) :=
    ENNReal.ofReal_le_ofReal (EE1_le_rpow hα0.le ht.1)
  exact ⟨fun x hx ↦ (hpt x hx).trans (mul_le_mul_of_nonneg_right hle bot_le),
    hnorm.trans (mul_le_mul_of_nonneg_right hle bot_le)⟩

/-- **Real `sSup` form of Corollary 3.4 in $L_\infty(\Omega)$ with $\mathcal{E}_1(t)$ front
factor**. -/
theorem cor_LinfBoundEE1_barrier {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα0 : α 0 < 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_nn : ∀ k, ∀ x ∈ Ω, 0 ≤ a k x) {lam : ℝ} (hlam : 0 ≤ lam) (hc_lam : ∀ x ∈ Ω, lam ≤ c x)
    {u uh f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (u x))
    (hu_joint : ContinuousOn (Function.uncurry u) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (huh_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ uh y t) x)
    (huh_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (uh x))
    (huh_joint : ContinuousOn (Function.uncurry uh) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (hinit : ∀ x ∈ Ω, uh x 0 = u x 0)
    (hbdy : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Ioc 0 T, uh x t = u x t)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      multitermCaputoDeriv α q (u x) t + ellipticOp a b c (fun y ↦ u y t) x = f x t)
    (hres_cont : ∀ t ∈ Ioc 0 T,
      ContinuousOn (fun x ↦ ellipticPdeResidual α q a b c uh f x t) (Ω : Set _))
    (hres_top : ∀ t ∈ Ioc 0 T, eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤)
    {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Ioc 0 T) (hR1_pos : ∀ s ∈ Ioc 0 t, 0 < R1 α q lam τ s)
    (hbdd : BddAbove ((fun s ↦ (eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal /
        R1 α q lam τ s) '' Ioc 0 t)) :
    (∀ x ∈ Ω, |uh x t - u x t| ≤ EE1 τ (α 0) t * sSup ((fun s ↦
      (eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal /
          R1 α q lam τ s) '' Ioc 0 t)) ∧
    (eLpNorm (fun x ↦ uh x t - u x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ EE1 τ (α 0) t *
        sSup ((fun s ↦ (eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal /
            R1 α q lam τ s) '' Ioc 0 t) := by
  let M : ℝ := sSup ((fun s ↦ (eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal / R1 α q lam τ s) '' Ioc 0 t)
  have hM_nn : 0 ≤ M :=
    (div_nonneg ENNReal.toReal_nonneg (hR1_pos t ⟨ht.1, le_rfl⟩).le).trans
      (le_csSup hbdd ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩)
  have hprod_nn : 0 ≤ EE1 τ (α 0) t * M := mul_nonneg (EE1_nonneg hτ.le _ _) hM_nn
  obtain ⟨hpt_enn, hnorm_enn⟩ := cor_LinfBoundEE1_ennreal_barrier hΩ_bdd hα_anti hα_pos hα0
    hq_nn hq_sum a b c ha_nn hlam hc_lam hu_space hu_time hu_joint huh_space huh_time huh_joint
    hinit hbdy hpde hres_cont hres_top hτ ht
  have hsup_le : (⨆ s ∈ Ioc 0 t, eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
        ENNReal.ofReal (R1 α q lam τ s)) ≤ ENNReal.ofReal M := by
    refine iSup₂_le fun s hs ↦ ?_
    rw [← ENNReal.ofReal_toReal (hres_top s ⟨hs.1, hs.2.trans ht.2⟩),
      ← ENNReal.ofReal_div_of_pos (hR1_pos s hs)]
    exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨s, hs, rfl⟩)
  have hrhs : ENNReal.ofReal (EE1 τ (α 0) t) * (⨆ s ∈ Ioc 0 t,
      eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
        ENNReal.ofReal (R1 α q lam τ s)) ≤ ENNReal.ofReal (EE1 τ (α 0) t * M) := by
    rw [ENNReal.ofReal_mul (EE1_nonneg hτ.le _ _)]
    exact mul_le_mul_of_nonneg_left hsup_le bot_le
  refine ⟨fun x hx ↦ (ENNReal.ofReal_le_ofReal_iff hprod_nn).mp ((hpt_enn x hx).trans hrhs), ?_⟩
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hnorm_enn.trans hrhs)
  rwa [ENNReal.toReal_ofReal hprod_nn] at h1

/-- **Real `sSup` form of Corollary 3.4 in $L_\infty(\Omega)$** (`L605–607`). -/
theorem cor_LinfBoundEE1 {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα0 : α 0 < 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_nn : ∀ k, ∀ x ∈ Ω, 0 ≤ a k x) {lam : ℝ} (hlam : 0 ≤ lam) (hc_lam : ∀ x ∈ Ω, lam ≤ c x)
    {u uh f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (u x))
    (hu_joint : ContinuousOn (Function.uncurry u) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (huh_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ uh y t) x)
    (huh_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (uh x))
    (huh_joint : ContinuousOn (Function.uncurry uh) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (hinit : ∀ x ∈ Ω, uh x 0 = u x 0)
    (hbdy : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Ioc 0 T, uh x t = u x t)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      multitermCaputoDeriv α q (u x) t + ellipticOp a b c (fun y ↦ u y t) x = f x t)
    (hres_cont : ∀ t ∈ Ioc 0 T,
      ContinuousOn (fun x ↦ ellipticPdeResidual α q a b c uh f x t) (Ω : Set _))
    (hres_top : ∀ t ∈ Ioc 0 T, eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤)
    {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Ioc 0 T) (hR1_pos : ∀ s ∈ Ioc 0 t, 0 < R1 α q lam τ s)
    (hbdd : BddAbove ((fun s ↦ (eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal /
        R1 α q lam τ s) '' Ioc 0 t)) :
    (∀ x ∈ Ω, |uh x t - u x t| ≤ t ^ (α 0 - 1) * sSup ((fun s ↦
      (eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal /
          R1 α q lam τ s) '' Ioc 0 t)) ∧
    (eLpNorm (fun x ↦ uh x t - u x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ t ^ (α 0 - 1) *
        sSup ((fun s ↦ (eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal /
            R1 α q lam τ s) '' Ioc 0 t) := by
  obtain ⟨hpt, hnorm⟩ := cor_LinfBoundEE1_barrier hΩ_bdd hα_anti hα_pos hα0 hq_nn hq_sum a b c
    ha_nn hlam hc_lam hu_space hu_time hu_joint huh_space huh_time huh_joint hinit hbdy hpde
    hres_cont hres_top hτ ht hR1_pos hbdd
  have hM_nn : 0 ≤ sSup ((fun s ↦ (eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal /
        R1 α q lam τ s) '' Ioc 0 t) :=
    (div_nonneg ENNReal.toReal_nonneg (hR1_pos t ⟨ht.1, le_rfl⟩).le).trans
      (le_csSup hbdd ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩)
  exact ⟨fun x hx ↦ (hpt x hx).trans (mul_le_mul_of_nonneg_right (EE1_le_rpow hα0.le ht.1) hM_nn),
    hnorm.trans (mul_le_mul_of_nonneg_right (EE1_le_rpow hα0.le ht.1) hM_nn)⟩

/-- When $\alpha_1 = 1$, the $L_\infty(\Omega)$ `R1` bound reduces verbatim to
`cor_LinfBoundEE0_ennreal` (`L548, L605–607`). -/
theorem cor_LinfBoundEE1_of_alpha_one {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα0 : α 0 = 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_nn : ∀ k, ∀ x ∈ Ω, 0 ≤ a k x) {lam : ℝ} (hlam : 0 ≤ lam) (hc_lam : ∀ x ∈ Ω, lam ≤ c x)
    {u uh f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (u x))
    (hu_joint : ContinuousOn (Function.uncurry u) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (huh_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ uh y t) x)
    (huh_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (uh x))
    (huh_joint : ContinuousOn (Function.uncurry uh) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (hinit : ∀ x ∈ Ω, uh x 0 = u x 0)
    (hbdy : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Ioc 0 T, uh x t = u x t)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      multitermCaputoDeriv α q (u x) t + ellipticOp a b c (fun y ↦ u y t) x = f x t)
    (hres_cont : ∀ t ∈ Ioc 0 T,
      ContinuousOn (fun x ↦ ellipticPdeResidual α q a b c uh f x t) (Ω : Set _))
    (hres_top : ∀ t ∈ Ioc 0 T, eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤)
    {τ t : ℝ} (ht : t ∈ Ioc 0 T) :
    (∀ x ∈ Ω, ENNReal.ofReal |uh x t - u x t| ≤ ENNReal.ofReal (t ^ (α 0 - 1)) *
      ⨆ s ∈ Ioc 0 t,
        eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
          ENNReal.ofReal (R1 α q lam τ s)) ∧
    eLpNorm (fun x ↦ uh x t - u x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤ ENNReal.ofReal (t ^ (α 0 - 1)) *
        ⨆ s ∈ Ioc 0 t,
          eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) /
            ENNReal.ofReal (R1 α q lam τ s) := by
  obtain ⟨hpt, hnorm⟩ := cor_LinfBoundEE0_ennreal hΩ_bdd hα_anti hα_pos hα0.le hq_nn hq_sum
    a b c ha_nn hlam hc_lam hu_space hu_time hu_joint huh_space huh_time huh_joint hinit hbdy
    hpde hres_cont hres_top ht
  have hsup : (⨆ s ∈ Ioc 0 t, eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) / ENNReal.ofReal (R1 α q lam τ s)) =
      ⨆ s ∈ Ioc 0 t, eLpNorm (fun y ↦ ellipticPdeResidual α q a b c uh f y s) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) / ENNReal.ofReal (R0 α q lam s) := by
    refine iSup_congr fun s ↦ iSup_congr fun hs ↦ ?_
    rw [R1_alpha_one_eq_R0 hα_anti hα0 q lam τ hs.1]
  rw [hα0, sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul, hsup]
  exact ⟨hpt, hnorm⟩

/-- **Conditional inverse-operator $L_\infty(\Omega)$ error bound** (`\ref{cor1_L2}` in
$L_\infty(\Omega)$, `L605–607`): if $\mathcal{E} = (D_t^{\bar\alpha} + \lambda)^{-1}
\|R_h(\cdot, t)\|_{L_\infty(\Omega)}$ exists (`TimeContLipOn`, `EE 0 = 0`, and
$(D_t^{\bar\alpha} + \lambda)\mathcal{E} = \|R_h(\cdot, t)\|_{L_\infty(\Omega)}$ on $(0, T]$),
then $\|(u_h - u)(\cdot, t)\|_{L_\infty(\Omega)} \le \mathcal{E}(t)$ for all $t \in [0, T]$. -/
theorem cor1_Linf {n d : ℕ} {T : ℝ} (hT : 0 < T)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_nn : ∀ k, ∀ x ∈ Ω, 0 ≤ a k x) {lam : ℝ} (hlam : 0 ≤ lam) (hc_lam : ∀ x ∈ Ω, lam ≤ c x)
    {u uh f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (u x))
    (hu_joint : ContinuousOn (Function.uncurry u) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (huh_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ uh y t) x)
    (huh_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (uh x))
    (huh_joint : ContinuousOn (Function.uncurry uh) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (hinit : ∀ x ∈ Ω, uh x 0 = u x 0)
    (hbdy : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Ioc 0 T, uh x t = u x t)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      multitermCaputoDeriv α q (u x) t + ellipticOp a b c (fun y ↦ u y t) x = f x t)
    (hres_cont : ∀ t ∈ Ioc 0 T,
      ContinuousOn (fun x ↦ ellipticPdeResidual α q a b c uh f x t) (Ω : Set _))
    (hres_top : ∀ t ∈ Ioc 0 T, eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤)
    {EE : ℝ → ℝ} (hEE : TimeContLipOn T (α 0) EE) (hEE0 : EE 0 = 0)
    (hEE_ivp : ∀ t ∈ Ioc 0 T, multitermCaputoDeriv α q EE t + lam * EE t =
      (eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x t) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal) :
    (∀ x ∈ Ω, ∀ t ∈ Icc 0 T, |uh x t - u x t| ≤ EE t) ∧
      (∀ t ∈ Icc 0 T, eLpNorm (fun x ↦ uh x t - u x t) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤ ENNReal.ofReal (EE t)) ∧
      (∀ t ∈ Icc 0 T, (eLpNorm (fun x ↦ uh x t - u x t) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ EE t) :=
  the_Linf hT hΩ_bdd hα_anti hα_pos hα_le hq_nn hq_sum a b c ha_nn hlam hc_lam hu_space hu_time
    hu_joint huh_space huh_time huh_joint hinit hbdy hpde hres_cont hres_top hEE
    (lem_v0w0 hα_anti hα_pos hα_le hq_nn hq_sum hlam le_rfl hEE hEE0
      (fun _ _ ↦ ENNReal.toReal_nonneg) hEE_ivp)
    fun t ht ↦ (hEE_ivp t ht).symm.le

/-- Unconditional constant-coefficient specialization of `cor1_Linf`: when $q$ is constant with
$q_1 = 1$ and $t \mapsto \|R_h(\cdot, t)\|_{L_\infty(\Omega)}$ belongs to $C^1[0, T]$, the bound
holds with `constCoeffZeroInitSoln`. -/
theorem cor1_Linf_constCoeff {n d : ℕ} {T : ℝ} (hT : 0 < T)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α q : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    (hq0 : q 0 = 1) (hq_nn : ∀ i, 0 ≤ q i)
    (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_nn : ∀ k, ∀ x ∈ Ω, 0 ≤ a k x) {lam : ℝ} (hlam : 0 ≤ lam) (hc_lam : ∀ x ∈ Ω, lam ≤ c x)
    {u uh f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (u x))
    (hu_joint : ContinuousOn (Function.uncurry u) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (huh_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ uh y t) x)
    (huh_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (uh x))
    (huh_joint : ContinuousOn (Function.uncurry uh) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (hinit : ∀ x ∈ Ω, uh x 0 = u x 0)
    (hbdy : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Ioc 0 T, uh x t = u x t)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      multitermCaputoDeriv α (fun i _ ↦ q i) (u x) t + ellipticOp a b c (fun y ↦ u y t) x = f x t)
    (hres_cont : ∀ t ∈ Ioc 0 T,
      ContinuousOn (fun x ↦ ellipticPdeResidual α (fun i _ ↦ q i) a b c uh f x t) (Ω : Set _))
    (hres_top : ∀ t ∈ Ioc 0 T,
      eLpNorm (fun x ↦ ellipticPdeResidual α (fun i _ ↦ q i) a b c uh f x t) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤)
    (hR_cd : ContDiffOn ℝ 1 (fun s ↦ (eLpNorm (fun x ↦
      ellipticPdeResidual α (fun i _ ↦ q i) a b c uh f x s) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal) (Icc 0 T)) :
    (∀ x ∈ Ω, ∀ t ∈ Icc 0 T, |uh x t - u x t| ≤ constCoeffZeroInitSoln α q lam (fun s ↦
      (eLpNorm (fun y ↦ ellipticPdeResidual α (fun i _ ↦ q i) a b c uh f y s) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal) t) ∧
    (∀ t ∈ Icc 0 T, eLpNorm (fun x ↦ uh x t - u x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
        ENNReal.ofReal (constCoeffZeroInitSoln α q lam (fun s ↦
          (eLpNorm (fun y ↦ ellipticPdeResidual α (fun i _ ↦ q i) a b c uh f y s) ⊤
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal) t)) := by
  obtain ⟨hreg, h0, hivp⟩ := constCoeffIVPSoln_contDiff hT hα_anti hα_pos hα_le hq0 lam 0 hR_cd
  have hsol_eq : constCoeffIVPSoln α q lam 0 (fun s ↦
      (eLpNorm (fun y ↦ ellipticPdeResidual α (fun i _ ↦ q i) a b c uh f y s) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal) =
      constCoeffZeroInitSoln α q lam (fun s ↦
        (eLpNorm (fun y ↦ ellipticPdeResidual α (fun i _ ↦ q i) a b c uh f y s) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal) := by
    ext s; simp [constCoeffIVPSoln_apply]
  rw [hsol_eq] at hreg h0 hivp
  obtain ⟨hpt, hnorm, _⟩ := cor1_Linf hT hΩ_bdd hα_anti hα_pos hα_le (fun i _ _ ↦ hq_nn i)
    (fun _ _ ↦ by
      rw [Fin.sum_univ_succ, hq0]
      exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ hq_nn i.succ))
    a b c ha_nn hlam hc_lam hu_space hu_time hu_joint huh_space huh_time huh_joint hinit hbdy
    hpde hres_cont hres_top hreg h0 hivp
  exact ⟨hpt, hnorm⟩

/-- Unconditional $\alpha_1 = 1, q_1(t) > 0$ specialization of `cor1_Linf` via `lem_special`: when
$q_i$ and $t \mapsto \|R_h(\cdot, t)\|_{L_\infty(\Omega)}$ are continuous on $[0, T]$, a $C^1[0, T]$
barrier $\mathcal{E} = (D_t^{\bar\alpha} + \lambda)^{-1}\|R_h(\cdot, t)\|_{L_\infty(\Omega)}$
exists and bounds $\|(u_h - u)(t)\|_{L_\infty(\Omega)}$. -/
theorem cor1_Linf_of_alpha_one {n d : ℕ} {T : ℝ} (hT : 0 < T)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα0 : α 0 = 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_cont : ∀ i, ContinuousOn (q i) (Icc 0 T))
    (hq_nn : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ q i t) (hq0_pos : ∀ t ∈ Icc 0 T, 0 < q 0 t)
    (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_nn : ∀ k, ∀ x ∈ Ω, 0 ≤ a k x) {lam : ℝ} (hlam : 0 ≤ lam) (hc_lam : ∀ x ∈ Ω, lam ≤ c x)
    {u uh f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (u x))
    (hu_joint : ContinuousOn (Function.uncurry u) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (huh_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ uh y t) x)
    (huh_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (uh x))
    (huh_joint : ContinuousOn (Function.uncurry uh) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (hinit : ∀ x ∈ Ω, uh x 0 = u x 0)
    (hbdy : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Ioc 0 T, uh x t = u x t)
    (hpde : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      multitermCaputoDeriv α q (u x) t + ellipticOp a b c (fun y ↦ u y t) x = f x t)
    (hres_cont : ∀ t ∈ Ioc 0 T,
      ContinuousOn (fun x ↦ ellipticPdeResidual α q a b c uh f x t) (Ω : Set _))
    (hres_top : ∀ t ∈ Ioc 0 T, eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x t) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤)
    (hR_cont : ContinuousOn (fun s ↦ (eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x s) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal) (Icc 0 T)) :
    ∃ EE : ℝ → ℝ, ContDiffOn ℝ 1 EE (Icc 0 T) ∧ EE 0 = 0 ∧
      (∀ t ∈ Ioc 0 T, multitermCaputoDeriv α q EE t + lam * EE t =
        (eLpNorm (fun x ↦ ellipticPdeResidual α q a b c uh f x t) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal) ∧
      (∀ x ∈ Ω, ∀ t ∈ Icc 0 T, |uh x t - u x t| ≤ EE t) ∧
      (∀ t ∈ Icc 0 T, eLpNorm (fun x ↦ uh x t - u x t) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤ ENNReal.ofReal (EE t)) := by
  obtain ⟨EE, hEE_cd, hEE0, hEE_ivp, _⟩ :=
    lem_special hT hα_anti hα_pos hα0 hq_cont hq0_pos hR_cont lam 0
  have hEE_reg : TimeContLipOn T (α 0) EE :=
    timeContLipOn_of_continuousOn_of_contDiffOn hEE_cd.continuousOn
      (hEE_cd.mono Ioc_subset_Icc_self)
  have hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t := fun t ht ↦ by
    rw [Fin.sum_univ_succ]
    exact add_pos_of_pos_of_nonneg (hq0_pos t (Ioc_subset_Icc_self ht))
      (Finset.sum_nonneg fun i _ ↦ hq_nn i.succ t (Ioc_subset_Icc_self ht))
  obtain ⟨hpt, hnorm, _⟩ := cor1_Linf hT hΩ_bdd hα_anti hα_pos hα0.le
    (fun i t ht ↦ hq_nn i t (Ioc_subset_Icc_self ht)) hq_sum a b c ha_nn hlam hc_lam hu_space
    hu_time hu_joint huh_space huh_time huh_joint hinit hbdy hpde hres_cont hres_top hEE_reg
    hEE0 hEE_ivp
  exact ⟨EE, hEE_cd, hEE0, hEE_ivp, hpt, hnorm⟩

end LinfPosterioriBounds

end Papers.arxiv_2202_13357
