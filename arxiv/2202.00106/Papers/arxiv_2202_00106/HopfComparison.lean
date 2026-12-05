module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiří Benedikt, Petr Girg, Lukáš Kotrla,
   Peter Takáč, "On the strong comparison principle for degenerate elliptic problems with
   convection", arXiv:2202.00106 (v1), https://arxiv.org/abs/2202.00106, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126267. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00106.InteriorMeeting

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Hopf Boundary Point Comparison, Global Strong Comparison, and Drift Repairs

This module formalizes the boundary-point Hopf analysis and global Strong Comparison Principle
under Hypothesis $\mathbf{H}_{\pm 1}$ for one-dimensional degenerate $p$-Laplacian Dirichlet
problems ($p > 2$) with convection satisfying Hypothesis **(M)** and zero reaction
$\varphi \equiv 0$, together with verified counterexamples to two source-paper boundary claims
and sharp repaired Hopf boundary theorems under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2202.00106».nonneg_of_dirichlet_nonneg_source`,
  `Papers.«arxiv-2202.00106».strict_pos_of_hypothesisHpm1`,
  `Papers.«arxiv-2202.00106».thm_hopf_global_scp_interior`:
  unconditional nonnegativity, strict interior positivity of $v$, global interior strict
  comparison $0 \le u(x) < v(x)$ on $(-1, 1)$ ($P_1 = (-1, 1)$, $P_0 = \emptyset$), and weak
  boundary slope ordering under Hypothesis **(M)** and Hypothesis $\mathbf{H}_{\pm 1}$.
* `Papers.«arxiv-2202.00106».lem_3_7_printed_sign_false`:
  proof that $v'(-1) \ge 0$ and $v'(1) \le 0$ hold for every Dirichlet solution under Hypothesis
  **(M)** and Hypothesis $\mathbf{H}_{\pm 1}$, refuting the printed reversed-sign inequality
  $v'(-1) < 0 < v'(1)$.
* `Papers.«arxiv-2202.00106».hopfCounterexampleDrift`,
  `Papers.«arxiv-2202.00106».hopfCounterexampleV`,
  `Papers.«arxiv-2202.00106».hopfCounterexampleG`,
  `Papers.«arxiv-2202.00106».erratum_2_hopf_boundary_counterexample`:
  smooth $p = 4$ counterexample with $b(x) = 100 x$, $u \equiv 0$, $v(x) = (1 - x^2)^2$
  satisfying Hypothesis **(M)** and Hypothesis $\mathbf{H}_{\pm 1}$ for which
  $u'(\pm 1) = v'(\pm 1) = 0$ and uniform boundary ellipticity $D(u', v') \ge c > 0$ fails near
  $\pm 1$.
* `Papers.«arxiv-2202.00106».lem_hopf_left_of_drift_nonneg`,
  `Papers.«arxiv-2202.00106».lem_hopf_left_of_source_pos`,
  `Papers.«arxiv-2202.00106».lem_hopf_right_of_drift_nonpos`,
  `Papers.«arxiv-2202.00106».lem_hopf_right_of_source_pos`:
  one-sided nonlinear and linearized Hopf boundary point comparison lemmas at $x = -1$ (under
  $b(-1) \ge 0$ or a positive essential lower bound on $g$ near $-1$) and at $x = 1$ (under
  $b(1) \le 0$ or a positive essential lower bound on $g$ near $1$).
* `Papers.«arxiv-2202.00106».eqOn_zero_of_hypothesisM_endpoints`,
  `Papers.«arxiv-2202.00106».lem_hopf_max_repaired_zero_drift`,
  `Papers.«arxiv-2202.00106».thm_hopf_global_scp_repaired_zero_drift`,
  `Papers.«arxiv-2202.00106».lem_hopf_max_repaired_pos_source`,
  `Papers.«arxiv-2202.00106».thm_hopf_global_scp_repaired_pos_source`:
  sharp two-sided repaired Hopf boundary point lemma and Global Strong Comparison Principle
  for zero drift $b \equiv 0$ and for general Hypothesis **(M)** drifts with source $g$
  essentially bounded away from zero near $\pm 1$.
* `Papers.«arxiv-2202.00106».concrete_hopf_scp_witness`:
  intended-domain non-vacuity witness instantiating both repaired global theorems on concrete
  nonzero $p = 4$ solutions with both zero drift and adverse nonconstant drift $b(x) = x$.

## Source correspondence

* Hypothesis $\mathbf{H}_{\pm 1}$, Lemma `\label{lem-Hopf_Max:+-1}`, and Theorem
  `\label{thm-Hopf's_SCP}` in `arXiv:2202.00106v1` (§3.2, lines 2353–2536).
-/

public section

namespace Papers.arxiv_2202_00106

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-! ### Private auxiliary lemmas -/

private lemma volume_inter_lt_eq_zero_of_ae_eq {f g : ℝ → ℝ} {A B : Set ℝ}
    (hA : MeasurableSet A) (hBA : B ⊆ A) (hfg : f =ᵐ[volume.restrict A] g) :
    volume ({x ∈ Set.Ioo (-1) 1 | f x < g x} ∩ B) = 0 := by
  have hae : ∀ᵐ x ∂volume, x ∈ A → f x = g x := (ae_restrict_iff' hA).mp hfg
  have hnull : volume {x : ℝ | ¬ (x ∈ A → f x = g x)} = 0 := ae_iff.mp hae
  refine measure_mono_null (fun x hx ↦ ?_) hnull
  intro hEq
  exact hx.1.2.ne (hEq (hBA hx.2))

private lemma hypothesisHpm1_zero_left {f g : ℝ → ℝ} (hH : HypothesisHpm1 f g) :
    HypothesisHpm1 (fun _ ↦ 0) g := by
  obtain ⟨_, hg, hfg_both, hpos⟩ := hypothesisHpm1_iff.mp hH
  rw [hypothesisHpm1_iff]
  refine ⟨memLp_top_const (0 : ℝ), hg, ?_, fun δ hδ ↦ ?_⟩
  · filter_upwards [hfg_both] with x hx
    exact ⟨le_rfl, hx.1.trans hx.2⟩
  · have hf_nonneg : ∀ᵐ x ∂volume, x ∈ Set.Ioo (-1) 1 → 0 ≤ f x :=
      (ae_restrict_iff' measurableSet_Ioo).mp (hfg_both.mono fun _ hx ↦ hx.1)
    have hnull : volume {x : ℝ | ¬ (x ∈ Set.Ioo (-1) 1 → 0 ≤ f x)} = 0 := ae_iff.mp hf_nonneg
    have hlift : ∀ S : Set ℝ,
        0 < volume ({x ∈ Set.Ioo (-1) 1 | f x < g x} ∩ S) →
        0 < volume ({x ∈ Set.Ioo (-1) 1 | 0 < g x} ∩ S) := fun S hS ↦ by
      have hsub : {x ∈ Set.Ioo (-1) 1 | f x < g x} ∩ S ⊆
          ({x ∈ Set.Ioo (-1) 1 | 0 < g x} ∩ S) ∪
            {x : ℝ | ¬ (x ∈ Set.Ioo (-1) 1 → 0 ≤ f x)} := by
        intro x ⟨⟨hxI, hlt⟩, hxS⟩
        by_cases hf0 : 0 ≤ f x
        · exact Or.inl ⟨⟨hxI, hf0.trans_lt hlt⟩, hxS⟩
        · exact Or.inr fun h ↦ hf0 (h hxI)
      have hle := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
      rw [hnull, add_zero] at hle
      exact hS.trans_le hle
    exact ⟨hlift _ (hpos δ hδ).1, hlift _ (hpos δ hδ).2⟩

private lemma derivWithin_zero_Icc (x : ℝ) :
    derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc (-1) 1) x = 0 :=
  congrFun (derivWithin_const (Set.Icc (-1) 1) (0 : ℝ)) x

private lemma derivWithin_left_le_of_le {u v : ℝ → ℝ}
    (hu : DifferentiableWithinAt ℝ u (Set.Icc (-1) 1) (-1))
    (hv : DifferentiableWithinAt ℝ v (Set.Icc (-1) 1) (-1))
    (hleft : u (-1) = v (-1)) (hle : ∀ x ∈ Set.Icc (-1) 1, u x ≤ v x) :
    derivWithin u (Set.Icc (-1) 1) (-1) ≤ derivWithin v (Set.Icc (-1) 1) (-1) := by
  have hdiff : HasDerivWithinAt (fun x ↦ v x - u x)
      (derivWithin v (Set.Icc (-1) 1) (-1) - derivWithin u (Set.Icc (-1) 1) (-1))
      (Set.Icc (-1) 1) (-1) := hv.hasDerivWithinAt.sub hu.hasDerivWithinAt
  have htend := hasDerivWithinAt_iff_tendsto_slope.mp hdiff
  have hle_nhds : 𝓝[>] (-1 : ℝ) ≤ 𝓝[Set.Icc (-1) 1 \ {-1}] (-1) :=
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1))
      fun x hx ↦ ⟨Set.Ioo_subset_Icc_self hx, hx.1.ne'⟩)
  have hnonneg : 0 ≤ derivWithin v (Set.Icc (-1) 1) (-1) -
      derivWithin u (Set.Icc (-1) 1) (-1) := by
    refine ge_of_tendsto (htend.mono_left hle_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with x hx
    rw [slope_def_field]
    refine div_nonneg ?_ (sub_pos.mpr hx.1).le
    linarith [hle x (Set.Ioo_subset_Icc_self hx), hleft]
  linarith

private lemma derivWithin_right_le_of_le {u v : ℝ → ℝ}
    (hu : DifferentiableWithinAt ℝ u (Set.Icc (-1) 1) 1)
    (hv : DifferentiableWithinAt ℝ v (Set.Icc (-1) 1) 1)
    (hright : u 1 = v 1) (hle : ∀ x ∈ Set.Icc (-1) 1, u x ≤ v x) :
    derivWithin v (Set.Icc (-1) 1) 1 ≤ derivWithin u (Set.Icc (-1) 1) 1 := by
  have hdiff : HasDerivWithinAt (fun x ↦ v x - u x)
      (derivWithin v (Set.Icc (-1) 1) 1 - derivWithin u (Set.Icc (-1) 1) 1)
      (Set.Icc (-1) 1) 1 := hv.hasDerivWithinAt.sub hu.hasDerivWithinAt
  have htend := hasDerivWithinAt_iff_tendsto_slope.mp hdiff
  have hle_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Icc (-1) 1 \ {1}] 1 :=
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1))
      fun x hx ↦ ⟨Set.Ioo_subset_Icc_self hx, hx.2.ne⟩)
  have hnonpos : derivWithin v (Set.Icc (-1) 1) 1 -
      derivWithin u (Set.Icc (-1) 1) 1 ≤ 0 := by
    refine le_of_tendsto (htend.mono_left hle_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with x hx
    rw [slope_def_field]
    refine div_nonpos_of_nonneg_of_nonpos ?_ (sub_neg.mpr hx.2).le
    linarith [hle x (Set.Ioo_subset_Icc_self hx), hright]
  linarith

private lemma derivWithin_Icc_sub_eq {a c a' c' : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc a c)) (ha : a ≤ a') (hac' : a' < c') (hc : c' ≤ c)
    {x : ℝ} (hx : x ∈ Set.Icc a' c') :
    derivWithin u (Set.Icc a' c') x = derivWithin u (Set.Icc a c) x := by
  have hsub : Set.Icc a' c' ⊆ Set.Icc a c := Set.Icc_subset_Icc ha hc
  have hhas : HasDerivWithinAt u (derivWithin u (Set.Icc a c) x) (Set.Icc a c) x :=
    (hu.differentiableOn one_ne_zero x (hsub hx)).hasDerivWithinAt
  exact (hhas.mono hsub).derivWithin (uniqueDiffOn_Icc hac' x hx)

private lemma derivWithin_comp_neg_Icc {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc (-1) 1)) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    derivWithin (fun t ↦ u (-t)) (Set.Icc (-1) 1) x =
      -derivWithin u (Set.Icc (-1) 1) (-x) := by
  have hmaps : Set.MapsTo (fun t : ℝ ↦ -t) (Set.Icc (-1) 1) (Set.Icc (-1) 1) := by
    intro t ⟨ht1, ht2⟩
    exact ⟨by linarith, by linarith⟩
  have hnegx : -x ∈ Set.Icc (-1) 1 := hmaps hx
  have hdu : HasDerivWithinAt u (derivWithin u (Set.Icc (-1) 1) (-x)) (Set.Icc (-1) 1) (-x) :=
    (hu.differentiableOn one_ne_zero (-x) hnegx).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (u ∘ fun t : ℝ ↦ -t)
      (derivWithin u (Set.Icc (-1) 1) (-x) * (-1)) (Set.Icc (-1) 1) x :=
    hdu.comp x (hasDerivAt_neg x).hasDerivWithinAt hmaps
  have hderiv := hcomp.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) x hx)
  simpa only [Function.comp_def, mul_neg_one] using hderiv

private lemma secantDiffusion_neg_neg (p ξ η : ℝ) :
    secantDiffusion p (-ξ) (-η) = secantDiffusion p ξ η := by
  rw [secantDiffusion_apply, secantDiffusion_apply]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show (1 - θ) * -ξ + θ * -η = -((1 - θ) * ξ + θ * η) by ring, abs_neg]

private lemma measurePreserving_neg_restrict_Ioo {a c : ℝ} :
    MeasurePreserving (fun x : ℝ ↦ -x)
      (volume.restrict (Set.Ioo (-c) (-a))) (volume.restrict (Set.Ioo a c)) := by
  have hneg : ∀ x : ℝ, (LinearIsometryEquiv.neg ℝ) x = -x := fun _ ↦ rfl
  have hpre : (LinearIsometryEquiv.neg ℝ) ⁻¹' Set.Ioo a c = Set.Ioo (-c) (-a) := by
    ext x
    simp only [Set.mem_preimage, hneg, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [← hpre]
  exact (LinearIsometryEquiv.neg ℝ).measurePreserving.restrict_preimage measurableSet_Ioo

private lemma hypothesisM_comp_neg {b : ℝ → ℝ} (hM : HypothesisM b (fun _ _ ↦ 0)) :
    HypothesisM (fun x ↦ -b (-x)) (fun _ _ ↦ 0) := by
  obtain ⟨hb_c1, hb_deriv⟩ := hypothesisM_zero_iff.mp hM
  rw [hypothesisM_zero_iff]
  have hmaps : Set.MapsTo (fun t : ℝ ↦ -t) (Set.Icc (-1) 1) (Set.Icc (-1) 1) :=
    fun t ⟨ht1, ht2⟩ ↦ ⟨by linarith, by linarith⟩
  refine ⟨(hb_c1.comp contDiff_neg.contDiffOn hmaps).neg, fun x hx ↦ ?_⟩
  have hnegx : -x ∈ Set.Ioo (-1) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hdb : HasDerivAt b (deriv b (-x)) (-x) :=
    ((hb_c1.differentiableOn one_ne_zero (-x) (Set.Ioo_subset_Icc_self hnegx)).differentiableAt
      (Icc_mem_nhds hnegx.1 hnegx.2)).hasDerivAt
  have hcomp : HasDerivAt (fun t ↦ -b (-t)) (-(deriv b (-x) * (-1))) x :=
    (hdb.comp x (hasDerivAt_neg x)).neg
  rw [hcomp.deriv]
  linarith [hb_deriv (-x) hnegx]

private lemma hypothesisHpm1_comp_neg {f g : ℝ → ℝ} (hH : HypothesisHpm1 f g) :
    HypothesisHpm1 (fun x ↦ f (-x)) (fun x ↦ g (-x)) := by
  obtain ⟨hf, hg, hfg, hpos⟩ := hypothesisHpm1_iff.mp hH
  have hmp : MeasurePreserving (fun x : ℝ ↦ -x)
      (volume.restrict (Set.Ioo (-1) 1)) (volume.restrict (Set.Ioo (-1) 1)) := by
    simpa only [neg_neg] using measurePreserving_neg_restrict_Ioo (a := -1) (c := 1)
  rw [hypothesisHpm1_iff]
  refine ⟨hf.comp_measurePreserving hmp, hg.comp_measurePreserving hmp,
    hmp.quasiMeasurePreserving.ae hfg, fun δ hδ ↦ ?_⟩
  have hvol : ∀ S : Set ℝ, volume ((fun x : ℝ ↦ -x) ⁻¹' S) = volume S := fun S ↦
    (LinearIsometryEquiv.neg ℝ).measurePreserving.measure_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding S
  have hpreL : (fun x : ℝ ↦ -x) ⁻¹' ({x ∈ Set.Ioo (-1) 1 | f x < g x} ∩ Set.Ioo (1 - δ) 1) =
      {x ∈ Set.Ioo (-1) 1 | f (-x) < g (-x)} ∩ Set.Ioo (-1) (-1 + δ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hlt⟩, h3, h4⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, hlt⟩, by linarith, by linarith⟩
    · rintro ⟨⟨⟨h1, h2⟩, hlt⟩, h3, h4⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, hlt⟩, by linarith, by linarith⟩
  have hpreR : (fun x : ℝ ↦ -x) ⁻¹' ({x ∈ Set.Ioo (-1) 1 | f x < g x} ∩ Set.Ioo (-1) (-1 + δ)) =
      {x ∈ Set.Ioo (-1) 1 | f (-x) < g (-x)} ∩ Set.Ioo (1 - δ) 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hlt⟩, h3, h4⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, hlt⟩, by linarith, by linarith⟩
    · rintro ⟨⟨⟨h1, h2⟩, hlt⟩, h3, h4⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, hlt⟩, by linarith, by linarith⟩
  rw [← hpreL, hvol, ← hpreR, hvol]
  exact ⟨(hpos δ hδ).2, (hpos δ hδ).1⟩

private lemma pLaplaceFlux_four (t : ℝ) : pLaplaceFlux 4 t = t ^ 3 := by
  rw [pLaplaceFlux_apply, show (4 : ℝ) - 2 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
  ring

private lemma secantDiffusion_four_zero (η : ℝ) : secantDiffusion 4 0 η = η ^ 2 := by
  by_cases hη : η = 0
  · subst hη
    rw [secantDiffusion_zero_zero (by norm_num)]
    norm_num
  · have h := pLaplaceFlux_sub_eq_secantDiffusion (by norm_num : (2 : ℝ) < 4) η 0
    rw [pLaplaceFlux_zero, pLaplaceFlux_four, secantDiffusion_comm, sub_zero, sub_zero] at h
    have hmul : secantDiffusion 4 0 η * η = η ^ 2 * η := by
      linarith [show η ^ 3 = η ^ 2 * η by ring]
    exact mul_right_cancel₀ hη hmul

/-! ### Unconditional nonnegativity, strict positivity, and global interior comparison -/

/-- Nonnegativity of homogeneous Dirichlet weak solutions with a.e. nonnegative bounded source
under Hypothesis **(M)** with zero reaction. -/
theorem nonneg_of_dirichlet_nonneg_source {p : ℝ} {b f u : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1) 1), 0 ≤ f x)
    (hu : IsDirichletWeakSolution p b (fun _ _ ↦ 0) f u) :
    ∀ x ∈ Set.Icc (-1) 1, 0 ≤ u x := by
  obtain ⟨hu_sol, hu_m1, hu_1⟩ := isDirichletWeakSolution_iff.mp hu
  have h0_sol : IsWeakSolution p b (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) :=
    isWeakSolution_iff.mpr
      (isDirichletWeakSolution_iff.mp (IsWeakSolution.zero_solution (by linarith : 1 < p) b)).1
  exact prop_weak_comparison hp hM (memLp_top_const (0 : ℝ)) hf hf_nonneg h0_sol
    (isWeakSolution_iff.mpr hu_sol) (by linarith) (by linarith)

/-- Unconditional global interior Strong Comparison Principle and weak boundary slope ordering
under Hypothesis **(M)** with zero reaction and Hypothesis $\mathbf{H}_{\pm 1}$: without any
additional assumption on the boundary values of $b$, we have $P_1 = (-1, 1)$, $P_0 = \emptyset$,
$0 \le u(x) < v(x)$ for all $x \in (-1, 1)$, and
$v'(1) \le u'(1) \le 0 \le u'(-1) \le v'(-1)$. -/
theorem thm_hopf_global_scp_interior {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0)) (hH : HypothesisHpm1 f g)
    (hu : IsDirichletWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p b (fun _ _ ↦ 0) g v) :
    strictComparisonSet u v = Set.Ioo (-1) 1 ∧
      coincidenceSet u v = ∅ ∧
      (∀ x ∈ Set.Ioo (-1) 1, 0 ≤ u x ∧ u x < v x) ∧
      derivWithin v (Set.Icc (-1) 1) 1 ≤ derivWithin u (Set.Icc (-1) 1) 1 ∧
      derivWithin u (Set.Icc (-1) 1) 1 ≤ 0 ∧
      0 ≤ derivWithin u (Set.Icc (-1) 1) (-1) ∧
      derivWithin u (Set.Icc (-1) 1) (-1) ≤ derivWithin v (Set.Icc (-1) 1) (-1) := by
  obtain ⟨hf, hg, hfg_both, hpos⟩ := hypothesisHpm1_iff.mp hH
  have hf_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1) 1), 0 ≤ f x :=
    hfg_both.mono fun _ hx ↦ hx.1
  have hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g :=
    hfg_both.mono fun _ hx ↦ hx.2
  obtain ⟨hu_sol, hu_m1, hu_1⟩ := isDirichletWeakSolution_iff.mp hu
  obtain ⟨hv_sol, hv_m1, hv_1⟩ := isDirichletWeakSolution_iff.mp hv
  obtain ⟨hb_c1, _⟩ := hypothesisM_zero_iff.mp hM
  have hu_nonneg : ∀ x ∈ Set.Icc (-1) 1, 0 ≤ u x :=
    nonneg_of_dirichlet_nonneg_source hp hM hf hf_nonneg hu
  have huv_le : ∀ x ∈ Set.Icc (-1) 1, u x ≤ v x :=
    prop_weak_comparison hp hM hf hg hfg (isWeakSolution_iff.mpr hu_sol)
      (isWeakSolution_iff.mpr hv_sol) (by linarith) (by linarith)
  have hP1 : strictComparisonSet u v = Set.Ioo (-1) 1 := by
    obtain ⟨_, _, hcases⟩ := prop_interval_scp hp hM hf hg hfg
      (isWeakSolution_iff.mpr hu_sol) (isWeakSolution_iff.mpr hv_sol) (by linarith) (by linarith)
    rcases hcases with ⟨_, _, _, hfg_eq⟩ |
        ⟨a_neg, a_pos, ha_neg_ge, _, ha_pos_le, hP1_eq, hleft_case, hright_case, _⟩
    · exfalso
      have hH0 := (hypothesisH0_iff.mp hH.hypothesisH0).2.2.2
      have hnull := volume_inter_lt_eq_zero_of_ae_eq measurableSet_Ioo
        (Set.Subset.refl (Set.Ioo (-1) 1)) hfg_eq
      rw [Set.inter_eq_left.mpr (Set.sep_subset _ _)] at hnull
      exact hH0.ne' hnull
    · have ha_neg_eq : a_neg = -1 := by
        by_contra hne
        have hlt : -1 < a_neg := lt_of_le_of_ne ha_neg_ge (Ne.symm hne)
        have hfg_left := (hleft_case hlt).2.1
        have hnull := volume_inter_lt_eq_zero_of_ae_eq measurableSet_Ioc
          (show Set.Ioo (-1) (-1 + (a_neg + 1)) ⊆ Set.Ioc (-1) a_neg by
            rw [show -1 + (a_neg + 1) = a_neg by ring]
            exact Set.Ioo_subset_Ioc_self) hfg_left
        exact (hpos (a_neg + 1) (by linarith)).1.ne' hnull
      have ha_pos_eq : a_pos = 1 := by
        by_contra hne
        have hlt : a_pos < 1 := lt_of_le_of_ne ha_pos_le hne
        have hfg_right := (hright_case hlt).2.1
        have hnull := volume_inter_lt_eq_zero_of_ae_eq measurableSet_Ico
          (show Set.Ioo (1 - (1 - a_pos)) 1 ⊆ Set.Ico a_pos 1 by
            rw [show 1 - (1 - a_pos) = a_pos by ring]
            exact Set.Ioo_subset_Ico_self) hfg_right
        exact (hpos (1 - a_pos) (by linarith)).2.ne' hnull
      rw [hP1_eq, ha_neg_eq, ha_pos_eq]
  have hP0 : coincidenceSet u v = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx0
    have hx1 : x ∈ strictComparisonSet u v := by
      rw [hP1]
      exact (mem_coincidenceSet_iff.mp hx0).1
    exact Set.disjoint_left.mp (disjoint_coincidenceSet_strictComparisonSet u v) hx0 hx1
  have hu_c1 : ContDiffOn ℝ 1 u (Set.Icc (-1) 1) :=
    hu_sol.contDiffOn hb_c1.continuousOn continuousOn_const hf
  have hv_c1 : ContDiffOn ℝ 1 v (Set.Icc (-1) 1) :=
    hv_sol.contDiffOn hb_c1.continuousOn continuousOn_const hg
  have h0_diff_m1 : DifferentiableWithinAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc (-1) 1) (-1) :=
    differentiableWithinAt_const 0
  have h0_diff_1 : DifferentiableWithinAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc (-1) 1) 1 :=
    differentiableWithinAt_const 0
  have hu_diff_m1 : DifferentiableWithinAt ℝ u (Set.Icc (-1) 1) (-1) :=
    hu_c1.differentiableOn one_ne_zero (-1) (Set.left_mem_Icc.mpr (by norm_num))
  have hu_diff_1 : DifferentiableWithinAt ℝ u (Set.Icc (-1) 1) 1 :=
    hu_c1.differentiableOn one_ne_zero 1 (Set.right_mem_Icc.mpr (by norm_num))
  have hv_diff_m1 : DifferentiableWithinAt ℝ v (Set.Icc (-1) 1) (-1) :=
    hv_c1.differentiableOn one_ne_zero (-1) (Set.left_mem_Icc.mpr (by norm_num))
  have hv_diff_1 : DifferentiableWithinAt ℝ v (Set.Icc (-1) 1) 1 :=
    hv_c1.differentiableOn one_ne_zero 1 (Set.right_mem_Icc.mpr (by norm_num))
  have hu'_m1_nonneg : 0 ≤ derivWithin u (Set.Icc (-1) 1) (-1) := by
    rw [← derivWithin_zero_Icc (-1)]
    exact derivWithin_left_le_of_le h0_diff_m1 hu_diff_m1 hu_m1.symm hu_nonneg
  have hu'_1_nonpos : derivWithin u (Set.Icc (-1) 1) 1 ≤ 0 := by
    rw [← derivWithin_zero_Icc 1]
    exact derivWithin_right_le_of_le h0_diff_1 hu_diff_1 hu_1.symm hu_nonneg
  refine ⟨hP1, hP0, fun x hx ↦ ⟨hu_nonneg x (Set.Ioo_subset_Icc_self hx), ?_⟩,
    derivWithin_right_le_of_le hu_diff_1 hv_diff_1 (by linarith) huv_le,
    hu'_1_nonpos, hu'_m1_nonneg,
    derivWithin_left_le_of_le hu_diff_m1 hv_diff_m1 (by linarith) huv_le⟩
  have hx1 : x ∈ strictComparisonSet u v := by rwa [hP1]
  exact (mem_strictComparisonSet_iff.mp hx1).2

/-- Unconditional strict interior positivity $v(x) > 0$ for all $x \in (-1, 1)$ under
Hypothesis **(M)** with zero reaction and Hypothesis $\mathbf{H}_{\pm 1}$. -/
theorem strict_pos_of_hypothesisHpm1 {p : ℝ} {b f g v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0)) (hH : HypothesisHpm1 f g)
    (hv : IsDirichletWeakSolution p b (fun _ _ ↦ 0) g v) :
    ∀ x ∈ Set.Ioo (-1) 1, 0 < v x := by
  have h := thm_hopf_global_scp_interior hp hM (hypothesisHpm1_zero_left hH)
    (IsWeakSolution.zero_solution (by linarith) b) hv
  exact fun x hx ↦ (h.2.2.1 x hx).2

/-! ### Disproofs of the printed reversed-sign and unconstrained boundary Hopf claims -/

/-- Under Hypothesis **(M)** with zero reaction and Hypothesis $\mathbf{H}_{\pm 1}$, every
homogeneous Dirichlet weak solution $v$ satisfies $v'(-1) \ge 0$ and $v'(1) \le 0$; in
particular, the reversed-sign inequality $v'(-1) < 0 < v'(1)$ never holds. -/
theorem lem_3_7_printed_sign_false {p : ℝ} {b f g v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0)) (hH : HypothesisHpm1 f g)
    (hv : IsDirichletWeakSolution p b (fun _ _ ↦ 0) g v) :
    0 ≤ derivWithin v (Set.Icc (-1) 1) (-1) ∧
      derivWithin v (Set.Icc (-1) 1) 1 ≤ 0 ∧
      ¬ (derivWithin v (Set.Icc (-1) 1) (-1) < 0 ∧ 0 < derivWithin v (Set.Icc (-1) 1) 1) := by
  have h := thm_hopf_global_scp_interior hp hM (hypothesisHpm1_zero_left hH)
    (IsWeakSolution.zero_solution (by linarith) b) hv
  have hd0_m1 := derivWithin_zero_Icc (-1)
  have hd0_1 := derivWithin_zero_Icc 1
  have hvm1 : 0 ≤ derivWithin v (Set.Icc (-1) 1) (-1) := by
    have := h.2.2.2.2.2.2
    linarith
  have hv1 : derivWithin v (Set.Icc (-1) 1) 1 ≤ 0 := by
    have := h.2.2.2.1
    linarith
  exact ⟨hvm1, hv1, fun ⟨h1, _⟩ ↦ by linarith⟩

/-- Linear increasing convection drift $b(x) = 100 x$ for the smooth $p = 4$ boundary-Hopf
counterexample. -/
def hopfCounterexampleDrift (x : ℝ) : ℝ := 100 * x

theorem hopfCounterexampleDrift_def : hopfCounterexampleDrift = fun x ↦ 100 * x := by rfl

@[simp]
theorem hopfCounterexampleDrift_apply (x : ℝ) : hopfCounterexampleDrift x = 100 * x := by rfl

/-- Smooth Dirichlet profile $v(x) = (1 - x^2)^2$ vanishing quadratically at $x = \pm 1$. -/
def hopfCounterexampleV (x : ℝ) : ℝ := (1 - x ^ 2) ^ 2

theorem hopfCounterexampleV_def : hopfCounterexampleV = fun x ↦ (1 - x ^ 2) ^ 2 := by rfl

@[simp]
theorem hopfCounterexampleV_apply (x : ℝ) : hopfCounterexampleV x = (1 - x ^ 2) ^ 2 := by rfl

/-- Smooth source $g(x) = 4 x^2 (1 - x^2) (100 + 48 (1 - x^2)(1 - 3 x^2))$ satisfying
$-(|v'|^2 v')' - b(x) v'(x) = g(x)$ for $b(x) = 100 x$ and $v(x) = (1 - x^2)^2$. -/
def hopfCounterexampleG (x : ℝ) : ℝ :=
  4 * x ^ 2 * (1 - x ^ 2) * (100 + 48 * (1 - x ^ 2) * (1 - 3 * x ^ 2))

theorem hopfCounterexampleG_def :
    hopfCounterexampleG =
      fun x ↦ 4 * x ^ 2 * (1 - x ^ 2) * (100 + 48 * (1 - x ^ 2) * (1 - 3 * x ^ 2)) := by
  rfl

@[simp]
theorem hopfCounterexampleG_apply (x : ℝ) :
    hopfCounterexampleG x =
      4 * x ^ 2 * (1 - x ^ 2) * (100 + 48 * (1 - x ^ 2) * (1 - 3 * x ^ 2)) := by
  rfl

private lemma hasDerivAt_hopfCounterexampleV (x : ℝ) :
    HasDerivAt hopfCounterexampleV (-4 * x * (1 - x ^ 2)) x := by
  rw [hopfCounterexampleV_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (0 - 2 * x ^ (2 - 1)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
  have h2 := h1.pow 2
  convert h2 using 1
  ring

private lemma derivWithin_hopfCounterexampleV {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    derivWithin hopfCounterexampleV (Set.Icc (-1) 1) x = -4 * x * (1 - x ^ 2) :=
  (hasDerivAt_hopfCounterexampleV x).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) x hx)

private lemma memLp_top_of_continuousOn_Icc {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (-1) 1)) :
    MemLp h ⊤ (volume.restrict (Set.Ioo (-1) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  refine memLp_top_of_bound (hh.mono Set.Ioo_subset_Icc_self |>.aestronglyMeasurable
    measurableSet_Ioo) C ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact Filter.Eventually.of_forall fun x hx ↦ hC x (Set.Ioo_subset_Icc_self hx)

/-- Smooth $p = 4$ counterexample to strict boundary Hopf inequalities and uniform boundary
ellipticity when convection $b$ is nonzero at $\pm 1$: $b(x) = 100 x$, $u \equiv 0$,
$v(x) = (1 - x^2)^2$ satisfy Hypothesis **(M)** with $\varphi \equiv 0$, Hypothesis
$\mathbf{H}_{\pm 1}$, and the homogeneous Dirichlet weak formulation, yet
$u'(\pm 1) = v'(\pm 1) = 0$ and `secantDiffusionFunc 4 (fun _ ↦ 0) hopfCounterexampleV` is not
uniformly bounded below by any positive constant near $\pm 1$. -/
theorem erratum_2_hopf_boundary_counterexample :
    (2 : ℝ) < 4 ∧
      HypothesisM hopfCounterexampleDrift (fun _ _ ↦ 0) ∧
      HypothesisHpm1 (fun _ ↦ 0) hopfCounterexampleG ∧
      IsDirichletWeakSolution 4 hopfCounterexampleDrift (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsDirichletWeakSolution 4 hopfCounterexampleDrift (fun _ _ ↦ 0)
        hopfCounterexampleG hopfCounterexampleV ∧
      derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc (-1) 1) (-1) = 0 ∧
      derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc (-1) 1) 1 = 0 ∧
      derivWithin hopfCounterexampleV (Set.Icc (-1) 1) (-1) = 0 ∧
      derivWithin hopfCounterexampleV (Set.Icc (-1) 1) 1 = 0 ∧
      ¬ (∃ δ > 0, ∃ c > 0,
        ∀ x ∈ Set.Ioo (-1) (-1 + δ) ∪ Set.Ioo (1 - δ) 1,
          c ≤ secantDiffusionFunc 4 (fun _ ↦ 0) hopfCounterexampleV x) := by
  have hb_c1 : ContDiff ℝ 1 hopfCounterexampleDrift := by
    rw [hopfCounterexampleDrift_def]
    fun_prop
  have hM : HypothesisM hopfCounterexampleDrift (fun _ _ ↦ 0) := by
    rw [hypothesisM_zero_iff]
    refine ⟨hb_c1.contDiffOn, fun x _ ↦ ?_⟩
    have hd : HasDerivAt hopfCounterexampleDrift 100 x := by
      rw [hopfCounterexampleDrift_def]
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (100 : ℝ)
    rw [hd.deriv]
    norm_num
  have hg_cont : Continuous hopfCounterexampleG := by
    rw [hopfCounterexampleG_def]
    fun_prop
  have hg_memLp : MemLp hopfCounterexampleG ⊤ (volume.restrict (Set.Ioo (-1) 1)) :=
    memLp_top_of_continuousOn_Icc hg_cont.continuousOn
  have hg_quad : ∀ x : ℝ, 84 ≤ 100 + 48 * (1 - x ^ 2) * (1 - 3 * x ^ 2) := fun x ↦ by
    nlinarith [sq_nonneg (x ^ 2 - 2 / 3)]
  have hg_nonneg : ∀ x ∈ Set.Ioo (-1) 1, 0 ≤ hopfCounterexampleG x := fun x hx ↦ by
    rw [hopfCounterexampleG_apply]
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hq : 0 < 100 + 48 * (1 - x ^ 2) * (1 - 3 * x ^ 2) := by linarith [hg_quad x]
    positivity
  have hg_pos : ∀ x ∈ Set.Ioo (-1) 1, x ≠ 0 → 0 < hopfCounterexampleG x := fun x hx hx0 ↦ by
    rw [hopfCounterexampleG_apply]
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hq : 0 < 100 + 48 * (1 - x ^ 2) * (1 - 3 * x ^ 2) := by linarith [hg_quad x]
    positivity
  have hH : HypothesisHpm1 (fun _ ↦ 0) hopfCounterexampleG := by
    rw [hypothesisHpm1_iff]
    refine ⟨memLp_top_const (0 : ℝ), hg_memLp, ?_, fun δ hδ ↦ ?_⟩
    · rw [ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall fun x hx ↦ ⟨le_rfl, hg_nonneg x hx⟩
    · set δ' : ℝ := min δ 1
      have hδ'_pos : 0 < δ' := lt_min hδ one_pos
      have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
      have hδ'_le_1 : δ' ≤ 1 := min_le_right _ _
      have hL : Set.Ioo (-1) (-1 + δ') ⊆
          {x ∈ Set.Ioo (-1) 1 | 0 < hopfCounterexampleG x} ∩ Set.Ioo (-1) (-1 + δ) := by
        intro x hx
        have hxI : x ∈ Set.Ioo (-1) 1 := ⟨hx.1, by linarith [hx.2, hδ'_le_1]⟩
        exact ⟨⟨hxI, hg_pos x hxI (by linarith [hx.2, hδ'_le_1])⟩, hx.1,
          by linarith [hx.2, hδ'_le_δ]⟩
      have hR : Set.Ioo (1 - δ') 1 ⊆
          {x ∈ Set.Ioo (-1) 1 | 0 < hopfCounterexampleG x} ∩ Set.Ioo (1 - δ) 1 := by
        intro x hx
        have hxI : x ∈ Set.Ioo (-1) 1 := ⟨by linarith [hx.1, hδ'_le_1], hx.2⟩
        exact ⟨⟨hxI, hg_pos x hxI (by linarith [hx.1, hδ'_le_1])⟩,
          by linarith [hx.1, hδ'_le_δ], hx.2⟩
      have hvolL : 0 < volume (Set.Ioo (-1) (-1 + δ')) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      have hvolR : 0 < volume (Set.Ioo (1 - δ') 1) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      exact ⟨hvolL.trans_le (measure_mono hL), hvolR.trans_le (measure_mono hR)⟩
  have hv_sol : IsDirichletWeakSolution 4 hopfCounterexampleDrift (fun _ _ ↦ 0)
      hopfCounterexampleG hopfCounterexampleV := by
    rw [isDirichletWeakSolution_iff]
    refine ⟨?_, by simp, by simp⟩
    have hv_c1 : ContDiff ℝ 1 hopfCounterexampleV := by
      rw [hopfCounterexampleV_def]
      fun_prop
    refine isWeakSolutionOn_of_hasDerivAt_off_countable (by norm_num) (by norm_num)
      hb_c1.continuous.continuousOn continuousOn_const hg_memLp hv_c1.contDiffOn
      Set.countable_empty fun x _ ↦ ?_
    have hfun : (fun t ↦ pLaplaceFlux 4 (deriv hopfCounterexampleV t)) =
        fun t ↦ (-4 * t * (1 - t ^ 2)) ^ 3 := by
      funext t
      rw [(hasDerivAt_hopfCounterexampleV t).deriv, pLaplaceFlux_four]
    rw [hfun, (hasDerivAt_hopfCounterexampleV x).deriv, hopfCounterexampleDrift_apply,
      hopfCounterexampleG_apply]
    have h1 : HasDerivAt (fun t : ℝ ↦ -4 * t * (1 - t ^ 2))
        ((-4 * 1) * (1 - x ^ 2) + (-4 * x) * (0 - 2 * x ^ (2 - 1))) x :=
      ((hasDerivAt_id' x).const_mul (-4 : ℝ)).mul
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x))
    convert h1.pow 3 using 1
    ring
  have hno_ell : ¬ (∃ δ > 0, ∃ c > 0,
      ∀ x ∈ Set.Ioo (-1) (-1 + δ) ∪ Set.Ioo (1 - δ) 1,
        c ≤ secantDiffusionFunc 4 (fun _ ↦ 0) hopfCounterexampleV x) := by
    rintro ⟨δ, hδ, c, hc, hbound⟩
    have htend : Tendsto (fun x : ℝ ↦ (-4 * x * (1 - x ^ 2)) ^ 2) (𝓝[>] (-1)) (𝓝 0) := by
      have hc0 : Continuous fun x : ℝ ↦ (-4 * x * (1 - x ^ 2)) ^ 2 := by fun_prop
      have h0 : (-4 * (-1 : ℝ) * (1 - (-1 : ℝ) ^ 2)) ^ 2 = 0 := by norm_num
      simpa only [h0] using (hc0.tendsto (-1)).mono_left nhdsWithin_le_nhds
    have hmem : ∀ᶠ x in 𝓝[>] (-1 : ℝ),
        x ∈ Set.Ioo (-1) (-1 + min δ 2) ∧ (-4 * x * (1 - x ^ 2)) ^ 2 < c :=
      Filter.Eventually.and
        (Ioo_mem_nhdsGT (by linarith [lt_min hδ (by norm_num : (0 : ℝ) < 2)] :
          (-1 : ℝ) < -1 + min δ 2))
        (htend.eventually (gt_mem_nhds hc))
    obtain ⟨x, hxIoo, hxlt⟩ := hmem.exists
    have hx_sub : x ∈ Set.Ioo (-1) (-1 + δ) :=
      ⟨hxIoo.1, hxIoo.2.trans_le (by linarith [min_le_left δ 2])⟩
    have hxIcc : x ∈ Set.Icc (-1) 1 :=
      ⟨hxIoo.1.le, hxIoo.2.le.trans (by linarith [min_le_right δ 2])⟩
    have hsec : secantDiffusionFunc 4 (fun _ ↦ 0) hopfCounterexampleV x =
        (-4 * x * (1 - x ^ 2)) ^ 2 := by
      rw [secantDiffusionFunc_apply, derivWithin_zero_Icc x,
        derivWithin_hopfCounterexampleV hxIcc, secantDiffusion_four_zero]
    linarith [hbound x (Or.inl hx_sub)]
  refine ⟨by norm_num, hM, hH, IsWeakSolution.zero_solution (by norm_num) _, hv_sol,
    derivWithin_zero_Icc (-1), derivWithin_zero_Icc 1, ?_, ?_, hno_ell⟩
  · rw [derivWithin_hopfCounterexampleV (Set.left_mem_Icc.mpr (by norm_num))]
    norm_num
  · rw [derivWithin_hopfCounterexampleV (Set.right_mem_Icc.mpr (by norm_num))]
    norm_num

/-! ### Sharp one-sided and two-sided repaired Hopf boundary point lemmas -/

private lemma hopf_left_of_derivWithin_pos {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0)) (hH : HypothesisHpm1 f g)
    (hu : IsDirichletWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p b (fun _ _ ↦ 0) g v)
    (hv'_pos : 0 < derivWithin v (Set.Icc (-1) 1) (-1)) :
    (∃ δ ∈ Set.Ioo (0 : ℝ) 2, ∃ c > 0,
      ∀ x ∈ Set.Ioo (-1) (-1 + δ), c ≤ secantDiffusionFunc p u v x) ∧
      0 ≤ derivWithin u (Set.Icc (-1) 1) (-1) ∧
      derivWithin u (Set.Icc (-1) 1) (-1) < derivWithin v (Set.Icc (-1) 1) (-1) := by
  obtain ⟨hf, hg, hfg_both, _⟩ := hypothesisHpm1_iff.mp hH
  have hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g := hfg_both.mono fun _ hx ↦ hx.2
  obtain ⟨hu_sol, hu_m1, _⟩ := isDirichletWeakSolution_iff.mp hu
  obtain ⟨hv_sol, hv_m1, _⟩ := isDirichletWeakSolution_iff.mp hv
  obtain ⟨hb_c1, _⟩ := hypothesisM_zero_iff.mp hM
  have hscp := thm_hopf_global_scp_interior hp hM hH hu hv
  have hu_c1 : ContDiffOn ℝ 1 u (Set.Icc (-1) 1) :=
    hu_sol.contDiffOn hb_c1.continuousOn continuousOn_const hf
  have hv_c1 : ContDiffOn ℝ 1 v (Set.Icc (-1) 1) :=
    hv_sol.contDiffOn hb_c1.continuousOn continuousOn_const hg
  set v' : ℝ → ℝ := derivWithin v (Set.Icc (-1) 1)
  set m : ℝ := v' (-1)
  have hm_pos : 0 < m := hv'_pos
  have hv'_cont : ContinuousOn v' (Set.Icc (-1) 1) :=
    hv_c1.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl
  obtain ⟨r, hr_pos, hr_bound⟩ := Metric.continuousWithinAt_iff.mp
    (hv'_cont (-1) (Set.left_mem_Icc.mpr (by norm_num))) (m / 2) (half_pos hm_pos)
  set δ : ℝ := min (r / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) one_pos
  have hδ_le_1 : δ ≤ 1 := min_le_right _ _
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hδ_Ioo : δ ∈ Set.Ioo (0 : ℝ) 2 := ⟨hδ_pos, by linarith⟩
  set c : ℝ := (p - 1) * (2 : ℝ) ^ (-p) * (m / 2) ^ (p - 2)
  have hc_pos : 0 < c := mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos two_pos _))
    (Real.rpow_pos_of_pos (half_pos hm_pos) _)
  have hsec_Icc : ∀ x ∈ Set.Icc (-1) (-1 + δ), c ≤ secantDiffusionFunc p u v x := by
    intro x hx
    have hxIcc : x ∈ Set.Icc (-1) 1 := ⟨hx.1, by linarith [hx.2, hδ_le_1]⟩
    have hdist : dist x (-1) < r := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
    have hv'x_close := hr_bound hxIcc hdist
    rw [Real.dist_eq, abs_lt] at hv'x_close
    have hv'x_ge : m / 2 ≤ |v' x| := by
      have hpos : m / 2 < v' x := by linarith [hv'x_close.1]
      exact hpos.le.trans (le_abs_self _)
    have hmax : m / 2 ≤ max |derivWithin u (Set.Icc (-1) 1) x| |v' x| :=
      hv'x_ge.trans (le_max_right _ _)
    have hrpow : (m / 2) ^ (p - 2) ≤
        max |derivWithin u (Set.Icc (-1) 1) x| |v' x| ^ (p - 2) :=
      Real.rpow_le_rpow (half_pos hm_pos).le hmax (by linarith)
    have htakac := takac_secantDiffusion_le hp (derivWithin u (Set.Icc (-1) 1) x) (v' x)
    have hcoeff : 0 ≤ (p - 1) * (2 : ℝ) ^ (-p) :=
      mul_nonneg (by linarith) (Real.rpow_pos_of_pos two_pos _).le
    rw [secantDiffusionFunc_apply]
    exact (mul_le_mul_of_nonneg_left hrpow hcoeff).trans htakac
  have hIcc_sub : Set.Icc (-1) (-1 + δ) ⊆ Set.Icc (-1) 1 :=
    Set.Icc_subset_Icc le_rfl (by linarith)
  have hIoo_sub : Set.Ioo (-1) (-1 + δ) ⊆ Set.Ioo (-1) 1 :=
    Set.Ioo_subset_Ioo le_rfl (by linarith)
  have hD_pos : ∀ x ∈ Set.Icc (-1) (-1 + δ),
      0 < secantDiffusion p (derivWithin u (Set.Icc (-1) (-1 + δ)) x)
        (derivWithin v (Set.Icc (-1) (-1 + δ)) x) := fun x hx ↦ by
    rw [derivWithin_Icc_sub_eq hu_c1 le_rfl (by linarith) (by linarith) hx,
      derivWithin_Icc_sub_eq hv_c1 le_rfl (by linarith) (by linarith) hx,
      ← secantDiffusionFunc_apply]
    exact hc_pos.trans_le (hsec_Icc x hx)
  have hlin := linear_hopf_left_endpoint (by linarith : (-1 : ℝ) < -1 + δ) hp
    (hb_c1.continuousOn.mono hIcc_sub)
    (hf.mono_measure (Measure.restrict_mono hIoo_sub le_rfl))
    (hg.mono_measure (Measure.restrict_mono hIoo_sub le_rfl))
    (ae_restrict_of_ae_restrict_of_subset hIoo_sub hfg)
    (hu_sol.mono_Icc le_rfl (by linarith) (by linarith))
    (hv_sol.mono_Icc le_rfl (by linarith) (by linarith))
    hD_pos (by linarith) fun x hx ↦ (hscp.2.2.1 x (hIoo_sub hx)).2
  rw [derivWithin_Icc_sub_eq hu_c1 le_rfl (by linarith) (by linarith)
      (Set.left_mem_Icc.mpr (by linarith)),
    derivWithin_Icc_sub_eq hv_c1 le_rfl (by linarith) (by linarith)
      (Set.left_mem_Icc.mpr (by linarith))] at hlin
  exact ⟨⟨δ, hδ_Ioo, c, hc_pos, fun x hx ↦ hsec_Icc x (Set.Ioo_subset_Icc_self hx)⟩,
    hscp.2.2.2.2.2.1, hlin⟩

/-- Left-endpoint nonlinear and linearized Hopf boundary point lemma under favorable drift
$b(-1) \ge 0$: under Hypothesis **(M)** with zero reaction and Hypothesis $\mathbf{H}_{\pm 1}$,
we have $v'(-1) > 0$, uniform ellipticity of $D(u', v')$ near $-1$, and
$0 \le u'(-1) < v'(-1)$. -/
theorem lem_hopf_left_of_drift_nonneg {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0)) (hH : HypothesisHpm1 f g)
    (hu : IsDirichletWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p b (fun _ _ ↦ 0) g v)
    (hb_left : 0 ≤ b (-1)) :
    0 < derivWithin v (Set.Icc (-1) 1) (-1) ∧
      (∃ δ ∈ Set.Ioo (0 : ℝ) 2, ∃ c > 0,
        ∀ x ∈ Set.Ioo (-1) (-1 + δ), c ≤ secantDiffusionFunc p u v x) ∧
      0 ≤ derivWithin u (Set.Icc (-1) 1) (-1) ∧
      derivWithin u (Set.Icc (-1) 1) (-1) < derivWithin v (Set.Icc (-1) 1) (-1) := by
  obtain ⟨_, hg, hfg_both, _⟩ := hypothesisHpm1_iff.mp hH
  have hg_nonneg : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1) 1), 0 ≤ g x :=
    hfg_both.mono fun _ hx ↦ hx.1.trans hx.2
  obtain ⟨hv_sol, hv_m1, _⟩ := isDirichletWeakSolution_iff.mp hv
  obtain ⟨hb_c1, hb_deriv⟩ := hypothesisM_zero_iff.mp hM
  have hb_mono : MonotoneOn b (Set.Icc (-1) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (-1) 1) hb_c1.continuousOn
      ((hb_c1.differentiableOn one_ne_zero).mono interior_subset) fun x hx ↦ by
        rw [interior_Icc] at hx
        exact hb_deriv x hx
  have hb_nonneg : ∀ x ∈ Set.Icc (-1) 1, 0 ≤ b x := fun x hx ↦
    hb_left.trans (hb_mono (Set.left_mem_Icc.mpr (by norm_num)) hx hx.1)
  have hv_c1 : ContDiffOn ℝ 1 v (Set.Icc (-1) 1) :=
    hv_sol.contDiffOn hb_c1.continuousOn continuousOn_const hg
  set v' : ℝ → ℝ := derivWithin v (Set.Icc (-1) 1)
  have hv'_cont : ContinuousOn v' (Set.Icc (-1) 1) :=
    hv_c1.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl
  have hv'_pos : 0 < v' (-1) := by
    have hv'_nonneg : 0 ≤ v' (-1) := (lem_3_7_printed_sign_false hp hM hH hv).1
    by_contra hnot
    have hv'_zero : v' (-1) = 0 := le_antisymm (not_lt.mp hnot) hv'_nonneg
    have hv0_pos : 0 < v 0 := strict_pos_of_hypothesisHpm1 hp hM hH hv 0 (by norm_num)
    have hIcc_m10 : Set.Icc (-1 : ℝ) 0 ⊆ Set.Icc (-1) 1 := Set.Icc_subset_Icc le_rfl (by norm_num)
    obtain ⟨x_star, hx_star, hslope⟩ := exists_deriv_eq_slope v (by norm_num : (-1 : ℝ) < 0)
      (hv_c1.continuousOn.mono hIcc_m10)
      ((hv_c1.differentiableOn one_ne_zero).mono (Set.Ioo_subset_Icc_self.trans hIcc_m10))
    have hx_star_Ioo : x_star ∈ Set.Ioo (-1) 1 := ⟨hx_star.1, by linarith [hx_star.2]⟩
    have hv'_xstar_pos : 0 < v' x_star := by
      dsimp only [v']
      rw [hv_sol.derivWithin_eq_deriv hx_star_Ioo, hslope, hv_m1]
      linarith
    set S : Set ℝ := Set.Icc (-1) x_star ∩ v' ⁻¹' Set.Iic 0
    have hS_ne : S.Nonempty :=
      ⟨-1, Set.left_mem_Icc.mpr hx_star.1.le, by simp [hv'_zero]⟩
    have hS_bdd : BddAbove S := ⟨x_star, fun _ ht ↦ ht.1.2⟩
    have hIcc_sub : Set.Icc (-1) x_star ⊆ Set.Icc (-1) 1 :=
      Set.Icc_subset_Icc le_rfl hx_star_Ioo.2.le
    have hS_closed : IsClosed S :=
      (hv'_cont.mono hIcc_sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set c : ℝ := sSup S
    have hc_mem : c ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hc_Icc : c ∈ Set.Icc (-1) 1 := hIcc_sub hc_mem.1
    have hv'_c_nonpos : v' c ≤ 0 := hc_mem.2
    have hc_lt : c < x_star := lt_of_le_of_ne hc_mem.1.2 fun hEq ↦ by
      rw [hEq] at hv'_c_nonpos
      linarith
    have hv'_pos_Ioc : ∀ t ∈ Set.Ioc c x_star, 0 < v' t := fun t ht ↦ by
      by_contra hle
      have htS : t ∈ S := ⟨⟨hc_mem.1.1.trans ht.1.le, ht.2⟩, not_lt.mp hle⟩
      exact (le_csSup hS_bdd htS).not_gt ht.1
    have hflux := hv_sol.flux_sub_eq_intervalIntegral hb_c1.continuousOn continuousOn_const hg
      hc_Icc (Set.Ioo_subset_Icc_self hx_star_Ioo)
    change pLaplaceFlux p (v' x_star) - pLaplaceFlux p (v' c) =
      ∫ t in c..x_star, (-b t * v' t + 0 - g t) at hflux
    rw [intervalIntegral.integral_of_le hc_lt.le, integral_Ioc_eq_integral_Ioo] at hflux
    have hIoo_cx : Set.Ioo c x_star ⊆ Set.Ioo (-1) 1 :=
      Set.Ioo_subset_Ioo hc_mem.1.1 hx_star_Ioo.2.le
    have hint_nonpos : (∫ t in Set.Ioo c x_star, (-b t * v' t + 0 - g t)) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      change ∀ᵐ t ∂volume.restrict (Set.Ioo c x_star), -b t * v' t + 0 - g t ≤ 0
      have hg_cx := ae_restrict_of_ae_restrict_of_subset hIoo_cx hg_nonneg
      rw [ae_restrict_iff' measurableSet_Ioo] at hg_cx ⊢
      filter_upwards [hg_cx] with t ht ht_Ioo
      have hgt : 0 ≤ g t := ht ht_Ioo
      have hbt : 0 ≤ b t := hb_nonneg t (Set.Ioo_subset_Icc_self (hIoo_cx ht_Ioo))
      have hv't : 0 < v' t := hv'_pos_Ioc t ⟨ht_Ioo.1, ht_Ioo.2.le⟩
      nlinarith
    have hflux_c_nonpos : pLaplaceFlux p (v' c) ≤ 0 := by
      have := (strictMono_pLaplaceFlux (by linarith : 1 < p)).monotone hv'_c_nonpos
      rwa [pLaplaceFlux_zero] at this
    have hflux_xstar_pos : 0 < pLaplaceFlux p (v' x_star) :=
      (pLaplaceFlux_pos_iff (by linarith : 1 < p)).mpr hv'_xstar_pos
    linarith
  exact ⟨hv'_pos, hopf_left_of_derivWithin_pos hp hM hH hu hv hv'_pos⟩

/-- Left-endpoint nonlinear and linearized Hopf boundary point lemma under a positive essential
lower bound on $g$ near $-1$: under Hypothesis **(M)** with zero reaction and Hypothesis
$\mathbf{H}_{\pm 1}$, we have $v'(-1) > 0$, uniform ellipticity of $D(u', v')$ near $-1$, and
$0 \le u'(-1) < v'(-1)$. -/
theorem lem_hopf_left_of_source_pos {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0)) (hH : HypothesisHpm1 f g)
    (hu : IsDirichletWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p b (fun _ _ ↦ 0) g v)
    (hg_left : ∃ δ > 0, ∃ γ > 0, ∀ᵐ x ∂volume.restrict (Set.Ioo (-1) (-1 + δ)), γ ≤ g x) :
    0 < derivWithin v (Set.Icc (-1) 1) (-1) ∧
      (∃ δ ∈ Set.Ioo (0 : ℝ) 2, ∃ c > 0,
        ∀ x ∈ Set.Ioo (-1) (-1 + δ), c ≤ secantDiffusionFunc p u v x) ∧
      0 ≤ derivWithin u (Set.Icc (-1) 1) (-1) ∧
      derivWithin u (Set.Icc (-1) 1) (-1) < derivWithin v (Set.Icc (-1) 1) (-1) := by
  obtain ⟨_, hg, _, _⟩ := hypothesisHpm1_iff.mp hH
  obtain ⟨hv_sol, hv_m1, _⟩ := isDirichletWeakSolution_iff.mp hv
  obtain ⟨hb_c1, _⟩ := hypothesisM_zero_iff.mp hM
  have hv_c1 : ContDiffOn ℝ 1 v (Set.Icc (-1) 1) :=
    hv_sol.contDiffOn hb_c1.continuousOn continuousOn_const hg
  set v' : ℝ → ℝ := derivWithin v (Set.Icc (-1) 1)
  have hv'_cont : ContinuousOn v' (Set.Icc (-1) 1) :=
    hv_c1.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl
  have hv'_pos : 0 < v' (-1) := by
    have hv'_nonneg : 0 ≤ v' (-1) := (lem_3_7_printed_sign_false hp hM hH hv).1
    by_contra hnot
    have hv'_zero : v' (-1) = 0 := le_antisymm (not_lt.mp hnot) hv'_nonneg
    obtain ⟨δ, hδ_pos, γ, hγ_pos, hγ⟩ := hg_left
    have hbv'_cont : ContinuousOn (fun x ↦ b x * v' x) (Set.Icc (-1) 1) :=
      hb_c1.continuousOn.mul hv'_cont
    obtain ⟨r, hr_pos, hr_bound⟩ := Metric.continuousWithinAt_iff.mp
      (hbv'_cont (-1) (Set.left_mem_Icc.mpr (by norm_num))) (γ / 2) (half_pos hγ_pos)
    set δ₁ : ℝ := min δ (min (r / 2) 1)
    have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos (lt_min (half_pos hr_pos) one_pos)
    have hδ₁_le_δ : δ₁ ≤ δ := min_le_left _ _
    have hδ₁_lt_r : δ₁ < r :=
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
    have hδ₁_le_1 : δ₁ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have hpt_Ioo : -1 + δ₁ ∈ Set.Ioo (-1) 1 := ⟨by linarith, by linarith⟩
    have hv_pt_pos : 0 < v (-1 + δ₁) :=
      strict_pos_of_hypothesisHpm1 hp hM hH hv (-1 + δ₁) hpt_Ioo
    have hIcc_sub : Set.Icc (-1) (-1 + δ₁) ⊆ Set.Icc (-1) 1 :=
      Set.Icc_subset_Icc le_rfl (by linarith)
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope v (by linarith : (-1 : ℝ) < -1 + δ₁)
      (hv_c1.continuousOn.mono hIcc_sub)
      ((hv_c1.differentiableOn one_ne_zero).mono (Set.Ioo_subset_Icc_self.trans hIcc_sub))
    have hξ_Ioo : ξ ∈ Set.Ioo (-1) 1 := ⟨hξ.1, by linarith [hξ.2, hδ₁_le_1]⟩
    have hv'_ξ_pos : 0 < v' ξ := by
      dsimp only [v']
      rw [hv_sol.derivWithin_eq_deriv hξ_Ioo, hslope, hv_m1, sub_zero]
      exact div_pos hv_pt_pos (by linarith)
    have hflux := hv_sol.flux_sub_eq_intervalIntegral hb_c1.continuousOn continuousOn_const hg
      (Set.left_mem_Icc.mpr (by norm_num)) (Set.Ioo_subset_Icc_self hξ_Ioo)
    change pLaplaceFlux p (v' ξ) - pLaplaceFlux p (v' (-1)) =
      ∫ x in (-1)..ξ, (-b x * v' x + 0 - g x) at hflux
    rw [hv'_zero, pLaplaceFlux_zero, sub_zero, intervalIntegral.integral_of_le hξ.1.le,
      integral_Ioc_eq_integral_Ioo] at hflux
    have hIoo_sub_δ : Set.Ioo (-1) ξ ⊆ Set.Ioo (-1) (-1 + δ) :=
      Set.Ioo_subset_Ioo le_rfl (by linarith [hξ.2, hδ₁_le_δ])
    have hIoo_sub_1 : Set.Ioo (-1) ξ ⊆ Set.Ioo (-1) 1 :=
      Set.Ioo_subset_Ioo le_rfl hξ_Ioo.2.le
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1) ξ)) :=
      Real.isFiniteMeasure_restrict_Ioo (-1) ξ
    have hbv'_int : IntegrableOn (fun x ↦ -b x * v' x + 0) (Set.Ioo (-1) ξ) volume := by
      have hc : ContinuousOn (fun x ↦ -b x * v' x + 0) (Set.Icc (-1) ξ) :=
        ((hb_c1.continuousOn.neg.mul hv'_cont).add continuousOn_const).mono
          (Set.Icc_subset_Icc le_rfl hξ_Ioo.2.le)
      exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hg_int : IntegrableOn g (Set.Ioo (-1) ξ) volume :=
      (hg.mono_measure (Measure.restrict_mono hIoo_sub_1 le_rfl)).integrable le_top
    have hint_le : (∫ x in Set.Ioo (-1) ξ, (-b x * v' x + 0 - g x)) ≤
        ∫ _ in Set.Ioo (-1) ξ, (-(γ / 2)) := by
      refine integral_mono_ae (hbv'_int.sub hg_int) (integrable_const _) ?_
      change ∀ᵐ x ∂volume.restrict (Set.Ioo (-1) ξ), -b x * v' x + 0 - g x ≤ -(γ / 2)
      have hγ_ξ := ae_restrict_of_ae_restrict_of_subset hIoo_sub_δ hγ
      rw [ae_restrict_iff' measurableSet_Ioo] at hγ_ξ ⊢
      filter_upwards [hγ_ξ] with x hx hxIoo
      have hgx : γ ≤ g x := hx hxIoo
      have hxIcc : x ∈ Set.Icc (-1) 1 := Set.Ioo_subset_Icc_self (hIoo_sub_1 hxIoo)
      have hdist : dist x (-1) < r := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hxIoo.1])]
        linarith [hxIoo.2, hξ.2, hδ₁_lt_r]
      have hclose := hr_bound hxIcc hdist
      rw [hv'_zero, mul_zero, Real.dist_eq, sub_zero, abs_lt] at hclose
      linarith [hclose.1]
    have hconst_int : (∫ _ in Set.Ioo (-1) ξ, (-(γ / 2))) = -(γ / 2) * (ξ - (-1)) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hξ.1.le]
      ring
    have hflux_pos : 0 < pLaplaceFlux p (v' ξ) :=
      (pLaplaceFlux_pos_iff (by linarith : 1 < p)).mpr hv'_ξ_pos
    have hneg : -(γ / 2) * (ξ - (-1)) < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_of_pos (half_pos hγ_pos)) (by linarith [hξ.1])
    linarith
  exact ⟨hv'_pos, hopf_left_of_derivWithin_pos hp hM hH hu hv hv'_pos⟩

private lemma hopf_right_of_comp_neg {p : ℝ} {u v : ℝ → ℝ}
    (hu_c1 : ContDiffOn ℝ 1 u (Set.Icc (-1) 1)) (hv_c1 : ContDiffOn ℝ 1 v (Set.Icc (-1) 1))
    (hleft : 0 < derivWithin (fun x ↦ v (-x)) (Set.Icc (-1) 1) (-1) ∧
      (∃ δ ∈ Set.Ioo (0 : ℝ) 2, ∃ c > 0,
        ∀ x ∈ Set.Ioo (-1) (-1 + δ),
          c ≤ secantDiffusionFunc p (fun x ↦ u (-x)) (fun x ↦ v (-x)) x) ∧
      0 ≤ derivWithin (fun x ↦ u (-x)) (Set.Icc (-1) 1) (-1) ∧
      derivWithin (fun x ↦ u (-x)) (Set.Icc (-1) 1) (-1) <
        derivWithin (fun x ↦ v (-x)) (Set.Icc (-1) 1) (-1)) :
    derivWithin v (Set.Icc (-1) 1) 1 < 0 ∧
      (∃ δ ∈ Set.Ioo (0 : ℝ) 2, ∃ c > 0,
        ∀ x ∈ Set.Ioo (1 - δ) 1, c ≤ secantDiffusionFunc p u v x) ∧
      derivWithin v (Set.Icc (-1) 1) 1 < derivWithin u (Set.Icc (-1) 1) 1 ∧
      derivWithin u (Set.Icc (-1) 1) 1 ≤ 0 := by
  have hdu_m1 := derivWithin_comp_neg_Icc hu_c1 (Set.left_mem_Icc.mpr (by norm_num))
  have hdv_m1 := derivWithin_comp_neg_Icc hv_c1 (Set.left_mem_Icc.mpr (by norm_num))
  simp only [neg_neg] at hdu_m1 hdv_m1
  obtain ⟨hv_pos, ⟨δ, hδ, c, hc, hsec⟩, hu_nonneg, huv_lt⟩ := hleft
  rw [hdv_m1] at hv_pos
  rw [hdu_m1] at hu_nonneg
  rw [hdu_m1, hdv_m1] at huv_lt
  refine ⟨by linarith, ⟨δ, hδ, c, hc, fun x hx ↦ ?_⟩, by linarith, by linarith⟩
  have hneg_mem : -x ∈ Set.Ioo (-1) (-1 + δ) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hneg_Icc : -x ∈ Set.Icc (-1) 1 := ⟨by linarith [hx.2], by linarith [hx.1, hδ.2]⟩
  have hsec_x := hsec (-x) hneg_mem
  rw [secantDiffusionFunc_apply, derivWithin_comp_neg_Icc hu_c1 hneg_Icc,
    derivWithin_comp_neg_Icc hv_c1 hneg_Icc, neg_neg, secantDiffusion_neg_neg,
    ← secantDiffusionFunc_apply] at hsec_x
  exact hsec_x

/-- Right-endpoint nonlinear and linearized Hopf boundary point lemma under favorable drift
$b(1) \le 0$: under Hypothesis **(M)** with zero reaction and Hypothesis $\mathbf{H}_{\pm 1}$,
we have $v'(1) < 0$, uniform ellipticity of $D(u', v')$ near $1$, and
$v'(1) < u'(1) \le 0$. -/
theorem lem_hopf_right_of_drift_nonpos {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0)) (hH : HypothesisHpm1 f g)
    (hu : IsDirichletWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p b (fun _ _ ↦ 0) g v)
    (hb_right : b 1 ≤ 0) :
    derivWithin v (Set.Icc (-1) 1) 1 < 0 ∧
      (∃ δ ∈ Set.Ioo (0 : ℝ) 2, ∃ c > 0,
        ∀ x ∈ Set.Ioo (1 - δ) 1, c ≤ secantDiffusionFunc p u v x) ∧
      derivWithin v (Set.Icc (-1) 1) 1 < derivWithin u (Set.Icc (-1) 1) 1 ∧
      derivWithin u (Set.Icc (-1) 1) 1 ≤ 0 := by
  obtain ⟨hf, hg, _, _⟩ := hypothesisHpm1_iff.mp hH
  obtain ⟨hb_c1, _⟩ := hypothesisM_zero_iff.mp hM
  have hu_c1 : ContDiffOn ℝ 1 u (Set.Icc (-1) 1) :=
    (isDirichletWeakSolution_iff.mp hu).1.contDiffOn hb_c1.continuousOn continuousOn_const hf
  have hv_c1 : ContDiffOn ℝ 1 v (Set.Icc (-1) 1) :=
    (isDirichletWeakSolution_iff.mp hv).1.contDiffOn hb_c1.continuousOn continuousOn_const hg
  have hb_neg : 0 ≤ -b (-(-1)) := by
    rw [neg_neg]
    exact neg_nonneg.mpr hb_right
  exact hopf_right_of_comp_neg hu_c1 hv_c1 <|
    lem_hopf_left_of_drift_nonneg hp (hypothesisM_comp_neg hM)
      (hypothesisHpm1_comp_neg hH) hu.comp_neg hv.comp_neg hb_neg

/-- Right-endpoint nonlinear and linearized Hopf boundary point lemma under a positive essential
lower bound on $g$ near $1$: under Hypothesis **(M)** with zero reaction and Hypothesis
$\mathbf{H}_{\pm 1}$, we have $v'(1) < 0$, uniform ellipticity of $D(u', v')$ near $1$, and
$v'(1) < u'(1) \le 0$. -/
theorem lem_hopf_right_of_source_pos {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0)) (hH : HypothesisHpm1 f g)
    (hu : IsDirichletWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p b (fun _ _ ↦ 0) g v)
    (hg_right : ∃ δ > 0, ∃ γ > 0, ∀ᵐ x ∂volume.restrict (Set.Ioo (1 - δ) 1), γ ≤ g x) :
    derivWithin v (Set.Icc (-1) 1) 1 < 0 ∧
      (∃ δ ∈ Set.Ioo (0 : ℝ) 2, ∃ c > 0,
        ∀ x ∈ Set.Ioo (1 - δ) 1, c ≤ secantDiffusionFunc p u v x) ∧
      derivWithin v (Set.Icc (-1) 1) 1 < derivWithin u (Set.Icc (-1) 1) 1 ∧
      derivWithin u (Set.Icc (-1) 1) 1 ≤ 0 := by
  obtain ⟨hf, hg, _, _⟩ := hypothesisHpm1_iff.mp hH
  obtain ⟨hb_c1, _⟩ := hypothesisM_zero_iff.mp hM
  have hu_c1 : ContDiffOn ℝ 1 u (Set.Icc (-1) 1) :=
    (isDirichletWeakSolution_iff.mp hu).1.contDiffOn hb_c1.continuousOn continuousOn_const hf
  have hv_c1 : ContDiffOn ℝ 1 v (Set.Icc (-1) 1) :=
    (isDirichletWeakSolution_iff.mp hv).1.contDiffOn hb_c1.continuousOn continuousOn_const hg
  obtain ⟨δ₀, hδ₀, γ, hγ, hγ_ae⟩ := hg_right
  have hg_left_neg : ∃ δ > 0, ∃ γ' > 0,
      ∀ᵐ x ∂volume.restrict (Set.Ioo (-1) (-1 + δ)), γ' ≤ g (-x) := by
    refine ⟨δ₀, hδ₀, γ, hγ, ?_⟩
    have hmp := measurePreserving_neg_restrict_Ioo (a := 1 - δ₀) (c := 1)
    rw [show -(1 - δ₀) = -1 + δ₀ by ring] at hmp
    exact hmp.quasiMeasurePreserving.ae hγ_ae
  exact hopf_right_of_comp_neg hu_c1 hv_c1 <|
    lem_hopf_left_of_source_pos hp (hypothesisM_comp_neg hM)
      (hypothesisHpm1_comp_neg hH) hu.comp_neg hv.comp_neg hg_left_neg

/-- Under Hypothesis **(M)** with zero reaction, favorable drift at both endpoints
($b(-1) \ge 0$ and $b(1) \le 0$) holds if and only if $b$ vanishes identically on $[-1, 1]$. -/
theorem eqOn_zero_of_hypothesisM_endpoints {b : ℝ → ℝ} (hM : HypothesisM b (fun _ _ ↦ 0)) :
    (0 ≤ b (-1) ∧ b 1 ≤ 0) ↔ Set.EqOn b 0 (Set.Icc (-1) 1) := by
  obtain ⟨hb_c1, hb_deriv⟩ := hypothesisM_zero_iff.mp hM
  refine ⟨fun ⟨hL, hR⟩ x hx ↦ ?_, fun h0 ↦ ?_⟩
  · have hb_mono : MonotoneOn b (Set.Icc (-1) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (-1) 1) hb_c1.continuousOn
        ((hb_c1.differentiableOn one_ne_zero).mono interior_subset) fun y hy ↦ by
          rw [interior_Icc] at hy
          exact hb_deriv y hy
    have h1 := hL.trans (hb_mono (Set.left_mem_Icc.mpr (by norm_num)) hx hx.1)
    have h2 := (hb_mono hx (Set.right_mem_Icc.mpr (by norm_num)) hx.2).trans hR
    exact le_antisymm h2 h1
  · exact ⟨(h0 (Set.left_mem_Icc.mpr (by norm_num))).ge,
      (h0 (Set.right_mem_Icc.mpr (by norm_num))).le⟩

/-- Repaired two-sided Hopf boundary point lemma in the convection-free regime $b \equiv 0$
under Hypothesis $\mathbf{H}_{\pm 1}$. -/
theorem lem_hopf_max_repaired_zero_drift {p : ℝ} {f g u v : ℝ → ℝ}
    (hp : 2 < p) (hH : HypothesisHpm1 f g)
    (hu : IsDirichletWeakSolution p (fun _ ↦ 0) (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p (fun _ ↦ 0) (fun _ _ ↦ 0) g v) :
    derivWithin v (Set.Icc (-1) 1) 1 < 0 ∧
      0 < derivWithin v (Set.Icc (-1) 1) (-1) ∧
      (∃ δ > 0, ∃ c > 0,
        ∀ x ∈ Set.Ioo (-1) (-1 + δ) ∪ Set.Ioo (1 - δ) 1, c ≤ secantDiffusionFunc p u v x) ∧
      derivWithin v (Set.Icc (-1) 1) 1 < derivWithin u (Set.Icc (-1) 1) 1 ∧
      derivWithin u (Set.Icc (-1) 1) 1 ≤ 0 ∧
      0 ≤ derivWithin u (Set.Icc (-1) 1) (-1) ∧
      derivWithin u (Set.Icc (-1) 1) (-1) < derivWithin v (Set.Icc (-1) 1) (-1) := by
  have hM := hypothesisM_const_zero 0
  obtain ⟨hvL, ⟨δL, hδL, cL, hcL, hsecL⟩, huL, huvL⟩ :=
    lem_hopf_left_of_drift_nonneg hp hM hH hu hv le_rfl
  obtain ⟨hvR, ⟨δR, hδR, cR, hcR, hsecR⟩, huvR, huR⟩ :=
    lem_hopf_right_of_drift_nonpos hp hM hH hu hv le_rfl
  refine ⟨hvR, hvL, ⟨min δL δR, lt_min hδL.1 hδR.1, min cL cR, lt_min hcL hcR, fun x hx ↦ ?_⟩,
    huvR, huR, huL, huvL⟩
  rcases hx with hxL | hxR
  · exact (min_le_left _ _).trans (hsecL x ⟨hxL.1, by linarith [hxL.2, min_le_left δL δR]⟩)
  · exact (min_le_right _ _).trans (hsecR x ⟨by linarith [hxR.1, min_le_right δL δR], hxR.2⟩)

/-- Repaired Global Strong Comparison Principle in the convection-free regime $b \equiv 0$
under Hypothesis $\mathbf{H}_{\pm 1}$. -/
theorem thm_hopf_global_scp_repaired_zero_drift {p : ℝ} {f g u v : ℝ → ℝ}
    (hp : 2 < p) (hH : HypothesisHpm1 f g)
    (hu : IsDirichletWeakSolution p (fun _ ↦ 0) (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p (fun _ ↦ 0) (fun _ _ ↦ 0) g v) :
    derivWithin v (Set.Icc (-1) 1) 1 < derivWithin u (Set.Icc (-1) 1) 1 ∧
      derivWithin u (Set.Icc (-1) 1) 1 ≤ 0 ∧
      0 ≤ derivWithin u (Set.Icc (-1) 1) (-1) ∧
      derivWithin u (Set.Icc (-1) 1) (-1) < derivWithin v (Set.Icc (-1) 1) (-1) ∧
      ∀ x ∈ Set.Ioo (-1) 1, 0 ≤ u x ∧ u x < v x := by
  have hlem := lem_hopf_max_repaired_zero_drift hp hH hu hv
  have hint := thm_hopf_global_scp_interior hp (hypothesisM_const_zero 0) hH hu hv
  exact ⟨hlem.2.2.2.1, hlem.2.2.2.2.1, hlem.2.2.2.2.2.1, hlem.2.2.2.2.2.2, hint.2.2.1⟩

/-- Repaired two-sided Hopf boundary point lemma for arbitrary convection $b$ satisfying
Hypothesis **(M)** with zero reaction when $g$ is essentially bounded below by a positive
constant near both endpoints $\pm 1$. -/
theorem lem_hopf_max_repaired_pos_source {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0)) (hH : HypothesisHpm1 f g)
    (hg_pos : ∃ δ > 0, ∃ γ > 0,
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-1) (-1 + δ)), γ ≤ g x) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo (1 - δ) 1), γ ≤ g x))
    (hu : IsDirichletWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p b (fun _ _ ↦ 0) g v) :
    derivWithin v (Set.Icc (-1) 1) 1 < 0 ∧
      0 < derivWithin v (Set.Icc (-1) 1) (-1) ∧
      (∃ δ > 0, ∃ c > 0,
        ∀ x ∈ Set.Ioo (-1) (-1 + δ) ∪ Set.Ioo (1 - δ) 1, c ≤ secantDiffusionFunc p u v x) ∧
      derivWithin v (Set.Icc (-1) 1) 1 < derivWithin u (Set.Icc (-1) 1) 1 ∧
      derivWithin u (Set.Icc (-1) 1) 1 ≤ 0 ∧
      0 ≤ derivWithin u (Set.Icc (-1) 1) (-1) ∧
      derivWithin u (Set.Icc (-1) 1) (-1) < derivWithin v (Set.Icc (-1) 1) (-1) := by
  obtain ⟨δ₀, hδ₀, γ, hγ, hγL, hγR⟩ := hg_pos
  obtain ⟨hvL, ⟨δL, hδL, cL, hcL, hsecL⟩, huL, huvL⟩ :=
    lem_hopf_left_of_source_pos hp hM hH hu hv ⟨δ₀, hδ₀, γ, hγ, hγL⟩
  obtain ⟨hvR, ⟨δR, hδR, cR, hcR, hsecR⟩, huvR, huR⟩ :=
    lem_hopf_right_of_source_pos hp hM hH hu hv ⟨δ₀, hδ₀, γ, hγ, hγR⟩
  refine ⟨hvR, hvL, ⟨min δL δR, lt_min hδL.1 hδR.1, min cL cR, lt_min hcL hcR, fun x hx ↦ ?_⟩,
    huvR, huR, huL, huvL⟩
  rcases hx with hxL | hxR
  · exact (min_le_left _ _).trans (hsecL x ⟨hxL.1, by linarith [hxL.2, min_le_left δL δR]⟩)
  · exact (min_le_right _ _).trans (hsecR x ⟨by linarith [hxR.1, min_le_right δL δR], hxR.2⟩)

/-- Repaired Global Strong Comparison Principle for arbitrary convection $b$ satisfying
Hypothesis **(M)** with zero reaction when $g$ is essentially bounded below by a positive
constant near both endpoints $\pm 1$. -/
theorem thm_hopf_global_scp_repaired_pos_source {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0)) (hH : HypothesisHpm1 f g)
    (hg_pos : ∃ δ > 0, ∃ γ > 0,
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-1) (-1 + δ)), γ ≤ g x) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo (1 - δ) 1), γ ≤ g x))
    (hu : IsDirichletWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p b (fun _ _ ↦ 0) g v) :
    derivWithin v (Set.Icc (-1) 1) 1 < derivWithin u (Set.Icc (-1) 1) 1 ∧
      derivWithin u (Set.Icc (-1) 1) 1 ≤ 0 ∧
      0 ≤ derivWithin u (Set.Icc (-1) 1) (-1) ∧
      derivWithin u (Set.Icc (-1) 1) (-1) < derivWithin v (Set.Icc (-1) 1) (-1) ∧
      ∀ x ∈ Set.Ioo (-1) 1, 0 ≤ u x ∧ u x < v x := by
  have hlem := lem_hopf_max_repaired_pos_source hp hM hH hg_pos hu hv
  have hint := thm_hopf_global_scp_interior hp hM hH hu hv
  exact ⟨hlem.2.2.2.1, hlem.2.2.2.2.1, hlem.2.2.2.2.2.1, hlem.2.2.2.2.2.2, hint.2.2.1⟩

/-! ### Concrete intended-domain non-vacuity witness -/

private lemma quadratic_dirichlet_solution_four {β c : ℝ} :
    IsDirichletWeakSolution 4 (fun x ↦ β * x) (fun _ _ ↦ 0)
      (fun x ↦ (24 * c ^ 3 + 2 * β * c) * x ^ 2) (fun x ↦ c * (1 - x ^ 2)) := by
  rw [isDirichletWeakSolution_iff]
  refine ⟨?_, by ring, by ring⟩
  have hb_cont : ContinuousOn (fun x : ℝ ↦ β * x) (Set.Icc (-1) 1) := by fun_prop
  have hf_memLp : MemLp (fun x : ℝ ↦ (24 * c ^ 3 + 2 * β * c) * x ^ 2) ⊤
      (volume.restrict (Set.Ioo (-1) 1)) :=
    memLp_top_of_continuousOn_Icc (by fun_prop)
  have hu_c1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ c * (1 - x ^ 2)) (Set.Icc (-1) 1) := by fun_prop
  have hdu : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ c * (1 - t ^ 2)) (-2 * c * x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (0 - 2 * x ^ (2 - 1)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
    convert h1.const_mul c using 1
    ring
  refine isWeakSolutionOn_of_hasDerivAt_off_countable (by norm_num) (by norm_num)
    hb_cont continuousOn_const hf_memLp hu_c1 Set.countable_empty fun x _ ↦ ?_
  have hfun : (fun t ↦ pLaplaceFlux 4 (deriv (fun s : ℝ ↦ c * (1 - s ^ 2)) t)) =
      fun t ↦ (-8 * c ^ 3) * t ^ 3 := by
    funext t
    rw [(hdu t).deriv, pLaplaceFlux_four]
    ring
  rw [hfun, (hdu x).deriv]
  convert (hasDerivAt_pow 3 x).const_mul (-8 * c ^ 3) using 1
  ring

private lemma hypothesisHpm1_quadratic_pair {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (hlt : a₁ < a₂) :
    HypothesisHpm1 (fun x ↦ a₁ * x ^ 2) (fun x ↦ a₂ * x ^ 2) := by
  rw [hypothesisHpm1_iff]
  refine ⟨memLp_top_of_continuousOn_Icc (by fun_prop),
    memLp_top_of_continuousOn_Icc (by fun_prop), ?_, fun δ hδ ↦ ?_⟩
  · rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun x _ ↦
      ⟨mul_nonneg ha₁ (sq_nonneg x), mul_le_mul_of_nonneg_right hlt.le (sq_nonneg x)⟩
  · set δ' : ℝ := min δ 1
    have hδ'_pos : 0 < δ' := lt_min hδ one_pos
    have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
    have hδ'_le_1 : δ' ≤ 1 := min_le_right _ _
    have hL : Set.Ioo (-1) (-1 + δ') ⊆
        {x ∈ Set.Ioo (-1) 1 | a₁ * x ^ 2 < a₂ * x ^ 2} ∩ Set.Ioo (-1) (-1 + δ) := fun x hx ↦
      ⟨⟨⟨hx.1, by linarith [hx.2, hδ'_le_1]⟩,
        mul_lt_mul_of_pos_right hlt (sq_pos_of_ne_zero (by linarith [hx.2, hδ'_le_1]))⟩,
        hx.1, by linarith [hx.2, hδ'_le_δ]⟩
    have hR : Set.Ioo (1 - δ') 1 ⊆
        {x ∈ Set.Ioo (-1) 1 | a₁ * x ^ 2 < a₂ * x ^ 2} ∩ Set.Ioo (1 - δ) 1 := fun x hx ↦
      ⟨⟨⟨by linarith [hx.1, hδ'_le_1], hx.2⟩,
        mul_lt_mul_of_pos_right hlt (sq_pos_of_ne_zero (by linarith [hx.1, hδ'_le_1]))⟩,
        by linarith [hx.1, hδ'_le_δ], hx.2⟩
    have hvolL : 0 < volume (Set.Ioo (-1) (-1 + δ')) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hvolR : 0 < volume (Set.Ioo (1 - δ') 1) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact ⟨hvolL.trans_le (measure_mono hL), hvolR.trans_le (measure_mono hR)⟩

/-- Concrete non-vacuity witness showing joint satisfiability of both repaired global Hopf
comparison theorems on genuine nonzero $p = 4$ Dirichlet solutions $u(x) = \frac{1}{2}(1 - x^2)$
and $v(x) = 1 - x^2$: both in the convection-free case $b \equiv 0$ and under nonconstant adverse
convection $b(x) = x$ with $g$ uniformly bounded below near $\pm 1$. -/
theorem concrete_hopf_scp_witness :
    let u : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (1 - x ^ 2)
    let v : ℝ → ℝ := fun x ↦ 1 - x ^ 2
    let f₀ : ℝ → ℝ := fun x ↦ 3 * x ^ 2
    let g₀ : ℝ → ℝ := fun x ↦ 24 * x ^ 2
    let b₁ : ℝ → ℝ := fun x ↦ x
    let f₁ : ℝ → ℝ := fun x ↦ 4 * x ^ 2
    let g₁ : ℝ → ℝ := fun x ↦ 26 * x ^ 2
    HypothesisHpm1 f₀ g₀ ∧
      IsDirichletWeakSolution 4 (fun _ ↦ 0) (fun _ _ ↦ 0) f₀ u ∧
      IsDirichletWeakSolution 4 (fun _ ↦ 0) (fun _ _ ↦ 0) g₀ v ∧
      HypothesisM b₁ (fun _ _ ↦ 0) ∧
      HypothesisHpm1 f₁ g₁ ∧
      (∃ δ > 0, ∃ γ > 0,
        (∀ᵐ x ∂volume.restrict (Set.Ioo (-1) (-1 + δ)), γ ≤ g₁ x) ∧
        (∀ᵐ x ∂volume.restrict (Set.Ioo (1 - δ) 1), γ ≤ g₁ x)) ∧
      IsDirichletWeakSolution 4 b₁ (fun _ _ ↦ 0) f₁ u ∧
      IsDirichletWeakSolution 4 b₁ (fun _ _ ↦ 0) g₁ v ∧
      derivWithin v (Set.Icc (-1) 1) 1 < derivWithin u (Set.Icc (-1) 1) 1 ∧
      derivWithin u (Set.Icc (-1) 1) 1 ≤ 0 ∧
      0 ≤ derivWithin u (Set.Icc (-1) 1) (-1) ∧
      derivWithin u (Set.Icc (-1) 1) (-1) < derivWithin v (Set.Icc (-1) 1) (-1) ∧
      ∀ x ∈ Set.Ioo (-1) 1, 0 ≤ u x ∧ u x < v x := by
  intro u v f₀ g₀ b₁ f₁ g₁
  have hH₀ : HypothesisHpm1 f₀ g₀ := hypothesisHpm1_quadratic_pair (by norm_num) (by norm_num)
  have hH₁ : HypothesisHpm1 f₁ g₁ := hypothesisHpm1_quadratic_pair (by norm_num) (by norm_num)
  have hu₀ : IsDirichletWeakSolution 4 (fun _ ↦ 0) (fun _ _ ↦ 0) f₀ u := by
    have h := quadratic_dirichlet_solution_four (β := 0) (c := 1 / 2)
    convert h using 1 <;> funext x <;> ring
  have hv₀ : IsDirichletWeakSolution 4 (fun _ ↦ 0) (fun _ _ ↦ 0) g₀ v := by
    have h := quadratic_dirichlet_solution_four (β := 0) (c := 1)
    convert h using 1 <;> funext x <;> ring
  have hM₁ : HypothesisM b₁ (fun _ _ ↦ 0) := by
    rw [hypothesisM_zero_iff]
    refine ⟨contDiffOn_id, fun x _ ↦ ?_⟩
    dsimp only [b₁]
    rw [(hasDerivAt_id' x).deriv]
    norm_num
  have hu₁ : IsDirichletWeakSolution 4 b₁ (fun _ _ ↦ 0) f₁ u := by
    have h := quadratic_dirichlet_solution_four (β := 1) (c := 1 / 2)
    convert h using 1 <;> funext x <;> ring
  have hv₁ : IsDirichletWeakSolution 4 b₁ (fun _ _ ↦ 0) g₁ v := by
    have h := quadratic_dirichlet_solution_four (β := 1) (c := 1)
    convert h using 1 <;> funext x <;> ring
  have hg₁_pos : ∃ δ > 0, ∃ γ > 0,
      (∀ᵐ x ∂volume.restrict (Set.Ioo (-1) (-1 + δ)), γ ≤ g₁ x) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ioo (1 - δ) 1), γ ≤ g₁ x) := by
    refine ⟨1 / 2, by norm_num, 6, by norm_num, ?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall fun x hx ↦ by dsimp only [g₁]; nlinarith [hx.2]
    · rw [ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall fun x hx ↦ by dsimp only [g₁]; nlinarith [hx.1]
  have hscp := thm_hopf_global_scp_repaired_pos_source (by norm_num) hM₁ hH₁ hg₁_pos hu₁ hv₁
  exact ⟨hH₀, hu₀, hv₀, hM₁, hH₁, hg₁_pos, hu₁, hv₁, hscp.1, hscp.2.1, hscp.2.2.1, hscp.2.2.2.1,
    hscp.2.2.2.2⟩

end Papers.arxiv_2202_00106
