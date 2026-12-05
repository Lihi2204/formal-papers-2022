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

public import Papers.arxiv_2202_13357.IVPComparison

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Section 4 (Part I): $L_\infty(\Omega)$ Parabolic/Subdiffusion Maximum Principle

Formalizes the first part of Section 4 (`\label{sec:Linf}`) of Kopteva and Stynes
(`arXiv:2202.13357`, DOI `10.1007/s10915-022-01936-2`):

1. **Algebraic closure of `TimeLimZeroLipOn`**: pointwise negation, scalar multiplication,
   addition, and subtraction (`TimeLimZeroLipOn.{neg,smul,add,sub}`).
2. **Interior minimum elliptic sign** (`ellipticOp_le_of_isMinOn`): at an interior local minimum
   $x_0 \in \Omega$ of a $C^2$ function $u$ with $u(x_0) \le 0$, `ellipticOp a b c u x₀ ≤ 0`
   whenever $a_k(x_0) \ge 0$ and $c(x_0) \ge 0$.
3. **Comparison principle for the multiterm subdiffusion IBVP** (`\ref{lem_max_pr}`): proved both
   in full generality with discontinuous-at-$0$ limit and uniform $\overline{\Omega}$ lower-limit
   control (`lem_max_pr_of_timeLimZero`) and in the standard jointly continuous setting
   $v \in C(\overline{\Omega} \times [0, T])$ (`lem_max_pr`).

## Main declarations

- `Papers.arxiv_2202_13357.TimeLimZeroLipOn.neg`,
  `Papers.arxiv_2202_13357.TimeLimZeroLipOn.smul`,
  `Papers.arxiv_2202_13357.TimeLimZeroLipOn.add`,
  `Papers.arxiv_2202_13357.TimeLimZeroLipOn.sub`
- `Papers.arxiv_2202_13357.ellipticOp_le_of_isMinOn`,
  `Papers.arxiv_2202_13357.lem_max_pr_of_timeLimZero`,
  `Papers.arxiv_2202_13357.lem_max_pr`

## Source correspondence

* `MultitermL1_apostR3.tex` (`arXiv:2202.13357v2`, `L581–595`): Lemma 4.1 and
  Eq. (4.1) (`ellipticOp_le_of_isMinOn`, `lem_max_pr_of_timeLimZero`, `lem_max_pr`).
* Formalization notes:
  1. `L581` writes $+\sum_{k=1}^d a_k(x)\,\partial_{x_k}^2 u$ ($a_k > 0$), which has the opposite
     sign from the subdiffusion elliptic operator (`elliptic_pos_sign_counterexample` in
     `LinfWitnesses.lean`); `ellipticOp` uses $-\sum_{k=1}^d a_k(x)\,\partial_{x_k}^2 u$.
  2. `L588–595` omits boundedness of $\Omega$, joint continuity on $\overline{\Omega} \times
     (0, T]$, and uniform $t \to 0^+$ control (`lem_max_pr_pointwise_reg_counterexample` in
     `LinfWitnesses.lean`).
-/

public section

namespace Papers.arxiv_2202_13357

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

section TimeLimZeroAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closure of `TimeLimZeroLipOn` under pointwise negation. -/
theorem TimeLimZeroLipOn.neg {T α₁ : ℝ} {y : ℝ → E} (hy : TimeLimZeroLipOn T α₁ y) :
    TimeLimZeroLipOn T α₁ (-y) := by
  rw [timeLimZeroLipOn_iff] at hy ⊢
  rcases hy with ⟨⟨L, hL⟩, hlip, hd⟩
  refine ⟨⟨-L, hL.neg⟩, fun ε t hε hεt htT ↦ ?_, fun h1 ↦ ?_⟩
  · obtain ⟨K, hK⟩ := hlip ε t hε hεt htT
    exact ⟨K, hK.neg⟩
  · obtain ⟨y', hw⟩ := hd h1
    rw [hasLeftContWeakDerivOn_iff] at hw
    exact ⟨-y', hasLeftContWeakDerivOn_iff.mpr
      ⟨fun ε t hε hεt htT ↦ (hw.1 ε t hε hεt htT).neg, fun t ht ↦ (hw.2 t ht).neg⟩⟩

/-- Closure of `TimeLimZeroLipOn` under scalar multiplication. -/
theorem TimeLimZeroLipOn.smul {T α₁ : ℝ} (c : ℝ) {y : ℝ → E} (hy : TimeLimZeroLipOn T α₁ y) :
    TimeLimZeroLipOn T α₁ (c • y) := by
  rw [timeLimZeroLipOn_iff] at hy ⊢
  rcases hy with ⟨⟨L, hL⟩, hlip, hd⟩
  refine ⟨⟨c • L, hL.const_smul c⟩, fun ε t hε hεt htT ↦ ?_, fun h1 ↦ ?_⟩
  · obtain ⟨K, hK⟩ := hlip ε t hε hεt htT
    refine ⟨‖c‖₊ * K, fun x hx y' hy' ↦ ?_⟩
    dsimp only [Pi.smul_apply]
    calc edist (c • y x) (c • y y')
        = (‖c‖₊ : ℝ≥0∞) * edist (y x) (y y') := by
          rw [edist_smul₀, ENNReal.smul_def, smul_eq_mul]
      _ ≤ (‖c‖₊ : ℝ≥0∞) * (↑K * edist x y') :=
          mul_le_mul_of_nonneg_left (hK hx hy') bot_le
      _ = ↑(‖c‖₊ * K) * edist x y' := by rw [ENNReal.coe_mul, mul_assoc]
  · obtain ⟨y', hw⟩ := hd h1
    rw [hasLeftContWeakDerivOn_iff] at hw
    exact ⟨c • y', hasLeftContWeakDerivOn_iff.mpr
      ⟨fun ε t hε hεt htT ↦ (hw.1 ε t hε hεt htT).const_smul c,
       fun t ht ↦ (hw.2 t ht).const_smul c⟩⟩

/-- Additive closure of `TimeLimZeroLipOn`. -/
theorem TimeLimZeroLipOn.add {T α₁ : ℝ} {y₁ y₂ : ℝ → E}
    (hy₁ : TimeLimZeroLipOn T α₁ y₁) (hy₂ : TimeLimZeroLipOn T α₁ y₂) :
    TimeLimZeroLipOn T α₁ (y₁ + y₂) := by
  rw [timeLimZeroLipOn_iff] at hy₁ hy₂ ⊢
  rcases hy₁ with ⟨⟨L₁, hL₁⟩, hlip₁, hd₁⟩
  rcases hy₂ with ⟨⟨L₂, hL₂⟩, hlip₂, hd₂⟩
  refine ⟨⟨L₁ + L₂, hL₁.add hL₂⟩, fun ε t hε hεt htT ↦ ?_, fun h1 ↦ ?_⟩
  · obtain ⟨K₁, hK₁⟩ := hlip₁ ε t hε hεt htT
    obtain ⟨K₂, hK₂⟩ := hlip₂ ε t hε hεt htT
    exact ⟨K₁ + K₂, hK₁.add hK₂⟩
  · obtain ⟨y₁', hw₁⟩ := hd₁ h1
    obtain ⟨y₂', hw₂⟩ := hd₂ h1
    exact ⟨y₁' + y₂', hw₁.add hw₂⟩

/-- Subtractive closure of `TimeLimZeroLipOn`. -/
theorem TimeLimZeroLipOn.sub {T α₁ : ℝ} {y₁ y₂ : ℝ → E}
    (hy₁ : TimeLimZeroLipOn T α₁ y₁) (hy₂ : TimeLimZeroLipOn T α₁ y₂) :
    TimeLimZeroLipOn T α₁ (y₁ - y₂) := by
  rw [sub_eq_add_neg]
  exact hy₁.add hy₂.neg

end TimeLimZeroAlgebra

section LinfTopologyHelpers

private lemma nonneg_on_closure_of_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X}
    {f : X → ℝ} (hf : ContinuousOn f (closure s)) (hs : ∀ x ∈ s, 0 ≤ f x) :
    ∀ x ∈ closure s, 0 ≤ f x := fun x hx ↦ by
  have hne : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact isClosed_Ici.mem_of_tendsto ((hf x hx).mono subset_closure)
    (eventually_nhdsWithin_of_forall hs)

private lemma exists_lt_on_closure_of_continuousOn_zero {d : ℕ} {T : ℝ} (hT : 0 < T)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (hg0 : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ g x 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ t ∈ Ioo 0 δ, -ε < g x t := by
  intro ε hε
  let K : Set (EuclideanSpace ℝ (Fin d)) := closure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hK : IsCompact K := hΩ_bdd.isCompact_closure
  have hlocal : ∀ x : EuclideanSpace ℝ (Fin d), ∃ r : ℝ, 0 < r ∧
      (x ∈ K → ∀ y ∈ K, ∀ t ∈ Icc 0 T, dist y x < r → t < r → -ε < g y t) := fun x ↦ by
    by_cases hx : x ∈ K
    · obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousWithinAt_iff.mp
        (hg_cont (x, 0) ⟨hx, left_mem_Icc.mpr hT.le⟩) ε hε
      refine ⟨r, hr_pos, fun _ y hy t ht hdy htr ↦ ?_⟩
      have hdist : dist (y, t) (x, (0 : ℝ)) < r := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨hdy, ?_⟩
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      have hgd := hr_ball ⟨hy, ht⟩ hdist
      rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair,
        abs_sub_lt_iff] at hgd
      linarith [hg0 x hx]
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

end LinfTopologyHelpers

section MaximumPrinciple

/-- At an interior local minimum $x_0 \in \Omega$ of a $C^2$ function $u$ with $u(x_0) \le 0$,
`ellipticOp a b c u x₀ ≤ 0` whenever $a_k(x_0) \ge 0$ and $c(x_0) \ge 0$. -/
theorem ellipticOp_le_of_isMinOn {d : ℕ} (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x₀) (hmin : IsLocalMin u x₀)
    (ha : ∀ k, 0 ≤ a k x₀) (hc : 0 ≤ c x₀) (hu0 : u x₀ ≤ 0) :
    ellipticOp a b c u x₀ ≤ 0 := by
  have hd1 : fderiv ℝ u x₀ = 0 := hmin.fderiv_eq_zero
  have hd2 : ∀ k : Fin d, 0 ≤
      fderiv ℝ (fderiv ℝ u) x₀ (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := by
    intro k
    let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
    let g : ℝ → ℝ := fun t ↦ u (x₀ + t • v)
    have htend : Tendsto (fun t : ℝ ↦ x₀ + t • v) (𝓝 0) (𝓝 x₀) := by
      have hcont : Continuous (fun t : ℝ ↦ x₀ + t • v) := by fun_prop
      simpa only [zero_smul, add_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    have hu_diff : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ u y :=
      (hu.eventually (by decide)).mono fun _ h ↦ h.differentiableAt (by decide)
    have hd_near : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (fderiv ℝ u (x₀ + t • v) v) t := by
      filter_upwards [htend.eventually hu_diff] with t ht
      have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
      exact ht.hasFDerivAt.comp_hasDerivAt t hline
    have hderiv_eq : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ u (x₀ + t • v) v :=
      hd_near.mono fun _ h ↦ h.deriv
    have hu2 : DifferentiableAt ℝ (fderiv ℝ u) x₀ :=
      (hu.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
    have hline0 : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
    have hu2' : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x₀) (x₀ + (0 : ℝ) • v) := by
      simpa using hu2.hasFDerivAt
    have hf2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (x₀ + t • v) v)
        (fderiv ℝ (fderiv ℝ u) x₀ v v) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hu2'.comp_hasDerivAt (0 : ℝ) hline0)
    have hderiv2 : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ u) x₀ v v) 0 :=
      hf2.congr_of_eventuallyEq hderiv_eq
    have hg0' : deriv g 0 = 0 := by
      rw [hderiv_eq.eq_of_nhds, zero_smul, add_zero, hd1]
      simp
    by_contra hlt
    push Not at hlt
    have hslope : Tendsto (slope (deriv g) 0) (𝓝[≠] 0)
        (𝓝 (fderiv ℝ (fderiv ℝ u) x₀ v v)) :=
      hasDerivAt_iff_tendsto_slope.mp hderiv2
    have hg_min : ∀ᶠ t in 𝓝 (0 : ℝ), g 0 ≤ g t := by
      simpa [g] using htend.eventually hmin
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (hd_near.and hg_min)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hslope.eventually (gt_mem_nhds hlt))
    let t : ℝ := min r δ / 2
    have ht_pos : 0 < t := half_pos (lt_min hr_pos hδ_pos)
    have hcont : ContinuousOn g (Icc 0 t) := fun s hs ↦ by
      have hs_ball : s ∈ Metric.ball (0 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact hs.2.trans_lt ((half_lt_self (lt_min hr_pos hδ_pos)).trans_le (min_le_left _ _))
      exact (hr hs_ball).1.continuousAt.continuousWithinAt
    have hderiv_Ioo : ∀ c ∈ Ioo 0 t, HasDerivAt g (deriv g c) c := fun c hc ↦ by
      have hc_ball : c ∈ Metric.ball (0 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
        exact hc.2.trans ((half_lt_self (lt_min hr_pos hδ_pos)).trans_le (min_le_left _ _))
      exact (hr hc_ball).1.differentiableAt.hasDerivAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) ht_pos hcont hderiv_Ioo
    have hc_δ : c ∈ Metric.ball (0 : ℝ) δ ∩ ({0} : Set ℝ)ᶜ := by
      refine ⟨?_, hc_mem.1.ne'⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
      exact hc_mem.2.trans ((half_lt_self (lt_min hr_pos hδ_pos)).trans_le (min_le_right _ _))
    have hslope_c : slope (deriv g) 0 c < 0 := hδ hc_δ
    rw [slope_def_field, hg0', sub_zero, sub_zero, div_lt_iff₀ hc_mem.1, zero_mul] at hslope_c
    have hgt_lt : g t < g 0 := by
      have hdiv : (g t - g 0) / (t - 0) < 0 := hc_eq ▸ hslope_c
      rw [sub_zero, div_lt_iff₀ ht_pos, zero_mul] at hdiv
      linarith
    have ht_ball : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (half_lt_self (lt_min hr_pos hδ_pos)).trans_le (min_le_left _ _)
    linarith [(hr ht_ball).2]
  rw [ellipticOp_apply, hd1]
  have hsum1 : 0 ≤ ∑ k : Fin d, a k x₀ *
      fderiv ℝ (fderiv ℝ u) x₀ (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (hd2 k)
  have hsum2 : ∑ k : Fin d, b k x₀ * (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (EuclideanSpace.single k 1) = 0 := by simp
  have hc0 : c x₀ * u x₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hu0
  linarith

/-- **Comparison principle with discontinuous-at-$0$ limit at $\overline{\Omega} \times \{0\}$**
(`\ref{lem_max_pr}`, generalized to `TimeLimZeroLipOn` with uniform initial lower limit on
$\overline{\Omega}$): on a bounded open domain $\Omega \subset \mathbb{R}^d$, if
$(D_t^{\bar\alpha} + \mathcal{L})v \ge 0$ on $\Omega \times (0, T]$ with $a_k \ge 0$, $c \ge 0$,
$v \in C(\overline{\Omega} \times (0, T])$, uniform lower limit $\liminf_{t \to 0^+}
\inf_{\overline{\Omega}} v(\cdot, t) \ge 0$, $v(\cdot, 0) \ge 0$ on $\Omega$, and
$v|_{\partial\Omega \times (0, T]} \ge 0$, then $v \ge 0$ on $\Omega \times (0, T]$. -/
theorem lem_max_pr_of_timeLimZero {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_nn : ∀ k, ∀ x ∈ Ω, 0 ≤ a k x) (hc_nn : ∀ x ∈ Ω, 0 ≤ c x)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hv_time : ∀ x ∈ Ω, TimeLimZeroLipOn T (α 0) (v x))
    (hv_joint : ContinuousOn (Function.uncurry v) (closure (Ω : Set _) ×ˢ Ioc 0 T))
    (hv_unif0 : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ t ∈ Ioo 0 δ, -ε < v x t)
    (hv_init : ∀ x ∈ Ω, 0 ≤ v x 0)
    (hv_bdy : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Ioc 0 T, 0 ≤ v x t)
    (hineq : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      0 ≤ multitermCaputoDeriv α q (v x) t + ellipticOp a b c (fun y ↦ v y t) x) :
    ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, 0 ≤ v x t := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨x₁, hx₁, t₁, ht₁, hv₁⟩
  let vHat : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ Real.exp (-t) * v x t
  have hvHat_neg : vHat x₁ t₁ < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hv₁
  let ε : ℝ := -(vHat x₁ t₁) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hv_unif0 ε hε
  let δ : ℝ := min (δ₀ / 2) t₁
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) ht₁.1
  have hδ_t₁ : δ ≤ t₁ := min_le_right _ _
  let K : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Icc δ T
  have hK_compact : IsCompact K := hΩ_bdd.isCompact_closure.prod isCompact_Icc
  have hK_sub : K ⊆ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioc 0 T :=
    prod_mono Subset.rfl fun s hs ↦ ⟨hδ_pos.trans_le hs.1, hs.2⟩
  have hvHat_cont : ContinuousOn (Function.uncurry vHat) K :=
    ((Real.continuous_exp.comp continuous_snd.neg).continuousOn).mul (hv_joint.mono hK_sub)
  obtain ⟨⟨x₀, t₀⟩, hp₀_mem, hp₀_min⟩ :=
    hK_compact.exists_isMinOn ⟨⟨x₁, t₁⟩, subset_closure hx₁, hδ_t₁, ht₁.2⟩ hvHat_cont
  have hx₀_cl : x₀ ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) := hp₀_mem.1
  have ht₀_cc : t₀ ∈ Icc δ T := hp₀_mem.2
  have ht₀_oc : t₀ ∈ Ioc 0 T := ⟨hδ_pos.trans_le ht₀_cc.1, ht₀_cc.2⟩
  have hvHat₀_le : Function.uncurry vHat (x₀, t₀) ≤ Function.uncurry vHat (x₁, t₁) :=
    hp₀_min ⟨subset_closure hx₁, hδ_t₁, ht₁.2⟩
  have hvHat₀_neg : vHat x₀ t₀ < 0 := hvHat₀_le.trans_lt hvHat_neg
  have hv₀_neg : v x₀ t₀ < 0 := (mul_neg_iff.mp hvHat₀_neg).elim
    (fun h ↦ h.2) (fun h ↦ absurd h.1 (not_lt_of_gt (Real.exp_pos _)))
  have hx₀_mem : x₀ ∈ Ω := by
    have hcl_eq : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) =
        (Ω : Set (EuclideanSpace ℝ (Fin d))) ∪
          frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [closure_eq_interior_union_frontier, Ω.isOpen.interior_eq]
    rw [hcl_eq] at hx₀_cl
    rcases hx₀_cl with hx₀ | hx₀_fr
    · exact hx₀
    · exact absurd (hv_bdy x₀ hx₀_fr t₀ ht₀_oc) (not_le_of_gt hv₀_neg)
  have hv_locMin : IsLocalMin (fun y ↦ v y t₀) x₀ := by
    filter_upwards [Ω.isOpen.mem_nhds hx₀_mem] with y hy
    have hmin_y : Function.uncurry vHat (x₀, t₀) ≤ Function.uncurry vHat (y, t₀) :=
      hp₀_min ⟨subset_closure hy, ht₀_cc⟩
    exact le_of_mul_le_mul_left hmin_y (Real.exp_pos (-t₀))
  have hell_le : ellipticOp a b c (fun y ↦ v y t₀) x₀ ≤ 0 :=
    ellipticOp_le_of_isMinOn a b c (hv_space t₀ ht₀_oc x₀ hx₀_mem) hv_locMin
      (fun k ↦ ha_nn k x₀ hx₀_mem) (hc_nn x₀ hx₀_mem) hv₀_neg.le
  obtain ⟨⟨L₀, hL₀⟩, hlip₀, hd₀⟩ := timeLimZeroLipOn_iff.mp (hv_time x₀ hx₀_mem)
  have hmin_time : ∀ s ∈ Ioc 0 t₀,
      Real.exp (-t₀) * v x₀ t₀ ≤ Real.exp (-s) * v x₀ s := fun s hs ↦ by
    rcases lt_or_ge s δ with hsδ | hsδ
    · have hs_lt_δ₀ : s ∈ Ioo 0 δ₀ :=
        ⟨hs.1, hsδ.trans ((min_le_left _ _).trans_lt (half_lt_self hδ₀_pos))⟩
      have hvs := hδ₀ x₀ hp₀_mem.1 s hs_lt_δ₀
      have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
      have hvHat_s : -ε < vHat x₀ s := by
        rcases le_or_gt 0 (v x₀ s) with hnn | _
        · exact lt_of_lt_of_le (by linarith [hε])
            (mul_nonneg (Real.exp_pos (-s)).le hnn)
        · have hm : 1 * (-ε) < Real.exp (-s) * v x₀ s := by
            nlinarith [Real.exp_pos (-s)]
          linarith
      have hvHat_bd : vHat x₀ t₀ < -ε := by
        calc vHat x₀ t₀ ≤ vHat x₁ t₁ := hvHat₀_le
          _ = -2 * ε := by dsimp only [ε]; ring
          _ < -ε := by linarith [hε]
      exact (hvHat_bd.trans hvHat_s).le
    · have hle : Function.uncurry vHat (x₀, t₀) ≤ Function.uncurry vHat (x₀, s) :=
        hp₀_min ⟨subset_closure hx₀_mem, ⟨hsδ, hs.2.trans ht₀_oc.2⟩⟩
      exact hle
  have hderiv₀ : α 0 = 1 → ∃ d₀, HasDerivWithinAt (v x₀) d₀ (Iic t₀) t₀ := fun h1 ↦
    let ⟨v', hv'⟩ := hd₀ h1
    ⟨v' t₀, (hasDerivWithinAt_Iic_of_hasLeftContWeakDerivOn hlip₀ hv' ht₀_oc).1⟩
  have hfrac_neg : multitermCaputoDeriv α q (v x₀) t₀ < 0 :=
    multitermCaputoDeriv_neg_of_tilted_isMin hα_anti hα_pos hα_le hq_nn hq_sum
      (hv_init x₀ hx₀_mem) hL₀ hlip₀ ht₀_oc hv₀_neg hderiv₀ hmin_time
  linarith [hineq x₀ hx₀_mem t₀ ht₀_oc]

/-- **Comparison principle for the multiterm subdiffusion IBVP** (`\ref{lem_max_pr}`, repaired):
on a bounded open domain $\Omega \subset \mathbb{R}^d$, if $v \in C(\overline{\Omega} \times
[0, T])$ satisfies $v(\cdot, t) \in C^2(\Omega)$ for $t \in (0, T]$, `TimeContLipOn T (α 0)
(v x)` for $x \in \Omega$, $(D_t^{\bar\alpha} + \mathcal{L})v \ge 0$ on $\Omega \times (0, T]$
with $a_k \ge 0$, $c \ge 0$, $v(\cdot, 0) \ge 0$ on $\Omega$, and $v \ge 0$ on
$\partial\Omega \times [0, T]$, then $v(x, t) \ge 0$ for all $(x, t) \in \Omega \times (0, T]$. -/
theorem lem_max_pr {n d : ℕ} {T : ℝ} (hT : 0 < T)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (a b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_nn : ∀ k, ∀ x ∈ Ω, 0 ≤ a k x) (hc_nn : ∀ x ∈ Ω, 0 ≤ c x)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv_space : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ v y t) x)
    (hv_time : ∀ x ∈ Ω, TimeContLipOn T (α 0) (v x))
    (hv_joint : ContinuousOn (Function.uncurry v) (closure (Ω : Set _) ×ˢ Icc 0 T))
    (hv_init : ∀ x ∈ Ω, 0 ≤ v x 0)
    (hv_bdy : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ t ∈ Icc 0 T, 0 ≤ v x t)
    (hineq : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T,
      0 ≤ multitermCaputoDeriv α q (v x) t + ellipticOp a b c (fun y ↦ v y t) x) :
    ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, 0 ≤ v x t := by
  have hv0_cont : ContinuousOn (fun x ↦ v x 0) (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hv_joint.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, left_mem_Icc.mpr hT.le⟩
  have hv0_cl : ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ v x 0 :=
    nonneg_on_closure_of_continuousOn hv0_cont hv_init
  exact lem_max_pr_of_timeLimZero hΩ_bdd hα_anti hα_pos hα_le hq_nn hq_sum a b c ha_nn hc_nn
    hv_space (fun x hx ↦ (hv_time x hx).toTimeLimZeroLipOn hT)
    (hv_joint.mono (prod_mono Subset.rfl Ioc_subset_Icc_self))
    (exists_lt_on_closure_of_continuousOn_zero hT hΩ_bdd hv_joint hv0_cl)
    hv_init (fun x hx t ht ↦ hv_bdy x hx t (Ioc_subset_Icc_self ht)) hineq

end MaximumPrinciple

end Papers.arxiv_2202_13357
