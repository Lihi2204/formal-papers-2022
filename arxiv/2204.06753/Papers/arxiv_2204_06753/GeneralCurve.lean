module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuen-Wai Ng, Xiao Yao, "Rationality of
   meromorphic functions between real algebraic sets in the plane", arXiv:2204.06753,
   https://arxiv.org/abs/2204.06753, DOI: https://doi.org/10.1090/proc/16109. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AlgebraicSchwarzFunction.DavisPollak
public import Papers.arxiv_2204_06753.Defs

import PaperLib.Analysis.Complex.AlgebraicSchwarzFunction.Monodromy
import PaperLib.Analysis.Complex.AlgebraicSchwarzFunction.PuiseuxAtInfinity
import PaperLib.Analysis.Complex.PicardTheorem.Basic
import PaperLib.Analysis.Complex.PolynomialRootBounds
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.Meromorphic.Conj

/-!
# General Real Algebraic Curves and Rationality for `arXiv:2204.06753`

Formalization of Proposition 1 and Theorem 1.3 from Tuen-Wai Ng and Xiao Yao, *Rationality of
meromorphic functions between real algebraic sets in the plane* (`arXiv:2204.06753`,
Proc. Amer. Math. Soc., DOI `10.1090/proc/16109`).

## Main declarations

* `Papers.arxiv_2204_06753.prop_classification_algebraic`: global algebraic continuation on a
  slit complement of a local holomorphic Schwarz function of an irreducible planar real algebraic
  curve with infinitely many real points.
* `Papers.arxiv_2204_06753.prop_classification_coincidence` and
  `Papers.arxiv_2204_06753.prop_classification_coincidence_on_domain`: local and slit-domain
  coincidence between a local Schwarz function on a non-degenerate continuum `A ⊆ C` and the
  algebraic Schwarz function of the ambient irreducible real algebraic curve `C`.
* `Papers.arxiv_2204_06753.thm_general_curve`: rationality of any meromorphic function on `ℂ`
  mapping a non-degenerate continuum `A` of an irreducible planar real algebraic curve satisfying
  condition `(1.1)` (`HasFiniteSchwarzLimitAtInfty`) into another planar real algebraic curve.
* `Papers.arxiv_2204_06753.thm_general_curve_nonvacuous_unitCircle`: intended-domain
  non-vacuity instantiation of `thm_general_curve` on `Complex.unitCirclePoly` and `z ↦ z ^ 2`.

## Source correspondence

Corresponds to the compiled statements and proofs in
`arxiv_version.tex` (`arXiv:2204.06753`):

* Proposition 1 (`\label{prop-classification}`, lines 223–229):
  `prop_classification_algebraic`, `prop_classification_coincidence`,
  `prop_classification_coincidence_on_domain`.
* Theorem 1.3 (`\label{general curve}`, lines 144–151, proof lines 235–278):
  `thm_general_curve`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_06753

open Bornology Complex Filter Metric MvPolynomial Polynomial Set Topology
open scoped ComplexConjugate

/-! ### Section 1: Algebraic and Topological Preliminaries -/

private lemma not_mem_range_C_of_irreducible {P : MvPolynomial (Fin 2) ℝ}
    (hP : Irreducible P) : P ∉ Set.range MvPolynomial.C := by
  rintro ⟨c, rfl⟩
  by_cases hc : c = 0
  · subst hc
    exact hP.ne_zero (map_zero MvPolynomial.C)
  · exact hP.not_isUnit ((IsUnit.mk0 c hc).map MvPolynomial.C)

private lemma analyticOnNhd_eval_mvPoly {U : Set ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (Q : MvPolynomial (Fin 2) ℂ) :
    AnalyticOnNhd ℂ (fun z ↦ MvPolynomial.eval ![f z, g z] Q) U := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simpa using analyticOnNhd_const (v := c) (s := U)
  | add p q hp hq =>
    intro z hz
    simpa only [map_add] using (hp z hz).fun_add (hq z hz)
  | mul_X p i hp =>
    intro z hz
    fin_cases i
    · have hfun : (fun u ↦ MvPolynomial.eval ![f u, g u] (p * MvPolynomial.X 0)) =
          fun u ↦ MvPolynomial.eval ![f u, g u] p * f u := by
        ext u; simp
      change AnalyticAt ℂ (fun u ↦ MvPolynomial.eval ![f u, g u] (p * MvPolynomial.X 0)) z
      rw [hfun]
      exact (hp z hz).fun_mul (hf z hz)
    · have hfun : (fun u ↦ MvPolynomial.eval ![f u, g u] (p * MvPolynomial.X 1)) =
          fun u ↦ MvPolynomial.eval ![f u, g u] p * g u := by
        ext u; simp
      change AnalyticAt ℂ (fun u ↦ MvPolynomial.eval ![f u, g u] (p * MvPolynomial.X 1)) z
      rw [hfun]
      exact (hp z hz).fun_mul (hg z hz)

private lemma X_one_sub_C_dvd_of_infinite_eval_eq_zero {Q : MvPolynomial (Fin 2) ℂ} {c : ℂ}
    {S : Set ℂ} (hS : S.Infinite) (hvan : ∀ z ∈ S, MvPolynomial.eval ![z, c] Q = 0) :
    (MvPolynomial.X 1 - MvPolynomial.C c) ∣ Q := by
  classical
  let P : Polynomial (Polynomial ℂ) := Complex.toPolyInSecond Q
  let r : Polynomial ℂ := P.eval (Polynomial.C c)
  have hr_eval : ∀ z : ℂ, r.eval z = MvPolynomial.eval ![z, c] Q := by
    intro z
    have hhom := Polynomial.hom_eval₂ P (RingHom.id (Polynomial ℂ)) (Polynomial.evalRingHom z)
      (Polynomial.C c)
    simp only [Polynomial.eval₂_id, RingHom.comp_id,
      Polynomial.coe_evalRingHom, Polynomial.eval_C] at hhom
    rw [← Polynomial.eval_map] at hhom
    simpa [r, P, Complex.eval_map_toPolyInSecond] using hhom
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hsub : S ⊆ (r.roots.toFinset : Set ℂ) := fun z hz ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hr_ne, Polynomial.IsRoot,
        hr_eval z]
      exact hvan z hz
    exact hS (r.roots.toFinset.finite_toSet.subset hsub)
  have hdvdP : (Polynomial.X - Polynomial.C (Polynomial.C c)) ∣ P :=
    Polynomial.dvd_iff_isRoot.mpr hr_zero
  have hmap : Complex.toPolyInSecond (MvPolynomial.X 1 - MvPolynomial.C c) =
      Polynomial.X - Polynomial.C (Polynomial.C c) := by
    simp
  rw [← hmap] at hdvdP
  exact (map_dvd_iff Complex.toPolyInSecond.toMulEquiv).mp hdvdP

private lemma eq_of_eval_eq_zero_of_irreducible_of_infinite {Q : MvPolynomial (Fin 2) ℂ}
    (hQ : Irreducible Q) {c : ℂ} {S : Set ℂ} (hS : S.Infinite)
    (hvan : ∀ z ∈ S, MvPolynomial.eval ![z, c] Q = 0) :
    ∀ z w : ℂ, MvPolynomial.eval ![z, w] Q = 0 → w = c := by
  obtain ⟨u, hu⟩ := X_one_sub_C_dvd_of_infinite_eval_eq_zero hS hvan
  have hlin_nu : ¬ IsUnit (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C c) := by
    intro hunit
    have hPunit : IsUnit (Polynomial.X - Polynomial.C (Polynomial.C c) :
        Polynomial (Polynomial ℂ)) := by
      simpa using hunit.map Complex.toPolyInSecond.toRingHom
    obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp hPunit
    have hdeg1 : (Polynomial.X - Polynomial.C (Polynomial.C c) :
        Polynomial (Polynomial ℂ)).natDegree = 1 := Polynomial.natDegree_X_sub_C _
    have hmul_ne : g ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hg
      exact one_ne_zero hg.symm
    have hlin_ne : (Polynomial.X - Polynomial.C (Polynomial.C c) :
        Polynomial (Polynomial ℂ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hsum : 1 + g.natDegree = 0 := by
      have h := Polynomial.natDegree_mul hlin_ne hmul_ne
      rw [hg, Polynomial.natDegree_one, hdeg1] at h
      exact h.symm
    omega
  have hu_unit : IsUnit u := (hQ.isUnit_or_isUnit hu).resolve_left hlin_nu
  obtain ⟨α, hα_unit, hα_eq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu_unit
  intro z w hw
  rw [hu, hα_eq, MvPolynomial.eval_mul, MvPolynomial.eval_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, MvPolynomial.eval_C, Matrix.cons_val_one] at hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_right hα_unit.ne_zero)

private lemma countable_not_accPt (E : Set ℂ) :
    {z ∈ E | ¬ AccPt z (Filter.principal E)}.Countable := by
  set D : Set ℂ := {z ∈ E | ¬ AccPt z (Filter.principal E)}
  have hdisc : IsDiscrete D := by
    rw [isDiscrete_iff_nhdsNE]
    intro z hz
    have hnot : ¬ AccPt z (Filter.principal E) := hz.2
    rw [accPt_iff_nhds] at hnot
    push Not at hnot
    obtain ⟨V, hV, hempty⟩ := hnot
    rw [Filter.inf_principal_eq_bot, mem_nhdsWithin]
    refine ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.mpr hV, ?_⟩
    intro w ⟨hwV, hw_ne⟩ hwD
    exact hw_ne (hempty w ⟨interior_subset hwV, hwD.1⟩)
  exact (HereditarilyLindelofSpace.isLindelof D).countable_of_isDiscrete hdisc

private lemma isConnected_exterior_diff_countable {R : ℝ} (hR : 0 < R)
    {E : Set ℂ} (hE : E.Countable) :
    IsConnected ({ζ : ℂ | R < ‖ζ‖} \ E) := by
  let φ : ℂ → ℂ := fun u ↦
    ((Real.log R + Real.exp u.re : ℝ) : ℂ) + (u.im : ℂ) * Complex.I
  let ψ : ℂ → ℂ := fun u ↦ Complex.exp (φ u)
  have hφ_re : ∀ u : ℂ, (φ u).re = Real.log R + Real.exp u.re := fun u ↦ by
    simp only [φ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hφ_im : ∀ u : ℂ, (φ u).im = u.im := fun u ↦ by simp [φ]
  have hφ_inj : Function.Injective φ := by
    intro u₁ u₂ heq
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    rw [hφ_re, hφ_re] at hre
    rw [hφ_im, hφ_im] at him
    exact Complex.ext (Real.exp_injective (add_left_cancel hre)) him
  have hψ_cont : Continuous ψ := by
    refine Complex.continuous_exp.comp ?_
    refine Continuous.add ?_ ?_
    · exact Complex.continuous_ofReal.comp
        (continuous_const.add (Real.continuous_exp.comp Complex.continuous_re))
    · exact (Complex.continuous_ofReal.comp Complex.continuous_im).mul continuous_const
  have hψ_norm : ∀ u : ℂ, R < ‖ψ u‖ := by
    intro u
    rw [show ‖ψ u‖ = Real.exp (φ u).re from Complex.norm_exp (φ u), hφ_re, Real.exp_add,
      Real.exp_log hR]
    have hexp_gt : 1 < Real.exp (Real.exp u.re) := Real.one_lt_exp_iff.mpr (Real.exp_pos u.re)
    nlinarith
  have hψ_surj : ∀ ζ : ℂ, R < ‖ζ‖ → ∃ u : ℂ, ψ u = ζ := by
    intro ζ hζ
    have hζ_pos : 0 < ‖ζ‖ := hR.trans hζ
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp hζ_pos
    have hdiff_pos : 0 < Real.log ‖ζ‖ - Real.log R :=
      sub_pos.mpr (Real.log_lt_log hR hζ)
    let u : ℂ := ((Real.log (Real.log ‖ζ‖ - Real.log R) : ℝ) : ℂ) +
      ((Complex.log ζ).im : ℂ) * Complex.I
    refine ⟨u, ?_⟩
    have hφu : φ u = Complex.log ζ := by
      apply Complex.ext
      · rw [hφ_re, Complex.log_re]
        have hu_re : u.re = Real.log (Real.log ‖ζ‖ - Real.log R) := by simp [u]
        rw [hu_re, Real.exp_log hdiff_pos]
        ring
      · rw [hφ_im]
        simp [u]
    change Complex.exp (φ u) = ζ
    rw [hφu, Complex.exp_log hζ_ne]
  have hpre_count : (ψ ⁻¹' E).Countable := by
    have hunion : ψ ⁻¹' E = ⋃ ζ ∈ E, ψ ⁻¹' {ζ} := by
      ext u; simp
    rw [hunion]
    refine hE.biUnion fun ζ _ ↦ ?_
    have hfib : ψ ⁻¹' {ζ} = φ ⁻¹' (Complex.exp ⁻¹' {ζ}) := rfl
    rw [hfib]
    refine Set.Countable.preimage ?_ hφ_inj
    by_cases hζ0 : ζ = 0
    · subst hζ0
      have hempty : Complex.exp ⁻¹' {(0 : ℂ)} = ∅ := by
        ext w; simp [Complex.exp_ne_zero]
      rw [hempty]
      exact Set.countable_empty
    · have hsub : Complex.exp ⁻¹' {ζ} ⊆
          Set.range (fun k : ℤ ↦ Complex.log ζ + (k : ℂ) * (2 * Real.pi * Complex.I)) := by
        intro w hw
        have hweq : Complex.exp w = Complex.exp (Complex.log ζ) := by
          simpa [Complex.exp_log hζ0] using hw
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hweq
        exact ⟨k, hk.symm⟩
      exact (Set.countable_range _).mono hsub
  have hcompl_conn : IsConnected (ψ ⁻¹' E)ᶜ :=
    hpre_count.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
  have himg : ψ '' (ψ ⁻¹' E)ᶜ = {ζ : ℂ | R < ‖ζ‖} \ E := by
    ext ζ
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hψ_norm u, hu⟩
    · rintro ⟨hζR, hζnotE⟩
      obtain ⟨u, rfl⟩ := hψ_surj ζ hζR
      exact ⟨u, hζnotE, rfl⟩
  rw [← himg]
  exact hcompl_conn.image ψ hψ_cont.continuousOn

private lemma finite_pow_preimage_singleton {m : ℕ} (hm : 0 < m) (z : ℂ) :
    {ζ : ℂ | ζ ^ m = z}.Finite := by
  classical
  let p : Polynomial ℂ := Polynomial.X ^ m - Polynomial.C z
  have hp_ne : p ≠ 0 := by
    intro h0
    have hcm : p.coeff m = 0 := by rw [h0, Polynomial.coeff_zero]
    have hcm1 : p.coeff m = 1 := by
      simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_C, hm.ne']
    exact one_ne_zero (hcm1.symm.trans hcm)
  refine p.roots.toFinset.finite_toSet.subset fun ζ hζ ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot]
  simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_eq_zero.mpr hζ

private lemma countable_pow_preimage_compl_analyticAt {f : ℂ → ℂ} (hf : Meromorphic f)
    {m : ℕ} (hm : 0 < m) :
    {ζ : ℂ | ¬ AnalyticAt ℂ f (ζ ^ m)}.Countable := by
  have hunion : {ζ : ℂ | ¬ AnalyticAt ℂ f (ζ ^ m)} =
      ⋃ z ∈ {w : ℂ | AnalyticAt ℂ f w}ᶜ, {ζ : ℂ | ζ ^ m = z} := by
    ext ζ; simp
  rw [hunion]
  exact hf.countable_compl_analyticAt.biUnion fun z _ ↦
    (finite_pow_preimage_singleton hm z).countable

private lemma analyticAt_pow_of_analyticAt_comp_pow {f : ℂ → ℂ}
    (hf : MeromorphicNFOn f Set.univ) {m : ℕ} (hm : 0 < m) {ζ : ℂ}
    (hF : AnalyticAt ℂ (fun u ↦ f (u ^ m)) ζ) :
    AnalyticAt ℂ f (ζ ^ m) := by
  refine (hf (Set.mem_univ (ζ ^ m))).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_
  by_contra hneg
  push Not at hneg
  have hcob : Tendsto f (𝓝[≠] (ζ ^ m)) (cobounded ℂ) :=
    tendsto_cobounded_of_meromorphicOrderAt_neg hneg
  have hpow_ne : ∀ᶠ u in 𝓝[≠] ζ, u ^ m ≠ ζ ^ m := by
    have hfin : ({u : ℂ | u ^ m = ζ ^ m} \ {ζ}).Finite :=
      (finite_pow_preimage_singleton hm (ζ ^ m)).subset Set.sdiff_subset
    have hopen : IsOpen ({u : ℂ | u ^ m = ζ ^ m} \ {ζ})ᶜ := hfin.isClosed.isOpen_compl
    have hmem : ({u : ℂ | u ^ m = ζ ^ m} \ {ζ})ᶜ ∈ 𝓝 ζ :=
      hopen.mem_nhds fun h ↦ h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds hmem, self_mem_nhdsWithin] with u hu hne hpow
    exact hu ⟨hpow, hne⟩
  have hpow_tend : Tendsto (fun u : ℂ ↦ u ^ m) (𝓝[≠] ζ) (𝓝[≠] (ζ ^ m)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_pow m).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hpow_ne⟩
  have hF_cob : Tendsto (fun u : ℂ ↦ f (u ^ m)) (𝓝[≠] ζ) (cobounded ℂ) := hcob.comp hpow_tend
  have hF_nhds : Tendsto (fun u : ℂ ↦ f (u ^ m)) (𝓝[≠] ζ) (𝓝 (f (ζ ^ m))) :=
    hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ u in 𝓝[≠] ζ, f (u ^ m) ∈ Metric.closedBall (f (ζ ^ m)) 1 :=
    hF_nhds (Metric.closedBall_mem_nhds _ zero_lt_one)
  have h2 : ∀ᶠ u in 𝓝[≠] ζ, f (u ^ m) ∉ Metric.closedBall (f (ζ ^ m)) 1 :=
    hF_cob ((Metric.hasBasis_cobounded_compl_closedBall (f (ζ ^ m))).mem_of_mem trivial)
  obtain ⟨u, hu1, hu2⟩ := (h1.and h2).exists
  exact hu2 hu1

private lemma uncountable_ball (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    ¬ (Metric.ball z₀ r).Countable := by
  have hseg : IsStraightLineSegment (segment ℝ z₀ (z₀ + ((r / 2 : ℝ) : ℂ))) := by
    rw [isStraightLineSegment_iff]
    refine ⟨z₀, z₀ + ((r / 2 : ℝ) : ℂ), ?_, rfl⟩
    intro heq
    have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination -heq
    linarith [Complex.ofReal_eq_zero.mp h0]
  have hsub : segment ℝ z₀ (z₀ + ((r / 2 : ℝ) : ℂ)) ⊆ Metric.ball z₀ r := by
    refine (convex_ball z₀ r).segment_subset (mem_ball_self hr) ?_
    rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  exact fun hcount ↦ hseg.isNonDegenerateContinuum.uncountable (hcount.mono hsub)

private lemma isRationalFunction_of_not_isNonConstantMeromorphic {f : ℂ → ℂ} (hf : Meromorphic f)
    (hnc : ¬ IsNonConstantMeromorphic f) :
    ValueDistribution.IsRationalFunction f := by
  rw [isNonConstantMeromorphic_iff_not_eventuallyEq_const hf, not_not] at hnc
  obtain ⟨c, hc⟩ := hnc
  rw [ValueDistribution.isRationalFunction_def]
  refine ⟨RatFunc.C c, hc.mono fun z hz ↦ ?_⟩
  simpa [ValueDistribution.evalRatFunc_C] using hz

private lemma continuous_eval_realPoly (R : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun w : ℂ ↦ MvPolynomial.eval ![w.re, w.im] R) := by
  induction R using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add p q hp hq =>
    refine (hp.add hq).congr fun w ↦ ?_
    simp
  | mul_X p i hp =>
    fin_cases i
    · have hfun : (fun w : ℂ ↦ MvPolynomial.eval ![w.re, w.im] (p * MvPolynomial.X 0)) =
          fun w ↦ MvPolynomial.eval ![w.re, w.im] p * w.re := by ext w; simp
      change Continuous (fun w : ℂ ↦ MvPolynomial.eval ![w.re, w.im] (p * MvPolynomial.X 0))
      rw [hfun]
      exact hp.mul Complex.continuous_re
    · have hfun : (fun w : ℂ ↦ MvPolynomial.eval ![w.re, w.im] (p * MvPolynomial.X 1)) =
          fun w ↦ MvPolynomial.eval ![w.re, w.im] p * w.im := by ext w; simp
      change Continuous (fun w : ℂ ↦ MvPolynomial.eval ![w.re, w.im] (p * MvPolynomial.X 1))
      rw [hfun]
      exact hp.mul Complex.continuous_im

private lemma toMeromorphicNFOn_maps_continuum {f : ℂ → ℂ} (hf : Meromorphic f)
    {A : Set ℂ} (hA : Complex.IsNonDegenerateContinuum A)
    {P' : MvPolynomial (Fin 2) ℝ}
    (hfA : ∀ z ∈ A, AnalyticAt ℂ f z → f z ∈ Complex.realPolyZeroLocus P') :
    ∀ z ∈ A, AnalyticAt ℂ (toMeromorphicNFOn f Set.univ) z →
      toMeromorphicNFOn f Set.univ z ∈ Complex.realPolyZeroLocus P' := by
  have hclosed : IsClosed (Complex.realPolyZeroLocus P') :=
    isClosed_singleton.preimage (continuous_eval_realPoly P')
  intro z hzA hnf_an
  have hacc : AccPt z (Filter.principal A) := hA.accPt hzA
  have hnb : (𝓝[≠] z ⊓ Filter.principal A).NeBot := by
    rw [accPt_iff_clusterPt, ClusterPt] at hacc
    rwa [nhdsWithin, inf_assoc]
  have htend : Tendsto (toMeromorphicNFOn f Set.univ) (𝓝[≠] z ⊓ Filter.principal A)
      (𝓝 (toMeromorphicNFOn f Set.univ z)) :=
    hnf_an.continuousAt.tendsto.mono_left (inf_le_left.trans nhdsWithin_le_nhds)
  have heq : f =ᶠ[𝓝[≠] z] toMeromorphicNFOn f Set.univ :=
    (hf.meromorphicOn (s := Set.univ)).toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z) |>.symm
  have hev : ∀ᶠ w in 𝓝[≠] z ⊓ Filter.principal A,
      toMeromorphicNFOn f Set.univ w ∈ Complex.realPolyZeroLocus P' := by
    filter_upwards [Filter.mem_inf_of_left (hf z).eventually_analyticAt,
      Filter.mem_inf_of_left heq, Filter.mem_inf_of_right (Filter.mem_principal_self A)]
      with w hwan hweq hwA
    rw [← hweq]
    exact hfA w hwA hwan
  exact hclosed.mem_of_tendsto htend hev

/-! ### Section 2: Proposition 1 (Algebraicity and Coincidence of Schwarz Functions) -/

/-- **Algebraicity of the Schwarz function**:
let `P ∈ ℝ[x, y]` be an irreducible real polynomial whose real zero locus is infinite, and let
`S₀` be a local holomorphic Schwarz function of `P` on an open disc `Metric.ball z₀ r` (`0 < r`).
Then `S₀` is algebraic: there exist a slit `γ` with open, connected, simply connected complement
`(Complex.slitRange γ)ᶜ` and an analytic branch `S` on `(Complex.slitRange γ)ᶜ` satisfying
`Q_P(z, S z) = 0` everywhere on `(Complex.slitRange γ)ᶜ` and agreeing with `S₀` on a nonempty open
subset `N ⊆ Metric.ball z₀ r ∩ (Complex.slitRange γ)ᶜ`. -/
theorem prop_classification_algebraic {P : MvPolynomial (Fin 2) ℝ} (hP : Irreducible P)
    (hinf : (Complex.realPolyZeroLocus P).Infinite)
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {S₀ : ℂ → ℂ}
    (hS₀ : IsSchwarzFunctionOn P (Metric.ball z₀ r) S₀) :
    ∃ (γ : ℝ → ℂ) (S : ℂ → ℂ) (N : Set ℂ),
      Complex.IsSlit γ ∧
      IsOpen (Complex.slitRange γ)ᶜ ∧
      IsConnected (Complex.slitRange γ)ᶜ ∧
      IsSimplyConnected (Complex.slitRange γ)ᶜ ∧
      AnalyticOnNhd ℂ S (Complex.slitRange γ)ᶜ ∧
      (∀ z ∈ (Complex.slitRange γ)ᶜ,
        MvPolynomial.eval ![z, S z] (Complex.complexifyRealPoly P) = 0) ∧
      IsOpen N ∧ N.Nonempty ∧ N ⊆ Metric.ball z₀ r ∩ (Complex.slitRange γ)ᶜ ∧
      Set.EqOn S S₀ N := by
  set Q : MvPolynomial (Fin 2) ℂ := Complex.complexifyRealPoly P
  have hQ_irr : Irreducible Q := Complex.irreducible_complexifyRealPoly_of_infinite hP hinf
  have hQ_deg : 0 < (Complex.toPolyInSecond Q).natDegree :=
    Complex.natDegree_toPolyInSecond_complexifyRealPoly_pos (not_mem_range_C_of_irreducible hP)
  have hS₀_spec := (isSchwarzFunctionOn_iff P (Metric.ball z₀ r) S₀).mp hS₀
  have hball_inf : (Metric.ball z₀ r).Infinite :=
    fun hfin ↦ uncountable_ball z₀ hr hfin.countable
  obtain ⟨z₁, hz₁_ball, hz₁_not⟩ :=
    (hball_inf.sdiff (Complex.finite_compl_smoothAlgebraicCurveBase hQ_irr)).nonempty
  have hz₁_smooth : z₁ ∈ Complex.smoothAlgebraicCurveBase Q := not_not.mp hz₁_not
  have hz₁_good := Complex.mem_smoothAlgebraicCurveBase.mp hz₁_smooth
  have hS₀_root_ev : ∀ᶠ z in 𝓝 z₁, MvPolynomial.eval ![z, S₀ z] Q = 0 :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hz₁_ball) hS₀_spec.2.2.1
  obtain ⟨γ, S, hγ, hz₁_compl, hUo, hUc, hUsc, -, hS_an, hS_ev, hS_root⟩ :=
    Complex.exists_global_algebraic_branch_on_slit_compl hQ_irr hQ_deg
      hz₁_good.1 hz₁_good.2 (hS₀_spec.2.1 z₁ hz₁_ball) hS₀_root_ev
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff_ball.mp
    (hS_ev.and ((isOpen_ball.inter hUo).mem_nhds ⟨hz₁_ball, hz₁_compl⟩))
  refine ⟨γ, S, Metric.ball z₁ δ, hγ, hUo, hUc, hUsc, hS_an, hS_root,
    isOpen_ball, ⟨z₁, mem_ball_self hδ_pos⟩,
    fun z hz ↦ (hδ_sub z hz).2, fun z hz ↦ (hδ_sub z hz).1⟩

/-- **Domain coincidence of analytic Schwarz branches**:
if two analytic functions `S_A` and `S_C` on a connected open domain `D ⊆ ℂ` either agree on a
nonempty open subset `N ⊆ D` or both agree with complex conjugation on an uncountable subset
`E ⊆ D`, then `S_A` and `S_C` coincide on all of `D`. -/
theorem prop_classification_coincidence_on_domain {D : Set ℂ} (hDc : IsConnected D)
    {S_A S_C : ℂ → ℂ} (hS_A : AnalyticOnNhd ℂ S_A D) (hS_C : AnalyticOnNhd ℂ S_C D)
    (hagree : (∃ N : Set ℂ, IsOpen N ∧ N.Nonempty ∧ N ⊆ D ∧ Set.EqOn S_A S_C N) ∨
      (∃ E : Set ℂ, ¬ E.Countable ∧ E ⊆ D ∧
        (∀ z ∈ E, S_A z = conj z) ∧ (∀ z ∈ E, S_C z = conj z))) :
    Set.EqOn S_A S_C D := by
  rcases hagree with ⟨N, hNo, hNne, hND, heq⟩ | ⟨E, hE_unc, hED, hEA, hEC⟩
  · exact Complex.eqOn_of_eqOn_open_of_isConnected hDc hNo hNne hND hS_A hS_C heq
  · have hne : (E \ {z ∈ E | ¬ AccPt z (Filter.principal E)}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hE_unc ((countable_not_accPt E).mono hempty)
    obtain ⟨w₀, hw₀E, hw₀_not⟩ := hne
    have hacc : AccPt w₀ (Filter.principal E) := by_contra fun h ↦ hw₀_not ⟨hw₀E, h⟩
    exact Complex.eqOn_of_eq_conj_of_accPt hDc.isPreconnected (hED hw₀E) hacc hS_A hS_C hEA hEC

/-- **Coincidence of Schwarz branches on a slit complement**:
let `A` be a non-degenerate continuum contained in an irreducible planar real algebraic curve
`Complex.realPolyZeroLocus P`, let `S_A` be a local holomorphic Schwarz function for `A` on
`Metric.ball z₀ r` (`z₀ ∈ A`, `0 < r`), and let `S_C` be a local Schwarz function for `P` on
`Metric.ball z₀ r'` (`0 < r'`). Then `S_A` and `S_C` coincide on `Metric.ball z₀ (min r r')` and
extend to a common global algebraic branch `S` on the open, connected, simply connected complement
`(Complex.slitRange γ)ᶜ` of a slit `γ`, which agrees with both `S_A` and `S_C` on a nonempty open
set `N ⊆ Metric.ball z₀ (min r r') ∩ (Complex.slitRange γ)ᶜ` and coincides with any analytic branch
`T` on any connected open domain `D ⊆ (Complex.slitRange γ)ᶜ` containing `N` that agrees with
`S_C` on `N`. -/
theorem prop_classification_coincidence {P : MvPolynomial (Fin 2) ℝ} (hP : Irreducible P)
    {A : Set ℂ} (hA : Complex.IsNonDegenerateContinuum A)
    (hAP : A ⊆ Complex.realPolyZeroLocus P)
    {z₀ : ℂ} (hz₀ : z₀ ∈ A) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    {S_A S_C : ℂ → ℂ}
    (hS_A_an : AnalyticOnNhd ℂ S_A (Metric.ball z₀ r))
    (hS_A_conj : ∀ z ∈ Metric.ball z₀ r ∩ A, S_A z = conj z)
    (hS_C : IsSchwarzFunctionOn P (Metric.ball z₀ r') S_C) :
    Set.EqOn S_A S_C (Metric.ball z₀ (min r r')) ∧
    ∃ (γ : ℝ → ℂ) (S : ℂ → ℂ) (N : Set ℂ),
      Complex.IsSlit γ ∧
      IsOpen (Complex.slitRange γ)ᶜ ∧
      IsConnected (Complex.slitRange γ)ᶜ ∧
      IsSimplyConnected (Complex.slitRange γ)ᶜ ∧
      AnalyticOnNhd ℂ S (Complex.slitRange γ)ᶜ ∧
      (∀ z ∈ (Complex.slitRange γ)ᶜ,
        MvPolynomial.eval ![z, S z] (Complex.complexifyRealPoly P) = 0) ∧
      IsOpen N ∧ N.Nonempty ∧ N ⊆ Metric.ball z₀ (min r r') ∩ (Complex.slitRange γ)ᶜ ∧
      Set.EqOn S S_A N ∧ Set.EqOn S S_C N ∧
      ∀ (D : Set ℂ) (T : ℂ → ℂ),
        IsConnected D → N ⊆ D → D ⊆ (Complex.slitRange γ)ᶜ →
        AnalyticOnNhd ℂ T D → Set.EqOn T S_C N → Set.EqOn S T D := by
  have hmin_pos : 0 < min r r' := lt_min hr hr'
  have hS_C_spec := (isSchwarzFunctionOn_iff P (Metric.ball z₀ r') S_C).mp hS_C
  have hB_sub_r : Metric.ball z₀ (min r r') ⊆ Metric.ball z₀ r :=
    Metric.ball_subset_ball (min_le_left r r')
  have hB_sub_r' : Metric.ball z₀ (min r r') ⊆ Metric.ball z₀ r' :=
    Metric.ball_subset_ball (min_le_right r r')
  have hS_C_min : IsSchwarzFunctionOn P (Metric.ball z₀ (min r r')) S_C := by
    rw [isSchwarzFunctionOn_iff]
    exact ⟨isOpen_ball, hS_C_spec.2.1.mono hB_sub_r',
      fun z hz ↦ hS_C_spec.2.2.1 z (hB_sub_r' hz),
      fun z hz ↦ hS_C_spec.2.2.2 z ⟨hB_sub_r' hz.1, hz.2⟩⟩
  have hlocal_eq : Set.EqOn S_A S_C (Metric.ball z₀ (min r r')) := by
    have hacc : AccPt z₀ (Filter.principal (Metric.ball z₀ (min r r') ∩ A)) := by
      rw [accPt_principal_iff_clusterPt, clusterPt_principal_iff]
      intro U hU
      have haccA := hA.accPt hz₀
      rw [accPt_principal_iff_clusterPt, clusterPt_principal_iff] at haccA
      obtain ⟨w, hw_in, hwA, hne⟩ :=
        haccA (U ∩ Metric.ball z₀ (min r r')) (Filter.inter_mem hU (ball_mem_nhds z₀ hmin_pos))
      exact ⟨w, hw_in.1, ⟨hw_in.2, hwA⟩, hne⟩
    exact Complex.eqOn_of_eq_conj_of_accPt Metric.isPreconnected_ball
      (mem_ball_self hmin_pos) hacc (hS_A_an.mono hB_sub_r) (hS_C_spec.2.1.mono hB_sub_r')
      (fun z hz ↦ hS_A_conj z ⟨hB_sub_r hz.1, hz.2⟩)
      (fun z hz ↦ hS_C_spec.2.2.2 z ⟨hB_sub_r' hz.1, hAP hz.2⟩)
  obtain ⟨γ, S, N, hγ, hUo, hUc, hUsc, hS_an, hS_root, hNo, hNne, hNsub, hSN⟩ :=
    prop_classification_algebraic hP (hA.infinite.mono hAP) hmin_pos hS_C_min
  refine ⟨hlocal_eq, γ, S, N, hγ, hUo, hUc, hUsc, hS_an, hS_root, hNo, hNne, hNsub,
    fun z hz ↦ (hSN hz).trans (hlocal_eq (hNsub hz).1).symm, hSN, ?_⟩
  intro D T hDc hND hDU hT_an hTC
  exact Complex.eqOn_of_eqOn_open_of_isConnected hDc hNo hNne hND (hS_an.mono hDU) hT_an
    fun z hz ↦ (hSN hz).trans (hTC hz).symm

/-! ### Section 3: Theorem 1.3 (General Planar Real Algebraic Curves) -/

private lemma thm_general_curve_case_analytic_at_conj_c
    {f_nf H : ℂ → ℂ} {Q'₀ : MvPolynomial (Fin 2) ℂ} {m : ℕ} {R₂ : ℝ} {c : ℂ}
    (hf_nf : MeromorphicNFOn f_nf Set.univ)
    (hf_nf_mero : Meromorphic f_nf)
    (hf_nf_nc : IsNonConstantMeromorphic f_nf)
    (hQ'₀_irr : Irreducible Q'₀)
    (hm_pos : 0 < m) (hR₂_pos : 0 < R₂)
    (hH_an : AnalyticOnNhd ℂ H {ζ : ℂ | R₂ < ‖ζ‖})
    (hH_lim : Tendsto H (cobounded ℂ) (𝓝 c))
    (hH_ne_c : ∀ᶠ ζ in cobounded ℂ, H ζ ≠ c)
    (hf_an_conjH : ∀ ζ : ℂ, R₂ < ‖ζ‖ → AnalyticAt ℂ f_nf (conj (H ζ)))
    (hrel_W : ∀ ζ : ℂ, R₂ < ‖ζ‖ → AnalyticAt ℂ f_nf (ζ ^ m) →
      MvPolynomial.eval ![f_nf (ζ ^ m), conj (f_nf (conj (H ζ)))] Q'₀ = 0)
    (hpic_fin : (Complex.picardExceptional (fun ζ ↦ f_nf (ζ ^ m))).Finite)
    (hord : 0 ≤ meromorphicOrderAt f_nf (conj c)) :
    False := by
  let F : ℂ → ℂ := fun ζ ↦ f_nf (ζ ^ m)
  let G : ℂ → ℂ := fun ζ ↦ conj (f_nf (conj (H ζ)))
  let Ext : Set ℂ := {ζ : ℂ | R₂ < ‖ζ‖}
  have hf_an_c : AnalyticAt ℂ f_nf (conj c) :=
    (hf_nf (Set.mem_univ (conj c))).meromorphicOrderAt_nonneg_iff_analyticAt.mp hord
  let L_f : ℂ := f_nf (conj c)
  have hG_lim : Tendsto G (cobounded ℂ) (𝓝 (conj L_f)) :=
    Complex.continuous_conj.continuousAt.tendsto.comp
      (hf_an_c.continuousAt.tendsto.comp
        (Complex.continuous_conj.continuousAt.tendsto.comp hH_lim))
  have hvan_compl : ∀ a ∈ (Complex.picardExceptional F)ᶜ,
      MvPolynomial.eval ![a, conj L_f] Q'₀ = 0 := by
    intro a ha
    rw [Set.mem_compl_iff, Complex.mem_picardExceptional_iff, not_not] at ha
    obtain ⟨ζ, hζ_top, hζ_val⟩ := ha
    have hζ_cob : Tendsto ζ atTop (cobounded ℂ) := tendsto_norm_atTop_iff_cobounded.mp hζ_top
    have hG_seq : Tendsto (fun n ↦ G (ζ n)) atTop (𝓝 (conj L_f)) := hG_lim.comp hζ_cob
    have hQ_cont : Continuous (fun w : ℂ ↦ MvPolynomial.eval ![a, w] Q'₀) := by
      have hfun : (fun w : ℂ ↦ MvPolynomial.eval ![a, w] Q'₀) =
          fun w ↦ ((Complex.toPolyInSecond Q'₀).map (Polynomial.evalRingHom a)).eval w := by
        ext w; exact (Complex.eval_map_toPolyInSecond Q'₀ a w).symm
      rw [hfun]
      exact ((Complex.toPolyInSecond Q'₀).map (Polynomial.evalRingHom a)).continuous
    have hQ_lim : Tendsto (fun n ↦ MvPolynomial.eval ![a, G (ζ n)] Q'₀) atTop
        (𝓝 (MvPolynomial.eval ![a, conj L_f] Q'₀)) :=
      hQ_cont.continuousAt.tendsto.comp hG_seq
    have hQ_ev0 : ∀ᶠ n in atTop, MvPolynomial.eval ![a, G (ζ n)] Q'₀ = 0 := by
      filter_upwards [tendsto_atTop.mp hζ_top (R₂ + 1)] with n hn
      have hgt : R₂ < ‖ζ n‖ := by linarith
      have han_pow : AnalyticAt ℂ f_nf ((ζ n) ^ m) :=
        analyticAt_pow_of_analyticAt_comp_pow hf_nf hm_pos (hζ_val n).1
      rw [← (hζ_val n).2]
      exact hrel_W (ζ n) hgt han_pow
    exact tendsto_nhds_unique hQ_lim (tendsto_const_nhds.congr' (hQ_ev0.mono fun _ h ↦ h.symm))
  have hcompl_inf : (Complex.picardExceptional F)ᶜ.Infinite := hpic_fin.infinite_compl
  have hQ'₀_const := eq_of_eval_eq_zero_of_irreducible_of_infinite hQ'₀_irr hcompl_inf hvan_compl
  let W : Set ℂ := Ext \ {ζ : ℂ | ¬ AnalyticAt ℂ f_nf (ζ ^ m)}
  have hW_open : IsOpen W := by
    have heq : W = Ext ∩ (fun ζ : ℂ ↦ ζ ^ m) ⁻¹' {z : ℂ | AnalyticAt ℂ f_nf z} := by
      ext ζ; simp [W, Ext]
    rw [heq]
    exact (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_analyticAt ℂ f_nf).preimage (continuous_pow m))
  have hW_conn : IsConnected W :=
    isConnected_exterior_diff_countable hR₂_pos
      (countable_pow_preimage_compl_analyticAt hf_nf_mero hm_pos)
  have hExt_conn : IsConnected Ext := by
    simpa [Ext] using isConnected_exterior_diff_countable hR₂_pos Set.countable_empty
  have hG_an : AnalyticOnNhd ℂ G Ext := fun ζ hζ ↦
    (TauCeti.analyticAt_conj_conj_iff.mpr (hf_an_conjH ζ hζ)).comp (hH_an ζ hζ)
  have hG_eq_W : Set.EqOn G (fun _ ↦ conj L_f) W := fun ζ ⟨hζ_R₂, hζ_an⟩ ↦
    hQ'₀_const (F ζ) (G ζ) (hrel_W ζ hζ_R₂ (not_not.mp hζ_an))
  have hG_eq_Ext : Set.EqOn G (fun _ ↦ conj L_f) Ext :=
    Complex.eqOn_of_eqOn_open_of_isConnected hExt_conn hW_open hW_conn.nonempty Set.sdiff_subset
      hG_an analyticOnNhd_const hG_eq_W
  have hf_const_Ext : ∀ ζ ∈ Ext, f_nf (conj (H ζ)) = L_f := by
    intro ζ hζ
    have h := congrArg (starRingEnd ℂ) (hG_eq_Ext hζ)
    simpa [G] using h
  have hH_not_const : ¬ ∃ c₀ : ℂ, ∀ ζ ∈ Ext, H ζ = c₀ := by
    rintro ⟨c₀, hc₀⟩
    have hExt_cob : ∀ᶠ ζ in cobounded ℂ, ζ ∈ Ext := by
      filter_upwards [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem
        (show R₂ ∈ Set.univ from trivial)] with ζ hζ
      simpa [Ext, Metric.mem_closedBall, dist_zero_right, not_le] using hζ
    have hc₀_eq : c₀ = c :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (hExt_cob.mono fun ζ hζ ↦ (hc₀ ζ hζ).symm))
        hH_lim
    obtain ⟨ζ, hζExt, hζne⟩ := (hExt_cob.and hH_ne_c).exists
    exact hζne ((hc₀ ζ hζExt).trans hc₀_eq)
  have hH_img_open : IsOpen (H '' Ext) :=
    ((hH_an.is_constant_or_isOpen hExt_conn.isPreconnected).resolve_left hH_not_const)
      Ext Subset.rfl (isOpen_lt continuous_const continuous_norm)
  let V : Set ℂ := (starRingEnd ℂ) '' (H '' Ext)
  have hV_open : IsOpen V := Complex.conjCLE.toHomeomorph.isOpenMap _ hH_img_open
  obtain ⟨ζ₁, hζ₁Ext⟩ := hExt_conn.nonempty
  have hw₀V : conj (H ζ₁) ∈ V := ⟨H ζ₁, ⟨ζ₁, hζ₁Ext, rfl⟩, rfl⟩
  let Ω : Set ℂ := {z : ℂ | AnalyticAt ℂ f_nf z}
  have hΩ_conn : IsConnected Ω := by
    simpa only [compl_compl] using
      hf_nf_mero.countable_compl_analyticAt.isConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
  have hf_an_Ω : AnalyticOnNhd ℂ f_nf Ω := fun z hz ↦ hz
  have hf_ev_const : f_nf =ᶠ[𝓝 (conj (H ζ₁))] fun _ ↦ L_f := by
    filter_upwards [hV_open.mem_nhds hw₀V] with w hw
    obtain ⟨_, ⟨ζ, hζExt, rfl⟩, rfl⟩ := hw
    exact hf_const_Ext ζ hζExt
  have hf_all_const : Set.EqOn f_nf (fun _ ↦ L_f) Ω :=
    hf_an_Ω.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hΩ_conn.isPreconnected
      (hf_an_conjH ζ₁ hζ₁Ext) hf_ev_const
  obtain ⟨_, w₁, w₂, hw₁, hw₂, hne⟩ := (isNonConstantMeromorphic_iff f_nf).mp hf_nf_nc
  exact hne ((hf_all_const hw₁).trans (hf_all_const hw₂).symm)

private lemma thm_general_curve_case_pole_at_conj_c
    {f_nf H : ℂ → ℂ} {Q'₀ : MvPolynomial (Fin 2) ℂ} {m : ℕ} {R₂ : ℝ} {c : ℂ}
    (hf_nf : MeromorphicNFOn f_nf Set.univ)
    (hQ'₀_deg : 0 < (Complex.toPolyInSecond Q'₀).natDegree)
    (hm_pos : 0 < m)
    (hconjH_tend : Tendsto (fun ζ : ℂ ↦ conj (H ζ)) (cobounded ℂ) (𝓝[≠] (conj c)))
    (hrel_W : ∀ ζ : ℂ, R₂ < ‖ζ‖ → AnalyticAt ℂ f_nf (ζ ^ m) →
      MvPolynomial.eval ![f_nf (ζ ^ m), conj (f_nf (conj (H ζ)))] Q'₀ = 0)
    (hpic_fin : (Complex.picardExceptional (fun ζ ↦ f_nf (ζ ^ m))).Finite)
    (hord : meromorphicOrderAt f_nf (conj c) < 0) :
    False := by
  classical
  let F : ℂ → ℂ := fun ζ ↦ f_nf (ζ ^ m)
  let G : ℂ → ℂ := fun ζ ↦ conj (f_nf (conj (H ζ)))
  have hf_cob : Tendsto f_nf (𝓝[≠] (conj c)) (cobounded ℂ) :=
    tendsto_cobounded_of_meromorphicOrderAt_neg hord
  have hG_top : Tendsto (fun ζ : ℂ ↦ ‖G ζ‖) (cobounded ℂ) atTop := by
    have hcomp := tendsto_norm_atTop_iff_cobounded.mpr (hf_cob.comp hconjH_tend)
    refine hcomp.congr fun ζ ↦ ?_
    simp [G]
  let P'₀ : Polynomial (Polynomial ℂ) := Complex.toPolyInSecond Q'₀
  have hP'₀_ne : P'₀ ≠ 0 := fun h0 ↦ hQ'₀_deg.ne' (by simp [P'₀, h0])
  have hlc_ne : P'₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP'₀_ne
  have hlc_fin : {u : ℂ | P'₀.leadingCoeff.eval u = 0}.Finite :=
    P'₀.leadingCoeff.roots.toFinset.finite_toSet.subset fun u hu ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hlc_ne, Polynomial.IsRoot]
      exact hu
  obtain ⟨a, -, ha_not⟩ :=
    (Set.infinite_univ.sdiff (hpic_fin.union hlc_fin)).nonempty
  rw [Set.mem_union, not_or] at ha_not
  obtain ⟨ha_not_pic, ha_lc⟩ := ha_not
  rw [Complex.mem_picardExceptional_iff, not_not] at ha_not_pic
  obtain ⟨ζ, hζ_top, hζ_val⟩ := ha_not_pic
  let p_a : Polynomial ℂ := P'₀.map (Polynomial.evalRingHom a)
  have hp_a_deg : p_a.natDegree = P'₀.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom a) ha_lc
  have hp_a_pos : 0 < p_a.natDegree := by rw [hp_a_deg]; exact hQ'₀_deg
  have hG_bdd : ∀ᶠ n in atTop, ‖G (ζ n)‖ ≤ Polynomial.cauchyPowerBound p_a := by
    filter_upwards [tendsto_atTop.mp hζ_top (R₂ + 1)] with n hn
    have hgt : R₂ < ‖ζ n‖ := by linarith
    have han_pow : AnalyticAt ℂ f_nf ((ζ n) ^ m) :=
      analyticAt_pow_of_analyticAt_comp_pow hf_nf hm_pos (hζ_val n).1
    have hroot : p_a.eval (G (ζ n)) = 0 := by
      rw [show p_a.eval (G (ζ n)) = MvPolynomial.eval ![a, G (ζ n)] Q'₀ from
        Complex.eval_map_toPolyInSecond Q'₀ a (G (ζ n)), ← (hζ_val n).2]
      exact hrel_W (ζ n) hgt han_pow
    exact Polynomial.norm_le_cauchyPowerBound_of_isRoot hp_a_pos hroot
  have hG_seq_top : Tendsto (fun n ↦ ‖G (ζ n)‖) atTop atTop :=
    hG_top.comp (tendsto_norm_atTop_iff_cobounded.mp hζ_top)
  have hG_gt : ∀ᶠ n in atTop, Polynomial.cauchyPowerBound p_a + 1 ≤ ‖G (ζ n)‖ :=
    tendsto_atTop.mp hG_seq_top (Polynomial.cauchyPowerBound p_a + 1)
  obtain ⟨n, hle, hge⟩ := (hG_bdd.and hG_gt).exists
  linarith

private lemma eventually_ne_of_puiseux_branch {P : MvPolynomial (Fin 2) ℝ}
    {A : Set ℂ} (hA : Complex.IsNonDegenerateContinuum A)
    (hAP : A ⊆ Complex.realPolyZeroLocus P)
    (hQ_irr : Irreducible (Complex.complexifyRealPoly P))
    {H : ℂ → ℂ} {m : ℕ} {R : ℝ} (hm_pos : 0 < m) (hR_pos : 0 < R)
    (hH_root : ∀ ζ : ℂ, R < ‖ζ‖ →
      MvPolynomial.eval ![ζ ^ m, H ζ] (Complex.complexifyRealPoly P) = 0)
    (hH_mero : MeromorphicAt (fun u : ℂ ↦ H u⁻¹) 0) (c : ℂ) :
    ∀ᶠ ζ in cobounded ℂ, H ζ ≠ c := by
  rcases (hH_mero.sub (MeromorphicAt.const c 0)).eventually_eq_zero_or_eventually_ne_zero with
    hzero | hne
  · exfalso
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhdsWithin_iff.mp hzero
    set R₁ : ℝ := max R r₁⁻¹
    have hR₁_pos : 0 < R₁ := hR_pos.trans_le (le_max_left R r₁⁻¹)
    have hvan : ∀ z ∈ {z : ℂ | R₁ ^ m < ‖z‖},
        MvPolynomial.eval ![z, c] (Complex.complexifyRealPoly P) = 0 := by
      intro z hz
      obtain ⟨ζ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hm_pos
      have hζ_gt : R₁ < ‖ζ‖ := by
        by_contra hle
        have hpow : ‖ζ‖ ^ m ≤ R₁ ^ m := pow_le_pow_left₀ (norm_nonneg ζ) (not_lt.mp hle) m
        rw [← norm_pow] at hpow
        exact not_lt_of_ge hpow hz
      have hζ_pos : 0 < ‖ζ‖ := hR₁_pos.trans hζ_gt
      have hζ_inv : ζ⁻¹ ∈ Metric.ball (0 : ℂ) r₁ \ {0} := by
        refine ⟨?_, inv_ne_zero (norm_pos_iff.mp hζ_pos)⟩
        rw [mem_ball_zero_iff, norm_inv]
        exact (inv_lt_comm₀ hζ_pos hr₁_pos).mpr ((le_max_right R r₁⁻¹).trans_lt hζ_gt)
      have hHζ : H ζ = c := by
        have h0 := hr₁ hζ_inv
        simpa [sub_eq_zero] using h0
      rw [← hHζ]
      exact hH_root ζ ((le_max_left R r₁⁻¹).trans_lt hζ_gt)
    have hinf_ext : {z : ℂ | R₁ ^ m < ‖z‖}.Infinite := by
      refine Set.infinite_of_injective_forall_mem
        (f := fun n : ℕ ↦ ((R₁ ^ m + (n : ℝ) + 1 : ℝ) : ℂ)) ?_ ?_
      · intro n₁ n₂ heq
        have hre := Complex.ofReal_injective heq
        have : (n₁ : ℝ) = (n₂ : ℝ) := by linarith
        exact_mod_cast this
      · intro n
        change R₁ ^ m < ‖((R₁ ^ m + (n : ℝ) + 1 : ℝ) : ℂ)‖
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
    have hQ_const := eq_of_eval_eq_zero_of_irreducible_of_infinite hQ_irr hinf_ext hvan
    obtain ⟨-, -, z₁, hz₁, z₂, hz₂, h12⟩ := (Complex.isNonDegenerateContinuum_def A).mp hA
    have h1 : conj z₁ = c := hQ_const z₁ (conj z₁) <| by
      rw [Complex.eval_complexifyRealPoly, Complex.mem_realPolyZeroLocus.mp (hAP hz₁),
        Complex.ofReal_zero]
    have h2 : conj z₂ = c := hQ_const z₂ (conj z₂) <| by
      rw [Complex.eval_complexifyRealPoly, Complex.mem_realPolyZeroLocus.mp (hAP hz₂),
        Complex.ofReal_zero]
    exact h12 ((starRingEnd ℂ).injective (h1.trans h2.symm))
  · have hcomp := (tendsto_inv₀_cobounded' (α := ℂ)).eventually hne
    exact hcomp.mono fun ζ hζ ↦ sub_ne_zero.mp (by simpa using hζ)

/-- **Rationality for general planar real algebraic curves with finite Schwarz limit**: let
`f : ℂ → ℂ` be meromorphic on `ℂ`, let `P ∈ ℝ[x, y]` be an irreducible real polynomial whose
algebraic Schwarz function satisfies `HasFiniteSchwarzLimitAtInfty P`, and let
`A ⊆ Complex.realPolyZeroLocus P` be a non-degenerate continuum. If `f` maps the analytic points
of `A` into a planar real algebraic curve `Complex.realPolyZeroLocus P'` (`P' ≠ 0`), then `f` is a
complex rational function. -/
theorem thm_general_curve {f : ℂ → ℂ} (hf : Meromorphic f)
    {P : MvPolynomial (Fin 2) ℝ} (hP : Irreducible P)
    (hlim : HasFiniteSchwarzLimitAtInfty P)
    {A : Set ℂ} (hA : Complex.IsNonDegenerateContinuum A)
    (hAP : A ⊆ Complex.realPolyZeroLocus P)
    {P' : MvPolynomial (Fin 2) ℝ} (hP' : P' ≠ 0)
    (hfA : ∀ z ∈ A, AnalyticAt ℂ f z → f z ∈ Complex.realPolyZeroLocus P') :
    ValueDistribution.IsRationalFunction f := by
  by_cases hnc : IsNonConstantMeromorphic f
  · by_contra hnot_rat
    let f_nf : ℂ → ℂ := toMeromorphicNFOn f Set.univ
    have hf_nf : MeromorphicNFOn f_nf Set.univ := meromorphicNFOn_toMeromorphicNFOn f Set.univ
    have hf_nf_mero : Meromorphic f_nf := fun z ↦ (hf_nf (Set.mem_univ z)).meromorphicAt
    have hf_cod : f =ᶠ[codiscrete ℂ] f_nf := toMeromorphicNFOn_eqOn_codiscrete hf.meromorphicOn
    have hnot_rat_nf : ¬ ValueDistribution.IsRationalFunction f_nf := by
      intro hrat
      obtain ⟨r, hr⟩ := (ValueDistribution.isRationalFunction_def f_nf).mp hrat
      exact hnot_rat ((ValueDistribution.isRationalFunction_def f).mpr ⟨r, hf_cod.trans hr⟩)
    have hf_nf_ess : ¬ MeromorphicAt (fun w : ℂ ↦ f_nf w⁻¹) 0 :=
      (Complex.isRationalFunction_iff_meromorphicAt_inv_zero hf_nf).not.mp hnot_rat_nf
    have hf_nf_nc : IsNonConstantMeromorphic f_nf :=
      IsTranscendentalMeromorphic.isNonConstantMeromorphic
        ((isTranscendentalMeromorphic_iff f_nf).mpr ⟨hf_nf_mero, hnot_rat_nf⟩)
    have hf_nf_A : ∀ z ∈ A, AnalyticAt ℂ f_nf z → f_nf z ∈ Complex.realPolyZeroLocus P' :=
      toMeromorphicNFOn_maps_continuum hf hA hfA
    set Q : MvPolynomial (Fin 2) ℂ := Complex.complexifyRealPoly P
    have hQ_irr : Irreducible Q :=
      Complex.irreducible_complexifyRealPoly_of_infinite hP (hA.infinite.mono hAP)
    have hQ_deg : 0 < (Complex.toPolyInSecond Q).natDegree :=
      Complex.natDegree_toPolyInSecond_complexifyRealPoly_pos (not_mem_range_C_of_irreducible hP)
    obtain ⟨P₀, Q'₀, z₀, r, S₀, -, hP₀_dvd, hQ'₀_irr, -, -, -, hr_pos, -, -,
        hS₀_an, -, hS₀_Q₀, -, hQ'₀_deg, hS₀_rel⟩ :=
      Complex.davisPollak_local_relation hf_nf_mero
        ((isNonConstantMeromorphic_iff f_nf).mp hf_nf_nc).2 hP.ne_zero hP' hA hAP hf_nf_A
    have hS₀_Q : ∀ z ∈ Metric.ball z₀ r, MvPolynomial.eval ![z, S₀ z] Q = 0 := by
      obtain ⟨u, hu⟩ := hP₀_dvd
      intro z hz
      rw [show Q = Complex.complexifyRealPoly (P₀ * u) from by rw [← hu],
        Complex.complexifyRealPoly_mul, MvPolynomial.eval_mul, hS₀_Q₀ z hz, zero_mul]
    obtain ⟨γ, S_C, c, hγ, hS_C_an, hS_C_root, hS_C_lim⟩ :=
      (hasFiniteSchwarzLimitAtInfty_iff P).mp hlim
    have hS_C_rel : ∀ z ∈ (Complex.slitRange γ)ᶜ, AnalyticAt ℂ f_nf z →
        AnalyticAt ℂ f_nf (conj (S_C z)) →
        MvPolynomial.eval ![f_nf z, conj (f_nf (conj (S_C z)))] Q'₀ = 0 :=
      Complex.algebraic_relation_on_branch_of_local hQ_irr hQ_deg hf_nf_mero
        isOpen_ball ⟨z₀, mem_ball_self hr_pos⟩ hS₀_an hS₀_Q
        (fun z hz _ _ ↦ (hS₀_rel z hz).2) hγ.isOpen_compl_slitRange hS_C_an hS_C_root
    obtain ⟨m, R, H, hm_pos, hR_pos, hH_an, hH_root, hH_mero, -,
        ⟨U, hU_open, -, hU_unbdd, hU_sub, hU_eq⟩, hH_lim_fn⟩ :=
      Complex.exists_puiseux_exterior_of_algebraic_branch hQ_irr hQ_deg hγ hS_C_an hS_C_root
    have hH_lim : Tendsto H (cobounded ℂ) (𝓝 c) := hH_lim_fn c hS_C_lim
    have hH_ne_c : ∀ᶠ ζ in cobounded ℂ, H ζ ≠ c :=
      eventually_ne_of_puiseux_branch hA hAP hQ_irr hm_pos hR_pos hH_root hH_mero c
    have hconjH_tend : Tendsto (fun ζ : ℂ ↦ conj (H ζ)) (cobounded ℂ) (𝓝[≠] (conj c)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨Complex.continuous_conj.continuousAt.tendsto.comp hH_lim,
          hH_ne_c.mono fun _ hne ↦ (starRingEnd ℂ).injective.ne hne⟩
    have hev_an_conjH : ∀ᶠ ζ in cobounded ℂ, AnalyticAt ℂ f_nf (conj (H ζ)) :=
      hconjH_tend.eventually (hf_nf_mero (conj c)).eventually_analyticAt
    obtain ⟨R', -, hR'⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.mp
      hev_an_conjH
    set R₂ : ℝ := max R R'
    have hR₂_pos : 0 < R₂ := hR_pos.trans_le (le_max_left R R')
    have hf_an_conjH : ∀ ζ : ℂ, R₂ < ‖ζ‖ → AnalyticAt ℂ f_nf (conj (H ζ)) := fun ζ hζ ↦
      hR' (by
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        exact (le_max_right R R').trans_lt hζ)
    let F : ℂ → ℂ := fun ζ ↦ f_nf (ζ ^ m)
    let G : ℂ → ℂ := fun ζ ↦ conj (f_nf (conj (H ζ)))
    let W : Set ℂ := {ζ : ℂ | R₂ < ‖ζ‖} \ {ζ : ℂ | ¬ AnalyticAt ℂ f_nf (ζ ^ m)}
    have hE_count : {ζ : ℂ | ¬ AnalyticAt ℂ f_nf (ζ ^ m)}.Countable :=
      countable_pow_preimage_compl_analyticAt hf_nf_mero hm_pos
    have hW_open : IsOpen W := by
      have heq : W = {ζ : ℂ | R₂ < ‖ζ‖} ∩
          (fun ζ : ℂ ↦ ζ ^ m) ⁻¹' {z : ℂ | AnalyticAt ℂ f_nf z} := by
        ext ζ; simp [W]
      rw [heq]
      exact (isOpen_lt continuous_const continuous_norm).inter
        ((isOpen_analyticAt ℂ f_nf).preimage (continuous_pow m))
    have hW_conn : IsConnected W := isConnected_exterior_diff_countable hR₂_pos hE_count
    have hF_an_W : AnalyticOnNhd ℂ F W := fun ζ hζ ↦
      (not_not.mp hζ.2).comp (f := fun u : ℂ ↦ u ^ m) (analyticAt_id.fun_pow m)
    have hG_an_W : AnalyticOnNhd ℂ G W := fun ζ hζ ↦
      (TauCeti.analyticAt_conj_conj_iff.mpr (hf_an_conjH ζ hζ.1)).comp
        (hH_an ζ ((le_max_left R R').trans_lt hζ.1))
    have hΨ_an : AnalyticOnNhd ℂ (fun ζ ↦ MvPolynomial.eval ![F ζ, G ζ] Q'₀) W :=
      analyticOnNhd_eval_mvPoly hF_an_W hG_an_W Q'₀
    have hUW_ne : (U ∩ W).Nonempty := by
      have hex_ζ₁ : ∃ ζ₁ ∈ U, R₂ < ‖ζ₁‖ := by
        by_contra hbdd
        push Not at hbdd
        apply hU_unbdd
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
        exact ⟨R₂, fun ζ hζ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hbdd ζ hζ⟩
      obtain ⟨ζ₁, hζ₁U, hζ₁R₂⟩ := hex_ζ₁
      obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp
        (hU_open.inter (isOpen_lt continuous_const continuous_norm)) ζ₁ ⟨hζ₁U, hζ₁R₂⟩
      have hdiff_ne : (Metric.ball ζ₁ ε \ {ζ : ℂ | ¬ AnalyticAt ℂ f_nf (ζ ^ m)}).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
        exact uncountable_ball ζ₁ hε_pos (hE_count.mono hempty)
      obtain ⟨ζ₀, hζ₀_ball, hζ₀_notE⟩ := hdiff_ne
      exact ⟨ζ₀, (hball_sub hζ₀_ball).1, (hball_sub hζ₀_ball).2, hζ₀_notE⟩
    obtain ⟨ζ₀, hζ₀U, hζ₀W⟩ := hUW_ne
    have hΨ_ev0 : ∀ᶠ ζ in 𝓝 ζ₀, MvPolynomial.eval ![F ζ, G ζ] Q'₀ = 0 := by
      filter_upwards [(hU_open.inter hW_open).mem_nhds ⟨hζ₀U, hζ₀W⟩] with ζ ⟨hζU, hζW⟩
      have hzm_compl : ζ ^ m ∈ (Complex.slitRange γ)ᶜ := (hU_sub hζU).2
      have hHeq : H ζ = S_C (ζ ^ m) := hU_eq ζ hζU
      have han_cS : AnalyticAt ℂ f_nf (conj (S_C (ζ ^ m))) := by
        rw [← hHeq]; exact hf_an_conjH ζ hζW.1
      have hrel := hS_C_rel (ζ ^ m) hzm_compl (not_not.mp hζW.2) han_cS
      simpa only [F, G, hHeq] using hrel
    have hrel_W : ∀ ζ : ℂ, R₂ < ‖ζ‖ → AnalyticAt ℂ f_nf (ζ ^ m) →
        MvPolynomial.eval ![f_nf (ζ ^ m), conj (f_nf (conj (H ζ)))] Q'₀ = 0 := fun ζ hζR₂ hζan ↦
      hΨ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hW_conn.isPreconnected hζ₀W hΨ_ev0
        ⟨hζR₂, not_not.mpr hζan⟩
    have hF_nf : MeromorphicNFOn F Set.univ := Complex.meromorphicNFOn_comp_pow hf_nf m
    have hF_ess : ¬ MeromorphicAt (fun w : ℂ ↦ F w⁻¹) 0 :=
      Complex.not_meromorphicAt_inv_zero_comp_pow hm_pos hf_nf_ess
    have hpic_fin : (Complex.picardExceptional F).Finite :=
      Set.finite_of_encard_le_coe (Complex.encard_picardExceptional_le_two_of_meromorphicNF
        hF_nf hF_ess)
    by_cases hord : 0 ≤ meromorphicOrderAt f_nf (conj c)
    · exact thm_general_curve_case_analytic_at_conj_c hf_nf hf_nf_mero hf_nf_nc hQ'₀_irr
        hm_pos hR₂_pos (hH_an.mono fun ζ hζ ↦ (le_max_left R R').trans_lt hζ)
        hH_lim hH_ne_c hf_an_conjH hrel_W hpic_fin hord
    · exact thm_general_curve_case_pole_at_conj_c hf_nf hQ'₀_deg hm_pos hconjH_tend
        hrel_W hpic_fin (not_le.mp hord)
  · exact isRationalFunction_of_not_isNonConstantMeromorphic hf hnc

/-! ### Section 4: Intended-Domain Non-Vacuity Witness -/

private lemma irreducible_unitCirclePoly : Irreducible Complex.unitCirclePoly := by
  have hQ_irr : Irreducible (Complex.complexifyRealPoly Complex.unitCirclePoly) := by
    rw [Complex.complexifyRealPoly_unitCirclePoly]
    rw [← MulEquiv.irreducible_iff Complex.toPolyInSecond.toMulEquiv]
    change Irreducible (Complex.toPolyInSecond (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - 1))
    have hmap : Complex.toPolyInSecond (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - 1) =
        Polynomial.C Polynomial.X * Polynomial.X - Polynomial.C 1 := by
      simp
    rw [hmap]
    set F : Polynomial (Polynomial ℂ) := Polynomial.C Polynomial.X * Polynomial.X - Polynomial.C 1
    have hF_deg : F.natDegree = 1 := by
      have h1 : (Polynomial.C Polynomial.X * Polynomial.X : Polynomial (Polynomial ℂ)).natDegree =
          1 := by
        rw [Polynomial.natDegree_C_mul Polynomial.X_ne_zero, Polynomial.natDegree_X]
      have h2 : (Polynomial.C (1 : Polynomial ℂ) : Polynomial (Polynomial ℂ)).natDegree = 0 :=
        Polynomial.natDegree_C 1
      have hlt : (Polynomial.C (1 : Polynomial ℂ) : Polynomial (Polynomial ℂ)).natDegree <
          (Polynomial.C Polynomial.X * Polynomial.X : Polynomial (Polynomial ℂ)).natDegree := by
        omega
      rw [show F = Polynomial.C Polynomial.X * Polynomial.X - Polynomial.C 1 from rfl,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, h1]
    have hF_ne : F ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hF_deg; omega
    refine ⟨?_, ?_⟩
    · intro hunit
      obtain ⟨G, hG⟩ := isUnit_iff_exists_inv.mp hunit
      have hG_ne : G ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hG, h0, mul_zero])
      have hsum := Polynomial.natDegree_mul hF_ne hG_ne
      rw [hG, Polynomial.natDegree_one, hF_deg] at hsum
      omega
    · intro A B hAB
      have hA_ne : A ≠ 0 := fun h0 ↦ hF_ne (by rw [hAB, h0, zero_mul])
      have hB_ne : B ≠ 0 := fun h0 ↦ hF_ne (by rw [hAB, h0, mul_zero])
      have hsum : A.natDegree + B.natDegree = 1 := by
        rw [← Polynomial.natDegree_mul hA_ne hB_ne, ← hAB, hF_deg]
      have hc0 : (A * B).coeff 0 = -1 := by
        rw [← hAB]
        simp [F]
      rw [Polynomial.mul_coeff_zero] at hc0
      by_cases hA0 : A.natDegree = 0
      · left
        have hAeq : A = Polynomial.C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hA0
        have ha_unit : IsUnit (A.coeff 0) :=
          isUnit_iff_exists_inv.mpr ⟨-B.coeff 0, by rw [mul_neg, hc0, neg_neg]⟩
        rw [hAeq]
        exact ha_unit.map Polynomial.C
      · right
        have hB0 : B.natDegree = 0 := by omega
        have hBeq : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hB0
        have hb_unit : IsUnit (B.coeff 0) :=
          isUnit_iff_exists_inv.mpr ⟨-A.coeff 0, by rw [mul_neg, mul_comm, hc0, neg_neg]⟩
        rw [hBeq]
        exact hb_unit.map Polynomial.C
  have hunit_back : ∀ R : MvPolynomial (Fin 2) ℝ,
      IsUnit (Complex.complexifyRealPoly R) → IsUnit R := by
    intro R hRu
    obtain ⟨c, hcu, hceq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hRu
    have hcre : (c.re : ℂ) = c := by
      have h0 := Complex.eval_complexifyRealPoly R 0
      rw [hceq, MvPolynomial.eval_C] at h0
      rw [h0]
      simp
    have hReq : R = MvPolynomial.C c.re := Complex.complexifyRealPoly_injective <| by
      rw [hceq, Complex.complexifyRealPoly_C, hcre]
    rw [hReq]
    exact (IsUnit.mk0 c.re fun h0 ↦ hcu.ne_zero (by rw [← hcre, h0, Complex.ofReal_zero])).map
      MvPolynomial.C
  refine ⟨fun hu ↦ hQ_irr.not_isUnit (hu.map Complex.complexifyRealPolyHom), fun A B hAB ↦ ?_⟩
  have hQAB : Complex.complexifyRealPoly Complex.unitCirclePoly =
      Complex.complexifyRealPoly A * Complex.complexifyRealPoly B := by
    rw [hAB, Complex.complexifyRealPoly_mul]
  exact (hQ_irr.isUnit_or_isUnit hQAB).imp (hunit_back A) (hunit_back B)

private lemma hasFiniteSchwarzLimitAtInfty_unitCirclePoly :
    HasFiniteSchwarzLimitAtInfty Complex.unitCirclePoly := by
  rw [hasFiniteSchwarzLimitAtInfty_iff]
  let γ : ℝ → ℂ := fun t ↦ (t : ℂ)
  have hγ : Complex.IsSlit γ := by
    rw [Complex.isSlit_def]
    refine ⟨Complex.continuous_ofReal.continuousOn,
      fun _ _ _ _ h ↦ Complex.ofReal_injective h, ?_⟩
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [Filter.eventually_ge_atTop (max B 0)] with t ht
    have ht0 : 0 ≤ t := (le_max_right B 0).trans ht
    simpa [γ, Complex.norm_real, Real.norm_of_nonneg ht0] using (le_max_left B 0).trans ht
  have hne0 : ∀ z ∈ (Complex.slitRange γ)ᶜ, z ≠ 0 := by
    intro z hz h0
    subst h0
    exact hz (Complex.mem_slitRange.mpr ⟨0, le_rfl, by simp [γ]⟩)
  exact ⟨γ, fun z ↦ z⁻¹, 0, hγ,
    fun z hz ↦ analyticAt_id.inv (hne0 z hz),
    fun z hz ↦ (Complex.eval_unitCirclePoly_schwarz (hne0 z hz)).1,
    tendsto_inv₀_cobounded.mono_left inf_le_left⟩

private lemma isNonDegenerateContinuum_unitCircle :
    Complex.IsNonDegenerateContinuum {z : ℂ | ‖z‖ = 1} := by
  rw [Complex.isNonDegenerateContinuum_def]
  have hsphere : {z : ℂ | ‖z‖ = 1} = Metric.sphere (0 : ℂ) 1 := by
    ext z; simp
  have hcomp : IsCompact {z : ℂ | ‖z‖ = 1} := by
    rw [hsphere]; exact isCompact_sphere 0 1
  have hconn : IsConnected {z : ℂ | ‖z‖ = 1} := by
    let φ : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
    have hcont : Continuous φ :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    have himg : φ '' Set.univ = {z : ℂ | ‖z‖ = 1} := by
      ext z
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, rfl⟩
        exact Complex.norm_exp_ofReal_mul_I t
      · intro hz
        refine ⟨Complex.arg z, ?_⟩
        have h := Complex.norm_mul_exp_arg_mul_I z
        simpa [φ, hz] using h
    rw [← himg]
    exact isConnected_univ.image φ hcont.continuousOn
  exact ⟨hcomp, hconn, ⟨1, by simp, -1, by simp, by norm_num⟩⟩

/-- Intended-domain non-vacuity witness for `thm_general_curve`: `f(z) = z ^ 2` is a non-constant
meromorphic function mapping the unit circle `{z : ℂ | ‖z‖ = 1}` (the irreducible real algebraic
curve `Complex.unitCirclePoly`, which satisfies `HasFiniteSchwarzLimitAtInfty`) into itself, and
`thm_general_curve` concludes `ValueDistribution.IsRationalFunction (fun z : ℂ ↦ z ^ 2)`. -/
theorem thm_general_curve_nonvacuous_unitCircle :
    IsNonConstantMeromorphic (fun z : ℂ ↦ z ^ 2) ∧
    Irreducible Complex.unitCirclePoly ∧
    HasFiniteSchwarzLimitAtInfty Complex.unitCirclePoly ∧
    Complex.IsNonDegenerateContinuum {z : ℂ | ‖z‖ = 1} ∧
    {z : ℂ | ‖z‖ = 1} ⊆ Complex.realPolyZeroLocus Complex.unitCirclePoly ∧
    (∀ z ∈ {z : ℂ | ‖z‖ = 1}, AnalyticAt ℂ (fun w : ℂ ↦ w ^ 2) z →
      z ^ 2 ∈ Complex.realPolyZeroLocus Complex.unitCirclePoly) ∧
    ValueDistribution.IsRationalFunction (fun z : ℂ ↦ z ^ 2) := by
  have hf_an : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ w ^ 2) z := fun z ↦ analyticAt_id.pow 2
  have hf_mero : Meromorphic (fun z : ℂ ↦ z ^ 2) := fun z ↦ (hf_an z).meromorphicAt
  have hf_nc : IsNonConstantMeromorphic (fun z : ℂ ↦ z ^ 2) :=
    (isNonConstantMeromorphic_iff _).mpr ⟨hf_mero, 0, 1, hf_an 0, hf_an 1, by norm_num⟩
  have hP_irr : Irreducible Complex.unitCirclePoly := irreducible_unitCirclePoly
  have hlim : HasFiniteSchwarzLimitAtInfty Complex.unitCirclePoly :=
    hasFiniteSchwarzLimitAtInfty_unitCirclePoly
  have hA : Complex.IsNonDegenerateContinuum {z : ℂ | ‖z‖ = 1} :=
    isNonDegenerateContinuum_unitCircle
  have hAP : {z : ℂ | ‖z‖ = 1} ⊆ Complex.realPolyZeroLocus Complex.unitCirclePoly :=
    fun z hz ↦ Complex.mem_realPolyZeroLocus_unitCirclePoly.mpr hz
  have hfA : ∀ z ∈ {z : ℂ | ‖z‖ = 1}, AnalyticAt ℂ (fun w : ℂ ↦ w ^ 2) z →
      z ^ 2 ∈ Complex.realPolyZeroLocus Complex.unitCirclePoly := fun z hz _ ↦ by
    rw [Complex.mem_realPolyZeroLocus_unitCirclePoly, norm_pow, hz, one_pow]
  have hrat : ValueDistribution.IsRationalFunction (fun z : ℂ ↦ z ^ 2) :=
    thm_general_curve hf_mero hP_irr hlim hA hAP hP_irr.ne_zero hfA
  exact ⟨hf_nc, hP_irr, hlim, hA, hAP, hfA, hrat⟩

end Papers.arxiv_2204_06753
