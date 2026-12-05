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

public import Papers.arxiv_2204_06753.Defs
public import PaperLib.Analysis.Complex.AlgebraicSchwarzFunction.DavisPollak

import PaperLib.Analysis.Complex.AlgebraicSchwarzFunction.Monodromy
import PaperLib.Analysis.Complex.PolynomialRootBounds
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Topology.DiscreteSubset
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.LocalDegree
import TauCeti.Analysis.Complex.RiemannSurface.SphereMap
import TauCeti.Analysis.Meromorphic.Conj

/-!
# Transcendental Meromorphic Functions in Class `W` for `arXiv:2204.06753`

Formalization of the uniform finite-fiber bounds, the Beardon–Ng counting and linearity argument,
Theorem 1.6, and the unit-circle corollary (line 179) from Tuen-Wai Ng and Xiao Yao,
*Rationality of meromorphic functions between real algebraic sets in the plane*
(`arXiv:2204.06753`, Proc. Amer. Math. Soc., DOI `10.1090/proc/16109`).

## Main declarations

* `Papers.arxiv_2204_06753.exists_fiber_bound_of_isEllipticFunction`: uniform finite-fiber bound
  modulo the period lattice for any non-constant elliptic function.
* `Papers.arxiv_2204_06753.exists_fiber_bound_of_isRationalOfExp`: uniform finite-fiber bound
  modulo the period subgroup `ℤ · (2πi / α)` for any non-constant rational function of
  `exp (α * z)`.
* `Papers.arxiv_2204_06753.linear_schwarz_of_periodic_finite_fiber`: unified Beardon–Ng counting
  and linearity theorem showing that any irreducible planar real algebraic curve containing a
  non-degenerate continuum mapped into another real algebraic curve by a periodic finite-fiber
  meromorphic function forces the continuum to be a straight line segment.
* `Papers.arxiv_2204_06753.thm_class_W`: Theorem 1.6, showing that if a
  transcendental meromorphic function in Weierstrass's class `W` maps a non-degenerate continuum on
  an irreducible real planar algebraic curve into a real planar algebraic curve, then the continuum
  is a straight line segment.
* `Papers.arxiv_2204_06753.not_mapsTo_realAlgebraicCurve_of_classW_unitCircle`: unit-circle
  corollary (line 179), showing that no transcendental function in class `W` maps the unit circle
  into a real planar algebraic curve.
* `Papers.arxiv_2204_06753.classW_nonvacuity_exp`: intended-domain non-vacuity check instantiating
  `thm_class_W` on `Complex.exp` along `segment ℝ 0 1`.

## Source correspondence

Corresponds to the compiled Section 1 statement and Section 2 proof of Theorem 1.6 in
`arxiv_version.tex` (`arXiv:2204.06753`):

* Theorem 1.6 (`\label{T3}`, lines 175–177; proof lines 282–324):
  `exists_fiber_bound_of_isEllipticFunction`, `exists_fiber_bound_of_isRationalOfExp`,
  `linear_schwarz_of_periodic_finite_fiber`, `thm_class_W`.
* Unit-circle corollary (line 179): `not_mapsTo_realAlgebraicCurve_of_classW_unitCircle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_06753

open Bornology Complex Filter Metric MvPolynomial Polynomial Set Topology
open scoped ComplexConjugate Manifold

/-! ### Section 1: Normal-Form, Periodicity, and Counting Utilities -/

private lemma toMeromorphicNFOn_eventuallyEq_of_analyticAt {f : ℂ → ℂ} (hf : Meromorphic f)
    {z : ℂ} (hz : AnalyticAt ℂ f z) : toMeromorphicNFOn f Set.univ =ᶠ[𝓝 z] f :=
  (meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ z)
    |>.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hz.meromorphicNFAt).mp
      (hf.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z))

private lemma toMeromorphicNFOn_eq_of_analyticAt {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    (hz : AnalyticAt ℂ f z) : toMeromorphicNFOn f Set.univ z = f z :=
  (toMeromorphicNFOn_eventuallyEq_of_analyticAt hf hz).eq_of_nhds

private lemma analyticAt_toMeromorphicNFOn_of_analyticAt {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    (hz : AnalyticAt ℂ f z) : AnalyticAt ℂ (toMeromorphicNFOn f Set.univ) z :=
  hz.congr (toMeromorphicNFOn_eventuallyEq_of_analyticAt hf hz).symm

private lemma isNonConstantMeromorphic_toMeromorphicNFOn {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) :
    IsNonConstantMeromorphic (toMeromorphicNFOn f Set.univ) := by
  rw [isNonConstantMeromorphic_iff] at hf ⊢
  obtain ⟨hf_mero, w₁, w₂, hw₁, hw₂, hne⟩ := hf
  refine ⟨fun z ↦ (meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ z)).meromorphicAt,
    w₁, w₂, analyticAt_toMeromorphicNFOn_of_analyticAt hf_mero hw₁,
    analyticAt_toMeromorphicNFOn_of_analyticAt hf_mero hw₂, ?_⟩
  rw [toMeromorphicNFOn_eq_of_analyticAt hf_mero hw₁,
    toMeromorphicNFOn_eq_of_analyticAt hf_mero hw₂]
  exact hne

private lemma periodic_toMeromorphicNFOn_of_codiscrete {f : ℂ → ℂ} (hf : Meromorphic f) {ω : ℂ}
    (hper : (fun z : ℂ ↦ f (z + ω)) =ᶠ[codiscrete ℂ] f) :
    ∀ z : ℂ, toMeromorphicNFOn f Set.univ (z + ω) = toMeromorphicNFOn f Set.univ z := by
  set f_nf := toMeromorphicNFOn f Set.univ
  have hnf : MeromorphicNFOn f_nf Set.univ := meromorphicNFOn_toMeromorphicNFOn f Set.univ
  intro z
  have hnf_shift : MeromorphicNFAt (f_nf ∘ (fun w : ℂ ↦ w + ω)) z :=
    MeromorphicNFAt.comp_analyticAt (f := f_nf) (g := fun w : ℂ ↦ w + ω)
      (hnf (Set.mem_univ (z + ω))) (analyticAt_id.add analyticAt_const)
  have hev_nhdsNE : (f_nf ∘ fun w : ℂ ↦ w + ω) =ᶠ[𝓝[≠] z] f_nf := by
    have htend : Tendsto (fun w : ℂ ↦ w + ω) (𝓝[≠] z) (𝓝[≠] (z + ω)) :=
      (continuous_id.add continuous_const).continuousWithinAt.tendsto_nhdsWithin fun _ hw h ↦
        hw (add_right_cancel h)
    have h1 : (f_nf ∘ fun w : ℂ ↦ w + ω) =ᶠ[𝓝[≠] z] fun w : ℂ ↦ f (w + ω) :=
      htend.eventually (hf.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ (z + ω)))
    have h2 : (fun w : ℂ ↦ f (w + ω)) =ᶠ[𝓝[≠] z] f :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hper z
    have h3 : f =ᶠ[𝓝[≠] z] f_nf :=
      (hf.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)).symm
    exact (h1.trans h2).trans h3
  exact ((hnf_shift.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hnf (Set.mem_univ z))).mp
    hev_nhdsNE).eq_of_nhds

private lemma toMeromorphicNFOn_eq_of_codiscrete {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hfg : f =ᶠ[codiscrete ℂ] g) :
    toMeromorphicNFOn f Set.univ = toMeromorphicNFOn g Set.univ := by
  ext z
  have hnf_f := meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ z)
  have hnf_g := meromorphicNFOn_toMeromorphicNFOn g Set.univ (Set.mem_univ z)
  have hev : toMeromorphicNFOn f Set.univ =ᶠ[𝓝[≠] z] toMeromorphicNFOn g Set.univ :=
    ((hf.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)).trans
      (mem_codiscrete_iff_forall_mem_nhdsNE.mp hfg z)).trans
      (hg.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)).symm
  exact ((hnf_f.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hnf_g).mp hev).eq_of_nhds

private lemma periodic_int_of_periodic {f : ℂ → ℂ} {ω : ℂ} (hper : ∀ z : ℂ, f (z + ω) = f z)
    (k : ℤ) (z : ℂ) : f (z + (k : ℂ) * ω) = f z := by
  induction k generalizing z with
  | zero => simp
  | succ n ih =>
    have hadd : z + ((↑n + 1 : ℤ) : ℂ) * ω = (z + ((n : ℤ) : ℂ) * ω) + ω := by push_cast; ring
    rw [hadd, hper, ih]
  | pred n ih =>
    have hadd : z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * ω + ω = z + ((-(n : ℤ) : ℤ) : ℂ) * ω := by
      push_cast; ring
    have h1 := hper (z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * ω)
    rw [hadd, ih] at h1
    exact h1.symm

private lemma countable_not_accPt_in_C (E : Set ℂ) :
    {z ∈ E | ¬ AccPt z (Filter.principal E)}.Countable := by
  set D : Set ℂ := {z ∈ E | ¬ AccPt z (Filter.principal E)}
  have hdisc : IsDiscrete D := by
    rw [isDiscrete_iff_nhdsNE]
    intro z hz
    have hnot : ¬ AccPt z (Filter.principal E) := hz.2
    rw [accPt_iff_nhds] at hnot; push Not at hnot
    obtain ⟨V, hV, hempty⟩ := hnot
    rw [Filter.inf_principal_eq_bot, mem_nhdsWithin]
    exact ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.mpr hV,
      fun w ⟨hwV, hw_ne⟩ hwD ↦ hw_ne (hempty w ⟨interior_subset hwV, hwD.1⟩)⟩
  exact (HereditarilyLindelofSpace.isLindelof D).countable_of_isDiscrete hdisc

private lemma exists_accPt_of_uncountable {E : Set ℂ} (hE : ¬ E.Countable) :
    ∃ z ∈ E, AccPt z (Filter.principal E) := by
  by_contra hall; push Not at hall
  have hsub : E ⊆ {z ∈ E | ¬ AccPt z (Filter.principal E)} := fun z hz ↦ ⟨hz, hall z hz⟩
  exact hE ((countable_not_accPt_in_C E).mono hsub)

private lemma uncountable_halfPlane_diff_countable {ω : ℂ} (hω : ω ≠ 0) (M : ℝ)
    {E : Set ℂ} (hE : E.Countable) :
    ¬ ({z : ℂ | (z / ω).im < M} \ E).Countable := by
  intro hcount
  have hH_count : {z : ℂ | (z / ω).im < M}.Countable :=
    (hcount.union hE).mono fun z hz ↦ by
      by_cases h : z ∈ E <;> [exact Or.inr h; exact Or.inl ⟨hz, h⟩]
  let φ : ℝ → ℂ := fun t ↦ ((t : ℂ) + ((M - 1 : ℝ) : ℂ) * Complex.I) * ω
  have hφ_inj : Function.Injective φ := fun t₁ t₂ ht ↦
    Complex.ofReal_injective (add_right_cancel (mul_right_cancel₀ hω ht))
  have hφ_mem : ∀ t : ℝ, φ t ∈ {z : ℂ | (z / ω).im < M} := fun t ↦ by
    change (φ t / ω).im < M
    rw [show φ t / ω = (t : ℂ) + ((M - 1 : ℝ) : ℂ) * Complex.I from mul_div_cancel_right₀ _ hω]
    simp
  exact Cardinal.not_countable_real ((hH_count.preimage hφ_inj).mono fun t _ ↦ hφ_mem t)

private lemma convex_halfPlane {ω : ℂ} (M : ℝ) : Convex ℝ {z : ℂ | (z / ω).im < M} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  change (((a : ℝ) • z₁ + (b : ℝ) • z₂) / ω).im < M
  rw [show (((a : ℝ) • z₁ + (b : ℝ) • z₂) / ω).im = a * (z₁ / ω).im + b * (z₂ / ω).im by
    simp [Complex.real_smul, add_div, mul_div_assoc]]
  have hz₁' : (z₁ / ω).im < M := hz₁; have hz₂' : (z₂ / ω).im < M := hz₂
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [show b = 1 by linarith]; linarith
  · linarith [mul_lt_mul_of_pos_left hz₁' ha_pos, mul_le_mul_of_nonneg_left hz₂'.le hb,
      show a * M + b * M = M by rw [← add_mul, hab, one_mul]]

private lemma isConnected_halfPlane_diff_countable {ω : ℂ} (hω : ω ≠ 0) (M : ℝ)
    {E : Set ℂ} (hE : E.Countable) : IsConnected ({z : ℂ | (z / ω).im < M} \ E) := by
  set H : Set ℂ := {z : ℂ | (z / ω).im < M}
  have hH_conv : Convex ℝ H := convex_halfPlane M
  have hH_open : IsOpen H :=
    isOpen_lt (Complex.continuous_im.comp (continuous_id.div_const ω)) continuous_const
  have hne : (H \ E).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact uncountable_halfPlane_diff_countable hω M hE (hempty ▸ Set.countable_empty)
  obtain ⟨a, ha⟩ := hne
  refine IsPathConnected.isConnected ⟨a, ha, fun b hb ↦ ?_⟩
  rcases eq_or_ne a b with rfl | hab
  · exact JoinedIn.refl ha
  let c : ℂ := (2 : ℝ)⁻¹ • (a + b)
  let x : ℂ := (2 : ℝ)⁻¹ • (b - a)
  have hIa : c - x = a := by simp only [c, x]; module
  have hIb : c + x = b := by simp only [c, x]; module
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
  obtain ⟨y, hy⟩ : ∃ y : ℂ, LinearIndependent ℝ ![x, y] :=
    exists_linearIndependent_pair_of_one_lt_rank hrank (by simpa [x] using sub_ne_zero.mpr hab.symm)
  have hcH : c ∈ H := by
    simpa [c, smul_add] using hH_conv ha.1 hb.1 (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
  have hopen_t : IsOpen {t : ℝ | c + t • y ∈ H} :=
    hH_open.preimage (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨δ, hδ, hball_t⟩ := Metric.isOpen_iff.mp hopen_t 0 (by simp [hcH])
  have hA : Set.Countable {t : ℝ | (segment ℝ (c + x) (c + t • y) ∩ E).Nonempty} := by
    refine Set.countable_ofPred_nonempty_of_disjoint ?_ (fun _ ↦ Set.inter_subset_right) hE
    intro t t' htt'
    change Disjoint (segment ℝ (c + x) (c + t • y) ∩ E) (segment ℝ (c + x) (c + t' • y) ∩ E)
    rw [Set.disjoint_iff_inter_eq_empty]
    have hN : {c + x} ∩ E = ∅ := by simpa only [Set.singleton_inter_eq_empty, hIb] using hb.2
    rw [Set.inter_assoc, Set.inter_comm E, Set.inter_assoc, Set.inter_self, ← Set.inter_assoc,
      ← Set.subset_empty_iff, ← hN]
    exact Set.inter_subset_inter_left _
      (Eq.subset (segment_inter_eq_endpoint_of_linearIndependent_of_ne hy htt'.symm c))
  have hB : Set.Countable {t : ℝ | (segment ℝ (c - x) (c + t • y) ∩ E).Nonempty} := by
    refine Set.countable_ofPred_nonempty_of_disjoint ?_ (fun _ ↦ Set.inter_subset_right) hE
    intro t t' htt'
    change Disjoint (segment ℝ (c - x) (c + t • y) ∩ E) (segment ℝ (c - x) (c + t' • y) ∩ E)
    rw [Set.disjoint_iff_inter_eq_empty]
    have hN : {c - x} ∩ E = ∅ := by simpa only [Set.singleton_inter_eq_empty, hIa] using ha.2
    rw [Set.inter_assoc, Set.inter_comm E, Set.inter_assoc, Set.inter_self, ← Set.inter_assoc,
      ← Set.subset_empty_iff, ← hN]
    refine Set.inter_subset_inter_left _ (Eq.subset ?_)
    rw [sub_eq_add_neg _ x]
    have hy' : LinearIndependent ℝ ![-x, y] := by
      convert hy.units_smul ![-1, 1]
      simp [← List.ofFn_inj]
    exact segment_inter_eq_endpoint_of_linearIndependent_of_ne hy' htt'.symm c
  have hex_t : (Metric.ball (0 : ℝ) δ \
      ({t : ℝ | (segment ℝ (c + x) (c + t • y) ∩ E).Nonempty} ∪
       {t : ℝ | (segment ℝ (c - x) (c + t • y) ∩ E).Nonempty})).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hIcc_sub : Set.Icc (0 : ℝ) (δ / 2) ⊆ Metric.ball (0 : ℝ) δ := fun t ⟨ht0, ht1⟩ ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht0]; linarith
    exact not_le_of_gt (half_pos hδ)
      (Cardinal.Real.Icc_countable_iff.mp (((hA.union hB).mono hempty).mono hIcc_sub))
  obtain ⟨t, ht_ball, ht_not⟩ := hex_t
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Set.not_nonempty_iff_eq_empty] at ht_not
  set z : ℂ := c + t • y
  have hzH : z ∈ H := hball_t ht_ball
  have hJA : JoinedIn (H \ E) a z := by
    refine JoinedIn.of_segment_subset fun u hu ↦ ⟨hH_conv.segment_subset ha.1 hzH hu, fun huE ↦ ?_⟩
    have hmem : u ∈ segment ℝ (c - x) z ∩ E := ⟨hIa.symm ▸ hu, huE⟩
    rw [ht_not.2] at hmem; exact hmem
  have hJB : JoinedIn (H \ E) b z := by
    refine JoinedIn.of_segment_subset fun u hu ↦ ⟨hH_conv.segment_subset hb.1 hzH hu, fun huE ↦ ?_⟩
    have hmem : u ∈ segment ℝ (c + x) z ∩ E := ⟨hIb.symm ▸ hu, huE⟩
    rw [ht_not.1] at hmem; exact hmem
  exact hJA.trans hJB.symm

private lemma meromorphicOrderAt_evalRatFunc_exp_neg_of_denom_zero {R : RatFunc ℂ} {α u : ℂ}
    (hα : α ≠ 0) (hden0 : R.denom.eval (Complex.exp (α * u)) = 0) :
    meromorphicOrderAt
      (fun z : ℂ ↦ ValueDistribution.evalRatFunc R (Complex.exp (α * z))) u < 0 := by
  have hnum_ne : R.num.eval (Complex.exp (α * u)) ≠ 0 := by
    intro hnum0
    obtain ⟨A, B, hAB⟩ := RatFunc.isCoprime_num_denom R
    have hev := congrArg (Polynomial.eval (Complex.exp (α * u))) hAB
    simp [hnum0, hden0] at hev
  have hfun : (fun z : ℂ ↦ ValueDistribution.evalRatFunc R (Complex.exp (α * z))) =
      (fun z ↦ R.num.eval (Complex.exp (α * z))) /
        (fun z ↦ R.denom.eval (Complex.exp (α * z))) := by
    ext z; exact ValueDistribution.evalRatFunc_def R (Complex.exp (α * z))
  rw [hfun]
  have hexp : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (α * z)) u :=
    (analyticAt_const.mul analyticAt_id).cexp
  have hnum_an : AnalyticAt ℂ (fun z : ℂ ↦ R.num.eval (Complex.exp (α * z))) u :=
    (AnalyticOnNhd.eval_polynomial R.num _ (Set.mem_univ _)).comp hexp
  have hden_an : AnalyticAt ℂ (fun z : ℂ ↦ R.denom.eval (Complex.exp (α * z))) u :=
    (AnalyticOnNhd.eval_polynomial R.denom _ (Set.mem_univ _)).comp hexp
  rw [meromorphicOrderAt_div hnum_an.meromorphicAt hden_an.meromorphicAt,
    hnum_an.meromorphicOrderAt_eq, hden_an.meromorphicOrderAt_eq,
    hnum_an.analyticOrderAt_eq_zero.mpr hnum_ne]
  have hden_ord_ne : analyticOrderAt (fun z : ℂ ↦ R.denom.eval (Complex.exp (α * z))) u ≠ 0 :=
    mt hden_an.analyticOrderAt_eq_zero.mp (not_not.mpr hden0)
  have hden_ord_ne_top :
      analyticOrderAt (fun z : ℂ ↦ R.denom.eval (Complex.exp (α * z))) u ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hev
    have han_all : AnalyticOnNhd ℂ (fun z : ℂ ↦ R.denom.eval (Complex.exp (α * z))) Set.univ :=
      fun z _ ↦ (AnalyticOnNhd.eval_polynomial R.denom _ (Set.mem_univ _)).comp
        ((analyticAt_const.mul analyticAt_id).cexp)
    have hall0 : ∀ z : ℂ, R.denom.eval (Complex.exp (α * z)) = 0 := fun z ↦
      han_all.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ u) hev (Set.mem_univ z)
    have hinf_roots : {v : ℂ | R.denom.eval v = 0}.Infinite :=
      (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono fun v hv ↦ by
        have heq := hall0 (Complex.log v / α)
        rwa [mul_div_cancel₀ _ hα, Complex.exp_log hv.2] at heq
    exact hinf_roots ((R.denom.roots.toFinset.finite_toSet).subset fun v hv ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (RatFunc.denom_ne_zero R)]
      exact hv)
  cases hord : analyticOrderAt (fun z : ℂ ↦ R.denom.eval (Complex.exp (α * z))) u with
  | top => exact absurd hord hden_ord_ne_top
  | coe k =>
    rw [hord] at hden_ord_ne
    have hk : 0 < k := Nat.pos_of_ne_zero (by simpa using hden_ord_ne)
    simp only [ENat.map_natCast]
    have hsub : ((0 : ℤ) : WithTop ℤ) - ((k : ℤ) : WithTop ℤ) =
        ((0 - (k : ℤ) : ℤ) : WithTop ℤ) := rfl
    change ((0 : ℤ) : WithTop ℤ) - ((k : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ)
    rw [hsub, WithTop.coe_lt_coe]
    omega

/-! ### Section 2: Uniform Finite-Fiber Bounds -/

private lemma exists_shift_mem_fundamentalParallelogram (L : PeriodPair) (z : ℂ) :
    ∃ z' ∈ (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * L.ω₁ + (p.2 : ℂ) * L.ω₂) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1), z - z' ∈ L.lattice := by
  let a : ℝ := L.basis.repr z 0
  let b : ℝ := L.basis.repr z 1
  have hz_eq : z = (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂ := by
    have hsum := L.basis.sum_repr z
    rw [Fin.sum_univ_two, L.basis_zero, L.basis_one, Complex.real_smul, Complex.real_smul] at hsum
    exact hsum.symm
  let z' : ℂ := ((Int.fract a : ℝ) : ℂ) * L.ω₁ + ((Int.fract b : ℝ) : ℂ) * L.ω₂
  refine ⟨z', ⟨(Int.fract a, Int.fract b),
    ⟨⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩, ⟨Int.fract_nonneg b, (Int.fract_lt_one b).le⟩⟩,
    rfl⟩, ?_⟩
  rw [PeriodPair.mem_lattice]
  refine ⟨⌊a⌋, ⌊b⌋, ?_⟩
  have ha : (a : ℂ) - ((Int.fract a : ℝ) : ℂ) = ((⌊a⌋ : ℤ) : ℂ) := by
    have h1 : a - Int.fract a = (⌊a⌋ : ℝ) := by rw [Int.fract]; ring
    exact_mod_cast h1
  have hb : (b : ℂ) - ((Int.fract b : ℝ) : ℂ) = ((⌊b⌋ : ℤ) : ℂ) := by
    have h1 : b - Int.fract b = (⌊b⌋ : ℝ) := by rw [Int.fract]; ring
    exact_mod_cast h1
  rw [hz_eq]
  change ((⌊a⌋ : ℤ) : ℂ) * L.ω₁ + ((⌊b⌋ : ℤ) : ℂ) * L.ω₂ =
    ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) -
      (((Int.fract a : ℝ) : ℂ) * L.ω₁ + ((Int.fract b : ℝ) : ℂ) * L.ω₂)
  rw [← ha, ← hb]
  ring

/-- **Uniform finite-fiber bound for non-constant elliptic functions**: if `f` is a non-constant
elliptic function with period pair `L` and `f_nf = toMeromorphicNFOn f Set.univ`, then there exists
`d > 0` such that among any `d + 1` analytic points of `f_nf` sharing the same value, two distinct
points differ by an element of `L.lattice`. -/
theorem exists_fiber_bound_of_isEllipticFunction {f : ℂ → ℂ} {L : PeriodPair}
    (hf_mero : Meromorphic f)
    (hper : ∀ ω ∈ L.lattice, (fun z : ℂ ↦ f (z + ω)) =ᶠ[codiscrete ℂ] f)
    (hf_nc : IsNonConstantMeromorphic f) :
    ∃ d : ℕ, 0 < d ∧ ∀ (w : ℂ) (s : Finset ℂ),
      s.card = d + 1 →
      (∀ u ∈ s, AnalyticAt ℂ (toMeromorphicNFOn f Set.univ) u ∧
        toMeromorphicNFOn f Set.univ u = w) →
      ∃ u₁ ∈ s, ∃ u₂ ∈ s, u₁ ≠ u₂ ∧ u₁ - u₂ ∈ L.lattice := by
  classical
  set f_nf : ℂ → ℂ := toMeromorphicNFOn f Set.univ
  have hf_nf_nc : IsNonConstantMeromorphic f_nf := isNonConstantMeromorphic_toMeromorphicNFOn hf_nc
  have hf_nf_mero : Meromorphic f_nf :=
    fun z ↦ (meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ z)).meromorphicAt
  have hf_nf_per : ∀ ω ∈ L.lattice, ∀ z : ℂ, f_nf (z + ω) = f_nf z :=
    fun ω hω ↦ periodic_toMeromorphicNFOn_of_codiscrete hf_mero (hper ω hω)
  let F : ℂ → OnePoint ℂ := TauCeti.RiemannSurface.sphereMap f_nf
  have hF_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F :=
    TauCeti.RiemannSurface.mdifferentiable_sphereMap fun z ↦ by
      rw [TauCeti.RiemannSurface.meromorphicAt_def]; simpa using hf_nf_mero z
  have hF_not_const : ∀ z : ℂ, ¬ EventuallyConst F (𝓝 z) := by
    rw [isNonConstantMeromorphic_iff] at hf_nf_nc
    obtain ⟨-, w₁, w₂, hw₁, hw₂, hne⟩ := hf_nf_nc
    have h12 : F w₁ ≠ F w₂ := by
      dsimp only [F]
      rw [TauCeti.RiemannSurface.sphereMap_of_continuousAt hw₁.continuousAt,
        TauCeti.RiemannSurface.sphereMap_of_continuousAt hw₂.continuousAt]
      exact fun h ↦ hne (OnePoint.coe_injective h)
    exact TauCeti.RiemannSurface.not_eventuallyConst_of_ne hF_mdiff h12
  let K : Set ℂ :=
    (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * L.ω₁ + (p.2 : ℂ) * L.ω₂) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hloc_bound : ∀ y : OnePoint ℂ,
      ∃ (V : Set (OnePoint ℂ)) (d_y : ℕ), IsOpen V ∧ y ∈ V ∧
        ∀ y' ∈ V, (F ⁻¹' {y'} ∩ K).Finite ∧ (F ⁻¹' {y'} ∩ K).ncard ≤ d_y := by
    intro y
    have hFy_fin : (F ⁻¹' {y} ∩ K).Finite := by
      have hcomp_fib : IsCompact (F ⁻¹' {y} ∩ K) := by
        rw [Set.inter_comm]
        exact hK_comp.inter_right (isClosed_singleton.preimage hF_mdiff.continuous)
      refine hcomp_fib.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx ↦ ?_)
      obtain ⟨U, hU, -, -, -, hUx, -⟩ :=
        TauCeti.RiemannSurface.exists_nhds_localMultiplicity_fiber_sum
          (Eventually.of_forall fun z ↦ hF_mdiff z) (hF_not_const x) univ_mem
      have hFx : F x = y := hx.1; rw [hFx] at hUx
      refine ⟨interior U, isOpen_interior, subset_antisymm (fun x' hx' ↦ ?_)
        (Set.singleton_subset_iff.mpr ⟨mem_interior_iff_mem_nhds.mpr hU, hx⟩)⟩
      have hmem : x' ∈ F ⁻¹' {y} ∩ U := ⟨hx'.2.1, interior_subset hx'.1⟩
      rwa [hUx] at hmem
    have hloc_x : ∀ x ∈ F ⁻¹' {y} ∩ K,
        ∃ (U : Set ℂ) (V : Set (OnePoint ℂ)),
          IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧
          ∀ y' ∈ V, (F ⁻¹' {y'} ∩ U).Finite ∧
            (F ⁻¹' {y'} ∩ U).ncard ≤ TauCeti.RiemannSurface.localMultiplicity F x := by
      intro x hx
      have hFx : F x = y := hx.1
      obtain ⟨U₀, hU₀, -, V₀, hV₀, -, hcount⟩ :=
        TauCeti.RiemannSurface.exists_nhds_localMultiplicity_fiber_sum
          (Eventually.of_forall fun z ↦ hF_mdiff z) (hF_not_const x) univ_mem
      rw [hFx] at hV₀
      refine ⟨interior U₀, interior V₀, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU₀,
        isOpen_interior, mem_interior_iff_mem_nhds.mpr hV₀, fun y' hy' ↦ ?_⟩
      obtain ⟨-, hfinU₀, hsumU₀⟩ := hcount y' (interior_subset hy')
      refine ⟨hfinU₀.subset (Set.inter_subset_inter_right _ interior_subset), ?_⟩
      have hcard_le : (F ⁻¹' {y'} ∩ U₀).ncard ≤
          ∑ᶠ x' ∈ F ⁻¹' {y'} ∩ U₀, TauCeti.RiemannSurface.localMultiplicity F x' := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hfinU₀, Set.ncard_eq_toFinset_card _ hfinU₀]
        calc hfinU₀.toFinset.card
            = ∑ _x' ∈ hfinU₀.toFinset, 1 := by simp
          _ ≤ ∑ x' ∈ hfinU₀.toFinset, TauCeti.RiemannSurface.localMultiplicity F x' :=
              Finset.sum_le_sum fun x' _ ↦
                (TauCeti.RiemannSurface.localMultiplicity_pos_iff
                  (Eventually.of_forall fun z ↦ hF_mdiff z)).mpr (hF_not_const x')
      exact (Set.ncard_le_ncard (Set.inter_subset_inter_right _ interior_subset) hfinU₀).trans
        (hcard_le.trans hsumU₀.le)
    choose! U V hUo hxU hVo hyV hcardU using hloc_x
    let W : Set ℂ := ⋃ x ∈ F ⁻¹' {y} ∩ K, U x
    have hy_not_img : y ∉ F '' (K \ W) := by
      rintro ⟨x, ⟨hxK, hxW⟩, hFx⟩
      exact hxW (Set.mem_biUnion ⟨hFx, hxK⟩ (hxU x ⟨hFx, hxK⟩))
    let V_y : Set (OnePoint ℂ) := (F '' (K \ W))ᶜ ∩ ⋂ x ∈ F ⁻¹' {y} ∩ K, V x
    have hV_yo : IsOpen V_y :=
      ((hK_comp.diff (isOpen_biUnion fun x hx ↦ hUo x hx)).image
        hF_mdiff.continuous).isClosed.isOpen_compl.inter
        (hFy_fin.isOpen_biInter fun x hx ↦ hVo x hx)
    refine ⟨V_y, ∑ x ∈ hFy_fin.toFinset, TauCeti.RiemannSurface.localMultiplicity F x, hV_yo,
      ⟨hy_not_img, Set.mem_iInter₂.mpr fun x hx ↦ hyV x hx⟩, fun y' hy' ↦ ?_⟩
    have hsub : F ⁻¹' {y'} ∩ K ⊆ ⋃ x ∈ hFy_fin.toFinset, (F ⁻¹' {y'} ∩ U x) := by
      intro z ⟨hFz, hzK⟩
      have hzW : z ∈ W := by_contra fun hnotW ↦ hy'.1 ⟨z, ⟨hzK, hnotW⟩, hFz⟩
      obtain ⟨x, hxF, hzU⟩ := Set.mem_iUnion₂.mp hzW
      exact Set.mem_biUnion (hFy_fin.mem_toFinset.mpr hxF) ⟨hFz, hzU⟩
    have hfin_piece : ∀ x ∈ hFy_fin.toFinset, (F ⁻¹' {y'} ∩ U x).Finite := fun x hx ↦
      (hcardU x (hFy_fin.mem_toFinset.mp hx) y'
        (Set.mem_iInter₂.mp hy'.2 x (hFy_fin.mem_toFinset.mp hx))).1
    have hfin_union : (⋃ x ∈ hFy_fin.toFinset, (F ⁻¹' {y'} ∩ U x)).Finite :=
      hFy_fin.toFinset.finite_toSet.biUnion hfin_piece
    refine ⟨hfin_union.subset hsub, (Set.ncard_le_ncard hsub hfin_union).trans ?_⟩
    have hncard_biUnion : ∀ s : Finset ℂ,
        (∀ x ∈ s, (F ⁻¹' {y'} ∩ U x).Finite) →
        (⋃ x ∈ s, (F ⁻¹' {y'} ∩ U x)).ncard ≤ ∑ x ∈ s, (F ⁻¹' {y'} ∩ U x).ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s has ih =>
        intro hs; rw [Finset.sum_insert has]
        rw [show (⋃ x ∈ insert a s, F ⁻¹' {y'} ∩ U x) =
            (F ⁻¹' {y'} ∩ U a) ∪ ⋃ x ∈ s, F ⁻¹' {y'} ∩ U x by ext z; simp]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left
          (ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)) _)
    exact (hncard_biUnion hFy_fin.toFinset hfin_piece).trans <|
      Finset.sum_le_sum fun x hx ↦
        (hcardU x (hFy_fin.mem_toFinset.mp hx) y'
          (Set.mem_iInter₂.mp hy'.2 x (hFy_fin.mem_toFinset.mp hx))).2
  choose V_fam d_fam hVo hyV hbd using hloc_bound
  obtain ⟨T, hT_cov⟩ := isCompact_univ.elim_finite_subcover V_fam hVo fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, hyV y⟩
  set d : ℕ := max 1 (T.sup d_fam)
  refine ⟨d, by omega, fun w s hs_card hs_an ↦ ?_⟩
  have hbound_w : (F ⁻¹' {(w : OnePoint ℂ)} ∩ K).Finite ∧
      (F ⁻¹' {(w : OnePoint ℂ)} ∩ K).ncard ≤ d := by
    obtain ⟨y, hyT, hwV⟩ := Set.mem_iUnion₂.mp (hT_cov (Set.mem_univ (w : OnePoint ℂ)))
    obtain ⟨hfin, hle⟩ := hbd y (w : OnePoint ℂ) hwV
    exact ⟨hfin, hle.trans ((Finset.le_sup hyT).trans (le_max_right 1 _))⟩
  choose shift hshiftK hshiftL using exists_shift_mem_fundamentalParallelogram L
  have hmaps : ∀ u ∈ s, shift u ∈ hbound_w.1.toFinset := by
    intro u hu
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, hshiftK u⟩
    have hdiff : u - shift u ∈ L.lattice := hshiftL u
    have hadd : shift u + (u - shift u) = u := by ring
    have han_shift : AnalyticAt ℂ f_nf (shift u) := by
      have hper_eq : f_nf = f_nf ∘ fun z ↦ z + (u - shift u) :=
        funext fun z ↦ (hf_nf_per (u - shift u) hdiff z).symm
      rw [hper_eq]
      have h1 : AnalyticAt ℂ f_nf (shift u + (u - shift u)) := by
        rw [hadd]; exact (hs_an u hu).1
      exact h1.comp (g := f_nf) (f := fun z ↦ z + (u - shift u))
        (analyticAt_id.add analyticAt_const)
    have hval_shift : f_nf (shift u) = w := by
      have h1 := hf_nf_per (u - shift u) hdiff (shift u)
      rw [hadd, (hs_an u hu).2] at h1; exact h1.symm
    change TauCeti.RiemannSurface.sphereMap f_nf (shift u) = (w : OnePoint ℂ)
    rw [TauCeti.RiemannSurface.sphereMap_of_continuousAt han_shift.continuousAt, hval_shift]
  have hcard_lt : hbound_w.1.toFinset.card < s.card := by
    rw [← Set.ncard_eq_toFinset_card _ hbound_w.1, hs_card]; omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hne, hsh_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  refine ⟨u₁, hu₁, u₂, hu₂, hne, ?_⟩
  rw [show u₁ - u₂ = (u₁ - shift u₁) - (u₂ - shift u₂) by rw [hsh_eq]; ring]
  exact sub_mem (hshiftL u₁) (hshiftL u₂)

/-- **Uniform finite-fiber bound for non-constant rational functions of one exponential**: if
`R : RatFunc ℂ` is non-constant and `α ≠ 0`, letting `f z = evalRatFunc R (exp (α * z))` and
`ω₁ = 2 * π * I / α`, there exists `d > 0` such that among any `d + 1` analytic points of `f`
sharing the same value, two distinct points differ by an integer multiple of `ω₁`. -/
theorem exists_fiber_bound_of_isRationalOfExp {R : RatFunc ℂ} {α : ℂ} (hα : α ≠ 0)
    (hR : ¬ ValueDistribution.IsConstRatFunc R) :
    ∃ d : ℕ, 0 < d ∧ ∀ (w : ℂ) (s : Finset ℂ),
      s.card = d + 1 →
      (∀ u ∈ s,
        AnalyticAt ℂ (fun z : ℂ ↦ ValueDistribution.evalRatFunc R (Complex.exp (α * z))) u ∧
        ValueDistribution.evalRatFunc R (Complex.exp (α * u)) = w) →
      ∃ u₁ ∈ s, ∃ u₂ ∈ s, u₁ ≠ u₂ ∧
        u₁ - u₂ ∈ AddSubgroup.zmultiples ((2 * (Real.pi : ℂ) * Complex.I) / α) := by
  classical
  set d : ℕ := max R.num.natDegree R.denom.natDegree
  have hd_pos : 0 < d := by
    by_contra h0
    exact hR ((ValueDistribution.isConstRatFunc_iff R).mpr
      ((RatFunc.eq_C_iff R).mpr ⟨by omega, by omega⟩))
  refine ⟨d, hd_pos, fun w s hs_card hs_an ↦ ?_⟩
  set P_w : Polynomial ℂ := R.num - Polynomial.C w * R.denom
  have hPw_ne : P_w ≠ 0 := by
    intro h0
    have hnum_eq : R.num = Polynomial.C w * R.denom := sub_eq_zero.mp h0
    have hReq : R = RatFunc.C w := by
      rw [← RatFunc.num_div_denom R, hnum_eq, map_mul,
        mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero R))]
      rfl
    exact hR ((ValueDistribution.isConstRatFunc_iff R).mpr ⟨w, hReq⟩)
  have hroots_card : P_w.roots.toFinset.card ≤ d :=
    (Multiset.toFinset_card_le _).trans <| (Polynomial.card_roots' P_w).trans <|
      (Polynomial.natDegree_sub_le _ _).trans <|
        max_le (le_max_left _ _)
          ((Polynomial.natDegree_C_mul_le w R.denom).trans (le_max_right _ _))
  have hmaps : ∀ u ∈ s, Complex.exp (α * u) ∈ P_w.roots.toFinset := by
    intro u hu
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPw_ne, Polynomial.IsRoot]
    have hden_ne : R.denom.eval (Complex.exp (α * u)) ≠ 0 := fun hden0 ↦ by
      have hord_nn : 0 ≤ meromorphicOrderAt
          (fun z : ℂ ↦ ValueDistribution.evalRatFunc R (Complex.exp (α * z))) u := by
        rw [(hs_an u hu).1.meromorphicOrderAt_eq]; simp
      exact not_lt_of_ge hord_nn (meromorphicOrderAt_evalRatFunc_exp_neg_of_denom_zero hα hden0)
    have hval := (hs_an u hu).2
    rw [ValueDistribution.evalRatFunc_def, div_eq_iff hden_ne] at hval
    simp [P_w, hval]
  obtain ⟨u₁, hu₁, u₂, hu₂, hne, hexp_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by omega : P_w.roots.toFinset.card < s.card) hmaps
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  refine ⟨u₁, hu₁, u₂, hu₂, hne, AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩⟩
  rw [zsmul_eq_mul]
  have hsub : α * (u₁ - u₂) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by linear_combination hk
  calc (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / α)
      = ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) / α := by ring
    _ = (α * (u₁ - u₂)) / α := by rw [hsub]
    _ = u₁ - u₂ := mul_div_cancel_left₀ _ hα

/-! ### Section 3: Unified Beardon–Ng Counting and Linearity Core -/

private lemma linear_dvd_of_eval_affine_eq_zero {Q : MvPolynomial (Fin 2) ℂ} {a b : ℂ}
    (hvan : ∀ u : ℂ, MvPolynomial.eval ![u, a * u + b] Q = 0) :
    (MvPolynomial.X (1 : Fin 2) -
      (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b)) ∣ Q := by
  let L_poly : Polynomial ℂ := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hroot : (Complex.toPolyInSecond Q).IsRoot L_poly := by
    rw [Polynomial.IsRoot]
    apply Polynomial.funext
    intro u
    rw [Polynomial.eval_zero]
    have hev : ((Complex.toPolyInSecond Q).eval L_poly).eval u =
        ((Complex.toPolyInSecond Q).map (Polynomial.evalRingHom u)).eval (L_poly.eval u) := by
      have h1 := Polynomial.hom_eval₂ (Complex.toPolyInSecond Q) (RingHom.id (Polynomial ℂ))
        (Polynomial.evalRingHom u) L_poly
      rw [Polynomial.eval_map]
      simpa only [Polynomial.eval, Polynomial.coe_evalRingHom, RingHom.comp_id] using h1
    rw [hev, Complex.eval_map_toPolyInSecond]
    have hLu : L_poly.eval u = a * u + b := by simp [L_poly]
    rw [hLu]
    exact hvan u
  have hdvd_poly : (Polynomial.X - Polynomial.C L_poly) ∣ Complex.toPolyInSecond Q :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  have hto : Complex.toPolyInSecond
      (MvPolynomial.X (1 : Fin 2) - (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b)) =
      Polynomial.X - Polynomial.C L_poly := by
    simp [L_poly, map_sub, map_add, map_mul]
  rw [← hto] at hdvd_poly
  exact (map_dvd_iff Complex.toPolyInSecond.toMulEquiv).mp hdvd_poly

/-- If `Q = complexifyRealPoly P_A` is irreducible and vanishes along the complex affine line
`w = a * z + b`, then any non-degenerate continuum `A ⊆ realPolyZeroLocus P_A` is a straight line
segment. -/
private lemma isStraightLineSegment_of_irreducible_complexify_eval_affine
    {P_A : MvPolynomial (Fin 2) ℝ} (hQ_irr : Irreducible (Complex.complexifyRealPoly P_A))
    {A : Set ℂ} (hA : Complex.IsNonDegenerateContinuum A)
    (hAP : A ⊆ Complex.realPolyZeroLocus P_A)
    {a b : ℂ}
    (hvan : ∀ u : ℂ, MvPolynomial.eval ![u, a * u + b] (Complex.complexifyRealPoly P_A) = 0) :
    IsStraightLineSegment A := by
  obtain ⟨u_fac, hu_fac⟩ := linear_dvd_of_eval_affine_eq_zero hvan
  have hlin_not_unit : ¬ IsUnit (MvPolynomial.X (1 : Fin 2) -
      (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b)) := by
    intro hu
    obtain ⟨k, _, hkeq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    have hto := congrArg Complex.toPolyInSecond hkeq
    rw [show Complex.toPolyInSecond
        (MvPolynomial.X (1 : Fin 2) - (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b)) =
        Polynomial.X - Polynomial.C (Polynomial.C a * Polynomial.X + Polynomial.C b) by
      simp [map_sub, map_add, map_mul], Complex.toPolyInSecond_C] at hto
    have hdeg := congrArg Polynomial.natDegree hto
    rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_C] at hdeg
    exact one_ne_zero hdeg
  have hu_unit : IsUnit u_fac := (hQ_irr.isUnit_or_isUnit hu_fac).resolve_left hlin_not_unit
  obtain ⟨u_c, hu_cu, hu_ceq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu_unit
  have hline : ∀ z ∈ A, conj z = a * z + b := fun z hzA ↦ by
    have hQz : MvPolynomial.eval ![z, conj z] (Complex.complexifyRealPoly P_A) = 0 := by
      rw [Complex.eval_complexifyRealPoly, Complex.mem_realPolyZeroLocus.mp (hAP hzA),
        Complex.ofReal_zero]
    rw [hu_fac, hu_ceq, MvPolynomial.eval_mul, MvPolynomial.eval_C] at hQz
    simpa [sub_eq_zero] using (mul_eq_zero.mp hQz).resolve_right hu_cu.ne_zero
  exact isStraightLineSegment_of_isNonDegenerateContinuum_of_eq_affine_conj hA hline

/-- Preimage of a singleton under an analytic function that is not identically equal to that
constant on a connected open set is countable. -/
private lemma countable_preimage_singleton_of_analyticOnNhd {U : Set ℂ} (hUc : IsPreconnected U)
    {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h U) {c : ℂ} (hnc : ∃ z₁ ∈ U, h z₁ ≠ c) :
    {z ∈ U | h z = c}.Countable := by
  obtain ⟨z₁, hz₁U, hz₁ne⟩ := hnc
  set T : Set ℂ := {z ∈ U | h z = c}
  have hdisc : IsDiscrete T := by
    rw [isDiscrete_iff_nhdsNE]
    intro z hz
    by_contra hne_bot
    have : (𝓝[≠] z ⊓ Filter.principal T).NeBot := ⟨hne_bot⟩
    have hfreq : ∃ᶠ w in 𝓝[≠] z, h w = c := by
      rw [Filter.frequently_iff]
      intro V hV
      obtain ⟨w, hwV, hwT⟩ :=
        Filter.nonempty_of_mem (Filter.inter_mem_inf hV (Filter.mem_principal_self T))
      exact ⟨w, hwV, hwT.2⟩
    exact hz₁ne (hh.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hUc hz.1 hfreq hz₁U)
  exact (HereditarilyLindelofSpace.isLindelof T).countable_of_isDiscrete hdisc

/-- Helper for `exists_shift_diff_const_on_halfPlane`: once `f_nf (conj (S (z + m * ω₁)))` is
independent of `m ∈ M₀` (`d + 1 ≤ M₀.card`) on an uncountable subset `H_good ⊆ H`, the uniform
`d`-fiber bound modulo countable `Λ` forces `S (z + n₁ * ω₁) - S (z + n₂ * ω₁) = conj lam`
identically on `H` for some `n₁ ≠ n₂` and `lam ∈ Λ`. -/
private lemma exists_shift_diff_const_of_equal_fiber {f_nf S : ℂ → ℂ} {ω₁ : ℂ} (hω₁ : ω₁ ≠ 0)
    {Λ : AddSubgroup ℂ} (hΛ_count : (Λ : Set ℂ).Countable)
    {d : ℕ}
    (hfiber : ∀ (w : ℂ) (s : Finset ℂ), s.card = d + 1 →
      (∀ u ∈ s, AnalyticAt ℂ f_nf u ∧ f_nf u = w) →
      ∃ u₁ ∈ s, ∃ u₂ ∈ s, u₁ ≠ u₂ ∧ u₁ - u₂ ∈ Λ)
    {M : ℝ} (hS_an : AnalyticOnNhd ℂ S {z : ℂ | (z / ω₁).im < M})
    {H_good : Set ℂ} (hH_sub : H_good ⊆ {z : ℂ | (z / ω₁).im < M})
    (hH_good_uncount : ¬ H_good.Countable)
    {M₀ : Finset ℕ} (hM₀_card : d + 1 ≤ M₀.card)
    (hH_good_an_cS : ∀ z ∈ H_good, ∀ m ∈ M₀, AnalyticAt ℂ f_nf (conj (S (z + (m : ℂ) * ω₁))))
    (hg_eq_all : ∀ m₁ ∈ M₀, ∀ m₂ ∈ M₀, ∀ z ∈ H_good,
      f_nf (conj (S (z + (m₁ : ℂ) * ω₁))) = f_nf (conj (S (z + (m₂ : ℂ) * ω₁)))) :
    ∃ (n₁ n₂ : ℕ) (lam : ℂ), n₁ ≠ n₂ ∧
      ∀ z ∈ {z : ℂ | (z / ω₁).im < M},
        S (z + (n₁ : ℂ) * ω₁) - S (z + (n₂ : ℂ) * ω₁) = conj lam := by
  classical
  let H : Set ℂ := {z : ℂ | (z / ω₁).im < M}
  have hH_shift_nat : ∀ (m : ℕ) {z : ℂ}, z ∈ H → z + (m : ℂ) * ω₁ ∈ H := fun m z hz ↦ by
    change ((z + (m : ℂ) * ω₁) / ω₁).im < M
    rw [add_div, mul_div_cancel_right₀ _ hω₁]
    have hz' : (z / ω₁).im < M := hz
    simpa using hz'
  have hex_pair_z : ∀ z ∈ H_good, ∃ m₁ ∈ M₀, ∃ m₂ ∈ M₀, m₁ ≠ m₂ ∧
      conj (S (z + (m₁ : ℂ) * ω₁)) - conj (S (z + (m₂ : ℂ) * ω₁)) ∈ Λ := by
    intro z hz
    obtain ⟨M₁, hM₁_sub, hM₁_card⟩ := Finset.exists_subset_card_eq hM₀_card
    let φ : ℕ → ℂ := fun m ↦ conj (S (z + (m : ℂ) * ω₁))
    by_cases hinj : Set.InjOn φ (M₁ : Set ℕ)
    · have himg_card : (M₁.image φ).card = d + 1 := by
        rw [Finset.card_image_of_injOn hinj, hM₁_card]
      obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (by omega : 0 < M₁.card)
      obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne, hu_diff⟩ :=
        hfiber (f_nf (φ m₀)) (M₁.image φ) himg_card <| by
          intro u hu
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
          exact ⟨hH_good_an_cS z hz m (hM₁_sub hm),
            hg_eq_all m (hM₁_sub hm) m₀ (hM₁_sub hm₀) z hz⟩
      obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hu₂
      exact ⟨m₁, hM₁_sub hm₁, m₂, hM₁_sub hm₂, fun h ↦ hu_ne (congrArg φ h), hu_diff⟩
    · simp only [Set.InjOn, Finset.mem_coe, not_forall] at hinj
      obtain ⟨m₁, hm₁, m₂, hm₂, hφeq, hne⟩ := hinj
      refine ⟨m₁, hM₁_sub hm₁, m₂, hM₁_sub hm₂, hne, ?_⟩
      change φ m₁ - φ m₂ ∈ Λ
      rw [hφeq, sub_self]
      exact zero_mem Λ
  let U_pair : ℕ → ℕ → ℂ → Set ℂ := fun m₁ m₂ lam ↦
    {z ∈ H_good | conj (S (z + (m₁ : ℂ) * ω₁)) - conj (S (z + (m₂ : ℂ) * ω₁)) = lam}
  have hex_pair_lam :
      ∃ n₁ ∈ M₀, ∃ n₂ ∈ M₀, n₁ ≠ n₂ ∧ ∃ lam ∈ Λ, ¬ (U_pair n₁ n₂ lam).Countable := by
    by_contra hall_count; push Not at hall_count
    set P_pairs : Finset (ℕ × ℕ) := (M₀ ×ˢ M₀).filter (fun p ↦ p.1 ≠ p.2)
    have hsub :
        H_good ⊆ ⋃ p ∈ (P_pairs : Set (ℕ × ℕ)), ⋃ lam ∈ (Λ : Set ℂ), U_pair p.1 p.2 lam := by
      intro z hz
      obtain ⟨m₁, hm₁, m₂, hm₂, hne, hmemΛ⟩ := hex_pair_z z hz
      refine Set.mem_iUnion₂.mpr ⟨(m₁, m₂), Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₁, hm₂⟩, hne⟩), ?_⟩
      exact Set.mem_iUnion₂.mpr ⟨_, hmemΛ, hz, rfl⟩
    have hunion :
        (⋃ p ∈ (P_pairs : Set (ℕ × ℕ)), ⋃ lam ∈ (Λ : Set ℂ), U_pair p.1 p.2 lam).Countable := by
      refine P_pairs.countable_toSet.biUnion fun p hp ↦ hΛ_count.biUnion fun lam hlam ↦ ?_
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hp_prod := Finset.mem_product.mp hp'.1
      exact hall_count p.1 hp_prod.1 p.2 hp_prod.2 hp'.2 lam hlam
    exact hH_good_uncount (hunion.mono hsub)
  obtain ⟨n₁, -, n₂, -, hn12, lam, -, hU_lam_uncount⟩ := hex_pair_lam
  obtain ⟨z_acc, hz_acc_mem, hz_acc⟩ := exists_accPt_of_uncountable hU_lam_uncount
  have hdiff_an : AnalyticOnNhd ℂ
      (fun z ↦ S (z + (n₁ : ℂ) * ω₁) - S (z + (n₂ : ℂ) * ω₁)) H := fun z hz ↦
    ((hS_an _ (hH_shift_nat n₁ hz)).comp (f := fun u : ℂ ↦ u + (n₁ : ℂ) * ω₁)
      (analyticAt_id.add analyticAt_const)).sub
    ((hS_an _ (hH_shift_nat n₂ hz)).comp (f := fun u : ℂ ↦ u + (n₂ : ℂ) * ω₁)
      (analyticAt_id.add analyticAt_const))
  have hdiff_freq : ∃ᶠ w in 𝓝[≠] z_acc,
      S (w + (n₁ : ℂ) * ω₁) - S (w + (n₂ : ℂ) * ω₁) = conj lam := by
    rw [Filter.frequently_iff]
    intro V hV
    obtain ⟨W, hWo, hzW, hWV⟩ := mem_nhdsWithin.mp hV
    rw [accPt_principal_iff_clusterPt, clusterPt_principal_iff] at hz_acc
    obtain ⟨w, hwW, hwU, hw_ne⟩ := hz_acc W (hWo.mem_nhds hzW)
    exact ⟨w, hWV ⟨hwW, hw_ne⟩, by simpa [map_sub] using congrArg conj hwU.2⟩
  exact ⟨n₁, n₂, lam, hn12, hdiff_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    (convex_halfPlane M).isPreconnected (hH_sub hz_acc_mem.1) hdiff_freq⟩

/-- Step 2 of the Beardon–Ng argument: given a non-constant branch `S` of `Q(z, S z) = 0` on
`H = {z | (z / ω₁).im < M}` satisfying `Q'(f_nf z, conj (f_nf (conj (S z)))) = 0` on `H`, find
distinct positive integers `n₁ ≠ n₂` and `lam ∈ Λ` such that `S (z + n₁ * ω₁) - S (z + n₂ * ω₁) =
conj lam` identically on `H`. -/
private lemma exists_shift_diff_const_on_halfPlane {f_nf S : ℂ → ℂ}
    (hf_mero : Meromorphic f_nf)
    (hf_nc : ∃ w₁ w₂ : ℂ, AnalyticAt ℂ f_nf w₁ ∧ AnalyticAt ℂ f_nf w₂ ∧ f_nf w₁ ≠ f_nf w₂)
    {ω₁ : ℂ} (hω₁ : ω₁ ≠ 0) (hper : ∀ z : ℂ, f_nf (z + ω₁) = f_nf z)
    {Λ : AddSubgroup ℂ} (hΛ_count : (Λ : Set ℂ).Countable)
    {d : ℕ}
    (hfiber : ∀ (w : ℂ) (s : Finset ℂ), s.card = d + 1 →
      (∀ u ∈ s, AnalyticAt ℂ f_nf u ∧ f_nf u = w) →
      ∃ u₁ ∈ s, ∃ u₂ ∈ s, u₁ ≠ u₂ ∧ u₁ - u₂ ∈ Λ)
    {Q' : MvPolynomial (Fin 2) ℂ} (hQ'_irr : Irreducible Q')
    (hQ'_deg : 0 < (Complex.toPolyInSecond Q').natDegree)
    {M : ℝ} (hS_an : AnalyticOnNhd ℂ S {z : ℂ | (z / ω₁).im < M})
    (hS_nc : ¬ ∃ c : ℂ, ∀ z ∈ {z : ℂ | (z / ω₁).im < M}, S z = c)
    (hS_rel : ∀ z ∈ {z : ℂ | (z / ω₁).im < M}, AnalyticAt ℂ f_nf z →
      AnalyticAt ℂ f_nf (conj (S z)) →
      MvPolynomial.eval ![f_nf z, conj (f_nf (conj (S z)))] Q' = 0) :
    ∃ (n₁ n₂ : ℕ) (lam : ℂ), n₁ ≠ n₂ ∧
      ∀ z ∈ {z : ℂ | (z / ω₁).im < M},
        S (z + (n₁ : ℂ) * ω₁) - S (z + (n₂ : ℂ) * ω₁) = conj lam := by
  classical
  let H : Set ℂ := {z : ℂ | (z / ω₁).im < M}
  have hH_shift_nat : ∀ (m : ℕ) {z : ℂ}, z ∈ H → z + (m : ℂ) * ω₁ ∈ H := fun m z hz ↦ by
    change ((z + (m : ℂ) * ω₁) / ω₁).im < M
    rw [add_div, mul_div_cancel_right₀ _ hω₁]
    have hz' : (z / ω₁).im < M := hz
    simpa using hz'
  have hper_nat : ∀ (m : ℕ) (z : ℂ), f_nf (z + (m : ℂ) * ω₁) = f_nf z :=
    fun m z ↦ by simpa using periodic_int_of_periodic hper (m : ℤ) z
  set n : ℕ := (Complex.toPolyInSecond Q').natDegree
  let g : ℂ → ℂ := fun z ↦ conj (f_nf (conj (S z)))
  let Ω_f : Set ℂ := {z : ℂ | AnalyticAt ℂ f_nf z}
  have hΩ_f_compl_count : Ω_fᶜ.Countable := hf_mero.countable_compl_analyticAt
  have hS_pre_count : ∀ c : ℂ, {z ∈ H | S z = c}.Countable := fun c ↦
    countable_preimage_singleton_of_analyticOnNhd (convex_halfPlane M).isPreconnected hS_an <| by
      by_contra hall; push Not at hall; exact hS_nc ⟨c, hall⟩
  have hbad_cS_count : ∀ m : ℕ,
      {z ∈ H | ¬ AnalyticAt ℂ f_nf (conj (S (z + (m : ℂ) * ω₁)))}.Countable := fun m ↦ by
    have hunion : (⋃ c ∈ conj '' Ω_fᶜ, {w ∈ H | S w = c}).Countable :=
      (hΩ_f_compl_count.image _).biUnion fun c _ ↦ hS_pre_count c
    have hsub : {z ∈ H | ¬ AnalyticAt ℂ f_nf (conj (S (z + (m : ℂ) * ω₁)))} ⊆
        (fun z ↦ z + (m : ℂ) * ω₁) ⁻¹' (⋃ c ∈ conj '' Ω_fᶜ, {w ∈ H | S w = c}) := by
      intro z ⟨hzH, hnot⟩
      exact Set.mem_preimage.mpr (Set.mem_biUnion ⟨conj (S (z + (m : ℂ) * ω₁)), hnot,
        Complex.conj_conj _⟩ ⟨hH_shift_nat m hzH, rfl⟩)
    exact (hunion.preimage (add_left_injective ((m : ℂ) * ω₁))).mono hsub
  have hlc_ne : (Complex.toPolyInSecond Q').leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦
      hQ'_irr.ne_zero (Complex.toPolyInSecond.injective (by rw [h0, map_zero]))
  have hbad_lc_count :
      {z ∈ Ω_f | ((Complex.toPolyInSecond Q').leadingCoeff).eval (f_nf z) = 0}.Countable := by
    have hΩ_f_conn : IsConnected Ω_f := by
      simpa only [compl_compl] using hΩ_f_compl_count.isConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
    have hΩ_f_an : AnalyticOnNhd ℂ f_nf Ω_f := fun _ hz ↦ hz
    have hpre : ∀ c : ℂ, {z ∈ Ω_f | f_nf z = c}.Countable := fun c ↦ by
      obtain ⟨w₁, w₂, hw₁, hw₂, h12⟩ := hf_nc
      refine countable_preimage_singleton_of_analyticOnNhd hΩ_f_conn.isPreconnected hΩ_f_an ?_
      by_cases h : f_nf w₁ = c
      · exact ⟨w₂, hw₂, h ▸ h12.symm⟩
      · exact ⟨w₁, hw₁, h⟩
    have hunion : (⋃ c ∈ (Complex.toPolyInSecond Q').leadingCoeff.roots.toFinset,
        {z ∈ Ω_f | f_nf z = c}).Countable :=
      (Complex.toPolyInSecond Q').leadingCoeff.roots.toFinset.countable_toSet.biUnion
        fun c _ ↦ hpre c
    have hsub : {z ∈ Ω_f | ((Complex.toPolyInSecond Q').leadingCoeff).eval (f_nf z) = 0} ⊆
        ⋃ c ∈ (Complex.toPolyInSecond Q').leadingCoeff.roots.toFinset, {z ∈ Ω_f | f_nf z = c} := by
      intro z ⟨hzΩ, hlc0⟩
      refine Set.mem_biUnion ?_ ⟨hzΩ, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hlc_ne]
      exact hlc0
    exact hunion.mono hsub
  set I_nd : Finset ℕ := Finset.Icc 1 (n * d + 1)
  have hI_nd_card : I_nd.card = n * d + 1 := by simp [I_nd]
  let Bad : Set ℂ :=
    Ω_fᶜ ∪
    (⋃ m ∈ I_nd, (fun z ↦ z + (m : ℂ) * ω₁) ⁻¹' Ω_fᶜ) ∪
    (⋃ m ∈ I_nd, {z ∈ H | ¬ AnalyticAt ℂ f_nf (conj (S (z + (m : ℂ) * ω₁)))}) ∪
    {z ∈ Ω_f | ((Complex.toPolyInSecond Q').leadingCoeff).eval (f_nf z) = 0}
  have hBad_count : Bad.Countable :=
    ((hΩ_f_compl_count.union (I_nd.countable_toSet.biUnion fun m _ ↦
      hΩ_f_compl_count.preimage (add_left_injective ((m : ℂ) * ω₁)))).union
      (I_nd.countable_toSet.biUnion fun m _ ↦ hbad_cS_count m)).union hbad_lc_count
  let H_good : Set ℂ := H \ Bad
  have hH_good_uncount : ¬ H_good.Countable :=
    uncountable_halfPlane_diff_countable hω₁ M hBad_count
  have hH_good_an : ∀ z ∈ H_good, AnalyticAt ℂ f_nf z := fun z hz ↦
    not_not.mp fun hnot ↦ hz.2 (Or.inl (Or.inl (Or.inl hnot)))
  have hH_good_an_m : ∀ z ∈ H_good, ∀ m ∈ I_nd, AnalyticAt ℂ f_nf (z + (m : ℂ) * ω₁) :=
    fun z hz m hm ↦ not_not.mp fun hnot ↦ hz.2 (Or.inl (Or.inl (Or.inr (Set.mem_biUnion hm hnot))))
  have hH_good_an_cS : ∀ z ∈ H_good, ∀ m ∈ I_nd,
      AnalyticAt ℂ f_nf (conj (S (z + (m : ℂ) * ω₁))) := fun z hz m hm ↦
    by_contra fun hnot ↦ hz.2 (Or.inl (Or.inr (Set.mem_biUnion hm ⟨hz.1, hnot⟩)))
  have hH_good_lc : ∀ z ∈ H_good,
      ((Complex.toPolyInSecond Q').leadingCoeff).eval (f_nf z) ≠ 0 := fun z hz h0 ↦
    hz.2 (Or.inr ⟨hH_good_an z hz, h0⟩)
  -- Pigeonhole on `I_nd` for each `z ∈ H_good`.
  have hex_Mz : ∀ z ∈ H_good,
      ∃ Mz ∈ I_nd.powerset, d + 1 ≤ Mz.card ∧
        ∀ m₁ ∈ Mz, ∀ m₂ ∈ Mz, g (z + (m₁ : ℂ) * ω₁) = g (z + (m₂ : ℂ) * ω₁) := by
    intro z hz
    set pz : Polynomial ℂ := (Complex.toPolyInSecond Q').map (Polynomial.evalRingHom (f_nf z))
    have hpz_deg : pz.natDegree = n :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hH_good_lc z hz)
    have hpz_ne : pz ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hpz_deg; omega
    have hroots_le : pz.roots.toFinset.card ≤ n :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' pz).trans hpz_deg.le)
    have hmaps : ∀ m ∈ I_nd, g (z + (m : ℂ) * ω₁) ∈ pz.roots.toFinset := fun m hm ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpz_ne, Polynomial.IsRoot,
        Complex.eval_map_toPolyInSecond, ← hper_nat m z]
      exact hS_rel (z + (m : ℂ) * ω₁) (hH_shift_nat m hz.1)
        (hH_good_an_m z hz m hm) (hH_good_an_cS z hz m hm)
    have hlt : pz.roots.toFinset.card * d < I_nd.card := by
      rw [hI_nd_card]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right d hroots_le)
    obtain ⟨v, -, hv_card⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt
    refine ⟨I_nd.filter (fun m ↦ g (z + (m : ℂ) * ω₁) = v),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), hv_card, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    rw [(Finset.mem_filter.mp hm₁).2, (Finset.mem_filter.mp hm₂).2]
  -- Fixed `M₀` on an uncountable subset `U_M ⊆ H_good`.
  have hex_M₀ : ∃ M₀ ∈ I_nd.powerset, d + 1 ≤ M₀.card ∧
      ¬ {z ∈ H_good | ∀ m₁ ∈ M₀, ∀ m₂ ∈ M₀,
          g (z + (m₁ : ℂ) * ω₁) = g (z + (m₂ : ℂ) * ω₁)}.Countable := by
    by_contra hall_count; push Not at hall_count
    set F_pow := I_nd.powerset.filter (fun M₀ ↦ d + 1 ≤ M₀.card)
    have hsub : H_good ⊆ ⋃ M₀ ∈ F_pow, {z ∈ H_good | ∀ m₁ ∈ M₀, ∀ m₂ ∈ M₀,
        g (z + (m₁ : ℂ) * ω₁) = g (z + (m₂ : ℂ) * ω₁)} := fun z hz ↦ by
      obtain ⟨Mz, hMz_mem, hMz_card, hMz_eq⟩ := hex_Mz z hz
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hMz_mem, hMz_card⟩) ⟨hz, hMz_eq⟩
    exact hH_good_uncount ((F_pow.countable_toSet.biUnion fun M₀ hM₀ ↦
      hall_count M₀ (Finset.mem_filter.mp hM₀).1 (Finset.mem_filter.mp hM₀).2).mono hsub)
  obtain ⟨M₀, hM₀_pow, hM₀_card, hU_M_uncount⟩ := hex_M₀
  have hM₀_sub : M₀ ⊆ I_nd := Finset.mem_powerset.mp hM₀_pow
  obtain ⟨z_star, hz_star_mem, hz_star_acc⟩ := exists_accPt_of_uncountable hU_M_uncount
  -- Identity theorem propagates `f_nf (conj (S (z + m₁ * ω₁))) = f_nf (conj (S (z + m₂ * ω₁)))`
  -- across all `z ∈ H_good`.
  have hg_eq_all : ∀ m₁ ∈ M₀, ∀ m₂ ∈ M₀, ∀ z ∈ H_good,
      f_nf (conj (S (z + (m₁ : ℂ) * ω₁))) = f_nf (conj (S (z + (m₂ : ℂ) * ω₁))) := by
    intro m₁ hm₁ m₂ hm₂
    let Bad₁₂ : Set ℂ :=
      {z ∈ H | ¬ AnalyticAt ℂ f_nf (conj (S (z + (m₁ : ℂ) * ω₁)))} ∪
      {z ∈ H | ¬ AnalyticAt ℂ f_nf (conj (S (z + (m₂ : ℂ) * ω₁)))}
    set D₁₂ : Set ℂ := H \ Bad₁₂
    have hD₁₂_conn : IsConnected D₁₂ :=
      isConnected_halfPlane_diff_countable hω₁ M ((hbad_cS_count m₁).union (hbad_cS_count m₂))
    have hD₁₂_an : ∀ m ∈ ({m₁, m₂} : Finset ℕ),
        AnalyticOnNhd ℂ (fun z ↦ g (z + (m : ℂ) * ω₁)) D₁₂ := fun m hm z hz ↦ by
      have hcS_an : AnalyticAt ℂ f_nf (conj (S (z + (m : ℂ) * ω₁))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact by_contra fun hnot ↦ hz.2 (Or.inl ⟨hz.1, hnot⟩)
        · exact by_contra fun hnot ↦ hz.2 (Or.inr ⟨hz.1, hnot⟩)
      have hS_shift : AnalyticAt ℂ (S ∘ fun u : ℂ ↦ u + (m : ℂ) * ω₁) z :=
        (hS_an _ (hH_shift_nat m hz.1)).comp (f := fun u : ℂ ↦ u + (m : ℂ) * ω₁)
          (analyticAt_id.add analyticAt_const)
      exact (TauCeti.analyticAt_conj_conj_iff.mpr hcS_an).comp
        (g := conj ∘ f_nf ∘ conj) (f := S ∘ fun u : ℂ ↦ u + (m : ℂ) * ω₁) hS_shift
    have hmem_D₁₂ : ∀ z ∈ H_good, z ∈ D₁₂ := fun z hz ↦ ⟨hz.1, by
      rintro (⟨-, hnot⟩ | ⟨-, hnot⟩)
      · exact hnot (hH_good_an_cS z hz m₁ (hM₀_sub hm₁))
      · exact hnot (hH_good_an_cS z hz m₂ (hM₀_sub hm₂))⟩
    have hfreq : ∃ᶠ w in 𝓝[≠] z_star,
        g (w + (m₁ : ℂ) * ω₁) = g (w + (m₂ : ℂ) * ω₁) := by
      rw [Filter.frequently_iff]
      intro V hV
      obtain ⟨W, hWo, hzW, hWV⟩ := mem_nhdsWithin.mp hV
      rw [accPt_principal_iff_clusterPt, clusterPt_principal_iff] at hz_star_acc
      obtain ⟨w, hwW, hwU, hw_ne⟩ := hz_star_acc W (hWo.mem_nhds hzW)
      exact ⟨w, hWV ⟨hwW, hw_ne⟩, hwU.2 m₁ hm₁ m₂ hm₂⟩
    have heqOn := (hD₁₂_an m₁ (by simp)).eqOn_of_preconnected_of_frequently_eq
      (hD₁₂_an m₂ (by simp)) hD₁₂_conn.isPreconnected (hmem_D₁₂ z_star hz_star_mem.1) hfreq
    exact fun z hz ↦ (starRingEnd ℂ).injective (heqOn (hmem_D₁₂ z hz))
  exact exists_shift_diff_const_of_equal_fiber hω₁ hΛ_count hfiber hS_an
    Set.sdiff_subset hH_good_uncount hM₀_card
    (fun z hz m hm ↦ hH_good_an_cS z hz m (hM₀_sub hm)) hg_eq_all

/-- **Unified counting and linearity theorem (Beardon–Ng argument)**: let `f_nf` be a non-constant
meromorphic function in normal form on `ℂ`, strictly periodic with nonzero period `ω₁ ≠ 0`, and
having uniform finite fibers modulo a countable subgroup `Λ : AddSubgroup ℂ`. If `f_nf` maps the
analytic locus of a non-degenerate continuum `A` contained in an irreducible planar real algebraic
curve `P_A = 0` into a real algebraic curve `P_B = 0` (`P_B ≠ 0`), then `A` is a straight line
segment. -/
theorem linear_schwarz_of_periodic_finite_fiber {f_nf : ℂ → ℂ}
    (hf_nf : MeromorphicNFOn f_nf Set.univ)
    (hf_nc : IsNonConstantMeromorphic f_nf)
    {ω₁ : ℂ} (hω₁ : ω₁ ≠ 0) (hper : ∀ z : ℂ, f_nf (z + ω₁) = f_nf z)
    {Λ : AddSubgroup ℂ} (hΛ_count : (Λ : Set ℂ).Countable)
    {d : ℕ}
    (hfiber : ∀ (w : ℂ) (s : Finset ℂ), s.card = d + 1 →
      (∀ u ∈ s, AnalyticAt ℂ f_nf u ∧ f_nf u = w) →
      ∃ u₁ ∈ s, ∃ u₂ ∈ s, u₁ ≠ u₂ ∧ u₁ - u₂ ∈ Λ)
    {P_A P_B : MvPolynomial (Fin 2) ℝ} (hP_A : Irreducible P_A) (hP_B : P_B ≠ 0)
    {A : Set ℂ} (hA : Complex.IsNonDegenerateContinuum A)
    (hAP : A ⊆ Complex.realPolyZeroLocus P_A)
    (hfA : ∀ z ∈ A, AnalyticAt ℂ f_nf z → f_nf z ∈ Complex.realPolyZeroLocus P_B) :
    IsStraightLineSegment A := by
  classical
  have hf_mero : Meromorphic f_nf := fun z ↦ (hf_nf (Set.mem_univ z)).meromorphicAt
  set Q : MvPolynomial (Fin 2) ℂ := Complex.complexifyRealPoly P_A
  have hQ_irr : Irreducible Q :=
    Complex.irreducible_complexifyRealPoly_of_infinite hP_A (hA.infinite.mono hAP)
  have hP_A_not_C : P_A ∉ Set.range MvPolynomial.C := by
    rintro ⟨c, hc⟩
    have hc_ne : c ≠ 0 := fun h0 ↦ hP_A.ne_zero (by rw [← hc, h0, map_zero])
    exact hP_A.not_isUnit (by rw [← hc]; exact (IsUnit.mk0 c hc_ne).map MvPolynomial.C)
  have hQ_deg : 0 < (Complex.toPolyInSecond Q).natDegree :=
    Complex.natDegree_toPolyInSecond_complexifyRealPoly_pos hP_A_not_C
  rw [isNonConstantMeromorphic_iff] at hf_nc
  obtain ⟨P₀, Q', z₀, r₀, S₀, hP₀_irr, hP₀_dvd, hQ'_irr, -, -, -, hr₀_pos, -, -,
    hS₀_an, -, hS₀_Q₀, -, hQ'_deg, hS₀_rel⟩ :=
    Complex.davisPollak_local_relation hf_mero hf_nc.2 hP_A.ne_zero hP_B hA hAP hfA
  have hS₀_Q : ∀ z ∈ Metric.ball z₀ r₀, MvPolynomial.eval ![z, S₀ z] Q = 0 := by
    obtain ⟨u, hu⟩ := hP₀_dvd
    have hQeq : Q = Complex.complexifyRealPoly P₀ * Complex.complexifyRealPoly u := by
      rw [show Q = Complex.complexifyRealPoly P_A from rfl, ← Complex.complexifyRealPoly_mul, hu]
    intro z hz; rw [hQeq, MvPolynomial.eval_mul, hS₀_Q₀ z hz, zero_mul]
  obtain ⟨M, S, -, hS_an, hS_root⟩ :=
    Complex.exists_algebraic_branch_on_halfPlane hQ_irr hQ_deg hω₁
  let H : Set ℂ := {z : ℂ | (z / ω₁).im < M}
  have hH_open : IsOpen H :=
    isOpen_lt (Complex.continuous_im.comp (continuous_id.div_const ω₁)) continuous_const
  have hH_shift_int : ∀ (k : ℤ) {z : ℂ}, z ∈ H → z + (k : ℂ) * ω₁ ∈ H := fun k z hz ↦ by
    change ((z + (k : ℂ) * ω₁) / ω₁).im < M
    rw [add_div, mul_div_cancel_right₀ _ hω₁]
    have hz' : (z / ω₁).im < M := hz
    simpa using hz'
  have hS_rel : ∀ z ∈ H, AnalyticAt ℂ f_nf z → AnalyticAt ℂ f_nf (conj (S z)) →
      MvPolynomial.eval ![f_nf z, conj (f_nf (conj (S z)))] Q' = 0 :=
    Complex.algebraic_relation_on_branch_of_local hQ_irr hQ_deg hf_mero
      isOpen_ball ⟨z₀, Metric.mem_ball_self hr₀_pos⟩ hS₀_an hS₀_Q
      (fun z hz _ _ ↦ (hS₀_rel z hz).2) hH_open hS_an hS_root
  by_cases hS_const : ∃ c : ℂ, ∀ z ∈ H, S z = c
  · obtain ⟨c, hc⟩ := hS_const
    have hH_inf : H.Infinite := fun hfin ↦
      uncountable_halfPlane_diff_countable hω₁ M Set.countable_empty
        (by simpa [H] using hfin.countable)
    have hQ_van_line : ∀ u : ℂ, MvPolynomial.eval ![u, 0 * u + c] Q = 0 := fun u ↦ by
      have hpoly_zero : ((Complex.toPolyInFirst Q).map (Polynomial.evalRingHom c)) = 0 :=
        Polynomial.eq_zero_of_infinite_isRoot _ <| hH_inf.mono fun z hz ↦ by
          rw [Set.mem_ofPred_eq, Polynomial.IsRoot, Complex.eval_map_toPolyInFirst, ← hc z hz]
          exact hS_root z hz
      rw [← Complex.eval_map_toPolyInFirst, zero_mul, zero_add, hpoly_zero, Polynomial.eval_zero]
    exact isStraightLineSegment_of_irreducible_complexify_eval_affine hQ_irr hA hAP hQ_van_line
  obtain ⟨n₁, n₂, lam, hn12, hdiff_const⟩ := exists_shift_diff_const_on_halfPlane hf_mero hf_nc.2
    hω₁ hper hΛ_count hfiber hQ'_irr hQ'_deg hS_an hS_const hS_rel
  -- Shift by `-n₂ * ω₁` to obtain `S (z + T) = S z + c` on `H`, and iterate by induction.
  set T : ℂ := ((n₁ : ℤ) - (n₂ : ℤ) : ℂ) * ω₁
  have hT_ne : T ≠ 0 := mul_ne_zero (by
    have hne_int : (n₁ : ℤ) - (n₂ : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn12)
    exact_mod_cast hne_int) hω₁
  set c : ℂ := conj lam
  have hS_step : ∀ z ∈ H, S (z + T) = S z + c := fun z hz ↦ by
    have hz_shift : z + ((-(n₂ : ℤ) : ℤ) : ℂ) * ω₁ ∈ H := hH_shift_int (-(n₂ : ℤ)) hz
    have h1 := hdiff_const (z + ((-(n₂ : ℤ) : ℤ) : ℂ) * ω₁) hz_shift
    have ha1 : z + ((-(n₂ : ℤ) : ℤ) : ℂ) * ω₁ + (n₁ : ℂ) * ω₁ = z + T := by
      simp only [T]; push_cast; ring
    have ha2 : z + ((-(n₂ : ℤ) : ℤ) : ℂ) * ω₁ + (n₂ : ℂ) * ω₁ = z := by push_cast; ring
    rw [ha1, ha2] at h1; linear_combination h1
  have hH_shift_T : ∀ (k : ℕ) {z : ℂ}, z ∈ H → z + (k : ℂ) * T ∈ H := fun k z hz ↦ by
    rw [show (k : ℂ) * T = (((k : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) : ℤ) : ℂ) * ω₁ by
      simp only [T]; push_cast; ring]
    exact hH_shift_int _ hz
  have hS_iter : ∀ (k : ℕ) {z : ℂ}, z ∈ H → S (z + (k : ℂ) * T) = S z + (k : ℂ) * c := by
    intro k
    induction k with
    | zero => intro z _; simp
    | succ k ih =>
      intro z hz
      rw [show z + ((k + 1 : ℕ) : ℂ) * T = (z + (k : ℂ) * T) + T by push_cast; ring,
        hS_step _ (hH_shift_T k hz), ih hz]
      push_cast; ring
  set z₁ : ℂ := (((M - 1 : ℝ) : ℂ) * Complex.I) * ω₁
  have hz₁H : z₁ ∈ H := by
    change (z₁ / ω₁).im < M
    rw [show z₁ / ω₁ = ((M - 1 : ℝ) : ℂ) * Complex.I from mul_div_cancel_right₀ _ hω₁]; simp
  set a : ℂ := c / T
  set b : ℂ := S z₁ - a * z₁
  let q_line : Polynomial ℂ :=
    MvPolynomial.aeval (R := ℂ) ![Polynomial.C z₁ + Polynomial.C T * Polynomial.X,
      Polynomial.C (S z₁) + Polynomial.C c * Polynomial.X] Q
  have hq_eval : ∀ t : ℂ, q_line.eval t = MvPolynomial.eval ![z₁ + t * T, S z₁ + t * c] Q := by
    intro t
    have hcomp : (Polynomial.evalRingHom t).comp
        (MvPolynomial.aeval (R := ℂ) ![Polynomial.C z₁ + Polynomial.C T * Polynomial.X,
          Polynomial.C (S z₁) + Polynomial.C c * Polynomial.X]).toRingHom =
        (MvPolynomial.eval ![z₁ + t * T, S z₁ + t * c]) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i
        fin_cases i
        · simp [RingHom.comp_apply]; ring
        · simp [RingHom.comp_apply]; ring
    exact RingHom.congr_fun hcomp Q
  have hq_zero : q_line = 0 := Polynomial.eq_zero_of_infinite_isRoot _ <|
    (Set.infinite_range_of_injective Nat.cast_injective).mono <| by
      rintro _ ⟨k, rfl⟩
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hq_eval, ← hS_iter k hz₁H]
      exact hS_root _ (hH_shift_T k hz₁H)
  have hQ_van_line : ∀ u : ℂ, MvPolynomial.eval ![u, a * u + b] Q = 0 := fun u ↦ by
    have h1 := hq_eval ((u - z₁) / T)
    rw [hq_zero, Polynomial.eval_zero] at h1
    have hu1 : z₁ + (u - z₁) / T * T = u := by rw [div_mul_cancel₀ _ hT_ne]; ring
    have hu2 : S z₁ + (u - z₁) / T * c = a * u + b := by simp only [a, b]; field_simp [hT_ne]; ring
    rw [hu1, hu2] at h1; exact h1.symm
  exact isStraightLineSegment_of_irreducible_complexify_eval_affine hQ_irr hA hAP hQ_van_line

/-! ### Section 4: Theorem 1.6 and Unit-Circle Corollary -/

private lemma continuous_eval_realPoly (P : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun w : ℂ ↦ MvPolynomial.eval ![w.re, w.im] P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add p q hp hq =>
    have hfun : (fun w : ℂ ↦ MvPolynomial.eval ![w.re, w.im] (p + q)) =
        fun w ↦ MvPolynomial.eval ![w.re, w.im] p + MvPolynomial.eval ![w.re, w.im] q := by
      ext w; simp
    rw [hfun]; exact hp.add hq
  | mul_X p i hp =>
    fin_cases i
    · have hfun : (fun w : ℂ ↦ MvPolynomial.eval ![w.re, w.im] (p * MvPolynomial.X (0 : Fin 2))) =
          fun w ↦ MvPolynomial.eval ![w.re, w.im] p * w.re := by ext w; simp
      change Continuous (fun w : ℂ ↦ MvPolynomial.eval ![w.re, w.im]
        (p * MvPolynomial.X (0 : Fin 2)))
      rw [hfun]; exact hp.mul Complex.continuous_re
    · have hfun : (fun w : ℂ ↦ MvPolynomial.eval ![w.re, w.im] (p * MvPolynomial.X (1 : Fin 2))) =
          fun w ↦ MvPolynomial.eval ![w.re, w.im] p * w.im := by ext w; simp
      change Continuous (fun w : ℂ ↦ MvPolynomial.eval ![w.re, w.im]
        (p * MvPolynomial.X (1 : Fin 2)))
      rw [hfun]; exact hp.mul Complex.continuous_im

/-- **Main theorem for class `W`**: let `f` be a transcendental meromorphic function
in Weierstrass's class `W`, and let `P_A, P_B ∈ ℝ[x, y]` define two planar real algebraic curves
with `P_A` irreducible and `P_B ≠ 0`. If `A ⊆ realPolyZeroLocus P_A` is a non-degenerate continuum
mapped by `f` (at all analytic points of `f` on `A`) into `realPolyZeroLocus P_B`, then `A` is a
non-degenerate closed straight line segment. -/
theorem thm_class_W {f : ℂ → ℂ} (hf_trans : IsTranscendentalMeromorphic f)
    (hf_W : IsInClassW f)
    {P_A P_B : MvPolynomial (Fin 2) ℝ} (hP_A : Irreducible P_A) (hP_B : P_B ≠ 0)
    {A : Set ℂ} (hA : Complex.IsNonDegenerateContinuum A)
    (hAP : A ⊆ Complex.realPolyZeroLocus P_A)
    (hfA : ∀ z ∈ A, AnalyticAt ℂ f z → f z ∈ Complex.realPolyZeroLocus P_B) :
    IsStraightLineSegment A := by
  have hf_nc : IsNonConstantMeromorphic f := hf_trans.isNonConstantMeromorphic
  rw [isTranscendentalMeromorphic_iff] at hf_trans
  have hf_mero : Meromorphic f := hf_trans.1
  set f_nf : ℂ → ℂ := toMeromorphicNFOn f Set.univ
  have hf_nf_nf : MeromorphicNFOn f_nf Set.univ := meromorphicNFOn_toMeromorphicNFOn f Set.univ
  have hf_nf_nc : IsNonConstantMeromorphic f_nf := isNonConstantMeromorphic_toMeromorphicNFOn hf_nc
  have hf_nf_A : ∀ z ∈ A, AnalyticAt ℂ f_nf z → f_nf z ∈ Complex.realPolyZeroLocus P_B := by
    intro z hzA hzan
    have hclosed : IsClosed (Complex.realPolyZeroLocus P_B) :=
      isClosed_singleton.preimage (continuous_eval_realPoly P_B)
    have hacc : AccPt z (Filter.principal A) := hA.accPt hzA
    have hev_an_eq : ∀ᶠ w in 𝓝[≠] z, AnalyticAt ℂ f w ∧ f_nf w = f w :=
      (hf_mero z).eventually_analyticAt.and
        (hf_mero.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z))
    refine (isClosed_iff_clusterPt.mp hclosed) (f_nf z) (clusterPt_principal_iff.mpr fun V hV ↦ ?_)
    obtain ⟨U, hUV, hUo, hzU⟩ := _root_.mem_nhds_iff.mp (hzan.continuousAt.preimage_mem_nhds hV)
    obtain ⟨W, hWo, hzW, hW_sub⟩ := mem_nhdsWithin.mp hev_an_eq
    rw [accPt_principal_iff_clusterPt, clusterPt_principal_iff] at hacc
    obtain ⟨w, hwUW, hwA, hw_ne⟩ := hacc (U ∩ W) ((hUo.inter hWo).mem_nhds ⟨hzU, hzW⟩)
    obtain ⟨hw_an, hw_eq⟩ := hW_sub ⟨hwUW.2, hw_ne⟩
    exact ⟨f w, hw_eq ▸ hUV hwUW.1, hfA w hwA hw_an⟩
  rw [isInClassW_iff] at hf_W
  rcases hf_W with hell | hexp | hrat
  · -- Case 1: `f` is a non-constant elliptic function.
    rw [isEllipticFunction_iff] at hell
    obtain ⟨-, L, hperL⟩ := hell
    have hω₁_ne : L.ω₁ ≠ 0 := fun h0 ↦ by have := L.indep.ne_zero (0 : Fin 2); simp [h0] at this
    obtain ⟨d, -, hfiber⟩ := exists_fiber_bound_of_isEllipticFunction hf_mero hperL hf_nc
    have hΛ_count : (L.lattice.toAddSubgroup : Set ℂ).Countable := by
      have hsurj : Set.range (fun p : ℤ × ℤ ↦ (p.1 : ℂ) * L.ω₁ + (p.2 : ℂ) * L.ω₂) =
          (L.lattice.toAddSubgroup : Set ℂ) := by ext z; simp [PeriodPair.mem_lattice]
      rw [← hsurj]; exact Set.countable_range _
    exact linear_schwarz_of_periodic_finite_fiber hf_nf_nf hf_nf_nc hω₁_ne
      (periodic_toMeromorphicNFOn_of_codiscrete hf_mero (hperL L.ω₁ L.ω₁_mem_lattice))
      hΛ_count hfiber hP_A hP_B hA hAP hf_nf_A
  · -- Case 2: `f` is a rational function of one exponential `exp (α * z)` with `α ≠ 0`.
    rw [isRationalOfExp_iff] at hexp
    obtain ⟨R, α, hα, hfeq⟩ := hexp
    have hR_nc : ¬ ValueDistribution.IsConstRatFunc R := by
      intro hconst
      rw [ValueDistribution.isConstRatFunc_iff] at hconst
      obtain ⟨c, rfl⟩ := hconst
      apply hf_trans.2
      rw [ValueDistribution.isRationalFunction_def]
      exact ⟨RatFunc.C c, hfeq.mono fun z hz ↦ by simpa [ValueDistribution.evalRatFunc_C] using hz⟩
    let g_exp : ℂ → ℂ := fun z ↦ ValueDistribution.evalRatFunc R (Complex.exp (α * z))
    have hg_mero : Meromorphic g_exp :=
      ((isRationalOfExp_iff g_exp).mpr ⟨R, α, hα, EventuallyEq.rfl⟩).meromorphic
    have hnf_eq : f_nf = toMeromorphicNFOn g_exp Set.univ :=
      toMeromorphicNFOn_eq_of_codiscrete hf_mero hg_mero hfeq
    set ω₁ : ℂ := (2 * (Real.pi : ℂ) * Complex.I) / α
    have hω₁_ne : ω₁ ≠ 0 := div_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) hα
    have hg_per : ∀ z : ℂ, g_exp (z + ω₁) = g_exp z := fun z ↦ by
      simp only [g_exp]
      congr 1
      rw [show α * (z + ω₁) = α * z + 2 * (Real.pi : ℂ) * Complex.I by
        simp only [ω₁]; field_simp [hα], Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hnf_per : ∀ z : ℂ, f_nf (z + ω₁) = f_nf z := by
      rw [hnf_eq]
      exact periodic_toMeromorphicNFOn_of_codiscrete hg_mero (Eventually.of_forall hg_per)
    obtain ⟨d, -, hfiber_g⟩ := exists_fiber_bound_of_isRationalOfExp hα hR_nc
    have hfiber_nf : ∀ (w : ℂ) (s : Finset ℂ), s.card = d + 1 →
        (∀ u ∈ s, AnalyticAt ℂ f_nf u ∧ f_nf u = w) →
        ∃ u₁ ∈ s, ∃ u₂ ∈ s, u₁ ≠ u₂ ∧ u₁ - u₂ ∈ AddSubgroup.zmultiples ω₁ := by
      intro w s hs_card hs_an
      refine hfiber_g w s hs_card fun u hu ↦ ?_
      have hu_an_nf : AnalyticAt ℂ (toMeromorphicNFOn g_exp Set.univ) u := by
        rw [← hnf_eq]; exact (hs_an u hu).1
      have hden_ne : R.denom.eval (Complex.exp (α * u)) ≠ 0 := fun hden0 ↦ by
        have hord_nn : 0 ≤ meromorphicOrderAt g_exp u := by
          rw [← meromorphicOrderAt_toMeromorphicNFOn hg_mero.meromorphicOn (Set.mem_univ u),
            hu_an_nf.meromorphicOrderAt_eq]; simp
        exact not_lt_of_ge hord_nn (meromorphicOrderAt_evalRatFunc_exp_neg_of_denom_zero hα hden0)
      have hg_an_u : AnalyticAt ℂ g_exp u := by
        have hfun : g_exp = fun z ↦ R.num.eval (Complex.exp (α * z)) /
            R.denom.eval (Complex.exp (α * z)) := by
          ext z; exact ValueDistribution.evalRatFunc_def R (Complex.exp (α * z))
        rw [hfun]
        have hexp_u : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (α * z)) u :=
          (analyticAt_const.mul analyticAt_id).cexp
        exact ((AnalyticOnNhd.eval_polynomial R.num _ (Set.mem_univ _)).comp hexp_u).div
          ((AnalyticOnNhd.eval_polynomial R.denom _ (Set.mem_univ _)).comp hexp_u) hden_ne
      refine ⟨hg_an_u, ?_⟩
      change g_exp u = w
      rw [← toMeromorphicNFOn_eq_of_analyticAt hg_mero hg_an_u, ← hnf_eq]
      exact (hs_an u hu).2
    have hΛ_count : ((AddSubgroup.zmultiples ω₁ : AddSubgroup ℂ) : Set ℂ).Countable := by
      have hsurj : Set.range (fun k : ℤ ↦ k • ω₁) =
          ((AddSubgroup.zmultiples ω₁ : AddSubgroup ℂ) : Set ℂ) := by
        ext z; simp [AddSubgroup.mem_zmultiples_iff]
      rw [← hsurj]; exact Set.countable_range _
    exact linear_schwarz_of_periodic_finite_fiber hf_nf_nf hf_nf_nc hω₁_ne hnf_per
      hΛ_count hfiber_nf hP_A hP_B hA hAP hf_nf_A
  · exact (hf_trans.2 hrat).elim

private lemma irreducible_unitCirclePoly : Irreducible Complex.unitCirclePoly := by
  have hnot_unit : ¬ IsUnit Complex.unitCirclePoly := by
    intro hu
    obtain ⟨c, -, hceq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    have h0 := congrArg (MvPolynomial.eval ![(0 : ℝ), 0]) hceq
    have h1 := congrArg (MvPolynomial.eval ![(1 : ℝ), 0]) hceq
    simp [Complex.unitCirclePoly_def] at h0 h1; linarith
  have hQ_irr : Irreducible (Complex.complexifyRealPoly Complex.unitCirclePoly) := by
    rw [Complex.complexifyRealPoly_unitCirclePoly,
      ← MulEquiv.irreducible_iff Complex.toPolyInSecond.toMulEquiv]
    change Irreducible (Complex.toPolyInSecond (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - 1))
    rw [show Complex.toPolyInSecond (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - 1) =
        Polynomial.C (Polynomial.X : Polynomial ℂ) * Polynomial.X - 1 by simp [map_sub, map_mul]]
    set p : Polynomial (Polynomial ℂ) :=
      Polynomial.C (Polynomial.X : Polynomial ℂ) * Polynomial.X - 1
    have hp_deg : p.natDegree = 1 := by
      have h1 : (Polynomial.C (Polynomial.X : Polynomial ℂ) * Polynomial.X).natDegree = 1 :=
        Polynomial.natDegree_C_mul_X _ Polynomial.X_ne_zero
      have h2 : (1 : Polynomial (Polynomial ℂ)).natDegree = 0 := Polynomial.natDegree_one
      have hlt : (1 : Polynomial (Polynomial ℂ)).natDegree <
          (Polynomial.C (Polynomial.X : Polynomial ℂ) * Polynomial.X).natDegree := by omega
      rw [show p = Polynomial.C (Polynomial.X : Polynomial ℂ) * Polynomial.X - 1 from rfl,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, h1]
    have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
    have hp_c0 : p.coeff 0 = -1 := by simp [p]
    refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
    have ha_ne : a ≠ 0 := fun h0 ↦ hp_ne (by rw [hab, h0, zero_mul])
    have hb_ne : b ≠ 0 := fun h0 ↦ hp_ne (by rw [hab, h0, mul_zero])
    have hdeg_sum : a.natDegree + b.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hp_deg]
    rcases (show a.natDegree = 0 ∨ b.natDegree = 0 by omega) with ha0 | hb0
    · left
      have haC : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha0
      have hc0 : -1 = a.coeff 0 * b.coeff 0 := by
        have hcoeff := congrArg (fun q ↦ q.coeff 0) hab
        rw [hp_c0, Polynomial.mul_coeff_zero] at hcoeff
        exact hcoeff
      have hunit : IsUnit (a.coeff 0) :=
        isUnit_iff_exists_inv.mpr ⟨-b.coeff 0, by linear_combination hc0⟩
      rw [haC]
      exact hunit.map Polynomial.C
    · right
      have hbC : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb0
      have hc0 : -1 = a.coeff 0 * b.coeff 0 := by
        have hcoeff := congrArg (fun q ↦ q.coeff 0) hab
        rw [hp_c0, Polynomial.mul_coeff_zero] at hcoeff
        exact hcoeff
      have hunit : IsUnit (b.coeff 0) :=
        isUnit_iff_exists_inv.mpr ⟨-a.coeff 0, by linear_combination hc0⟩
      rw [hbC]
      exact hunit.map Polynomial.C
  refine ⟨hnot_unit, fun a b hab ↦ ?_⟩
  have hQ_ab : Complex.complexifyRealPoly Complex.unitCirclePoly =
      Complex.complexifyRealPoly a * Complex.complexifyRealPoly b := by
    rw [← Complex.complexifyRealPoly_mul, hab]
  have hunit_of_complexify : ∀ P : MvPolynomial (Fin 2) ℝ,
      IsUnit (Complex.complexifyRealPoly P) → IsUnit P := fun P hu ↦ by
    obtain ⟨c, hcu, hceq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    have hcre : c = (c.re : ℂ) := by
      have h0 := Complex.eval_complexifyRealPoly P 0
      rw [hceq, MvPolynomial.eval_C] at h0; rw [h0]; simp
    have hPeq : P = MvPolynomial.C c.re :=
      Complex.complexifyRealPoly_injective (by rw [hceq, Complex.complexifyRealPoly_C, ← hcre])
    rw [hPeq]
    exact (IsUnit.mk0 c.re fun h0 ↦ hcu.ne_zero (by rw [hcre, h0, Complex.ofReal_zero])).map
      MvPolynomial.C
  exact (hQ_irr.isUnit_or_isUnit hQ_ab).imp (hunit_of_complexify a) (hunit_of_complexify b)

/-- **Unit-circle non-invariance for class `W`**: no transcendental meromorphic
function in Weierstrass's class `W` maps the standard unit circle `‖z‖ = 1` (at all analytic points)
into a planar real algebraic curve. -/
theorem not_mapsTo_realAlgebraicCurve_of_classW_unitCircle {f : ℂ → ℂ}
    (hf_trans : IsTranscendentalMeromorphic f) (hf_W : IsInClassW f)
    {P_B : MvPolynomial (Fin 2) ℝ} (hP_B : P_B ≠ 0) :
    ¬ ∀ z ∈ Complex.realPolyZeroLocus Complex.unitCirclePoly,
      AnalyticAt ℂ f z → f z ∈ Complex.realPolyZeroLocus P_B := by
  intro hmaps
  have hS1_eq : Complex.realPolyZeroLocus Complex.unitCirclePoly = Metric.sphere (0 : ℂ) 1 := by
    ext z
    rw [Complex.mem_realPolyZeroLocus_unitCirclePoly, Metric.mem_sphere, dist_zero_right]
  have hS1_nd : Complex.IsNonDegenerateContinuum (Metric.sphere (0 : ℂ) 1) := by
    rw [Complex.isNonDegenerateContinuum_def]
    refine ⟨isCompact_sphere (0 : ℂ) 1,
      isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0 zero_le_one,
      ⟨1, by simp, -1, by simp, by norm_num⟩⟩
  have hseg : IsStraightLineSegment (Metric.sphere (0 : ℂ) 1) :=
    thm_class_W hf_trans hf_W irreducible_unitCirclePoly hP_B hS1_nd
      (by rw [hS1_eq]) (fun z hz ↦ hmaps z (hS1_eq.symm ▸ hz))
  rw [isStraightLineSegment_iff] at hseg
  obtain ⟨p, q, -, hEq⟩ := hseg
  have h1 : (1 : ℂ) ∈ segment ℝ p q := hEq ▸ (by simp : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1)
  have hm1 : (-1 : ℂ) ∈ segment ℝ p q := hEq ▸ (by simp : (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1)
  have hmid : (0 : ℂ) ∈ segment ℝ p q := by
    simpa [Complex.real_smul] using (convex_segment p q) h1 hm1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [← hEq, Metric.mem_sphere, dist_self] at hmid
  norm_num at hmid

/-! ### Section 5: Intended-Domain Non-Vacuity Check -/

/-- Intended-domain non-vacuity check: `Complex.exp` is a transcendental meromorphic function in
class `W` mapping `segment ℝ 0 1 ⊆ realPolyZeroLocus realAxisPoly` into
`realPolyZeroLocus realAxisPoly`, and `thm_class_W` directly recovers
`IsStraightLineSegment (segment ℝ 0 1)`. -/
theorem classW_nonvacuity_exp : IsStraightLineSegment (segment ℝ (0 : ℂ) 1) := by
  have hexp_mero : Meromorphic Complex.exp :=
    fun z ↦ (Complex.differentiable_exp.analyticAt z).meromorphicAt
  have hexp_trans : IsTranscendentalMeromorphic Complex.exp :=
    (isTranscendentalMeromorphic_iff Complex.exp).mpr
      ⟨hexp_mero, Complex.not_isRationalFunction_exp⟩
  have hexp_W : IsInClassW Complex.exp :=
    (isInClassW_iff Complex.exp).mpr <| Or.inr <| Or.inl <|
      (isRationalOfExp_iff Complex.exp).mpr
        ⟨RatFunc.X, 1, one_ne_zero, Eventually.of_forall fun z ↦ by simp⟩
  have hirr_realAxis : Irreducible Complex.realAxisPoly := by
    rw [Complex.realAxisPoly_def]
    let hequiv : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin 1) ℝ) :=
      (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).trans (MvPolynomial.finSuccEquiv ℝ 1)
    rw [← MulEquiv.irreducible_iff hequiv.toMulEquiv]
    have hX : hequiv (MvPolynomial.X 1) = Polynomial.X := by
      simp [hequiv, MvPolynomial.finSuccEquiv_X_zero]
    change Irreducible (hequiv (MvPolynomial.X 1))
    rw [hX]
    exact Polynomial.irreducible_X
  have hA_nd : Complex.IsNonDegenerateContinuum (segment ℝ (0 : ℂ) 1) :=
    IsStraightLineSegment.isNonDegenerateContinuum
      ((isStraightLineSegment_iff _).mpr ⟨0, 1, zero_ne_one, rfl⟩)
  have hAP : segment ℝ (0 : ℂ) 1 ⊆ Complex.realPolyZeroLocus Complex.realAxisPoly := by
    intro z hz
    rw [Complex.mem_realPolyZeroLocus_realAxisPoly]
    obtain ⟨a, b, -, -, -, rfl⟩ := hz
    simp [Complex.real_smul]
  have hfA : ∀ z ∈ segment ℝ (0 : ℂ) 1, AnalyticAt ℂ Complex.exp z →
      Complex.exp z ∈ Complex.realPolyZeroLocus Complex.realAxisPoly := by
    intro z hz _
    have hzim : z.im = 0 := Complex.mem_realPolyZeroLocus_realAxisPoly.mp (hAP hz)
    rw [Complex.mem_realPolyZeroLocus_realAxisPoly, Complex.exp_im, hzim, Real.sin_zero, mul_zero]
  exact thm_class_W hexp_trans hexp_W hirr_realAxis hirr_realAxis.ne_zero hA_nd hAP hfA

end Papers.arxiv_2204_06753
