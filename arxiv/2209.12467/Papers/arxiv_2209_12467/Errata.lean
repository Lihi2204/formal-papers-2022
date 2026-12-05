/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Formalization of "Convergence rate of the (1+1)-evolution strategy on locally strongly
convex functions with lipschitz continuous gradient" (arXiv:2209.12467, CC BY 4.0) by
Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma, and Youhei Akimoto.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma,
   Youhei Akimoto, "Convergence rate of the (1+1)-evolution strategy on locally strongly convex
   functions with lipschitz continuous gradient", arXiv:2209.12467 (v4),
   https://arxiv.org/abs/2209.12467, DOI: https://doi.org/10.1109/TEVC.2023.3266955. Original
   paper copyright (c) 2022-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12467.Defs
public import Papers.arxiv_2209_12467.BasicProperties
public import Papers.arxiv_2209_12467.InvarianceAndMartingale
public import Papers.arxiv_2209_12467.UpperConvergenceRate
public import Papers.arxiv_2209_12467.LowerConvergenceRate

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Errata Counterexamples and Joint Non-Vacuity Witnesses

Provides compiling counterexamples under standard Lean axioms for the two statement discrepancies
documented in `README.md#formalization-notes`, together with a joint non-vacuity witness on a
genuine intended-domain
object (a high-dimensional non-isotropic strongly convex quadratic function transformed by a
nonlinear strictly increasing map, driven by i.i.d. isotropic Gaussian vectors on an infinite
product probability space) inhabiting every hypothesis of Theorem 14, Theorem 16, and Corollary 15.

## Main declarations
- `erratum_classT_unrepaired_counterexample`: counterexample showing that the literal wording of
  `𝒯^γ(f)` in Definition 3 (`def:problem`, L487), formalized as `classTUnrepaired`, allows a
  function `h` whose `(1+1)`-ES update disagrees with that of `f`.
- `erratum_prop_f_norm_and_thm1_unrepaired_counterexample`: high-dimensional (`d > 3`) stochastic
  counterexample on `f ∈ classS d 1 1` and i.i.d. `stdGaussian` perturbations showing that under
  `classTUnrepaired`, the `(1+1)`-ES Markov chain can stall almost surely at its initial point
  (`crUpper = 0`), directly refuting both Proposition 3 (`prop:f-norm`, Eq. `eq:limsup`) and
  Theorem 14 (`theorem:lower`).
- `erratum_cor_upper_nonconvergence_counterexample`: counterexample showing that for `d`-dependent
  hyperparameters `(α_↑(d), α_↓(d))` satisfying every hypothesis of Corollary 15 (`cor:upper`,
  L1744–1766), the normalized infimum
  `inf_{f ∈ 𝒮_{d, L, U}} B_{d, L, U}^upper / min(L / E_𝒬, log(α_↑ / α_↓))` need not converge to a
  limit as `d → ∞`, because alternating `log(α_↑ / α_↓)` between two scales at `O(1/d)` forces the
  infimum to oscillate between two separated positive regimes.
- `joint_nonvacuity_main_theorems`: constructs a genuine probability space with i.i.d. standard
  Gaussian vectors `z : ℕ → Ω → ℝ^d`, a concrete `ESParams` sequence, a non-isotropic strongly
  convex quadratic objective `f ∈ classS d L U` (with `L < U`), and a strictly increasing
  nonlinear transform `h ∈ classT γ f` simultaneously satisfying every hypothesis of Theorem 14,
  Theorem 16, and Corollary 15.

## Source correspondence (`template.tex`, `arXiv:2209.12467v4`)
- Definition 3 (`def:problem`, L487) and Proposition 3 (`prop:f-norm`, L558–580)
- Corollary 15 (`cor:upper`, Eq. `eq:order_B`, L1744–1766)
- Theorem 14 (`theorem:lower`, L1680–1715) and Theorem 16 (`thm:lowerconvergencerate`, L2118–2121)
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real InnerProductSpace NNReal

namespace Papers.arxiv_2209_12467

/-! ### Erratum 1: Sublevel-Set Equivalence in Definition 3 (`def:problem`, L487) -/

/-- Counterexample for Definition 3 (`def:problem`, L487) and Proposition 3 (`prop:f-norm`,
L558–580): under the literal wording `classTUnrepaired`, there exist `f` satisfying Assumption 1
with `L = U = 1`, `γ = 2`, `h ∈ classTUnrepaired γ f` with unique global minimum `0`, initial state
`θ₀` with `θ₀.1 ≠ 0` and `h θ₀.1 ≤ γ`, and a perturbation `z` such that the one-step `(1+1)`-ES
updates `esNext p h θ₀ z` and `esNext p f θ₀ z` disagree (and hence the trajectories differ on a
positive-probability set of Gaussian steps). Here `f(x) = (1/2) ‖x‖^2` and `h(x) = 10` on the
annulus `1/4 ≤ ‖x‖ ≤ 3/4` and `f(x)` elsewhere: `h = f` on `{h ≤ 2}`, yet `f` accepts a step from
`‖m₀‖ = 1` into the annulus while `h` rejects it. -/
theorem erratum_classT_unrepaired_counterexample (p : ESParams) :
    ∃ (f h : EuclideanSpace ℝ (Fin 1) → ℝ) (γ : ℝ) (θ₀ : ESState 1)
      (z : EuclideanSpace ℝ (Fin 1)),
      SatisfiesAsm1 1 1 f ∧
      h ∈ classTUnrepaired γ f ∧
      (∀ x, x ≠ 0 → h 0 < h x) ∧
      θ₀.1 ≠ 0 ∧ h θ₀.1 ≤ γ ∧
      esNext p h θ₀ z ≠ esNext p f θ₀ z := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hf_eq : f = quadFormObj ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext x
    rw [quadFormObj_def]
    have hmul : WithLp.toLp 2 (((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec x.ofLp) = x := by
      ext i; simp [Matrix.one_mulVec]
    rw [hmul, real_inner_self_eq_norm_sq]
  have hf_asm1 : SatisfiesAsm1 1 1 f := by
    rw [hf_eq]
    have hH : ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
    refine (div_supMeanQ_quadFormObj_eq_div_trace (d := 1) one_pos one_pos le_rfl hH ?_).1
    intro x
    have hmul : WithLp.toLp 2 (((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec x.ofLp) = x := by
      ext i; simp [Matrix.one_mulVec]
    rw [hmul, real_inner_self_eq_norm_sq, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    if 1 / 4 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 4 then 10 else f x
  have hh_meas : Measurable h := by
    refine Measurable.ite ?_ measurable_const hf_asm1.measurable
    exact (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hh_min : ∀ x, x ≠ 0 → h 0 < h x := fun x hx ↦ by
    have h0 : h 0 = 0 := by
      dsimp only [h, f]; rw [norm_zero]; split_ifs with hc <;> linarith
    rw [h0]
    dsimp only [h, f]
    split_ifs
    · norm_num
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      positivity
  have hh_mem : h ∈ classTUnrepaired 2 f := by
    refine mem_classTUnrepaired.mpr ⟨hh_meas, id, 0, strictMono_id, hh_min, fun x hx ↦ ?_⟩
    simp only [id_eq, sub_zero]
    by_cases hc : 1 / 4 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 4
    · simp only [h, hc, and_self, ↓reduceIte] at hx; linarith
    · simp only [h, hc, ↓reduceIte]
  let θ₀ : ESState 1 := (e, 0)
  have hθ₀_ne : θ₀.1 ≠ 0 := by
    intro h0; have := congrArg norm h0; rw [he_norm, norm_zero] at this; norm_num at this
  have hθ₀_le : h θ₀.1 ≤ 2 := by
    dsimp only [h, f, θ₀]; rw [he_norm]; split_ifs with hc <;> linarith
  let z : EuclideanSpace ℝ (Fin 1) := (-(1 / 2 : ℝ)) • e
  have hcand : θ₀.1 + esSigma θ₀ • z = ((1 / 2 : ℝ)) • e := by
    dsimp only [θ₀, z]
    rw [esSigma_mk, Real.exp_zero, one_smul]
    rw [show e + (-(1 / 2 : ℝ)) • e = (1 : ℝ) • e + (-(1 / 2 : ℝ)) • e by rw [one_smul],
      ← add_smul]
    norm_num
  have hcand_norm : ‖θ₀.1 + esSigma θ₀ • z‖ = 1 / 2 := by
    rw [hcand, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hf_acc : f (θ₀.1 + esSigma θ₀ • z) ≤ f θ₀.1 := by
    dsimp only [f, θ₀]; rw [hcand_norm, he_norm]; norm_num
  have hh_rej : h θ₀.1 < h (θ₀.1 + esSigma θ₀ • z) := by
    have h1 : h θ₀.1 = 1 / 2 := by
      dsimp only [h, f, θ₀]; rw [he_norm]; split_ifs with hc <;> linarith
    have h2 : h (θ₀.1 + esSigma θ₀ • z) = 10 := by
      dsimp only [h]; rw [hcand_norm]; split_ifs with hc
      · rfl
      · exfalso; exact hc ⟨by norm_num, by norm_num⟩
    linarith
  refine ⟨f, h, 2, θ₀, z, hf_asm1, hh_mem, hh_min, hθ₀_ne, hθ₀_le, ?_⟩
  intro heq
  have hsnd := congrArg Prod.snd heq
  rw [esNext_snd, esNext_snd] at hsnd
  simp only [not_le.mpr hh_rej, hf_acc, ↓reduceIte] at hsnd
  have hlog_eq : Real.log p.αDown = Real.log p.αUp := by linarith
  have hlt := Real.log_lt_log p.αDown_pos p.αDown_lt_αUp
  linarith

/-- Shared hyperparameter and sphere helpers used across errata and non-vacuity proofs. -/
private noncomputable def scaledParams (t c : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hc : 0 < c) :
    ESParams where
  αUp := Real.exp ((1 - t) * c)
  αDown := Real.exp (-t * c)
  one_lt_αUp := Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr ht1) hc)
  αDown_pos := Real.exp_pos _
  αDown_lt_one := Real.exp_lt_one_iff.mpr (by nlinarith)

private lemma scaledParams_log_ratio (t c : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hc : 0 < c) :
    Real.log ((scaledParams t c ht0 ht1 hc).αUp / (scaledParams t c ht0 ht1 hc).αDown) = c := by
  dsimp only [scaledParams]
  rw [← Real.exp_sub, Real.log_exp]
  ring

private lemma scaledParams_pTarget (t c : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hc : 0 < c) :
    (scaledParams t c ht0 ht1 hc).pTarget = t := by
  rw [ESParams.pTarget_def, scaledParams_log_ratio t c ht0 ht1 hc]
  dsimp only [scaledParams]
  rw [one_div, Real.log_inv, Real.log_exp]
  field_simp [hc.ne']

private lemma scaledParams_ratio (t c : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hc : 0 < c) :
    (scaledParams t c ht0 ht1 hc).αDown / (scaledParams t c ht0 ht1 hc).αUp = Real.exp (-c) := by
  dsimp only [scaledParams]
  rw [← Real.exp_sub]
  congr 1; ring

/-- Sphere objective `f(x) = (1/2) ‖x‖^2` in dimension `d` satisfies Assumption 1 with `L = U = 1`.
-/
private lemma unitSphere_satisfiesAsm1 (d : ℕ) :
    SatisfiesAsm1 1 1 (quadFormObj (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hEq : quadFormObj (1 : Matrix (Fin 0) (Fin 0) ℝ) = fun _ ↦ 0 := by
      ext x; rw [Subsingleton.elim x 0]; simp [quadFormObj_def]
    rw [hEq]
    refine
      { L_pos := one_pos
        L_le_U := le_rfl
        measurable := measurable_const
        contDiff := contDiff_const
        strongConvex := (isStronglyConvexOn_iff).mpr ⟨differentiable_const 0, fun x _ y _ ↦ by
          rw [Subsingleton.elim x 0, Subsingleton.elim y 0]; simp⟩
        lipschitzSmooth := (isLipschitzSmoothOn_iff).mpr ⟨differentiable_const 0, fun x _ y _ ↦ by
          rw [Subsingleton.elim x 0, Subsingleton.elim y 0]; simp⟩
        map_zero := rfl
        pos_of_ne_zero := fun x hx ↦ (hx (Subsingleton.elim x 0)).elim }
  · have hH : (1 : Matrix (Fin d) (Fin d) ℝ).IsSymm := Matrix.transpose_one
    exact (div_supMeanQ_quadFormObj_eq_div_trace hd one_pos le_rfl hH fun x ↦ by
      have hmul : WithLp.toLp 2 ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec x.ofLp) = x := by
        ext i; simp [Matrix.one_mulVec]
      rw [hmul, real_inner_self_eq_norm_sq, one_mul]
      exact ⟨le_rfl, le_rfl⟩).1

/-- High-dimensional (`d > 3`) stochastic counterexample refuting both Proposition 3
(`prop:f-norm`, Eq. `eq:limsup`, L558–580) and Theorem 1 (`theorem:lower`, L1680–1741) when
`classT` is replaced by the literal Definition 3 wording `classTUnrepaired` (`def:problem`, L487):
for `f(x) = (1/2) ‖x‖^2 ∈ classS d 1 1` and `h(x) = 0` at `0`, `1/2` at `e₀`, and `10` elsewhere,
`h ∈ classTUnrepaired 2 f` with unique global minimum `xOpt = 0`, yet under i.i.d. `stdGaussian`
perturbations the `(1+1)`-ES Markov chain started at `(e₀, 0)` almost surely rejects every
candidate and remains at `e₀` forever (`IsUpperConvergenceRate P p h 0 θ₀ z 0`), violating both
`exp(-0) ≤ exp(-upperConvRateBound p 1 f)` and Proposition 3's `limsup` equality. -/
theorem erratum_prop_f_norm_and_thm1_unrepaired_counterexample :
    ∃ (d : ℕ) (p : ESParams) (f h : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
      (θ₀ : ESState d) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
      3 < d ∧
      f ∈ classS d 1 1 ∧
      h ∈ classTUnrepaired γ f ∧
      (∀ x, x ≠ 0 → h 0 < h x) ∧
      θ₀.1 ≠ 0 ∧
      h (esTranslateState 0 θ₀).1 ≤ γ ∧
      p.pTarget ∈ intervalIq f ∧
      (∀ k, Measurable (z k)) ∧
      iIndepFun z P ∧
      (∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) ∧
      IsUpperConvergenceRate P p h 0 θ₀ z 0 ∧
      ¬ (Real.exp (-0) ≤ Real.exp (-upperConvRateBound p 1 f)) ∧
      ¬ (∀ᵐ ω ∂P,
          limsup (fun t ↦ logDistRate
            (fun k ↦ (esChain p h (esTranslateState 0 θ₀) z k ω).1) 0 t) atTop =
          limsup (fun t : ℕ ↦
            (((2 * (t : ℝ))⁻¹ *
              Real.log (f (esChain p f θ₀ z t ω).1 / f θ₀.1) : ℝ) : EReal)) atTop) := by
  have hcdf_lo : stdNormalCdf (-√(2 / Real.pi)) < 1 / 2 := by
    rw [← stdNormalCdf_zero]
    exact strictMono_stdNormalCdf (by
      have : 0 < √(2 / Real.pi) := Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)
      linarith)
  set qLow : ℝ := (stdNormalCdf (-√(2 / Real.pi)) + 1 / 2) / 2
  have hqLow : qLow ∈ Set.Ioo (stdNormalCdf (-√(2 / Real.pi))) (1 / 2) :=
    ⟨by dsimp only [qLow]; linarith, by dsimp only [qLow]; linarith⟩
  set t : ℝ := (qLow + 1 / 2) / 2
  have ht_pos : 0 < t := by dsimp only [t]; linarith [(stdNormalCdf_pos _).trans hqLow.1]
  have ht_lt_one : t < 1 := by dsimp only [t]; linarith [hqLow.2]
  let p : ESParams := scaledParams t (1 / 2) ht_pos ht_lt_one (by norm_num)
  have hp_t : p.pTarget = t := scaledParams_pTarget t (1 / 2) ht_pos ht_lt_one (by norm_num)
  obtain ⟨D₁, _, hD₁⟩ := cor_tr_cond (L := 1) (U := 1) one_pos le_rfl
  obtain ⟨D₂, _, hD₂⟩ := uniform_mem_intervalIq (L := 1) (U := 1) one_pos le_rfl hqLow
  let d : ℕ := max 4 (max D₁ D₂)
  have hd_gt : 3 < d := by dsimp only [d]; omega
  have hd_pos : 0 < d := by omega
  let f : EuclideanSpace ℝ (Fin d) → ℝ := quadFormObj (1 : Matrix (Fin d) (Fin d) ℝ)
  have hf1 : SatisfiesAsm1 1 1 f := unitSphere_satisfiesAsm1 d
  have hf2 : SatisfiesAsm2 f := hD₁ d ((le_max_left _ _).trans (le_max_right 4 _)) f hf1
  have hfS : f ∈ classS d 1 1 := mem_classS.mpr ⟨hf1, hf2⟩
  have hqL_mem : qLow ∈ intervalIq f :=
    hD₂ d ((le_max_right _ _).trans (le_max_right 4 _)) f hf1
  have hp_mem : p.pTarget ∈ intervalIq f := by
    rw [intervalIq_def, Set.mem_Ioo] at hqL_mem ⊢
    rw [hp_t]
    exact ⟨hqL_mem.1.trans (by dsimp only [t]; linarith [hqLow.2]),
      by dsimp only [t]; linarith [hqLow.2]⟩
  let i₀ : Fin d := ⟨0, hd_pos⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0; have := congrArg norm h0; rw [he₀_norm, norm_zero] at this; norm_num at this
  have hf_e₀ : f e₀ = 1 / 2 := by
    dsimp only [f]
    rw [quadFormObj_def]
    have hmul : WithLp.toLp 2 ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec e₀.ofLp) = e₀ := by
      ext i; simp [Matrix.one_mulVec]
    rw [hmul, real_inner_self_eq_norm_sq, he₀_norm]
    norm_num
  let h : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ if x = 0 then 0 else if x = e₀ then 1 / 2 else 10
  have hh_meas : Measurable h :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton e₀) measurable_const measurable_const)
  have hh_min : ∀ x, x ≠ 0 → h 0 < h x := fun x hx ↦ by
    simp only [h, ↓reduceIte, hx]
    split_ifs <;> norm_num
  have hh_mem : h ∈ classTUnrepaired 2 f := by
    refine mem_classTUnrepaired.mpr ⟨hh_meas, id, 0, strictMono_id, hh_min, fun x hx ↦ ?_⟩
    simp only [id_eq, sub_zero]
    by_cases hx0 : x = 0
    · subst hx0; simp only [h, ↓reduceIte, hf1.map_zero]
    · by_cases hxe : x = e₀
      · subst hxe; simp only [h, he₀_ne, ↓reduceIte, hf_e₀]
      · simp only [h, hx0, hxe, ↓reduceIte] at hx; linarith
  let θ₀ : ESState d := (e₀, 0)
  have htr0 : esTranslateState 0 θ₀ = θ₀ := by
    apply Prod.ext
    · simp only [θ₀, esTranslateState_fst, add_zero]
    · simp only [θ₀, esTranslateState_snd]
  have hγ_le : h (esTranslateState 0 θ₀).1 ≤ 2 := by
    rw [htr0]; simp only [θ₀, h, he₀_ne, ↓reduceIte]; norm_num
  let Ω := ℕ → EuclideanSpace ℝ (Fin d)
  let mΩ : MeasurableSpace Ω := MeasurableSpace.pi
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  have : IsProbabilityMeasure P := inferInstance
  let z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ ω k
  have hz_meas : ∀ k, Measurable (z k) := fun k ↦ measurable_pi_apply k
  have hz_indep : iIndepFun z P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hz_law : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P := fun k ↦
    { aemeasurable := (hz_meas k).aemeasurable
      map_eq := (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) k).map_eq }
  have hgauss_sing : ∀ a : EuclideanSpace ℝ (Fin d),
      stdGaussian (EuclideanSpace ℝ (Fin d)) {a} = 0 := fun a ↦ by
    have : Nonempty (Fin d) := ⟨i₀⟩
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))) {a} = 0 := measure_singleton a
    rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _ hvol
  have hae_ne : ∀ (k : ℕ) (a : EuclideanSpace ℝ (Fin d)), ∀ᵐ ω ∂P, z k ω ≠ a := fun k a ↦ by
    rw [ae_iff]
    have hset : {ω : Ω | ¬ z k ω ≠ a} = z k ⁻¹' {a} := by ext ω; simp
    rw [hset, ← Measure.map_apply (hz_meas k) (measurableSet_singleton a), (hz_law k).map_eq]
    exact hgauss_sing a
  let σ : ℕ → ℝ := fun k ↦ Real.exp ((k : ℝ) * Real.log p.αDown)
  have hae_avoid : ∀ᵐ ω ∂P, ∀ k : ℕ, z k ω ≠ 0 ∧ z k ω ≠ -(σ k)⁻¹ • e₀ :=
    ae_all_iff.mpr fun k ↦ (hae_ne k 0).and (hae_ne k (-(σ k)⁻¹ • e₀))
  have hae_stall : ∀ᵐ ω ∂P, ∀ k : ℕ,
      esChain p h θ₀ z k ω = (e₀, (k : ℝ) * Real.log p.αDown) := by
    filter_upwards [hae_avoid] with ω hω k
    induction k with
    | zero => simp [θ₀]
    | succ k ih =>
      rw [esChain_succ, ih]
      have hσ_ne : σ k ≠ 0 := (Real.exp_pos _).ne'
      let cand : EuclideanSpace ℝ (Fin d) := e₀ + σ k • z k ω
      have hcand0 : cand ≠ 0 := by
        intro hc
        apply (hω k).2
        have h1 : σ k • z k ω = -e₀ := eq_neg_of_add_eq_zero_right hc
        rw [← inv_smul_smul₀ hσ_ne (z k ω), h1, smul_neg, neg_smul]
      have hcande : cand ≠ e₀ := by
        intro hc
        have h1 : σ k • z k ω = 0 := by
          have h0 := congrArg (· - e₀) hc
          simpa only [cand, add_sub_cancel_left, sub_self] using h0
        exact (hω k).1 ((smul_eq_zero.mp h1).resolve_left hσ_ne)
      have hrej : ¬ h cand ≤ h e₀ := by
        have hc_val : h cand = 10 := by simp [h, hcand0, hcande]
        have he_val : h e₀ = 1 / 2 := by simp [h, he₀_ne]
        linarith
      apply Prod.ext
      · rw [esNext_fst, esSigma_mk]
        split_ifs with hacc
        · exact (hrej hacc).elim
        · rfl
      · rw [esNext_snd, esSigma_mk]
        split_ifs with hacc
        · exact (hrej hacc).elim
        · push_cast; ring
  have hcr0 : IsUpperConvergenceRate P p h 0 θ₀ z 0 := by
    rw [isUpperConvergenceRate_iff]
    filter_upwards [hae_stall] with ω hω
    have hseq : (fun t : ℕ ↦ logDistRate (fun k ↦ (esChain p h θ₀ z k ω).1) 0 t) =
        fun _ : ℕ ↦ ((0 : ℝ) : EReal) := by
      ext t
      rw [logDistRate_def, hω t, hω 0, sub_zero, he₀_norm, div_one, Real.log_one, mul_zero]
    rw [hseq, neg_zero, limsup_const]
  have hB_pos : 0 < upperConvRateBound p 1 f := upperConvRateBound_pos hd_pos hfS p hp_mem
  have hnot_thm1 : ¬ (Real.exp (-0) ≤ Real.exp (-upperConvRateBound p 1 f)) := by
    rw [neg_zero, Real.exp_zero, not_le, Real.exp_lt_one_iff]
    linarith
  have hnot_prop3 : ¬ (∀ᵐ ω ∂P,
      limsup (fun t ↦ logDistRate
        (fun k ↦ (esChain p h (esTranslateState 0 θ₀) z k ω).1) 0 t) atTop =
      limsup (fun t : ℕ ↦
        (((2 * (t : ℝ))⁻¹ *
          Real.log (f (esChain p f θ₀ z t ω).1 / f θ₀.1) : ℝ) : EReal)) atTop) := by
    intro hprop
    obtain ⟨qL, qH, hqL, hqH, hlo, hhi⟩ :=
      exists_qLow_qHigh_of_mem_intervalIq hd_pos hf1 p hp_mem
    have hpair : IsAdmissiblePair p f qL qH :=
      (isAdmissiblePair_iff p f qL qH).mpr ⟨hqL, hqH, hlo, hhi⟩
    have hdr_pos : 0 < pairDrift p 1 f qL qH := by
      rw [pairDrift_def]
      exact mul_pos (lt_min (div_pos (potentialW_pos hd_pos hfS hqL hqH) (by norm_num))
        p.log_ratio_pos) (lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi))
    have hobj := ae_limsup_log_obj_le_neg_pairDrift hd_gt p hfS hpair
      (mem_esStateZero.mpr (show θ₀.1 ≠ 0 from he₀_ne)) hz_meas hz_indep hz_law
    have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
    obtain ⟨ω, ⟨heq, hzero⟩, hle⟩ :=
      ((hprop.and (isUpperConvergenceRate_iff.mp hcr0)).and hobj).exists
    rw [htr0, hzero, neg_zero] at heq
    rw [← heq] at hle
    linarith [EReal.coe_le_coe_iff.mp hle]
  exact ⟨d, p, f, h, 2, θ₀, Ω, mΩ, P, inferInstance, z, hd_gt, hfS, hh_mem, hh_min,
    he₀_ne, hγ_le, hp_mem, hz_meas, hz_indep, hz_law, hcr0, hnot_thm1, hnot_prop3⟩

/-! ### Erratum 2: Non-Existence of the Limit in Corollary 4(iii) (`cor:upper`, Eq. `eq:order_B`) -/

/-- For `L = U = 1` and `d > 0`, every `f` satisfying Assumption 1 has `supMeanQ f = d`. -/
private lemma supMeanQ_eq_dim_of_one_one {d : ℕ} (hd : 0 < d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : SatisfiesAsm1 1 1 f) : supMeanQ f = (d : ℝ) := by
  have hlo := mul_L_le_supMeanQ hd hf
  have hhi := supMeanQ_le_mul_U hd hf
  linarith

/-- Counterexample for the limit assertion in Corollary 4 (`cor:upper`, Eq. `eq:order_B`,
L1744–1766): for `L = U = 1`, there exist fixed `qLow ∈ (Φ(-√(2/π)), 1/2)`, `qHigh < 1/2`, and a
`d`-dependent hyperparameter sequence `p : ℕ → ESParams` satisfying every stated hypothesis of
Corollary 4 (including a uniform margin `δ > 0` separating `pTarget` from `qLow` and `qHigh`), such
that `d ↦ sInf (normalizedUpperRate (p d) 1 '' classS d 1 1)` fails to converge as `d → ∞`.
Choosing `pTarget = 1/2 - η` near `1/2`, `c(d) = log(α_↑ / α_↓) = ε₀ / (d + 1)` on even `d`, and
`c(d) = 1` on odd `d` yields a lower bound `≥ η / 4` on sufficiently large even `d` and an upper
bound `< η / 8` on sufficiently large odd `d`. -/
theorem erratum_cor_upper_nonconvergence_counterexample :
    ∃ (qLow qHigh : ℝ) (p : ℕ → ESParams),
      qLow ∈ Set.Ioo (stdNormalCdf (-√(2 / Real.pi))) (1 / 2) ∧
      qHigh < 1 / 2 ∧
      (∀ d, stdNormalCdf (((p d).αDown / (p d).αUp) * stdNormalInvCdf qLow) < qHigh) ∧
      (∀ d, qLow < (p d).pTarget) ∧
      (∀ d, (p d).pTarget < qHigh) ∧
      (∃ δ > 0, ∀ d, δ ≤ min ((p d).pTarget - qLow) (qHigh - (p d).pTarget)) ∧
      ¬ ∃ ℓ : ℝ, Tendsto (fun d : ℕ ↦
        sInf (normalizedUpperRate (p d) 1 '' classS d 1 1)) atTop (𝓝 ℓ) := by
  have hsq_pos : 0 < √(2 / Real.pi) := Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)
  have hsq_lt_one : √(2 / Real.pi) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hcdf_lo : stdNormalCdf (-√(2 / Real.pi)) < 1 / 2 := by
    rw [← stdNormalCdf_zero]
    exact strictMono_stdNormalCdf (by linarith)
  set qLow : ℝ := (stdNormalCdf (-√(2 / Real.pi)) + 1 / 2) / 2
  have hqLow : qLow ∈ Set.Ioo (stdNormalCdf (-√(2 / Real.pi))) (1 / 2) :=
    ⟨by dsimp only [qLow]; linarith, by dsimp only [qLow]; linarith⟩
  have hqLow_pos : 0 < qLow := (stdNormalCdf_pos _).trans hqLow.1
  have hinv_qLow_neg : stdNormalInvCdf qLow < 0 := stdNormalInvCdf_neg hqLow_pos hqLow.2
  set qCrit : ℝ := stdNormalCdf (Real.exp (-1) * stdNormalInvCdf qLow)
  have hqCrit_lt : qCrit < 1 / 2 := by
    rw [← stdNormalCdf_zero]
    exact strictMono_stdNormalCdf (mul_neg_of_pos_of_neg (Real.exp_pos _) hinv_qLow_neg)
  have hqLow_lt_qCrit : qLow < qCrit := by
    have h1 : stdNormalInvCdf qLow < Real.exp (-1) * stdNormalInvCdf qLow := by
      have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      nlinarith
    have h2 := strictMono_stdNormalCdf h1
    rwa [stdNormalCdf_stdNormalInvCdf hqLow_pos (by linarith [hqLow.2])] at h2
  have hcdf1_gt : 1 / 2 < stdNormalCdf 1 := by
    rw [← stdNormalCdf_zero]
    exact strictMono_stdNormalCdf one_pos
  set η : ℝ := min ((1 / 2 - qCrit) / 2) ((stdNormalCdf 1 - 1 / 2) / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη_crit : η ≤ (1 / 2 - qCrit) / 2 := min_le_left _ _
  have hη_cdf1 : η ≤ (stdNormalCdf 1 - 1 / 2) / 2 := min_le_right _ _
  set t : ℝ := 1 / 2 - η
  set qHigh : ℝ := 1 / 2 - η / 2
  have hqCrit_lt_t : qCrit < t := by dsimp only [t]; linarith
  have ht_pos : 0 < t := (stdNormalCdf_pos _).trans hqCrit_lt_t
  have ht_lt_one : t < 1 := by dsimp only [t]; linarith
  have hqLow_lt_t : qLow < t := hqLow_lt_qCrit.trans hqCrit_lt_t
  have ht_lt_qHigh : t < qHigh := by dsimp only [t, qHigh]; linarith
  have hqHigh_lt : qHigh < 1 / 2 := by dsimp only [qHigh]; linarith
  have hqHigh_pos : 0 < qHigh := ht_pos.trans ht_lt_qHigh
  have hqHigh_Ioo : qHigh ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hqHigh_pos, hqHigh_lt⟩
  have hinv_qLow_lt : stdNormalInvCdf (1 - qLow) < √(2 / Real.pi) := by
    rw [← stdNormalInvCdf_stdNormalCdf (√(2 / Real.pi))]
    refine strictMonoOn_stdNormalInvCdf ⟨by linarith [hqLow.2], by linarith⟩
      ⟨stdNormalCdf_pos _, stdNormalCdf_lt_one _⟩ ?_
    have hneg := stdNormalCdf_neg (√(2 / Real.pi))
    linarith [hqLow.1]
  have hinv_qHigh_pos : 0 < stdNormalInvCdf (1 - qHigh) :=
    stdNormalInvCdf_pos (by linarith) (by linarith)
  set wLim : ℝ :=
    2 * stdNormalInvCdf (1 - qHigh) * (√(2 / Real.pi) - stdNormalInvCdf (1 - qLow)) * qLow
  have hwLim_pos : 0 < wLim := by
    dsimp only [wLim]; exact mul_pos (mul_pos (by positivity) (by linarith)) hqLow_pos
  set ε₀ : ℝ := min (1 : ℝ) (wLim / 8)
  have hε₀_pos : 0 < ε₀ := lt_min one_pos (by positivity)
  have hε₀_le_one : ε₀ ≤ 1 := min_le_left _ _
  have hε₀_le_w : ε₀ ≤ wLim / 8 := min_le_right _ _
  let c : ℕ → ℝ := fun d ↦ if Even d then ε₀ / ((d : ℝ) + 1) else 1
  have hc_pos : ∀ d, 0 < c d := fun d ↦ by
    dsimp only [c]; split_ifs
    · positivity
    · exact one_pos
  have hc_le_one : ∀ d, c d ≤ 1 := fun d ↦ by
    dsimp only [c]; split_ifs
    · rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) d]
    · exact le_rfl
  let p : ℕ → ESParams := fun d ↦ scaledParams t (c d) ht_pos ht_lt_one (hc_pos d)
  have hp_target : ∀ d, (p d).pTarget = t := fun d ↦ scaledParams_pTarget t (c d) _ _ _
  have hp_log : ∀ d, Real.log ((p d).αUp / (p d).αDown) = c d :=
    fun d ↦ scaledParams_log_ratio t (c d) _ _ _
  have hqHigh_lo : ∀ d,
      stdNormalCdf (((p d).αDown / (p d).αUp) * stdNormalInvCdf qLow) < qHigh := by
    intro d
    rw [show (p d).αDown / (p d).αUp = Real.exp (-c d) from scaledParams_ratio t (c d) _ _ _]
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-c d) :=
      Real.exp_le_exp.mpr (by linarith [hc_le_one d])
    have hmul_le : Real.exp (-c d) * stdNormalInvCdf qLow ≤
        Real.exp (-1) * stdNormalInvCdf qLow :=
      mul_le_mul_of_nonpos_right hexp_ge hinv_qLow_neg.le
    exact (strictMono_stdNormalCdf.monotone hmul_le).trans_lt (hqCrit_lt_t.trans ht_lt_qHigh)
  refine ⟨qLow, qHigh, p, hqLow, hqHigh_lt, hqHigh_lo,
    fun d ↦ by rw [hp_target d]; exact hqLow_lt_t,
    fun d ↦ by rw [hp_target d]; exact ht_lt_qHigh,
    ⟨η / 2, by positivity, fun d ↦ by
      rw [hp_target d]
      exact le_min (by dsimp only [t]; linarith) (by dsimp only [t, qHigh]; linarith)⟩,
    ?_⟩
  rintro ⟨ℓ, hlim⟩
  obtain ⟨D₁, _, hD₁⟩ := cor_tr_cond (L := 1) (U := 1) one_pos le_rfl
  obtain ⟨D₂, _, hD₂⟩ := uniform_mem_intervalIq (L := 1) (U := 1) one_pos le_rfl hqLow
  obtain ⟨D₃, _, hD₃⟩ := uniform_potentialW_ratio_near (L := 1) (U := 1) one_pos le_rfl
    hqLow hqHigh_Ioo (ε := wLim / 2) (by positivity)
  have hinv_t_lt_one : stdNormalInvCdf (1 - t) < 1 := by
    calc stdNormalInvCdf (1 - t)
        < stdNormalInvCdf (stdNormalCdf 1) :=
          strictMonoOn_stdNormalInvCdf ⟨by linarith, by linarith⟩
            ⟨stdNormalCdf_pos 1, stdNormalCdf_lt_one 1⟩ (by dsimp only [t]; linarith)
      _ = 1 := stdNormalInvCdf_stdNormalCdf 1
  have hEven_ge : ∀ d : ℕ, max 4 (max D₁ (max D₂ D₃)) ≤ d → Even d →
      η / 4 ≤ sInf (normalizedUpperRate (p d) 1 '' classS d 1 1) := by
    intro d hd heven
    have hd_pos : 0 < d := by omega
    have hAsm2 : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesAsm1 1 1 f → SatisfiesAsm2 f :=
      hD₁ d ((le_max_left _ _).trans ((le_max_right 4 _).trans hd))
    have hS_ne : (classS d 1 1).Nonempty := by
      let f₀ := quadFormObj (1 : Matrix (Fin d) (Fin d) ℝ)
      have hf₀1 := unitSphere_satisfiesAsm1 d
      exact ⟨f₀, mem_classS.mpr ⟨hf₀1, hAsm2 f₀ hf₀1⟩⟩
    refine le_csInf (hS_ne.image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    have hf1 := (mem_classS.mp hf).1
    have hsup : supMeanQ f = (d : ℝ) := supMeanQ_eq_dim_of_one_one hd_pos hf1
    have hqL : qLow ∈ intervalIq f :=
      hD₂ d (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right 4 _).trans hd)) f hf1
    have hqH : qHigh ∈ intervalIqHigh (p d) f qLow :=
      mem_intervalIqHigh_of_gt hd_pos hf1 (p d) hqL (hqHigh_lo d) hqHigh_lt
    have hpair : IsAdmissiblePair (p d) f qLow qHigh :=
      (isAdmissiblePair_iff _ _ _ _).mpr ⟨hqL, hqH, by rw [hp_target d]; exact hqLow_lt_t,
        by rw [hp_target d]; exact ht_lt_qHigh⟩
    have hW_near := hD₃ d (((le_max_right _ _).trans (le_max_right _ _)).trans
      ((le_max_right 4 _).trans hd)) f hf1
    have h1d_pos : (0 : ℝ) < 1 / (d : ℝ) := by positivity
    have hW_lo : (wLim / 2) * (1 / (d : ℝ)) ≤ potentialW 1 f qLow qHigh := by
      rw [hsup] at hW_near
      have h1 : wLim / 2 < potentialW 1 f qLow qHigh / (1 / (d : ℝ)) := by
        linarith [(abs_lt.mp hW_near).1]
      exact (lt_div_iff₀ h1d_pos).mp h1 |>.le
    have hcd_eq : c d = ε₀ / ((d : ℝ) + 1) := by dsimp only [c]; simp only [heven, ↓reduceIte]
    have hcd_le_1d : c d ≤ 1 / (d : ℝ) := by
      rw [hcd_eq]
      calc ε₀ / ((d : ℝ) + 1) ≤ 1 / ((d : ℝ) + 1) :=
            div_le_div_of_nonneg_right hε₀_le_one (by positivity)
        _ ≤ 1 / (d : ℝ) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have hcd_le_w4 : c d ≤ potentialW 1 f qLow qHigh / 4 := by
      rw [hcd_eq]
      calc ε₀ / ((d : ℝ) + 1) ≤ (wLim / 8) / (d : ℝ) := by
            calc ε₀ / ((d : ℝ) + 1) ≤ (wLim / 8) / ((d : ℝ) + 1) :=
                  div_le_div_of_nonneg_right hε₀_le_w (by positivity)
              _ ≤ (wLim / 8) / (d : ℝ) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = ((wLim / 2) * (1 / (d : ℝ))) / 4 := by ring
        _ ≤ potentialW 1 f qLow qHigh / 4 := by linarith
    have hmin_denom : min (1 / supMeanQ f) (Real.log ((p d).αUp / (p d).αDown)) = c d := by
      rw [hsup, hp_log d]; exact min_eq_right hcd_le_1d
    rw [normalizedUpperRate_def, hmin_denom, le_div_iff₀ (hc_pos d)]
    have hdrift : (η / 2) * c d ≤ pairDrift (p d) 1 f qLow qHigh := by
      rw [pairDrift_def, hp_log d, hp_target d, min_eq_right hcd_le_w4]
      have hgap : η / 2 ≤ min (t - qLow) (qHigh - t) :=
        le_min (by dsimp only [t]; linarith) (by dsimp only [t, qHigh]; linarith)
      have := mul_le_mul_of_nonneg_left hgap (hc_pos d).le
      linarith
    calc (η / 4) * c d = (1 / 2) * ((η / 2) * c d) := by ring
      _ ≤ (1 / 2) * pairDrift (p d) 1 f qLow qHigh := by linarith
      _ ≤ upperConvRateBound (p d) 1 f := le_upperConvRateBound (p d) 1 f hpair
  have hOdd_le : ∀ d : ℕ, max 4 (max D₁ (max D₂ D₃)) ≤ d → ¬ Even d →
      sInf (normalizedUpperRate (p d) 1 '' classS d 1 1) ≤ η / 8 := by
    intro d hd hodd
    have hd_pos : 0 < d := by omega
    have hAsm2 : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesAsm1 1 1 f → SatisfiesAsm2 f :=
      hD₁ d ((le_max_left _ _).trans ((le_max_right 4 _).trans hd))
    let f₀ := quadFormObj (1 : Matrix (Fin d) (Fin d) ℝ)
    have hf₀1 : SatisfiesAsm1 1 1 f₀ := unitSphere_satisfiesAsm1 d
    have hf₀S : f₀ ∈ classS d 1 1 := mem_classS.mpr ⟨hf₀1, hAsm2 f₀ hf₀1⟩
    have hbdd : BddBelow (normalizedUpperRate (p d) 1 '' classS d 1 1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      rw [normalizedUpperRate_def]
      have hf1 := (mem_classS.mp hf).1
      have hM_pos : 0 < min (1 / supMeanQ f) (Real.log ((p d).αUp / (p d).αDown)) :=
        lt_min (div_pos one_pos (supMeanQ_pos hd_pos hf1)) (p d).log_ratio_pos
      have hB_nn : 0 ≤ upperConvRateBound (p d) 1 f :=
        le_of_lt (upperConvRateBound_pos hd_pos hf (p d)
          (by
            have hqL := hD₂ d (((le_max_left _ _).trans (le_max_right _ _)).trans
              ((le_max_right 4 _).trans hd)) f hf1
            rw [intervalIq_def, Set.mem_Ioo] at hqL ⊢
            exact ⟨hqL.1.trans (by rw [hp_target d]; exact hqLow_lt_t),
              by rw [hp_target d]; exact ht_lt_qHigh.trans hqHigh_lt⟩))
      exact div_nonneg hB_nn hM_pos.le
    refine (csInf_le hbdd ⟨f₀, hf₀S, rfl⟩).trans ?_
    have hsup : supMeanQ f₀ = (d : ℝ) := supMeanQ_eq_dim_of_one_one hd_pos hf₀1
    have hcd_eq : c d = 1 := by dsimp only [c]; simp only [hodd, ↓reduceIte]
    have h1d_le_1 : 1 / (d : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hd_pos
    have hmin_denom : min (1 / supMeanQ f₀) (Real.log ((p d).αUp / (p d).αDown)) = 1 / (d : ℝ) := by
      rw [hsup, hp_log d, hcd_eq]; exact min_eq_left h1d_le_1
    have h1d_pos : (0 : ℝ) < 1 / (d : ℝ) := by positivity
    rw [normalizedUpperRate_def, hmin_denom, div_le_iff₀ h1d_pos]
    refine upperConvRateBound_le_of_forall (p d) 1 f₀ (by positivity) fun qL' qH' hpair' ↦ ?_
    obtain ⟨hqL', hqH', hlo', hhi'⟩ := (isAdmissiblePair_iff _ _ _ _).mp hpair'
    rw [hp_target d] at hlo' hhi'
    have hqH'_Ioo := intervalIqHigh_subset_Ioo (p d) f₀ qL' hqH'
    have hbInf_le : bInfHigh f₀ qH' ≤ 2 * stdNormalInvCdf (1 - qH') :=
      bInfHigh_le_two_invCdf hd_pos hf₀1 hqH'_Ioo
    have hinv_le : stdNormalInvCdf (1 - qH') < stdNormalInvCdf (1 - t) :=
      strictMonoOn_stdNormalInvCdf ⟨by linarith [hqH'_Ioo.2], by linarith [hqH'_Ioo.1]⟩
        ⟨by linarith [ht_lt_qHigh, hqHigh_lt], by linarith⟩ (by linarith)
    have hbInf_lt_two : bInfHigh f₀ qH' < 2 := by linarith
    have hbInf_pos : 0 < bInfHigh f₀ qH' := bInfHigh_pos hd_pos hf₀1 hqH'_Ioo
    have hκ_pos : 0 < kappaInf f₀ := zero_lt_one.trans_le (kappaInf_ge_one hd_pos hf₀1)
    obtain ⟨hv_lt, hqL'_hi, hbSup_lt⟩ := mem_intervalIq_bounds hd_pos hf₀1 hqL'
    have hbSup_pos : 0 < bSupLow f₀ qL' := bSupLow_pos hd_pos hf₀1 ⟨hv_lt, hqL'_hi⟩
    have hQ_le : constQ f₀ qL' ≤ 1 / 2 := (constQ_le_self hd_pos hf₀1 hqL').trans hqL'_hi.le
    have hW_le : potentialW 1 f₀ qL' qH' ≤ √(2 / Real.pi) * (1 / (d : ℝ)) := by
      rw [potentialW_def, hsup]
      have hdiff_le : √(2 / Real.pi) * kappaInf f₀ - bSupLow f₀ qL' ≤
          √(2 / Real.pi) * kappaInf f₀ := by linarith
      have hdiff_nn : 0 ≤ √(2 / Real.pi) * kappaInf f₀ - bSupLow f₀ qL' := by linarith
      have hprod_le : (bInfHigh f₀ qH' / kappaInf f₀) *
          (√(2 / Real.pi) * kappaInf f₀ - bSupLow f₀ qL') ≤ 2 * √(2 / Real.pi) := by
        calc (bInfHigh f₀ qH' / kappaInf f₀) *
              (√(2 / Real.pi) * kappaInf f₀ - bSupLow f₀ qL')
            ≤ (2 / kappaInf f₀) * (√(2 / Real.pi) * kappaInf f₀) :=
              mul_le_mul (div_le_div_of_nonneg_right hbInf_lt_two.le hκ_pos.le)
                hdiff_le hdiff_nn (by positivity)
          _ = 2 * √(2 / Real.pi) := by field_simp [hκ_pos.ne']
      have hnn1 : 0 ≤ (1 / (d : ℝ)) * (bInfHigh f₀ qH' / kappaInf f₀) *
          (√(2 / Real.pi) * kappaInf f₀ - bSupLow f₀ qL') :=
        mul_nonneg (mul_nonneg h1d_pos.le (div_nonneg hbInf_pos.le hκ_pos.le)) hdiff_nn
      calc (1 / (d : ℝ)) * (bInfHigh f₀ qH' / kappaInf f₀) *
            (√(2 / Real.pi) * kappaInf f₀ - bSupLow f₀ qL') * constQ f₀ qL'
          ≤ (1 / (d : ℝ)) * (bInfHigh f₀ qH' / kappaInf f₀) *
            (√(2 / Real.pi) * kappaInf f₀ - bSupLow f₀ qL') * (1 / 2) :=
            mul_le_mul_of_nonneg_left hQ_le hnn1
        _ = (1 / (d : ℝ)) * ((bInfHigh f₀ qH' / kappaInf f₀) *
            (√(2 / Real.pi) * kappaInf f₀ - bSupLow f₀ qL')) * (1 / 2) := by ring
        _ ≤ (1 / (d : ℝ)) * (2 * √(2 / Real.pi)) * (1 / 2) := by
            have := mul_le_mul_of_nonneg_left hprod_le h1d_pos.le
            linarith
        _ = √(2 / Real.pi) * (1 / (d : ℝ)) := by ring
    have hgap_le : min ((p d).pTarget - qL') (qH' - (p d).pTarget) ≤ η := by
      rw [hp_target d]
      exact (min_le_right _ _).trans (by dsimp only [t]; linarith [hqH'_Ioo.2])
    have hgap_nn : 0 ≤ min ((p d).pTarget - qL') (qH' - (p d).pTarget) := by
      rw [hp_target d]; exact le_min (by linarith) (by linarith)
    have hmin_le : min (potentialW 1 f₀ qL' qH' / 4) (Real.log ((p d).αUp / (p d).αDown)) ≤
        (1 / 4 : ℝ) * (1 / (d : ℝ)) := by
      calc min (potentialW 1 f₀ qL' qH' / 4) (Real.log ((p d).αUp / (p d).αDown))
          ≤ potentialW 1 f₀ qL' qH' / 4 := min_le_left _ _
        _ ≤ (√(2 / Real.pi) * (1 / (d : ℝ))) / 4 := by linarith
        _ ≤ (1 * (1 / (d : ℝ))) / 4 := by
            have := mul_le_mul_of_nonneg_right hsq_lt_one.le h1d_pos.le
            linarith
        _ = (1 / 4 : ℝ) * (1 / (d : ℝ)) := by ring
    rw [pairDrift_def]
    have hmul := mul_le_mul hmin_le hgap_le hgap_nn (by positivity)
    linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (η / 16) (by positivity)
  let M : ℕ := max N (max 4 (max D₁ (max D₂ D₃)))
  have h1 := hN (2 * M) (by omega)
  have h2 := hN (2 * M + 1) (by omega)
  have hge := hEven_ge (2 * M) (by omega) ⟨M, by omega⟩
  have hle := hOdd_le (2 * M + 1) (by omega) (by intro ⟨k, hk⟩; omega)
  rw [Real.dist_eq, abs_lt] at h1 h2
  linarith

/-! ### Joint Non-Vacuity Witness on a Genuine High-Dimensional Domain -/

/-- Joint non-vacuity of the main theorems (Theorem 1 `theorem:lower`, Theorem 2
`thm:lowerconvergencerate`, and Corollary 4 `cor:upper`): there exist a high dimension `d > 3`,
strictly separated curvature constants `0 < L < U` (`L = 1`, `U = 2`), a `d`-independent
`ESParams` sequence `p` satisfying every hypothesis of Corollary 4, a non-isotropic symmetric
quadratic objective `f ∈ classS d 1 2` (with Hessian diagonal entries `1` and `2`), a strictly
increasing nonlinear transform `h(x) = exp(f(x - xOpt))` with `h ∈ classT γ f`
(`h ∈ classP d 1 2 γ`), a genuine infinite product probability space `(Ω, P)` carrying i.i.d.
`stdGaussian` perturbations `z : ℕ → Ω → ℝ^d`, and a non-optimal initial state `θTilde₀` with
`h θTilde₀.1 ≤ γ` on which the almost-sure upper rate bound of Theorem 1 and lower rate bound of
Theorem 2 both hold simultaneously. -/
theorem joint_nonvacuity_main_theorems :
    ∃ (d : ℕ) (p : ESParams) (f h : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
      (xOpt : EuclideanSpace ℝ (Fin d)) (θTilde₀ : ESState d)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
      3 < d ∧
      f ∈ classS d 1 2 ∧
      h ∈ classT γ f ∧
      h ∈ classP d 1 2 γ ∧
      (∀ x, x ≠ xOpt → h xOpt < h x) ∧
      θTilde₀.1 ≠ xOpt ∧
      h θTilde₀.1 ≤ γ ∧
      p.pTarget ∈ intervalIq f ∧
      (∀ k, Measurable (z k)) ∧
      iIndepFun z P ∧
      (∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) ∧
      (0 < upperConvRateBound p 1 f) ∧
      (∀ᵐ ω ∂P,
        limsup (fun t : ℕ ↦ logDistRate (fun k ↦ (esChain p h θTilde₀ z k ω).1) xOpt t) atTop ≤
          ((-upperConvRateBound p 1 f : ℝ) : EReal)) ∧
      (∀ᵐ ω ∂P,
        ((-(1 / (d : ℝ)) : ℝ) : EReal) ≤
          liminf (fun t : ℕ ↦
            logDistRate (fun k ↦ (esChain p h θTilde₀ z k ω).1) xOpt t) atTop) := by
  have hcdf_lo : stdNormalCdf (-√(2 / Real.pi)) < 1 / 2 := by
    rw [← stdNormalCdf_zero]
    exact strictMono_stdNormalCdf (by
      have : 0 < √(2 / Real.pi) := Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)
      linarith)
  set qLow : ℝ := (stdNormalCdf (-√(2 / Real.pi)) + 1 / 2) / 2
  have hqLow : qLow ∈ Set.Ioo (stdNormalCdf (-√(2 / Real.pi))) (1 / 2) :=
    ⟨by dsimp only [qLow]; linarith, by dsimp only [qLow]; linarith⟩
  have hqLow_pos : 0 < qLow := (stdNormalCdf_pos _).trans hqLow.1
  set t : ℝ := (qLow + 1 / 2) / 2
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have ht_lt_one : t < 1 := by dsimp only [t]; linarith [hqLow.2]
  let p : ESParams := scaledParams t (1 / 2) ht_pos ht_lt_one (by norm_num)
  have hp_t : p.pTarget = t := scaledParams_pTarget t (1 / 2) ht_pos ht_lt_one (by norm_num)
  obtain ⟨D₁, hD₁_gt, hD₁⟩ := cor_tr_cond (L := 1) (U := 2) one_pos (by norm_num)
  obtain ⟨D₂, _, hD₂⟩ := uniform_mem_intervalIq (L := 1) (U := 2) one_pos (by norm_num) hqLow
  let d : ℕ := max 4 (max D₁ D₂)
  have hd_gt : 3 < d := by dsimp only [d]; omega
  have hd_pos : 0 < d := by omega
  -- Non-isotropic diagonal Hessian `H` with `H 0 0 = 1` and `H i i = 2` for `i ≠ 0`
  let i₀ : Fin d := ⟨0, hd_pos⟩
  let H : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.diagonal fun i : Fin d ↦ if i = i₀ then (1 : ℝ) else 2
  have hH_symm : H.IsSymm := Matrix.isSymm_diagonal _
  have hH_eig : ∀ x : EuclideanSpace ℝ (Fin d),
      (1 : ℝ) * ‖x‖ ^ 2 ≤ ⟪x, WithLp.toLp 2 (H.mulVec x.ofLp)⟫_ℝ ∧
        ⟪x, WithLp.toLp 2 (H.mulVec x.ofLp)⟫_ℝ ≤ 2 * ‖x‖ ^ 2 := by
    intro x
    have hnorm : ‖x‖ ^ 2 = ∑ i : Fin d, (x.ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hquad : ⟪x, WithLp.toLp 2 (H.mulVec x.ofLp)⟫_ℝ =
        ∑ i : Fin d, (if i = i₀ then (1 : ℝ) else 2) * (x.ofLp i) ^ 2 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, H,
        Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hnorm, hquad, one_mul, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
    · split_ifs <;> nlinarith [sq_nonneg (x.ofLp i)]
    · split_ifs <;> nlinarith [sq_nonneg (x.ofLp i)]
  let f : EuclideanSpace ℝ (Fin d) → ℝ := quadFormObj H
  have hf1 : SatisfiesAsm1 1 2 f :=
    (div_supMeanQ_quadFormObj_eq_div_trace hd_pos one_pos (by norm_num) hH_symm hH_eig).1
  have hf2 : SatisfiesAsm2 f := hD₁ d ((le_max_left _ _).trans (le_max_right 4 _)) f hf1
  have hfS : f ∈ classS d 1 2 := mem_classS.mpr ⟨hf1, hf2⟩
  have hqL_mem : qLow ∈ intervalIq f :=
    hD₂ d ((le_max_right _ _).trans (le_max_right 4 _)) f hf1
  have hp_mem : p.pTarget ∈ intervalIq f := by
    rw [intervalIq_def, Set.mem_Ioo] at hqL_mem ⊢
    rw [hp_t]
    exact ⟨hqL_mem.1.trans (by dsimp only [t]; linarith [hqLow.2]),
      by dsimp only [t]; linarith [hqLow.2]⟩
  let xOpt : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (f (x - xOpt))
  have hh_meas : Measurable h :=
    Real.measurable_exp.comp (hf1.measurable.comp (measurable_id.sub_const xOpt))
  have hh_min : ∀ x, x ≠ xOpt → h xOpt < h x := fun x hx ↦ by
    dsimp only [h]
    rw [sub_self, hf1.map_zero]
    exact Real.exp_lt_exp.mpr (hf1.pos_of_ne_zero (x - xOpt) (sub_ne_zero.mpr hx))
  let γ : ℝ := Real.exp 10
  have hhT : h ∈ classT γ f := by
    refine mem_classT.mpr ⟨hh_meas, Real.exp, xOpt, Real.exp_strictMono, hh_min, rfl, fun _ _ ↦ rfl⟩
  have hhP : h ∈ classP d 1 2 γ := mem_classP.mpr ⟨f, hfS, hhT⟩
  let θTilde₀ : ESState d := (0, 0)
  have hθ₀_ne : θTilde₀.1 ≠ xOpt := by
    intro h0
    have hval : xOpt.ofLp i₀ = 0 := by rw [← h0]; rfl
    simp [xOpt, EuclideanSpace.single] at hval
  have hθ₀_le : h θTilde₀.1 ≤ γ := by
    dsimp only [h, γ, θTilde₀]
    refine Real.exp_le_exp.mpr ?_
    have hnorm_xOpt : ‖(0 : EuclideanSpace ℝ (Fin d)) - xOpt‖ = 1 := by
      rw [zero_sub, norm_neg]; simp [xOpt]
    have hle := hf1.le_half_U_mul_norm_sq (0 - xOpt)
    rw [hnorm_xOpt] at hle
    linarith
  -- Infinite product probability space of i.i.d. standard Gaussian steps
  let Ω := ℕ → EuclideanSpace ℝ (Fin d)
  let mΩ : MeasurableSpace Ω := MeasurableSpace.pi
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  have : IsProbabilityMeasure P := inferInstance
  let z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ ω k
  have hz_meas : ∀ k, Measurable (z k) := fun k ↦ measurable_pi_apply k
  have hz_indep : iIndepFun z P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hz_law : ∀ k, HasLaw (z k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P := fun k ↦
    { aemeasurable := (hz_meas k).aemeasurable
      map_eq := (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) k).map_eq }
  have hB_pos : 0 < upperConvRateBound p 1 f := upperConvRateBound_pos hd_pos hfS p hp_mem
  have hUpper := thm_upper_convergence_rate_ae hd_gt p hfS hhT hh_min hθ₀_ne hθ₀_le hp_mem
    hz_meas hz_indep hz_law
  have hLower := thm_lower_convergence_rate_ae hd_gt p hhP hh_min hθ₀_ne hz_meas hz_indep hz_law
  exact ⟨d, p, f, h, γ, xOpt, θTilde₀, Ω, mΩ, P, inferInstance, z, hd_gt, hfS, hhT, hhP, hh_min,
    hθ₀_ne, hθ₀_le, hp_mem, hz_meas, hz_indep, hz_law, hB_pos, hUpper, hLower⟩

end Papers.arxiv_2209_12467
