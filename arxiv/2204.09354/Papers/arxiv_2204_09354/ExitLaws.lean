module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.KurtzConvergence
public import PaperLib.Probability.MarkovProcess.FellerSemigroup
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
public import TauCeti.Analysis.Semigroups.Resolvent.Deriv

import PaperLib.Analysis.Semigroups.Approximation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Exit Laws, Bernstein Representation, and Lifetime Exit Laws

Formalizes Section 3 (, `konkusarchiv.tex`, ll. 479–568) of Adam Bobrowski,
*Concatenation of dishonest Feller processes, exit laws, and limit theorems on graphs*,
`arXiv:2204.09354v1`, under standard Lean axioms:

1. **Resolvent-to-semigroup/generator correspondence**: every `IsFellerResolvent` is a regular
   contraction pseudoresolvent (`IsFellerResolvent.isRegularContractionPseudoresolvent`),
   corresponds bijectively to a Feller contraction semigroup
   (`IsFellerResolvent.existsUnique_isFellerSemigroupC`), preserves conservativity, identifies
   fixed points `λ R_λ f = f` with `ker A` (`fixedPoint_eq_zero_iff_ker_eq_bot`), and is `C^∞` on
   `(0, ∞)`.
2. **Exit laws (`IsExitLaw`, Proposition 3.1 , Bernstein `\eqref{owc:dod}`,
   Proposition 3.2 , Corollary 3.3 )**: `C^∞` smoothness with
   `ℓ^{(n)}(λ) = (-1)^n n! R_λ^n ℓ_λ` (`IsExitLaw.iteratedDeriv_eq`), Bernstein sub-probability
   measures `exitMeasure ℓ x` (`IsExitLaw.apply_eq_laplaceTransform`), atomlessness at `0`
   (`IsExitLaw.exitMeasure_singleton_zero`), and norm decay `ℓ_λ → 0` as `λ → +∞`
   (`IsExitLaw.tendsto_atTop`).
3. **Lifetime exit law (`lifetimeExitLaw`, Theorem 3.4 , Corollary 3.6
   )**: for any non-conservative Feller resolvent, `δ_λ = 1 - λ R_λ 1` is an
   exit law (`IsFellerResolvent.isExitLaw_lifetimeExitLaw`) satisfying `δ_λ(x) < 1` everywhere and
   `‖δ_λ‖ < 1` (`IsFellerResolvent.norm_lifetimeExitLaw_lt_one`).

## Source correspondence

* Section 2 (ll. 451–460): `IsFellerResolvent.existsUnique_isFellerSemigroupC`.
* Section 3, `\eqref{owc:2}` (ll. 483–490): `IsExitLaw`.
* Proposition 3.1, , `\eqref{owc:d}` (ll. 495–505): `IsExitLaw.contDiffOn`,
  `IsExitLaw.iteratedDeriv_eq`.
* Equation `\eqref{owc:dod}` (ll. 507–511): `exitMeasure`, `IsExitLaw.apply_eq_laplaceTransform`.
* Proposition 3.2,  (ll. 515–517): `IsExitLaw.exitMeasure_singleton_zero`.
* Corollary 3.3,  (l. 518): `IsExitLaw.tendsto_atTop`.
* Theorem 3.4,  (ll. 527–540): `lifetimeExitLaw`,
  `IsFellerResolvent.isExitLaw_lifetimeExitLaw`.
* Corollary 3.6,  (ll. 564–567):
  `IsFellerResolvent.lifetimeExitLaw_apply_lt_one`,
  `IsFellerResolvent.norm_lifetimeExitLaw_lt_one`,
  `IsFellerResolvent.sSup_range_lifetimeExitLaw_lt_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory OperatorSemigroup Set ProbabilityTheory TauCeti.Semigroups
open scoped ContDiff Nat NNReal Topology

namespace Papers.arxiv_2204_09354

/-! ### 1. Resolvent-to-semigroup/generator correspondence and smoothness -/

section ResolventCorrespondence

section Base

variable {S : Type*} [TopologicalSpace S]

/-- For a Feller resolvent `R`, `f : C(S, ℝ)` is fixed by `lam • R lam` at *some* `lam > 0` if
and only if it is fixed by `lam • R lam` for *every* `lam > 0`. -/
theorem IsFellerResolvent.exists_smul_resolvent_eq_iff_forall
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) (f : C(S, ℝ)) :
    (∃ lam : ℝ, 0 < lam ∧ lam • R lam f = f) ↔ ∀ lam : ℝ, 0 < lam → lam • R lam f = f := by
  refine ⟨?_, fun h ↦ ⟨1, one_pos, h 1 one_pos⟩⟩
  rintro ⟨lam₀, hlam₀, h0⟩ lam hlam
  have hid := congrArg (fun L : C(S, ℝ) →L[ℝ] C(S, ℝ) ↦ L f) (hR.pseudoresolvent hlam₀ hlam)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply] at hid
  have hR0 : R lam₀ f = lam₀⁻¹ • f := by rw [← inv_smul_smul₀ hlam₀.ne' (R lam₀ f), h0]
  rw [hR0, map_smul] at hid
  have hid' := congrArg (lam₀ • ·) hid
  have hlhs : lam₀ • ((lam₀ - lam) • (lam₀⁻¹ • R lam f)) = lam₀ • R lam f - lam • R lam f := by
    rw [smul_smul, smul_smul]
    calc (lam₀ * (lam₀ - lam) * lam₀⁻¹) • R lam f
        = ((lam₀ - lam) * (lam₀ * lam₀⁻¹)) • R lam f := by ring_nf
      _ = (lam₀ - lam) • R lam f := by rw [mul_inv_cancel₀ hlam₀.ne', mul_one]
      _ = lam₀ • R lam f - lam • R lam f := sub_smul _ _ _
  have hrhs : lam₀ • (R lam f - lam₀⁻¹ • f) = lam₀ • R lam f - f := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hlam₀.ne', one_smul]
  rw [hlhs, hrhs] at hid'
  exact sub_right_inj.mp hid'

/-- Negated form of `IsFellerResolvent.exists_smul_resolvent_eq_iff_forall`: `lam • R lam nad ≠ nad`
holds at some `lam > 0` if and only if it holds for every `lam > 0`. -/
theorem IsFellerResolvent.exists_smul_resolvent_ne_iff_forall
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) (nad : C(S, ℝ)) :
    (∃ lam : ℝ, 0 < lam ∧ lam • R lam nad ≠ nad) ↔
      ∀ lam : ℝ, 0 < lam → lam • R lam nad ≠ nad := by
  constructor
  · rintro ⟨lam₀, hlam₀, hne⟩ lam hlam heq
    exact hne ((IsFellerResolvent.exists_smul_resolvent_eq_iff_forall hR nad).mp
      ⟨lam, hlam, heq⟩ lam₀ hlam₀)
  · intro h
    exact ⟨1, one_pos, h 1 one_pos⟩

end Base

section Compact

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]

/-- Every Feller resolvent on `C(S, ℝ)` ($S$ compact) is a regular contraction pseudoresolvent. -/
theorem IsFellerResolvent.isRegularContractionPseudoresolvent
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) :
    IsRegularContractionPseudoresolvent R := by
  rw [isRegularContractionPseudoresolvent_iff, isPseudoresolvent_iff]
  exact ⟨fun _ _ hlam hmu ↦ hR.pseudoresolvent hlam hmu,
    fun _ hlam ↦ hR.norm_smul_le_one hlam, hR.tendsto_smul⟩

/-- Every Feller resolvent `R` on `C(S, ℝ)` ($S$ compact) is the Laplace resolvent of a unique
Feller contraction semigroup `T` on `(0, ∞)`. -/
theorem IsFellerResolvent.existsUnique_isFellerSemigroupC
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) :
    ∃! T : ContractionSemigroup C(S, ℝ),
      IsFellerSemigroupC T ∧ ∀ lam : ℝ, 0 < lam → T.resolventFun lam = R lam := by
  obtain ⟨T, hTgen, hTuniq⟩ :=
    (IsFellerResolvent.isRegularContractionPseudoresolvent hR).existsUnique_contractionSemigroup
  have hTfun : ∀ lam : ℝ, 0 < lam → T.resolventFun lam = R lam := fun lam hlam ↦ by
    rw [T.resolventFun_of_pos hlam, ← T.generator_resolvent_eq hlam]
    exact hTgen lam hlam
  have hTfeller : IsFellerSemigroupC T := by
    rw [isFellerSemigroupC_iff]
    intro t
    rw [← mapsTo_nonnegCone_iff]
    refine (T.toStronglyContinuousSemigroup.mapsTo_convexCone_iff_mapsTo_resolvent
      T.hasGrowthBound (isClosed_nonnegCone S)).mpr (fun lam hlam ↦ ?_) t
    have hlam0 : 0 < lam := by simpa using hlam
    rw [hTgen lam hlam0, mapsTo_nonnegCone_iff]
    exact hR.isNonnegativeOp hlam0
  refine ⟨T, ⟨hTfeller, hTfun⟩, fun T' ⟨_, hT'fun⟩ ↦ hTuniq T' fun lam hlam ↦ ?_⟩
  rw [T'.generator_resolvent_eq hlam, ← T'.resolventFun_of_pos hlam]
  exact hT'fun lam hlam

/-- Conservativity of a Feller resolvent `R` is equivalent to conservativity of any contraction
semigroup `T` whose Laplace resolvent agrees with `R` on `(0, ∞)`. -/
theorem IsFellerResolvent.isConservative_iff_semigroup_isConservative
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R)
    {T : ContractionSemigroup C(S, ℝ)}
    (hTR : ∀ lam : ℝ, 0 < lam → T.resolventFun lam = R lam) :
    IsFellerResolvent.isConservative R ↔ IsFellerSemigroupC.isConservative T := by
  rw [isConservative_iff_isConservative_resolventFun T]
  constructor
  · intro hcons lam hlam
    rw [hTR lam hlam]
    exact hcons lam hlam
  · intro hcons
    refine hR.isConservative_of_exists ⟨1, one_pos, ?_⟩
    rw [← hTR 1 one_pos]
    exact hcons 1 one_pos

/-- Fixed-point triviality for a resolvent `R` agreeing with `T.resolventFun` on `(0, ∞)` is
equivalent to triviality of the kernel of the generator `A` of `T`. -/
theorem fixedPoint_eq_zero_iff_ker_eq_bot
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {T : ContractionSemigroup C(S, ℝ)}
    (hTR : ∀ lam : ℝ, 0 < lam → T.resolventFun lam = R lam) :
    (∀ f : C(S, ℝ), (∃ lam : ℝ, 0 < lam ∧ lam • R lam f = f) → f = 0) ↔
      T.toStronglyContinuousSemigroup.generator.ker = ⊥ := by
  let S₀ := T.toStronglyContinuousSemigroup
  let A := S₀.generator
  constructor
  · intro hfix
    rw [LinearPMap.ker_eq_bot']
    intro f hAf
    have hfS₀ : (f : C(S, ℝ)) ∈ S₀.domain := S₀.generator_domain ▸ f.2
    have hleft := T.resolventLeftInv 1 one_pos ⟨(f : C(S, ℝ)), hfS₀⟩
    have hdom : (↑(⟨(f : C(S, ℝ)), hfS₀⟩ : S₀.domain) : C(S, ℝ)) ∈ T.generator.domain := f.2
    have hAeq : T.generator ⟨↑(⟨(f : C(S, ℝ)), hfS₀⟩ : S₀.domain), hdom⟩ = 0 :=
      (congrArg A (Subtype.ext rfl)).trans hAf
    rw [hAeq, sub_zero, one_smul, ← T.resolventFun_of_pos one_pos, hTR 1 one_pos] at hleft
    exact Subtype.ext (hfix (f : C(S, ℝ)) ⟨1, one_pos, by rwa [one_smul]⟩)
  · intro hker f ⟨lam, hlam, hlamf⟩
    have hker' : ∀ g : A.domain, A g = 0 → g = 0 := LinearPMap.ker_eq_bot'.mp hker
    have hRf : T.resolvent lam hlam f = R lam f := by
      rw [← T.resolventFun_of_pos hlam, hTR lam hlam]
    have hr_dom : R lam f ∈ A.domain := by
      rw [← hRf, S₀.generator_domain]
      exact T.resolvent_mem_domain lam hlam f
    have hright := T.resolventRightInv lam hlam f
    have hAeq :
        A ⟨T.resolvent lam hlam f, S₀.generator_domain ▸ T.resolvent_mem_domain lam hlam f⟩ =
        A ⟨R lam f, hr_dom⟩ :=
      congrArg A (Subtype.ext hRf)
    change lam • T.resolvent lam hlam f -
      A ⟨T.resolvent lam hlam f, S₀.generator_domain ▸ T.resolvent_mem_domain lam hlam f⟩ =
      f at hright
    rw [hAeq, hRf, hlamf, sub_eq_self] at hright
    have hRf0 : R lam f = 0 := congrArg Subtype.val (hker' ⟨R lam f, hr_dom⟩ hright)
    rw [← hlamf, hRf0, smul_zero]

/-- Linear-map kernel formulation of `fixedPoint_eq_zero_iff_ker_eq_bot`. -/
theorem fixedPoint_eq_zero_iff_toFun_ker_eq_bot
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {T : ContractionSemigroup C(S, ℝ)}
    (hTR : ∀ lam : ℝ, 0 < lam → T.resolventFun lam = R lam) :
    (∀ f : C(S, ℝ), (∃ lam : ℝ, 0 < lam ∧ lam • R lam f = f) → f = 0) ↔
      LinearMap.ker T.toStronglyContinuousSemigroup.generator.toFun = ⊥ := by
  rw [fixedPoint_eq_zero_iff_ker_eq_bot hTR, LinearPMap.ker_eq_bot', LinearMap.ker_eq_bot']
  rfl

/-- Every Feller resolvent `R` is differentiable at every `lam > 0` with `R'(lam) = -R(lam)^2`. -/
theorem IsFellerResolvent.hasDerivAt
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt R (-(R lam ^ 2)) lam := by
  obtain ⟨T, ⟨_, hTR⟩, -⟩ := (IsFellerResolvent.existsUnique_isFellerSemigroupC hR)
  have heq : R =ᶠ[𝓝 lam] T.resolventFun :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hlam) fun mu hmu ↦ (hTR mu hmu).symm
  have hderiv := (T.hasDerivAt_resolventFun hlam).congr_of_eventuallyEq heq
  rwa [hTR lam hlam] at hderiv

/-- Every power `mu ↦ R mu ^ n` of a Feller resolvent is differentiable at `lam > 0` with
derivative `-(n • R lam ^ (n + 1))`. -/
theorem IsFellerResolvent.hasDerivAt_pow
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) :
    HasDerivAt (fun mu : ℝ ↦ R mu ^ n) (-(n • R lam ^ (n + 1))) lam := by
  obtain ⟨T, ⟨_, hTR⟩, -⟩ := (IsFellerResolvent.existsUnique_isFellerSemigroupC hR)
  have heq : (fun mu : ℝ ↦ R mu ^ n) =ᶠ[𝓝 lam] (fun mu : ℝ ↦ T.resolventFun mu ^ n) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hlam) fun mu hmu ↦ by dsimp only; rw [hTR mu hmu]
  have hderiv := (T.toStronglyContinuousSemigroup.hasDerivAt_resolventFun_pow
    T.hasGrowthBound hlam n).congr_of_eventuallyEq (by simpa only [← T.resolventFun_eq] using heq)
  simpa only [← T.resolventFun_eq, hTR lam hlam] using hderiv

/-- Every Feller resolvent `R` is `C^∞` on `(0, ∞)`. -/
theorem IsFellerResolvent.contDiffOn
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) :
    ContDiffOn ℝ ∞ R (Set.Ioi 0) := by
  obtain ⟨T, ⟨_, hTR⟩, -⟩ := (IsFellerResolvent.existsUnique_isFellerSemigroupC hR)
  exact T.contDiffOn_resolventFun.congr fun lam hlam ↦ (hTR lam hlam).symm

/-- Iterated spectral-parameter derivatives of a Feller resolvent on `(0, ∞)`:
`R^{(n)}(lam) = (-1)^n n! R(lam)^{n+1}`. -/
theorem IsFellerResolvent.iteratedDeriv_eq
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) (n : ℕ) {lam : ℝ}
    (hlam : 0 < lam) :
    iteratedDeriv n R lam = ((-1 : ℝ) ^ n * (n ! : ℝ)) • R lam ^ (n + 1) := by
  obtain ⟨T, ⟨_, hTR⟩, -⟩ := (IsFellerResolvent.existsUnique_isFellerSemigroupC hR)
  have heq : R =ᶠ[𝓝 lam] T.resolventFun :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hlam) fun mu hmu ↦ (hTR mu hmu).symm
  rw [heq.iteratedDeriv_eq n, T.iteratedDeriv_resolventFun n, hTR lam hlam]

end Compact

end ResolventCorrespondence

/-! ### 2. Exit laws, smoothness, asymptotics, and Bernstein representation -/

section ExitLaws

section DefsAndProp1

variable {S : Type*} [TopologicalSpace S]

private lemma isNonnegativeOp_pow {L : C(S, ℝ) →L[ℝ] C(S, ℝ)} (hL : IsNonnegativeOp L) (n : ℕ) :
    IsNonnegativeOp (L ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, ContinuousLinearMap.one_def] using IsNonnegativeOp.id
  | succ n ih =>
      rw [pow_succ, ContinuousLinearMap.mul_def]
      exact ih.comp hL

private lemma antitoneOn_of_exit_eq {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hR : IsFellerResolvent R) (hnn : ∀ lam : ℝ, 0 < lam → 0 ≤ ℓ lam)
    (hid : ∀ lam mu : ℝ, 0 < lam → 0 < mu → (lam - mu) • R lam (ℓ mu) = ℓ mu - ℓ lam) :
    AntitoneOn ℓ (Set.Ioi 0) := by
  intro mu hmu lam hlam hle
  have hdiff : 0 ≤ (lam - mu) • R lam (ℓ mu) := by
    refine ContinuousMap.zero_le_iff.mpr fun x ↦ ?_
    rw [ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_nonneg (sub_nonneg.mpr hle)
      ((hR.isNonnegativeOp hlam).apply_apply_nonneg (hnn mu hmu) x)
  rw [hid lam mu hlam hmu] at hdiff
  exact ContinuousMap.le_def.mpr fun x ↦ sub_nonneg.mp (ContinuousMap.zero_le_iff.mp hdiff x)

private lemma exists_tendsto_zero_of_antitoneOn {g : ℝ → ℝ} {B : ℝ}
    (hanti : AntitoneOn g (Set.Ioi 0)) (hbdd : ∀ lam : ℝ, 0 < lam → g lam ≤ B) :
    ∃ L : ℝ, L ≤ B ∧ Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have hpos : ∀ t : ℝ, 0 < (max t 1)⁻¹ :=
    fun t ↦ inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right t 1))
  let G : ℝ → ℝ := fun t ↦ g ((max t 1)⁻¹)
  have hGmono : Monotone G := fun s t hst ↦
    hanti (hpos t) (hpos s)
      (inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_right s 1)) (max_le_max hst le_rfl))
  have hGbdd : BddAbove (Set.range G) := ⟨B, by rintro _ ⟨t, rfl⟩; exact hbdd _ (hpos t)⟩
  have hGt : Tendsto G atTop (𝓝 (⨆ t : ℝ, G t)) := tendsto_atTop_ciSup hGmono hGbdd
  refine ⟨⨆ t : ℝ, G t, ciSup_le fun t ↦ hbdd _ (hpos t),
    (hGt.comp tendsto_inv_nhdsGT_zero).congr' ?_⟩
  have hIoo : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ), lam ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with lam h0 h1
    exact ⟨h0, h1⟩
  filter_upwards [hIoo] with lam ⟨hlam0, hlam1⟩
  have hinv : 1 ≤ lam⁻¹ := (one_le_inv₀ hlam0).mpr hlam1.le
  simp only [Function.comp_apply, G, max_eq_left hinv, inv_inv]

section Compact

variable [CompactSpace S]

/-- `ℓ : ℝ → C(S, ℝ)` is the Laplace transform of an **exit law** for `R` if on `(0, ∞)` it is
locally bounded, nontrivial, nonnegative, has pointwise right limits `≤ 1` at `0`, and satisfies
`(lam - mu) • R lam (ℓ mu) = ℓ mu - ℓ lam` for all `lam, mu > 0`. -/
def IsExitLaw (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (ℓ : ℝ → C(S, ℝ)) : Prop :=
  (∀ lam : ℝ, 0 < lam → ∃ δ : ℝ, 0 < δ ∧
      ∃ M : ℝ, ∀ mu : ℝ, 0 < mu → |mu - lam| < δ → ‖ℓ mu‖ ≤ M) ∧
    (∃ lam : ℝ, 0 < lam ∧ ℓ lam ≠ 0) ∧
    (∀ lam : ℝ, 0 < lam → 0 ≤ ℓ lam) ∧
    (∀ x : S, ∃ L : ℝ, L ≤ 1 ∧ Tendsto (fun lam : ℝ ↦ ℓ lam x) (𝓝[>] 0) (𝓝 L)) ∧
    (∀ lam mu : ℝ, 0 < lam → 0 < mu → (lam - mu) • R lam (ℓ mu) = ℓ mu - ℓ lam)

/-- Definitional unfolding of `IsExitLaw`. -/
theorem isExitLaw_def (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (ℓ : ℝ → C(S, ℝ)) :
    IsExitLaw R ℓ =
      ((∀ lam : ℝ, 0 < lam → ∃ δ : ℝ, 0 < δ ∧
          ∃ M : ℝ, ∀ mu : ℝ, 0 < mu → |mu - lam| < δ → ‖ℓ mu‖ ≤ M) ∧
        (∃ lam : ℝ, 0 < lam ∧ ℓ lam ≠ 0) ∧
        (∀ lam : ℝ, 0 < lam → 0 ≤ ℓ lam) ∧
        (∀ x : S, ∃ L : ℝ, L ≤ 1 ∧ Tendsto (fun lam : ℝ ↦ ℓ lam x) (𝓝[>] 0) (𝓝 L)) ∧
        (∀ lam mu : ℝ, 0 < lam → 0 < mu → (lam - mu) • R lam (ℓ mu) = ℓ mu - ℓ lam)) := rfl

/-- Characterization of `IsExitLaw`. -/
@[simp, grind =]
theorem isExitLaw_iff {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)} :
    IsExitLaw R ℓ ↔
      (∀ lam : ℝ, 0 < lam → ∃ δ : ℝ, 0 < δ ∧
          ∃ M : ℝ, ∀ mu : ℝ, 0 < mu → |mu - lam| < δ → ‖ℓ mu‖ ≤ M) ∧
        (∃ lam : ℝ, 0 < lam ∧ ℓ lam ≠ 0) ∧
        (∀ lam : ℝ, 0 < lam → 0 ≤ ℓ lam) ∧
        (∀ x : S, ∃ L : ℝ, L ≤ 1 ∧ Tendsto (fun lam : ℝ ↦ ℓ lam x) (𝓝[>] 0) (𝓝 L)) ∧
        (∀ lam mu : ℝ, 0 < lam → 0 < mu → (lam - mu) • R lam (ℓ mu) = ℓ mu - ℓ lam) := Iff.rfl

namespace IsExitLaw

/-- An exit law is locally bounded on `(0, ∞)`. -/
theorem locallyBounded {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ, ∀ mu : ℝ, 0 < mu → |mu - lam| < δ → ‖ℓ mu‖ ≤ M := hℓ.1 lam hlam

/-- An exit law is nonzero at some `lam > 0`. -/
theorem exists_ne_zero {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) : ∃ lam : ℝ, 0 < lam ∧ ℓ lam ≠ 0 := hℓ.2.1

/-- An exit law is nonnegative on `(0, ∞)`. -/
theorem nonneg {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) {lam : ℝ} (hlam : 0 < lam) : 0 ≤ ℓ lam := hℓ.2.2.1 lam hlam

/-- Pointwise nonnegativity of an exit law on `(0, ∞)`. -/
theorem apply_nonneg {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) {lam : ℝ} (hlam : 0 < lam) (x : S) : 0 ≤ ℓ lam x :=
  ContinuousMap.zero_le_iff.mp (hℓ.nonneg hlam) x

/-- Pointwise right limit `≤ 1` as `lam → 0+`. -/
theorem exists_tendsto_zero {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (x : S) :
    ∃ L : ℝ, L ≤ 1 ∧ Tendsto (fun lam : ℝ ↦ ℓ lam x) (𝓝[>] 0) (𝓝 L) := hℓ.2.2.2.1 x

/-- The exit-law resolvent equation `(lam - mu) • R lam (ℓ mu) = ℓ mu - ℓ lam` for `lam, mu > 0`. -/
theorem exit_eq {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    (lam - mu) • R lam (ℓ mu) = ℓ mu - ℓ lam := hℓ.2.2.2.2 lam mu hlam hmu

/-- Congruence on `(0, ∞)` for `IsExitLaw`. -/
theorem congr {R R' : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ ℓ' : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : Set.EqOn R' R (Set.Ioi 0)) (hℓeq : Set.EqOn ℓ' ℓ (Set.Ioi 0)) :
    IsExitLaw R' ℓ' := by
  refine ⟨fun lam hlam ↦ ?_, ?_, fun lam hlam ↦ ?_, fun x ↦ ?_, fun lam mu hlam hmu ↦ ?_⟩
  · obtain ⟨δ, hδ, M, hM⟩ := hℓ.locallyBounded hlam
    exact ⟨δ, hδ, M, fun mu hmu hdist ↦ by rw [hℓeq hmu]; exact hM mu hmu hdist⟩
  · obtain ⟨lam, hlam, hne⟩ := hℓ.exists_ne_zero
    exact ⟨lam, hlam, by rwa [hℓeq hlam]⟩
  · rw [hℓeq hlam]; exact hℓ.nonneg hlam
  · obtain ⟨L, hL, ht⟩ := hℓ.exists_tendsto_zero x
    refine ⟨L, hL, ht.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    exact (congrArg (fun g : C(S, ℝ) ↦ g x) (hℓeq hlam)).symm
  · rw [hR hlam, hℓeq hmu, hℓeq hlam]; exact hℓ.exit_eq hlam hmu

end IsExitLaw

/-- Any locally bounded `ℓ : ℝ → C(S, ℝ)` satisfying `(lam - mu) • R lam (ℓ mu) = ℓ mu - ℓ lam`
is continuous at every `lam > 0`. -/
theorem continuousAt_of_exit_eq
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hR : IsFellerResolvent R)
    (hbdd : ∀ lam : ℝ, 0 < lam → ∃ δ : ℝ, 0 < δ ∧
      ∃ M : ℝ, ∀ mu : ℝ, 0 < mu → |mu - lam| < δ → ‖ℓ mu‖ ≤ M)
    (hid : ∀ lam mu : ℝ, 0 < lam → 0 < mu → (lam - mu) • R lam (ℓ mu) = ℓ mu - ℓ lam)
    {lam : ℝ} (hlam : 0 < lam) : ContinuousAt ℓ lam := by
  obtain ⟨δ, hδ, M, hM⟩ := hbdd lam hlam
  let M' : ℝ := max M 0
  let C : ℝ := lam⁻¹ * M' + 1
  have hC : 0 < C := by positivity
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (min δ lam) (ε / C), lt_min (lt_min hδ hlam) (div_pos hε hC), fun {mu} hmu ↦ ?_⟩
  rw [Real.dist_eq] at hmu
  have hmu_δ : |mu - lam| < δ := hmu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hmu_lam : |mu - lam| < lam := hmu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hmu_C : |mu - lam| < ε / C := hmu.trans_le (min_le_right _ _)
  have hmu_pos : 0 < mu := by linarith [neg_lt_of_abs_lt hmu_lam]
  have hnorm_mu : ‖ℓ mu‖ ≤ M' := (hM mu hmu_pos hmu_δ).trans (le_max_left M 0)
  rw [dist_eq_norm, ← hid lam mu hlam hmu_pos, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  calc |mu - lam| * ‖R lam (ℓ mu)‖
      ≤ |mu - lam| * (‖R lam‖ * ‖ℓ mu‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg _)
    _ ≤ |mu - lam| * (lam⁻¹ * M') := by gcongr; exact hR.norm_le_inv hlam
    _ ≤ |mu - lam| * C := by gcongr; linarith
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hmu_C hC
    _ = ε := div_mul_cancel₀ ε hC.ne'

/-- Any locally bounded `ℓ : ℝ → C(S, ℝ)` satisfying `(lam - mu) • R lam (ℓ mu) = ℓ mu - ℓ lam`
is continuous on `(0, ∞)`. -/
theorem continuousOn_of_exit_eq
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hR : IsFellerResolvent R)
    (hbdd : ∀ lam : ℝ, 0 < lam → ∃ δ : ℝ, 0 < δ ∧
      ∃ M : ℝ, ∀ mu : ℝ, 0 < mu → |mu - lam| < δ → ‖ℓ mu‖ ≤ M)
    (hid : ∀ lam mu : ℝ, 0 < lam → 0 < mu → (lam - mu) • R lam (ℓ mu) = ℓ mu - ℓ lam) :
    ContinuousOn ℓ (Set.Ioi 0) :=
  fun _ hlam ↦ (continuousAt_of_exit_eq hR hbdd hid hlam).continuousWithinAt

/-- Any locally bounded `ℓ : ℝ → C(S, ℝ)` satisfying `(lam - mu) • R lam (ℓ mu) = ℓ mu - ℓ lam`
is differentiable at every `lam > 0` with `ℓ'(lam) = - R lam (ℓ lam)`. -/
theorem hasDerivAt_of_exit_eq
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hR : IsFellerResolvent R)
    (hbdd : ∀ lam : ℝ, 0 < lam → ∃ δ : ℝ, 0 < δ ∧
      ∃ M : ℝ, ∀ mu : ℝ, 0 < mu → |mu - lam| < δ → ‖ℓ mu‖ ≤ M)
    (hid : ∀ lam mu : ℝ, 0 < lam → 0 < mu → (lam - mu) • R lam (ℓ mu) = ℓ mu - ℓ lam)
    {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt ℓ (-(R lam (ℓ lam))) lam := by
  rw [hasDerivAt_iff_tendsto_slope]
  have htend : Tendsto (fun mu : ℝ ↦ -(R lam (ℓ mu))) (𝓝[≠] lam) (𝓝 (-(R lam (ℓ lam)))) :=
    (((R lam).continuous.neg.continuousAt.comp
      (continuousAt_of_exit_eq hR hbdd hid hlam)).tendsto).mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  have hball : Metric.ball lam lam ∈ 𝓝[≠] lam := nhdsWithin_le_nhds (Metric.ball_mem_nhds lam hlam)
  filter_upwards [hball, self_mem_nhdsWithin] with mu hmu_ball (hmu_ne : mu ≠ lam)
  rw [Metric.mem_ball, Real.dist_eq] at hmu_ball
  have hmu_pos : 0 < mu := by linarith [neg_lt_of_abs_lt hmu_ball]
  rw [slope_def_module, ← hid lam mu hlam hmu_pos, smul_smul, ← neg_sub mu lam, mul_neg,
    inv_mul_cancel₀ (sub_ne_zero.mpr hmu_ne), neg_one_smul]

/-- **Proposition 1 (smoothness)**: any locally bounded `ℓ : ℝ → C(S, ℝ)` satisfying the exit-law
equation is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_of_exit_eq
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hR : IsFellerResolvent R)
    (hbdd : ∀ lam : ℝ, 0 < lam → ∃ δ : ℝ, 0 < δ ∧
      ∃ M : ℝ, ∀ mu : ℝ, 0 < mu → |mu - lam| < δ → ‖ℓ mu‖ ≤ M)
    (hid : ∀ lam mu : ℝ, 0 < lam → 0 < mu → (lam - mu) • R lam (ℓ mu) = ℓ mu - ℓ lam) :
    ContDiffOn ℝ ∞ ℓ (Set.Ioi 0) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr (continuousOn_of_exit_eq hR hbdd hid)
  | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun lam hlam ↦
        (hasDerivAt_of_exit_eq hR hbdd hid hlam).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      exact ((((IsFellerResolvent.contDiffOn hR).of_le (by simp)).clm_apply ih).neg).congr
        fun lam hlam ↦
        (hasDerivAt_of_exit_eq hR hbdd hid hlam).deriv

/-- **Proposition 1 (iterated derivatives)**: for any locally bounded `ℓ : ℝ → C(S, ℝ)` satisfying
the exit-law equation, `ℓ^{(n)}(lam) = (-1)^n n! (R lam ^ n) (ℓ lam)` for all `n` and `lam > 0`. -/
theorem iteratedDeriv_eq_of_exit_eq
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hR : IsFellerResolvent R)
    (hbdd : ∀ lam : ℝ, 0 < lam → ∃ δ : ℝ, 0 < δ ∧
      ∃ M : ℝ, ∀ mu : ℝ, 0 < mu → |mu - lam| < δ → ‖ℓ mu‖ ≤ M)
    (hid : ∀ lam mu : ℝ, 0 < lam → 0 < mu → (lam - mu) • R lam (ℓ mu) = ℓ mu - ℓ lam)
    (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    iteratedDeriv n ℓ lam = ((-1 : ℝ) ^ n * (n ! : ℝ)) • (R lam ^ n) (ℓ lam) := by
  induction n generalizing lam with
  | zero => simp
  | succ n ih =>
      have heq : iteratedDeriv n ℓ =ᶠ[𝓝 lam]
          fun mu : ℝ ↦ ((-1 : ℝ) ^ n * (n ! : ℝ)) • (R mu ^ n) (ℓ mu) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hlam) fun mu hmu ↦ ih hmu
      have hderiv : HasDerivAt (fun mu : ℝ ↦ ((-1 : ℝ) ^ n * (n ! : ℝ)) • (R mu ^ n) (ℓ mu))
          (((-1 : ℝ) ^ n * (n ! : ℝ)) •
            ((-(n • R lam ^ (n + 1))) (ℓ lam) + (R lam ^ n) (-(R lam (ℓ lam))))) lam :=
        ((IsFellerResolvent.hasDerivAt_pow hR hlam n).clm_apply
          (hasDerivAt_of_exit_eq hR hbdd hid hlam)).const_smul
          ((-1 : ℝ) ^ n * (n ! : ℝ))
      rw [iteratedDeriv_succ, heq.deriv_eq, hderiv.deriv]
      have hcomp : (R lam ^ n) (-(R lam (ℓ lam))) = -((R lam ^ (n + 1)) (ℓ lam)) := by
        rw [map_neg, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have hpow_smul : (-(n • R lam ^ (n + 1))) (ℓ lam) =
          -((n : ℝ) • ((R lam ^ (n + 1)) (ℓ lam))) := by
        rw [neg_apply, smul_apply, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hcomp, hpow_smul, ← neg_add]
      nth_rw 2 [← one_smul ℝ ((R lam ^ (n + 1)) (ℓ lam))]
      rw [← add_smul, smul_neg, smul_smul]
      have hscalar : -(((-1 : ℝ) ^ n * (n ! : ℝ)) * ((n : ℝ) + 1)) =
          (-1 : ℝ) ^ (n + 1) * ((n + 1)! : ℝ) := by
        push_cast [Nat.factorial_succ]; ring
      rw [← neg_smul, hscalar]

/-- Any `ℓ : ℝ → C(S, ℝ)` satisfying `(lam - mu) • R lam (ℓ mu) = ℓ mu - ℓ lam` with `hR`
converges to `0` in norm as `lam → +∞`. -/
theorem tendsto_atTop_of_exit_eq
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hR : IsFellerResolvent R)
    (hid : ∀ lam mu : ℝ, 0 < lam → 0 < mu → (lam - mu) • R lam (ℓ mu) = ℓ mu - ℓ lam) :
    Tendsto ℓ atTop (𝓝 0) := by
  have heq : ℓ =ᶠ[atTop] fun lam : ℝ ↦ (ℓ 1 - lam • R lam (ℓ 1)) + R lam (ℓ 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have h1 := hid lam 1 hlam one_pos
    rw [sub_smul, one_smul] at h1
    calc ℓ lam = ℓ 1 - (lam • R lam (ℓ 1) - R lam (ℓ 1)) := by rw [h1]; abel
      _ = (ℓ 1 - lam • R lam (ℓ 1)) + R lam (ℓ 1) := by abel
  refine Tendsto.congr' heq.symm ?_
  have hfirst : Tendsto (fun lam : ℝ ↦ ℓ 1 - lam • R lam (ℓ 1)) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ℓ 1)).sub (hR.tendsto_smul (ℓ 1))
  have hsecond : Tendsto (fun lam : ℝ ↦ R lam (ℓ 1)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (g := fun lam : ℝ ↦ lam⁻¹ * ‖ℓ 1‖)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const ‖ℓ 1‖))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact ((R lam).le_opNorm (ℓ 1)).trans
      (mul_le_mul_of_nonneg_right (hR.norm_le_inv hlam) (norm_nonneg _))
  simpa only [add_zero] using hfirst.add hsecond

namespace IsExitLaw

/-- Smoothness of an exit law on `(0, ∞)`. -/
theorem contDiffOn {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) : ContDiffOn ℝ ∞ ℓ (Set.Ioi 0) :=
  contDiffOn_of_exit_eq hR (fun _ ↦ hℓ.locallyBounded) (fun _ _ ↦ hℓ.exit_eq)

/-- Iterated derivative formula `ℓ^{(n)}(lam) = (-1)^n n! (R lam ^ n) (ℓ lam)` on `(0, ∞)`. -/
theorem iteratedDeriv_eq {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    iteratedDeriv n ℓ lam = ((-1 : ℝ) ^ n * (n ! : ℝ)) • (R lam ^ n) (ℓ lam) :=
  iteratedDeriv_eq_of_exit_eq hR (fun _ ↦ hℓ.locallyBounded) (fun _ _ ↦ hℓ.exit_eq) n hlam

/-- An exit law is antitone on `(0, ∞)` in the order on `C(S, ℝ)`. -/
theorem antitoneOn {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) : AntitoneOn ℓ (Set.Ioi 0) :=
  antitoneOn_of_exit_eq hR (fun _ ↦ hℓ.nonneg) (fun _ _ ↦ hℓ.exit_eq)

/-- Pointwise monotonicity: `lam ↦ ℓ lam x` is antitone on `(0, ∞)`. -/
theorem antitoneOn_apply {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) (x : S) :
    AntitoneOn (fun lam : ℝ ↦ ℓ lam x) (Set.Ioi 0) :=
  fun _ hmu _ hlam hle ↦ (hℓ.antitoneOn hR hmu hlam hle) x

/-- **Corollary (`cor1`)**: every exit law vanishes in norm as `lam → +∞`. -/
theorem tendsto_atTop {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) : Tendsto ℓ atTop (𝓝 0) :=
  tendsto_atTop_of_exit_eq hR (fun _ _ ↦ hℓ.exit_eq)

end IsExitLaw

end Compact

end DefsAndProp1

/-! ### 2b. Bernstein representation and absence of atom at zero (`prop2`) -/

section Bernstein

variable {S : Type*} [TopologicalSpace S]

/-- Pointwise right limit `lim_{λ → 0+} ℓ λ x` of a family `ℓ : ℝ → C(S, ℝ)`. -/
def exitLimit (ℓ : ℝ → C(S, ℝ)) (x : S) : ℝ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) (fun lam : ℝ ↦ ℓ lam x)

/-- Definitional unfolding of `exitLimit`. -/
theorem exitLimit_def (ℓ : ℝ → C(S, ℝ)) (x : S) :
    exitLimit ℓ x = Filter.limUnder (𝓝[>] (0 : ℝ)) (fun lam : ℝ ↦ ℓ lam x) := rfl

/-- Extension of `lam ↦ ℓ lam x` to `0` by `exitLimit ℓ x`. -/
def exitExtended (ℓ : ℝ → C(S, ℝ)) (x : S) (lam : ℝ) : ℝ :=
  if 0 < lam then ℓ lam x else exitLimit ℓ x

/-- Definitional unfolding of `exitExtended`. -/
theorem exitExtended_def (ℓ : ℝ → C(S, ℝ)) (x : S) (lam : ℝ) :
    exitExtended ℓ x lam = if 0 < lam then ℓ lam x else exitLimit ℓ x := rfl

/-- Evaluation of `exitExtended` at positive parameters. -/
@[simp]
theorem exitExtended_of_pos (ℓ : ℝ → C(S, ℝ)) (x : S) {lam : ℝ} (hlam : 0 < lam) :
    exitExtended ℓ x lam = ℓ lam x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hlam h

/-- Evaluation of `exitExtended` at `0`. -/
@[simp]
theorem exitExtended_zero (ℓ : ℝ → C(S, ℝ)) (x : S) :
    exitExtended ℓ x 0 = exitLimit ℓ x := by simp [exitExtended_def]

/-- The canonical Bernstein representing measure `exitMeasure ℓ x` on `ℝ≥0` attached to `ℓ` at
`x : S`. -/
def exitMeasure (ℓ : ℝ → C(S, ℝ)) (x : S) : Measure ℝ≥0 :=
  TauCeti.bernsteinMeasure (exitExtended ℓ x)

/-- Definitional unfolding of `exitMeasure`. -/
theorem exitMeasure_def (ℓ : ℝ → C(S, ℝ)) (x : S) :
    exitMeasure ℓ x = TauCeti.bernsteinMeasure (exitExtended ℓ x) := rfl

/-- Every `exitMeasure ℓ x` is a finite measure on `ℝ≥0`. -/
instance isFiniteMeasure_exitMeasure (ℓ : ℝ → C(S, ℝ)) (x : S) :
    IsFiniteMeasure (exitMeasure ℓ x) :=
  TauCeti.isFiniteMeasure_bernsteinMeasure (exitExtended ℓ x)

section Compact

variable [CompactSpace S]

namespace IsExitLaw

/-- Pointwise convergence `ℓ lam x → exitLimit ℓ x` as `lam → 0+`. -/
theorem tendsto_exitLimit {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (x : S) :
    Tendsto (fun lam : ℝ ↦ ℓ lam x) (𝓝[>] 0) (𝓝 (exitLimit ℓ x)) := by
  obtain ⟨L, _, ht⟩ := hℓ.exists_tendsto_zero x
  rwa [exitLimit_def, ht.limUnder_eq]

/-- Nonnegativity of `exitLimit ℓ x`. -/
theorem exitLimit_nonneg {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (x : S) : 0 ≤ exitLimit ℓ x :=
  ge_of_tendsto (hℓ.tendsto_exitLimit x) <| by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    exact hℓ.apply_nonneg hlam x

/-- Upper bound `exitLimit ℓ x ≤ 1`. -/
theorem exitLimit_le_one {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (x : S) : exitLimit ℓ x ≤ 1 := by
  obtain ⟨L, hL, ht⟩ := hℓ.exists_tendsto_zero x
  rwa [exitLimit_def, ht.limUnder_eq]

/-- For `lam > 0`, `ℓ lam x ≤ exitLimit ℓ x`. -/
theorem apply_le_exitLimit {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) (x : S) {lam : ℝ} (hlam : 0 < lam) :
    ℓ lam x ≤ exitLimit ℓ x := by
  refine ge_of_tendsto (hℓ.tendsto_exitLimit x) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlam)] with mu hmu0 hmulam
  exact hℓ.antitoneOn_apply hR x hmu0 hlam hmulam.le

/-- Pointwise evaluation `lam ↦ ℓ lam x` of an exit law is completely monotone on `(0, ∞)`. -/
theorem isCompletelyMonotoneOnIoi_apply {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) (x : S) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun lam : ℝ ↦ ℓ lam x) := by
  let ev : C(S, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have hsmooth : ContDiffOn ℝ ∞ (fun lam : ℝ ↦ ℓ lam x) (Set.Ioi 0) :=
    ev.contDiff.comp_contDiffOn (hℓ.contDiffOn hR)
  have hderiv : ∀ n : ℕ, ∀ lam : ℝ, 0 < lam →
      iteratedDeriv n (fun mu : ℝ ↦ ℓ mu x) lam = (iteratedDeriv n ℓ lam) x := by
    intro n
    induction n with
    | zero => intro lam _; rfl
    | succ n ih =>
        intro lam hlam
        have heq : iteratedDeriv n (fun mu : ℝ ↦ ℓ mu x) =ᶠ[𝓝 lam]
            fun mu : ℝ ↦ ev (iteratedDeriv n ℓ mu) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hlam) fun mu hmu ↦ ih mu hmu
        have hev_ℓ : iteratedDeriv n ℓ =ᶠ[𝓝 lam]
            fun mu : ℝ ↦ ((-1 : ℝ) ^ n * (n ! : ℝ)) • (R mu ^ n) (ℓ mu) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hlam) fun mu hmu ↦
            hℓ.iteratedDeriv_eq hR n hmu
        have hdiff_n : DifferentiableAt ℝ (iteratedDeriv n ℓ) lam :=
          ((((IsFellerResolvent.hasDerivAt_pow hR) hlam n).clm_apply
            (hasDerivAt_of_exit_eq hR (fun _ ↦ hℓ.locallyBounded) (fun _ _ ↦ hℓ.exit_eq)
              hlam)).const_smul ((-1 : ℝ) ^ n * (n ! : ℝ))).congr_of_eventuallyEq
            hev_ℓ |>.differentiableAt
        have hcomp : HasDerivAt (fun mu : ℝ ↦ ev (iteratedDeriv n ℓ mu))
            (ev (deriv (iteratedDeriv n ℓ) lam)) lam :=
          ev.hasFDerivAt.comp_hasDerivAt lam hdiff_n.hasDerivAt
        rw [iteratedDeriv_succ, heq.deriv_eq, hcomp.deriv, ← iteratedDeriv_succ]
        rfl
  refine ⟨hsmooth, fun n t ht ↦ ?_⟩
  rw [hderiv n t ht, hℓ.iteratedDeriv_eq hR n ht, ContinuousMap.smul_apply, smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  exact mul_nonneg (Nat.cast_nonneg _)
    ((isNonnegativeOp_pow (hR.isNonnegativeOp ht) n).apply_apply_nonneg (hℓ.nonneg ht) x)

/-- The extension `exitExtended ℓ x` is continuous on `[0, ∞)` and completely monotone on
`(0, ∞)`. -/
theorem isContinuousCompletelyMonotoneOnIoi_exitExtended
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) (x : S) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (exitExtended ℓ x) := by
  have hcm := (hℓ.isCompletelyMonotoneOnIoi_apply hR x).congr
    fun lam (hlam : 0 < lam) ↦ exitExtended_of_pos ℓ x hlam
  refine TauCeti.isContinuousCompletelyMonotoneOnIoi_iff.mpr ⟨fun lam (hlam : 0 ≤ lam) ↦ ?_, hcm⟩
  rcases hlam.lt_or_eq with hpos | rfl
  · exact (hcm.contDiffOn.continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds hpos)).continuousWithinAt
  · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, exitExtended_zero]
    refine (hℓ.tendsto_exitLimit x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with mu (hmu : 0 < mu)
    exact (exitExtended_of_pos ℓ x hmu).symm

/-- `exitMeasure ℓ x` represents `exitExtended ℓ x` as a Laplace transform on `[0, ∞)`. -/
theorem representsLaplace_exitExtended {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) (x : S) :
    TauCeti.RepresentsLaplace (exitMeasure ℓ x) (exitExtended ℓ x) :=
  TauCeti.representsLaplace_bernsteinMeasure
    (hℓ.isContinuousCompletelyMonotoneOnIoi_exitExtended hR x)

/-- Total mass of `exitMeasure ℓ x` equals `ENNReal.ofReal (exitLimit ℓ x)`. -/
theorem exitMeasure_univ {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) (x : S) :
    exitMeasure ℓ x Set.univ = ENNReal.ofReal (exitLimit ℓ x) := by
  simpa only [exitMeasure_def, exitExtended_zero] using
    TauCeti.bernsteinMeasure_univ (hℓ.isContinuousCompletelyMonotoneOnIoi_exitExtended hR x)

/-- Real total mass `(exitMeasure ℓ x).real Set.univ` equals `exitLimit ℓ x`. -/
theorem exitMeasure_real_univ {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) (x : S) :
    (exitMeasure ℓ x).real Set.univ = exitLimit ℓ x := by
  simpa only [exitMeasure_def, exitExtended_zero] using
    TauCeti.bernsteinMeasure_real_univ (hℓ.isContinuousCompletelyMonotoneOnIoi_exitExtended hR x)

/-- Sub-probability bound `exitMeasure ℓ x Set.univ ≤ 1`. -/
theorem exitMeasure_univ_le_one {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) (x : S) :
    exitMeasure ℓ x Set.univ ≤ 1 := by
  rw [hℓ.exitMeasure_univ hR x]
  exact ENNReal.ofReal_le_one.mpr (hℓ.exitLimit_le_one x)

/-- Sub-probability bound `(exitMeasure ℓ x).real Set.univ ≤ 1`. -/
theorem exitMeasure_real_univ_le_one {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) (x : S) :
    (exitMeasure ℓ x).real Set.univ ≤ 1 := by
  rw [hℓ.exitMeasure_real_univ hR x]
  exact hℓ.exitLimit_le_one x

/-- **Bernstein–Laplace representation** `\eqref{owc:dod}`: for `lam > 0`, `ℓ lam x` is the
Laplace transform of `exitMeasure ℓ x`. -/
theorem apply_eq_laplaceTransform {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) (x : S) {lam : ℝ} (hlam : 0 < lam) :
    ℓ lam x = TauCeti.laplaceTransform (exitMeasure ℓ x) lam := by
  have h := TauCeti.laplaceTransform_bernsteinMeasure
    (hℓ.isContinuousCompletelyMonotoneOnIoi_exitExtended hR x) hlam.le
  rw [exitExtended_of_pos ℓ x hlam, ← exitMeasure_def] at h
  exact h.symm

/-- Integral form of the Bernstein–Laplace representation `\eqref{owc:dod}`:
`ℓ lam x = ∫ t : ℝ≥0, exp (-lam * t) ∂(exitMeasure ℓ x)` for `lam > 0`. -/
theorem apply_eq_integral_exp {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) (x : S) {lam : ℝ} (hlam : 0 < lam) :
    ℓ lam x = ∫ t : ℝ≥0, Real.exp (-(lam * (t : ℝ))) ∂(exitMeasure ℓ x) := by
  rw [hℓ.apply_eq_laplaceTransform hR x hlam, TauCeti.laplaceTransform_apply]

/-- Uniqueness of the representing finite Borel measure on `ℝ≥0` for `lam ↦ ℓ lam x`. -/
theorem eq_exitMeasure {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) (x : S) {ν : Measure ℝ≥0}
    [IsFiniteMeasure ν] (hν : ∀ lam : ℝ, 0 < lam → ℓ lam x = TauCeti.laplaceTransform ν lam) :
    ν = exitMeasure ℓ x := by
  have hcont : ContinuousWithinAt (TauCeti.laplaceTransform ν) (Set.Ioi 0) 0 :=
    (TauCeti.continuousOn_Ici_laplaceTransform ν).continuousWithinAt (Set.mem_Ici.mpr le_rfl)
      |>.mono Set.Ioi_subset_Ici_self
  have h0_lim : Tendsto (fun lam : ℝ ↦ ℓ lam x) (𝓝[>] 0) (𝓝 (TauCeti.laplaceTransform ν 0)) :=
    hcont.tendsto.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      exact (hν lam hlam).symm
  have h0 : exitLimit ℓ x = TauCeti.laplaceTransform ν 0 :=
    tendsto_nhds_unique (hℓ.tendsto_exitLimit x) h0_lim
  have hrep : TauCeti.RepresentsLaplace ν (exitExtended ℓ x) := by
    refine TauCeti.representsLaplace_iff.mpr ⟨inferInstance, fun t (ht : 0 ≤ t) ↦ ?_⟩
    rcases ht.lt_or_eq with hpos | rfl
    · rw [exitExtended_of_pos ℓ x hpos]; exact hν t hpos
    · rw [exitExtended_zero]; exact h0
  exact hrep.unique (hℓ.representsLaplace_exitExtended hR x)

/-- **Proposition 2 (`prop2`)**: for every exit law `ℓ` and every `x : S`, the representing
measure `exitMeasure ℓ x` has no atom at `0`. -/
theorem exitMeasure_singleton_zero {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ℓ : ℝ → C(S, ℝ)}
    (hℓ : IsExitLaw R ℓ) (hR : IsFellerResolvent R) (x : S) :
    exitMeasure ℓ x {0} = 0 := by
  let μ : Measure ℝ≥0 := exitMeasure ℓ x
  let F : ℕ → ℝ≥0 → ℝ := fun n t ↦ Real.exp (-(((n + 1 : ℕ) : ℝ) * (t : ℝ)))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦
    (by fun_prop : Continuous (F n)).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ t ∂μ, ‖F n t‖ ≤ (1 : ℝ) := fun n ↦
    Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have harg : 0 ≤ ((n + 1 : ℕ) : ℝ) * (t : ℝ) := by positivity
      linarith
  have hF_lim : ∀ᵐ t ∂μ, Tendsto (fun n : ℕ ↦ F n t) atTop
      (𝓝 (Set.indicator ({0} : Set ℝ≥0) (fun _ ↦ (1 : ℝ)) t)) := by
    refine Eventually.of_forall fun t ↦ ?_
    by_cases ht : t = 0
    · subst ht; simp [F]
    · have ht_pos : 0 < (t : ℝ) :=
        lt_of_le_of_ne t.coe_nonneg (fun h ↦ ht (NNReal.coe_eq_zero.mp h.symm))
      rw [Set.indicator_of_notMem (by simpa using ht)]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const ht_pos)
  have h_dct := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hF_meas (integrable_const (1 : ℝ)) hF_bound hF_lim
  have h_eval : Tendsto (fun n : ℕ ↦ ∫ t : ℝ≥0, F n t ∂μ) atTop (𝓝 0) := by
    have hev : (fun n : ℕ ↦ ∫ t : ℝ≥0, F n t ∂μ) = fun n : ℕ ↦ ℓ ((n + 1 : ℕ) : ℝ) x := by
      ext n
      simpa only [F] using
        (hℓ.apply_eq_integral_exp hR x (by positivity : (0 : ℝ) < (n + 1 : ℕ))).symm
    rw [hev]
    exact (((ContinuousMap.evalCLM ℝ x).continuous.tendsto 0).comp (hℓ.tendsto_atTop hR)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h_ind : ∫ t : ℝ≥0, Set.indicator ({0} : Set ℝ≥0) (fun _ ↦ (1 : ℝ)) t ∂μ = μ.real {0} := by
    rw [MeasureTheory.integral_indicator (measurableSet_singleton (0 : ℝ≥0)),
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  have hreal : μ.real {0} = 0 := by rw [← h_ind]; exact tendsto_nhds_unique h_dct h_eval
  rw [Measure.real_def] at hreal
  exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right (measure_ne_top μ {0})

end IsExitLaw

end Compact

end Bernstein

end ExitLaws

/-! ### 3. The lifetime exit law (`Theorem thm4`, `Corollary niczonko`) -/

section LifetimeExitLaw

section Base

variable {S : Type*} [TopologicalSpace S]

/-- The **lifetime exit law** `δ_lam := 1 - lam • R lam 1` associated to a Feller resolvent `R`. -/
def lifetimeExitLaw (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (lam : ℝ) : C(S, ℝ) :=
  1 - lam • R lam 1

/-- Definitional unfolding of `lifetimeExitLaw`. -/
theorem lifetimeExitLaw_def (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (lam : ℝ) :
    lifetimeExitLaw R lam = 1 - lam • R lam 1 := rfl

/-- Pointwise evaluation formula for `lifetimeExitLaw`. -/
@[simp]
theorem lifetimeExitLaw_apply (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (lam : ℝ) (x : S) :
    lifetimeExitLaw R lam x = 1 - lam * R lam 1 x := by
  simp [lifetimeExitLaw_def]

/-- For any Feller resolvent `R` and `lam > 0`, `0 ≤ lifetimeExitLaw R lam`. -/
theorem IsFellerResolvent.lifetimeExitLaw_nonneg
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ lifetimeExitLaw R lam :=
  ContinuousMap.zero_le_iff.mpr fun x ↦
    sub_nonneg.mpr (ContinuousMap.le_one_iff.mp (hR.smul_apply_one_le hlam) x)

/-- For any Feller resolvent `R` and `lam > 0`, `lifetimeExitLaw R lam ≤ 1`. -/
theorem IsFellerResolvent.lifetimeExitLaw_le_one
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) {lam : ℝ} (hlam : 0 < lam) :
    lifetimeExitLaw R lam ≤ 1 := by
  rw [lifetimeExitLaw_def, ContinuousMap.le_one_iff]
  intro x
  have hnn : 0 ≤ (lam • R lam) 1 x :=
    (hR.isNonnegativeOp_smul hlam).apply_apply_nonneg
      (ContinuousMap.zero_le_iff.mpr fun _ ↦ zero_le_one) x
  change 0 ≤ lam * R lam 1 x at hnn
  simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  linarith

/-- **Corollary (`niczonko`, pointwise form)**: for every Feller resolvent `R`, `lam > 0`, and
`x : S`, `lifetimeExitLaw R lam x < 1`. -/
theorem IsFellerResolvent.lifetimeExitLaw_apply_lt_one
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) {lam : ℝ} (hlam : 0 < lam)
    (x : S) :
    lifetimeExitLaw R lam x < 1 := by
  have htend : Tendsto (fun mu : ℝ ↦ mu * R mu 1 x) atTop (𝓝 1) := by
    have h1 := ((ContinuousMap.evalCLM ℝ x).continuous.tendsto 1).comp (hR.tendsto_smul 1)
    simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
      smul_eq_mul, ContinuousMap.one_apply] using h1
  obtain ⟨mu, hmu_pos, hmu_ge⟩ :=
    ((htend.eventually (Ioi_mem_nhds zero_lt_one)).and (eventually_ge_atTop lam)).exists
  have hmu : 0 < mu := lt_of_lt_of_le hlam hmu_ge
  have hRmu_pos : 0 < R mu 1 x := pos_of_mul_pos_right hmu_pos hmu.le
  have hid := congrArg (fun L : C(S, ℝ) →L[ℝ] C(S, ℝ) ↦ L 1 x) (hR.pseudoresolvent hmu hlam)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply, ContinuousMap.smul_apply,
    ContinuousMap.sub_apply, smul_eq_mul] at hid
  have hdiff_nn : 0 ≤ (mu - lam) * R lam (R mu 1) x :=
    mul_nonneg (sub_nonneg.mpr hmu_ge)
      ((hR.isNonnegativeOp hlam).apply_apply_nonneg
        ((hR.isNonnegativeOp hmu).apply_nonneg (ContinuousMap.zero_le_iff.mpr fun _ ↦ zero_le_one))
        x)
  rw [hid, sub_nonneg] at hdiff_nn
  rw [lifetimeExitLaw_apply]
  linarith [mul_pos hlam (lt_of_lt_of_le hRmu_pos hdiff_nn)]

private lemma exit_eq_sub_smul_resolvent
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) (nad : C(S, ℝ))
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    (lam - mu) • R lam (nad - mu • R mu nad) =
      (nad - mu • R mu nad) - (nad - lam • R lam nad) := by
  have hid := congrArg (fun L : C(S, ℝ) →L[ℝ] C(S, ℝ) ↦ L nad) (hR.pseudoresolvent hmu hlam)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply] at hid
  have hsub : (lam - mu) • R lam (R mu nad) = -((mu - lam) • R lam (R mu nad)) := by
    rw [← neg_sub mu lam, neg_smul]
  calc (lam - mu) • R lam (nad - mu • R mu nad)
      = (lam - mu) • R lam nad - mu • ((lam - mu) • R lam (R mu nad)) := by
        rw [map_sub, map_smul, smul_sub, smul_comm]
    _ = (lam - mu) • R lam nad + mu • ((mu - lam) • R lam (R mu nad)) := by
        rw [hsub, smul_neg, sub_neg_eq_add]
    _ = (lam - mu) • R lam nad + mu • (R lam nad - R mu nad) := by rw [hid]
    _ = (nad - mu • R mu nad) - (nad - lam • R lam nad) := by
        rw [sub_smul, smul_sub]; abel

end Base

section Compact

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]

/-- For any Feller resolvent `R` and `lam > 0`, `‖lifetimeExitLaw R lam‖ ≤ 1`. -/
theorem IsFellerResolvent.norm_lifetimeExitLaw_le_one
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) {lam : ℝ} (hlam : 0 < lam) :
    ‖lifetimeExitLaw R lam‖ ≤ 1 :=
  ContinuousMap.norm_le_of_nonneg_of_le (IsFellerResolvent.lifetimeExitLaw_nonneg hR hlam)
    zero_le_one (by simpa only [one_smul] using IsFellerResolvent.lifetimeExitLaw_le_one hR hlam)

/-- General exit-law constructor: if `nad : C(S, ℝ)` satisfies `0 ≤ nad`, `nad ≤ 1`,
`lam • R lam nad ≤ nad` for all `lam > 0`, and `lam₀ • R lam₀ nad ≠ nad` for some `lam₀ > 0`,
then `lam ↦ nad - lam • R lam nad` is an `IsExitLaw` for `R`. -/
theorem IsFellerResolvent.isExitLaw_sub_smul
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R)
    {nad : C(S, ℝ)} (hnad_nn : 0 ≤ nad) (hnad_le : nad ≤ 1)
    (hsmul : ∀ lam : ℝ, 0 < lam → lam • R lam nad ≤ nad)
    (hnontriv : ∃ lam : ℝ, 0 < lam ∧ lam • R lam nad ≠ nad) :
    IsExitLaw R (fun lam : ℝ ↦ nad - lam • R lam nad) := by
  obtain ⟨lam₀, hlam₀, hne⟩ := hnontriv
  have hex : ∃ lam : ℝ, 0 < lam ∧ nad - lam • R lam nad ≠ 0 :=
    ⟨lam₀, hlam₀, sub_ne_zero.mpr hne.symm⟩
  have hnonneg : ∀ lam : ℝ, 0 < lam → 0 ≤ nad - lam • R lam nad := fun _ hlam ↦
    ContinuousMap.zero_le_iff.mpr fun x ↦ sub_nonneg.mpr ((hsmul _ hlam) x)
  have hle_one : ∀ lam : ℝ, 0 < lam → nad - lam • R lam nad ≤ 1 := fun lam hlam ↦ by
    refine ContinuousMap.le_one_iff.mpr fun x ↦ ?_
    have hnn : 0 ≤ (lam • R lam) nad x :=
      (hR.isNonnegativeOp_smul hlam).apply_apply_nonneg hnad_nn x
    change 0 ≤ lam * R lam nad x at hnn
    have hnad1 : nad x ≤ 1 := ContinuousMap.le_one_iff.mp hnad_le x
    rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
    linarith
  have hnorm : ∀ lam : ℝ, 0 < lam → ‖nad - lam • R lam nad‖ ≤ 1 := fun _ hlam ↦
    ContinuousMap.norm_le_of_nonneg_of_le (hnonneg _ hlam) zero_le_one
      (by simpa only [one_smul] using hle_one _ hlam)
  have hid : ∀ lam mu : ℝ, 0 < lam → 0 < mu →
      (lam - mu) • R lam (nad - mu • R mu nad) =
        (nad - mu • R mu nad) - (nad - lam • R lam nad) :=
    fun _ _ hlam hmu ↦ exit_eq_sub_smul_resolvent hR nad hlam hmu
  have hanti := antitoneOn_of_exit_eq hR hnonneg hid
  refine ⟨fun _ _ ↦ ⟨1, one_pos, 1, fun mu hmu _ ↦ hnorm mu hmu⟩,
    hex, hnonneg, fun x ↦ ?_, hid⟩
  exact exists_tendsto_zero_of_antitoneOn (fun _ hmu _ hlam hle ↦ (hanti hmu hlam hle) x)
    fun _ hlam ↦ (hle_one _ hlam) x

/-- **Theorem (`thm4`)**: for any non-conservative Feller resolvent `R`, `lifetimeExitLaw R` is
an exit law for `R`. -/
theorem IsFellerResolvent.isExitLaw_lifetimeExitLaw
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R)
    (hnc : ¬ IsFellerResolvent.isConservative R) :
    IsExitLaw R (lifetimeExitLaw R) := by
  have hnt : ∃ lam : ℝ, 0 < lam ∧ lam • R lam 1 ≠ 1 := by
    rw [IsFellerResolvent.isConservative_iff] at hnc
    push Not at hnc
    exact hnc
  exact IsFellerResolvent.isExitLaw_sub_smul hR
    (ContinuousMap.zero_le_iff.mpr fun _ ↦ zero_le_one) le_rfl
    (fun _ hlam ↦ hR.smul_apply_one_le hlam) hnt

/-- **Corollary (`niczonko`, norm form)**: for every Feller resolvent `R` and `lam > 0`,
`‖lifetimeExitLaw R lam‖ < 1`. -/
theorem IsFellerResolvent.norm_lifetimeExitLaw_lt_one
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) {lam : ℝ} (hlam : 0 < lam) :
    ‖lifetimeExitLaw R lam‖ < 1 := by
  by_cases hS : IsEmpty S
  · have hzero : lifetimeExitLaw R lam = 0 := ContinuousMap.ext isEmptyElim
    simp [hzero]
  · rw [not_isEmpty_iff] at hS
    obtain ⟨x₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (lifetimeExitLaw R lam).continuous.continuousOn
    have hle : ‖lifetimeExitLaw R lam‖ ≤ lifetimeExitLaw R lam x₀ := by
      have hx₀ : 0 ≤ lifetimeExitLaw R lam x₀ :=
        ContinuousMap.zero_le_iff.mp (IsFellerResolvent.lifetimeExitLaw_nonneg hR hlam) x₀
      rw [ContinuousMap.norm_le_iff_abs_le hx₀]
      intro x
      exact abs_le.mpr
        ⟨by linarith [ContinuousMap.zero_le_iff.mp
              (IsFellerResolvent.lifetimeExitLaw_nonneg hR hlam) x],
         hmax (Set.mem_univ x)⟩
    exact hle.trans_lt ((IsFellerResolvent.lifetimeExitLaw_apply_lt_one hR) hlam x₀)

/-- On compact nonempty `S`, `lifetimeExitLaw R lam` attains its maximum on `S`. -/
theorem exists_isMax_lifetimeExitLaw [Nonempty S]
    (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (lam : ℝ) :
    ∃ x₀ : S, ∀ x : S, lifetimeExitLaw R lam x ≤ lifetimeExitLaw R lam x₀ := by
  obtain ⟨x₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (lifetimeExitLaw R lam).continuous.continuousOn
  exact ⟨x₀, fun x ↦ hmax (Set.mem_univ x)⟩

/-- **Corollary (`niczonko`, supremum form)**: for every Feller resolvent `R` on nonempty compact
`S` and `lam > 0`, `sSup (Set.range (lifetimeExitLaw R lam)) < 1`. -/
theorem IsFellerResolvent.sSup_range_lifetimeExitLaw_lt_one [Nonempty S]
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) {lam : ℝ} (hlam : 0 < lam) :
    sSup (Set.range (lifetimeExitLaw R lam)) < 1 := by
  obtain ⟨x₀, hx₀⟩ := exists_isMax_lifetimeExitLaw R lam
  have hle : sSup (Set.range (lifetimeExitLaw R lam)) ≤ lifetimeExitLaw R lam x₀ :=
    csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hx₀)
  exact hle.trans_lt ((IsFellerResolvent.lifetimeExitLaw_apply_lt_one hR) hlam x₀)

end Compact

end LifetimeExitLaw

/-! ### 4. Killed identity resolvent formulas and concrete exit-law witnesses -/

section Witnesses

/-- The killed identity semigroup `T(t) f = exp (-t) • f` is a Feller semigroup on `C(S, ℝ)`
for any compact space `S`. -/
theorem isFellerSemigroupC_killedIdentitySemigroup
    (S : Type*) [TopologicalSpace S] [CompactSpace S] :
    IsFellerSemigroupC (killedIdentitySemigroup S) := by
  rw [isFellerSemigroupC_iff]
  intro t f hf
  rw [killedIdentitySemigroup_apply]
  exact ContinuousMap.zero_le_iff.mpr fun x ↦
    mul_nonneg (Real.exp_nonneg _) (ContinuousMap.zero_le_iff.mp hf x)

/-- Explicit resolvent formula `(killedIdentitySemigroup S).resolventFun lam = (lam + 1)⁻¹ • I`
for all `lam > 0`. -/
theorem resolventFun_killedIdentitySemigroup
    (S : Type*) [TopologicalSpace S] [CompactSpace S] {lam : ℝ} (hlam : 0 < lam) :
    (killedIdentitySemigroup S).resolventFun lam =
      (lam + 1)⁻¹ • ContinuousLinearMap.id ℝ C(S, ℝ) := by
  let T := killedIdentitySemigroup S
  let S₀ := T.toStronglyContinuousSemigroup
  let R₀ : C(S, ℝ) →L[ℝ] C(S, ℝ) := (lam + 1)⁻¹ • ContinuousLinearMap.id ℝ C(S, ℝ)
  have hgen : S₀.generator =
      ((-ContinuousLinearMap.id ℝ C(S, ℝ) : C(S, ℝ) →L[ℝ] C(S, ℝ)) :
        C(S, ℝ) →ₗ[ℝ] C(S, ℝ)).toPMap ⊤ :=
    StronglyContinuousSemigroup.ofBounded_generator (-ContinuousLinearMap.id ℝ C(S, ℝ))
  have hresAt : LinearPMap.IsResolventAt S₀.generator lam R₀ := by
    have hmem : ∀ y : C(S, ℝ), R₀ y ∈ S₀.generator.domain := fun y ↦ by
      rw [hgen]; exact Submodule.mem_top
    refine ⟨hmem, fun y ↦ ?_, fun x ↦ ?_⟩
    · have hAx : S₀.generator ⟨R₀ y, hmem y⟩ = -R₀ y := by
        rw [LinearPMap.congr_fun hgen (hmem y) Submodule.mem_top]; rfl
      rw [hAx, sub_neg_eq_add]
      change lam • ((lam + 1)⁻¹ • y) + (lam + 1)⁻¹ • y = y
      have hsum : lam • ((lam + 1)⁻¹ • y) + (lam + 1)⁻¹ • y =
          (lam + 1) • ((lam + 1)⁻¹ • y) := by
        rw [add_smul, one_smul]
      rw [hsum, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
    · have hAx : S₀.generator x = -(x : C(S, ℝ)) := by
        rw [LinearPMap.congr_fun hgen x.2 Submodule.mem_top]; rfl
      rw [hAx, sub_neg_eq_add]
      change (lam + 1)⁻¹ • (lam • (x : C(S, ℝ)) + (x : C(S, ℝ))) = (x : C(S, ℝ))
      have hsum : lam • (x : C(S, ℝ)) + (x : C(S, ℝ)) = (lam + 1) • (x : C(S, ℝ)) := by
        rw [add_smul, one_smul]
      rw [hsum, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  rw [T.resolventFun_of_pos hlam, ← T.generator_resolvent_eq hlam]
  exact LinearPMap.resolvent_eq_of_isResolventAt hresAt

/-- The killed identity semigroup has no nonzero fixed points `lam • R lam f = f`. -/
theorem eq_zero_of_smul_resolventFun_killedIdentitySemigroup
    (S : Type*) [TopologicalSpace S] [CompactSpace S] {f : C(S, ℝ)}
    (hf : ∃ lam : ℝ, 0 < lam ∧ lam • (killedIdentitySemigroup S).resolventFun lam f = f) :
    f = 0 := by
  obtain ⟨lam, hlam, hlamf⟩ := hf
  rw [resolventFun_killedIdentitySemigroup S hlam, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul] at hlamf
  have hsub : (lam * (lam + 1)⁻¹ - 1) • f = 0 := by rw [sub_smul, one_smul, hlamf, sub_self]
  have hne : lam * (lam + 1)⁻¹ - 1 ≠ 0 := by
    have hpos : 0 < lam + 1 := by linarith
    intro heq
    have h1 := congrArg (· * (lam + 1)) (sub_eq_zero.mp heq)
    rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at h1
    linarith
  exact (smul_eq_zero.mp hsub).resolve_left hne

private noncomputable def expOneMeasure : Measure ℝ≥0 :=
  ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t)))).map Real.toNNReal

private theorem isProbabilityMeasure_expOneMeasure : IsProbabilityMeasure expOneMeasure := by
  refine ⟨?_⟩
  rw [expOneMeasure, Measure.map_apply continuous_real_toNNReal.measurable MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) := by
    simpa only [pow_zero, one_mul, one_mul] using
      TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 one_pos
  have heval : ∫ t : ℝ in Set.Ioi 0, Real.exp (-t) = 1 := by
    have h := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 one_pos
    simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
      div_one] using h
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le), heval,
    ENNReal.ofReal_one]

private theorem laplaceTransform_expOneMeasure {lam : ℝ} (hlam : 0 ≤ lam) :
    TauCeti.laplaceTransform expOneMeasure lam = (lam + 1)⁻¹ := by
  rw [TauCeti.laplaceTransform_apply, expOneMeasure,
    integral_map continuous_real_toNNReal.aemeasurable
      (by fun_prop : Continuous (fun p : ℝ≥0 ↦ Real.exp (-(lam * (p : ℝ))))).aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul
    (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t)))
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : ∫ t : ℝ in Set.Ioi 0, (ENNReal.ofReal (Real.exp (-t))).toReal •
      Real.exp (-(lam * (t.toNNReal : ℝ))) =
      ∫ t : ℝ in Set.Ioi 0, t ^ 0 * Real.exp (-((lam + 1) * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.coe_toNNReal t ht.le, smul_eq_mul,
      pow_zero, one_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hcongr]
  have h := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 (by linarith : 0 < lam + 1)
  simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
    one_div] using h

/-- **Positive `Exp(1)` lifetime exit-law witness on `Set.Icc (0 : ℝ) 1`**: the killed identity
semigroup gives a Feller resolvent `R` whose `lifetimeExitLaw R` is an exit law with explicit
exponential `Exp(1)` representing measure `exitMeasure (lifetimeExitLaw R) x` (having no atom at
`0`) and strict sub-unit supremum `‖lifetimeExitLaw R lam‖ < 1`. -/
theorem exists_killed_Icc_exitLaw_witness :
    let S := Set.Icc (0 : ℝ) 1
    let R := (killedIdentitySemigroup S).resolventFun
    IsFellerResolvent R ∧
      IsExitLaw R (lifetimeExitLaw R) ∧
      (∀ lam : ℝ, 0 < lam → ‖lifetimeExitLaw R lam‖ < 1) ∧
      (∀ x : S, IsFiniteMeasure (exitMeasure (lifetimeExitLaw R) x) ∧
        exitMeasure (lifetimeExitLaw R) x {0} = 0 ∧
        exitMeasure (lifetimeExitLaw R) x Set.univ = 1 ∧
        ∀ lam : ℝ, 0 < lam →
          TauCeti.laplaceTransform (exitMeasure (lifetimeExitLaw R) x) lam = (lam + 1)⁻¹) := by
  intro S R
  have hF : IsFellerSemigroupC (killedIdentitySemigroup S) :=
    isFellerSemigroupC_killedIdentitySemigroup S
  have hR : IsFellerResolvent R := IsFellerResolvent.of_semigroup hF
  have x₀ : S := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hnc : ¬ IsFellerResolvent.isConservative R := fun h ↦ by
    have h1 := congrArg (fun g : C(S, ℝ) ↦ g x₀) (h 1 one_pos)
    dsimp only [R] at h1
    rw [resolventFun_killedIdentitySemigroup S one_pos] at h1
    simp at h1
  have hℓ : IsExitLaw R (lifetimeExitLaw R) := (IsFellerResolvent.isExitLaw_lifetimeExitLaw hR) hnc
  have hmeas : ∀ x : S, IsFiniteMeasure (exitMeasure (lifetimeExitLaw R) x) ∧
      exitMeasure (lifetimeExitLaw R) x {0} = 0 ∧
      exitMeasure (lifetimeExitLaw R) x Set.univ = 1 ∧
      ∀ lam : ℝ, 0 < lam →
        TauCeti.laplaceTransform (exitMeasure (lifetimeExitLaw R) x) lam = (lam + 1)⁻¹ := by
    intro x
    have : IsProbabilityMeasure expOneMeasure := isProbabilityMeasure_expOneMeasure
    have hν : ∀ lam : ℝ, 0 < lam →
        lifetimeExitLaw R lam x = TauCeti.laplaceTransform expOneMeasure lam := fun lam hlam ↦ by
      dsimp only [R]
      rw [lifetimeExitLaw_apply, resolventFun_killedIdentitySemigroup S hlam,
        laplaceTransform_expOneMeasure hlam.le]
      simp only [smul_apply, ContinuousLinearMap.id_apply, ContinuousMap.smul_apply,
        ContinuousMap.one_apply, smul_eq_mul, mul_one]
      field_simp
      ring
    have heq : expOneMeasure = exitMeasure (lifetimeExitLaw R) x := hℓ.eq_exitMeasure hR x hν
    refine ⟨inferInstance, hℓ.exitMeasure_singleton_zero hR x, ?_, fun lam hlam ↦ ?_⟩
    · rw [← heq]; exact measure_univ
    · rw [← hℓ.apply_eq_laplaceTransform hR x hlam]
      exact (hν lam hlam).trans (laplaceTransform_expOneMeasure hlam.le)
  exact ⟨hR, hℓ, fun _ hlam ↦ (IsFellerResolvent.norm_lifetimeExitLaw_lt_one hR) hlam, hmeas⟩

/-- **Negative lifetime exit-law witness (`boolFlipGenerator`)**: the Markov flip semigroup `T` on
`C(Bool, ℝ)` is conservative, so `lifetimeExitLaw T.resolventFun` vanishes identically on `(0, ∞)`
and is therefore not an `IsExitLaw`. -/
theorem exists_boolFlip_negative_lifetimeExitLaw_witness :
    ∃ T : ContractionSemigroup C(Bool, ℝ),
      let R := T.resolventFun
      IsFellerResolvent R ∧
      IsFellerResolvent.isConservative R ∧
      (∀ lam : ℝ, 0 < lam → lifetimeExitLaw R lam = 0) ∧
      ¬ IsExitLaw R (lifetimeExitLaw R) := by
  obtain ⟨T, hT, -, hcons, -⟩ := exists_boolFlip_conservative_fellerSemigroupC
  refine ⟨T, ?_⟩
  dsimp only
  have hR : IsFellerResolvent T.resolventFun := IsFellerResolvent.of_semigroup hT
  have hRcons : IsFellerResolvent.isConservative T.resolventFun :=
    (isConservative_iff_isConservative_resolventFun T).mp hcons
  have hlife : ∀ lam : ℝ, 0 < lam → lifetimeExitLaw T.resolventFun lam = 0 := fun lam hlam ↦ by
    rw [lifetimeExitLaw_def, hRcons lam hlam, sub_self]
  have hnot_exit : ¬ IsExitLaw T.resolventFun (lifetimeExitLaw T.resolventFun) := fun hex ↦ by
    obtain ⟨lam, hlam, hne⟩ := hex.exists_ne_zero
    exact hne (hlife lam hlam)
  exact ⟨hR, hRcons, hlife, hnot_exit⟩

end Witnesses

end Papers.arxiv_2204_09354

end
