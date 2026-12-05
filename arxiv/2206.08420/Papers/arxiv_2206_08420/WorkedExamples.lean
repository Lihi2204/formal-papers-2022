module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuo Matsubara, Jeremias Knoblauch,
   François-Xavier Briol, Chris. J. Oates, "Generalised Bayesian Inference for Discrete
   Intractable Likelihood", arXiv:2206.08420 (v2), https://arxiv.org/abs/2206.08420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08420.ExpFamilyExamples
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.SuccPred.Fin
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Worked Examples: Poisson, Ising, and Multivariate Count Models

Formalizes the Poisson model (`apx:example_3`, `supplement_text.tex:949-955`) bridged to
`ProbabilityTheory.poissonMeasure`, the Ising model (`main_text.tex:484-491`, `apx:example_3`,
`supplement_text.tex:956-962`) bridged to `ProbabilityTheory.isingGibbsMeasure`, and the
multivariate Poisson and Conway–Maxwell–Poisson graphical models (`subsec: multivar count`,
`main_text.tex:537-567`, `supplement_text.tex:1096-1102`) under standard Lean axioms for
`arXiv:2206.08420v2`.
-/

public section

namespace Papers.arxiv_2206_08420

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

universe u

/-! ### Helpers for 1D Parameter Maps & `HasDerivativeAssumption` Congruence -/

section OneDimHelpers

private noncomputable def proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0

private noncomputable def embed0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single 0 (1 : ℝ))

private lemma proj0_apply (θ : EuclideanSpace ℝ (Fin 1)) : proj0 θ = θ 0 := rfl

private lemma norm_proj0_le : ‖proj0‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun θ ↦ ?_
  rw [one_mul, proj0_apply]
  simpa using PiLp.norm_apply_le θ (0 : Fin 1)

private lemma embed0_apply (t : ℝ) : embed0 t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := by
  ext i; rw [Fin.eq_zero i]; simp [embed0]

private lemma norm_embed0_le : ‖embed0‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ ?_
  rw [embed0_apply, one_mul, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma norm_iteratedFDeriv_comp_proj0 {g : ℝ → ℝ}
    {θ : EuclideanSpace ℝ (Fin 1)} (hg_cd : ContDiffAt ℝ 3 g (θ 0)) {Mg : ℝ}
    (hg_deriv : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ‖iteratedDeriv m g (θ 0)‖ ≤ Mg) (s : Fin 3) :
    ‖iteratedFDeriv ℝ (s.val + 1) (fun ϑ ↦ embed0 (g (proj0 ϑ))) θ‖ ≤
      (∑ m ∈ Finset.range 4, (Fintype.card (OrderedFinpartition m) : ℝ)) * Mg := by
  have hMg_nn : 0 ≤ Mg := (norm_nonneg _).trans (hg_deriv 1 le_rfl (by omega))
  have hs_le : ((s.val + 1 : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (by omega : s.val + 1 ≤ 3)
  have hgp_cd : ContDiffAt ℝ (s.val + 1) (g ∘ proj0) θ :=
    (hg_cd.of_le hs_le).comp θ (proj0.contDiff (n := s.val + 1)).contDiffAt
  have hp_bd : ∀ j, 1 ≤ j → j ≤ s.val + 1 → ‖iteratedFDeriv ℝ j proj0 θ‖ ≤ 1 := fun j hj₁ _ ↦ by
    rcases Nat.eq_or_lt_of_le hj₁ with rfl | hj₂
    · rw [norm_iteratedFDeriv_one, proj0.fderiv]; exact norm_proj0_le
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      have hid : iteratedFDeriv ℝ (k + 2) proj0 θ = 0 := by
        have hfd : (fun y ↦ fderiv ℝ (⇑proj0) y) = fun _ ↦ proj0 := funext fun _ ↦ proj0.fderiv
        rw [iteratedFDeriv_succ_eq_comp_right]
        have hf1 : iteratedFDeriv ℝ (k + 1) (fun y ↦ fderiv ℝ (⇑proj0) y) θ = 0 := by
          rw [hfd, iteratedFDeriv_const_of_ne (by omega : k + 1 ≠ 0)]; rfl
        change (continuousMultilinearCurryRightEquiv' ℝ (k + 1) (EuclideanSpace ℝ (Fin 1)) ℝ).symm
          (iteratedFDeriv ℝ (k + 1) (fun y ↦ fderiv ℝ (⇑proj0) y) θ) = 0
        rw [hf1, map_zero]
      simp [hid]
  have hfdb := ContDiffAt.norm_iteratedFDeriv_comp_le_sum (E := EuclideanSpace ℝ (Fin 1))
    (F := ℝ) (G := ℝ) (hg_cd.of_le hs_le) (proj0.contDiff (n := s.val + 1)).contDiffAt hp_bd
  have hcard : ∀ c : OrderedFinpartition (s.val + 1),
      ‖iteratedFDeriv ℝ c.length g (proj0 θ)‖ ≤ Mg := fun c ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, proj0_apply]
    exact hg_deriv c.length (Nat.succ_le_of_lt (c.length_pos (by omega)))
      (c.length_le.trans (by omega))
  have hsum : (∑ c : OrderedFinpartition (s.val + 1),
        ‖iteratedFDeriv ℝ c.length g (proj0 θ)‖) ≤
      (∑ m ∈ Finset.range 4, (Fintype.card (OrderedFinpartition m) : ℝ)) * Mg := by
    refine (Finset.sum_le_sum fun c _ ↦ hcard c).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hMg_nn
    exact Finset.single_le_sum (f := fun m ↦ (Fintype.card (OrderedFinpartition m) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
  have hfdb' : ‖iteratedFDeriv ℝ (s.val + 1) (g ∘ proj0) θ‖ ≤
      (∑ m ∈ Finset.range 4, (Fintype.card (OrderedFinpartition m) : ℝ)) * Mg := by
    refine hfdb.trans ?_
    simpa only [max_self, one_pow, one_mul] using hsum
  have hcomp := (embed0.norm_iteratedFDeriv_comp_left hgp_cd le_rfl).trans
    (mul_le_mul_of_nonneg_left hfdb' (norm_nonneg _))
  exact hcomp.trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right norm_embed0_le (by positivity)

/-- Congruence for `HasDerivativeAssumption` on an open domain `U`. -/
theorem hasDerivativeAssumption_congrOn {d : ℕ} {S : Fin d → Type u}
    [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)] [MeasurableSpace (X S)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : X S → ℝ}
    {p₁ p₂ : E → X S → ℝ} {U : Set E} (hU : IsOpen U) (h : ∀ θ ∈ U, p₁ θ = p₂ θ)
    (hD : HasDerivativeAssumption p p₁ U) : HasDerivativeAssumption p p₂ U := by
  obtain ⟨hcd, hpos, hbd⟩ := (hasDerivativeAssumption_iff _ _ _).mp hD
  refine (hasDerivativeAssumption_iff _ _ _).mpr ⟨fun x ↦ (hcd x).congr fun θ hθ ↦
      congr_fun (h θ hθ).symm x, fun x θ hθ ↦ h θ hθ ▸ hpos x θ hθ, fun j s ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨M1, hM1_int, hM1_bd⟩ := (hbd j s).1
    refine ⟨M1, hM1_int, fun x θ hθ ↦ ?_⟩
    have hev : rPlus p₂ j x =ᶠ[𝓝 θ] rPlus p₁ j x :=
      Filter.eventually_of_mem (hU.mem_nhds hθ) fun ϑ hϑ ↦ by
        simp only [rPlus_apply, h ϑ hϑ]
    rw [(hev.iteratedFDeriv ℝ (s.val + 1)).eq_of_nhds]
    exact hM1_bd x θ hθ
  · obtain ⟨M2, hM2_int, hM2_bd⟩ := (hbd j s).2
    refine ⟨M2, hM2_int, fun x θ hθ ↦ ?_⟩
    have hev : (fun ϑ ↦ rMinus p₂ j x ϑ ^ 2) =ᶠ[𝓝 θ] fun ϑ ↦ rMinus p₁ j x ϑ ^ 2 :=
      Filter.Eventually.mono (hU.mem_nhds hθ) fun ϑ hϑ ↦ by
        simp only [rMinus_apply, h ϑ hϑ]
    rw [(hev.iteratedFDeriv ℝ (s.val + 1)).eq_of_nhds]
    exact hM2_bd x θ hθ

end OneDimHelpers

/-! ### Poisson Model (`apx:example_3`, `supplement_text.tex:949-955`) -/

section PoissonExample

/-- Poisson probability mass function $p_\theta(x) = e^{-\theta_1} \theta_1^x / x!$ on `ℕ`
(`supplement_text.tex:949-955`). -/
noncomputable def poissonPMF (θ : EuclideanSpace ℝ (Fin 1)) (x : X (fun _ : Fin 1 ↦ ℕ)) : ℝ :=
  Real.exp (-θ 0) * (θ 0) ^ (x 0) / ((x 0).factorial : ℝ)

/-- Unfolding equation for `poissonPMF`. -/
theorem poissonPMF_def (θ : EuclideanSpace ℝ (Fin 1)) (x : X (fun _ : Fin 1 ↦ ℕ)) :
    poissonPMF θ x = Real.exp (-θ 0) * (θ 0) ^ (x 0) / ((x 0).factorial : ℝ) := by rfl

/-- Bridge from `poissonPMF` to Mathlib's canonical `ProbabilityTheory.poissonMeasure`. -/
theorem poissonPMF_eq_poissonMeasure (θ : ℝ≥0) (x : X (fun _ : Fin 1 ↦ ℕ)) :
    poissonPMF (WithLp.toLp 2 fun _ : Fin 1 ↦ (θ : ℝ)) x =
      (ProbabilityTheory.poissonMeasure θ).real {x 0} := by
  rw [poissonPMF_def, ProbabilityTheory.poissonMeasure_real_singleton]

/-- `poissonPMF θ` is a positive probability distribution for every `θ 0 > 0`. -/
theorem poissonPMF_isPosProbDist {θ : EuclideanSpace ℝ (Fin 1)} (hθ : 0 < θ 0) :
    IsPosProbDist (poissonPMF θ) := by
  let r : ℝ≥0 := ⟨θ 0, hθ.le⟩
  let e : X (fun _ : Fin 1 ↦ ℕ) ≃ ℕ := ⟨fun x ↦ x 0, fun n _ ↦ n,
    fun x ↦ funext fun i ↦ by rw [Fin.eq_zero i], fun _ ↦ rfl⟩
  have hsum : HasSum (poissonPMF θ) 1 :=
    ((e.hasSum_iff (f := fun n ↦ Real.exp (-r) * (r : ℝ) ^ n / (n.factorial : ℝ))).mpr
      (ProbabilityTheory.hasSum_one_poissonMeasure r)).congr_fun fun _ ↦ rfl
  refine (isPosProbDist_iff _).mpr ⟨fun x ↦ ?_, hsum.summable, hsum.tsum_eq⟩
  rw [poissonPMF_def]
  exact div_pos (mul_pos (Real.exp_pos _) (pow_pos hθ _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- Natural parameter map $\eta(\theta) = \log(\theta_1)$ for the Poisson family
(`supplement_text.tex:953`). -/
noncomputable def poissonEta (θ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ Real.log (θ 0)

/-- Sufficient statistic $T(x) = x$ for the Poisson family (`supplement_text.tex:953`). -/
noncomputable def poissonStat (x : X (fun _ : Fin 1 ↦ ℕ)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (x 0 : ℝ)

/-- Base log-measure $b(x) = -\sum_{k=1}^x \log(k)$ (`supplement_text.tex:951, 953`). -/
noncomputable def poissonBase (x : X (fun _ : Fin 1 ↦ ℕ)) : ℝ :=
  - ∑ k ∈ Finset.Icc 1 (x 0), Real.log (k : ℝ)

/-- Identity $b(x) = -\log(x!)$ (`supplement_text.tex:951`). -/
theorem poissonBase_eq_neg_log_factorial (x : X (fun _ : Fin 1 ↦ ℕ)) :
    poissonBase x = -Real.log ((x 0).factorial : ℝ) := by
  rw [poissonBase]; congr 1
  induction (x 0) with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    ring

/-- Forward statistic difference `TPlus poissonStat 0 x` has unit Euclidean norm. -/
theorem norm_TPlus_poissonStat (x : X (fun _ : Fin 1 ↦ ℕ)) : ‖TPlus poissonStat 0 x‖ = 1 := by
  have hcp : axisPlusX (x 0) = x 0 + 1 := by
    rw [axisPlusX_of_noMax, Order.succ_eq_add_one]
  have hT : TPlus poissonStat 0 x = WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ) := by
    ext i; rw [Fin.eq_zero i, TPlus_apply, PiLp.sub_apply]
    simp [poissonStat, hcp]
  rw [hT, EuclideanSpace.norm_eq]
  simp

/-- Backward base-measure ratio `bMinusExp poissonBase 0 x = x` (`supplement_text.tex:954`). -/
theorem bMinusExp_poissonBase (x : X (fun _ : Fin 1 ↦ ℕ)) :
    bMinusExp poissonBase 0 x = (x 0 : ℝ) := by
  cases hx : x 0 with
  | zero =>
    have hxeq : x = fun _ ↦ 0 := funext fun i ↦ by rw [Fin.eq_zero i, hx]
    have hcm0 : coordMinus (0 : Fin 1) (embedX (fun _ : Fin 1 ↦ (0 : ℕ))) 0 = none := by
      rw [coordMinus_apply_self, embedX_apply]
      exact axisMinus_some_of_isMin_noMax (isMin_bot : IsMin (0 : ℕ))
    have hnot : ¬ ∀ i, (coordMinus (0 : Fin 1) (embedX (fun _ : Fin 1 ↦ (0 : ℕ))) i).isSome :=
      fun hall ↦ by have hs := hall 0; rw [hcm0] at hs; cases hs
    rw [hxeq, bMinusExp_eq_zero_of_not_isSome poissonBase hnot]; simp
  | succ n =>
    have hxeq : x = fun _ ↦ n + 1 := funext fun i ↦ by rw [Fin.eq_zero i, hx]
    have hcm : coordMinus (0 : Fin 1) (embedX x) = embedX (fun _ : Fin 1 ↦ n) := by
      rw [hxeq, ← show coordPlusX (0 : Fin 1) (fun _ : Fin 1 ↦ n) = fun _ ↦ n + 1 from
        funext fun i ↦ by
          rw [Fin.eq_zero i, coordPlusX_apply_self, axisPlusX_of_noMax, Order.succ_eq_add_one],
        coordMinus_embedX_coordPlusX]
    rw [bMinusExp_eq_of_coordMinus_eq poissonBase hcm, poissonBase_eq_neg_log_factorial,
      poissonBase_eq_neg_log_factorial, hx, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    push_cast
    rw [show -Real.log (n.factorial : ℝ) -
        (-(Real.log ((n : ℝ) + 1) + Real.log (n.factorial : ℝ))) =
        Real.log ((n : ℝ) + 1) by ring, Real.exp_log (by positivity)]

/-- Partition function of `(poissonEta, poissonStat, poissonBase)` equals $\exp(\theta_1)$ for
$\theta_1 > 0$. -/
theorem poissonPartition_eq_exp {θ : EuclideanSpace ℝ (Fin 1)} (hθ : 0 < θ 0) :
    expFamilyPartition poissonEta poissonStat poissonBase θ = Real.exp (θ 0) := by
  have hunnorm : ∀ x : X (fun _ : Fin 1 ↦ ℕ),
      expFamilyUnnorm poissonEta poissonStat poissonBase θ x =
        Real.exp (θ 0) * poissonPMF θ x := fun x ↦ by
    rw [expFamilyUnnorm_apply, poissonBase_eq_neg_log_factorial, poissonPMF_def]
    have hinn : ⟪poissonEta θ, poissonStat x⟫_ℝ = Real.log (θ 0) * (x 0 : ℝ) := by
      rw [PiLp.inner_apply]; simp [poissonEta, poissonStat, mul_comm]
    rw [hinn, show Real.log (θ 0) * (x 0 : ℝ) + -Real.log ((x 0).factorial : ℝ) =
      Real.log (θ 0) * (x 0 : ℝ) - Real.log ((x 0).factorial : ℝ) by ring,
      Real.exp_sub, Real.exp_mul, Real.exp_log hθ, Real.rpow_natCast,
      Real.exp_log (Nat.cast_pos.mpr (Nat.factorial_pos (x 0)))]
    rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [expFamilyPartition_def]
  simp_rw [hunnorm]
  rw [tsum_mul_left, (poissonPMF_isPosProbDist hθ).tsum_eq_one, mul_one]

/-- Exponential-family representation of `poissonPMF` (`supplement_text.tex:951-953`) for
`θ 0 > 0`. -/
theorem poissonPMF_eq_expFamilyPMF {θ : EuclideanSpace ℝ (Fin 1)} (hθ : 0 < θ 0) :
    poissonPMF θ = expFamilyPMF poissonEta poissonStat poissonBase θ := by
  funext x
  rw [expFamilyPMF_apply, expFamilyUnnorm_apply, poissonBase_eq_neg_log_factorial,
    poissonPartition_eq_exp hθ, poissonPMF_def]
  have hinn : ⟪poissonEta θ, poissonStat x⟫_ℝ = Real.log (θ 0) * (x 0 : ℝ) := by
    rw [PiLp.inner_apply]; simp [poissonEta, poissonStat, mul_comm]
  rw [hinn, show Real.log (θ 0) * (x 0 : ℝ) + -Real.log ((x 0).factorial : ℝ) =
    Real.log (θ 0) * (x 0 : ℝ) - Real.log ((x 0).factorial : ℝ) by ring,
    Real.exp_sub, Real.exp_mul, Real.exp_log hθ, Real.rpow_natCast,
    Real.exp_log (Nat.cast_pos.mpr (Nat.factorial_pos (x 0))), div_div, mul_comm _ (Real.exp (θ 0)),
    Real.exp_neg]
  ring

private lemma contDiffAt_log_of_pos {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ 3 Real.log t :=
  Real.contDiffAt_log.mpr ht.ne'

private lemma iteratedDeriv_log_one {t : ℝ} (ht : 0 < t) : iteratedDeriv 1 Real.log t = t⁻¹ := by
  rw [iteratedDeriv_one]; exact (Real.hasDerivAt_log ht.ne').deriv

private lemma iteratedDeriv_log_two {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 Real.log t = -(t ^ 2)⁻¹ := by
  have hev : iteratedDeriv 1 Real.log =ᶠ[𝓝 t] fun u ↦ u⁻¹ :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun u hu ↦ iteratedDeriv_log_one hu
  rw [iteratedDeriv_succ, hev.deriv_eq, (hasDerivAt_inv ht.ne').deriv]

private lemma iteratedDeriv_log_three {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 3 Real.log t = 2 * (t ^ 3)⁻¹ := by
  have hev : iteratedDeriv 2 Real.log =ᶠ[𝓝 t] fun u ↦ -(u ^ 2)⁻¹ :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun u hu ↦ iteratedDeriv_log_two hu
  rw [iteratedDeriv_succ, hev.deriv_eq]
  have hd : HasDerivAt (fun u : ℝ ↦ -(u ^ 2)⁻¹) (2 * (t ^ 3)⁻¹) t := by
    convert ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht.ne')).neg using 1
    simp only [Nat.cast_ofNat]; field_simp [ht.ne']; ring
  exact hd.deriv

/-- **Verification of `HasDerivativeAssumption` for the Poisson model**
(`supplement_text.tex:949-955`):
under Standing Assumptions (`IsPosProbDist p`, `InL2Vec p (scoreRatio p)`) and finite second
moment $\mathbb{E}_{X \sim p}[X^2] < \infty$, `poissonPMF` satisfies `HasDerivativeAssumption p`
on any open set `U ⊆ {θ | θ 0 ∈ Set.Ioo a b}` (`0 < a`). -/
theorem poisson_hasDerivativeAssumption {a b : ℝ} (ha : 0 < a) {p : X (fun _ : Fin 1 ↦ ℕ) → ℝ}
    (hp : IsPosProbDist p) (hpL2 : InL2Vec p (scoreRatio p))
    (hp_mom2 : Integrable (fun x : X (fun _ : Fin 1 ↦ ℕ) ↦ (x 0 : ℝ) ^ 2) (posProbMeasure p))
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    (hU_sub : ∀ θ ∈ U, θ 0 ∈ Set.Ioo a b) : HasDerivativeAssumption p poissonPMF U := by
  by_cases hU_ne : U.Nonempty
  · have hab : a < b := (hU_sub hU_ne.some hU_ne.some_mem).1.trans
      (hU_sub hU_ne.some hU_ne.some_mem).2
    have hb : 0 < b := ha.trans hab
    have h_eq : ∀ θ ∈ U, expFamilyPMF poissonEta poissonStat poissonBase θ = poissonPMF θ :=
      fun θ hθ ↦ (poissonPMF_eq_expFamilyPMF (ha.trans (hU_sub θ hθ).1)).symm
    refine hasDerivativeAssumption_congrOn hU h_eq ?_
    have hη_cd : ContDiffOn ℝ 3 poissonEta U := fun θ hθ ↦ by
      have hcomp : poissonEta = fun ϑ ↦ embed0 (Real.log (proj0 ϑ)) := funext fun ϑ ↦ by
        rw [embed0_apply, poissonEta]; rfl
      rw [hcomp]
      exact ((embed0.contDiff (n := 3)).contDiffAt.comp θ
        ((contDiffAt_log_of_pos (ha.trans (hU_sub θ hθ).1)).comp θ
          (proj0.contDiff (n := 3)).contDiffAt)).contDiffWithinAt
    let Mlog : ℝ := max (max |Real.log a| |Real.log b|)
      ((∑ m ∈ Finset.range 4, (Fintype.card (OrderedFinpartition m) : ℝ)) *
        max a⁻¹ (max (a ^ 2)⁻¹ (2 * (a ^ 3)⁻¹)))
    have hη_bd : ∀ θ ∈ U, ‖poissonEta θ‖ ≤ Mlog := fun θ hθ ↦ by
      obtain ⟨hlo, hhi⟩ := hU_sub θ hθ
      have hlog_bd : |Real.log (θ 0)| ≤ max |Real.log a| |Real.log b| := by
        rw [abs_le]; constructor
        · exact (Real.log_le_log ha hlo.le).trans'
            (by linarith [neg_abs_le (Real.log a), le_max_left |Real.log a| |Real.log b|])
        · exact (Real.log_le_log (ha.trans hlo) hhi.le).trans
            ((le_abs_self (Real.log b)).trans (le_max_right _ _))
      have hnorm : ‖poissonEta θ‖ = |Real.log (θ 0)| := by
        rw [poissonEta, EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
      rw [hnorm]; exact hlog_bd.trans (le_max_left _ _)
    have hη_deriv : ∀ θ ∈ U, ∀ s : Fin 3, ‖iteratedFDeriv ℝ (s.val + 1) poissonEta θ‖ ≤ Mlog :=
      fun θ hθ s ↦ by
        have hcomp : poissonEta = fun ϑ ↦ embed0 (Real.log (proj0 ϑ)) := funext fun ϑ ↦ by
          rw [embed0_apply, poissonEta]; rfl
        have ht : 0 < θ 0 := ha.trans (hU_sub θ hθ).1
        have hlo : a ≤ θ 0 := (hU_sub θ hθ).1.le
        let Md := max a⁻¹ (max (a ^ 2)⁻¹ (2 * (a ^ 3)⁻¹))
        have hMd_bd : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ‖iteratedDeriv m Real.log (θ 0)‖ ≤ Md := by
          intro m hm1 hm3
          interval_cases m
          · rw [iteratedDeriv_log_one ht, Real.norm_of_nonneg (inv_pos.mpr ht).le]
            exact (inv_anti₀ ha hlo).trans (le_max_left _ _)
          · rw [iteratedDeriv_log_two ht, norm_neg,
              Real.norm_of_nonneg (inv_pos.mpr (pow_pos ht 2)).le]
            exact (inv_anti₀ (pow_pos ha 2) (pow_le_pow_left₀ ha.le hlo 2)).trans
              ((le_max_left _ _).trans (le_max_right _ _))
          · rw [iteratedDeriv_log_three ht, Real.norm_of_nonneg (by positivity)]
            exact (mul_le_mul_of_nonneg_left
              (inv_anti₀ (pow_pos ha 3) (pow_le_pow_left₀ ha.le hlo 3)) (by norm_num)).trans
              ((le_max_right _ _).trans (le_max_right _ _))
        rw [hcomp]
        exact (norm_iteratedFDeriv_comp_proj0 (contDiffAt_log_of_pos ht) hMd_bd s).trans
          (le_max_right _ _)
    have hT_bd : ∀ j : Fin 1, ∀ x : X (fun _ : Fin 1 ↦ ℕ),
        ‖poissonStat x - poissonStat (coordPlusX j x)‖ ≤ 1 :=
      fun j x ↦ by rw [Fin.eq_zero j, ← TPlus_apply, norm_TPlus_poissonStat]
    have hb_int : ∀ j : Fin 1, Integrable
        (fun x : X (fun _ : Fin 1 ↦ ℕ) ↦ bMinusExp poissonBase j x ^ 2) (posProbMeasure p) :=
      fun j ↦ by
        rw [Fin.eq_zero j]
        exact hp_mom2.congr (.of_forall fun x ↦ by simp [bMinusExp_poissonBase])
    have hZ_sum : ∀ θ ∈ U, Summable (expFamilyUnnorm poissonEta poissonStat poissonBase θ) :=
      fun θ hθ ↦ by
        have hpos := ha.trans (hU_sub θ hθ).1
        exact ((poissonPMF_isPosProbDist hpos).summable.mul_left (Real.exp (θ 0))).congr
          fun x ↦ by
            have hpmf := congr_fun (poissonPMF_eq_expFamilyPMF hpos) x
            rw [expFamilyPMF_apply, poissonPartition_eq_exp hpos] at hpmf
            rw [hpmf, mul_div_cancel₀ _ (Real.exp_pos _).ne']
    have hZ_cd : ContDiffOn ℝ 3 (expFamilyPartition poissonEta poissonStat poissonBase) U := by
      refine (ContDiffOn.congr (f := fun θ ↦ Real.exp (proj0 θ)) ?_ fun θ hθ ↦
        poissonPartition_eq_exp (ha.trans (hU_sub θ hθ).1))
      exact (Real.contDiff_exp.comp proj0.contDiff).contDiffOn
    exact expFamilyPMF_hasDerivativeAssumption hp hpL2 poissonEta poissonStat poissonBase
      hU hη_cd hη_bd hη_deriv hT_bd hb_int hZ_sum hZ_cd
  · have hU_empty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hU_ne
    rw [hU_empty]
    refine (hasDerivativeAssumption_iff _ _ _).mpr
      ⟨fun _ _ h ↦ absurd h (Set.notMem_empty _), fun _ _ h ↦ absurd h (Set.notMem_empty _),
        fun _ _ ↦ ⟨⟨0, integrable_zero _ _ _, fun _ _ h ↦ absurd h (Set.notMem_empty _)⟩,
         ⟨0, integrable_zero _ _ _, fun _ _ h ↦ absurd h (Set.notMem_empty _)⟩⟩⟩

end PoissonExample

/-! ### Ising Model (`main_text.tex:484-491`, `apx:example_3`, `supplement_text.tex:956-962`) -/

section IsingExample

/-- Canonical equivalence between $\{0, 1\}^d$ (`Fin d → Fin 2`) and `Fin d → Bool`. -/
@[expose] def fin2ToBool {d : ℕ} : X (fun _ : Fin d ↦ Fin 2) ≃ (Fin d → Bool) where
  toFun x i := decide (x i = 1)
  invFun ω i := if ω i then 1 else 0
  left_inv x := funext fun i ↦ by
    rcases (by have := (x i).isLt; omega : (x i).val = 0 ∨ (x i).val = 1) with h | h
    · have h0 : x i = 0 := Fin.ext h; simp [h0]
    · have h1 : x i = 1 := Fin.ext h; simp [h1]
  right_inv ω := funext fun i ↦ by cases h : ω i <;> simp [h]

@[simp] lemma fin2ToBool_apply {d : ℕ} (x : X (fun _ : Fin d ↦ Fin 2)) (i : Fin d) :
    fin2ToBool x i = decide (x i = 1) := rfl

lemma isingSpin_fin2ToBool {d : ℕ} (x : X (fun _ : Fin d ↦ Fin 2)) (i : Fin d) :
    isingSpin (fin2ToBool x i) = 2 * ((x i : ℕ) : ℝ) - 1 := by
  rcases (by have := (x i).isLt; omega : (x i).val = 0 ∨ (x i).val = 1) with h | h
  · have h0 : x i = 0 := Fin.ext h
    simp [fin2ToBool_apply, h0, isingSpin_false]
  · have h1 : x i = 1 := Fin.ext h
    simp [fin2ToBool_apply, h1, isingSpin_true]; norm_num

/-- Normalized finite-volume Ising PMF on `Fin d → Fin 2` induced by `PaperLib`'s
`isingBoltzmannWeight` and `isingPartition`. -/
noncomputable def isingGibbsPMF {d : ℕ} (β : ℝ) (J : Matrix (Fin d) (Fin d) ℝ)
    (h : Fin d → ℝ) (x : X (fun _ : Fin d ↦ Fin 2)) : ℝ :=
  isingBoltzmannWeight β J h (fin2ToBool x) / isingPartition β J h

/-- Bridge from `isingGibbsPMF` to `PaperLib`'s `ProbabilityTheory.isingGibbsMeasure`. -/
theorem isingGibbsPMF_eq_isingGibbsMeasure {d : ℕ} (β : ℝ) (J : Matrix (Fin d) (Fin d) ℝ)
    (h : Fin d → ℝ) (x : X (fun _ : Fin d ↦ Fin 2)) :
    isingGibbsPMF β J h x = (isingGibbsMeasure β J h).real {fin2ToBool x} := by
  rw [isingGibbsPMF, isingGibbsMeasure_real_singleton]

/-- `isingGibbsPMF` is a positive probability distribution on `Fin d → Fin 2`. -/
theorem isingGibbsPMF_isPosProbDist {d : ℕ} (β : ℝ) (J : Matrix (Fin d) (Fin d) ℝ)
    (h : Fin d → ℝ) : IsPosProbDist (isingGibbsPMF β J h) := by
  have hsum : HasSum (isingGibbsPMF β J h) 1 := by
    let _ := Fintype.ofFinite (Fin d → Bool)
    have h1 : (∑ ω : Fin d → Bool, isingBoltzmannWeight β J h ω / isingPartition β J h) = 1 := by
      rw [← Finset.sum_div, ← isingPartition_def β J h, div_self (isingPartition_pos β J h).ne']
    have h2 : HasSum (fun x : X (fun _ : Fin d ↦ Fin 2) ↦
        isingBoltzmannWeight β J h (fin2ToBool x) / isingPartition β J h)
        (∑ ω : Fin d → Bool, isingBoltzmannWeight β J h ω / isingPartition β J h) :=
      (fin2ToBool.hasSum_iff (f := fun ω ↦ isingBoltzmannWeight β J h ω /
        isingPartition β J h)).mpr (hasSum_fintype _)
    rwa [h1] at h2
  refine (isPosProbDist_iff _).mpr ⟨fun x ↦ div_pos (isingBoltzmannWeight_pos β J h _)
    (isingPartition_pos β J h), hsum.summable, hsum.tsum_eq⟩

/-- **Ising `HasDerivativeAssumption` for `isingGibbsPMF`** (`supplement_text.tex:956-962`) on
any bounded open set `U` in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isingGibbsPMF_hasDerivativeAssumption {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (h : Fin d → ℝ) {p : X (fun _ : Fin d ↦ Fin 2) → ℝ} (hp : IsPosProbDist p)
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U) :
    HasDerivativeAssumption p
      (fun θ : EuclideanSpace ℝ (Fin 1) ↦ isingGibbsPMF (θ 0) J h) U := by
  let η : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let T : X (fun _ : Fin d ↦ Fin 2) → EuclideanSpace ℝ (Fin 1) := fun x ↦
    WithLp.toLp 2 fun _ ↦ -isingHamiltonian J h (fin2ToBool x)
  have h_eq : ∀ θ : EuclideanSpace ℝ (Fin 1),
      expFamilyPMF η T (fun _ ↦ 0) θ = isingGibbsPMF (θ 0) J h := fun θ ↦ by
    funext x
    have hunn (y : X (fun _ : Fin d ↦ Fin 2)) :
        expFamilyUnnorm η T (fun _ ↦ 0) θ y = isingBoltzmannWeight (θ 0) J h (fin2ToBool y) := by
      rw [expFamilyUnnorm_apply, isingBoltzmannWeight_def, add_zero, PiLp.inner_apply]
      simp [η, T, mul_comm, neg_mul]
    rw [expFamilyPMF_apply, expFamilyPartition_def, isingGibbsPMF]
    simp_rw [hunn]
    have hZ : (∑' y : X (fun _ : Fin d ↦ Fin 2),
        isingBoltzmannWeight (θ 0) J h (fin2ToBool y)) = isingPartition (θ 0) J h := by
      rw [isingPartition_eq_tsum]; exact fin2ToBool.tsum_eq _
    rw [hZ]
  obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall 0
  let Mη : ℝ := max 1 R
  have hη_bd : ∀ θ ∈ U, ‖η θ‖ ≤ Mη := fun θ hθ ↦ by
    have hle : ‖θ‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hθ
    exact hle.trans (le_max_right _ _)
  have hη_deriv : ∀ θ ∈ U, ∀ s : Fin 3, ‖iteratedFDeriv ℝ (s.val + 1) η θ‖ ≤ Mη :=
    fun θ hθ s ↦ by
      rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨j, rfl⟩
      · simp [η, norm_iteratedFDeriv_one, fderiv_id, Mη]
      · have hfd : (fun y : EuclideanSpace ℝ (Fin 1) ↦
            fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z) y) =
            fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
          funext fun _ ↦ fderiv_fun_id
        rw [Fin.val_succ, iteratedFDeriv_succ_eq_comp_right]
        change ‖(continuousMultilinearCurryRightEquiv' ℝ (j.val + 1)
          (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).symm
          (iteratedFDeriv ℝ (j.val + 1)
            (fun y ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z) y) θ)‖ ≤ Mη
        rw [hfd, iteratedFDeriv_const_of_ne (by omega : j.val + 1 ≠ 0)]
        simp only [Pi.zero_apply, map_zero, norm_zero]
        exact (norm_nonneg _).trans (hη_bd θ hθ)
  refine hasDerivativeAssumption_congrOn hU (fun θ _ ↦ h_eq θ) ?_
  exact expFamilyPMF_hasDerivativeAssumption_of_finite hp η T (fun _ ↦ 0) hU contDiffOn_id
    hη_bd hη_deriv

/-- Interaction statistic $T_G(\bm{x}) = \sum_{i=1}^d \sum_{j \in \mathcal{N}_i} x_i x_j$ on
`Fin d → Fin 2` (`eq:ising_model`, `main_text.tex:488`). -/
def isingGraphStat {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (x : X (fun _ : Fin d ↦ Fin 2)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, if G.Adj i j then ((x i : ℕ) : ℝ) * ((x j : ℕ) : ℝ) else 0

/-- Unnormalized density $\exp(\theta^{-1} T_G(\bm{x}))$ of the `{0, 1}^d` graph Ising model
(`eq:ising_model`, `main_text.tex:488`). -/
noncomputable def isingGraphUnnorm {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ (Fin 1)) (x : X (fun _ : Fin d ↦ Fin 2)) : ℝ :=
  Real.exp ((θ 0)⁻¹ * isingGraphStat G x)

/-- Partition function of `isingGraphUnnorm G θ`. -/
noncomputable def isingGraphPartition {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ∑' x : X (fun _ : Fin d ↦ Fin 2), isingGraphUnnorm G θ x

/-- Normalized probability mass function `isingGraphPMF G θ` (`eq:ising_model`,
`main_text.tex:488`). -/
noncomputable def isingGraphPMF {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (θ : EuclideanSpace ℝ (Fin 1)) (x : X (fun _ : Fin d ↦ Fin 2)) : ℝ :=
  isingGraphUnnorm G θ x / isingGraphPartition G θ

/-- Bridge equating the `{0, 1}^d` Ising PMF (`eq:ising_model`, `main_text.tex:488`) to
`PaperLib`'s `ProbabilityTheory.isingGibbsMeasure` for `θ 0 ≠ 0`. -/
theorem isingGraphPMF_eq_isingGibbsMeasure {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    {θ : EuclideanSpace ℝ (Fin 1)} (_hθ : θ 0 ≠ 0) (x : X (fun _ : Fin d ↦ Fin 2)) :
    let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ if G.Adj i j then 1 else 0
    isingGraphPMF G θ x = (isingGibbsMeasure (θ 0)⁻¹ ((1 / 2 : ℝ) • A)
      (fun i ↦ (1 / 2 : ℝ) * ∑ j : Fin d, A i j)).real {fin2ToBool x} := by
  intro A
  let J : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • A
  let h : Fin d → ℝ := fun i ↦ (1 / 2 : ℝ) * ∑ j : Fin d, A i j
  let c : ℝ := -(1 / 4 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, A i j
  have hham : ∀ y : X (fun _ : Fin d ↦ Fin 2),
      -isingHamiltonian J h (fin2ToBool y) = isingGraphStat G y + c := fun y ↦ by
    have hsym : (∑ i : Fin d, ∑ j : Fin d, A i j * ((y j : ℕ) : ℝ)) =
        ∑ i : Fin d, ∑ j : Fin d, A i j * ((y i : ℕ) : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp [A, G.adj_comm]
    simp only [isingHamiltonian_def, J, h, A, Matrix.smul_apply, smul_eq_mul,
      isingSpin_fin2ToBool, isingGraphStat, c, Matrix.of_apply] at *
    have hexp : ∀ i j : Fin d,
        (1 / 2 : ℝ) * (if G.Adj i j then (1 : ℝ) else 0) *
            (2 * ((y i : ℕ) : ℝ) - 1) * (2 * ((y j : ℕ) : ℝ) - 1) =
          2 * (if G.Adj i j then ((y i : ℕ) : ℝ) * ((y j : ℕ) : ℝ) else 0) -
            (if G.Adj i j then (1 : ℝ) else 0) * ((y i : ℕ) : ℝ) -
            (if G.Adj i j then (1 : ℝ) else 0) * ((y j : ℕ) : ℝ) +
            (1 / 2 : ℝ) * (if G.Adj i j then (1 : ℝ) else 0) := fun i j ↦ by
      split_ifs <;> ring
    have hlin : (∑ i : Fin d, (1 / 2 * ∑ j : Fin d, if G.Adj i j then (1 : ℝ) else 0) *
        (2 * ((y i : ℕ) : ℝ) - 1)) =
        (∑ i : Fin d, ∑ j : Fin d, (if G.Adj i j then (1 : ℝ) else 0) * ((y i : ℕ) : ℝ)) -
        1 / 2 * ∑ i : Fin d, ∑ j : Fin d, if G.Adj i j then (1 : ℝ) else 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      ring_nf
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [hsym, hlin]
  have hwt : ∀ y : X (fun _ : Fin d ↦ Fin 2),
      isingBoltzmannWeight (θ 0)⁻¹ J h (fin2ToBool y) =
        Real.exp ((θ 0)⁻¹ * c) * isingGraphUnnorm G θ y := fun y ↦ by
    rw [isingBoltzmannWeight_def, neg_mul, ← mul_neg, hham y, mul_add, Real.exp_add,
      mul_comm (Real.exp ((θ 0)⁻¹ * isingGraphStat G y))]
    rfl
  rw [← isingGibbsPMF_eq_isingGibbsMeasure, isingGibbsPMF, hwt x, isingGraphPMF]
  have hZ : isingPartition (θ 0)⁻¹ J h = Real.exp ((θ 0)⁻¹ * c) * isingGraphPartition G θ := by
    rw [isingPartition_eq_tsum, isingGraphPartition, ← fin2ToBool.tsum_eq]
    simp_rw [hwt]; rw [tsum_mul_left]
  rw [hZ, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- `isingGraphPMF G θ` is a positive probability distribution for every `θ` with `θ 0 ≠ 0`. -/
theorem isingGraphPMF_isPosProbDist {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ 0 ≠ 0) : IsPosProbDist (isingGraphPMF G θ) := by
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ if G.Adj i j then 1 else 0
  have hEq : isingGraphPMF G θ =
      isingGibbsPMF (θ 0)⁻¹ ((1 / 2 : ℝ) • A) (fun i ↦ (1 / 2 : ℝ) * ∑ j : Fin d, A i j) := by
    funext x
    have h1 := isingGraphPMF_eq_isingGibbsMeasure G (θ := θ) hθ x
    dsimp only at h1
    rw [h1, isingGibbsPMF_eq_isingGibbsMeasure _ _ _ x]
  rw [hEq]
  exact isingGibbsPMF_isPosProbDist _ _ _

private lemma contDiffAt_inv_of_pos {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ 3 (fun u : ℝ ↦ u⁻¹) t :=
  contDiffAt_id.inv ht.ne'

private lemma iteratedDeriv_inv_one {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 1 (fun u : ℝ ↦ u⁻¹) t = -(t ^ 2)⁻¹ := by
  rw [iteratedDeriv_one, (hasDerivAt_inv ht.ne').deriv]

private lemma iteratedDeriv_inv_two {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 (fun u : ℝ ↦ u⁻¹) t = 2 * (t ^ 3)⁻¹ := by
  have hev : iteratedDeriv 1 (fun u : ℝ ↦ u⁻¹) =ᶠ[𝓝 t] fun u ↦ -(u ^ 2)⁻¹ :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun u hu ↦ iteratedDeriv_inv_one hu
  rw [iteratedDeriv_succ, hev.deriv_eq]
  have hd : HasDerivAt (fun u : ℝ ↦ -(u ^ 2)⁻¹) (2 * (t ^ 3)⁻¹) t := by
    convert ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht.ne')).neg using 1
    simp only [Nat.cast_ofNat]; field_simp [ht.ne']; ring
  exact hd.deriv

private lemma iteratedDeriv_inv_three {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 3 (fun u : ℝ ↦ u⁻¹) t = -(6 * (t ^ 4)⁻¹) := by
  have hev : iteratedDeriv 2 (fun u : ℝ ↦ u⁻¹) =ᶠ[𝓝 t] fun u ↦ 2 * (u ^ 3)⁻¹ :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun u hu ↦ iteratedDeriv_inv_two hu
  rw [iteratedDeriv_succ, hev.deriv_eq]
  have hd : HasDerivAt (fun u : ℝ ↦ 2 * (u ^ 3)⁻¹) (-(6 * (t ^ 4)⁻¹)) t := by
    convert ((hasDerivAt_pow 3 t).inv (pow_ne_zero 3 ht.ne')).const_mul 2 using 1
    simp only [Nat.cast_ofNat]; field_simp [ht.ne']; ring
  exact hd.deriv

/-- **Ising `HasDerivativeAssumption` for `isingGraphPMF`** (`supplement_text.tex:956-962`) on
set `U ⊆ {θ | θ 0 ∈ Set.Ioo a b}` (`0 < a`). -/
theorem isingGraphPMF_hasDerivativeAssumption {d : ℕ} (G : SimpleGraph (Fin d))
    [DecidableRel G.Adj] {a b : ℝ} (ha : 0 < a) {p : X (fun _ : Fin d ↦ Fin 2) → ℝ}
    (hp : IsPosProbDist p) {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    (hU_sub : ∀ θ ∈ U, θ 0 ∈ Set.Ioo a b) :
    HasDerivativeAssumption p (isingGraphPMF G) U := by
  by_cases hU_ne : U.Nonempty
  · let η : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun θ ↦ embed0 (proj0 θ)⁻¹
    let T : X (fun _ : Fin d ↦ Fin 2) → EuclideanSpace ℝ (Fin 1) := fun x ↦
      WithLp.toLp 2 fun _ ↦ isingGraphStat G x
    have h_eq : ∀ θ ∈ U, expFamilyPMF η T (fun _ ↦ 0) θ = isingGraphPMF G θ := fun θ _ ↦ by
      funext x
      have hunn (y : X (fun _ : Fin d ↦ Fin 2)) :
          expFamilyUnnorm η T (fun _ ↦ 0) θ y = isingGraphUnnorm G θ y := by
        rw [expFamilyUnnorm_apply, add_zero, PiLp.inner_apply]
        simp [η, T, embed0_apply, proj0_apply, isingGraphUnnorm, mul_comm]
      rw [expFamilyPMF_apply, expFamilyPartition_def, isingGraphPMF, isingGraphPartition]
      simp_rw [hunn]
    have hη_cd : ContDiffOn ℝ 3 η U := fun θ hθ ↦
      ((embed0.contDiff (n := 3)).contDiffAt.comp θ
        ((contDiffAt_inv_of_pos (ha.trans (hU_sub θ hθ).1)).comp θ
          (proj0.contDiff (n := 3)).contDiffAt)).contDiffWithinAt
    let Md : ℝ := max (a ^ 2)⁻¹ (max (2 * (a ^ 3)⁻¹) (6 * (a ^ 4)⁻¹))
    let Mη : ℝ := max a⁻¹
      ((∑ m ∈ Finset.range 4, (Fintype.card (OrderedFinpartition m) : ℝ)) * Md)
    have hη_bd : ∀ θ ∈ U, ‖η θ‖ ≤ Mη := fun θ hθ ↦ by
      have ht : 0 < θ 0 := ha.trans (hU_sub θ hθ).1
      have hnorm : ‖η θ‖ = (θ 0)⁻¹ := by
        rw [EuclideanSpace.norm_eq]
        simp [η, embed0_apply, proj0_apply, Real.norm_eq_abs, abs_of_pos ht, Real.sqrt_sq ht.le]
      rw [hnorm]
      exact (inv_anti₀ ha (hU_sub θ hθ).1.le).trans (le_max_left _ _)
    have hη_deriv : ∀ θ ∈ U, ∀ s : Fin 3, ‖iteratedFDeriv ℝ (s.val + 1) η θ‖ ≤ Mη :=
      fun θ hθ s ↦ by
        have ht : 0 < θ 0 := ha.trans (hU_sub θ hθ).1
        have hlo : a ≤ θ 0 := (hU_sub θ hθ).1.le
        have hMd_bd : ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
            ‖iteratedDeriv m (fun u : ℝ ↦ u⁻¹) (θ 0)‖ ≤ Md := by
          intro m hm1 hm3
          interval_cases m
          · rw [iteratedDeriv_inv_one ht, norm_neg,
              Real.norm_of_nonneg (inv_pos.mpr (pow_pos ht 2)).le]
            exact (inv_anti₀ (pow_pos ha 2) (pow_le_pow_left₀ ha.le hlo 2)).trans (le_max_left _ _)
          · rw [iteratedDeriv_inv_two ht, Real.norm_of_nonneg (by positivity)]
            exact (mul_le_mul_of_nonneg_left
              (inv_anti₀ (pow_pos ha 3) (pow_le_pow_left₀ ha.le hlo 3)) (by norm_num)).trans
              ((le_max_left _ _).trans (le_max_right _ _))
          · rw [iteratedDeriv_inv_three ht, norm_neg, Real.norm_of_nonneg (by positivity)]
            exact (mul_le_mul_of_nonneg_left
              (inv_anti₀ (pow_pos ha 4) (pow_le_pow_left₀ ha.le hlo 4)) (by norm_num)).trans
              ((le_max_right _ _).trans (le_max_right _ _))
        exact (norm_iteratedFDeriv_comp_proj0 (contDiffAt_inv_of_pos ht) hMd_bd s).trans
          (le_max_right _ _)
    refine hasDerivativeAssumption_congrOn hU h_eq ?_
    exact expFamilyPMF_hasDerivativeAssumption_of_finite hp η T (fun _ ↦ 0) hU hη_cd
      hη_bd hη_deriv
  · have hU_empty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hU_ne
    rw [hU_empty]
    refine (hasDerivativeAssumption_iff _ _ _).mpr
      ⟨fun _ _ h ↦ absurd h (Set.notMem_empty _), fun _ _ h ↦ absurd h (Set.notMem_empty _),
        fun _ _ ↦ ⟨⟨0, integrable_zero _ _ _, fun _ _ h ↦ absurd h (Set.notMem_empty _)⟩,
         ⟨0, integrable_zero _ _ _, fun _ _ h ↦ absurd h (Set.notMem_empty _)⟩⟩⟩

end IsingExample

/-! ### Multivariate Count Graphical Models (`subsec: multivar count`, `main_text.tex:537-567`) -/

section MultivariateCountModels

/-- Unnormalized density of the Poisson graphical model (`main_text.tex:540`) with graph `G`
on `{0, ..., d-1}`, linear parameters `θ_lin`, and upper-triangular interaction parameters
`θ_pair`. -/
noncomputable def poissonGraphicalUnnorm {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (θ_lin : Fin d → ℝ) (θ_pair : Fin d → Fin d → ℝ) (x : X (fun _ : Fin d ↦ ℕ)) : ℝ :=
  Real.exp (∑ i : Fin d, θ_lin i * (x i : ℝ) -
    ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ G.Adj i j ∧ i < j),
      θ_pair i j * (x i : ℝ) * (x j : ℝ) -
    ∑ i : Fin d, Real.log ((x i).factorial : ℝ))

/-- Unnormalized density of the Conway–Maxwell–Poisson graphical model (`main_text.tex:565`)
with dispersion parameters `θ_disp`, linear parameters `θ_lin`, and interaction parameters
`θ_pair`. -/
noncomputable def cmpGraphicalUnnorm {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (θ_disp θ_lin : Fin d → ℝ) (θ_pair : Fin d → Fin d → ℝ)
    (x : X (fun _ : Fin d ↦ ℕ)) : ℝ :=
  Real.exp (∑ i : Fin d, θ_lin i * (x i : ℝ) -
    ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ G.Adj i j ∧ i < j),
      θ_pair i j * (x i : ℝ) * (x j : ℝ) -
    ∑ i : Fin d, θ_disp i * Real.log ((x i).factorial : ℝ))

/-- Squared-reparameterized CMP graphical model density (`supplement_text.tex:1096-1102`),
globally smooth on `ℝ` for every parameter coordinate. -/
noncomputable def cmpGraphicalSqUnnorm {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (θ_disp θ_lin : Fin d → ℝ) (θ_pair : Fin d → Fin d → ℝ)
    (x : X (fun _ : Fin d ↦ ℕ)) : ℝ :=
  cmpGraphicalUnnorm G (fun i ↦ θ_disp i ^ 2) θ_lin (fun i j ↦ θ_pair i j ^ 2) x

/-- When all dispersion parameters equal `1`, `cmpGraphicalUnnorm` reduces to
`poissonGraphicalUnnorm` (`main_text.tex:567`). -/
theorem cmpGraphicalUnnorm_eq_poissonGraphicalUnnorm_of_one {d : ℕ} (G : SimpleGraph (Fin d))
    [DecidableRel G.Adj] (θ_lin : Fin d → ℝ) (θ_pair : Fin d → Fin d → ℝ)
    (x : X (fun _ : Fin d ↦ ℕ)) :
    cmpGraphicalUnnorm G (fun _ ↦ 1) θ_lin θ_pair x =
      poissonGraphicalUnnorm G θ_lin θ_pair x := by
  simp [cmpGraphicalUnnorm, poissonGraphicalUnnorm]

/-- Strict positivity of `cmpGraphicalUnnorm` everywhere on $\mathbb{N}^d$. -/
theorem cmpGraphicalUnnorm_pos {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (θ_disp θ_lin : Fin d → ℝ) (θ_pair : Fin d → Fin d → ℝ) (x : X (fun _ : Fin d ↦ ℕ)) :
    0 < cmpGraphicalUnnorm G θ_disp θ_lin θ_pair x := Real.exp_pos _

/-- Smoothness $C^\infty$ of the squared-reparameterized CMP graphical model
(`supplement_text.tex:1096-1102`) with respect to `(θ_disp, θ_lin, θ_pair)`. -/
theorem contDiff_cmpGraphicalSqUnnorm {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (x : X (fun _ : Fin d ↦ ℕ)) :
    ContDiff ℝ ⊤ (fun p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → Fin d → ℝ) ↦
      cmpGraphicalSqUnnorm G p.1 p.2.1 p.2.2 x) := by
  unfold cmpGraphicalSqUnnorm cmpGraphicalUnnorm
  have h1 : ContDiff ℝ ⊤ (fun p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → Fin d → ℝ) ↦
      ∑ i : Fin d, p.2.1 i * (x i : ℝ)) :=
    ContDiff.sum fun i _ ↦
      (((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → Fin d → ℝ))).comp
        (ContinuousLinearMap.snd ℝ (Fin d → ℝ)
          ((Fin d → ℝ) × (Fin d → Fin d → ℝ)))).contDiff.mul contDiff_const
  have h2 : ContDiff ℝ ⊤ (fun p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → Fin d → ℝ) ↦
      ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ G.Adj i j ∧ i < j),
        (p.2.2 i j) ^ 2 * (x i : ℝ) * (x j : ℝ)) :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (((((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ Fin d → ℝ) i)).comp
          ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → Fin d → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin d → ℝ)
              ((Fin d → ℝ) × (Fin d → Fin d → ℝ))))).contDiff.pow 2).mul contDiff_const).mul
        contDiff_const
  have h3 : ContDiff ℝ ⊤ (fun p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → Fin d → ℝ) ↦
      ∑ i : Fin d, (p.1 i) ^ 2 * Real.log ((x i).factorial : ℝ)) :=
    ContDiff.sum fun i _ ↦
      ((((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (Fin d → ℝ)
            ((Fin d → ℝ) × (Fin d → Fin d → ℝ)))).contDiff.pow 2).mul contDiff_const)
  exact ((h1.sub h2).sub h3).exp

private lemma summable_exp_mul_sub_rpow_log_factorial (α : ℝ) {ν : ℝ} (hν : 0 < ν) :
    Summable (fun n : ℕ ↦ Real.exp (α * (n : ℝ) - ν * Real.log (n.factorial : ℝ))) := by
  let u : ℕ → ℝ := fun n ↦ Real.exp (α * (n : ℝ) - ν * Real.log (n.factorial : ℝ))
  have hratio : ∀ n : ℕ, ‖u (n + 1)‖ / ‖u n‖ = Real.exp α * ((n : ℝ) + 1) ^ (-ν) := fun n ↦ by
    have hpos : ∀ m, 0 < u m := fun m ↦ Real.exp_pos _
    rw [Real.norm_of_nonneg (hpos _).le, Real.norm_of_nonneg (hpos _).le]
    dsimp only [u]; rw [← Real.exp_sub]
    have hfac : Real.log ((n + 1).factorial : ℝ) =
        Real.log ((n : ℝ) + 1) + Real.log (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
      push_cast; rfl
    rw [hfac]; push_cast
    rw [show (α * ((n : ℝ) + 1) - ν * (Real.log ((n : ℝ) + 1) + Real.log (n.factorial : ℝ))) -
        (α * (n : ℝ) - ν * Real.log (n.factorial : ℝ)) =
        α + (-ν) * Real.log ((n : ℝ) + 1) by ring, Real.exp_add,
      Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_comm (-ν) _]
  have htend : Tendsto (fun n : ℕ ↦ ‖u (n + 1)‖ / ‖u n‖) atTop (𝓝 0) := by
    simp_rw [hratio]
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-ν)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop hν).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using h0.const_mul (Real.exp α)
  exact summable_of_ratio_test_tendsto_lt_one zero_lt_one
    (Eventually.of_forall fun n ↦ (Real.exp_pos _).ne') htend

private lemma summable_pi_fin_prod {d : ℕ} (f : Fin d → ℕ → ℝ)
    (hf_nn : ∀ i n, 0 ≤ f i n) (hf_sum : ∀ i, Summable (f i)) :
    Summable (fun x : X (fun _ : Fin d ↦ ℕ) ↦ ∏ i : Fin d, f i (x i)) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    let e : X (fun _ : Fin (d + 1) ↦ ℕ) ≃ ℕ × X (fun _ : Fin d ↦ ℕ) :=
      ⟨fun x ↦ (x 0, fun i ↦ x i.succ), fun p ↦ Fin.cons p.1 p.2,
        fun x ↦ Fin.cons_self_tail x, fun _ ↦ rfl⟩
    have hprod : Summable (fun p : ℕ × X (fun _ : Fin d ↦ ℕ) ↦
        f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)) :=
      (hf_sum 0).mul_of_nonneg (ih (fun i ↦ f i.succ) (fun i ↦ hf_nn i.succ)
        (fun i ↦ hf_sum i.succ)) (hf_nn 0) fun y ↦ Finset.prod_nonneg fun i _ ↦ hf_nn i.succ _
    exact (e.summable_iff.mpr hprod).congr fun x ↦ by rw [Fin.prod_univ_succ]; rfl

/-- Summability of `cmpGraphicalUnnorm` (`main_text.tex:565`) whenever dispersion parameters
are strictly positive and interaction coefficients are nonnegative. -/
theorem cmpGraphicalUnnorm_summable {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    {θ_disp θ_lin : Fin d → ℝ} {θ_pair : Fin d → Fin d → ℝ}
    (hdisp : ∀ i : Fin d, 0 < θ_disp i)
    (hpair : ∀ i j : Fin d, G.Adj i j → i < j → 0 ≤ θ_pair i j) :
    Summable (cmpGraphicalUnnorm G θ_disp θ_lin θ_pair) := by
  let f : Fin d → ℕ → ℝ := fun i n ↦
    Real.exp (θ_lin i * (n : ℝ) - θ_disp i * Real.log (n.factorial : ℝ))
  have hmaj := summable_pi_fin_prod f (fun _ _ ↦ (Real.exp_pos _).le)
    fun i ↦ summable_exp_mul_sub_rpow_log_factorial (θ_lin i) (hdisp i)
  refine Summable.of_nonneg_of_le (fun x ↦ (cmpGraphicalUnnorm_pos G θ_disp θ_lin θ_pair x).le)
    (fun x ↦ ?_) hmaj
  have hprod : (∏ i : Fin d, f i (x i)) =
      Real.exp (∑ i : Fin d, θ_lin i * (x i : ℝ) -
        ∑ i : Fin d, θ_disp i * Real.log ((x i).factorial : ℝ)) := by
    simp only [f, ← Real.exp_sum, ← Finset.sum_sub_distrib]
  rw [cmpGraphicalUnnorm, hprod]
  refine Real.exp_le_exp.mpr ?_
  have hquad : 0 ≤ ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (fun j ↦ G.Adj i j ∧ i < j),
      θ_pair i j * (x i : ℝ) * (x j : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ by
      obtain ⟨hadj, hlt⟩ := (Finset.mem_filter.mp hj).2
      exact mul_nonneg (mul_nonneg (hpair i j hadj hlt) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  linarith

/-- Summability of `poissonGraphicalUnnorm` (`main_text.tex:540`) whenever all interaction
coefficients are nonnegative. -/
theorem poissonGraphicalUnnorm_summable {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    {θ_lin : Fin d → ℝ} {θ_pair : Fin d → Fin d → ℝ}
    (hpair : ∀ i j : Fin d, G.Adj i j → i < j → 0 ≤ θ_pair i j) :
    Summable (poissonGraphicalUnnorm G θ_lin θ_pair) :=
  (cmpGraphicalUnnorm_summable G (fun _ ↦ zero_lt_one) hpair).congr fun x ↦
    cmpGraphicalUnnorm_eq_poissonGraphicalUnnorm_of_one G θ_lin θ_pair x

end MultivariateCountModels

end Papers.arxiv_2206_08420
