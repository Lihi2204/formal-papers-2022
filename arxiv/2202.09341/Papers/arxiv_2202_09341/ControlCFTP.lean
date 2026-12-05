module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Masanet, Pascal Moyal, "Perfect
   sampling of stochastic matching models with reneging", arXiv:2202.09341 (v2),
   https://arxiv.org/abs/2202.09341, DOI: https://doi.org/10.1017/apr.2023.62. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import TauCeti.Probability.MarkovChain.Invariant
public import Papers.arxiv_2202_09341.SRS

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Control Theorem (`thm:main`), Uniform Ergodicity, Renovating Events, and Small Sets

This module formalizes Section 3.1 (Theorem 1 and Remarks 1–2) and Section 3.2 (renovating events
and small sets) of Masanet and Moyal (`arXiv:2202.09341v2`).

## Main declarations

* `Papers.arxiv_2202_09341.algo1OutputLaw`: distribution of the output of Algorithm 1 under the
  canonical two-sided IID measure `twoSidedIID μ`.
* `Papers.arxiv_2202_09341.twoSidedIID_algo1Terminates_eq_one`,
  `Papers.arxiv_2202_09341.invariant_algo1OutputLaw`,
  `Papers.arxiv_2202_09341.thm_main`, `Papers.arxiv_2202_09341.thm_main_of_isTwoSidedIID`:
  Theorem 1 (`thm:main`) under standard Lean axioms — almost sure termination of Algorithm 1,
  existence and uniqueness of the invariant probability measure `π` of `srsKernel f hf μ`, exact
  distributional correctness of `algo1Output`, and uniform total-variation convergence (Remark 2).
* `Papers.arxiv_2202_09341.twoSidedIID_srsHittingSteps_lt_top_of_isPositiveRecurrent`:
  Remark 1 connecting positive recurrence and irreducibility of `srsKernel g hg μ` to a.s. finite
  hitting times.
* `Papers.arxiv_2202_09341.IsRenovatingEventSeq`,
  `Papers.arxiv_2202_09341.renovatingEventSeq_of_isControlledByAt`: renovating events of length
  `1` induced by control (`subsec:lienrenove`).
* `Papers.arxiv_2202_09341.IsSmallSet`,
  `Papers.arxiv_2202_09341.isSmallSet_iff_exists_isSmallSetDoeblinMinorized`,
  `Papers.arxiv_2202_09341.isDoeblinMinorized_srsKernel_pow_of_isControlledBy`: bridge from
  `def:small` to `ProbabilityTheory.IsSmallSetDoeblinMinorized` and global `m`-smallness of the
  state space under control (`subsec:lienrenove`).

## Source correspondence

* `Perfect_Sample_Matching_R2_2.tex`:
  * Theorem  / Eq.  (L297-374): `thm_main`,
    `thm_main_of_isTwoSidedIID`.
  * Remark 1 (L376-378): `twoSidedIID_srsHittingSteps_lt_top_of_isPositiveRecurrent`.
  * Remark 2 (L380-383): `tendsto_tvDist_srsKernel_pow_comp_algo1OutputLaw`.
  * Section  & Definition  (L386-432):
    `IsRenovatingEventSeq`, `renovatingEventSeq_of_isControlledByAt`, `IsSmallSet`,
    `isSmallSet_iff_exists_isSmallSetDoeblinMinorized`,
    `isDoeblinMinorized_srsKernel_pow_of_isControlledBy`.

## Formalization notes

None (the `q ∈ ℕ*` positivity assumption from Definition  is carried
explicitly via `[NeZero q]` in `thm_main`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2202_09341

section MainControlTheorem

variable {X Y V : Type*}

/-- Canonical law of the output of Algorithm 1 under `twoSidedIID μ`. -/
noncomputable def algo1OutputLaw [MeasurableSpace X] (f : X → V → X) (g : Y → V → Y)
    {q : ℕ} (a : Fin q → X) (b : Fin q → Y) (y : Y) (x₀ : X) [MeasurableSpace V]
    (μ : Measure V) : Measure X :=
  (twoSidedIID μ).map (algo1Output f g a b y x₀)

/-- Definitional unfolding of `algo1OutputLaw`. -/
theorem algo1OutputLaw_def [MeasurableSpace X] (f : X → V → X) (g : Y → V → Y)
    {q : ℕ} (a : Fin q → X) (b : Fin q → Y) (y : Y) (x₀ : X) [MeasurableSpace V]
    (μ : Measure V) :
    algo1OutputLaw f g a b y x₀ μ = (twoSidedIID μ).map (algo1Output f g a b y x₀) := by
  rfl

/-- `algo1OutputLaw` is a probability measure whenever `μ` is a probability measure, `Y` has
measurable singletons, and `f`, `g` are jointly measurable. -/
theorem isProbabilityMeasure_algo1OutputLaw [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace V]
    {f : X → V → X} (hf : Measurable (Function.uncurry f))
    {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    {q : ℕ} (a : Fin q → X) (b : Fin q → Y) (y : Y) (x₀ : X)
    (μ : Measure V) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (algo1OutputLaw f g a b y x₀ μ) := by
  rw [algo1OutputLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_algo1Output hf hg a b y x₀).aemeasurable).mpr inferInstance

/-- Almost-sure termination of Algorithm 1 under `twoSidedIID μ` provided `q > 0` and at least one
endpoint `b i` is hit a.s. from `y` starting at `0`. -/
theorem twoSidedIID_algo1Terminates_eq_one [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V] {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    (μ : Measure V) [IsProbabilityMeasure μ] {q : ℕ} {b : Fin q → Y} {y : Y}
    (hrec : ∃ i : Fin q, twoSidedIID μ {v | srsHittingSteps g v (b i) 0 y < ⊤} = 1) :
    twoSidedIID μ {v | Algo1Terminates g b y v} = 1 := by
  obtain ⟨i, hi⟩ := hrec
  let E : ℕ → Set (ℤ → V) := fun r ↦ {v | srsHittingSteps g v (b i) 0 y ≤ (2 ^ r : ℕ∞)}
  have hmono : Monotone E := fun r s hrs v hv ↦ by
    refine le_trans (Set.mem_ofPred_eq.mp hv) ?_
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hrs
  have hUnion : (⋃ r : ℕ, E r) = {v | srsHittingSteps g v (b i) 0 y < ⊤} := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
    constructor
    · rintro ⟨r, hr⟩
      exact lt_of_le_of_lt hr (ENat.natCast_lt_top (2 ^ r))
    · intro hlt
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne
      refine ⟨n, ?_⟩
      rw [← hn]
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have htend : Tendsto (fun r : ℕ ↦ twoSidedIID μ (E r)) atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := twoSidedIID μ) hmono
    rwa [hUnion, hi] at ht
  have hle : ∀ r : ℕ, twoSidedIID μ (E r) ≤ twoSidedIID μ {v | Algo1Terminates g b y v} := by
    intro r
    have heq : twoSidedIID μ (E r) =
        twoSidedIID μ {v | srsHittingSteps g v (b i) (-(2 ^ r : ℤ)) y ≤ (2 ^ r : ℕ∞)} :=
      (twoSidedIID_srsHittingSteps_le hg μ (b i) (-(2 ^ r : ℤ)) y (2 ^ r)).symm
    rw [heq]
    refine measure_mono fun v hv ↦ ?_
    exact (algo1Terminates_iff g b y v).mpr ⟨r, algo1HitsAt_of_hittingSteps_le i hv⟩
  refine le_antisymm prob_le_one ?_
  exact le_of_tendsto_of_tendsto' htend tendsto_const_nhds hle

/-- Almost-everywhere termination of Algorithm 1 under `twoSidedIID μ`. -/
theorem ae_algo1Terminates [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V] {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    (μ : Measure V) [IsProbabilityMeasure μ] {q : ℕ} {b : Fin q → Y} {y : Y}
    (hrec : ∃ i : Fin q, twoSidedIID μ {v | srsHittingSteps g v (b i) 0 y < ⊤} = 1) :
    ∀ᵐ v ∂twoSidedIID μ, Algo1Terminates g b y v :=
  ae_iff.mpr ((prob_compl_eq_zero_iff (measurableSet_algo1Terminates hg b y)).mpr
    (twoSidedIID_algo1Terminates_eq_one hg μ hrec))

private lemma indepFun_algo1Output_shift_coord [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [mV : MeasurableSpace V]
    {f : X → V → X} (hf : Measurable (Function.uncurry f))
    {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    {q : ℕ} (a : Fin q → X) (b : Fin q → Y) (y : Y) (x₀ : X)
    (μ : Measure V) [IsProbabilityMeasure μ] :
    IndepFun (fun v : ℤ → V ↦ algo1Output f g a b y x₀ (shiftℤ (-1) v))
      (fun v : ℤ → V ↦ v (-1)) (twoSidedIID μ) := by
  have hi := ((isTwoSidedIID_iff _ _ _).mp (isTwoSidedIID_eval μ)).1
  let mBefore : MeasurableSpace (ℤ → V) :=
    ⨆ i ∈ ({j : ℤ | j < -1} : Set ℤ), MeasurableSpace.comap (fun v : ℤ → V ↦ v i) mV
  let mAt : MeasurableSpace (ℤ → V) :=
    ⨆ i ∈ ({(-1 : ℤ)} : Set ℤ), MeasurableSpace.comap (fun v : ℤ → V ↦ v i) mV
  have hind : Indep mBefore mAt (twoSidedIID μ) := by
    refine indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hi ?_
    rw [Set.disjoint_singleton_right]
    simp
  have hm1_shift : @Measurable (ℤ → V) (ℤ → V) mBefore
      (⨆ i ∈ ({j : ℤ | j < 0} : Set ℤ), MeasurableSpace.comap (fun v : ℤ → V ↦ v i) mV)
      (shiftℤ (-1)) := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_iSup]
    refine iSup_le fun j ↦ ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hj ↦ ?_
    simp only [Set.mem_ofPred_eq] at hj
    have hcomp : ((fun v : ℤ → V ↦ v j) ∘ shiftℤ (-1)) = fun v ↦ v (j + -1) := by
      ext v
      exact shiftℤ_apply (-1) v j
    rw [MeasurableSpace.comap_comp, hcomp]
    have hle : j + -1 < -1 := by omega
    exact le_iSup₂_of_le (j + -1) hle le_rfl
  have hm1 := (measurable_algo1Output_lt_zero hf hg a b y x₀).comp hm1_shift
  have hm2 : @Measurable (ℤ → V) V mAt _ (fun v ↦ v (-1)) :=
    (Measurable.of_comap_le le_rfl).mono (le_iSup₂_of_le (-1 : ℤ) rfl le_rfl) le_rfl
  exact indep_of_indep_of_le hind hm1.comap_le hm2.comap_le

private lemma algo1Output_shift_neg_one {f : X → V → X} {g : Y → V → Y} {q : ℕ}
    {a : Fin q → X} {b : Fin q → Y} {y : Y} {x₀ : X} {v : ℤ → V}
    (hctrl : IsControlledByAt f g v a b y)
    (hctrl_shift : IsControlledByAt f g (shiftℤ (-1) v) a b y)
    (hterm : Algo1Terminates g b y v)
    (hterm_shift : Algo1Terminates g b y (shiftℤ (-1) v)) :
    f (algo1Output f g a b y x₀ (shiftℤ (-1) v)) (v (-1)) = algo1Output f g a b y x₀ v := by
  let k₁ : ℕ := 2 ^ algo1StopIter g b y v
  let k₂ : ℕ := 2 ^ algo1StopIter g b y (shiftℤ (-1) v)
  let M : ℕ := max k₁ k₂ + 1
  have hM1 : 2 ^ algo1StopIter g b y v ≤ M := by
    change k₁ ≤ max k₁ k₂ + 1
    exact le_trans (le_max_left _ _) (Nat.le_succ _)
  have hM2 : 2 ^ algo1StopIter g b y (shiftℤ (-1) v) ≤ M - 1 := by
    change k₂ ≤ max k₁ k₂
    exact le_max_right _ _
  have hM_pos : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have h1 : srsStepN f (shiftℤ (-1) v) (-((M - 1 : ℕ) : ℤ)) (M - 1) x₀ =
      algo1Output f g a b y x₀ (shiftℤ (-1) v) :=
    srsStepN_eq_algo1Output_of_ge hctrl_shift hterm_shift hM2 x₀
  have hfn : shiftℤ (-1) v = fun i ↦ v (i + -1) := funext (shiftℤ_apply (-1) v)
  have h2 : srsStepN f (shiftℤ (-1) v) (-((M - 1 : ℕ) : ℤ)) (M - 1) x₀ =
      srsStepN f v (-(M : ℤ)) (M - 1) x₀ := by
    rw [hfn, srsStepN_shift]
    have hidx : -((M - 1 : ℕ) : ℤ) + -1 = -(M : ℤ) := by
      rw [Int.ofNat_sub hM_pos]
      push_cast
      ring
    rw [hidx]
  have h3 : f (srsStepN f v (-(M : ℤ)) (M - 1) x₀) (v (-1)) =
      srsStepN f v (-(M : ℤ)) M x₀ := by
    have hM_succ : M = (M - 1) + 1 := (Nat.sub_add_cancel hM_pos).symm
    conv_rhs => arg 4; rw [hM_succ]
    rw [srsStepN_succ]
    have hidx : -(M : ℤ) + ((M - 1 : ℕ) : ℤ) = -1 := by
      rw [Int.ofNat_sub hM_pos]
      push_cast
      ring
    rw [hidx]
  have h4 : srsStepN f v (-(M : ℤ)) M x₀ = algo1Output f g a b y x₀ v :=
    srsStepN_eq_algo1Output_of_ge hctrl hterm hM1 x₀
  rw [← h1, h2, h3, h4]

/-- Shift-invariance theorem: under $q$-control and a.s. finite hitting times of at least one
endpoint, `algo1OutputLaw f g a b y x₀ μ` is invariant under `srsKernel f hf μ`. -/
theorem invariant_algo1OutputLaw [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace V]
    {f : X → V → X} (hf : Measurable (Function.uncurry f))
    {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    {q : ℕ} {a : Fin q → X} {b : Fin q → Y} {y : Y} (x₀ : X)
    (μ : Measure V) [IsProbabilityMeasure μ]
    (hctrl : IsControlledBy f g a b y)
    (hrec : ∃ i : Fin q, twoSidedIID μ {v | srsHittingSteps g v (b i) 0 y < ⊤} = 1) :
    (srsKernel f hf μ).Invariant (algo1OutputLaw f g a b y x₀ μ) := by
  have hm_out : Measurable (algo1Output f g a b y x₀) := measurable_algo1Output hf hg a b y x₀
  have hprob_out : IsProbabilityMeasure (algo1OutputLaw f g a b y x₀ μ) :=
    isProbabilityMeasure_algo1OutputLaw hf hg a b y x₀ μ
  have hae : ∀ᵐ v ∂twoSidedIID μ, Algo1Terminates g b y v := ae_algo1Terminates hg μ hrec
  have hae_shift : ∀ᵐ v ∂twoSidedIID μ, Algo1Terminates g b y (shiftℤ (-1) v) :=
    (measurePreserving_shiftℤ μ (-1)).quasiMeasurePreserving.ae hae
  have hae_eq : (fun v : ℤ → V ↦ f (algo1Output f g a b y x₀ (shiftℤ (-1) v)) (v (-1))) =ᵐ[
      twoSidedIID μ] algo1Output f g a b y x₀ := by
    filter_upwards [hae, hae_shift] with v hv hv_shift
    exact algo1Output_shift_neg_one ((isControlledBy_iff f g a b y).mp hctrl v)
      ((isControlledBy_iff f g a b y).mp hctrl (shiftℤ (-1) v)) hv hv_shift
  have hind := indepFun_algo1Output_shift_coord hf hg a b y x₀ μ
  have hm_shift_out : Measurable (fun v : ℤ → V ↦ algo1Output f g a b y x₀ (shiftℤ (-1) v)) :=
    hm_out.comp (measurable_shiftℤ (-1))
  have hprod := hind.map_prod_eq_prod_map_map hm_shift_out.aemeasurable
    (measurable_pi_apply (-1 : ℤ)).aemeasurable
  have hmarg1 : (twoSidedIID μ).map (fun v : ℤ → V ↦ algo1Output f g a b y x₀ (shiftℤ (-1) v)) =
      algo1OutputLaw f g a b y x₀ μ := by
    have hcomp : (fun v : ℤ → V ↦ algo1Output f g a b y x₀ (shiftℤ (-1) v)) =
        algo1Output f g a b y x₀ ∘ shiftℤ (-1) := rfl
    rw [hcomp, ← Measure.map_map hm_out (measurable_shiftℤ (-1)),
      (measurePreserving_shiftℤ μ (-1)).map_eq, algo1OutputLaw_def]
  have hmarg2 : (twoSidedIID μ).map (fun v : ℤ → V ↦ v (-1)) = μ := by
    rw [twoSidedIID_def]
    exact Measure.infinitePi_map_eval (fun _ ↦ μ) (-1)
  rw [hmarg1, hmarg2] at hprod
  have hmap_lhs : (twoSidedIID μ).map
      (fun v : ℤ → V ↦ f (algo1Output f g a b y x₀ (shiftℤ (-1) v)) (v (-1))) =
      algo1OutputLaw f g a b y x₀ μ := by
    rw [Measure.map_congr hae_eq, algo1OutputLaw_def]
  have hcomp_f : (fun v : ℤ → V ↦ f (algo1Output f g a b y x₀ (shiftℤ (-1) v)) (v (-1))) =
      Function.uncurry f ∘ (fun v ↦ (algo1Output f g a b y x₀ (shiftℤ (-1) v), v (-1))) := rfl
  rw [Kernel.Invariant]
  calc
    srsKernel f hf μ ∘ₘ algo1OutputLaw f g a b y x₀ μ
      = ((algo1OutputLaw f g a b y x₀ μ).prod μ).map (Function.uncurry f) := by
          ext s hs
          rw [Measure.bind_apply hs (srsKernel f hf μ).aemeasurable,
            Measure.map_apply hf hs, Measure.prod_apply (hs.preimage hf)]
          refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          have hfx : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
          rw [srsKernel_apply, Measure.map_apply hfx hs]
          rfl
    _ = ((twoSidedIID μ).map (fun v ↦ (algo1Output f g a b y x₀ (shiftℤ (-1) v), v (-1)))).map
          (Function.uncurry f) := by rw [hprod]
    _ = algo1OutputLaw f g a b y x₀ μ := by
          rw [Measure.map_map hf (hm_shift_out.prodMk (measurable_pi_apply (-1))), ← hcomp_f,
            hmap_lhs]

private lemma lintegral_srsStepN_pow_comp [MeasurableSpace X] [MeasurableSpace V]
    {f : X → V → X} (hf : Measurable (Function.uncurry f)) (μ : Measure V)
    [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν] (M : ℕ) {B : Set X}
    (hB : MeasurableSet B) :
    ((srsKernel f hf μ ^ M : Kernel X X) ∘ₘ ν) B =
      ∫⁻ v : ℤ → V, ∫⁻ x : X, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (srsStepN f v (-(M : ℤ)) M x) ∂ν
        ∂twoSidedIID μ := by
  have hm_joint : Measurable (fun p : X × (ℤ → V) ↦ srsStepN f p.2 (-(M : ℤ)) M p.1) :=
    measurable_uncurry_srsStepN hf (-(M : ℤ)) M
  have hind_meas :
      Measurable (fun p : X × (ℤ → V) ↦
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (srsStepN f p.2 (-(M : ℤ)) M p.1)) :=
    (measurable_const.indicator hB).comp hm_joint
  rw [Measure.bind_apply hB (srsKernel f hf μ ^ M).aemeasurable]
  have hrow : (fun x : X ↦ (srsKernel f hf μ ^ M) x B) =
      fun x : X ↦ ∫⁻ v : ℤ → V,
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (srsStepN f v (-(M : ℤ)) M x) ∂twoSidedIID μ := by
    ext x
    rw [srsKernel_pow_apply f hf μ (-(M : ℤ)) M x,
      Measure.map_apply (measurable_srsStepN hf (-(M : ℤ)) M x) hB,
      ← lintegral_indicator_one (hB.preimage (measurable_srsStepN hf (-(M : ℤ)) M x))]
    rfl
  rw [hrow]
  exact lintegral_lintegral_swap hind_meas.aemeasurable

/-- Quantitative uniform extended total-variation bound at horizon `M`: for every initial
probability measure `ν` on `X`, the `M`-step distribution `(srsKernel f hf μ ^ M) ∘ₘ ν` is within
`2 * twoSidedIID μ {v | ¬ (Algo1Terminates g b y v ∧ 2 ^ algo1StopIter g b y v ≤ M)}` of
`algo1OutputLaw f g a b y x₀ μ`. -/
theorem etvDist_srsKernel_pow_comp_algo1OutputLaw_le [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace V]
    {f : X → V → X} (hf : Measurable (Function.uncurry f))
    {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    {q : ℕ} {a : Fin q → X} {b : Fin q → Y} {y : Y} (x₀ : X)
    (μ : Measure V) [IsProbabilityMeasure μ]
    (hctrl : IsControlledBy f g a b y)
    (ν : Measure X) [IsProbabilityMeasure ν] (M : ℕ) :
    etvDist ((srsKernel f hf μ ^ M : Kernel X X) ∘ₘ ν) (algo1OutputLaw f g a b y x₀ μ) ≤
      2 * twoSidedIID μ
        {v : ℤ → V | Algo1Terminates g b y v ∧ 2 ^ algo1StopIter g b y v ≤ M}ᶜ := by
  have hm_out : Measurable (algo1Output f g a b y x₀) := measurable_algo1Output hf hg a b y x₀
  have hprob_out : IsProbabilityMeasure (algo1OutputLaw f g a b y x₀ μ) :=
    isProbabilityMeasure_algo1OutputLaw hf hg a b y x₀ μ
  let A : Set (ℤ → V) := {v | Algo1Terminates g b y v ∧ 2 ^ algo1StopIter g b y v ≤ M}
  have hA_meas : MeasurableSet A := by
    have hA_eq : A = {v | Algo1Terminates g b y v} ∩
        ((fun v ↦ (2 ^ algo1StopIter g b y v : ℕ)) ⁻¹' {m : ℕ | m ≤ M}) := by
      ext v
      dsimp only [A]
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    rw [hA_eq]
    exact (measurableSet_algo1Terminates hg b y).inter
      ((Measurable.comp (measurable_of_countable (f := fun r : ℕ ↦ (2 ^ r : ℕ)))
        (measurable_algo1StopIter hg b y)) MeasurableSet.of_discrete)
  have huniv : ((srsKernel f hf μ ^ M : Kernel X X) ∘ₘ ν) Set.univ =
      (algo1OutputLaw f g a b y x₀ μ) Set.univ := by
    simp
  rw [etvDist_le_two_mul_iff huniv]
  intro B hB
  rw [lintegral_srsStepN_pow_comp hf μ ν M hB]
  have hpi_B : (algo1OutputLaw f g a b y x₀ μ) B =
      ∫⁻ v : ℤ → V, ∫⁻ _ : X,
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (algo1Output f g a b y x₀ v) ∂ν ∂twoSidedIID μ := by
    rw [algo1OutputLaw_def, Measure.map_apply hm_out hB,
      ← lintegral_indicator_one (hB.preimage hm_out)]
    refine lintegral_congr fun v ↦ ?_
    rw [lintegral_const, measure_univ, mul_one]
    rfl
  let F : (ℤ → V) → ℝ≥0∞ := fun v ↦
    ∫⁻ x : X, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (srsStepN f v (-(M : ℤ)) M x) ∂ν
  let G : (ℤ → V) → ℝ≥0∞ := fun v ↦
    ∫⁻ _ : X, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (algo1Output f g a b y x₀ v) ∂ν
  have hFG_A : ∀ v ∈ A, F v = G v := fun v hv ↦ by
    dsimp only [A] at hv
    refine lintegral_congr fun x ↦ ?_
    rw [srsStepN_eq_algo1Output_of_ge ((isControlledBy_iff f g a b y).mp hctrl v) hv.1 hv.2 x]
  have hF_le1 : ∀ v, F v ≤ 1 := fun v ↦ by
    calc
      F v ≤ ∫⁻ _ : X, (1 : ℝ≥0∞) ∂ν := lintegral_mono fun x ↦ Set.indicator_apply_le fun _ ↦ le_rfl
      _ = 1 := by simp
  have hsplitF : ∫⁻ v, F v ∂twoSidedIID μ =
      (∫⁻ v in A, F v ∂twoSidedIID μ) + ∫⁻ v in Aᶜ, F v ∂twoSidedIID μ :=
    (lintegral_add_compl F hA_meas).symm
  have hsplitG : ∫⁻ v, G v ∂twoSidedIID μ =
      (∫⁻ v in A, G v ∂twoSidedIID μ) + ∫⁻ v in Aᶜ, G v ∂twoSidedIID μ :=
    (lintegral_add_compl G hA_meas).symm
  have hA_eq : ∫⁻ v in A, F v ∂twoSidedIID μ = ∫⁻ v in A, G v ∂twoSidedIID μ :=
    setLIntegral_congr_fun hA_meas hFG_A
  have hAc_le : ∫⁻ v in Aᶜ, F v ∂twoSidedIID μ ≤ twoSidedIID μ Aᶜ := by
    calc
      ∫⁻ v in Aᶜ, F v ∂twoSidedIID μ ≤ ∫⁻ _ in Aᶜ, (1 : ℝ≥0∞) ∂twoSidedIID μ :=
        setLIntegral_mono' hA_meas.compl fun v _ ↦ hF_le1 v
      _ = twoSidedIID μ Aᶜ := by simp
  change ∫⁻ v, F v ∂twoSidedIID μ ≤ (algo1OutputLaw f g a b y x₀ μ) B + twoSidedIID μ Aᶜ
  rw [hpi_B]
  change ∫⁻ v, F v ∂twoSidedIID μ ≤ ∫⁻ v, G v ∂twoSidedIID μ + twoSidedIID μ Aᶜ
  rw [hsplitF, hsplitG, hA_eq]
  calc
    (∫⁻ v in A, G v ∂twoSidedIID μ) + ∫⁻ v in Aᶜ, F v ∂twoSidedIID μ
      ≤ (∫⁻ v in A, G v ∂twoSidedIID μ) + twoSidedIID μ Aᶜ := add_le_add_right hAc_le _
    _ ≤ ((∫⁻ v in A, G v ∂twoSidedIID μ) + ∫⁻ v in Aᶜ, G v ∂twoSidedIID μ) + twoSidedIID μ Aᶜ :=
        add_le_add_left le_self_add _

private lemma tendsto_measure_algo1Stop_compl [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V] {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    {q : ℕ} (b : Fin q → Y) (y : Y) (μ : Measure V) [IsProbabilityMeasure μ]
    (hrec : ∃ i : Fin q, twoSidedIID μ {v | srsHittingSteps g v (b i) 0 y < ⊤} = 1) :
    Tendsto (fun M : ℕ ↦
      twoSidedIID μ {v : ℤ → V | Algo1Terminates g b y v ∧ 2 ^ algo1StopIter g b y v ≤ M}ᶜ)
      atTop (𝓝 0) := by
  let S : ℕ → Set (ℤ → V) := fun M ↦
    {v : ℤ → V | Algo1Terminates g b y v ∧ 2 ^ algo1StopIter g b y v ≤ M}ᶜ
  have hanti : Antitone S := fun M N hMN v hv hN ↦ hv ⟨hN.1, hN.2.trans hMN⟩
  have hInter : (⋂ M : ℕ, S M) = {v : ℤ → V | ¬ Algo1Terminates g b y v} := by
    ext v
    simp only [Set.mem_iInter, S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le]
    constructor
    · intro h ht
      have hlt := h (2 ^ algo1StopIter g b y v) ht
      exact (lt_irrefl _ hlt)
    · intro hnt M ht
      exact (hnt ht).elim
  have hmeas : ∀ M : ℕ, NullMeasurableSet (S M) (twoSidedIID μ) := fun M ↦ by
    have hS : S M = {v | Algo1Terminates g b y v}ᶜ ∪
        ((fun v ↦ (2 ^ algo1StopIter g b y v : ℕ)) ⁻¹' {m : ℕ | m ≤ M})ᶜ := by
      ext v
      dsimp only [S]
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, not_and_or]
    rw [hS]
    exact ((measurableSet_algo1Terminates hg b y).compl.union
      ((Measurable.comp (measurable_of_countable (f := fun r : ℕ ↦ (2 ^ r : ℕ)))
        (measurable_algo1StopIter hg b y)) MeasurableSet.of_discrete).compl).nullMeasurableSet
  have h0 : twoSidedIID μ (⋂ M : ℕ, S M) = 0 := by
    rw [hInter]
    exact (prob_compl_eq_zero_iff (measurableSet_algo1Terminates hg b y)).mpr
      (twoSidedIID_algo1Terminates_eq_one hg μ hrec)
  have ht := tendsto_measure_iInter_atTop (μ := twoSidedIID μ) hmeas hanti ⟨0, measure_ne_top _ _⟩
  rwa [h0] at ht

/-- Uniform total-variation convergence (Remark 2 of `arXiv:2202.09341v2`): for every initial
probability measure `ν` on `X`, `tvDist ((srsKernel f hf μ ^ M) ∘ₘ ν) (algo1OutputLaw ...)`
converges to `0` uniformly in `ν`. -/
theorem tendsto_tvDist_srsKernel_pow_comp_algo1OutputLaw [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace V]
    {f : X → V → X} (hf : Measurable (Function.uncurry f))
    {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    {q : ℕ} {a : Fin q → X} {b : Fin q → Y} {y : Y} (x₀ : X)
    (μ : Measure V) [IsProbabilityMeasure μ]
    (hctrl : IsControlledBy f g a b y)
    (hrec : ∃ i : Fin q, twoSidedIID μ {v | srsHittingSteps g v (b i) 0 y < ⊤} = 1) :
    Tendsto (fun M : ℕ ↦
      ⨆ (ν : Measure X) (_ : IsProbabilityMeasure ν),
        tvDist ((srsKernel f hf μ ^ M : Kernel X X) ∘ₘ ν) (algo1OutputLaw f g a b y x₀ μ))
      atTop (𝓝 0) := by
  let B : ℕ → ℝ := fun M ↦ 2 * (twoSidedIID μ).real
    {v : ℤ → V | Algo1Terminates g b y v ∧ 2 ^ algo1StopIter g b y v ≤ M}ᶜ
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have h0 : Tendsto (fun M : ℕ ↦ (twoSidedIID μ).real
        {v : ℤ → V | Algo1Terminates g b y v ∧ 2 ^ algo1StopIter g b y v ≤ M}ᶜ)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          (tendsto_measure_algo1Stop_compl hg b y μ hrec)
    simpa only [B, mul_zero] using tendsto_const_nhds.mul h0
  have hle : ∀ M : ℕ,
      (⨆ (ν : Measure X) (_ : IsProbabilityMeasure ν),
        tvDist ((srsKernel f hf μ ^ M : Kernel X X) ∘ₘ ν) (algo1OutputLaw f g a b y x₀ μ)) ≤
        B M := by
    intro M
    refine ciSup_le fun ν ↦ ?_
    by_cases hν : IsProbabilityMeasure ν
    · rw [ciSup_pos hν]
      have hetv := etvDist_srsKernel_pow_comp_algo1OutputLaw_le hf hg x₀ μ hctrl ν M
      have hne : (2 : ℝ≥0∞) * twoSidedIID μ
          {v : ℤ → V | Algo1Terminates g b y v ∧ 2 ^ algo1StopIter g b y v ≤ M}ᶜ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _)
      have htr := ENNReal.toReal_mono hne hetv
      simpa only [tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofNat, B, Measure.real_def] using htr
    · simp only [ciSup_neg hν, Real.sSup_empty]
      exact mul_nonneg (by norm_num) measureReal_nonneg
  refine squeeze_zero (fun M ↦ ?_) hle hB_lim
  by_cases hne : Nonempty X
  · obtain ⟨x⟩ := hne
    have hdirac : IsProbabilityMeasure (Measure.dirac x) := inferInstance
    have hbd : BddAbove (Set.range fun ν : Measure X ↦
        ⨆ (_ : IsProbabilityMeasure ν),
          tvDist ((srsKernel f hf μ ^ M : Kernel X X) ∘ₘ ν) (algo1OutputLaw f g a b y x₀ μ)) := by
      refine ⟨B M, ?_⟩
      rintro _ ⟨ν, rfl⟩
      dsimp only
      by_cases hν : IsProbabilityMeasure ν
      · rw [ciSup_pos hν]
        have hetv := etvDist_srsKernel_pow_comp_algo1OutputLaw_le hf hg x₀ μ hctrl ν M
        have htr := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _)) hetv
        simpa only [tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofNat, B, Measure.real_def] using htr
      · simp only [ciSup_neg hν, Real.sSup_empty]
        exact mul_nonneg (by norm_num) measureReal_nonneg
    have h1 := le_ciSup hbd (Measure.dirac x)
    rw [ciSup_pos hdirac] at h1
    exact tvDist_nonneg.trans h1
  · rw [not_nonempty_iff] at hne
    have h_empty : ∀ ν : Measure X, ¬ IsProbabilityMeasure ν := by
      intro ν hν
      have : Nonempty X := nonempty_of_isProbabilityMeasure ν
      exact hne.false this.some
    simp [h_empty]

/-- Uniqueness of the invariant probability measure of `srsKernel f hf μ` under `q`-control and
a.s. finite hitting times of at least one endpoint. -/
theorem eq_algo1OutputLaw_of_invariant [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace V]
    {f : X → V → X} (hf : Measurable (Function.uncurry f))
    {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    {q : ℕ} {a : Fin q → X} {b : Fin q → Y} {y : Y} (x₀ : X)
    (μ : Measure V) [IsProbabilityMeasure μ]
    (hctrl : IsControlledBy f g a b y)
    (hrec : ∃ i : Fin q, twoSidedIID μ {v | srsHittingSteps g v (b i) 0 y < ⊤} = 1)
    {π' : Measure X} [IsProbabilityMeasure π'] (hπ' : (srsKernel f hf μ).Invariant π') :
    π' = algo1OutputLaw f g a b y x₀ μ := by
  have hprob_out : IsProbabilityMeasure (algo1OutputLaw f g a b y x₀ μ) :=
    isProbabilityMeasure_algo1OutputLaw hf hg a b y x₀ μ
  have htv0 : tvDist π' (algo1OutputLaw f g a b y x₀ μ) = 0 := by
    have hconst : ∀ M : ℕ,
        tvDist π' (algo1OutputLaw f g a b y x₀ μ) ≤
          2 * (twoSidedIID μ).real
            {v : ℤ → V | Algo1Terminates g b y v ∧ 2 ^ algo1StopIter g b y v ≤ M}ᶜ := fun M ↦ by
      have hetv := etvDist_srsKernel_pow_comp_algo1OutputLaw_le hf hg x₀ μ hctrl π' M
      rw [hπ'.pow_comp M] at hetv
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _)) hetv
      simpa only [tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofNat, Measure.real_def] using htr
    have hlim : Tendsto (fun M : ℕ ↦ 2 * (twoSidedIID μ).real
        {v : ℤ → V | Algo1Terminates g b y v ∧ 2 ^ algo1StopIter g b y v ≤ M}ᶜ)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun M : ℕ ↦ (twoSidedIID μ).real
          {v : ℤ → V | Algo1Terminates g b y v ∧ 2 ^ algo1StopIter g b y v ≤ M}ᶜ)
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real_def] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
            (tendsto_measure_algo1Stop_compl hg b y μ hrec)
      simpa only [mul_zero] using tendsto_const_nhds.mul h0
    exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hconst)) tvDist_nonneg
  exact tvDist_eq_zero_iff.mp htv0

/-- **Theorem 1 (`thm:main` of `arXiv:2202.09341v2`)**: under a canonical two-sided IID sequence
`(ℤ → V, twoSidedIID μ)` with `q > 0`, if `Y` $q$-controls `X` via `(a, b, y)` and every endpoint
`b i` has a.s. finite hitting time from `y`, then Algorithm 1 terminates `twoSidedIID μ`-a.s.,
`srsKernel f hf μ` admits a unique invariant probability measure `π`, and `algo1Output` is
distributed according to `π` (for every fallback `x₀`, here `a 0`). -/
theorem thm_main [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V]
    {f : X → V → X} (hf : Measurable (Function.uncurry f))
    {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    (μ : Measure V) [IsProbabilityMeasure μ] {q : ℕ} [NeZero q]
    {a : Fin q → X} {b : Fin q → Y} {y : Y}
    (hctrl : IsControlledBy f g a b y)
    (hrec : ∀ i : Fin q, twoSidedIID μ {v | srsHittingSteps g v (b i) 0 y < ⊤} = 1) :
    twoSidedIID μ {v | Algo1Terminates g b y v} = 1 ∧
      ∃ π : Measure X, IsProbabilityMeasure π ∧ (srsKernel f hf μ).Invariant π ∧
        (∀ π' : Measure X, IsProbabilityMeasure π' → (srsKernel f hf μ).Invariant π' → π' = π) ∧
        HasLaw (algo1Output f g a b y (a 0)) π (twoSidedIID μ) := by
  have hrec_ex : ∃ i : Fin q, twoSidedIID μ {v | srsHittingSteps g v (b i) 0 y < ⊤} = 1 :=
    ⟨0, hrec 0⟩
  refine ⟨twoSidedIID_algo1Terminates_eq_one hg μ hrec_ex,
    algo1OutputLaw f g a b y (a 0) μ,
    isProbabilityMeasure_algo1OutputLaw hf hg a b y (a 0) μ,
    invariant_algo1OutputLaw hf hg (a 0) μ hctrl hrec_ex, ?_,
    ⟨(measurable_algo1Output hf hg a b y (a 0)).aemeasurable, rfl⟩⟩
  intro π' hprob' hinv'
  exact eq_algo1OutputLaw_of_invariant hf hg (a 0) μ hctrl hrec_ex hinv'

/-- **Theorem 1 (`thm:main`) on an arbitrary probability space `(Ω, P)`**: if `v : ℤ → Ω → V` is a
coordinatewise-measurable two-sided IID sequence with marginal law `μ`, `Y` $q$-controls `X`
(`q > 0`), and every endpoint `b i` is hit a.s. from `y` starting at `0`, then Algorithm 1
terminates `P`-a.s. and its output `ω ↦ algo1Output f g a b y (a 0) (fun n ↦ v n ω)` has law `π`,
the unique invariant probability measure of `srsKernel f hf μ`. -/
theorem thm_main_of_isTwoSidedIID {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace V]
    {v : ℤ → Ω → V} {μ : Measure V} {P : Measure Ω} [IsProbabilityMeasure μ]
    (hv : IsTwoSidedIID v μ P) (hm : ∀ n : ℤ, Measurable (v n))
    {f : X → V → X} (hf : Measurable (Function.uncurry f))
    {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    {q : ℕ} [NeZero q] {a : Fin q → X} {b : Fin q → Y} {y : Y}
    (hctrl : IsControlledBy f g a b y)
    (hrec : ∀ i : Fin q, P {ω | srsHittingSteps g (fun n ↦ v n ω) (b i) 0 y < ⊤} = 1) :
    P {ω | Algo1Terminates g b y (fun n ↦ v n ω)} = 1 ∧
      ∃ π : Measure X, IsProbabilityMeasure π ∧ (srsKernel f hf μ).Invariant π ∧
        (∀ π' : Measure X, IsProbabilityMeasure π' → (srsKernel f hf μ).Invariant π' → π' = π) ∧
        HasLaw (fun ω ↦ algo1Output f g a b y (a 0) (fun n ↦ v n ω)) π P := by
  have hlaw : HasLaw (fun ω n ↦ v n ω) (twoSidedIID μ) P := hv.hasLaw_traj hm
  have htraj_meas : Measurable (fun ω n ↦ v n ω) := measurable_pi_iff.2 hm
  have hrec' : ∀ i : Fin q, twoSidedIID μ {w | srsHittingSteps g w (b i) 0 y < ⊤} = 1 := by
    intro i
    rw [← hlaw.map_eq, Measure.map_apply htraj_meas
      (measurableSet_srsHittingSteps_lt_top hg (b i) 0 y)]
    exact hrec i
  obtain ⟨hterm, π, hprob, hinv, huniq, hlaw_out⟩ := thm_main hf hg μ hctrl hrec'
  refine ⟨?_, π, hprob, hinv, huniq, hlaw_out.comp hlaw⟩
  rw [← hterm, ← hlaw.map_eq,
    Measure.map_apply htraj_meas (measurableSet_algo1Terminates hg b y)]
  rfl

end MainControlTheorem

section PositiveRecurrenceRemark

variable {Y V : Type*}

/-- **Remark 1 of `arXiv:2202.09341v2`**: if the auxiliary chain `srsKernel g hg μ` on a measurable
space `Y` with measurable singletons is irreducible with respect to `Measure.count` and positive
recurrent at some state `z`, then from every starting point `y` every target `b` is reached in a.s.
finitely many steps (`srsHittingSteps g v b 0 y < ⊤` with probability `1`). -/
theorem twoSidedIID_srsHittingSteps_lt_top_of_isPositiveRecurrent
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace V]
    {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    (μ : Measure V) [IsProbabilityMeasure μ]
    [Kernel.IsIrreducible Measure.count (srsKernel g hg μ)]
    {z : Y} (hz : (srsKernel g hg μ).IsPositiveRecurrent z) (y b : Y) :
    twoSidedIID μ {v | srsHittingSteps g v b 0 y < ⊤} = 1 := by
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac y) (srsKernel g hg μ),
      hittingAfter (fun n ω ↦ ω n) {b} 0 ω ≠ ⊤ :=
    hz.isRecurrent.ae_hittingAfter_ne_top_of_isIrreducible (Measure.dirac y) b
  have hlaw : HasLaw (fun v n ↦ srsStepN g v 0 n y)
      (markovChainLaw (Measure.dirac y) (srsKernel g hg μ)) (twoSidedIID μ) :=
    hasLaw_srsStepN_markovChainLaw g hg μ 0 y
  have hae_v : ∀ᵐ v ∂twoSidedIID μ,
      hittingAfter (fun n (w : ℤ → V) ↦ srsStepN g w 0 n y) {b} 0 v ≠ ⊤ := by
    have hmeas : Measurable (fun v (n : ℕ) ↦ srsStepN g v 0 n y) :=
      measurable_pi_iff.2 fun n ↦ measurable_srsStepN hg 0 n y
    have hset_eq : {ω : ℕ → Y | hittingAfter (fun n ω ↦ ω n) {b} 0 ω ≠ ⊤} =
        ⋃ n : ℕ, {ω : ℕ → Y | ω n = b} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ne_eq, hittingAfter_eq_top_iff, Nat.zero_le,
        Set.mem_singleton_iff, true_implies, not_forall, not_not, Set.mem_iUnion]
    have hm_set : MeasurableSet {ω : ℕ → Y | hittingAfter (fun n ω ↦ ω n) {b} 0 ω ≠ ⊤} := by
      rw [hset_eq]
      exact MeasurableSet.iUnion fun n ↦
        (measurableSet_singleton b).preimage (measurable_pi_apply n)
    have hprob1 : markovChainLaw (Measure.dirac y) (srsKernel g hg μ)
        {ω : ℕ → Y | hittingAfter (fun n ω ↦ ω n) {b} 0 ω ≠ ⊤} = 1 :=
      (prob_compl_eq_zero_iff hm_set).mp (ae_iff.mp hae)
    have hpre : (fun v n ↦ srsStepN g v 0 n y) ⁻¹'
          {ω : ℕ → Y | hittingAfter (fun n ω ↦ ω n) {b} 0 ω ≠ ⊤} =
        {v | hittingAfter (fun n (w : ℤ → V) ↦ srsStepN g w 0 n y) {b} 0 v ≠ ⊤} := rfl
    rw [← hlaw.map_eq, Measure.map_apply hmeas hm_set, hpre] at hprob1
    refine ae_iff.mpr ((prob_compl_eq_zero_iff ?_).mpr hprob1)
    exact hm_set.preimage hmeas
  have hae_hit : ∀ᵐ v ∂twoSidedIID μ, srsHittingSteps g v b 0 y < ⊤ := by
    filter_upwards [hae_v] with v hv
    rw [srsHittingSteps_lt_top_iff]
    by_contra hnone
    push Not at hnone
    apply hv
    rw [hittingAfter_eq_top_iff]
    intro j _
    exact hnone j
  exact (prob_compl_eq_zero_iff (measurableSet_srsHittingSteps_lt_top hg b 0 y)).mp
    (ae_iff.mp hae_hit)

end PositiveRecurrenceRemark

section RenovatingAndSmallSets

variable {X Y V Ω : Type*}

/-- Renovating event sequence of length `m` and associated mapping `h` for a sequence `Xseq` driven
by `v` (`subsec:lienrenove`): on `A n`, `Xseq (n + m) ω = h (fun i : Fin m ↦ v (n + i) ω)`. -/
def IsRenovatingEventSeq (Xseq : ℤ → Ω → X) (v : ℤ → Ω → V) (m : ℕ)
    (h : (Fin m → V) → X) (A : ℤ → Set Ω) : Prop :=
  ∀ n : ℤ, ∀ ω ∈ A n, Xseq (n + m) ω = h (fun i : Fin m ↦ v (n + i) ω)

/-- Equivalence characterization for `IsRenovatingEventSeq`. -/
@[simp]
theorem isRenovatingEventSeq_iff (Xseq : ℤ → Ω → X) (v : ℤ → Ω → V) (m : ℕ)
    (h : (Fin m → V) → X) (A : ℤ → Set Ω) :
    IsRenovatingEventSeq Xseq v m h A ↔
      ∀ n : ℤ, ∀ ω ∈ A n, Xseq (n + m) ω = h (fun i : Fin m ↦ v (n + i) ω) := by
  rfl

/-- Under `IsControlledByAt`, for each fixed start time `k`, initial state `x`, and endpoint index
`i`, the events `A_n = {v | k ≤ n ∧ srsPath g v k n y = b i}` form a sequence of renovating events
of length `1` with associated map `u ↦ f (a i) (u 0)` (`subsec:lienrenove`). -/
theorem renovatingEventSeq_of_isControlledByAt {f : X → V → X} {g : Y → V → Y} {v : ℤ → V}
    {q : ℕ} {a : Fin q → X} {b : Fin q → Y} {y : Y}
    (hctrl : IsControlledByAt f g v a b y) (k : ℤ) (x : X) (i : Fin q) :
    IsRenovatingEventSeq (fun n (w : ℤ → V) ↦ srsPath f w k n x) (fun n w ↦ w n) 1
      (fun u ↦ f (a i) (u 0))
      (fun n ↦ {w : ℤ → V | k ≤ n ∧ w = v ∧ srsPath g w k n y = b i}) := by
  intro n w ⟨hkn, hw, hhit⟩
  subst hw
  have hx : srsPath f w k n x = a i := by
    rw [srsPath_def] at hhit ⊢
    exact (isControlledByAt_iff f g w a b y).mp hctrl i k (n - k).toNat hhit x
  simp [srsPath_succ hkn x, hx]

/-- Under `IsControlledBy`, for each fixed start time `k`, initial state `x`, and endpoint index
`i`, the events `A_n = {w | k ≤ n ∧ srsPath g w k n y = b i}` form a sample-space-wide sequence
of renovating events of length `1` with associated map `u ↦ f (a i) (u 0)` (`subsec:lienrenove`). -/
theorem renovatingEventSeq_of_isControlledBy {f : X → V → X} {g : Y → V → Y}
    {q : ℕ} {a : Fin q → X} {b : Fin q → Y} {y : Y}
    (hctrl : IsControlledBy f g a b y) (k : ℤ) (x : X) (i : Fin q) :
    IsRenovatingEventSeq (fun n (w : ℤ → V) ↦ srsPath f w k n x) (fun n w ↦ w n) 1
      (fun u ↦ f (a i) (u 0))
      (fun n ↦ {w : ℤ → V | k ≤ n ∧ srsPath g w k n y = b i}) := by
  intro n w ⟨hkn, hhit⟩
  have hx : srsPath f w k n x = a i := by
    rw [srsPath_def] at hhit ⊢
    exact (isControlledByAt_iff f g w a b y).mp ((isControlledBy_iff f g a b y).mp hctrl w)
      i k (n - k).toNat hhit x
  simp [srsPath_succ hkn x, hx]

/-- `m`-small set for a Markov kernel `κ` (`def:small` of `arXiv:2202.09341v2`): `A` is `m`-small
if `0 < m` and there exist `η > 0` and a nonzero finite Borel measure `μ_m` on `X` such that
`η * μ_m B ≤ (κ ^ m) x B` for all `x ∈ A` and measurable `B`. -/
def IsSmallSet [MeasurableSpace X] (κ : Kernel X X) (m : ℕ) (A : Set X) : Prop :=
  0 < m ∧ ∃ (η : ℝ≥0∞) (μm : Measure X), 0 < η ∧ μm Set.univ ≠ 0 ∧ IsFiniteMeasure μm ∧
    ∀ x ∈ A, ∀ ⦃B : Set X⦄, MeasurableSet B → η * μm B ≤ (κ ^ m) x B

/-- Definitional unfolding of `IsSmallSet`. -/
theorem isSmallSet_def [MeasurableSpace X] (κ : Kernel X X) (m : ℕ) (A : Set X) :
    IsSmallSet κ m A = (0 < m ∧ ∃ (η : ℝ≥0∞) (μm : Measure X),
      0 < η ∧ μm Set.univ ≠ 0 ∧ IsFiniteMeasure μm ∧
        ∀ x ∈ A, ∀ ⦃B : Set X⦄, MeasurableSet B → η * μm B ≤ (κ ^ m) x B) := by
  rfl

/-- Bridge between Definition 3 (`IsSmallSet`) and `ProbabilityTheory.IsSmallSetDoeblinMinorized`:
`A` is `m`-small for `κ` iff `0 < m` and `(κ ^ m)` satisfies `IsSmallSetDoeblinMinorized` on `A`
with some positive weight `0 < ε` and probability measure `ν`. -/
theorem isSmallSet_iff_exists_isSmallSetDoeblinMinorized [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] (m : ℕ) (A : Set X) :
    IsSmallSet κ m A ↔
      0 < m ∧ ∃ (ε : ℝ) (ν : Measure X), 0 < ε ∧ IsSmallSetDoeblinMinorized (κ ^ m) A ε ν := by
  constructor
  · rintro ⟨hm, η, μm, hη, hnz, hfin, hle⟩
    refine ⟨hm, ?_⟩
    by_cases hA : A.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hA
      have hη_ne_top : η ≠ ⊤ := by
        intro htop
        have h1 := hle x₀ hx₀ .univ
        rw [htop, ENNReal.top_mul hnz, measure_univ] at h1
        exact absurd (top_le_iff.mp h1) ENNReal.one_ne_top
      let c : ℝ≥0∞ := μm Set.univ
      have hc0 : 0 < c := pos_iff_ne_zero.mpr hnz
      have hc_ne_top : c ≠ ⊤ := measure_ne_top μm Set.univ
      let ν : Measure X := c⁻¹ • μm
      have hν_prob : IsProbabilityMeasure ν := by
        refine ⟨?_⟩
        rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hnz hc_ne_top]
      let ε : ℝ := (η * c).toReal
      have hε_pos : 0 < ε :=
        ENNReal.toReal_pos (mul_ne_zero hη.ne' hc0.ne')
          (ENNReal.mul_ne_top hη_ne_top hc_ne_top)
      refine ⟨ε, ν, hε_pos, ?_⟩
      rw [isSmallSetDoeblinMinorized_iff]
      refine ⟨hε_pos.le, hν_prob, fun x hx B hB ↦ ?_⟩
      rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top hη_ne_top hc_ne_top),
        smul_apply, smul_eq_mul, ← mul_assoc, mul_assoc η c c⁻¹,
        ENNReal.mul_inv_cancel hnz hc_ne_top, mul_one]
      exact hle x hx hB
    · rw [Set.not_nonempty_iff_eq_empty] at hA
      subst hA
      by_cases hX : Nonempty X
      · obtain ⟨x₀⟩ := hX
        refine ⟨1, Measure.dirac x₀, zero_lt_one, ?_⟩
        rw [isSmallSetDoeblinMinorized_iff]
        exact ⟨zero_le_one, inferInstance, fun x hx ↦ hx.elim⟩
      · rw [not_nonempty_iff] at hX
        have huniv_empty : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty Set.univ
        rw [huniv_empty, measure_empty] at hnz
        exact (hnz rfl).elim
  · rintro ⟨hm, ε, ν, hε, hmin⟩
    have hprob : IsProbabilityMeasure ν := hmin.isProbabilityMeasure
    refine ⟨hm, ENNReal.ofReal ε, ν, ENNReal.ofReal_pos.mpr hε, by simp, inferInstance, ?_⟩
    exact fun x hx B hB ↦ hmin.le_apply hx hB

private lemma indepSet_before_at [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [mV : MeasurableSpace V] {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    (μ : Measure V) [IsProbabilityMeasure μ] (k : ℕ) (y b : Y) (S : Set V)
    (hS : MeasurableSet S) :
    IndepSet
      ({v : ℤ → V | srsStepN g v 0 k y = b} ∩
        ⋂ t : Fin k, {v : ℤ → V | srsStepN g v 0 t.1 y ≠ b})
      {v : ℤ → V | v (k : ℤ) ∈ S} (twoSidedIID μ) := by
  have hi := ((isTwoSidedIID_iff _ _ _).mp (isTwoSidedIID_eval μ)).1
  let mBefore : MeasurableSpace (ℤ → V) :=
    ⨆ j ∈ ({m : ℤ | m < k} : Set ℤ), MeasurableSpace.comap (fun v : ℤ → V ↦ v j) mV
  let mAt : MeasurableSpace (ℤ → V) :=
    ⨆ j ∈ ({(k : ℤ)} : Set ℤ), MeasurableSpace.comap (fun v : ℤ → V ↦ v j) mV
  have hind : @Indep (ℤ → V) mBefore mAt MeasurableSpace.pi (twoSidedIID μ) := by
    refine indep_iSup_of_disjoint (fun j ↦ (measurable_pi_apply j).comap_le) hi ?_
    rw [Set.disjoint_singleton_right]
    simp
  have hk_meas : @Measurable (ℤ → V) Y mBefore _ (fun v ↦ srsStepN g v 0 k y) := by
    refine (measurable_srsStepN_le hg 0 k y).mono ?_ le_rfl
    refine iSup_le fun j ↦ iSup_le fun hj ↦ ?_
    simp only [Set.mem_ofPred_eq, zero_add] at hj
    exact le_iSup₂_of_le j hj le_rfl
  have ht_meas : ∀ t : Fin k, @Measurable (ℤ → V) Y mBefore _ (fun v ↦ srsStepN g v 0 t.1 y) := by
    intro t
    refine (measurable_srsStepN_le hg 0 t.1 y).mono ?_ le_rfl
    refine iSup_le fun j ↦ iSup_le fun hj ↦ ?_
    simp only [Set.mem_ofPred_eq] at hj
    have htZ : (t.1 : ℤ) < k := by exact_mod_cast t.2
    exact le_iSup₂_of_le j (lt_of_lt_of_le hj (by omega)) le_rfl
  have h1 : @MeasurableSet (ℤ → V) mBefore
      ({v : ℤ → V | srsStepN g v 0 k y = b} ∩
        ⋂ t : Fin k, {v : ℤ → V | srsStepN g v 0 t.1 y ≠ b}) :=
    ((measurableSet_singleton b).preimage hk_meas).inter
      (MeasurableSet.iInter (m := mBefore) fun t ↦
        ((measurableSet_singleton b).preimage (ht_meas t)).compl)
  have h2 : @MeasurableSet (ℤ → V) mAt {v : ℤ → V | v (k : ℤ) ∈ S} := by
    have hvk : @Measurable (ℤ → V) V mAt _ (fun v ↦ v (k : ℤ)) :=
      (Measurable.of_comap_le le_rfl).mono (le_iSup₂_of_le (k : ℤ) rfl le_rfl) le_rfl
    exact hS.preimage hvk
  exact @Indep.indepSet_of_measurableSet (ℤ → V) mBefore mAt MeasurableSpace.pi (twoSidedIID μ)
    hind _ _ h1 h2

/-- Under $q$-control (`q > 0`) and a.s. finite hitting times of at least one endpoint, the entire
state space `X` is `m`-small (`IsDoeblinMinorized (srsKernel f hf μ ^ m) ε ν`) for some `m > 0`,
`ε > 0`, and probability measure `ν` (`subsec:lienrenove`). -/
theorem isDoeblinMinorized_srsKernel_pow_of_isControlledBy [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace V]
    {f : X → V → X} (hf : Measurable (Function.uncurry f))
    {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    (μ : Measure V) [IsProbabilityMeasure μ] {q : ℕ}
    {a : Fin q → X} {b : Fin q → Y} {y : Y}
    (hctrl : IsControlledBy f g a b y)
    (hrec : ∃ i : Fin q, twoSidedIID μ {v | srsHittingSteps g v (b i) 0 y < ⊤} = 1) :
    ∃ (m : ℕ) (ε : ℝ) (ν : Measure X),
      0 < m ∧ 0 < ε ∧ IsDoeblinMinorized (srsKernel f hf μ ^ m) ε ν := by
  obtain ⟨i, hi⟩ := hrec
  let E : ℕ → Set (ℤ → V) := fun k ↦ {v | srsHittingSteps g v (b i) 0 y = (k : ℕ∞)}
  have hUnion : (⋃ k : ℕ, E k) = {v | srsHittingSteps g v (b i) 0 y < ⊤} := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
    constructor
    · rintro ⟨k, hk⟩; exact hk ▸ ENat.natCast_lt_top k
    · intro hlt
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne
      exact ⟨k, hk.symm⟩
  have hpos_ex : ∃ k : ℕ, 0 < twoSidedIID μ (E k) := by
    by_contra hnone
    push Not at hnone
    have h0 : ∀ k : ℕ, twoSidedIID μ (E k) = 0 := fun k ↦ le_antisymm (hnone k) bot_le
    have hsum : twoSidedIID μ (⋃ k : ℕ, E k) = 0 := measure_iUnion_null h0
    rw [hUnion, hi] at hsum
    exact one_ne_zero hsum
  obtain ⟨k, hk⟩ := hpos_ex
  let ε : ℝ := (twoSidedIID μ).real (E k)
  have hk_ne_top : twoSidedIID μ (E k) ≠ ⊤ := measure_ne_top _ _
  have hε_pos : 0 < ε := ENNReal.toReal_pos hk.ne' hk_ne_top
  refine ⟨k + 1, ε, srsKernel f hf μ (a i), Nat.succ_pos k, hε_pos, ?_⟩
  rw [isDoeblinMinorized_iff]
  refine ⟨hε_pos.le, ?_, ?_⟩
  · rw [srsKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff
      (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance
  · intro x B hB
    have hfa : Measurable (f (a i)) := hf.comp (measurable_const.prodMk measurable_id)
    rw [srsKernel_pow_apply f hf μ 0 (k + 1) x,
      Measure.map_apply (measurable_srsStepN hf 0 (k + 1) x) hB,
      srsKernel_apply, Measure.map_apply hfa hB]
    have hE_eq : E k = {v : ℤ → V | srsStepN g v 0 k y = b i} ∩
        ⋂ t : Fin k, {v : ℤ → V | srsStepN g v 0 t.1 y ≠ b i} := by
      ext v
      simp only [E, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, ne_eq]
      constructor
      · intro hv
        have hle : srsHittingSteps g v (b i) 0 y ≤ (k : ℕ∞) := hv ▸ le_rfl
        obtain ⟨m, hm_le, hm_hit⟩ := srsHittingSteps_le_iff.mp hle
        have hm_eq : m = k := by
          refine le_antisymm hm_le (le_of_not_gt fun hlt ↦ ?_)
          have hle' : srsHittingSteps g v (b i) 0 y ≤ (m : ℕ∞) :=
            srsHittingSteps_le_iff.mpr ⟨m, le_rfl, hm_hit⟩
          rw [hv] at hle'
          have hm_le' : k ≤ m := by exact_mod_cast hle'
          omega
        refine ⟨hm_eq ▸ hm_hit, fun t ht ↦ ?_⟩
        have hle' : srsHittingSteps g v (b i) 0 y ≤ (t.1 : ℕ∞) :=
          srsHittingSteps_le_iff.mpr ⟨t.1, le_rfl, ht⟩
        rw [hv] at hle'
        have hk_le : k ≤ t.1 := by exact_mod_cast hle'
        exact absurd hk_le (not_le_of_gt t.2)
      · rintro ⟨hk_hit, ht_ne⟩
        refine le_antisymm (srsHittingSteps_le_iff.mpr ⟨k, le_rfl, hk_hit⟩) ?_
        rw [srsHittingSteps_def]
        refine le_iInf₂ fun m hm ↦ ?_
        have hmk : k ≤ m := le_of_not_gt fun hlt ↦ ht_ne ⟨m, hlt⟩ hm
        exact_mod_cast hmk
    have hsub : E k ∩ {v : ℤ → V | f (a i) (v k) ∈ B} ⊆
        {v : ℤ → V | srsStepN f v 0 (k + 1) x ∈ B} := by
      intro v ⟨hvE, hvB⟩
      rw [hE_eq] at hvE
      have hx_eq : srsStepN f v 0 k x = a i :=
        (isControlledByAt_iff f g v a b y).mp ((isControlledBy_iff f g a b y).mp hctrl v)
          i 0 k hvE.1 x
      simp only [Set.mem_ofPred_eq, srsStepN_succ, zero_add] at hvB ⊢
      rwa [hx_eq]
    have hind_sets : IndepSet (E k) {v : ℤ → V | f (a i) (v k) ∈ B} (twoSidedIID μ) := by
      have hpre : {v : ℤ → V | f (a i) (v k) ∈ B} =
          {v : ℤ → V | v (k : ℤ) ∈ (f (a i)) ⁻¹' B} := rfl
      rw [hE_eq, hpre]
      exact indepSet_before_at hg μ k y (b i) ((f (a i)) ⁻¹' B) (hB.preimage hfa)
    have hinter := hind_sets.measure_inter_eq_mul
    have hm_eval : (twoSidedIID μ) {v : ℤ → V | f (a i) (v k) ∈ B} =
        μ ((f (a i)) ⁻¹' B) := by
      have heval : (twoSidedIID μ).map (fun v : ℤ → V ↦ v (k : ℤ)) = μ := by
        rw [twoSidedIID_def]
        exact Measure.infinitePi_map_eval (fun _ ↦ μ) (k : ℤ)
      conv_rhs =>
        rw [← heval, Measure.map_apply (measurable_pi_apply (k : ℤ)) (hB.preimage hfa)]
      rfl
    have heps_eq : ENNReal.ofReal ε = twoSidedIID μ (E k) := by
      dsimp only [ε]
      rw [Measure.real_def, ENNReal.ofReal_toReal hk_ne_top]
    calc
      ENNReal.ofReal ε * μ (f (a i) ⁻¹' B)
        = twoSidedIID μ (E k) * twoSidedIID μ {v : ℤ → V | f (a i) (v k) ∈ B} := by
          rw [heps_eq, hm_eval]
      _ = twoSidedIID μ (E k ∩ {v : ℤ → V | f (a i) (v k) ∈ B}) := hinter.symm
      _ ≤ twoSidedIID μ {v : ℤ → V | srsStepN f v 0 (k + 1) x ∈ B} := measure_mono hsub

end RenovatingAndSmallSets

end Papers.arxiv_2202_09341
