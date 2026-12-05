module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin G. Nogales, "Consistency of the
   Bayes Estimator of a Regression Curve", arXiv:2207.09573, https://arxiv.org/abs/2207.09573.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.DoobConsistency
public import Papers.arxiv_2207_09573.Framework
public import Papers.arxiv_2207_09573.JointExperiment

import PaperLib.Probability.RandomWalk.GamblerRuin.IntegerWalk
import PaperLib.Probability.RandomWalk.ReflectionPrinciple.RunningMax
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn
import Papers.arxiv_2207_09573.Appendix

/-!
# Source Discrepancy 2 (Part I): Pointwise-in-$x_1$ Oscillation Counterexample

Formalization of the random-walk oscillation counterexample for Section 3
(`main.tex`, lines 275–282) of Agustin G. Nogales,
*Consistency of the Bayes Estimator of a Regression Curve* (`arXiv:2207.09573`).

## Main results

* `Papers.arxiv_2207_09573.discrepancy2_counterexample`: on $\Theta = \mathrm{Fin}\,3$ with
  uniform prior and an identifiable 3-point kernel with bounded response, at $x_1 = 2$ and
  $\theta = 0$ ($Q(\{0\}) = 1/3 > 0$), the posterior regression curve oscillates as
  $1 + 1 / (1 + 2^{S_n})$ along a symmetric random walk $S_n$ and fails to converge
  $R_0^{\mathbb{N}}$-a.s.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2207_09573

section Discrepancy2Counterexample

/-- Uniform prior probability measure on `Θ = Fin 3`. -/
noncomputable def ex2Prior : Measure (Fin 3) :=
  uniformOn Set.univ

/-- Unfolding equation for `ex2Prior`. -/
theorem ex2Prior_def : ex2Prior = uniformOn (Set.univ : Set (Fin 3)) := rfl

instance instIsProbabilityMeasureEx2Prior : IsProbabilityMeasure ex2Prior := by
  rw [ex2Prior_def]
  exact isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Every parameter point in `Fin 3` has prior mass `1 / 3`. -/
@[simp]
theorem ex2Prior_singleton (θ : Fin 3) : ex2Prior {θ} = 1 / 3 := by
  rw [ex2Prior_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
  norm_num

/-- Component sampling measure for `θ : Fin 3` in the 3-point model. -/
noncomputable def ex2Measure (θ : Fin 3) : Measure (Fin 3 × ℝ) :=
  match θ with
  | 0 => ENNReal.ofReal (1 / 2) • Measure.dirac (0, 0) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (1, 0)
  | 1 => ENNReal.ofReal (1 / 3) • Measure.dirac (0, 0) +
      ENNReal.ofReal (1 / 6) • Measure.dirac (1, 0) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (2, 1)
  | 2 => ENNReal.ofReal (1 / 6) • Measure.dirac (0, 0) +
      ENNReal.ofReal (1 / 3) • Measure.dirac (1, 0) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (2, 2)

/-- Identifiable 3-state sampling Markov kernel `ex2Kernel : Kernel (Fin 3) (Fin 3 × ℝ)`. -/
noncomputable def ex2Kernel : Kernel (Fin 3) (Fin 3 × ℝ) where
  toFun := ex2Measure
  measurable' := Measurable.of_discrete

/-- Evaluation of `ex2Kernel` at a parameter `θ : Fin 3`. -/
theorem ex2Kernel_apply (θ : Fin 3) : ex2Kernel θ = ex2Measure θ := rfl

instance instIsMarkovKernelEx2Kernel : IsMarkovKernel ex2Kernel := by
  refine ⟨fun θ ↦ ⟨?_⟩⟩
  fin_cases θ
  · simp only [ex2Kernel_apply, ex2Measure, add_apply, smul_apply, measure_univ, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_add (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num)]
    norm_num
  · simp only [ex2Kernel_apply, ex2Measure, add_apply, smul_apply, measure_univ, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_add (p := 1 / 3) (q := 1 / 6) (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (p := 1 / 3 + 1 / 6) (q := 1 / 2) (by norm_num) (by norm_num)]
    norm_num
  · simp only [ex2Kernel_apply, ex2Measure, add_apply, smul_apply, measure_univ, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_add (p := 1 / 6) (q := 1 / 3) (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (p := 1 / 6 + 1 / 3) (q := 1 / 2) (by norm_num) (by norm_num)]
    norm_num

/-- `ex2Kernel` is injective on `Fin 3`. -/
theorem ex2Kernel_injective : Function.Injective ex2Kernel := by
  intro θ₁ θ₂ h
  have h00 := congrArg (fun μ : Measure (Fin 3 × ℝ) ↦ μ {(0, 0)}) h
  fin_cases θ₁ <;> fin_cases θ₂ <;>
    first
    | rfl
    | (simp only [ex2Kernel_apply, ex2Measure, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
        Set.mem_singleton_iff] at h00
       norm_num at h00)

private lemma ex2Kernel_fst_singleton_two (θ : Fin 3) :
    (ex2Kernel θ).map Prod.fst {2} =
      match θ with | 0 => 0 | 1 => ENNReal.ofReal (1 / 2) | 2 => ENNReal.ofReal (1 / 2) := by
  rw [Measure.map_apply measurable_fst (measurableSet_singleton _)]
  have hpre0 : Prod.fst ⁻¹' ({2} : Set (Fin 3)) = {x : Fin 3 × ℝ | x.1 = 2} := rfl
  fin_cases θ <;>
    · simp only [ex2Kernel_apply, ex2Measure, hpre0, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_eq_fun measurable_fst measurable_const),
        Set.indicator_apply, Set.mem_ofPred_eq]
      norm_num

/-- The response coordinate `x.2` is bounded by `2` almost surely under `ex2Kernel θ`. -/
theorem ex2Kernel_snd_ae_bounded (θ : Fin 3) :
    ∀ᵐ x : Fin 3 × ℝ ∂(ex2Kernel θ), |x.2| ≤ 2 := by
  rw [ae_iff]
  have hmeas : MeasurableSet {x : Fin 3 × ℝ | ¬ |x.2| ≤ 2} :=
    (measurableSet_le (measurable_snd.norm) measurable_const).compl
  fin_cases θ <;>
    · simp only [ex2Kernel_apply, ex2Measure, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hmeas, Set.indicator_apply, Set.mem_ofPred_eq]
      norm_num

/-- Conditional expectation `E_θ(X₂ | X₁ = x₁)` for the 3-point model. -/
noncomputable def ex2RegCurve (θ : Fin 3) (x₁ : Fin 3) : ℝ :=
  ∫ x₂ : ℝ, x₂ ∂(condDistrib Prod.snd Prod.fst (ex2Kernel θ) x₁)

private lemma condDistrib_ex2Kernel_two (θ : Fin 3) (hθ : θ = 1 ∨ θ = 2) :
    condDistrib Prod.snd Prod.fst (ex2Kernel θ) 2 =
      Measure.dirac (if θ = 1 then (1 : ℝ) else 2) := by
  let c : ℝ := if θ = 1 then 1 else 2
  let κ : Kernel (Fin 3) ℝ :=
    ⟨fun x₁ ↦ if x₁ = 2 then Measure.dirac c else Measure.dirac 0, Measurable.of_discrete⟩
  have _ : IsMarkovKernel κ := ⟨fun x₁ ↦ by
    dsimp only [κ, Kernel.coe_mk]
    split_ifs <;> infer_instance⟩
  have hcomp : ((ex2Kernel θ).map Prod.fst) ⊗ₘ κ = ex2Kernel θ := by
    refine Measure.ext_prod fun {A₁} {A₂} hA₁ hA₂ ↦ ?_
    rw [Measure.compProd_apply_prod hA₁ hA₂, lintegral_fintype, Fin.sum_univ_three]
    simp_rw [Measure.restrict_apply' hA₁,
      Measure.map_apply measurable_fst ((measurableSet_singleton _).inter hA₁)]
    rcases hθ with rfl | rfl
    · simp only [κ, Kernel.coe_mk, c, ↓reduceIte]
      by_cases ha0 : (0 : Fin 3) ∈ A₁ <;> by_cases ha1 : (1 : Fin 3) ∈ A₁ <;>
        by_cases ha2 : (2 : Fin 3) ∈ A₁ <;> by_cases hb0 : (0 : ℝ) ∈ A₂ <;>
        by_cases hb1 : (1 : ℝ) ∈ A₂ <;>
        simp [ex2Kernel_apply, ex2Measure, ha0, ha1, ha2, hb0, hb1, hA₂]
    · have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [κ, Kernel.coe_mk, c, h21, ↓reduceIte]
      by_cases ha0 : (0 : Fin 3) ∈ A₁ <;> by_cases ha1 : (1 : Fin 3) ∈ A₁ <;>
        by_cases ha2 : (2 : Fin 3) ∈ A₁ <;> by_cases hb0 : (0 : ℝ) ∈ A₂ <;>
        by_cases hb2 : (2 : ℝ) ∈ A₂ <;>
        simp [ex2Kernel_apply, ex2Measure, ha0, ha1, ha2, hb0, hb2, hA₂]
  have hcomp' : (ex2Kernel θ).map (fun x : Fin 3 × ℝ ↦ (x.1, x.2)) =
      ((ex2Kernel θ).map Prod.fst) ⊗ₘ κ := by
    have hid : (fun x : Fin 3 × ℝ ↦ (x.1, x.2)) = id := by ext x <;> rfl
    rw [hid, Measure.map_id, hcomp]
  have hae := condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable
    measurable_snd.aemeasurable hcomp'
  by_contra hne
  have h2pos : ((ex2Kernel θ).map Prod.fst) {2} ≠ 0 := by
    rcases hθ with rfl | rfl <;> simp [ex2Kernel_fst_singleton_two]
  exact h2pos (measure_mono_null
    (fun x hx ↦ by simp only [Set.mem_singleton_iff] at hx; subst hx; exact hne)
    (ae_iff.1 hae))

/-- Number of indices `i < n` where `x' i = (0, 0)`. -/
noncomputable def countZeroZero (x' : ℕ → Fin 3 × ℝ) (n : ℕ) : ℕ :=
  #{i ∈ Finset.range n | x' i = (0, 0)}

/-- Number of indices `i < n` where `x' i = (1, 0)`. -/
noncomputable def countOneZero (x' : ℕ → Fin 3 × ℝ) (n : ℕ) : ℕ :=
  #{i ∈ Finset.range n | x' i = (1, 0)}

/-- Signed difference `countZeroZero x' n - countOneZero x' n` forming a simple symmetric random
walk under `Kernel.iidSample ex2Kernel 0`. -/
noncomputable def walkDiff (x' : ℕ → Fin 3 × ℝ) (n : ℕ) : ℤ :=
  (countZeroZero x' n : ℤ) - (countOneZero x' n : ℤ)

/-- Posterior regression curve estimator `∫ θ', E_{θ'}(X₂ | X₁ = x₁) dΠ(θ' | x'_{(n)}, x₁)` in
the 3-point model. -/
noncomputable def ex2PostRegCurve (x' : ℕ → Fin 3 × ℝ) (n : ℕ) (x₁ : Fin 3) : ℝ :=
  let proj : (ℕ → Fin 3 × ℝ) × (Fin 3 × ℝ) × Fin 3 → (Fin n → Fin 3 × ℝ) × Fin 3 :=
    fun z ↦ (fun i : Fin n ↦ z.1 i, z.2.1.1)
  let post := condDistrib (fun z ↦ z.2.2) proj (piInf ex2Prior ex2Kernel)
    (fun i : Fin n ↦ x' i, x₁)
  ∫ θ' : Fin 3, ex2RegCurve θ' x₁ ∂post

private lemma measurable_ex2Singleton (θ : Fin 3) :
    Measurable (fun x : Fin 3 × ℝ ↦ ex2Kernel θ {x}) := by
  have heq : (fun x : Fin 3 × ℝ ↦ ex2Kernel θ {x}) = fun x ↦
      (if x = (0, 0) then ex2Kernel θ {(0, 0)} else 0) +
      (if x = (1, 0) then ex2Kernel θ {(1, 0)} else 0) +
      (if x = (2, 1) then ex2Kernel θ {(2, 1)} else 0) +
      (if x = (2, 2) then ex2Kernel θ {(2, 2)} else 0) := by
    ext x
    fin_cases θ <;> simp [ex2Kernel_apply, ex2Measure] <;>
      by_cases h0 : x = (0, 0) <;> by_cases h1 : x = (1, 0) <;>
      by_cases h2 : x = (2, 1) <;> by_cases h3 : x = (2, 2) <;>
      simp_all
  rw [heq]
  exact (((Measurable.ite (measurableSet_singleton _) measurable_const measurable_const).add
    (Measurable.ite (measurableSet_singleton _) measurable_const measurable_const)).add
    (Measurable.ite (measurableSet_singleton _) measurable_const measurable_const)).add
    (Measurable.ite (measurableSet_singleton _) measurable_const measurable_const)

private noncomputable def ex2JointWeight (n : ℕ) (θ : Fin 3)
    (y : (Fin n → Fin 3 × ℝ) × Fin 3) : ℝ≥0∞ :=
  ex2Prior {θ} * (∏ i : Fin n, ex2Kernel θ {y.1 i}) * ((ex2Kernel θ).map Prod.fst {y.2})

private noncomputable def ex2MarginalWeight (n : ℕ)
    (y : (Fin n → Fin 3 × ℝ) × Fin 3) : ℝ≥0∞ :=
  ∑ θ : Fin 3, ex2JointWeight n θ y

private lemma ex2MarginalWeight_ne_top (n : ℕ) (y : (Fin n → Fin 3 × ℝ) × Fin 3) :
    ex2MarginalWeight n y ≠ ⊤ := by
  refine ne_top_of_le_ne_top (by norm_num : (3 : ℝ≥0∞) ≠ ⊤) ?_
  calc
    ex2MarginalWeight n y ≤ ∑ _ : Fin 3, (1 : ℝ≥0∞) := by
      refine Finset.sum_le_sum fun θ _ ↦ ?_
      simpa only [ex2JointWeight, mul_one] using mul_le_mul'
        (mul_le_mul' (prob_le_one (μ := ex2Prior))
          (Finset.prod_le_one fun _ _ ↦ prob_le_one (μ := ex2Kernel θ)))
        (prob_le_one (μ := (ex2Kernel θ).map Prod.fst))
    _ = 3 := by simp

private noncomputable def ex2PostKernelExplicit (n : ℕ) :
    Kernel ((Fin n → Fin 3 × ℝ) × Fin 3) (Fin 3) where
  toFun y :=
    if ex2MarginalWeight n y = 0 then ex2Prior
    else ∑ θ : Fin 3, (ex2JointWeight n θ y / ex2MarginalWeight n y) • Measure.dirac θ
  measurable' := by
    have hj : ∀ θ, Measurable fun y ↦ ex2JointWeight n θ y := fun θ ↦
      (measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦
        (measurable_ex2Singleton θ).comp ((measurable_pi_apply i).comp measurable_fst))).mul
        ((Measurable.of_discrete (f := fun x₁ : Fin 3 ↦ (ex2Kernel θ).map Prod.fst {x₁})).comp
          measurable_snd)
    have hZ : Measurable fun y ↦ ex2MarginalWeight n y :=
      Finset.measurable_sum Finset.univ fun θ _ ↦ hj θ
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    simp only [apply_ite (fun μ : Measure (Fin 3) ↦ μ s)]
    refine Measurable.ite
      (measurableSet_eq_fun hZ (measurable_const : Measurable fun _ ↦ (0 : ℝ≥0∞)))
      (measurable_const : Measurable fun _ : (Fin n → Fin 3 × ℝ) × Fin 3 ↦ ex2Prior s) ?_
    simp only [Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul]
    exact ((((hj 0).div hZ).mul (measurable_const (a := Measure.dirac (0 : Fin 3) s))).add
      (((hj 1).div hZ).mul (measurable_const (a := Measure.dirac (1 : Fin 3) s)))).add
      (((hj 2).div hZ).mul (measurable_const (a := Measure.dirac (2 : Fin 3) s)))

private def ex2Atoms : Fin 4 → Fin 3 × ℝ :=
  ![((0, 0) : Fin 3 × ℝ), (1, 0), (2, 1), (2, 2)]

private lemma lintegral_finSample_ex2Kernel (n : ℕ) (θ : Fin 3)
    {g : (Fin n → Fin 3 × ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, g w ∂(Kernel.finSample ex2Kernel n θ) =
      ∑ c : Fin n → Fin 4, (∏ i : Fin n, ex2Kernel θ {ex2Atoms (c i)}) *
        g (fun i ↦ ex2Atoms (c i)) := by
  induction n with
  | zero =>
    rw [Kernel.finSample_apply, Fintype.sum_unique]
    have huniq : (Measure.pi fun _ : Fin 0 ↦ ex2Kernel θ) = Measure.dirac default := by
      ext s hs
      rw [Measure.dirac_apply' _ hs]
      by_cases h0 : (default : Fin 0 → Fin 3 × ℝ) ∈ s
      · have hs_eq : s = Set.univ :=
          Set.eq_univ_of_forall fun x ↦ (Subsingleton.elim x default).symm ▸ h0
        rw [hs_eq, measure_univ, Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply]
      · have hs_eq : s = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ h0 ((Subsingleton.elim x default) ▸ hx)
        rw [hs_eq, measure_empty, Set.indicator_empty]
    rw [huniq, lintegral_dirac' _ hg]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    congr 1; exact Subsingleton.elim _ _
  | succ m ih =>
    rw [Kernel.finSample_apply]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Fin 3 × ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ex2Kernel θ) 0
    have heq : ∫⁻ w, g w ∂(Measure.pi fun _ : Fin (m + 1) ↦ ex2Kernel θ) =
        ∫⁻ p : (Fin 3 × ℝ) × (Fin m → Fin 3 × ℝ), g (e.symm p)
          ∂((ex2Kernel θ).prod (Measure.pi fun _ : Fin m ↦ ex2Kernel θ)) := by
      rw [← hmp.symm.map_eq, lintegral_map hg e.symm.measurable]
    rw [heq, lintegral_prod (fun p ↦ g (e.symm p)) (hg.comp e.symm.measurable).aemeasurable]
    have h_inner : ∀ x : Fin 3 × ℝ,
        ∫⁻ w' : Fin m → Fin 3 × ℝ, g (e.symm (x, w'))
          ∂(Measure.pi fun _ : Fin m ↦ ex2Kernel θ) =
        ∑ c : Fin m → Fin 4, (∏ i : Fin m, ex2Kernel θ {ex2Atoms (c i)}) *
          g (e.symm (x, fun i ↦ ex2Atoms (c i))) := fun x ↦ by
      simpa [Kernel.finSample_apply] using
        ih (hg.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
    have h_ex2 : ∀ f : Fin 3 × ℝ → ℝ≥0∞, ∫⁻ x, f x ∂(ex2Kernel θ) =
        ∑ k : Fin 4, ex2Kernel θ {ex2Atoms k} * f (ex2Atoms k) := fun f ↦ by
      have hat : ex2Kernel θ = ex2Kernel θ {(0, 0)} • Measure.dirac (0, 0) +
          (ex2Kernel θ {(1, 0)} • Measure.dirac (1, 0) +
          (ex2Kernel θ {(2, 1)} • Measure.dirac (2, 1) +
          ex2Kernel θ {(2, 2)} • Measure.dirac (2, 2))) := by
        fin_cases θ <;> simp [ex2Kernel_apply, ex2Measure, add_assoc]
      conv_lhs => rw [hat]
      simp [Fin.sum_univ_four, ex2Atoms, add_assoc]
    simp_rw [h_inner, h_ex2]
    let e4 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Fin 4) 0).toEquiv.symm
    rw [← Fintype.sum_equiv e4 (fun p : Fin 4 × (Fin m → Fin 4) ↦
      (∏ i : Fin (m + 1), ex2Kernel θ {ex2Atoms (e4 p i)}) *
        g (fun i ↦ ex2Atoms (e4 p i))) _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have h_ins : (fun i : Fin (m + 1) ↦ ex2Atoms (e4 (k, c) i)) =
        e.symm (ex2Atoms k, fun i : Fin m ↦ ex2Atoms (c i)) := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp [e4, e]
    rw [Fin.prod_univ_succ, h_ins, mul_assoc]
    rfl

private lemma ex2_map_proj_eq (n : ℕ) :
    let proj : (ℕ → Fin 3 × ℝ) × (Fin 3 × ℝ) × Fin 3 → (Fin n → Fin 3 × ℝ) × Fin 3 :=
      fun z ↦ (fun i : Fin n ↦ z.1 i, z.2.1.1)
    let μ := piInf ex2Prior ex2Kernel
    μ.map (fun z ↦ (proj z, z.2.2)) =
      bayesJoint ex2Prior (Kernel.finSample ex2Kernel n ×ₖ ex2Kernel.map Prod.fst) ∧
    μ.map proj = (Kernel.finSample ex2Kernel n ×ₖ ex2Kernel.map Prod.fst) ∘ₘ ex2Prior := by
  intro proj μ
  have hmap_pair : μ.map (fun z ↦ (proj z, z.2.2)) =
      bayesJoint ex2Prior (Kernel.finSample ex2Kernel n ×ₖ ex2Kernel.map Prod.fst) := by
    have hcomp : (fun z : (ℕ → Fin 3 × ℝ) × (Fin 3 × ℝ) × Fin 3 ↦ (proj z, z.2.2)) =
        (fun w : (Fin n → Fin 3 × ℝ) × (Fin 3 × ℝ) × Fin 3 ↦ ((w.1, w.2.1.1), w.2.2)) ∘
        (fun z ↦ (projSamplePrefixInf n z, z.2.1, z.2.2)) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_piInf_prefix_obs_param]
    refine Measure.ext_prod fun {B} {T'} hB hT' ↦ ?_
    rw [Measure.map_apply (by fun_prop) (hB.prod hT')]
    let μ₁ : Measure ((Fin n → Fin 3 × ℝ) × Fin 3) :=
      ((piFin ex2Prior ex2Kernel n).restrict {w | w.2.2 ∈ T'}).map (fun w ↦ (w.1, w.2.1.1))
    let μ₂ : Measure ((Fin n → Fin 3 × ℝ) × Fin 3) :=
      ((bayesJoint ex2Prior (Kernel.finSample ex2Kernel n ×ₖ ex2Kernel.map Prod.fst)).restrict
        {z | z.2 ∈ T'}).map Prod.fst
    have h12 : μ₁ = μ₂ := by
      refine Measure.ext_prod fun {B₁} {B₂} hB₁ hB₂ ↦ ?_
      simp only [μ₁, μ₂]
      rw [Measure.map_apply (by fun_prop) (hB₁.prod hB₂),
        Measure.map_apply measurable_fst (hB₁.prod hB₂),
        Measure.restrict_apply ((hB₁.prod hB₂).preimage (by fun_prop)),
        Measure.restrict_apply ((hB₁.prod hB₂).preimage measurable_fst)]
      have hpre1 : (fun w : (Fin n → Fin 3 × ℝ) × (Fin 3 × ℝ) × Fin 3 ↦ (w.1, w.2.1.1)) ⁻¹'
          (B₁ ×ˢ B₂) ∩ {w | w.2.2 ∈ T'} = B₁ ×ˢ ((Prod.fst ⁻¹' B₂) ×ˢ T') := by
        ext w; simp [Set.mem_prod, and_assoc]
      have hpre2 : Prod.fst ⁻¹' (B₁ ×ˢ B₂) ∩ {z : ((Fin n → Fin 3 × ℝ) × Fin 3) × Fin 3 |
          z.2 ∈ T'} = (B₁ ×ˢ B₂) ×ˢ T' := by
        ext z; simp [Set.mem_prod]
      rw [hpre1, hpre2, piFin_apply_prod _ _ n hB₁ (measurable_fst hB₂) hT',
        bayesJoint_apply_prod _ _ (hB₁.prod hB₂) hT']
      refine setLIntegral_congr_fun hT' fun θ _ ↦ ?_
      rw [Kernel.prod_apply, Measure.prod_prod, Kernel.map_apply' _ measurable_fst _ hB₂, mul_comm]
      rfl
    have h12B := congrArg (fun ν : Measure ((Fin n → Fin 3 × ℝ) × Fin 3) ↦ ν B) h12
    simp only [μ₁, μ₂] at h12B
    rw [Measure.map_apply (by fun_prop) hB, Measure.map_apply measurable_fst hB,
      Measure.restrict_apply (hB.preimage (by fun_prop)),
      Measure.restrict_apply (hB.preimage measurable_fst)] at h12B
    have hpreL : (fun w : (Fin n → Fin 3 × ℝ) × (Fin 3 × ℝ) × Fin 3 ↦
        ((w.1, w.2.1.1), w.2.2)) ⁻¹' (B ×ˢ T') =
        (fun w ↦ (w.1, w.2.1.1)) ⁻¹' B ∩ {w | w.2.2 ∈ T'} := by
      ext w; simp [Set.mem_prod]
    have hpreR : B ×ˢ T' = Prod.fst ⁻¹' B ∩ {z : ((Fin n → Fin 3 × ℝ) × Fin 3) × Fin 3 |
        z.2 ∈ T'} := by
      ext z; simp [Set.mem_prod]
    rw [hpreL, hpreR]; exact h12B
  refine ⟨hmap_pair, ?_⟩
  have hcomp : proj = Prod.fst ∘ (fun z ↦ (proj z, z.2.2)) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (by fun_prop), hmap_pair, map_fst_bayesJoint,
    priorPredictive_def]

private lemma ex2_condDistrib_eq_explicit (n : ℕ) :
    let proj : (ℕ → Fin 3 × ℝ) × (Fin 3 × ℝ) × Fin 3 → (Fin n → Fin 3 × ℝ) × Fin 3 :=
      fun z ↦ (fun i : Fin n ↦ z.1 i, z.2.1.1)
    let μ := piInf ex2Prior ex2Kernel
    condDistrib (fun z ↦ z.2.2) proj μ =ᵐ[μ.map proj] ex2PostKernelExplicit n := by
  classical
  intro proj μ
  have _ : IsMarkovKernel (ex2PostKernelExplicit n) := by
    refine ⟨fun y ↦ ⟨?_⟩⟩
    dsimp only [ex2PostKernelExplicit, Kernel.coe_mk]
    split_ifs with hZ
    · exact measure_univ
    · simp only [Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      have hsum3 : ex2JointWeight n 0 y + ex2JointWeight n 1 y + ex2JointWeight n 2 y =
          ex2MarginalWeight n y := by
        rw [ex2MarginalWeight, Fin.sum_univ_three]
      rw [← ENNReal.add_div, ← ENNReal.add_div, hsum3,
        ENNReal.div_self hZ (ex2MarginalWeight_ne_top n y)]
  refine condDistrib_ae_eq_of_measure_eq_compProd (by fun_prop : Measurable proj).aemeasurable
    (by fun_prop : Measurable fun z : (ℕ → Fin 3 × ℝ) × (Fin 3 × ℝ) × Fin 3 ↦ z.2.2).aemeasurable
    ?_
  refine Measure.ext_prod fun {A} {T} hA hT ↦ ?_
  obtain ⟨hmap_pair, hmap_proj⟩ := ex2_map_proj_eq n
  rw [hmap_pair, bayesJoint_apply_prod _ _ hA hT, Measure.compProd_apply_prod hA hT, hmap_proj]
  have h_prod_sum : ∀ (θ : Fin 3) (f : (Fin n → Fin 3 × ℝ) × Fin 3 → ℝ≥0∞) (hf : Measurable f),
      ∫⁻ y, f y ∂((Kernel.finSample ex2Kernel n ×ₖ ex2Kernel.map Prod.fst) θ) =
        ∑ p : (Fin n → Fin 4) × Fin 3, (∏ i : Fin n, ex2Kernel θ {ex2Atoms (p.1 i)}) *
          ((ex2Kernel θ).map Prod.fst {p.2}) * f (fun i ↦ ex2Atoms (p.1 i), p.2) := by
    intro θ f hf
    rw [Kernel.prod_apply, Kernel.map_apply _ measurable_fst θ, lintegral_prod _ hf.aemeasurable]
    have h_in : ∀ w, ∫⁻ x₁ : Fin 3, f (w, x₁) ∂((ex2Kernel θ).map Prod.fst) =
        ∑ x₁ : Fin 3, (ex2Kernel θ).map Prod.fst {x₁} * f (w, x₁) := fun w ↦ by
      rw [lintegral_fintype]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp_rw [h_in]
    have hg_meas : Measurable fun w : Fin n → Fin 3 × ℝ ↦
        ∑ x₁ : Fin 3, (ex2Kernel θ).map Prod.fst {x₁} * f (w, x₁) := by fun_prop
    rw [lintegral_finSample_ex2Kernel n θ hg_meas, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x₁ _ ↦ by ring
  have h_lhs : ∫⁻ θ in T, (Kernel.finSample ex2Kernel n ×ₖ ex2Kernel.map Prod.fst) θ A ∂ex2Prior =
      ∑ θ : Fin 3, ∑ p : (Fin n → Fin 4) × Fin 3,
        (if θ ∈ T ∧ (fun i ↦ ex2Atoms (p.1 i), p.2) ∈ A then
          ex2JointWeight n θ (fun i ↦ ex2Atoms (p.1 i), p.2) else 0) := by
    rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    by_cases hθ : θ ∈ T
    · rw [Measure.restrict_apply' hT, Set.singleton_inter_of_mem hθ, ← lintegral_indicator_one hA,
        h_prod_sum θ (A.indicator 1) (measurable_const.indicator hA), Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : (fun i ↦ ex2Atoms (p.1 i), p.2) ∈ A
      · simp only [hθ, hp, and_self, ↓reduceIte, ex2JointWeight, ex2Prior_singleton,
          Set.indicator_of_mem hp, Pi.one_apply, mul_one]
        ring
      · simp [hθ, hp]
    · rw [Measure.restrict_apply' hT, Set.singleton_inter_of_notMem hθ]
      simp [hθ]
  have h_rhs_meas : Measurable (A.indicator fun y ↦ ex2PostKernelExplicit n y T) :=
    ((ex2PostKernelExplicit n).measurable_coe hT).indicator hA
  have h_rhs :
      ∫⁻ y in A, ex2PostKernelExplicit n y T ∂((Kernel.finSample ex2Kernel n ×ₖ
        ex2Kernel.map Prod.fst) ∘ₘ ex2Prior) =
      ∑ p : (Fin n → Fin 4) × Fin 3, ∑ θ : Fin 3,
        (if θ ∈ T ∧ (fun i ↦ ex2Atoms (p.1 i), p.2) ∈ A then
          ex2JointWeight n θ (fun i ↦ ex2Atoms (p.1 i), p.2) else 0) := by
    rw [← lintegral_indicator hA,
      Measure.lintegral_bind (Kernel.aemeasurable _) h_rhs_meas.aemeasurable]
    simp_rw [h_prod_sum _ _ h_rhs_meas]
    rw [lintegral_fintype]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    let y : (Fin n → Fin 3 × ℝ) × Fin 3 := (fun i ↦ ex2Atoms (p.1 i), p.2)
    have hsum_eq : ∑ θ : Fin 3, ((∏ i : Fin n, ex2Kernel θ {y.1 i}) *
        (ex2Kernel θ).map Prod.fst {y.2} * A.indicator (fun z ↦ ex2PostKernelExplicit n z T) y) *
        ex2Prior {θ} =
        ex2MarginalWeight n y * A.indicator (fun z ↦ ex2PostKernelExplicit n z T) y := by
      simp_rw [mul_comm _ (ex2Prior _), ← mul_assoc]
      rw [← Finset.sum_mul]
      rfl
    rw [hsum_eq]
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy]
      dsimp only [ex2PostKernelExplicit, Kernel.coe_mk]
      split_ifs with hZ
      · have hzero : ∀ θ : Fin 3, ex2JointWeight n θ y = 0 := fun θ ↦
          nonpos_iff_eq_zero.mp ((Finset.single_le_sum (fun _ _ ↦ zero_le)
            (Finset.mem_univ θ)).trans_eq hZ)
        simp [y, hZ, hzero]
      · simp only [Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul, mul_add]
        by_cases h0 : (0 : Fin 3) ∈ T <;> by_cases h1 : (1 : Fin 3) ∈ T <;>
          by_cases h2 : (2 : Fin 3) ∈ T <;>
          simp [y, hy, h0, h1, h2, ENNReal.mul_div_cancel hZ (ex2MarginalWeight_ne_top n y),
            add_assoc]
    · simp [y, hy]
  rw [h_lhs, h_rhs, Finset.sum_comm]

private lemma card_filter_fin_eq_range (p : Fin 3 × ℝ → Bool) (x' : ℕ → Fin 3 × ℝ) (n : ℕ) :
    #{i : Fin n | p (x' i) = true} = #{i ∈ Finset.range n | p (x' i) = true} := by
  refine Finset.card_bij (fun i _ ↦ i.1)
    (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_range.2 i.isLt, (Finset.mem_filter.1 hi).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
  obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
  exact ⟨⟨k, Finset.mem_range.1 hk1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk2⟩, rfl⟩

private lemma ex2_finSample_prod_atoms {x' : ℕ → Fin 3 × ℝ}
    (hx' : ∀ i : ℕ, x' i = (0, 0) ∨ x' i = (1, 0)) (n : ℕ) (θ : Fin 3) :
    (∏ i : Fin n, ex2Kernel θ {x' i}) =
      (ex2Kernel θ {(0, 0)}) ^ countZeroZero x' n *
        (ex2Kernel θ {(1, 0)}) ^ countOneZero x' n := by
  let s0 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ x' i = (0, 0))
  let s1 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ x' i = (1, 0))
  have hdisj : Disjoint s0 s1 := Finset.disjoint_filter.2 fun i _ h0 h1 ↦ by
    rw [h0] at h1; exact absurd h1 (by decide)
  have hunion : s0 ∪ s1 = Finset.univ := by
    ext i
    dsimp only [s0, s1]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hx' i
  rw [← hunion, Finset.prod_union hdisj]
  have hp0 : ∏ i ∈ s0, ex2Kernel θ {x' i} = (ex2Kernel θ {(0, 0)}) ^ s0.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
  have hp1 : ∏ i ∈ s1, ex2Kernel θ {x' i} = (ex2Kernel θ {(1, 0)}) ^ s1.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
  have hc0 : s0.card = countZeroZero x' n := by
    simpa [s0, countZeroZero] using card_filter_fin_eq_range (fun x ↦ decide (x = (0, 0))) x' n
  have hc1 : s1.card = countOneZero x' n := by
    simpa [s1, countOneZero] using card_filter_fin_eq_range (fun x ↦ decide (x = (1, 0))) x' n
  rw [hp0, hp1, hc0, hc1]

private lemma ex2PostRegCurve_eq_formula {x' : ℕ → Fin 3 × ℝ}
    (hx' : ∀ i : ℕ, x' i = (0, 0) ∨ x' i = (1, 0)) (n : ℕ) :
    ex2PostRegCurve x' n 2 = 1 + 1 / (1 + (2 : ℝ) ^ walkDiff x' n) := by
  let proj : (ℕ → Fin 3 × ℝ) × (Fin 3 × ℝ) × Fin 3 → (Fin n → Fin 3 × ℝ) × Fin 3 :=
    fun z ↦ (fun i : Fin n ↦ z.1 i, z.2.1.1)
  let μ := piInf ex2Prior ex2Kernel
  let y : (Fin n → Fin 3 × ℝ) × Fin 3 := (fun i : Fin n ↦ x' i, 2)
  have hw0 : ex2JointWeight n 0 y = 0 := by
    simp [ex2JointWeight, y, ex2Kernel_fst_singleton_two 0]
  have hw1 : ex2JointWeight n 1 y =
      (1 / 3 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ countZeroZero x' n *
        (1 / 6 : ℝ≥0∞) ^ countOneZero x' n * (1 / 2 : ℝ≥0∞) := by
    unfold ex2JointWeight
    rw [ex2Prior_singleton 1, ex2Kernel_fst_singleton_two 1, ex2_finSample_prod_atoms hx' n 1]
    simp [ex2Kernel_apply, ex2Measure, mul_assoc]
  have hw2 : ex2JointWeight n 2 y =
      (1 / 3 : ℝ≥0∞) * (1 / 6 : ℝ≥0∞) ^ countZeroZero x' n *
        (1 / 3 : ℝ≥0∞) ^ countOneZero x' n * (1 / 2 : ℝ≥0∞) := by
    unfold ex2JointWeight
    rw [ex2Prior_singleton 2, ex2Kernel_fst_singleton_two 2, ex2_finSample_prod_atoms hx' n 2]
    simp [ex2Kernel_apply, ex2Measure, mul_assoc]
  have hZ : ex2MarginalWeight n y = ex2JointWeight n 1 y + ex2JointWeight n 2 y := by
    rw [ex2MarginalWeight, Fin.sum_univ_three, hw0, zero_add]
  have hZ_pos : 0 < ex2MarginalWeight n y := by
    rw [hZ]
    refine lt_of_lt_of_le ?_ le_self_add
    rw [hw1]
    refine ENNReal.mul_pos ((ENNReal.mul_pos ((ENNReal.mul_pos ?_ ?_).ne') ?_).ne') ?_
    · norm_num
    · exact pow_ne_zero _ (by norm_num)
    · exact pow_ne_zero _ (by norm_num)
    · norm_num
  have h_marg_pos : (μ.map proj) {y} ≠ 0 := by
    rw [(ex2_map_proj_eq n).2,
      Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _), lintegral_fintype]
    have h_eq : (∑ θ : Fin 3, ex2Prior {θ} *
        (Kernel.finSample ex2Kernel n ×ₖ ex2Kernel.map Prod.fst) θ {y}) =
        ex2MarginalWeight n y := by
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      have hy_prod : ({y} : Set ((Fin n → Fin 3 × ℝ) × Fin 3)) = {y.1} ×ˢ {y.2} := by
        ext p; simp [Prod.ext_iff]
      rw [hy_prod, Kernel.prod_apply, Measure.prod_prod, Kernel.finSample_apply,
        Measure.pi_singleton, Kernel.map_apply _ measurable_fst θ, ← mul_assoc]
      rfl
    simp_rw [mul_comm _ (ex2Prior _)]
    rw [h_eq]; exact hZ_pos.ne'
  have hpost_eq : condDistrib (fun z ↦ z.2.2) proj μ y = ex2PostKernelExplicit n y := by
    by_contra hne
    exact h_marg_pos (measure_mono_null
      (fun z hz ↦ by simp only [Set.mem_singleton_iff] at hz; subst hz; exact hne)
      (ae_iff.1 (ex2_condDistrib_eq_explicit n)))
  change ∫ θ' : Fin 3, ex2RegCurve θ' 2 ∂(condDistrib (fun z ↦ z.2.2) proj μ y) = _
  rw [hpost_eq]
  dsimp only [ex2PostKernelExplicit, Kernel.coe_mk]
  have hw0_zero :
      (ex2JointWeight n 0 y / ex2MarginalWeight n y) • Measure.dirac (0 : Fin 3) = 0 := by
    simp [hw0]
  have hint1 : Integrable (fun θ' : Fin 3 ↦ ex2RegCurve θ' 2)
      ((ex2JointWeight n 1 y / ex2MarginalWeight n y) • Measure.dirac 1) :=
    MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top)
      (ENNReal.div_ne_top (ne_top_of_le_ne_top (ex2MarginalWeight_ne_top n y)
        (Finset.single_le_sum (f := fun θ' : Fin 3 ↦ ex2JointWeight n θ' y) (fun _ _ ↦ zero_le)
          (Finset.mem_univ (1 : Fin 3)))) hZ_pos.ne')
  have hint2 : Integrable (fun θ' : Fin 3 ↦ ex2RegCurve θ' 2)
      ((ex2JointWeight n 2 y / ex2MarginalWeight n y) • Measure.dirac 2) :=
    MeasureTheory.Integrable.smul_measure (integrable_dirac eNorm_lt_top)
      (ENNReal.div_ne_top (ne_top_of_le_ne_top (ex2MarginalWeight_ne_top n y)
        (Finset.single_le_sum (f := fun θ' : Fin 3 ↦ ex2JointWeight n θ' y) (fun _ _ ↦ zero_le)
          (Finset.mem_univ (2 : Fin 3)))) hZ_pos.ne')
  rw [ite_eq_right hZ_pos.ne', Fin.sum_univ_three, hw0_zero, zero_add,
    integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
  have hrc1 : ex2RegCurve 1 2 = 1 := by
    rw [ex2RegCurve, condDistrib_ex2Kernel_two 1 (Or.inl rfl), ite_eq_left rfl, integral_dirac]
  have hrc2 : ex2RegCurve 2 2 = 2 := by
    rw [ex2RegCurve, condDistrib_ex2Kernel_two 2 (Or.inr rfl), ite_eq_right (by decide),
      integral_dirac]
  rw [hrc1, hrc2, mul_one]
  set a : ℕ := countZeroZero x' n
  set b : ℕ := countOneZero x' n
  have hw1_real : (ex2JointWeight n 1 y).toReal =
      (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ a * (1 / 6 : ℝ) ^ b * (1 / 2 : ℝ) := by
    rw [hw1]; simp [ENNReal.toReal_mul, ENNReal.toReal_pow]
  have hw2_real : (ex2JointWeight n 2 y).toReal =
      (1 / 3 : ℝ) * (1 / 6 : ℝ) ^ a * (1 / 3 : ℝ) ^ b * (1 / 2 : ℝ) := by
    rw [hw2]; simp [ENNReal.toReal_mul, ENNReal.toReal_pow]
  have hZ_real : (ex2MarginalWeight n y).toReal =
      (ex2JointWeight n 1 y).toReal + (ex2JointWeight n 2 y).toReal := by
    rw [hZ, ENNReal.toReal_add
      (by rw [hw1]; exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.pow_ne_top (by norm_num))) (ENNReal.pow_ne_top (by norm_num))) (by norm_num))
      (by rw [hw2]; exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.pow_ne_top (by norm_num))) (ENNReal.pow_ne_top (by norm_num))) (by norm_num))]
  rw [ENNReal.toReal_div, ENNReal.toReal_div, hZ_real, hw1_real, hw2_real]
  have h2pow : (2 : ℝ) ^ walkDiff x' n = (2 : ℝ) ^ (a : ℤ) / (2 : ℝ) ^ (b : ℤ) := by
    rw [walkDiff, sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, div_eq_mul_inv]
  rw [h2pow]
  simp only [zpow_natCast]
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have h3a_pos : (0 : ℝ) < (3 : ℝ) ^ a := by positivity
  have h3b_pos : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
  have h6a : (1 / 6 : ℝ) ^ a = (1 / 3 : ℝ) ^ a * ((2 : ℝ) ^ a)⁻¹ := by
    rw [one_div_pow, one_div_pow, show (6 : ℝ) = 3 * 2 by norm_num, mul_pow, one_div, one_div,
      mul_inv]
  have h6b : (1 / 6 : ℝ) ^ b = (1 / 3 : ℝ) ^ b * ((2 : ℝ) ^ b)⁻¹ := by
    rw [one_div_pow, one_div_pow, show (6 : ℝ) = 3 * 2 by norm_num, mul_pow, one_div, one_div,
      mul_inv]
  rw [h6a, h6b]
  field_simp
  ring

private lemma ae_ex2Kernel_zero_atoms :
    ∀ᵐ x' ∂(Kernel.iidSample ex2Kernel 0), ∀ i : ℕ, x' i = (0, 0) ∨ x' i = (1, 0) := by
  rw [ae_all_iff]; intro i; rw [ae_iff, Kernel.iidSample_apply]
  have hmeas : MeasurableSet {x : Fin 3 × ℝ | ¬ (x = (0, 0) ∨ x = (1, 0))} :=
    ((measurableSet_singleton _).union (measurableSet_singleton _)).compl
  change (Measure.infinitePi (fun _ : ℕ ↦ ex2Kernel 0))
    ((fun x' : ℕ → Fin 3 × ℝ ↦ x' i) ⁻¹' {x | ¬ (x = (0, 0) ∨ x = (1, 0))}) = 0
  rw [← Measure.map_apply (measurable_pi_apply i) hmeas, Measure.infinitePi_map_eval]
  simp [ex2Kernel_apply, ex2Measure]

private lemma ae_walkDiff_frequently_pos_and_neg :
    ∀ᵐ x' ∂(Kernel.iidSample ex2Kernel 0),
      (∃ᶠ n in atTop, (1 : ℤ) ≤ walkDiff x' n) ∧
      (∃ᶠ n in atTop, walkDiff x' n ≤ -1) := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let stepBool : Fin 3 × ℝ → Bool := fun x ↦ decide (x = (0, 0))
  have hstep_meas : Measurable stepBool := by
    have heq : stepBool = fun x ↦ if x = (0, 0) then true else false := by
      ext x; simp [stepBool]
    rw [heq]
    exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  have hmap_step : (ex2Kernel 0).map stepBool = bernoulliMeasure true false pHalf := by
    refine Measure.ext_iff_singleton.2 fun b ↦ ?_
    rw [Measure.map_apply hstep_meas (measurableSet_singleton b)]
    cases b
    · rw [show stepBool ⁻¹' {false} = {(0, 0)}ᶜ by ext x; simp [stepBool],
        bernoulliMeasure_apply_of_notMem_of_mem pHalf (measurableSet_singleton false)
          (by decide) rfl, ← ENNReal.ofReal_coe_nnreal,
        unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
      simp only [ex2Kernel_apply, ex2Measure, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _).compl, Set.indicator_apply,
        Set.mem_compl_iff, Set.mem_singleton_iff, Prod.mk.injEq, Fin.isValue,
        ↓reduceIte, not_true_eq_false, mul_zero, zero_add, pHalf]
      norm_num
    · rw [show stepBool ⁻¹' {true} = {(0, 0)} by ext x; simp [stepBool],
        bernoulliMeasure_apply_of_mem_of_notMem pHalf (measurableSet_singleton true)
          rfl (by decide), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
      simp [ex2Kernel_apply, ex2Measure, pHalf]
  let ξ : (ℕ → Fin 3 × ℝ) → (ℕ → Bool) := fun x' i ↦ stepBool (x' i)
  have hξ_meas : Measurable ξ := measurable_pi_iff.2 fun i ↦ hstep_meas.comp (measurable_pi_apply i)
  have hmap_ξ : (Kernel.iidSample ex2Kernel 0).map ξ =
      Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false pHalf) := by
    rw [Kernel.iidSample_apply]
    change (Measure.infinitePi (fun _ : ℕ ↦ ex2Kernel 0)).map (fun x' i ↦ stepBool (x' i)) = _
    rw [Measure.infinitePi_map_pi _ fun _ ↦ hstep_meas]
    simp_rw [hmap_step]
  have h_walk_eq : ∀ {x' : ℕ → Fin 3 × ℝ}, (∀ i : ℕ, x' i = (0, 0) ∨ x' i = (1, 0)) →
      ∀ n : ℕ, walkDiff x' n = ∑ i ∈ Finset.range n, TauCeti.Probability.binaryStep (ξ x' i) := by
    intro x' hx' n
    induction n with
    | zero => simp [walkDiff, countZeroZero, countOneZero]
    | succ m ih =>
      have h0 : countZeroZero x' (m + 1) =
          countZeroZero x' m + if x' m = (0, 0) then 1 else 0 := by
        unfold countZeroZero; rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs <;> simp [Finset.card_insert_of_notMem]
      have h1 : countOneZero x' (m + 1) =
          countOneZero x' m + if x' m = (1, 0) then 1 else 0 := by
        unfold countOneZero; rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs <;> simp [Finset.card_insert_of_notMem]
      rw [walkDiff, h0, h1, Finset.sum_range_succ, ← ih, walkDiff]
      rcases hx' m with hm | hm
      · simp [hm, ξ, stepBool]; omega
      · have hne : (1, 0) ≠ ((0, 0) : Fin 3 × ℝ) := by decide
        simp [hm, hne, ξ, stepBool]; omega
  have h_hit_neg : ∀ m : ℕ,
      ∀ᵐ η ∂(Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false pHalf),
        ∃ k : ℕ, ∑ j ∈ Finset.range k, TauCeti.Probability.binaryStep (η (m + j)) =
          -(m + 1 : ℤ) := fun m ↦ by
    have hshift_mp : MeasurePreserving (fun (η : ℕ → Bool) j ↦ η (m + j))
        (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false pHalf)
        (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false pHalf) :=
      ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj (add_right_injective m)⟩
    have hhit := TauCeti.Probability.integerWalk_hittingAfter_singleton_ne_top_real
      (p := pHalf) (by norm_num) (by norm_num) (a := -(m + 1 : ℤ)) (x := 0) (by omega)
    have hmin : min (1 : ℝ) (((1 - (pHalf : ℝ)) / pHalf) ^ (0 - -(m + 1 : ℤ))) = 1 := by
      simp [pHalf]; norm_num
    rw [hmin, measureReal_def, ENNReal.toReal_eq_one_iff] at hhit
    have hcompl : {a : ℕ → ℤ | ¬ hittingAfter (fun k ω ↦ ω k) {-(m + 1 : ℤ)} 0 a ≠ ⊤} =
        {ω : ℕ → ℤ | hittingAfter (fun k ω ↦ ω k) {-(m + 1 : ℤ)} 0 ω ≠ ⊤}ᶜ := rfl
    have h_ae_walk : ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (Measure.dirac 0)
        (TauCeti.Probability.integerWalk pHalf),
        hittingAfter (fun k ω ↦ ω k) {-(m + 1 : ℤ)} 0 ω ≠ ⊤ :=
      ae_iff.2 (by
        rw [hcompl]
        exact (prob_compl_eq_zero_iff (TauCeti.Probability.measurableSet_hittingAfter_coord_ne_top
          MeasurableSet.of_discrete 0)).2 hhit)
    have hlaw := TauCeti.Probability.hasLaw_partialSums_binaryStep pHalf 0
    have hps_meas : Measurable (fun (η : ℕ → Bool) (k : ℕ) ↦
        0 + ∑ j ∈ Finset.range k, TauCeti.Probability.binaryStep (η j)) :=
      measurable_pi_iff.2 fun k ↦ measurable_const.add
        (Finset.measurable_sum _ fun j _ ↦ Measurable.of_discrete.comp (measurable_pi_apply j))
    have hlaw_qmp : QuasiMeasurePreserving
        (fun (η : ℕ → Bool) (k : ℕ) ↦
          0 + ∑ j ∈ Finset.range k, TauCeti.Probability.binaryStep (η j))
        (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false pHalf)
        (TauCeti.Probability.markovChainLaw (Measure.dirac 0)
          (TauCeti.Probability.integerWalk pHalf)) :=
      ⟨hps_meas.aemeasurable, by rw [hlaw.map_eq]⟩
    have h_ae_η := hlaw_qmp.tendsto_ae.eventually h_ae_walk
    filter_upwards [hshift_mp.quasiMeasurePreserving.tendsto_ae.eventually h_ae_η] with η hη
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hη
    have hmem := hittingAfter_mem_set_of_ne_top
      (u := fun k (ω : ℕ → ℤ) ↦ ω k) (s := {-(m + 1 : ℤ)}) (n := 0) hη
    rw [← hk, Set.mem_singleton_iff, zero_add] at hmem
    exact ⟨k, hmem⟩
  have h_hit_pos : ∀ m : ℕ,
      ∀ᵐ η ∂(Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false pHalf),
        ∃ k : ℕ, ∑ j ∈ Finset.range k, TauCeti.Probability.binaryStep (η (m + j)) =
          (m + 1 : ℤ) := fun m ↦ by
    have hbern_not : (bernoulliMeasure true false pHalf).map Bool.not =
        bernoulliMeasure true false pHalf := by
      refine Measure.ext_iff_singleton.2 fun b ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton b)]
      cases b
      · rw [show Bool.not ⁻¹' {false} = {true} by ext x; cases x <;> simp,
          bernoulliMeasure_apply_of_mem_of_notMem pHalf (measurableSet_singleton true)
          rfl (by decide),
          bernoulliMeasure_apply_of_notMem_of_mem pHalf (measurableSet_singleton false)
          (by decide) rfl, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
          unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
        simp only [pHalf, one_div]
        norm_num
      · rw [show Bool.not ⁻¹' {true} = {false} by ext x; cases x <;> simp,
          bernoulliMeasure_apply_of_notMem_of_mem pHalf (measurableSet_singleton false)
          (by decide) rfl,
          bernoulliMeasure_apply_of_mem_of_notMem pHalf (measurableSet_singleton true)
          rfl (by decide), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
          unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
        simp only [pHalf, one_div]
        norm_num
    have hflip_mp : MeasurePreserving (fun (η : ℕ → Bool) j ↦ !(η j))
        (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false pHalf)
        (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false pHalf) := by
      refine ⟨by fun_prop, ?_⟩
      change (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false pHalf).map
        (fun η j ↦ !(η j)) = _
      rw [Measure.infinitePi_map_pi _ fun _ ↦ Measurable.of_discrete]
      simp_rw [hbern_not]
    filter_upwards [hflip_mp.quasiMeasurePreserving.tendsto_ae.eventually (h_hit_neg m)] with
      η ⟨k, hk⟩
    have hbin : ∀ b : Bool, TauCeti.Probability.binaryStep (!b) =
        -TauCeti.Probability.binaryStep b := fun b ↦ by cases b <;> simp
    simp only [hbin, Finset.sum_neg_distrib] at hk
    exact ⟨k, by omega⟩
  have hξ_qmp : QuasiMeasurePreserving ξ (Kernel.iidSample ex2Kernel 0)
      (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false pHalf) :=
    ⟨hξ_meas.aemeasurable, by rw [hmap_ξ]⟩
  have h_all_neg : ∀ᵐ x' ∂(Kernel.iidSample ex2Kernel 0), ∀ m : ℕ,
      ∃ k : ℕ, ∑ j ∈ Finset.range k, TauCeti.Probability.binaryStep (ξ x' (m + j)) =
        -(m + 1 : ℤ) :=
    ae_all_iff.2 fun m ↦ hξ_qmp.tendsto_ae.eventually (h_hit_neg m)
  have h_all_pos : ∀ᵐ x' ∂(Kernel.iidSample ex2Kernel 0), ∀ m : ℕ,
      ∃ k : ℕ, ∑ j ∈ Finset.range k, TauCeti.Probability.binaryStep (ξ x' (m + j)) =
        (m + 1 : ℤ) :=
    ae_all_iff.2 fun m ↦ hξ_qmp.tendsto_ae.eventually (h_hit_pos m)
  filter_upwards [ae_ex2Kernel_zero_atoms, h_all_pos, h_all_neg] with x' hx' hpos hneg
  refine ⟨Filter.frequently_atTop.2 fun m ↦ ?_, Filter.frequently_atTop.2 fun m ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hpos m
    refine ⟨m + k, Nat.le_add_right m k, ?_⟩
    rw [h_walk_eq hx' (m + k), Finset.sum_range_add, ← h_walk_eq hx' m, hk]
    have hc1 : countOneZero x' m ≤ m := (Finset.card_filter_le _ _).trans_eq (Finset.card_range m)
    rw [walkDiff]; omega
  · obtain ⟨k, hk⟩ := hneg m
    refine ⟨m + k, Nat.le_add_right m k, ?_⟩
    rw [h_walk_eq hx' (m + k), Finset.sum_range_add, ← h_walk_eq hx' m, hk]
    have hc0 : countZeroZero x' m ≤ m := (Finset.card_filter_le _ _).trans_eq (Finset.card_range m)
    rw [walkDiff]; omega

/-- Counterexample showing that at `x₁ = 2` and `θ = 0` (`ex2Prior {0} = 1 / 3 > 0`), for
`Kernel.iidSample ex2Kernel 0`-almost every sample path `x'`, the posterior regression curve
`ex2PostRegCurve x' n 2` equals `1 + 1 / (1 + 2 ^ walkDiff x' n)` and fails to converge to any
real limit as `n → ∞`. -/
theorem discrepancy2_counterexample :
    ex2Prior {0} ≠ 0 ∧
    (∀ᵐ x' ∂(Kernel.iidSample ex2Kernel 0),
      (∀ n : ℕ, ex2PostRegCurve x' n 2 = 1 + 1 / (1 + (2 : ℝ) ^ walkDiff x' n)) ∧
      ¬ ∃ c : ℝ, Tendsto (fun n : ℕ ↦ ex2PostRegCurve x' n 2) atTop (𝓝 c)) := by
  refine ⟨by rw [ex2Prior_singleton]; norm_num, ?_⟩
  filter_upwards [ae_ex2Kernel_zero_atoms, ae_walkDiff_frequently_pos_and_neg] with
    x' hx' ⟨hpos, hneg⟩
  have hformula : ∀ n : ℕ, ex2PostRegCurve x' n 2 = 1 + 1 / (1 + (2 : ℝ) ^ walkDiff x' n) :=
    fun n ↦ ex2PostRegCurve_eq_formula hx' n
  refine ⟨hformula, ?_⟩
  rintro ⟨c, hc⟩
  have hc' : Tendsto (fun n : ℕ ↦ 1 + 1 / (1 + (2 : ℝ) ^ walkDiff x' n)) atTop (𝓝 c) :=
    hc.congr fun n ↦ hformula n
  rcases lt_or_ge c (3 / 2 : ℝ) with hlt | hge
  · obtain ⟨n, hn_neg, hn_lt⟩ := (hneg.and_eventually (hc'.eventually (Iio_mem_nhds hlt))).exists
    have h2le : (2 : ℝ) ^ walkDiff x' n ≤ 1 / 2 := by
      simpa using (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn_neg)
    have h_pos : (0 : ℝ) < 1 + (2 : ℝ) ^ walkDiff x' n := by positivity
    have h_div : (2 / 3 : ℝ) ≤ 1 / (1 + (2 : ℝ) ^ walkDiff x' n) :=
      (le_div_iff₀ h_pos).2 (by linarith)
    linarith
  · obtain ⟨n, hn_pos, hn_gt⟩ :=
      (hpos.and_eventually (hc'.eventually (Ioi_mem_nhds (by linarith : (4 / 3 : ℝ) < c)))).exists
    have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ walkDiff x' n := by
      simpa using (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn_pos)
    have h_pos : (0 : ℝ) < 1 + (2 : ℝ) ^ walkDiff x' n := by positivity
    have h_div : 1 / (1 + (2 : ℝ) ^ walkDiff x' n) ≤ 1 / 3 :=
      (div_le_iff₀ h_pos).2 (by linarith)
    linarith

end Discrepancy2Counterexample

end Papers.arxiv_2207_09573
