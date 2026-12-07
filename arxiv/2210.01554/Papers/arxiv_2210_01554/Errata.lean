module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Chopin, Mathieu Gerber,
   "Higher-order stochastic integration through cubic stratification", arXiv:2210.01554 (v2),
   https://arxiv.org/abs/2210.01554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01554.VanishingBounds
public import Papers.arxiv_2210_01554.Transform
public import Papers.arxiv_2210_01554.MainBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Moments.Variance

/-! # Source Discrepancy Counterexamples (`arXiv:2210.01554v2`) under standard Lean axioms. -/

public section
noncomputable section
open Bornology Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology Nat
namespace Papers.arxiv_2210_01554

private lemma pd1 {s : ℕ} (i : Fin s) (g : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ) :
    partialDeriv (Pi.single i 1) g x = fderiv ℝ g x (Pi.single i 1) := by
  have hc := congrFun (countFun_dirIndex (Pi.single i 1)) i
  rw [countFun_apply, Pi.single_eq_same] at hc
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (hc ▸ zero_lt_one)
  have go d (hd : d = 1) (q : Fin d) :
      iteratedFDeriv ℝ d g x (fun _ ↦ dirTuple (Pi.single i 1) q₀) =
        fderiv ℝ g x (Pi.single i 1) := by
    subst hd; rw [iteratedFDeriv_one_apply, dirTuple_apply, (Finset.mem_filter.mp hq₀).2]
  rw [partialDeriv_def, show dirTuple (Pi.single i 1) = fun _ ↦ dirTuple (Pi.single i 1) q₀ from
    funext fun j ↦ congrArg _ (Fin.ext (by have := MultiIndex.degree_single i 1; omega))]
  exact go _ (MultiIndex.degree_single i 1) q₀

private lemma pdc1 {s : ℕ} (i : Fin s) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 1 f (QMC.unitCube s)) {u : Fin s → ℝ} (hu : u ∈ QMC.unitCube s) :
    partialDerivCube (Pi.single i 1) f u =
      fderivWithin ℝ f (QMC.unitCube s) u (Pi.single i 1) := by
  have hc : countFun (fun _ : Fin 1 ↦ i) = Pi.single i 1 := by
    ext a; rw [countFun_apply]; by_cases ha : i = a <;> simp [ha, eq_comm]
  rw [← hc, ← iteratedFDerivWithin_unitCube_eq_partialDerivCube hf hu (fun _ : Fin 1 ↦ i),
    iteratedFDerivWithin_one_apply (uniqueDiffOn_unitCube u hu)]

/-- **Erratum for Lemma 2 (`lemma:num_deriv2`)**. -/
theorem erratum_lemma_num_deriv2 {k : ℕ} (hk : 3 ≤ k) {c : Fin 2 → ℝ}
    (hc : c ∈ gridFinset 2 0 k) : let α : MultiIndex 2 := ![1, 1]
    numDerivNodeCount 3 α = 6 ∧ ¬ ∃ c' : Fin 6 → (Fin 2 → ℝ), (∀ q, c' q ∈ gridFinset 2 0 k) ∧
      (∀ (q : Fin 6) (i : Fin 2), |c i - c' q i| ≤ (2 : ℝ) / (k : ℝ)) ∧
      (∀ i : Fin 2, α i ≠ 0 → Function.Injective fun q : Fin 6 ↦ c' q i) := by
  intro α; refine ⟨by rw [numDerivNodeCount_def, supportCard_def, Finset.filter_true_of_mem
    fun i _ ↦ by fin_cases i <;> simp [α]]; decide, fun ⟨c', hm, hd, hi⟩ ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let j0 := gridCoordIdx k (c 0); let j' q := gridCoordIdx k (c' q 0)
  have hj0 := (congrFun (gridPoint_gridCoordIdx_of_mem (by omega) hc) 0).symm
  have hj' q := (congrFun (gridPoint_gridCoordIdx_of_mem (by omega) (hm q)) 0).symm
  have hle := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 6)))
    (t := Finset.Icc (j0 - 2) (j0 + 2)) j' (fun q _ ↦ Finset.mem_Icc.mpr <| by
      have hq := hd q 0; rw [hj0, hj' q, gridPoint_apply, gridPoint_apply, show (2 * (j0 : ℝ) +
        1) / (2 * k) - (2 * (j' q : ℝ) + 1) / (2 * k) = ((j0 : ℝ) - j' q) / k by
        field_simp; ring, abs_div, abs_of_pos hk0, div_le_div_iff_of_pos_right hk0, abs_le] at hq
      have ⟨_, _⟩ : (-2 : ℤ) ≤ j0 - j' q ∧ j0 - j' q ≤ 2 :=
        ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩; omega)
    fun q₁ _ q₂ _ hq ↦ hi 0 (by simp [α]) <| by
      change c' q₁ 0 = c' q₂ 0
      rw [hj' q₁, hj' q₂, gridPoint_apply, gridPoint_apply]; simp [j', hq]
  rw [Finset.card_univ, Fintype.card_fin, Int.card_Icc] at hle; omega

/-- **Erratum for Theorem 1 (`thm:main`)**. -/
theorem erratum_thm_main_constant :
    let f : (Fin 1 → ℝ) → ℝ := fun u ↦ u 0; let C : ℝ := 1 / 2
    ContDiffOn ℝ 1 f (QMC.unitCube 1) ∧ crNorm 1 f = 1 ∧ (∀ k : ℕ, 1 ≤ k → ∀ c ∈ gridFinset 1 0 k,
      ∀ u ∈ localCube 1 k, |tildeCellResidual 1 k f c u| ≤ C * crNorm 1 f * (k : ℝ)⁻¹) ∧
    (∀ k : ℕ, 1 ≤ k → (∫ η, (estTilde 1 k f η - cubeIntegral f) ^ 2 ∂stratMeasure 1 0 k) ^
      ((1 : ℝ) / 2) = (1 / Real.sqrt 12) * (k : ℝ) ^ (-(3 : ℝ) / 2) ∧ C * crNorm 1 f *
      ((2 * k : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) <
        (∫ η, (estTilde 1 k f η - cubeIntegral f) ^ 2 ∂stratMeasure 1 0 k) ^ ((1 : ℝ) / 2)) := by
  intro f C; let P0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hf : ContDiffOn ℝ 1 f (QMC.unitCube 1) := P0.contDiff.contDiffOn
  have hp1 u (hu : u ∈ QMC.unitCube 1) : partialDerivCube (Pi.single 0 1) f u = 1 := by
    rw [pdc1 0 hf hu, show f = ⇑P0 from rfl,
      P0.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_unitCube u hu)]; simp [P0]
  have hcr : crNorm 1 f = 1 := le_antisymm (crNorm_le_of_forall hf zero_le_one fun α hα u hu ↦ by
    rw [show α = Pi.single 0 1 by ext i; rw [Fin.eq_zero i]; simpa [MultiIndex.degree_def] using
      hα, hp1 u hu, abs_one]) (by simpa [hp1 0 zero_mem_unitCube] using
    abs_partialDerivCube_le_crNorm hf (MultiIndex.degree_single 0 1) zero_mem_unitCube)
  have hm1 : f = fun w ↦ MultiIndex.monomial w (Pi.single 0 1) :=
    funext fun w ↦ by simp [f, MultiIndex.monomial_single]
  have hint0 {k : ℕ} (hk : 0 < k) : (∫ w : Fin 1 → ℝ, f w ∂cellUniformMeasure 1 k) = 0 := by
    rw [hm1, integral_monomial_cellUniformMeasure hk]; simp [momentD_of_odd k odd_one]
  have hres {k : ℕ} (hk : 0 < k) (c v : Fin 1 → ℝ) : tildeCellResidual 1 k f c v = v 0 := by
    have := isProbabilityMeasure_cellUniformMeasure (s := 1) hk
    simp_rw [tildeCellResidual_apply, show ∀ w, tildeBarCell 1 k f c w = c 0 + f w from
      fun w ↦ by rw [tildeBarCell_apply]; simp [f]]
    rw [integral_add (integrable_const _) (hm1 ▸ integrable_monomial_cellUniformMeasure hk _),
      integral_const, probReal_univ, one_smul, hint0 hk, add_zero]; ring
  refine ⟨hf, hcr, fun k hk c _ u hu ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hres hk c u, hcr, mul_one]
    simpa [C, one_div, mul_inv, mul_comm] using abs_le.mpr ((mem_localCube_iff.mp hu) 0)
  · have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have := isProbabilityMeasure_cellUniformMeasure (s := 1) hk
    have := isProbabilityMeasure_stratMeasure (s := 1) (m := 0) hk
    let μ := cellUniformMeasure 1 k; let diff := fun η ↦ estTilde 1 k f η - cubeIntegral f
    have hdiff : diff = fun η ↦ (k : ℝ)⁻¹ * ∑ c : gridFinset 1 0 k, (η c) 0 := funext fun η ↦ by
      dsimp only [diff]; rw [estTilde_sub_cubeIntegral_eq_sum hk
        (hf.continuousOn.integrableOn_compact isCompact_unitCube) η, pow_one]
      exact congrArg _ (Finset.sum_congr rfl fun c _ ↦ hres hk c.1 (η c))
    have hmem : MemLp f 2 μ := MemLp.of_bound (continuous_apply 0).aestronglyMeasurable
      (1 / (2 * (k : ℝ))) <| (ae_mem_localCube_cellUniformMeasure hk).mono fun v hv ↦ by
        rw [Real.norm_eq_abs, abs_le]; exact (mem_localCube_iff.mp hv) 0
    have hvs : (∫ η, diff η ^ 2 ∂stratMeasure 1 0 k) = 1 / (12 * (k : ℝ) ^ 3) := by
      have hm : (∫ η, diff η ∂stratMeasure 1 0 k) = 0 := by
        rw [hdiff, show (k : ℝ)⁻¹ = ((k : ℝ) ^ 1)⁻¹ by simp, integral_stratAvg hk (fun _ ↦ f)
          fun _ _ ↦ hmem.integrable one_le_two]; simp [hint0 hk]
      have hvc : variance f μ = 1 / (12 * (k : ℝ) ^ 2) := by
        rw [variance_eq_integral hmem.aemeasurable, hint0 hk, show (fun v : Fin 1 → ℝ ↦
          (f v - 0) ^ 2) = fun v ↦ MultiIndex.monomial v (Pi.single 0 2) by ext v; simp [f,
            MultiIndex.monomial_single], integral_monomial_cellUniformMeasure hk]
        simp [momentD_def, even_two]; ring
      have hcont : Continuous diff := by
        rw [hdiff]; exact continuous_const.mul (continuous_sum_finset Finset.univ _ fun c _ ↦
          (continuous_apply 0).comp (continuous_apply c))
      rw [show (∫ η, diff η ^ 2 ∂stratMeasure 1 0 k) = variance diff (stratMeasure 1 0 k) from by
          rw [variance_eq_integral hcont.aemeasurable, hm]; simp, hdiff, variance_const_mul,
        stratMeasure_def, show (fun η : StratSample 1 0 k ↦ ∑ c : gridFinset 1 0 k, (η c) 0) =
          ∑ c : gridFinset 1 0 k, fun η ↦ f (η c) from by ext η; simp [f],
        ProbabilityTheory.variance_sum_pi (μ := fun _ : gridFinset 1 0 k ↦ μ)
          (X := fun _ ↦ f) fun _ ↦ hmem]
      simp_rw [hvc, Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_gridFinset hk,
        Nat.mul_zero, Nat.add_zero, pow_one, nsmul_eq_mul]; field_simp [hkr.ne']
    have hrmse : (∫ η, diff η ^ 2 ∂stratMeasure 1 0 k) ^ ((1 : ℝ) / 2) =
        (1 / Real.sqrt 12) * (k : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [hvs, one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by norm_num) (pow_nonneg
        hkr.le 3), mul_inv, ← Real.sqrt_eq_rpow 12, ← Real.rpow_natCast (k : ℝ) 3,
        ← Real.rpow_mul hkr.le, ← Real.rpow_neg hkr.le]; simp only [one_div]; ring_nf
    refine ⟨hrmse, ?_⟩; rw [hrmse, hcr, mul_one, show ((2 * k : ℕ) : ℝ) = 2 * k by push_cast; rfl,
      Real.mul_rpow (by norm_num) hkr.le, ← mul_assoc]
    refine mul_lt_mul_of_pos_right (lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_) (by positivity)
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num), show (-(3 : ℝ) / 2) * (2 : ℕ) = ((-3 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]; norm_num [C]

/-- **Erratum for Section 3.2 evaluation upper bound**. -/
theorem erratum_vanish_eval_upper_bound :
    vanishMargin 2 = 1 ∧ (10 + 2 * vanishMargin 2) ^ 1 = 12 ∧
    (∀ η : StratSample 1 (vanishMargin 2) 10, (∀ c, η c ∈ localCube 1 10) →
      20 ≤ inCubeEvalCount 2 10 η ∧ (10 + 2 * vanishMargin 2) ^ 1 < inCubeEvalCount 2 10 η) ∧
    (∀ᵐ η ∂stratMeasure 1 (vanishMargin 2) 10,
      inCubeEvalCount 2 10 η = 20 ∧ (10 + 2 * vanishMargin 2) ^ 1 < inCubeEvalCount 2 10 η) := by
  classical
  have hm2 : vanishMargin 2 = 1 := by simp [vanishMargin_def]
  have hs : vanishScale 0 = 1 ∧ vanishScale 1 = -1 := by simp [vanishScale_def]
  have hge (η : StratSample 1 (vanishMargin 2) 10) (hη : ∀ c, η c ∈ localCube 1 10) :
      20 ≤ inCubeEvalCount 2 10 η := by
    let ι : gridFinset 1 0 10 → gridFinset 1 (vanishMargin 2) 10 :=
      fun c ↦ ⟨c.1, gridFinset_mono (Nat.zero_le _) c.2⟩
    have h20 : ∑ c ∈ Finset.univ.image ι, (∑ j : Fin 2,
        if c.1 + (vanishScale j.1 : ℝ) • η c ∈ QMC.unitCube 1 then 1 else 0) = 20 := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)]
      refine (Finset.sum_congr rfl (g := fun _ ↦ (2 : ℕ)) fun x _ ↦ ?_).trans
        (by simp [Finset.card_attach, card_gridFinset (by omega : 0 < 10)])
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hs.1, hs.2, Int.cast_one,
        Int.cast_neg, one_smul, neg_smul, ← sub_eq_add_neg]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (add_mem_unitCube_of_mem_localCube
          (by omega : 0 < 10) x.2 (hη _)) h, ite_eq_left_iff.mpr fun h ↦ absurd
          (sub_mem_unitCube_of_mem_localCube (by omega : 0 < 10) x.2 (hη _)) h]
    rw [inCubeEvalCount_apply, ← h20]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have := isProbabilityMeasure_stratMeasure (s := 1) (m := vanishMargin 2) (k := 10) (by omega)
  have hint : Integrable (fun η ↦ (inCubeEvalCount 2 10 η : ℝ))
      (stratMeasure 1 (vanishMargin 2) 10) := by
    have hmc : MeasurableSet (QMC.unitCube 1) :=
      (QMC.unitCube_def 1) ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    simp only [inCubeEvalCount_apply, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact (integrable_and_integral_sum_finset _ _ _ fun c _ ↦ (integrable_and_integral_sum_finset
      _ _ _ fun j _ ↦ Integrable.of_bound ((Measurable.ite (hmc.preimage (continuous_const.add
        ((continuous_apply c).const_smul (vanishScale j.1 : ℝ))).measurable) measurable_const
          measurable_const).aestronglyMeasurable) 1 (Eventually.of_forall fun _ ↦ by
            rw [Real.norm_eq_abs]; split_ifs <;> norm_num)).1).1
  refine ⟨hm2, by rw [hm2]; norm_num, fun η hη ↦ ⟨hge η hη, by rw [hm2]; have := hge η hη; omega⟩,
    ?_⟩
  have hz : (∫ η, ((inCubeEvalCount 2 10 η : ℝ) - 20) ∂stratMeasure 1 (vanishMargin 2) 10) = 0 :=
    by rw [integral_sub hint (integrable_const _), integral_inCubeEvalCount (by omega),
      integral_const, probReal_univ]; norm_num
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae ((ae_forall_mem_localCube_stratMeasure
    (by omega)).mono fun η hη ↦ sub_nonneg.mpr (by exact_mod_cast hge η hη))
    (hint.sub (integrable_const _))).mp hz] with η hη
  have heq : inCubeEvalCount 2 10 η = 20 := by exact_mod_cast sub_eq_zero.mp hη
  exact ⟨heq, by rw [hm2, heq]; norm_num⟩

private def s11 (ord : Bool) (c : Fin 2 → ℝ) (q : Fin 12) : ℝ × (Fin 2 → ℝ) :=
  let p := finProdFinEquiv.symm (Fin.cast (by decide : 12 = 4 * 3) q)
  let i0 : Fin 2 := if ord then 0 else 1; let i1 : Fin 2 := if ord then 1 else 0
  let κ0 : Fin 4 → ℤ := fun t ↦ (t.1 : ℤ) - gridCoordIdx 4 (c i0)
  let κ1 : Fin 3 → ℤ := if gridCoordIdx 4 (c i1) ≤ 1 then ![0, 1, 2] else ![-2, -1, 0]
  (fdWeights (fun i ↦ (κ0 i : ℝ)) 1 p.1 * fdWeights (fun i ↦ (κ1 i : ℝ)) 1 p.2,
    fun i ↦ c i + (if i = i0 then (κ0 p.1 : ℝ) else (κ1 p.2 : ℝ)) / 4)

private lemma mom1D_exact {l d : ℕ} {κ : Fin l → ℤ} (hl : 1 < l) (hκ : κ ∈ intShiftFinset l)
    (hd : d < l) : 4 * ∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) 1 t *
      ((κ t : ℝ) / 4) ^ d = if d = 1 then 1 else 0 := by
  have hs :=
    sum_fdWeights_mul_pow (Int.cast_injective.comp (mem_intShiftFinset_iff.mp hκ).2) hl hd
  rw [show 4 * ∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) 1 t * ((κ t : ℝ) / 4) ^ d = 4 *
    ((4 : ℝ) ^ d)⁻¹ * ∑ t, fdWeights (fun i ↦ (κ i : ℝ)) 1 t * (κ t : ℝ) ^ d by
    simp only [div_pow, Finset.mul_sum]; congr 1; ext1; ring]
  simp only [Function.comp_def] at hs; rw [hs]
  split_ifs with hd1 <;> [rw [hd1]; skip] <;> norm_num

private lemma s11_props (ord : Bool) {c : Fin 2 → ℝ} (hc : c ∈ gridFinset 2 0 4) :
    let i0 : Fin 2 := if ord then 0 else 1; let i1 : Fin 2 := if ord then 1 else 0
    let κ0 : Fin 4 → ℤ := fun t ↦ (t.1 : ℤ) - gridCoordIdx 4 (c i0)
    let κ1 : Fin 3 → ℤ := if gridCoordIdx 4 (c i1) ≤ 1 then ![0, 1, 2] else ![-2, -1, 0]
    κ0 ∈ intShiftFinset 4 ∧ κ1 ∈ intShiftFinset 3 ∧ (∀ q, (s11 ord c q).2 ∈ gridFinset 2 0 4 ∧
      (∀ i, |c i - (s11 ord c q).2 i| ≤ ((4 : ℝ) - 1) / 4) ∧ ∃ w : Fin 2 → ℝ,
        (∀ i, w i ∈ weightAlphabet 4) ∧ (s11 ord c q).1 = ∏ i, w i) ∧
      ∀ g0 g1 : ℝ → ℝ, (16 : ℝ) * ∑ q : Fin 12,
        (s11 ord c q).1 * (g0 ((s11 ord c q).2 i0) * g1 ((s11 ord c q).2 i1)) =
        (4 * ∑ t0, fdWeights (fun i ↦ (κ0 i : ℝ)) 1 t0 * g0 (c i0 + (κ0 t0 : ℝ) / 4)) *
        (4 * ∑ t1, fdWeights (fun i ↦ (κ1 i : ℝ)) 1 t1 * g1 (c i1 + (κ1 t1 : ℝ) / 4)) := by
  intro i0 i1 κ0 κ1; have hgp := gridPoint_gridCoordIdx_of_mem (by omega : 0 < 4) hc
  have hm0 := gridCoordIdx_mem_Ico (by omega : 0 < 4) hc i0
  have hm1 := gridCoordIdx_mem_Ico (by omega : 0 < 4) hc i1
  have hκ4 : κ0 ∈ intShiftFinset 4 := mem_intShiftFinset_iff.mpr
    ⟨fun t ↦ by have := t.2; dsimp [κ0]; omega, fun _ _ h ↦ Fin.ext (by dsimp [κ0] at h; omega)⟩
  have hκ3 : κ1 ∈ intShiftFinset 3 := mem_intShiftFinset_iff.mpr <| by
    dsimp [κ1]
    split_ifs <;> exact ⟨by decide, fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  have hne : i1 ≠ i0 := by cases ord <;> decide
  refine ⟨hκ4, hκ3, fun q ↦ ?_, fun g0 g1 ↦ ?_⟩
  · let p := finProdFinEquiv.symm (Fin.cast (by decide : 12 = 4 * 3) q)
    have h4b : 0 ≤ gridCoordIdx 4 (c i0) + κ0 p.1 ∧ gridCoordIdx 4 (c i0) + κ0 p.1 < 4 := by
      have := p.1.2; dsimp [κ0]; omega
    have h3b : 0 ≤ gridCoordIdx 4 (c i1) + κ1 p.2 ∧ gridCoordIdx 4 (c i1) + κ1 p.2 < 4 := by
      dsimp [κ1]; split_ifs <;> (rcases p.2 with ⟨k, hk⟩; interval_cases k <;> simp <;> omega)
    have hhb {l} (hl : l ≤ 4) {κ : Fin l → ℤ} (hκ : κ ∈ intShiftFinset l) t :
        |(κ t : ℝ)| / 4 ≤ ((4 : ℝ) - 1) / 4 := by
      have := (mem_intShiftFinset_iff.mp hκ).1 t; rw [div_le_div_iff_of_pos_right (by norm_num),
        abs_le]; exact ⟨by exact_mod_cast (by omega : (-3 : ℤ) ≤ κ t),
          by exact_mod_cast (by omega : κ t ≤ 3)⟩
    refine ⟨mem_gridFinset_iff.mpr ⟨fun i ↦ if i = i0 then gridCoordIdx 4 (c i0) + κ0 p.1
      else gridCoordIdx 4 (c i1) + κ1 p.2, mem_gridIndexFinset_iff.mpr fun i ↦ by
        by_cases h : i = i0 <;> simp [h, h4b, h3b], funext fun i ↦ by
        have hi := congrFun hgp i; simp only [gridPoint_apply] at hi ⊢; dsimp only [s11]
        by_cases h : i = i0
        · subst h; simp only [i0, ↓reduceIte, Int.cast_add]; linarith
        · have hi1 : i = i1 := by cases ord <;> fin_cases i <;> simp_all [i0, i1]
          subst hi1; simp only [i0, hne, ↓reduceIte, Int.cast_add]; linarith⟩, fun i ↦ by
        dsimp only [s11]; rw [sub_add_cancel_left, abs_neg, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        by_cases h : i = i0 <;> simp only [i0, h, ↓reduceIte] <;>
          [exact hhb le_rfl hκ4 p.1; exact hhb (by omega) hκ3 p.2],
      ⟨![fdWeights (fun j ↦ (κ0 j : ℝ)) 1 p.1, fdWeights (fun j ↦ (κ1 j : ℝ)) 1 p.2],
       ⟨fun i ↦ by fin_cases i <;>
         [exact fdWeights_mem_weightAlphabet (by omega) le_rfl hκ4 le_rfl (by omega) p.1;
          exact fdWeights_mem_weightAlphabet (by omega) (by omega) hκ3 le_rfl (by omega) p.2],
        by rw [Fin.prod_univ_two]; rfl⟩⟩⟩
  · rw [← Equiv.sum_comp (finCongr (by decide : 4 * 3 = 12)), ← Equiv.sum_comp finProdFinEquiv,
      Fintype.sum_prod_type, show (16 : ℝ) = 4 * 4 by norm_num, mul_assoc, mul_mul_mul_comm,
      Finset.sum_mul]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t0 _ ↦ Finset.sum_congr rfl fun t1 _ ↦ ?_
    dsimp only [s11]; simp only [finCongr, Equiv.coe_fn_mk, Fin.cast_eq_self,
      Equiv.symm_apply_apply, i0, i1, κ0, κ1, ↓reduceIte,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne]; ring

private def zPoly (a1 a2 a0 b : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  a1 * u 0 ^ 2 + a2 * u 1 ^ 2 + a0 + b * (u 0 * u 1) + u 0 ^ 3 * u 1

private lemma zPoly_int5 (a : Fin 5 → ℝ) (pq : Fin 5 → ℕ × ℕ) : (∫ u : Fin 2 → ℝ,
    ∑ i : Fin 5, a i * (u 0 ^ (pq i).1 * u 1 ^ (pq i).2) ∂cellUniformMeasure 2 4) =
    ∑ i : Fin 5, a i * (momentD 4 (pq i).1 * momentD 4 (pq i).2) := by
  have he p q : (fun u : Fin 2 → ℝ ↦ u 0 ^ p * u 1 ^ q) = fun u ↦ MultiIndex.monomial u ![p, q] :=
    funext fun u ↦ by simp [MultiIndex.monomial_def, Fin.prod_univ_two]
  rw [(integrable_and_integral_sum_finset _ _ _ fun i _ ↦ (he _ _ ▸
    integrable_monomial_cellUniformMeasure (by omega) ![(pq i).1, (pq i).2]).const_mul _).2]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, he,
    integral_monomial_cellUniformMeasure (by omega)]; simp [Fin.prod_univ_two]

private lemma zPoly_memLp (a1 a2 a0 b : ℝ) :
    MemLp (zPoly a1 a2 a0 b) 2 (cellUniformMeasure 2 4) :=
  have := isProbabilityMeasure_cellUniformMeasure (s := 2) (k := 4) (by omega)
  MemLp.of_bound (show Continuous fun u : Fin 2 → ℝ ↦ a1 * u 0 ^ 2 + a2 * u 1 ^ 2 + a0 +
      b * (u 0 * u 1) + u 0 ^ 3 * u 1 by fun_prop).aestronglyMeasurable
    (|a1| + |a2| + |a0| + |b| + 1) <| (ae_mem_localCube_cellUniformMeasure (s := 2) (k := 4)
      (by omega)).mono fun u hu ↦ by
      have hb i : |u i| ≤ 1 := abs_le.mpr <| by
        have := mem_localCube_iff.mp hu i; norm_num at this; exact ⟨by linarith, by linarith⟩
      have bp {x : ℝ} (hx : |x| ≤ 1) n : |x ^ n| ≤ 1 :=
        abs_pow x n ▸ pow_le_one₀ (abs_nonneg _) hx
      have bm (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) : |x * y| ≤ |x| :=
        (abs_mul x y).trans_le (mul_le_of_le_one_right (abs_nonneg _) hy)
      have m1 {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := (abs_mul x y).trans_le
        ((mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      rw [Real.norm_eq_abs]; dsimp only [zPoly]; linarith [bm a1 (bp (hb 0) 2),
        bm a2 (bp (hb 1) 2), bm b (m1 (hb 0) (hb 1)), m1 (bp (hb 0) 3) (hb 1),
        abs_add_le (a1 * u 0 ^ 2 + a2 * u 1 ^ 2) a0, abs_add_le (a1 * u 0 ^ 2) (a2 * u 1 ^ 2),
        abs_add_le (a1 * u 0 ^ 2 + a2 * u 1 ^ 2 + a0) (b * (u 0 * u 1)),
        abs_add_le (a1 * u 0 ^ 2 + a2 * u 1 ^ 2 + a0 + b * (u 0 * u 1)) (u 0 ^ 3 * u 1)]

private lemma cnt11 : numDerivNodeCount 4 (![1, 1] : MultiIndex 2) = 12 := by
  rw [numDerivNodeCount_def, supportCard_def, Finset.filter_true_of_mem fun i _ ↦ by
    fin_cases i <;> simp]; decide

private noncomputable def sVar (ord : Bool) (c : Fin 2 → ℝ) (α : MultiIndex 2)
    (q : Fin (numDerivNodeCount 4 α)) : ℝ × (Fin 2 → ℝ) :=
  if h : α = ![1, 1] then s11 ord c (Fin.cast (h ▸ cnt11) q) else numDerivStencil 4 4 c α q

private lemma sVar_sum11 (ord : Bool) (c : Fin 2 → ℝ) (g : (Fin 2 → ℝ) → ℝ) :
    ∑ q, (sVar ord c ![1, 1] q).1 * g (sVar ord c ![1, 1] q).2 =
      ∑ q : Fin 12, (s11 ord c q).1 * g (s11 ord c q).2 :=
  (Equiv.sum_comp (finCongr cnt11).symm _).symm.trans <|
    Finset.sum_congr rfl fun _ _ ↦ by simp [sVar, finCongr]

private noncomputable def dVar (ord : Bool) (c : Fin 2 → ℝ) (α : MultiIndex 2) : ℝ :=
  ((4 : ℝ) ^ α.degree) * ∑ q, (sVar ord c α q).1 *
    ((sVar ord c α q).2 0 - 1 / 2) ^ 3 * ((sVar ord c α q).2 1 - 1 / 2)

private lemma s11_err (ord : Bool) {c : Fin 2 → ℝ} (hc : c ∈ gridFinset 2 0 4)
    {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ 4 g (QMC.unitCube 2)) :
    let W11 := ∑ c' ∈ gridFinset 2 0 4, ∑ q : Fin 12, (|(s11 true c' q).1| + |(s11 false c' q).1|)
    |((4 : ℝ) ^ 2) * ∑ q : Fin 12, (s11 ord c q).1 * g (s11 ord c q).2 -
        partialDerivCube ![1, 1] g c| ≤
      (4 ^ 4 * taylorFactorialSum 2 4 * W11) * crNorm 4 g * ((4 : ℝ) ^ (4 - 2))⁻¹ := by
  intro W11; obtain ⟨hκ4, hκ3, hv, hmul⟩ := s11_props ord hc
  let i0 : Fin 2 := if ord then 0 else 1; let i1 : Fin 2 := if ord then 1 else 0
  let P x := cellTaylorPoly 4 g c (x - c); let W q := (s11 ord c q).1
  let pt q := (s11 ord c q).2; let dx q := pt q - c
  have hmono (β : MultiIndex 2) (hβ : β.degree < 4) : (16 : ℝ) * ∑ q : Fin 12,
      W q * MultiIndex.monomial (dx q) β = if β = ![1, 1] then 1 else 0 := by
    simp_rw [show ∀ q, MultiIndex.monomial (dx q) β =
        (pt q i0 - c i0) ^ β i0 * (pt q i1 - c i1) ^ β i1 from fun q ↦ by
      cases ord <;> simp [MultiIndex.monomial_def, Fin.prod_univ_two, dx, i0, i1, mul_comm]]
    rw [hmul (fun x ↦ (x - c i0) ^ β i0) (fun x ↦ (x - c i1) ^ β i1)]
    simp only [i0, i1, add_sub_cancel_left]
    have hdeg : β (if ord then 0 else 1) + β (if ord then 1 else 0) < 4 := by
      cases ord <;> simp [MultiIndex.degree_def, Fin.sum_univ_two] at hβ ⊢ <;> omega
    have h11 : β (if ord then 0 else 1) = 1 ∧ β (if ord then 1 else 0) = 1 ↔ β = ![1, 1] := by
      cases ord <;> simp [funext_iff, Fin.forall_fin_two, and_comm]
    by_cases h3 : β (if ord then 1 else 0) = 3
    · rw [show β (if ord then 0 else 1) = 0 by omega, mom1D_exact (by omega) hκ4 (by omega)]
      simp [show β ≠ ![1, 1] from fun e ↦ by have := (h11.mpr e).2; omega]
    · rw [mom1D_exact (by omega) hκ4 (by omega), mom1D_exact (by omega) hκ3 (by omega)]
      by_cases hβ : β = ![1, 1]; · subst hβ; cases ord <;> simp
      · have := mt h11.mp hβ; split_ifs <;> simp_all
  have hP : ((4 : ℝ) ^ 2) * ∑ q : Fin 12, W q * P (pt q) = partialDerivCube ![1, 1] g c := by
    have h2 : (![1, 1] : MultiIndex 2) ∈ Finset.piAntidiag Finset.univ 2 :=
      Finset.mem_piAntidiag.mpr ⟨by simp, fun _ _ ↦ Finset.mem_univ _⟩
    have hexp : ((4 : ℝ) ^ 2) * ∑ q : Fin 12, W q * P (pt q) = ∑ l ∈ Finset.range 4,
        ∑ β ∈ Finset.piAntidiag Finset.univ l, (partialDerivCube β g c / (MultiIndex.factorial β :
          ℝ)) * ((16 : ℝ) * ∑ q, W q * MultiIndex.monomial (dx q) β) := by
      simp only [P, cellTaylorPoly_apply, pt, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hexp, Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun β hβ ↦ by
      rw [hmono β (by rw [MultiIndex.degree_def, (Finset.mem_piAntidiag.mp hβ).1]
                      exact Finset.mem_range.mp hl)]]
    simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    have hlt : (2 : ℕ) ∈ Finset.range 4 := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 2 (fun l _ hl ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by
        have := (Finset.mem_piAntidiag.mp h).1; simp_all) hl) fun h ↦ absurd hlt h,
      ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
    norm_num [MultiIndex.factorial_def, Fin.prod_univ_two]
  have hrem q : |g (pt q) - P (pt q)| ≤ taylorFactorialSum 2 4 * crNorm 4 g := by
    have hsub : c + dx q = pt q := by ext i; simp [dx]
    have hpt : c + dx q ∈ QMC.unitCube 2 :=
      hsub.symm ▸ mem_unitCube_of_mem_gridFinset (by omega : 0 < 4) (hv q).1
    have hle := abs_sub_cellTaylorPoly_le (by omega : 1 ≤ 4) hg
      (mem_unitCube_of_mem_gridFinset (by omega : 0 < 4) hc) hpt
    rw [hsub] at hle; refine hle.trans (mul_le_of_le_one_right
      (mul_nonneg (taylorFactorialSum_nonneg 2 4) (crNorm_nonneg 4 g)) ?_)
    simpa using pow_le_pow_left₀ (norm_nonneg (dx q)) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
      fun i ↦ by dsimp only [dx]; rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]; linarith
        [(hv q).2.1 i]) 4
  have hW : ∑ q : Fin 12, |W q| ≤ W11 := (Finset.sum_le_sum fun q _ ↦ by
    cases ord <;> linarith [abs_nonneg (s11 true c q).1, abs_nonneg (s11 false c q).1]).trans
    (Finset.single_le_sum (f := fun c' ↦ ∑ q, (|(s11 true c' q).1| + |(s11 false c' q).1|))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hc)
  have hs : |∑ q : Fin 12, W q * (g (pt q) - P (pt q))| ≤
      W11 * (taylorFactorialSum 2 4 * crNorm 4 g) := (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun q _ ↦ (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hrem q)
      (abs_nonneg _))).trans <| (Finset.sum_mul Finset.univ (fun q ↦ |W q|) _).symm ▸
        mul_le_mul_of_nonneg_right hW
          (mul_nonneg (taylorFactorialSum_nonneg 2 4) (crNorm_nonneg 4 g))
  rw [show |((4 : ℝ) ^ 2) * ∑ q : Fin 12, W q * g (pt q) - partialDerivCube ![1, 1] g c| =
      (4 : ℝ) ^ 2 * |∑ q : Fin 12, W q * (g (pt q) - P (pt q))| by
      rw [← hP, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
      congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by norm_num; ring)

private lemma dVar_11 (ord : Bool) {c : Fin 2 → ℝ} (hc : c ∈ gridFinset 2 0 4) :
    dVar ord c ![1, 1] = 3 * (c 0 - 1 / 2) ^ 2 - (if ord then (0 : ℝ) else 1 / 8) := by
  classical
  obtain ⟨hκ4, hκ3, _, hmul⟩ := s11_props ord hc
  have hm1_3 (m : ℤ) : 4 * ∑ t : Fin 3, fdWeights (fun i ↦ ((if m ≤ 1 then ![0, 1, 2] else
      ![-2, -1, 0] : Fin 3 → ℤ) i : ℝ)) 1 t * (((if m ≤ 1 then ![0, 1, 2] else
        ![-2, -1, 0] : Fin 3 → ℤ) t : ℝ) / 4) ^ 3 = -(1 / 8 : ℝ) := by
    have go (κ w : Fin 3 → ℤ) (hi : Function.Injective κ) (hm : ∀ i : Fin 3,
        (vandermondeCoeffMatrix fun j ↦ (κ j : ℝ)).mulVec (fun j ↦ (w j : ℝ) / 2) i =
          fdBasisVec 3 1 i) (hs : 4 * ∑ t, ((w t : ℝ) / 2) * ((κ t : ℝ) / 4) ^ 3 = -(1 / 8)) :
        4 * ∑ t, fdWeights (fun i ↦ (κ i : ℝ)) 1 t * ((κ t : ℝ) / 4) ^ 3 = -(1 / 8) := by
      rw [show (fun i ↦ (κ i : ℝ)) = Int.cast ∘ κ from rfl, fdWeights_eq_of_mulVec
        (Int.cast_injective.comp hi) 1 (fun j ↦ (w j : ℝ) / 2) (funext hm), hs]
    split_ifs
    · exact go ![0, 1, 2] ![-3, 4, -1] (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all)
        (fun i ↦ by fin_cases i <;> simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three,
          vandermondeCoeffMatrix_apply, fdBasisVec_apply] <;> norm_num)
        (by simp [Fin.sum_univ_three]; norm_num)
    · exact go ![-2, -1, 0] ![1, -4, 3] (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all)
        (fun i ↦ by fin_cases i <;> simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three,
          vandermondeCoeffMatrix_apply, fdBasisVec_apply] <;> norm_num)
        (by simp [Fin.sum_univ_three]; norm_num)
  have hexp {l} (hl : 3 ≤ l) {κ : Fin l → ℤ} (hκ : κ ∈ intShiftFinset l) (a : ℝ) :
      4 * ∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) 1 t * (a + (κ t : ℝ) / 4 - 1 / 2) ^ 3 =
        3 * (a - 1 / 2) ^ 2 +
          4 * ∑ t, fdWeights (fun i ↦ (κ i : ℝ)) 1 t * ((κ t : ℝ) / 4) ^ 3 := by
    rw [show 4 * ∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) 1 t *
          (a + (κ t : ℝ) / 4 - 1 / 2) ^ 3 =
        (a - 1 / 2) ^ 3 * (4 * ∑ t, fdWeights (fun i ↦ (κ i : ℝ)) 1 t * ((κ t : ℝ) / 4) ^ 0) +
        3 * (a - 1 / 2) ^ 2 * (4 * ∑ t, fdWeights (fun i ↦ (κ i : ℝ)) 1 t * ((κ t : ℝ) / 4) ^ 1) +
        3 * (a - 1 / 2) * (4 * ∑ t, fdWeights (fun i ↦ (κ i : ℝ)) 1 t * ((κ t : ℝ) / 4) ^ 2) +
        4 * ∑ t, fdWeights (fun i ↦ (κ i : ℝ)) 1 t * ((κ t : ℝ) / 4) ^ 3 from by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring,
      mom1D_exact (by omega) hκ (by omega), mom1D_exact (by omega) hκ (by omega),
      mom1D_exact (by omega) hκ (by omega)]; norm_num
  have hlin {l} (hl : 3 ≤ l) {κ : Fin l → ℤ} (hκ : κ ∈ intShiftFinset l) (a : ℝ) :
      4 * ∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) 1 t * (a + (κ t : ℝ) / 4 - 1 / 2) = 1 := by
    rw [show 4 * ∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) 1 t * (a + (κ t : ℝ) / 4 - 1 / 2) =
        (a - 1 / 2) * (4 * ∑ t, fdWeights (fun i ↦ (κ i : ℝ)) 1 t * ((κ t : ℝ) / 4) ^ 0) +
        4 * ∑ t, fdWeights (fun i ↦ (κ i : ℝ)) 1 t * ((κ t : ℝ) / 4) ^ 1 from by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring,
      mom1D_exact (by omega) hκ (by omega), mom1D_exact (by omega) hκ (by omega)]; norm_num
  simp_rw [dVar, mul_assoc]; rw [sVar_sum11 ord c fun u : Fin 2 → ℝ ↦
    (u 0 - 1 / 2) ^ 3 * (u 1 - 1 / 2), show MultiIndex.degree (![1, 1] : MultiIndex 2) = 2 by
    simp [MultiIndex.degree_def, Fin.sum_univ_two]]
  cases ord
  · simp only [↓reduceIte, Bool.false_eq_true] at hκ4 hκ3 ⊢
    have heq := hmul (fun x ↦ x - 1 / 2) (fun x ↦ (x - 1 / 2) ^ 3)
    simp only [↓reduceIte, Bool.false_eq_true, mul_comm ((_ : ℝ) ^ 3)] at heq ⊢
    rw [show ((4 : ℝ) ^ 2) = 16 by norm_num, heq, hlin (by omega) hκ4 (c 1), one_mul,
      hexp le_rfl hκ3 (c 0), hm1_3]; ring
  · simp only [↓reduceIte] at hκ4 hκ3 ⊢
    have heq := hmul (fun x ↦ (x - 1 / 2) ^ 3) (fun x ↦ x - 1 / 2)
    simp only [↓reduceIte] at heq ⊢
    rw [show ((4 : ℝ) ^ 2) = 16 by norm_num, heq, hexp (by omega) hκ4 (c 0),
      hlin le_rfl hκ3 (c 1), mul_one, mom1D_exact (by omega) hκ4 (by decide)]; norm_num

/-- **Erratum for Lemma 5 (`lemma:var`)**. -/
theorem erratum_lemma_var_transport :
    let f : (Fin 2 → ℝ) → ℝ := fun u ↦ (u 0 - 1 / 2) ^ 3 * (u 1 - 1 / 2)
    ∃ S₁ S₂ : (Fin 2 → ℝ) → (α : MultiIndex 2) → Fin (numDerivNodeCount 4 α) → ℝ × (Fin 2 → ℝ),
      (∀ c ∈ gridFinset 2 0 4, ∀ α : MultiIndex 2, α.degree < 4 → ∀ q, (S₁ c α q).2 ∈
        gridFinset 2 0 4 ∧ (∀ i, |c i - (S₁ c α q).2 i| ≤ ((4 : ℝ) - 1) / (4 : ℝ)) ∧
        (∀ i, α i = 0 → (S₁ c α q).2 i = c i) ∧ ∃ w : Fin (supportCard α) → ℝ,
          (∀ i, w i ∈ weightAlphabet 4) ∧ (S₁ c α q).1 = ∏ i, w i) ∧
      (∀ c ∈ gridFinset 2 0 4, ∀ α : MultiIndex 2, α.degree < 4 → ∀ q, (S₂ c α q).2 ∈
        gridFinset 2 0 4 ∧ (∀ i, |c i - (S₂ c α q).2 i| ≤ ((4 : ℝ) - 1) / (4 : ℝ)) ∧
        (∀ i, α i = 0 → (S₂ c α q).2 i = c i) ∧ ∃ w : Fin (supportCard α) → ℝ,
          (∀ i, w i ∈ weightAlphabet 4) ∧ (S₂ c α q).1 = ∏ i, w i) ∧
      (∃ C : ℕ → ℕ → ℝ, (∀ i s, 0 ≤ C i s) ∧ ∀ c ∈ gridFinset 2 0 4, ∀ α : MultiIndex 2,
          α.degree < 4 → ∀ g : (Fin 2 → ℝ) → ℝ, ContDiffOn ℝ 4 g (QMC.unitCube 2) →
          let D₁_g := ((4 : ℝ) ^ α.degree) * ∑ q, (S₁ c α q).1 * g (S₁ c α q).2
          let D₂_g := ((4 : ℝ) ^ α.degree) * ∑ q, (S₂ c α q).1 * g (S₂ c α q).2
          |D₁_g - partialDerivCube α g c| ≤ C α.degree 2 * crNorm 4 g *
            ((4 : ℝ) ^ (4 - α.degree))⁻¹ ∧ |D₂_g - partialDerivCube α g c| ≤
            C α.degree 2 * crNorm 4 g * ((4 : ℝ) ^ (4 - α.degree))⁻¹) ∧
      ContDiffOn ℝ 4 f (QMC.unitCube 2) ∧
      let D₁ := fun c α ↦ ((4 : ℝ) ^ α.degree) * ∑ q, (S₁ c α q).1 * f (S₁ c α q).2
      let D₂ := fun c α ↦ ((4 : ℝ) ^ α.degree) * ∑ q, (S₂ c α q).1 * f (S₂ c α q).2
      variance (estMainWith 4 4 D₁ f) (stratMeasure 2 0 4) ≠
        variance (estMainWith 4 4 D₂ f) (stratMeasure 2 0 4) := by
  classical
  intro f
  obtain ⟨C0, hC0_nn, hC0⟩ := abs_numDerivCube_sub_partialDerivCube_le (r := 4) (by omega)
  let C11 : ℝ := 4 ^ 4 * taylorFactorialSum 2 4 *
    ∑ c' ∈ gridFinset 2 0 4, ∑ q : Fin 12, (|(s11 true c' q).1| + |(s11 false c' q).1|)
  have hval (ord : Bool) {c : Fin 2 → ℝ} (hc : c ∈ gridFinset 2 0 4) {α : MultiIndex 2}
      (hα : α.degree < 4) (q : Fin (numDerivNodeCount 4 α)) :
      (sVar ord c α q).2 ∈ gridFinset 2 0 4 ∧ (∀ i, |c i - (sVar ord c α q).2 i| ≤
        ((4 : ℝ) - 1) / 4) ∧ (∀ i, α i = 0 → (sVar ord c α q).2 i = c i) ∧
        ∃ w : Fin (supportCard α) → ℝ, (∀ i, w i ∈ weightAlphabet 4) ∧
          (sVar ord c α q).1 = ∏ i, w i := by
    by_cases h : α = ![1, 1]
    · subst h; simp only [sVar, ↓reduceDIte]
      have hsupp : supportCard (![1, 1] : MultiIndex 2) = 2 := by
        rw [supportCard_def, Finset.filter_true_of_mem fun i _ ↦ by fin_cases i <;> simp]; simp
      obtain ⟨h1, h2, w, hw1, hw2⟩ := (s11_props ord hc).2.2.1 _
      exact ⟨h1, h2, fun i hi ↦ by fin_cases i <;> simp at hi, fun i ↦ w (Fin.cast hsupp i),
        fun i ↦ hw1 _, hw2.trans (Equiv.prod_comp (finCongr hsupp) w).symm⟩
    · simp only [sVar, h, ↓reduceDIte]
      exact ⟨numDerivStencil_snd_mem_gridFinset (by omega) le_rfl hc hα q,
        numDerivStencil_snd_dist_le (by omega) le_rfl hc hα q,
        fun i hi ↦ numDerivStencil_snd_eq_of_apply_eq_zero (by omega) le_rfl hc hα q hi,
        numDerivStencil_fst_eq_prod_weightAlphabet (by omega) le_rfl hc hα q⟩
  refine ⟨sVar true, sVar false, fun c hc α hα q ↦ hval true hc hα q,
    fun c hc α hα q ↦ hval false hc hα q,
    ⟨fun i s ↦ max (C0 i s) C11, fun i s ↦ le_max_of_le_left (hC0_nn i s),
      fun c hc α hα g hg ↦ ?_⟩, ?_, ?_⟩
  · have go (ord : Bool) : |((4 : ℝ) ^ α.degree) * ∑ q, (sVar ord c α q).1 *
        g (sVar ord c α q).2 - partialDerivCube α g c| ≤
        max (C0 α.degree 2) C11 * crNorm 4 g * ((4 : ℝ) ^ (4 - α.degree))⁻¹ := by
      by_cases h : α = ![1, 1]
      · subst h; rw [sVar_sum11, show MultiIndex.degree (![1, 1] : MultiIndex 2) = 2 by
          simp [MultiIndex.degree_def, Fin.sum_univ_two]]
        exact (s11_err ord hc hg).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (crNorm_nonneg 4 g)) (by positivity))
      · rw [show ((4 : ℝ) ^ α.degree) * ∑ q, (sVar ord c α q).1 * g (sVar ord c α q).2 =
            numDerivCube 4 4 g c α by simp [sVar, h, numDerivCube_def]]
        exact (hC0 le_rfl hc hα hg).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (crNorm_nonneg 4 g)) (by positivity))
    exact ⟨go true, go false⟩
  · exact (((((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).sub contDiff_const).pow 3).mul
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).sub contDiff_const)).of_le le_top).contDiffOn
  · have := isProbabilityMeasure_stratMeasure (s := 2) (m := 0) (k := 4) (by omega)
    have := isProbabilityMeasure_cellUniformMeasure (s := 2) (k := 4) (by omega)
    have hD_eq (ord : Bool) : (fun c α ↦ ((4 : ℝ) ^ α.degree) * ∑ q,
        (sVar ord c α q).1 * f (sVar ord c α q).2) = dVar ord := by
      ext c α; simp only [dVar, mul_assoc]; rfl
    let δ1 c : ℝ := 3 * (c 0 - 1 / 2) * (c 1 - 1 / 2) - dVar true c ![2, 0] / 2
    let δ2 c : ℝ := -(dVar true c ![0, 2] / 2); let δ0 c : ℝ := -(δ1 c + δ2 c) * momentD 4 2
    let cP : ℝ := (16 : ℝ)⁻¹ * ∑ c : gridFinset 2 0 4, ((c.1 0 - 1 / 2) ^ 3 * (c.1 1 - 1 / 2) +
      3 * (c.1 0 - 1 / 2) * (c.1 1 - 1 / 2) * momentD 4 2)
    have hpi2 :
        Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2 = {![2, 0], ![1, 1], ![0, 2]} := by
      ext α; simp only [Finset.mem_piAntidiag, Fin.sum_univ_two, Finset.mem_univ, implies_true,
        and_true, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, by rintro (rfl | rfl | rfl) <;> norm_num⟩
      have : α 0 ≤ 2 := by omega
      interval_cases h0 : α 0 <;> [(right; right); (right; left); left] <;>
        (ext i; fin_cases i <;> [exact h0; (simp; omega)])
    have hest (ord : Bool) : estMainWith 4 4 (dVar ord) f = fun η ↦
        cP + (16 : ℝ)⁻¹ * ∑ c : gridFinset 2 0 4,
          zPoly (δ1 c.1) (δ2 c.1) (δ0 c.1) (if ord then 0 else 1 / 8) (η c) := by
      ext η; simp only [estMainWith_apply, show (4 - 1) / 2 = 1 by decide, Finset.Icc_self,
        Finset.sum_singleton, mul_one, hpi2, cP]
      have hc (c : gridFinset 2 0 4) : symCell f c.1 (η c) - ∑ α ∈ ({![2, 0], ![1, 1], ![0, 2]} :
          Finset (MultiIndex 2)), (dVar ord c.1 α / (MultiIndex.factorial α : ℝ)) *
          (MultiIndex.monomial (η c) α - ∏ j : Fin 2, momentD 4 (α j)) =
          ((c.1 0 - 1 / 2) ^ 3 * (c.1 1 - 1 / 2) + 3 * (c.1 0 - 1 / 2) * (c.1 1 - 1 / 2) *
            momentD 4 2) + zPoly (δ1 c.1) (δ2 c.1) (δ0 c.1) (if ord then 0 else 1 / 8) (η c) := by
        have hax (α : MultiIndex 2) (hne : α ≠ ![1, 1]) : dVar ord c.1 α = dVar true c.1 α := by
          simp only [dVar, sVar, hne, ↓reduceDIte]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
          hax ![2, 0] (by decide), hax ![0, 2] (by decide), dVar_11 ord c.2, symCell_apply]
        simp only [MultiIndex.monomial_def, MultiIndex.factorial_def, Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Nat.factorial_zero, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, mul_one, one_mul,
          momentD_zero, momentD_of_odd 4 odd_one, zero_mul]
        change (f (c.1 + η c) + f (c.1 - η c)) / 2 - _ = _
        dsimp only [f, zPoly, δ1, δ2, δ0]; simp only [Pi.add_apply, Pi.sub_apply]; ring
      rw [Finset.sum_congr rfl fun c _ ↦ hc c, Finset.sum_add_distrib, mul_add,
        show (((4 : ℕ) : ℝ) ^ 2)⁻¹ = (16 : ℝ)⁻¹ by norm_num]
    have hvar (b : ℝ) : variance (fun η : StratSample 2 0 4 ↦ cP + (16 : ℝ)⁻¹ *
        ∑ c : gridFinset 2 0 4, zPoly (δ1 c.1) (δ2 c.1) (δ0 c.1) b (η c)) (stratMeasure 2 0 4) =
        ((16 : ℝ)⁻¹) ^ 2 * ∑ c : gridFinset 2 0 4,
          ∫ u, zPoly (δ1 c.1) (δ2 c.1) (δ0 c.1) b u ^ 2 ∂cellUniformMeasure 2 4 := by
      have hcont : Continuous fun η : StratSample 2 0 4 ↦ (16 : ℝ)⁻¹ * ∑ c : gridFinset 2 0 4,
          zPoly (δ1 c.1) (δ2 c.1) (δ0 c.1) b (η c) :=
        continuous_const.mul (continuous_sum_finset Finset.univ _ fun c _ ↦
          (show Continuous (zPoly (δ1 c.1) (δ2 c.1) (δ0 c.1) b) by
            change Continuous fun u : Fin 2 → ℝ ↦ _; dsimp [zPoly]; fun_prop).comp
            (continuous_apply c))
      rw [variance_const_add hcont.aestronglyMeasurable, variance_const_mul, stratMeasure_def,
        show (fun η : StratSample 2 0 4 ↦ ∑ c : gridFinset 2 0 4,
          zPoly (δ1 c.1) (δ2 c.1) (δ0 c.1) b (η c)) = ∑ c : gridFinset 2 0 4,
            fun η ↦ zPoly (δ1 c.1) (δ2 c.1) (δ0 c.1) b (η c) from by ext η; simp,
        ProbabilityTheory.variance_sum_pi (μ := fun _ : gridFinset 2 0 4 ↦ cellUniformMeasure 2 4)
          (X := fun c ↦ zPoly (δ1 c.1) (δ2 c.1) (δ0 c.1) b) (fun _ ↦ zPoly_memLp _ _ _ _)]
      refine congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_)
      let pq : Fin 5 → ℕ × ℕ := ![(2, 0), (0, 2), (0, 0), (1, 1), (3, 1)]
      have hm : (∫ u, zPoly (δ1 c.1) (δ2 c.1) (δ0 c.1) b u ∂cellUniformMeasure 2 4) = 0 := by
        rw [show zPoly (δ1 c.1) (δ2 c.1) (δ0 c.1) b = fun u ↦ ∑ i : Fin 5,
            ![δ1 c.1, δ2 c.1, δ0 c.1, b, 1] i * (u 0 ^ (pq i).1 * u 1 ^ (pq i).2) from
          funext fun u ↦ by simp [Fin.sum_univ_five, zPoly, pq], zPoly_int5]
        simp [Fin.sum_univ_five, pq, momentD_zero, momentD_of_odd 4 odd_one, δ0]; ring
      rw [variance_eq_integral (zPoly_memLp _ _ _ _).aemeasurable, hm]; simp
    have hsq_lt a1 a2 a0 : ∫ u, zPoly a1 a2 a0 0 u ^ 2 ∂cellUniformMeasure 2 4 <
        ∫ u, zPoly a1 a2 a0 (1 / 8) u ^ 2 ∂cellUniformMeasure 2 4 := by
      let qv : Fin 5 → ℕ × ℕ := ![(2, 2), (4, 2), (3, 1), (1, 3), (1, 1)]
      have hsub := (integral_sub (zPoly_memLp a1 a2 a0 (1 / 8)).integrable_sq
        (zPoly_memLp a1 a2 a0 0).integrable_sq).symm
      rw [show (fun u ↦ zPoly a1 a2 a0 (1 / 8) u ^ 2 - zPoly a1 a2 a0 0 u ^ 2) = fun u ↦
          ∑ i : Fin 5, ![(1 / 64 : ℝ), 1 / 4, a1 / 4, a2 / 4, a0 / 4] i *
            (u 0 ^ (qv i).1 * u 1 ^ (qv i).2) from
        funext fun u ↦ by simp [Fin.sum_univ_five, zPoly, qv]; ring, zPoly_int5] at hsub
      simp only [qv, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, momentD_of_odd 4 odd_one, momentD_of_odd 4 (by decide : Odd 3),
        mul_zero, add_zero] at hsub
      have h2 : 0 < momentD 4 2 := by
        rw [momentD_def, ite_eq_left_iff.mpr fun h ↦ absurd even_two h]; positivity
      have h4 : 0 < momentD 4 4 := by
        rw [momentD_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide : Even 4) h]; positivity
      nlinarith [mul_pos h2 h2, mul_pos h4 h2]
    have hne : (Finset.univ : Finset (gridFinset 2 0 4)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_univ, Fintype.card_coe, card_gridFinset (by omega)]
      norm_num
    change variance (estMainWith 4 4 _ f) _ ≠ variance (estMainWith 4 4 _ f) _
    rw [hD_eq true, hD_eq false, hest true, hest false]
    simp only [↓reduceIte, Bool.false_eq_true, hvar 0, hvar (1 / 8)]
    exact ne_of_lt (mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun c _ ↦ (hsq_lt _ _ _).le)
      ⟨hne.choose, hne.choose_spec, hsq_lt _ _ _⟩) (by positivity))

/-- **Erratum for Proposition 1 (`prop:Rs`, `eq:cond_g`)**. -/
theorem erratum_prop_Rs_product_decay :
    let g : (Fin 2 → ℝ) → ℝ := fun x ↦ x 1 / (1 + x 0 ^ 2) * Real.exp (-(x 1 ^ 2 * (1 + x 0 ^ 2)))
    ContDiff ℝ 1 g ∧ Integrable g volume ∧ (∀ α : MultiIndex 2, α.degree ≤ 1 → ∀ c : ℝ, 0 < c →
      Tendsto (fun x : Fin 2 → ℝ ↦ |partialDeriv α g x| * (|x 0| * |x 1|) ^ c)
        (cobounded (Fin 2 → ℝ)) (𝓝 0)) ∧ ¬ IsVanishingCr 1 (transIntegrand 1 g) := by
  intro g
  have htop : ContDiff ℝ ⊤ g :=
    let ha := contDiff_const.add ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2)
    by simpa [g, div_eq_mul_inv] using ((contDiff_apply ℝ _ 1).mul (ha.inv fun _ ↦
      by positivity)).mul (((contDiff_apply ℝ _ 1).pow 2).mul ha).neg.exp
  refine ⟨htop.of_le le_top,
    ((MeasureTheory.volume_preserving_finTwoArrow ℝ).integrable_comp_of_integrable
      (integrable_inv_one_add_sq.mul_prod (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ))
        (by norm_num)))).mono' htop.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_), ?_, ?_⟩
  · have ha0 : (0 : ℝ) < 1 + x 0 ^ 2 := by positivity
    have h1 : |x 1| ≤ Real.exp (x 1 ^ 2 / 2) :=
      (by nlinarith [sq_abs (x 1)] : |x 1| ≤ x 1 ^ 2 / 2 + 1).trans (Real.add_one_le_exp _)
    have h2 : Real.exp (-(x 1 ^ 2 * (1 + x 0 ^ 2))) ≤
        (Real.exp (x 1 ^ 2 / 2))⁻¹ * Real.exp (-(1 * 2⁻¹ : ℝ) * x 1 ^ 2) := by
      rw [← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    simp only [g, Function.comp_apply, Real.norm_eq_abs, MeasurableEquiv.finTwoArrow_apply,
      abs_mul, abs_inv, abs_of_pos ha0, abs_of_pos (Real.exp_pos _), div_eq_mul_inv]
    rw [mul_comm |x 1| _, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)).trans_eq
        (by rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]))
      (inv_nonneg.mpr ha0.le)
  · intro α hα c hc
    have hds x (i : Fin 2) {d : ℝ} (hd : HasDerivAt (fun t : ℝ ↦ g (x + t • Pi.single i 1)) d 0) :
        partialDeriv (Pi.single i 1) g x = d := by
      have hc0 := (htop.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((((hasDerivAt_id' 0).smul_const (Pi.single i 1 : Fin 2 → ℝ)).const_add x).congr_deriv
          (one_smul _ _))
      simp only [zero_smul, add_zero] at hc0; rw [pd1]; exact hc0.deriv.symm.trans hd.deriv
    have hpd_le x : |partialDeriv α g x| ≤ ((1 + 3 * (x 1 ^ 2 * (1 + x 0 ^ 2)) +
        (x 1 ^ 2 * (1 + x 0 ^ 2)) ^ 2) / (1 + x 0 ^ 2)) *
        Real.exp (-(x 1 ^ 2 * (1 + x 0 ^ 2))) := by
      set a := 1 + x 0 ^ 2; set E := x 1 ^ 2 * a
      have ha0 : 0 < a := by positivity
      have ha1 : 1 ≤ a := by linarith [sq_nonneg (x 0)]
      have hE0 : 0 ≤ E := mul_nonneg (sq_nonneg _) ha0.le
      have h1E : |x 1| ≤ 1 + E := by
        nlinarith [sq_abs (x 1), le_mul_of_one_le_right (sq_nonneg (x 1)) ha1]
      have hdeg : α 0 + α 1 ≤ 1 := by simpa [MultiIndex.degree_def, Fin.sum_univ_two] using hα
      have ⟨ha0b, ha1b⟩ : α 0 ≤ 1 ∧ α 1 ≤ 1 := by omega
      have hal : α = 0 ∨ α = Pi.single 0 1 ∨ α = Pi.single 1 1 := by
        interval_cases h0 : α 0 <;> interval_cases h1 : α 1 <;>
          [left; (right; right); (right; left); omega] <;> (ext i; fin_cases i <;> simp [h0, h1])
      rcases hal with rfl | rfl | rfl
      · rw [partialDeriv_zero, abs_mul, abs_div, abs_of_pos ha0, abs_of_pos (Real.exp_pos _)]
        gcongr; nlinarith [h1E, hE0, sq_nonneg E]
      · rw [hds x 0 (d := -(2 * x 0 / a) * (x 1 * (1 + E) / a) * Real.exp (-E)) <|
          let ha : HasDerivAt (fun t : ℝ ↦ 1 + (x 0 + t) ^ 2) (2 * x 0) 0 := by
            simpa using (((hasDerivAt_id' 0).const_add (x 0)).pow 2).const_add 1
          ((((ha.inv (by simpa using ha0.ne')).const_mul (x 1)).mul ((ha.const_mul
            (x 1 ^ 2)).neg.exp)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
              simp [g, div_eq_mul_inv])).congr_deriv (by
              simp only [Pi.neg_apply, Pi.inv_apply, add_zero]; dsimp [E]
              field_simp [ha0.ne']; ring)]
        simp only [abs_mul, abs_neg, abs_div, abs_of_pos ha0, abs_of_pos (Real.exp_pos _),
          abs_of_pos (by positivity : 0 < 1 + E)]
        have h2x0 : |2| * |x 0| / a ≤ 1 := (div_le_one ha0).mpr <| by
          rw [← abs_mul, abs_mul, abs_two]; linarith [sq_nonneg (|x 0| - 1), sq_abs (x 0)]
        exact mul_le_mul_of_nonneg_right ((mul_le_mul h2x0 (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1E (by positivity)) ha0.le) (by positivity)
          zero_le_one).trans <| by rw [one_mul]; gcongr; nlinarith [hE0, sq_nonneg E])
          (Real.exp_pos _).le
      · rw [hds x 1 (d := (1 - 2 * E) / a * Real.exp (-E)) <|
          (((((hasDerivAt_id' 0).const_add (x 1)).div_const a).mul ((((hasDerivAt_id'
            0).const_add (x 1)).fun_pow 2 |>.mul_const a).neg.exp)).congr_of_eventuallyEq
              (Eventually.of_forall fun t ↦ by simp [g, a])).congr_deriv (by
              simp only [Pi.neg_apply, add_zero, mul_one]; dsimp [E]; field_simp [ha0.ne']; ring)]
        rw [abs_mul, abs_div, abs_of_pos ha0, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_)
          ha0.le) (Real.exp_pos _).le
        rw [abs_one, abs_of_nonneg (by positivity : 0 ≤ 2 * E)]; nlinarith [hE0, sq_nonneg E]
    let M : ℕ := ⌈c⌉₊; let K : ℝ := 10 * (1 + (2 : ℝ) ^ (M + 2) * ((M + 2)! : ℝ))
    have hdom x : |partialDeriv α g x| * (|x 0| * |x 1|) ^ c ≤ (2 * K) * (1 + ‖x‖ ^ 2)⁻¹ := by
      set a := 1 + x 0 ^ 2; set E := x 1 ^ 2 * a
      have ha1 : 1 ≤ a := by linarith [sq_nonneg (x 0)]
      have hE0 : 0 ≤ E := mul_nonneg (sq_nonneg _) (by positivity)
      have hpc : (|x 0| * |x 1|) ^ c ≤ 1 + E ^ M := by
        by_cases hp1 : |x 0| * |x 1| ≤ 1
        · exact (Real.rpow_le_one (by positivity) hp1 hc.le).trans
            (by linarith [pow_nonneg hE0 M])
        · have hp2 : (|x 0| * |x 1|) ^ 2 ≤ E := by
            rw [mul_pow, sq_abs, sq_abs, mul_comm (x 0 ^ 2)]
            exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (x 0)]) (sq_nonneg _)
          refine (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hp1) (by
            have := Nat.le_ceil c; exact_mod_cast (by linarith : c ≤ 2 * (M : ℝ)))).trans ?_
          rw [Real.rpow_natCast, mul_comm 2 M, pow_mul']
          exact (pow_le_pow_left₀ (sq_nonneg _) hp2 M).trans (by linarith)
      have hpoly : (1 + 3 * E + E ^ 2) * (1 + E ^ M) ≤ 10 * (1 + E ^ (M + 2)) := by
        by_cases hE1 : E ≤ 1
        · have := pow_le_one₀ hE0 hE1 (n := M); nlinarith [pow_nonneg hE0 (M + 2)]
        · have h1E := le_of_not_ge hE1; have := one_le_pow₀ (n := 2) h1E
          have := one_le_pow₀ (n := M) h1E; rw [pow_add]; nlinarith [mul_le_mul
            (by nlinarith : 1 + 3 * E + E ^ 2 ≤ 5 * E ^ 2)
            (by linarith : 1 + E ^ M ≤ 2 * E ^ M) (by positivity) (by positivity)]
      have hexp : (1 + E ^ (M + 2)) * Real.exp (-E) ≤
          (1 + (2 : ℝ) ^ (M + 2) * ((M + 2)! : ℝ)) * Real.exp (-E / 2) := by
        have hfac := Real.pow_div_factorial_le_exp (E / 2) (by linarith) (M + 2)
        rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hfac
        refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans_eq
          (by rw [mul_assoc, ← Real.exp_add, show E / 2 + -E = -E / 2 by ring])
        nlinarith [Real.one_le_exp (by linarith : 0 ≤ E / 2)]
      have htail : Real.exp (-E / 2) / a ≤ 2 * (1 + ‖x‖ ^ 2)⁻¹ := by
        have hnx : ‖x‖ ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := (pow_le_pow_left₀ (norm_nonneg x)
          ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ Real.abs_le_sqrt
            (by fin_cases i <;> simp [sq_nonneg])) 2).trans_eq (Real.sq_sqrt (by positivity))
        have hle : (1 + ‖x‖ ^ 2) / 2 ≤ a * Real.exp (E / 2) := by
          nlinarith [Real.add_one_le_exp (E / 2), le_mul_of_one_le_right (sq_nonneg (x 1)) ha1]
        rw [show -E / 2 = -(E / 2) by ring, Real.exp_neg, div_eq_mul_inv, ← mul_inv, mul_comm]
        simpa [inv_div, div_eq_mul_inv, mul_comm] using inv_anti₀ (by positivity) hle
      have h1 : (1 + 3 * E + E ^ 2) * (1 + E ^ M) * Real.exp (-E) ≤ K * Real.exp (-E / 2) := by
        have := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-E)).le
        have := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 10); dsimp [K]; linarith
      exact (((mul_le_mul (hpd_le x) hpc (by positivity) (by positivity)).trans_eq (by
        ring : _ = ((1 + 3 * E + E ^ 2) * (1 + E ^ M)) * Real.exp (-E) / a)).trans
        (div_le_div_of_nonneg_right h1 (by positivity))).trans <| by
          rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left htail (by positivity)).trans_eq
            (by ring)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop
        ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp
          (tendsto_norm_atTop_iff_cobounded.mpr tendsto_id)))).const_mul (2 * K))
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall hdom)
  · intro hvan; obtain ⟨hcd, hfront⟩ := isVanishingCr_iff.mp hvan
    have hu0 : (![0, 1 / 2] : Fin 2 → ℝ) ∈ QMC.unitCube 2 := by
      rw [QMC.unitCube_def]; intro i _; fin_cases i <;> norm_num
    have hzero := hfront (Pi.single 1 1) (MultiIndex.degree_single 1 1).le ![0, 1 / 2]
      ((mem_frontier_unitCube_iff hu0).mpr ⟨0, Or.inl rfl⟩)
    have htend0 : Tendsto (fun t : ℝ ↦
        partialDerivCube (Pi.single 1 1) (transIntegrand 1 g) ![t, 1 / 2]) (𝓝[>] 0) (𝓝 0) :=
      (hzero ▸ ((continuousOn_partialDerivCube hcd
        (MultiIndex.degree_single 1 1).le) ![0, 1 / 2] hu0).tendsto).comp
        (tendsto_nhdsWithin_iff.mpr ⟨((continuous_pi fun i ↦ by fin_cases i <;>
          [exact continuous_id; exact continuous_const]).continuousAt.tendsto).mono_left
            nhdsWithin_le_nhds, Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ by
              rw [QMC.unitCube_def]; intro i _; fin_cases i <;>
                [exact ⟨ht.1.le, ht.2.le⟩; norm_num]⟩)
    refine absurd (ge_of_tendsto (b := 64) htend0 ?_) (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmi : (![t, 1 / 2] : Fin 2 → ℝ) ∈ interior (QMC.unitCube 2) :=
      mem_interior_unitCube_iff.mpr fun i ↦ by fin_cases i <;> [exact ht; (simp; norm_num)]
    have hda : DifferentiableAt ℝ (transIntegrand 1 g) ![t, 1 / 2] :=
      (hcd.differentiableOn (by simp) _ (interior_subset hmi)).differentiableAt
        (mem_of_superset (isOpen_interior.mem_nhds hmi) interior_subset)
    have hev : (transIntegrand 1 g ∘ fun y ↦ ![t, y]) =ᶠ[𝓝 (1 / 2 : ℝ)] fun y ↦
        (studentJac1D 1 t / (1 + studentMap1D 1 t ^ 2)) * (studentMap1D 1 y * studentJac1D 1 y *
          Real.exp (-(studentMap1D 1 y ^ 2 * (1 + studentMap1D 1 t ^ 2)))) := by
      filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)] with y hy
      rw [Function.comp_apply, transIntegrand_of_mem_interior 1 g
        (mem_interior_unitCube_iff.mpr fun i ↦ by fin_cases i <;> simp [ht, hy])]
      simp only [g, studentMap_apply, studentJac_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    have hdm := hasDerivAt_studentMap1D 1 (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)
    have hd_prod := (((hdm.fun_mul (((contDiffOn_studentJac1D 1).differentiableOn (by simp) _
      (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)).differentiableAt
        (isOpen_Ioo.mem_nhds (by norm_num))).hasDerivAt).fun_mul
      (((hdm.fun_pow 2).mul_const _).fun_neg.exp)).const_mul
        (studentJac1D 1 t / (1 + studentMap1D 1 t ^ 2))).congr_of_eventuallyEq hev
    have hγd : HasDerivAt (fun y ↦ ![t, y]) (Pi.single 1 (1 : ℝ)) (1 / 2) :=
      (((((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).smul_const
        (Pi.single 1 (1 : ℝ))).const_add ![t, 1 / 2]).congr_deriv
          (one_smul _ _)).congr_of_eventuallyEq <| Eventually.of_forall
            fun y ↦ by ext i; fin_cases i <;> simp
    have hdeq : partialDerivCube (Pi.single 1 1) (transIntegrand 1 g) ![t, 1 / 2] =
        64 * studentJac1D 1 t / (1 + studentMap1D 1 t ^ 2) := by
      rw [pdc1 1 hcd (interior_subset hmi),
        fderivWithin_eq_fderiv (uniqueDiffOn_unitCube _ (interior_subset hmi)) hda,
        ← (hda.hasFDerivAt.comp_hasDerivAt (1 / 2) hγd).deriv, hd_prod.deriv,
        show studentMap1D 1 (1 / 2) = 0 by simp [studentMap1D_apply],
        show studentJac1D 1 (1 / 2) = 8 by simp [studentJac1D_apply]; norm_num]; simp; ring
    have h1 : 1 ≤ studentJac1D 1 t / (1 + studentMap1D 1 t ^ 2) :=
        (one_le_div (by positivity : 0 < 1 + studentMap1D 1 t ^ 2)).mpr <| by
      simp only [studentJac1D_apply, studentMap1D_apply, Real.rpow_one,
        show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two, div_pow, mul_pow, one_mul]
      linarith [(one_le_div (mul_pos ht.1 (sub_pos.mpr ht.2))).mpr
        (by nlinarith [ht.1, ht.2] : t * (1 - t) ≤ 2)]
    rw [hdeq, mul_div_assoc]; linarith

end Papers.arxiv_2210_01554
