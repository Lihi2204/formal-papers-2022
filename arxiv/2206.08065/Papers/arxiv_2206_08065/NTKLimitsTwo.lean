module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Favaro, Sandra Fortini, Stefano
   Peluchetti, "Large-width asymptotics for ReLU neural networks with $\alpha$-Stable
   initializations", arXiv:2206.08065 (v3), https://arxiv.org/abs/2206.08065. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08065.NTKLimitsOne
import PaperLib.Probability.CentralLimitTheorem.MultivariateStableAttraction
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Distributions.Stable.Asymptotics

/-!
# Second-Layer NTK Stable Limit (`grad_asy_2`)

This module proves Lemma `grad_asy_2` (`FFP_ntk.tex`, lines 755–867, `\eqref{spectral2}` with
Erratum #1b/#2 corrected leading constant `C_α / (2 * C_{α/2})`), establishing weak convergence of
`rescaledNTKTwo α m X ((init m).W0 ω)` to
`multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X)` and almost-sure positive
semi-definiteness of the limiting law.

## Main declarations

* `Papers.arxiv_2206_08065.hasMultivariateStableTail_ntkTwo`: polar `(α / 2)`-stable tail
  asymptotic of the single-neuron second-layer NTK matrix `reluOuterMat X w₀`.
* `Papers.arxiv_2206_08065.grad_asy_2`: Lemma `grad_asy_2`, weak convergence of `rescaledNTKTwo`.
* `Papers.arxiv_2206_08065.ae_posSemidef_multivariateStableMeasure_two`: almost-sure positive
  semi-definiteness of `multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X)`.

## Source correspondence

* Section 3.1 (`\eqref{spectral2}`) and Appendix B.2 (`\label{grad_asy_2}`, lines 755–867):
  `hasMultivariateStableTail_ntkTwo`, `grad_asy_2`, `ae_posSemidef_multivariateStableMeasure_two`.

## Formalization Notes

* Equation `\eqref{spectral2}` (`grad_asy_2`) prints `C_{α/2}` instead of `C_α / (2 * C_{α/2})`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08065

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal
open scoped RealInnerProductSpace Topology

/-! ### Geometric Bounds and Axis-Cone Decomposition for `reluOuterMat` -/

private lemma reluOuterMat_norm_le {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ) :
    ‖reluOuterMat X (WithLp.toLp 2 v)‖ ≤
      (1 + ∑ j : Fin k, ‖X j‖ ^ 2) * ∑ i : Fin d, (v i) ^ 2 := by
  rw [norm_reluOuterMat]
  have hsum : ∑ j : Fin k, (relu ⟪WithLp.toLp 2 v, X j⟫_ℝ) ^ 2 ≤
      (∑ j : Fin k, ‖X j‖ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsq : (relu ⟪WithLp.toLp 2 v, X j⟫_ℝ) ^ 2 ≤ ⟪WithLp.toLp 2 v, X j⟫_ℝ ^ 2 := by
      rw [relu_eq_max]
      rcases le_or_gt ⟪WithLp.toLp 2 v, X j⟫_ℝ 0 with h | h
      · simp [max_eq_right h, sq_nonneg]
      · simp [max_eq_left h.le]
    refine hsq.trans ?_
    rw [← sq_abs]
    have hcs := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (WithLp.toLp 2 v) (X j)) 2
    exact hcs.trans_eq (by ring)
  have hnorm_v : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin d, (v i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_v] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (by linarith)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private def signBool (s : Bool) : ℝ := if s then 1 else -1

private def axisCone {d : ℕ} (η : ℝ) (i : Fin d) (s : Bool) : Set (Fin d → ℝ) :=
  {v : Fin d → ℝ | 0 < signBool s * v i ∧ ∀ i' : Fin d, i' ≠ i → |v i'| ≤ η * |v i|}

private lemma measurableSet_axisCone {d : ℕ} (η : ℝ) (i : Fin d) (s : Bool) :
    MeasurableSet (axisCone η i s) := by
  have h1 : MeasurableSet {v : Fin d → ℝ | 0 < signBool s * v i} :=
    (isOpen_lt continuous_const (continuous_const.mul (continuous_apply i))).measurableSet
  have h2 : MeasurableSet {v : Fin d → ℝ | ∀ i' : Fin d, i' ≠ i → |v i'| ≤ η * |v i|} := by
    rw [show {v : Fin d → ℝ | ∀ i' : Fin d, i' ≠ i → |v i'| ≤ η * |v i|} =
        ⋂ i' : Fin d, ⋂ (_ : i' ≠ i), {v : Fin d → ℝ | |v i'| ≤ η * |v i|} by
      ext v; simp]
    refine MeasurableSet.iInter fun i' ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (isClosed_le (continuous_abs.comp (continuous_apply i'))
      (continuous_const.mul (continuous_abs.comp (continuous_apply i)))).measurableSet
  exact h1.inter h2

private lemma pairwiseDisjoint_axisCone {d : ℕ} {η : ℝ} (hη : 0 ≤ η) (hη1 : η < 1) :
    Pairwise (Function.onFun Disjoint (fun p : Fin d × Bool ↦ axisCone η p.1 p.2)) := by
  rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  intro v hv₁ hv₂
  by_cases hi : i₁ = i₂
  · subst hi
    have hs : s₁ ≠ s₂ := fun h ↦ hne (Prod.ext rfl h)
    cases s₁ <;> cases s₂
    · exact hs rfl
    · have h1 : v i₁ < 0 := by simpa [signBool] using hv₁.1
      have h2 : 0 < v i₁ := by simpa [signBool] using hv₂.1
      linarith
    · have h1 : 0 < v i₁ := by simpa [signBool] using hv₁.1
      have h2 : v i₁ < 0 := by simpa [signBool] using hv₂.1
      linarith
    · exact hs rfl
  · have h12 := hv₁.2 i₂ (Ne.symm hi)
    have h21 := hv₂.2 i₁ hi
    have hpos1 : 0 < |v i₁| := abs_pos.mpr (fun h0 ↦ by
      have := hv₁.1; rw [h0, mul_zero] at this; exact lt_irrefl 0 this)
    have hle : |v i₁| ≤ (η * η) * |v i₁| := by
      calc |v i₁| ≤ η * |v i₂| := h21
        _ ≤ η * (η * |v i₁|) := mul_le_mul_of_nonneg_left h12 hη
        _ = (η * η) * |v i₁| := by ring
    have hsq : η * η < 1 := by nlinarith
    nlinarith

private lemma signBool_mul_eq_abs {s : Bool} {y : ℝ} (h : 0 < signBool s * y) :
    signBool s * y = |y| := by
  cases s
  · have hy : y < 0 := by simpa [signBool] using h
    simp [signBool, abs_of_neg hy]
  · have hy : 0 < y := by simpa [signBool] using h
    simp [signBool, abs_of_pos hy]

private lemma dist_inv_smul_toLp_eVec_le {d : ℕ} {η : ℝ} (hη : 0 ≤ η) {i : Fin d} {s : Bool}
    {v : Fin d → ℝ} (hv : v ∈ axisCone η i s) :
    dist ((|v i|)⁻¹ • WithLp.toLp 2 v) (signBool s • EuclideanSpace.single i (1 : ℝ)) ≤
      Real.sqrt d * η := by
  have hvi_ne : v i ≠ 0 := fun h0 ↦ by
    have := hv.1; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  have ht_pos : 0 < |v i| := abs_pos.mpr hvi_ne
  have hvi_eq : (|v i|)⁻¹ * v i = signBool s := by
    cases s
    · have hneg : v i < 0 := by simpa [signBool] using hv.1
      simp [signBool, abs_of_neg hneg, inv_mul_cancel₀ hneg.ne]
    · have hpos : 0 < v i := by simpa [signBool] using hv.1
      simp [signBool, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  rw [dist_eq_norm, PiLp.norm_eq_of_L2]
  have hsum : (∑ i' : Fin d,
      ‖((|v i|)⁻¹ • WithLp.toLp 2 v -
        signBool s • EuclideanSpace.single i (1 : ℝ)).ofLp i'‖ ^ 2) ≤
      (d : ℝ) * η ^ 2 := by
    refine (Finset.sum_le_sum fun i' _ ↦ ?_).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul] : (∑ _ : Fin d, η ^ 2) = (d : ℝ) * η ^ 2)
    by_cases hi' : i' = i
    · subst hi'
      simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hvi_eq, sq_nonneg]
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ne_eq, hi', not_false_eq_true,
        PiLp.single_eq_of_ne, mul_zero, sub_zero, norm_mul, norm_inv, Real.norm_eq_abs, abs_abs]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [inv_mul_le_iff₀ ht_pos, mul_comm |v i| η]
      exact hv.2 i' hi'
  refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hη]

private lemma tendsto_nat_mul_pos_sqrt_sign {α c : ℝ} (hα : α ∈ Set.Ioo 0 2) (hc : 0 < c)
    (s : Bool) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) *
        (TauCeti.Probability.stableMeasure α 0 1 0).real
          {y : ℝ | Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * c) < signBool s * y})
      atTop (𝓝 ((twoSidedStableTailConst α / 2) * c ^ (-(α / 2)))) := by
  have hα2 : 0 < α / 2 := half_pos hα.1
  have hcomp_r : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / (α / 2)))) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hα2)).comp tendsto_natCast_atTop_atTop
  have hbase : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) ^ (1 / (α / 2))) ^ (α / 2) *
        (TauCeti.Probability.stableMeasure α 0 1 0).real
          {y : ℝ | Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * c) < signBool s * y})
      atTop (𝓝 ((twoSidedStableTailConst α / 2) * c ^ (-(α / 2)))) := by
    cases s
    · simpa only [signBool, Bool.false_eq_true, ↓reduceIte, neg_one_mul, Function.comp_def] using
        (tendsto_rpow_mul_stableMeasure_neg_sqrt_const hα hc).comp hcomp_r
    · simpa only [signBool, ↓reduceIte, one_mul, Function.comp_def] using
        (tendsto_rpow_mul_stableMeasure_pos_sqrt_const hα hc).comp hcomp_r
  refine hbase.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow_n : ((n : ℝ) ^ (1 / (α / 2))) ^ (α / 2) = n := by
    rw [← Real.rpow_mul hn_pos.le, one_div_mul_cancel hα2.ne', Real.rpow_one]
  rw [hpow_n]

private lemma tendsto_nat_mul_two_coord_tail_zero {d : ℕ} {α x c₀ : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (hx : 0 < x) (hc₀ : 0 < c₀) {i₀ i₁ : Fin d} (hne : i₀ ≠ i₁) :
    let πd := Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.stableMeasure α 0 1 0)
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) *
        πd.real {v : Fin d → ℝ |
          Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) < |v i₀| ∧
          Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) < |v i₁|})
      atTop (𝓝 0) := by
  intro πd
  let σS := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure σS :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) ⟨hα.1, hα.2.le⟩
      (by norm_num) 1 0
  have hindep : (fun v : Fin d → ℝ ↦ v i₀) ⟂ᵢ[πd] (fun v : Fin d → ℝ ↦ v i₁) :=
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin d ↦ σS)
      (X := fun _ y ↦ y) fun _ ↦ aemeasurable_id).indepFun hne
  have hcomp_r : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / (α / 2)))) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr (half_pos hα.1))).comp tendsto_natCast_atTop_atTop
  have h1 := (tendsto_rpow_mul_stableMeasure_abs_gt_sqrt_const hα (mul_pos hx hc₀)).comp hcomp_r
  have h2 := (tendsto_stableMeasure_abs_gt_sqrt_zero hα (mul_pos hx hc₀)).comp hcomp_r
  have hprod := h1.mul h2
  rw [mul_zero] at hprod
  refine hprod.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow_n : ((n : ℝ) ^ (1 / (α / 2))) ^ (α / 2) = n := by
    rw [← Real.rpow_mul hn_pos.le, one_div_mul_cancel (half_pos hα.1).ne', Real.rpow_one]
  dsimp only [Function.comp_apply]
  rw [hpow_n, mul_assoc]
  congr 1
  let Bset : Set ℝ := {y : ℝ | Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) < |y|}
  have hBm : MeasurableSet Bset := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hinter :
      {v : Fin d → ℝ | Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) < |v i₀| ∧
        Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) < |v i₁|} =
      ((fun v : Fin d → ℝ ↦ v i₀) ⁻¹' Bset) ∩ ((fun v : Fin d → ℝ ↦ v i₁) ⁻¹' Bset) := rfl
  have hlaw : ∀ i : Fin d, πd.map (fun v : Fin d → ℝ ↦ v i) = σS := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ σS) i).map_eq
  have hm : ∀ i : Fin d, πd ((fun v : Fin d → ℝ ↦ v i) ⁻¹' Bset) = σS Bset := fun i ↦ by
    rw [← Measure.map_apply (measurable_pi_apply i) hBm, hlaw i]
  have hpi_eq :
      πd.real (((fun v : Fin d → ℝ ↦ v i₀) ⁻¹' Bset) ∩
        ((fun v : Fin d → ℝ ↦ v i₁) ⁻¹' Bset)) =
      σS.real Bset * σS.real Bset := by
    rw [measureReal_def, hindep.measure_inter_preimage_eq_mul _ _ hBm hBm,
      hm i₀, hm i₁, ENNReal.toReal_mul, ← measureReal_def]
  rw [hinter, hpi_eq]

private lemma tendsto_nat_mul_axisBox {d : ℕ} {α x a η : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (hx : 0 < x) (ha : 0 < a) (hη : 0 < η) (i : Fin d) (s : Bool) :
    let σS := TauCeti.Probability.stableMeasure α 0 1 0
    let πd := Measure.pi (fun _ : Fin d ↦ σS)
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) *
        πd.real {v : Fin d → ℝ |
          Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / a)) < signBool s * v i ∧
          ∀ i' : Fin d, i' ≠ i → |v i'| ≤ η * Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / a))})
      atTop (𝓝 ((twoSidedStableTailConst α / 2) * (x / a) ^ (-(α / 2)))) := by
  intro σS πd
  let _ : IsProbabilityMeasure σS :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) ⟨hα.1, hα.2.le⟩
      (by norm_num) 1 0
  have hcomp_r : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / (α / 2)))) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr (half_pos hα.1))).comp tendsto_natCast_atTop_atTop
  have hhead := tendsto_nat_mul_pos_sqrt_sign hα (div_pos hx ha) s
  have htail : Tendsto
      (fun n : ℕ ↦ ∏ _i' ∈ Finset.univ.erase i,
        σS.real {y : ℝ | |y| ≤ Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * η ^ 2 / a))})
      atTop (𝓝 1) := by
    have h1 := (tendsto_stableMeasure_abs_le_sqrt_one hα
      (div_pos (mul_pos hx (sq_pos_of_pos hη)) ha)).comp hcomp_r
    simpa using tendsto_finsetProd (Finset.univ.erase i) fun _ _ ↦ h1
  have hprod := hhead.mul htail
  rw [mul_one] at hprod
  refine hprod.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [mul_assoc]
  congr 1
  let Aset : Set ℝ := {y : ℝ | Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / a)) < signBool s * y}
  let Bset : Set ℝ :=
    {y : ℝ | |y| ≤ Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * η ^ 2 / a))}
  have hB_eq : Bset =
      {y : ℝ | |y| ≤ η * Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / a))} := by
    ext y
    simp only [Bset, Set.mem_ofPred_eq]
    have hsq : Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * η ^ 2 / a)) =
        η * Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / a)) := by
      rw [show (n : ℝ) ^ (1 / (α / 2)) * (x * η ^ 2 / a) =
          η ^ 2 * ((n : ℝ) ^ (1 / (α / 2)) * (x / a)) by ring,
        Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη.le]
    rw [hsq]
  have hpi_set :
      {v : Fin d → ℝ |
        Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / a)) < signBool s * v i ∧
        ∀ i' : Fin d, i' ≠ i → |v i'| ≤ η * Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / a))} =
      Set.univ.pi (fun j : Fin d ↦ if j = i then Aset else Bset) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨hi_mem, hrest⟩ j
      by_cases hj : j = i
      · subst hj; simpa [Aset] using hi_mem
      · simp only [hj, ↓reduceIte, hB_eq, Set.mem_ofPred_eq]
        exact hrest j hj
    · intro hall
      refine ⟨by simpa [Aset] using hall i, fun i' hi' ↦ ?_⟩
      simpa [hi', hB_eq] using hall i'
  have hpi_real : πd.real (Set.univ.pi fun j : Fin d ↦ if j = i then Aset else Bset) =
      σS.real Aset * ∏ _i' ∈ Finset.univ.erase i, σS.real Bset := by
    rw [measureReal_def, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ (fun j : Fin d ↦ σS (if j = i then Aset else Bset))
        (Finset.mem_univ i), ENNReal.toReal_mul, ENNReal.toReal_prod]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte, measureReal_def]
  rw [hpi_set, hpi_real]

private lemma tail_div_rpow_eq {α x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    (twoSidedStableTailConst α / 2) * (x / a) ^ (-(α / 2)) =
      (twoSidedStableTailConst α / 2) * x ^ (-(α / 2)) * a ^ (α / 2) := by
  rw [Real.div_rpow hx.le ha.le, Real.rpow_neg hx.le, Real.rpow_neg ha.le,
    div_inv_eq_mul, ← Real.rpow_neg hx.le]
  ring

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (B : Set α) :
    (∑ i ∈ s, μ i) B = ∑ i ∈ s, μ i B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### Lemma `grad_asy_2` -/

/-- Polar `(α / 2)`-stable tail property for the single-neuron second-layer NTK matrix
`reluOuterMat X v` under `canonicalFirstLayerLaw α d`. -/
theorem hasMultivariateStableTail_ntkTwo {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    HasMultivariateStableTail
      ((canonicalFirstLayerLaw α d).map (reluOuterMat X)) (α / 2)
      (ntkSpectralMeasureTwo α X) := by
  have hα2 : α / 2 ∈ Set.Ioo 0 1 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  let σS := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure σS :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) ⟨hα.1, hα.2.le⟩
      (by norm_num) 1 0
  let πd : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d ↦ σS)
  let _ : IsProbabilityMeasure πd := inferInstance
  let νw0 : Measure (EuclideanSpace ℝ (Fin d)) := canonicalFirstLayerLaw α d
  let _ : IsProbabilityMeasure νw0 := isProbabilityMeasure_canonicalFirstLayerLaw ⟨hα.1, hα.2.le⟩ d
  let _ : IsProbabilityMeasure (νw0.map (reluOuterMat X)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_reluOuterMat X).aemeasurable).mpr inferInstance
  rw [hasMultivariateStableTail_iff]
  intro x hx B hBm hB
  rcases eq_or_ne d 0 with rfl | hd0
  · have hzero_meas : ntkSpectralMeasureTwo α X = 0 := by
      simp [ntkSpectralMeasureTwo_def]
    have hRHS0 : twoSidedStableTailConst (α / 2) * x ^ (-(α / 2)) *
        (ntkSpectralMeasureTwo α X).real B = 0 := by
      rw [hzero_meas, measureReal_def]; simp
    rw [hRHS0]
    have hev : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) * (νw0.map (reluOuterMat X)).real
          {M : Matrix (Fin k) (Fin k) ℝ |
            (n : ℝ) ^ (1 / (α / 2)) * x < ‖M‖ ∧ (‖M‖⁻¹ • M) ∈ B} = 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hr_pos : 0 < (n : ℝ) ^ (1 / (α / 2)) * x :=
        mul_pos (Real.rpow_pos_of_pos hn_pos _) hx
      have hS_meas : MeasurableSet {M : Matrix (Fin k) (Fin k) ℝ |
          (n : ℝ) ^ (1 / (α / 2)) * x < ‖M‖ ∧ (‖M‖⁻¹ • M) ∈ B} :=
        (isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (hBm.preimage (continuous_norm.measurable.inv.smul measurable_id))
      rw [map_measureReal_apply (measurable_reluOuterMat X) hS_meas]
      have hempty : reluOuterMat X ⁻¹' {M : Matrix (Fin k) (Fin k) ℝ |
          (n : ℝ) ^ (1 / (α / 2)) * x < ‖M‖ ∧ (‖M‖⁻¹ • M) ∈ B} = ∅ := by
        ext v
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hlt
        have hv0 : v = 0 := Subsingleton.elim v 0
        have hM0 : reluOuterMat X v = 0 := by
          rw [hv0, reluOuterMat_def]; ext j j'; simp
        rw [hM0, norm_zero] at hlt
        exact absurd hlt hr_pos.not_gt
      rw [hempty, measureReal_empty, mul_zero]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
    let eVec : Fin d → Bool → EuclideanSpace ℝ (Fin d) := fun i s ↦
      signBool s • EuclideanSpace.single i (1 : ℝ)
    let A : Fin d → Bool → Matrix (Fin k) (Fin k) ℝ := fun i s ↦ reluOuterMat X (eVec i s)
    let Lterm : Fin d × Bool → ℝ := fun p ↦
      (twoSidedStableTailConst α / 2) * x ^ (-(α / 2)) *
        (‖A p.1 p.2‖ ^ (α / 2) * (unitDiracMat (A p.1 p.2)).real B)
    let Ltarget : ℝ := twoSidedStableTailConst (α / 2) * x ^ (-(α / 2)) *
      (ntkSpectralMeasureTwo α X).real B
    have hLtarget_eq : Ltarget = ∑ p : Fin d × Bool, Lterm p := by
      dsimp only [Ltarget, Lterm]
      have hC2 : twoSidedStableTailConst (α / 2) ≠ 0 :=
        (twoSidedStableTailConst_pos ⟨hα2.1, hα2.2.trans one_lt_two⟩).ne'
      have hΓ2_real :
          (ntkSpectralMeasureTwo α X).real B =
            (twoSidedStableTailConst α / (2 * twoSidedStableTailConst (α / 2))) *
              ∑ p : Fin d × Bool,
                ‖A p.1 p.2‖ ^ (α / 2) * (unitDiracMat (A p.1 p.2)).real B := by
        rw [ntkSpectralMeasureTwo_def]
        have hconst_nn : 0 ≤ twoSidedStableTailConst α / (2 * twoSidedStableTailConst (α / 2)) :=
          div_nonneg (twoSidedStableTailConst_pos hα).le
            (mul_nonneg two_pos.le
              (twoSidedStableTailConst_pos ⟨hα2.1, hα2.2.trans one_lt_two⟩).le)
        have hfin_unit : ∀ M : Matrix (Fin k) (Fin k) ℝ,
            (ENNReal.ofReal (‖M‖ ^ (α / 2)) • unitDiracMat M) B ≠ ⊤ := fun M ↦ by
          have := (isAmbientSpectralMeasure_unitDiracMat M).isFiniteMeasure
          rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ B)
        have hfin_i : ∀ i : Fin d,
            (ENNReal.ofReal (‖reluOuterMat X (EuclideanSpace.single i (1 : ℝ))‖ ^ (α / 2)) •
                unitDiracMat (reluOuterMat X (EuclideanSpace.single i (1 : ℝ))) +
              ENNReal.ofReal (‖reluOuterMat X (-EuclideanSpace.single i (1 : ℝ))‖ ^ (α / 2)) •
                unitDiracMat (reluOuterMat X (-EuclideanSpace.single i (1 : ℝ)))) B ≠ ⊤ :=
          fun i ↦ by
            rw [add_apply]
            exact ENNReal.add_ne_top.mpr ⟨hfin_unit _, hfin_unit _⟩
        rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hconst_nn, finset_sum_measure_apply,
          ENNReal.toReal_sum (fun i _ ↦ hfin_i i)]
        congr 1
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpos_nn : 0 ≤ ‖A i true‖ ^ (α / 2) := Real.rpow_nonneg (norm_nonneg _) _
        have hneg_nn : 0 ≤ ‖A i false‖ ^ (α / 2) := Real.rpow_nonneg (norm_nonneg _) _
        have hAe_pos : A i true = reluOuterMat X (EuclideanSpace.single i (1 : ℝ)) := by
          simp [A, eVec, signBool]
        have hAe_neg : A i false = reluOuterMat X (-EuclideanSpace.single i (1 : ℝ)) := by
          simp [A, eVec, signBool]
        rw [← hAe_pos, ← hAe_neg, Fintype.sum_bool, add_apply,
          ENNReal.toReal_add (hfin_unit (A i true)) (hfin_unit (A i false)),
          smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hpos_nn, ENNReal.toReal_ofReal hneg_nn,
          ← measureReal_def, ← measureReal_def]
      rw [hΓ2_real, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hc : twoSidedStableTailConst (α / 2) * x ^ (-(α / 2)) *
          (twoSidedStableTailConst α / (2 * twoSidedStableTailConst (α / 2))) =
          twoSidedStableTailConst α / 2 * x ^ (-(α / 2)) := by
        field_simp [hC2]
      rw [← mul_assoc, hc]
      ring
    have hfront : ∀ p : Fin d × Bool, A p.1 p.2 ≠ 0 →
        ‖A p.1 p.2‖⁻¹ • A p.1 p.2 ∉
          Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : Matrix (Fin k) (Fin k) ℝ) 1 →
            Matrix (Fin k) (Fin k) ℝ) ⁻¹' B) := by
      intro ⟨i, s⟩ hAne hmem
      let u := ‖A i s‖⁻¹ • A i s
      let F := Subtype.val '' frontier
        ((Subtype.val : Metric.sphere (0 : Matrix (Fin k) (Fin k) ℝ) 1 →
          Matrix (Fin k) (Fin k) ℝ) ⁻¹' B)
      have hdir_pos : 0 < Measure.dirac u F :=
        lt_of_lt_of_le (by simp)
          ((by simp : (1 : ℝ≥0∞) ≤ Measure.dirac u {u}).trans
            (measure_mono (Set.singleton_subset_iff.mpr hmem)))
      have hΓ_ge : (ENNReal.ofReal (twoSidedStableTailConst α /
              (2 * twoSidedStableTailConst (α / 2))) *
            ENNReal.ofReal (‖A i s‖ ^ (α / 2))) * Measure.dirac u F ≤
          ntkSpectralMeasureTwo α X F := by
        rw [ntkSpectralMeasureTwo_def, smul_apply, smul_eq_mul, mul_assoc]
        gcongr
        rw [finset_sum_measure_apply]
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i))
        rw [add_apply]
        cases s
        · refine le_add_of_nonneg_of_le zero_le ?_
          have hAe : A i false = reluOuterMat X (-EuclideanSpace.single i (1 : ℝ)) := by
            simp [A, eVec, signBool]
          rw [← hAe, smul_apply, smul_eq_mul, unitDiracMat_of_ne_zero hAne]
        · refine le_add_of_le_of_nonneg ?_ zero_le
          have hAe : A i true = reluOuterMat X (EuclideanSpace.single i (1 : ℝ)) := by
            simp [A, eVec, signBool]
          rw [← hAe, smul_apply, smul_eq_mul, unitDiracMat_of_ne_zero hAne]
      have hpos_prod : 0 < (ENNReal.ofReal (twoSidedStableTailConst α /
          (2 * twoSidedStableTailConst (α / 2))) *
          ENNReal.ofReal (‖A i s‖ ^ (α / 2))) * Measure.dirac u F :=
        ENNReal.mul_pos (ENNReal.mul_pos
          (ENNReal.ofReal_ne_zero_iff.mpr (div_pos (twoSidedStableTailConst_pos hα)
            (mul_pos two_pos (twoSidedStableTailConst_pos ⟨hα2.1, hα2.2.trans one_lt_two⟩))))
          (ENNReal.ofReal_ne_zero_iff.mpr
            (Real.rpow_pos_of_pos (norm_pos_iff.mpr hAne) _))).ne'
          hdir_pos.ne'
      exact hpos_prod.not_ge (hΓ_ge.trans_eq hB)
    rw [Metric.tendsto_atTop]
    intro δ' hδ'
    let Dcard : ℝ := 2 * (d : ℝ)
    have hDcard_pos : 0 < Dcard := mul_pos two_pos hd_pos
    have hDcard_eq : (Finset.univ : Finset (Fin d × Bool)).card = 2 * d := by
      simp [Fintype.card_prod, Fintype.card_bool, mul_comm]
    let Cbase : ℝ := (twoSidedStableTailConst α / 2) * x ^ (-(α / 2))
    have hCbase_pos : 0 < Cbase :=
      mul_pos (div_pos (twoSidedStableTailConst_pos hα) two_pos) (Real.rpow_pos_of_pos hx _)
    let Amax : ℝ := 1 + (Finset.univ : Finset (Fin d × Bool)).sup' Finset.univ_nonempty
      fun p ↦ ‖A p.1 p.2‖ ^ (α / 2)
    have hAmax_pos : 0 < Amax := by
      have : 0 ≤ (Finset.univ : Finset (Fin d × Bool)).sup' Finset.univ_nonempty
          fun p ↦ ‖A p.1 p.2‖ ^ (α / 2) :=
        le_trans (Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.le_sup' (fun p : Fin d × Bool ↦ ‖A p.1 p.2‖ ^ (α / 2))
            (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero hd0⟩, true)))
      linarith
    let Mconst : ℝ := Cbase * Amax
    have hMconst_pos : 0 < Mconst := mul_pos hCbase_pos hAmax_pos
    let τ : ℝ := δ' / (4 * Dcard * Mconst)
    have hτ_pos : 0 < τ := div_pos hδ' (mul_pos (mul_pos (by norm_num) hDcard_pos) hMconst_pos)
    have h_eps_cont1 : Tendsto (fun ε : ℝ ↦ (1 + ε) ^ (α / 2)) (𝓝[>] 0) (𝓝 1) := by
      have h0 : ContinuousAt (fun ε : ℝ ↦ (1 + ε) ^ (α / 2)) 0 :=
        (continuous_const.add continuous_id).continuousAt.rpow_const (Or.inl (by norm_num))
      simpa using h0.continuousWithinAt.tendsto
    have h_eps_cont2 : Tendsto (fun ε : ℝ ↦ (1 - ε) ^ (α / 2)) (𝓝[>] 0) (𝓝 1) := by
      have h0 : ContinuousAt (fun ε : ℝ ↦ (1 - ε) ^ (α / 2)) 0 :=
        (continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inl (by norm_num))
      simpa using h0.continuousWithinAt.tendsto
    have h_eps_cont3 : Tendsto (fun ε : ℝ ↦ ε ^ (α / 2)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ContinuousAt (fun ε : ℝ ↦ ε ^ (α / 2)) 0 :=
        continuousAt_id.rpow_const (Or.inr hα2.1.le)
      simpa [Real.zero_rpow hα2.1.ne'] using h0.continuousWithinAt.tendsto
    have hev_eps : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ε ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
        (1 + ε) ^ (α / 2) - 1 < τ ∧
        1 - (1 - ε) ^ (α / 2) < τ ∧
        ε ^ (α / 2) < τ :=
      (show ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo (0 : ℝ) (1 / 2) from
        Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)).and <|
        ((h_eps_cont1.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + τ))).mono fun _ h ↦ by
          linarith).and <|
        (((h_eps_cont2.eventually (Ioi_mem_nhds (by linarith : 1 - τ < 1))).mono fun _ h ↦ by
          linarith).and <|
        (h_eps_cont3.eventually (Iio_mem_nhds hτ_pos)))
    obtain ⟨ε, ⟨hε_pos, hε_half⟩, hε_up, hε_lo, hε_zero⟩ := hev_eps.exists
    have hρ_exists : ∀ p : Fin d × Bool, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ v : EuclideanSpace ℝ (Fin d), dist v (eVec p.1 p.2) < ρ →
          if _hA : A p.1 p.2 = 0 then
            ‖reluOuterMat X v‖ < ε
          else
            (1 - ε) * ‖A p.1 p.2‖ < ‖reluOuterMat X v‖ ∧
            ‖reluOuterMat X v‖ < (1 + ε) * ‖A p.1 p.2‖ ∧
            ((‖reluOuterMat X v‖⁻¹ • reluOuterMat X v) ∈ B ↔
              (‖A p.1 p.2‖⁻¹ • A p.1 p.2) ∈ B) := by
      intro ⟨i, s⟩
      by_cases hA0 : A i s = 0
      · have hcont : ContinuousAt (fun v ↦ ‖reluOuterMat X v‖) (eVec i s) :=
          (continuous_norm.comp (continuous_reluOuterMat X)).continuousAt
        obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.tendsto_nhds_nhds.mp hcont.tendsto ε hε_pos
        refine ⟨ρ, hρ_pos, fun v hv ↦ ?_⟩
        simp only [hA0, ↓reduceDIte]
        simpa [A, hA0, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hρ hv
      · have hAnorm_pos : 0 < ‖A i s‖ := norm_pos_iff.mpr hA0
        have hu_norm : ‖‖A i s‖⁻¹ • A i s‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hAnorm_pos.ne']
        obtain ⟨U, hU_open, huU, hUB⟩ :=
          exists_isOpen_sphere_iff_mem B hu_norm (hfront (i, s) hA0)
        have hcont_norm : ContinuousAt (fun v ↦ ‖reluOuterMat X v‖) (eVec i s) :=
          (continuous_norm.comp (continuous_reluOuterMat X)).continuousAt
        have hcont_dir : ContinuousAt
            (fun v ↦ ‖reluOuterMat X v‖⁻¹ • reluOuterMat X v) (eVec i s) :=
          ((hcont_norm.inv₀ hAnorm_pos.ne').smul (continuous_reluOuterMat X).continuousAt)
        have hev : ∀ᶠ v in 𝓝 (eVec i s),
            (1 - ε) * ‖A i s‖ < ‖reluOuterMat X v‖ ∧
            ‖reluOuterMat X v‖ < (1 + ε) * ‖A i s‖ ∧
            ‖reluOuterMat X v‖⁻¹ • reluOuterMat X v ∈ U :=
          (hcont_norm.eventually (Ioi_mem_nhds (by nlinarith : (1 - ε) * ‖A i s‖ < ‖A i s‖))).and
            ((hcont_norm.eventually
              (Iio_mem_nhds (by nlinarith : ‖A i s‖ < (1 + ε) * ‖A i s‖))).and
              (hcont_dir.eventually (hU_open.mem_nhds huU)))
        obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.nhds_basis_ball.eventually_iff.mp hev
        refine ⟨ρ, hρ_pos, fun v hv ↦ ?_⟩
        simp only [hA0, ↓reduceDIte]
        obtain ⟨h1, h2, hUmem⟩ := hρ hv
        have hv_pos : 0 < ‖reluOuterMat X v‖ := (mul_pos (by linarith) hAnorm_pos).trans h1
        have hdir_norm : ‖‖reluOuterMat X v‖⁻¹ • reluOuterMat X v‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
        exact ⟨h1, h2, hUB _ hdir_norm hUmem⟩
    choose ρfn hρ_pos hρ_spec using hρ_exists
    let ρmin : ℝ := (Finset.univ : Finset (Fin d × Bool)).inf' Finset.univ_nonempty ρfn
    have hρmin_pos : 0 < ρmin := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hρ_pos p
    let η : ℝ := (min (1 / 2) ρmin) / (Real.sqrt d + 1)
    have hη_pos : 0 < η := div_pos (lt_min (by norm_num) hρmin_pos) (by positivity)
    have hη_lt_one : η < 1 := by
      have h1 : min (1 / 2) ρmin ≤ 1 / 2 := min_le_left _ _
      have h2 : 1 ≤ Real.sqrt d + 1 := le_add_of_nonneg_left (Real.sqrt_nonneg _)
      calc η ≤ (1 / 2) / 1 := div_le_div₀ (by positivity) h1 zero_lt_one h2
        _ < 1 := by norm_num
    have hsqrt_η_le : Real.sqrt d * η < ρmin := by
      have h1 : Real.sqrt d < Real.sqrt d + 1 := lt_add_one _
      have h2 : min (1 / 2) ρmin ≤ ρmin := min_le_right _ _
      calc Real.sqrt d * η < (Real.sqrt d + 1) * η := mul_lt_mul_of_pos_right h1 hη_pos
        _ = min (1 / 2) ρmin := by
          dsimp only [η]; field_simp [(by positivity : 0 < Real.sqrt d + 1).ne']
        _ ≤ ρmin := h2
    have hρ_cone : ∀ {i : Fin d} {s : Bool} {v : Fin d → ℝ}, v ∈ axisCone η i s →
        dist ((|v i|)⁻¹ • WithLp.toLp 2 v) (eVec i s) < ρfn (i, s) := fun {i s v} hv ↦
      (dist_inv_smul_toLp_eVec_le hη_pos.le hv).trans_lt (hsqrt_η_le.trans_le
        (Finset.inf'_le ρfn (Finset.mem_univ (i, s))))
    let K : ℝ := 1 + ∑ j : Fin k, ‖X j‖ ^ 2
    have hK_pos : 0 < K := by positivity
    let c₀ : ℝ := η ^ 2 / (K * d)
    have hc₀_pos : 0 < c₀ := div_pos (sq_pos_of_pos hη_pos) (mul_pos hK_pos hd_pos)
    let Mfn : (Fin d → ℝ) → Matrix (Fin k) (Fin k) ℝ := fun v ↦ reluOuterMat X (WithLp.toLp 2 v)
    have hMfn_meas : Measurable Mfn := (measurable_reluOuterMat X).comp (WithLp.measurable_toLp 2 _)
    have hBad_tend : Tendsto (fun n : ℕ ↦ ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter
        (fun p ↦ p.1 ≠ p.2), (n : ℝ) * πd.real {v : Fin d → ℝ |
          Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) < |v p.1| ∧
          Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) < |v p.2|}) atTop (𝓝 0) := by
      have hsum := tendsto_finsetSum
        ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 ≠ p.2))
        (fun p hp ↦ tendsto_nat_mul_two_coord_tail_zero hα hx hc₀_pos
          (Finset.mem_filter.mp hp).2)
      simpa using hsum
    have hSlice_bound : ∀ p : Fin d × Bool,
        ∃ N : ℕ, ∀ n ≥ N,
          Lterm p - δ' / (4 * Dcard) ≤
            (n : ℝ) * πd.real ({v : Fin d → ℝ |
              (n : ℝ) ^ (1 / (α / 2)) * x < ‖Mfn v‖ ∧ (‖Mfn v‖⁻¹ • Mfn v) ∈ B} ∩
              axisCone η p.1 p.2) ∧
          (n : ℝ) * πd.real ({v : Fin d → ℝ |
              (n : ℝ) ^ (1 / (α / 2)) * x < ‖Mfn v‖ ∧ (‖Mfn v‖⁻¹ • Mfn v) ∈ B} ∩
              axisCone η p.1 p.2) ≤ Lterm p + δ' / (4 * Dcard) := by
      intro ⟨i, s⟩
      have hMfn_scale : ∀ {v : Fin d → ℝ} (hv : v ∈ axisCone η i s),
          Mfn v = (|v i| ^ 2) • reluOuterMat X ((|v i|)⁻¹ • WithLp.toLp 2 v) := by
        intro v hv
        have ht_pos : 0 < |v i| := abs_pos.mpr (fun h0 ↦ by
          have := hv.1; rw [h0, mul_zero] at this; exact lt_irrefl 0 this)
        dsimp only [Mfn]
        conv_lhs => rw [show WithLp.toLp 2 v = |v i| • ((|v i|)⁻¹ • WithLp.toLp 2 v) by
          rw [smul_inv_smul₀ ht_pos.ne']]
        rw [reluOuterMat_smul_nonneg X ht_pos.le]
      have hMconst_τ : Mconst * τ = δ' / (4 * Dcard) := by
        dsimp only [τ]; field_simp [hDcard_pos.ne', hMconst_pos.ne']
      have hAmax : 0 ≤ Amax - 1 := by
        dsimp only [Amax]
        have hsup : 0 ≤ (Finset.univ : Finset (Fin d × Bool)).sup' Finset.univ_nonempty
            (fun p : Fin d × Bool ↦ ‖A p.1 p.2‖ ^ (α / 2)) :=
          le_trans (Real.rpow_nonneg (norm_nonneg _) _)
            (Finset.le_sup' (fun p : Fin d × Bool ↦ ‖A p.1 p.2‖ ^ (α / 2))
              (Finset.mem_univ (i, s)))
        linarith
      have hCbase_le : Cbase ≤ Mconst :=
        le_mul_of_one_le_right hCbase_pos.le (by linarith [hAmax])
      by_cases hA0 : A i s = 0
      · have hLterm0 : Lterm (i, s) = 0 := by simp [Lterm, hA0, Real.zero_rpow hα2.1.ne']
        have hlim_up := tendsto_nat_mul_pos_sqrt_sign hα (div_pos hx hε_pos) s
        have heps_mul : (twoSidedStableTailConst α / 2) * (x / ε) ^ (-(α / 2)) <
            δ' / (4 * Dcard) := by
          rw [tail_div_rpow_eq hx hε_pos]
          calc Cbase * ε ^ (α / 2) < Cbase * τ := mul_lt_mul_of_pos_left hε_zero hCbase_pos
            _ ≤ Mconst * τ := mul_le_mul_of_nonneg_right hCbase_le hτ_pos.le
            _ = δ' / (4 * Dcard) := hMconst_τ
        obtain ⟨N, hN⟩ := (hlim_up.eventually (Iio_mem_nhds heps_mul)).exists_forall_of_atTop
        refine ⟨N, fun n hn ↦ ?_⟩
        have hnn : 0 ≤ (n : ℝ) * πd.real ({v : Fin d → ℝ |
            (n : ℝ) ^ (1 / (α / 2)) * x < ‖Mfn v‖ ∧ (‖Mfn v‖⁻¹ • Mfn v) ∈ B} ∩
            axisCone η i s) := mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg
        refine ⟨by linarith [hLterm0, show 0 < δ' / (4 * Dcard) by positivity], ?_⟩
        rw [hLterm0, zero_add]
        have hsub : {v : Fin d → ℝ | (n : ℝ) ^ (1 / (α / 2)) * x < ‖Mfn v‖ ∧
              (‖Mfn v‖⁻¹ • Mfn v) ∈ B} ∩ axisCone η i s ⊆
            (fun v : Fin d → ℝ ↦ v i) ⁻¹'
              {y : ℝ | Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / ε)) < signBool s * y} := by
          rintro v ⟨⟨hlt, _⟩, hv⟩
          have hw := hρ_spec (i, s) _ (hρ_cone hv)
          simp only [hA0, ↓reduceDIte] at hw
          have hnorm_lt : ‖Mfn v‖ < ε * |v i| ^ 2 := by
            rw [hMfn_scale hv, norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
            exact mul_lt_mul_of_pos_right hw (sq_pos_of_pos (abs_pos.mpr fun h0 ↦ by
              have := hv.1; rw [h0, mul_zero] at this; exact lt_irrefl 0 this))
          have hsq_lt : (n : ℝ) ^ (1 / (α / 2)) * (x / ε) < |v i| ^ 2 := by
            rw [show (n : ℝ) ^ (1 / (α / 2)) * (x / ε) = ((n : ℝ) ^ (1 / (α / 2)) * x) / ε by
              ring, div_lt_iff₀ hε_pos]
            linarith
          change Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / ε)) < signBool s * v i
          rw [signBool_mul_eq_abs hv.1, Real.sqrt_lt' (abs_pos.mpr fun h0 ↦ by
            have := hv.1; rw [h0, mul_zero] at this; exact lt_irrefl 0 this), sq_abs]
          rwa [sq_abs] at hsq_lt
        have hlaw : πd.map (fun v : Fin d → ℝ ↦ v i) = σS :=
          (MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ σS) i).map_eq
        have hmeas_y : MeasurableSet {y : ℝ |
            Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / ε)) < signBool s * y} :=
          (isOpen_lt continuous_const (continuous_const.mul continuous_id)).measurableSet
        have hm_le := measureReal_mono hsub (measure_ne_top πd _)
        rw [← map_measureReal_apply (measurable_pi_apply i) hmeas_y, hlaw] at hm_le
        exact (mul_le_mul_of_nonneg_left hm_le (Nat.cast_nonneg n)).trans (hN n hn).le
      · have hAnorm_pos : 0 < ‖A i s‖ := norm_pos_iff.mpr hA0
        have hMfn_dir : ∀ {v : Fin d → ℝ} (hv : v ∈ axisCone η i s),
            (1 - ε) * ‖A i s‖ * |v i| ^ 2 < ‖Mfn v‖ ∧
            ‖Mfn v‖ < (1 + ε) * ‖A i s‖ * |v i| ^ 2 ∧
            ((‖Mfn v‖⁻¹ • Mfn v) ∈ B ↔ (‖A i s‖⁻¹ • A i s) ∈ B) := by
          intro v hv
          have hv0 : v i ≠ 0 := fun h0 ↦ by
            have := hv.1; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
          have ht_pos : 0 < |v i| := abs_pos.mpr hv0
          have hw := hρ_spec (i, s) _ (hρ_cone hv)
          simp only [hA0, ↓reduceDIte] at hw
          obtain ⟨h1, h2, h3⟩ := hw
          have hnorm_w : 0 < ‖reluOuterMat X ((|v i|)⁻¹ • WithLp.toLp 2 v)‖ :=
            (mul_pos (by linarith) hAnorm_pos).trans h1
          have hnorm_eq : ‖Mfn v‖ = |v i| ^ 2 * ‖reluOuterMat X ((|v i|)⁻¹ • WithLp.toLp 2 v)‖ := by
            rw [hMfn_scale hv, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
          have hdir_eq : ‖Mfn v‖⁻¹ • Mfn v =
              ‖reluOuterMat X ((|v i|)⁻¹ • WithLp.toLp 2 v)‖⁻¹ •
                reluOuterMat X ((|v i|)⁻¹ • WithLp.toLp 2 v) := by
            rw [hMfn_scale hv, norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_inv, smul_smul]
            congr 1
            field_simp [ht_pos.ne', hnorm_w.ne']
          refine ⟨?_, ?_, ?_⟩
          · rw [hnorm_eq]
            linarith [mul_lt_mul_of_pos_right h1 (sq_pos_of_pos ht_pos)]
          · rw [hnorm_eq]
            linarith [mul_lt_mul_of_pos_right h2 (sq_pos_of_pos ht_pos)]
          · rwa [hdir_eq]
        by_cases hmemB : (‖A i s‖⁻¹ • A i s) ∈ B
        · have hdir1 : (unitDiracMat (A i s)).real B = 1 := by
            simp [unitDiracMat_of_ne_zero hA0, measureReal_def, Measure.dirac_apply' _ hBm, hmemB]
          have hLterm_eq : Lterm (i, s) = Cbase * ‖A i s‖ ^ (α / 2) := by
            simp [Lterm, Cbase, hdir1]
          have hCbaseA_le : Cbase * ‖A i s‖ ^ (α / 2) ≤ Mconst := by
            refine mul_le_mul_of_nonneg_left ?_ hCbase_pos.le
            have := Finset.le_sup' (fun p : Fin d × Bool ↦ ‖A p.1 p.2‖ ^ (α / 2))
              (Finset.mem_univ (i, s))
            linarith
          have ha_up_pos : 0 < (1 + ε) * ‖A i s‖ := mul_pos (by linarith) hAnorm_pos
          have ha_lo_pos : 0 < (1 - ε) * ‖A i s‖ := mul_pos (by linarith) hAnorm_pos
          have hup_lt : (twoSidedStableTailConst α / 2) *
              (x / ((1 + ε) * ‖A i s‖)) ^ (-(α / 2)) < Lterm (i, s) + δ' / (4 * Dcard) := by
            rw [tail_div_rpow_eq hx ha_up_pos,
              Real.mul_rpow (by linarith : (0 : ℝ) ≤ 1 + ε) hAnorm_pos.le, hLterm_eq]
            have hdiff : Cbase * ((1 + ε) ^ (α / 2) * ‖A i s‖ ^ (α / 2)) -
                Cbase * ‖A i s‖ ^ (α / 2) =
                (Cbase * ‖A i s‖ ^ (α / 2)) * ((1 + ε) ^ (α / 2) - 1) := by ring
            have hbound : (Cbase * ‖A i s‖ ^ (α / 2)) * ((1 + ε) ^ (α / 2) - 1) <
                δ' / (4 * Dcard) := by
              calc (Cbase * ‖A i s‖ ^ (α / 2)) * ((1 + ε) ^ (α / 2) - 1)
                  ≤ Mconst * ((1 + ε) ^ (α / 2) - 1) := mul_le_mul_of_nonneg_right hCbaseA_le
                    (by have := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ 1 + ε) hα2.1.le
                        linarith)
                _ < Mconst * τ := mul_lt_mul_of_pos_left hε_up hMconst_pos
                _ = δ' / (4 * Dcard) := hMconst_τ
            change Cbase * ((1 + ε) ^ (α / 2) * ‖A i s‖ ^ (α / 2)) <
              Cbase * ‖A i s‖ ^ (α / 2) + δ' / (4 * Dcard)
            linarith
          have hlo_gt : Lterm (i, s) - δ' / (4 * Dcard) <
              (twoSidedStableTailConst α / 2) * (x / ((1 - ε) * ‖A i s‖)) ^ (-(α / 2)) := by
            rw [tail_div_rpow_eq hx ha_lo_pos,
              Real.mul_rpow (by linarith : (0 : ℝ) ≤ 1 - ε) hAnorm_pos.le, hLterm_eq]
            have hdiff : Cbase * ‖A i s‖ ^ (α / 2) -
                Cbase * ((1 - ε) ^ (α / 2) * ‖A i s‖ ^ (α / 2)) =
                (Cbase * ‖A i s‖ ^ (α / 2)) * (1 - (1 - ε) ^ (α / 2)) := by ring
            have hbound : (Cbase * ‖A i s‖ ^ (α / 2)) * (1 - (1 - ε) ^ (α / 2)) <
                δ' / (4 * Dcard) := by
              calc (Cbase * ‖A i s‖ ^ (α / 2)) * (1 - (1 - ε) ^ (α / 2))
                  ≤ Mconst * (1 - (1 - ε) ^ (α / 2)) := mul_le_mul_of_nonneg_right hCbaseA_le
                    (by have := Real.rpow_le_one (by linarith : (0 : ℝ) ≤ 1 - ε) (by linarith)
                          hα2.1.le
                        linarith)
                _ < Mconst * τ := mul_lt_mul_of_pos_left hε_lo hMconst_pos
                _ = δ' / (4 * Dcard) := hMconst_τ
            change Cbase * ‖A i s‖ ^ (α / 2) - δ' / (4 * Dcard) <
              Cbase * ((1 - ε) ^ (α / 2) * ‖A i s‖ ^ (α / 2))
            linarith
          have hlim_up := tendsto_nat_mul_pos_sqrt_sign hα (div_pos hx ha_up_pos) s
          have hlim_lo := tendsto_nat_mul_axisBox hα hx ha_lo_pos hη_pos i s
          obtain ⟨N, hN⟩ :=
            ((hlim_up.eventually (Iio_mem_nhds hup_lt)).and
              (hlim_lo.eventually (Ioi_mem_nhds hlo_gt))).exists_forall_of_atTop
          refine ⟨N, fun n hn ↦ ?_⟩
          have hsub_up : {v : Fin d → ℝ | (n : ℝ) ^ (1 / (α / 2)) * x < ‖Mfn v‖ ∧
                (‖Mfn v‖⁻¹ • Mfn v) ∈ B} ∩ axisCone η i s ⊆
              (fun v : Fin d → ℝ ↦ v i) ⁻¹'
                {y : ℝ | Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / ((1 + ε) * ‖A i s‖))) <
                  signBool s * y} := by
            rintro v ⟨⟨hlt, _⟩, hv⟩
            have hnorm_lt := (hMfn_dir hv).2.1
            have hsq_lt : (n : ℝ) ^ (1 / (α / 2)) * (x / ((1 + ε) * ‖A i s‖)) < |v i| ^ 2 := by
              rw [show (n : ℝ) ^ (1 / (α / 2)) * (x / ((1 + ε) * ‖A i s‖)) =
                  ((n : ℝ) ^ (1 / (α / 2)) * x) / ((1 + ε) * ‖A i s‖) by ring,
                div_lt_iff₀ ha_up_pos]
              linarith
            change Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / ((1 + ε) * ‖A i s‖))) <
              signBool s * v i
            rw [signBool_mul_eq_abs hv.1, Real.sqrt_lt' (abs_pos.mpr fun h0 ↦ by
              have := hv.1; rw [h0, mul_zero] at this; exact lt_irrefl 0 this), sq_abs]
            rwa [sq_abs] at hsq_lt
          have hsub_lo : {v : Fin d → ℝ |
                Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / ((1 - ε) * ‖A i s‖))) <
                  signBool s * v i ∧
                ∀ i' : Fin d, i' ≠ i → |v i'| ≤ η * Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) *
                  (x / ((1 - ε) * ‖A i s‖)))} ⊆
              {v : Fin d → ℝ | (n : ℝ) ^ (1 / (α / 2)) * x < ‖Mfn v‖ ∧
                (‖Mfn v‖⁻¹ • Mfn v) ∈ B} ∩ axisCone η i s := by
            rintro v ⟨hv_i, hv_other⟩
            have hv_pos : 0 < signBool s * v i :=
              lt_of_le_of_lt (Real.sqrt_nonneg _) hv_i
            have hv_abs : Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / ((1 - ε) * ‖A i s‖))) <
                |v i| := by rwa [← signBool_mul_eq_abs hv_pos]
            have hv_cone : v ∈ axisCone η i s := ⟨hv_pos, fun i' hi' ↦
              (hv_other i' hi').trans (mul_le_mul_of_nonneg_left hv_abs.le hη_pos.le)⟩
            have hdir := hMfn_dir hv_cone
            have hsq_gt : (n : ℝ) ^ (1 / (α / 2)) * (x / ((1 - ε) * ‖A i s‖)) < |v i| ^ 2 :=
              (Real.sqrt_lt' (abs_pos.mpr fun h0 ↦ by
                rw [h0, abs_zero] at hv_abs; exact hv_abs.not_ge (Real.sqrt_nonneg _))).mp hv_abs
            have hr_lt : (n : ℝ) ^ (1 / (α / 2)) * x < (1 - ε) * ‖A i s‖ * |v i| ^ 2 := by
              rw [show (n : ℝ) ^ (1 / (α / 2)) * (x / ((1 - ε) * ‖A i s‖)) =
                  ((n : ℝ) ^ (1 / (α / 2)) * x) / ((1 - ε) * ‖A i s‖) by ring,
                div_lt_iff₀ ha_lo_pos] at hsq_gt
              linarith
            exact ⟨⟨hr_lt.trans hdir.1, hdir.2.2.mpr hmemB⟩, hv_cone⟩
          have hlaw : πd.map (fun v : Fin d → ℝ ↦ v i) = σS :=
            (MeasureTheory.measurePreserving_eval (fun _ : Fin d ↦ σS) i).map_eq
          have hmeas_y : MeasurableSet {y : ℝ |
              Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / ((1 + ε) * ‖A i s‖))) <
                signBool s * y} :=
            (isOpen_lt continuous_const (continuous_const.mul continuous_id)).measurableSet
          have hm_up := measureReal_mono hsub_up (measure_ne_top πd _)
          rw [← map_measureReal_apply (measurable_pi_apply i) hmeas_y, hlaw] at hm_up
          have hm_lo := measureReal_mono hsub_lo (measure_ne_top πd _)
          exact ⟨(hN n hn).2.le.trans (mul_le_mul_of_nonneg_left hm_lo (Nat.cast_nonneg n)),
            (mul_le_mul_of_nonneg_left hm_up (Nat.cast_nonneg n)).trans (hN n hn).1.le⟩
        · have hdir0 : (unitDiracMat (A i s)).real B = 0 := by
            simp [unitDiracMat_of_ne_zero hA0, measureReal_def, Measure.dirac_apply' _ hBm, hmemB]
          have hLterm0 : Lterm (i, s) = 0 := by simp [Lterm, hdir0]
          refine ⟨0, fun n _ ↦ ?_⟩
          have hempty : {v : Fin d → ℝ | (n : ℝ) ^ (1 / (α / 2)) * x < ‖Mfn v‖ ∧
                (‖Mfn v‖⁻¹ • Mfn v) ∈ B} ∩ axisCone η i s = ∅ := by
            ext v
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨_, hBmem⟩, hv⟩
            exact hmemB ((hMfn_dir hv).2.2.mp hBmem)
          rw [hempty, measureReal_empty, mul_zero, hLterm0, zero_sub, zero_add]
          exact ⟨by linarith [show 0 < δ' / (4 * Dcard) by positivity],
            by positivity⟩
    choose Nslice hNslice using hSlice_bound
    obtain ⟨Nbad, hNbad⟩ :=
      (hBad_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ' / 2))).exists_forall_of_atTop
    let N₀ := max (max 1 Nbad) (Finset.univ.sup Nslice)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_bad : Nbad ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_slice : ∀ p : Fin d × Bool, Nslice p ≤ n := fun p ↦
      le_trans (Finset.le_sup (Finset.mem_univ p)) (le_trans (le_max_right _ _) hn)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hS_meas : MeasurableSet {M : Matrix (Fin k) (Fin k) ℝ |
        (n : ℝ) ^ (1 / (α / 2)) * x < ‖M‖ ∧ (‖M‖⁻¹ • M) ∈ B} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (hBm.preimage (continuous_norm.measurable.inv.smul measurable_id))
    let Sr : Set (Fin d → ℝ) := {v : Fin d → ℝ |
      (n : ℝ) ^ (1 / (α / 2)) * x < ‖Mfn v‖ ∧ (‖Mfn v‖⁻¹ • Mfn v) ∈ B}
    have hSr_meas : MeasurableSet Sr := hS_meas.preimage hMfn_meas
    have hmap_eq : (νw0.map (reluOuterMat X)).real
        {M : Matrix (Fin k) (Fin k) ℝ |
          (n : ℝ) ^ (1 / (α / 2)) * x < ‖M‖ ∧ (‖M‖⁻¹ • M) ∈ B} = πd.real Sr := by
      rw [map_measureReal_apply (measurable_reluOuterMat X) hS_meas]
      dsimp only [νw0]
      rw [canonicalFirstLayerLaw_def,
        map_measureReal_apply (WithLp.measurable_toLp 2 _)
          (hS_meas.preimage (measurable_reluOuterMat X))]
      rfl
    have hdisj : Pairwise (Function.onFun Disjoint
        (fun p : Fin d × Bool ↦ Sr ∩ axisCone η p.1 p.2)) := by
      intro p q hpq
      exact (pairwiseDisjoint_axisCone hη_pos.le hη_lt_one hpq).mono
        Set.inter_subset_right Set.inter_subset_right
    have hm_inter : ∀ p : Fin d × Bool, MeasurableSet (Sr ∩ axisCone η p.1 p.2) := fun p ↦
      hSr_meas.inter (measurableSet_axisCone η p.1 p.2)
    have hsum_eq : πd.real (Sr ∩ ⋃ p : Fin d × Bool, axisCone η p.1 p.2) =
        ∑ p : Fin d × Bool, πd.real (Sr ∩ axisCone η p.1 p.2) := by
      rw [Set.inter_iUnion, measureReal_iUnion_fintype hdisj hm_inter]
    have hbad_sub : Sr \ (⋃ p : Fin d × Bool, axisCone η p.1 p.2) ⊆
        ⋃ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 ≠ p.2),
          {v : Fin d → ℝ |
            Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) < |v p.1| ∧
            Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) < |v p.2|} := by
      rintro v ⟨⟨hlt, _⟩, hv_not⟩
      have hv_not_all : ∀ i s, v ∉ axisCone η i s := fun i s hv_mem ↦
        hv_not (Set.mem_iUnion.mpr ⟨(i, s), hv_mem⟩)
      have hmax : ∃ i₀ : Fin d, ∀ i : Fin d, |v i| ≤ |v i₀| := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
          (fun i ↦ |v i|) Finset.univ_nonempty
        exact ⟨i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩
      obtain ⟨i₀, hi₀⟩ := hmax
      have hr_pos : 0 < (n : ℝ) ^ (1 / (α / 2)) * x :=
        mul_pos (Real.rpow_pos_of_pos hn_pos _) hx
      have hK_bound : ‖Mfn v‖ ≤ K * (d : ℝ) * |v i₀| ^ 2 := by
        calc ‖Mfn v‖ ≤ K * ∑ i : Fin d, (v i) ^ 2 := reluOuterMat_norm_le X v
          _ ≤ K * ∑ _ : Fin d, |v i₀| ^ 2 := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs (v i)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hi₀ i) 2) hK_pos.le
          _ = K * (d : ℝ) * |v i₀| ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      have hvi₀_sq : (n : ℝ) ^ (1 / (α / 2)) * x / (K * d) < |v i₀| ^ 2 := by
        rw [div_lt_iff₀ (mul_pos hK_pos hd_pos)]
        linarith
      have hvi₀_gt : Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / (K * d))) < |v i₀| := by
        rw [Real.sqrt_lt' (abs_pos.mpr fun h0 ↦ by
          rw [h0, sq_abs, zero_pow two_ne_zero] at hvi₀_sq
          exact hvi₀_sq.not_ge (div_nonneg hr_pos.le (mul_pos hK_pos hd_pos).le)), sq_abs]
        simpa [mul_div_assoc] using hvi₀_sq
      have hvi₀_ne : v i₀ ≠ 0 := fun h0 ↦ by
        rw [h0, abs_zero] at hvi₀_gt; exact hvi₀_gt.not_ge (Real.sqrt_nonneg _)
      let s₀ : Bool := decide (0 < v i₀)
      have hs₀_pos : 0 < signBool s₀ * v i₀ := by
        dsimp only [s₀]
        rcases lt_or_gt_of_ne hvi₀_ne with hneg | hpos
        · simp [not_lt.mpr hneg.le, signBool, hneg]
        · simp [hpos, signBool]
      have hnot_cone := hv_not_all i₀ s₀
      simp only [axisCone, Set.mem_ofPred_eq, not_and, not_forall, not_le] at hnot_cone
      obtain ⟨i₁, hi₁_ne, hi₁_gt⟩ := hnot_cone hs₀_pos
      have hc₀_gt1 : Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) < |v i₁| := by
        have hsq : Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) =
            η * Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / (K * d))) := by
          rw [show (n : ℝ) ^ (1 / (α / 2)) * (x * c₀) =
              η ^ 2 * ((n : ℝ) ^ (1 / (α / 2)) * (x / (K * d))) by dsimp only [c₀]; ring,
            Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη_pos.le]
        rw [hsq]
        exact (mul_lt_mul_of_pos_left hvi₀_gt hη_pos).trans hi₁_gt
      have hc₀_gt0 : Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) < |v i₀| := by
        have hle : Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) ≤
            Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / (K * d))) := by
          refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn_pos.le _))
          rw [show x * c₀ = η ^ 2 * (x / (K * d)) by dsimp only [c₀]; ring]
          exact mul_le_of_le_one_left (div_nonneg hx.le (mul_pos hK_pos hd_pos).le)
            (by nlinarith)
        exact hle.trans_lt hvi₀_gt
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i₀, i₁), hi₁_ne.symm⟩)
        ⟨hc₀_gt0, hc₀_gt1⟩
    have hbad_le : (n : ℝ) * πd.real (Sr \ ⋃ p : Fin d × Bool, axisCone η p.1 p.2) < δ' / 2 := by
      have hm1 := measureReal_mono hbad_sub (measure_ne_top πd _)
      have hm2 : πd.real (⋃ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 ≠ p.2),
            {v : Fin d → ℝ |
              Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) < |v p.1| ∧
              Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) < |v p.2|}) ≤
          ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 ≠ p.2),
            πd.real {v : Fin d → ℝ |
              Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) < |v p.1| ∧
              Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) < |v p.2|} :=
        measureReal_biUnion_finset_le _ _
      have hmul : (n : ℝ) * πd.real (Sr \ ⋃ p : Fin d × Bool, axisCone η p.1 p.2) ≤
          ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 ≠ p.2),
            (n : ℝ) * πd.real {v : Fin d → ℝ |
              Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) < |v p.1| ∧
              Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x * c₀)) < |v p.2|} := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hm1.trans hm2) (Nat.cast_nonneg n)
      exact hmul.trans_lt (hNbad n hn_bad)
    have hSr_ge : ∑ p : Fin d × Bool, (n : ℝ) * πd.real (Sr ∩ axisCone η p.1 p.2) ≤
        (n : ℝ) * πd.real Sr := by
      rw [← Finset.mul_sum, ← hsum_eq]
      exact mul_le_mul_of_nonneg_left
        (measureReal_mono Set.inter_subset_left (measure_ne_top πd _)) (Nat.cast_nonneg n)
    have hSr_le : (n : ℝ) * πd.real Sr ≤
        (∑ p : Fin d × Bool, (n : ℝ) * πd.real (Sr ∩ axisCone η p.1 p.2)) +
          (n : ℝ) * πd.real (Sr \ ⋃ p : Fin d × Bool, axisCone η p.1 p.2) := by
      rw [← Finset.mul_sum, ← hsum_eq, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
      have hsub_cov : Sr ⊆ (Sr ∩ ⋃ p : Fin d × Bool, axisCone η p.1 p.2) ∪
          (Sr \ ⋃ p : Fin d × Bool, axisCone η p.1 p.2) := by
        intro v hv
        by_cases hmem : v ∈ ⋃ p : Fin d × Bool, axisCone η p.1 p.2
        · exact Or.inl ⟨hv, hmem⟩
        · exact Or.inr ⟨hv, hmem⟩
      exact (measureReal_mono hsub_cov (measure_ne_top πd _)).trans (measureReal_union_le _ _)
    have hsum_lo : Ltarget - δ' / 4 ≤
        ∑ p : Fin d × Bool, (n : ℝ) * πd.real (Sr ∩ axisCone η p.1 p.2) := by
      rw [hLtarget_eq]
      have hcard_prod : (Finset.univ : Finset (Fin d × Bool)).card • (δ' / (4 * Dcard)) =
          δ' / 4 := by
        rw [hDcard_eq, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        dsimp only [Dcard]; field_simp [hd_pos.ne']
      calc (∑ p : Fin d × Bool, Lterm p) - δ' / 4
          = ∑ p : Fin d × Bool, (Lterm p - δ' / (4 * Dcard)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_prod]
        _ ≤ ∑ p : Fin d × Bool, (n : ℝ) * πd.real (Sr ∩ axisCone η p.1 p.2) :=
            Finset.sum_le_sum fun p _ ↦ (hNslice p n (hn_slice p)).1
    have hsum_up : ∑ p : Fin d × Bool, (n : ℝ) * πd.real (Sr ∩ axisCone η p.1 p.2) ≤
        Ltarget + δ' / 4 := by
      rw [hLtarget_eq]
      have hcard_prod : (Finset.univ : Finset (Fin d × Bool)).card • (δ' / (4 * Dcard)) =
          δ' / 4 := by
        rw [hDcard_eq, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        dsimp only [Dcard]; field_simp [hd_pos.ne']
      calc ∑ p : Fin d × Bool, (n : ℝ) * πd.real (Sr ∩ axisCone η p.1 p.2)
          ≤ ∑ p : Fin d × Bool, (Lterm p + δ' / (4 * Dcard)) :=
            Finset.sum_le_sum fun p _ ↦ (hNslice p n (hn_slice p)).2
        _ = (∑ p : Fin d × Bool, Lterm p) + δ' / 4 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hcard_prod]
    rw [hmap_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- **Lemma `grad_asy_2`** (`FFP_ntk.tex`, lines 755–867, with Erratum #1b/#2 corrected leading
constant `C_α / (2 * C_{α/2})` in `\eqref{spectral2}`): the second-layer rescaled NTK component
`rescaledNTKTwo α m X ((init m).W0 ω)` converges weakly as `m → +∞` to
`multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X)`. -/
theorem grad_asy_2 {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)}
    (init : ∀ m, AlphaStableInit (P m) α d m) :
    let _ : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (init m).isProbabilityMeasure
    TendstoInDistribution
      (fun m ω ↦ rescaledNTKTwo α m X ((init m).W0 ω))
      atTop id P (multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X)) := by
  intro _
  have hα2 : α / 2 ∈ Set.Ioo 0 1 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  let νw0 : Measure (EuclideanSpace ℝ (Fin d)) := canonicalFirstLayerLaw α d
  let _ : IsProbabilityMeasure νw0 := isProbabilityMeasure_canonicalFirstLayerLaw ⟨hα.1, hα.2.le⟩ d
  let μ₂ : Measure (Matrix (Fin k) (Fin k) ℝ) := νw0.map (reluOuterMat X)
  let _ : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_reluOuterMat X).aemeasurable).mpr inferInstance
  let ξ : ∀ m, Fin m → Ω m → Matrix (Fin k) (Fin k) ℝ := fun m i ω ↦
    reluOuterMat X (((init m).W0 ω).w0 i)
  have hξ_indep : ∀ m, iIndepFun (ξ m) (P m) := fun m ↦
    (init m).iIndepFun_w0.comp (fun _ ↦ reluOuterMat X) (fun _ ↦ measurable_reluOuterMat X)
  have hξ_law : ∀ m i, HasLaw (ξ m i) μ₂ (P m) := fun m i ↦ by
    have hw := (init m).hasLaw_w0_canonical i
    refine ⟨(measurable_reluOuterMat X).comp_aemeasurable hw.aemeasurable, ?_⟩
    change (P m).map (reluOuterMat X ∘ fun ω ↦ ((init m).W0 ω).w0 i) = νw0.map (reluOuterMat X)
    rw [← (measurable_reluOuterMat X).aemeasurable.map_map_of_aemeasurable hw.aemeasurable,
      hw.map_eq]
  have htail : HasMultivariateStableTail μ₂ (α / 2) (ntkSpectralMeasureTwo α X) :=
    hasMultivariateStableTail_ntkTwo hα X
  have htail_inner :
      @HasMultivariateStableTail (Matrix (Fin k) (Fin k) ℝ) _
        (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
          ).toNormedSpace _
        μ₂ (α / 2) (ntkSpectralMeasureTwo α X) := by
    rw [@hasMultivariateStableTail_iff _ _
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
        ).toNormedSpace _]
    intro x hx B hBm hBf
    have horig := (hasMultivariateStableTail_iff _ _ _).mp htail hx hBm hBf
    refine horig.congr fun n ↦ ?_
    congr 2
    ext M
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ iff_of_eq (congrArg (· ∈ B) ?_)
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left]
    simp only [conj_trivial, inner_smul_left, Matrix.frobenius_inner_smul_left]
    rw [sub_self]
  have hclt := tendstoInDistribution_sum_inv_rpow_multivariateStable_of_lt_one
    hξ_indep hξ_law hα2 (isAmbientSpectralMeasure_ntkSpectralMeasureTwo α X) htail_inner
    (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw id (multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X))
        (multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X)))
  refine hclt.congr (fun m ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  rw [frobeniusInnerProductSpace_smul_eq]
  ext j j'
  have hpow : -(1 / (α / 2)) = -(2 / α) := by ring
  simp only [rescaledNTKTwo_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hpow,
    ξ, reluOuterMat_apply]

/-- Almost every sample from `multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X)`
is positive semi-definite. -/
theorem ae_posSemidef_multivariateStableMeasure_two {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ M ∂multivariateStableMeasure (α / 2) (ntkSpectralMeasureTwo α X), M.PosSemidef := by
  let _ : ∀ m, IsProbabilityMeasure (canonicalInitMeasure α d m) := fun m ↦
    isProbabilityMeasure_canonicalInitMeasure ⟨hα.1, hα.2.le⟩ d m
  exact ae_posSemidef_of_tendstoInDistribution
    (fun m ω ↦ posSemidef_rescaledNTKTwo α m X ((canonicalInit ⟨hα.1, hα.2.le⟩ d m).W0 ω))
    (grad_asy_2 hα X (fun m ↦ canonicalInit ⟨hα.1, hα.2.le⟩ d m))

end Papers.arxiv_2206_08065
