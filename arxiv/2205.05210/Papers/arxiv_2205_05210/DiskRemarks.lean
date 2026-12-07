module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, Shuan Tang, Xiaogao Feng,
   "Hilbert-type operators acting between weighted Fock spaces", arXiv:2205.05210,
   https://arxiv.org/abs/2205.05210, DOI: https://doi.org/10.1007/s11785-022-01284-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Dirichlet
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2205_05210.DiskDefs

import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanDensity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Section 6 Remarks: Weighted Bergman/Dirichlet Property $(\star)$ and Hilbert-Type Necessary Bound

Formalizes Remark 6.1 and Proposition 6.2 (`\label{rem}`) from Section 6 of Jianjun Jin, Shuan
Tang, and Xiaogao Feng, *Hilbert-type operators acting between weighted Fock spaces*
(`arXiv:2205.05210v5`, *Complex Anal. Oper. Theory* **16**, 103 (2022)), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2205.05210».diskWeightedBergmanZeroEquiv`: canonical isometric equivalence
  $A^p_0(\mathbb{D}) \simeqₗᵢ[\mathbb{C}] A^p(\mathbb{D})$.
* `Papers.«arxiv-2205.05210».diskWeightedDirichletZeroEquiv`: canonical continuous linear
  equivalence $D^p_0(\mathbb{D}) \simeqL[\mathbb{C}] D^p(\mathbb{D})$.
* `Papers.«arxiv-2205.05210».diskWeightedBergman_hasSum_norm_sq`,
  `Papers.«arxiv-2205.05210».mem_diskWeightedBergman_two_iff_summable`,
  `Papers.«arxiv-2205.05210».hasMonotoneTaylorProperty_diskWeightedBergman_two`,
  `Papers.«arxiv-2205.05210».mem_diskWeightedDirichlet_two_iff_summable`,
  `Papers.«arxiv-2205.05210».hasMonotoneTaylorProperty_diskWeightedDirichlet_two`:
  orthogonal Taylor Parseval identity for $A^2_\alpha(\mathbb{D})$, asymptotic comparison of
  monomial norms, explicit-exponent series characterizations, and Property $(\star)$
  (`HasMonotoneTaylorProperty`) on $A^2_\alpha(\mathbb{D})$ (`-1 < α < 0`) and
  $D^2_\alpha(\mathbb{D})$ (`-1 < α < 2`).
* `Papers.«arxiv-2205.05210».counterexample_remark_bergman_printed_exponent`: explicit
  counterexample on $A^4_0(\mathbb{D})$ to the printed exponent `2p - 3 - α` in Remark 6.1(3).
* `Papers.«arxiv-2205.05210».one_le_of_isBoundedDiskHilbertTypeOp` and corollaries for
  `DiskHardySpace 2`, `DiskWeightedDirichletSpace 2 α`, and `DiskWeightedBergmanSpace 2 α`:
  Proposition 6.2 (`\label{rem}`) showing `1 ≤ λ` is necessary for boundedness of
  $\widehat{\mathbf{H}}_\lambda$ on spaces with Property $(\star)$.

## Source correspondence

From `main.tex`, Section 6, lines 446–514.

## Formalization notes

* Remark 6.1(3) (`main.tex` L471): for $A^p_\alpha(\mathbb{D})$ ($1 < p < \infty$,
  $-1 < \alpha < p - 2$), the paper prints the exponent $2p - 3 - \alpha$ (copied from
  $D^p_\alpha(\mathbb{D})$ in Remark 6.1(2)) instead of $p - 3 - \alpha$ (so for $p = 2$,
  $2 - 3 - \alpha = -1 - \alpha$). We prove the explicit-exponent characterization and
  Property $(\star)$ for $A^2_\alpha(\mathbb{D})$ with the true exponent $-1 - \alpha$
  (`mem_diskWeightedBergman_two_iff_summable`, `hasMonotoneTaylorProperty_diskWeightedBergman_two`)
  and give the counterexample on $A^4_0(\mathbb{D})$
  (`counterexample_remark_bergman_printed_exponent`).
-/

public noncomputable section

namespace Papers.arxiv_2205_05210

open Complex Filter MeasureTheory Metric Set Topology InnerProductSpace Asymptotics
open scoped ENNReal NNReal Real ComplexConjugate

/-! ### 1. Equivalence of `DiskWeightedDirichletSpace p 0` and `DiskDirichletSpace p` -/

/-- Canonical linear isometric equivalence between `DiskWeightedBergmanSpace p 0` and
`DiskBergmanSpace p`. -/
def diskWeightedBergmanZeroEquiv (p : ℝ) [Fact (1 ≤ p)] :
    DiskWeightedBergmanSpace p 0 ≃ₗᵢ[ℂ] DiskBergmanSpace p where
  toFun g :=
    ⟨g, g.differentiableOn, Complex.weightedDiskAreaMeasure_zero ▸ g.memLp,
      fun _ hz ↦ g.eq_zero_of_notMem hz⟩
  invFun h :=
    ⟨h, h.differentiableOn, Complex.weightedDiskAreaMeasure_zero.symm ▸ h.memLp,
      fun _ hz ↦ h.apply_of_notMem hz⟩
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  map_smul' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  left_inv _ := DFunLike.ext _ _ fun _ ↦ rfl
  right_inv _ := DFunLike.ext _ _ fun _ ↦ rfl
  norm_map' g := by
    rw [DiskBergmanSpace.norm_eq_eLpNorm, DiskWeightedBergmanSpace.norm_eq_eLpNorm]
    change (eLpNorm (g : ℂ → ℂ) (ENNReal.ofReal p) diskAreaMeasure).toReal =
      (eLpNorm (g : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure 0)).toReal
    rw [Complex.weightedDiskAreaMeasure_zero]

@[simp, grind =] theorem diskWeightedBergmanZeroEquiv_apply (p : ℝ) [Fact (1 ≤ p)]
    (g : DiskWeightedBergmanSpace p 0) (z : ℂ) :
    diskWeightedBergmanZeroEquiv p g z = g z := by rfl

@[simp, grind =] theorem diskWeightedBergmanZeroEquiv_symm_apply (p : ℝ) [Fact (1 ≤ p)]
    (h : DiskBergmanSpace p) (z : ℂ) :
    (diskWeightedBergmanZeroEquiv p).symm h z = h z := by rfl

/-- Canonical continuous linear equivalence `DiskWeightedDirichletSpace p 0 ≃L[ℂ]
DiskDirichletSpace p`. -/
def diskWeightedDirichletZeroEquiv (p : ℝ) [Fact (1 ≤ p)] :
    DiskWeightedDirichletSpace p 0 ≃L[ℂ] DiskDirichletSpace p :=
  let e : DiskWeightedDirichletSpace p 0 ≃ₗ[ℂ] DiskDirichletSpace p :=
    { toFun := fun f ↦
        ⟨f, f.differentiableOn, diskWeightedBergmanZeroEquiv p f.derivBergman,
          fun _ hz ↦ (f.derivBergman_apply_of_mem hz).symm, fun _ hz ↦ f.eq_zero_of_notMem hz⟩
      invFun := fun h ↦
        ⟨h, h.differentiableOn,
          ((diskWeightedBergmanZeroEquiv p).symm h.derivBergman).memLp.ae_eq <|
            (ae_mem_ball_weightedDiskAreaMeasure 0).mono fun z hz ↦ by
              rw [diskWeightedBergmanZeroEquiv_symm_apply, h.deriv_eq_derivBergman hz],
          fun _ hz ↦ h.apply_of_notMem hz⟩
      map_add' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ rfl
      map_smul' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ rfl
      left_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl
      right_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl }
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hpi_ge_one : 1 ≤ Real.pi ^ (1 / p) :=
    Real.one_le_rpow (by linarith [Real.two_le_pi]) (by positivity)
  { e with
    continuous_toFun :=
      (LinearMap.mkContinuous e.toLinearMap 1 fun f ↦ by
        rw [one_mul]
        calc ‖e f‖ ≤ ‖e f 0‖ + ‖(e f).derivBergman‖ := DiskDirichletSpace.norm_le_add (e f)
          _ = ‖f 0‖ + ‖diskWeightedBergmanZeroEquiv p f.derivBergman‖ := rfl
          _ = ‖f 0‖ + ‖f.derivBergman‖ := by rw [(diskWeightedBergmanZeroEquiv p).norm_map]
          _ ≤ ‖f 0‖ + Real.pi ^ (1 / p) * ‖f.derivBergman‖ :=
            add_le_add_right (le_mul_of_one_le_left (norm_nonneg _) hpi_ge_one) _
          _ = ‖f‖ := (DiskWeightedDirichletSpace.norm_eq_add_derivBergman f).symm).continuous
    continuous_invFun :=
      (LinearMap.mkContinuous e.symm.toLinearMap (1 + Real.pi ^ (1 / p)) fun h ↦ by
        have h0 : ‖e.symm h 0‖ ≤ ‖h‖ := DiskDirichletSpace.norm_apply_zero_le h
        have hd : ‖(e.symm h).derivBergman‖ ≤ ‖h‖ := by
          have hd_eq : (e.symm h).derivBergman = (diskWeightedBergmanZeroEquiv p).symm
              h.derivBergman := DiskWeightedBergmanSpace.ext fun z hz ↦ by
            rw [DiskWeightedDirichletSpace.derivBergman_apply_of_mem _ hz,
              diskWeightedBergmanZeroEquiv_symm_apply]
            exact h.deriv_eq_derivBergman hz
          rw [hd_eq, LinearIsometryEquiv.norm_map]
          exact DiskDirichletSpace.norm_derivBergman_le h
        rw [DiskWeightedDirichletSpace.norm_eq_add_derivBergman]
        calc ‖e.symm h 0‖ + Real.pi ^ (1 / p) * ‖(e.symm h).derivBergman‖
            ≤ ‖h‖ + Real.pi ^ (1 / p) * ‖h‖ :=
              add_le_add h0 (mul_le_mul_of_nonneg_left hd (by positivity))
          _ = (1 + Real.pi ^ (1 / p)) * ‖h‖ := by ring).continuous }

@[simp, grind =] theorem diskWeightedDirichletZeroEquiv_apply (p : ℝ) [Fact (1 ≤ p)]
    (f : DiskWeightedDirichletSpace p 0) (z : ℂ) :
    diskWeightedDirichletZeroEquiv p f z = f z := by rfl

@[simp, grind =] theorem diskWeightedDirichletZeroEquiv_symm_apply (p : ℝ) [Fact (1 ≤ p)]
    (h : DiskDirichletSpace p) (z : ℂ) :
    (diskWeightedDirichletZeroEquiv p).symm h z = h z := by rfl

/-! ### 2. Parseval and Property $(\star)$ for $A^2_\alpha(\mathbb{D})$ and
    $D^2_\alpha(\mathbb{D})$ -/

private lemma circleAverage_star_pow_mul_pow_eq_zero {m n : ℕ} (hmn : m ≠ n) {r : ℝ} :
    Real.circleAverage (fun z : ℂ ↦ star (z ^ m) * z ^ n) 0 r = 0 := by
  rw [Real.circleAverage_def]
  have hpt : ∀ θ : ℝ, star (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ n =
      ((r ^ (m + n) : ℝ) : ℂ) * Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (θ * Complex.I)) := by
    intro θ
    have hstar_r : star (r : ℂ) = (r : ℂ) := by simp
    have hexp : star (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp
    simp only [circleMap, zero_add, mul_pow, star_mul', star_pow, hstar_r, hexp]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      show ((r : ℂ) ^ m * Complex.exp (m * -(θ * Complex.I))) *
          ((r : ℂ) ^ n * Complex.exp (n * (θ * Complex.I))) =
        ((r : ℂ) ^ m * (r : ℂ) ^ n) *
          (Complex.exp (m * -(θ * Complex.I)) * Complex.exp (n * (θ * Complex.I))) by ring,
      ← pow_add, ← Complex.ofReal_pow, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  have hnm_int : ((n : ℤ) - (m : ℤ) : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hmn)
  have hnm_c : ((n : ℤ) - (m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hnm_int
  have hne : ((n : ℤ) - (m : ℤ) : ℂ) * Complex.I ≠ 0 := mul_ne_zero hnm_c Complex.I_ne_zero
  have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (θ * Complex.I)) = 0 := by
    have heq : (fun θ : ℝ ↦ Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (θ * Complex.I))) =
        (fun θ : ℝ ↦ Complex.exp ((((n : ℤ) - (m : ℤ) : ℂ) * Complex.I) * θ)) := by
      funext θ; congr 1; ring
    rw [heq, integral_exp_mul_complex hne]
    have hper : Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) =
        1 := by
      rw [show ((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [hper, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]
  rw [hint0, mul_zero, smul_zero]

/-- Orthogonality of monomials under `weightedDiskAreaMeasure α` (`-1 < α`). -/
theorem integral_star_pow_mul_pow_weightedDiskAreaMeasure (α : ℝ) [Fact (-1 < α)] (m n : ℕ) :
    ∫ z : ℂ, star (z ^ m) * z ^ n ∂weightedDiskAreaMeasure α =
      if m = n then ((‖DiskWeightedBergmanSpace.monomial 2 α n‖ ^ 2 : ℝ) : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]
    have hnorm : ‖DiskWeightedBergmanSpace.monomial 2 α m‖ ^ 2 =
        ∫ z : ℂ, ‖DiskWeightedBergmanSpace.monomial 2 α m z‖ ^ 2 ∂weightedDiskAreaMeasure α := by
      simpa only [Real.rpow_two] using
        DiskWeightedBergmanSpace.norm_rpow_eq_integral (DiskWeightedBergmanSpace.monomial 2 α m)
    have hint_sq :
        Integrable (fun z : ℂ ↦ ‖DiskWeightedBergmanSpace.monomial 2 α m z‖ ^ 2)
          (weightedDiskAreaMeasure α) := by
      simpa only [Real.rpow_two] using
        (DiskWeightedBergmanSpace.monomial 2 α m).integrable_norm_rpow
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_sq
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [hnorm, ← hcomm]
    refine integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
    dsimp only
    rw [DiskWeightedBergmanSpace.monomial_apply_of_mem 2 α m hz, mul_comm, Complex.star_def,
      Complex.mul_conj', Complex.ofReal_pow]
  · simp only [hmn, ↓reduceIte]
    have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ star (z ^ m) * z ^ n)
        (weightedDiskAreaMeasure α) :=
      aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn (by fun_prop)
    have hint : Integrable (fun z : ℂ ↦ star (z ^ m) * z ^ n) (weightedDiskAreaMeasure α) :=
      (integrable_const (1 : ℝ)).mono' hmeas <|
        (ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
          have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
          rw [norm_mul, norm_star, norm_pow, norm_pow]
          calc ‖z‖ ^ m * ‖z‖ ^ n ≤ 1 * 1 :=
                mul_le_mul (pow_le_one₀ (norm_nonneg z) hz1) (pow_le_one₀ (norm_nonneg z) hz1)
                  (pow_nonneg (norm_nonneg z) _) zero_le_one
            _ = 1 := mul_one 1
    rw [integral_weightedDiskAreaMeasure_eq_integral_circleAverage hint]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r _ ↦ ?_
    rw [circleAverage_star_pow_mul_pow_eq_zero hmn, smul_zero]

private lemma sum_smul_weightedBergman_monomial_apply {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (I : Finset ℕ) (c : ℕ → ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (∑ k ∈ I, c k • DiskWeightedBergmanSpace.monomial p α k) z = ∑ k ∈ I, c k * z ^ k := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, DiskWeightedBergmanSpace.add_apply,
      DiskWeightedBergmanSpace.smul_apply,
      DiskWeightedBergmanSpace.monomial_apply_of_mem p α a hz, ih]

private lemma norm_sq_sum_smul_monomial (α : ℝ) [Fact (-1 < α)] (c : ℕ → ℂ) (I : Finset ℕ) :
    ‖∑ k ∈ I, c k • DiskWeightedBergmanSpace.monomial 2 α k‖ ^ 2 =
      ∑ k ∈ I, ‖c k‖ ^ 2 * ‖DiskWeightedBergmanSpace.monomial 2 α k‖ ^ 2 := by
  classical
  let s : DiskWeightedBergmanSpace 2 α := ∑ k ∈ I, c k • DiskWeightedBergmanSpace.monomial 2 α k
  have hnorm : ((‖s‖ ^ 2 : ℝ) : ℂ) = ∫ z : ℂ, star (s z) * s z ∂weightedDiskAreaMeasure α := by
    have hr : ‖s‖ ^ 2 = ∫ z : ℂ, ‖s z‖ ^ 2 ∂weightedDiskAreaMeasure α := by
      simpa only [Real.rpow_two] using DiskWeightedBergmanSpace.norm_rpow_eq_integral s
    have hint_sq : Integrable (fun z : ℂ ↦ ‖s z‖ ^ 2) (weightedDiskAreaMeasure α) := by
      simpa only [Real.rpow_two] using s.integrable_norm_rpow
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_sq
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [hr, ← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  have hint_term (m n : ℕ) :
      Integrable (fun z : ℂ ↦ (star (c m) * c n) * (star (z ^ m) * z ^ n))
        (weightedDiskAreaMeasure α) :=
    (integrable_const (‖c m‖ * ‖c n‖)).mono'
      (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn (by fun_prop))
      ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
        have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
        rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star, norm_pow, norm_pow]
        calc (‖c m‖ * ‖c n‖) * (‖z‖ ^ m * ‖z‖ ^ n)
            ≤ (‖c m‖ * ‖c n‖) * (1 * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (pow_le_one₀ (norm_nonneg z) hz1) (pow_le_one₀ (norm_nonneg z) hz1)
                  (pow_nonneg (norm_nonneg z) _) zero_le_one) (by positivity)
          _ = ‖c m‖ * ‖c n‖ := by ring)
  have hcongr : ∫ z : ℂ, star (s z) * s z ∂weightedDiskAreaMeasure α =
      ∫ z : ℂ, ∑ m ∈ I, ∑ n ∈ I, (star (c m) * c n) * (star (z ^ m) * z ^ n)
        ∂weightedDiskAreaMeasure α := by
    refine integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
    dsimp only [s]
    rw [sum_smul_weightedBergman_monomial_apply I c hz, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_mul']; ring
  rw [hcongr, MeasureTheory.integral_finsetSum I fun m _ ↦
      integrable_finsetSum I fun n _ ↦ hint_term m n] at hnorm
  have hsum_eq :
      (∑ m ∈ I, ∫ z : ℂ, ∑ n ∈ I, (star (c m) * c n) * (star (z ^ m) * z ^ n)
        ∂weightedDiskAreaMeasure α) =
      ((∑ m ∈ I, ‖c m‖ ^ 2 * ‖DiskWeightedBergmanSpace.monomial 2 α m‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [MeasureTheory.integral_finsetSum I fun n _ ↦ hint_term m n]
    simp_rw [integral_const_mul, integral_star_pow_mul_pow_weightedDiskAreaMeasure α m,
      mul_ite, mul_zero, Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
      ← Complex.ofReal_pow, mul_comm (star (c m)) (c m), Complex.star_def, Complex.mul_conj',
      Complex.ofReal_pow]
  rw [hsum_eq] at hnorm
  exact Complex.ofReal_inj.mp hnorm

private lemma summable_norm_taylorCoeff_mul_pow_of_lt {α : ℝ} [Fact (-1 < α)]
    (f : DiskWeightedBergmanSpace 2 α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖DiskWeightedBergmanSpace.taylorCoeffCLM 2 α n f‖ * r ^ n) := by
  let ρ : ℝ := (1 + r) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have hr_lt_ρ : r < ρ := by dsimp [ρ]; linarith
  have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hρ_pos.le]; exact hρ_lt
  have hzero : Tendsto
      (fun n : ℕ ↦ ‖DiskWeightedBergmanSpace.taylorCoeffCLM 2 α n f * ((ρ : ℝ) : ℂ) ^ n‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero] using
      (f.hasSum_taylorCoeffCLM_mul_pow hmem).summable.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hzero).2 1 zero_lt_one)
  rw [← summable_nat_add_iff N]
  have hgeom : Summable (fun k : ℕ ↦ (r / ρ) ^ (k + N)) :=
    (summable_nat_add_iff N).mpr (summable_geometric_of_lt_one (div_nonneg hr0 hρ_pos.le)
      ((div_lt_one hρ_pos).mpr hr_lt_ρ))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
  have hk := hN (k + N) (by omega)
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg hρ_pos.le] at hk
  have hmul : (‖DiskWeightedBergmanSpace.taylorCoeffCLM 2 α (k + N) f‖ * ρ ^ (k + N)) *
      (r / ρ) ^ (k + N) =
      ‖DiskWeightedBergmanSpace.taylorCoeffCLM 2 α (k + N) f‖ * r ^ (k + N) := by
    rw [div_pow r ρ, mul_assoc, mul_comm (ρ ^ (k + N)),
      div_mul_cancel₀ _ (pow_pos hρ_pos _).ne']
  calc ‖DiskWeightedBergmanSpace.taylorCoeffCLM 2 α (k + N) f‖ * r ^ (k + N)
      = (‖DiskWeightedBergmanSpace.taylorCoeffCLM 2 α (k + N) f‖ * ρ ^ (k + N)) *
          (r / ρ) ^ (k + N) := hmul.symm
    _ ≤ 1 * (r / ρ) ^ (k + N) := mul_le_mul_of_nonneg_right hk.le (by positivity)
    _ = (r / ρ) ^ (k + N) := one_mul _

/-- Orthogonal Parseval identity on $A^2_\alpha(\mathbb{D})$ (`-1 < α`). -/
theorem diskWeightedBergman_hasSum_norm_sq (α : ℝ) [Fact (-1 < α)]
    (f : DiskWeightedBergmanSpace 2 α) :
    HasSum (fun n : ℕ ↦
      ‖DiskWeightedBergmanSpace.taylorCoeffCLM 2 α n f‖ ^ 2 *
        ‖DiskWeightedBergmanSpace.monomial 2 α n‖ ^ 2) (‖f‖ ^ 2) := by
  let c : ℕ → ℂ := fun n ↦ DiskWeightedBergmanSpace.taylorCoeffCLM 2 α n f
  let w : ℕ → ℝ := fun n ↦ ‖DiskWeightedBergmanSpace.monomial 2 α n‖ ^ 2
  have hrad_hasSum : ∀ r : ℝ, ∀ hr0 : 0 ≤ r, ∀ hr1 : r < 1,
      HasSum (fun n : ℕ ↦ ‖c n‖ ^ 2 * r ^ (2 * n) * w n)
        (‖DiskWeightedBergmanSpace.radDil 2 α r hr0 hr1.le f‖ ^ 2) := by
    intro r hr0 hr1
    let fr := DiskWeightedBergmanSpace.radDil 2 α r hr0 hr1.le f
    let S (N : ℕ) : DiskWeightedBergmanSpace 2 α :=
      ∑ n ∈ Finset.range N, (c n * (r : ℂ) ^ n) • DiskWeightedBergmanSpace.monomial 2 α n
    have hsumm_abs := summable_norm_taylorCoeff_mul_pow_of_lt f hr0 hr1
    have hS_lim : Tendsto S atTop (𝓝 fr) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      let K : ℝ := (α + 1) ^ (-(1 / 2 : ℝ))
      have hK_pos : 0 < K := Real.rpow_pos_of_pos (by linarith [(Fact.out : -1 < α)]) _
      have htail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ‖c (k + N)‖ * r ^ (k + N)) atTop (𝓝 0) := by
        have heq : (fun N : ℕ ↦ ∑' k : ℕ, ‖c (k + N)‖ * r ^ (k + N)) =
            fun N : ℕ ↦ (∑' n : ℕ, ‖c n‖ * r ^ n) -
              ∑ n ∈ Finset.range N, ‖c n‖ * r ^ n := by
          funext N; exact eq_sub_of_add_eq' (hsumm_abs.sum_add_tsum_nat_add N)
        rw [heq]
        simpa only [sub_self, c] using
          (tendsto_const_nhds (x := ∑' n : ℕ, ‖c n‖ * r ^ n)).sub
            hsumm_abs.hasSum.tendsto_sum_nat
      filter_upwards [(tendsto_order.mp htail).2 (ε / K) (div_pos hε hK_pos)] with N hN
      rw [dist_comm, dist_eq_norm]
      have hpt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ‖(fr - S N) z‖ ≤ ∑' k : ℕ, ‖c (k + N)‖ * r ^ (k + N) := by
        intro z hz
        have hrz : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
          exact (mul_le_of_le_one_left (norm_nonneg z) hr1.le).trans_lt (mem_ball_zero_iff.mp hz)
        have hsum_z : HasSum (fun n : ℕ ↦ (c n * (r : ℂ) ^ n) * z ^ n) (fr z) := by
          rw [DiskWeightedBergmanSpace.radDil_apply_of_mem r hr0 hr1.le f hz]
          exact (f.hasSum_taylorCoeffCLM_mul_pow hrz).congr_fun fun n ↦ by rw [mul_pow]; ring
        have hsub : (fr - S N) z = ∑' k : ℕ, (c (k + N) * (r : ℂ) ^ (k + N)) * z ^ (k + N) := by
          rw [DiskWeightedBergmanSpace.sub_apply, sum_smul_weightedBergman_monomial_apply _ _ hz,
            ← hsum_z.tsum_eq]
          exact (eq_sub_of_add_eq' (hsum_z.summable.sum_add_tsum_nat_add N)).symm
        rw [hsub]
        have hnorm_sum : Summable (fun k : ℕ ↦ ‖(c (k + N) * (r : ℂ) ^ (k + N)) * z ^ (k + N)‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
            rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_of_nonneg hr0]
            exact mul_le_of_le_one_right (by positivity)
              (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le))
            ((summable_nat_add_iff N).mpr hsumm_abs)
        calc ‖∑' k : ℕ, (c (k + N) * (r : ℂ) ^ (k + N)) * z ^ (k + N)‖
            ≤ ∑' k : ℕ, ‖(c (k + N) * (r : ℂ) ^ (k + N)) * z ^ (k + N)‖ :=
              norm_tsum_le_tsum_norm hnorm_sum
          _ ≤ ∑' k : ℕ, ‖c (k + N)‖ * r ^ (k + N) :=
              hnorm_sum.tsum_le_tsum (fun k ↦ by
                rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_of_nonneg hr0]
                exact mul_le_of_le_one_right (by positivity)
                  (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le))
                ((summable_nat_add_iff N).mpr hsumm_abs)
      have hbd := DiskWeightedBergmanSpace.norm_le_of_forall_mem_ball_norm_le
        (tsum_nonneg fun _ ↦ by positivity) hpt
      have hmul_lt := mul_lt_mul_of_pos_left hN hK_pos
      rw [mul_div_cancel₀ _ hK_pos.ne'] at hmul_lt
      exact hbd.trans_lt hmul_lt
    have hS_norm_lim : Tendsto (fun N : ℕ ↦ ‖S N‖ ^ 2) atTop (𝓝 (‖fr‖ ^ 2)) :=
      (hS_lim.norm.pow 2)
    have hS_sq (N : ℕ) :
        ‖S N‖ ^ 2 = ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n) * w n := by
      rw [norm_sq_sum_smul_monomial]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr0, mul_pow, ← pow_mul, mul_comm n 2]
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
    exact hS_norm_lim.congr fun N ↦ hS_sq N
  have hs : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2 * w n) := by
    refine summable_of_sum_range_le (c := ‖f‖ ^ 2) (fun _ ↦ by positivity) fun N ↦ ?_
    have hlim : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n) * w n)
        (𝓝[<] (1 : ℝ)) (𝓝 (∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * w n)) := by
      have hcont : Continuous (fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n) * w n) :=
        by fun_prop
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    calc ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n) * w n
        ≤ ∑' n : ℕ, ‖c n‖ ^ 2 * r ^ (2 * n) * w n :=
          (hrad_hasSum r hr0.le hr1).summable.sum_le_tsum _ fun _ _ ↦ by positivity
      _ = ‖DiskWeightedBergmanSpace.radDil 2 α r hr0.le hr1.le f‖ ^ 2 :=
          (hrad_hasSum r hr0.le hr1).tsum_eq
      _ ≤ ‖f‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (DiskWeightedBergmanSpace.norm_radDil_le r hr0.le hr1.le f) 2
  have hle_sum : ‖f‖ ^ 2 ≤ ∑' n : ℕ, ‖c n‖ ^ 2 * w n := by
    have hrad_lim : Tendsto
        (fun r : ℝ ↦ ‖if h : 0 ≤ r ∧ r ≤ 1 then
          DiskWeightedBergmanSpace.radDil 2 α r h.1 h.2 f else f‖ ^ 2)
        (𝓝[<] (1 : ℝ)) (𝓝 (‖f‖ ^ 2)) :=
      (DiskWeightedBergmanSpace.tendsto_radDil f).norm.pow 2
    refine le_of_tendsto hrad_lim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hif : (if h : 0 ≤ r ∧ r ≤ 1 then
        DiskWeightedBergmanSpace.radDil 2 α r h.1 h.2 f else f) =
        DiskWeightedBergmanSpace.radDil 2 α r hr0.le hr1.le f := by
      split_ifs with h
      · rfl
      · exact absurd ⟨hr0.le, hr1.le⟩ h
    rw [hif, ← (hrad_hasSum r hr0.le hr1).tsum_eq]
    refine (hrad_hasSum r hr0.le hr1).summable.tsum_le_tsum (fun n ↦ ?_) hs
    have hr2n : r ^ (2 * n) ≤ 1 := pow_le_one₀ hr0.le hr1.le
    calc ‖c n‖ ^ 2 * r ^ (2 * n) * w n
        = (‖c n‖ ^ 2 * w n) * r ^ (2 * n) := by ring
      _ ≤ (‖c n‖ ^ 2 * w n) * 1 := mul_le_mul_of_nonneg_left hr2n (by positivity)
      _ = ‖c n‖ ^ 2 * w n := mul_one _
  have hsum_le : ∑' n : ℕ, ‖c n‖ ^ 2 * w n ≤ ‖f‖ ^ 2 := by
    refine hs.tsum_le_of_sum_le fun s ↦ ?_
    obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
    calc ∑ n ∈ s, ‖c n‖ ^ 2 * w n ≤ ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * w n :=
          Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ by positivity
      _ ≤ ‖f‖ ^ 2 := by
          have hlim : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n) * w n)
              (𝓝[<] (1 : ℝ)) (𝓝 (∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * w n)) := by
            have hcont : Continuous (fun r : ℝ ↦
                ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n) * w n) := by fun_prop
            simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
          refine le_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
          calc ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n) * w n
              ≤ ‖DiskWeightedBergmanSpace.radDil 2 α r hr0.le hr1.le f‖ ^ 2 := by
                rw [← (hrad_hasSum r hr0.le hr1).tsum_eq]
                exact (hrad_hasSum r hr0.le hr1).summable.sum_le_tsum _ fun _ _ ↦ by positivity
            _ ≤ ‖f‖ ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _)
                  (DiskWeightedBergmanSpace.norm_radDil_le r hr0.le hr1.le f) 2
  rw [← le_antisymm hsum_le hle_sum]
  exact hs.hasSum

private lemma summable_mul_iff_of_isEquivalent {u v c : ℕ → ℝ} (huv : u ~[atTop] v)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 < v n) (hc : ∀ n, 0 ≤ c n) :
    Summable (fun n ↦ c n * u n) ↔ Summable (fun n ↦ c n * v n) := by
  have hlim : Tendsto (u / v) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun n ↦ (hv n).ne')).mp huv
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).1 (1 / 2) (by norm_num))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 2 (by norm_num))
  let N : ℕ := max N₁ N₂
  have hbd : ∀ n, N ≤ n → (1 / 2 : ℝ) * v n ≤ u n ∧ u n ≤ 2 * v n := fun n hn ↦ by
    have h1 := hN₁ n ((le_max_left _ _).trans hn)
    have h2 := hN₂ n ((le_max_right _ _).trans hn)
    rw [Pi.div_apply, lt_div_iff₀ (hv n)] at h1
    rw [Pi.div_apply, div_lt_iff₀ (hv n)] at h2
    exact ⟨h1.le, h2.le⟩
  nth_rw 1 [← summable_nat_add_iff N]
  nth_rw 2 [← summable_nat_add_iff N]
  refine ⟨fun h ↦ Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hc _) (hv _).le) (fun k ↦ ?_)
        (h.mul_left 2),
      fun h ↦ Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hc _) (hu _)) (fun k ↦ ?_)
        (h.mul_left 2)⟩
  · have hle := (hbd (k + N) (Nat.le_add_left N k)).1
    nlinarith [hc (k + N), hv (k + N)]
  · have hle := (hbd (k + N) (Nat.le_add_left N k)).2
    nlinarith [hc (k + N), hv (k + N)]

/-- Asymptotic equivalence `‖monomial 2 α n‖^2 ~ Γ(α + 1) * (n + 1)^(-(α + 1))` using
`Real.isEquivalent_Gamma_natCast_add_one_add`. -/
theorem diskWeightedBergman_monomial_norm_sq_isEquivalent (α : ℝ) [Fact (-1 < α)] :
    (fun n : ℕ ↦ ‖DiskWeightedBergmanSpace.monomial 2 α n‖ ^ 2) ~[atTop]
      fun n : ℕ ↦ Real.Gamma (α + 1) * ((n + 1 : ℕ) : ℝ) ^ (-1 - α) := by
  have hgamma := Real.isEquivalent_Gamma_natCast_add_one_add (α + 1)
  have hnorm_eq (n : ℕ) :
      ‖DiskWeightedBergmanSpace.monomial 2 α n‖ ^ 2 =
        (n.factorial : ℝ) * Real.Gamma (α + 1) / Real.Gamma ((n : ℝ) + 1 + (α + 1)) := by
    have h := DiskWeightedBergmanSpace.norm_monomial_rpow (p := 2) (α := α) n
    rw [Real.rpow_two] at h
    rw [h, show (n : ℝ) * 2 / 2 + 1 = (n : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial,
      show (n : ℝ) * 2 / 2 + α + 2 = (n : ℝ) + 1 + (α + 1) by ring]
  have h1 : (fun n : ℕ ↦ ‖DiskWeightedBergmanSpace.monomial 2 α n‖ ^ 2) ~[atTop]
      fun n : ℕ ↦ Real.Gamma (α + 1) * (n : ℝ) ^ (-1 - α) := by
    have hdiv := Asymptotics.IsEquivalent.refl (l := atTop)
      (u := fun n : ℕ ↦ (n.factorial : ℝ) * Real.Gamma (α + 1)) |>.div hgamma
    refine (hdiv.congr_left (Eventually.of_forall fun n ↦ ?_)).congr_right ?_
    · simp [hnorm_eq n]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      rw [Pi.div_apply, show (-1 - α : ℝ) = -(α + 1) by ring, Real.rpow_neg hn_pos.le]
      field_simp [hfac_ne, (Real.rpow_pos_of_pos hn_pos (α + 1)).ne']
  have h2 : (fun n : ℕ ↦ Real.Gamma (α + 1) * (n : ℝ) ^ (-1 - α)) ~[atTop]
      fun n : ℕ ↦ Real.Gamma (α + 1) * ((n + 1 : ℕ) : ℝ) ^ (-1 - α) := by
    refine Asymptotics.IsEquivalent.refl.mul (Asymptotics.isEquivalent_of_tendsto_one ?_)
    have hdiv_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have heq : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 - 1 / ((n : ℝ) + 1) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp [hn1]; ring
      refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds))
    have hrpow_lim :
        Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (-1 - α)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (ContinuousAt.rpow continuousAt_id continuousAt_const
        (Or.inl (by norm_num : (1 : ℝ) ≠ 0))).tendsto.comp hdiv_lim
    refine hrpow_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [Pi.div_apply, ← Real.div_rpow hn_nonneg (by positivity)]
  exact h1.trans h2

private lemma diskWeightedBergman_monomial_succ_norm_sq_isEquivalent (α : ℝ) [Fact (-1 < α)] :
    (fun n : ℕ ↦ ‖DiskWeightedBergmanSpace.monomial 2 α (n + 1)‖ ^ 2) ~[atTop]
      fun n : ℕ ↦ Real.Gamma (α + 1) * ((n + 1 : ℕ) : ℝ) ^ (-1 - α) := by
  have h1 := (diskWeightedBergman_monomial_norm_sq_isEquivalent α).comp_tendsto
    (tendsto_add_atTop_nat 1)
  have h2 : (fun n : ℕ ↦ Real.Gamma (α + 1) * ((n + 1 + 1 : ℕ) : ℝ) ^ (-1 - α)) ~[atTop]
      fun n : ℕ ↦ Real.Gamma (α + 1) * ((n + 1 : ℕ) : ℝ) ^ (-1 - α) := by
    refine Asymptotics.IsEquivalent.refl.mul (Asymptotics.isEquivalent_of_tendsto_one ?_)
    have hdiv_lim : Tendsto (fun n : ℕ ↦ ((n + 1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 1) := by
      have heq : ∀ n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 + 1 / ((n : ℝ) + 1) := by
        intro n; have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp [hn1]
      refine Tendsto.congr (fun n ↦ (heq n).symm) ?_
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds))
    have hrpow_lim :
        Tendsto (fun n : ℕ ↦ (((n + 1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (-1 - α))
          atTop (𝓝 1) := by
      simpa [Function.comp_def] using (ContinuousAt.rpow continuousAt_id continuousAt_const
        (Or.inl (by norm_num : (1 : ℝ) ≠ 0))).tendsto.comp hdiv_lim
    refine hrpow_lim.congr fun n ↦ ?_
    rw [Pi.div_apply, ← Real.div_rpow (by positivity) (by positivity)]
  exact h1.trans h2

private lemma exists_diskWeightedBergman_two_of_summable (α : ℝ) [Fact (-1 < α)] (c : ℕ → ℂ)
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2 * ‖DiskWeightedBergmanSpace.monomial 2 α n‖ ^ 2)) :
    ∃ g : DiskWeightedBergmanSpace 2 α,
      ∀ n : ℕ, DiskWeightedBergmanSpace.taylorCoeffCLM 2 α n g = c n := by
  let s (N : ℕ) : DiskWeightedBergmanSpace 2 α :=
    ∑ k ∈ Finset.range N, c k • DiskWeightedBergmanSpace.monomial 2 α k
  have hs_coeff (N n : ℕ) :
      DiskWeightedBergmanSpace.taylorCoeffCLM 2 α n (s N) = if n < N then c n else 0 := by
    simp only [s, map_sum, map_smul, DiskWeightedBergmanSpace.taylorCoeffCLM_monomial,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  have hnorm_sub {n m : ℕ} (hnm : n ≤ m) :
      ‖s m - s n‖ ^ 2 =
        ∑ k ∈ Finset.Ico n m, ‖c k‖ ^ 2 * ‖DiskWeightedBergmanSpace.monomial 2 α k‖ ^ 2 := by
    have hs_eq : s m - s n =
        ∑ k ∈ Finset.Ico n m, c k • DiskWeightedBergmanSpace.monomial 2 α k := by
      rw [Finset.sum_Ico_eq_sub _ hnm]
    rw [hs_eq, norm_sq_sum_smul_monomial]
  have hcauchy : CauchySeq s := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hc.hasSum.tendsto_sum_nat.cauchySeq (ε ^ 2)
      (sq_pos_of_pos hε)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩; wlog hnm : n ≤ m generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hnm)
    have hd := hN₀ m hm n hn
    rw [Real.dist_eq,
      ← Finset.sum_Ico_eq_sub (fun k ↦ ‖c k‖ ^ 2 * ‖DiskWeightedBergmanSpace.monomial 2 α k‖ ^ 2)
        hnm,
      abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity), ← hnorm_sub hnm,
      ← dist_eq_norm] at hd
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hd
  obtain ⟨g, hg_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨g, fun n ↦ ?_⟩
  exact tendsto_nhds_unique
    (((DiskWeightedBergmanSpace.taylorCoeffCLM 2 α n).continuous.tendsto g).comp hg_lim)
    (tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop n] with N hN; simp [hs_coeff, hN])

/-- **Remark 6.1(3) ($p = 2$, repaired exponent)**: explicit-exponent Taylor coefficient
characterization for $A^2_\alpha(\mathbb{D})$ ($\alpha > -1$), with true exponent
`G = -1 - α = p - 3 - α`. -/
theorem mem_diskWeightedBergman_two_iff_summable (α : ℝ) (hα₀ : -1 < α) {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) :
    (∃ g : DiskWeightedBergmanSpace 2 α, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (g z)) ↔
      Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-1 - α) * a (n + 1) ^ (2 : ℝ)) := by
  let : Fact (-1 < α) := ⟨hα₀⟩
  have hα1 : 0 < α + 1 := by linarith
  have hgamma_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos hα1
  have hequiv := diskWeightedBergman_monomial_succ_norm_sq_isEquivalent α
  have hsum_iff :
      Summable (fun n : ℕ ↦ ‖(a n : ℂ)‖ ^ 2 * ‖DiskWeightedBergmanSpace.monomial 2 α n‖ ^ 2) ↔
        Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-1 - α) * a (n + 1) ^ (2 : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    have h1 := summable_mul_iff_of_isEquivalent hequiv
      (fun n ↦ sq_nonneg _)
      (fun n ↦ mul_pos hgamma_pos (Real.rpow_pos_of_pos (by positivity) _))
      (fun n ↦ sq_nonneg ‖(a (n + 1) : ℂ)‖)
    rw [h1]
    refine ⟨fun h ↦ (h.mul_left (Real.Gamma (α + 1))⁻¹).congr fun n ↦ ?_,
        fun h ↦ (h.mul_left (Real.Gamma (α + 1))).congr fun n ↦ ?_⟩
    · rw [Complex.norm_of_nonneg (ha_nn (n + 1)), Real.rpow_two]
      field_simp [hgamma_pos.ne']
    · rw [Complex.norm_of_nonneg (ha_nn (n + 1)), Real.rpow_two]; ring
  rw [← hsum_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ha2 ↦ ?_⟩
  · have hcoeff := (entireTaylorCoeff_of_hasSum_ball zero_lt_one hg).2
    exact (diskWeightedBergman_hasSum_norm_sq α g).summable.congr fun n ↦ by
      rw [diskWeightedBergman_taylorCoeffCLM_eq_entireTaylorCoeff, hcoeff n]
  · obtain ⟨g, hg_coeff⟩ := exists_diskWeightedBergman_two_of_summable α (fun n ↦ (a n : ℂ)) ha2
    exact ⟨g, fun z hz ↦ by simpa [hg_coeff] using g.hasSum_taylorCoeffCLM_mul_pow hz⟩

/-- **Property $(\star)$ for $A^2_\alpha(\mathbb{D})$** (`-1 < α < 0`) with true exponent
`G = -1 - α = p - 3 - α`. -/
theorem hasMonotoneTaylorProperty_diskWeightedBergman_two (α : ℝ) [Fact (-1 < α)] (hα : α < 0) :
    HasMonotoneTaylorProperty (DiskWeightedBergmanSpace 2 α) 2 where
  exists_exponent := ⟨-1 - α, by linarith, fun _ ha_nn _ ↦
    mem_diskWeightedBergman_two_iff_summable α Fact.out ha_nn⟩

/-- **Remark 6.1(2) ($p = 2$)**: explicit-exponent Taylor coefficient characterization for
$D^2_\alpha(\mathbb{D})$ ($\alpha > -1$), with exponent `G = 1 - α = 2p - 3 - α`. -/
theorem mem_diskWeightedDirichlet_two_iff_summable (α : ℝ) (hα₀ : -1 < α) {a : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) :
    (∃ g : DiskWeightedDirichletSpace 2 α, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (g z)) ↔
      Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (1 - α) * a (n + 1) ^ (2 : ℝ)) := by
  let : Fact (-1 < α) := ⟨hα₀⟩
  have hα1 : 0 < α + 1 := by linarith
  have hgamma_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos hα1
  let c : ℕ → ℂ := fun n ↦ ((n : ℂ) + 1) * (a (n + 1) : ℂ)
  have hequiv := diskWeightedBergman_monomial_norm_sq_isEquivalent α
  have hc_iff :
      Summable (fun n : ℕ ↦ ‖c n‖ ^ 2 * ‖DiskWeightedBergmanSpace.monomial 2 α n‖ ^ 2) ↔
        Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (1 - α) * a (n + 1) ^ (2 : ℝ)) := by
    have h1 := summable_mul_iff_of_isEquivalent hequiv
      (fun n ↦ sq_nonneg _)
      (fun n ↦ mul_pos hgamma_pos (Real.rpow_pos_of_pos (by positivity) _))
      (fun n ↦ sq_nonneg ‖c n‖)
    rw [h1]
    have hterm (n : ℕ) :
        ‖c n‖ ^ 2 * (Real.Gamma (α + 1) * ((n + 1 : ℕ) : ℝ) ^ (-1 - α)) =
          Real.Gamma (α + 1) * (((n + 1 : ℕ) : ℝ) ^ (1 - α) * a (n + 1) ^ (2 : ℝ)) := by
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hcn : ‖c n‖ = ((n + 1 : ℕ) : ℝ) * a (n + 1) := by
        dsimp [c]
        rw [norm_mul, show (n : ℂ) + 1 = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_of_nonneg hn_pos.le, Complex.norm_of_nonneg (ha_nn (n + 1))]
      rw [hcn, mul_pow, Real.rpow_two,
        show ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two],
        show Real.Gamma (α + 1) * ((n + 1 : ℕ) : ℝ) ^ (-1 - α) =
          Real.Gamma (α + 1) * ((n + 1 : ℕ) : ℝ) ^ (-1 - α) by rfl]
      have hradd : ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-1 - α) =
          ((n + 1 : ℕ) : ℝ) ^ (1 - α) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      linear_combination (Real.Gamma (α + 1) * a (n + 1) ^ 2) * hradd
    simp_rw [hterm]
    exact ⟨fun h ↦ (h.mul_left (Real.Gamma (α + 1))⁻¹).congr fun n ↦ by
        field_simp [hgamma_pos.ne'],
      fun h ↦ h.mul_left _⟩
  rw [← hc_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · have hcoeff := (entireTaylorCoeff_of_hasSum_ball zero_lt_one hg).2
    have hderiv_coeff (k : ℕ) :
        DiskWeightedBergmanSpace.taylorCoeffCLM 2 α k g.derivBergman = c k := by
      rw [diskWeightedBergman_taylorCoeffCLM_eq_entireTaylorCoeff]
      have hev : (g.derivBergman : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] deriv (g : ℂ → ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
        exact g.derivBergman_apply_of_mem hz
      rw [entireTaylorCoeff_congr_nhds hev, entireTaylorCoeff_def, ← iteratedDeriv_succ']
      have hk1 := hcoeff (k + 1)
      rw [entireTaylorCoeff_def, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one] at hk1
      have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hk_ne : (k : ℂ) + 1 ≠ 0 := mod_cast Nat.succ_ne_zero k
      dsimp [c] at *
      field_simp [hfac_ne, hk_ne] at hk1 ⊢
      linear_combination hk1
    exact (diskWeightedBergman_hasSum_norm_sq α g.derivBergman).summable.congr fun k ↦ by
      rw [hderiv_coeff k]
  · obtain ⟨h, hh_coeff⟩ := exists_diskWeightedBergman_two_of_summable α c hsum
    let g : DiskWeightedDirichletSpace 2 α :=
      DiskWeightedDirichletSpace.ofZeroDeriv (a 0 : ℂ) h
    have hg_coeff (n : ℕ) : entireTaylorCoeff g n = (a n : ℂ) := by
      cases n with
      | zero =>
        rw [entireTaylorCoeff_zero_apply]
        exact DiskWeightedDirichletSpace.ofZeroDeriv_apply_zero _ _
      | succ k =>
        have hev : deriv (g : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] (h : ℂ → ℂ) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
          rw [← g.derivBergman_apply_of_mem hz,
            DiskWeightedDirichletSpace.derivBergman_ofZeroDeriv]
        rw [entireTaylorCoeff_def, iteratedDeriv_succ', hev.iteratedDeriv_eq k]
        have hhk : entireTaylorCoeff h k = c k := by
          rw [← diskWeightedBergman_taylorCoeffCLM_eq_entireTaylorCoeff]; exact hh_coeff k
        rw [entireTaylorCoeff_def] at hhk
        have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have hk_ne : (k : ℂ) + 1 ≠ 0 := mod_cast Nat.succ_ne_zero k
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        dsimp [c] at hhk
        field_simp [hfac_ne, hk_ne] at hhk ⊢
        linear_combination hhk
    refine ⟨g, fun z hz ↦ ?_⟩
    have hts := hasSum_entireTaylorCoeff_mul_pow_ball g.differentiableOn hz
    exact hts.congr_fun fun n ↦ by rw [hg_coeff n]

/-- **Property $(\star)$ for $D^2_\alpha(\mathbb{D})$** (`-1 < α < 2`) with exponent
`G = 1 - α = 2p - 3 - α`. -/
theorem hasMonotoneTaylorProperty_diskWeightedDirichlet_two (α : ℝ) [Fact (-1 < α)] (hα : α < 2) :
    HasMonotoneTaylorProperty (DiskWeightedDirichletSpace 2 α) 2 where
  exists_exponent := ⟨1 - α, by linarith, fun _ ha_nn _ ↦
    mem_diskWeightedDirichlet_two_iff_summable α Fact.out ha_nn⟩

/-! ### 3. Counterexample to Remark 6.1(3) Printed Exponent -/

/-- **Printed Exponent Counterexample (Remark 6.1(3), `main.tex` L471)**: on $A^4_0(\mathbb{D})$
(`p = 4`, `α = 0`, satisfying `1 < p < ∞` and `-1 < α < p - 2 = 2`), the non-negative antitone
sequence `a n = (n + 1)⁻¹` defines an element of `DiskWeightedBergmanSpace 4 0`, whereas the
printed test series with exponent `2p - 3 - α = 5` diverges. -/
theorem counterexample_remark_bergman_printed_exponent :
    ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Antitone a ∧
      (∃ g : DiskWeightedBergmanSpace 4 0, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (g z)) ∧
      ¬ Summable (fun n : ℕ ↦
          ((n + 1 : ℕ) : ℝ) ^ (2 * (4 : ℝ) - 3 - 0) * a (n + 1) ^ (4 : ℝ)) := by
  let : Fact (1 ≤ (4 : ℝ)) := ⟨by norm_num⟩
  let : Fact (-1 < (0 : ℝ)) := ⟨by norm_num⟩
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  refine ⟨a, fun n ↦ by positivity, fun m n hmn ↦ ?_, ?_, ?_⟩
  · exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  · let f : ℂ → ℂ := fun z ↦ ∑' n : ℕ, (a n : ℂ) * z ^ n
    have hf_hasSum (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
        HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (f z) := by
      have hsumm_norm : Summable (fun n : ℕ ↦ ‖(a n : ℂ) * z ^ n‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (summable_geometric_of_lt_one (norm_nonneg z) (mem_ball_zero_iff.mp hz))
        rw [norm_mul, Complex.norm_of_nonneg (by positivity), norm_pow]
        have ha_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) _) ha_le
      exact hsumm_norm.of_norm.hasSum
    have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
      (entireTaylorCoeff_of_hasSum_ball zero_lt_one hf_hasSum).1
    have hf_bound (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
        ‖f z‖ ≤ (18 * (2 : ℝ) ^ (1 / 8 : ℝ)) * (1 - ‖z‖ ^ 2) ^ (-(1 / 8 : ℝ)) := by
      let r : ℝ := ‖z‖
      have hr0 : 0 ≤ r := norm_nonneg z
      have hr1 : r < 1 := mem_ball_zero_iff.mp hz
      have hsumm_r : Summable (fun n : ℕ ↦ a n * r ^ n) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
          (summable_geometric_of_lt_one hr0 hr1)
        exact mul_le_of_le_one_left (pow_nonneg hr0 _)
          (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hr1⟩)
      have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
      have h1mr_le : 1 - r ≤ 1 := by linarith
      have hneglog_nonneg : 0 ≤ -Real.log (1 - r) :=
        neg_nonneg.mpr (Real.log_nonpos h1mr_pos.le h1mr_le)
      have hsum_le_log : ∑' n : ℕ, a n * r ^ n ≤ 2 + 2 * (-Real.log (1 - r)) := by
        rcases le_or_gt r (1 / 2) with hr_half | hr_half
        · have hgeom : ∑' n : ℕ, a n * r ^ n ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
            refine hsumm_r.tsum_le_tsum (fun n ↦ ?_)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))
            calc a n * r ^ n ≤ 1 * (1 / 2 : ℝ) ^ n :=
                  mul_le_mul (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
                    (pow_le_pow_left₀ hr0 hr_half n) (pow_nonneg hr0 _) zero_le_one
              _ = (1 / 2 : ℝ) ^ n := one_mul _
          rw [tsum_geometric_two] at hgeom
          linarith
        · have hle : ∑' n : ℕ, a n * r ^ n ≤ 2 * ∑' n : ℕ, r ^ (n + 1) / ((n : ℝ) + 1) := by
            rw [← tsum_mul_left]
            refine hsumm_r.tsum_le_tsum (fun n ↦ ?_) (hlog.summable.mul_left 2)
            dsimp [a]
            have h12r : 1 ≤ 2 * r := by linarith
            calc ((n : ℝ) + 1)⁻¹ * r ^ n ≤ (2 * r) * (((n : ℝ) + 1)⁻¹ * r ^ n) :=
                  le_mul_of_one_le_left (by positivity) h12r
              _ = 2 * (r ^ (n + 1) / ((n : ℝ) + 1)) := by rw [pow_succ]; ring
          rw [hlog.tsum_eq] at hle
          linarith
      have hlog_rpow : -Real.log (1 - r) ≤ 8 * (1 - r) ^ (-(1 / 8 : ℝ)) := by
        let u : ℝ := (1 / 8 : ℝ) * (-Real.log (1 - r))
        have hu_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        have hexp_eq : Real.exp u = (1 - r) ^ (-(1 / 8 : ℝ)) := by
          dsimp [u]
          rw [show (1 / 8 : ℝ) * (-Real.log (1 - r)) = Real.log (1 - r) * -(1 / 8 : ℝ) by ring,
            ← Real.rpow_def_of_pos h1mr_pos]
        rw [hexp_eq] at hu_exp
        dsimp [u] at hu_exp
        linarith
      have hr2_pos : 0 < 1 - r ^ 2 := by nlinarith
      have hr2_le : 1 - r ^ 2 ≤ 1 := by nlinarith
      have h1mr_ge : (1 - r ^ 2) / 2 ≤ 1 - r := by nlinarith
      have hrpow_cmp : (1 - r) ^ (-(1 / 8 : ℝ)) ≤ (2 : ℝ) ^ (1 / 8 : ℝ) *
          (1 - r ^ 2) ^ (-(1 / 8 : ℝ)) := by
        calc (1 - r) ^ (-(1 / 8 : ℝ)) ≤ ((1 - r ^ 2) / 2) ^ (-(1 / 8 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h1mr_ge (by norm_num)
          _ = (1 - r ^ 2) ^ (-(1 / 8 : ℝ)) / (2 : ℝ) ^ (-(1 / 8 : ℝ)) :=
              Real.div_rpow hr2_pos.le zero_le_two _
          _ = (2 : ℝ) ^ (1 / 8 : ℝ) * (1 - r ^ 2) ^ (-(1 / 8 : ℝ)) := by
              rw [Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
      have hone_le_rpow : 1 ≤ (2 : ℝ) ^ (1 / 8 : ℝ) * (1 - r ^ 2) ^ (-(1 / 8 : ℝ)) := by
        have h1 : 1 ≤ (2 : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
        have h2 : 1 ≤ (1 - r ^ 2) ^ (-(1 / 8 : ℝ)) := by
          rw [Real.rpow_neg hr2_pos.le]
          exact one_le_inv₀ (Real.rpow_pos_of_pos hr2_pos _) |>.mpr
            (Real.rpow_le_one hr2_pos.le hr2_le (by norm_num))
        nlinarith
      have hnorm_f : ‖f z‖ ≤ ∑' n : ℕ, a n * r ^ n := by
        have hsumm_norm : Summable (fun n : ℕ ↦ ‖(a n : ℂ) * z ^ n‖) :=
          hsumm_r.congr fun n ↦ by
            rw [norm_mul, Complex.norm_of_nonneg (by positivity), norm_pow]
        calc ‖f z‖ ≤ ∑' n : ℕ, ‖(a n : ℂ) * z ^ n‖ := norm_tsum_le_tsum_norm hsumm_norm
          _ = ∑' n : ℕ, a n * r ^ n := tsum_congr fun n ↦ by
              rw [norm_mul, Complex.norm_of_nonneg (by positivity), norm_pow]
      calc ‖f z‖ ≤ 2 + 2 * (-Real.log (1 - r)) := hnorm_f.trans hsum_le_log
        _ ≤ 2 + 2 * (8 * (1 - r) ^ (-(1 / 8 : ℝ))) := by linarith
        _ ≤ 2 * ((2 : ℝ) ^ (1 / 8 : ℝ) * (1 - r ^ 2) ^ (-(1 / 8 : ℝ))) +
              16 * ((2 : ℝ) ^ (1 / 8 : ℝ) * (1 - r ^ 2) ^ (-(1 / 8 : ℝ))) := by linarith
        _ = (18 * (2 : ℝ) ^ (1 / 8 : ℝ)) * (1 - r ^ 2) ^ (-(1 / 8 : ℝ)) := by ring
    have hf_memLp : MemLp f (ENNReal.ofReal 4) (weightedDiskAreaMeasure 0) := by
      have hmeas : AEStronglyMeasurable f (weightedDiskAreaMeasure 0) :=
        aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn hf_diff.continuousOn
      rw [← integrable_norm_rpow_iff hmeas (by positivity) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by norm_num), Complex.weightedDiskAreaMeasure_zero]
      let : Fact (-1 < -(1 / 2 : ℝ)) := ⟨by norm_num⟩
      let C : ℝ := (18 * (2 : ℝ) ^ (1 / 8 : ℝ)) ^ (4 : ℝ)
      have hint_dom : Integrable (fun z : ℂ ↦ C * (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)))
          diskAreaMeasure :=
        (Complex.integrable_one_sub_norm_sq_rpow_diskAreaMeasure (-(1 / 2 : ℝ))).const_mul C
      refine hint_dom.mono' (aestronglyMeasurable_diskAreaMeasure_of_continuousOn
        (hf_diff.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr (by norm_num))) ?_
      filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hz2_pos : 0 < 1 - ‖z‖ ^ 2 := by
        have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
      have hpow4 := Real.rpow_le_rpow (norm_nonneg _) (hf_bound z hz) (by norm_num : (0 : ℝ) ≤ 4)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hz2_pos.le _),
        ← Real.rpow_mul hz2_pos.le,
        show (-(1 / 8 : ℝ)) * (4 : ℝ) = -(1 / 2 : ℝ) by norm_num] at hpow4
      exact hpow4
    let g := DiskWeightedBergmanSpace.mkOfDifferentiableOn 4 0 f hf_diff hf_memLp
    refine ⟨g, fun z hz ↦ ?_⟩
    rw [DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem 4 0 f hf_diff hf_memLp hz]
    exact hf_hasSum z hz
  · intro hsum
    have hlim : Tendsto
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (2 * (4 : ℝ) - 3 - 0) * a (n + 1) ^ (4 : ℝ))
        atTop (𝓝 0) := hsum.tendsto_atTop_zero
    have hge : ∀ n : ℕ, (1 / 16 : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) ^ (2 * (4 : ℝ) - 3 - 0) * a (n + 1) ^ (4 : ℝ) := fun n ↦ by
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2_le : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith
      have hexp : (2 * (4 : ℝ) - 3 - 0 : ℝ) = (5 : ℕ) := by norm_num
      have hexp4 : (4 : ℝ) = (4 : ℕ) := by norm_num
      rw [hexp, hexp4, Real.rpow_natCast, Real.rpow_natCast]
      dsimp [a]
      push_cast
      rw [inv_pow]
      have hden : ((n : ℝ) + 1 + 1) ^ 4 ≤ (2 * ((n : ℝ) + 1)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      calc (1 / 16 : ℝ) ≤ ((n : ℝ) + 1) / 16 := by
            linarith [Nat.cast_nonneg (α := ℝ) n]
        _ = ((n : ℝ) + 1) ^ 5 * ((2 * ((n : ℝ) + 1)) ^ 4)⁻¹ := by
            field_simp [hn1_pos.ne']; ring
        _ ≤ ((n : ℝ) + 1) ^ 5 * (((n : ℝ) + 1 + 1) ^ 4)⁻¹ := by
            gcongr
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 / 16) (by norm_num))
    linarith [hN N le_rfl, hge N]

/-! ### 4. Proposition 6.2 (`\label{rem}`): Necessary Bound $1 \le \lambda$ -/

/-- **Proposition 6.2 (`\label{rem}`, `main.tex` L478--513)**: if `X` is a normed space of
holomorphic functions on the unit disc satisfying Property $(\star)$ (`HasMonotoneTaylorProperty`)
and the Hilbert-type operator $\widehat{\mathbf{H}}_\lambda$ (`λ > 0`) is bounded on `X`, then
`1 ≤ λ`. -/
theorem one_le_of_isBoundedDiskHilbertTypeOp {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [FunLike X ℂ ℂ] [IsDiskHolomorphicSpace X] {p : ℝ} (hp : 0 < p)
    [HasMonotoneTaylorProperty X p] {lam : ℝ} (hlam : 0 < lam)
    (hbdd : IsBoundedDiskHilbertTypeOp X lam) : 1 ≤ lam := by
  by_contra hnot
  have hlam_lt : lam < 1 := lt_of_not_ge hnot
  obtain ⟨G, hG, hstar⟩ := HasMonotoneTaylorProperty.exists_exponent (X := X) (p := p)
  obtain ⟨T, hT⟩ := (isBoundedDiskHilbertTypeOp_iff X lam).mp hbdd
  let ε : ℝ := p * (1 - lam) / 2
  have hε_pos : 0 < ε := div_pos (mul_pos hp (sub_pos.mpr hlam_lt)) zero_lt_two
  let C : ℝ := (ε / (1 + ε)) ^ (1 / p)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (div_pos hε_pos (by linarith)) _
  let a : ℕ → ℝ := fun k ↦ Nat.casesOn k C fun m ↦ C * ((m + 1 : ℕ) : ℝ) ^ (-((G + 1 + ε) / p))
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ by
    cases k with
    | zero => exact hC_pos.le
    | succ m => exact mul_nonneg hC_pos.le (Real.rpow_nonneg (by positivity) _)
  have hexp_pos : 0 < (G + 1 + ε) / p := div_pos (by linarith) hp
  have ha_anti : Antitone a := fun m n hmn ↦ by
    cases m with
    | zero =>
      cases n with
      | zero => exact le_rfl
      | succ k =>
        have ha0 : a 0 = C := rfl
        rw [ha0]
        dsimp only [a]
        have hle : ((k + 1 : ℕ) : ℝ) ^ (-((G + 1 + ε) / p)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos
            (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)) (neg_nonpos.mpr hexp_pos.le)
        nlinarith
    | succ i =>
      cases n with
      | zero => exact absurd hmn (Nat.not_succ_le_zero i)
      | succ j =>
        dsimp only [a]
        have hij : ((i + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.succ_le_succ_iff.mp hmn)
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hij (neg_nonpos.mpr hexp_pos.le))
          hC_pos.le
  have ha_sum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ G * a (n + 1) ^ p) := by
    have hCp : C ^ p = ε / (1 + ε) := by
      dsimp [C]
      rw [← Real.rpow_mul (div_pos hε_pos (by linarith)).le, one_div_mul_cancel hp.ne',
        Real.rpow_one]
    have hterm (n : ℕ) :
        ((n + 1 : ℕ) : ℝ) ^ G * a (n + 1) ^ p =
          (ε / (1 + ε)) * ((n + 1 : ℕ) : ℝ) ^ (-(1 + ε)) := by
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      dsimp only [a]
      rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg hn_pos.le _), hCp, ← Real.rpow_mul hn_pos.le,
        neg_mul, div_mul_cancel₀ _ hp.ne']
      have hr : ((n + 1 : ℕ) : ℝ) ^ G * ((n + 1 : ℕ) : ℝ) ^ (-(G + 1 + ε)) =
          ((n + 1 : ℕ) : ℝ) ^ (-(1 + ε)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      linear_combination (ε / (1 + ε)) * hr
    simp_rw [hterm]
    have hnat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(1 + ε))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact ((summable_nat_add_iff 1).mpr hnat).mul_left _
  obtain ⟨f, hf_hasSum⟩ := (hstar a ha_nn ha_anti).mpr ha_sum
  have hf_coeff := (entireTaylorCoeff_of_hasSum_ball zero_lt_one hf_hasSum).2
  let b : ℕ → ℝ := fun n ↦ ∑' k : ℕ, a k / ((k : ℝ) + (n : ℝ) + 1) ^ lam
  have hb_hasSum (n : ℕ) :
      HasSum (fun k : ℕ ↦ a k / ((k : ℝ) + (n : ℝ) + 1) ^ lam) (entireTaylorCoeff (T f) n).re :=
    (Complex.reCLM.hasSum (hT f n)).congr_fun fun k ↦ by
      rw [hf_coeff k, ← Complex.ofReal_div, Complex.reCLM_apply, Complex.ofReal_re]
  have hb_summable (n : ℕ) : Summable (fun k : ℕ ↦ a k / ((k : ℝ) + (n : ℝ) + 1) ^ lam) :=
    (hb_hasSum n).summable
  have hT_coeff (n : ℕ) : entireTaylorCoeff (T f) n = (b n : ℂ) := by
    have hc1 : HasSum (fun k : ℕ ↦ ((a k / ((k : ℝ) + (n : ℝ) + 1) ^ lam : ℝ) : ℂ))
        (entireTaylorCoeff (T f) n) :=
      (hT f n).congr_fun fun k ↦ by rw [hf_coeff k, Complex.ofReal_div]
    have hc2 : HasSum (fun k : ℕ ↦ ((a k / ((k : ℝ) + (n : ℝ) + 1) ^ lam : ℝ) : ℂ)) (b n : ℂ) :=
      Complex.ofRealCLM.hasSum (hb_summable n).hasSum
    exact hc1.unique hc2
  have hb_nn : ∀ n, 0 ≤ b n := fun n ↦ tsum_nonneg fun k ↦ div_nonneg (ha_nn k) (by positivity)
  have hb_anti : Antitone b := fun m n hmn ↦
    (hb_summable n).tsum_le_tsum (fun k ↦ by
      have hden_pos : 0 < (k : ℝ) + (m : ℝ) + 1 := by positivity
      have hden_le : (k : ℝ) + (m : ℝ) + 1 ≤ (k : ℝ) + (n : ℝ) + 1 := by
        have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
        linarith
      exact div_le_div_of_nonneg_left (ha_nn k) (Real.rpow_pos_of_pos hden_pos _)
        (Real.rpow_le_rpow hden_pos.le hden_le hlam.le)) (hb_summable m)
  have hb_p : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ G * b (n + 1) ^ p) :=
    (hstar b hb_nn hb_anti).mp ⟨T f, fun z hz ↦ by
      simpa [hT_coeff] using IsDiskHolomorphicSpace.hasSum_entireTaylorCoeff_mul_pow (T f) hz⟩
  let ψ : ℝ → ℝ := fun s ↦ (1 + s) ^ (-lam) * s ^ (-((G + 1 + ε) / p))
  have hint_bound (n : ℕ) :
      IntegrableOn (fun x : ℝ ↦ (x + ((n + 1 : ℕ) : ℝ)) ^ (-lam) * x ^ (-((G + 1 + ε) / p)))
        (Ioi (1 : ℝ)) ∧
        C * 2 ^ (-lam) * ((n + 1 : ℕ) : ℝ) ^ (1 - lam - (G + 1 + ε) / p) *
            ∫ s in Ioi (1 / ((n + 1 : ℕ) : ℝ)), ψ s ≤ b (n + 1) := by
    let N : ℕ := n + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let φ : ℝ → ℝ := fun x ↦ (x + (N : ℝ)) ^ (-lam) * x ^ (-((G + 1 + ε) / p))
    have hφ_anti : AntitoneOn φ (Ici (1 : ℝ)) := fun x hx y hy hxy ↦ by
      have hx1 : (1 : ℝ) ≤ x := hx
      have h1 : (y + (N : ℝ)) ^ (-lam) ≤ (x + (N : ℝ)) ^ (-lam) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr hlam.le)
      have h2 : y ^ (-((G + 1 + ε) / p)) ≤ x ^ (-((G + 1 + ε) / p)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hxy (neg_nonpos.mpr hexp_pos.le)
      exact mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
    have hφ_nonneg : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ φ t := fun t ht ↦ by
      have ht1 : (1 : ℝ) < t := ht
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
    have hterm_le (k : ℕ) :
        φ ((k + 1 : ℕ) : ℝ) ≤ (2 ^ lam / C) * (a (k + 1) / (((k + 1 : ℕ) : ℝ) + (N : ℝ) + 1) ^
          lam) := by
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hkN_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + (N : ℝ) := by positivity
      have hle2 : ((k + 1 : ℕ) : ℝ) + (N : ℝ) + 1 ≤ 2 * (((k + 1 : ℕ) : ℝ) + (N : ℝ)) := by
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + (N : ℝ) := by
          have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          linarith
        linarith
      have hpow_le : (((k + 1 : ℕ) : ℝ) + (N : ℝ) + 1) ^ lam ≤
          2 ^ lam * (((k + 1 : ℕ) : ℝ) + (N : ℝ)) ^ lam := by
        rw [← Real.mul_rpow zero_le_two hkN_pos.le]
        exact Real.rpow_le_rpow (by positivity) hle2 hlam.le
      have hinv_le : (((k + 1 : ℕ) : ℝ) + (N : ℝ)) ^ (-lam) ≤
          2 ^ lam * ((((k + 1 : ℕ) : ℝ) + (N : ℝ) + 1) ^ lam)⁻¹ := by
        rw [Real.rpow_neg hkN_pos.le, ← div_eq_mul_inv, inv_eq_one_div,
          div_le_div_iff₀ (Real.rpow_pos_of_pos hkN_pos _)
            (Real.rpow_pos_of_pos (by positivity) _), one_mul]
        exact hpow_le
      dsimp only [φ, a]
      calc (((k + 1 : ℕ) : ℝ) + (N : ℝ)) ^ (-lam) * ((k + 1 : ℕ) : ℝ) ^ (-((G + 1 + ε) / p))
          ≤ (2 ^ lam * ((((k + 1 : ℕ) : ℝ) + (N : ℝ) + 1) ^ lam)⁻¹) *
              ((k + 1 : ℕ) : ℝ) ^ (-((G + 1 + ε) / p)) :=
            mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hk1_pos.le _)
        _ = (2 ^ lam / C) * (C * ((k + 1 : ℕ) : ℝ) ^ (-((G + 1 + ε) / p)) /
              (((k + 1 : ℕ) : ℝ) + (N : ℝ) + 1) ^ lam) := by
            field_simp [hC_pos.ne']
    have hshift : Summable (fun k : ℕ ↦ a (k + 1) / (((k + 1 : ℕ) : ℝ) + (N : ℝ) + 1) ^ lam) := by
      have h := (summable_nat_add_iff 1).mpr (hb_summable N)
      exact h.congr fun k ↦ by simp [Nat.cast_add, add_assoc]
    have hφ_sum1 : Summable (fun k : ℕ ↦ φ ((k + 1 : ℕ) : ℝ)) :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _)) hterm_le (hshift.mul_left (2 ^ lam / C))
    have hφ_sum0 : Summable (fun k : ℕ ↦ φ (k : ℝ)) := (summable_nat_add_iff 1).mp hφ_sum1
    have hφ_anti' : AntitoneOn φ (Ici ((1 : ℕ) : ℝ)) := by simpa only [Nat.cast_one] using hφ_anti
    have hφ_nonneg' : ∀ t ∈ Ioi ((1 : ℕ) : ℝ), 0 ≤ φ t := by
      simpa only [Nat.cast_one] using hφ_nonneg
    have hφ_int : IntegrableOn φ (Ioi (1 : ℝ)) := by
      simpa only [Nat.cast_one] using
        AntitoneOn.integrableOn_Ioi_of_summable_comp_add (N := 1) hφ_anti'
          (by simpa [Nat.cast_add] using hφ_sum1) hφ_nonneg'
    have hφ_int_le : ∫ x in Ioi (1 : ℝ), φ x ≤ ∑' k : ℕ, φ ((k + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        AntitoneOn.integral_le_tsum_comp_add 1 hφ_anti' hφ_sum0 hφ_nonneg'
    have htsum_le : ∑' k : ℕ, φ ((k + 1 : ℕ) : ℝ) ≤ (2 ^ lam / C) * b N := by
      calc ∑' k : ℕ, φ ((k + 1 : ℕ) : ℝ)
          ≤ ∑' k : ℕ, (2 ^ lam / C) *
              (a (k + 1) / (((k + 1 : ℕ) : ℝ) + (N : ℝ) + 1) ^ lam) :=
            hφ_sum1.tsum_le_tsum hterm_le (hshift.mul_left _)
        _ = (2 ^ lam / C) *
              ∑' k : ℕ, a (k + 1) / (((k + 1 : ℕ) : ℝ) + (N : ℝ) + 1) ^ lam := tsum_mul_left
        _ ≤ (2 ^ lam / C) * b N := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            dsimp only [b]
            rw [(hb_summable N).tsum_eq_zero_add]
            have h0 : 0 ≤ a 0 / ((0 : ℝ) + (N : ℝ) + 1) ^ lam :=
              div_nonneg (ha_nn 0) (by positivity)
            linarith [show (∑' k : ℕ, a (k + 1) / ((↑(k + 1) : ℝ) + (N : ℝ) + 1) ^ lam) =
                ∑' k : ℕ, a (k + 1) / (((k + 1 : ℕ) : ℝ) + (N : ℝ) + 1) ^ lam from rfl]
    have hscale : ∫ x in Ioi (1 : ℝ), φ x =
        (N : ℝ) ^ (1 - lam - (G + 1 + ε) / p) * ∫ s in Ioi (1 / (N : ℝ)), ψ s := by
      have hcomp := MeasureTheory.integral_comp_mul_left_Ioi φ (1 / (N : ℝ)) hN_pos
      rw [mul_one_div_cancel hN_pos.ne'] at hcomp
      have hφ_mul :
          ∫ x in Ioi (1 : ℝ), φ x = (N : ℝ) * ∫ s in Ioi (1 / (N : ℝ)), φ ((N : ℝ) * s) := by
        rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
      have hcongr : ∫ s in Ioi (1 / (N : ℝ)), φ ((N : ℝ) * s) =
          ∫ s in Ioi (1 / (N : ℝ)), (N : ℝ) ^ (-lam - (G + 1 + ε) / p) * ψ s := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        have hs_pos : 0 < s := lt_trans (by positivity) hs
        dsimp only [φ, ψ]
        have h1 : ((N : ℝ) * s + (N : ℝ)) ^ (-lam) = (N : ℝ) ^ (-lam) * (1 + s) ^ (-lam) := by
          rw [show (N : ℝ) * s + (N : ℝ) = (N : ℝ) * (1 + s) by ring,
            Real.mul_rpow hN_pos.le (by linarith)]
        have h2 : ((N : ℝ) * s) ^ (-((G + 1 + ε) / p)) =
            (N : ℝ) ^ (-((G + 1 + ε) / p)) * s ^ (-((G + 1 + ε) / p)) :=
          Real.mul_rpow hN_pos.le hs_pos.le
        have hrp : (N : ℝ) ^ (-lam) * (N : ℝ) ^ (-((G + 1 + ε) / p)) =
            (N : ℝ) ^ (-lam - (G + 1 + ε) / p) := by
          rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
        calc ((N : ℝ) * s + (N : ℝ)) ^ (-lam) * ((N : ℝ) * s) ^ (-((G + 1 + ε) / p))
            = ((N : ℝ) ^ (-lam) * (1 + s) ^ (-lam)) *
                ((N : ℝ) ^ (-((G + 1 + ε) / p)) * s ^ (-((G + 1 + ε) / p))) := by rw [h1, h2]
          _ = ((N : ℝ) ^ (-lam) * (N : ℝ) ^ (-((G + 1 + ε) / p))) *
                ((1 + s) ^ (-lam) * s ^ (-((G + 1 + ε) / p))) := by ring
          _ = (N : ℝ) ^ (-lam - (G + 1 + ε) / p) * ψ s := by rw [hrp]
      rw [hφ_mul, hcongr, integral_const_mul, ← mul_assoc]
      calc ((N : ℝ) * (N : ℝ) ^ (-lam - (G + 1 + ε) / p)) *
              ∫ s in Ioi (1 / (N : ℝ)), ψ s
          = ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-lam - (G + 1 + ε) / p)) *
              ∫ s in Ioi (1 / (N : ℝ)), ψ s := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 - lam - (G + 1 + ε) / p) *
              ∫ s in Ioi (1 / (N : ℝ)), ψ s := by
            rw [← Real.rpow_add hN_pos,
              show (1 : ℝ) + (-lam - (G + 1 + ε) / p) = 1 - lam - (G + 1 + ε) / p by ring]
    refine ⟨hφ_int, ?_⟩
    calc C * 2 ^ (-lam) * (N : ℝ) ^ (1 - lam - (G + 1 + ε) / p) *
            ∫ s in Ioi (1 / (N : ℝ)), ψ s
        = C * 2 ^ (-lam) * ∫ x in Ioi (1 : ℝ), φ x := by rw [hscale]; ring
      _ ≤ C * 2 ^ (-lam) * ∑' k : ℕ, φ ((k + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hφ_int_le (by positivity)
      _ ≤ C * 2 ^ (-lam) * ((2 ^ lam / C) * b N) :=
          mul_le_mul_of_nonneg_left htsum_le (by positivity)
      _ = b N := by
          rw [Real.rpow_neg zero_le_two]; field_simp [hC_pos.ne', (Real.rpow_pos_of_pos two_pos
            lam).ne']
  have hψ_int : IntegrableOn ψ (Ioi (1 : ℝ)) := by
    have h0 := (hint_bound 0).1
    refine h0.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only [ψ]; simp [add_comm]
  let I₀ : ℝ := ∫ s in Ioi (1 : ℝ), ψ s
  have hI₀_pos : 0 < I₀ := by
    let c₀ : ℝ := 3 ^ (-lam) * 2 ^ (-((G + 1 + ε) / p))
    have hc₀_pos : 0 < c₀ := by positivity
    have hle_Ioc : ∫ s in Ioc (1 : ℝ) 2, c₀ ≤ ∫ s in Ioc (1 : ℝ) 2, ψ s := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (hψ_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun s hs ↦ ?_
      have hs1 : 1 < s := hs.1
      have hs2 : s ≤ 2 := hs.2
      dsimp only [ψ, c₀]
      exact mul_le_mul
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr hlam.le))
        (Real.rpow_le_rpow_of_nonpos (by linarith) hs2 (neg_nonpos.mpr hexp_pos.le))
        (by positivity) (by positivity)
    have hle_Ioi : ∫ s in Ioc (1 : ℝ) 2, ψ s ≤ I₀ := by
      refine setIntegral_mono_set hψ_int ?_ Ioc_subset_Ioi_self.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs_pos : 0 < s := lt_trans zero_lt_one hs
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hs_pos.le _)
    have hc₀_eval : ∫ s in Ioc (1 : ℝ) 2, c₀ = c₀ := by simp; norm_num
    linarith
  have hb_lower (n : ℕ) :
      C * 2 ^ (-lam) * I₀ * ((n + 1 : ℕ) : ℝ) ^ (1 - lam - (G + 1 + ε) / p) ≤ b (n + 1) := by
    have hmono : I₀ ≤ ∫ s in Ioi (1 / ((n + 1 : ℕ) : ℝ)), ψ s := by
      have hsub : Ioi (1 : ℝ) ⊆ Ioi (1 / ((n + 1 : ℕ) : ℝ)) := by
        apply Ioi_subset_Ioi
        exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity)
      have hint_sub : IntegrableOn ψ (Ioi (1 / ((n + 1 : ℕ) : ℝ))) := by
        let N : ℕ := n + 1
        have hφ_int := (hint_bound n).1
        have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
          (fun x ↦ (x + (N : ℝ)) ^ (-lam) * x ^ (-((G + 1 + ε) / p)))
          (1 / (N : ℝ)) hN_pos).mpr
        rw [mul_one_div_cancel hN_pos.ne'] at hcomp
        have h_eq : IntegrableOn (fun s ↦ (N : ℝ) ^ (-lam - (G + 1 + ε) / p) * ψ s)
            (Ioi (1 / (N : ℝ))) :=
          (hcomp hφ_int).congr_fun (fun s hs ↦ by
            have hs_pos : 0 < s := lt_trans (by positivity) hs
            dsimp only [ψ]
            have h1 : ((N : ℝ) * s + (N : ℝ)) ^ (-lam) =
                (N : ℝ) ^ (-lam) * (1 + s) ^ (-lam) := by
              rw [show (N : ℝ) * s + (N : ℝ) = (N : ℝ) * (1 + s) by ring,
                Real.mul_rpow hN_pos.le (by linarith)]
            have h2 : ((N : ℝ) * s) ^ (-((G + 1 + ε) / p)) =
                (N : ℝ) ^ (-((G + 1 + ε) / p)) * s ^ (-((G + 1 + ε) / p)) :=
              Real.mul_rpow hN_pos.le hs_pos.le
            have hrp : (N : ℝ) ^ (-lam) * (N : ℝ) ^ (-((G + 1 + ε) / p)) =
                (N : ℝ) ^ (-lam - (G + 1 + ε) / p) := by
              rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
            calc ((N : ℝ) * s + (N : ℝ)) ^ (-lam) * ((N : ℝ) * s) ^ (-((G + 1 + ε) / p))
                = ((N : ℝ) ^ (-lam) * (1 + s) ^ (-lam)) *
                    ((N : ℝ) ^ (-((G + 1 + ε) / p)) * s ^ (-((G + 1 + ε) / p))) := by
                  rw [h1, h2]
              _ = ((N : ℝ) ^ (-lam) * (N : ℝ) ^ (-((G + 1 + ε) / p))) *
                    ((1 + s) ^ (-lam) * s ^ (-((G + 1 + ε) / p))) := by ring
              _ = (N : ℝ) ^ (-lam - (G + 1 + ε) / p) * ψ s := by rw [hrp])
            measurableSet_Ioi
        exact IntegrableOn.congr_fun
          (h_eq.const_mul (((N : ℝ) ^ (-lam - (G + 1 + ε) / p))⁻¹))
          (fun s _ ↦ inv_mul_cancel_left₀
            (Real.rpow_pos_of_pos hN_pos (-lam - (G + 1 + ε) / p)).ne' (ψ s))
          measurableSet_Ioi
      refine setIntegral_mono_set hint_sub ?_ hsub.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs_pos : 0 < s := lt_trans (by positivity) hs
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hs_pos.le _)
    have hbd := (hint_bound n).2
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity :
      0 ≤ C * 2 ^ (-lam) * ((n + 1 : ℕ) : ℝ) ^ (1 - lam - (G + 1 + ε) / p))
    linarith [show C * 2 ^ (-lam) * I₀ * ((n + 1 : ℕ) : ℝ) ^ (1 - lam - (G + 1 + ε) / p) =
      C * 2 ^ (-lam) * ((n + 1 : ℕ) : ℝ) ^ (1 - lam - (G + 1 + ε) / p) * I₀ by ring]
  let c₀ : ℝ := C * 2 ^ (-lam) * I₀
  have hc₀_pos : 0 < c₀ := by positivity
  have hp_summable : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (p * (1 - lam) - 1 - ε)) := by
    refine (hb_p.mul_left (c₀ ^ p)⁻¹).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hpow := Real.rpow_le_rpow (by positivity) (hb_lower n) hp.le
    rw [Real.mul_rpow hc₀_pos.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
      show (1 - lam - (G + 1 + ε) / p) * p = p * (1 - lam) - (G + 1 + ε) by
        field_simp [hp.ne']] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hn_pos.le G)
    rw [← mul_assoc, mul_comm (((n + 1 : ℕ) : ℝ) ^ G) (c₀ ^ p), mul_assoc (c₀ ^ p),
      ← Real.rpow_add hn_pos,
      show G + (p * (1 - lam) - (G + 1 + ε)) = p * (1 - lam) - 1 - ε by ring] at hmul
    rw [← le_div_iff₀' (Real.rpow_pos_of_pos hc₀_pos p), div_eq_inv_mul] at hmul
    exact hmul
  have hnat_sum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (p * (1 - lam) - 1 - ε)) :=
    (summable_nat_add_iff 1).mp hp_summable
  have hlt : p * (1 - lam) - 1 - ε < -1 := Real.summable_nat_rpow.mp hnat_sum
  have hgt : -1 < p * (1 - lam) - 1 - ε := by
    dsimp [ε]; nlinarith [hp, hlam_lt]
  linarith

/-- Corollary of Proposition 6.2 for `DiskHardySpace 2` (`H^2(𝔻)`). -/
theorem one_le_of_isBoundedDiskHilbertTypeOp_diskHardy_two {lam : ℝ} (hlam : 0 < lam)
    (hbdd : IsBoundedDiskHilbertTypeOp (DiskHardySpace 2) lam) : 1 ≤ lam :=
  one_le_of_isBoundedDiskHilbertTypeOp (by norm_num : (0 : ℝ) < 2) hlam hbdd

/-- Corollary of Proposition 6.2 for `DiskWeightedDirichletSpace 2 α` (`-1 < α < 2`). -/
theorem one_le_of_isBoundedDiskHilbertTypeOp_diskWeightedDirichlet_two (α : ℝ) [Fact (-1 < α)]
    (hα : α < 2) {lam : ℝ} (hlam : 0 < lam)
    (hbdd : IsBoundedDiskHilbertTypeOp (DiskWeightedDirichletSpace 2 α) lam) : 1 ≤ lam := by
  have : HasMonotoneTaylorProperty (DiskWeightedDirichletSpace 2 α) 2 :=
    hasMonotoneTaylorProperty_diskWeightedDirichlet_two α hα
  exact one_le_of_isBoundedDiskHilbertTypeOp (by norm_num : (0 : ℝ) < 2) hlam hbdd

/-- Corollary of Proposition 6.2 for `DiskWeightedBergmanSpace 2 α` (`-1 < α < 0`). -/
theorem one_le_of_isBoundedDiskHilbertTypeOp_diskWeightedBergman_two (α : ℝ) [Fact (-1 < α)]
    (hα : α < 0) {lam : ℝ} (hlam : 0 < lam)
    (hbdd : IsBoundedDiskHilbertTypeOp (DiskWeightedBergmanSpace 2 α) lam) : 1 ≤ lam := by
  have : HasMonotoneTaylorProperty (DiskWeightedBergmanSpace 2 α) 2 :=
    hasMonotoneTaylorProperty_diskWeightedBergman_two α hα
  exact one_le_of_isBoundedDiskHilbertTypeOp (by norm_num : (0 : ℝ) < 2) hlam hbdd

end Papers.arxiv_2205_05210
