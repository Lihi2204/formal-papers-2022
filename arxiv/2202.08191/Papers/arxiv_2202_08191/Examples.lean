module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Rahm, "Sampling The Lowest Eigenfunction
   to Recover the Potential in a One-Dimensional Schrödinger Equation", arXiv:2202.08191 (v1,
   2022-02-16), https://arxiv.org/abs/2202.08191. Original paper copyright (c) 2022 Rob Rahm,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (CC BY 4.0 Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2202_08191.BasisSelection
public import Papers.arxiv_2202_08191.SchrodingerIVP

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3.3 Sampling Potentials, Basis Expansions, and Benchmark Discrepancies

Formalizes all non-empty potential reconstruction benchmarks from Section 3.3 of Rob Rahm,
"Sampling The Lowest Eigenfunction to Recover the Potential in a One-Dimensional Schrödinger
Equation" (`arXiv:2202.08191v1`, 2022-02-16): Examples 1, 2, 4, 5, 6, 7, and 8 (Example 3 is
empty in the compiled source). Establishes $L^2([0, 1])$ well-posedness, reflection symmetries,
exact finite-basis representations in even shifted Legendre, trigonometric, and hybrid bases,
non-exactness counterexamples, and the Example 4, Example 7, and Example 8 source discrepancies.

## Main declarations

* **Gaussian bump potential**: `Papers.arxiv_2202_08191.example1Potential`,
  `Papers.arxiv_2202_08191.continuous_example1Potential`,
  `Papers.arxiv_2202_08191.example1Potential_one_sub`,
  `Papers.arxiv_2202_08191.memLp_example1Potential`,
  `Papers.arxiv_2202_08191.example1PotentialLp`,
  `Papers.arxiv_2202_08191.isSchrodingerSolOn_schrodingerY2_example1`.
* **Piecewise-linear tent potential**: `Papers.arxiv_2202_08191.example2Potential`,
  `Papers.arxiv_2202_08191.example2ContinuousPotential`,
  `Papers.arxiv_2202_08191.continuous_example2ContinuousPotential`,
  `Papers.arxiv_2202_08191.example2ContinuousPotential_one_sub`,
  `Papers.arxiv_2202_08191.example2Potential_ae_eq_continuous`,
  `Papers.arxiv_2202_08191.memLp_example2Potential`,
  `Papers.arxiv_2202_08191.example2PotentialLp`,
  `Papers.arxiv_2202_08191.isSchrodingerSolOn_schrodingerY2_example2`.
* **Even degree-6 polynomial potential**: `Papers.arxiv_2202_08191.example4BasePoly`,
  `Papers.arxiv_2202_08191.example4Potential`, `Papers.arxiv_2202_08191.example4Poly`,
  `Papers.arxiv_2202_08191.natDegree_example4Poly`,
  `Papers.arxiv_2202_08191.example4Potential_one_sub`,
  `Papers.arxiv_2202_08191.example4_not_eqOn_deg_le_four`,
  `Papers.arxiv_2202_08191.example4_exact_legendreProj`,
  `Papers.arxiv_2202_08191.example4_eq_sum_evenShiftedLegendre`,
  `Papers.arxiv_2202_08191.orthoProj_evenShiftedLegendre_example4PotentialLp`.
* **Mixed algebraic-trigonometric potential**: `Papers.arxiv_2202_08191.example5Potential`,
  `Papers.arxiv_2202_08191.continuous_example5Potential`,
  `Papers.arxiv_2202_08191.memLp_example5Potential`,
  `Papers.arxiv_2202_08191.example5PotentialLp`,
  `Papers.arxiv_2202_08191.isSchrodingerSolOn_schrodingerY2_example5`.
* **Asymmetric degree-6 polynomial potential**: `Papers.arxiv_2202_08191.example6Potential`,
  `Papers.arxiv_2202_08191.example6Poly`, `Papers.arxiv_2202_08191.example6_exact_legendreProj`,
  `Papers.arxiv_2202_08191.orthoProj_shiftedLegendre_example6PotentialLp`.
* **Pure trigonometric benchmark & $L^2$-norm discrepancy**:
  `Papers.arxiv_2202_08191.example7Potential`,
  `Papers.arxiv_2202_08191.example7PotentialLp`,
  `Papers.arxiv_2202_08191.example7PotentialLp_eq`,
  `Papers.arxiv_2202_08191.orthoProj_trig_example7PotentialLp`,
  `Papers.arxiv_2202_08191.orthoProj_trig_example7PotentialLp_four`,
  `Papers.arxiv_2202_08191.integral_example7Potential_sq`,
  `Papers.arxiv_2202_08191.norm_example7PotentialLp`,
  `Papers.arxiv_2202_08191.erratum_example7_l2_norm_ne_two`,
  `Papers.arxiv_2202_08191.norm_example7PotentialLp_lt`,
  `Papers.arxiv_2202_08191.sqrt_integral_legendreProj_example7_le`,
  `Papers.arxiv_2202_08191.example7_not_eqOn_polynomial`,
  `Papers.arxiv_2202_08191.integral_sub_legendreProj_example7_pos`,
  `Papers.arxiv_2202_08191.example7_trig_strictly_beats_legendre`,
  `Papers.arxiv_2202_08191.example7_trig_four_strictly_beats_legendre`.
* **Hybrid quadratic-trigonometric benchmark**: `Papers.arxiv_2202_08191.example8Potential`,
  `Papers.arxiv_2202_08191.example8PotentialLp`,
  `Papers.arxiv_2202_08191.example8PolyPart_eq_shiftedLegendre`,
  `Papers.arxiv_2202_08191.example8PotentialLp_eq_hybrid`,
  `Papers.arxiv_2202_08191.legendreCoeff_example8PolyPart_one`,
  `Papers.arxiv_2202_08191.inner_example8PotentialLp_shiftedLegendreLp_one`,
  `Papers.arxiv_2202_08191.inner_example8PotentialLp_shiftedLegendreLp_two`,
  `Papers.arxiv_2202_08191.abs_inner_example8PotentialLp_shiftedLegendreLp_two_lt_one`,
  `Papers.arxiv_2202_08191.example8_not_exact_legendre`,
  `Papers.arxiv_2202_08191.integral_sub_legendreProj_example8_pos`,
  `Papers.arxiv_2202_08191.integral_sub_half_sq_mul_cos_two_pi`,
  `Papers.arxiv_2202_08191.example8_not_exact_trig`,
  `Papers.arxiv_2202_08191.example8HybridBasis`,
  `Papers.arxiv_2202_08191.orthonormal_example8HybridBasis`,
  `Papers.arxiv_2202_08191.orthoProj_example8HybridBasis_example8PotentialLp`.

## Source correspondence

* `paper.tex` (`arXiv:2202.08191v1`, 2022-02-16), Section 3.3
  (`lines 780–942`):
  * Example 1 (`lines 780–819`): `example1Potential`,
    `isSchrodingerSolOn_schrodingerY2_example1`.
  * Example 2 (`lines 824–841`): `example2Potential` and `example2ContinuousPotential` (agreeing
    almost everywhere on `[0, 1]`, `example2Potential_ae_eq_continuous`).
  * Example 3 (`lines 844–846`): empty `example` environment in the compiled source.
  * Example 4 (`lines 848–881`): `example4BasePoly`, `example4Potential`, `example4Poly`,
    `example4_not_eqOn_deg_le_four`, `example4_eq_sum_evenShiftedLegendre`.
  * Example 5 (`lines 883–893`): `example5Potential` and `example5PotentialLp`.
  * Example 6 (`lines 895–901`): `example6Potential` and `example6_exact_legendreProj`.
  * Example 7 (`lines 904–922`): `example7Potential`, `example7PotentialLp`,
    `norm_example7PotentialLp`, `erratum_example7_l2_norm_ne_two`,
    `example7_trig_strictly_beats_legendre`.
  * Example 8 (`lines 924–942`): `example8Potential`, `example8PotentialLp`,
    `example8PotentialLp_eq_hybrid`, `example8_not_exact_legendre`, `example8_not_exact_trig`.

## Formalization Notes

1. `line 867`: refers to "degree four Legendre polynomials" when using four sample points with the
   even Legendre basis, whereas the four-element even Legendre basis `{φ₀, φ₂, φ₄, φ₆}` spans
   even polynomials up to degree `6` (`natDegree_example4Poly`, `example4_not_eqOn_deg_le_four`).
2. `lines 919–920`: reports the $L^2$ norm of `1 + (1/2) sin(4π x)` recovered with the
   trigonometric basis as `2` and with the Legendre basis as `1.7306`, whereas
   `‖example7PotentialLp‖ = √(9/8) < 1.7306 < 2` (`erratum_example7_l2_norm_ne_two`,
   `norm_example7PotentialLp_lt`), and by Bessel's inequality every Legendre projection
   `Polynomial.legendreProj n example7Potential` also has $L^2([0, 1])$ norm
   `≤ √(9/8) < 1.7306` (`sqrt_integral_legendreProj_example7_le`).
3. `line 927` and `lines 936–938`: `line 927` mixes variables `t` and `x` in
   `1 + (t - 0.5)^2 + (1/2) sin(4π x)`, and `lines 936–938` assert that the constant, `P₂`, and
   `sin(4π x)` terms are the largest basis coefficients, whereas
   `⟪example8PotentialLp, shiftedLegendreLp 1⟫_ℝ = -√3 / (4π) ≠ 0` has larger magnitude than
   `⟪example8PotentialLp, shiftedLegendreLp 2⟫_ℝ = 1 / (6√5)`
   (`inner_example8PotentialLp_shiftedLegendreLp_one`,
   `abs_inner_example8PotentialLp_shiftedLegendreLp_two_lt_one`; the polynomial part
   `1 + (x - 1/2)^2` does have zero degree-1 Legendre coefficient,
   `legendreCoeff_example8PolyPart_one`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Real Topology ENNReal InnerProductSpace Polynomial

namespace Papers.arxiv_2202_08191

/-! ### 0. Shared $L^2([0, 1])$, Legendre, and Polynomial Bridge Helpers -/

section Helpers

private lemma coeFn_toL2Icc01_unit {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (⇑(toL2Icc01 f hf : L2Unit ℝ) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f := by
  change (⇑(toL2Icc01 f hf) : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] f
  exact coeFn_toL2Icc01 hf

private lemma toL2Icc01_eq_continuousOnToL2Unit {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (toL2Icc01 f hf : L2Unit ℝ) = continuousOnToL2Unit hf :=
  Lp.ext ((coeFn_toL2Icc01_unit hf).trans (continuousOnToL2Unit_ae_eq hf).symm)

private lemma shiftedLegendreLp_eq_toL2Icc01 (m : ℕ) :
    shiftedLegendreLp m =
      toL2Icc01 (Polynomial.shiftedLegendreOrthonormal m)
        (Polynomial.continuous_shiftedLegendreOrthonormal m).continuousOn :=
  Lp.ext ((coeFn_shiftedLegendreLp m).trans (coeFn_toL2Icc01 _).symm)

private lemma trigBasisModeLp_eq_toL2Icc01 (k : ℕ) :
    trigBasisModeLp k =
      toL2Icc01 (trigBasisMode k) (continuous_trigBasisMode k).continuousOn :=
  Lp.ext ((coeFn_trigBasisModeLp k).trans (coeFn_toL2Icc01 _).symm)

private lemma inner_toL2Icc01_shiftedLegendreLp {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (m : ℕ) :
    ⟪toL2Icc01 f hf, shiftedLegendreLp m⟫_ℝ = Polynomial.legendreCoeff f m := by
  rw [shiftedLegendreLp_eq_toL2Icc01 m, inner_toL2Icc01, Polynomial.legendreCoeff_def]

private lemma coeFn_finset_sum_smul_Icc01 {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (b : ι → Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) (φ : ι → ℝ → ℝ)
    (hb : ∀ i, ⇑(b i) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] φ i) :
    (⇑(∑ i ∈ s, c i • b i) : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun x ↦ ∑ i ∈ s, c i * φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ 2 _).mono fun x hx ↦ by simpa using hx
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (c a • b a) (∑ i ∈ s, c i • b i),
      Lp.coeFn_smul (c a) (b a), hb a, ih] with x hadd hsmul ha ihx
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, ha, ihx, smul_eq_mul]

private lemma coeFn_orthoProj_shiftedLegendreLp {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (n : ℕ) :
    (⇑(orthoProj (Finset.range n) shiftedLegendreLp (toL2Icc01 f hf)) : ℝ → ℝ) =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] Polynomial.legendreProj n f := by
  rw [orthoProj_apply]
  have hsum := coeFn_finset_sum_smul_Icc01 (Finset.range n)
    (fun i ↦ ⟪toL2Icc01 f hf, shiftedLegendreLp i⟫_ℝ) shiftedLegendreLp
    Polynomial.shiftedLegendreOrthonormal coeFn_shiftedLegendreLp
  refine hsum.mono fun x hx ↦ ?_
  rw [hx, Polynomial.legendreProj_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_toL2Icc01_shiftedLegendreLp hf i]

private lemma norm_orthoProj_shiftedLegendreLp_sq {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (n : ℕ) :
    ‖orthoProj (Finset.range n) shiftedLegendreLp (toL2Icc01 f hf)‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, (Polynomial.legendreProj n f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  have hae : (fun x ↦ ⟪orthoProj (Finset.range n) shiftedLegendreLp (toL2Icc01 f hf) x,
      orthoProj (Finset.range n) shiftedLegendreLp (toL2Icc01 f hf) x⟫_ℝ) =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ (Polynomial.legendreProj n f x) ^ 2 := by
    filter_upwards [coeFn_orthoProj_shiftedLegendreLp hf n] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  rw [integral_congr_ae hae, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma norm_sub_orthoProj_shiftedLegendreLp_sq {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (n : ℕ) :
    ‖toL2Icc01 f hf - orthoProj (Finset.range n) shiftedLegendreLp (toL2Icc01 f hf)‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, (f x - Polynomial.legendreProj n f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  have hae : (fun x ↦ ⟪(toL2Icc01 f hf -
      orthoProj (Finset.range n) shiftedLegendreLp (toL2Icc01 f hf)) x,
      (toL2Icc01 f hf -
        orthoProj (Finset.range n) shiftedLegendreLp (toL2Icc01 f hf)) x⟫_ℝ) =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ (f x - Polynomial.legendreProj n f x) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (toL2Icc01 f hf)
        (orthoProj (Finset.range n) shiftedLegendreLp (toL2Icc01 f hf)),
      coeFn_toL2Icc01 hf, coeFn_orthoProj_shiftedLegendreLp hf n] with x hsub hfx hpx
    rw [hsub, Pi.sub_apply, hfx, hpx, RCLike.inner_apply, conj_trivial, sq]
  rw [integral_congr_ae hae, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma legendreCoeff_eq_zero_of_one_sub_eq {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = f x) {m : ℕ} (hm : Odd m) :
    Polynomial.legendreCoeff f m = 0 := by
  rw [Polynomial.legendreCoeff_def]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun x ↦ f x * Polynomial.shiftedLegendreOrthonormal m x) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hsub
  have hcongr : ∫ x in (0 : ℝ)..1, f (1 - x) * Polynomial.shiftedLegendreOrthonormal m (1 - x) =
      -(∫ x in (0 : ℝ)..1, f x * Polynomial.shiftedLegendreOrthonormal m x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [hf x hx, shiftedLegendreOrthonormal_one_sub, hm.neg_one_pow]
    ring
  rw [hcongr] at hsub
  linarith

private lemma eq_of_eqOn_Icc01 {p q : ℝ[X]} (h : Set.EqOn p.eval q.eval (Icc (0 : ℝ) 1)) :
    p = q := by
  by_contra hne
  have hpq : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hsub : Icc (0 : ℝ) 1 ⊆ ((p - q).roots.toFinset : Set ℝ) := fun x hx ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpq, Polynomial.IsRoot,
      Polynomial.eval_sub]
    have hfx : p.eval x = q.eval x := h hx
    rw [hfx, sub_self]
  exact (Set.Icc_infinite zero_lt_one).not_finite ((p - q).roots.toFinset.finite_toSet.subset hsub)

private lemma exists_poly_eval_eq_legendreProj (n : ℕ) (f : ℝ → ℝ) :
    ∃ p : ℝ[X], ∀ x : ℝ, p.eval x = Polynomial.legendreProj n f x := by
  refine ⟨∑ m ∈ Finset.range n,
      Polynomial.C (Polynomial.legendreCoeff f m * Real.sqrt (2 * (m : ℝ) + 1)) *
        (Polynomial.legendre m).comp (Polynomial.C 2 * Polynomial.X - 1), fun x ↦ ?_⟩
  rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.legendreProj_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.shiftedLegendreOrthonormal_apply]
  ring

private lemma integral_sub_sq_pos_of_not_eqOn {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hne : ¬ Set.EqOn f g (Icc (0 : ℝ) 1)) :
    0 < ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2 := by
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnn (Ne.symm fun hz ↦ hne ?_)
  have hdiff : ‖toL2Icc01 f hf - toL2Icc01 g hg‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hae : (fun x ↦ ⟪(toL2Icc01 f hf - toL2Icc01 g hg) x,
        (toL2Icc01 f hf - toL2Icc01 g hg) x⟫_ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun x ↦ (f x - g x) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (toL2Icc01 f hf) (toL2Icc01 g hg), coeFn_toL2Icc01 hf,
        coeFn_toL2Icc01 hg] with x hsub hfx hgx
      rw [hsub, Pi.sub_apply, hfx, hgx, RCLike.inner_apply, conj_trivial, sq]
    rwa [integral_congr_ae hae, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le zero_le_one]
  have heq_lp : (toL2Icc01 f hf : L2Unit ℝ) = toL2Icc01 g hg :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  rw [toL2Icc01_eq_continuousOnToL2Unit hf, toL2Icc01_eq_continuousOnToL2Unit hg] at heq_lp
  exact (continuousOnToL2Unit_eq_iff hf hg).mp heq_lp

end Helpers

/-! ### 1. Example 1: Gaussian Bump Potential -/

section Example1

/-- Symmetric Gaussian bump potential `q(x) = 1 - exp(-20 (x - 1/2)^2)`. -/
def example1Potential (x : ℝ) : ℝ := 1 - Real.exp (-20 * (x - 1 / 2) ^ 2)

/-- Definitional formula for `example1Potential`. -/
theorem example1Potential_def :
    example1Potential = fun x ↦ 1 - Real.exp (-20 * (x - 1 / 2) ^ 2) := rfl

@[grind =]
theorem example1Potential_apply (x : ℝ) :
    example1Potential x = 1 - Real.exp (-20 * (x - 1 / 2) ^ 2) := rfl

/-- `example1Potential` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_example1Potential : Continuous example1Potential := by
  rw [example1Potential_def]; fun_prop

/-- Reflection symmetry of `example1Potential` about `1 / 2`: `q(1 - x) = q(x)`. -/
theorem example1Potential_one_sub (x : ℝ) : example1Potential (1 - x) = example1Potential x := by
  rw [example1Potential_apply, example1Potential_apply]
  congr 2; ring

/-- `example1Potential` belongs to `MemLp · 2 unitIntervalMeasure`. -/
theorem memLp_example1Potential : MemLp example1Potential 2 unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact memLp_Icc01_of_continuousOn continuous_example1Potential.continuousOn

/-- `L2Unit ℝ` embedding of `example1Potential`. -/
def example1PotentialLp : L2Unit ℝ :=
  toL2Icc01 example1Potential continuous_example1Potential.continuousOn

/-- Almost-everywhere representative of `example1PotentialLp` on `[0, 1]`. -/
theorem example1PotentialLp_ae_eq :
    (⇑example1PotentialLp : ℝ → ℝ) =ᵐ[unitIntervalMeasure] example1Potential :=
  coeFn_toL2Icc01_unit continuous_example1Potential.continuousOn

/-- The fundamental IVP solution `schrodingerY2 example1PotentialLp lam` satisfies the
Carathéodory Schrödinger equation `-y'' + example1Potential * y = lam * y` on `[0, 1]`. -/
theorem isSchrodingerSolOn_schrodingerY2_example1 (lam : ℝ) :
    IsSchrodingerSolOn ℝ example1Potential lam (schrodingerY2 example1PotentialLp lam) :=
  (isSchrodingerSolOn_congr_ae example1PotentialLp_ae_eq).mp
    (isSchrodingerSolOn_schrodingerY2 example1PotentialLp lam)

end Example1

/-! ### 2. Example 2: Piecewise-Linear Tent Potential -/

section Example2

/-- Piecewise-linear tent potential
`1 - |x - 1/4| · 1_{[0, 1/2]}(x) - |x - 3/4| · 1_{[1/2, 1]}(x)`. -/
def example2Potential (x : ℝ) : ℝ :=
  1 - |x - 1 / 4| * (Icc (0 : ℝ) (1 / 2)).indicator 1 x -
    |x - 3 / 4| * (Icc (1 / 2 : ℝ) 1).indicator 1 x

/-- Definitional formula for `example2Potential`. -/
theorem example2Potential_def :
    example2Potential = fun x ↦
      1 - |x - 1 / 4| * (Icc (0 : ℝ) (1 / 2)).indicator 1 x -
        |x - 3 / 4| * (Icc (1 / 2 : ℝ) 1).indicator 1 x := rfl

@[grind =]
theorem example2Potential_apply (x : ℝ) :
    example2Potential x =
      1 - |x - 1 / 4| * (Icc (0 : ℝ) (1 / 2)).indicator 1 x -
        |x - 3 / 4| * (Icc (1 / 2 : ℝ) 1).indicator 1 x := rfl

/-- Continuous extension of `example2Potential` across `[0, 1]`, agreeing with
`example2Potential` everywhere except at the single overlap point `x = 1 / 2`. -/
def example2ContinuousPotential (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 1 - |x - 1 / 4| else 1 - |x - 3 / 4|

/-- Definitional formula for `example2ContinuousPotential`. -/
theorem example2ContinuousPotential_def :
    example2ContinuousPotential = fun x ↦
      if x ≤ 1 / 2 then 1 - |x - 1 / 4| else 1 - |x - 3 / 4| := rfl

@[grind =]
theorem example2ContinuousPotential_apply (x : ℝ) :
    example2ContinuousPotential x =
      if x ≤ 1 / 2 then 1 - |x - 1 / 4| else 1 - |x - 3 / 4| := rfl

/-- `example2ContinuousPotential` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_example2ContinuousPotential : Continuous example2ContinuousPotential := by
  rw [example2ContinuousPotential_def]
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx ↦ ?_
  rw [hx]; norm_num

/-- Reflection symmetry of `example2ContinuousPotential` about `1 / 2`: `q(1 - x) = q(x)`. -/
theorem example2ContinuousPotential_one_sub (x : ℝ) :
    example2ContinuousPotential (1 - x) = example2ContinuousPotential x := by
  rw [example2ContinuousPotential_apply, example2ContinuousPotential_apply]
  rcases lt_trichotomy x (1 / 2) with hx | rfl | hx
  · rw [ite_eq_right (by linarith), ite_eq_left hx.le,
      show (1 - x) - 3 / 4 = -(x - 1 / 4) by ring, abs_neg]
  · norm_num
  · rw [ite_eq_left (by linarith), ite_eq_right (not_le.mpr hx),
      show (1 - x) - 1 / 4 = -(x - 3 / 4) by ring, abs_neg]

/-- `example2Potential` agrees almost everywhere on `[0, 1]` with
`example2ContinuousPotential` (differing on `[0, 1]` only at `x = 1 / 2`). -/
theorem example2Potential_ae_eq_continuous :
    example2Potential =ᵐ[unitIntervalMeasure] example2ContinuousPotential := by
  rw [EventuallyEq, unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
  have hne : ∀ᵐ x : ℝ, x ≠ 1 / 2 := by simp [ae_iff]
  filter_upwards [hne] with x hx_ne hx_icc
  rw [example2Potential_apply, example2ContinuousPotential_apply]
  rcases lt_or_gt_of_ne hx_ne with hx | hx
  · have h1 : x ∈ Icc (0 : ℝ) (1 / 2) := ⟨hx_icc.1, hx.le⟩
    have h2 : x ∉ Icc (1 / 2 : ℝ) 1 := fun h ↦ absurd h.1 (not_le.mpr hx)
    rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, ite_eq_left hx.le]
    simp
  · have h1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ absurd h.2 (not_le.mpr hx)
    have h2 : x ∈ Icc (1 / 2 : ℝ) 1 := ⟨hx.le, hx_icc.2⟩
    rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, ite_eq_right (not_le.mpr hx)]
    simp

/-- `example2Potential` belongs to `MemLp · 2 unitIntervalMeasure`. -/
theorem memLp_example2Potential : MemLp example2Potential 2 unitIntervalMeasure := by
  have hc : MemLp example2ContinuousPotential 2 unitIntervalMeasure := by
    rw [unitIntervalMeasure_def]
    exact memLp_Icc01_of_continuousOn continuous_example2ContinuousPotential.continuousOn
  exact hc.ae_eq example2Potential_ae_eq_continuous.symm

/-- `L2Unit ℝ` embedding of `example2Potential`. -/
def example2PotentialLp : L2Unit ℝ :=
  memLp_example2Potential.toLp example2Potential

/-- `example2PotentialLp` equals `toL2Icc01 example2ContinuousPotential ...`. -/
theorem example2PotentialLp_eq_toL2Icc01 :
    example2PotentialLp =
      toL2Icc01 example2ContinuousPotential
        continuous_example2ContinuousPotential.continuousOn := by
  refine Lp.ext ?_
  have h1 : (⇑example2PotentialLp : ℝ → ℝ) =ᵐ[unitIntervalMeasure] example2Potential :=
    MemLp.coeFn_toLp _
  have h2 := coeFn_toL2Icc01_unit continuous_example2ContinuousPotential.continuousOn
  exact (h1.trans example2Potential_ae_eq_continuous).trans h2.symm

/-- Schrödinger IVP well-posedness on `example2PotentialLp`. -/
theorem isSchrodingerSolOn_schrodingerY2_example2 (lam : ℝ) :
    IsSchrodingerSolOn ℝ example2Potential lam (schrodingerY2 example2PotentialLp lam) :=
  (isSchrodingerSolOn_congr_ae (MemLp.coeFn_toLp _)).mp
    (isSchrodingerSolOn_schrodingerY2 example2PotentialLp lam)

end Example2

/-! ### 3. Example 4: Even Degree-6 Polynomial Potential -/

section Example4

/-- Centered degree-6 base polynomial `p(x) = (2x)^6 - 3(2x)^4 + (2x)^2 - 1`. -/
def example4BasePoly (x : ℝ) : ℝ :=
  (2 * x) ^ 6 - 3 * (2 * x) ^ 4 + (2 * x) ^ 2 - 1

/-- Definitional formula for `example4BasePoly`. -/
theorem example4BasePoly_def :
    example4BasePoly = fun x ↦ (2 * x) ^ 6 - 3 * (2 * x) ^ 4 + (2 * x) ^ 2 - 1 := rfl

@[grind =]
theorem example4BasePoly_apply (x : ℝ) :
    example4BasePoly x = (2 * x) ^ 6 - 3 * (2 * x) ^ 4 + (2 * x) ^ 2 - 1 := rfl

/-- Shifted even degree-6 potential `q(x) = example4BasePoly (x - 1/2)`. -/
def example4Potential (x : ℝ) : ℝ := example4BasePoly (x - 1 / 2)

/-- Definitional formula for `example4Potential`. -/
theorem example4Potential_def :
    example4Potential = fun x ↦ example4BasePoly (x - 1 / 2) := rfl

@[grind =]
theorem example4Potential_apply (x : ℝ) :
    example4Potential x = example4BasePoly (x - 1 / 2) := rfl

/-- `example4Potential` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_example4Potential : Continuous example4Potential := by
  rw [example4Potential_def, example4BasePoly_def]; fun_prop

/-- Reflection symmetry of `example4Potential` about `1 / 2`: `q(1 - x) = q(x)`. -/
theorem example4Potential_one_sub (x : ℝ) : example4Potential (1 - x) = example4Potential x := by
  rw [example4Potential_apply, example4Potential_apply, example4BasePoly_apply,
    example4BasePoly_apply]
  ring

/-- Polynomial `ℝ[X]` representation of `example4Potential`. -/
def example4Poly : ℝ[X] :=
  (2 * Polynomial.X - 1) ^ 6 - 3 * (2 * Polynomial.X - 1) ^ 4 + (2 * Polynomial.X - 1) ^ 2 - 1

/-- Definitional formula for `example4Poly`. -/
theorem example4Poly_def :
    example4Poly =
      (2 * Polynomial.X - 1) ^ 6 - 3 * (2 * Polynomial.X - 1) ^ 4 +
        (2 * Polynomial.X - 1) ^ 2 - 1 := rfl

/-- Pointwise evaluation of `example4Poly` matches `example4Potential`. -/
@[simp, grind =]
theorem example4Poly_eval (x : ℝ) : example4Poly.eval x = example4Potential x := by
  rw [example4Poly_def, example4Potential_apply, example4BasePoly_apply]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
  ring

/-- The polynomial `example4Poly` has degree `6`. -/
theorem natDegree_example4Poly : example4Poly.natDegree = 6 := by
  have hlin : (2 * Polynomial.X - 1 : ℝ[X]).natDegree = 1 := by
    rw [show (2 * Polynomial.X - 1 : ℝ[X]) = Polynomial.C 2 * Polynomial.X + Polynomial.C (-1) by
        simp only [map_ofNat, map_neg, map_one, sub_eq_add_neg],
      Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (by norm_num)]
  have h6 : ((2 * Polynomial.X - 1 : ℝ[X]) ^ 6).natDegree = 6 := by
    rw [Polynomial.natDegree_pow, hlin, mul_one]
  have h4 : (3 * (2 * Polynomial.X - 1 : ℝ[X]) ^ 4).natDegree ≤ 4 :=
    Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_ofNat, zero_add, Polynomial.natDegree_pow, hlin, mul_one])
  have h2 : ((2 * Polynomial.X - 1 : ℝ[X]) ^ 2).natDegree ≤ 2 := by
    rw [Polynomial.natDegree_pow, hlin, mul_one]
  have hrest :
      (3 * (2 * Polynomial.X - 1 : ℝ[X]) ^ 4 - (2 * Polynomial.X - 1) ^ 2 + 1).natDegree ≤ 4 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le h4 (h2.trans (by norm_num))))
      (by simp))
  rw [example4Poly_def,
    show (2 * Polynomial.X - 1 : ℝ[X]) ^ 6 - 3 * (2 * Polynomial.X - 1) ^ 4 +
        (2 * Polynomial.X - 1) ^ 2 - 1 =
      (2 * Polynomial.X - 1) ^ 6 -
        (3 * (2 * Polynomial.X - 1) ^ 4 - (2 * Polynomial.X - 1) ^ 2 + 1) by ring,
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt (hrest.trans_lt (by omega)), h6]

/-- No real polynomial of degree `≤ 4` equals `example4Potential` on `[0, 1]`. -/
theorem example4_not_eqOn_deg_le_four {p : ℝ[X]} (hp : p.natDegree ≤ 4) :
    ¬ Set.EqOn p.eval example4Potential (Icc (0 : ℝ) 1) := by
  intro heq
  have heq_poly : Set.EqOn p.eval example4Poly.eval (Icc (0 : ℝ) 1) := fun x hx ↦
    (heq hx).trans (example4Poly_eval x).symm
  have hdeg : p.natDegree = example4Poly.natDegree := by
    rw [eq_of_eqOn_Icc01 heq_poly]
  have h6 := natDegree_example4Poly
  omega

/-- Exact recovery of `example4Potential` by the degree-`< 7` Legendre projection. -/
theorem example4_exact_legendreProj (x : ℝ) :
    Polynomial.legendreProj 7 example4Potential x = example4Potential x := by
  have hne : example4Poly ≠ 0 := fun h ↦ by
    have := natDegree_example4Poly
    simp [h] at this
  have hdeg : example4Poly.degree < ((7 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hne, natDegree_example4Poly]
    norm_cast
  simpa only [example4Poly_eval] using Polynomial.legendreProj_eval_eq_of_degree_lt hdeg x

/-- Odd shifted Legendre coefficients of `example4Potential` vanish (`1, 3, 5, ...`). -/
theorem legendreCoeff_example4Potential_of_odd {m : ℕ} (hm : Odd m) :
    Polynomial.legendreCoeff example4Potential m = 0 :=
  legendreCoeff_eq_zero_of_one_sub_eq (fun x _ ↦ example4Potential_one_sub x) hm

/-- Exact representation of `example4Potential` using the first `4` even shifted Legendre
basis functions `{φ₀, φ₂, φ₄, φ₆}`. -/
theorem example4_eq_sum_evenShiftedLegendre :
    ∃ c : Fin 4 → ℝ, ∀ x : ℝ,
      example4Potential x = ∑ l : Fin 4, c l * evenShiftedLegendre l.val x := by
  refine ⟨fun l ↦ Polynomial.legendreCoeff example4Potential (2 * l.val), fun x ↦ ?_⟩
  rw [← example4_exact_legendreProj x, Polynomial.legendreProj_apply]
  have h1 := legendreCoeff_example4Potential_of_odd (by decide : Odd 1)
  have h3 := legendreCoeff_example4Potential_of_odd (by decide : Odd 3)
  have h5 := legendreCoeff_example4Potential_of_odd (by decide : Odd 5)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h1, h3, h5,
    zero_mul, add_zero, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3v : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [h3v, evenShiftedLegendre_apply]

/-- `example4Potential` belongs to `MemLp · 2 unitIntervalMeasure`. -/
theorem memLp_example4Potential : MemLp example4Potential 2 unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact memLp_Icc01_of_continuousOn continuous_example4Potential.continuousOn

/-- `L2Unit ℝ` embedding of `example4Potential`. -/
def example4PotentialLp : L2Unit ℝ :=
  toL2Icc01 example4Potential continuous_example4Potential.continuousOn

/-- Orthogonal projection of `example4PotentialLp` onto the first four even shifted Legendre
modes `{φ₀, φ₂, φ₄, φ₆}` recovers `example4PotentialLp` exactly. -/
theorem orthoProj_evenShiftedLegendre_example4PotentialLp :
    orthoProj (Finset.range 4) evenShiftedLegendreLp example4PotentialLp = example4PotentialLp := by
  obtain ⟨c, hc⟩ := example4_eq_sum_evenShiftedLegendre
  have hlin : (toL2Icc01 example4Potential continuous_example4Potential.continuousOn) =
      ∑ l : Fin 4, c l • evenShiftedLegendreLp l.val := by
    refine Lp.ext ?_
    have hsum_ae := coeFn_finset_sum_smul_Icc01 (Finset.univ : Finset (Fin 4)) c
      (fun l ↦ evenShiftedLegendreLp l.val) (fun l ↦ evenShiftedLegendre l.val)
      (fun l ↦ coeFn_evenShiftedLegendreLp l.val)
    filter_upwards [coeFn_toL2Icc01 continuous_example4Potential.continuousOn, hsum_ae]
      with x hpot hx
    rw [hpot, hc x, hx]
  change orthoProj (Finset.range 4) evenShiftedLegendreLp
    (toL2Icc01 example4Potential continuous_example4Potential.continuousOn) =
    toL2Icc01 example4Potential continuous_example4Potential.continuousOn
  conv_lhs => rw [hlin]
  simp only [Fin.sum_univ_four, orthoProj_add, orthoProj_smul, Fin.val_zero, Fin.val_one,
    Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  rw [orthoProj_eq_self_of_mem orthonormal_evenShiftedLegendreLp (by decide),
    orthoProj_eq_self_of_mem orthonormal_evenShiftedLegendreLp (by decide),
    orthoProj_eq_self_of_mem orthonormal_evenShiftedLegendreLp (by decide),
    orthoProj_eq_self_of_mem orthonormal_evenShiftedLegendreLp (by decide)]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl] at hlin
  exact hlin.symm

end Example4

/-! ### 4. Example 5: Mixed Linear-Trigonometric Potential -/

section Example5

/-- Mixed linear and trigonometric potential
`1 + t + 0.3 cos(2π t) - 0.1 sin(2π t) + cos(4π t) + 0.56 sin(4π t)`. -/
def example5Potential (t : ℝ) : ℝ :=
  1 + t + (3 / 10 : ℝ) * Real.cos (2 * Real.pi * t) -
    (1 / 10 : ℝ) * Real.sin (2 * Real.pi * t) + Real.cos (4 * Real.pi * t) +
    (56 / 100 : ℝ) * Real.sin (4 * Real.pi * t)

/-- Definitional formula for `example5Potential`. -/
theorem example5Potential_def :
    example5Potential = fun t ↦
      1 + t + (3 / 10 : ℝ) * Real.cos (2 * Real.pi * t) -
        (1 / 10 : ℝ) * Real.sin (2 * Real.pi * t) + Real.cos (4 * Real.pi * t) +
        (56 / 100 : ℝ) * Real.sin (4 * Real.pi * t) := rfl

@[grind =]
theorem example5Potential_apply (t : ℝ) :
    example5Potential t =
      1 + t + (3 / 10 : ℝ) * Real.cos (2 * Real.pi * t) -
        (1 / 10 : ℝ) * Real.sin (2 * Real.pi * t) + Real.cos (4 * Real.pi * t) +
        (56 / 100 : ℝ) * Real.sin (4 * Real.pi * t) := rfl

/-- `example5Potential` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_example5Potential : Continuous example5Potential := by
  rw [example5Potential_def]; fun_prop

/-- `example5Potential` belongs to `MemLp · 2 unitIntervalMeasure`. -/
theorem memLp_example5Potential : MemLp example5Potential 2 unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact memLp_Icc01_of_continuousOn continuous_example5Potential.continuousOn

/-- `L2Unit ℝ` embedding of `example5Potential`. -/
def example5PotentialLp : L2Unit ℝ :=
  toL2Icc01 example5Potential continuous_example5Potential.continuousOn

/-- Almost-everywhere representative of `example5PotentialLp` on `[0, 1]`. -/
theorem example5PotentialLp_ae_eq :
    (⇑example5PotentialLp : ℝ → ℝ) =ᵐ[unitIntervalMeasure] example5Potential :=
  coeFn_toL2Icc01_unit continuous_example5Potential.continuousOn

/-- Schrödinger IVP well-posedness on `example5PotentialLp`. -/
theorem isSchrodingerSolOn_schrodingerY2_example5 (lam : ℝ) :
    IsSchrodingerSolOn ℝ example5Potential lam (schrodingerY2 example5PotentialLp lam) :=
  (isSchrodingerSolOn_congr_ae example5PotentialLp_ae_eq).mp
    (isSchrodingerSolOn_schrodingerY2 example5PotentialLp lam)

end Example5

/-! ### 5. Example 6: Asymmetric Degree-6 Polynomial Potential -/

section Example6

/-- Asymmetric degree-6 polynomial potential `q(t) = t^6 + t^5 - t`. -/
def example6Potential (t : ℝ) : ℝ := t ^ 6 + t ^ 5 - t

/-- Definitional formula for `example6Potential`. -/
theorem example6Potential_def : example6Potential = fun t ↦ t ^ 6 + t ^ 5 - t := rfl

@[grind =]
theorem example6Potential_apply (t : ℝ) : example6Potential t = t ^ 6 + t ^ 5 - t := rfl

/-- `example6Potential` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_example6Potential : Continuous example6Potential := by
  rw [example6Potential_def]; fun_prop

/-- Polynomial `ℝ[X]` representation of `example6Potential`. -/
def example6Poly : ℝ[X] := Polynomial.X ^ 6 + Polynomial.X ^ 5 - Polynomial.X

/-- Definitional formula for `example6Poly`. -/
theorem example6Poly_def :
    example6Poly = Polynomial.X ^ 6 + Polynomial.X ^ 5 - Polynomial.X := rfl

/-- Pointwise evaluation of `example6Poly` matches `example6Potential`. -/
@[simp, grind =]
theorem example6Poly_eval (t : ℝ) : example6Poly.eval t = example6Potential t := by
  rw [example6Poly_def, example6Potential_apply]
  simp

/-- The polynomial `example6Poly` has degree `6`. -/
theorem natDegree_example6Poly : example6Poly.natDegree = 6 := by
  have h51 : (Polynomial.X ^ 5 - Polynomial.X : ℝ[X]).natDegree ≤ 5 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  rw [example6Poly_def, add_sub_assoc,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt (h51.trans_lt (by simp)),
    Polynomial.natDegree_X_pow]

/-- Exact recovery of `example6Potential` by the degree-`< 7` Legendre projection. -/
theorem example6_exact_legendreProj (x : ℝ) :
    Polynomial.legendreProj 7 example6Potential x = example6Potential x := by
  have hne : example6Poly ≠ 0 := fun h ↦ by
    have := natDegree_example6Poly
    simp [h] at this
  have hdeg : example6Poly.degree < ((7 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hne, natDegree_example6Poly]
    norm_cast
  simpa only [example6Poly_eval] using Polynomial.legendreProj_eval_eq_of_degree_lt hdeg x

/-- `example6Potential` belongs to `MemLp · 2 unitIntervalMeasure`. -/
theorem memLp_example6Potential : MemLp example6Potential 2 unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact memLp_Icc01_of_continuousOn continuous_example6Potential.continuousOn

/-- `L2Unit ℝ` embedding of `example6Potential`. -/
def example6PotentialLp : L2Unit ℝ :=
  toL2Icc01 example6Potential continuous_example6Potential.continuousOn

/-- Orthogonal projection of `example6PotentialLp` onto the first seven shifted Legendre modes
`{φ₀, ..., φ₆}` recovers `example6PotentialLp` exactly. -/
theorem orthoProj_shiftedLegendre_example6PotentialLp :
    orthoProj (Finset.range 7) shiftedLegendreLp example6PotentialLp = example6PotentialLp := by
  change orthoProj (Finset.range 7) shiftedLegendreLp
    (toL2Icc01 example6Potential continuous_example6Potential.continuousOn) =
    toL2Icc01 example6Potential continuous_example6Potential.continuousOn
  refine Lp.ext ?_
  filter_upwards [coeFn_orthoProj_shiftedLegendreLp continuous_example6Potential.continuousOn 7,
    coeFn_toL2Icc01 continuous_example6Potential.continuousOn] with x hx1 hx2
  rw [hx1, hx2, example6_exact_legendreProj x]

end Example6

/-! ### 6. Example 7: Trigonometric Benchmark, Exact Basis Comparison & $L^2$-Norm Discrepancy -/

section Example7

/-- Pure trigonometric potential `q(x) = 1 + (1/2) sin(4π x)`. -/
def example7Potential (x : ℝ) : ℝ := 1 + (1 / 2 : ℝ) * Real.sin (4 * Real.pi * x)

/-- Definitional formula for `example7Potential`. -/
theorem example7Potential_def :
    example7Potential = fun x ↦ 1 + (1 / 2 : ℝ) * Real.sin (4 * Real.pi * x) := rfl

@[grind =]
theorem example7Potential_apply (x : ℝ) :
    example7Potential x = 1 + (1 / 2 : ℝ) * Real.sin (4 * Real.pi * x) := rfl

/-- `example7Potential` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_example7Potential : Continuous example7Potential := by
  rw [example7Potential_def]; fun_prop

/-- `example7Potential` belongs to `MemLp · 2 unitIntervalMeasure`. -/
theorem memLp_example7Potential : MemLp example7Potential 2 unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact memLp_Icc01_of_continuousOn continuous_example7Potential.continuousOn

/-- `L2Unit ℝ` embedding of `example7Potential`. -/
def example7PotentialLp : L2Unit ℝ :=
  toL2Icc01 example7Potential continuous_example7Potential.continuousOn

private lemma trigBasisMode_four (x : ℝ) :
    trigBasisMode 4 x = Real.sqrt 2 * Real.sin (4 * Real.pi * x) := by
  rw [show (4 : ℕ) = 2 * 1 + 2 by rfl, trigBasisMode_even_succ]; norm_num

/-- Pointwise expansion of `example7Potential` in the orthonormal trigonometric basis. -/
theorem example7Potential_eq_trigBasisMode (x : ℝ) :
    example7Potential x =
      trigBasisMode 0 x + (1 / (2 * Real.sqrt 2)) * trigBasisMode 4 x := by
  rw [example7Potential_apply, trigBasisMode_zero, trigBasisMode_four]
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [h2]

/-- Exact $L^2([0, 1])$ trigonometric representation of `example7PotentialLp`. -/
theorem example7PotentialLp_eq :
    example7PotentialLp = trigBasisModeLp 0 + (1 / (2 * Real.sqrt 2)) • trigBasisModeLp 4 := by
  change (toL2Icc01 example7Potential continuous_example7Potential.continuousOn) = _
  refine Lp.ext ?_
  filter_upwards [coeFn_toL2Icc01 continuous_example7Potential.continuousOn,
    Lp.coeFn_add (trigBasisModeLp 0) ((1 / (2 * Real.sqrt 2)) • trigBasisModeLp 4),
    Lp.coeFn_smul (1 / (2 * Real.sqrt 2)) (trigBasisModeLp 4),
    coeFn_trigBasisModeLp 0, coeFn_trigBasisModeLp 4] with x hx hadd hsmul h0 h4
  rw [hx, hadd, Pi.add_apply, h0, hsmul, Pi.smul_apply, h4, smul_eq_mul]
  exact example7Potential_eq_trigBasisMode x

/-- Orthogonal projection of `example7PotentialLp` onto `{0, 1, 2, 3, 4}` in the trigonometric
basis recovers `example7PotentialLp` with zero projection error. -/
theorem orthoProj_trig_example7PotentialLp :
    orthoProj {0, 1, 2, 3, 4} trigBasisModeLp example7PotentialLp = example7PotentialLp := by
  let q : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := example7PotentialLp
  have heq : q = trigBasisModeLp 0 + (1 / (2 * Real.sqrt 2)) • trigBasisModeLp 4 :=
    example7PotentialLp_eq
  change orthoProj {0, 1, 2, 3, 4} trigBasisModeLp q = q
  conv_lhs => rw [heq]
  rw [orthoProj_add, orthoProj_smul,
    orthoProj_eq_self_of_mem orthonormal_trigBasisModeLp (by decide),
    orthoProj_eq_self_of_mem orthonormal_trigBasisModeLp (by decide)]
  exact heq.symm

/-- Exact recovery of `example7PotentialLp` on the four-element trigonometric basis `{0, 1, 2, 4}`
corresponding to `{cos(2(l-1)π x), sin(2lπ x)}_{l=1}^2`. -/
theorem orthoProj_trig_example7PotentialLp_four :
    orthoProj {0, 1, 2, 4} trigBasisModeLp example7PotentialLp = example7PotentialLp := by
  let q : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := example7PotentialLp
  have heq : q = trigBasisModeLp 0 + (1 / (2 * Real.sqrt 2)) • trigBasisModeLp 4 :=
    example7PotentialLp_eq
  change orthoProj {0, 1, 2, 4} trigBasisModeLp q = q
  conv_lhs => rw [heq]
  rw [orthoProj_add, orthoProj_smul,
    orthoProj_eq_self_of_mem orthonormal_trigBasisModeLp (by decide),
    orthoProj_eq_self_of_mem orthonormal_trigBasisModeLp (by decide)]
  exact heq.symm

/-- Exact squared $L^2([0, 1])$ integral of `example7Potential`: `∫₀¹ q(x)^2 dx = 9 / 8`. -/
theorem integral_example7Potential_sq :
    ∫ x in (0 : ℝ)..1, example7Potential x ^ 2 = 9 / 8 := by
  let q : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := example7PotentialLp
  have hnorm_sq : ∫ x in (0 : ℝ)..1, example7Potential x ^ 2 = ‖q‖ ^ 2 :=
    (norm_sq_toL2Icc01 continuous_example7Potential.continuousOn).symm
  have heq : q = trigBasisModeLp 0 + (1 / (2 * Real.sqrt 2)) • trigBasisModeLp 4 :=
    example7PotentialLp_eq
  rw [hnorm_sq, heq, norm_add_sq_real, inner_smul_right,
    inner_trigBasisModeLp, ite_eq_right (by decide), mul_zero, mul_zero, add_zero, norm_smul,
    orthonormal_trigBasisModeLp.norm_eq_one 0, orthonormal_trigBasisModeLp.norm_eq_one 4,
    one_pow, mul_one, Real.norm_of_nonneg (by positivity), div_pow, one_pow, mul_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Exact $L^2([0, 1])$ norm of `example7PotentialLp`: `‖example7PotentialLp‖ = √(9 / 8)`. -/
theorem norm_example7PotentialLp : ‖example7PotentialLp‖ = Real.sqrt (9 / 8) := by
  change ‖toL2Icc01 example7Potential continuous_example7Potential.continuousOn‖ = Real.sqrt (9 / 8)
  rw [← Real.sqrt_sq (norm_nonneg _),
    norm_sq_toL2Icc01 continuous_example7Potential.continuousOn, integral_example7Potential_sq]

/-- The $L^2([0, 1])$ norm of `example7PotentialLp` is not equal to `2`. -/
theorem erratum_example7_l2_norm_ne_two : ‖example7PotentialLp‖ ≠ 2 := by
  intro h
  have hsq : ‖example7PotentialLp‖ ^ 2 = 9 / 8 := by
    rw [norm_example7PotentialLp, Real.sq_sqrt (by norm_num)]
  rw [h] at hsq
  norm_num at hsq

/-- Strict upper bound `‖example7PotentialLp‖ < 17306 / 10000`. -/
theorem norm_example7PotentialLp_lt : ‖example7PotentialLp‖ < 17306 / 10000 := by
  rw [norm_example7PotentialLp, Real.sqrt_lt' (by norm_num)]
  norm_num

/-- By Bessel's inequality, every Legendre orthogonal projection of `example7Potential` has
$L^2([0, 1])$ norm at most `√(9 / 8)`. -/
theorem sqrt_integral_legendreProj_example7_le (n : ℕ) :
    Real.sqrt (∫ x in (0 : ℝ)..1, (Polynomial.legendreProj n example7Potential x) ^ 2) ≤
      Real.sqrt (9 / 8) := by
  refine Real.sqrt_le_sqrt ?_
  rw [← norm_orthoProj_shiftedLegendreLp_sq continuous_example7Potential.continuousOn n]
  let q : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := example7PotentialLp
  have hpy := norm_sub_orthoProj_sq_add_norm_orthoProj_sq
    orthonormal_shiftedLegendreLp (s := Finset.range n) q
  have hnorm_sq : ‖q‖ ^ 2 = 9 / 8 := by
    change ‖example7PotentialLp‖ ^ 2 = 9 / 8
    rw [norm_example7PotentialLp, Real.sq_sqrt (by norm_num)]
  have hnn : 0 ≤ ‖q - orthoProj (Finset.range n) shiftedLegendreLp q‖ ^ 2 := sq_nonneg _
  change ‖orthoProj (Finset.range n) shiftedLegendreLp q‖ ^ 2 ≤ 9 / 8
  linarith

/-- Every Legendre orthogonal projection of `example7Potential` has $L^2([0, 1])$ norm strictly
less than `1.7306`. -/
theorem sqrt_integral_legendreProj_example7_lt (n : ℕ) :
    Real.sqrt (∫ x in (0 : ℝ)..1, (Polynomial.legendreProj n example7Potential x) ^ 2) <
      17306 / 10000 :=
  (sqrt_integral_legendreProj_example7_le n).trans_lt (by
    rw [← norm_example7PotentialLp]
    exact norm_example7PotentialLp_lt)

private lemma deriv_const_mul_sin (c a : ℝ) :
    deriv (fun t ↦ c * Real.sin (a * t)) = fun t ↦ (c * a) * Real.cos (a * t) := funext fun t ↦
  ((((hasDerivAt_id t).const_mul a).sin).const_mul c).congr_deriv (by simp; ring) |>.deriv

private lemma deriv_const_mul_cos (c a : ℝ) :
    deriv (fun t ↦ c * Real.cos (a * t)) = fun t ↦ -(c * a) * Real.sin (a * t) := funext fun t ↦
  ((((hasDerivAt_id t).const_mul a).cos).const_mul c).congr_deriv (by simp; ring) |>.deriv

private lemma iteratedDeriv_four_mul_sin (a : ℝ) (k : ℕ) :
    iteratedDeriv (4 * k) (fun t ↦ Real.sin (a * t)) = fun t ↦ a ^ (4 * k) * Real.sin (a * t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h4 : 4 * (k + 1) = (((4 * k + 1) + 1) + 1) + 1 := by ring
    rw [h4, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, ih,
      deriv_const_mul_sin, deriv_const_mul_cos, deriv_const_mul_sin, deriv_const_mul_cos]
    ext t; ring

private lemma iteratedDeriv_poly_eval_eq_zero {m : ℕ} :
    ∀ {p : ℝ[X]}, p.natDegree < m → ∀ x : ℝ, iteratedDeriv m (fun t ↦ p.eval t) x = 0 := by
  induction m with
  | zero => intro p hp; omega
  | succ m ih =>
    intro p hp x
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun t ↦ p.eval t) = fun t ↦ (Polynomial.derivative p).eval t :=
      funext fun t ↦ (p.hasDerivAt t).deriv
    rw [hderiv]
    by_cases h0 : Polynomial.derivative p = 0
    · simp [h0]
    · have hlt : (Polynomial.derivative p).natDegree < m := by
        have := Polynomial.natDegree_derivative_lt (p := p) (fun hp0 ↦ h0 (by simp [hp0]))
        omega
      exact ih hlt x

/-- No real polynomial agrees with `example7Potential` on `[0, 1]`. -/
theorem example7_not_eqOn_polynomial (p : ℝ[X]) :
    ¬ Set.EqOn p.eval example7Potential (Icc (0 : ℝ) 1) := by
  intro heq
  let k : ℕ := p.natDegree + 1
  let m : ℕ := 4 * k
  have hm_pos : 0 < m := by omega
  have hnbhd : (fun t ↦ p.eval t) =ᶠ[𝓝 (1 / 8 : ℝ)] example7Potential :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num))
      fun t ht ↦ heq (Ioo_subset_Icc_self ht)
  have hderiv_eq : iteratedDeriv m (fun t ↦ p.eval t) (1 / 8 : ℝ) =
      iteratedDeriv m example7Potential (1 / 8 : ℝ) := hnbhd.iteratedDeriv_eq m
  have hp0 : iteratedDeriv m (fun t ↦ p.eval t) (1 / 8 : ℝ) = 0 :=
    iteratedDeriv_poly_eval_eq_zero (by omega) (1 / 8 : ℝ)
  have hex7 : iteratedDeriv m example7Potential (1 / 8 : ℝ) =
      (1 / 2 : ℝ) * (4 * Real.pi) ^ m := by
    have hfun : example7Potential =
        (fun _ : ℝ ↦ (1 : ℝ)) + (fun t ↦ (1 / 2 : ℝ) * Real.sin (4 * Real.pi * t)) := rfl
    have hconst : iteratedDeriv m (fun _ : ℝ ↦ (1 : ℝ)) (1 / 8 : ℝ) = 0 := by
      rw [show m = (m - 1) + 1 by omega, iteratedDeriv_succ']
      simp
    have hsin_cd : ContDiff ℝ m (fun t ↦ (1 / 2 : ℝ) * Real.sin (4 * Real.pi * t)) :=
      contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    have h1_cd : ContDiff ℝ m (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
    rw [hfun, iteratedDeriv_add h1_cd.contDiffAt hsin_cd.contDiffAt, hconst, zero_add,
      iteratedDeriv_const_mul_field, iteratedDeriv_four_mul_sin (4 * Real.pi) k]
    dsimp only
    rw [show 4 * Real.pi * (1 / 8 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
  rw [hp0, hex7] at hderiv_eq
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (4 * Real.pi) ^ m := by positivity
  linarith

/-- Every degree-`< n` Legendre projection of `example7Potential` has strictly positive squared
$L^2([0, 1])$ approximation error. -/
theorem integral_sub_legendreProj_example7_pos (n : ℕ) :
    0 < ∫ x in (0 : ℝ)..1,
      (example7Potential x - Polynomial.legendreProj n example7Potential x) ^ 2 := by
  refine integral_sub_sq_pos_of_not_eqOn continuous_example7Potential.continuousOn
    (Polynomial.continuous_legendreProj n example7Potential).continuousOn ?_
  intro heq
  obtain ⟨p, hp⟩ := exists_poly_eval_eq_legendreProj n example7Potential
  exact example7_not_eqOn_polynomial p fun x hx ↦ (hp x).trans (heq hx).symm

/-- On `example7PotentialLp`, the trigonometric projection onto `{0, 1, 2, 3, 4}` strictly beats
every degree-`< n` Legendre projection via `basisSelection_lt_iff`. -/
theorem example7_trig_strictly_beats_legendre (n : ℕ) :
    let q : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := example7PotentialLp
    ‖q - orthoProj {0, 1, 2, 3, 4} trigBasisModeLp q‖ <
      ‖q - orthoProj (Finset.range n) shiftedLegendreLp q‖ := by
  intro q
  rw [basisSelection_lt_iff orthonormal_trigBasisModeLp orthonormal_shiftedLegendreLp
    {0, 1, 2, 3, 4} (Finset.range n) q]
  have hrhs : ∑ j ∈ ({0, 1, 2, 3, 4} : Finset ℕ), ⟪q, trigBasisModeLp j⟫_ℝ ^ 2 = ‖q‖ ^ 2 := by
    rw [← norm_orthoProj_sq_eq_sum_sq orthonormal_trigBasisModeLp q,
      show orthoProj {0, 1, 2, 3, 4} trigBasisModeLp q = q from orthoProj_trig_example7PotentialLp]
  have hlhs : ∑ i ∈ Finset.range n, ⟪q, shiftedLegendreLp i⟫_ℝ ^ 2 =
      ‖q‖ ^ 2 -
        ∫ x in (0 : ℝ)..1,
          (example7Potential x - Polynomial.legendreProj n example7Potential x) ^ 2 := by
    have hpy := norm_sub_orthoProj_sq_eq orthonormal_shiftedLegendreLp (s := Finset.range n) q
    have herr := norm_sub_orthoProj_shiftedLegendreLp_sq continuous_example7Potential.continuousOn n
    change ‖q - orthoProj (Finset.range n) shiftedLegendreLp q‖ ^ 2 =
      ∫ x in (0 : ℝ)..1,
        (example7Potential x - Polynomial.legendreProj n example7Potential x) ^ 2 at herr
    linarith
  rw [hrhs, hlhs]
  linarith [integral_sub_legendreProj_example7_pos n]

/-- On `example7PotentialLp`, the four-element trigonometric projection onto `{0, 1, 2, 4}`
(`{cos(2(l-1)π x), sin(2lπ x)}_{l=1}^2`) also strictly beats every degree-`< n` Legendre
projection. -/
theorem example7_trig_four_strictly_beats_legendre (n : ℕ) :
    let q : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := example7PotentialLp
    ‖q - orthoProj {0, 1, 2, 4} trigBasisModeLp q‖ <
      ‖q - orthoProj (Finset.range n) shiftedLegendreLp q‖ := by
  intro q
  rw [orthoProj_trig_example7PotentialLp_four, sub_self, norm_zero, norm_pos_iff]
  intro hzero
  have hsq : ‖q - orthoProj (Finset.range n) shiftedLegendreLp q‖ ^ 2 = 0 := by
    rw [hzero, norm_zero, sq, mul_zero]
  change ‖toL2Icc01 example7Potential continuous_example7Potential.continuousOn -
    orthoProj (Finset.range n) shiftedLegendreLp
      (toL2Icc01 example7Potential continuous_example7Potential.continuousOn)‖ ^ 2 = 0 at hsq
  rw [norm_sub_orthoProj_shiftedLegendreLp_sq continuous_example7Potential.continuousOn n] at hsq
  exact (integral_sub_legendreProj_example7_pos n).ne' hsq

end Example7

/-! ### 7. Example 8: Hybrid Quadratic-Trigonometric Benchmark -/

section Example8

/-- Hybrid quadratic-trigonometric potential
`q(x) = 1 + (x - 1/2)^2 + (1/2) sin(4π x)`. -/
def example8Potential (x : ℝ) : ℝ :=
  1 + (x - 1 / 2) ^ 2 + (1 / 2 : ℝ) * Real.sin (4 * Real.pi * x)

/-- Definitional formula for `example8Potential`. -/
theorem example8Potential_def :
    example8Potential =
      fun x ↦ 1 + (x - 1 / 2) ^ 2 + (1 / 2 : ℝ) * Real.sin (4 * Real.pi * x) := rfl

@[grind =]
theorem example8Potential_apply (x : ℝ) :
    example8Potential x = 1 + (x - 1 / 2) ^ 2 + (1 / 2 : ℝ) * Real.sin (4 * Real.pi * x) := rfl

/-- `example8Potential` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_example8Potential : Continuous example8Potential := by
  rw [example8Potential_def]; fun_prop

/-- `example8Potential` belongs to `MemLp · 2 unitIntervalMeasure`. -/
theorem memLp_example8Potential : MemLp example8Potential 2 unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact memLp_Icc01_of_continuousOn continuous_example8Potential.continuousOn

/-- `L2Unit ℝ` embedding of `example8Potential`. -/
def example8PotentialLp : L2Unit ℝ :=
  toL2Icc01 example8Potential continuous_example8Potential.continuousOn

/-- Exact shifted Legendre representation of the quadratic part `1 + (x - 1/2)^2`:
`1 + (x - 1/2)^2 = (13/12) φ₀(x) + (1 / (6√5)) φ₂(x)`. -/
theorem example8PolyPart_eq_shiftedLegendre (x : ℝ) :
    1 + (x - 1 / 2) ^ 2 =
      (13 / 12 : ℝ) * Polynomial.shiftedLegendreOrthonormal 0 x +
        (1 / (6 * Real.sqrt 5)) * Polynomial.shiftedLegendreOrthonormal 2 x := by
  rw [Polynomial.shiftedLegendreOrthonormal_zero, Polynomial.shiftedLegendreOrthonormal_apply,
    Polynomial.legendre_two]
  simp only [Nat.cast_ofNat, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  norm_num
  have h5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [h5]
  ring

/-- Pointwise hybrid representation of `example8Potential` using `φ₀`, `φ₂`, and
`trigBasisMode 4`. -/
theorem example8Potential_eq_hybrid_basis (x : ℝ) :
    example8Potential x =
      (13 / 12 : ℝ) * Polynomial.shiftedLegendreOrthonormal 0 x +
        (1 / (6 * Real.sqrt 5)) * Polynomial.shiftedLegendreOrthonormal 2 x +
        (1 / (2 * Real.sqrt 2)) * trigBasisMode 4 x := by
  rw [example8Potential_apply, example8PolyPart_eq_shiftedLegendre, trigBasisMode_four]
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [h2]

/-- The constant basis element is shared between the shifted Legendre and trigonometric bases. -/
theorem shiftedLegendreLp_zero_eq_trigBasisModeLp_zero :
    shiftedLegendreLp 0 = trigBasisModeLp 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_shiftedLegendreLp 0, coeFn_trigBasisModeLp 0] with x hs ht
  rw [hs, ht, Polynomial.shiftedLegendreOrthonormal_zero, trigBasisMode_zero]

/-- Exact three-term hybrid basis representation of `example8PotentialLp` in `shiftedLegendreLp 0`,
`shiftedLegendreLp 2`, and `trigBasisModeLp 4`. -/
theorem example8PotentialLp_eq_hybrid :
    example8PotentialLp =
      (13 / 12 : ℝ) • shiftedLegendreLp 0 +
        (1 / (6 * Real.sqrt 5)) • shiftedLegendreLp 2 +
        (1 / (2 * Real.sqrt 2)) • trigBasisModeLp 4 := by
  change (toL2Icc01 example8Potential continuous_example8Potential.continuousOn) = _
  refine Lp.ext ?_
  filter_upwards [coeFn_toL2Icc01 continuous_example8Potential.continuousOn,
    Lp.coeFn_add ((13 / 12 : ℝ) • shiftedLegendreLp 0 +
        (1 / (6 * Real.sqrt 5)) • shiftedLegendreLp 2)
      ((1 / (2 * Real.sqrt 2)) • trigBasisModeLp 4),
    Lp.coeFn_add ((13 / 12 : ℝ) • shiftedLegendreLp 0)
      ((1 / (6 * Real.sqrt 5)) • shiftedLegendreLp 2),
    Lp.coeFn_smul (13 / 12 : ℝ) (shiftedLegendreLp 0),
    Lp.coeFn_smul (1 / (6 * Real.sqrt 5)) (shiftedLegendreLp 2),
    Lp.coeFn_smul (1 / (2 * Real.sqrt 2)) (trigBasisModeLp 4),
    coeFn_shiftedLegendreLp 0, coeFn_shiftedLegendreLp 2, coeFn_trigBasisModeLp 4] with x hx
      hadd1 hadd2 hs0 hs2 ht4 e0 e2 e4
  rw [hx, hadd1, Pi.add_apply, hadd2, Pi.add_apply, hs0, Pi.smul_apply, e0, hs2, Pi.smul_apply,
    e2, ht4, Pi.smul_apply, e4, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact example8Potential_eq_hybrid_basis x

/-- The quadratic part `1 + (x - 1/2)^2` of `example8Potential` has zero first shifted Legendre
coefficient. -/
theorem legendreCoeff_example8PolyPart_one :
    Polynomial.legendreCoeff (fun x ↦ 1 + (x - 1 / 2) ^ 2) 1 = 0 :=
  legendreCoeff_eq_zero_of_one_sub_eq (fun x _ ↦ by ring) (by decide : Odd 1)

/-- Exact first shifted Legendre inner product of `example8PotentialLp`, equal to `-√3 / (4π)`. -/
theorem inner_example8PotentialLp_shiftedLegendreLp_one :
    ⟪example8PotentialLp, shiftedLegendreLp 1⟫_ℝ = -Real.sqrt 3 / (4 * Real.pi) := by
  let q : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := example8PotentialLp
  change ⟪q, shiftedLegendreLp 1⟫_ℝ = -Real.sqrt 3 / (4 * Real.pi)
  have heq : q = (13 / 12 : ℝ) • shiftedLegendreLp 0 +
      (1 / (6 * Real.sqrt 5)) • shiftedLegendreLp 2 +
      (1 / (2 * Real.sqrt 2)) • trigBasisModeLp 4 := example8PotentialLp_eq_hybrid
  rw [heq, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_shiftedLegendreLp, inner_shiftedLegendreLp, ite_eq_right (by decide),
    ite_eq_right (by decide), mul_zero, mul_zero, add_zero, zero_add]
  have hinner : ⟪trigBasisModeLp 4, shiftedLegendreLp 1⟫_ℝ =
      Real.sqrt 2 * Real.sqrt 3 *
        ∫ x in (0 : ℝ)..1, Real.sin (4 * Real.pi * x) * (2 * x - 1) := by
    rw [trigBasisModeLp_eq_toL2Icc01 4, shiftedLegendreLp_eq_toL2Icc01 1, inner_toL2Icc01,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [trigBasisMode_four, Polynomial.shiftedLegendreOrthonormal_apply, Polynomial.legendre_one,
      Polynomial.eval_X]
    norm_num; ring
  have hint : ∫ x in (0 : ℝ)..1, Real.sin (4 * Real.pi * x) * (2 * x - 1) =
      -(1 / (2 * Real.pi)) := by
    let F : ℝ → ℝ := fun x ↦
      (1 - 2 * x) * Real.cos (4 * Real.pi * x) / (4 * Real.pi) +
        Real.sin (4 * Real.pi * x) / (8 * Real.pi ^ 2)
    have hd (x : ℝ) : HasDerivAt F (Real.sin (4 * Real.pi * x) * (2 * x - 1)) x := by
      have hlin : HasDerivAt (fun t ↦ 4 * Real.pi * t) (4 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (4 * Real.pi)
      have hu : HasDerivAt (fun t ↦ 1 - 2 * t) (-2) x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul 2)).congr_deriv
          (by simp)
      have h1 := ((hu.mul (hlin.cos)).div_const (4 * Real.pi))
      have h2 := (hlin.sin).div_const (8 * Real.pi ^ 2)
      refine (h1.add h2).congr_deriv ?_
      field_simp [Real.pi_ne_zero]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      ((by fun_prop : Continuous fun x ↦
        Real.sin (4 * Real.pi * x) * (2 * x - 1)).intervalIntegrable 0 1)
    rw [hftc]
    dsimp only [F]
    have hsin4 : Real.sin (4 * Real.pi * 1) = 0 := by
      rw [mul_one, show (4 : ℝ) * Real.pi = 0 + ((2 : ℕ) : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    have hcos4 : Real.cos (4 * Real.pi * 1) = 1 := by
      rw [mul_one, show (4 : ℝ) * Real.pi = 0 + ((2 : ℕ) : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_zero]
    simp only [hsin4, hcos4, mul_zero, Real.sin_zero, Real.cos_zero]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hinner, hint]
  simp only [starRingEnd_apply, star_trivial]
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [h2, Real.pi_ne_zero]
  ring

/-- `⟪example8PotentialLp, shiftedLegendreLp 1⟫_ℝ ≠ 0`. -/
theorem inner_example8PotentialLp_shiftedLegendreLp_one_ne_zero :
    ⟪example8PotentialLp, shiftedLegendreLp 1⟫_ℝ ≠ 0 := by
  rw [inner_example8PotentialLp_shiftedLegendreLp_one]
  exact div_ne_zero (neg_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)

private lemma inner_trigBasisModeLp_four_shiftedLegendreLp_even (m : ℕ) (hm : Even m) :
    ⟪trigBasisModeLp 4, shiftedLegendreLp m⟫_ℝ = 0 := by
  rw [trigBasisModeLp_eq_toL2Icc01 4, shiftedLegendreLp_eq_toL2Icc01 m, inner_toL2Icc01]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun x ↦ trigBasisMode 4 x * Polynomial.shiftedLegendreOrthonormal m x) (1 : ℝ)
    (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hsub
  have hneg : ∫ x in (0 : ℝ)..1,
      trigBasisMode 4 (1 - x) * Polynomial.shiftedLegendreOrthonormal m (1 - x) =
      -(∫ x in (0 : ℝ)..1, trigBasisMode 4 x * Polynomial.shiftedLegendreOrthonormal m x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [trigBasisMode_four, trigBasisMode_four,
      show 4 * Real.pi * (1 - x) = -(4 * Real.pi * x) + ((2 : ℕ) : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_neg, shiftedLegendreOrthonormal_one_sub,
      hm.neg_one_pow, one_mul]
    ring
  rw [hneg] at hsub
  linarith

/-- Exact second shifted Legendre inner product of `example8PotentialLp`:
`⟪example8PotentialLp, shiftedLegendreLp 2⟫_ℝ = 1 / (6√5)`. -/
theorem inner_example8PotentialLp_shiftedLegendreLp_two :
    ⟪example8PotentialLp, shiftedLegendreLp 2⟫_ℝ = 1 / (6 * Real.sqrt 5) := by
  let q : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := example8PotentialLp
  change ⟪q, shiftedLegendreLp 2⟫_ℝ = 1 / (6 * Real.sqrt 5)
  have heq : q = (13 / 12 : ℝ) • shiftedLegendreLp 0 +
      (1 / (6 * Real.sqrt 5)) • shiftedLegendreLp 2 +
      (1 / (2 * Real.sqrt 2)) • trigBasisModeLp 4 := example8PotentialLp_eq_hybrid
  rw [heq, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_shiftedLegendreLp, inner_shiftedLegendreLp, ite_eq_right (by decide),
    ite_eq_left rfl, inner_trigBasisModeLp_four_shiftedLegendreLp_even 2 (by decide)]
  simp

/-- In `example8PotentialLp`, the degree-2 Legendre coefficient is strictly smaller in magnitude
than the degree-1 Legendre coefficient (`1 / (6√5) < √3 / (4π)`). -/
theorem abs_inner_example8PotentialLp_shiftedLegendreLp_two_lt_one :
    |⟪example8PotentialLp, shiftedLegendreLp 2⟫_ℝ| <
      |⟪example8PotentialLp, shiftedLegendreLp 1⟫_ℝ| := by
  rw [inner_example8PotentialLp_shiftedLegendreLp_two,
    inner_example8PotentialLp_shiftedLegendreLp_one, abs_div, abs_div, abs_neg,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    ← sq_lt_sq₀ (by positivity) (by positivity), div_pow, div_pow, one_pow, mul_pow,
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), mul_pow]
  have hpi_sq : Real.pi ^ 2 < 16 := by
    have := Real.pi_lt_four
    nlinarith [Real.pi_pos]
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [sq_pos_of_pos Real.pi_pos]

/-- No finite Legendre projection recovers `example8Potential` everywhere on `[0, 1]`. -/
theorem example8_not_exact_legendre (n : ℕ) :
    ∃ x ∈ Icc (0 : ℝ) 1,
      Polynomial.legendreProj n example8Potential x ≠ example8Potential x := by
  by_contra h
  push Not at h
  obtain ⟨p, hp⟩ := exists_poly_eval_eq_legendreProj n example8Potential
  let q : ℝ[X] := p - (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ 2
  refine example7_not_eqOn_polynomial q fun x hx ↦ ?_
  have hpx := (hp x).trans (h x hx)
  simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    hpx, example8Potential_apply, example7Potential_apply]
  ring

/-- Every degree-`< n` Legendre projection of `example8Potential` has strictly positive squared
$L^2([0, 1])$ approximation error. -/
theorem integral_sub_legendreProj_example8_pos (n : ℕ) :
    0 < ∫ x in (0 : ℝ)..1,
      (example8Potential x - Polynomial.legendreProj n example8Potential x) ^ 2 := by
  refine integral_sub_sq_pos_of_not_eqOn continuous_example8Potential.continuousOn
    (Polynomial.continuous_legendreProj n example8Potential).continuousOn ?_
  intro heq
  obtain ⟨x, hx, hne⟩ := example8_not_exact_legendre n
  exact hne (heq hx).symm

/-- Exact Fourier cosine integral of `(x - 1/2)^2`:
`∫₀¹ (x - 1/2)^2 cos(2kπ x) dx = 1 / (2 (kπ)^2)` for `k ≥ 1`. -/
theorem integral_sub_half_sq_mul_cos_two_pi {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, (x - 1 / 2) ^ 2 * Real.cos (2 * (k : ℝ) * Real.pi * x) =
      1 / (2 * ((k : ℝ) * Real.pi) ^ 2) := by
  let a : ℝ := 2 * (k : ℝ) * Real.pi
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast (by omega : k ≠ 0)))
    Real.pi_ne_zero
  let F : ℝ → ℝ := fun x ↦
    ((x - 1 / 2) ^ 2 - 2 / a ^ 2) * Real.sin (a * x) / a +
      2 * (x - 1 / 2) * Real.cos (a * x) / a ^ 2
  have hd (x : ℝ) : HasDerivAt F ((x - 1 / 2) ^ 2 * Real.cos (a * x)) x := by
    have hlin : HasDerivAt (fun t ↦ a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have hq : HasDerivAt (fun t ↦ (t - 1 / 2) ^ 2 - 2 / a ^ 2) (2 * (x - 1 / 2)) x :=
      (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).pow 2).sub_const (2 / a ^ 2) |>.congr_deriv
        (by simp)
    have hlin2 : HasDerivAt (fun t ↦ 2 * (t - 1 / 2)) 2 x := by
      simpa using (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul 2)
    refine (((hq.mul hlin.sin).div_const a).add
      ((hlin2.mul hlin.cos).div_const (a ^ 2))).congr_deriv ?_
    field_simp [ha]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous fun x ↦ (x - 1 / 2) ^ 2 * Real.cos (a * x)).intervalIntegrable 0 1)
  rw [hftc]
  dsimp only [F]
  have hsin1 : Real.sin (a * 1) = 0 := by
    dsimp [a]
    rw [mul_one, show 2 * (k : ℝ) * Real.pi = 0 + (k : ℕ) * (2 * Real.pi) by ring]
    simpa using Real.sin_add_nat_mul_two_pi 0 k
  have hcos1 : Real.cos (a * 1) = 1 := by
    dsimp [a]
    rw [mul_one, show 2 * (k : ℝ) * Real.pi = 0 + (k : ℕ) * (2 * Real.pi) by ring]
    simp
  simp only [hsin1, hcos1, mul_zero, Real.sin_zero, Real.cos_zero]
  dsimp [a]
  field_simp [Real.pi_ne_zero, (by exact_mod_cast (by omega : k ≠ 0) : (k : ℝ) ≠ 0)]
  ring

/-- Odd trigonometric inner products of `example8PotentialLp` never vanish:
`⟪example8PotentialLp, trigBasisModeLp (2m + 1)⟫_ℝ = √2 / (2 ((m+1) π)^2)`. -/
theorem inner_example8PotentialLp_trigBasisModeLp_odd (m : ℕ) :
    ⟪example8PotentialLp, trigBasisModeLp (2 * m + 1)⟫_ℝ =
      Real.sqrt 2 / (2 * (((m + 1 : ℕ) : ℝ) * Real.pi) ^ 2) := by
  change ⟪toL2Icc01 example8Potential continuous_example8Potential.continuousOn,
    trigBasisModeLp (2 * m + 1)⟫_ℝ = _
  rw [trigBasisModeLp_eq_toL2Icc01 (2 * m + 1), inner_toL2Icc01]
  have hsplit : (fun x ↦ example8Potential x * trigBasisMode (2 * m + 1) x) =
      fun x ↦ (1 * trigBasisMode (2 * m + 1) x +
        (1 / 2 : ℝ) * Real.sin (4 * Real.pi * x) * trigBasisMode (2 * m + 1) x) +
        (x - 1 / 2) ^ 2 * trigBasisMode (2 * m + 1) x := by
    ext x; rw [example8Potential_apply]; ring
  rw [hsplit, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x ↦ 1 * trigBasisMode (2 * m + 1) x +
        (1 / 2 : ℝ) * Real.sin (4 * Real.pi * x) * trigBasisMode (2 * m + 1) x).intervalIntegrable
        0 1)
      ((by fun_prop : Continuous fun x ↦
        (x - 1 / 2) ^ 2 * trigBasisMode (2 * m + 1) x).intervalIntegrable 0 1),
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x ↦ 1 * trigBasisMode (2 * m + 1) x).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun x ↦
        (1 / 2 : ℝ) * Real.sin (4 * Real.pi * x) * trigBasisMode (2 * m + 1) x).intervalIntegrable
        0 1)]
  have h1 : ∫ x in (0 : ℝ)..1, 1 * trigBasisMode (2 * m + 1) x = 0 := by
    have hi := integral_trigBasisMode_mul 0 (2 * m + 1)
    simpa [trigBasisMode_zero, ite_eq_right (by omega : (0 : ℕ) ≠ 2 * m + 1)] using hi
  have hsin : ∫ x in (0 : ℝ)..1,
      (1 / 2 : ℝ) * Real.sin (4 * Real.pi * x) * trigBasisMode (2 * m + 1) x = 0 := by
    have hi := integral_trigBasisMode_mul 4 (2 * m + 1)
    rw [ite_eq_right (by omega : (4 : ℕ) ≠ 2 * m + 1)] at hi
    have hmul : (fun x ↦ (1 / 2 : ℝ) * Real.sin (4 * Real.pi * x) * trigBasisMode (2 * m + 1) x) =
        fun x ↦ (1 / (2 * Real.sqrt 2)) * (trigBasisMode 4 x * trigBasisMode (2 * m + 1) x) := by
      ext x
      rw [trigBasisMode_four]
      have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [h2]
    rw [hmul, intervalIntegral.integral_const_mul, hi, mul_zero]
  have hq : ∫ x in (0 : ℝ)..1, (x - 1 / 2) ^ 2 * trigBasisMode (2 * m + 1) x =
      Real.sqrt 2 / (2 * (((m + 1 : ℕ) : ℝ) * Real.pi) ^ 2) := by
    have heq : (fun x ↦ (x - 1 / 2) ^ 2 * trigBasisMode (2 * m + 1) x) =
        fun x ↦ Real.sqrt 2 * ((x - 1 / 2) ^ 2 *
          Real.cos (2 * ((m + 1 : ℕ) : ℝ) * Real.pi * x)) := by
      ext x; rw [trigBasisMode_odd]; ring
    rw [heq, intervalIntegral.integral_const_mul,
      integral_sub_half_sq_mul_cos_two_pi (by omega : 1 ≤ m + 1)]
    ring
  rw [h1, hsin, hq, zero_add, zero_add]

/-- Every finite trigonometric orthogonal projection of `example8PotentialLp` has strictly
positive $L^2([0, 1])$ residual norm. -/
theorem example8_not_exact_trig (N : ℕ) :
    let q : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := example8PotentialLp
    0 < ‖q - orthoProj (Finset.range N) trigBasisModeLp q‖ := by
  intro q
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hinner0 : ⟪q - orthoProj (Finset.range N) trigBasisModeLp q,
      trigBasisModeLp (2 * N + 1)⟫_ℝ = 0 := by
    rw [h0, inner_zero_left]
  have horth : ⟪orthoProj (Finset.range N) trigBasisModeLp q,
      trigBasisModeLp (2 * N + 1)⟫_ℝ = 0 := by
    rw [orthoProj_apply, sum_inner]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiN : i < N := Finset.mem_range.mp hi
    rw [real_inner_smul_left, inner_trigBasisModeLp, ite_eq_right (by omega), mul_zero]
  rw [inner_sub_left, horth, sub_zero] at hinner0
  have hval : ⟪q, trigBasisModeLp (2 * N + 1)⟫_ℝ =
      Real.sqrt 2 / (2 * (((N + 1 : ℕ) : ℝ) * Real.pi) ^ 2) :=
    inner_example8PotentialLp_trigBasisModeLp_odd N
  rw [hval] at hinner0
  have hpos : (0 : ℝ) < Real.sqrt 2 / (2 * (((N + 1 : ℕ) : ℝ) * Real.pi) ^ 2) := by positivity
  linarith

/-- Hybrid three-element basis `(φ₀, φ₂, ψ₄)` selected in Example 8 (`shiftedLegendreLp 0 =
trigBasisModeLp 0` collapses the duplicate constant function). -/
def example8HybridBasis : Fin 3 → Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  ![shiftedLegendreLp 0, shiftedLegendreLp 2, trigBasisModeLp 4]

/-- Definitional characterization of `example8HybridBasis`. -/
theorem example8HybridBasis_def :
    example8HybridBasis = ![shiftedLegendreLp 0, shiftedLegendreLp 2, trigBasisModeLp 4] := rfl

/-- The hybrid three-element basis `{φ₀, φ₂, √2 sin(4π x)}` is orthonormal in `L²([0, 1])`. -/
theorem orthonormal_example8HybridBasis : Orthonormal ℝ example8HybridBasis := by
  rw [orthonormal_iff_ite]
  intro i j
  have h04 : ⟪shiftedLegendreLp 0, trigBasisModeLp 4⟫_ℝ = 0 := by
    rw [shiftedLegendreLp_zero_eq_trigBasisModeLp_zero, inner_trigBasisModeLp,
      ite_eq_right (by decide)]
  have h24 : ⟪shiftedLegendreLp 2, trigBasisModeLp 4⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_trigBasisModeLp_four_shiftedLegendreLp_even 2 (by decide)
  have h42 : ⟪trigBasisModeLp 4, shiftedLegendreLp 2⟫_ℝ = 0 :=
    inner_trigBasisModeLp_four_shiftedLegendreLp_even 2 (by decide)
  fin_cases i <;> fin_cases j <;>
    simp [example8HybridBasis_def, h04, h24, h42, real_inner_comm,
      orthonormal_shiftedLegendreLp.norm_eq_one, orthonormal_trigBasisModeLp.norm_eq_one]

/-- Orthogonal projection of `example8PotentialLp` onto the three-element hybrid basis recovers
`example8PotentialLp` exactly. -/
theorem orthoProj_example8HybridBasis_example8PotentialLp :
    orthoProj Finset.univ example8HybridBasis example8PotentialLp = example8PotentialLp := by
  let q : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := example8PotentialLp
  have heq : q = (13 / 12 : ℝ) • example8HybridBasis 0 +
      (1 / (6 * Real.sqrt 5)) • example8HybridBasis 1 +
      (1 / (2 * Real.sqrt 2)) • example8HybridBasis 2 :=
    example8PotentialLp_eq_hybrid
  change orthoProj Finset.univ example8HybridBasis q = q
  conv_lhs => rw [heq]
  rw [orthoProj_add, orthoProj_add, orthoProj_smul, orthoProj_smul, orthoProj_smul,
    orthoProj_eq_self_of_mem orthonormal_example8HybridBasis (Finset.mem_univ 0),
    orthoProj_eq_self_of_mem orthonormal_example8HybridBasis (Finset.mem_univ 1),
    orthoProj_eq_self_of_mem orthonormal_example8HybridBasis (Finset.mem_univ 2)]
  exact heq.symm

end Example8

end Papers.arxiv_2202_08191

end
