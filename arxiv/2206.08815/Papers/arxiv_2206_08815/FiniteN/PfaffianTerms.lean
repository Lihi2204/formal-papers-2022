module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08815.FiniteN.VarianceIntegrals

/-!
# Symplectic Pfaffian Number-Variance Pre-Kernel Terms

This module formalizes under standard Lean axioms the Pfaffian kernel-difference representations
for $V_N^{(4)}(a)$, the four pre-kernel variance integrals $V_{N,\mathrm{I}}^{(4)}(a), \dots,
V_{N,\mathrm{IV}}^{(4)}(a)$, the vanishing of $\mathrm{II}$, $\mathrm{III}$, $\mathrm{IV}$, the
diagonal evaluation of $V_{N,\mathrm{I}}^{(4)}(a)$, and the angular vanishing lemma for the
cross-pre-kernel integrand.

## Main declarations

- `Papers.arxiv_2206_08815.symplecticNumberVariance_eq_pfaffian_diff`
- `Papers.arxiv_2206_08815.symplecticNumberVariance_eq_two_mul_pfaffian`
- `Papers.arxiv_2206_08815.symplecticVarTermI`,
  `Papers.arxiv_2206_08815.symplecticVarTermII`,
  `Papers.arxiv_2206_08815.symplecticVarTermIII`,
  `Papers.arxiv_2206_08815.symplecticVarTermIV`
- `Papers.arxiv_2206_08815.symplecticVarTermI_eq_sum`,
  `Papers.arxiv_2206_08815.symplecticVarTermII_eq_zero`,
  `Papers.arxiv_2206_08815.symplecticVarTermIII_eq_zero`,
  `Papers.arxiv_2206_08815.symplecticVarTermIV_eq_zero`

## Source correspondence

- `ABEv2.tex`, Section 2.2 (`\eqref{VN Pfa}`, lines 1056–1156).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped Real ENNReal ComplexConjugate

namespace Papers.arxiv_2206_08815

/-- Pfaffian kernel-difference integral representation of $V_N^{(4)}(a)$ for $N \ge 1$
(`\eqref{VN Pfa}`, first line). -/
theorem symplecticNumberVariance_eq_pfaffian_diff {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (hN : 1 ≤ N) (a : ℝ) :
    (symplecticNumberVariance N g a : ℂ) =
      ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖},
        (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
          ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
          ((‖skewPreKernel N g z w‖ ^ 2 : ℂ) -
            (‖skewPreKernel N g z (starRingEnd ℂ w)‖ ^ 2 : ℂ))
        ∂planarAreaMeasure ∂planarAreaMeasure := by
  rw [symplecticNumberVariance_eq_integral_ext h hN a, ← integral_complex_ofReal]
  refine setIntegral_congr_fun (measurableSet_Iio.preimage continuous_norm.measurable) fun z _ ↦ ?_
  rw [← integral_complex_ofReal]
  exact setIntegral_congr_fun (measurableSet_Ioi.preimage continuous_norm.measurable) fun w _ ↦
    symplecticCorrFun_one_mul_sub_two h hN z w

private theorem integrable_symplectic_G_z_mul_w {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (h2N1 : HasFiniteMoments N (2 * N + 1) g)
    (z : ℂ) (a : ℝ) :
    IntegrableOn
      (fun w : ℂ ↦ (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
        ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
        (‖skewPreKernel N g z w‖ ^ 2 : ℂ))
      {w : ℂ | a < ‖w‖} planarAreaMeasure := by
  have hpos : ∀ j < 2 * N, 0 < planarMoment N g j := fun j hj ↦ h.planarMoment_pos hj
  have hmon (m l : ℕ) (hml : m + l + 2 < 2 * (2 * N + 1)) :
      IntegrableOn
        (fun w : ℂ ↦ (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
          (w ^ m * (starRingEnd ℂ w) ^ l))
        {w : ℂ | a < ‖w‖} planarAreaMeasure := by
    have heq (w : ℂ) : (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
        (w ^ m * (starRingEnd ℂ w) ^ l) =
        (w ^ m * (starRingEnd ℂ w) ^ (l + 1) * (boltzmannWeight N g w : ℂ)) -
          (w ^ (m + 1) * (starRingEnd ℂ w) ^ l * (boltzmannWeight N g w : ℂ)) := by
      simp only [pow_succ]; ring
    simp_rw [heq]
    exact ((h2N1.integrable_pow_mul_conj_pow (by omega)).sub
      (h2N1.integrable_pow_mul_conj_pow (by omega))).mono_measure Measure.restrict_le_self
  have hfun (w : ℂ) :
      (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
        ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
        (‖skewPreKernel N g z w‖ ^ 2 : ℂ) =
      ((starRingEnd ℂ z - z) * (boltzmannWeight N g z : ℂ)) *
        ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
        ∑ k' ∈ Finset.range N, ∑ l' ∈ Finset.range (k' + 1),
          ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) : ℝ) : ℂ) *
          ((skewCoeff N g (2 * k' + 1) * skewCoeff N g (2 * l') : ℝ) : ℂ) *
          ((z ^ (2 * k + 1) * (starRingEnd ℂ z) ^ (2 * k' + 1)) *
            ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
              (w ^ (2 * l) * (starRingEnd ℂ w) ^ (2 * l'))) -
          (z ^ (2 * k + 1) * (starRingEnd ℂ z) ^ (2 * l')) *
            ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
              (w ^ (2 * l) * (starRingEnd ℂ w) ^ (2 * k' + 1))) -
          (z ^ (2 * l) * (starRingEnd ℂ z) ^ (2 * k' + 1)) *
            ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
              (w ^ (2 * k + 1) * (starRingEnd ℂ w) ^ (2 * l'))) +
          (z ^ (2 * l) * (starRingEnd ℂ z) ^ (2 * l')) *
            ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
              (w ^ (2 * k + 1) * (starRingEnd ℂ w) ^ (2 * k' + 1)))) := by
    rw [← Complex.mul_conj', conj_skewPreKernel, skewPreKernel_def,
      skewPreKernel_def, skewPreKernelG_eq_double_sum hpos z w,
      skewPreKernelG_eq_double_sum hpos w z,
      skewPreKernelG_eq_double_sum hpos (starRingEnd ℂ z) (starRingEnd ℂ w),
      skewPreKernelG_eq_double_sum hpos (starRingEnd ℂ w) (starRingEnd ℂ z)]
    have hfactor (S : ℂ) :
        (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
          ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) * S =
        ((starRingEnd ℂ z - z) * (boltzmannWeight N g z : ℂ)) *
          ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) * S) := by push_cast; ring
    rw [hfactor _]; congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l' _ ↦ by push_cast; ring
  simp_rw [hfun]
  refine Integrable.const_mul (integrable_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun l hl ↦
    integrable_finsetSum _ fun k' hk' ↦ integrable_finsetSum _ fun l' hl' ↦ ?_) _
  have := Finset.mem_range.mp hk; have := Finset.mem_range.mp hl
  have := Finset.mem_range.mp hk'; have := Finset.mem_range.mp hl'
  exact ((((hmon _ _ (by omega)).const_mul _).sub
    ((hmon _ _ (by omega)).const_mul _)).sub
    ((hmon _ _ (by omega)).const_mul _)).add
    ((hmon _ _ (by omega)).const_mul _) |>.const_mul _

/-- Second Pfaffian variance integral representation (`\eqref{VN Pfa}`, second line): under
finiteness of the $2N$-th moment ($M = 2N + 1$), conjugation invariance $w \mapsto \bar{w}$ on
$\{w : a < \|w\|\}$ folds the difference into twice the $|\kappa_N(z, w)|^2$ integral. -/
theorem symplecticNumberVariance_eq_two_mul_pfaffian {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N + 1) g) (hN : 1 ≤ N) (a : ℝ) :
    (symplecticNumberVariance N g a : ℂ) =
      2 * ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖},
        (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
          ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
          (‖skewPreKernel N g z w‖ ^ 2 : ℂ)
        ∂planarAreaMeasure ∂planarAreaMeasure := by
  have h2N : HasFiniteMoments N (2 * N) g := h.mono (by omega)
  rw [symplecticNumberVariance_eq_pfaffian_diff h2N hN a]
  have hinner (z : ℂ) :
      (∫ w in {w : ℂ | a < ‖w‖},
        (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
          ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
          ((‖skewPreKernel N g z w‖ ^ 2 : ℂ) -
            (‖skewPreKernel N g z (starRingEnd ℂ w)‖ ^ 2 : ℂ))
        ∂planarAreaMeasure) =
      2 * ∫ w in {w : ℂ | a < ‖w‖},
        (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
          ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
          (‖skewPreKernel N g z w‖ ^ 2 : ℂ)
        ∂planarAreaMeasure := by
    let f1 (w : ℂ) : ℂ :=
      (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
        ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
        (‖skewPreKernel N g z w‖ ^ 2 : ℂ)
    let f2 (w : ℂ) : ℂ :=
      (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
        ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
        (‖skewPreKernel N g z (starRingEnd ℂ w)‖ ^ 2 : ℂ)
    have hf1 : IntegrableOn f1 {w : ℂ | a < ‖w‖} planarAreaMeasure :=
      integrable_symplectic_G_z_mul_w h2N h z a
    have hconj_eq (w : ℂ) : f1 (starRingEnd ℂ w) = -f2 w := by
      dsimp only [f1, f2]; simp only [starRingEnd_self_apply, boltzmannWeight_conj]; ring
    have hf2 : IntegrableOn f2 {w : ℂ | a < ‖w‖} planarAreaMeasure := by
      have hf2_eq : f2 = fun w : ℂ ↦ -f1 (starRingEnd ℂ w) := by ext w; rw [hconj_eq]; ring
      rw [hf2_eq]
      exact (integrableOn_comp_conj_set (fun _ ↦ by simp) hf1).neg
    have hsplit : (fun w : ℂ ↦ (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
        ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
        ((‖skewPreKernel N g z w‖ ^ 2 : ℂ) -
          (‖skewPreKernel N g z (starRingEnd ℂ w)‖ ^ 2 : ℂ))) = fun w ↦ f1 w - f2 w := by
      ext w; dsimp only [f1, f2]; ring
    have hneg2 : (∫ w in {w : ℂ | a < ‖w‖}, f2 w ∂planarAreaMeasure) =
        -∫ w in {w : ℂ | a < ‖w‖}, f1 w ∂planarAreaMeasure := by
      rw [← integral_ext_conj_planarAreaMeasure a f1, ← integral_neg]
      exact setIntegral_congr_fun (measurableSet_Ioi.preimage continuous_norm.measurable)
        fun w _ ↦ by rw [hconj_eq]; ring
    rw [hsplit, integral_sub hf1 hf2, hneg2, sub_neg_eq_add, two_mul]
  simp_rw [hinner, integral_const_mul]

/-- First pre-kernel variance integral $V_{N,\mathrm{I}}^{(4)}(a)$ (`ABEv2.tex`, line 1089). -/
def symplecticVarTermI (N : ℕ) (g : ℝ → EReal) (a : ℝ) : ℂ :=
  4 * ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖},
    starRingEnd ℂ z * w * ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
      skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z)
    ∂planarAreaMeasure ∂planarAreaMeasure

theorem symplecticVarTermI_def (N : ℕ) (g : ℝ → EReal) (a : ℝ) :
    symplecticVarTermI N g a =
      4 * ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖},
        starRingEnd ℂ z * w * ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
          skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z)
        ∂planarAreaMeasure ∂planarAreaMeasure := by rfl

/-- Second pre-kernel variance integral $V_{N,\mathrm{II}}^{(4)}(a)$ (`ABEv2.tex`, line 1091). -/
def symplecticVarTermII (N : ℕ) (g : ℝ → EReal) (a : ℝ) : ℂ :=
  4 * ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖},
    z * starRingEnd ℂ w * ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
      skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z)
    ∂planarAreaMeasure ∂planarAreaMeasure

theorem symplecticVarTermII_def (N : ℕ) (g : ℝ → EReal) (a : ℝ) :
    symplecticVarTermII N g a =
      4 * ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖},
        z * starRingEnd ℂ w * ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
          skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z)
        ∂planarAreaMeasure ∂planarAreaMeasure := by rfl

/-- Third pre-kernel variance integral $V_{N,\mathrm{III}}^{(4)}(a)$ (`ABEv2.tex`, line 1093). -/
def symplecticVarTermIII (N : ℕ) (g : ℝ → EReal) (a : ℝ) : ℂ :=
  4 * ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖},
    z * w * ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
      skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z)
    ∂planarAreaMeasure ∂planarAreaMeasure

theorem symplecticVarTermIII_def (N : ℕ) (g : ℝ → EReal) (a : ℝ) :
    symplecticVarTermIII N g a =
      4 * ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖},
        z * w * ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
          skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z)
        ∂planarAreaMeasure ∂planarAreaMeasure := by rfl

/-- Fourth pre-kernel variance integral $V_{N,\mathrm{IV}}^{(4)}(a)$ (`ABEv2.tex`, line 1095). -/
def symplecticVarTermIV (N : ℕ) (g : ℝ → EReal) (a : ℝ) : ℂ :=
  4 * ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖},
    starRingEnd ℂ z * starRingEnd ℂ w *
      ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
      skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z)
    ∂planarAreaMeasure ∂planarAreaMeasure

theorem symplecticVarTermIV_def (N : ℕ) (g : ℝ → EReal) (a : ℝ) :
    symplecticVarTermIV N g a =
      4 * ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖},
        starRingEnd ℂ z * starRingEnd ℂ w *
          ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
          skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z)
        ∂planarAreaMeasure ∂planarAreaMeasure := by rfl

/-- Monomial expansion of
`z^p * z̄^(1-p) * w^q * w̄^(1-q) * e^{-N(Q(z)+Q(w))} G_N(z,w) G_N(w̄,z̄)`. -/
theorem prefactor_G_expand {N : ℕ} {g : ℝ → EReal}
    (hpos : ∀ j < 2 * N, 0 < planarMoment N g j) (p q : ℕ) (z w : ℂ) :
    z ^ p * (starRingEnd ℂ z) ^ (1 - p) * (w ^ q * (starRingEnd ℂ w) ^ (1 - q)) *
        ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
        skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z) =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
      ∑ k' ∈ Finset.range N, ∑ l' ∈ Finset.range (k' + 1),
        (((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) *
            skewCoeff N g (2 * k' + 1) * skewCoeff N g (2 * l') : ℝ) : ℂ) *
          (z ^ (2 * k + 1 + p) * (starRingEnd ℂ z) ^ (2 * l' + (1 - p)) *
            (boltzmannWeight N g z : ℂ))) *
        (w ^ (2 * l + q) * (starRingEnd ℂ w) ^ (2 * k' + 1 + (1 - q)) *
          (boltzmannWeight N g w : ℂ)) := by
  rw [skewPreKernelG_eq_double_sum hpos z w,
    skewPreKernelG_eq_double_sum hpos (starRingEnd ℂ w) (starRingEnd ℂ z),
    mul_assoc _ (∑ k ∈ Finset.range N, _), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  push_cast
  rw [pow_add z (2 * k + 1) p, pow_add (starRingEnd ℂ z) (2 * l') (1 - p),
    pow_add w (2 * l) q, pow_add (starRingEnd ℂ w) (2 * k' + 1) (1 - q)]
  ring

/-- Inner exterior $w$-integral evaluation for the pre-kernel monomial expansion. -/
theorem inner_prefactor_G_eval {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (p q : ℕ) (hq : q ≤ 1) (a : ℝ) (z : ℂ) :
    (∫ w in {w : ℂ | a < ‖w‖},
        z ^ p * (starRingEnd ℂ z) ^ (1 - p) * (w ^ q * (starRingEnd ℂ w) ^ (1 - q)) *
          ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
          skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z)
        ∂planarAreaMeasure) =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
      ∑ k' ∈ Finset.range N, ∑ l' ∈ Finset.range (k' + 1),
        (((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) *
            skewCoeff N g (2 * k' + 1) * skewCoeff N g (2 * l') : ℝ) : ℂ) *
          (if 2 * l + q = 2 * k' + 1 + (1 - q) then
            (upperTruncMoment N g (2 * l + q) a : ℂ) else 0)) *
        (z ^ (2 * k + 1 + p) * (starRingEnd ℂ z) ^ (2 * l' + (1 - p)) *
          (boltzmannWeight N g z : ℂ)) := by
  have hpos : ∀ j < 2 * N, 0 < planarMoment N g j := fun j hj ↦ h.planarMoment_pos hj
  have hint_w {k l k' l' : ℕ} (hk : k < N) (hl : l < k + 1) (hk' : k' < N) (hl' : l' < k' + 1) :
      IntegrableOn (fun w : ℂ ↦
          (((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) *
              skewCoeff N g (2 * k' + 1) * skewCoeff N g (2 * l') : ℝ) : ℂ) *
            (z ^ (2 * k + 1 + p) * (starRingEnd ℂ z) ^ (2 * l' + (1 - p)) *
              (boltzmannWeight N g z : ℂ))) *
          (w ^ (2 * l + q) * (starRingEnd ℂ w) ^ (2 * k' + 1 + (1 - q)) *
            (boltzmannWeight N g w : ℂ)))
        {w : ℂ | a < ‖w‖} planarAreaMeasure :=
    ((h.integrable_pow_mul_conj_pow (by omega)).mono_measure
      Measure.restrict_le_self).const_mul _
  simp_rw [prefactor_G_expand hpos p q z]
  rw [integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun l hl ↦
    integrable_finsetSum _ fun k' hk' ↦ integrable_finsetSum _ fun l' hl' ↦
      hint_w (Finset.mem_range.mp hk) (Finset.mem_range.mp hl)
        (Finset.mem_range.mp hk') (Finset.mem_range.mp hl')]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN := Finset.mem_range.mp hk
  rw [integral_finsetSum _ fun l hl ↦ integrable_finsetSum _ fun k' hk' ↦
    integrable_finsetSum _ fun l' hl' ↦
      hint_w hkN (Finset.mem_range.mp hl) (Finset.mem_range.mp hk') (Finset.mem_range.mp hl')]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlN := Finset.mem_range.mp hl
  rw [integral_finsetSum _ fun k' hk' ↦ integrable_finsetSum _ fun l' hl' ↦
    hint_w hkN hlN (Finset.mem_range.mp hk') (Finset.mem_range.mp hl')]
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  have hk'N := Finset.mem_range.mp hk'
  rw [integral_finsetSum _ fun l' hl' ↦
    hint_w hkN hlN hk'N (Finset.mem_range.mp hl')]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [integral_const_mul, integral_ext_pow_mul_conj_pow]; ring

private theorem setIntegral_ext_prefactor_G {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (p q : ℕ) (hp : p ≤ 1) (hq : q ≤ 1) (a : ℝ) :
    (∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖},
        z ^ p * (starRingEnd ℂ z) ^ (1 - p) * (w ^ q * (starRingEnd ℂ w) ^ (1 - q)) *
          ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
          skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z)
        ∂planarAreaMeasure ∂planarAreaMeasure) =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
      ∑ k' ∈ Finset.range N, ∑ l' ∈ Finset.range (k' + 1),
        ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) *
          skewCoeff N g (2 * k' + 1) * skewCoeff N g (2 * l') : ℝ) : ℂ) *
        (if 2 * k + 1 + p = 2 * l' + (1 - p) then
          (lowerTruncMoment N g (2 * k + 1 + p) a : ℂ) else 0) *
        (if 2 * l + q = 2 * k' + 1 + (1 - q) then
          (upperTruncMoment N g (2 * l + q) a : ℂ) else 0) := by
  have hint_z {k l k' l' : ℕ} (hk : k < N) (hl : l < k + 1) (hk' : k' < N) (hl' : l' < k' + 1) :
      IntegrableOn (fun z : ℂ ↦
          (((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) *
              skewCoeff N g (2 * k' + 1) * skewCoeff N g (2 * l') : ℝ) : ℂ) *
            (if 2 * l + q = 2 * k' + 1 + (1 - q) then
              (upperTruncMoment N g (2 * l + q) a : ℂ) else 0)) *
          (z ^ (2 * k + 1 + p) * (starRingEnd ℂ z) ^ (2 * l' + (1 - p)) *
            (boltzmannWeight N g z : ℂ)))
        {z : ℂ | ‖z‖ < a} planarAreaMeasure :=
    ((h.integrable_pow_mul_conj_pow (by omega)).mono_measure
      Measure.restrict_le_self).const_mul _
  simp_rw [inner_prefactor_G_eval h p q hq a]
  rw [integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun l hl ↦
    integrable_finsetSum _ fun k' hk' ↦ integrable_finsetSum _ fun l' hl' ↦
      hint_z (Finset.mem_range.mp hk) (Finset.mem_range.mp hl)
        (Finset.mem_range.mp hk') (Finset.mem_range.mp hl')]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN := Finset.mem_range.mp hk
  rw [integral_finsetSum _ fun l hl ↦ integrable_finsetSum _ fun k' hk' ↦
    integrable_finsetSum _ fun l' hl' ↦
      hint_z hkN (Finset.mem_range.mp hl) (Finset.mem_range.mp hk') (Finset.mem_range.mp hl')]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlN := Finset.mem_range.mp hl
  rw [integral_finsetSum _ fun k' hk' ↦ integrable_finsetSum _ fun l' hl' ↦
    hint_z hkN hlN (Finset.mem_range.mp hk') (Finset.mem_range.mp hl')]
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  have hk'N := Finset.mem_range.mp hk'
  rw [integral_finsetSum _ fun l' hl' ↦
    hint_z hkN hlN hk'N (Finset.mem_range.mp hl')]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [integral_const_mul, integral_disc_pow_mul_conj_pow]; ring

private theorem setIntegral_ext_prefactor_G_eq {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (p q : ℕ) (hp : p ≤ 1) (hq : q ≤ 1) (a : ℝ)
    (F : ℂ → ℂ → ℂ)
    (hF : ∀ z w : ℂ, F z w = z ^ p * (starRingEnd ℂ z) ^ (1 - p) *
      (w ^ q * (starRingEnd ℂ w) ^ (1 - q)) *
      ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
      skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z)) :
    4 * (∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖}, F z w
        ∂planarAreaMeasure ∂planarAreaMeasure) =
      4 * ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
      ∑ k' ∈ Finset.range N, ∑ l' ∈ Finset.range (k' + 1),
        ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) *
          skewCoeff N g (2 * k' + 1) * skewCoeff N g (2 * l') : ℝ) : ℂ) *
        (if 2 * k + 1 + p = 2 * l' + (1 - p) then
          (lowerTruncMoment N g (2 * k + 1 + p) a : ℂ) else 0) *
        (if 2 * l + q = 2 * k' + 1 + (1 - q) then
          (upperTruncMoment N g (2 * l + q) a : ℂ) else 0) := by
  have heq : (∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖}, F z w
        ∂planarAreaMeasure ∂planarAreaMeasure) =
      ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖},
        z ^ p * (starRingEnd ℂ z) ^ (1 - p) * (w ^ q * (starRingEnd ℂ w) ^ (1 - q)) *
          ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
          skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z)
        ∂planarAreaMeasure ∂planarAreaMeasure :=
    setIntegral_congr_fun (measurableSet_Iio.preimage continuous_norm.measurable) fun z _ ↦
      setIntegral_congr_fun (measurableSet_Ioi.preimage continuous_norm.measurable) fun w _ ↦
        hF z w
  rw [heq, setIntegral_ext_prefactor_G h p q hp hq a]

private theorem symplecticVarTerm_eq_zero_of {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (p q : ℕ) (hp : p ≤ 1) (hq : q ≤ 1) (a : ℝ)
    (F : ℂ → ℂ → ℂ)
    (hF : ∀ z w : ℂ, F z w = z ^ p * (starRingEnd ℂ z) ^ (1 - p) *
      (w ^ q * (starRingEnd ℂ w) ^ (1 - q)) *
      ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
      skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z))
    (himp : ∀ k l k' l' : ℕ, l ≤ k → l' ≤ k' →
      2 * k + 1 + p = 2 * l' + (1 - p) → 2 * l + q ≠ 2 * k' + 1 + (1 - q)) :
    4 * (∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖}, F z w
        ∂planarAreaMeasure ∂planarAreaMeasure) = 0 := by
  rw [setIntegral_ext_prefactor_G_eq h p q hp hq a F hF, mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l hl ↦
    Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun l' hl' ↦ ?_
  have hlk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hl'k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl')
  split_ifs with h1 h2
  · exact absurd h2 (himp k l k' l' hlk hl'k' h1)
  · simp
  · simp
  · simp

/-- Vanishing of the second pre-kernel variance integral $V_{N,\mathrm{II}}^{(4)}(a) = 0$
(`ABEv2.tex`, line 1123). -/
theorem symplecticVarTermII_eq_zero {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (a : ℝ) :
    symplecticVarTermII N g a = 0 := by
  rw [symplecticVarTermII_def]
  exact symplecticVarTerm_eq_zero_of h 1 0 le_rfl zero_le_one a _ (fun z w ↦ by simp)
    (fun _ _ _ _ _ _ _ _ ↦ by omega)

/-- Vanishing of the third pre-kernel variance integral $V_{N,\mathrm{III}}^{(4)}(a) = 0$
(`ABEv2.tex`, line 1130). -/
theorem symplecticVarTermIII_eq_zero {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (a : ℝ) :
    symplecticVarTermIII N g a = 0 := by
  rw [symplecticVarTermIII_def]
  exact symplecticVarTerm_eq_zero_of h 1 1 le_rfl le_rfl a _ (fun z w ↦ by simp)
    (fun _ _ _ _ _ _ _ _ ↦ by omega)

/-- Vanishing of the fourth pre-kernel variance integral $V_{N,\mathrm{IV}}^{(4)}(a) = 0$
(`ABEv2.tex`, line 1130). -/
theorem symplecticVarTermIV_eq_zero {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (a : ℝ) :
    symplecticVarTermIV N g a = 0 := by
  rw [symplecticVarTermIV_def]
  exact symplecticVarTerm_eq_zero_of h 0 0 zero_le_one zero_le_one a _ (fun z w ↦ by simp)
    (fun _ _ _ _ _ _ _ _ ↦ by omega)

/-- Diagonal evaluation of the first pre-kernel variance integral
$V_{N,\mathrm{I}}^{(4)}(a) = \sum_{j=0}^{N-1} \frac{h_{2j+1,1}(a) h_{2j+1,2}(a)}{h_{2j+1}^2}$
(`ABEv2.tex`, line 1152). -/
theorem symplecticVarTermI_eq_sum {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (a : ℝ) :
    symplecticVarTermI N g a =
      ((∑ j ∈ Finset.range N,
        lowerTruncMoment N g (2 * j + 1) a * upperTruncMoment N g (2 * j + 1) a /
          (planarMoment N g (2 * j + 1)) ^ 2 : ℝ) : ℂ) := by
  rw [symplecticVarTermI_def, setIntegral_ext_prefactor_G_eq h 0 1 zero_le_one le_rfl a _
    (fun z w ↦ by simp), Finset.mul_sum]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  have hk_sum :
      (∑ l ∈ Finset.range (k + 1), ∑ k' ∈ Finset.range N, ∑ l' ∈ Finset.range (k' + 1),
        ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) *
          skewCoeff N g (2 * k' + 1) * skewCoeff N g (2 * l') : ℝ) : ℂ) *
        (if 2 * k + 1 + 0 = 2 * l' + (1 - 0) then
          (lowerTruncMoment N g (2 * k + 1 + 0) a : ℂ) else 0) *
        (if 2 * l + 1 = 2 * k' + 1 + (1 - 1) then
          (upperTruncMoment N g (2 * l + 1) a : ℂ) else 0)) =
      (((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * k)) ^ 2 : ℝ) : ℂ) *
        ((lowerTruncMoment N g (2 * k + 1) a * upperTruncMoment N g (2 * k + 1) a : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single k]
        · simp only [Nat.sub_self, Nat.sub_zero, add_zero, ↓reduceIte]; push_cast; ring
        · intro l' _ hl'; simp [hl'.symm]
        · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
      · intro k' _ hk'
        exact Finset.sum_eq_zero fun l' _ ↦ by simp [hk'.symm]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hkN)).elim
    · intro l hl hlk
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun l' hl' ↦ ?_
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl')
      split_ifs <;> first | omega | simp
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  rw [hk_sum, mul_comm (skewCoeff N g (2 * k + 1)),
    skewCoeff_mul_succ (fun j hj ↦ h.planarMoment_pos (by omega))]
  have hne : (planarMoment N g (2 * k + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (h.planarMoment_ne_zero (by omega))
  push_cast; field_simp [hne]; ring

/-- Angular orthogonality vanishing of the odd/even cross pre-kernel exterior integral (`ABEv2.tex`,
lines 1075–1080). -/
theorem ext_odd_even_diff_zero {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (z : ℂ) (a : ℝ) :
    (∫ w in {w : ℂ | a < ‖w‖},
      (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
        ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
        ((skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ z) (starRingEnd ℂ w) -
          skewPreKernelG N g z (starRingEnd ℂ w) * skewPreKernelG N g (starRingEnd ℂ z) w) +
         (skewPreKernelG N g w z * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z) -
          skewPreKernelG N g (starRingEnd ℂ w) z * skewPreKernelG N g w (starRingEnd ℂ z)))
      ∂planarAreaMeasure) = 0 := by
  have hpos : ∀ j < 2 * N, 0 < planarMoment N g j := fun j hj ↦ h.planarMoment_pos hj
  have hint_zero (m₁ m₂ : ℕ) (hm : m₁ + m₂ + 2 ≤ 4 * N - 2) :
      IntegrableOn (fun w : ℂ ↦
          w ^ m₁ * (starRingEnd ℂ w) ^ (m₂ + 1) * (boltzmannWeight N g w : ℂ) -
            w ^ (m₁ + 1) * (starRingEnd ℂ w) ^ m₂ * (boltzmannWeight N g w : ℂ) -
            w ^ m₂ * (starRingEnd ℂ w) ^ (m₁ + 1) * (boltzmannWeight N g w : ℂ) +
            w ^ (m₂ + 1) * (starRingEnd ℂ w) ^ m₁ * (boltzmannWeight N g w : ℂ))
          {w : ℂ | a < ‖w‖} planarAreaMeasure ∧
        (m₁ % 2 = m₂ % 2 →
          ∫ w in {w : ℂ | a < ‖w‖},
            (w ^ m₁ * (starRingEnd ℂ w) ^ (m₂ + 1) * (boltzmannWeight N g w : ℂ) -
              w ^ (m₁ + 1) * (starRingEnd ℂ w) ^ m₂ * (boltzmannWeight N g w : ℂ) -
              w ^ m₂ * (starRingEnd ℂ w) ^ (m₁ + 1) * (boltzmannWeight N g w : ℂ) +
              w ^ (m₂ + 1) * (starRingEnd ℂ w) ^ m₁ * (boltzmannWeight N g w : ℂ))
            ∂planarAreaMeasure = 0) := by
    have i1 := ((h.integrable_pow_mul_conj_pow (by omega) : Integrable (fun w ↦
        w ^ m₁ * (starRingEnd ℂ w) ^ (m₂ + 1) * (boltzmannWeight N g w : ℂ))
        planarAreaMeasure)).mono_measure (Measure.restrict_le_self (s := {w : ℂ | a < ‖w‖}))
    have i2 := ((h.integrable_pow_mul_conj_pow (by omega) : Integrable (fun w ↦
        w ^ (m₁ + 1) * (starRingEnd ℂ w) ^ m₂ * (boltzmannWeight N g w : ℂ))
        planarAreaMeasure)).mono_measure (Measure.restrict_le_self (s := {w : ℂ | a < ‖w‖}))
    have i3 := ((h.integrable_pow_mul_conj_pow (by omega) : Integrable (fun w ↦
        w ^ m₂ * (starRingEnd ℂ w) ^ (m₁ + 1) * (boltzmannWeight N g w : ℂ))
        planarAreaMeasure)).mono_measure (Measure.restrict_le_self (s := {w : ℂ | a < ‖w‖}))
    have i4 := ((h.integrable_pow_mul_conj_pow (by omega) : Integrable (fun w ↦
        w ^ (m₂ + 1) * (starRingEnd ℂ w) ^ m₁ * (boltzmannWeight N g w : ℂ))
        planarAreaMeasure)).mono_measure (Measure.restrict_le_self (s := {w : ℂ | a < ‖w‖}))
    refine ⟨((i1.sub i2).sub i3).add i4, fun hpar ↦ ?_⟩
    have hsub1 := integral_sub i1 i2
    have hsub2 := integral_sub (i1.sub i2) i3
    have hadd := integral_add ((i1.sub i2).sub i3) i4
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub1 hsub2 hadd
    rw [hadd, hsub2, hsub1,
      integral_ext_pow_mul_conj_pow, integral_ext_pow_mul_conj_pow,
      integral_ext_pow_mul_conj_pow, integral_ext_pow_mul_conj_pow]
    simp [show m₁ ≠ m₂ + 1 by omega, show m₁ + 1 ≠ m₂ by omega,
      show m₂ ≠ m₁ + 1 by omega, show m₂ + 1 ≠ m₁ by omega]
  have hfun (w : ℂ) :
      (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
        ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
        ((skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ z) (starRingEnd ℂ w) -
          skewPreKernelG N g z (starRingEnd ℂ w) * skewPreKernelG N g (starRingEnd ℂ z) w) +
         (skewPreKernelG N g w z * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z) -
          skewPreKernelG N g (starRingEnd ℂ w) z * skewPreKernelG N g w (starRingEnd ℂ z))) =
      ((starRingEnd ℂ z - z) * (boltzmannWeight N g z : ℂ)) *
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
      ∑ k' ∈ Finset.range N, ∑ l' ∈ Finset.range (k' + 1),
        ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) *
          skewCoeff N g (2 * k' + 1) * skewCoeff N g (2 * l') : ℝ) : ℂ) *
        ((z ^ (2 * k + 1) * (starRingEnd ℂ z) ^ (2 * k' + 1)) *
          (w ^ (2 * l) * (starRingEnd ℂ w) ^ (2 * l' + 1) * (boltzmannWeight N g w : ℂ) -
           w ^ (2 * l + 1) * (starRingEnd ℂ w) ^ (2 * l') * (boltzmannWeight N g w : ℂ) -
           w ^ (2 * l') * (starRingEnd ℂ w) ^ (2 * l + 1) * (boltzmannWeight N g w : ℂ) +
           w ^ (2 * l' + 1) * (starRingEnd ℂ w) ^ (2 * l) * (boltzmannWeight N g w : ℂ)) +
         (z ^ (2 * l) * (starRingEnd ℂ z) ^ (2 * l')) *
          (if k = k' then 0 else
            (w ^ (2 * k + 1) * (starRingEnd ℂ w) ^ (2 * k' + 2) * (boltzmannWeight N g w : ℂ) -
             w ^ (2 * k + 2) * (starRingEnd ℂ w) ^ (2 * k' + 1) * (boltzmannWeight N g w : ℂ) -
             w ^ (2 * k' + 1) * (starRingEnd ℂ w) ^ (2 * k + 2) * (boltzmannWeight N g w : ℂ) +
             w ^ (2 * k' + 2) * (starRingEnd ℂ w) ^ (2 * k + 1) *
               (boltzmannWeight N g w : ℂ)))) := by
    rw [skewPreKernelG_eq_double_sum hpos z w,
      skewPreKernelG_eq_double_sum hpos (starRingEnd ℂ z) (starRingEnd ℂ w),
      skewPreKernelG_eq_double_sum hpos z (starRingEnd ℂ w),
      skewPreKernelG_eq_double_sum hpos (starRingEnd ℂ z) w,
      skewPreKernelG_eq_double_sum hpos w z,
      skewPreKernelG_eq_double_sum hpos (starRingEnd ℂ w) (starRingEnd ℂ z),
      skewPreKernelG_eq_double_sum hpos (starRingEnd ℂ w) z,
      skewPreKernelG_eq_double_sum hpos w (starRingEnd ℂ z)]
    have hf (S : ℂ) : (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
        ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) * S =
        ((starRingEnd ℂ z - z) * (boltzmannWeight N g z : ℂ)) *
        ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) * S) := by push_cast; ring
    rw [hf _]; congr 1
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    push_cast
    by_cases hkk' : k = k'
    · subst hkk'; simp [pow_succ]; ring
    · simp only [hkk', ↓reduceIte, pow_succ]; ring
  simp_rw [hfun]
  have hterm_int {k l k' l' : ℕ} (hk : k < N) (hl : l < k + 1) (hk' : k' < N) (hl' : l' < k' + 1) :
      IntegrableOn (fun w : ℂ ↦
          ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) *
            skewCoeff N g (2 * k' + 1) * skewCoeff N g (2 * l') : ℝ) : ℂ) *
          ((z ^ (2 * k + 1) * (starRingEnd ℂ z) ^ (2 * k' + 1)) *
            (w ^ (2 * l) * (starRingEnd ℂ w) ^ (2 * l' + 1) * (boltzmannWeight N g w : ℂ) -
             w ^ (2 * l + 1) * (starRingEnd ℂ w) ^ (2 * l') * (boltzmannWeight N g w : ℂ) -
             w ^ (2 * l') * (starRingEnd ℂ w) ^ (2 * l + 1) * (boltzmannWeight N g w : ℂ) +
             w ^ (2 * l' + 1) * (starRingEnd ℂ w) ^ (2 * l) * (boltzmannWeight N g w : ℂ)) +
           (z ^ (2 * l) * (starRingEnd ℂ z) ^ (2 * l')) *
            (if k = k' then 0 else
              (w ^ (2 * k + 1) * (starRingEnd ℂ w) ^ (2 * k' + 2) * (boltzmannWeight N g w : ℂ) -
               w ^ (2 * k + 2) * (starRingEnd ℂ w) ^ (2 * k' + 1) * (boltzmannWeight N g w : ℂ) -
               w ^ (2 * k' + 1) * (starRingEnd ℂ w) ^ (2 * k + 2) * (boltzmannWeight N g w : ℂ) +
               w ^ (2 * k' + 2) * (starRingEnd ℂ w) ^ (2 * k + 1) *
                 (boltzmannWeight N g w : ℂ)))))
        {w : ℂ | a < ‖w‖} planarAreaMeasure := by
    have ha := (hint_zero (2 * l) (2 * l') (by omega)).1.const_mul
      (z ^ (2 * k + 1) * (starRingEnd ℂ z) ^ (2 * k' + 1))
    by_cases hkk' : k = k'
    · subst hkk'
      simp only [↓reduceIte, mul_zero, add_zero]
      exact ha.const_mul _
    · have hb_raw := (hint_zero (2 * k + 1) (2 * k' + 1) (by omega)).1.const_mul
        (z ^ (2 * l) * (starRingEnd ℂ z) ^ (2 * l'))
      have hb : Integrable (fun w : ℂ ↦
          (z ^ (2 * l) * (starRingEnd ℂ z) ^ (2 * l')) *
            (w ^ (2 * k + 1) * (starRingEnd ℂ w) ^ (2 * k' + 2) *
              (boltzmannWeight N g w : ℂ) -
             w ^ (2 * k + 2) * (starRingEnd ℂ w) ^ (2 * k' + 1) *
              (boltzmannWeight N g w : ℂ) -
             w ^ (2 * k' + 1) * (starRingEnd ℂ w) ^ (2 * k + 2) *
              (boltzmannWeight N g w : ℂ) +
             w ^ (2 * k' + 2) * (starRingEnd ℂ w) ^ (2 * k + 1) *
              (boltzmannWeight N g w : ℂ)))
          (planarAreaMeasure.restrict {w : ℂ | a < ‖w‖}) := by
        simpa only [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
          show 2 * k' + 1 + 1 = 2 * k' + 2 by omega] using hb_raw
      simp only [hkk', ↓reduceIte]
      exact (ha.add hb).const_mul _
  rw [integral_const_mul, integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun l hl ↦
    integrable_finsetSum _ fun k' hk' ↦ integrable_finsetSum _ fun l' hl' ↦
      hterm_int (Finset.mem_range.mp hk) (Finset.mem_range.mp hl)
        (Finset.mem_range.mp hk') (Finset.mem_range.mp hl')]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k hk ↦ ?_)
  have hkN := Finset.mem_range.mp hk
  rw [integral_finsetSum _ fun l hl ↦ integrable_finsetSum _ fun k' hk' ↦
    integrable_finsetSum _ fun l' hl' ↦
      hterm_int hkN (Finset.mem_range.mp hl)
        (Finset.mem_range.mp hk') (Finset.mem_range.mp hl')]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hlN := Finset.mem_range.mp hl
  rw [integral_finsetSum _ fun k' hk' ↦ integrable_finsetSum _ fun l' hl' ↦
    hterm_int hkN hlN (Finset.mem_range.mp hk') (Finset.mem_range.mp hl')]
  refine Finset.sum_eq_zero fun k' hk' ↦ ?_
  have hk'N := Finset.mem_range.mp hk'
  rw [integral_finsetSum _ fun l' hl' ↦
    hterm_int hkN hlN hk'N (Finset.mem_range.mp hl')]
  refine Finset.sum_eq_zero fun l' hl' ↦ ?_
  have hl'N := Finset.mem_range.mp hl'
  rw [integral_const_mul]
  have ha := hint_zero (2 * l) (2 * l') (by omega)
  by_cases hkk' : k = k'
  · simp only [hkk', ↓reduceIte, mul_zero, add_zero, integral_const_mul, ha.2 (by omega),
      mul_zero]
  · simp only [hkk', ↓reduceIte]
    have hb := hint_zero (2 * k + 1) (2 * k' + 1) (by omega)
    have hb_raw := hb.1.const_mul (z ^ (2 * l) * (starRingEnd ℂ z) ^ (2 * l'))
    have hb_int : Integrable (fun w : ℂ ↦
        (z ^ (2 * l) * (starRingEnd ℂ z) ^ (2 * l')) *
          (w ^ (2 * k + 1) * (starRingEnd ℂ w) ^ (2 * k' + 2) *
            (boltzmannWeight N g w : ℂ) -
           w ^ (2 * k + 2) * (starRingEnd ℂ w) ^ (2 * k' + 1) *
            (boltzmannWeight N g w : ℂ) -
           w ^ (2 * k' + 1) * (starRingEnd ℂ w) ^ (2 * k + 2) *
            (boltzmannWeight N g w : ℂ) +
           w ^ (2 * k' + 2) * (starRingEnd ℂ w) ^ (2 * k + 1) *
            (boltzmannWeight N g w : ℂ)))
        (planarAreaMeasure.restrict {w : ℂ | a < ‖w‖}) := by
      simpa only [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
        show 2 * k' + 1 + 1 = 2 * k' + 2 by omega] using hb_raw
    have hadd := integral_add
      (ha.1.const_mul (z ^ (2 * k + 1) * (starRingEnd ℂ z) ^ (2 * k' + 1))) hb_int
    have hb_eq : (∫ w in {w : ℂ | a < ‖w‖},
        (w ^ (2 * k + 1) * (starRingEnd ℂ w) ^ (2 * k' + 2) *
          (boltzmannWeight N g w : ℂ) -
         w ^ (2 * k + 2) * (starRingEnd ℂ w) ^ (2 * k' + 1) *
          (boltzmannWeight N g w : ℂ) -
         w ^ (2 * k' + 1) * (starRingEnd ℂ w) ^ (2 * k + 2) *
          (boltzmannWeight N g w : ℂ) +
         w ^ (2 * k' + 2) * (starRingEnd ℂ w) ^ (2 * k + 1) *
          (boltzmannWeight N g w : ℂ)) ∂planarAreaMeasure) = 0 := by
      simpa only [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
        show 2 * k' + 1 + 1 = 2 * k' + 2 by omega] using hb.2 (by omega)
    rw [hadd, integral_const_mul, integral_const_mul, ha.2 (by omega), hb_eq,
      mul_zero, mul_zero, add_zero, mul_zero]

end Papers.arxiv_2206_08815
