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

public import Papers.arxiv_2206_08815.FiniteN.PfaffianTerms

/-!
# Finite-$N$ Disc-Count Mean and Number Variance (Proposition 1.1)

This module formalizes under standard Lean axioms the four-term pre-kernel decomposition of
$V_N^{(4)}(a)$ and Proposition 1.1 on closed finite-$N$ truncated-moment
sums for the mean disc count $E_N^{(\beta)}(a)$ and number variance $V_N^{(\beta)}(a)$ ($\beta =
2, 4$), building on `FiniteN.Integrals`, `FiniteN.VarianceIntegrals`, and `FiniteN.PfaffianTerms`.

## Main declarations

- `Papers.arxiv_2206_08815.symplecticNumberVariance_eq_four_terms`
- `Papers.arxiv_2206_08815.complexExpectedCount_eq_sum`,
  `Papers.arxiv_2206_08815.symplecticExpectedCount_eq_sum`
- `Papers.arxiv_2206_08815.complexNumberVariance_eq_sum`,
  `Papers.arxiv_2206_08815.symplecticNumberVariance_eq_sum`

## Source correspondence

- `ABEv2.tex`, Section 1.2 (`\label{Prop_VN rep}`,
  `\eqref{EN 2 4 rep}`, `\eqref{VN 2 4 rep}`, lines 401–413) and Section 2.2 (`\eqref{EN}`,
  `\eqref{VN R12}`, `\eqref{VN Pfa}`, lines 967–1157).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped Real ENNReal ComplexConjugate

namespace Papers.arxiv_2206_08815

/-- Four-term pre-kernel decomposition of $V_N^{(4)}(a)$ (`ABEv2.tex`, line 1099):
$V_N^{(4)}(a) = V_{N,\mathrm{I}}^{(4)}(a) + V_{N,\mathrm{II}}^{(4)}(a) -
V_{N,\mathrm{III}}^{(4)}(a) - V_{N,\mathrm{IV}}^{(4)}(a)$ under `HasFiniteMoments N (2 * N) g`. -/
theorem symplecticNumberVariance_eq_four_terms {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (hN : 1 ≤ N) (a : ℝ) :
    (symplecticNumberVariance N g a : ℂ) =
      symplecticVarTermI N g a + symplecticVarTermII N g a -
        symplecticVarTermIII N g a - symplecticVarTermIV N g a := by
  have hpos : ∀ j < 2 * N, 0 < planarMoment N g j := fun j hj ↦ h.planarMoment_pos hj
  rw [symplecticNumberVariance_eq_pfaffian_diff h hN a]
  let Q (z w : ℂ) : ℂ :=
    (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
      ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
      skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z)
  let D (z w : ℂ) : ℂ :=
    (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
      ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
      ((skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ z) (starRingEnd ℂ w) -
        skewPreKernelG N g z (starRingEnd ℂ w) * skewPreKernelG N g (starRingEnd ℂ z) w) +
       (skewPreKernelG N g w z * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z) -
        skewPreKernelG N g (starRingEnd ℂ w) z * skewPreKernelG N g w (starRingEnd ℂ z)))
  let P3 (z w : ℂ) : ℂ := -Q z (starRingEnd ℂ w) - Q z w
  let P4 (z w : ℂ) : ℂ := -Q (starRingEnd ℂ z) (starRingEnd ℂ w) - Q (starRingEnd ℂ z) w
  have hQ_int (z : ℂ) : IntegrableOn (Q z) {w : ℂ | a < ‖w‖} planarAreaMeasure := by
    have hfun : Q z = fun w ↦
        ((starRingEnd ℂ z - z) * (boltzmannWeight N g z : ℂ)) *
        ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
        ∑ k' ∈ Finset.range N, ∑ l' ∈ Finset.range (k' + 1),
          ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) *
            skewCoeff N g (2 * k' + 1) * skewCoeff N g (2 * l') : ℝ) : ℂ) *
          (z ^ (2 * k + 1) * (starRingEnd ℂ z) ^ (2 * l')) *
          ((w ^ (2 * l) * (starRingEnd ℂ w) ^ (2 * k' + 2) * (boltzmannWeight N g w : ℂ)) -
           (w ^ (2 * l + 1) * (starRingEnd ℂ w) ^ (2 * k' + 1) * (boltzmannWeight N g w : ℂ))) := by
      ext w
      dsimp only [Q]
      rw [mul_assoc _ (skewPreKernelG _ _ _ _) _, skewPreKernelG_eq_double_sum hpos z w,
        skewPreKernelG_eq_double_sum hpos (starRingEnd ℂ w) (starRingEnd ℂ z)]
      have hf (S : ℂ) : (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
          ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) * S =
          ((starRingEnd ℂ z - z) * (boltzmannWeight N g z : ℂ)) *
          ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) * S) := by push_cast; ring
      rw [hf _]; congr 1
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l' _ ↦ by
        push_cast; rw [pow_succ w (2 * l), pow_succ (starRingEnd ℂ w) (2 * k' + 1)]; ring
    rw [hfun]
    refine Integrable.const_mul (integrable_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun l hl ↦
      integrable_finsetSum _ fun k' hk' ↦ integrable_finsetSum _ fun l' hl' ↦ ?_) _
    have := Finset.mem_range.mp hk; have := Finset.mem_range.mp hl
    have := Finset.mem_range.mp hk'; have := Finset.mem_range.mp hl'
    refine (((h.integrable_pow_mul_conj_pow ?_).sub
      (h.integrable_pow_mul_conj_pow ?_)).const_mul _).mono_measure
      Measure.restrict_le_self <;> omega
  have hQ_neg_int (u : ℂ) :
      IntegrableOn (fun w ↦ -Q u (starRingEnd ℂ w) - Q u w)
        {w : ℂ | a < ‖w‖} planarAreaMeasure :=
    ((integrableOn_comp_conj_set (fun _ ↦ by simp) (hQ_int u)).neg).sub (hQ_int u)
  have hD_int (z : ℂ) : IntegrableOn (D z) {w : ℂ | a < ‖w‖} planarAreaMeasure := by
    have hsplit : D z = fun w ↦
        (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
          ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
          ((‖skewPreKernel N g z w‖ ^ 2 : ℂ) -
            (‖skewPreKernel N g z (starRingEnd ℂ w)‖ ^ 2 : ℂ)) - P3 z w - P4 z w := by
      ext w
      dsimp only [D, P3, P4, Q]
      rw [← Complex.mul_conj', ← Complex.mul_conj', conj_skewPreKernel, conj_skewPreKernel,
        starRingEnd_self_apply, skewPreKernel_def, skewPreKernel_def, skewPreKernel_def,
        skewPreKernel_def]
      simp [boltzmannWeight_conj]; ring
    have hfull_int : IntegrableOn (fun w : ℂ ↦
        (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
          ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
          ((‖skewPreKernel N g z w‖ ^ 2 : ℂ) -
            (‖skewPreKernel N g z (starRingEnd ℂ w)‖ ^ 2 : ℂ)))
        {w : ℂ | a < ‖w‖} planarAreaMeasure := by
      have heq (w : ℂ) :
          (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
            ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
            ((‖skewPreKernel N g z w‖ ^ 2 : ℂ) -
              (‖skewPreKernel N g z (starRingEnd ℂ w)‖ ^ 2 : ℂ)) =
          ((symplecticCorrFun N 1 g ![z] * symplecticCorrFun N 1 g ![w] -
            symplecticCorrFun N 2 g ![z, w] : ℝ) : ℂ) :=
        (symplecticCorrFun_one_mul_sub_two h hN z w).symm
      simp_rw [heq]
      exact (((integrable_symplecticCorrFun_one h hN).const_mul _).sub
        (integrable_symplecticCorrFun_two h z)).ofReal.mono_measure Measure.restrict_le_self
    rw [hsplit]
    exact (hfull_int.sub (hQ_neg_int z)).sub (hQ_neg_int (starRingEnd ℂ z))
  have hQ_eval_neg (u : ℂ) :
      ∫ w in {w : ℂ | a < ‖w‖}, (-Q u (starRingEnd ℂ w) - Q u w) ∂planarAreaMeasure =
        -2 * ∫ w in {w : ℂ | a < ‖w‖}, Q u w ∂planarAreaMeasure := by
    have hconj := (integrableOn_comp_conj_set (fun _ ↦ by simp) (hQ_int u)).neg
    rw [integral_sub (f := fun w ↦ -Q u (starRingEnd ℂ w)) (g := Q u) hconj (hQ_int u),
      integral_neg, integral_ext_conj_planarAreaMeasure a (Q u)]
    ring
  have hinner_all (z : ℂ) :
      (∫ w in {w : ℂ | a < ‖w‖},
        (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
          ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
          ((‖skewPreKernel N g z w‖ ^ 2 : ℂ) -
            (‖skewPreKernel N g z (starRingEnd ℂ w)‖ ^ 2 : ℂ))
        ∂planarAreaMeasure) =
      -2 * ((∫ w in {w : ℂ | a < ‖w‖}, Q z w ∂planarAreaMeasure) +
            ∫ w in {w : ℂ | a < ‖w‖}, Q (starRingEnd ℂ z) w ∂planarAreaMeasure) := by
    have hsplit_all :
        (fun w : ℂ ↦ (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
          ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
          ((‖skewPreKernel N g z w‖ ^ 2 : ℂ) -
            (‖skewPreKernel N g z (starRingEnd ℂ w)‖ ^ 2 : ℂ))) =
        fun w ↦ D z w + P3 z w + P4 z w := by
      ext w
      dsimp only [D, P3, P4, Q]
      rw [← Complex.mul_conj', ← Complex.mul_conj', conj_skewPreKernel, conj_skewPreKernel,
        starRingEnd_self_apply, skewPreKernel_def, skewPreKernel_def, skewPreKernel_def,
        skewPreKernel_def]
      simp [boltzmannWeight_conj]; ring
    rw [hsplit_all,
      integral_add (f := fun w ↦ D z w + P3 z w) (g := P4 z)
        ((hD_int z).add (hQ_neg_int z)) (hQ_neg_int (starRingEnd ℂ z)),
      integral_add (f := D z) (g := P3 z) (hD_int z) (hQ_neg_int z),
      ext_odd_even_diff_zero h z a, zero_add,
      show ∫ w in {w : ℂ | a < ‖w‖}, P3 z w ∂planarAreaMeasure = _ from hQ_eval_neg z,
      show ∫ w in {w : ℂ | a < ‖w‖}, P4 z w ∂planarAreaMeasure = _ from
        hQ_eval_neg (starRingEnd ℂ z)]
    ring
  simp_rw [hinner_all]
  have hQ_z_int : IntegrableOn (fun z : ℂ ↦ ∫ w in {w : ℂ | a < ‖w‖}, Q z w ∂planarAreaMeasure)
      {z : ℂ | ‖z‖ < a} planarAreaMeasure := by
    have hQ_eval (z : ℂ) : (∫ w in {w : ℂ | a < ‖w‖}, Q z w ∂planarAreaMeasure) =
        ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
        ∑ k' ∈ Finset.range N, ∑ l' ∈ Finset.range (k' + 1),
          ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) *
            skewCoeff N g (2 * k' + 1) * skewCoeff N g (2 * l') : ℝ) : ℂ) *
          ((∫ w in {w : ℂ | a < ‖w‖},
              ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
                (w ^ (2 * l) * (starRingEnd ℂ w) ^ (2 * k' + 1))) ∂planarAreaMeasure) *
            ((z ^ (2 * k + 1) * (starRingEnd ℂ z) ^ (2 * l' + 1) *
                (boltzmannWeight N g z : ℂ)) -
              (z ^ (2 * k + 2) * (starRingEnd ℂ z) ^ (2 * l') *
                (boltzmannWeight N g z : ℂ)))) := by
      have hfun (w : ℂ) : Q z w =
          ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
          ∑ k' ∈ Finset.range N, ∑ l' ∈ Finset.range (k' + 1),
            ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) *
              skewCoeff N g (2 * k' + 1) * skewCoeff N g (2 * l') : ℝ) : ℂ) *
            ((z ^ (2 * k + 1) * (starRingEnd ℂ z) ^ (2 * l' + 1) *
                (boltzmannWeight N g z : ℂ)) -
              (z ^ (2 * k + 2) * (starRingEnd ℂ z) ^ (2 * l') *
                (boltzmannWeight N g z : ℂ))) *
            ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
              (w ^ (2 * l) * (starRingEnd ℂ w) ^ (2 * k' + 1))) := by
        dsimp only [Q]
        rw [mul_assoc _ (skewPreKernelG _ _ _ _) _, skewPreKernelG_eq_double_sum hpos z w,
          skewPreKernelG_eq_double_sum hpos (starRingEnd ℂ w) (starRingEnd ℂ z),
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l' _ ↦ by
          push_cast; rw [pow_succ (starRingEnd ℂ z) (2 * l'), pow_succ z (2 * k + 1)]; ring
      have hint_w {k l k' l' : ℕ} (hk : k < N) (hl : l < k + 1) (hk' : k' < N)
          (hl' : l' < k' + 1) :
          IntegrableOn (fun w : ℂ ↦
              ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) *
                skewCoeff N g (2 * k' + 1) * skewCoeff N g (2 * l') : ℝ) : ℂ) *
              ((z ^ (2 * k + 1) * (starRingEnd ℂ z) ^ (2 * l' + 1) *
                  (boltzmannWeight N g z : ℂ)) -
                (z ^ (2 * k + 2) * (starRingEnd ℂ z) ^ (2 * l') *
                  (boltzmannWeight N g z : ℂ))) *
              ((starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
                (w ^ (2 * l) * (starRingEnd ℂ w) ^ (2 * k' + 1))))
            {w : ℂ | a < ‖w‖} planarAreaMeasure := by
        have heq (w : ℂ) : (starRingEnd ℂ w - w) * (boltzmannWeight N g w : ℂ) *
            (w ^ (2 * l) * (starRingEnd ℂ w) ^ (2 * k' + 1)) =
            (w ^ (2 * l) * (starRingEnd ℂ w) ^ (2 * k' + 2) * (boltzmannWeight N g w : ℂ)) -
              (w ^ (2 * l + 1) * (starRingEnd ℂ w) ^ (2 * k' + 1) *
                (boltzmannWeight N g w : ℂ)) := by simp only [pow_succ]; ring
        simp_rw [heq]
        exact (((h.integrable_pow_mul_conj_pow (by omega)).sub
          (h.integrable_pow_mul_conj_pow (by omega))).mono_measure
          Measure.restrict_le_self).const_mul _
      simp_rw [hfun]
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
      rw [integral_const_mul]; ring
    simp_rw [hQ_eval]
    refine integrable_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun l hl ↦
      integrable_finsetSum _ fun k' hk' ↦ integrable_finsetSum _ fun l' hl' ↦ ?_
    have := Finset.mem_range.mp hk; have := Finset.mem_range.mp hl
    have := Finset.mem_range.mp hk'; have := Finset.mem_range.mp hl'
    exact ((((h.integrable_pow_mul_conj_pow (by omega)).sub
      (h.integrable_pow_mul_conj_pow (by omega))).const_mul _).const_mul _).mono_measure
      Measure.restrict_le_self
  have hQ_conj_z_int : IntegrableOn (fun z : ℂ ↦ ∫ w in {w : ℂ | a < ‖w‖},
      Q (starRingEnd ℂ z) w ∂planarAreaMeasure) {z : ℂ | ‖z‖ < a} planarAreaMeasure :=
    integrableOn_comp_conj_set (fun _ ↦ by simp) hQ_z_int
  rw [integral_const_mul, integral_add hQ_z_int hQ_conj_z_int,
    integral_disc_conj_planarAreaMeasure a
      (fun z ↦ ∫ w in {w : ℂ | a < ‖w‖}, Q z w ∂planarAreaMeasure)]
  have h4Q : -2 * ((∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖}, Q z w
        ∂planarAreaMeasure ∂planarAreaMeasure) +
      ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖}, Q z w
        ∂planarAreaMeasure ∂planarAreaMeasure) =
      4 * ∫ z in {z : ℂ | ‖z‖ < a}, ∫ w in {w : ℂ | a < ‖w‖}, -Q z w
        ∂planarAreaMeasure ∂planarAreaMeasure := by
    simp only [integral_neg]; ring
  rw [h4Q]
  let T (p q : ℕ) (z w : ℂ) : ℂ :=
    z ^ p * (starRingEnd ℂ z) ^ (1 - p) * (w ^ q * (starRingEnd ℂ w) ^ (1 - q)) *
      ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
      skewPreKernelG N g z w * skewPreKernelG N g (starRingEnd ℂ w) (starRingEnd ℂ z)
  have hT_w (p q : ℕ) (hp : p ≤ 1) (hq : q ≤ 1) (z : ℂ) :
      IntegrableOn (T p q z) {w : ℂ | a < ‖w‖} planarAreaMeasure := by
    dsimp only [T]; simp_rw [prefactor_G_expand hpos p q z]
    refine integrable_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun l hl ↦
      integrable_finsetSum _ fun k' hk' ↦ integrable_finsetSum _ fun l' hl' ↦ ?_
    have := Finset.mem_range.mp hk; have := Finset.mem_range.mp hl
    have := Finset.mem_range.mp hk'; have := Finset.mem_range.mp hl'
    exact ((h.integrable_pow_mul_conj_pow (by omega)).mono_measure
      Measure.restrict_le_self).const_mul _
  have hT_z (p q : ℕ) (hp : p ≤ 1) (hq : q ≤ 1) :
      IntegrableOn (fun z : ℂ ↦ ∫ w in {w : ℂ | a < ‖w‖}, T p q z w ∂planarAreaMeasure)
        {z : ℂ | ‖z‖ < a} planarAreaMeasure := by
    dsimp only [T]; simp_rw [inner_prefactor_G_eval h p q hq a]
    refine integrable_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun l hl ↦
      integrable_finsetSum _ fun k' hk' ↦ integrable_finsetSum _ fun l' hl' ↦ ?_
    have := Finset.mem_range.mp hk; have := Finset.mem_range.mp hl
    have := Finset.mem_range.mp hk'; have := Finset.mem_range.mp hl'
    exact ((h.integrable_pow_mul_conj_pow (by omega)).mono_measure
      Measure.restrict_le_self).const_mul _
  have hinner_split (z : ℂ) :
      (∫ w in {w : ℂ | a < ‖w‖}, -Q z w ∂planarAreaMeasure) =
        (∫ w in {w : ℂ | a < ‖w‖}, T 0 1 z w ∂planarAreaMeasure) +
        (∫ w in {w : ℂ | a < ‖w‖}, T 1 0 z w ∂planarAreaMeasure) -
        (∫ w in {w : ℂ | a < ‖w‖}, T 1 1 z w ∂planarAreaMeasure) -
        (∫ w in {w : ℂ | a < ‖w‖}, T 0 0 z w ∂planarAreaMeasure) := by
    have hfun : (fun w ↦ -Q z w) = fun w ↦ T 0 1 z w + T 1 0 z w - T 1 1 z w - T 0 0 z w := by
      ext w; dsimp only [Q, T]; simp only [pow_zero, pow_one, Nat.sub_self, Nat.sub_zero]; ring
    rw [hfun,
      integral_sub (f := fun w ↦ T 0 1 z w + T 1 0 z w - T 1 1 z w) (g := T 0 0 z)
        (((hT_w 0 1 zero_le_one le_rfl z).add (hT_w 1 0 le_rfl zero_le_one z)).sub
          (hT_w 1 1 le_rfl le_rfl z))
        (hT_w 0 0 zero_le_one zero_le_one z),
      integral_sub (f := fun w ↦ T 0 1 z w + T 1 0 z w) (g := T 1 1 z)
        ((hT_w 0 1 zero_le_one le_rfl z).add (hT_w 1 0 le_rfl zero_le_one z))
        (hT_w 1 1 le_rfl le_rfl z),
      integral_add (f := T 0 1 z) (g := T 1 0 z)
        (hT_w 0 1 zero_le_one le_rfl z) (hT_w 1 0 le_rfl zero_le_one z)]
  simp_rw [hinner_split]
  have hsub1 := integral_sub
    (f := fun z ↦ (∫ w in {w : ℂ | a < ‖w‖}, T 0 1 z w ∂planarAreaMeasure) +
      (∫ w in {w : ℂ | a < ‖w‖}, T 1 0 z w ∂planarAreaMeasure) -
      (∫ w in {w : ℂ | a < ‖w‖}, T 1 1 z w ∂planarAreaMeasure))
    (g := fun z ↦ ∫ w in {w : ℂ | a < ‖w‖}, T 0 0 z w ∂planarAreaMeasure)
    (((hT_z 0 1 zero_le_one le_rfl).add (hT_z 1 0 le_rfl zero_le_one)).sub
      (hT_z 1 1 le_rfl le_rfl))
    (hT_z 0 0 zero_le_one zero_le_one)
  have hsub2 := integral_sub
    (f := fun z ↦ (∫ w in {w : ℂ | a < ‖w‖}, T 0 1 z w ∂planarAreaMeasure) +
      (∫ w in {w : ℂ | a < ‖w‖}, T 1 0 z w ∂planarAreaMeasure))
    (g := fun z ↦ ∫ w in {w : ℂ | a < ‖w‖}, T 1 1 z w ∂planarAreaMeasure)
    ((hT_z 0 1 zero_le_one le_rfl).add (hT_z 1 0 le_rfl zero_le_one))
    (hT_z 1 1 le_rfl le_rfl)
  have hadd := integral_add (hT_z 0 1 zero_le_one le_rfl) (hT_z 1 0 le_rfl zero_le_one)
  rw [hsub1, hsub2, hadd, symplecticVarTermI_def, symplecticVarTermII_def,
    symplecticVarTermIII_def, symplecticVarTermIV_def]
  simp only [T, pow_zero, pow_one, Nat.sub_self, Nat.sub_zero, one_mul, mul_one]
  ring

/-! ### Proposition 1.1: Closed finite-$N$ truncated-moment formulas -/

/-- Closed finite-$N$ formula for the complex ($\beta = 2$) mean disc count (`\eqref{EN 2 4 rep}`):
$E_N^{(2)}(a) = \sum_{j=0}^{N-1} \frac{h_{j,1}(a)}{h_j}$ for all $N \in \mathbb{N}$ and
$a \in \mathbb{R}$. -/
theorem complexExpectedCount_eq_sum {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g)
    (a : ℝ) :
    complexExpectedCount N g a =
      ∑ j ∈ Finset.range N, lowerTruncMoment N g j a / planarMoment N g j := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [complexExpectedCount_def]
  · rw [complexExpectedCount_eq_integral_corrFun h hN a]
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    have hc_eq (z : ℂ) : (complexCorrFun N 1 g ![z] : ℂ) =
        ∑ j ∈ Finset.range N, (1 / (planarMoment N g j : ℂ)) *
          (z ^ j * (starRingEnd ℂ z) ^ j * (boltzmannWeight N g z : ℂ)) := by
      rw [complexCorrFun_one h hN z]
      push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_mul, ← Complex.mul_conj']; ring
    simp_rw [hc_eq]
    rw [integral_finsetSum _ fun j hj ↦ ?_]
    · push_cast
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := Finset.mem_range.mp hj
      rw [integral_const_mul, integral_disc_pow_mul_conj_pow,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      ring
    · have := Finset.mem_range.mp hj
      exact ((h.integrable_pow_mul_conj_pow (by omega)).const_mul _).mono_measure
        Measure.restrict_le_self

/-- Closed finite-$N$ formula for the symplectic ($\beta = 4$) mean disc count
(`\eqref{EN 2 4 rep}`): $E_N^{(4)}(a) = \sum_{j=0}^{N-1} \frac{h_{2j+1,1}(a)}{h_{2j+1}}$
for all $N \in \mathbb{N}$ and $a \in \mathbb{R}$. -/
theorem symplecticExpectedCount_eq_sum {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (a : ℝ) :
    symplecticExpectedCount N g a =
      ∑ j ∈ Finset.range N,
        lowerTruncMoment N g (2 * j + 1) a / planarMoment N g (2 * j + 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [symplecticExpectedCount_def]
  · rw [symplecticExpectedCount_eq_integral_corrFun h hN a]
    have hpos : ∀ j < 2 * N, 0 < planarMoment N g j := fun j hj ↦ h.planarMoment_pos hj
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    have hc_eq (z : ℂ) : (symplecticCorrFun N 1 g ![z] : ℂ) =
        ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
          ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) : ℝ) : ℂ) *
            ((z ^ (2 * k + 1) * (starRingEnd ℂ z) ^ (2 * l + 1) *
                (boltzmannWeight N g z : ℂ)) -
              (z ^ (2 * k + 2) * (starRingEnd ℂ z) ^ (2 * l) *
                (boltzmannWeight N g z : ℂ)) -
              (z ^ (2 * l) * (starRingEnd ℂ z) ^ (2 * k + 2) *
                (boltzmannWeight N g z : ℂ)) +
              (z ^ (2 * l + 1) * (starRingEnd ℂ z) ^ (2 * k + 1) *
                (boltzmannWeight N g z : ℂ))) := by
      rw [symplecticCorrFun_one h hN z, skewPreKernel_def,
        skewPreKernelG_eq_double_sum hpos z (starRingEnd ℂ z),
        skewPreKernelG_eq_double_sum hpos (starRingEnd ℂ z) z,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by simp only [pow_succ]; ring
    have hint_term (k l : ℕ) (hk : k < N) (hl : l < k + 1) :
        IntegrableOn (fun z : ℂ ↦
          ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) : ℝ) : ℂ) *
            ((z ^ (2 * k + 1) * (starRingEnd ℂ z) ^ (2 * l + 1) *
                (boltzmannWeight N g z : ℂ)) -
              (z ^ (2 * k + 2) * (starRingEnd ℂ z) ^ (2 * l) *
                (boltzmannWeight N g z : ℂ)) -
              (z ^ (2 * l) * (starRingEnd ℂ z) ^ (2 * k + 2) *
                (boltzmannWeight N g z : ℂ)) +
              (z ^ (2 * l + 1) * (starRingEnd ℂ z) ^ (2 * k + 1) *
                (boltzmannWeight N g z : ℂ))))
          {z : ℂ | ‖z‖ < a} planarAreaMeasure :=
      (((((h.integrable_pow_mul_conj_pow (by omega)).sub
        (h.integrable_pow_mul_conj_pow (by omega))).sub
        (h.integrable_pow_mul_conj_pow (by omega))).add
        (h.integrable_pow_mul_conj_pow (by omega))).const_mul _).mono_measure
        Measure.restrict_le_self
    simp_rw [hc_eq]
    rw [integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun l hl ↦
      hint_term k l (Finset.mem_range.mp hk) (Finset.mem_range.mp hl), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    rw [integral_finsetSum _ fun l hl ↦ hint_term k l hkN (Finset.mem_range.mp hl)]
    have hdiag :
        (∑ l ∈ Finset.range (k + 1),
          ∫ z in {z : ℂ | ‖z‖ < a},
            ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) : ℝ) : ℂ) *
              ((z ^ (2 * k + 1) * (starRingEnd ℂ z) ^ (2 * l + 1) *
                  (boltzmannWeight N g z : ℂ)) -
                (z ^ (2 * k + 2) * (starRingEnd ℂ z) ^ (2 * l) *
                  (boltzmannWeight N g z : ℂ)) -
                (z ^ (2 * l) * (starRingEnd ℂ z) ^ (2 * k + 2) *
                  (boltzmannWeight N g z : ℂ)) +
                (z ^ (2 * l + 1) * (starRingEnd ℂ z) ^ (2 * k + 1) *
                  (boltzmannWeight N g z : ℂ))) ∂planarAreaMeasure) =
          ((2 * (skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * k)) : ℝ) : ℂ) *
            (lowerTruncMoment N g (2 * k + 1) a : ℂ) := by
      have heval_l : ∀ l ∈ Finset.range (k + 1),
          (∫ z in {z : ℂ | ‖z‖ < a},
            ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) : ℝ) : ℂ) *
              ((z ^ (2 * k + 1) * (starRingEnd ℂ z) ^ (2 * l + 1) *
                  (boltzmannWeight N g z : ℂ)) -
                (z ^ (2 * k + 2) * (starRingEnd ℂ z) ^ (2 * l) *
                  (boltzmannWeight N g z : ℂ)) -
                (z ^ (2 * l) * (starRingEnd ℂ z) ^ (2 * k + 2) *
                  (boltzmannWeight N g z : ℂ)) +
                (z ^ (2 * l + 1) * (starRingEnd ℂ z) ^ (2 * k + 1) *
                  (boltzmannWeight N g z : ℂ))) ∂planarAreaMeasure) =
          if l = k then
            ((2 * (skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * k)) : ℝ) : ℂ) *
              (lowerTruncMoment N g (2 * k + 1) a : ℂ)
          else 0 := by
        intro l hl
        have hlk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [integral_const_mul]
        have i1 := ((h.integrable_pow_mul_conj_pow (by omega) : Integrable (fun z ↦
            z ^ (2 * k + 1) * (starRingEnd ℂ z) ^ (2 * l + 1) * (boltzmannWeight N g z : ℂ))
            planarAreaMeasure)).mono_measure (Measure.restrict_le_self (s := {z : ℂ | ‖z‖ < a}))
        have i2 := ((h.integrable_pow_mul_conj_pow (by omega) : Integrable (fun z ↦
            z ^ (2 * k + 2) * (starRingEnd ℂ z) ^ (2 * l) * (boltzmannWeight N g z : ℂ))
            planarAreaMeasure)).mono_measure (Measure.restrict_le_self (s := {z : ℂ | ‖z‖ < a}))
        have i3 := ((h.integrable_pow_mul_conj_pow (by omega) : Integrable (fun z ↦
            z ^ (2 * l) * (starRingEnd ℂ z) ^ (2 * k + 2) * (boltzmannWeight N g z : ℂ))
            planarAreaMeasure)).mono_measure (Measure.restrict_le_self (s := {z : ℂ | ‖z‖ < a}))
        have i4 := ((h.integrable_pow_mul_conj_pow (by omega) : Integrable (fun z ↦
            z ^ (2 * l + 1) * (starRingEnd ℂ z) ^ (2 * k + 1) * (boltzmannWeight N g z : ℂ))
            planarAreaMeasure)).mono_measure (Measure.restrict_le_self (s := {z : ℂ | ‖z‖ < a}))
        have hsub1 := integral_sub i1 i2
        have hsub2 := integral_sub (i1.sub i2) i3
        have hadd := integral_add ((i1.sub i2).sub i3) i4
        dsimp only [Pi.sub_apply, Pi.add_apply] at hsub1 hsub2 hadd
        rw [hadd, hsub2, hsub1, integral_disc_pow_mul_conj_pow, integral_disc_pow_mul_conj_pow,
          integral_disc_pow_mul_conj_pow, integral_disc_pow_mul_conj_pow]
        rcases eq_or_ne l k with rfl | hlk_eq
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_right_iff.mpr fun h ↦ by omega,
            ite_eq_right_iff.mpr fun h ↦ by omega]
          push_cast; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlk_eq,
            ite_eq_right_iff.mpr fun h ↦ by omega,
            ite_eq_right_iff.mpr fun h ↦ by omega,
            ite_eq_right_iff.mpr fun h ↦ by omega,
            ite_eq_right_iff.mpr fun h ↦ by omega]
          ring
      rw [Finset.sum_congr rfl heval_l, Finset.sum_ite_eq']
      simp
    rw [hdiag, mul_comm (skewCoeff N g (2 * k + 1)),
      skewCoeff_mul_succ (fun j hj ↦ h.planarMoment_pos (by omega))]
    have hne : (planarMoment N g (2 * k + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (h.planarMoment_ne_zero (by omega))
    push_cast; field_simp [hne]

/-- Closed finite-$N$ formula for the complex ($\beta = 2$) number variance (`\eqref{VN 2 4 rep}`):
$V_N^{(2)}(a) = \sum_{j=0}^{N-1} \frac{h_{j,1}(a)\, h_{j,2}(a)}{h_j^2}$ for all
$N \in \mathbb{N}$ and $a \in \mathbb{R}$. -/
theorem complexNumberVariance_eq_sum {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g)
    (a : ℝ) :
    complexNumberVariance N g a =
      ∑ j ∈ Finset.range N,
        lowerTruncMoment N g j a * upperTruncMoment N g j a / (planarMoment N g j) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : discCount 0 a = 0 := by ext z; simp
    simp [complexNumberVariance_def, h0]
  · rw [complexNumberVariance_eq_integral_ext h hN a]
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    have hc_eq (z : ℂ) :
        ((∫ w in {w : ℂ | a < ‖w‖},
            (complexCorrFun N 1 g ![z] * complexCorrFun N 1 g ![w] -
              complexCorrFun N 2 g ![z, w]) ∂planarAreaMeasure : ℝ) : ℂ) =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((1 / ((planarMoment N g j : ℂ) * (planarMoment N g k : ℂ))) *
            (∫ w in {w : ℂ | a < ‖w‖},
              w ^ k * (starRingEnd ℂ w) ^ j * (boltzmannWeight N g w : ℂ) ∂planarAreaMeasure)) *
            (z ^ j * (starRingEnd ℂ z) ^ k * (boltzmannWeight N g z : ℂ)) := by
      rw [← integral_complex_ofReal]
      have hK_sq (w : ℂ) :
          ((complexCorrFun N 1 g ![z] * complexCorrFun N 1 g ![w] -
              complexCorrFun N 2 g ![z, w] : ℝ) : ℂ) =
          ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            ((1 / ((planarMoment N g j : ℂ) * (planarMoment N g k : ℂ))) *
              (z ^ j * (starRingEnd ℂ z) ^ k * (boltzmannWeight N g z : ℂ))) *
            (w ^ k * (starRingEnd ℂ w) ^ j * (boltzmannWeight N g w : ℂ)) := by
        rw [complexCorrFun_one_mul_sub_two h hN z w, Complex.ofReal_pow, ← Complex.mul_conj',
          ← planarKernel_conj_symm, planarKernel_def, planarKernel_def]
        have hb : ((halfBoltzmannWeight N g z * halfBoltzmannWeight N g w : ℝ) : ℂ) *
            ((halfBoltzmannWeight N g w * halfBoltzmannWeight N g z : ℝ) : ℂ) =
            (boltzmannWeight N g z : ℂ) * (boltzmannWeight N g w : ℂ) := by
          rw [← mul_self_halfBoltzmannWeight N g z, ← mul_self_halfBoltzmannWeight N g w]
          push_cast; ring
        calc
          (((halfBoltzmannWeight N g z * halfBoltzmannWeight N g w : ℝ) : ℂ) *
              ∑ j ∈ Finset.range N, (z * starRingEnd ℂ w) ^ j / (planarMoment N g j : ℂ)) *
            (((halfBoltzmannWeight N g w * halfBoltzmannWeight N g z : ℝ) : ℂ) *
              ∑ k ∈ Finset.range N, (w * starRingEnd ℂ z) ^ k / (planarMoment N g k : ℂ))
            = (((halfBoltzmannWeight N g z * halfBoltzmannWeight N g w : ℝ) : ℂ) *
                ((halfBoltzmannWeight N g w * halfBoltzmannWeight N g z : ℝ) : ℂ)) *
                ((∑ j ∈ Finset.range N, (z * starRingEnd ℂ w) ^ j / (planarMoment N g j : ℂ)) *
                  ∑ k ∈ Finset.range N, (w * starRingEnd ℂ z) ^ k / (planarMoment N g k : ℂ)) := by
              ring
          _ = _ := by
            rw [hb, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_pow, mul_pow]; ring
      have hint_w (j k : ℕ) (hj : j < N) (hk : k < N) :
          IntegrableOn (fun w : ℂ ↦
              ((1 / ((planarMoment N g j : ℂ) * (planarMoment N g k : ℂ))) *
                (z ^ j * (starRingEnd ℂ z) ^ k * (boltzmannWeight N g z : ℂ))) *
              (w ^ k * (starRingEnd ℂ w) ^ j * (boltzmannWeight N g w : ℂ)))
            {w : ℂ | a < ‖w‖} planarAreaMeasure :=
        ((h.integrable_pow_mul_conj_pow (by omega)).const_mul _).mono_measure
          Measure.restrict_le_self
      simp_rw [hK_sq]
      rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦
        hint_w j k (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_finsetSum _ fun k hk ↦
        hint_w j k (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul]; ring
    simp_rw [hc_eq]
    rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦ ?_]
    · push_cast
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := Finset.mem_range.mp hj
      rw [integral_finsetSum _ fun k hk ↦ ?_]
      · rw [Finset.sum_eq_single j]
        · rw [integral_const_mul, integral_ext_pow_mul_conj_pow, integral_disc_pow_mul_conj_pow,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          ring
        · intro k _ hkj
          rw [integral_const_mul, integral_disc_pow_mul_conj_pow,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkj, mul_zero]
        · intro hnot; exact (hnot hj).elim
      · have := Finset.mem_range.mp hk
        exact ((h.integrable_pow_mul_conj_pow (by omega)).const_mul _).mono_measure
          Measure.restrict_le_self
    · have := Finset.mem_range.mp hj; have := Finset.mem_range.mp hk
      exact ((h.integrable_pow_mul_conj_pow (by omega)).const_mul _).mono_measure
        Measure.restrict_le_self

/-- Closed finite-$N$ formula for the symplectic ($\beta = 4$) number variance
(`\eqref{VN 2 4 rep}`):
$V_N^{(4)}(a) = \sum_{j=0}^{N-1} \frac{h_{2j+1,1}(a)\, h_{2j+1,2}(a)}{h_{2j+1}^2}$ for all
$N \in \mathbb{N}$ and $a \in \mathbb{R}$. -/
theorem symplecticNumberVariance_eq_sum {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (a : ℝ) :
    symplecticNumberVariance N g a =
      ∑ j ∈ Finset.range N,
        lowerTruncMoment N g (2 * j + 1) a * upperTruncMoment N g (2 * j + 1) a /
          (planarMoment N g (2 * j + 1)) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : discCount 0 a = 0 := by ext z; simp
    simp [symplecticNumberVariance_def, h0]
  · apply Complex.ofReal_injective
    rw [symplecticNumberVariance_eq_four_terms h hN a, symplecticVarTermI_eq_sum h a,
      symplecticVarTermII_eq_zero h a, symplecticVarTermIII_eq_zero h a,
      symplecticVarTermIV_eq_zero h a, add_zero, sub_zero, sub_zero]

end Papers.arxiv_2206_08815
