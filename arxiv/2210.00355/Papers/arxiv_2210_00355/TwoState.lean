module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Bradley, "On some possible
   combinations of mixing rates for strictly stationary, reversible Markov chains",
   arXiv:2210.00355, https://arxiv.org/abs/2210.00355. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00355.TwoState.Matrix

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Stationary
import TauCeti.Probability.Process.MarkovChain

/-!
# Two-State Reversible Markov Chains: Mixing Rates and Construction

This module formalizes Lemma 2.5 (and its Remark) of Richard C. Bradley's paper
*On some possible combinations of mixing rates for strictly stationary, reversible Markov chains*
(`arXiv:2210.00355`), together with the canonical two-sided $\mathbb{Z}$-indexed realization
`twoSidedCondSLaw` of a strictly stationary Markov chain satisfying Condition
$\mathcal{S}(\varepsilon, \theta)$, proved under standard Lean axioms, building on and
re-exporting `Papers.arxiv_2210_00355.TwoState.Matrix`.

## Main declarations

- `SatisfiesCondS.isReversible`, `SatisfiesCondS.trans_nStep`,
  `SatisfiesCondS.jointProbMatrix_nStep`, `SatisfiesCondS.rhoMixingCoeff_eq`,
  `SatisfiesCondS.alphaMixingCoeff_eq`, `SatisfiesCondS.le_alphaMixingCoeff`,
  `SatisfiesCondS.betaMixingCoeff_eq`, `SatisfiesCondS.betaMixingCoeff_le`: reversibility,
  $n$-step transition probabilities, and exact mixing coefficients for chains satisfying Condition
  $\mathcal{S}(\varepsilon, r)$ (Lemma 2.5).
- `SatisfiesCondS.isAsympEquiv_alpha_rho`, `SatisfiesCondS.isAsympEquiv_beta_rho`,
  `SatisfiesCondS.isAsympEquiv_alpha_pow`, `SatisfiesCondS.isAsympEquiv_beta_pow`,
  `SatisfiesCondS.isAsympEquiv_rho_pow`, `SatisfiesCondS.isRhoMixing`,
  `SatisfiesCondS.isAbsolutelyRegular`, `SatisfiesCondS.isStrongMixing`: exponential mixing and
  constant-factor equivalence (Remark after Lemma 2.5).
- `boolToReal`, `twoSidedCondSLaw`, `isProbabilityMeasure_twoSidedCondSLaw`,
  `nullSingletonClass_twoSidedCondSLaw`, `satisfiesCondS_twoSidedCondSLaw`: canonical
  two-sided $\mathbb{Z}$-indexed Markov chain on `ℤ → Bool` satisfying `SatisfiesCondS ε θ`.

## Source correspondence

Corresponds to `main.tex` (Section 2, lines 831–887):

- Notations 2.1, Lemmas 2.2–2.3, Definition 2.4: re-exported from
  `Papers.arxiv_2210_00355.TwoState.Matrix`.
- Lemma 2.5 & Remark (, –):
  `SatisfiesCondS.isReversible`, `SatisfiesCondS.trans_nStep`, `SatisfiesCondS.rhoMixingCoeff_eq`,
  `SatisfiesCondS.alphaMixingCoeff_eq`, `SatisfiesCondS.betaMixingCoeff_eq`,
  `SatisfiesCondS.isAsympEquiv_alpha_rho`, `SatisfiesCondS.isAsympEquiv_beta_rho`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory ENNReal Function

namespace Papers.arxiv_2210_00355

private lemma fin_two_eq (i : Fin 2) : i = 0 ∨ i = 1 := by omega

/-! ### 1. Lemma 2.5 and Remark: Reversibility, $n$-Step Transitions, and Mixing Rates -/

section Lemma25

/-- Any strictly stationary Markov chain satisfying Condition $\mathcal{S}(\varepsilon, r)$
is reversible. -/
theorem SatisfiesCondS.isReversible {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε r : ℝ} {X : ℤ → Ω → ℝ} (hS : SatisfiesCondS X P ε r) :
    IsReversible X P :=
  IsTwoState.isReversible hS.isStrictlyStationary hS.isMarkovChain hS.isTwoState

/-- The $n$-step transition probability matrix of a Markov chain satisfying Condition
$\mathcal{S}(\varepsilon, r)$ is `transProbMatrix ε (r ^ n)` for every `n ≥ 1`. -/
theorem SatisfiesCondS.trans_nStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε r : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {X : ℤ → Ω → ℝ} (hS : SatisfiesCondS X P ε r) {n : ℕ} (hn : 1 ≤ n) :
    ∀ i j : Fin 2,
      P.real {ω | X 0 ω = (i : ℝ) ∧ X (n : ℤ) ω = (j : ℝ)} / P.real {ω | X 0 ω = (i : ℝ)} =
        transProbMatrix ε (r ^ n) i j := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro i j
    simpa only [Nat.cast_one, pow_one] using hS.trans_oneStep i j
  | succ n hn ih =>
    intro i j
    have hX0ne : P.real {ω | X 0 ω = (i : ℝ)} ≠ 0 := by
      rcases fin_two_eq i with rfl | rfl
      · simpa [hS.marginal_zero.1] using (show 1 - ε ≠ 0 by linarith [hε.2])
      · simpa [hS.marginal_zero.2] using hε.1.ne'
    let B : Set Ω := {ω | X ((n + 1 : ℕ) : ℤ) ω = (j : ℝ)}
    have hBm : MeasurableSet B := hS.measurable _ (measurableSet_singleton _)
    have hBm_fut : MeasurableSet[futureSigma X (n : ℤ)] B :=
      rvSigma_le_futureSigma X (by omega : (n : ℤ) ≤ ((n + 1 : ℕ) : ℤ)) B
        ⟨{(j : ℝ)}, measurableSet_singleton _, rfl⟩
    let g : Ω → ℝ := fun ω ↦
      if X (n : ℤ) ω = 0 then transProbMatrix ε r 0 j else transProbMatrix ε r 1 j
    have hg_rv : Measurable[rvSigma (X (n : ℤ))] g := by
      let f : ℝ → ℝ := fun x ↦
        if x = 0 then transProbMatrix ε r 0 j else transProbMatrix ε r 1 j
      have hf : Measurable f :=
        Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
      exact hf.comp (measurable_rvSigma (X (n : ℤ)))
    have hg_int : Integrable g P :=
      Integrable.of_bound ((Measurable.ite (measurableSet_singleton 0) measurable_const
        measurable_const).comp (hS.measurable (n : ℤ))).aestronglyMeasurable
        (max |transProbMatrix ε r 0 j| |transProbMatrix ε r 1 j|) (ae_of_all P fun ω ↦ by
          dsimp [g]; split_ifs <;> simp)
    have hB_int : Integrable (B.indicator (1 : Ω → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hBm
    have hshift_pair : ∀ l : Fin 2,
        P.real {ω | X (n : ℤ) ω = (l : ℝ) ∧ X ((n + 1 : ℕ) : ℤ) ω = (j : ℝ)} =
          P.real {ω | X 0 ω = (l : ℝ) ∧ X 1 ω = (j : ℝ)} := by
      intro l
      have hfin := (isStrictlyStationary_iff_fin.mp hS.isStrictlyStationary).2 (n : ℤ) 2 ![0, 1]
      let S₀ : Set (Fin 2 → ℝ) := {![(l : ℝ), (j : ℝ)]}
      have hS₀ : MeasurableSet S₀ := measurableSet_singleton _
      have hpre_s : (fun ω (a : Fin 2) ↦ X (![0, 1] a + (n : ℤ)) ω) ⁻¹' S₀ =
          {ω | X (n : ℤ) ω = (l : ℝ) ∧ X ((n + 1 : ℕ) : ℤ) ω = (j : ℝ)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, Set.mem_ofPred_eq, S₀]
        rw [show (1 : ℤ) + (n : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; ring]
      have hpre_0 : (fun ω (a : Fin 2) ↦ X (![0, 1] a) ω) ⁻¹' S₀ =
          {ω | X 0 ω = (l : ℝ) ∧ X 1 ω = (j : ℝ)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_ofPred_eq, S₀]
      rw [← hpre_s, ← hpre_0,
        ← MeasureTheory.map_measureReal_apply
          (Measurable.of_eval fun a ↦ hS.measurable (![0, 1] a + (n : ℤ))) hS₀,
        hfin, MeasureTheory.map_measureReal_apply
          (Measurable.of_eval fun a ↦ hS.measurable (![0, 1] a)) hS₀]
    have hcell_int : ∀ l : Fin 2,
        ∫ ω in {ω | X (n : ℤ) ω = (l : ℝ)}, g ω ∂P =
          ∫ ω in {ω | X (n : ℤ) ω = (l : ℝ)}, B.indicator (1 : Ω → ℝ) ω ∂P := by
      intro l
      have hL : ∫ ω in {ω | X (n : ℤ) ω = (l : ℝ)}, g ω ∂P =
          P.real {ω | X (n : ℤ) ω = (l : ℝ)} * transProbMatrix ε r l j := by
        have hcon : Set.EqOn g (fun _ ↦ transProbMatrix ε r l j)
            {ω | X (n : ℤ) ω = (l : ℝ)} := by
          intro ω hω
          change X (n : ℤ) ω = (l : ℝ) at hω
          rcases fin_two_eq l with rfl | rfl <;> simp [g, hω]
        have hm_l : MeasurableSet {ω | X (n : ℤ) ω = (l : ℝ)} :=
          hS.measurable (n : ℤ) (measurableSet_singleton _)
        rw [setIntegral_congr_fun hm_l hcon, setIntegral_const, smul_eq_mul]
      have hR : ∫ ω in {ω | X (n : ℤ) ω = (l : ℝ)}, B.indicator (1 : Ω → ℝ) ω ∂P =
          P.real {ω | X (n : ℤ) ω = (l : ℝ) ∧ X ((n + 1 : ℕ) : ℤ) ω = (j : ℝ)} := by
        rw [setIntegral_indicator hBm]
        simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
        rfl
      have hm_n : P.real {ω | X (n : ℤ) ω = (l : ℝ)} = P.real {ω | X 0 ω = (l : ℝ)} := by
        rcases fin_two_eq l with rfl | rfl
        · simp [hS.marginal_coord (n : ℤ), hS.marginal_zero]
        · simp [hS.marginal_coord (n : ℤ), hS.marginal_zero]
      have hne0 : P.real {ω | X 0 ω = (l : ℝ)} ≠ 0 := by
        rcases fin_two_eq l with rfl | rfl
        · simpa [hS.marginal_zero.1] using (show 1 - ε ≠ 0 by linarith [hε.2])
        · simpa [hS.marginal_zero.2] using hε.1.ne'
      rw [hL, hR, hshift_pair l, hm_n, ← hS.trans_oneStep l j, mul_div_cancel₀ _ hne0]
    have hce_g : P[B.indicator (1 : Ω → ℝ) | rvSigma (X (n : ℤ))] =ᵐ[P] g := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq (rvSigma_le (hS.measurable (n : ℤ))) hB_int
        (fun _ _ _ ↦ hg_int.integrableOn) (fun S hS_rv _ ↦ ?_)
        hg_rv.stronglyMeasurable.aestronglyMeasurable).symm
      rcases measurableSet_of_rvSigma_zero_one (hS.zero_or_one (n : ℤ)) hS_rv with
        rfl | rfl | rfl | rfl
      · simp
      · simpa using hcell_int 0
      · simpa using hcell_int 1
      · rw [← setOf_eq_zero_union_one (hS.zero_or_one (n : ℤ)),
          setIntegral_union (s := {ω | X (n : ℤ) ω = 0}) (t := {ω | X (n : ℤ) ω = 1})
            (Set.disjoint_left.mpr fun _ h0 h1 ↦ zero_ne_one (h0.symm.trans h1))
            (hS.measurable (n : ℤ) (measurableSet_singleton 1))
            hg_int.integrableOn hg_int.integrableOn,
          setIntegral_union (s := {ω | X (n : ℤ) ω = 0}) (t := {ω | X (n : ℤ) ω = 1})
            (Set.disjoint_left.mpr fun _ h0 h1 ↦ zero_ne_one (h0.symm.trans h1))
            (hS.measurable (n : ℤ) (measurableSet_singleton 1))
            hB_int.integrableOn hB_int.integrableOn]
        simpa using congrArg₂ (· + ·) (hcell_int 0) (hcell_int 1)
    have hpast_g : P[B.indicator (1 : Ω → ℝ) | pastSigma X (n : ℤ)] =ᵐ[P] g :=
      (hS.isMarkovChain.2 (n : ℤ) B hBm_fut).trans hce_g
    have hsplit : {ω | X 0 ω = (i : ℝ) ∧ X ((n + 1 : ℕ) : ℤ) ω = (j : ℝ)} =
        ({ω | X 0 ω = (i : ℝ) ∧ X (n : ℤ) ω = 0} ∩ B) ∪
          ({ω | X 0 ω = (i : ℝ) ∧ X (n : ℤ) ω = 1} ∩ B) := by
      ext ω
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, B]
      constructor
      · rintro ⟨h0, hj⟩
        exact (hS.zero_or_one (n : ℤ) ω).imp (fun hn0 ↦ ⟨⟨h0, hn0⟩, hj⟩)
          (fun hn1 ↦ ⟨⟨h0, hn1⟩, hj⟩)
      · exact fun h ↦ h.elim (fun ⟨⟨h0, _⟩, hj⟩ ↦ ⟨h0, hj⟩) (fun ⟨⟨h0, _⟩, hj⟩ ↦ ⟨h0, hj⟩)
    have hdisj : Disjoint ({ω | X 0 ω = (i : ℝ) ∧ X (n : ℤ) ω = 0} ∩ B)
        ({ω | X 0 ω = (i : ℝ) ∧ X (n : ℤ) ω = 1} ∩ B) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ zero_ne_one (h1.1.2.symm.trans h2.1.2)
    have hA_term : ∀ k : Fin 2,
        P.real ({ω | X 0 ω = (i : ℝ) ∧ X (n : ℤ) ω = (k : ℝ)} ∩ B) =
          P.real {ω | X 0 ω = (i : ℝ) ∧ X (n : ℤ) ω = (k : ℝ)} * transProbMatrix ε r k j := by
      intro k
      let A : Set Ω := {ω | X 0 ω = (i : ℝ) ∧ X (n : ℤ) ω = (k : ℝ)}
      have hA_past : MeasurableSet[pastSigma X (n : ℤ)] A :=
        (rvSigma_le_pastSigma X (by omega : (0 : ℤ) ≤ n) _
          ⟨{(i : ℝ)}, measurableSet_singleton _, rfl⟩).inter
          (rvSigma_le_pastSigma X (le_rfl : (n : ℤ) ≤ n) _
            ⟨{(k : ℝ)}, measurableSet_singleton _, rfl⟩)
      have hAm : MeasurableSet A := ProbabilityTheory.pastSigma_le hS.measurable (n : ℤ) A hA_past
      have h1 : P.real (A ∩ B) = ∫ ω in A, B.indicator (1 : Ω → ℝ) ω ∂P := by
        rw [setIntegral_indicator hBm]
        simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
      have h2 : ∫ ω in A, B.indicator (1 : Ω → ℝ) ω ∂P = ∫ ω in A, g ω ∂P := by
        rw [← setIntegral_condExp (ProbabilityTheory.pastSigma_le hS.measurable (n : ℤ)) hB_int
          hA_past]
        exact setIntegral_congr_ae hAm (hpast_g.mono fun ω hω _ ↦ hω)
      have h3 : ∫ ω in A, g ω ∂P = P.real A * transProbMatrix ε r k j := by
        have hcon : Set.EqOn g (fun _ ↦ transProbMatrix ε r k j) A := by
          intro ω hω
          have hk : X (n : ℤ) ω = (k : ℝ) := hω.2
          rcases fin_two_eq k with rfl | rfl <;> simp [g, hk]
        rw [setIntegral_congr_fun hAm hcon, setIntegral_const, smul_eq_mul]
      exact h1.trans (h2.trans h3)
    have hA1m : MeasurableSet ({ω | X 0 ω = (i : ℝ) ∧ X (n : ℤ) ω = 1} ∩ B) :=
      ((hS.measurable 0 (measurableSet_singleton _)).inter
        (hS.measurable (n : ℤ) (measurableSet_singleton _))).inter hBm
    rw [hsplit, measureReal_union hdisj hA1m]
    have ht0 : P.real ({ω | X 0 ω = (i : ℝ) ∧ X (n : ℤ) ω = 0} ∩ B) =
        P.real {ω | X 0 ω = (i : ℝ) ∧ X (n : ℤ) ω = 0} * transProbMatrix ε r 0 j := by
      simpa using hA_term 0
    have ht1 : P.real ({ω | X 0 ω = (i : ℝ) ∧ X (n : ℤ) ω = 1} ∩ B) =
        P.real {ω | X 0 ω = (i : ℝ) ∧ X (n : ℤ) ω = 1} * transProbMatrix ε r 1 j := by
      simpa using hA_term 1
    have hmul0 : P.real {ω | X 0 ω = (i : ℝ) ∧ X (n : ℤ) ω = 0} / P.real {ω | X 0 ω = (i : ℝ)} =
        transProbMatrix ε (r ^ n) i 0 := by
      simpa using ih i 0
    have hmul1 : P.real {ω | X 0 ω = (i : ℝ) ∧ X (n : ℤ) ω = 1} / P.real {ω | X 0 ω = (i : ℝ)} =
        transProbMatrix ε (r ^ n) i 1 := by
      simpa using ih i 1
    rw [ht0, ht1, add_div, mul_div_right_comm, mul_div_right_comm, hmul0, hmul1]
    have hmul_entry : transProbMatrix ε (r ^ n) i 0 * transProbMatrix ε r 0 j +
        transProbMatrix ε (r ^ n) i 1 * transProbMatrix ε r 1 j =
        (transProbMatrix ε (r ^ n) * transProbMatrix ε r) i j := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmul_entry, transProbMatrix_mul, ← pow_succ]

/-- Joint probability matrix of `(X 0, X n)` under Condition $\mathcal{S}(\varepsilon, r)$. -/
theorem SatisfiesCondS.jointProbMatrix_nStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε r : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {X : ℤ → Ω → ℝ} (hS : SatisfiesCondS X P ε r) {n : ℕ} (hn : 1 ≤ n) :
    ∀ i j : Fin 2,
      P.real {ω | X 0 ω = (i : ℝ) ∧ X (n : ℤ) ω = (j : ℝ)} =
        jointProbMatrix ε (r ^ n) i j :=
  jointProbMatrix_eq_of_transProbMatrix hε hS.marginal_zero (hS.trans_nStep hε hn)

/-- Exact $\rho$-mixing coefficient $\rho_X(n) = r^n$ for a Markov chain satisfying
Condition $\mathcal{S}(\varepsilon, r)$ with `ε ∈ (0, 1 / 2]` and `r ∈ (0, 1)`. -/
theorem SatisfiesCondS.rhoMixingCoeff_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε r : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {X : ℤ → Ω → ℝ} (hS : SatisfiesCondS X P ε r)
    {n : ℕ} (hn : 1 ≤ n) :
    rhoMixingCoeff X P n = r ^ n := by
  have hrn : r ^ n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨pow_pos hr.1 n, pow_lt_one₀ hr.1.le hr.2 (by omega)⟩
  rw [hS.isMarkovChain.rhoMixingCoeff_eq_rvSigma n]
  exact rhoDep_rvSigma_eq_of_jointProbMatrix hε hrn (hS.measurable 0) (hS.measurable (n : ℤ))
    (hS.zero_or_one 0) (hS.zero_or_one (n : ℤ)) (hS.jointProbMatrix_nStep hε hn)

/-- Exact $\alpha$-mixing coefficient $\alpha_X(n) = (1 - \varepsilon) \varepsilon r^n$ for a
Markov chain satisfying Condition $\mathcal{S}(\varepsilon, r)$. -/
theorem SatisfiesCondS.alphaMixingCoeff_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε r : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {X : ℤ → Ω → ℝ} (hS : SatisfiesCondS X P ε r)
    {n : ℕ} (hn : 1 ≤ n) :
    alphaMixingCoeff X P n = (1 - ε) * ε * r ^ n := by
  have hrn : r ^ n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨pow_pos hr.1 n, pow_lt_one₀ hr.1.le hr.2 (by omega)⟩
  rw [hS.isMarkovChain.alphaMixingCoeff_eq_rvSigma n]
  exact alphaDep_rvSigma_eq_of_jointProbMatrix hε hrn (hS.measurable 0) (hS.measurable (n : ℤ))
    (hS.zero_or_one 0) (hS.zero_or_one (n : ℤ)) (hS.jointProbMatrix_nStep hε hn)

/-- Lower bound $\varepsilon r^n / 2 \le \alpha_X(n)$ under Condition
$\mathcal{S}(\varepsilon, r)$. -/
theorem SatisfiesCondS.le_alphaMixingCoeff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε r : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {X : ℤ → Ω → ℝ} (hS : SatisfiesCondS X P ε r)
    {n : ℕ} (hn : 1 ≤ n) :
    ε * r ^ n / 2 ≤ alphaMixingCoeff X P n := by
  have hrn : r ^ n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨pow_pos hr.1 n, pow_lt_one₀ hr.1.le hr.2 (by omega)⟩
  rw [hS.isMarkovChain.alphaMixingCoeff_eq_rvSigma n]
  exact le_alphaDep_rvSigma_of_jointProbMatrix hε hrn (hS.measurable 0) (hS.measurable (n : ℤ))
    (hS.zero_or_one 0) (hS.zero_or_one (n : ℤ)) (hS.jointProbMatrix_nStep hε hn)

/-- Exact $\beta$-mixing coefficient $\beta_X(n) = 2 (1 - \varepsilon) \varepsilon r^n$ for a
Markov chain satisfying Condition $\mathcal{S}(\varepsilon, r)$. -/
theorem SatisfiesCondS.betaMixingCoeff_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε r : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {X : ℤ → Ω → ℝ} (hS : SatisfiesCondS X P ε r)
    {n : ℕ} (hn : 1 ≤ n) :
    betaMixingCoeff X P n = 2 * (1 - ε) * ε * r ^ n := by
  have hrn : r ^ n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨pow_pos hr.1 n, pow_lt_one₀ hr.1.le hr.2 (by omega)⟩
  rw [hS.isMarkovChain.betaMixingCoeff_eq_rvSigma n]
  exact betaDep_rvSigma_eq_of_jointProbMatrix hε hrn (hS.measurable 0) (hS.measurable (n : ℤ))
    (hS.zero_or_one 0) (hS.zero_or_one (n : ℤ)) (hS.jointProbMatrix_nStep hε hn)

/-- Upper bound $\beta_X(n) \le 2 \varepsilon r^n$ under Condition
$\mathcal{S}(\varepsilon, r)$. -/
theorem SatisfiesCondS.betaMixingCoeff_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε r : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {X : ℤ → Ω → ℝ} (hS : SatisfiesCondS X P ε r)
    {n : ℕ} (hn : 1 ≤ n) :
    betaMixingCoeff X P n ≤ 2 * ε * r ^ n := by
  have hrn : r ^ n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨pow_pos hr.1 n, pow_lt_one₀ hr.1.le hr.2 (by omega)⟩
  rw [hS.isMarkovChain.betaMixingCoeff_eq_rvSigma n]
  exact betaDep_rvSigma_le_of_jointProbMatrix hε hrn (hS.measurable 0) (hS.measurable (n : ℤ))
    (hS.zero_or_one 0) (hS.zero_or_one (n : ℤ)) (hS.jointProbMatrix_nStep hε hn)

/-- Asymptotic equivalence `alphaMixingCoeff X P ≍ rhoMixingCoeff X P` under Condition
$\mathcal{S}(\varepsilon, r)$. -/
theorem SatisfiesCondS.isAsympEquiv_alpha_rho {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε r : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {X : ℤ → Ω → ℝ} (hS : SatisfiesCondS X P ε r) :
    IsAsympEquiv (alphaMixingCoeff X P) (rhoMixingCoeff X P) := by
  have hc : 0 < (1 - ε) * ε := mul_pos (by linarith [hε.2]) hε.1
  refine isAsympEquiv_of_bounds (c₁ := (1 - ε) * ε) (c₂ := (1 - ε) * ε) hc
    (fun n hn ↦ ?_) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · rw [hS.rhoMixingCoeff_eq hε hr hn]; exact pow_pos hr.1 n
  · rw [hS.alphaMixingCoeff_eq hε hr hn, hS.rhoMixingCoeff_eq hε hr hn]
  · rw [hS.alphaMixingCoeff_eq hε hr hn, hS.rhoMixingCoeff_eq hε hr hn]

/-- Asymptotic equivalence `betaMixingCoeff X P ≍ rhoMixingCoeff X P` under Condition
$\mathcal{S}(\varepsilon, r)$. -/
theorem SatisfiesCondS.isAsympEquiv_beta_rho {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε r : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {X : ℤ → Ω → ℝ} (hS : SatisfiesCondS X P ε r) :
    IsAsympEquiv (betaMixingCoeff X P) (rhoMixingCoeff X P) := by
  have hpos : 0 < (1 - ε) * ε := mul_pos (by linarith [hε.2]) hε.1
  have hc : 0 < 2 * (1 - ε) * ε := by linarith
  refine isAsympEquiv_of_bounds (c₁ := 2 * (1 - ε) * ε) (c₂ := 2 * (1 - ε) * ε) hc
    (fun n hn ↦ ?_) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · rw [hS.rhoMixingCoeff_eq hε hr hn]; exact pow_pos hr.1 n
  · rw [hS.betaMixingCoeff_eq hε hr hn, hS.rhoMixingCoeff_eq hε hr hn]
  · rw [hS.betaMixingCoeff_eq hε hr hn, hS.rhoMixingCoeff_eq hε hr hn]

/-- Asymptotic equivalence `rhoMixingCoeff X P ≍ (fun n ↦ r ^ n)`. -/
theorem SatisfiesCondS.isAsympEquiv_rho_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε r : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {X : ℤ → Ω → ℝ} (hS : SatisfiesCondS X P ε r) :
    IsAsympEquiv (rhoMixingCoeff X P) (fun n ↦ r ^ n) :=
  isAsympEquiv_of_bounds (c₁ := 1) (c₂ := 1) zero_lt_one (fun n _ ↦ pow_pos hr.1 n)
    (fun n hn ↦ by rw [one_mul, hS.rhoMixingCoeff_eq hε hr hn])
    (fun n hn ↦ by rw [one_mul, hS.rhoMixingCoeff_eq hε hr hn])

/-- Asymptotic equivalence `alphaMixingCoeff X P ≍ (fun n ↦ r ^ n)`. -/
theorem SatisfiesCondS.isAsympEquiv_alpha_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε r : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {X : ℤ → Ω → ℝ} (hS : SatisfiesCondS X P ε r) :
    IsAsympEquiv (alphaMixingCoeff X P) (fun n ↦ r ^ n) :=
  (hS.isAsympEquiv_alpha_rho hε hr).trans (hS.isAsympEquiv_rho_pow hε hr)

/-- Asymptotic equivalence `betaMixingCoeff X P ≍ (fun n ↦ r ^ n)`. -/
theorem SatisfiesCondS.isAsympEquiv_beta_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε r : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {X : ℤ → Ω → ℝ} (hS : SatisfiesCondS X P ε r) :
    IsAsympEquiv (betaMixingCoeff X P) (fun n ↦ r ^ n) :=
  (hS.isAsympEquiv_beta_rho hε hr).trans (hS.isAsympEquiv_rho_pow hε hr)

/-- Exponential $\rho$-mixing under Condition $\mathcal{S}(\varepsilon, r)$. -/
theorem SatisfiesCondS.isRhoMixing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε r : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {X : ℤ → Ω → ℝ} (hS : SatisfiesCondS X P ε r) :
    IsRhoMixing X P := by
  rw [isRhoMixing_iff]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).congr'
    (eventually_atTop.mpr ⟨1, fun n hn ↦ (hS.rhoMixingCoeff_eq hε hr hn).symm⟩)

/-- Exponential absolute regularity under Condition $\mathcal{S}(\varepsilon, r)$. -/
theorem SatisfiesCondS.isAbsolutelyRegular {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε r : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {X : ℤ → Ω → ℝ} (hS : SatisfiesCondS X P ε r) :
    IsAbsolutelyRegular X P := by
  rw [isAbsolutelyRegular_iff]
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (1 - ε) * ε * r ^ n) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2)
  exact hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ (hS.betaMixingCoeff_eq hε hr hn).symm⟩)

/-- Exponential strong mixing under Condition $\mathcal{S}(\varepsilon, r)$. -/
theorem SatisfiesCondS.isStrongMixing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε r : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {X : ℤ → Ω → ℝ} (hS : SatisfiesCondS X P ε r) :
    IsStrongMixing X P :=
  (hS.isRhoMixing hε hr).isStrongMixing hS.measurable

end Lemma25

/-! ### 2. Canonical Two-Sided $\mathbb{Z}$-Indexed Realization of Condition $\mathcal{S}$ -/

section CanonicalConstruction

open TauCeti.Probability

/-- Map `Bool` to `{0, 1} ⊆ ℝ` (`false ↦ 0`, `true ↦ 1`). -/
@[expose]
def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- `boolToReal false = 0`. -/
@[simp]
lemma boolToReal_false : boolToReal false = 0 :=
  rfl

/-- `boolToReal true = 1`. -/
@[simp]
lemma boolToReal_true : boolToReal true = 1 :=
  rfl

/-- `boolToReal` takes values in `{0, 1}`. -/
lemma boolToReal_eq_zero_or_one (b : Bool) : boolToReal b = 0 ∨ boolToReal b = 1 := by
  cases b <;> simp [boolToReal]

/-- `boolToReal` is measurable. -/
lemma measurable_boolToReal : Measurable boolToReal :=
  measurable_of_countable boolToReal

private def boolToFin2 (b : Bool) : Fin 2 :=
  if b then 1 else 0

private def fin2ToBool (i : Fin 2) : Bool :=
  if i = 0 then false else true

private lemma boolToReal_eq_cast_iff (b : Bool) (i : Fin 2) :
    boolToReal b = (i : ℝ) ↔ b = fin2ToBool i := by
  rcases fin_two_eq i with rfl | rfl <;> cases b <;> simp [boolToReal, fin2ToBool]

private lemma boolToFin2_fin2ToBool (i : Fin 2) :
    boolToFin2 (fin2ToBool i) = i := by
  rcases fin_two_eq i with rfl | rfl <;> rfl

private lemma twoStatePMF_sum {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    ∑ b : Bool, (if b then ENNReal.ofReal ε else ENNReal.ofReal (1 - ε)) = 1 := by
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [← ENNReal.ofReal_add hε.1.le (by linarith [hε.2])]
  norm_num

private noncomputable def twoStatePMF {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal ε else ENNReal.ofReal (1 - ε))
    (twoStatePMF_sum hε)

private lemma twoStatePMF_apply_false {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    twoStatePMF hε false = ENNReal.ofReal (1 - ε) := by
  simp [twoStatePMF]

private lemma twoStatePMF_apply_true {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    twoStatePMF hε true = ENNReal.ofReal ε := by
  simp [twoStatePMF]

private lemma twoStateStepPMF_sum {ε θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (a : Bool) :
    ∑ b : Bool, ENNReal.ofReal (transProbMatrix ε θ (boolToFin2 a) (boolToFin2 b)) = 1 := by
  rw [Fintype.sum_bool,
    ← ENNReal.ofReal_add (transProbMatrix_pos hε hθ _ _).le (transProbMatrix_pos hε hθ _ _).le]
  have hrow : transProbMatrix ε θ (boolToFin2 a) 1 + transProbMatrix ε θ (boolToFin2 a) 0 = 1 := by
    simpa [Fin.sum_univ_two, add_comm] using sum_transProbMatrix_row ε θ (boolToFin2 a)
  have ht : boolToFin2 true = 1 := rfl
  have hf : boolToFin2 false = 0 := rfl
  rw [ht, hf, hrow, ENNReal.ofReal_one]

private noncomputable def twoStateStepPMF {ε θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (a : Bool) : PMF Bool :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (transProbMatrix ε θ (boolToFin2 a) (boolToFin2 b)))
    (twoStateStepPMF_sum hε hθ a)

private lemma twoStateStepPMF_apply {ε θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (a b : Bool) :
    twoStateStepPMF hε hθ a b =
      ENNReal.ofReal (transProbMatrix ε θ (boolToFin2 a) (boolToFin2 b)) :=
  rfl

private noncomputable def twoStateKernel {ε θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : Kernel Bool Bool :=
  Kernel.ofPMF (twoStateStepPMF hε hθ)

private instance twoStateKernel_isMarkovKernel {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    IsMarkovKernel (twoStateKernel hε hθ) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

private lemma twoStateKernel_isReversible {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (twoStateKernel hε hθ).IsReversible (twoStatePMF hε).toMeasure := by
  rw [twoStateKernel, Kernel.isReversible_ofPMF_toMeasure_iff]
  intro a b
  have h1ε : 0 ≤ 1 - ε := by linarith [hε.2]
  cases a <;> cases b
  · rfl
  · simp only [twoStatePMF_apply_false, twoStatePMF_apply_true, twoStateStepPMF_apply,
      boolToFin2, Bool.false_eq_true, ↓reduceIte, transProbMatrix_zero_one,
      transProbMatrix_one_zero]
    rw [← ENNReal.ofReal_mul h1ε, ← ENNReal.ofReal_mul hε.1.le]
    congr 1; ring
  · simp only [twoStatePMF_apply_true, twoStatePMF_apply_false, twoStateStepPMF_apply,
      boolToFin2, Bool.false_eq_true, ↓reduceIte, transProbMatrix_one_zero,
      transProbMatrix_zero_one]
    rw [← ENNReal.ofReal_mul hε.1.le, ← ENNReal.ofReal_mul h1ε]
    congr 1; ring
  · rfl

private lemma twoStateKernel_invariant {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (twoStateKernel hε hθ).Invariant (twoStatePMF hε).toMeasure :=
  (twoStateKernel_isReversible hε hθ).invariant

private noncomputable def twoStatePairLaw {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Measure ((ℕ → Bool) × (ℕ → Bool)) :=
  ((twoStateKernel hε hθ).markovChainKernel ×ₖ (twoStateKernel hε hθ).markovChainKernel) ∘ₘ
    (twoStatePMF hε).toMeasure

private instance isProbabilityMeasure_twoStatePairLaw {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (twoStatePairLaw hε hθ) := by
  rw [twoStatePairLaw]
  infer_instance

private def spliceTwoSided (p : (ℕ → Bool) × (ℕ → Bool)) : ℤ → Bool :=
  fun k ↦ if 0 ≤ k then p.1 k.toNat else p.2 (-k).toNat

private lemma measurable_spliceTwoSided : Measurable spliceTwoSided := by
  refine Measurable.of_eval fun k ↦ ?_
  dsimp [spliceTwoSided]
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

/-- Canonical probability law on `ℤ → Bool` of a two-sided strictly stationary Markov chain
whose real-valued embedding `boolToReal (w k)` satisfies Condition
$\mathcal{S}(\varepsilon, \theta)$. -/
noncomputable def twoSidedCondSLaw {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Measure (ℤ → Bool) :=
  (twoStatePairLaw hε hθ).map spliceTwoSided

/-- `twoSidedCondSLaw hε hθ` is a probability measure on `ℤ → Bool`. -/
instance isProbabilityMeasure_twoSidedCondSLaw {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (twoSidedCondSLaw hε hθ) := by
  rw [twoSidedCondSLaw]
  infer_instance

private def posProj (x : ℤ → Bool) (n : ℕ) : Bool := x (n : ℤ)

private def negProj (x : ℤ → Bool) (n : ℕ) : Bool := x (-(n : ℤ))

private lemma measurable_posProj : Measurable posProj :=
  Measurable.of_eval fun n ↦ measurable_pi_apply (n : ℤ)

private lemma measurable_negProj : Measurable negProj :=
  Measurable.of_eval fun n ↦ measurable_pi_apply (-(n : ℤ))

private lemma posProj_comp_splice : posProj ∘ spliceTwoSided = Prod.fst := by
  ext p n
  simp [posProj, spliceTwoSided]

private lemma ae_fst_zero_eq_snd_zero {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ p ∂(twoStatePairLaw hε hθ), p.1 0 = p.2 0 := by
  rw [ae_iff, twoStatePairLaw]
  let N₀ : Set ((ℕ → Bool) × (ℕ → Bool)) := {p | ¬ p.1 0 = p.2 0}
  have hN₀ : MeasurableSet N₀ := by
    have hm : Measurable fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (p.1 0, p.2 0) :=
      ((measurable_pi_apply 0).comp measurable_fst).prodMk
        ((measurable_pi_apply 0).comp measurable_snd)
    exact (MeasurableSet.of_discrete (s := {q : Bool × Bool | ¬ q.1 = q.2})).preimage hm
  rw [Measure.bind_apply hN₀ (Kernel.aemeasurable _)]
  refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ hN₀)).mpr (ae_of_all _ fun x₀ ↦ ?_)
  let K := (twoStateKernel hε hθ).markovChainKernel
  have hsub : N₀ ⊆ ({u : ℕ → Bool | u 0 ≠ x₀} ×ˢ Set.univ) ∪
      (Set.univ ×ˢ {v : ℕ → Bool | v 0 ≠ x₀}) := by
    intro p hp
    by_cases h1 : p.1 0 = x₀
    · right; refine ⟨Set.mem_univ _, fun h2 ↦ hp (h1.trans h2.symm)⟩
    · left; exact ⟨h1, Set.mem_univ _⟩
  have hae : ∀ᵐ u ∂K x₀, u 0 = x₀ := by
    simpa [K, Kernel.markovChainKernel_apply] using
      markovChainLaw_dirac_ae_apply_zero (twoStateKernel hε hθ) x₀
  have hK0 : (K x₀) {u | u 0 ≠ x₀} = 0 := ae_iff.mp hae
  refine le_antisymm ?_ bot_le
  calc
    (K ×ₖ K) x₀ N₀ ≤ (K ×ₖ K) x₀
        (({u | u 0 ≠ x₀} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {v | v 0 ≠ x₀})) := measure_mono hsub
    _ ≤ (K ×ₖ K) x₀ ({u | u 0 ≠ x₀} ×ˢ Set.univ) +
        (K ×ₖ K) x₀ (Set.univ ×ˢ {v | v 0 ≠ x₀}) := measure_union_le _ _
    _ = 0 := by
        rw [Kernel.prod_apply_prod, Kernel.prod_apply_prod, hK0, zero_mul, mul_zero, add_zero]

private lemma negProj_comp_splice_ae {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (negProj ∘ spliceTwoSided) =ᵐ[twoStatePairLaw hε hθ] Prod.snd := by
  filter_upwards [ae_fst_zero_eq_snd_zero hε hθ] with p hp
  ext n
  by_cases hn : n = 0
  · subst hn; simpa [negProj, spliceTwoSided] using hp
  · have hlt : ¬ (0 : ℤ) ≤ -(n : ℤ) := by omega
    have hto : (-(-(n : ℤ))).toNat = n := by omega
    change negProj (spliceTwoSided p) n = p.2 n
    rw [negProj, spliceTwoSided, ite_eq_right hlt, hto]

private lemma twoSidedCondSLaw_map_posProj {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (twoSidedCondSLaw hε hθ).map posProj =
      markovChainLaw (twoStatePMF hε).toMeasure (twoStateKernel hε hθ) := by
  rw [twoSidedCondSLaw, Measure.map_map measurable_posProj measurable_spliceTwoSided,
    posProj_comp_splice, twoStatePairLaw, Measure.map_comp _ _ measurable_fst,
    ← Kernel.fst_eq, Kernel.fst_prod, ← Measure.markovChainLaw_eq_comp]

private lemma twoSidedCondSLaw_map_negProj {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (twoSidedCondSLaw hε hθ).map negProj =
      markovChainLaw (twoStatePMF hε).toMeasure (twoStateKernel hε hθ) := by
  rw [twoSidedCondSLaw, Measure.map_map measurable_negProj measurable_spliceTwoSided,
    Measure.map_congr (negProj_comp_splice_ae hε hθ), twoStatePairLaw,
    Measure.map_comp _ _ measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod,
    ← Measure.markovChainLaw_eq_comp]

private lemma reversible_prefix_prod_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {ν : Measure α} {κ : Kernel α α}
    (hrev : ∀ a b : α, ν {a} * κ a {b} = ν {b} * κ b {a}) :
    ∀ (m : ℕ) (w : Fin (m + 1) → α),
      ν {w (0 : Fin (m + 1)).rev} *
          ∏ i : Fin m, κ (w i.castSucc.rev) {w i.succ.rev} =
        ν {w 0} * ∏ i : Fin m, κ (w i.castSucc) {w i.succ}
  | 0, w => by simp
  | m + 1, w => by
    let w' : Fin (m + 1) → α := Fin.init w
    have ih := reversible_prefix_prod_eq hrev m w'
    have hL : ν {w (0 : Fin (m + 2)).rev} *
          ∏ i : Fin (m + 1), κ (w i.castSucc.rev) {w i.succ.rev} =
        (ν {w (Fin.last (m + 1))} * κ (w (Fin.last (m + 1))) {w (Fin.last m).castSucc}) *
          ∏ i : Fin m, κ (w' i.castSucc.rev) {w' i.succ.rev} := by
      rw [Fin.prod_univ_succ, Fin.rev_zero]
      have h0 : (0 : Fin (m + 1)).castSucc.rev = Fin.last (m + 1) := by ext; simp
      have h1 : (0 : Fin (m + 1)).succ.rev = (Fin.last m).castSucc := by ext; simp
      have htail : ∀ i : Fin m,
          κ (w i.succ.castSucc.rev) {w i.succ.succ.rev} =
            κ (w' i.castSucc.rev) {w' i.succ.rev} := fun i ↦ by
        have hc : i.succ.castSucc.rev = (i.castSucc.rev).castSucc := by ext; simp
        have hs : i.succ.succ.rev = (i.succ.rev).castSucc := by ext; simp
        rw [hc, hs]; rfl
      rw [h0, h1]
      simp_rw [htail]
      ring
    have hR : ν {w 0} * ∏ i : Fin (m + 1), κ (w i.castSucc) {w i.succ} =
        (ν {w' 0} * ∏ i : Fin m, κ (w' i.castSucc) {w' i.succ}) *
          κ (w (Fin.last m).castSucc) {w (Fin.last (m + 1))} := by
      rw [Fin.prod_univ_castSucc, Fin.succ_last]
      have h0 : w' 0 = w 0 := rfl
      have hinit : ∀ i : Fin m,
          κ (w i.castSucc.castSucc) {w i.castSucc.succ} =
            κ (w' i.castSucc) {w' i.succ} := fun i ↦ by
        have hs : i.castSucc.succ = i.succ.castSucc := Fin.succ_castSucc i
        rw [hs]; rfl
      simp_rw [hinit]
      rw [h0]; ring
    have hlast_w' : w' (0 : Fin (m + 1)).rev = w (Fin.last m).castSucc := by
      rw [Fin.rev_zero]; rfl
    rw [hL, hR, ← ih, hlast_w', hrev (w (Fin.last (m + 1))) (w (Fin.last m).castSucc)]
    ring

private lemma twoStateKernel_flux_symm {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (a b : Bool) :
    (twoStatePMF hε).toMeasure {a} * twoStateKernel hε hθ a {b} =
      (twoStatePMF hε).toMeasure {b} * twoStateKernel hε hθ b {a} := by
  have hrev := twoStateKernel_isReversible hε hθ
  simpa [lintegral_singleton, mul_comm] using
    hrev (measurableSet_singleton a) (measurableSet_singleton b)

private lemma twoSidedCondSLaw_interval_singleton {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (a : ℤ) (m : ℕ) (w : Fin (m + 1) → Bool) :
    twoSidedCondSLaw hε hθ {x : ℤ → Bool | ∀ i : Fin (m + 1), x (a + i) = w i} =
      (twoStatePMF hε).toMeasure {w 0} *
        ∏ i : Fin m, twoStateKernel hε hθ (w i.castSucc) {w i.succ} := by
  let ν := (twoStatePMF hε).toMeasure
  let κ := twoStateKernel hε hθ
  have hinv : κ.Invariant ν := twoStateKernel_invariant hε hθ
  by_cases ha0 : 0 ≤ a
  · let a₀ : ℕ := a.toNat
    have ha₀_eq : (a₀ : ℤ) = a := Int.toNat_of_nonneg ha0
    let S : Set (ℕ → Bool) := {u | ∀ i : Fin (m + 1), u i = w i}
    have hS : MeasurableSet S := by
      rw [show S = ⋂ i : Fin (m + 1), (fun u : ℕ → Bool ↦ u i) ⁻¹' {w i} by ext; simp [S]]
      exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply (i : ℕ)) (measurableSet_singleton _)
    have hpre : {x : ℤ → Bool | ∀ i : Fin (m + 1), x (a + i) = w i} =
        ((shift Bool)^[a₀] ∘ posProj) ⁻¹' S := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, S,
        shift_iterate_apply, posProj]
      refine forall_congr' fun i ↦ ?_
      rw [show ((i + a₀ : ℕ) : ℤ) = a + (i : ℤ) by push_cast [ha₀_eq]; ring]
    have hmp : (markovChainLaw ν κ).map (shift Bool)^[a₀] = markovChainLaw ν κ :=
      (hinv.measurePreserving_shift_markovChainLaw.iterate a₀).map_eq
    have hL : twoSidedCondSLaw hε hθ {x : ℤ → Bool | ∀ i : Fin (m + 1), x (a + i) = w i} =
        markovChainLaw ν κ S := by
      rw [hpre, ← Measure.map_apply ((measurable_shift_iterate a₀).comp measurable_posProj) hS,
        ← Measure.map_map (measurable_shift_iterate a₀) measurable_posProj,
        twoSidedCondSLaw_map_posProj, hmp]
    have hpref : S = (fun (u : ℕ → Bool) (i : Fin (m + 1)) ↦ u i.1) ⁻¹' {w} := by
      ext u; simp [S, funext_iff]
    rw [hL, hpref, ← Measure.map_apply (Measurable.of_eval fun i : Fin (m + 1) ↦
        measurable_pi_apply i.1) (measurableSet_singleton w)]
    exact markovChainLaw_map_prefix_apply_singleton ν κ m w
  · have ha_neg : a < 0 := not_le.mp ha0
    by_cases ham : a + m ≤ 0
    · let b : ℕ := (-a).toNat
      have hb_eq : (b : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      have hmb : m ≤ b := by omega
      let d : ℕ := b - m
      let wRev : Fin (m + 1) → Bool := fun j ↦ w j.rev
      let S : Set (ℕ → Bool) := {v | ∀ j : Fin (m + 1), v j = wRev j}
      have hS : MeasurableSet S := by
        rw [show S = ⋂ j : Fin (m + 1), (fun v : ℕ → Bool ↦ v j) ⁻¹' {wRev j} by ext; simp [S]]
        exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply (j : ℕ)) (measurableSet_singleton _)
      have hpre : {x : ℤ → Bool | ∀ i : Fin (m + 1), x (a + i) = w i} =
          ((shift Bool)^[d] ∘ negProj) ⁻¹' S := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, S,
          shift_iterate_apply, negProj]
        constructor
        · intro hx j
          have heq : -((j + d : ℕ) : ℤ) = a + (j.rev : ℤ) := by
            simp only [Fin.val_rev]; omega
          rw [heq]
          exact hx j.rev
        · intro hx i
          have heq : -((i.rev + d : ℕ) : ℤ) = a + (i : ℤ) := by
            simp only [Fin.val_rev]; omega
          have hxi := hx i.rev
          rw [heq] at hxi
          simpa [wRev] using hxi
      have hmp : (markovChainLaw ν κ).map (shift Bool)^[d] = markovChainLaw ν κ :=
        (hinv.measurePreserving_shift_markovChainLaw.iterate d).map_eq
      have hL : twoSidedCondSLaw hε hθ {x : ℤ → Bool | ∀ i : Fin (m + 1), x (a + i) = w i} =
          markovChainLaw ν κ S := by
        rw [hpre, ← Measure.map_apply ((measurable_shift_iterate d).comp measurable_negProj) hS,
          ← Measure.map_map (measurable_shift_iterate d) measurable_negProj,
          twoSidedCondSLaw_map_negProj, hmp]
      have hpref : S = (fun (v : ℕ → Bool) (j : Fin (m + 1)) ↦ v j.1) ⁻¹' {wRev} := by
        ext v; simp [S, funext_iff]
      rw [hL, hpref, ← Measure.map_apply (Measurable.of_eval fun j : Fin (m + 1) ↦
          measurable_pi_apply j.1) (measurableSet_singleton wRev),
        markovChainLaw_map_prefix_apply_singleton ν κ m wRev]
      exact reversible_prefix_prod_eq (twoStateKernel_flux_symm hε hθ) m w
    · have ham_pos : 0 < a + m := not_le.mp ham
      let k₀ : ℕ := (-a).toNat
      have hk₀_eq : (k₀ : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      have hk₀_pos : 1 ≤ k₀ := by omega
      have hk₀_lt : k₀ < m := by omega
      let k₁ : ℕ := m - k₀
      have hk₁_pos : 1 ≤ k₁ := by omega
      have hmk : k₀ + k₁ = m := by omega
      let wPos : Fin (k₁ + 1) → Bool := fun r ↦ w ⟨k₀ + r, by omega⟩
      let wNeg : Fin (k₀ + 1) → Bool := fun s ↦ w ⟨k₀ - s, by omega⟩
      let E : Set (ℤ → Bool) := {x | ∀ i : Fin (m + 1), x (a + i) = w i}
      have hEm : MeasurableSet E := by
        rw [show E = ⋂ i : Fin (m + 1), (fun x : ℤ → Bool ↦ x (a + i)) ⁻¹' {w i} by ext; simp [E]]
        exact MeasurableSet.iInter fun i ↦
          (measurable_pi_apply (a + (i : ℤ))) (measurableSet_singleton _)
      let SP : Set (ℕ → Bool) := {u | ∀ r : Fin (k₁ + 1), u r = wPos r}
      let SN : Set (ℕ → Bool) := {v | ∀ s : Fin (k₀ + 1), v s = wNeg s}
      have hSP : MeasurableSet SP := by
        rw [show SP = ⋂ r : Fin (k₁ + 1), (fun u : ℕ → Bool ↦ u r) ⁻¹' {wPos r} by
          ext; simp [SP]]
        exact MeasurableSet.iInter fun r ↦ (measurable_pi_apply (r : ℕ)) (measurableSet_singleton _)
      have hSN : MeasurableSet SN := by
        rw [show SN = ⋂ s : Fin (k₀ + 1), (fun v : ℕ → Bool ↦ v s) ⁻¹' {wNeg s} by
          ext; simp [SN]]
        exact MeasurableSet.iInter fun s ↦ (measurable_pi_apply (s : ℕ)) (measurableSet_singleton _)
      have hae_pre : spliceTwoSided ⁻¹' E =ᵐ[twoStatePairLaw hε hθ] SP ×ˢ SN := by
        filter_upwards [ae_fst_zero_eq_snd_zero hε hθ] with p hp
        simp only [Set.mem_preimage, Set.mem_prod, E, SP, SN, Set.mem_ofPred_eq]
        constructor
        · intro h
          refine ⟨fun r ↦ ?_, fun s ↦ ?_⟩
          · have hi := h ⟨k₀ + r, by omega⟩
            have hidx : a + ((⟨k₀ + r, by omega⟩ : Fin (m + 1)) : ℤ) = (r : ℤ) := by
              simp; omega
            rw [spliceTwoSided, hidx] at hi
            simpa [wPos] using hi
          · have hi := h ⟨k₀ - s, by omega⟩
            by_cases hs0 : (s : ℕ) = 0
            · have hs_eq : s = 0 := Fin.ext hs0
              subst hs_eq
              have heq0 : a + ((⟨k₀ - (0 : Fin (k₀ + 1)), by omega⟩ : Fin (m + 1)) : ℤ) = 0 := by
                simp; omega
              rw [heq0] at hi
              simpa [spliceTwoSided, hp, wNeg] using hi
            · have hidx : a + ((⟨k₀ - s, by omega⟩ : Fin (m + 1)) : ℤ) = -(s : ℤ) := by
                simp; omega
              have hlt0 : ¬ (0 : ℤ) ≤ -(s : ℤ) := by omega
              have hto : (-(-(s : ℤ))).toNat = (s : ℕ) := by omega
              rw [spliceTwoSided, hidx, ite_eq_right hlt0, hto] at hi
              simpa [wNeg] using hi
        · rintro ⟨h1, h2⟩ i
          by_cases hi : k₀ ≤ (i : ℕ)
          · have h0le : (0 : ℤ) ≤ a + (i : ℤ) := by omega
            have hto : (a + (i : ℤ)).toNat = (i : ℕ) - k₀ := by omega
            let r : Fin (k₁ + 1) := ⟨(i : ℕ) - k₀, by omega⟩
            have hr := h1 r
            have hidx : (⟨k₀ + r, by omega⟩ : Fin (m + 1)) = i := by ext; simp [r]; omega
            simpa [spliceTwoSided, h0le, hto, wPos, hidx] using hr
          · have hk₀i : (i : ℕ) < k₀ := not_le.mp hi
            let s : Fin (k₀ + 1) := ⟨k₀ - (i : ℕ), by omega⟩
            have hs := h2 s
            have hlt0 : ¬ (0 : ℤ) ≤ a + (i : ℤ) := by omega
            have hto : (-(a + (i : ℤ))).toNat = (s : ℕ) := by simp [s]; omega
            have hidx : (⟨k₀ - s, by omega⟩ : Fin (m + 1)) = i := by ext; simp [s]; omega
            rw [spliceTwoSided, ite_eq_right hlt0, hto]
            simpa [wNeg, hidx] using hs
      rw [twoSidedCondSLaw, Measure.map_apply measurable_spliceTwoSided hEm,
        measure_congr hae_pre, twoStatePairLaw,
        Measure.bind_apply (hSP.prod hSN) (Kernel.aemeasurable _)]
      let K := κ.markovChainKernel
      have hprod_eval : ∀ x₀ : Bool,
          (K ×ₖ K) x₀ (SP ×ˢ SN) =
            ({w ⟨k₀, by omega⟩} : Set Bool).indicator (fun _ ↦
              (∏ r : Fin k₁, κ (wPos r.castSucc) {wPos r.succ}) *
                ∏ s : Fin k₀, κ (wNeg s.castSucc) {wNeg s.succ}) x₀ := by
        intro x₀
        rw [Kernel.prod_apply_prod]
        have hSP_pref : SP = (fun (u : ℕ → Bool) (r : Fin (k₁ + 1)) ↦ u r.1) ⁻¹' {wPos} := by
          ext u; simp [SP, funext_iff]
        have hSN_pref : SN = (fun (v : ℕ → Bool) (s : Fin (k₀ + 1)) ↦ v s.1) ⁻¹' {wNeg} := by
          ext v; simp [SN, funext_iff]
        have hK1 : K x₀ SP =
            (Measure.dirac x₀) {wPos 0} * ∏ r : Fin k₁, κ (wPos r.castSucc) {wPos r.succ} := by
          rw [hSP_pref, ← Measure.map_apply (Measurable.of_eval fun r : Fin (k₁ + 1) ↦
              measurable_pi_apply r.1) (measurableSet_singleton wPos)]
          dsimp only [K]
          rw [Kernel.markovChainKernel_apply]
          exact markovChainLaw_map_prefix_apply_singleton (Measure.dirac x₀) κ k₁ wPos
        have hK2 : K x₀ SN =
            (Measure.dirac x₀) {wNeg 0} * ∏ s : Fin k₀, κ (wNeg s.castSucc) {wNeg s.succ} := by
          rw [hSN_pref, ← Measure.map_apply (Measurable.of_eval fun s : Fin (k₀ + 1) ↦
              measurable_pi_apply s.1) (measurableSet_singleton wNeg)]
          dsimp only [K]
          rw [Kernel.markovChainKernel_apply]
          exact markovChainLaw_map_prefix_apply_singleton (Measure.dirac x₀) κ k₀ wNeg
        change K x₀ SP * K x₀ SN = _
        rw [hK1, hK2]
        have hw0 : wPos 0 = w ⟨k₀, by omega⟩ := by simp [wPos]
        have hw0' : wNeg 0 = w ⟨k₀, by omega⟩ := by simp [wNeg]
        rw [hw0, hw0']
        by_cases hx : x₀ = w ⟨k₀, by omega⟩
        · rw [← hx, Measure.dirac_apply_of_mem (Set.mem_singleton x₀), one_mul, one_mul,
            Set.indicator_of_mem (Set.mem_singleton x₀)]
        · rw [Measure.dirac_apply' _ (measurableSet_singleton _),
            Set.indicator_of_notMem hx, zero_mul, zero_mul, Set.indicator_of_notMem hx]
      change ∫⁻ x₀, (K ×ₖ K) x₀ (SP ×ˢ SN) ∂ν = _
      rw [lintegral_congr fun x₀ ↦ hprod_eval x₀,
        lintegral_indicator (measurableSet_singleton _), setLIntegral_const]
      have hneg_rev : ν {w ⟨k₀, by omega⟩} *
            ∏ s : Fin k₀, κ (wNeg s.castSucc) {wNeg s.succ} =
          ν {w 0} * ∏ s : Fin k₀, κ (w ⟨s, by omega⟩) {w ⟨s + 1, by omega⟩} := by
        let u : Fin (k₀ + 1) → Bool := fun j ↦ w ⟨j, by omega⟩
        have hrev_u := reversible_prefix_prod_eq (twoStateKernel_flux_symm hε hθ) k₀ u
        have huRev : ∀ j : Fin (k₀ + 1), u j.rev = wNeg j := fun j ↦ by
          simp only [u, wNeg, Fin.val_rev]
          congr 1; ext; dsimp; omega
        have h0 : u (0 : Fin (k₀ + 1)).rev = w ⟨k₀, by omega⟩ := by
          rw [huRev]; simp [wNeg]
        have hu0 : u 0 = w 0 := rfl
        have hprodL : ∏ s : Fin k₀, κ (u s.castSucc.rev) {u s.succ.rev} =
            ∏ s : Fin k₀, κ (wNeg s.castSucc) {wNeg s.succ} :=
          Finset.prod_congr rfl fun s _ ↦ by rw [huRev, huRev]
        have hprodR : ∏ s : Fin k₀, κ (u s.castSucc) {u s.succ} =
            ∏ s : Fin k₀, κ (w ⟨s, by omega⟩) {w ⟨s + 1, by omega⟩} :=
          Finset.prod_congr rfl fun s _ ↦ rfl
        rw [h0, hu0, hprodL, hprodR] at hrev_u
        exact hrev_u
      have hcombine : (∏ s : Fin k₀, κ (w ⟨s, by omega⟩) {w ⟨s + 1, by omega⟩}) *
            (∏ r : Fin k₁, κ (wPos r.castSucc) {wPos r.succ}) =
          ∏ i : Fin m, κ (w i.castSucc) {w i.succ} := by
        let e : Fin (k₀ + k₁) ≃ Fin m := finCongr hmk
        rw [← Fintype.prod_equiv e (fun x ↦ κ (w (e x).castSucc) {w (e x).succ})
          (fun i ↦ κ (w i.castSucc) {w i.succ}) (fun _ ↦ rfl), Fin.prod_univ_add]
        congr 1
      calc
        ((∏ r : Fin k₁, κ (wPos r.castSucc) {wPos r.succ}) *
            ∏ s : Fin k₀, κ (wNeg s.castSucc) {wNeg s.succ}) * ν {w ⟨k₀, by omega⟩}
          = (ν {w ⟨k₀, by omega⟩} * ∏ s : Fin k₀, κ (wNeg s.castSucc) {wNeg s.succ}) *
              ∏ r : Fin k₁, κ (wPos r.castSucc) {wPos r.succ} := by ring
        _ = (ν {w 0} * ∏ s : Fin k₀, κ (w ⟨s, by omega⟩) {w ⟨s + 1, by omega⟩}) *
              ∏ r : Fin k₁, κ (wPos r.castSucc) {wPos r.succ} := by rw [hneg_rev]
        _ = ν {w 0} * ((∏ s : Fin k₀, κ (w ⟨s, by omega⟩) {w ⟨s + 1, by omega⟩}) *
              ∏ r : Fin k₁, κ (wPos r.castSucc) {wPos r.succ}) := mul_assoc _ _ _
        _ = ν {w 0} * ∏ i : Fin m, κ (w i.castSucc) {w i.succ} := by rw [hcombine]

private lemma isStrictlyStationary_coord_twoSidedCondSLaw {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    IsStrictlyStationary (fun k (w : ℤ → Bool) ↦ w k) (twoSidedCondSLaw hε hθ) := by
  rw [isStrictlyStationary_iff_fin]
  refine ⟨fun k ↦ measurable_pi_apply k, fun s n t ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    refine Measure.ext_of_singleton fun w ↦ ?_
    have hw : ({w} : Set (Fin 0 → Bool)) = Set.univ := by
      ext u; simp [Subsingleton.elim u w]
    rw [hw, Measure.map_apply (Measurable.of_eval fun i ↦ i.elim0) MeasurableSet.univ,
      Measure.map_apply (Measurable.of_eval fun i ↦ i.elim0) MeasurableSet.univ,
      Set.preimage_univ, Set.preimage_univ]
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    let a : ℤ := Finset.univ.inf' hne t
    let b : ℤ := Finset.univ.sup' hne t
    have hab : a ≤ b :=
      le_trans (Finset.inf'_le t hne.choose_spec) (Finset.le_sup' t hne.choose_spec)
    let m : ℕ := (b - a).toNat
    have hm_eq : a + m = b := by dsimp [m]; omega
    have hmap_int : (twoSidedCondSLaw hε hθ).map (fun x (j : Fin (m + 1)) ↦ x (a + s + j)) =
        (twoSidedCondSLaw hε hθ).map (fun x (j : Fin (m + 1)) ↦ x (a + j)) := by
      refine Measure.ext_of_singleton fun w ↦ ?_
      rw [Measure.map_apply (Measurable.of_eval fun j ↦ measurable_pi_apply _)
          (measurableSet_singleton w),
        Measure.map_apply (Measurable.of_eval fun j ↦ measurable_pi_apply _)
          (measurableSet_singleton w)]
      have hp1 : (fun (x : ℤ → Bool) (j : Fin (m + 1)) ↦ x (a + s + j)) ⁻¹' {w} =
          {x | ∀ j : Fin (m + 1), x ((a + s) + j) = w j} := by
        ext x; simp [funext_iff]
      have hp2 : (fun (x : ℤ → Bool) (j : Fin (m + 1)) ↦ x (a + j)) ⁻¹' {w} =
          {x | ∀ j : Fin (m + 1), x (a + j) = w j} := by
        ext x; simp [funext_iff]
      rw [hp1, hp2, twoSidedCondSLaw_interval_singleton hε hθ (a + s) m w,
        twoSidedCondSLaw_interval_singleton hε hθ a m w]
    let g : (Fin (m + 1) → Bool) → (Fin n → Bool) := fun u i ↦
      u ⟨(t i - a).toNat, by
        have hlo : a ≤ t i := Finset.inf'_le t (Finset.mem_univ i)
        have hhi : t i ≤ b := Finset.le_sup' t (Finset.mem_univ i)
        omega⟩
    have hg : Measurable g := Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hc1 : (fun (x : ℤ → Bool) (i : Fin n) ↦ x (t i + s)) =
        g ∘ (fun (x : ℤ → Bool) (j : Fin (m + 1)) ↦ x (a + s + j)) := by
      ext x i
      have hlo : a ≤ t i := Finset.inf'_le t (Finset.mem_univ i)
      have heq : a + s + (((t i - a).toNat : ℕ) : ℤ) = t i + s := by omega
      dsimp only [g, Function.comp_apply]
      rw [heq]
    have hc2 : (fun (x : ℤ → Bool) (i : Fin n) ↦ x (t i)) =
        g ∘ (fun (x : ℤ → Bool) (j : Fin (m + 1)) ↦ x (a + j)) := by
      ext x i
      have hlo : a ≤ t i := Finset.inf'_le t (Finset.mem_univ i)
      have heq : a + (((t i - a).toNat : ℕ) : ℤ) = t i := by omega
      dsimp only [g, Function.comp_apply]
      rw [heq]
    rw [hc1, hc2, ← Measure.map_map hg (Measurable.of_eval fun j ↦ measurable_pi_apply _),
      ← Measure.map_map hg (Measurable.of_eval fun j ↦ measurable_pi_apply _), hmap_int]

private lemma comap_le_of_eval {Ω ι : Type*} {α : ι → Type*} (m : MeasurableSpace Ω)
    [∀ i, MeasurableSpace (α i)] (f : Ω → ∀ i, α i)
    (hf : ∀ i, Measurable[m] (fun ω ↦ f ω i)) :
    MeasurableSpace.comap f inferInstance ≤ m :=
  @Measurable.comap_le Ω (∀ i, α i) m inferInstance f
    ((@measurable_pi_iff Ω ι α m _ f).mpr hf)

private lemma isMarkovChain_coord_twoSidedCondSLaw {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    IsMarkovChain (fun k (w : ℤ → Bool) ↦ w k) (twoSidedCondSLaw hε hθ) := by
  let W : ℤ → (ℤ → Bool) → Bool := fun k w ↦ w k
  have hstat := isStrictlyStationary_coord_twoSidedCondSLaw hε hθ
  rw [isMarkovChain_iff_timeZero_of_stationary hstat]
  let ν := (twoStatePMF hε).toMeasure
  let κ : Kernel Bool Bool := twoStateKernel hε hθ
  let K := κ.markovChainKernel
  have hfut_le : MeasurableSpace.comap posProj inferInstance ≤ futureSigma W 0 :=
    comap_le_of_eval (futureSigma W 0) posProj fun n ↦
      ProbabilityTheory.measurable_futureSigma_of_le W (Int.natCast_nonneg n)
  have hfut0 : futureSigma W 0 = MeasurableSpace.comap posProj inferInstance := by
    refine le_antisymm ?_ hfut_le
    rw [futureSigma_eq_iSup]
    refine iSup₂_le fun k hk ↦ ?_
    have hk_eq : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
    have hc : W k = (fun u : ℕ → Bool ↦ u k.toNat) ∘ posProj := by
      ext w; dsimp only [W, posProj, Function.comp_apply]; rw [← hk_eq]
    rw [rvSigma_def, hc, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply k.toNat).comap_le
  have hpast_le : MeasurableSpace.comap negProj inferInstance ≤ pastSigma W 0 :=
    comap_le_of_eval (pastSigma W 0) negProj fun n ↦
      ProbabilityTheory.measurable_pastSigma_of_le W (by omega : -(n : ℤ) ≤ 0)
  have hpast0 : pastSigma W 0 = MeasurableSpace.comap negProj inferInstance := by
    refine le_antisymm ?_ hpast_le
    rw [pastSigma_eq_iSup]
    refine iSup₂_le fun k hk ↦ ?_
    have hk_eq : k = -((-k).toNat : ℤ) := by omega
    have hc : W k = (fun v : ℕ → Bool ↦ v (-k).toNat) ∘ negProj := by
      ext w; dsimp only [W, negProj, Function.comp_apply]; rw [← hk_eq]
    rw [rvSigma_def, hc, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (-k).toNat).comap_le
  intro B hB
  rw [hfut0] at hB
  rcases hB with ⟨B_pos, hB_pos, rfl⟩
  have hB_meas : MeasurableSet (posProj ⁻¹' B_pos) := hB_pos.preimage measurable_posProj
  let g : Bool → ℝ := fun x₀ ↦ (K x₀).real B_pos
  have hg_meas : Measurable g := measurable_of_countable g
  have hg_sm : StronglyMeasurable[rvSigma (W 0)] (g ∘ W 0) :=
    (hg_meas.comp (measurable_rvSigma (W 0))).stronglyMeasurable
  have hg_int : Integrable (g ∘ W 0) (twoSidedCondSLaw hε hθ) :=
    Integrable.of_bound (hg_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable 1
      (ae_of_all _ fun w ↦ by
        dsimp only [Function.comp_apply, g]
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le)
  have hB_int : Integrable ((posProj ⁻¹' B_pos).indicator (1 : (ℤ → Bool) → ℝ))
      (twoSidedCondSLaw hε hθ) :=
    (integrable_const (1 : ℝ)).indicator hB_meas
  have hset : ∀ A : Set (ℤ → Bool), MeasurableSet[pastSigma W 0] A →
      ∫ w in A, (g ∘ W 0) w ∂(twoSidedCondSLaw hε hθ) =
        ∫ w in A, (posProj ⁻¹' B_pos).indicator (1 : (ℤ → Bool) → ℝ) w
          ∂(twoSidedCondSLaw hε hθ) := by
    intro A hA
    rw [hpast0] at hA
    rcases hA with ⟨A_neg, hA_neg, rfl⟩
    have hA_meas : MeasurableSet (negProj ⁻¹' A_neg) := hA_neg.preimage measurable_negProj
    have haeA : spliceTwoSided ⁻¹' (negProj ⁻¹' A_neg) =ᵐ[twoStatePairLaw hε hθ]
        Set.univ ×ˢ A_neg := by
      filter_upwards [ae_fst_zero_eq_snd_zero hε hθ] with p hp
      have hneg_eq : negProj (spliceTwoSided p) = p.2 := by
        ext n
        by_cases hn : n = 0
        · subst hn; simpa [negProj, spliceTwoSided] using hp
        · have hlt : ¬ (0 : ℤ) ≤ -(n : ℤ) := by omega
          have hto : (-(-(n : ℤ))).toNat = n := by omega
          change negProj (spliceTwoSided p) n = p.2 n
          rw [negProj, spliceTwoSided, ite_eq_right hlt, hto]
      simp [Set.mem_preimage, hneg_eq]
    have hpreB : spliceTwoSided ⁻¹' (posProj ⁻¹' B_pos) = B_pos ×ˢ Set.univ := by
      ext p
      have hpos_eq : posProj (spliceTwoSided p) = p.1 := congrFun posProj_comp_splice p
      simp [Set.mem_preimage, hpos_eq]
    have haeAB :
        spliceTwoSided ⁻¹' (negProj ⁻¹' A_neg ∩ posProj ⁻¹' B_pos) =ᵐ[twoStatePairLaw hε hθ]
          B_pos ×ˢ A_neg := by
      rw [Set.preimage_inter, hpreB]
      filter_upwards [haeA] with p hp
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, true_and,
        Set.mem_preimage] at hp ⊢
      rw [hp, and_comm]
    let G : Bool → ℝ≥0∞ := fun x₀ ↦ K x₀ B_pos
    have hG_eq : ∀ x₀ : Bool, ENNReal.ofReal (g x₀) = G x₀ := fun x₀ ↦
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    have hlin_L : ∫⁻ w in negProj ⁻¹' A_neg, ENNReal.ofReal ((g ∘ W 0) w)
          ∂(twoSidedCondSLaw hε hθ) =
        ∫⁻ x₀, K x₀ B_pos * K x₀ A_neg ∂ν := by
      have hmG : Measurable fun w : ℤ → Bool ↦ ENNReal.ofReal ((g ∘ W 0) w) :=
        (measurable_of_countable (fun b : Bool ↦ ENNReal.ofReal (g b))).comp
          (measurable_pi_apply (0 : ℤ))
      rw [twoSidedCondSLaw, setLIntegral_map hA_meas hmG measurable_spliceTwoSided]
      have hsp0 : ∀ p : (ℕ → Bool) × (ℕ → Bool),
          ENNReal.ofReal ((g ∘ W 0) (spliceTwoSided p)) = G (p.1 0) := fun p ↦ by
        simp only [Function.comp_apply, W, spliceTwoSided, le_refl, ↓reduceIte, Int.toNat_zero]
        exact hG_eq (p.1 0)
      simp_rw [hsp0]
      have hm_ind : Measurable
          ((Set.univ ×ˢ A_neg).indicator (fun q : (ℕ → Bool) × (ℕ → Bool) ↦ G (q.1 0))) :=
        ((measurable_of_countable G).comp
          ((measurable_pi_apply (0 : ℕ)).comp measurable_fst)).indicator
            (MeasurableSet.univ.prod hA_neg)
      rw [setLIntegral_congr haeA, ← lintegral_indicator (MeasurableSet.univ.prod hA_neg),
        twoStatePairLaw, Measure.lintegral_bind (Kernel.aemeasurable _) hm_ind.aemeasurable]
      refine lintegral_congr fun x₀ ↦ ?_
      have hae_x₀ : ∀ᵐ p ∂(K ×ₖ K) x₀, p.1 0 = x₀ := by
        rw [ae_iff]
        have heq : {p : (ℕ → Bool) × (ℕ → Bool) | ¬ p.1 0 = x₀} =
            {u : ℕ → Bool | u 0 ≠ x₀} ×ˢ (Set.univ : Set (ℕ → Bool)) := by
          ext p; simp
        rw [heq, Kernel.prod_apply_prod]
        have hae0 : ∀ᵐ u ∂K x₀, u 0 = x₀ := by
          simpa [K, Kernel.markovChainKernel_apply] using
            markovChainLaw_dirac_ae_apply_zero κ x₀
        rw [ae_iff.mp hae0, zero_mul]
      have hcon : (fun p : (ℕ → Bool) × (ℕ → Bool) ↦
          ((Set.univ : Set (ℕ → Bool)) ×ˢ A_neg).indicator
            (fun q : (ℕ → Bool) × (ℕ → Bool) ↦ G (q.1 0)) p) =ᵐ[(K ×ₖ K) x₀]
          ((Set.univ : Set (ℕ → Bool)) ×ˢ A_neg).indicator (fun _ ↦ G x₀) := by
        filter_upwards [hae_x₀] with p hp
        by_cases hmem : p ∈ (Set.univ : Set (ℕ → Bool)) ×ˢ A_neg
        · simp [hmem, hp]
        · simp [hmem]
      rw [lintegral_congr_ae hcon, lintegral_indicator (MeasurableSet.univ.prod hA_neg),
        setLIntegral_const, Kernel.prod_apply_prod, measure_univ, one_mul]
    have hlin_R : twoSidedCondSLaw hε hθ (negProj ⁻¹' A_neg ∩ posProj ⁻¹' B_pos) =
        ∫⁻ x₀, K x₀ B_pos * K x₀ A_neg ∂ν := by
      rw [twoSidedCondSLaw, Measure.map_apply measurable_spliceTwoSided (hA_meas.inter hB_meas),
        measure_congr haeAB, twoStatePairLaw,
        Measure.bind_apply (hB_pos.prod hA_neg) (Kernel.aemeasurable _)]
      refine lintegral_congr fun x₀ ↦ ?_
      exact Kernel.prod_apply_prod
    have hL_real : ∫ w in negProj ⁻¹' A_neg, (g ∘ W 0) w ∂(twoSidedCondSLaw hε hθ) =
        (∫⁻ w in negProj ⁻¹' A_neg, ENNReal.ofReal ((g ∘ W 0) w)
          ∂(twoSidedCondSLaw hε hθ)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w ↦ measureReal_nonneg)
        ((hg_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable)
    have hR_real : ∫ w in negProj ⁻¹' A_neg,
          (posProj ⁻¹' B_pos).indicator (1 : (ℤ → Bool) → ℝ) w ∂(twoSidedCondSLaw hε hθ) =
        (twoSidedCondSLaw hε hθ (negProj ⁻¹' A_neg ∩ posProj ⁻¹' B_pos)).toReal := by
      rw [setIntegral_indicator hB_meas]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
      rfl
    rw [hL_real, hR_real, hlin_L, hlin_R]
  have hpast_meas_le :=
    ProbabilityTheory.pastSigma_le (fun k ↦ measurable_pi_apply k : ∀ k : ℤ, Measurable (W k)) 0
  have hrv_le := rvSigma_le (measurable_pi_apply (0 : ℤ) : Measurable (W 0))
  have hrv_past : rvSigma (W 0) ≤ pastSigma W 0 := rvSigma_le_pastSigma W le_rfl
  exact (ae_eq_condExp_of_forall_setIntegral_eq hpast_meas_le hB_int
    (fun _ _ _ ↦ hg_int.integrableOn)
    (fun A hA _ ↦ hset A hA) (hg_sm.mono hrv_past).aestronglyMeasurable).symm.trans
    (ae_eq_condExp_of_forall_setIntegral_eq hrv_le hB_int (fun _ _ _ ↦ hg_int.integrableOn)
      (fun A hA _ ↦ hset A (hrv_past A hA)) hg_sm.aestronglyMeasurable)

/-- The canonical process `k ↦ boolToReal (w k)` under `twoSidedCondSLaw hε hθ` satisfies
Condition $\mathcal{S}(\varepsilon, \theta)$. -/
theorem satisfiesCondS_twoSidedCondSLaw {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    SatisfiesCondS (fun k (w : ℤ → Bool) ↦ boolToReal (w k)) (twoSidedCondSLaw hε hθ) ε θ := by
  let W : ℤ → (ℤ → Bool) → Bool := fun k w ↦ w k
  let X : ℤ → (ℤ → Bool) → ℝ := fun k w ↦ boolToReal (w k)
  have hW_stat := isStrictlyStationary_coord_twoSidedCondSLaw hε hθ
  have hW_mc := isMarkovChain_coord_twoSidedCondSLaw hε hθ
  have hX_stat : IsStrictlyStationary X (twoSidedCondSLaw hε hθ) :=
    hW_stat.comp measurable_boolToReal
  have hrv_eq : ∀ k : ℤ, rvSigma (X k) = rvSigma (W k) := by
    intro k
    refine le_antisymm ?_ ?_
    · rw [rvSigma_def, show X k = boolToReal ∘ W k from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_boolToReal.comap_le
    · let f : ℝ → Bool := fun x ↦ if x = 1 then true else false
      have hf : Measurable f :=
        Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
      have hc : W k = f ∘ X k := by
        ext w; cases hw : w k <;> simp [W, X, boolToReal, f, hw]
      rw [rvSigma_def, hc, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hf.comap_le
  have hpast_eq : ∀ t : ℤ, pastSigma X t = pastSigma W t := fun t ↦ by
    simp_rw [pastSigma_eq_iSup, hrv_eq]
  have hfut_eq : ∀ t : ℤ, futureSigma X t = futureSigma W t := fun t ↦ by
    simp_rw [futureSigma_eq_iSup, hrv_eq]
  have hX_mc : IsMarkovChain X (twoSidedCondSLaw hε hθ) := by
    refine ⟨fun k ↦ measurable_boolToReal.comp (measurable_pi_apply k), fun t B hB ↦ ?_⟩
    rw [hfut_eq] at hB
    rw [hpast_eq, hrv_eq]
    exact hW_mc.2 t B hB
  have hmarg : (twoSidedCondSLaw hε hθ).real {w | X 0 w = 0} = 1 - ε ∧
      (twoSidedCondSLaw hε hθ).real {w | X 0 w = 1} = ε := by
    have hsingle : ∀ b : Bool,
        twoSidedCondSLaw hε hθ {w | w 0 = b} = (twoStatePMF hε).toMeasure {b} := by
      intro b
      have hset : {w : ℤ → Bool | w 0 = b} = {w | ∀ i : Fin 1, w (0 + i) = b} := by
        ext w; simp
      rw [hset, twoSidedCondSLaw_interval_singleton hε hθ 0 0 (fun _ ↦ b), Fin.prod_univ_zero,
        mul_one]
    have hs0 : {w : ℤ → Bool | X 0 w = 0} = {w | w 0 = false} := by
      ext w; cases hw : w 0 <;> simp [X, boolToReal, hw]
    have hs1 : {w : ℤ → Bool | X 0 w = 1} = {w | w 0 = true} := by
      ext w; cases hw : w 0 <;> simp [X, boolToReal, hw]
    rw [hs0, hs1, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      hsingle false, hsingle true,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
      twoStatePMF_apply_false hε, twoStatePMF_apply_true hε,
      ENNReal.toReal_ofReal (by linarith [hε.2]), ENNReal.toReal_ofReal hε.1.le]
    exact ⟨rfl, rfl⟩
  have htrans : ∀ i j : Fin 2,
      (twoSidedCondSLaw hε hθ).real {w | X 0 w = (i : ℝ) ∧ X 1 w = (j : ℝ)} /
          (twoSidedCondSLaw hε hθ).real {w | X 0 w = (i : ℝ)} =
        transProbMatrix ε θ i j := by
    intro i j
    let u : Fin 2 → Bool := ![fin2ToBool i, fin2ToBool j]
    have hset : {w : ℤ → Bool | X 0 w = (i : ℝ) ∧ X 1 w = (j : ℝ)} =
        {w | ∀ k : Fin 2, w (0 + k) = u k} := by
      ext w
      simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, zero_add, u,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      change (boolToReal (w 0) = (i : ℝ) ∧ boolToReal (w 1) = (j : ℝ)) ↔
        (w 0 = fin2ToBool i ∧ w 1 = fin2ToBool j)
      rw [boolToReal_eq_cast_iff, boolToReal_eq_cast_iff]
    have hpair := twoSidedCondSLaw_interval_singleton hε hθ 0 1 u
    rw [Fin.prod_univ_one] at hpair
    have hval : twoSidedCondSLaw hε hθ {w | X 0 w = (i : ℝ) ∧ X 1 w = (j : ℝ)} =
        (twoStatePMF hε).toMeasure {fin2ToBool i} *
          twoStateKernel hε hθ (fin2ToBool i) {fin2ToBool j} := by
      rw [hset, hpair]
      simp [u]
    have h1ε_nn : 0 ≤ 1 - ε := by linarith [hε.2]
    have hmarg_i : (twoSidedCondSLaw hε hθ).real {w | X 0 w = (i : ℝ)} =
        ((twoStatePMF hε).toMeasure {fin2ToBool i}).toReal := by
      rcases fin_two_eq i with rfl | rfl
      · have h0 : fin2ToBool 0 = false := rfl
        have hc0 : ((0 : Fin 2) : ℝ) = 0 := by simp
        rw [hc0, hmarg.1, h0, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false),
          twoStatePMF_apply_false hε, ENNReal.toReal_ofReal h1ε_nn]
      · have h1 : fin2ToBool 1 = true := rfl
        have hc1 : ((1 : Fin 2) : ℝ) = 1 := by simp
        rw [hc1, hmarg.2, h1, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
          twoStatePMF_apply_true hε, ENNReal.toReal_ofReal hε.1.le]
    have hne : ((twoStatePMF hε).toMeasure {fin2ToBool i}).toReal ≠ 0 := by
      rw [← hmarg_i]
      rcases fin_two_eq i with rfl | rfl
      · simpa [hmarg.1] using (show 1 - ε ≠ 0 by linarith [hε.2])
      · simpa [hmarg.2] using hε.1.ne'
    have hstep_real : (twoStateKernel hε hθ (fin2ToBool i) {fin2ToBool j}).toReal =
        transProbMatrix ε θ i j := by
      have hkeq : twoStateKernel hε hθ (fin2ToBool i) {fin2ToBool j} =
          twoStateStepPMF hε hθ (fin2ToBool i) (fin2ToBool j) := by
        rw [twoStateKernel, Kernel.ofPMF_apply,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      rw [hkeq, twoStateStepPMF_apply, boolToFin2_fin2ToBool, boolToFin2_fin2ToBool,
        ENNReal.toReal_ofReal (transProbMatrix_pos hε hθ i j).le]
    rw [MeasureTheory.measureReal_def, hval, ENNReal.toReal_mul, hmarg_i, hstep_real,
      mul_div_cancel_left₀ _ hne]
  exact ⟨hX_stat, hX_mc, fun k w ↦ boolToReal_eq_zero_or_one (w k), hmarg, htrans⟩

/-- Every singleton trajectory has probability zero under `twoSidedCondSLaw hε hθ`. -/
instance nullSingletonClass_twoSidedCondSLaw {ε θ : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    NullSingletonClass (twoSidedCondSLaw hε hθ) := by
  refine ⟨fun w ↦ le_antisymm ?_ bot_le⟩
  let q : ℝ := max ((1 - ε) + ε * θ) (ε + (1 - ε) * θ)
  have h1ε_pos : 0 < 1 - ε := by linarith [hε.2]
  have hq_nn : 0 ≤ q := le_trans (by nlinarith [hε.1, hθ.1]) (le_max_left _ _)
  have hq_lt : q < 1 := max_lt (by nlinarith [hε.1, hθ.2]) (by nlinarith [h1ε_pos, hθ.2])
  have hbound : ∀ m : ℕ, twoSidedCondSLaw hε hθ {w} ≤ ENNReal.ofReal (q ^ m) := by
    intro m
    have hsub : ({w} : Set (ℤ → Bool)) ⊆ {x | ∀ i : Fin (m + 1), x (0 + (i : ℤ)) = w i} := by
      intro x hx i
      rw [Set.mem_singleton_iff.mp hx, zero_add]
    refine (measure_mono hsub).trans ?_
    rw [twoSidedCondSLaw_interval_singleton hε hθ 0 m (fun i : Fin (m + 1) ↦ w i)]
    calc
      (twoStatePMF hε).toMeasure {w 0} *
          ∏ i : Fin m, twoStateKernel hε hθ (w i.castSucc) {w i.succ}
        ≤ 1 * ∏ _i : Fin m, ENNReal.ofReal q := by
            refine mul_le_mul' prob_le_one (Finset.prod_le_prod fun i _ ↦ ?_)
            rw [twoStateKernel, Kernel.ofPMF_apply,
              PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
              twoStateStepPMF_apply]
            refine ENNReal.ofReal_le_ofReal ?_
            rcases fin_two_eq (boolToFin2 (w i.castSucc)) with h0 | h1 <;>
              rcases fin_two_eq (boolToFin2 (w i.succ)) with h0' | h1'
            · rw [h0, h0', transProbMatrix_zero_zero]; exact le_max_left _ _
            · rw [h0, h1', transProbMatrix_zero_one]
              exact (show ε - ε * θ ≤ (1 - ε) + ε * θ by
                nlinarith [hε.1, hε.2, hθ.1, hθ.2]).trans (le_max_left _ _)
            · rw [h1, h0', transProbMatrix_one_zero]
              exact (show (1 - ε) - (1 - ε) * θ ≤ (1 - ε) + ε * θ by
                nlinarith [hε.1, h1ε_pos, hθ.1]).trans (le_max_left _ _)
            · rw [h1, h1', transProbMatrix_one_one]; exact le_max_right _ _
      _ = ENNReal.ofReal (q ^ m) := by
            rw [one_mul, Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow hq_nn]
  have htend : Filter.Tendsto (fun m : ℕ ↦ ENNReal.ofReal (q ^ m)) Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt)
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hbound)

end CanonicalConstruction

end Papers.arxiv_2210_00355
