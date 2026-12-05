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

public import Papers.arxiv_2210_00355.MarkovMixing.Part4

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.TFAE

/-!
# Markov Mixing Coefficients, Reversibility, and Mixing Rate Equivalences

This module formalizes Setting 1.1 Part 5 and Theorem 1.2 of Richard C. Bradley's paper
*On some possible combinations of mixing rates for strictly stationary, reversible Markov chains*
(`arXiv:2210.00355`), proved under standard Lean axioms, building on and re-exporting
`Papers.arxiv_2210_00355.MarkovMixing.Part4` (and `Basic`).

## Main declarations

- `isReversible_iff_identDistrib_pair`, `IsReversible.identDistrib_pair`,
  `IsReversible.rhoMixingCoeff_eq_pow`, `isReversible_of_twoState_ae`, `IsTwoState.isReversible`:
  Setting 1.1 Part 5(A), Longla's identity, and automatic reversibility
  of two-state Markov chains.
- `tfae_mixing_rates_of_reversible_markov`: Theorem 1.2.

## Source correspondence

Corresponds to `main.tex` (lines 311–446):

- Setting 1.1 Part 4 (, –, re-exported from
  `Papers.arxiv_2210_00355.MarkovMixing.Part4`).
- Setting 1.1 Part 5.
- Theorem 1.2.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter
open scoped MeasureTheory ProbabilityTheory ENNReal Function

namespace Papers.arxiv_2210_00355

private lemma integral_mul_condExp_left {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {f g : Ω → ℝ}
    (hf_meas : Measurable[m] f) (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, f ω * g ω ∂P = ∫ ω, f ω * P[g | m] ω ∂P := by
  rw [← integral_condExp hm]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hf_meas.stronglyMeasurable
    (hf.integrable_mul hg) (hg.integrable one_le_two))

private lemma integral_mul_condExp_right {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {f g : Ω → ℝ} (hg_meas : Measurable[m] g) (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, f ω * g ω ∂P = ∫ ω, P[f | m] ω * g ω ∂P := by
  rw [← integral_condExp hm]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hg_meas.stronglyMeasurable
    (hf.integrable_mul hg) (hf.integrable one_le_two))


private lemma identDistrib_pair_shift {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hstat : IsStrictlyStationary X P) (j : ℤ) (n : ℕ) :
    ProbabilityTheory.IdentDistrib (fun ω ↦ (X j ω, X (j + (n : ℤ)) ω))
      (fun ω ↦ (X 0 ω, X (n : ℤ) ω)) P P := by
  have hpair := (isStrictlyStationary_iff_fin.mp hstat).2 j 2 ![0, (n : ℤ)]
  let φ : (Fin 2 → E) → E × E := fun y ↦ (y 0, y 1)
  have hφ : Measurable φ := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  refine ⟨((hstat.1 j).prodMk (hstat.1 (j + n))).aemeasurable,
    ((hstat.1 0).prodMk (hstat.1 n)).aemeasurable, ?_⟩
  rw [show (fun ω ↦ (X j ω, X (j + (n : ℤ)) ω)) = φ ∘ fun ω i ↦ X (![0, (n : ℤ)] i + j) ω by
      ext ω <;> simp [φ, add_comm],
    show (fun ω ↦ (X 0 ω, X (n : ℤ) ω)) = φ ∘ fun ω i ↦ X (![0, (n : ℤ)] i) ω by
      ext ω <;> simp [φ],
    ← Measure.map_map hφ (Measurable.of_eval fun i ↦ hstat.1 (![0, (n : ℤ)] i + j)), hpair,
    Measure.map_map hφ (Measurable.of_eval fun i ↦ hstat.1 (![0, (n : ℤ)] i))]

/-! ### 3. Setting 1.1 Part 5: Reversibility, Longla's Identity, and Two-State Chains -/

section ReversibilityAndPart5

private lemma eLpNorm_two_toReal_eq_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hYL2 : MemLp Y 2 P) :
    (eLpNorm Y 2 P).toReal = √(∫ ω, Y ω ^ 2 ∂P) := by
  have h1 : (eLpNorm Y 2 P).toReal = lpNorm Y 2 P := toReal_eLpNorm
  have h2 := lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hYL2.aestronglyMeasurable
  have hnorm : (fun ω ↦ ‖Y ω‖ ^ (2 : ℝ≥0∞).toReal) = fun ω ↦ Y ω ^ 2 := by
    ext ω; simp [Real.norm_eq_abs, sq_abs]
  rw [h1, h2, hnorm, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  norm_num

private lemma memLp_two_of_ae_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} {M : ℝ} (hf : Measurable f) (hb : ∀ᵐ ω ∂P, |f ω| ≤ M) :
    MemLp f 2 P :=
  MemLp.of_bound hf.aestronglyMeasurable M (by simpa only [Real.norm_eq_abs] using hb)

private lemma condExp_comp_eq_of_identDistrib_pair {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {A B A₀ B₀ : Ω → E}
    (hA : Measurable A) (hB : Measurable B) (hA₀ : Measurable A₀) (hB₀ : Measurable B₀)
    (hid : ProbabilityTheory.IdentDistrib (fun ω ↦ (A ω, B ω)) (fun ω ↦ (A₀ ω, B₀ ω)) P P)
    {φ h : E → ℝ} (hφ : Measurable φ) (hh : Measurable h)
    (hintφ : Integrable (fun ω ↦ φ (B₀ ω)) P)
    (heq : P[fun ω ↦ φ (B₀ ω) | rvSigma A₀] =ᵐ[P] fun ω ↦ h (A₀ ω)) :
    P[fun ω ↦ φ (B ω) | rvSigma A] =ᵐ[P] fun ω ↦ h (A ω) := by
  have hAB : Measurable (fun ω ↦ (A ω, B ω)) := hA.prodMk hB
  have hAB₀ : Measurable (fun ω ↦ (A₀ ω, B₀ ω)) := hA₀.prodMk hB₀
  have hmapA : P.map A = P.map A₀ := by
    rw [show A = Prod.fst ∘ (fun ω ↦ (A ω, B ω)) from rfl,
      show A₀ = Prod.fst ∘ (fun ω ↦ (A₀ ω, B₀ ω)) from rfl,
      ← Measure.map_map measurable_fst hAB, hid.map_eq, Measure.map_map measurable_fst hAB₀]
  have hmapB : P.map B = P.map B₀ := by
    rw [show B = Prod.snd ∘ (fun ω ↦ (A ω, B ω)) from rfl,
      show B₀ = Prod.snd ∘ (fun ω ↦ (A₀ ω, B₀ ω)) from rfl,
      ← Measure.map_map measurable_snd hAB, hid.map_eq, Measure.map_map measurable_snd hAB₀]
  have hint_h₀ : Integrable (fun ω ↦ h (A₀ ω)) P := integrable_condExp.congr heq
  have hint_h : Integrable (fun ω ↦ h (A ω)) P := by
    change Integrable (h ∘ A) P
    rw [← integrable_map_measure hh.aestronglyMeasurable hA.aemeasurable, hmapA,
      integrable_map_measure hh.aestronglyMeasurable hA₀.aemeasurable]
    exact hint_h₀
  have hint_φ : Integrable (fun ω ↦ φ (B ω)) P := by
    change Integrable (φ ∘ B) P
    rw [← integrable_map_measure hφ.aestronglyMeasurable hB.aemeasurable, hmapB,
      integrable_map_measure hφ.aestronglyMeasurable hB₀.aemeasurable]
    exact hintφ
  refine (ae_eq_condExp_of_forall_setIntegral_eq (rvSigma_le hA) hint_φ
    (fun _ _ _ ↦ hint_h.integrableOn) (fun S hS _ ↦ ?_)
    (hh.comp (measurable_rvSigma A)).stronglyMeasurable.aestronglyMeasurable).symm
  rcases hS with ⟨T, hT, rfl⟩
  have hLHS : ∫ ω in A ⁻¹' T, h (A ω) ∂P = ∫ ω in A₀ ⁻¹' T, h (A₀ ω) ∂P := by
    rw [← setIntegral_map hT hh.aestronglyMeasurable hA.aemeasurable, hmapA,
      setIntegral_map hT hh.aestronglyMeasurable hA₀.aemeasurable]
  have hMID : ∫ ω in A₀ ⁻¹' T, h (A₀ ω) ∂P = ∫ ω in A₀ ⁻¹' T, φ (B₀ ω) ∂P := by
    rw [setIntegral_congr_ae (hA₀ hT) (heq.symm.mono fun ω hω _ ↦ hω)]
    exact setIntegral_condExp (rvSigma_le hA₀) hintφ ⟨T, hT, rfl⟩
  have hRHS : ∫ ω in A₀ ⁻¹' T, φ (B₀ ω) ∂P = ∫ ω in A ⁻¹' T, φ (B ω) ∂P := by
    have hpre : ∀ (f₁ f₂ : Ω → E), f₁ ⁻¹' T = (fun ω ↦ (f₁ ω, f₂ ω)) ⁻¹' (T ×ˢ Set.univ) :=
      fun f₁ f₂ ↦ by ext ω; simp
    have hL := setIntegral_map (μ := P) (hT.prod MeasurableSet.univ)
      (hφ.comp measurable_snd).aestronglyMeasurable hAB₀.aemeasurable
    have hR := setIntegral_map (μ := P) (hT.prod MeasurableSet.univ)
      (hφ.comp measurable_snd).aestronglyMeasurable hAB.aemeasurable
    rw [hpre A₀ B₀, hpre A B]
    change ∫ ω in (fun ω ↦ (A₀ ω, B₀ ω)) ⁻¹' (T ×ˢ Set.univ),
        (φ ∘ Prod.snd) (A₀ ω, B₀ ω) ∂P =
      ∫ ω in (fun ω ↦ (A ω, B ω)) ⁻¹' (T ×ˢ Set.univ), (φ ∘ Prod.snd) (A ω, B ω) ∂P
    rw [← hL, ← hR, hid.map_eq]
  exact hLHS.trans (hMID.trans hRHS)

private lemma integral_fin_prod_shift {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] (hstat : IsStrictlyStationary X P)
    {n : ℕ} (k : Fin n → ℤ) (s : ℤ) (f : Fin n → E → ℝ) (hf : ∀ i, Measurable (f i))
    (_hfb : ∀ i, ∃ C, ∀ x, |f i x| ≤ C) :
    ∫ ω, (∏ i : Fin n, f i (X (k i + s) ω)) ∂P =
      ∫ ω, (∏ i : Fin n, f i (X (k i) ω)) ∂P := by
  let F : (Fin n → E) → ℝ := fun y ↦ ∏ i : Fin n, f i (y i)
  have hF : Measurable F := Finset.measurable_prod Finset.univ fun i _ ↦
    (hf i).comp (measurable_pi_apply i)
  have hmap := (isStrictlyStationary_iff_fin.mp hstat).2 s n k
  have hL := integral_map (μ := P) (Measurable.of_eval fun i ↦ hstat.1 (k i + s)).aemeasurable
    hF.aestronglyMeasurable
  have hR := integral_map (μ := P) (Measurable.of_eval fun i ↦ hstat.1 (k i)).aemeasurable
    hF.aestronglyMeasurable
  change ∫ ω, F (fun i ↦ X (k i + s) ω) ∂P = ∫ ω, F (fun i ↦ X (k i) ω) ∂P
  rw [← hL, ← hR, hmap]

private lemma integral_prod_rev_fin {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] (hstat : IsStrictlyStationary X P)
    (hX : IsMarkovChain X P)
    (hpair : ProbabilityTheory.IdentDistrib (fun ω ↦ (X 1 ω, X 0 ω))
      (fun ω ↦ (X 0 ω, X 1 ω)) P P) :
    ∀ (m : ℕ) (f : Fin (m + 1) → E → ℝ), (∀ i, Measurable (f i)) →
      (∀ i, ∃ C, ∀ x, |f i x| ≤ C) →
      ∫ ω, (∏ i : Fin (m + 1), f i (X (i : ℤ) ω)) ∂P =
        ∫ ω, (∏ i : Fin (m + 1), f i (X ((m : ℤ) - i) ω)) ∂P
  | 0, f, _, _ => by simp
  | m + 1, f, hf, hfb => by
    choose C hC using hfb
    let C₀ : ℝ := max 0 (C (Fin.last (m + 1)))
    have hC₀_nonneg : 0 ≤ C₀ := le_max_left _ _
    have hflast : ∀ x, |f (Fin.last (m + 1)) x| ≤ C₀ := fun x ↦
      (hC (Fin.last (m + 1)) x).trans (le_max_right _ _)
    have hint1 : Integrable (fun ω ↦ f (Fin.last (m + 1)) (X 1 ω)) P :=
      (memLp_two_of_ae_bdd ((hf _).comp (hX.1 1)) (ae_of_all P fun ω ↦ hflast _)).integrable
        one_le_two
    obtain ⟨h₀, hh₀_meas, hh₀_eq⟩ := Measurable.exists_eq_measurable_comp
      (stronglyMeasurable_condExp (m := rvSigma (X 0))
        (f := fun ω ↦ f (Fin.last (m + 1)) (X 1 ω)) (μ := P)).measurable
    let h : E → ℝ := fun x ↦ max (-C₀) (min C₀ (h₀ x))
    have hh_meas : Measurable h := measurable_const.max (measurable_const.min hh₀_meas)
    have hh_bdd : ∀ x, |h x| ≤ C₀ := fun x ↦ abs_le.mpr ⟨le_max_left _ _, max_le
      (neg_le_self hC₀_nonneg) (min_le_left _ _)⟩
    have hh_ae₀ : P[fun ω ↦ f (Fin.last (m + 1)) (X 1 ω) | rvSigma (X 0)] =ᵐ[P]
        fun ω ↦ h (X 0 ω) := by
      have hce_bdd : ∀ᵐ ω ∂P, |P[fun ω ↦ f (Fin.last (m + 1)) (X 1 ω) | rvSigma (X 0)] ω| ≤ C₀ :=
        ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all P fun ω ↦ hflast _)
      filter_upwards [hce_bdd] with ω hω
      have hcomp : P[fun ω ↦ f (Fin.last (m + 1)) (X 1 ω) | rvSigma (X 0)] ω = h₀ (X 0 ω) :=
        congrFun hh₀_eq ω
      rw [hcomp] at hω ⊢
      rcases abs_le.mp hω with ⟨hlo, hhi⟩
      dsimp [h]; rw [min_eq_right hhi, max_eq_right hlo]
    have hm_cond : P[fun ω ↦ f (Fin.last (m + 1)) (X ((m + 1 : ℕ) : ℤ) ω) |
        rvSigma (X (m : ℤ))] =ᵐ[P] fun ω ↦ h (X (m : ℤ) ω) := by
      have hid := identDistrib_pair_shift hstat m 1
      have hid' : ProbabilityTheory.IdentDistrib
          (fun ω ↦ (X (m : ℤ) ω, X ((m + 1 : ℕ) : ℤ) ω))
          (fun ω ↦ (X 0 ω, X 1 ω)) P P := by
        simpa [show (m : ℤ) + (1 : ℕ) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl] using hid
      exact condExp_comp_eq_of_identDistrib_pair (hX.1 m) (hX.1 ((m + 1 : ℕ) : ℤ))
        (hX.1 0) (hX.1 1) hid' (hf _) hh_meas hint1 hh_ae₀
    have h0_cond : P[fun ω ↦ f (Fin.last (m + 1)) (X 0 ω) | rvSigma (X 1)] =ᵐ[P]
        fun ω ↦ h (X 1 ω) :=
      condExp_comp_eq_of_identDistrib_pair (hX.1 1) (hX.1 0) (hX.1 0) (hX.1 1) hpair
        (hf _) hh_meas hint1 hh_ae₀
    have hprod_bdd : ∀ (g : Fin (m + 1) → E → ℝ) (k : Fin (m + 1) → ℤ) (Cg : Fin (m + 1) → ℝ),
        (∀ i, Measurable (g i)) → (∀ i, 0 ≤ Cg i) → (∀ i x, |g i x| ≤ Cg i) →
        MemLp (fun ω ↦ ∏ i : Fin (m + 1), g i (X (k i) ω)) 2 P := fun g k Cg hgm hC0 hg ↦
      memLp_two_of_ae_bdd (Finset.measurable_prod Finset.univ fun i _ ↦ (hgm i).comp (hX.1 (k i)))
        (ae_of_all P fun ω ↦ by
          rw [Finset.abs_prod]
          exact Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ hg i _)
    let f' : Fin (m + 1) → E → ℝ := fun i x ↦
      if i = Fin.last m then f i.castSucc x * h x else f i.castSucc x
    have hf'_meas : ∀ i, Measurable (f' i) := fun i ↦ by
      dsimp [f']; split_ifs
      · exact (hf i.castSucc).mul hh_meas
      · exact hf i.castSucc
    have hf'_bdd : ∀ i, ∃ D, ∀ x, |f' i x| ≤ D := fun i ↦ by
      dsimp [f']; split_ifs
      · refine ⟨max 0 (C i.castSucc) * C₀, fun x ↦ ?_⟩
        rw [abs_mul]
        exact mul_le_mul ((hC _ x).trans (le_max_right _ _)) (hh_bdd x) (abs_nonneg _)
          (le_max_left _ _)
      · exact ⟨C i.castSucc, hC _⟩
    have hleft_meas : Measurable[pastSigma X (m : ℤ)]
        (fun ω ↦ ∏ i : Fin (m + 1), f i.castSucc (X (i : ℤ) ω)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        ((hf i.castSucc).comp (measurable_rvSigma _)).mono
          (rvSigma_le_pastSigma X (show (i : ℤ) ≤ m by omega)) le_rfl
    have hleft_mem : MemLp (fun ω ↦ ∏ i : Fin (m + 1), f i.castSucc (X (i : ℤ) ω)) 2 P :=
      hprod_bdd (fun i ↦ f i.castSucc) (fun i ↦ i) (fun i ↦ max 0 (C i.castSucc))
        (fun i ↦ hf i.castSucc) (fun i ↦ le_max_left _ _)
        (fun i x ↦ (hC _ x).trans (le_max_right _ _))
    have hflast_mem : MemLp (fun ω ↦ f (Fin.last (m + 1)) (X ((m + 1 : ℕ) : ℤ) ω)) 2 P :=
      memLp_two_of_ae_bdd ((hf _).comp (hX.1 _)) (ae_of_all P fun ω ↦ hflast _)
    have hflast_fut : Measurable[futureSigma X (m : ℤ)]
        (fun ω ↦ f (Fin.last (m + 1)) (X ((m + 1 : ℕ) : ℤ) ω)) :=
      ((hf _).comp (measurable_rvSigma _)).mono (rvSigma_le_futureSigma X (by omega)) le_rfl
    have hLHS : ∫ ω, (∏ i : Fin (m + 2), f i (X (i : ℤ) ω)) ∂P =
        ∫ ω, (∏ i : Fin (m + 1), f' i (X (i : ℤ) ω)) ∂P := by
      have hsplit : (fun ω ↦ ∏ i : Fin (m + 2), f i (X (i : ℤ) ω)) =
          fun ω ↦ (∏ i : Fin (m + 1), f i.castSucc (X (i : ℤ) ω)) *
            f (Fin.last (m + 1)) (X ((m + 1 : ℕ) : ℤ) ω) := by
        ext ω; rw [Fin.prod_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
      rw [hsplit]
      calc ∫ ω, (∏ i : Fin (m + 1), f i.castSucc (X (i : ℤ) ω)) *
              f (Fin.last (m + 1)) (X ((m + 1 : ℕ) : ℤ) ω) ∂P
          = ∫ ω, (∏ i : Fin (m + 1), f i.castSucc (X (i : ℤ) ω)) *
              P[fun ω ↦ f (Fin.last (m + 1)) (X ((m + 1 : ℕ) : ℤ) ω) | pastSigma X m] ω ∂P :=
            integral_mul_condExp_left (ProbabilityTheory.pastSigma_le hX.1 m) hleft_meas
              hleft_mem hflast_mem
        _ = ∫ ω, (∏ i : Fin (m + 1), f i.castSucc (X (i : ℤ) ω)) * h (X (m : ℤ) ω) ∂P :=
            integral_congr_ae (((hX.condExp_future_eq hflast_mem hflast_fut).trans hm_cond).mono
              fun ω hω ↦ by dsimp only; exact congrArg (_ * ·) hω)
        _ = ∫ ω, (∏ i : Fin (m + 1), f' i (X (i : ℤ) ω)) ∂P := by
            congr 1; ext ω
            rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]; dsimp [f']
            split_ifs with hne
            · have hlt : ∀ i : Fin m, i.castSucc ≠ Fin.last m := fun i h ↦ by
                have := congrArg Fin.val h; simp at this; omega
              have hprod : (∏ i : Fin m, (if i.castSucc = Fin.last m then
                  f i.castSucc.castSucc (X (i : ℤ) ω) * h (X (i : ℤ) ω)
                  else f i.castSucc.castSucc (X (i : ℤ) ω))) =
                  ∏ i : Fin m, f i.castSucc.castSucc (X (i : ℤ) ω) :=
                Finset.prod_congr rfl fun i _ ↦ ite_eq_right_iff.mpr fun hc ↦ absurd hc (hlt i)
              rw [hprod]; ring
            · exact absurd rfl hne
    have hIH := integral_prod_rev_fin hstat hX hpair m f' hf'_meas hf'_bdd
    have hshift : ∫ ω, (∏ i : Fin (m + 1), f' i (X ((m : ℤ) - i) ω)) ∂P =
        ∫ ω, (∏ i : Fin (m + 1), f i.castSucc (X ((m + 1 : ℕ) - (i : ℤ)) ω)) *
          h (X 1 ω) ∂P := by
      have h1 : ∀ ω, (∏ i : Fin (m + 1), f' i (X ((m : ℤ) - i) ω)) =
          ∏ i : Fin (m + 1), f i.castSucc (X ((m : ℤ) - i) ω) *
            (if i = Fin.last m then h (X ((m : ℤ) - i) ω) else 1) := fun ω ↦
        Finset.prod_congr rfl fun i _ ↦ by dsimp [f']; split_ifs <;> ring
      have h2 : (fun ω ↦ ∏ i : Fin (m + 1), f' i (X ((m : ℤ) - i) ω)) =
          fun ω ↦ (∏ i : Fin (m + 1), f i.castSucc (X ((m : ℤ) - i) ω)) * h (X 0 ω) := by
        ext ω; rw [h1 ω, Finset.prod_mul_distrib]; congr 1
        refine (Finset.prod_eq_single (Fin.last m) (fun i _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
      let g' : Fin (m + 2) → E → ℝ := Fin.snoc (fun i ↦ f i.castSucc) h
      let k' : Fin (m + 2) → ℤ := Fin.snoc (fun i : Fin (m + 1) ↦ (m : ℤ) - i) 0
      have hg'm : ∀ i, Measurable (g' i) := fun i ↦ by
        dsimp [g']; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [hh_meas, hf]
      have hg'b : ∀ i, ∃ D, ∀ x, |g' i x| ≤ D := fun i ↦ by
        refine Fin.lastCases (by simp only [g', Fin.snoc_last]; exact ⟨C₀, hh_bdd⟩)
          (fun j ↦ by simp only [g', Fin.snoc_castSucc]; exact ⟨C j.castSucc, hC j.castSucc⟩) i
      have hs := integral_fin_prod_shift hstat k' 1 g' hg'm hg'b
      have h_pre : (fun ω ↦ ∏ i : Fin (m + 2), g' i (X (k' i) ω)) =
          fun ω ↦ (∏ i : Fin (m + 1), f i.castSucc (X ((m : ℤ) - i) ω)) * h (X 0 ω) := by
        ext ω; rw [Fin.prod_univ_castSucc]; simp [g', k']
      have h_post : (fun ω ↦ ∏ i : Fin (m + 2), g' i (X (k' i + 1) ω)) =
          fun ω ↦ (∏ i : Fin (m + 1), f i.castSucc (X (((m + 1 : ℕ) : ℤ) - i) ω)) *
            h (X 1 ω) := by
        ext ω; rw [Fin.prod_univ_castSucc]; simp only [g', k', Fin.snoc_castSucc, Fin.snoc_last,
          zero_add]; congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [show (m : ℤ) - (i : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) - i by push_cast; ring]
      rw [h2, ← h_pre, ← hs, h_post]
    have hright_meas : Measurable[futureSigma X 1]
        (fun ω ↦ ∏ i : Fin (m + 1), f i.castSucc (X (((m + 1 : ℕ) : ℤ) - i) ω)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        ((hf i.castSucc).comp (measurable_rvSigma _)).mono
          (rvSigma_le_futureSigma X (show (1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - i by
            have := i.isLt; omega)) le_rfl
    have hright_mem : MemLp (fun ω ↦
        ∏ i : Fin (m + 1), f i.castSucc (X (((m + 1 : ℕ) : ℤ) - i) ω)) 2 P :=
      hprod_bdd (fun i ↦ f i.castSucc) (fun i ↦ ((m + 1 : ℕ) : ℤ) - i)
        (fun i ↦ max 0 (C i.castSucc)) (fun i ↦ hf i.castSucc) (fun i ↦ le_max_left _ _)
        (fun i x ↦ (hC _ x).trans (le_max_right _ _))
    have hf0_mem : MemLp (fun ω ↦ f (Fin.last (m + 1)) (X 0 ω)) 2 P :=
      memLp_two_of_ae_bdd ((hf _).comp (hX.1 0)) (ae_of_all P fun ω ↦ hflast _)
    have hf0_past : Measurable[pastSigma X 1] (fun ω ↦ f (Fin.last (m + 1)) (X 0 ω)) :=
      ((hf _).comp (measurable_rvSigma _)).mono (rvSigma_le_pastSigma X (by omega)) le_rfl
    have hRHS : ∫ ω, (∏ i : Fin (m + 2), f i (X (((m + 1 : ℕ) : ℤ) - i) ω)) ∂P =
        ∫ ω, (∏ i : Fin (m + 1), f i.castSucc (X (((m + 1 : ℕ) : ℤ) - i) ω)) *
          h (X 1 ω) ∂P := by
      have hsplit : (fun ω ↦ ∏ i : Fin (m + 2), f i (X (((m + 1 : ℕ) : ℤ) - i) ω)) =
          fun ω ↦ (∏ i : Fin (m + 1), f i.castSucc (X (((m + 1 : ℕ) : ℤ) - i) ω)) *
            f (Fin.last (m + 1)) (X 0 ω) := by
        ext ω; rw [Fin.prod_univ_castSucc, Fin.val_last,
          show ((m + 1 : ℕ) : ℤ) - (m + 1 : ℕ) = 0 by ring]; simp only [Fin.val_castSucc]
      rw [hsplit]
      calc ∫ ω, (∏ i : Fin (m + 1), f i.castSucc (X (((m + 1 : ℕ) : ℤ) - i) ω)) *
              f (Fin.last (m + 1)) (X 0 ω) ∂P
          = ∫ ω, (∏ i : Fin (m + 1), f i.castSucc (X (((m + 1 : ℕ) : ℤ) - i) ω)) *
              P[fun ω ↦ f (Fin.last (m + 1)) (X 0 ω) | futureSigma X 1] ω ∂P :=
            integral_mul_condExp_left (ProbabilityTheory.futureSigma_le hX.1 1) hright_meas
              hright_mem hf0_mem
        _ = ∫ ω, (∏ i : Fin (m + 1), f i.castSucc (X (((m + 1 : ℕ) : ℤ) - i) ω)) *
              h (X 1 ω) ∂P :=
            integral_congr_ae
              (((hX.condExp_past_eq_condExp_rvSigma_of_memLp hf0_mem hf0_past).trans h0_cond).mono
                fun ω hω ↦ by dsimp only; exact congrArg (_ * ·) hω)
    exact hLHS.trans (hIH.trans (hshift.trans hRHS.symm))

/-- A strictly stationary Markov chain is reversible if and only if
`(X 1, X 0)` and `(X 0, X 1)` have the same joint distribution. -/
theorem isReversible_iff_identDistrib_pair {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hstat : IsStrictlyStationary X P) (hX : IsMarkovChain X P) :
    IsReversible X P ↔
      ProbabilityTheory.IdentDistrib (fun ω ↦ (X 1 ω, X 0 ω))
        (fun ω ↦ (X 0 ω, X 1 ω)) P P := by
  refine ⟨fun hrev ↦ ?_, fun hpair ↦ ⟨hX.1, ?_⟩⟩
  · refine ⟨((hX.1 1).prodMk (hX.1 0)).aemeasurable,
      ((hX.1 0).prodMk (hX.1 1)).aemeasurable, ?_⟩
    let φ₁ : (ℤ → E) → E × E := fun y ↦ (y 0, y 1)
    have hφ₁ : Measurable φ₁ := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hrev_pair : P.map (fun ω ↦ (X 0 ω, X (-1) ω)) = P.map (fun ω ↦ (X 0 ω, X 1 ω)) := by
      have h1 : (fun ω ↦ (X 0 ω, X (-1) ω)) = φ₁ ∘ fun ω k ↦ X (-k) ω := by
        ext ω <;> simp [φ₁]
      have h2 : (fun ω ↦ (X 0 ω, X 1 ω)) = φ₁ ∘ fun ω k ↦ X k ω := rfl
      rw [h1, h2, ← Measure.map_map hφ₁ (Measurable.of_eval fun k ↦ hX.1 (-k)), hrev.2,
        Measure.map_map hφ₁ (Measurable.of_eval hX.1)]
    have hshift_pair : P.map (fun ω ↦ (X (-1) ω, X 0 ω)) = P.map (fun ω ↦ (X 0 ω, X 1 ω)) := by
      simpa [show (-1 : ℤ) + (1 : ℕ) = 0 by ring] using
        (identDistrib_pair_shift hstat (-1) 1).map_eq
    have hswap : P.map (fun ω ↦ (X 1 ω, X 0 ω)) = P.map (fun ω ↦ (X 0 ω, X (-1) ω)) := by
      rw [show (fun ω ↦ (X 1 ω, X 0 ω)) = Prod.swap ∘ fun ω ↦ (X 0 ω, X 1 ω) from rfl,
        show (fun ω ↦ (X 0 ω, X (-1) ω)) = Prod.swap ∘ fun ω ↦ (X (-1) ω, X 0 ω) from rfl,
        ← Measure.map_map measurable_swap ((hX.1 0).prodMk (hX.1 1)), ← hshift_pair,
        Measure.map_map measurable_swap ((hX.1 (-1)).prodMk (hX.1 0))]
    exact hswap.trans hrev_pair
  · have htraj_rev : Measurable (fun ω k ↦ X (-k) ω) := Measurable.of_eval fun k ↦ hX.1 (-k)
    have htraj : Measurable (fun ω k ↦ X k ω) := Measurable.of_eval hX.1
    refine Measure.ext_of_generateFrom_of_iUnion
      (MeasureTheory.squareCylinders fun _ : ℤ ↦ {S : Set E | MeasurableSet S})
      (fun _ ↦ Set.univ) MeasureTheory.generateFrom_squareCylinders.symm
      (MeasureTheory.isPiSystem_squareCylinders (fun _ _ hs _ ht _ ↦ hs.inter ht)
        (fun _ ↦ MeasurableSet.univ))
      (Set.iUnion_const _) (fun _ ↦ ⟨∅, fun _ ↦ Set.univ, fun _ _ ↦ MeasurableSet.univ,
        by simp⟩) (fun _ ↦ measure_ne_top _ _) ?_
    rintro _ ⟨I, S, hS, rfl⟩
    simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at hS
    have hcm : MeasurableSet ((I : Set ℤ).pi S) :=
      MeasurableSet.pi I.countable_toSet fun k _ ↦ hS k
    rw [Measure.map_apply htraj_rev hcm, Measure.map_apply htraj hcm]
    by_cases hI : I.Nonempty
    · let a : ℤ := I.min' hI; let b : ℤ := I.max' hI
      have hab : a ≤ b := I.min'_le b (I.max'_mem hI)
      let m : ℕ := (b - a).toNat
      have hm_eq : a + m = b := by dsimp [m]; omega
      let S' : ℤ → Set E := fun k ↦ if k ∈ I then S k else Set.univ
      have hS' : ∀ k, MeasurableSet (S' k) := fun k ↦ by
        dsimp [S']; split_ifs; exacts [hS k, MeasurableSet.univ]
      let f : Fin (m + 1) → E → ℝ := fun i x ↦ (S' (a + i)).indicator (1 : E → ℝ) x
      have hf_meas : ∀ i, Measurable (f i) := fun i ↦ measurable_const.indicator (hS' _)
      have hf_bdd : ∀ i, ∃ C, ∀ x, |f i x| ≤ C := fun i ↦ ⟨1, fun x ↦ by
        dsimp [f]; by_cases hx : x ∈ S' (a + i) <;> simp [hx]⟩
      have hind_fwd : ((fun ω k ↦ X k ω) ⁻¹' (I : Set ℤ).pi S).indicator (1 : Ω → ℝ) =
          fun ω ↦ ∏ i : Fin (m + 1), f i (X (a + i) ω) := by
        ext ω
        by_cases hω : ω ∈ (fun ω k ↦ X k ω) ⁻¹' (I : Set ℤ).pi S
        · rw [Set.indicator_of_mem hω, Pi.one_apply, Finset.prod_eq_one]
          intro i _; dsimp [f, S']
          split_ifs with hmem
          · rw [Set.indicator_of_mem (hω _ hmem), Pi.one_apply]
          · simp
        · rw [Set.indicator_of_notMem hω]
          simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, not_forall] at hω
          rcases hω with ⟨k, hkI, hknot⟩
          have hka : a ≤ k := I.min'_le k hkI
          have hkb : k ≤ b := I.le_max' k hkI
          let i₀ : Fin (m + 1) := ⟨(k - a).toNat, by omega⟩
          have hi₀ : a + (i₀ : ℤ) = k := by dsimp [i₀]; omega
          refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
          dsimp [f]; rw [hi₀]; dsimp [S']
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hkI h, Set.indicator_of_notMem hknot]
      have hind_rev : ((fun ω k ↦ X (-k) ω) ⁻¹' (I : Set ℤ).pi S).indicator (1 : Ω → ℝ) =
          fun ω ↦ ∏ i : Fin (m + 1), f i (X ((-b) + ((m : ℤ) - i)) ω) := by
        ext ω
        have hstep : ∀ i : Fin (m + 1), (-b) + ((m : ℤ) - i) = -(a + i) := fun i ↦ by omega
        by_cases hω : ω ∈ (fun ω k ↦ X (-k) ω) ⁻¹' (I : Set ℤ).pi S
        · rw [Set.indicator_of_mem hω, Pi.one_apply, Finset.prod_eq_one]
          intro i _; rw [hstep i]; dsimp [f, S']; split_ifs with hmem
          · rw [Set.indicator_of_mem (hω _ hmem), Pi.one_apply]
          · simp
        · rw [Set.indicator_of_notMem hω]
          simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, not_forall] at hω
          rcases hω with ⟨k, hkI, hknot⟩
          have hka : a ≤ k := I.min'_le k hkI
          have hkb : k ≤ b := I.le_max' k hkI
          let i₀ : Fin (m + 1) := ⟨(k - a).toNat, by omega⟩
          have hi₀ : a + (i₀ : ℤ) = k := by dsimp [i₀]; omega
          refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
          rw [hstep i₀]; dsimp [f]; rw [hi₀]; dsimp [S']
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hkI h, Set.indicator_of_notMem hknot]
      have hint_eq : ∫ ω, ((fun ω k ↦ X (-k) ω) ⁻¹' (I : Set ℤ).pi S).indicator (1 : Ω → ℝ) ω ∂P =
          ∫ ω, ((fun ω k ↦ X k ω) ⁻¹' (I : Set ℤ).pi S).indicator (1 : Ω → ℝ) ω ∂P := by
        rw [hind_rev, hind_fwd]
        have h1 := integral_fin_prod_shift hstat (fun i : Fin (m + 1) ↦ (m : ℤ) - i) (-b) f
          hf_meas hf_bdd
        have h2 := integral_fin_prod_shift hstat (fun i : Fin (m + 1) ↦ (i : ℤ)) a f
          hf_meas hf_bdd
        simp_rw [add_comm _ (-b), add_comm _ a] at h1 h2
        rw [h1, ← integral_prod_rev_fin hstat hX hpair m f hf_meas hf_bdd, ← h2]
      rw [integral_indicator_one (htraj_rev hcm), integral_indicator_one (htraj hcm)] at hint_eq
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _),
        ← ENNReal.ofReal_toReal (measure_ne_top P ((fun ω k ↦ X k ω) ⁻¹' (I : Set ℤ).pi S)),
        ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def, hint_eq]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI]; simp

/-- For a strictly stationary reversible process, `(X 0, X m)` and `(X m, X 0)` have the same
joint distribution for every `m : ℕ`. -/
theorem IsReversible.identDistrib_pair {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hstat : IsStrictlyStationary X P) (hrev : IsReversible X P) (m : ℕ) :
    ProbabilityTheory.IdentDistrib (fun ω ↦ (X 0 ω, X (m : ℤ) ω))
      (fun ω ↦ (X (m : ℤ) ω, X 0 ω)) P P := by
  refine ⟨((hstat.1 0).prodMk (hstat.1 m)).aemeasurable,
    ((hstat.1 m).prodMk (hstat.1 0)).aemeasurable, ?_⟩
  let φ : (ℤ → E) → E × E := fun y ↦ (y 0, y (m : ℤ))
  have hφ : Measurable φ := (measurable_pi_apply 0).prodMk (measurable_pi_apply (m : ℤ))
  have h1 : P.map (fun ω ↦ (X 0 ω, X (-m : ℤ) ω)) = P.map (fun ω ↦ (X 0 ω, X (m : ℤ) ω)) := by
    rw [show (fun ω ↦ (X 0 ω, X (-m : ℤ) ω)) = φ ∘ fun ω k ↦ X (-k) ω from rfl,
      show (fun ω ↦ (X 0 ω, X (m : ℤ) ω)) = φ ∘ fun ω k ↦ X k ω from rfl,
      ← Measure.map_map hφ (Measurable.of_eval fun k ↦ hstat.1 (-k)), hrev.2,
      Measure.map_map hφ (Measurable.of_eval hstat.1)]
  have h2 : P.map (fun ω ↦ (X (-m : ℤ) ω, X 0 ω)) =
      P.map (fun ω ↦ (X 0 ω, X (m : ℤ) ω)) := by
    simpa [show (-m : ℤ) + (m : ℤ) = 0 by ring] using
      (identDistrib_pair_shift hstat (-m : ℤ) m).map_eq
  have h1' := congrArg (Measure.map Prod.swap) h1
  rw [Measure.map_map measurable_swap ((hstat.1 0).prodMk (hstat.1 (-m : ℤ))),
    Measure.map_map measurable_swap ((hstat.1 0).prodMk (hstat.1 m))] at h1'
  have h2' : P.map (Prod.swap ∘ fun ω ↦ (X 0 ω, X (-m : ℤ) ω)) =
      P.map (fun ω ↦ (X 0 ω, X (m : ℤ) ω)) := h2
  exact (h1'.symm.trans h2').symm

private lemma sq_rhoMixingCoeff_le_two_mul {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hstat : IsStrictlyStationary X P) (hX : IsMarkovChain X P) (hrev : IsReversible X P)
    (m : ℕ) :
    (rhoMixingCoeff X P m) ^ 2 ≤ rhoMixingCoeff X P (2 * m) := by
  have hnonneg : 0 ≤ rhoMixingCoeff X P (2 * m) := rhoMixingCoeff_nonneg X P _
  suffices h : rhoMixingCoeff X P m ≤ √(rhoMixingCoeff X P (2 * m)) by
    nlinarith [Real.sq_sqrt hnonneg, rhoMixingCoeff_nonneg X P m,
      Real.sqrt_nonneg (rhoMixingCoeff X P (2 * m))]
  have hsymm : rhoMixingCoeff X P m = rhoDep (rvSigma (X (m : ℤ))) (rvSigma (X 0)) P := by
    rw [hX.rhoMixingCoeff_eq_rvSigma m, rhoDep_comm]
  rw [hsymm, rhoDep_eq_sSup_condExp (rvSigma_le (hX.1 0))]
  refine csSup_le ⟨0, 0, measurable_const, MemLp.zero, by simp, by simp [condExp_zero]⟩ ?_
  rintro - ⟨W, hWm, hWL2, hW0, rfl⟩
  by_cases hWnorm : (eLpNorm W 2 P).toReal = 0
  · rw [hWnorm, div_zero]; positivity
  have hWpos : 0 < (eLpNorm W 2 P).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hWnorm)
  rw [div_le_iff₀ hWpos]
  have hrhs : √(rhoMixingCoeff X P (2 * m)) * (eLpNorm W 2 P).toReal =
      √(rhoMixingCoeff X P (2 * m) * (eLpNorm W 2 P).toReal ^ 2) := by
    rw [Real.sqrt_mul hnonneg, Real.sqrt_sq ENNReal.toReal_nonneg]
  rw [hrhs]
  refine Real.le_sqrt_of_sq_le ?_
  obtain ⟨φ, hφ_meas, hφ_eq⟩ := Measurable.exists_eq_measurable_comp hWm
  let Z : Ω → ℝ := P[W | rvSigma (X 0)]
  obtain ⟨ψ, hψ_meas, hψ_eq⟩ :=
    Measurable.exists_eq_measurable_comp (stronglyMeasurable_condExp (m := rvSigma (X 0))
      (f := W) (μ := P)).measurable
  have hZL2 : MemLp Z 2 P := hWL2.condExp one_le_two
  have hZ_sq : (eLpNorm Z 2 P).toReal ^ 2 = ∫ ω, Z ω ^ 2 ∂P := by
    rw [eLpNorm_two_toReal_eq_sqrt_integral_sq hZL2,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  let Y₀ : Ω → ℝ := fun ω ↦ φ (X 0 ω)
  let Y₂ : Ω → ℝ := fun ω ↦ φ (X ((2 * m : ℕ) : ℤ) ω)
  let Zm : Ω → ℝ := fun ω ↦ ψ (X (m : ℤ) ω)
  have hmap0m : P.map (X 0) = P.map (X (m : ℤ)) := (hstat.identDistrib_coord 0 m).map_eq
  have hmap2m : P.map (X ((2 * m : ℕ) : ℤ)) = P.map (X (m : ℤ)) :=
    (hstat.identDistrib_coord _ m).map_eq
  have hY₀L2 : MemLp Y₀ 2 P := by
    change MemLp (φ ∘ X 0) 2 P
    rw [← memLp_map_measure_iff hφ_meas.aestronglyMeasurable (hX.1 0).aemeasurable, hmap0m,
      memLp_map_measure_iff hφ_meas.aestronglyMeasurable (hX.1 m).aemeasurable]
    exact hφ_eq.symm ▸ hWL2
  have hY₂L2 : MemLp Y₂ 2 P := by
    change MemLp (φ ∘ X ((2 * m : ℕ) : ℤ)) 2 P
    rw [← memLp_map_measure_iff hφ_meas.aestronglyMeasurable (hX.1 _).aemeasurable, hmap2m,
      memLp_map_measure_iff hφ_meas.aestronglyMeasurable (hX.1 m).aemeasurable]
    exact hφ_eq.symm ▸ hWL2
  have hW_fun : (fun ω ↦ φ (X (m : ℤ) ω)) = W := hφ_eq.symm
  have hY₀0 : ∫ ω, Y₀ ω ∂P = 0 := by
    have hL := integral_map (μ := P) (hX.1 0).aemeasurable hφ_meas.aestronglyMeasurable
    have hR := integral_map (μ := P) (hX.1 m).aemeasurable hφ_meas.aestronglyMeasurable
    change ∫ ω, φ (X 0 ω) ∂P = 0
    rw [← hL, hmap0m, hR]; exact hW_fun ▸ hW0
  have hY₂0 : ∫ ω, Y₂ ω ∂P = 0 := by
    have hL := integral_map (μ := P) (hX.1 ((2 * m : ℕ) : ℤ)).aemeasurable
      hφ_meas.aestronglyMeasurable
    have hR := integral_map (μ := P) (hX.1 m).aemeasurable hφ_meas.aestronglyMeasurable
    change ∫ ω, φ (X ((2 * m : ℕ) : ℤ) ω) ∂P = 0
    rw [← hL, hmap2m, hR]; exact hW_fun ▸ hW0
  have hY₀_norm : (eLpNorm Y₀ 2 P).toReal = (eLpNorm W 2 P).toReal := by
    rw [eLpNorm_two_toReal_eq_sqrt_integral_sq hY₀L2,
      eLpNorm_two_toReal_eq_sqrt_integral_sq hWL2]
    congr 1
    let d : E → ℝ := fun x ↦ φ x ^ 2
    have hd : Measurable d := hφ_meas.pow_const 2
    have hL := integral_map (μ := P) (hX.1 0).aemeasurable hd.aestronglyMeasurable
    have hR := integral_map (μ := P) (hX.1 m).aemeasurable hd.aestronglyMeasurable
    change ∫ ω, d (X 0 ω) ∂P = ∫ ω, W ω ^ 2 ∂P
    rw [← hL, hmap0m, hR]; exact congrArg (fun g : Ω → ℝ ↦ ∫ ω, g ω ^ 2 ∂P) hW_fun
  have hY₂_norm : (eLpNorm Y₂ 2 P).toReal = (eLpNorm W 2 P).toReal := by
    rw [eLpNorm_two_toReal_eq_sqrt_integral_sq hY₂L2,
      eLpNorm_two_toReal_eq_sqrt_integral_sq hWL2]
    congr 1
    let d : E → ℝ := fun x ↦ φ x ^ 2
    have hd : Measurable d := hφ_meas.pow_const 2
    have hL := integral_map (μ := P) (hX.1 ((2 * m : ℕ) : ℤ)).aemeasurable hd.aestronglyMeasurable
    have hR := integral_map (μ := P) (hX.1 m).aemeasurable hd.aestronglyMeasurable
    change ∫ ω, d (X ((2 * m : ℕ) : ℤ) ω) ∂P = ∫ ω, W ω ^ 2 ∂P
    rw [← hL, hmap2m, hR]; exact congrArg (fun g : Ω → ℝ ↦ ∫ ω, g ω ^ 2 ∂P) hW_fun
  have hZm_eq : P[Y₂ | rvSigma (X (m : ℤ))] =ᵐ[P] Zm := by
    have hid := identDistrib_pair_shift hstat m m
    rw [show (m : ℤ) + (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring] at hid
    refine condExp_comp_eq_of_identDistrib_pair (hX.1 m) (hX.1 _) (hX.1 0) (hX.1 m) hid
      hφ_meas hψ_meas (hW_fun ▸ hWL2.integrable one_le_two) ?_
    have hZ_fun : (fun ω ↦ ψ (X 0 ω)) = Z := hψ_eq.symm
    rw [hW_fun, hZ_fun]
  have hswap_int : ∫ ω, Z ω * W ω ∂P = ∫ ω, Zm ω * Y₀ ω ∂P := by
    have hid := IsReversible.identDistrib_pair hstat hrev m
    let F : E × E → ℝ := fun p ↦ ψ p.1 * φ p.2
    have hF : Measurable F := (hψ_meas.comp measurable_fst).mul (hφ_meas.comp measurable_snd)
    have h1 : (fun ω ↦ Z ω * W ω) = F ∘ fun ω ↦ (X 0 ω, X (m : ℤ) ω) := by
      dsimp [Z]; rw [hψ_eq, hφ_eq]; rfl
    have h2 : (fun ω ↦ Zm ω * Y₀ ω) = F ∘ fun ω ↦ (X (m : ℤ) ω, X 0 ω) := rfl
    have hL := integral_map (μ := P) ((hX.1 0).prodMk (hX.1 m)).aemeasurable hF.aestronglyMeasurable
    have hR := integral_map (μ := P) ((hX.1 m).prodMk (hX.1 0)).aemeasurable hF.aestronglyMeasurable
    rw [h1, h2]
    change ∫ ω, F (X 0 ω, X (m : ℤ) ω) ∂P = ∫ ω, F (X (m : ℤ) ω, X 0 ω) ∂P
    rw [← hL, hid.map_eq, hR]
  have h_id : (eLpNorm Z 2 P).toReal ^ 2 = ∫ ω, Y₀ ω * Y₂ ω ∂P := calc
    (eLpNorm Z 2 P).toReal ^ 2 = ∫ ω, Z ω * Z ω ∂P := by simp_rw [← sq]; exact hZ_sq
    _ = ∫ ω, Z ω * W ω ∂P := (integral_mul_condExp_left (rvSigma_le (hX.1 0))
        stronglyMeasurable_condExp.measurable hZL2 hWL2).symm
    _ = ∫ ω, Zm ω * Y₀ ω ∂P := hswap_int
    _ = ∫ ω, P[Y₂ | rvSigma (X (m : ℤ))] ω * Y₀ ω ∂P :=
        integral_congr_ae (hZm_eq.symm.mono fun ω hω ↦ by dsimp only; rw [hω])
    _ = ∫ ω, Y₀ ω * P[Y₂ | rvSigma (X (m : ℤ))] ω ∂P := by
        congr 1; ext ω; ring
    _ = ∫ ω, Y₀ ω * P[Y₂ | pastSigma X (m : ℤ)] ω ∂P :=
        integral_congr_ae ((hX.condExp_future_eq hY₂L2 ((hφ_meas.comp (measurable_rvSigma _)).mono
          (rvSigma_le_futureSigma X (show (m : ℤ) ≤ ((2 * m : ℕ) : ℤ) by omega)) le_rfl)).symm.mono
          fun ω hω ↦ by dsimp only; rw [hω])
    _ = ∫ ω, Y₀ ω * Y₂ ω ∂P := (integral_mul_condExp_left
        (ProbabilityTheory.pastSigma_le hX.1 m) ((hφ_meas.comp (measurable_rvSigma _)).mono
          (rvSigma_le_pastSigma X (Int.natCast_nonneg m)) le_rfl) hY₀L2 hY₂L2).symm
  have hbound := abs_integral_mul_le_rhoDep_mul_eLpNorm (hφ_meas.comp (measurable_rvSigma _))
    (hφ_meas.comp (measurable_rvSigma _)) hY₀L2 hY₂L2 hY₀0 hY₂0
  change |∫ ω, Y₀ ω * Y₂ ω ∂P| ≤
    rhoDep (rvSigma (X 0)) (rvSigma (X ((2 * m : ℕ) : ℤ))) P *
      (eLpNorm Y₀ 2 P).toReal * (eLpNorm Y₂ 2 P).toReal at hbound
  rw [← hX.rhoMixingCoeff_eq_rvSigma (2 * m), hY₀_norm, hY₂_norm, ← h_id,
    abs_of_nonneg (sq_nonneg _)] at hbound
  exact hbound.trans_eq (by ring)

/-- Longla's identity: for a strictly stationary, reversible Markov chain,
$\rho_X(n) = \rho_X(1)^n$ for all `n ≥ 1`. -/
theorem IsReversible.rhoMixingCoeff_eq_pow {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hstat : IsStrictlyStationary X P) (hX : IsMarkovChain X P) (hrev : IsReversible X P)
    {n : ℕ} (hn : 1 ≤ n) :
    rhoMixingCoeff X P n = (rhoMixingCoeff X P 1) ^ n := by
  have hle : rhoMixingCoeff X P n ≤ (rhoMixingCoeff X P 1) ^ n :=
    hX.rhoMixingCoeff_le_pow hstat hn
  rcases eq_or_lt_of_le (rhoMixingCoeff_nonneg X P 1) with hr0 | hr_pos
  · rw [← hr0, zero_pow (Nat.ne_of_gt hn)] at hle ⊢
    exact le_antisymm hle (rhoMixingCoeff_nonneg X P n)
  · have hpow2 : ∀ k : ℕ, rhoMixingCoeff X P (2 ^ k) = (rhoMixingCoeff X P 1) ^ (2 ^ k) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hup : rhoMixingCoeff X P (2 ^ (k + 1)) ≤ (rhoMixingCoeff X P 1) ^ (2 ^ (k + 1)) :=
          hX.rhoMixingCoeff_le_pow hstat (Nat.one_le_two_pow)
        have hlo : (rhoMixingCoeff X P 1) ^ (2 ^ (k + 1)) ≤ rhoMixingCoeff X P (2 ^ (k + 1)) := by
          rw [pow_succ', show (rhoMixingCoeff X P 1) ^ (2 * 2 ^ k) =
            ((rhoMixingCoeff X P 1) ^ (2 ^ k)) ^ 2 by ring, ← ih]
          exact sq_rhoMixingCoeff_le_two_mul hstat hX hrev (2 ^ k)
        exact le_antisymm hup hlo
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    let m : ℕ := 2 ^ n - n
    have hm1 : 1 ≤ m := by omega
    have hmn : n + m = 2 ^ n := by omega
    have hprod : (rhoMixingCoeff X P 1) ^ (2 ^ n) ≤
        rhoMixingCoeff X P n * (rhoMixingCoeff X P 1) ^ m := by
      calc (rhoMixingCoeff X P 1) ^ (2 ^ n) = rhoMixingCoeff X P (n + m) := by
            rw [← hpow2 n, hmn]
        _ ≤ rhoMixingCoeff X P n * rhoMixingCoeff X P m := hX.rhoMixingCoeff_add_le hstat n m
        _ ≤ rhoMixingCoeff X P n * (rhoMixingCoeff X P 1) ^ m :=
            mul_le_mul_of_nonneg_left (hX.rhoMixingCoeff_le_pow hstat hm1)
              (rhoMixingCoeff_nonneg X P n)
    have hpow_split : (rhoMixingCoeff X P 1) ^ (2 ^ n) =
        (rhoMixingCoeff X P 1) ^ n * (rhoMixingCoeff X P 1) ^ m := by
      rw [← pow_add, hmn]
    rw [hpow_split] at hprod
    have hlo : (rhoMixingCoeff X P 1) ^ n ≤ rhoMixingCoeff X P n :=
      le_of_mul_le_mul_right hprod (pow_pos hr_pos m)
    exact le_antisymm hle hlo

/-- Any strictly stationary Markov chain taking values in `{a, b}` almost surely is
reversible. -/
theorem isReversible_of_twoState_ae {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hstat : IsStrictlyStationary X P) (hX : IsMarkovChain X P) {a b : E}
    (h2 : ∀ t : ℤ, ∀ᵐ ω ∂P, X t ω = a ∨ X t ω = b) :
    IsReversible X P := by
  classical
  rw [isReversible_iff_identDistrib_pair hstat hX]
  refine ⟨((hX.1 1).prodMk (hX.1 0)).aemeasurable, ((hX.1 0).prodMk (hX.1 1)).aemeasurable, ?_⟩
  have hae : ∀ᵐ ω ∂P, (X 0 ω = a ∨ X 0 ω = b) ∧ (X 1 ω = a ∨ X 1 ω = b) := (h2 0).and (h2 1)
  have hcell : ∀ x y : E,
      P {ω | X 1 ω = x ∧ X 0 ω = y} = P {ω | X 0 ω = x ∧ X 1 ω = y} := by
    have h_ab : ∀ u v : E, u ≠ v → (∀ᵐ ω ∂P, X 0 ω = u ∨ X 0 ω = v) →
        (∀ᵐ ω ∂P, X 1 ω = u ∨ X 1 ω = v) →
        P {ω | X 1 ω = u ∧ X 0 ω = v} = P {ω | X 0 ω = u ∧ X 1 ω = v} := by
      intro u v huv h0uv h1uv
      have hm_set : ∀ (t : ℤ) (c : E), MeasurableSet {ω | X t ω = c} := fun t c ↦
        (hX.1 t) (measurableSet_singleton c)
      have hsplit0 : P {ω | X 1 ω = u} =
          P {ω | X 1 ω = u ∧ X 0 ω = u} + P {ω | X 1 ω = u ∧ X 0 ω = v} := by
        have hdisj : Disjoint {ω | X 1 ω = u ∧ X 0 ω = u} {ω | X 1 ω = u ∧ X 0 ω = v} :=
          Set.disjoint_left.mpr fun ω h1 h2 ↦ huv (h1.2.symm.trans h2.2)
        have hae_eq : {ω | X 1 ω = u} =ᵐ[P]
            ({ω | X 1 ω = u ∧ X 0 ω = u} ∪ {ω | X 1 ω = u ∧ X 0 ω = v}) := by
          filter_upwards [h0uv] with ω hω
          simp only [Set.mem_ofPred_eq, Set.mem_union]
          exact ⟨fun h1 ↦ hω.imp (fun h0 ↦ ⟨h1, h0⟩) (fun h0 ↦ ⟨h1, h0⟩),
            fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h1 ↦ h1.1)⟩
        rw [measure_congr hae_eq, measure_union hdisj ((hm_set 1 u).inter (hm_set 0 v))]
      have hsplit1 : P {ω | X 0 ω = u} =
          P {ω | X 0 ω = u ∧ X 1 ω = u} + P {ω | X 0 ω = u ∧ X 1 ω = v} := by
        have hdisj : Disjoint {ω | X 0 ω = u ∧ X 1 ω = u} {ω | X 0 ω = u ∧ X 1 ω = v} :=
          Set.disjoint_left.mpr fun ω h1 h2 ↦ huv (h1.2.symm.trans h2.2)
        have hae_eq : {ω | X 0 ω = u} =ᵐ[P]
            ({ω | X 0 ω = u ∧ X 1 ω = u} ∪ {ω | X 0 ω = u ∧ X 1 ω = v}) := by
          filter_upwards [h1uv] with ω hω
          simp only [Set.mem_ofPred_eq, Set.mem_union]
          exact ⟨fun h0 ↦ hω.imp (fun h1 ↦ ⟨h0, h1⟩) (fun h1 ↦ ⟨h0, h1⟩),
            fun h ↦ h.elim (fun h0 ↦ h0.1) (fun h0 ↦ h0.1)⟩
        rw [measure_congr hae_eq, measure_union hdisj ((hm_set 0 u).inter (hm_set 1 v))]
      have hmarg : P {ω | X 1 ω = u} = P {ω | X 0 ω = u} := by
        have hpre : ∀ t : ℤ, {ω | X t ω = u} = X t ⁻¹' {u} := fun _ ↦ rfl
        rw [hpre 1, hpre 0, ← Measure.map_apply (hX.1 1) (measurableSet_singleton u),
          ← Measure.map_apply (hX.1 0) (measurableSet_singleton u),
          (hstat.identDistrib_coord 1 0).map_eq]
      have hdiag : {ω | X 1 ω = u ∧ X 0 ω = u} = {ω | X 0 ω = u ∧ X 1 ω = u} := by
        ext ω; simp only [Set.mem_ofPred_eq, and_comm]
      rw [hmarg, hsplit1, hdiag] at hsplit0
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _),
        ← ENNReal.ofReal_toReal (measure_ne_top P {ω | X 0 ω = u ∧ X 1 ω = v})]
      congr 1
      have hreal := congrArg ENNReal.toReal hsplit0
      rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
        ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hreal
      linarith
    have h_zero : ∀ (t : ℤ) (z : E), z ≠ a → z ≠ b → P {ω | X t ω = z} = 0 := fun t z hza hzb ↦
      measure_mono_null (s := {ω | X t ω = z}) (t := {ω | ¬(X t ω = a ∨ X t ω = b)})
        (fun ω (hz : X t ω = z) (hω : X t ω = a ∨ X t ω = b) ↦
          hω.elim (fun ha ↦ hza (hz.symm.trans ha)) (fun hb ↦ hzb (hz.symm.trans hb)))
        (ae_iff.mp (h2 t))
    intro x y
    by_cases hxy : x = y
    · rw [hxy]; congr 1; ext ω; simp only [Set.mem_ofPred_eq, and_comm]
    · by_cases hxa : x = a
      · by_cases hyb : y = b
        · rw [hxa, hyb]; exact h_ab a b (by rwa [← hxa, ← hyb]) (h2 0) (h2 1)
        · have hya : y ≠ a := fun h ↦ hxy (hxa.trans h.symm)
          rw [measure_mono_null (s := {ω | X 1 ω = x ∧ X 0 ω = y}) (t := {ω | X 0 ω = y})
              (fun ω (h : X 1 ω = x ∧ X 0 ω = y) ↦ h.2) (h_zero 0 y hya hyb),
            measure_mono_null (s := {ω | X 0 ω = x ∧ X 1 ω = y}) (t := {ω | X 1 ω = y})
              (fun ω (h : X 0 ω = x ∧ X 1 ω = y) ↦ h.2) (h_zero 1 y hya hyb)]
      · by_cases hxb : x = b
        · by_cases hya : y = a
          · rw [hxb, hya]; exact h_ab b a (by rwa [← hxb, ← hya])
              ((h2 0).mono fun _ ↦ Or.symm) ((h2 1).mono fun _ ↦ Or.symm)
          · have hyb : y ≠ b := fun h ↦ hxy (hxb.trans h.symm)
            rw [measure_mono_null (s := {ω | X 1 ω = x ∧ X 0 ω = y}) (t := {ω | X 0 ω = y})
                (fun ω (h : X 1 ω = x ∧ X 0 ω = y) ↦ h.2) (h_zero 0 y hya hyb),
              measure_mono_null (s := {ω | X 0 ω = x ∧ X 1 ω = y}) (t := {ω | X 1 ω = y})
                (fun ω (h : X 0 ω = x ∧ X 1 ω = y) ↦ h.2) (h_zero 1 y hya hyb)]
        · rw [measure_mono_null (s := {ω | X 1 ω = x ∧ X 0 ω = y}) (t := {ω | X 1 ω = x})
              (fun ω (h : X 1 ω = x ∧ X 0 ω = y) ↦ h.1) (h_zero 1 x hxa hxb),
            measure_mono_null (s := {ω | X 0 ω = x ∧ X 1 ω = y}) (t := {ω | X 0 ω = x})
              (fun ω (h : X 0 ω = x ∧ X 1 ω = y) ↦ h.1) (h_zero 0 x hxa hxb)]
  ext S hS
  have h10 : Measurable (fun ω ↦ (X 1 ω, X 0 ω)) := (hX.1 1).prodMk (hX.1 0)
  have h01 : Measurable (fun ω ↦ (X 0 ω, X 1 ω)) := (hX.1 0).prodMk (hX.1 1)
  rw [Measure.map_apply h10 hS, Measure.map_apply h01 hS]
  let T : Finset (E × E) := {a, b} ×ˢ {a, b}
  have hsub1 : (fun ω ↦ (X 1 ω, X 0 ω)) ⁻¹' S =ᵐ[P]
      ⋃ p ∈ T.filter (· ∈ S), {ω | X 1 ω = p.1 ∧ X 0 ω = p.2} := by
    filter_upwards [hae] with ω ⟨h0, h1⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq, T]
    exact ⟨fun hωS ↦ ⟨(X 1 ω, X 0 ω), ⟨⟨h1, h0⟩, hωS⟩, rfl, rfl⟩,
      fun ⟨_, ⟨_, hpS⟩, h1', h0'⟩ ↦ h1' ▸ h0' ▸ hpS⟩
  have hsub2 : (fun ω ↦ (X 0 ω, X 1 ω)) ⁻¹' S =ᵐ[P]
      ⋃ p ∈ T.filter (· ∈ S), {ω | X 0 ω = p.1 ∧ X 1 ω = p.2} := by
    filter_upwards [hae] with ω ⟨h0, h1⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq, T]
    exact ⟨fun hωS ↦ ⟨(X 0 ω, X 1 ω), ⟨⟨h0, h1⟩, hωS⟩, rfl, rfl⟩,
      fun ⟨_, ⟨_, hpS⟩, h0', h1'⟩ ↦ h0' ▸ h1' ▸ hpS⟩
  have hmeas1 : ∀ p : E × E, MeasurableSet {ω | X 1 ω = p.1 ∧ X 0 ω = p.2} := fun p ↦
    ((hX.1 1) (measurableSet_singleton p.1)).inter ((hX.1 0) (measurableSet_singleton p.2))
  have hmeas2 : ∀ p : E × E, MeasurableSet {ω | X 0 ω = p.1 ∧ X 1 ω = p.2} := fun p ↦
    ((hX.1 0) (measurableSet_singleton p.1)).inter ((hX.1 1) (measurableSet_singleton p.2))
  rw [measure_congr hsub1, measure_congr hsub2,
    measure_biUnion_finset (fun p₁ _ p₂ _ hne ↦ Set.disjoint_left.mpr
      fun ω (h1 : X 1 ω = p₁.1 ∧ X 0 ω = p₁.2) (h2 : X 1 ω = p₂.1 ∧ X 0 ω = p₂.2) ↦
        hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))) (fun p _ ↦ hmeas1 p),
    measure_biUnion_finset (fun p₁ _ p₂ _ hne ↦ Set.disjoint_left.mpr
      fun ω (h1 : X 0 ω = p₁.1 ∧ X 1 ω = p₁.2) (h2 : X 0 ω = p₂.1 ∧ X 1 ω = p₂.2) ↦
        hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))) (fun p _ ↦ hmeas2 p)]
  exact Finset.sum_congr rfl fun p _ ↦ hcell p.1 p.2

/-- Every strictly stationary two-state Markov chain is reversible. -/
theorem IsTwoState.isReversible {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hstat : IsStrictlyStationary X P) (hX : IsMarkovChain X P) (h2 : IsTwoState X) :
    IsReversible X P :=
  let ⟨_, _, hab⟩ := h2
  isReversible_of_twoState_ae hstat hX fun t ↦ ae_of_all P (hab t)

end ReversibilityAndPart5

/-! ### 4. Theorem 1.2: Equivalent Characterizations of Mixing Rates -/

section Theorem12

/-- For any strictly stationary, reversible Markov chain `X` and `0 < r < 1`,
the following four conditions are equivalent:
(i) `rhoMixingCoeff X P 1 ≤ r`;
(ii) `∀ n ≥ 1, rhoMixingCoeff X P n ≤ r ^ n`;
(iii) `∀ n ≥ 1, alphaMixingCoeff X P n ≤ r ^ n`;
(iv) `alphaMixingCoeff X P n = O(r ^ n)` as `n → ∞`. -/
theorem tfae_mixing_rates_of_reversible_markov {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hstat : IsStrictlyStationary X P) (hX : IsMarkovChain X P) (hrev : IsReversible X P)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    List.TFAE
      [rhoMixingCoeff X P 1 ≤ r,
       ∀ n ≥ 1, rhoMixingCoeff X P n ≤ r ^ n,
       ∀ n ≥ 1, alphaMixingCoeff X P n ≤ r ^ n,
       Asymptotics.IsBigO atTop (alphaMixingCoeff X P) (fun n ↦ r ^ n)] := by
  tfae_have 1 → 2 := fun h n hn ↦ by
    rw [hrev.rhoMixingCoeff_eq_pow hstat hX hn]
    exact pow_le_pow_left₀ (rhoMixingCoeff_nonneg X P 1) h n
  tfae_have 2 → 3 := fun h n hn ↦ by
    have h4 : 4 * alphaMixingCoeff X P n ≤ rhoMixingCoeff X P n := by
      rw [alphaMixingCoeff_def, rhoMixingCoeff_def]
      exact four_mul_alphaDep_le_rhoDep (ProbabilityTheory.pastSigma_le hX.1 0)
        (ProbabilityTheory.futureSigma_le hX.1 n)
    linarith [h n hn, alphaMixingCoeff_nonneg X P n]
  tfae_have 3 → 4 := fun h ↦ by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (alphaMixingCoeff_nonneg X P n), abs_of_nonneg (pow_nonneg hr0.le n)]
    exact h n hn
  tfae_have 4 → 1 := by
    intro hO
    rw [Asymptotics.isBigO_iff] at hO
    rcases hO with ⟨C, hC_ev⟩
    by_contra! hlt
    let s : ℝ := (r + rhoMixingCoeff X P 1) / 2
    have hrs : r < s := by dsimp [s]; linarith
    have hs_pos : 0 < s := hr0.trans hrs
    have hs_lt : s < rhoMixingCoeff X P 1 := by dsimp [s]; linarith
    have hsymm1 : rhoMixingCoeff X P 1 = rhoDep (rvSigma (X 1)) (rvSigma (X 0)) P := by
      rw [hX.rhoMixingCoeff_eq_rvSigma 1, rhoDep_comm]; rfl
    rw [hsymm1, rhoDep_eq_sSup_condExp (rvSigma_le (hX.1 0))] at hs_lt
    have hex_bdd : ∃ u : ℝ, u ∈ {u : ℝ | ∃ Y : Ω → ℝ, Measurable[rvSigma (X 1)] Y ∧
        MemLp Y 2 P ∧ ∫ ω, Y ω ∂P = 0 ∧
        u = (eLpNorm P[Y | rvSigma (X 0)] 2 P).toReal / (eLpNorm Y 2 P).toReal} ∧ s < u :=
      exists_lt_of_lt_csSup
        ⟨0, 0, measurable_const, MemLp.zero, by simp, by simp [condExp_zero]⟩ hs_lt
    rcases hex_bdd with ⟨u, ⟨W, hWm, hWL2, hW0, rfl⟩, hsu⟩
    have hW_pos : 0 < (eLpNorm W 2 P).toReal := by
      by_contra hle
      have h0 : (eLpNorm W 2 P).toReal = 0 := le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
      rw [h0, div_zero] at hsu; linarith
    obtain ⟨φ_raw, hφ_raw_m, hφ_raw_eq⟩ := Measurable.exists_eq_measurable_comp hWm
    have hmap10 : P.map (X 1) = P.map (X 0) := (hstat.identDistrib_coord 1 0).map_eq
    have hW0_L2 : MemLp (fun ω ↦ φ_raw (X 0 ω)) 2 P := by
      change MemLp (φ_raw ∘ X 0) 2 P
      rw [← memLp_map_measure_iff hφ_raw_m.aestronglyMeasurable (hX.1 0).aemeasurable, ← hmap10,
        memLp_map_measure_iff hφ_raw_m.aestronglyMeasurable (hX.1 1).aemeasurable]
      exact hφ_raw_eq.symm ▸ hWL2
    let trunc : ℕ → E → ℝ := fun R x ↦ max (-(R : ℝ)) (min (R : ℝ) (φ_raw x))
    let truncC : ℕ → E → ℝ := fun R x ↦ trunc R x - ∫ ω, trunc R (X 0 ω) ∂P
    have htrunc_m : ∀ R, Measurable (trunc R) := fun R ↦
      measurable_const.max (measurable_const.min hφ_raw_m)
    have htrunc_bdd : ∀ R x, |trunc R x| ≤ R := fun R x ↦ abs_le.mpr
      ⟨le_max_left _ _, max_le (neg_le_self (Nat.cast_nonneg R)) (min_le_left _ _)⟩
    have htrunc_diff : ∀ R ω, ‖trunc R (X 0 ω) - φ_raw (X 0 ω)‖ ^ 2 ≤
        |φ_raw (X 0 ω)| ^ 2 := fun R ω ↦ by
      rw [Real.norm_eq_abs]
      have hle : |trunc R (X 0 ω) - φ_raw (X 0 ω)| ≤ |φ_raw (X 0 ω)| := by
        dsimp [trunc]; rcases le_total (φ_raw (X 0 ω)) (R : ℝ) with h1 | h1
        · rw [min_eq_right h1]
          rcases le_total (-(R : ℝ)) (φ_raw (X 0 ω)) with h2 | h2
          · rw [max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
          · rw [max_eq_left h2]
            have hneg : φ_raw (X 0 ω) ≤ 0 := h2.trans (neg_nonpos.mpr (Nat.cast_nonneg R))
            rw [abs_of_nonpos hneg, abs_of_nonneg (by linarith)]; linarith
        · have hR_pos : -(R : ℝ) ≤ (R : ℝ) := neg_le_self (Nat.cast_nonneg R)
          rw [min_eq_left h1, max_eq_right hR_pos]
          have hpos : 0 ≤ φ_raw (X 0 ω) := (Nat.cast_nonneg R).trans h1
          rw [abs_of_nonneg hpos, abs_of_nonpos (by linarith)]; linarith
      exact sq_le_sq' (by linarith [abs_nonneg (trunc R (X 0 ω) - φ_raw (X 0 ω))]) hle
    have h_l2_sq_tendsto : Tendsto (fun R : ℕ ↦ ∫ ω, (trunc R (X 0 ω) - φ_raw (X 0 ω)) ^ 2 ∂P)
        atTop (nhds 0) := by
      have hdom : Integrable (fun ω ↦ |φ_raw (X 0 ω)| ^ 2) P :=
        (hW0_L2.integrable_sq).congr (ae_of_all P fun ω ↦ by simp [sq_abs])
      have hdom_tend := tendsto_integral_of_dominated_convergence
        (fun ω ↦ |φ_raw (X 0 ω)| ^ 2)
        (fun R ↦ ((htrunc_m R).comp (hX.1 0) |>.sub
          (hφ_raw_m.comp (hX.1 0))).pow_const 2 |>.aestronglyMeasurable) hdom
        (fun R ↦ ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using htrunc_diff R ω)
        (ae_of_all P fun ω ↦ by
          obtain ⟨N, hN⟩ := exists_nat_ge |φ_raw (X 0 ω)|
          exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun R hR ↦ by
            have hRN : |φ_raw (X 0 ω)| ≤ (R : ℝ) := hN.trans (by exact_mod_cast hR)
            rcases abs_le.mp hRN with ⟨hlo, hhi⟩
            dsimp [trunc]; rw [min_eq_right hhi, max_eq_right hlo, sub_self, sq, zero_mul]⟩))
      rw [integral_zero] at hdom_tend
      exact hdom_tend
    have h_l2_tendsto : Tendsto (fun R : ℕ ↦
        (eLpNorm (fun ω ↦ trunc R (X 0 ω) - φ_raw (X 0 ω)) 2 P).toReal) atTop (nhds 0) := by
      have hsqrt := (Continuous.tendsto Real.continuous_sqrt 0).comp h_l2_sq_tendsto
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun R ↦ (eLpNorm_two_toReal_eq_sqrt_integral_sq ?_).symm
      exact (memLp_two_of_ae_bdd ((htrunc_m R).comp (hX.1 0))
        (ae_of_all P fun ω ↦ htrunc_bdd R _)).sub hW0_L2
    have h_mean_tendsto : Tendsto (fun R : ℕ ↦ ∫ ω, trunc R (X 0 ω) ∂P) atTop (nhds 0) := by
      have hW_fun : (fun ω ↦ φ_raw (X 1 ω)) = W := hφ_raw_eq.symm
      have hW0_int0 : ∫ ω, φ_raw (X 0 ω) ∂P = 0 := by
        have hL := integral_map (μ := P) (hX.1 0).aemeasurable hφ_raw_m.aestronglyMeasurable
        have hR := integral_map (μ := P) (hX.1 1).aemeasurable hφ_raw_m.aestronglyMeasurable
        change ∫ ω, φ_raw (X 0 ω) ∂P = 0
        rw [← hL, ← hmap10, hR]; exact hW_fun ▸ hW0
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun R ↦ ?_) h_l2_tendsto)
      let fR : Ω → ℝ := fun ω ↦ trunc R (X 0 ω) - φ_raw (X 0 ω)
      have hint_t0 : Integrable (fun ω ↦ trunc R (X 0 ω)) P :=
        (memLp_two_of_ae_bdd ((htrunc_m R).comp (hX.1 0))
          (ae_of_all P fun ω ↦ htrunc_bdd R _)).integrable one_le_two
      have hfR_L2 : MemLp fR 2 P := (memLp_two_of_ae_bdd ((htrunc_m R).comp (hX.1 0))
        (ae_of_all P fun ω ↦ htrunc_bdd R _)).sub hW0_L2
      have hfR_int : Integrable fR P := hfR_L2.integrable one_le_two
      have hint_sub : ∫ ω, trunc R (X 0 ω) ∂P = ∫ ω, fR ω ∂P := by
        dsimp [fR]
        rw [integral_sub hint_t0 (hW0_L2.integrable one_le_two), hW0_int0, sub_zero]
      rw [Real.norm_eq_abs, hint_sub]
      refine abs_integral_le_integral_abs.trans ?_
      let μ := ∫ ω, |fR ω| ∂P
      have hnonneg : 0 ≤ ∫ ω, (|fR ω| - μ) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∫ ω, (|fR ω| - μ) ^ 2 ∂P = (∫ ω, fR ω ^ 2 ∂P) - μ ^ 2 := by
        have hlin : (fun ω ↦ (|fR ω| - μ) ^ 2) = fun ω ↦ (fR ω ^ 2 - 2 * μ * |fR ω|) + μ ^ 2 := by
          ext ω; rw [sub_sq, sq_abs]; ring
        rw [hlin]
        have h1 : ∫ ω, ((fR ω ^ 2 - 2 * μ * |fR ω|) + μ ^ 2) ∂P =
            (∫ ω, (fR ω ^ 2 - 2 * μ * |fR ω|) ∂P) + ∫ ω : Ω, μ ^ 2 ∂P :=
          integral_add (hfR_L2.integrable_sq.sub (hfR_int.abs.const_mul (2 * μ)))
            (integrable_const (μ ^ 2))
        have h2 : ∫ ω, (fR ω ^ 2 - 2 * μ * |fR ω|) ∂P =
            (∫ ω, fR ω ^ 2 ∂P) - ∫ ω, (2 * μ) * |fR ω| ∂P :=
          integral_sub hfR_L2.integrable_sq (hfR_int.abs.const_mul (2 * μ))
        rw [h1, h2, integral_const_mul, integral_const, probReal_univ, one_smul]
        change (∫ ω, fR ω ^ 2 ∂P) - (2 * μ) * μ + μ ^ 2 = (∫ ω, fR ω ^ 2 ∂P) - μ ^ 2; ring
      rw [hexp] at hnonneg
      rw [eLpNorm_two_toReal_eq_sqrt_integral_sq hfR_L2]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have h_l2C_tendsto : Tendsto (fun R : ℕ ↦
        (eLpNorm (fun ω ↦ truncC R (X 1 ω) - W ω) 2 P).toReal) atTop (nhds 0) := by
      have hW_fun : (fun ω ↦ φ_raw (X 1 ω)) = W := hφ_raw_eq.symm
      have hsub : ∀ R, (fun ω ↦ truncC R (X 1 ω) - W ω) =
          (fun ω ↦ trunc R (X 1 ω) - φ_raw (X 1 ω)) - fun _ ↦ ∫ ω', trunc R (X 0 ω') ∂P :=
        fun R ↦ by ext ω; dsimp [truncC]; rw [hφ_raw_eq]; simp; ring
      have h0_eq : ∀ R, (eLpNorm (fun ω ↦ trunc R (X 1 ω) - φ_raw (X 1 ω)) 2 P).toReal =
          (eLpNorm (fun ω ↦ trunc R (X 0 ω) - φ_raw (X 0 ω)) 2 P).toReal := fun R ↦ by
        have hL2_1 : MemLp (fun ω ↦ trunc R (X 1 ω) - φ_raw (X 1 ω)) 2 P :=
          (memLp_two_of_ae_bdd ((htrunc_m R).comp (hX.1 1))
            (ae_of_all P fun ω ↦ htrunc_bdd R _)).sub (hW_fun ▸ hWL2)
        have hL2_0 : MemLp (fun ω ↦ trunc R (X 0 ω) - φ_raw (X 0 ω)) 2 P :=
          (memLp_two_of_ae_bdd ((htrunc_m R).comp (hX.1 0))
            (ae_of_all P fun ω ↦ htrunc_bdd R _)).sub hW0_L2
        rw [eLpNorm_two_toReal_eq_sqrt_integral_sq hL2_1,
          eLpNorm_two_toReal_eq_sqrt_integral_sq hL2_0]
        congr 1
        let d : E → ℝ := fun x ↦ (trunc R x - φ_raw x) ^ 2
        have hd : Measurable d := ((htrunc_m R).sub hφ_raw_m).pow_const 2
        have hL := integral_map (μ := P) (hX.1 1).aemeasurable hd.aestronglyMeasurable
        have hR := integral_map (μ := P) (hX.1 0).aemeasurable hd.aestronglyMeasurable
        change ∫ ω, d (X 1 ω) ∂P = ∫ ω, d (X 0 ω) ∂P
        rw [← hL, hmap10, hR]
      refine squeeze_zero
        (g := fun R ↦ (eLpNorm (fun ω ↦ trunc R (X 0 ω) - φ_raw (X 0 ω)) 2 P).toReal +
          |∫ ω', trunc R (X 0 ω') ∂P|)
        (fun _ ↦ ENNReal.toReal_nonneg) (fun R ↦ ?_) ?_
      · have hL2_diff : MemLp (fun ω ↦ trunc R (X 1 ω) - φ_raw (X 1 ω)) 2 P :=
          (memLp_two_of_ae_bdd ((htrunc_m R).comp (hX.1 1))
            (ae_of_all P fun ω ↦ htrunc_bdd R _)).sub (hW_fun ▸ hWL2)
        have htri : (eLpNorm (fun ω ↦ truncC R (X 1 ω) - W ω) 2 P).toReal ≤
            (eLpNorm (fun ω ↦ trunc R (X 1 ω) - φ_raw (X 1 ω)) 2 P).toReal +
              (eLpNorm (fun _ : Ω ↦ ∫ ω', trunc R (X 0 ω') ∂P) 2 P).toReal := by
          rw [hsub R, ← ENNReal.toReal_add hL2_diff.eLpNorm_ne_top (memLp_const _).eLpNorm_ne_top]
          exact ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨hL2_diff.eLpNorm_ne_top, (memLp_const _).eLpNorm_ne_top⟩)
            (eLpNorm_sub_le (f := fun ω ↦ trunc R (X 1 ω) - φ_raw (X 1 ω))
              (g := fun _ ↦ ∫ ω', trunc R (X 0 ω') ∂P) one_le_two)
        rw [h0_eq R] at htri
        have hc : (eLpNorm (fun _ : Ω ↦ ∫ ω', trunc R (X 0 ω') ∂P) 2 P).toReal =
            |∫ ω', trunc R (X 0 ω') ∂P| := by
          rw [eLpNorm_two_toReal_eq_sqrt_integral_sq (memLp_const _), integral_const,
            probReal_univ, one_smul, Real.sqrt_sq_eq_abs]
        exact htri.trans_eq (by rw [hc])
      · have h_abs : Tendsto (fun R : ℕ ↦ |∫ ω', trunc R (X 0 ω') ∂P|) atTop (nhds 0) := by
          have h := (continuous_abs.tendsto 0).comp h_mean_tendsto
          rw [abs_zero] at h
          exact h.congr fun _ ↦ rfl
        simpa only [add_zero] using h_l2_tendsto.add h_abs
    have htri_diff : ∀ {u v : Ω → ℝ}, MemLp u 2 P → MemLp v 2 P →
        |(eLpNorm u 2 P).toReal - (eLpNorm v 2 P).toReal| ≤ (eLpNorm (u - v) 2 P).toReal := by
      intro u v hu hv
      have h1 : (eLpNorm u 2 P).toReal ≤ (eLpNorm (u - v) 2 P).toReal + (eLpNorm v 2 P).toReal := by
        rw [← ENNReal.toReal_add (hu.sub hv).eLpNorm_ne_top hv.eLpNorm_ne_top]
        refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨(hu.sub hv).eLpNorm_ne_top, hv.eLpNorm_ne_top⟩) ?_
        simpa only [sub_add_cancel] using eLpNorm_add_le (f := u - v) (g := v) one_le_two
      have h2 : (eLpNorm v 2 P).toReal ≤ (eLpNorm (u - v) 2 P).toReal + (eLpNorm u 2 P).toReal := by
        rw [← ENNReal.toReal_add (hu.sub hv).eLpNorm_ne_top hu.eLpNorm_ne_top]
        refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨(hu.sub hv).eLpNorm_ne_top, hu.eLpNorm_ne_top⟩) ?_
        have heq : v = -(u - v) + u := by ext ω; simp
        conv_lhs => rw [heq]
        simpa only [eLpNorm_neg] using eLpNorm_add_le (f := -(u - v)) (g := u) one_le_two
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hnorm_tendsto : Tendsto (fun R : ℕ ↦ (eLpNorm (fun ω ↦ truncC R (X 1 ω)) 2 P).toReal)
        atTop (nhds (eLpNorm W 2 P).toReal) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun R ↦ ?_) h_l2C_tendsto)
      have hL2C : MemLp (fun ω ↦ truncC R (X 1 ω)) 2 P :=
        (memLp_two_of_ae_bdd ((htrunc_m R).comp (hX.1 1))
          (ae_of_all P fun ω ↦ htrunc_bdd R _)).sub (memLp_const _)
      rw [Real.norm_eq_abs]; exact htri_diff hL2C hWL2
    have hce_tendsto : Tendsto
        (fun R : ℕ ↦ (eLpNorm P[fun ω ↦ truncC R (X 1 ω) | rvSigma (X 0)] 2 P).toReal)
        atTop (nhds (eLpNorm P[W | rvSigma (X 0)] 2 P).toReal) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun R ↦ ?_) h_l2C_tendsto)
      have hL2C : MemLp (fun ω ↦ truncC R (X 1 ω)) 2 P :=
        (memLp_two_of_ae_bdd ((htrunc_m R).comp (hX.1 1))
          (ae_of_all P fun ω ↦ htrunc_bdd R _)).sub (memLp_const _)
      have hce_diff : (eLpNorm (P[fun ω ↦ truncC R (X 1 ω) | rvSigma (X 0)] -
          P[W | rvSigma (X 0)]) 2 P).toReal ≤
          (eLpNorm (fun ω ↦ truncC R (X 1 ω) - W ω) 2 P).toReal := by
        have hsub : P[fun ω ↦ truncC R (X 1 ω) | rvSigma (X 0)] - P[W | rvSigma (X 0)] =ᵐ[P]
            P[fun ω ↦ truncC R (X 1 ω) - W ω | rvSigma (X 0)] :=
          (condExp_sub (hL2C.integrable one_le_two) (hWL2.integrable one_le_two)
            (rvSigma (X 0))).symm
        rw [eLpNorm_congr_ae hsub]
        exact ENNReal.toReal_mono (hL2C.sub hWL2).eLpNorm_ne_top
          (eLpNorm_condExp_le_eLpNorm _ one_le_two)
      rw [Real.norm_eq_abs]
      exact (htri_diff (hL2C.condExp one_le_two) (hWL2.condExp one_le_two)).trans hce_diff
    have hgap : s * (eLpNorm W 2 P).toReal < (eLpNorm P[W | rvSigma (X 0)] 2 P).toReal :=
      (lt_div_iff₀ hW_pos).mp hsu
    have hdiff_tendsto : Tendsto (fun R : ℕ ↦
        (eLpNorm P[fun ω ↦ truncC R (X 1 ω) | rvSigma (X 0)] 2 P).toReal -
          s * (eLpNorm (fun ω ↦ truncC R (X 1 ω)) 2 P).toReal) atTop
        (nhds ((eLpNorm P[W | rvSigma (X 0)] 2 P).toReal - s * (eLpNorm W 2 P).toReal)) :=
      hce_tendsto.sub (tendsto_const_nhds.mul hnorm_tendsto)
    obtain ⟨R, hR_pos, hR_gap⟩ := ((hdiff_tendsto.eventually
      (Ioi_mem_nhds (sub_pos.mpr hgap))).and
      ((hnorm_tendsto.eventually (Ioi_mem_nhds hW_pos)))).exists
    let ν := (eLpNorm (fun ω ↦ truncC R (X 1 ω)) 2 P).toReal
    have hν_pos : 0 < ν := hR_gap
    let φ₀ : E → ℝ := fun x ↦ truncC R x / ν
    have hφ₀_m : Measurable φ₀ := ((htrunc_m R).sub measurable_const).div_const ν
    let M : ℝ := ((R : ℝ) + |∫ ω, trunc R (X 0 ω) ∂P|) / ν
    have hM_nonneg : 0 ≤ M := by positivity
    have hφ₀_bdd : ∀ x, |φ₀ x| ≤ M := fun x ↦ by
      dsimp [φ₀, truncC, M]; rw [abs_div, abs_of_pos hν_pos]
      refine div_le_div_of_nonneg_right ?_ hν_pos.le
      exact (abs_sub _ _).trans (add_le_add (htrunc_bdd R x) le_rfl)
    have hφ₀_int0 : ∫ ω, φ₀ (X 0 ω) ∂P = 0 := by
      have hint_t0 : Integrable (fun ω ↦ trunc R (X 0 ω)) P :=
        (memLp_two_of_ae_bdd ((htrunc_m R).comp (hX.1 0))
          (ae_of_all P fun ω ↦ htrunc_bdd R _)).integrable one_le_two
      dsimp [φ₀, truncC]; simp_rw [div_eq_mul_inv]
      rw [integral_mul_const, integral_sub hint_t0 (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_self, zero_mul]
    have hφ₀_sq1 : ∫ ω, φ₀ (X 0 ω) ^ 2 ∂P = 1 := by
      have hL2_1 : MemLp (fun ω ↦ truncC R (X 1 ω)) 2 P :=
        (memLp_two_of_ae_bdd ((htrunc_m R).comp (hX.1 1))
          (ae_of_all P fun ω ↦ htrunc_bdd R _)).sub (memLp_const _)
      have hν_sq : ∫ ω, truncC R (X 0 ω) ^ 2 ∂P = ν ^ 2 := by
        have heq_sq : ∫ ω, truncC R (X 0 ω) ^ 2 ∂P = ∫ ω, truncC R (X 1 ω) ^ 2 ∂P := by
          let d : E → ℝ := fun x ↦ truncC R x ^ 2
          have hd : Measurable d := ((htrunc_m R).sub measurable_const).pow_const 2
          have hL := integral_map (μ := P) (hX.1 0).aemeasurable hd.aestronglyMeasurable
          have hR := integral_map (μ := P) (hX.1 1).aemeasurable hd.aestronglyMeasurable
          change ∫ ω, d (X 0 ω) ∂P = ∫ ω, d (X 1 ω) ∂P
          rw [← hL, ← hmap10, hR]
        rw [heq_sq, ← Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
          ← eLpNorm_two_toReal_eq_sqrt_integral_sq hL2_1]
      simp only [φ₀, div_pow, integral_div, hν_sq]
      exact div_self (pow_ne_zero 2 hν_pos.ne')
    have hs_ce : s ^ 2 < ∫ ω, (P[fun ω ↦ φ₀ (X 1 ω) | rvSigma (X 0)] ω) ^ 2 ∂P := by
      have hL2_1 : MemLp (fun ω ↦ truncC R (X 1 ω)) 2 P :=
        (memLp_two_of_ae_bdd ((htrunc_m R).comp (hX.1 1))
          (ae_of_all P fun ω ↦ htrunc_bdd R _)).sub (memLp_const _)
      have hL2_φ1 : MemLp (fun ω ↦ φ₀ (X 1 ω)) 2 P :=
        memLp_two_of_ae_bdd (hφ₀_m.comp (hX.1 1)) (ae_of_all P fun ω ↦ hφ₀_bdd _)
      have hce_sc : P[fun ω ↦ φ₀ (X 1 ω) | rvSigma (X 0)] =ᵐ[P]
          fun ω ↦ ν⁻¹ * P[fun ω ↦ truncC R (X 1 ω) | rvSigma (X 0)] ω := by
        have hfun : (fun ω ↦ φ₀ (X 1 ω)) = ν⁻¹ • fun ω ↦ truncC R (X 1 ω) := by
          ext ω; simp [φ₀, div_eq_inv_mul]
        rw [hfun]
        exact condExp_smul ν⁻¹ (fun ω ↦ truncC R (X 1 ω)) (rvSigma (X 0))
      have hce_norm : (eLpNorm P[fun ω ↦ φ₀ (X 1 ω) | rvSigma (X 0)] 2 P).toReal =
          (eLpNorm P[fun ω ↦ truncC R (X 1 ω) | rvSigma (X 0)] 2 P).toReal / ν := by
        rw [eLpNorm_congr_ae hce_sc,
          eLpNorm_two_toReal_eq_sqrt_integral_sq ((hL2_1.condExp one_le_two).const_mul ν⁻¹),
          eLpNorm_two_toReal_eq_sqrt_integral_sq (hL2_1.condExp one_le_two)]
        have hsq_eq : (fun ω ↦ (ν⁻¹ * P[fun ω ↦ truncC R (X 1 ω) | rvSigma (X 0)] ω) ^ 2) =
            fun ω ↦ (ν⁻¹) ^ 2 * (P[fun ω ↦ truncC R (X 1 ω) | rvSigma (X 0)] ω) ^ 2 := by
          ext ω; ring
        rw [hsq_eq, integral_const_mul,
          Real.sqrt_mul (sq_nonneg _) _,
          Real.sqrt_sq (inv_pos.mpr hν_pos).le, div_eq_inv_mul]
      have hs_lt_ce : s < (eLpNorm P[fun ω ↦ φ₀ (X 1 ω) | rvSigma (X 0)] 2 P).toReal := by
        rw [hce_norm, lt_div_iff₀ hν_pos]; linarith
      rw [← Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
        ← eLpNorm_two_toReal_eq_sqrt_integral_sq (hL2_φ1.condExp one_le_two)]
      exact pow_lt_pow_left₀ hs_lt_ce hs_pos.le (by norm_num)
    let exFun : (g : E → ℝ) → ∃ h₀ : E → ℝ, Measurable h₀ ∧
        P[fun ω ↦ g (X 1 ω) | rvSigma (X 0)] = h₀ ∘ X 0 := fun g ↦
      Measurable.exists_eq_measurable_comp
        (stronglyMeasurable_condExp (m := rvSigma (X 0)) (f := fun ω ↦ g (X 1 ω))
          (μ := P)).measurable
    let step : {g : E → ℝ // Measurable g ∧ ∀ x, |g x| ≤ M} →
        {g : E → ℝ // Measurable g ∧ ∀ x, |g x| ≤ M} := fun ⟨g, _, _⟩ ↦
      let h₀ := Classical.choose (exFun g)
      ⟨fun x ↦ max (-M) (min M (h₀ x)),
        measurable_const.max (measurable_const.min (Classical.choose_spec (exFun g)).1),
        fun x ↦ abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hM_nonneg) (min_le_left _ _)⟩⟩
    let φSeq : ℕ → {g : E → ℝ // Measurable g ∧ ∀ x, |g x| ≤ M} :=
      Nat.rec ⟨φ₀, hφ₀_m, hφ₀_bdd⟩ (fun _ prev ↦ step prev)
    have hstep_ae : ∀ k, (fun ω ↦ (φSeq (k + 1)).1 (X 0 ω)) =ᵐ[P]
        P[fun ω ↦ (φSeq k).1 (X 1 ω) | rvSigma (X 0)] := fun k ↦ by
      have hspec := Classical.choose_spec (exFun (φSeq k).1)
      have hce_bdd : ∀ᵐ ω ∂P, |P[fun ω ↦ (φSeq k).1 (X 1 ω) | rvSigma (X 0)] ω| ≤ M :=
        ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all P fun ω ↦ (φSeq k).2.2 _)
      filter_upwards [hce_bdd] with ω hω
      have hcomp : P[fun ω ↦ (φSeq k).1 (X 1 ω) | rvSigma (X 0)] ω =
          Classical.choose (exFun (φSeq k).1) (X 0 ω) := congrFun hspec.2 ω
      rw [hcomp] at hω
      rcases abs_le.mp hω with ⟨hlo, hhi⟩
      change max (-M) (min M (Classical.choose (exFun (φSeq k).1) (X 0 ω))) =
        P[fun ω ↦ (φSeq k).1 (X 1 ω) | rvSigma (X 0)] ω
      rw [min_eq_right hhi, max_eq_right hlo]
      exact hcomp.symm
    have hφSeq_cond : ∀ k : ℕ, (fun ω ↦ (φSeq k).1 (X 0 ω)) =ᵐ[P]
        P[fun ω ↦ φ₀ (X (k : ℤ) ω) | rvSigma (X 0)] := fun k ↦ by
      induction k with
      | zero =>
        exact (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (rvSigma_le (hX.1 0))
          ((hφ₀_m.comp (measurable_rvSigma _)).stronglyMeasurable)
          ((memLp_two_of_ae_bdd (hφ₀_m.comp (hX.1 0))
            (ae_of_all P fun ω ↦ hφ₀_bdd _)).integrable one_le_two))).symm
      | succ k ih =>
        have hid : ProbabilityTheory.IdentDistrib (fun ω ↦ (X 1 ω, X ((k + 1 : ℕ) : ℤ) ω))
            (fun ω ↦ (X 0 ω, X (k : ℤ) ω)) P P := by
          refine ⟨((hX.1 1).prodMk (hX.1 _)).aemeasurable,
            ((hX.1 0).prodMk (hX.1 k)).aemeasurable, ?_⟩
          have hm := (identDistrib_pair_shift hstat 1 k).map_eq
          rwa [show (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hm
        have hcond1 : P[fun ω ↦ φ₀ (X ((k + 1 : ℕ) : ℤ) ω) | rvSigma (X 1)] =ᵐ[P]
            fun ω ↦ (φSeq k).1 (X 1 ω) :=
          condExp_comp_eq_of_identDistrib_pair (hX.1 1) (hX.1 ((k + 1 : ℕ) : ℤ))
            (hX.1 0) (hX.1 k) hid hφ₀_m (φSeq k).2.1
            ((memLp_two_of_ae_bdd (hφ₀_m.comp (hX.1 _))
              (ae_of_all P fun ω ↦ hφ₀_bdd _)).integrable one_le_two) ih.symm
        have hmc1 : P[fun ω ↦ φ₀ (X ((k + 1 : ℕ) : ℤ) ω) | pastSigma X 1] =ᵐ[P]
            P[fun ω ↦ φ₀ (X ((k + 1 : ℕ) : ℤ) ω) | rvSigma (X 1)] :=
          hX.condExp_future_eq (memLp_two_of_ae_bdd (hφ₀_m.comp (hX.1 _))
            (ae_of_all P fun ω ↦ hφ₀_bdd _))
            ((hφ₀_m.comp (measurable_rvSigma _)).mono
              (rvSigma_le_futureSigma X (by omega)) le_rfl)
        have htower : P[P[fun ω ↦ φ₀ (X ((k + 1 : ℕ) : ℤ) ω) | pastSigma X 1] | rvSigma (X 0)] =ᵐ[P]
            P[fun ω ↦ φ₀ (X ((k + 1 : ℕ) : ℤ) ω) | rvSigma (X 0)] :=
          condExp_condExp_of_le (rvSigma_le_pastSigma X (by omega))
            (ProbabilityTheory.pastSigma_le hX.1 1)
        exact ((hstep_ae k).trans (condExp_congr_ae hcond1.symm)).trans
          ((condExp_congr_ae hmc1.symm).trans htower)
    have hsymm_step : ∀ i j : ℕ,
        ∫ ω, (φSeq (i + 1)).1 (X 0 ω) * (φSeq j).1 (X 0 ω) ∂P =
          ∫ ω, (φSeq i).1 (X 0 ω) * (φSeq (j + 1)).1 (X 0 ω) ∂P := fun i j ↦ by
      have hmi : MemLp (fun ω ↦ (φSeq i).1 (X 0 ω)) 2 P :=
        memLp_two_of_ae_bdd ((φSeq i).2.1.comp (hX.1 0)) (ae_of_all P fun ω ↦ (φSeq i).2.2 _)
      have hmi1 : MemLp (fun ω ↦ (φSeq i).1 (X 1 ω)) 2 P :=
        memLp_two_of_ae_bdd ((φSeq i).2.1.comp (hX.1 1)) (ae_of_all P fun ω ↦ (φSeq i).2.2 _)
      have hmj : MemLp (fun ω ↦ (φSeq j).1 (X 0 ω)) 2 P :=
        memLp_two_of_ae_bdd ((φSeq j).2.1.comp (hX.1 0)) (ae_of_all P fun ω ↦ (φSeq j).2.2 _)
      have hmj1 : MemLp (fun ω ↦ (φSeq j).1 (X 1 ω)) 2 P :=
        memLp_two_of_ae_bdd ((φSeq j).2.1.comp (hX.1 1)) (ae_of_all P fun ω ↦ (φSeq j).2.2 _)
      have hswap : ∫ ω, (φSeq i).1 (X 1 ω) * (φSeq j).1 (X 0 ω) ∂P =
          ∫ ω, (φSeq i).1 (X 0 ω) * (φSeq j).1 (X 1 ω) ∂P := by
        let F : E × E → ℝ := fun p ↦ (φSeq i).1 p.1 * (φSeq j).1 p.2
        have hF : Measurable F :=
          ((φSeq i).2.1.comp measurable_fst).mul ((φSeq j).2.1.comp measurable_snd)
        have hL := integral_map (μ := P) ((hX.1 1).prodMk (hX.1 0)).aemeasurable
          hF.aestronglyMeasurable
        have hR := integral_map (μ := P) ((hX.1 0).prodMk (hX.1 1)).aemeasurable
          hF.aestronglyMeasurable
        change ∫ ω, F (X 1 ω, X 0 ω) ∂P = ∫ ω, F (X 0 ω, X 1 ω) ∂P
        rw [← hL, ((isReversible_iff_identDistrib_pair hstat hX).mp hrev).map_eq, hR]
      calc ∫ ω, (φSeq (i + 1)).1 (X 0 ω) * (φSeq j).1 (X 0 ω) ∂P
          = ∫ ω, P[fun ω ↦ (φSeq i).1 (X 1 ω) | rvSigma (X 0)] ω * (φSeq j).1 (X 0 ω) ∂P :=
            integral_congr_ae ((hstep_ae i).mono fun ω hω ↦ by
              dsimp only; exact congrArg (· * _) hω)
        _ = ∫ ω, (φSeq i).1 (X 1 ω) * (φSeq j).1 (X 0 ω) ∂P :=
            (integral_mul_condExp_right (rvSigma_le (hX.1 0))
              ((φSeq j).2.1.comp (measurable_rvSigma _)) hmi1 hmj).symm
        _ = ∫ ω, (φSeq i).1 (X 0 ω) * (φSeq j).1 (X 1 ω) ∂P := hswap
        _ = ∫ ω, (φSeq i).1 (X 0 ω) * P[fun ω ↦ (φSeq j).1 (X 1 ω) | rvSigma (X 0)] ω ∂P :=
            integral_mul_condExp_left (rvSigma_le (hX.1 0))
              ((φSeq i).2.1.comp (measurable_rvSigma _)) hmi hmj1
        _ = ∫ ω, (φSeq i).1 (X 0 ω) * (φSeq (j + 1)).1 (X 0 ω) ∂P :=
            integral_congr_ae ((hstep_ae j).symm.mono fun ω hω ↦ by
              dsimp only; exact congrArg (_ * ·) hω)
    have hshift_ij : ∀ s i j : ℕ,
        ∫ ω, (φSeq (i + s)).1 (X 0 ω) * (φSeq j).1 (X 0 ω) ∂P =
          ∫ ω, (φSeq i).1 (X 0 ω) * (φSeq (j + s)).1 (X 0 ω) ∂P := fun s ↦ by
      induction s with
      | zero => intro i j; simp
      | succ s ih =>
        intro i j
        rw [show i + (s + 1) = (i + s) + 1 by ring, hsymm_step (i + s) j, ih i (j + 1)]
        ring_nf
    let a : ℕ → ℝ := fun k ↦ ∫ ω, (φSeq k).1 (X 0 ω) ^ 2 ∂P
    have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have ha0 : a 0 = 1 := hφ₀_sq1
    have ha1 : s ^ 2 < a 1 := by
      refine hs_ce.trans_eq (integral_congr_ae ?_)
      filter_upwards [hφSeq_cond 1] with ω hω
      have h1 : P[fun ω ↦ φ₀ (X ((1 : ℕ) : ℤ) ω) | rvSigma (X 0)] ω =
          P[fun ω ↦ φ₀ (X 1 ω) | rvSigma (X 0)] ω := rfl
      rw [← h1, ← hω]
    have ha_eq : ∀ k : ℕ, a (k + 1) =
        ∫ ω, (φSeq k).1 (X 0 ω) * (φSeq (k + 2)).1 (X 0 ω) ∂P := fun k ↦ by
      change ∫ ω, (φSeq (k + 1)).1 (X 0 ω) ^ 2 ∂P = _
      simp_rw [sq]
      exact hsymm_step k (k + 1)
    have ha_logconv : ∀ k : ℕ, a (k + 1) ^ 2 ≤ a k * a (k + 2) := by
      intro k
      let f₁ := fun ω ↦ (φSeq k).1 (X 0 ω)
      let f₂ := fun ω ↦ (φSeq (k + 2)).1 (X 0 ω)
      have hf₁ : Integrable (fun ω ↦ f₁ ω ^ 2) P :=
        (memLp_two_of_ae_bdd ((φSeq k).2.1.comp (hX.1 0))
          (ae_of_all P fun ω ↦ (φSeq k).2.2 _)).integrable_sq
      have hf₂ : Integrable (fun ω ↦ f₂ ω ^ 2) P :=
        (memLp_two_of_ae_bdd ((φSeq (k + 2)).2.1.comp (hX.1 0))
          (ae_of_all P fun ω ↦ (φSeq (k + 2)).2.2 _)).integrable_sq
      have hf₁₂ : Integrable (fun ω ↦ f₁ ω * f₂ ω) P :=
        (memLp_two_of_ae_bdd ((φSeq k).2.1.comp (hX.1 0))
          (ae_of_all P fun ω ↦ (φSeq k).2.2 _)).integrable_mul
          (memLp_two_of_ae_bdd ((φSeq (k + 2)).2.1.comp (hX.1 0))
            (ae_of_all P fun ω ↦ (φSeq (k + 2)).2.2 _))
      by_cases hak : a k = 0
      · have hzero : ∀ᵐ ω ∂P, f₁ ω ^ 2 = 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf₁).mp hak
        have ha_k1 : a (k + 1) = 0 := by
          rw [ha_eq k]
          refine integral_eq_zero_of_ae (hzero.mono fun ω hω ↦ ?_)
          have : f₁ ω = 0 := sq_eq_zero_iff.mp hω
          simp [f₁, this]
        rw [hak, ha_k1]; norm_num
      · have hak_pos : 0 < a k := lt_of_le_of_ne (ha_nn k) (Ne.symm hak)
        let c : ℝ := a (k + 1) / a k
        have hnonneg : 0 ≤ ∫ ω, (f₂ ω - c * f₁ ω) ^ 2 ∂P :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hexp : ∫ ω, (f₂ ω - c * f₁ ω) ^ 2 ∂P =
            a (k + 2) - 2 * c * a (k + 1) + c ^ 2 * a k := by
          have hlin : (fun ω ↦ (f₂ ω - c * f₁ ω) ^ 2) =
              fun ω ↦ (f₂ ω ^ 2 - (2 * c) * (f₁ ω * f₂ ω)) + c ^ 2 * f₁ ω ^ 2 := by
            ext ω; ring
          rw [hlin]
          have h1 : ∫ ω, ((f₂ ω ^ 2 - (2 * c) * (f₁ ω * f₂ ω)) + c ^ 2 * f₁ ω ^ 2) ∂P =
              (∫ ω, (f₂ ω ^ 2 - (2 * c) * (f₁ ω * f₂ ω)) ∂P) + ∫ ω, c ^ 2 * f₁ ω ^ 2 ∂P :=
            integral_add (hf₂.sub (hf₁₂.const_mul (2 * c))) (hf₁.const_mul (c ^ 2))
          have h2 : ∫ ω, (f₂ ω ^ 2 - (2 * c) * (f₁ ω * f₂ ω)) ∂P =
              (∫ ω, f₂ ω ^ 2 ∂P) - ∫ ω, (2 * c) * (f₁ ω * f₂ ω) ∂P :=
            integral_sub hf₂ (hf₁₂.const_mul (2 * c))
          rw [h1, h2, integral_const_mul, integral_const_mul, ← ha_eq k]
        rw [hexp] at hnonneg
        have hmul := mul_le_mul_of_nonneg_right hnonneg hak_pos.le
        have hclean : (a (k + 2) - 2 * c * a (k + 1) + c ^ 2 * a k) * a k =
            a k * a (k + 2) - a (k + 1) ^ 2 := by
          dsimp [c]; field_simp; ring
        linarith
    have ha_ratio : ∀ k : ℕ, 0 < a k ∧ a 1 * a k ≤ a 0 * a (k + 1) := fun k ↦ by
      induction k with
      | zero => exact ⟨by rw [ha0]; exact zero_lt_one, by ring_nf; exact le_rfl⟩
      | succ k ih =>
        have ha1_pos : 0 < a 1 := (sq_nonneg s).trans_lt ha1
        have hconv := ha_logconv k
        have hstep1 : a 1 * a (k + 1) ≤ a 0 * a (k + 2) := by
          have h1 : (a 1 * a (k + 1)) * a k ≤ (a 0 * a (k + 1)) * a (k + 1) := by
            rw [show (a 1 * a (k + 1)) * a k = (a 1 * a k) * a (k + 1) by ring]
            exact mul_le_mul_of_nonneg_right ih.2 (ha_nn (k + 1))
          have h2 : (a 0 * a (k + 1)) * a (k + 1) = a 0 * a (k + 1) ^ 2 := by ring
          have h3 : a 0 * a (k + 1) ^ 2 ≤ a 0 * (a k * a (k + 2)) :=
            mul_le_mul_of_nonneg_left hconv (ha_nn 0)
          exact le_of_mul_le_mul_right (h1.trans (h2.symm ▸ h3) |>.trans_eq (by ring)) ih.1
        have hk1_pos : 0 < a (k + 1) := by
          have := mul_pos ha1_pos ih.1
          nlinarith [ha0]
        exact ⟨hk1_pos, hstep1⟩
    have ha_pow : ∀ k : ℕ, a 1 ^ k ≤ a k := fun k ↦ by
      induction k with
      | zero => simp [ha0]
      | succ k ih =>
        have h1 : a 1 * a k ≤ a (k + 1) := by simpa [ha0] using (ha_ratio k).2
        calc a 1 ^ (k + 1) = a 1 * a 1 ^ k := pow_succ' _ k
          _ ≤ a 1 * a k := mul_le_mul_of_nonneg_left ih (ha_nn 1)
          _ ≤ a (k + 1) := h1
    have ha_cov : ∀ k : ℕ, a k = ∫ ω, φ₀ (X 0 ω) * φ₀ (X ((2 * k : ℕ) : ℤ) ω) ∂P := fun k ↦ calc
      a k = ∫ ω, (φSeq k).1 (X 0 ω) * (φSeq k).1 (X 0 ω) ∂P := by simp [a, sq]
      _ = ∫ ω, (φSeq 0).1 (X 0 ω) * (φSeq (2 * k)).1 (X 0 ω) ∂P := by
          have h := hshift_ij k 0 k
          rw [zero_add, show k + k = 2 * k by ring] at h; exact h
      _ = ∫ ω, φ₀ (X 0 ω) * P[fun ω ↦ φ₀ (X ((2 * k : ℕ) : ℤ) ω) | rvSigma (X 0)] ω ∂P :=
          integral_congr_ae ((hφSeq_cond (2 * k)).mono fun ω hω ↦ by
            dsimp only; exact congrArg (φ₀ (X 0 ω) * ·) hω)
      _ = ∫ ω, φ₀ (X 0 ω) * φ₀ (X ((2 * k : ℕ) : ℤ) ω) ∂P :=
          (integral_mul_condExp_left (rvSigma_le (hX.1 0)) (hφ₀_m.comp (measurable_rvSigma _))
            (memLp_two_of_ae_bdd (hφ₀_m.comp (hX.1 0)) (ae_of_all P fun ω ↦ hφ₀_bdd _))
            (memLp_two_of_ae_bdd (hφ₀_m.comp (hX.1 _)) (ae_of_all P fun ω ↦ hφ₀_bdd _))).symm
    have h_ub : ∀ k : ℕ, a k ≤ 4 * M ^ 2 * alphaMixingCoeff X P (2 * k) := fun k ↦ by
      rw [ha_cov k, hX.alphaMixingCoeff_eq_rvSigma (2 * k), alphaDep_def]
      have hcov_eq : cov[φ₀ ∘ X 0, φ₀ ∘ X ((2 * k : ℕ) : ℤ); P] =
          ∫ ω, φ₀ (X 0 ω) * φ₀ (X ((2 * k : ℕ) : ℤ) ω) ∂P := by
        have hmap20 : P.map (X ((2 * k : ℕ) : ℤ)) = P.map (X 0) :=
          (hstat.identDistrib_coord _ 0).map_eq
        have hint2 : ∫ ω, φ₀ (X ((2 * k : ℕ) : ℤ) ω) ∂P = 0 := by
          have hL := integral_map (μ := P) (hX.1 ((2 * k : ℕ) : ℤ)).aemeasurable
            hφ₀_m.aestronglyMeasurable
          have hR := integral_map (μ := P) (hX.1 0).aemeasurable hφ₀_m.aestronglyMeasurable
          change ∫ ω, φ₀ (X ((2 * k : ℕ) : ℤ) ω) ∂P = 0
          rw [← hL, hmap20, hR]; exact hφ₀_int0
        have hce := ProbabilityTheory.covariance_eq_sub
          (memLp_two_of_ae_bdd (hφ₀_m.comp (hX.1 0)) (ae_of_all P fun ω ↦ hφ₀_bdd _))
          (memLp_two_of_ae_bdd (hφ₀_m.comp (hX.1 ((2 * k : ℕ) : ℤ)))
            (ae_of_all P fun ω ↦ hφ₀_bdd _))
        change cov[φ₀ ∘ X 0, φ₀ ∘ X ((2 * k : ℕ) : ℤ); P] =
          ∫ ω, φ₀ (X 0 ω) * φ₀ (X ((2 * k : ℕ) : ℤ) ω) ∂P -
            (∫ ω, φ₀ (X 0 ω) ∂P) * ∫ ω, φ₀ (X ((2 * k : ℕ) : ℤ) ω) ∂P at hce
        rw [hce, hφ₀_int0, hint2]; ring
      have h_ib := ProbabilityTheory.abs_covariance_le_four_mul_alphaMixing
        (rvSigma_le (hX.1 0)) (rvSigma_le (hX.1 ((2 * k : ℕ) : ℤ)))
        ((hφ₀_m.comp (measurable_rvSigma _)).stronglyMeasurable)
        ((hφ₀_m.comp (measurable_rvSigma _)).stronglyMeasurable)
        (ae_of_all P fun ω ↦ hφ₀_bdd _) (ae_of_all P fun ω ↦ hφ₀_bdd _)
      rw [hcov_eq] at h_ib
      exact (le_abs_self _).trans (h_ib.trans (by ring_nf; rfl))
    have h2mul : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have h_ratio_tendsto : Tendsto (fun k : ℕ ↦ (s / r) ^ (2 * k)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hr0).mpr hrs)).comp h2mul
    obtain ⟨k, ⟨hk1, hk_big⟩, hkC⟩ := (((eventually_ge_atTop 1).and
      (h_ratio_tendsto.eventually (Filter.eventually_gt_atTop (4 * M ^ 2 * |C|)))).and
      (h2mul.eventually hC_ev)).exists
    have hα_le : alphaMixingCoeff X P (2 * k) ≤ |C| * r ^ (2 * k) := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (alphaMixingCoeff_nonneg X P _),
        abs_of_nonneg (pow_nonneg hr0.le _)] at hkC
      exact hkC.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hr0.le _))
    have h_lo : s ^ (2 * k) < a k := by
      rw [show (2 * k : ℕ) = 2 * k from rfl, pow_mul]
      exact (pow_lt_pow_left₀ ha1 (sq_nonneg s) (by omega)).trans_le (ha_pow k)
    have h_hi : a k ≤ (4 * M ^ 2 * |C|) * r ^ (2 * k) :=
      (h_ub k).trans (by
        calc 4 * M ^ 2 * alphaMixingCoeff X P (2 * k)
            ≤ 4 * M ^ 2 * (|C| * r ^ (2 * k)) := mul_le_mul_of_nonneg_left hα_le (by positivity)
          _ = (4 * M ^ 2 * |C|) * r ^ (2 * k) := by ring)
    have hrk_pos : 0 < r ^ (2 * k) := pow_pos hr0 _
    have h_contra : (s / r) ^ (2 * k) < 4 * M ^ 2 * |C| := by
      rw [div_pow, div_lt_iff₀ hrk_pos]
      exact h_lo.trans_le h_hi
    linarith
  tfae_finish

end Theorem12

end Papers.arxiv_2210_00355
