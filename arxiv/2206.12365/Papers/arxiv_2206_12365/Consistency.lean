module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pearce, Elena A. Erosheva, "On the
   validity of bootstrap uncertainty estimates in the Mallows-Binomial model", arXiv:2206.12365,
   https://arxiv.org/abs/2206.12365. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UniformSLLN
public import Papers.arxiv_2206_12365.Model

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Strong Consistency of the Mallows--Binomial Maximum Likelihood Estimator

Formalizes the KL identifiability, uniform strong law of large numbers, and strong consistency of
the Mallows--Binomial MLE $(\hat{p}, \hat{	heta})$ from Section 2.2 of Pearce and Erosheva
(2022), *On the validity of bootstrap uncertainty estimates in the Mallows-Binomial model*,
`arXiv:2206.12365`, under standard Lean axioms.

## Main declarations

- `paramBox`, `isotonicParamBox`, `popFixedOrderLogLik`, `popLogLik`,
  `isKLIdentifiableOn_popFixedOrderLogLik`, `ae_uniform_tendsto_fixedOrderLogLikCriterion`,
  `ae_tendsto_of_isEmpiricalMaximizerOn_scaledLikelihood`,
  `ae_tendsto_of_isEmpiricalMaximizerOn_logLikCriterion`: KL identifiability, U-SLLN, and strong
  consistency.
- `canonicalMLE`, `measurable_canonicalMLE`, `canonicalMLE_mem_paramBox`,
  `ae_tendsto_canonicalMLE`, `ae_eventually_distinct_and_isEmpiricalMaximizerOn_canonicalMLE`:
  canonical measurable isotonic MLE and strong consistency.

## Source correspondence

- `ms.tex`, §2.2 (lines 109--112): strong MLE consistency on
  $[a, b]^J 	imes [c, d] \subset [0, 1]^J 	imes [0, \infty)$ under pairwise distinct $p_{0j}$.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_12365

/-! ### 4. Parameter Boxes, KL Identifiability, U-SLLN, and Strong MLE Consistency -/

section StrongConsistency

/-- Compact parameter box $[a, b]^J \times [c, d] \subset \mathbb{R}^J \times \mathbb{R}$. -/
def paramBox (J : ℕ) (a b c d : ℝ) : Set ((Fin J → ℝ) × ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Icc a b) ×ˢ Set.Icc c d

/-- Definitional unfolding of `paramBox`. -/
theorem paramBox_def (J : ℕ) (a b c d : ℝ) :
    paramBox J a b c d = Set.pi Set.univ (fun _ ↦ Set.Icc a b) ×ˢ Set.Icc c d := by rw [paramBox]

/-- Membership characterization for `paramBox`. -/
@[simp, grind =]
theorem mem_paramBox_iff {J : ℕ} {a b c d : ℝ} {x : (Fin J → ℝ) × ℝ} :
    x ∈ paramBox J a b c d ↔ (∀ j : Fin J, x.1 j ∈ Set.Icc a b) ∧ x.2 ∈ Set.Icc c d := by
  simp only [paramBox_def, Set.mem_prod, Set.mem_univ_pi]

/-- `paramBox J a b c d` is compact. -/
theorem isCompact_paramBox (J : ℕ) (a b c d : ℝ) : IsCompact (paramBox J a b c d) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc

/-- `paramBox J a b c d` is nonempty when `a ≤ b` and `c ≤ d`. -/
theorem nonempty_paramBox (J : ℕ) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (paramBox J a b c d).Nonempty :=
  ⟨((fun _ ↦ a), c), mem_paramBox_iff.mpr ⟨fun _ ↦ ⟨le_rfl, hab⟩, ⟨le_rfl, hcd⟩⟩⟩

/-- Isotonic parameter cell $\{ (p, \theta) \in [a, b]^J \times [c, d] \mid p \circ \sigma
\text{ monotone} \}$. -/
def isotonicParamBox (J : ℕ) (a b c d : ℝ) (σ : Equiv.Perm (Fin J)) :
    Set ((Fin J → ℝ) × ℝ) := {x ∈ paramBox J a b c d | Monotone (x.1 ∘ σ)}

/-- Definitional unfolding of `isotonicParamBox`. -/
theorem isotonicParamBox_def (J : ℕ) (a b c d : ℝ) (σ : Equiv.Perm (Fin J)) :
    isotonicParamBox J a b c d σ = {x ∈ paramBox J a b c d | Monotone (x.1 ∘ σ)} := by
  rw [isotonicParamBox]

/-- Membership characterization for `isotonicParamBox`. -/
@[simp, grind =]
theorem mem_isotonicParamBox_iff {J : ℕ} {a b c d : ℝ} {σ : Equiv.Perm (Fin J)}
    {x : (Fin J → ℝ) × ℝ} :
    x ∈ isotonicParamBox J a b c d σ ↔ x ∈ paramBox J a b c d ∧ Monotone (x.1 ∘ σ) := Iff.rfl

/-- Every `isotonicParamBox` is compact. -/
theorem isCompact_isotonicParamBox (J : ℕ) (a b c d : ℝ) (σ : Equiv.Perm (Fin J)) :
    IsCompact (isotonicParamBox J a b c d σ) := by
  have hclosed : IsClosed {x : (Fin J → ℝ) × ℝ | Monotone (x.1 ∘ σ)} := by
    rw [show {x : (Fin J → ℝ) × ℝ | Monotone (x.1 ∘ σ)} = ⋂ (i : Fin J) (j : Fin J) (_ : i ≤ j),
        {x : (Fin J → ℝ) × ℝ | x.1 (σ i) ≤ x.1 (σ j)} from by ext x; simp [Monotone]]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le ((continuous_apply (σ i)).comp continuous_fst)
        ((continuous_apply (σ j)).comp continuous_fst)
  exact (isCompact_paramBox J a b c d).inter_right hclosed

/-- `isotonicParamBox J a b c d σ` is nonempty when `a ≤ b` and `c ≤ d`. -/
theorem nonempty_isotonicParamBox (J : ℕ) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (σ : Equiv.Perm (Fin J)) : (isotonicParamBox J a b c d σ).Nonempty :=
  ⟨((fun _ ↦ a), c), mem_isotonicParamBox_iff.mpr
    ⟨mem_paramBox_iff.mpr ⟨fun _ ↦ ⟨le_rfl, hab⟩, ⟨le_rfl, hcd⟩⟩, fun _ _ _ ↦ le_rfl⟩⟩

/-- Every `x ∈ paramBox J a b c d` lies in `isotonicParamBox J a b c d (consensusRanking x.1)`. -/
theorem mem_isotonicParamBox_consensusRanking {J : ℕ} {a b c d : ℝ} {x : (Fin J → ℝ) × ℝ}
    (hx : x ∈ paramBox J a b c d) : x ∈ isotonicParamBox J a b c d (consensusRanking x.1) :=
  ⟨hx, monotone_comp_consensusRanking x.1⟩

/-- Population fixed-order log-likelihood limit. -/
noncomputable def popFixedOrderLogLik (J M : ℕ) (p₀ : Fin J → ℝ) (θ₀ : ℝ)
    (σ : Equiv.Perm (Fin J)) (p : Fin J → ℝ) (θ : ℝ) : ℝ :=
  -θ * (∑ rho : Equiv.Perm (Fin J),
      (Real.exp (-θ₀ * (kendallTauDist rho (consensusRanking p₀) : ℝ)) / mallowsPsi J θ₀) *
        (kendallTauDist rho σ : ℝ)) -
    Real.log (mallowsPsi J θ) +
    ∑ j : Fin J, ((M : ℝ) * p₀ j * Real.log (p j) + (M : ℝ) * (1 - p₀ j) * Real.log (1 - p j))

/-- Definitional unfolding of `popFixedOrderLogLik`. -/
theorem popFixedOrderLogLik_def (J M : ℕ) (p₀ : Fin J → ℝ) (θ₀ : ℝ)
    (σ : Equiv.Perm (Fin J)) (p : Fin J → ℝ) (θ : ℝ) :
    popFixedOrderLogLik J M p₀ θ₀ σ p θ =
      -θ * (∑ rho : Equiv.Perm (Fin J),
          (Real.exp (-θ₀ * (kendallTauDist rho (consensusRanking p₀) : ℝ)) / mallowsPsi J θ₀) *
            (kendallTauDist rho σ : ℝ)) -
        Real.log (mallowsPsi J θ) +
        ∑ j : Fin J, ((M : ℝ) * p₀ j * Real.log (p j) +
          (M : ℝ) * (1 - p₀ j) * Real.log (1 - p j)) := by rw [popFixedOrderLogLik]

/-- Identification of the Mallows expectation in `popFixedOrderLogLik` with the Bochner integral. -/
theorem popFixedOrderLogLik_eq_integral (J M : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    (p₀ : Fin J → ℝ) (θ₀ : ℝ) (σ : Equiv.Perm (Fin J)) (p : Fin J → ℝ) (θ : ℝ) :
    popFixedOrderLogLik J M p₀ θ₀ σ p θ =
      -θ * (∫ rho, (kendallTauDist rho σ : ℝ) ∂mallowsMeasure J (consensusRanking p₀) θ₀) -
        Real.log (mallowsPsi J θ) +
        ∑ j : Fin J, ((M : ℝ) * p₀ j * Real.log (p j) +
          (M : ℝ) * (1 - p₀ j) * Real.log (1 - p j)) := by
  rw [popFixedOrderLogLik_def, integral_mallowsMeasure_real]

/-- Population log-likelihood limit with consensus ranking `consensusRanking p`. -/
noncomputable def popLogLik (J M : ℕ) (p₀ : Fin J → ℝ) (θ₀ : ℝ)
    (p : Fin J → ℝ) (θ : ℝ) : ℝ :=
  popFixedOrderLogLik J M p₀ θ₀ (consensusRanking p) p θ

/-- Definitional unfolding of `popLogLik`. -/
theorem popLogLik_def (J M : ℕ) (p₀ : Fin J → ℝ) (θ₀ : ℝ) (p : Fin J → ℝ) (θ : ℝ) :
    popLogLik J M p₀ θ₀ p θ = popFixedOrderLogLik J M p₀ θ₀ (consensusRanking p) p θ := by
  rw [popLogLik]

/-- Continuity of `x ↦ popFixedOrderLogLik J M p₀ θ₀ σ x.1 x.2` on `paramBox J a' b' c d`. -/
theorem continuousOn_popFixedOrderLogLik (J M : ℕ) (p₀ : Fin J → ℝ) (θ₀ : ℝ)
    (σ : Equiv.Perm (Fin J)) {a' b' c d : ℝ} (ha' : 0 < a') (hb' : b' < 1) :
    ContinuousOn (fun x : (Fin J → ℝ) × ℝ ↦ popFixedOrderLogLik J M p₀ θ₀ σ x.1 x.2)
      (paramBox J a' b' c d) :=
  ((continuous_snd.neg.mul continuous_const).sub
      (((contDiff_mallowsPsi J).continuous.comp continuous_snd).log
        (fun x ↦ mallowsPsi_ne_zero J x.2))).continuousOn.add
    (continuousOn_finsetSum Finset.univ fun j _ ↦ ContinuousOn.add
      (continuousOn_const.mul (ContinuousOn.log
        ((continuous_apply j).comp continuous_fst).continuousOn
        fun _ hx ↦ (ha'.trans_le ((mem_paramBox_iff.mp hx).1 j).1).ne'))
      (continuousOn_const.mul (ContinuousOn.log
        (continuous_const.sub ((continuous_apply j).comp continuous_fst)).continuousOn
        fun _ hx ↦ (sub_pos.mpr (((mem_paramBox_iff.mp hx).1 j).2.trans_lt hb')).ne')))

private lemma binary_kl_term_le {q₀ q : ℝ} (hq₀ : q₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    q₀ * Real.log q + (1 - q₀) * Real.log (1 - q) ≤
      q₀ * Real.log q₀ + (1 - q₀) * Real.log (1 - q₀) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hq.1 hq₀.1)
  have h2 := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hq.2) (sub_pos.mpr hq₀.2))
  rw [Real.log_div hq.1.ne' hq₀.1.ne'] at h1
  rw [Real.log_div (sub_pos.mpr hq.2).ne' (sub_pos.mpr hq₀.2).ne'] at h2
  have hm1 : q₀ * (Real.log q - Real.log q₀) ≤ q - q₀ :=
    (mul_le_mul_of_nonneg_left h1 hq₀.1.le).trans_eq (by field_simp [hq₀.1.ne'])
  have hm2 : (1 - q₀) * (Real.log (1 - q) - Real.log (1 - q₀)) ≤ (1 - q) - (1 - q₀) :=
    (mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hq₀.2).le).trans_eq
      (by field_simp [(sub_pos.mpr hq₀.2).ne'])
  linarith

private lemma binary_kl_term_lt {q₀ q : ℝ} (hq₀ : q₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hne : q ≠ q₀) :
    q₀ * Real.log q + (1 - q₀) * Real.log (1 - q) <
      q₀ * Real.log q₀ + (1 - q₀) * Real.log (1 - q₀) := by
  have h1 := Real.log_lt_sub_one_of_pos (div_pos hq.1 hq₀.1)
    fun h ↦ hne ((div_eq_one_iff_eq hq₀.1.ne').mp h)
  have h2 := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hq.2) (sub_pos.mpr hq₀.2))
  rw [Real.log_div hq.1.ne' hq₀.1.ne'] at h1
  rw [Real.log_div (sub_pos.mpr hq.2).ne' (sub_pos.mpr hq₀.2).ne'] at h2
  have hm1 : q₀ * (Real.log q - Real.log q₀) < q - q₀ :=
    (mul_lt_mul_of_pos_left h1 hq₀.1).trans_eq (by field_simp [hq₀.1.ne'])
  have hm2 : (1 - q₀) * (Real.log (1 - q) - Real.log (1 - q₀)) ≤ (1 - q) - (1 - q₀) :=
    (mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hq₀.2).le).trans_eq
      (by field_simp [(sub_pos.mpr hq₀.2).ne'])
  linarith

private noncomputable def mallowsWeight {J : ℕ} (σ : Equiv.Perm (Fin J)) (θ : ℝ)
    (rho : Equiv.Perm (Fin J)) : ℝ :=
  Real.exp (-θ * (kendallTauDist rho σ : ℝ)) / mallowsPsi J θ

private lemma mallowsWeight_pos {J : ℕ} (σ : Equiv.Perm (Fin J)) (θ : ℝ)
    (rho : Equiv.Perm (Fin J)) : 0 < mallowsWeight σ θ rho :=
  div_pos (Real.exp_pos _) (mallowsPsi_pos J θ)

private lemma mallowsWeight_sum {J : ℕ} (σ : Equiv.Perm (Fin J)) (θ : ℝ) :
    ∑ rho : Equiv.Perm (Fin J), mallowsWeight σ θ rho = 1 := by
  simp only [mallowsWeight, ← Finset.sum_div, ← mallowsPsi_eq_sum_kendallTauDist J σ θ,
    div_self (mallowsPsi_ne_zero J θ)]

private lemma mallows_kl_sum_eq {J : ℕ} (σ₀ σ : Equiv.Perm (Fin J)) (θ₀ θ : ℝ) :
    ∑ rho : Equiv.Perm (Fin J),
        mallowsWeight σ₀ θ₀ rho * (Real.log (mallowsWeight σ θ rho) -
          Real.log (mallowsWeight σ₀ θ₀ rho)) =
      (-θ * (∑ rho, mallowsWeight σ₀ θ₀ rho * (kendallTauDist rho σ : ℝ)) -
        Real.log (mallowsPsi J θ)) -
      (-θ₀ * (∑ rho, mallowsWeight σ₀ θ₀ rho * (kendallTauDist rho σ₀ : ℝ)) -
        Real.log (mallowsPsi J θ₀)) := by
  have hlog : ∀ (t : ℝ) (τ rho : Equiv.Perm (Fin J)), Real.log (mallowsWeight τ t rho) =
      -t * (kendallTauDist rho τ : ℝ) - Real.log (mallowsPsi J t) := fun t τ rho ↦ by
    rw [mallowsWeight, Real.log_div (Real.exp_pos _).ne' (mallowsPsi_ne_zero J t), Real.log_exp]
  have hterm : ∀ (t : ℝ) (τ : Equiv.Perm (Fin J)),
      ∑ rho, mallowsWeight σ₀ θ₀ rho * Real.log (mallowsWeight τ t rho) =
      -t * (∑ rho, mallowsWeight σ₀ θ₀ rho * (kendallTauDist rho τ : ℝ)) -
        Real.log (mallowsPsi J t) := fun t τ ↦ by
    simp_rw [hlog, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mallowsWeight_sum, one_mul]
    exact congrArg (· - Real.log (mallowsPsi J t)) (by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [mul_sub, Finset.sum_sub_distrib, hterm]

private lemma mallowsWeight_kl_point_le {J : ℕ} (σ₀ σ : Equiv.Perm (Fin J)) (θ₀ θ : ℝ)
    (rho : Equiv.Perm (Fin J)) :
    mallowsWeight σ₀ θ₀ rho * (Real.log (mallowsWeight σ θ rho) -
      Real.log (mallowsWeight σ₀ θ₀ rho)) ≤ mallowsWeight σ θ rho - mallowsWeight σ₀ θ₀ rho := by
  have hl := Real.log_le_sub_one_of_pos
    (div_pos (mallowsWeight_pos σ θ rho) (mallowsWeight_pos σ₀ θ₀ rho))
  rw [Real.log_div (mallowsWeight_pos σ θ rho).ne' (mallowsWeight_pos σ₀ θ₀ rho).ne'] at hl
  exact (mul_le_mul_of_nonneg_left hl (mallowsWeight_pos σ₀ θ₀ rho).le).trans_eq
    (by field_simp [(mallowsWeight_pos σ₀ θ₀ rho).ne'])

private lemma mallows_kl_le {J : ℕ} (σ₀ σ : Equiv.Perm (Fin J)) (θ₀ θ : ℝ) :
    -θ * (∑ rho : Equiv.Perm (Fin J),
        (Real.exp (-θ₀ * (kendallTauDist rho σ₀ : ℝ)) / mallowsPsi J θ₀) *
          (kendallTauDist rho σ : ℝ)) - Real.log (mallowsPsi J θ) ≤
      -θ₀ * (∑ rho : Equiv.Perm (Fin J),
          (Real.exp (-θ₀ * (kendallTauDist rho σ₀ : ℝ)) / mallowsPsi J θ₀) *
            (kendallTauDist rho σ₀ : ℝ)) - Real.log (mallowsPsi J θ₀) := by
  have hsum : ∑ rho, mallowsWeight σ₀ θ₀ rho *
      (Real.log (mallowsWeight σ θ rho) - Real.log (mallowsWeight σ₀ θ₀ rho)) ≤ 0 :=
    (Finset.sum_le_sum fun rho _ ↦ mallowsWeight_kl_point_le σ₀ σ θ₀ θ rho).trans_eq
      (by rw [Finset.sum_sub_distrib, mallowsWeight_sum, mallowsWeight_sum, sub_self])
  have heq := mallows_kl_sum_eq σ₀ σ θ₀ θ
  simp only [mallowsWeight] at hsum heq; linarith

private lemma mallows_kl_lt {J : ℕ} (hJ : 2 ≤ J) (σ₀ σ : Equiv.Perm (Fin J))
    {θ₀ θ : ℝ} (hθ₀ : 0 < θ₀) (hθ : 0 ≤ θ) (hne : σ ≠ σ₀ ∨ θ ≠ θ₀) :
    -θ * (∑ rho : Equiv.Perm (Fin J),
        (Real.exp (-θ₀ * (kendallTauDist rho σ₀ : ℝ)) / mallowsPsi J θ₀) *
          (kendallTauDist rho σ : ℝ)) - Real.log (mallowsPsi J θ) <
      -θ₀ * (∑ rho : Equiv.Perm (Fin J),
          (Real.exp (-θ₀ * (kendallTauDist rho σ₀ : ℝ)) / mallowsPsi J θ₀) *
            (kendallTauDist rho σ₀ : ℝ)) - Real.log (mallowsPsi J θ₀) := by
  have hdiff_ex : ∃ rho : Equiv.Perm (Fin J), mallowsWeight σ θ rho ≠ mallowsWeight σ₀ θ₀ rho := by
    by_contra hall; push Not at hall
    have hσ_eq : σ = σ₀ := by
      by_contra hσ
      have hw0_lt : mallowsWeight σ₀ θ₀ σ < mallowsWeight σ₀ θ₀ σ₀ := by
        refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) (mallowsPsi_pos J θ₀)
        simp only [kendallTauDist_self, Nat.cast_zero, mul_zero]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hθ₀)
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt kendallTauDist_eq_zero_iff.mp hσ)))
      have hw_le : mallowsWeight σ θ σ₀ ≤ mallowsWeight σ θ σ := by
        refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (mallowsPsi_pos J θ).le
        simp only [kendallTauDist_self, Nat.cast_zero, mul_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) (Nat.cast_nonneg _)
      rw [hall σ₀, hall σ] at hw_le; linarith
    subst hσ_eq
    let τ : Equiv.Perm (Fin J) := σ * Fin.revPerm
    have hdist_τ : kendallTauDist τ σ = J.choose 2 := by
      rw [kendallTauDist_mul_revPerm, kendallTauDist_self, Nat.sub_zero]
    have hratio : ∀ t : ℝ, mallowsWeight σ t σ / mallowsWeight σ t τ =
        Real.exp (t * (J.choose 2 : ℝ)) := fun t ↦ by
      simp only [mallowsWeight, kendallTauDist_self, Nat.cast_zero, mul_zero, Real.exp_zero,
        hdist_τ]
      rw [div_div_div_cancel_right₀ (mallowsPsi_ne_zero J t), one_div, ← Real.exp_neg]
      congr 1; ring
    exact hne.resolve_left (fun h ↦ h rfl)
      (mul_right_cancel₀ (Nat.cast_pos.mpr (Nat.choose_pos hJ)).ne' (Real.exp_injective
        (by rw [← hratio θ, ← hratio θ₀, hall σ, hall τ])))
  obtain ⟨rho₁, hrho₁⟩ := hdiff_ex
  have hpoint_lt : mallowsWeight σ₀ θ₀ rho₁ *
      (Real.log (mallowsWeight σ θ rho₁) - Real.log (mallowsWeight σ₀ θ₀ rho₁)) <
      mallowsWeight σ θ rho₁ - mallowsWeight σ₀ θ₀ rho₁ := by
    have hl := Real.log_lt_sub_one_of_pos
      (div_pos (mallowsWeight_pos σ θ rho₁) (mallowsWeight_pos σ₀ θ₀ rho₁))
      fun h ↦ hrho₁ ((div_eq_one_iff_eq (mallowsWeight_pos σ₀ θ₀ rho₁).ne').mp h)
    rw [Real.log_div (mallowsWeight_pos σ θ rho₁).ne' (mallowsWeight_pos σ₀ θ₀ rho₁).ne'] at hl
    exact (mul_lt_mul_of_pos_left hl (mallowsWeight_pos σ₀ θ₀ rho₁)).trans_eq
      (by field_simp [(mallowsWeight_pos σ₀ θ₀ rho₁).ne'])
  have hsum_lt : ∑ rho, mallowsWeight σ₀ θ₀ rho *
      (Real.log (mallowsWeight σ θ rho) - Real.log (mallowsWeight σ₀ θ₀ rho)) < 0 :=
    (Finset.sum_lt_sum (fun rho _ ↦ mallowsWeight_kl_point_le σ₀ σ θ₀ θ rho)
      ⟨rho₁, Finset.mem_univ rho₁, hpoint_lt⟩).trans_eq
      (by rw [Finset.sum_sub_distrib, mallowsWeight_sum, mallowsWeight_sum, sub_self])
  have heq := mallows_kl_sum_eq σ₀ σ θ₀ θ
  simp only [mallowsWeight] at hsum_lt heq; linarith

/-- Joint strict Kullback--Leibler dominance for the Mallows--Binomial population log-likelihood.
-/
theorem popFixedOrderLogLik_lt_popLogLik {J M : ℕ} (hJ : 2 ≤ J) (hM : 1 ≤ M)
    {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo (0 : ℝ) 1) (hθ₀ : 0 < θ₀)
    {σ : Equiv.Perm (Fin J)} {p : Fin J → ℝ} {θ : ℝ}
    (hp : ∀ j, p j ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 ≤ θ)
    (hne : σ ≠ consensusRanking p₀ ∨ p ≠ p₀ ∨ θ ≠ θ₀) :
    popFixedOrderLogLik J M p₀ θ₀ σ p θ < popLogLik J M p₀ θ₀ p₀ θ₀ := by
  rw [popFixedOrderLogLik_def, popLogLik_def, popFixedOrderLogLik_def]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hbin_le : ∀ j : Fin J,
      (M : ℝ) * p₀ j * Real.log (p j) + (M : ℝ) * (1 - p₀ j) * Real.log (1 - p j) ≤
        (M : ℝ) * p₀ j * Real.log (p₀ j) + (M : ℝ) * (1 - p₀ j) * Real.log (1 - p₀ j) :=
    fun j ↦ by nlinarith [binary_kl_term_le (hp₀ j) (hp j)]
  by_cases hσθ : σ ≠ consensusRanking p₀ ∨ θ ≠ θ₀
  · linarith [mallows_kl_lt hJ (consensusRanking p₀) σ hθ₀ hθ hσθ,
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hbin_le j]
  · push Not at hσθ
    have hp_ne : p ≠ p₀ := hne.elim (fun h ↦ absurd hσθ.1 h)
      (fun h ↦ h.elim id fun h ↦ absurd hσθ.2 h)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin J, p j₀ ≠ p₀ j₀ := by
      by_contra h; push Not at h; exact hp_ne (funext h)
    linarith [mallows_kl_le (consensusRanking p₀) σ θ₀ θ,
      Finset.sum_lt_sum (fun j _ ↦ hbin_le j)
        ⟨j₀, Finset.mem_univ j₀, by nlinarith [binary_kl_term_lt (hp₀ j₀) (hp j₀) hj₀]⟩]

/-- Strict KL identifiability of `popFixedOrderLogLik ... (consensusRanking p₀)` on
`paramBox J a' b' c d`. -/
theorem isKLIdentifiableOn_popFixedOrderLogLik {J M : ℕ} (hJ : 2 ≤ J) (hM : 1 ≤ M)
    {p₀ : Fin J → ℝ} {θ₀ a' b' c d : ℝ}
    (hp₀ : ∀ j, p₀ j ∈ Set.Ioo (0 : ℝ) 1) (hθ₀ : 0 < θ₀)
    (ha' : 0 < a') (hb' : b' < 1) (hc : 0 ≤ c)
    (hp₀_box : (p₀, θ₀) ∈ paramBox J a' b' c d) :
    IsKLIdentifiableOn (paramBox J a' b' c d)
      (fun x : (Fin J → ℝ) × ℝ ↦ popFixedOrderLogLik J M p₀ θ₀ (consensusRanking p₀) x.1 x.2)
      (p₀, θ₀) := by
  refine ⟨hp₀_box, fun x hx hne ↦ ?_⟩
  have hne' : x.1 ≠ p₀ ∨ x.2 ≠ θ₀ := by
    by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
  exact popFixedOrderLogLik_lt_popLogLik hJ hM hp₀ hθ₀
    (fun j ↦ ⟨ha'.trans_le ((mem_paramBox_iff.mp hx).1 j).1,
      ((mem_paramBox_iff.mp hx).1 j).2.trans_lt hb'⟩)
    (hc.trans (mem_paramBox_iff.mp hx).2.1) (Or.inr hne')

/-- For `σ ≠ consensusRanking p₀`, `popFixedOrderLogLik ... σ` is strictly below
`popLogLik ... p₀ θ₀` everywhere on `paramBox J a' b' c d`. -/
theorem popFixedOrderLogLik_lt_popLogLik_of_ne {J M : ℕ} (hJ : 2 ≤ J) (hM : 1 ≤ M)
    {p₀ : Fin J → ℝ} {θ₀ a' b' c d : ℝ}
    (hp₀ : ∀ j, p₀ j ∈ Set.Ioo (0 : ℝ) 1) (hθ₀ : 0 < θ₀)
    (ha' : 0 < a') (hb' : b' < 1) (hc : 0 ≤ c)
    {σ : Equiv.Perm (Fin J)} (hσ : σ ≠ consensusRanking p₀)
    {p : Fin J → ℝ} {θ : ℝ} (hx : (p, θ) ∈ paramBox J a' b' c d) :
    popFixedOrderLogLik J M p₀ θ₀ σ p θ < popLogLik J M p₀ θ₀ p₀ θ₀ :=
  popFixedOrderLogLik_lt_popLogLik hJ hM hp₀ hθ₀
    (fun j ↦ ⟨ha'.trans_le ((mem_paramBox_iff.mp hx).1 j).1,
      ((mem_paramBox_iff.mp hx).1 j).2.trans_lt hb'⟩)
    (hc.trans (mem_paramBox_iff.mp hx).2.1) (Or.inl hσ)

private noncomputable def fixedOrderLogLikTerm (J M : ℕ) (σ : Equiv.Perm (Fin J))
    (z : MallowsBinomialSample J) (x : (Fin J → ℝ) × ℝ) : ℝ :=
  -x.2 * (kendallTauDist z.2 σ : ℝ) - Real.log (mallowsPsi J x.2) +
    ∑ j : Fin J, ((z.1 j : ℝ) * Real.log (x.1 j) +
      ((M : ℝ) - (z.1 j : ℝ)) * Real.log (1 - x.1 j))

private noncomputable def logLikLipEnv (J M : ℕ) (m₀ : ℝ) (z : MallowsBinomialSample J) : ℝ :=
  2 * (J.choose 2 : ℝ) + ∑ j : Fin J, ((z.1 j : ℝ) + |(M : ℝ) - (z.1 j : ℝ)|) / m₀

private lemma fixedOrderLogLikTerm_lip {J M : ℕ} {a' b' c d : ℝ} (ha' : 0 < a') (hb' : b' < 1)
    (σ : Equiv.Perm (Fin J)) (z : MallowsBinomialSample J)
    {x₁ x₂ : (Fin J → ℝ) × ℝ} (hx₁ : x₁ ∈ paramBox J a' b' c d)
    (hx₂ : x₂ ∈ paramBox J a' b' c d) :
    |fixedOrderLogLikTerm J M σ z x₁ - fixedOrderLogLikTerm J M σ z x₂| ≤
      logLikLipEnv J M (min a' (1 - b')) z * dist x₁ x₂ := by
  let m₀ : ℝ := min a' (1 - b')
  have hm₀_pos : 0 < m₀ := lt_min ha' (sub_pos.mpr hb')
  have hd2 : |x₁.2 - x₂.2| ≤ dist x₁ x₂ := by simp [Real.dist_eq, Prod.dist_eq]
  have hd1 : ∀ j : Fin J, |x₁.1 j - x₂.1 j| ≤ dist x₁ x₂ := fun j ↦
    (by simpa [Real.dist_eq] using dist_le_pi_dist x₁.1 x₂.1 j : |x₁.1 j - x₂.1 j| ≤ _).trans
      (by simp [Prod.dist_eq])
  have hterm1 : |-x₁.2 * (kendallTauDist z.2 σ : ℝ) - (-x₂.2 * (kendallTauDist z.2 σ : ℝ))| ≤
      (J.choose 2 : ℝ) * dist x₁ x₂ := by
    rw [show -x₁.2 * (kendallTauDist z.2 σ : ℝ) - (-x₂.2 * (kendallTauDist z.2 σ : ℝ)) =
        (kendallTauDist z.2 σ : ℝ) * (x₂.2 - x₁.2) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]
    exact mul_le_mul (by exact_mod_cast kendallTauDist_le_choose_two z.2 σ) hd2
      (abs_nonneg _) (Nat.cast_nonneg _)
  have hterm2 : |Real.log (mallowsPsi J x₁.2) - Real.log (mallowsPsi J x₂.2)| ≤
      (J.choose 2 : ℝ) * dist x₁ x₂ := by
    have hd : ∀ θ : ℝ, HasDerivAt (fun t ↦ Real.log (mallowsPsi J t)) (-mallowsKappa J θ) θ :=
      fun θ ↦ ((hasDerivAt_mallowsPsi J θ).log (mallowsPsi_ne_zero J θ)).congr_deriv (by
        rw [mallowsKappa_eq_neg_mallowsPsiDeriv_div]; ring)
    have hmv : |Real.log (mallowsPsi J x₁.2) - Real.log (mallowsPsi J x₂.2)| ≤
        (J.choose 2 : ℝ) * |x₁.2 - x₂.2| := by
      simpa only [Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_deriv_le (fun θ _ ↦ (hd θ).differentiableAt)
          (fun θ _ ↦ by
            rw [(hd θ).deriv, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mallowsKappa_nonneg J θ)]
            exact mallowsKappa_le_choose_two J θ)
          convex_univ (Set.mem_univ x₂.2) (Set.mem_univ x₁.2)
    exact hmv.trans (mul_le_mul_of_nonneg_left hd2 (Nat.cast_nonneg _))
  have hterm3 : ∑ j : Fin J,
      |(z.1 j : ℝ) * (Real.log (x₁.1 j) - Real.log (x₂.1 j)) +
        ((M : ℝ) - (z.1 j : ℝ)) * (Real.log (1 - x₁.1 j) - Real.log (1 - x₂.1 j))| ≤
      (∑ j : Fin J, ((z.1 j : ℝ) + |(M : ℝ) - (z.1 j : ℝ)|) / m₀) * dist x₁ x₂ := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hl1 := (Real.abs_log_sub_log_le_div hm₀_pos
        ((min_le_left _ _).trans ((mem_paramBox_iff.mp hx₁).1 j).1)
        ((min_le_left _ _).trans ((mem_paramBox_iff.mp hx₂).1 j).1)).trans
      (div_le_div_of_nonneg_right (hd1 j) hm₀_pos.le)
    have hl2 := ((Real.abs_log_sub_log_le_div hm₀_pos
        ((min_le_right _ _).trans (sub_le_sub_left ((mem_paramBox_iff.mp hx₁).1 j).2 1))
        ((min_le_right _ _).trans (sub_le_sub_left ((mem_paramBox_iff.mp hx₂).1 j).2 1))).trans_eq
      (by rw [show (1 - x₁.1 j) - (1 - x₂.1 j) = -(x₁.1 j - x₂.1 j) by ring, abs_neg])).trans
      (div_le_div_of_nonneg_right (hd1 j) hm₀_pos.le)
    calc _ ≤ (z.1 j : ℝ) * |Real.log (x₁.1 j) - Real.log (x₂.1 j)| +
            |(M : ℝ) - (z.1 j : ℝ)| * |Real.log (1 - x₁.1 j) - Real.log (1 - x₂.1 j)| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul]
      _ ≤ (z.1 j : ℝ) * (dist x₁ x₂ / m₀) + |(M : ℝ) - (z.1 j : ℝ)| * (dist x₁ x₂ / m₀) := by gcongr
      _ = ((z.1 j : ℝ) + |(M : ℝ) - (z.1 j : ℝ)|) / m₀ * dist x₁ x₂ := by ring
  have hsum_diff : (∑ j : Fin J, ((z.1 j : ℝ) * Real.log (x₁.1 j) +
        ((M : ℝ) - (z.1 j : ℝ)) * Real.log (1 - x₁.1 j))) -
      (∑ j : Fin J, ((z.1 j : ℝ) * Real.log (x₂.1 j) +
        ((M : ℝ) - (z.1 j : ℝ)) * Real.log (1 - x₂.1 j))) =
      ∑ j : Fin J, ((z.1 j : ℝ) * (Real.log (x₁.1 j) - Real.log (x₂.1 j)) +
        ((M : ℝ) - (z.1 j : ℝ)) * (Real.log (1 - x₁.1 j) - Real.log (1 - x₂.1 j))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [fixedOrderLogLikTerm, fixedOrderLogLikTerm, show
    (-x₁.2 * (kendallTauDist z.2 σ : ℝ) - Real.log (mallowsPsi J x₁.2) +
      ∑ j : Fin J, ((z.1 j : ℝ) * Real.log (x₁.1 j) +
        ((M : ℝ) - (z.1 j : ℝ)) * Real.log (1 - x₁.1 j))) -
    (-x₂.2 * (kendallTauDist z.2 σ : ℝ) - Real.log (mallowsPsi J x₂.2) +
      ∑ j : Fin J, ((z.1 j : ℝ) * Real.log (x₂.1 j) +
        ((M : ℝ) - (z.1 j : ℝ)) * Real.log (1 - x₂.1 j))) =
      (-x₁.2 * (kendallTauDist z.2 σ : ℝ) - (-x₂.2 * (kendallTauDist z.2 σ : ℝ))) -
        (Real.log (mallowsPsi J x₁.2) - Real.log (mallowsPsi J x₂.2)) +
        ∑ j : Fin J, ((z.1 j : ℝ) * (Real.log (x₁.1 j) - Real.log (x₂.1 j)) +
          ((M : ℝ) - (z.1 j : ℝ)) * (Real.log (1 - x₁.1 j) - Real.log (1 - x₂.1 j))) by
    rw [← hsum_diff]; ring]
  calc _ ≤ |-x₁.2 * (kendallTauDist z.2 σ : ℝ) - (-x₂.2 * (kendallTauDist z.2 σ : ℝ))| +
          |Real.log (mallowsPsi J x₁.2) - Real.log (mallowsPsi J x₂.2)| +
          ∑ j : Fin J, |(z.1 j : ℝ) * (Real.log (x₁.1 j) - Real.log (x₂.1 j)) +
            ((M : ℝ) - (z.1 j : ℝ)) * (Real.log (1 - x₁.1 j) - Real.log (1 - x₂.1 j))| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ (J.choose 2 : ℝ) * dist x₁ x₂ + (J.choose 2 : ℝ) * dist x₁ x₂ +
          (∑ j : Fin J, ((z.1 j : ℝ) + |(M : ℝ) - (z.1 j : ℝ)|) / m₀) * dist x₁ x₂ :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = logLikLipEnv J M (min a' (1 - b')) z * dist x₁ x₂ := by rw [logLikLipEnv]; ring

private lemma sampleAvgCriterion_fixedOrderLogLikTerm {J M : ℕ} (σ : Equiv.Perm (Fin J))
    {I : ℕ} (hI : 1 ≤ I) (s : ℕ → MallowsBinomialSample J) (x : (Fin J → ℝ) × ℝ) :
    sampleAvgCriterion (fun k ω y ↦ fixedOrderLogLikTerm J M σ (ω k) y) I s x =
      fixedOrderLogLikCriterion M s I σ x.1 x.2 := by
  rw [sampleAvgCriterion_def, fixedOrderLogLikCriterion_def, avgKendallDist_def]
  simp only [fixedOrderLogLikTerm, avgRating_def]
  have hI_ne : (I : ℝ) ≠ 0 := (Nat.cast_pos.mpr hI).ne'
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range I), Finset.sum_comm (s := Finset.range I)]
  simp only [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  rw [mul_add, mul_sub, mul_add]
  rw [show (I : ℝ)⁻¹ * ∑ j : Fin J,
      (∑ i ∈ Finset.range I, ((s i).1 j : ℝ)) * Real.log (x.1 j) =
      ∑ j : Fin J, ((I : ℝ)⁻¹ * ∑ i ∈ Finset.range I, ((s i).1 j : ℝ)) * Real.log (x.1 j) from
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show (I : ℝ)⁻¹ * ∑ j : Fin J,
      ((I : ℝ) * (M : ℝ) - ∑ i ∈ Finset.range I, ((s i).1 j : ℝ)) * Real.log (1 - x.1 j) =
      ∑ j : Fin J, ((M : ℝ) - (I : ℝ)⁻¹ * ∑ i ∈ Finset.range I, ((s i).1 j : ℝ)) *
        Real.log (1 - x.1 j) from
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hI_ne]]
  field_simp [hI_ne]

private lemma integrable_mallowsBinomialMeasure_of_le {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    (p₀ : Fin J → ℝ) (θ₀ : ℝ) {f : MallowsBinomialSample J → ℝ} (C : ℝ)
    (hbdd : ∀ z : MallowsBinomialSample J, (∀ j, z.1 j ≤ M) → |f z| ≤ C) :
    Integrable f (mallowsBinomialMeasure J M p₀ θ₀) := by
  refine (integrable_const C).mono' Measurable.of_discrete.aestronglyMeasurable ?_
  filter_upwards [ae_mallowsBinomialMeasure_le J M p₀ θ₀] with z hz
  simpa only [Real.norm_eq_abs] using hbdd z hz

private lemma integral_eval0_fixedOrderLogLikTerm {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {p₀ : Fin J → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc (0 : ℝ) 1) (θ₀ : ℝ)
    (σ : Equiv.Perm (Fin J)) (x : (Fin J → ℝ) × ℝ) :
    ∫ ω : ℕ → MallowsBinomialSample J, fixedOrderLogLikTerm J M σ (ω 0) x
      ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀ = popFixedOrderLogLik J M p₀ θ₀ σ x.1 x.2 := by
  have hmp0 : MeasurePreserving (fun ω : ℕ → MallowsBinomialSample J ↦ ω 0)
      (mallowsBinomialInfiniteMeasure J M p₀ θ₀) (mallowsBinomialMeasure J M p₀ θ₀) := by
    rw [mallowsBinomialInfiniteMeasure_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ mallowsBinomialMeasure J M p₀ θ₀) 0
  rw [← integral_map (φ := fun ω : ℕ → MallowsBinomialSample J ↦ ω 0)
      hmp0.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable
      (f := fun z ↦ fixedOrderLogLikTerm J M σ z x), hmp0.map_eq]
  let μX := Measure.pi fun j : Fin J ↦ binomial M (clampUnitInterval (p₀ j))
  let μPi := mallowsMeasure J (consensusRanking p₀) θ₀
  have hint1 : Integrable (fun z : MallowsBinomialSample J ↦ -x.2 * (kendallTauDist z.2 σ : ℝ))
      (μX.prod μPi) := by
    rw [← mallowsBinomialMeasure_def]
    refine integrable_mallowsBinomialMeasure_of_le p₀ θ₀ (|x.2| * (J.choose 2 : ℝ)) fun z _ ↦ ?_
    rw [abs_mul, abs_neg, mul_comm, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (kendallTauDist_le_choose_two z.2 σ))
      (abs_nonneg x.2)
  have hint3j : ∀ j : Fin J, Integrable (fun z : MallowsBinomialSample J ↦
      (z.1 j : ℝ) * Real.log (x.1 j) + ((M : ℝ) - (z.1 j : ℝ)) * Real.log (1 - x.1 j))
      (μX.prod μPi) := fun j ↦ by
    rw [← mallowsBinomialMeasure_def]
    refine integrable_mallowsBinomialMeasure_of_le p₀ θ₀
      ((M : ℝ) * |Real.log (x.1 j)| + (M : ℝ) * |Real.log (1 - x.1 j)|) fun z hz ↦ by
      have hz_le : (z.1 j : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (hz j)
      calc _ ≤ (z.1 j : ℝ) * |Real.log (x.1 j)| +
              ((M : ℝ) - (z.1 j : ℝ)) * |Real.log (1 - x.1 j)| := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
              abs_of_nonneg (sub_nonneg.mpr hz_le)]
        _ ≤ (M : ℝ) * |Real.log (x.1 j)| + (M : ℝ) * |Real.log (1 - x.1 j)| := by
            gcongr; linarith [Nat.cast_nonneg (α := ℝ) (z.1 j)]
  have h12 : Integrable (fun z : MallowsBinomialSample J ↦
      -x.2 * (kendallTauDist z.2 σ : ℝ) - Real.log (mallowsPsi J x.2)) (μX.prod μPi) :=
    hint1.sub (integrable_const _)
  have h3 : Integrable (fun z : MallowsBinomialSample J ↦ ∑ j : Fin J,
      ((z.1 j : ℝ) * Real.log (x.1 j) + ((M : ℝ) - (z.1 j : ℝ)) * Real.log (1 - x.1 j)))
      (μX.prod μPi) := integrable_finsetSum Finset.univ fun j _ ↦ hint3j j
  rw [mallowsBinomialMeasure_def]
  change ∫ z : MallowsBinomialSample J,
      ((-x.2 * (kendallTauDist z.2 σ : ℝ) - Real.log (mallowsPsi J x.2)) +
        ∑ j : Fin J, ((z.1 j : ℝ) * Real.log (x.1 j) +
          ((M : ℝ) - (z.1 j : ℝ)) * Real.log (1 - x.1 j))) ∂(μX.prod μPi) =
    popFixedOrderLogLik J M p₀ θ₀ σ x.1 x.2
  rw [integral_add h12 h3, integral_sub hint1 (integrable_const _), integral_const, probReal_univ,
    one_smul, integral_finsetSum Finset.univ fun j _ ↦ hint3j j]
  have hmal : ∫ z : MallowsBinomialSample J, (-x.2 * (kendallTauDist z.2 σ : ℝ)) ∂(μX.prod μPi) =
      -x.2 * (∑ rho : Equiv.Perm (Fin J),
        (Real.exp (-θ₀ * (kendallTauDist rho (consensusRanking p₀) : ℝ)) / mallowsPsi J θ₀) *
          (kendallTauDist rho σ : ℝ)) := by
    have hmps := MeasureTheory.measurePreserving_snd (μ := μX) (ν := μPi)
    rw [integral_const_mul, ← integral_map (φ := Prod.snd) hmps.measurable.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable
      (f := fun rho : Equiv.Perm (Fin J) ↦ (kendallTauDist rho σ : ℝ)), hmps.map_eq,
      integral_mallowsMeasure_real]
  have hbin : ∀ j : Fin J, ∫ z : MallowsBinomialSample J, ((z.1 j : ℝ) * Real.log (x.1 j) +
        ((M : ℝ) - (z.1 j : ℝ)) * Real.log (1 - x.1 j)) ∂(μX.prod μPi) =
      (M : ℝ) * p₀ j * Real.log (x.1 j) + (M : ℝ) * (1 - p₀ j) * Real.log (1 - x.1 j) := fun j ↦ by
    have hint_z : Integrable (fun z : MallowsBinomialSample J ↦ (z.1 j : ℝ)) (μX.prod μPi) := by
      rw [← mallowsBinomialMeasure_def]
      refine integrable_mallowsBinomialMeasure_of_le p₀ θ₀ (M : ℝ) fun z hz ↦ ?_
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact Nat.cast_le.mpr (hz j)
    have hz1 : Integrable (fun z : MallowsBinomialSample J ↦
        (z.1 j : ℝ) * Real.log (x.1 j)) (μX.prod μPi) := hint_z.mul_const _
    have hz2 : Integrable (fun z : MallowsBinomialSample J ↦
        ((M : ℝ) - (z.1 j : ℝ)) * Real.log (1 - x.1 j)) (μX.prod μPi) :=
      ((integrable_const (M : ℝ)).sub hint_z).mul_const _
    rw [integral_add hz1 hz2, integral_mul_const, integral_mul_const,
      integral_sub (integrable_const (M : ℝ)) hint_z, integral_const, probReal_univ, one_smul]
    have hz_mean : ∫ z : MallowsBinomialSample J, (z.1 j : ℝ) ∂(μX.prod μPi) = (M : ℝ) * p₀ j := by
      have hmp1 := MeasureTheory.measurePreserving_fst (μ := μX) (ν := μPi)
      have hmp2 := measurePreserving_eval (fun j : Fin J ↦ binomial M (clampUnitInterval (p₀ j))) j
      rw [← integral_map (φ := Prod.fst) hmp1.measurable.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable (f := fun y : Fin J → ℕ ↦ (y j : ℝ)),
        hmp1.map_eq, ← integral_map (φ := fun y : Fin J → ℕ ↦ y j) hmp2.measurable.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable (f := fun k : ℕ ↦ (k : ℝ)), hmp2.map_eq,
        integral_of_hasLaw_binomial ⟨Measurable.of_discrete.aemeasurable, rfl⟩,
        clampUnitInterval_coe_eq_of_mem (hp₀ j), mul_comm]
    rw [hz_mean]; ring
  rw [hmal, popFixedOrderLogLik_def]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ hbin j)

/-- Almost-sure uniform SLLN for `fixedOrderLogLikCriterion` simultaneously over all `σ`. -/
theorem ae_uniform_tendsto_fixedOrderLogLikCriterion {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {p₀ : Fin J → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc (0 : ℝ) 1) (θ₀ : ℝ)
    {a' b' c d : ℝ} (ha' : 0 < a') (hb' : b' < 1) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀,
      ∀ σ : Equiv.Perm (Fin J), ∀ ε > 0, ∀ᶠ I in atTop, ∀ x ∈ paramBox J a' b' c d,
        |fixedOrderLogLikCriterion M ω I σ x.1 x.2 -
          popFixedOrderLogLik J M p₀ θ₀ σ x.1 x.2| < ε := by
  refine ae_all_iff.mpr fun σ ↦ ?_
  let m₀ : ℝ := min a' (1 - b')
  have hm₀_pos : 0 < m₀ := lt_min ha' (sub_pos.mpr hb')
  have hindep : Pairwise fun i j ↦ IndepFun (fun ω : ℕ → MallowsBinomialSample J ↦ ω i)
      (fun ω : ℕ → MallowsBinomialSample J ↦ ω j) (mallowsBinomialInfiniteMeasure J M p₀ θ₀) :=
    fun i j hij ↦ by
      rw [mallowsBinomialInfiniteMeasure_def]
      exact (TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : ℕ ↦ mallowsBinomialMeasure J M p₀ θ₀)).indepFun hij
  have hident : ∀ k : ℕ, IdentDistrib (fun ω : ℕ → MallowsBinomialSample J ↦ ω k)
      (fun ω : ℕ → MallowsBinomialSample J ↦ ω 0)
      (mallowsBinomialInfiniteMeasure J M p₀ θ₀) (mallowsBinomialInfiniteMeasure J M p₀ θ₀) :=
    fun k ↦ by
      rw [mallowsBinomialInfiniteMeasure_def]
      exact Measure.identDistrib_eval_infinitePi (mallowsBinomialMeasure J M p₀ θ₀) k 0
  have henv_nonneg : ∀ z : MallowsBinomialSample J, 0 ≤ logLikLipEnv J M m₀ z := fun _ ↦
    add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦
      div_nonneg (add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hm₀_pos.le)
  have heval0 : ∀ {f : MallowsBinomialSample J → ℝ} (C : ℝ),
      (∀ z : MallowsBinomialSample J, (∀ j, z.1 j ≤ M) → |f z| ≤ C) →
      Integrable (fun ω : ℕ → MallowsBinomialSample J ↦ f (ω 0))
        (mallowsBinomialInfiniteMeasure J M p₀ θ₀) := fun {f} C hbdd ↦
    (integrable_const C).mono'
      (Measurable.of_discrete.comp (measurable_pi_apply 0)).aestronglyMeasurable
      (by filter_upwards [ae_mallowsBinomialInfiniteMeasure_le J M p₀ θ₀] with ω hω
          simpa only [Real.norm_eq_abs] using hbdd (ω 0) (hω 0))
  have hf_int : ∀ x ∈ paramBox J a' b' c d,
      Integrable (fun ω : ℕ → MallowsBinomialSample J ↦ fixedOrderLogLikTerm J M σ (ω 0) x)
        (mallowsBinomialInfiniteMeasure J M p₀ θ₀) := fun x _ ↦
    heval0 (|x.2| * (J.choose 2 : ℝ) + |Real.log (mallowsPsi J x.2)| +
        ∑ j : Fin J, ((M : ℝ) * |Real.log (x.1 j)| + (M : ℝ) * |Real.log (1 - x.1 j)|))
      fun z hz ↦ by
        have h1 : |-x.2 * (kendallTauDist z.2 σ : ℝ) - Real.log (mallowsPsi J x.2)| ≤
            |x.2| * (J.choose 2 : ℝ) + |Real.log (mallowsPsi J x.2)| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_neg, mul_comm, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
          gcongr; exact_mod_cast kendallTauDist_le_choose_two z.2 σ
        have h2 : |∑ j : Fin J, ((z.1 j : ℝ) * Real.log (x.1 j) +
              ((M : ℝ) - (z.1 j : ℝ)) * Real.log (1 - x.1 j))| ≤
            ∑ j : Fin J, ((M : ℝ) * |Real.log (x.1 j)| + (M : ℝ) * |Real.log (1 - x.1 j)|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          have hz_le : (z.1 j : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (hz j)
          calc _ ≤ (z.1 j : ℝ) * |Real.log (x.1 j)| +
                  ((M : ℝ) - (z.1 j : ℝ)) * |Real.log (1 - x.1 j)| := by
                refine (abs_add_le _ _).trans_eq ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
                  abs_of_nonneg (sub_nonneg.mpr hz_le)]
            _ ≤ (M : ℝ) * |Real.log (x.1 j)| + (M : ℝ) * |Real.log (1 - x.1 j)| := by
                gcongr; linarith [Nat.cast_nonneg (α := ℝ) (z.1 j)]
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have henv_int : Integrable (fun ω : ℕ → MallowsBinomialSample J ↦ logLikLipEnv J M m₀ (ω 0))
      (mallowsBinomialInfiniteMeasure J M p₀ θ₀) :=
    heval0 (2 * (J.choose 2 : ℝ) + (J : ℝ) * (2 * (M : ℝ) / m₀)) fun z hz ↦ by
      rw [abs_of_nonneg (henv_nonneg z)]
      refine add_le_add le_rfl ?_
      calc ∑ j : Fin J, ((z.1 j : ℝ) + |(M : ℝ) - (z.1 j : ℝ)|) / m₀
          ≤ ∑ _j : Fin J, (2 * (M : ℝ) / m₀) := Finset.sum_le_sum fun j _ ↦
            div_le_div_of_nonneg_right (by
              rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hz j)))]; linarith) hm₀_pos.le
        _ = (J : ℝ) * (2 * (M : ℝ) / m₀) := by simp
  have huslln := ae_uniform_tendsto_sampleAvgCriterion_of_iid (isCompact_paramBox J a' b' c d)
    hindep hident henv_nonneg (fun z x₁ hx₁ x₂ hx₂ ↦ fixedOrderLogLikTerm_lip ha' hb' σ z hx₁ hx₂)
    (fun _ _ ↦ Measurable.of_discrete) Measurable.of_discrete hf_int henv_int
  filter_upwards [huslln] with ω hω ε hε
  filter_upwards [hω ε hε, eventually_ge_atTop 1] with I hI hI1 x hx
  rw [← sampleAvgCriterion_fixedOrderLogLikTerm σ hI1 ω x,
    ← integral_eval0_fixedOrderLogLikTerm hp₀ θ₀ σ x]
  exact hI x hx

/-- Almost-sure strong law of large numbers for `avgKendallDist`. -/
theorem ae_tendsto_avgKendallDist {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    (p₀ : Fin J → ℝ) (θ₀ : ℝ) (σ : Equiv.Perm (Fin J)) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀,
      Tendsto (fun I ↦ avgKendallDist ω I σ) atTop
        (𝓝 (∫ rho, (kendallTauDist rho σ : ℝ) ∂mallowsMeasure J (consensusRanking p₀) θ₀)) := by
  have hf_int : Integrable (fun z : MallowsBinomialSample J ↦ (kendallTauDist z.2 σ : ℝ))
      (mallowsBinomialMeasure J M p₀ θ₀) :=
    integrable_mallowsBinomialMeasure_of_le p₀ θ₀ (J.choose 2 : ℝ) fun z _ ↦ by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast kendallTauDist_le_choose_two z.2 σ
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi
    (mallowsBinomialMeasure J M p₀ θ₀) hf_int
  have hmps := MeasureTheory.measurePreserving_snd
    (μ := Measure.pi fun j : Fin J ↦ binomial M (clampUnitInterval (p₀ j)))
    (ν := mallowsMeasure J (consensusRanking p₀) θ₀)
  rw [show ∫ y : MallowsBinomialSample J, (kendallTauDist y.2 σ : ℝ)
      ∂mallowsBinomialMeasure J M p₀ θ₀ =
      ∫ rho, (kendallTauDist rho σ : ℝ) ∂mallowsMeasure J (consensusRanking p₀) θ₀ by
    rw [mallowsBinomialMeasure_def, ← integral_map (φ := Prod.snd) hmps.measurable.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable
      (f := fun rho : Equiv.Perm (Fin J) ↦ (kendallTauDist rho σ : ℝ)), hmps.map_eq]] at hslln
  rw [mallowsBinomialInfiniteMeasure_def]
  filter_upwards [hslln] with ω hω
  simpa only [avgKendallDist_def, smul_eq_mul] using hω

/-- Almost-sure strong law of large numbers for `avgRating`. -/
theorem ae_tendsto_avgRating {J M : ℕ} [MeasurableSpace (Equiv.Perm (Fin J))]
    {p₀ : Fin J → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc (0 : ℝ) 1) (θ₀ : ℝ) (j : Fin J) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀,
      Tendsto (fun I ↦ avgRating ω I j) atTop (𝓝 ((M : ℝ) * p₀ j)) := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hf_int : Integrable (fun z : MallowsBinomialSample J ↦ (z.1 j : ℝ))
      (mallowsBinomialMeasure J M p₀ θ₀) := by
    refine (integrable_const (M : ℝ)).mono'
      (hcast.comp ((measurable_pi_apply j).comp measurable_fst)).aestronglyMeasurable ?_
    filter_upwards [ae_mallowsBinomialMeasure_le J M p₀ θ₀] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact Nat.cast_le.mpr (hz j)
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi
    (mallowsBinomialMeasure J M p₀ θ₀) hf_int
  have hmp1 := MeasureTheory.measurePreserving_fst
    (μ := Measure.pi fun j : Fin J ↦ binomial M (clampUnitInterval (p₀ j)))
    (ν := mallowsMeasure J (consensusRanking p₀) θ₀)
  have hmp2 := measurePreserving_eval (fun j : Fin J ↦ binomial M (clampUnitInterval (p₀ j))) j
  rw [show ∫ y : MallowsBinomialSample J, (y.1 j : ℝ) ∂mallowsBinomialMeasure J M p₀ θ₀ =
      (M : ℝ) * p₀ j by
    rw [mallowsBinomialMeasure_def, ← integral_map (φ := Prod.fst) hmp1.measurable.aemeasurable
        (hcast.comp (measurable_pi_apply j)).aestronglyMeasurable
        (f := fun y : Fin J → ℕ ↦ (y j : ℝ)),
      hmp1.map_eq, ← integral_map (φ := fun y : Fin J → ℕ ↦ y j) hmp2.measurable.aemeasurable
        hcast.aestronglyMeasurable (f := fun k : ℕ ↦ (k : ℝ)), hmp2.map_eq,
      integral_of_hasLaw_binomial ⟨hcast.aemeasurable, rfl⟩,
      clampUnitInterval_coe_eq_of_mem (hp₀ j), mul_comm]] at hslln
  rw [mallowsBinomialInfiniteMeasure_def]
  filter_upwards [hslln] with ω hω
  simpa only [avgRating_def, smul_eq_mul] using hω

private lemma deterministic_consistency_of_uniform {J M : ℕ} (hJ : 2 ≤ J) (hM : 1 ≤ M)
    {p₀ : Fin J → ℝ} {θ₀ a' b' c d : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo (0 : ℝ) 1) (hθ₀ : 0 < θ₀)
    (ha' : 0 < a') (hb' : b' < 1) (hc : 0 ≤ c) (hp₀_box : (p₀, θ₀) ∈ paramBox J a' b' c d)
    {s : ℕ → MallowsBinomialSample J}
    (hunif : ∀ σ : Equiv.Perm (Fin J), ∀ ε > 0, ∀ᶠ I in atTop, ∀ x ∈ paramBox J a' b' c d,
      |fixedOrderLogLikCriterion M s I σ x.1 x.2 -
        popFixedOrderLogLik J M p₀ θ₀ σ x.1 x.2| < ε)
    {xHat : ℕ → (Fin J → ℝ) × ℝ} {σHat : ℕ → Equiv.Perm (Fin J)}
    (hx_mem : ∀ᶠ I in atTop, xHat I ∈ paramBox J a' b' c d)
    (hge : ∀ᶠ I in atTop, logLikCriterion M s I p₀ θ₀ ≤
      fixedOrderLogLikCriterion M s I (σHat I) (xHat I).1 (xHat I).2) :
    Tendsto xHat atTop (𝓝 (p₀, θ₀)) ∧ ∀ᶠ I in atTop, σHat I = consensusRanking p₀ := by
  let σ₀ := consensusRanking p₀
  let Θ' := paramBox J a' b' c d
  have hΘ'_comp : IsCompact Θ' := isCompact_paramBox J a' b' c d
  have hpop_cont : ∀ σ : Equiv.Perm (Fin J),
      ContinuousOn (fun x : (Fin J → ℝ) × ℝ ↦ popFixedOrderLogLik J M p₀ θ₀ σ x.1 x.2) Θ' :=
    fun σ ↦ continuousOn_popFixedOrderLogLik J M p₀ θ₀ σ ha' hb'
  have hperm_gap : ∀ σ : Equiv.Perm (Fin J), σ ≠ σ₀ → ∃ δ > 0, ∀ x ∈ Θ',
      popFixedOrderLogLik J M p₀ θ₀ σ x.1 x.2 ≤ popFixedOrderLogLik J M p₀ θ₀ σ₀ p₀ θ₀ - δ := by
    intro σ hσ
    obtain ⟨xσ, hxσ_mem, hxσ_max⟩ := hΘ'_comp.exists_isMaxOn ⟨(p₀, θ₀), hp₀_box⟩ (hpop_cont σ)
    have hlt := popFixedOrderLogLik_lt_popLogLik_of_ne hJ hM hp₀ hθ₀ ha' hb' hc hσ hxσ_mem
    rw [popLogLik_def] at hlt
    refine ⟨popFixedOrderLogLik J M p₀ θ₀ σ₀ p₀ θ₀ - popFixedOrderLogLik J M p₀ θ₀ σ xσ.1 xσ.2,
      sub_pos.mpr hlt, fun x hx ↦ ?_⟩
    have hle : popFixedOrderLogLik J M p₀ θ₀ σ x.1 x.2 ≤
        popFixedOrderLogLik J M p₀ θ₀ σ xσ.1 xσ.2 := hxσ_max hx
    linarith
  have hσ_ev : ∀ᶠ I in atTop, σHat I = σ₀ := by
    classical
    let gap : Equiv.Perm (Fin J) → ℝ := fun σ ↦
      if h : σ = σ₀ then 1 else Classical.choose (hperm_gap σ h)
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty gap
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun σ _ ↦ by
      by_cases h : σ = σ₀
      · simp only [gap, dite_eq_left h]; norm_num
      · simp only [gap, dite_eq_right h]; exact (Classical.choose_spec (hperm_gap σ h)).1
    filter_upwards [Filter.eventually_all.mpr fun σ ↦ hunif σ (δ / 3) (by positivity),
      hx_mem, hge] with I hI hxI hgeI
    by_contra hne
    have h1 := abs_lt.mp (hI σ₀ (p₀, θ₀) hp₀_box)
    have h2 := abs_lt.mp (hI (σHat I) (xHat I) hxI)
    have hle_gap : δ ≤ gap (σHat I) := Finset.inf'_le gap (Finset.mem_univ _)
    simp only [gap, dite_eq_right hne] at hle_gap
    have h3 := (Classical.choose_spec (hperm_gap (σHat I) hne)).2 (xHat I) hxI
    rw [logLikCriterion_def] at hgeI; linarith
  have htend : Tendsto xHat atTop (𝓝 (p₀, θ₀)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ₀, hδ₀_pos, hgap⟩ := exists_gap_of_isKLIdentifiableOn hΘ'_comp (hpop_cont σ₀)
      (isKLIdentifiableOn_popFixedOrderLogLik hJ hM hp₀ hθ₀ ha' hb' hc hp₀_box) hε
    refine Filter.eventually_atTop.mp ?_
    filter_upwards [hunif σ₀ (δ₀ / 3) (by positivity), hx_mem, hge, hσ_ev] with I hI hxI hgeI hσI
    by_contra hnot; push Not at hnot
    have h1 := hgap (xHat I) hxI hnot; have h2 := abs_lt.mp (hI (xHat I) hxI)
    have h3 := abs_lt.mp (hI (p₀, θ₀) hp₀_box); rw [logLikCriterion_def, hσI] at hgeI; linarith
  exact ⟨htend, hσ_ev⟩

private lemma exists_shrunk_box_and_consistency {J M : ℕ} (hJ : 2 ≤ J) (hM : 1 ≤ M)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c)
    {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    {s : ℕ → MallowsBinomialSample J} (hs_le : ∀ i : ℕ, ∀ j : Fin J, (s i).1 j ≤ M)
    (havg : ∀ j : Fin J, Tendsto (fun I ↦ avgRating s I j) atTop (𝓝 ((M : ℝ) * p₀ j)))
    (hunif : ∀ a' b' : ℝ, 0 < a' → b' < 1 → a' < b' → ∀ σ : Equiv.Perm (Fin J), ∀ ε > 0,
      ∀ᶠ I in atTop, ∀ x ∈ paramBox J a' b' c d,
        |fixedOrderLogLikCriterion M s I σ x.1 x.2 - popFixedOrderLogLik J M p₀ θ₀ σ x.1 x.2| < ε)
    {pHat : ℕ → Fin J → ℝ} {θHat : ℕ → ℝ}
    (hx_box : ∀ᶠ I in atTop, (pHat I, θHat I) ∈ paramBox J a b c d)
    (hge_lik : ∀ᶠ I in atTop, ∃ σHat : Equiv.Perm (Fin J),
      scaledLikelihood M s I p₀ θ₀ ≤ fixedOrderScaledLikelihood M s I σHat (pHat I) (θHat I)) :
    Tendsto (fun I ↦ (pHat I, θHat I)) atTop (𝓝 (p₀, θ₀)) := by
  have hJ_pos : 0 < J := by omega
  let j_ne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ_pos⟩, Finset.mem_univ _⟩
  have hp₀_01 : ∀ j : Fin J, p₀ j ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦
    ⟨ha.trans_lt (hp₀ j).1, (hp₀ j).2.trans_le hb⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let L₀ : ℝ := Real.exp (popLogLik J M p₀ θ₀ p₀ θ₀)
  let δ_fn : Fin J → ℝ := fun j ↦ min ((M : ℝ) * p₀ j / 2) ((M : ℝ) * (1 - p₀ j) / 2)
  let δ₀ : ℝ := Finset.univ.inf' j_ne δ_fn
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff j_ne).mpr fun j _ ↦
    lt_min (div_pos (mul_pos hM_pos (hp₀_01 j).1) two_pos)
      (div_pos (mul_pos hM_pos (sub_pos.mpr (hp₀_01 j).2)) two_pos)
  let η : ℝ := min (1 / 2) (L₀ / 4)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt_half : η < L₀ / 2 :=
    (min_le_right _ _).trans_lt (by linarith [Real.exp_pos (popLogLik J M p₀ θ₀ p₀ θ₀)])
  let r : ℝ := η ^ δ₀⁻¹
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hη_pos _
  have hr_lt_one : r < 1 :=
    Real.rpow_lt_one hη_pos.le ((min_le_left _ _).trans_lt (by norm_num)) (inv_pos.mpr hδ₀_pos)
  have hr_pow : r ^ δ₀ = η := Real.rpow_inv_rpow hη_pos.le hδ₀_pos.ne'
  let pmin : ℝ := Finset.univ.inf' j_ne p₀
  let pmax : ℝ := Finset.univ.sup' j_ne p₀
  have hpmin_gt : a < pmin := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' j_ne p₀; simpa [pmin, hj] using (hp₀ j).1
  have hpmax_lt : pmax < b := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' j_ne p₀; simpa [pmax, hj] using (hp₀ j).2
  let a' : ℝ := if a = 0 then min r (pmin / 2) else a
  let b' : ℝ := if b = 1 then max (1 - r) ((pmax + 1) / 2) else b
  have ha'_pos : 0 < a' := by
    by_cases ha0 : a = 0
    · simp only [a', ite_eq_left ha0]; exact lt_min hr_pos (half_pos (ha.trans_lt hpmin_gt))
    · simp only [a', ite_eq_right ha0]; exact lt_of_le_of_ne ha (Ne.symm ha0)
  have ha'_lt_p₀ : ∀ j : Fin J, a' < p₀ j := fun j ↦ by
    by_cases ha0 : a = 0
    · simp only [a', ite_eq_left ha0]; have hle := Finset.inf'_le p₀ (Finset.mem_univ j)
      have hpos := ha.trans_lt hpmin_gt; exact (min_le_right _ _).trans_lt (by linarith)
    · simp only [a', ite_eq_right ha0]; exact (hp₀ j).1
  have hb'_lt_one : b' < 1 := by
    by_cases hb1 : b = 1
    · simp only [b', ite_eq_left hb1]; have hlt1 := hpmax_lt.trans_le hb
      exact max_lt (by linarith) (by linarith)
    · simp only [b', ite_eq_right hb1]; exact lt_of_le_of_ne hb hb1
  have hp₀_lt_b' : ∀ j : Fin J, p₀ j < b' := fun j ↦ by
    by_cases hb1 : b = 1
    · simp only [b', ite_eq_left hb1]; have hle := Finset.le_sup' p₀ (Finset.mem_univ j)
      have hlt1 := hpmax_lt.trans_le hb; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · simp only [b', ite_eq_right hb1]; exact (hp₀ j).2
  have ha'_lt_b' : a' < b' := (ha'_lt_p₀ ⟨0, hJ_pos⟩).trans (hp₀_lt_b' ⟨0, hJ_pos⟩)
  have hp₀_box' : (p₀, θ₀) ∈ paramBox J a' b' c d :=
    mem_paramBox_iff.mpr ⟨fun j ↦ ⟨(ha'_lt_p₀ j).le, (hp₀_lt_b' j).le⟩, ⟨hθ₀.1.le, hθ₀.2.le⟩⟩
  have havg_ev : ∀ᶠ I in atTop, ∀ j : Fin J,
      δ₀ ≤ avgRating s I j ∧ δ₀ ≤ (M : ℝ) - avgRating s I j :=
    Filter.eventually_all.mpr fun j ↦ by
      have h1 : ∀ᶠ I in atTop, (M : ℝ) * p₀ j / 2 < avgRating s I j :=
        (havg j).eventually (Ioi_mem_nhds (by linarith [mul_pos hM_pos (hp₀_01 j).1]))
      have h2 : ∀ᶠ I in atTop, avgRating s I j < (M : ℝ) - (M : ℝ) * (1 - p₀ j) / 2 :=
        (havg j).eventually (Iio_mem_nhds (by linarith [mul_pos hM_pos (sub_pos.mpr (hp₀_01 j).2)]))
      filter_upwards [h1, h2] with I hI1 hI2
      have hδ_le : δ₀ ≤ δ_fn j := Finset.inf'_le δ_fn (Finset.mem_univ j)
      exact ⟨hδ_le.trans ((min_le_left _ _).trans hI1.le),
        hδ_le.trans ((min_le_right _ _).trans (by linarith))⟩
  have hL₀_ev : ∀ᶠ I in atTop, L₀ / 2 < scaledLikelihood M s I p₀ θ₀ := by
    have htend_log : Tendsto (fun I ↦ logLikCriterion M s I p₀ θ₀) atTop
        (𝓝 (popLogLik J M p₀ θ₀ p₀ θ₀)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (hunif a' b' ha'_pos hb'_lt_one ha'_lt_b' (consensusRanking p₀) ε hε)
      exact ⟨N, fun I hI ↦ by
        simpa only [Real.dist_eq, logLikCriterion_def, popLogLik_def] using
          hN I hI (p₀, θ₀) hp₀_box'⟩
    filter_upwards [((Real.continuous_exp.tendsto _).comp htend_log).eventually
        (Ioi_mem_nhds (half_lt_self (Real.exp_pos _)))] with I hI
    rwa [scaledLikelihood_eq_exp_logLikCriterion M s I hp₀_01 θ₀]
  have hx_box' : ∀ᶠ I in atTop, (pHat I, θHat I) ∈ paramBox J a' b' c d := by
    filter_upwards [hx_box, hge_lik, havg_ev, hL₀_ev] with I hxI ⟨σI, hgeI⟩ havgI hLI
    by_contra hnot
    rw [mem_paramBox_iff] at hxI hnot; push Not at hnot
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin J, pHat I j₀ < a' ∨ b' < pHat I j₀ := by
      by_contra hall; push Not at hall; exact hnot (fun j ↦ ⟨(hall j).1, (hall j).2⟩) hxI.2
    have hx_01 : ∀ j : Fin J, pHat I j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
      ⟨ha.trans (hxI.1 j).1, (hxI.1 j).2.trans hb⟩
    have hmal_le : Real.exp (-θHat I * avgKendallDist s I σI) / mallowsPsi J (θHat I) ≤ 1 :=
      div_le_one_of_le₀ ((Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (hc.trans hxI.2.1)) (avgKendallDist_nonneg _ _ _))).trans
        (one_le_mallowsPsi J _)) (mallowsPsi_pos J _).le
    let f : Fin J → ℝ := fun j ↦ (pHat I j) ^ (avgRating s I j) *
      (1 - pHat I j) ^ ((M : ℝ) - avgRating s I j)
    have hf_nn : ∀ j : Fin J, 0 ≤ f j := fun j ↦
      mul_nonneg (Real.rpow_nonneg (hx_01 j).1 _) (Real.rpow_nonneg (sub_nonneg.mpr (hx_01 j).2) _)
    have hf_le1 : ∀ j : Fin J, f j ≤ 1 := fun j ↦
      (mul_le_mul (Real.rpow_le_one (hx_01 j).1 (hx_01 j).2 (avgRating_nonneg s I j))
        (Real.rpow_le_one (sub_nonneg.mpr (hx_01 j).2) (by linarith [(hx_01 j).1])
          (sub_nonneg.mpr (avgRating_le_of_le fun i _ ↦ hs_le i j)))
        (Real.rpow_nonneg (sub_nonneg.mpr (hx_01 j).2) _) zero_le_one).trans_eq (one_mul 1)
    have hf_j₀ : f j₀ ≤ η := by
      rcases hj₀ with hlt | hgt
      · have ha0 : a = 0 := by
          by_contra ha_ne; have h_eq : a' = a := ite_eq_right ha_ne; linarith [(hxI.1 j₀).1]
        have ha'_le_r : a' ≤ r := by simp only [a', ite_eq_left ha0]; exact min_le_left _ _
        exact (mul_le_of_le_one_right (Real.rpow_nonneg (hx_01 j₀).1 _)
          (Real.rpow_le_one (sub_nonneg.mpr (hx_01 j₀).2) (by linarith [(hx_01 j₀).1])
            (sub_nonneg.mpr (avgRating_le_of_le fun i _ ↦ hs_le i j₀)))).trans
          (((Real.rpow_le_rpow (hx_01 j₀).1 (hlt.le.trans ha'_le_r)
            (avgRating_nonneg s I j₀)).trans
            (Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt_one.le (havgI j₀).1)).trans_eq hr_pow)
      · have hb1 : b = 1 := by
          by_contra hb_ne; have h_eq : b' = b := ite_eq_right hb_ne; linarith [(hxI.1 j₀).2]
        have hr_le_b' : 1 - r ≤ b' := by simp only [b', ite_eq_left hb1]; exact le_max_left _ _
        exact (mul_le_of_le_one_left (Real.rpow_nonneg (sub_nonneg.mpr (hx_01 j₀).2) _)
          (Real.rpow_le_one (hx_01 j₀).1 (hx_01 j₀).2 (avgRating_nonneg s I j₀))).trans
          (((Real.rpow_le_rpow (sub_nonneg.mpr (hx_01 j₀).2) (by linarith)
            (sub_nonneg.mpr (avgRating_le_of_le fun i _ ↦ hs_le i j₀))).trans
            (Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt_one.le (havgI j₀).2)).trans_eq hr_pow)
    have hrest : ∏ j ∈ Finset.univ.erase j₀, f j ≤ 1 :=
      (Finset.prod_induction f (fun y ↦ 0 ≤ y ∧ y ≤ 1) (fun _ _ ha' hb' ↦
          ⟨mul_nonneg ha'.1 hb'.1, (mul_le_of_le_one_left hb'.1 ha'.2).trans hb'.2⟩)
        ⟨zero_le_one, le_rfl⟩ (fun j _ ↦ ⟨hf_nn j, hf_le1 j⟩)).2
    have hprod_le : ∏ j : Fin J, f j ≤ η :=
      (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j₀)).symm.trans_le
        ((mul_le_mul_of_nonneg_left hrest (hf_nn j₀)).trans ((mul_one _).le.trans hf_j₀))
    have hlik_le : fixedOrderScaledLikelihood M s I σI (pHat I) (θHat I) ≤ η := by
      rw [fixedOrderScaledLikelihood_def]
      exact (mul_le_mul hmal_le hprod_le (Finset.prod_nonneg fun j _ ↦ hf_nn j)
        zero_le_one).trans_eq (one_mul η)
    linarith [hη_lt_half]
  classical
  let σHat : ℕ → Equiv.Perm (Fin J) := fun I ↦
    if h : ∃ σ : Equiv.Perm (Fin J), scaledLikelihood M s I p₀ θ₀ ≤
        fixedOrderScaledLikelihood M s I σ (pHat I) (θHat I)
    then Classical.choose h else 1
  have hge_log : ∀ᶠ I in atTop,
      logLikCriterion M s I p₀ θ₀ ≤
        fixedOrderLogLikCriterion M s I (σHat I) (pHat I) (θHat I) := by
    filter_upwards [hx_box', hge_lik] with I hxI' hex
    have hgeI : scaledLikelihood M s I p₀ θ₀ ≤
        fixedOrderScaledLikelihood M s I (σHat I) (pHat I) (θHat I) := by
      simp only [σHat, dite_eq_left hex]; exact Classical.choose_spec hex
    have hxI_01 : ∀ j : Fin J, pHat I j ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦
      ⟨ha'_pos.trans_le ((mem_paramBox_iff.mp hxI').1 j).1,
       ((mem_paramBox_iff.mp hxI').1 j).2.trans_lt hb'_lt_one⟩
    rw [scaledLikelihood_eq_exp_logLikCriterion M s I hp₀_01 θ₀,
      fixedOrderScaledLikelihood_eq_exp_fixedOrderLogLikCriterion M s I (σHat I) hxI_01
        (θHat I), Real.exp_le_exp] at hgeI
    exact hgeI
  exact (deterministic_consistency_of_uniform hJ hM hp₀_01 (hc.trans_lt hθ₀.1)
    ha'_pos hb'_lt_one hc hp₀_box' (hunif a' b' ha'_pos hb'_lt_one ha'_lt_b') hx_box' hge_log).1

private lemma ae_uniform_tendsto_all_boxes {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {p₀ : Fin J → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc (0 : ℝ) 1) (θ₀ : ℝ) {c d : ℝ} :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀,
      ∀ a' b' : ℝ, 0 < a' → b' < 1 → a' < b' → ∀ σ : Equiv.Perm (Fin J), ∀ ε > 0,
        ∀ᶠ I in atTop, ∀ x ∈ paramBox J a' b' c d,
          |fixedOrderLogLikCriterion M ω I σ x.1 x.2 -
            popFixedOrderLogLik J M p₀ θ₀ σ x.1 x.2| < ε := by
  have hq : ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀, ∀ q₁ q₂ : ℚ,
      (0 : ℝ) < (q₁ : ℝ) → (q₂ : ℝ) < 1 → (q₁ : ℝ) < (q₂ : ℝ) → ∀ σ : Equiv.Perm (Fin J), ∀ ε > 0,
        ∀ᶠ I in atTop, ∀ x ∈ paramBox J q₁ q₂ c d,
          |fixedOrderLogLikCriterion M ω I σ x.1 x.2 -
            popFixedOrderLogLik J M p₀ θ₀ σ x.1 x.2| < ε := by
    rw [ae_all_iff]; intro q₁; rw [ae_all_iff]; intro q₂
    by_cases hcond : (0 : ℝ) < (q₁ : ℝ) ∧ (q₂ : ℝ) < 1 ∧ (q₁ : ℝ) < (q₂ : ℝ)
    · filter_upwards [ae_uniform_tendsto_fixedOrderLogLikCriterion hp₀ θ₀ hcond.1 hcond.2.1]
        with ω hω _ _ _; exact hω
    · exact Eventually.of_forall fun _ h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hcond
  filter_upwards [hq] with ω hqω a' b' ha' hb' hab' σ ε hε
  obtain ⟨q₁, _, hq₁_hi⟩ := exists_rat_btwn ha'
  obtain ⟨q₂, hq₂_lo, _⟩ := exists_rat_btwn hb'
  have hsub : paramBox J a' b' c d ⊆ paramBox J q₁ q₂ c d := fun x hx ↦
    mem_paramBox_iff.mpr ⟨fun j ↦ ⟨hq₁_hi.le.trans ((mem_paramBox_iff.mp hx).1 j).1,
      ((mem_paramBox_iff.mp hx).1 j).2.trans hq₂_lo.le⟩, (mem_paramBox_iff.mp hx).2⟩
  filter_upwards [hqω q₁ q₂ (by assumption) (by assumption)
    (hq₁_hi.trans (hab'.trans hq₂_lo)) σ ε hε] with I hI x hx
  exact hI x (hsub hx)

/-- **Strong consistency of arbitrary Mallows--Binomial empirical maximizers (`pearce2022unified`)**
for `scaledLikelihood` on `[a, b]^J × [c, d] ⊆ [0, 1]^J × [0, ∞)`. -/
theorem ae_tendsto_of_isEmpiricalMaximizerOn_scaledLikelihood {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c)
    {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    {pHat : ℕ → (ℕ → MallowsBinomialSample J) → Fin J → ℝ}
    {θHat : ℕ → (ℕ → MallowsBinomialSample J) → ℝ}
    (hmax : ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀, ∀ᶠ I in atTop,
      IsEmpiricalMaximizerOn (paramBox J a b c d)
        (fun x ↦ scaledLikelihood M ω I x.1 x.2) (pHat I ω, θHat I ω)) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀,
      Tendsto (fun I ↦ (pHat I ω, θHat I ω)) atTop (𝓝 (p₀, θ₀)) := by
  have hp₀_Icc : ∀ j, p₀ j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨ha.trans (hp₀ j).1.le, (hp₀ j).2.le.trans hb⟩
  have hp₀_box : (p₀, θ₀) ∈ paramBox J a b c d :=
    mem_paramBox_iff.mpr ⟨fun j ↦ ⟨(hp₀ j).1.le, (hp₀ j).2.le⟩, ⟨hθ₀.1.le, hθ₀.2.le⟩⟩
  have havg_all : ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀, ∀ j : Fin J,
      Tendsto (fun I ↦ avgRating ω I j) atTop (𝓝 ((M : ℝ) * p₀ j)) :=
    ae_all_iff.mpr fun j ↦ ae_tendsto_avgRating hp₀_Icc θ₀ j
  filter_upwards [ae_mallowsBinomialInfiniteMeasure_le J M p₀ θ₀, havg_all,
    ae_uniform_tendsto_all_boxes hp₀_Icc θ₀, hmax] with ω hleω havgω hunifω hmaxω
  exact exists_shrunk_box_and_consistency hJ hM ha hb hc hp₀ hθ₀ hleω havgω hunifω
    (hmaxω.mono fun _ h ↦ h.1)
    (hmaxω.mono fun _ h ↦ ⟨consensusRanking (pHat _ ω),
      by simpa only [scaledLikelihood_def] using h.2 (p₀, θ₀) hp₀_box⟩)

/-- **Strong consistency of arbitrary Mallows--Binomial empirical maximizers (`pearce2022unified`)**
for `logLikCriterion` on any interior box `paramBox J a b c d ⊂ (0, 1)^J × [0, ∞)`. -/
theorem ae_tendsto_of_isEmpiricalMaximizerOn_logLikCriterion {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {a b c d : ℝ} (ha : 0 < a) (hb : b < 1) (hc : 0 ≤ c)
    {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    {pHat : ℕ → (ℕ → MallowsBinomialSample J) → Fin J → ℝ}
    {θHat : ℕ → (ℕ → MallowsBinomialSample J) → ℝ}
    (hmax : ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀, ∀ᶠ I in atTop,
      IsEmpiricalMaximizerOn (paramBox J a b c d)
        (fun x ↦ logLikCriterion M ω I x.1 x.2) (pHat I ω, θHat I ω)) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀,
      Tendsto (fun I ↦ (pHat I ω, θHat I ω)) atTop (𝓝 (p₀, θ₀)) := by
  refine ae_tendsto_of_isEmpiricalMaximizerOn_scaledLikelihood hJ hM ha.le hb.le hc hp₀ hθ₀ ?_
  filter_upwards [hmax] with ω hω
  filter_upwards [hω] with I hI
  have hmem01 : ∀ x ∈ paramBox J a b c d, ∀ j : Fin J, x.1 j ∈ Set.Ioo (0 : ℝ) 1 :=
    fun x hx j ↦ ⟨ha.trans_le ((mem_paramBox_iff.mp hx).1 j).1,
      ((mem_paramBox_iff.mp hx).1 j).2.trans_lt hb⟩
  refine ⟨hI.1, fun x hx ↦ ?_⟩
  dsimp only
  rw [scaledLikelihood_eq_exp_logLikCriterion M ω I (hmem01 x hx) x.2,
    scaledLikelihood_eq_exp_logLikCriterion M ω I (hmem01 _ hI.1) (θHat I ω), Real.exp_le_exp]
  exact hI.2 x hx

/-! ### Canonical Measurable Isotonic MLE -/

private lemma fixedOrderScaledLikelihood_congr {I J M : ℕ}
    {s₁ s₂ : ℕ → MallowsBinomialSample J} (h : ∀ i < I, s₁ i = s₂ i)
    (σ : Equiv.Perm (Fin J)) (p : Fin J → ℝ) (θ : ℝ) :
    fixedOrderScaledLikelihood M s₁ I σ p θ = fixedOrderScaledLikelihood M s₂ I σ p θ := by
  have h1 : avgKendallDist s₁ I σ = avgKendallDist s₂ I σ := by
    rw [avgKendallDist_def, avgKendallDist_def]
    exact congrArg _ (Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)])
  have h2 : ∀ j : Fin J, avgRating s₁ I j = avgRating s₂ I j := fun j ↦ by
    rw [avgRating_def, avgRating_def]
    exact congrArg _ (Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)])
  simp only [fixedOrderScaledLikelihood_def, h1, h2]

/-- Existence of a joint maximizer `(x, σ)` over all isotonic cells `isotonicParamBox J a b c d σ`.
-/
theorem exists_isotonicMaximizer {I J : ℕ} (M : ℕ) (t : Fin I → MallowsBinomialSample J)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∃ pair : ((Fin J → ℝ) × ℝ) × Equiv.Perm (Fin J),
      pair.1 ∈ isotonicParamBox J a b c d pair.2 ∧
      ((∀ i j, (t i).1 j ≤ M) → ∀ (σ : Equiv.Perm (Fin J)) (x : (Fin J → ℝ) × ℝ),
        x ∈ isotonicParamBox J a b c d σ →
          fixedOrderScaledLikelihood M
              (fun k ↦ if hk : k < I then t ⟨k, hk⟩ else (fun _ ↦ 0, 1)) I σ x.1 x.2 ≤
            fixedOrderScaledLikelihood M
              (fun k ↦ if hk : k < I then t ⟨k, hk⟩ else (fun _ ↦ 0, 1))
              I pair.2 pair.1.1 pair.1.2) := by
  let ext : ℕ → MallowsBinomialSample J :=
    fun k ↦ if hk : k < I then t ⟨k, hk⟩ else (fun _ ↦ 0, 1)
  by_cases ht : ∀ i j, (t i).1 j ≤ M
  · have hcell : ∀ σ : Equiv.Perm (Fin J), ∃ x ∈ isotonicParamBox J a b c d σ,
        IsMaxOn (fun y : (Fin J → ℝ) × ℝ ↦ fixedOrderScaledLikelihood M ext I σ y.1 y.2)
          (isotonicParamBox J a b c d σ) x := fun σ ↦
      (isCompact_isotonicParamBox J a b c d σ).exists_isMaxOn
        (nonempty_isotonicParamBox J hab hcd σ)
        (continuous_fixedOrderScaledLikelihood M ext I σ fun k hk j ↦ by
          simpa [ext, dite_eq_left hk] using ht ⟨k, hk⟩ j).continuousOn
    choose xσ hxσ_mem hxσ_max using hcell
    obtain ⟨σStar, _, hσStar_max⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Equiv.Perm (Fin J)))
      (fun σ ↦ fixedOrderScaledLikelihood M ext I σ (xσ σ).1 (xσ σ).2) ⟨1, Finset.mem_univ 1⟩
    exact ⟨(xσ σStar, σStar), hxσ_mem σStar, fun _ σ x hx ↦
      (hxσ_max σ hx).trans (hσStar_max σ (Finset.mem_univ σ))⟩
  · exact ⟨(((fun _ ↦ a), c), 1),
      ⟨mem_paramBox_iff.mpr ⟨fun _ ↦ ⟨le_rfl, hab⟩, ⟨le_rfl, hcd⟩⟩, fun _ _ _ ↦ le_rfl⟩,
      fun hbad ↦ absurd hbad ht⟩

/-- Canonical measurable isotonic maximum likelihood estimator on `paramBox J a b c d`. -/
noncomputable def canonicalMLE (J M : ℕ) (a b c d : ℝ) (I : ℕ)
    (s : ℕ → MallowsBinomialSample J) : (Fin J → ℝ) × ℝ :=
  if h : a ≤ b ∧ c ≤ d then
    (Classical.choose (exists_isotonicMaximizer M (fun i : Fin I ↦ s i.1) h.1 h.2)).1
  else ((fun _ ↦ a), c)

/-- Definitional unfolding of `canonicalMLE`. -/
theorem canonicalMLE_def (J M : ℕ) (a b c d : ℝ) (I : ℕ) (s : ℕ → MallowsBinomialSample J) :
    canonicalMLE J M a b c d I s =
      if h : a ≤ b ∧ c ≤ d then
        (Classical.choose (exists_isotonicMaximizer M (fun i : Fin I ↦ s i.1) h.1 h.2)).1
      else ((fun _ ↦ a), c) := by rw [canonicalMLE]

/-- Measurability of `canonicalMLE J M a b c d I`. -/
theorem measurable_canonicalMLE (J M : ℕ) (a b c d : ℝ) (I : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))] :
    Measurable (fun ω : ℕ → MallowsBinomialSample J ↦ canonicalMLE J M a b c d I ω) := by
  let g : (Fin I → MallowsBinomialSample J) → (Fin J → ℝ) × ℝ := fun t ↦
    if h : a ≤ b ∧ c ≤ d then (Classical.choose (exists_isotonicMaximizer M t h.1 h.2)).1
    else ((fun _ ↦ a), c)
  change Measurable (g ∘ fun ω : ℕ → MallowsBinomialSample J ↦ fun i : Fin I ↦ ω i.1)
  exact Measurable.of_discrete.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

/-- Membership of `canonicalMLE` in `paramBox J a b c d` whenever `a ≤ b` and `c ≤ d`. -/
theorem canonicalMLE_mem_paramBox {J M : ℕ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (I : ℕ) (s : ℕ → MallowsBinomialSample J) :
    canonicalMLE J M a b c d I s ∈ paramBox J a b c d := by
  rw [canonicalMLE_def, dite_eq_left ⟨hab, hcd⟩]
  exact (Classical.choose_spec
    (exists_isotonicMaximizer M (fun i : Fin I ↦ s i.1) hab hcd)).1.1

private lemma canonicalMLE_perm_dom {J M : ℕ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (I : ℕ) {s : ℕ → MallowsBinomialSample J} (hs : ∀ i < I, ∀ j, (s i).1 j ≤ M) :
    ∃ σStar : Equiv.Perm (Fin J),
      canonicalMLE J M a b c d I s ∈ isotonicParamBox J a b c d σStar ∧
      ∀ (σ : Equiv.Perm (Fin J)) (x : (Fin J → ℝ) × ℝ),
        x ∈ isotonicParamBox J a b c d σ →
          fixedOrderScaledLikelihood M s I σ x.1 x.2 ≤
            fixedOrderScaledLikelihood M s I σStar
              (canonicalMLE J M a b c d I s).1 (canonicalMLE J M a b c d I s).2 := by
  have hspec := Classical.choose_spec
    (exists_isotonicMaximizer M (fun i : Fin I ↦ s i.1) hab hcd)
  refine ⟨(Classical.choose (exists_isotonicMaximizer M (fun i : Fin I ↦ s i.1) hab hcd)).2, ?_,
    fun σ x hx ↦ ?_⟩
  · rw [canonicalMLE_def, dite_eq_left ⟨hab, hcd⟩]; exact hspec.1
  · have hdom := hspec.2 (fun i j ↦ hs i.1 i.2 j) σ x hx
    have hcongr1 := fixedOrderScaledLikelihood_congr (I := I) (M := M)
      (s₁ := s) (s₂ := fun k ↦ if hk : k < I then s (⟨k, hk⟩ : Fin I).1 else (fun _ ↦ 0, 1))
      (fun k hk ↦ by simp [dite_eq_left hk]) σ x.1 x.2
    have hcongr2 := fixedOrderScaledLikelihood_congr (I := I) (M := M)
      (s₁ := fun k ↦ if hk : k < I then s (⟨k, hk⟩ : Fin I).1 else (fun _ ↦ 0, 1)) (s₂ := s)
      (fun k hk ↦ by simp [dite_eq_left hk])
      (Classical.choose (exists_isotonicMaximizer M (fun i : Fin I ↦ s i.1) hab hcd)).2
      (Classical.choose (exists_isotonicMaximizer M (fun i : Fin I ↦ s i.1) hab hcd)).1.1
      (Classical.choose (exists_isotonicMaximizer M (fun i : Fin I ↦ s i.1) hab hcd)).1.2
    rw [canonicalMLE_def, dite_eq_left ⟨hab, hcd⟩]
    exact hcongr1.le.trans (hdom.trans hcongr2.le)

/-- Almost-sure strong consistency of `canonicalMLE` under `mallowsBinomialInfiniteMeasure`. -/
theorem ae_tendsto_canonicalMLE {J M : ℕ} (hJ : 2 ≤ J) (hM : 1 ≤ M)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c)
    {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀,
      Tendsto (fun I ↦ canonicalMLE J M a b c d I ω) atTop (𝓝 (p₀, θ₀)) := by
  have hJ_pos : 0 < J := by omega
  have hab : a ≤ b := (hp₀ ⟨0, hJ_pos⟩).1.le.trans (hp₀ ⟨0, hJ_pos⟩).2.le
  have hcd : c ≤ d := hθ₀.1.le.trans hθ₀.2.le
  have hp₀_Icc : ∀ j, p₀ j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨ha.trans (hp₀ j).1.le, (hp₀ j).2.le.trans hb⟩
  have hp₀_box : (p₀, θ₀) ∈ paramBox J a b c d :=
    mem_paramBox_iff.mpr ⟨fun j ↦ ⟨(hp₀ j).1.le, (hp₀ j).2.le⟩, ⟨hθ₀.1.le, hθ₀.2.le⟩⟩
  have havg_all : ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀, ∀ j : Fin J,
      Tendsto (fun I ↦ avgRating ω I j) atTop (𝓝 ((M : ℝ) * p₀ j)) :=
    ae_all_iff.mpr fun j ↦ ae_tendsto_avgRating hp₀_Icc θ₀ j
  filter_upwards [ae_mallowsBinomialInfiniteMeasure_le J M p₀ θ₀, havg_all,
    ae_uniform_tendsto_all_boxes hp₀_Icc θ₀] with ω hleω havgω hunifω
  have hge_lik : ∀ᶠ I in atTop, ∃ σHat : Equiv.Perm (Fin J),
      scaledLikelihood M ω I p₀ θ₀ ≤
        fixedOrderScaledLikelihood M ω I σHat
          (canonicalMLE J M a b c d I ω).1 (canonicalMLE J M a b c d I ω).2 :=
    Eventually.of_forall fun I ↦ by
      obtain ⟨σStar, _, hdom⟩ := canonicalMLE_perm_dom hab hcd I (fun i _ j ↦ hleω i j)
      refine ⟨σStar, ?_⟩
      rw [scaledLikelihood_def]
      exact hdom (consensusRanking p₀) (p₀, θ₀) (mem_isotonicParamBox_consensusRanking hp₀_box)
  have hbox : ∀ᶠ I in atTop,
      ((canonicalMLE J M a b c d I ω).1, (canonicalMLE J M a b c d I ω).2) ∈
        paramBox J a b c d :=
    Eventually.of_forall fun I ↦ by
      rw [Prod.mk.eta]; exact canonicalMLE_mem_paramBox hab hcd I ω
  have htend := exists_shrunk_box_and_consistency hJ hM ha hb hc hp₀ hθ₀ hleω havgω hunifω
    (pHat := fun I ↦ (canonicalMLE J M a b c d I ω).1)
    (θHat := fun I ↦ (canonicalMLE J M a b c d I ω).2) hbox hge_lik
  exact htend.congr (fun I ↦ Prod.mk.eta)

/-- When `p₀` has pairwise distinct coordinates, `canonicalMLE` almost surely eventually has
pairwise distinct coordinates, consensus ranking `consensusRanking p₀`, interior membership in
`(0, 1)^J`, and maximizes `scaledLikelihood` and `logLikCriterion`. -/
theorem ae_eventually_distinct_and_isEmpiricalMaximizerOn_canonicalMLE {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c)
    {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀, ∀ᶠ I in atTop,
      Pairwise (fun j k ↦ (canonicalMLE J M a b c d I ω).1 j ≠
        (canonicalMLE J M a b c d I ω).1 k) ∧
      consensusRanking (canonicalMLE J M a b c d I ω).1 = consensusRanking p₀ ∧
      (∀ j, (canonicalMLE J M a b c d I ω).1 j ∈ Set.Ioo 0 1) ∧
      IsEmpiricalMaximizerOn (paramBox J a b c d)
        (fun x ↦ scaledLikelihood M ω I x.1 x.2) (canonicalMLE J M a b c d I ω) ∧
      IsEmpiricalMaximizerOn {x ∈ paramBox J a b c d | ∀ j, x.1 j ∈ Set.Ioo 0 1}
        (fun x ↦ logLikCriterion M ω I x.1 x.2) (canonicalMLE J M a b c d I ω) := by
  have hJ_pos : 0 < J := by omega
  have hab : a ≤ b := (hp₀ ⟨0, hJ_pos⟩).1.le.trans (hp₀ ⟨0, hJ_pos⟩).2.le
  obtain ⟨ε_ball, hε_pos, hball⟩ := exists_ball_consensusRanking_eq hp₀_pw
  filter_upwards [ae_mallowsBinomialInfiniteMeasure_le J M p₀ θ₀,
    ae_tendsto_canonicalMLE hJ hM ha hb hc hp₀ hθ₀] with ω hleω htendω
  have htend_p : Tendsto (fun I ↦ (canonicalMLE J M a b c d I ω).1) atTop (𝓝 p₀) :=
    continuous_fst.continuousAt.tendsto.comp htendω
  filter_upwards [htend_p.eventually (Metric.ball_mem_nhds p₀ hε_pos),
    Filter.eventually_all.mpr fun j ↦
      ((continuous_apply j).continuousAt.tendsto.comp htend_p).eventually
        (isOpen_Ioo.mem_nhds ⟨ha.trans_lt (hp₀ j).1, (hp₀ j).2.trans_le hb⟩)]
    with I hballI hIooI
  obtain ⟨hcons, hpw⟩ := hball _ hballI
  obtain ⟨σStar, hbox_star, hdom_star⟩ := canonicalMLE_perm_dom hab
    (hθ₀.1.le.trans hθ₀.2.le) I (fun i _ j ↦ hleω i j)
  have hσ_eq : consensusRanking (canonicalMLE J M a b c d I ω).1 = σStar :=
    consensusRanking_eq_of_monotone_of_pairwise hpw hbox_star.2
  have hIooI' : ∀ j : Fin J, (canonicalMLE J M a b c d I ω).1 j ∈ Set.Ioo (0 : ℝ) 1 :=
    fun j ↦ hIooI j
  have hmax_scaled : IsEmpiricalMaximizerOn (paramBox J a b c d)
      (fun x ↦ scaledLikelihood M ω I x.1 x.2) (canonicalMLE J M a b c d I ω) := by
    refine ⟨canonicalMLE_mem_paramBox hab (hθ₀.1.le.trans hθ₀.2.le) I ω, fun x hx ↦ ?_⟩
    dsimp only; rw [scaledLikelihood_def, scaledLikelihood_def, hσ_eq]
    exact hdom_star (consensusRanking x.1) x (mem_isotonicParamBox_consensusRanking hx)
  have hmax_log : IsEmpiricalMaximizerOn
      {x ∈ paramBox J a b c d | ∀ j, x.1 j ∈ Set.Ioo 0 1}
      (fun x ↦ logLikCriterion M ω I x.1 x.2) (canonicalMLE J M a b c d I ω) := by
    refine ⟨⟨canonicalMLE_mem_paramBox hab (hθ₀.1.le.trans hθ₀.2.le) I ω, hIooI'⟩, fun x hx ↦ ?_⟩
    dsimp only
    rw [← Real.exp_le_exp, ← scaledLikelihood_eq_exp_logLikCriterion M ω I hx.2 x.2,
      ← scaledLikelihood_eq_exp_logLikCriterion M ω I hIooI' (canonicalMLE J M a b c d I ω).2]
    exact hmax_scaled.2 x hx.1
  exact ⟨hpw, hcons, hIooI', hmax_scaled, hmax_log⟩

/-- On an interior box `paramBox J a b c d` (`0 < a`, `b < 1`), when `p₀` has pairwise distinct
coordinates, `canonicalMLE` almost surely eventually maximizes `logLikCriterion`. -/
theorem ae_eventually_isEmpiricalMaximizerOn_logLikCriterion_canonicalMLE {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {a b c d : ℝ} (ha : 0 < a) (hb : b < 1) (hc : 0 ≤ c)
    {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀, ∀ᶠ I in atTop,
      IsEmpiricalMaximizerOn (paramBox J a b c d)
        (fun x ↦ logLikCriterion M ω I x.1 x.2) (canonicalMLE J M a b c d I ω) := by
  filter_upwards [ae_eventually_distinct_and_isEmpiricalMaximizerOn_canonicalMLE hJ hM ha.le hb.le
    hc hp₀ hθ₀ hp₀_pw] with ω hω
  filter_upwards [hω] with I hI
  refine ⟨hI.2.2.2.1.1, fun x hx ↦ hI.2.2.2.2.2 x ⟨hx, fun j ↦ ?_⟩⟩
  exact ⟨ha.trans_le ((mem_paramBox_iff.mp hx).1 j).1,
    ((mem_paramBox_iff.mp hx).1 j).2.trans_lt hb⟩

/-! ### Intended-Domain Witness (`J = 3`, `M = 2`, `p₀ = ![0.1, 0.4, 0.8]`, `θ₀ = 1`) -/

/-- Concrete intended-domain witness verifying measurability, box membership, consensus ranking
`1`, strong consistency, and eventual empirical maximization of `canonicalMLE`. -/
theorem intendedDomain_fin3_witness :
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
    let p₀ : Fin 3 → ℝ := ![0.1, 0.4, 0.8]
    let θ₀ : ℝ := 1
    consensusRanking p₀ = 1 ∧
      (∀ I : ℕ, Measurable
        (fun ω : ℕ → MallowsBinomialSample 3 ↦ canonicalMLE 3 2 0 1 0 5 I ω)) ∧
      (∀ I s, canonicalMLE 3 2 0 1 0 5 I s ∈ paramBox 3 0 1 0 5) ∧
      (∀ᵐ ω ∂mallowsBinomialInfiniteMeasure 3 2 p₀ θ₀,
        Tendsto (fun I ↦ canonicalMLE 3 2 0 1 0 5 I ω) atTop (𝓝 (p₀, θ₀))) ∧
      (∀ᵐ ω ∂mallowsBinomialInfiniteMeasure 3 2 p₀ θ₀, ∀ᶠ I in atTop,
        Pairwise (fun j k ↦ (canonicalMLE 3 2 0 1 0 5 I ω).1 j ≠
          (canonicalMLE 3 2 0 1 0 5 I ω).1 k) ∧
        consensusRanking (canonicalMLE 3 2 0 1 0 5 I ω).1 = consensusRanking p₀ ∧
        (∀ j, (canonicalMLE 3 2 0 1 0 5 I ω).1 j ∈ Set.Ioo 0 1) ∧
        IsEmpiricalMaximizerOn (paramBox 3 0 1 0 5)
          (fun x ↦ scaledLikelihood 2 ω I x.1 x.2) (canonicalMLE 3 2 0 1 0 5 I ω) ∧
        IsEmpiricalMaximizerOn {x ∈ paramBox 3 0 1 0 5 | ∀ j, x.1 j ∈ Set.Ioo 0 1}
          (fun x ↦ logLikCriterion 2 ω I x.1 x.2) (canonicalMLE 3 2 0 1 0 5 I ω)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  let p₀ : Fin 3 → ℝ := ![0.1, 0.4, 0.8]
  let θ₀ : ℝ := 1
  have hp₀ : ∀ j : Fin 3, p₀ j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j; fin_cases j <;> norm_num [p₀]
  have hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 5 := by norm_num [θ₀]
  have hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k := by
    intro j k hjk; fin_cases j <;> fin_cases k <;> simp at hjk ⊢ <;> norm_num [p₀]
  have hp₀_mono : Monotone (p₀ ∘ (1 : Equiv.Perm (Fin 3))) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [p₀]
  exact ⟨consensusRanking_eq_of_monotone_of_pairwise hp₀_pw hp₀_mono,
    fun I ↦ measurable_canonicalMLE 3 2 0 1 0 5 I,
    fun I s ↦ canonicalMLE_mem_paramBox (by norm_num) (by norm_num) I s,
    ae_tendsto_canonicalMLE (by decide) (by decide) le_rfl le_rfl le_rfl hp₀ hθ₀,
    ae_eventually_distinct_and_isEmpiricalMaximizerOn_canonicalMLE
      (by decide) (by decide) le_rfl le_rfl le_rfl hp₀ hθ₀ hp₀_pw⟩

end StrongConsistency

end Papers.arxiv_2206_12365
