module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Vasal, "A dynamic program to
   achieve capacity of multiple access channel with noiseless feedback", arXiv:2202.02320 (v1),
   https://arxiv.org/abs/2202.02320. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02320.DirectedInfo

/-!
# Common and Private Belief Updates, DSAHT Dynamic Programming, and Instantaneous Information

This module formalizes Section III.C of `arXiv:2202.02320v1`:
1. **Common belief $\pi_t$ and Bayes update $F(\pi_{t-1}, e_t, y_t)$** (Equations (11)–(12a),
   , ) and exact posterior factorization.
2. **DSAHT Dynamic Program** (Equations (13)–(15)) and Bellman verification theorem for **(P1)**.
3. **Private beliefs $\hat{\pi}^i_t$ and update $\hat{F}^i(\hat{\pi}^i_{t-1}, e^i_t, x^i_t)$**
   (Equations (16)–(19), ) and posterior marginal agreement.
4. **Time-invariant mutual information functions $i_1, i_2, i_3, i$ and Fact 2**
   (, Equations (20a)–(23)).

## Main declarations

In `Papers.arxiv_2202_02320` (for `main.tex`, Section III.C,
lines 348–455):
- Eqs. (11)–(12a): `commonBeliefNum`,
  `commonObsProb`, `commonObsPMF`, `commonBeliefUpdate`, `rolloutCommonBelief`,
  `schemeJointPMF_eq_schemeOutputPMF_mul_rolloutCommonBelief`.
- Eqs. (13)–(15): `dsahtTerminalCost`, `dsahtQValue`, `dsahtBellmanValue`,
  `dsahtBellmanValue_eq_dsahtMinErrorProb`.
- Eqs. (16)–(19): `privateBeliefNum`, `privateFiberProb`,
  `privateBeliefUpdate`, `iteratedPrivateBelief`, `rolloutPrivateBelief1`,
  `rolloutPrivateBelief2`, `eq19_privateBelief1_marginal_posterior`,
  `eq19_privateBelief2_marginal_posterior`.
- Fact 2 (, Eqs. (20a)–(23)): `instMutualInfo1`, `instMutualInfo2`,
  `instMutualInfo3`, `instWeightedMutualInfo`, `fact2_step_condMutualInfo1_eq`,
  `fact2_step_condMutualInfo2_eq`, `fact2_step_condMutualInfo3_eq`,
  `fact2_step_weighted_condMutualInfo_eq`.
-/
public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Set
namespace Papers.arxiv_2202_02320

/-! ### Common belief update $F(\pi_{t-1}, e_t, y_t)$ and exact Bayes posterior rollout -/
section CommonBeliefUpdate
variable {M₁ M₂ X₁ X₂ Y : Type*}

/-- Unnormalized Bayes numerator $Q(y_t \mid e^1_t(m^1), e^2_t(m^2))\, \pi_{t-1}(m^1, m^2)$
(Equation (12a), line 368). -/
@[expose] def commonBeliefNum (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) (m : M₁ × M₂) : ℝ≥0∞ :=
  Q (e.1 m.1, e.2 m.2) y * π m
/-- Definitional unfolding of `commonBeliefNum`. -/
lemma commonBeliefNum_def (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) (m : M₁ × M₂) :
    commonBeliefNum Q π e y m = Q (e.1 m.1, e.2 m.2) y * π m := by rfl
/-- Finiteness of `commonBeliefNum Q π e y m`. -/
theorem commonBeliefNum_ne_top (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) (m : M₁ × M₂) : commonBeliefNum Q π e y m ≠ ∞ :=
  ENNReal.mul_ne_top ((Q _).apply_ne_top y) (π.apply_ne_top m)
variable [Fintype M₁] [Fintype M₂]
/-- Marginal observation probability $\sum_{m^1, m^2} Q(y_t \mid e^1_t(m^1), e^2_t(m^2))\,
\pi_{t-1}(m^1, m^2)$ (Equation (12a), line 369). -/
@[expose] def commonObsProb (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) : ℝ≥0∞ :=
  ∑ m : M₁ × M₂, commonBeliefNum Q π e y m
/-- Definitional unfolding of `commonObsProb`. -/
lemma commonObsProb_def (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) :
    commonObsProb Q π e y = ∑ m : M₁ × M₂, commonBeliefNum Q π e y m := by rfl
/-- Finiteness of `commonObsProb Q π e y`. -/
theorem commonObsProb_ne_top (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) : commonObsProb Q π e y ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun m _ ↦ commonBeliefNum_ne_top Q π e y m
/-- On a finite output alphabet `Y`, `commonObsProb Q π e y` sums to $1$ over `y : Y`. -/
theorem sum_commonObsProb_eq_one [Fintype Y] (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) : ∑ y : Y, commonObsProb Q π e y = 1 := by
  simp_rw [commonObsProb_def, commonBeliefNum_def]; rw [Finset.sum_comm]
  have hrow : ∀ m : M₁ × M₂, (∑ y : Y, Q (e.1 m.1, e.2 m.2) y * π m) = π m := fun m ↦ by
    rw [← Finset.sum_mul, ← tsum_fintype (L := SummationFilter.unconditional _),
      (Q _).tsum_coe, one_mul]
  simp_rw [hrow, ← tsum_fintype (L := SummationFilter.unconditional _), π.tsum_coe]

/-- One-step channel output `PMF` $\mathbb{P}(Y_t = \cdot \mid \pi_{t-1}, e_t)$. -/
def commonObsPMF [Fintype Y] (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) : PMF Y :=
  PMF.ofFintype (commonObsProb Q π e) (sum_commonObsProb_eq_one Q π e)

/-- Evaluating `commonObsPMF Q π e` at `y` gives `commonObsProb Q π e y`. -/
@[simp, grind =]
theorem commonObsPMF_apply [Fintype Y] (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) :
    commonObsPMF Q π e y = commonObsProb Q π e y := by rfl

/-- Normalized common belief weights sum to $1$ whenever `commonObsProb Q π e y ≠ 0`. -/
lemma sum_commonBeliefNum_div_eq_one (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) (hy : commonObsProb Q π e y ≠ 0) :
    ∑ m : M₁ × M₂, commonBeliefNum Q π e y m / commonObsProb Q π e y = 1 := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← commonObsProb_def]
  exact ENNReal.mul_inv_cancel hy (commonObsProb_ne_top Q π e y)

/-- **Common belief Bayes update operator $F(\pi_{t-1}, e_t, y_t)$** (Equations (11)–(12a),
, , lines 362–370). -/
def commonBeliefUpdate (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) : PMF (M₁ × M₂) :=
  if hy : commonObsProb Q π e y ≠ 0 then
    PMF.ofFintype (fun m ↦ commonBeliefNum Q π e y m / commonObsProb Q π e y)
      (sum_commonBeliefNum_div_eq_one Q π e y hy)
  else π

/-- Definitional unfolding of `commonBeliefUpdate`. -/
lemma commonBeliefUpdate_def (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) :
    commonBeliefUpdate Q π e y =
      if hy : commonObsProb Q π e y ≠ 0 then
        PMF.ofFintype (fun m ↦ commonBeliefNum Q π e y m / commonObsProb Q π e y)
          (sum_commonBeliefNum_div_eq_one Q π e y hy)
      else π := by rfl

/-- When `commonObsProb Q π e y ≠ 0`, `commonBeliefUpdate Q π e y` evaluates via Bayes' rule. -/
theorem commonBeliefUpdate_apply_of_ne_zero (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) {y : Y} (hy : commonObsProb Q π e y ≠ 0) (m : M₁ × M₂) :
    commonBeliefUpdate Q π e y m =
      (Q (e.1 m.1, e.2 m.2) y * π m) / ∑ m' : M₁ × M₂, Q (e.1 m'.1, e.2 m'.2) y * π m' := by
  rw [commonBeliefUpdate_def, dite_eq_left hy, PMF.ofFintype_apply, commonBeliefNum_def,
    commonObsProb_def]; rfl

/-- Real-valued Bayes update formula (Equation (12a), lines 368–369). -/
theorem toReal_commonBeliefUpdate_apply (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) {y : Y} (hy : commonObsProb Q π e y ≠ 0) (m : M₁ × M₂) :
    (commonBeliefUpdate Q π e y m).toReal =
      ((Q (e.1 m.1, e.2 m.2) y).toReal * (π m).toReal) /
        ∑ m' : M₁ × M₂, (Q (e.1 m'.1, e.2 m'.2) y).toReal * (π m').toReal := by
  rw [commonBeliefUpdate_apply_of_ne_zero Q π e hy m, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_sum fun m' _ ↦
      ENNReal.mul_ne_top ((Q (e.1 m'.1, e.2 m'.2)).apply_ne_top y) (π.apply_ne_top m')]
  exact congrArg (_ / ·) (Finset.sum_congr rfl fun m' _ ↦ ENNReal.toReal_mul)

/-- **Unconditional Bayes clearing-denominator identity**: for every $y \in \mathcal{Y}$,
`commonObsProb Q π e y * commonBeliefUpdate Q π e y m = Q (e.1 m.1, e.2 m.2) y * π m`. -/
@[simp, grind =]
theorem commonObsProb_mul_commonBeliefUpdate_apply (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) (m : M₁ × M₂) :
    commonObsProb Q π e y * commonBeliefUpdate Q π e y m = Q (e.1 m.1, e.2 m.2) y * π m := by
  by_cases hy : commonObsProb Q π e y = 0
  · have hnum0 : commonBeliefNum Q π e y m = 0 := by
      rw [commonObsProb_def, Finset.sum_eq_zero_iff] at hy; exact hy m (Finset.mem_univ m)
    rw [hy, zero_mul, ← commonBeliefNum_def, hnum0]
  · rw [commonBeliefUpdate_def, dite_eq_left hy, PMF.ofFintype_apply, div_eq_mul_inv,
      mul_comm (commonObsProb Q π e y), mul_assoc,
      ENNReal.inv_mul_cancel hy (commonObsProb_ne_top Q π e y), mul_one, commonBeliefNum_def]

/-- Real-valued unconditional clearing-denominator identity for `commonBeliefUpdate`. -/
theorem toReal_commonObsProb_mul_commonBeliefUpdate_apply (Q : DiscreteMAC X₁ X₂ Y)
    (π : PMF (M₁ × M₂)) (e : PartialEncoderPair M₁ M₂ X₁ X₂) (y : Y) (m : M₁ × M₂) :
    (commonObsProb Q π e y).toReal * (commonBeliefUpdate Q π e y m).toReal =
      (Q (e.1 m.1, e.2 m.2) y).toReal * (π m).toReal := by
  rw [← ENNReal.toReal_mul, commonObsProb_mul_commonBeliefUpdate_apply, ENNReal.toReal_mul]

/-- Recursive rollout of the common belief $\pi_n$ along $y : \mathrm{Fin}\,n \to Y$
(Equation (11), ). -/
@[expose] def rolloutCommonBelief (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) :
    ∀ {n : ℕ}, FeedbackEncoder M₁ X₁ Y n → FeedbackEncoder M₂ X₂ Y n →
      (Fin n → Y) → PMF (M₁ × M₂)
  | 0, _, _, _ => π₀
  | k + 1, f₁, f₂, y =>
      let yPrev := Fin.init y
      let πPrev := rolloutCommonBelief Q π₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) yPrev
      commonBeliefUpdate Q πPrev
        (fun m₁ ↦ f₁ (Fin.last k) m₁ yPrev, fun m₂ ↦ f₂ (Fin.last k) m₂ yPrev) (y (Fin.last k))

/-- At horizon $n = 0$, `rolloutCommonBelief` equals the prior $\pi_0$. -/
@[simp, grind =]
theorem rolloutCommonBelief_zero (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (f₁ : FeedbackEncoder M₁ X₁ Y 0) (f₂ : FeedbackEncoder M₂ X₂ Y 0) (y : Fin 0 → Y) :
    rolloutCommonBelief Q π₀ f₁ f₂ y = π₀ := by rfl

/-- **One-step recursion for `rolloutCommonBelief` (Equation (11), )**. -/
theorem rolloutCommonBelief_snoc {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (f₁ : FeedbackEncoder M₁ X₁ Y (n + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (n + 1))
    (yPrev : Fin n → Y) (yLast : Y) :
    rolloutCommonBelief Q π₀ f₁ f₂ (Fin.snoc yPrev yLast) =
      commonBeliefUpdate Q
        (rolloutCommonBelief Q π₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) yPrev)
        (fun m₁ ↦ f₁ (Fin.last n) m₁ yPrev, fun m₂ ↦ f₂ (Fin.last n) m₂ yPrev) yLast := by
  dsimp [rolloutCommonBelief]
  rw [@Fin.init_snoc n (fun _ ↦ Y) yLast yPrev, @Fin.snoc_last n (fun _ ↦ Y) yLast yPrev]

/-- **Exact Bayes posterior identity for `rolloutCommonBelief`** (Section III.C, lines 360–370). -/
theorem schemeJointPMF_eq_schemeOutputPMF_mul_rolloutCommonBelief [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n)
    (m : M₁ × M₂) (y : Fin n → Y) :
    schemeJointPMF Q π₀ f₁ f₂ (m, y) =
      schemeOutputPMF Q π₀ f₁ f₂ y * rolloutCommonBelief Q π₀ f₁ f₂ y m := by
  induction n generalizing m with
  | zero =>
    rw [schemeJointPMF_apply, outputLikelihood_zero, mul_one,
      schemeOutputPMF_apply_fintype, rolloutCommonBelief_zero]
    simp_rw [outputLikelihood_zero, mul_one,
      ← tsum_fintype (L := SummationFilter.unconditional _), π₀.tsum_coe, one_mul]
  | succ k ih =>
    rw [← @Fin.snoc_init_self k (fun _ ↦ Y) y]
    set yPrev := Fin.init y; set yLast := y (Fin.last k)
    set πPrev := rolloutCommonBelief Q π₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) yPrev
    set eLast : PartialEncoderPair M₁ M₂ X₁ X₂ :=
      (fun m₁ ↦ f₁ (Fin.last k) m₁ yPrev, fun m₂ ↦ f₂ (Fin.last k) m₂ yPrev)
    have hprev : ∀ m' : M₁ × M₂,
        π₀ m' * outputLikelihood Q (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) m' yPrev =
          schemeOutputPMF Q π₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) yPrev *
            πPrev m' := fun m' ↦ by
      simpa [schemeJointPMF_apply, πPrev] using
        ih (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) m' yPrev
    have hout : schemeOutputPMF Q π₀ f₁ f₂ (Fin.snoc yPrev yLast) =
        schemeOutputPMF Q π₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) yPrev *
          commonObsProb Q πPrev eLast yLast := by
      rw [schemeOutputPMF_apply_fintype, commonObsProb_def]
      simp_rw [outputLikelihood_snoc, ← mul_assoc, hprev, mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m' _ ↦ by rw [commonBeliefNum_def, mul_comm (πPrev m')]
    rw [schemeJointPMF_apply, outputLikelihood_snoc, ← mul_assoc, hprev m,
      rolloutCommonBelief_snoc, hout]
    change schemeOutputPMF Q π₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) yPrev *
        πPrev m * Q (eLast.1 m.1, eLast.2 m.2) yLast =
      (schemeOutputPMF Q π₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) yPrev *
        commonObsProb Q πPrev eLast yLast) * commonBeliefUpdate Q πPrev eLast yLast m
    rw [mul_assoc, mul_comm (πPrev m), ← commonObsProb_mul_commonBeliefUpdate_apply, ← mul_assoc]

end CommonBeliefUpdate

/-! ### DSAHT Dynamic Program (Equations (13)–(15)) and Bellman Optimality -/

section DSAHTDynamicProgram
variable {M₁ M₂ X₁ X₂ Y : Type*}

/-- Appending a first-step partial encoding pair $e_0$ for user 1 to a horizon-$k$ belief-indexed
family of feedback encoders. -/
def consFeedbackEncoder₁ [Fintype M₁] [Fintype M₂] {k : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (e₀ : PartialEncoderPair M₁ M₂ X₁ X₂)
    (F₁ : PMF (M₁ × M₂) → FeedbackEncoder M₁ X₁ Y k) : FeedbackEncoder M₁ X₁ Y (k + 1) :=
  Fin.cases (fun m₁ _ ↦ e₀.1 m₁) (fun t m₁ yPrev ↦
    F₁ (commonBeliefUpdate Q π₀ e₀ (yPrev ⟨0, Nat.zero_lt_succ t.val⟩))
      t m₁ (fun j ↦ yPrev j.succ))

/-- Appending a first-step partial encoding pair $e_0$ for user 2 to a horizon-$k$ belief-indexed
family of feedback encoders. -/
def consFeedbackEncoder₂ [Fintype M₁] [Fintype M₂] {k : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (e₀ : PartialEncoderPair M₁ M₂ X₁ X₂)
    (F₂ : PMF (M₁ × M₂) → FeedbackEncoder M₂ X₂ Y k) : FeedbackEncoder M₂ X₂ Y (k + 1) :=
  Fin.cases (fun m₂ _ ↦ e₀.2 m₂) (fun t m₂ yPrev ↦
    F₂ (commonBeliefUpdate Q π₀ e₀ (yPrev ⟨0, Nat.zero_lt_succ t.val⟩))
      t m₂ (fun j ↦ yPrev j.succ))

/-- Decomposing a horizon-$(k+1)$ feedback encoder $f^i$ after the first observation $y_0$. -/
@[expose] def tailFeedbackEncoder {Mᵢ Xᵢ Y : Type*} {k : ℕ}
    (f : FeedbackEncoder Mᵢ Xᵢ Y (k + 1)) (y₀ : Y) : FeedbackEncoder Mᵢ Xᵢ Y k :=
  fun t m yTail ↦ f t.succ m (Fin.cons y₀ yTail)

@[simp, grind =] theorem tailFeedbackEncoder_apply {Mᵢ Xᵢ Y : Type*} {k : ℕ}
    (f : FeedbackEncoder Mᵢ Xᵢ Y (k + 1)) (y₀ : Y) (t : Fin k) (m : Mᵢ) (yTail : Fin t.val → Y) :
    tailFeedbackEncoder f y₀ t m yTail = f t.succ m (Fin.cons y₀ yTail) := by rfl

private lemma historyPrefix_succ_cons {α : Type*} {k : ℕ} (t : Fin k) (y₀ : α)
    (yTail : Fin k → α) :
    historyPrefix t.succ (Fin.cons y₀ yTail) = Fin.cons y₀ (historyPrefix t yTail) := by
  ext j; refine Fin.cases rfl (fun _ ↦ rfl) j

private lemma outputLikelihood_cons {k : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (f₁ : FeedbackEncoder M₁ X₁ Y (k + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (k + 1))
    (m : M₁ × M₂) (y₀ : Y) (yTail : Fin k → Y) :
    outputLikelihood Q f₁ f₂ m (Fin.cons y₀ yTail) =
      Q (f₁ 0 m.1 Fin.elim0, f₂ 0 m.2 Fin.elim0) y₀ *
        outputLikelihood Q (tailFeedbackEncoder f₁ y₀) (tailFeedbackEncoder f₂ y₀) m yTail := by
  rw [outputLikelihood_def, Fin.prod_univ_succ]; congr 1
  · rw [show historyPrefix (0 : Fin (k + 1)) (Fin.cons y₀ yTail) = Fin.elim0 by
      funext j; exact Fin.elim0 j, Fin.cons_zero]
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [tailFeedbackEncoder, historyPrefix_succ_cons, Fin.cons_succ]

private lemma tailFeedbackEncoder_consFeedbackEncoder₁ [Fintype M₁] [Fintype M₂] {k : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (e₀ : PartialEncoderPair M₁ M₂ X₁ X₂)
    (F₁ : PMF (M₁ × M₂) → FeedbackEncoder M₁ X₁ Y k) (y₀ : Y) :
    tailFeedbackEncoder (consFeedbackEncoder₁ Q π₀ e₀ F₁) y₀ =
      F₁ (commonBeliefUpdate Q π₀ e₀ y₀) := rfl

private lemma tailFeedbackEncoder_consFeedbackEncoder₂ [Fintype M₁] [Fintype M₂] {k : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (e₀ : PartialEncoderPair M₁ M₂ X₁ X₂)
    (F₂ : PMF (M₁ × M₂) → FeedbackEncoder M₂ X₂ Y k) (y₀ : Y) :
    tailFeedbackEncoder (consFeedbackEncoder₂ Q π₀ e₀ F₂) y₀ =
      F₂ (commonBeliefUpdate Q π₀ e₀ y₀) := rfl

private lemma sum_toReal_pmf_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a,
    ← tsum_fintype (L := SummationFilter.unconditional _), p.tsum_coe, ENNReal.toReal_one]

private lemma sup'_mul_of_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) : s.sup' hs (fun i ↦ c * f i) = c * s.sup' hs f := by
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image f hs
  have h1 : s.sup' hs f = f i₀ := le_antisymm (Finset.sup'_le _ _ hmax) (Finset.le_sup' f hi₀)
  have h2 : s.sup' hs (fun i ↦ c * f i) = c * f i₀ :=
    le_antisymm (Finset.sup'_le _ _ fun i hi ↦ mul_le_mul_of_nonneg_left (hmax i hi) hc)
      (Finset.le_sup' (fun i ↦ c * f i) hi₀)
  rw [h1, h2]

variable [Fintype M₁] [Fintype M₂] [Fintype Y]

/-- One-step DSAHT action-value function (Equation (15), lines 377–378). -/
def dsahtQValue (Q : DiscreteMAC X₁ X₂ Y) (Vnext : PMF (M₁ × M₂) → ℝ)
    (π : PMF (M₁ × M₂)) (e : PartialEncoderPair M₁ M₂ X₁ X₂) : ℝ :=
  ∑ y : Y, ∑ m : M₁ × M₂,
    (Q (e.1 m.1, e.2 m.2) y).toReal * (π m).toReal * Vnext (commonBeliefUpdate Q π e y)

/-- Definitional unfolding of `dsahtQValue`. -/
lemma dsahtQValue_def (Q : DiscreteMAC X₁ X₂ Y) (Vnext : PMF (M₁ × M₂) → ℝ)
    (π : PMF (M₁ × M₂)) (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    dsahtQValue Q Vnext π e = ∑ y : Y, ∑ m : M₁ × M₂,
      (Q (e.1 m.1, e.2 m.2) y).toReal * (π m).toReal *
        Vnext (commonBeliefUpdate Q π e y) := by rfl

/-- **Equivalence of Equations (14) and (15)** (lines 376–378). -/
theorem dsahtQValue_eq_expectation (Q : DiscreteMAC X₁ X₂ Y) (Vnext : PMF (M₁ × M₂) → ℝ)
    (π : PMF (M₁ × M₂)) (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    dsahtQValue Q Vnext π e =
      ∑ y : Y, (commonObsPMF Q π e y).toReal * Vnext (commonBeliefUpdate Q π e y) := by
  rw [dsahtQValue_def]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_mul, commonObsPMF_apply, commonObsProb_def,
    ENNReal.toReal_sum fun m _ ↦ commonBeliefNum_ne_top Q π e y m]
  exact congrArg (· * _)
    (Finset.sum_congr rfl fun m _ ↦ by rw [commonBeliefNum_def, ENNReal.toReal_mul])

variable [Nonempty M₁] [Nonempty M₂]

/-- Terminal error cost $v(\pi_T) = 1 - \max_{m^1, m^2} \pi_T(m^1, m^2)$ (Equation (13)). -/
def dsahtTerminalCost (π : PMF (M₁ × M₂)) : ℝ :=
  1 - Finset.univ.sup' Finset.univ_nonempty (fun m : M₁ × M₂ ↦ (π m).toReal)

/-- Definitional unfolding of `dsahtTerminalCost`. -/
lemma dsahtTerminalCost_def (π : PMF (M₁ × M₂)) :
    dsahtTerminalCost π =
      1 - Finset.univ.sup' Finset.univ_nonempty (fun m : M₁ × M₂ ↦ (π m).toReal) := by rfl

/-- Nonnegativity of `dsahtTerminalCost π`. -/
theorem dsahtTerminalCost_nonneg (π : PMF (M₁ × M₂)) : 0 ≤ dsahtTerminalCost π := by
  rw [dsahtTerminalCost_def, sub_nonneg]
  exact Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦
    ENNReal.toReal_mono ENNReal.one_ne_top (π.coe_le_one m)

/-- **Expected terminal belief cost equals the ML decoding error probability** (Equation (13)). -/
theorem sum_schemeOutputPMF_mul_dsahtTerminalCost_eq_schemeErrorProb {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (f₁ : FeedbackEncoder M₁ X₁ Y n) (f₂ : FeedbackEncoder M₂ X₂ Y n) :
    (∑ y : Fin n → Y,
      (schemeOutputPMF Q π₀ f₁ f₂ y).toReal *
        dsahtTerminalCost (rolloutCommonBelief Q π₀ f₁ f₂ y)) =
      schemeErrorProb Q π₀ (mlTransmissionScheme Q π₀ f₁ f₂) := by
  rw [schemeErrorProb_mlDecoder_eq]
  have hterm : ∀ y : Fin n → Y,
      (schemeOutputPMF Q π₀ f₁ f₂ y).toReal *
        dsahtTerminalCost (rolloutCommonBelief Q π₀ f₁ f₂ y) =
      (schemeOutputPMF Q π₀ f₁ f₂ y).toReal -
        Finset.univ.sup' Finset.univ_nonempty
          (fun m : M₁ × M₂ ↦ (schemeJointPMF Q π₀ f₁ f₂ (m, y)).toReal) := fun y ↦ by
    rw [dsahtTerminalCost_def, mul_sub, mul_one]; congr 1
    simp_rw [schemeJointPMF_eq_schemeOutputPMF_mul_rolloutCommonBelief, ENNReal.toReal_mul]
    exact (sup'_mul_of_nonneg Finset.univ_nonempty _ ENNReal.toReal_nonneg).symm
  simp_rw [hterm, Finset.sum_sub_distrib, sum_toReal_pmf_eq_one (schemeOutputPMF Q π₀ f₁ f₂)]

/-- One-step Bellman decomposition of the ML decoding error probability. -/
theorem schemeErrorProb_mlTransmissionScheme_succ {k : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (π₀ : PMF (M₁ × M₂))
    (f₁ : FeedbackEncoder M₁ X₁ Y (k + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (k + 1)) :
    let e₀ : PartialEncoderPair M₁ M₂ X₁ X₂ :=
      (fun m₁ ↦ f₁ 0 m₁ Fin.elim0, fun m₂ ↦ f₂ 0 m₂ Fin.elim0)
    schemeErrorProb Q π₀ (mlTransmissionScheme Q π₀ f₁ f₂) =
      ∑ y₀ : Y, (commonObsPMF Q π₀ e₀ y₀).toReal *
        schemeErrorProb Q (commonBeliefUpdate Q π₀ e₀ y₀)
          (mlTransmissionScheme Q (commonBeliefUpdate Q π₀ e₀ y₀)
            (tailFeedbackEncoder f₁ y₀) (tailFeedbackEncoder f₂ y₀)) := by
  intro e₀; rw [schemeErrorProb_mlDecoder_eq]
  simp_rw [schemeErrorProb_mlDecoder_eq, mul_sub, mul_one, Finset.sum_sub_distrib,
    sum_toReal_pmf_eq_one (commonObsPMF Q π₀ e₀)]; congr 1
  have hcons :
      (∑ y : Fin (k + 1) → Y,
        Finset.univ.sup' Finset.univ_nonempty
          (fun m : M₁ × M₂ ↦ (schemeJointPMF Q π₀ f₁ f₂ (m, y)).toReal)) =
      ∑ p : Y × (Fin k → Y),
        Finset.univ.sup' Finset.univ_nonempty
          (fun m : M₁ × M₂ ↦ (schemeJointPMF Q π₀ f₁ f₂ (m, Fin.cons p.1 p.2)).toReal) :=
    Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Y)).symm _ _ fun y ↦ by simp
  rw [hcons, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun yTail _ ↦ ?_
  set π₁ := commonBeliefUpdate Q π₀ e₀ y₀
  have hpoint : ∀ m : M₁ × M₂,
      (schemeJointPMF Q π₀ f₁ f₂ (m, Fin.cons y₀ yTail)).toReal =
        (commonObsPMF Q π₀ e₀ y₀).toReal *
          (schemeJointPMF Q π₁ (tailFeedbackEncoder f₁ y₀)
            (tailFeedbackEncoder f₂ y₀) (m, yTail)).toReal := fun m ↦ by
    rw [schemeJointPMF_apply, schemeJointPMF_apply, outputLikelihood_cons, ← mul_assoc,
      mul_comm (π₀ m), ← commonObsProb_mul_commonBeliefUpdate_apply Q π₀ e₀ y₀ m,
      mul_assoc, ENNReal.toReal_mul]; rfl
  change Finset.univ.sup' Finset.univ_nonempty
      (fun m : M₁ × M₂ ↦ (schemeJointPMF Q π₀ f₁ f₂ (m, Fin.cons y₀ yTail)).toReal) = _
  simp_rw [hpoint]; exact sup'_mul_of_nonneg Finset.univ_nonempty _ ENNReal.toReal_nonneg

variable [DecidableEq M₁] [DecidableEq M₂]

/-- **DSAHT Dynamic Programming Value Function** $V_{T+1-k}(\pi)$ (Equations (13)–(15)). -/
def dsahtBellmanValue [Fintype X₁] [Fintype X₂] [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) : ℕ → PMF (M₁ × M₂) → ℝ
  | 0, π => dsahtTerminalCost π
  | k + 1, π =>
      Finset.univ.inf' Finset.univ_nonempty
        (fun e : PartialEncoderPair M₁ M₂ X₁ X₂ ↦ dsahtQValue Q (dsahtBellmanValue Q k) π e)

/-- Terminal base case of `dsahtBellmanValue` ($k = 0$ steps remaining, Equation (13)). -/
@[simp, grind =]
theorem dsahtBellmanValue_zero [Fintype X₁] [Fintype X₂] [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂)) :
    dsahtBellmanValue Q 0 π = dsahtTerminalCost π := by rfl

/-- Backward Bellman step of `dsahtBellmanValue` ($k + 1$ steps remaining, Equations (14)–(15)). -/
@[simp, grind =]
theorem dsahtBellmanValue_succ [Fintype X₁] [Fintype X₂] [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (k : ℕ) (π : PMF (M₁ × M₂)) :
    dsahtBellmanValue Q (k + 1) π = Finset.univ.inf' Finset.univ_nonempty
      (fun e : PartialEncoderPair M₁ M₂ X₁ X₂ ↦
        dsahtQValue Q (dsahtBellmanValue Q k) π e) := by rfl

/-- Pointwise Bellman inequality for `dsahtBellmanValue`. -/
theorem dsahtBellmanValue_succ_le [Fintype X₁] [Fintype X₂] [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (k : ℕ) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    dsahtBellmanValue Q (k + 1) π ≤ dsahtQValue Q (dsahtBellmanValue Q k) π e :=
  Finset.inf'_le _ (Finset.mem_univ e)

/-- Optimal Markovian partial encoding selector $\theta^*_{k+1}[\pi]$. -/
def dsahtOptimalAction [Fintype X₁] [Fintype X₂] [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (k : ℕ) (π : PMF (M₁ × M₂)) : PartialEncoderPair M₁ M₂ X₁ X₂ :=
  (Finset.univ.exists_min_image
    (fun e : PartialEncoderPair M₁ M₂ X₁ X₂ ↦ dsahtQValue Q (dsahtBellmanValue Q k) π e)
    Finset.univ_nonempty).choose

/-- `dsahtOptimalAction Q k π` attains `dsahtBellmanValue Q (k + 1) π`. -/
@[simp]
theorem dsahtQValue_dsahtOptimalAction [Fintype X₁] [Fintype X₂] [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (k : ℕ) (π : PMF (M₁ × M₂)) :
    dsahtQValue Q (dsahtBellmanValue Q k) π (dsahtOptimalAction Q k π) =
      dsahtBellmanValue Q (k + 1) π := by
  have hspec := (Finset.univ.exists_min_image
    (fun e : PartialEncoderPair M₁ M₂ X₁ X₂ ↦ dsahtQValue Q (dsahtBellmanValue Q k) π e)
    Finset.univ_nonempty).choose_spec
  exact le_antisymm
    (Finset.le_inf' Finset.univ_nonempty _ fun e he ↦ hspec.2 e he)
    (dsahtBellmanValue_succ_le Q k π (dsahtOptimalAction Q k π))

/-- **DSAHT Bellman Lower Bound Theorem** (Equations (13)–(15)). -/
theorem dsahtBellmanValue_le_schemeErrorProb [Fintype X₁] [Fintype X₂]
    [Nonempty X₁] [Nonempty X₂] (Q : DiscreteMAC X₁ X₂ Y) :
    ∀ (n : ℕ) (π₀ : PMF (M₁ × M₂)) (s : TransmissionScheme M₁ M₂ X₁ X₂ Y n),
      dsahtBellmanValue Q n π₀ ≤ schemeErrorProb Q π₀ s
  | 0, π₀, s => by
      refine (le_of_eq ?_).trans (schemeErrorProb_mlDecoder_le Q π₀ s)
      rw [dsahtBellmanValue_zero,
        ← sum_schemeOutputPMF_mul_dsahtTerminalCost_eq_schemeErrorProb Q π₀ s.encoder₁ s.encoder₂,
        Fintype.sum_unique, rolloutCommonBelief_zero]
      have h1 : (schemeOutputPMF Q π₀ s.encoder₁ s.encoder₂ default).toReal = 1 := by
        simpa [Fintype.sum_unique] using
          sum_toReal_pmf_eq_one (schemeOutputPMF Q π₀ s.encoder₁ s.encoder₂)
      rw [h1, one_mul]
  | k + 1, π₀, s => by
      refine (le_trans ?_ (schemeErrorProb_mlDecoder_le Q π₀ s))
      rw [schemeErrorProb_mlTransmissionScheme_succ]
      set e₀ : PartialEncoderPair M₁ M₂ X₁ X₂ :=
        (fun m₁ ↦ s.encoder₁ 0 m₁ Fin.elim0, fun m₂ ↦ s.encoder₂ 0 m₂ Fin.elim0)
      refine (dsahtBellmanValue_succ_le Q k π₀ e₀).trans ?_
      rw [dsahtQValue_eq_expectation]
      refine Finset.sum_le_sum fun y₀ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact dsahtBellmanValue_le_schemeErrorProb Q k (commonBeliefUpdate Q π₀ e₀ y₀)
        (mlTransmissionScheme Q (commonBeliefUpdate Q π₀ e₀ y₀)
          (tailFeedbackEncoder s.encoder₁ y₀) (tailFeedbackEncoder s.encoder₂ y₀))

/-- Horizon-$n$ optimal Markovian feedback encoder pair constructed recursively from the DSAHT
dynamic program `dsahtOptimalAction` (Equations (13)–(15)). -/
def dsahtOptimalEncoders [Fintype X₁] [Fintype X₂] [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) :
    ∀ (n : ℕ), PMF (M₁ × M₂) → FeedbackEncoder M₁ X₁ Y n × FeedbackEncoder M₂ X₂ Y n
  | 0, _ => (fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t)
  | k + 1, π₀ =>
      let e₀ := dsahtOptimalAction Q k π₀
      (consFeedbackEncoder₁ Q π₀ e₀ (fun π ↦ (dsahtOptimalEncoders Q k π).1),
       consFeedbackEncoder₂ Q π₀ e₀ (fun π ↦ (dsahtOptimalEncoders Q k π).2))

/-- Optimal DSAHT transmission scheme pairing `dsahtOptimalEncoders Q n π₀` with `mlDecoder`. -/
def dsahtOptimalScheme [Fintype X₁] [Fintype X₂] [Nonempty X₁] [Nonempty X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ) (π₀ : PMF (M₁ × M₂)) :
    TransmissionScheme M₁ M₂ X₁ X₂ Y n :=
  mlTransmissionScheme Q π₀ (dsahtOptimalEncoders Q n π₀).1 (dsahtOptimalEncoders Q n π₀).2

/-- The Markovian belief-based scheme `dsahtOptimalScheme Q n π₀` achieves `dsahtBellmanValue`. -/
theorem schemeErrorProb_dsahtOptimalScheme [Fintype X₁] [Fintype X₂]
    [Nonempty X₁] [Nonempty X₂] (Q : DiscreteMAC X₁ X₂ Y) :
    ∀ (n : ℕ) (π₀ : PMF (M₁ × M₂)),
      schemeErrorProb Q π₀ (dsahtOptimalScheme Q n π₀) = dsahtBellmanValue Q n π₀
  | 0, π₀ => by
      unfold dsahtOptimalScheme
      rw [dsahtBellmanValue_zero,
        ← sum_schemeOutputPMF_mul_dsahtTerminalCost_eq_schemeErrorProb,
        Fintype.sum_unique, rolloutCommonBelief_zero]
      have h1 : (schemeOutputPMF Q π₀ (dsahtOptimalEncoders Q 0 π₀).1
          (dsahtOptimalEncoders Q 0 π₀).2 default).toReal = 1 := by
        simpa [Fintype.sum_unique] using sum_toReal_pmf_eq_one
          (schemeOutputPMF Q π₀ (dsahtOptimalEncoders Q 0 π₀).1 (dsahtOptimalEncoders Q 0 π₀).2)
      rw [h1, one_mul]
  | k + 1, π₀ => by
      unfold dsahtOptimalScheme; rw [schemeErrorProb_mlTransmissionScheme_succ]
      set e₀ := dsahtOptimalAction Q k π₀
      have he₀ : (fun m₁ ↦ (dsahtOptimalEncoders Q (k + 1) π₀).1 0 m₁ Fin.elim0,
          fun m₂ ↦ (dsahtOptimalEncoders Q (k + 1) π₀).2 0 m₂ Fin.elim0) = e₀ := rfl
      rw [he₀, ← dsahtQValue_dsahtOptimalAction Q k π₀, dsahtQValue_eq_expectation]
      refine Finset.sum_congr rfl fun y₀ _ ↦ ?_; congr 1; dsimp [dsahtOptimalEncoders]
      rw [tailFeedbackEncoder_consFeedbackEncoder₁, tailFeedbackEncoder_consFeedbackEncoder₂]
      exact schemeErrorProb_dsahtOptimalScheme Q k (commonBeliefUpdate Q π₀ e₀ y₀)

/-- **DSAHT Dynamic Programming Optimality Theorem** (Section III.C, Equations (13)–(15)). -/
theorem dsahtBellmanValue_eq_dsahtMinErrorProb [Fintype X₁] [Fintype X₂]
    [Nonempty X₁] [Nonempty X₂] (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ) (π₀ : PMF (M₁ × M₂)) :
    dsahtBellmanValue Q n π₀ = dsahtMinErrorProb Q π₀ n :=
  le_antisymm
    (le_csInf ⟨_, ⟨dsahtOptimalScheme Q n π₀, rfl⟩⟩ fun _ ⟨s, hs⟩ ↦
      hs ▸ dsahtBellmanValue_le_schemeErrorProb Q n π₀ s)
    ((dsahtMinErrorProb_le Q π₀ (dsahtOptimalScheme Q n π₀)).trans_eq
      (schemeErrorProb_dsahtOptimalScheme Q n π₀))

end DSAHTDynamicProgram

/-! ### Private beliefs $\hat{\pi}^i_t$, update $\hat{F}^i$, and multi-step fiber conditioning -/

section PrivateBeliefUpdate
variable {Mᵢ Xᵢ : Type*}

/-- Unnormalized numerator $\mathbf{1}_{e^i_t(m^i) = x^i_t}\, \hat{\pi}^i_{t-1}(m^i)$
(Equation (18), line 399). -/
def privateBeliefNum (πhat : PMF Mᵢ) (eᵢ : Mᵢ → Xᵢ) (xᵢ : Xᵢ) (mᵢ : Mᵢ) : ℝ≥0∞ := by
  classical exact if eᵢ mᵢ = xᵢ then πhat mᵢ else 0

/-- Definitional unfolding of `privateBeliefNum` under `[DecidableEq Xᵢ]`. -/
lemma privateBeliefNum_def [DecidableEq Xᵢ] (πhat : PMF Mᵢ) (eᵢ : Mᵢ → Xᵢ) (xᵢ : Xᵢ) (mᵢ : Mᵢ) :
    privateBeliefNum πhat eᵢ xᵢ mᵢ = if eᵢ mᵢ = xᵢ then πhat mᵢ else 0 := by
  rw [privateBeliefNum]; congr!

/-- Finiteness of `privateBeliefNum πhat eᵢ xᵢ mᵢ`. -/
theorem privateBeliefNum_ne_top (πhat : PMF Mᵢ) (eᵢ : Mᵢ → Xᵢ) (xᵢ : Xᵢ) (mᵢ : Mᵢ) :
    privateBeliefNum πhat eᵢ xᵢ mᵢ ≠ ∞ := by
  classical
  rw [privateBeliefNum_def]
  split_ifs <;> [exact πhat.apply_ne_top mᵢ; exact ENNReal.zero_ne_top]
variable [Fintype Mᵢ]

/-- Denominator of the private belief update $\hat{F}^i$ (Equation (18)). -/
def privateFiberProb (πhat : PMF Mᵢ) (eᵢ : Mᵢ → Xᵢ) (xᵢ : Xᵢ) : ℝ≥0∞ :=
  ∑ mᵢ : Mᵢ, privateBeliefNum πhat eᵢ xᵢ mᵢ

/-- Definitional unfolding of `privateFiberProb`. -/
lemma privateFiberProb_def (πhat : PMF Mᵢ) (eᵢ : Mᵢ → Xᵢ) (xᵢ : Xᵢ) :
    privateFiberProb πhat eᵢ xᵢ = ∑ mᵢ : Mᵢ, privateBeliefNum πhat eᵢ xᵢ mᵢ := by rfl

/-- Finiteness of `privateFiberProb πhat eᵢ xᵢ`. -/
theorem privateFiberProb_ne_top (πhat : PMF Mᵢ) (eᵢ : Mᵢ → Xᵢ) (xᵢ : Xᵢ) :
    privateFiberProb πhat eᵢ xᵢ ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun mᵢ _ ↦ privateBeliefNum_ne_top πhat eᵢ xᵢ mᵢ

/-- Normalized private belief weights sum to $1$ whenever `privateFiberProb πhat eᵢ xᵢ ≠ 0`. -/
lemma sum_privateBeliefNum_div_eq_one (πhat : PMF Mᵢ) (eᵢ : Mᵢ → Xᵢ) (xᵢ : Xᵢ)
    (hx : privateFiberProb πhat eᵢ xᵢ ≠ 0) :
    ∑ mᵢ : Mᵢ, privateBeliefNum πhat eᵢ xᵢ mᵢ / privateFiberProb πhat eᵢ xᵢ = 1 := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← privateFiberProb_def]
  exact ENNReal.mul_inv_cancel hx (privateFiberProb_ne_top πhat eᵢ xᵢ)

/-- **Private belief update operator $\hat{F}^i(\hat{\pi}^i_{t-1}, e^i_t, x^i_t)$** (Eq. (18)). -/
def privateBeliefUpdate (πhat : PMF Mᵢ) (eᵢ : Mᵢ → Xᵢ) (xᵢ : Xᵢ) : PMF Mᵢ :=
  if hx : privateFiberProb πhat eᵢ xᵢ ≠ 0 then
    PMF.ofFintype (fun mᵢ ↦ privateBeliefNum πhat eᵢ xᵢ mᵢ / privateFiberProb πhat eᵢ xᵢ)
      (sum_privateBeliefNum_div_eq_one πhat eᵢ xᵢ hx)
  else πhat

/-- Definitional unfolding of `privateBeliefUpdate`. -/
lemma privateBeliefUpdate_def (πhat : PMF Mᵢ) (eᵢ : Mᵢ → Xᵢ) (xᵢ : Xᵢ) :
    privateBeliefUpdate πhat eᵢ xᵢ =
      if hx : privateFiberProb πhat eᵢ xᵢ ≠ 0 then
        PMF.ofFintype (fun mᵢ ↦ privateBeliefNum πhat eᵢ xᵢ mᵢ / privateFiberProb πhat eᵢ xᵢ)
          (sum_privateBeliefNum_div_eq_one πhat eᵢ xᵢ hx)
      else πhat := by rfl

/-- Real-valued formula for `privateBeliefUpdate` (Equation (18), line 399). -/
theorem toReal_privateBeliefUpdate_apply [DecidableEq Xᵢ] (πhat : PMF Mᵢ) (eᵢ : Mᵢ → Xᵢ)
    {xᵢ : Xᵢ} (hx : privateFiberProb πhat eᵢ xᵢ ≠ 0) (mᵢ : Mᵢ) :
    (privateBeliefUpdate πhat eᵢ xᵢ mᵢ).toReal =
      (if eᵢ mᵢ = xᵢ then (πhat mᵢ).toReal else 0) /
        ∑ m' : Mᵢ, if eᵢ m' = xᵢ then (πhat m').toReal else 0 := by
  rw [privateBeliefUpdate_def, dite_eq_left hx, PMF.ofFintype_apply, ENNReal.toReal_div,
    privateBeliefNum_def, privateFiberProb_def,
    ENNReal.toReal_sum fun m' _ ↦ privateBeliefNum_ne_top πhat eᵢ xᵢ m']
  congr 1; · split_ifs <;> simp
  · exact Finset.sum_congr rfl fun m' _ ↦ by rw [privateBeliefNum_def]; split_ifs <;> simp

/-- **Unconditional clearing-denominator identity for `privateBeliefUpdate`**. -/
@[simp, grind =]
theorem privateFiberProb_mul_privateBeliefUpdate_apply (πhat : PMF Mᵢ) (eᵢ : Mᵢ → Xᵢ)
    (xᵢ : Xᵢ) (mᵢ : Mᵢ) :
    privateFiberProb πhat eᵢ xᵢ * privateBeliefUpdate πhat eᵢ xᵢ mᵢ =
      privateBeliefNum πhat eᵢ xᵢ mᵢ := by
  by_cases hx : privateFiberProb πhat eᵢ xᵢ = 0
  · have hnum0 : privateBeliefNum πhat eᵢ xᵢ mᵢ = 0 := by
      rw [privateFiberProb_def, Finset.sum_eq_zero_iff] at hx; exact hx mᵢ (Finset.mem_univ mᵢ)
    rw [hx, zero_mul, hnum0]
  · rw [privateBeliefUpdate_def, dite_eq_left hx, PMF.ofFintype_apply, div_eq_mul_inv,
      mul_comm (privateFiberProb πhat eᵢ xᵢ), mul_assoc,
      ENNReal.inv_mul_cancel hx (privateFiberProb_ne_top πhat eᵢ xᵢ), mul_one]

/-- Iterated private belief $\hat{\pi}^i_t$ after $t$ applications of $\hat{F}^i$ (Eq. (19)). -/
@[expose] def iteratedPrivateBelief (πhat₀ : PMF Mᵢ) :
    ∀ {t : ℕ}, (Fin t → (Mᵢ → Xᵢ)) → (Fin t → Xᵢ) → PMF Mᵢ
  | 0, _, _ => πhat₀
  | k + 1, eSeq, xSeq =>
      privateBeliefUpdate (iteratedPrivateBelief πhat₀ (Fin.init eSeq) (Fin.init xSeq))
        (eSeq (Fin.last k)) (xSeq (Fin.last k))

/-- At $t = 0$, `iteratedPrivateBelief` equals the prior $\hat{\pi}^i_0$. -/
@[simp, grind =]
theorem iteratedPrivateBelief_zero (πhat₀ : PMF Mᵢ)
    (eSeq : Fin 0 → (Mᵢ → Xᵢ)) (xSeq : Fin 0 → Xᵢ) :
    iteratedPrivateBelief πhat₀ eSeq xSeq = πhat₀ := by rfl

/-- One-step recursion for `iteratedPrivateBelief` on `Fin.snoc`. -/
@[simp, grind =]
theorem iteratedPrivateBelief_snoc {t : ℕ} (πhat₀ : PMF Mᵢ)
    (ePrev : Fin t → (Mᵢ → Xᵢ)) (xPrev : Fin t → Xᵢ) (eLast : Mᵢ → Xᵢ) (xLast : Xᵢ) :
    iteratedPrivateBelief πhat₀ (Fin.snoc ePrev eLast) (Fin.snoc xPrev xLast) =
      privateBeliefUpdate (iteratedPrivateBelief πhat₀ ePrev xPrev) eLast xLast := by
  dsimp [iteratedPrivateBelief]
  rw [@Fin.init_snoc t (fun _ ↦ Mᵢ → Xᵢ) eLast ePrev, @Fin.init_snoc t (fun _ ↦ Xᵢ) xLast xPrev,
    @Fin.snoc_last t (fun _ ↦ Mᵢ → Xᵢ) eLast ePrev, @Fin.snoc_last t (fun _ ↦ Xᵢ) xLast xPrev]

/-- Cumulative fiber mass along a $t$-step private encoding history. -/
@[expose] def iteratedPrivateFiberProb (πhat₀ : PMF Mᵢ) :
    ∀ {t : ℕ}, (Fin t → (Mᵢ → Xᵢ)) → (Fin t → Xᵢ) → ℝ≥0∞
  | 0, _, _ => 1
  | k + 1, eSeq, xSeq =>
      iteratedPrivateFiberProb πhat₀ (Fin.init eSeq) (Fin.init xSeq) *
        privateFiberProb (iteratedPrivateBelief πhat₀ (Fin.init eSeq) (Fin.init xSeq))
          (eSeq (Fin.last k)) (xSeq (Fin.last k))

/-- Multi-step fiber indicator mass $\mathbf{1}_{\forall \tau < t,\; e^i_\tau(m^i) = x^i_\tau}\,
\hat{\pi}^i_0(m^i)$. -/
def iteratedPrivateBeliefNum {t : ℕ} (πhat₀ : PMF Mᵢ)
    (eSeq : Fin t → (Mᵢ → Xᵢ)) (xSeq : Fin t → Xᵢ) (mᵢ : Mᵢ) : ℝ≥0∞ := by
  classical exact if ∀ τ : Fin t, eSeq τ mᵢ = xSeq τ then πhat₀ mᵢ else 0

omit [Fintype Mᵢ] in theorem iteratedPrivateBeliefNum_apply_of_eq {t : ℕ} (πhat₀ : PMF Mᵢ)
    (eSeq : Fin t → Mᵢ → Xᵢ) (xSeq : Fin t → Xᵢ) {mᵢ : Mᵢ} (h : ∀ τ : Fin t, eSeq τ mᵢ = xSeq τ) :
    iteratedPrivateBeliefNum πhat₀ eSeq xSeq mᵢ = πhat₀ mᵢ := by
  classical rw [iteratedPrivateBeliefNum, ite_eq_left h]
omit [Fintype Mᵢ] in theorem iteratedPrivateBeliefNum_apply_of_ne {t : ℕ} (πhat₀ : PMF Mᵢ)
    (eSeq : Fin t → Mᵢ → Xᵢ) (xSeq : Fin t → Xᵢ) {mᵢ : Mᵢ} (h : ¬∀ τ : Fin t, eSeq τ mᵢ = xSeq τ) :
    iteratedPrivateBeliefNum πhat₀ eSeq xSeq mᵢ = 0 := by
  classical rw [iteratedPrivateBeliefNum, ite_eq_right h]

/-- **Multi-step private belief fiber conditioning theorem (Eq. (19), )**. -/
theorem iteratedPrivateFiberProb_mul_iteratedPrivateBelief_apply (πhat₀ : PMF Mᵢ) :
    ∀ {t : ℕ} (eSeq : Fin t → (Mᵢ → Xᵢ)) (xSeq : Fin t → Xᵢ) (mᵢ : Mᵢ),
      iteratedPrivateFiberProb πhat₀ eSeq xSeq * iteratedPrivateBelief πhat₀ eSeq xSeq mᵢ =
      iteratedPrivateBeliefNum πhat₀ eSeq xSeq mᵢ
  | 0, eSeq, xSeq, mᵢ => by
      classical simp [iteratedPrivateFiberProb, iteratedPrivateBelief, iteratedPrivateBeliefNum]
  | k + 1, eSeq, xSeq, mᵢ => by
      classical
      dsimp [iteratedPrivateFiberProb, iteratedPrivateBelief]
      rw [mul_assoc, privateFiberProb_mul_privateBeliefUpdate_apply, privateBeliefNum_def]
      have hih := iteratedPrivateFiberProb_mul_iteratedPrivateBelief_apply πhat₀
        (Fin.init eSeq) (Fin.init xSeq) mᵢ
      by_cases hlast : eSeq (Fin.last k) mᵢ = xSeq (Fin.last k)
      · rw [ite_eq_left hlast, hih]; dsimp [iteratedPrivateBeliefNum]
        have heq : (∀ τ : Fin k, Fin.init eSeq τ mᵢ = Fin.init xSeq τ) ↔
            (∀ τ : Fin (k + 1), eSeq τ mᵢ = xSeq τ) :=
          ⟨fun h τ ↦ Fin.lastCases hlast (fun j ↦ h j) τ, fun h j ↦ h j.castSucc⟩
        by_cases hprev : ∀ τ : Fin k, Fin.init eSeq τ mᵢ = Fin.init xSeq τ
        · rw [ite_eq_left hprev, ite_eq_left (heq.mp hprev)]
        · rw [ite_eq_right hprev, ite_eq_right (fun hall ↦ hprev (heq.mpr hall))]
      · rw [ite_eq_right hlast, mul_zero]; dsimp [iteratedPrivateBeliefNum]
        rw [ite_eq_right (fun hall ↦ hlast (hall (Fin.last k)))]

/-- Summing `iteratedPrivateBeliefNum` over `mᵢ : Mᵢ` equals `iteratedPrivateFiberProb`. -/
theorem sum_iteratedPrivateBeliefNum_eq_iteratedPrivateFiberProb {t : ℕ} (πhat₀ : PMF Mᵢ)
    (eSeq : Fin t → (Mᵢ → Xᵢ)) (xSeq : Fin t → Xᵢ) :
    ∑ mᵢ : Mᵢ, iteratedPrivateBeliefNum πhat₀ eSeq xSeq mᵢ =
      iteratedPrivateFiberProb πhat₀ eSeq xSeq := by
  simp_rw [← iteratedPrivateFiberProb_mul_iteratedPrivateBelief_apply]
  rw [← Finset.mul_sum, ← tsum_fintype (L := SummationFilter.unconditional _),
    (iteratedPrivateBelief πhat₀ eSeq xSeq).tsum_coe, mul_one]

/-- **Explicit closed-form formula for $\hat{\pi}^i_t$ on true message realizations (Eq. (19))**. -/
theorem iteratedPrivateBelief_apply_of_true_message {t : ℕ} (πhat₀ : PMF Mᵢ)
    (eSeq : Fin t → (Mᵢ → Xᵢ)) {mTrue : Mᵢ} (hmTrue : πhat₀ mTrue ≠ 0) (mᵢ : Mᵢ) :
    iteratedPrivateBelief πhat₀ eSeq (fun τ ↦ eSeq τ mTrue) mᵢ =
      iteratedPrivateBeliefNum πhat₀ eSeq (fun τ ↦ eSeq τ mTrue) mᵢ /
        ∑ m' : Mᵢ, iteratedPrivateBeliefNum πhat₀ eSeq (fun τ ↦ eSeq τ mTrue) m' := by
  classical
  set xSeq : Fin t → Xᵢ := fun τ ↦ eSeq τ mTrue
  have hnum_true : iteratedPrivateBeliefNum πhat₀ eSeq xSeq mTrue = πhat₀ mTrue := by
    dsimp [iteratedPrivateBeliefNum, xSeq]; exact ite_eq_left (fun _ ↦ rfl)
  have hfib_ne_zero : iteratedPrivateFiberProb πhat₀ eSeq xSeq ≠ 0 := by
    rw [← sum_iteratedPrivateBeliefNum_eq_iteratedPrivateFiberProb]; intro h0
    rw [Finset.sum_eq_zero_iff] at h0; exact hmTrue (hnum_true ▸ h0 mTrue (Finset.mem_univ mTrue))
  have hfib_ne_top : iteratedPrivateFiberProb πhat₀ eSeq xSeq ≠ ∞ := by
    rw [← sum_iteratedPrivateBeliefNum_eq_iteratedPrivateFiberProb]
    refine ENNReal.sum_ne_top.mpr fun m' _ ↦ ?_
    dsimp [iteratedPrivateBeliefNum]
    split_ifs <;> [exact πhat₀.apply_ne_top m'; exact ENNReal.zero_ne_top]
  rw [sum_iteratedPrivateBeliefNum_eq_iteratedPrivateFiberProb,
    ← iteratedPrivateFiberProb_mul_iteratedPrivateBelief_apply, div_eq_mul_inv,
    mul_comm (iteratedPrivateFiberProb πhat₀ eSeq xSeq), mul_assoc,
    ENNReal.mul_inv_cancel hfib_ne_zero hfib_ne_top, mul_one]
end PrivateBeliefUpdate

/-! ### Time-invariant mutual information functions $i_1, i_2, i_3, i$ and Fact 2 -/
section InstantaneousMutualInfo
variable {M₁ M₂ X₁ X₂ Y : Type*}

/-- Joint input distribution $P_{X^1_t, X^2_t \mid \pi_{t-1}, e_t}$ induced by $(\pi, e)$. -/
def jointInputPMF (π : PMF (M₁ × M₂)) (e : PartialEncoderPair M₁ M₂ X₁ X₂) : PMF (X₁ × X₂) :=
  π.map fun m ↦ (e.1 m.1, e.2 m.2)

/-- Definitional unfolding of `jointInputPMF`. -/
lemma jointInputPMF_def (π : PMF (M₁ × M₂)) (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    jointInputPMF π e = π.map fun m ↦ (e.1 m.1, e.2 m.2) := by rfl

/-- Time-invariant instantaneous sum-rate mutual information function $i_3(\pi_{t-1}, e_t)$
(Fact 2, Equation (20c), line 416). -/
def instMutualInfo3 [Fintype X₁] [Fintype X₂] [Fintype Y]
    (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂)) (e : PartialEncoderPair M₁ M₂ X₁ X₂) : ℝ :=
  channelMutualInfo (jointInputPMF π e) Q

/-- Definitional unfolding of `instMutualInfo3`. -/
lemma instMutualInfo3_def [Fintype X₁] [Fintype X₂] [Fintype Y]
    (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂)) (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    instMutualInfo3 Q π e = channelMutualInfo (jointInputPMF π e) Q := by rfl

/-- Nonnegativity of `instMutualInfo3 Q π e`. -/
theorem instMutualInfo3_nonneg [Fintype X₁] [Fintype X₂] [Fintype Y]
    (Q : DiscreteMAC X₁ X₂ Y) (π : PMF (M₁ × M₂)) (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    0 ≤ instMutualInfo3 Q π e := channelMutualInfo_nonneg (jointInputPMF π e) Q

/-- Conditional distribution $\pi(m^1 \mid m^2) \in \mathrm{PMF}\,\mathcal{M}^1$ of user 1's
message given $M^2 = m^2$ under common belief $\pi$. -/
def condMessage1PMF [Fintype M₁] (π : PMF (M₁ × M₂)) (m₂ : M₂) : PMF M₁ :=
  if hm₂ : ∑ m₁ : M₁, π (m₁, m₂) ≠ 0 then
    PMF.ofFintype (fun m₁ ↦ π (m₁, m₂) / ∑ m₁' : M₁, π (m₁', m₂)) (by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      exact ENNReal.mul_inv_cancel hm₂ (ENNReal.sum_ne_top.mpr fun m₁' _ ↦ π.apply_ne_top _))
  else π.map Prod.fst

/-- Conditional distribution $\pi(m^2 \mid m^1) \in \mathrm{PMF}\,\mathcal{M}^2$ of user 2's
message given $M^1 = m^1$ under common belief $\pi$. -/
def condMessage2PMF [Fintype M₂] (π : PMF (M₁ × M₂)) (m₁ : M₁) : PMF M₂ :=
  if hm₁ : ∑ m₂ : M₂, π (m₁, m₂) ≠ 0 then
    PMF.ofFintype (fun m₂ ↦ π (m₁, m₂) / ∑ m₂' : M₂, π (m₁, m₂')) (by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      exact ENNReal.mul_inv_cancel hm₁ (ENNReal.sum_ne_top.mpr fun m₂' _ ↦ π.apply_ne_top _))
  else π.map Prod.snd

theorem condMessage1PMF_apply_of_ne_zero [Fintype M₁] (π : PMF (M₁ × M₂)) {m₂ : M₂} (hm₂ :
    ∑ m₁ : M₁, π (m₁, m₂) ≠ 0) (m₁ : M₁) : condMessage1PMF π m₂ m₁ = π (m₁, m₂) /
    ∑ m₁' : M₁, π (m₁', m₂) := by rw [condMessage1PMF, dite_eq_left hm₂, PMF.ofFintype_apply]
theorem condMessage1PMF_of_sum_eq_zero [Fintype M₁] (π : PMF (M₁ × M₂)) {m₂ : M₂}
    (hm₂ : ∑ m₁ : M₁, π (m₁, m₂) = 0) : condMessage1PMF π m₂ = π.map Prod.fst := by
  rw [condMessage1PMF, dite_eq_right (not_not.mpr hm₂)]
theorem condMessage2PMF_apply_of_ne_zero [Fintype M₂] (π : PMF (M₁ × M₂)) {m₁ : M₁} (hm₁ :
    ∑ m₂ : M₂, π (m₁, m₂) ≠ 0) (m₂ : M₂) : condMessage2PMF π m₁ m₂ = π (m₁, m₂) /
    ∑ m₂' : M₂, π (m₁, m₂') := by rw [condMessage2PMF, dite_eq_left hm₁, PMF.ofFintype_apply]
theorem condMessage2PMF_of_sum_eq_zero [Fintype M₂] (π : PMF (M₁ × M₂)) {m₁ : M₁}
    (hm₁ : ∑ m₂ : M₂, π (m₁, m₂) = 0) : condMessage2PMF π m₁ = π.map Prod.snd := by
  rw [condMessage2PMF, dite_eq_right (not_not.mpr hm₁)]

/-- Clearing-denominator identity for `condMessage1PMF`. -/
@[simp, grind =]
theorem sum_mul_condMessage1PMF_apply [Fintype M₁] (π : PMF (M₁ × M₂)) (m₁ : M₁) (m₂ : M₂) :
    (∑ m₁' : M₁, π (m₁', m₂)) * condMessage1PMF π m₂ m₁ = π (m₁, m₂) := by
  by_cases hm₂ : ∑ m₁' : M₁, π (m₁', m₂) = 0
  · have h0 : π (m₁, m₂) = 0 := by
      rw [Finset.sum_eq_zero_iff] at hm₂; exact hm₂ m₁ (Finset.mem_univ m₁)
    rw [hm₂, zero_mul, h0]
  · rw [condMessage1PMF, dite_eq_left hm₂, PMF.ofFintype_apply, div_eq_mul_inv,
      mul_comm (∑ m₁' : M₁, π (m₁', m₂)), mul_assoc,
      ENNReal.inv_mul_cancel hm₂ (ENNReal.sum_ne_top.mpr fun _ _ ↦ π.apply_ne_top _), mul_one]

/-- Clearing-denominator identity for `condMessage2PMF`. -/
@[simp, grind =]
theorem sum_mul_condMessage2PMF_apply [Fintype M₂] (π : PMF (M₁ × M₂)) (m₁ : M₁) (m₂ : M₂) :
    (∑ m₂' : M₂, π (m₁, m₂')) * condMessage2PMF π m₁ m₂ = π (m₁, m₂) := by
  by_cases hm₁ : ∑ m₂' : M₂, π (m₁, m₂') = 0
  · have h0 : π (m₁, m₂) = 0 := by
      rw [Finset.sum_eq_zero_iff] at hm₁; exact hm₁ m₂ (Finset.mem_univ m₂)
    rw [hm₁, zero_mul, h0]
  · rw [condMessage2PMF, dite_eq_left hm₁, PMF.ofFintype_apply, div_eq_mul_inv,
      mul_comm (∑ m₂' : M₂, π (m₁, m₂')), mul_assoc,
      ENNReal.inv_mul_cancel hm₁ (ENNReal.sum_ne_top.mpr fun _ _ ↦ π.apply_ne_top _), mul_one]

/-- Step joint `PMF` on $\mathcal{X}^1 \times \mathcal{Y} \times \mathcal{X}^2$ conditioned on user
2's information, parameterized by $(\hat{\pi}^2_{t-1}, \pi_{t-1}, e_t)$ (Fact 2, Eq. (20a)). -/
def condStepPMF1 [Fintype M₁] (Q : DiscreteMAC X₁ X₂ Y) (πhat₂ : PMF M₂) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) : PMF (X₁ × Y × X₂) :=
  πhat₂.bind fun m₂ ↦ (condMessage1PMF π m₂).bind fun m₁ ↦
    (Q (e.1 m₁, e.2 m₂)).map fun y ↦ (e.1 m₁, y, e.2 m₂)

/-- Step joint `PMF` on $\mathcal{X}^2 \times \mathcal{Y} \times \mathcal{X}^1$ conditioned on user
1's information, parameterized by $(\hat{\pi}^1_{t-1}, \pi_{t-1}, e_t)$ (Fact 2, Eq. (20b)). -/
def condStepPMF2 [Fintype M₂] (Q : DiscreteMAC X₁ X₂ Y) (πhat₁ : PMF M₁) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) : PMF (X₂ × Y × X₁) :=
  πhat₁.bind fun m₁ ↦ (condMessage2PMF π m₁).bind fun m₂ ↦
    (Q (e.1 m₁, e.2 m₂)).map fun y ↦ (e.2 m₂, y, e.1 m₁)

lemma condStepPMF1_def [Fintype M₁] (Q : DiscreteMAC X₁ X₂ Y) (πhat₂ : PMF M₂) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) : condStepPMF1 Q πhat₂ π e = πhat₂.bind fun m₂ ↦
    (condMessage1PMF π m₂).bind fun m₁ ↦
      (Q (e.1 m₁, e.2 m₂)).map fun y ↦ (e.1 m₁, y, e.2 m₂) := by rfl
lemma condStepPMF2_def [Fintype M₂] (Q : DiscreteMAC X₁ X₂ Y) (πhat₁ : PMF M₁) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) : condStepPMF2 Q πhat₁ π e = πhat₁.bind fun m₁ ↦
    (condMessage2PMF π m₁).bind fun m₂ ↦
      (Q (e.1 m₁, e.2 m₂)).map fun y ↦ (e.2 m₂, y, e.1 m₁) := by rfl

/-- Time-invariant instantaneous mutual information function $i_1(\hat{\pi}^2_{t-1}, \pi_{t-1},
e_t)$ (Fact 2, Equation (20a), line 414). -/
@[expose] def instMutualInfo1 [Fintype M₁] [Fintype X₁] [Fintype X₂] [Fintype Y]
    (Q : DiscreteMAC X₁ X₂ Y) (πhat₂ : PMF M₂) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) : ℝ :=
  @condMutualInfoBase2 (X₁ × Y × X₂) X₁ Y X₂ ⊤ _ _ _ ⊤ ⊤ ⊤ (fun z ↦ z.1) (fun z ↦ z.2.1)
    (fun z ↦ z.2.2) (@PMF.toMeasure (X₁ × Y × X₂) ⊤ (condStepPMF1 Q πhat₂ π e))

/-- Definitional unfolding of `instMutualInfo1`. -/
lemma instMutualInfo1_def [Fintype M₁] [Fintype X₁] [Fintype X₂] [Fintype Y]
    (Q : DiscreteMAC X₁ X₂ Y) (πhat₂ : PMF M₂) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    instMutualInfo1 Q πhat₂ π e =
      @condMutualInfoBase2 (X₁ × Y × X₂) X₁ Y X₂ ⊤ _ _ _ ⊤ ⊤ ⊤ (fun z ↦ z.1) (fun z ↦ z.2.1)
        (fun z ↦ z.2.2) (@PMF.toMeasure (X₁ × Y × X₂) ⊤ (condStepPMF1 Q πhat₂ π e)) := by rfl

/-- Nonnegativity of `instMutualInfo1 Q πhat₂ π e`. -/
theorem instMutualInfo1_nonneg [Fintype M₁] [Fintype X₁] [Fintype X₂] [Fintype Y]
    (Q : DiscreteMAC X₁ X₂ Y) (πhat₂ : PMF M₂) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) : 0 ≤ instMutualInfo1 Q πhat₂ π e := by
  let _ : MeasurableSpace (X₁ × Y × X₂) := ⊤; let _ : MeasurableSpace X₁ := ⊤
  let _ : MeasurableSpace Y := ⊤; let _ : MeasurableSpace X₂ := ⊤
  have _ : MeasurableSingletonClass X₁ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass X₂ := ⟨fun _ ↦ trivial⟩
  exact condMutualInfoBase2_nonneg Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable

/-- Time-invariant instantaneous mutual information function $i_2(\hat{\pi}^1_{t-1}, \pi_{t-1},
e_t)$ (Fact 2, Equation (20b), line 415). -/
@[expose] def instMutualInfo2 [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    (Q : DiscreteMAC X₁ X₂ Y) (πhat₁ : PMF M₁) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) : ℝ :=
  @condMutualInfoBase2 (X₂ × Y × X₁) X₂ Y X₁ ⊤ _ _ _ ⊤ ⊤ ⊤ (fun z ↦ z.1) (fun z ↦ z.2.1)
    (fun z ↦ z.2.2) (@PMF.toMeasure (X₂ × Y × X₁) ⊤ (condStepPMF2 Q πhat₁ π e))

/-- Definitional unfolding of `instMutualInfo2`. -/
lemma instMutualInfo2_def [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    (Q : DiscreteMAC X₁ X₂ Y) (πhat₁ : PMF M₁) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    instMutualInfo2 Q πhat₁ π e =
      @condMutualInfoBase2 (X₂ × Y × X₁) X₂ Y X₁ ⊤ _ _ _ ⊤ ⊤ ⊤ (fun z ↦ z.1) (fun z ↦ z.2.1)
        (fun z ↦ z.2.2) (@PMF.toMeasure (X₂ × Y × X₁) ⊤ (condStepPMF2 Q πhat₁ π e)) := by rfl

/-- Nonnegativity of `instMutualInfo2 Q πhat₁ π e`. -/
theorem instMutualInfo2_nonneg [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
    (Q : DiscreteMAC X₁ X₂ Y) (πhat₁ : PMF M₁) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) : 0 ≤ instMutualInfo2 Q πhat₁ π e := by
  let _ : MeasurableSpace (X₂ × Y × X₁) := ⊤; let _ : MeasurableSpace X₂ := ⊤
  let _ : MeasurableSpace Y := ⊤; let _ : MeasurableSpace X₁ := ⊤
  have _ : MeasurableSingletonClass X₂ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass X₁ := ⟨fun _ ↦ trivial⟩
  exact condMutualInfoBase2_nonneg Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable

variable [Fintype M₁] [Fintype M₂] [Fintype X₁] [Fintype X₂] [Fintype Y]
/-- Weighted instantaneous mutual information reward
$i(\pi_{t-1}, \hat{\pi}_{t-1}, e_t; \underline{\lambda})$ (Equation (22), ). -/
def instWeightedMutualInfo (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (π : PMF (M₁ × M₂)) (πhat : PMF M₁ × PMF M₂) (e : PartialEncoderPair M₁ M₂ X₁ X₂) : ℝ :=
  lam.lam₁ * instMutualInfo1 Q πhat.2 π e +
    lam.lam₂ * instMutualInfo2 Q πhat.1 π e + lam.lam₃ * instMutualInfo3 Q π e

/-- Definitional unfolding of `instWeightedMutualInfo`. -/
lemma instWeightedMutualInfo_def (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (π : PMF (M₁ × M₂)) (πhat : PMF M₁ × PMF M₂) (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    instWeightedMutualInfo Q lam π πhat e =
      lam.lam₁ * instMutualInfo1 Q πhat.2 π e +
        lam.lam₂ * instMutualInfo2 Q πhat.1 π e + lam.lam₃ * instMutualInfo3 Q π e := by rfl

/-- Nonnegativity of `instWeightedMutualInfo Q lam π πhat e`. -/
theorem instWeightedMutualInfo_nonneg (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (π : PMF (M₁ × M₂)) (πhat : PMF M₁ × PMF M₂) (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    0 ≤ instWeightedMutualInfo Q lam π πhat e := by
  rw [instWeightedMutualInfo_def]
  have h1 := mul_nonneg lam.lam₁_nonneg (instMutualInfo1_nonneg Q πhat.2 π e)
  have h2 := mul_nonneg lam.lam₂_nonneg (instMutualInfo2_nonneg Q πhat.1 π e)
  have h3 := mul_nonneg lam.lam₃_nonneg (instMutualInfo3_nonneg Q π e)
  linarith

/-- One-step joint input-output probability weight in the Fact 2 transition kernel (Eq. (21b)). -/
def fact2StepWeight (Q : DiscreteMAC X₁ X₂ Y) (πhat : PMF M₁ × PMF M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (x₁ : X₁) (x₂ : X₂) (y : Y) : ℝ≥0∞ :=
  Q (x₁, x₂) y * (privateFiberProb πhat.1 e.1 x₁ * privateFiberProb πhat.2 e.2 x₂)

private lemma sum_privateFiberProb_eq_one {M X : Type*} [Fintype M] [Fintype X]
    (p : PMF M) (f : M → X) : (∑ x : X, privateFiberProb p f x) = 1 := by
  classical
  simp_rw [privateFiberProb_def, privateBeliefNum_def]; rw [Finset.sum_comm]
  have hm : ∀ m : M, (∑ x : X, if f m = x then p m else 0) = p m := fun m ↦ by simp
  simp_rw [hm, ← tsum_fintype (L := SummationFilter.unconditional _), p.tsum_coe]

/-- Normalization of `fact2StepWeight Q πhat e` over `(x₁, x₂, y) ∈ X₁ × X₂ × Y`. -/
theorem sum_fact2StepWeight_eq_one (Q : DiscreteMAC X₁ X₂ Y) (πhat : PMF M₁ × PMF M₂)
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) :
    ∑ x₁ : X₁, ∑ x₂ : X₂, ∑ y : Y, fact2StepWeight Q πhat e x₁ x₂ y = 1 := by
  have hY : ∀ (x₁ : X₁) (x₂ : X₂), (∑ y : Y, fact2StepWeight Q πhat e x₁ x₂ y) =
      privateFiberProb πhat.1 e.1 x₁ * privateFiberProb πhat.2 e.2 x₂ := fun x₁ x₂ ↦ by
    dsimp [fact2StepWeight]; rw [← Finset.sum_mul,
      ← tsum_fintype (L := SummationFilter.unconditional _), (Q _).tsum_coe, one_mul]
  simp_rw [hY, ← Finset.mul_sum, sum_privateFiberProb_eq_one πhat.2 e.2, mul_one,
    sum_privateFiberProb_eq_one πhat.1 e.1]

/-- **Fact 2 Stepwise Mutual Information Identity (, Eqs. (20a)–(20c))**. -/
theorem fact2_step_mutualInfo_eq_instMutualInfo {S : Type*} [Fintype S] (μ : PMF S)
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (πOf : S → PMF (M₁ × M₂)) (πhatOf : S → PMF M₁ × PMF M₂)
    (eOf : S → PartialEncoderPair M₁ M₂ X₁ X₂) :
    (∑ s : S, (μ s).toReal * instWeightedMutualInfo Q lam (πOf s) (πhatOf s) (eOf s)) =
    lam.lam₁ * (∑ s : S, (μ s).toReal * instMutualInfo1 Q (πhatOf s).2 (πOf s) (eOf s)) +
      lam.lam₂ * (∑ s : S, (μ s).toReal * instMutualInfo2 Q (πhatOf s).1 (πOf s) (eOf s)) +
      lam.lam₃ * (∑ s : S, (μ s).toReal * instMutualInfo3 Q (πOf s) (eOf s)) := by
  simp_rw [instWeightedMutualInfo_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

end InstantaneousMutualInfo

section PrivateBeliefRolloutAndFact2
variable {M₁ M₂ X₁ X₂ Y : Type*}

/-- Sequence of user 1 partial encoding functions $e^1_{1:t}$ along $y_{1:t}$ (Equation (19)). -/
@[expose] def encoderHistory1 {t : ℕ} (f₁ : FeedbackEncoder M₁ X₁ Y t) (y : Fin t → Y) :
    Fin t → (M₁ → X₁) := fun τ m₁ ↦ f₁ τ m₁ (historyPrefix τ y)

/-- Sequence of user 2 partial encoding functions $e^2_{1:t}$ along $y_{1:t}$ (Equation (19)). -/
@[expose] def encoderHistory2 {t : ℕ} (f₂ : FeedbackEncoder M₂ X₂ Y t) (y : Fin t → Y) :
    Fin t → (M₂ → X₂) := fun τ m₂ ↦ f₂ τ m₂ (historyPrefix τ y)

@[simp, grind =] theorem encoderHistory1_apply {t : ℕ} (f₁ : FeedbackEncoder M₁ X₁ Y t)
    (y : Fin t → Y) (τ : Fin t) (m₁ : M₁) :
    encoderHistory1 f₁ y τ m₁ = f₁ τ m₁ (historyPrefix τ y) := by rfl
@[simp, grind =] theorem encoderHistory2_apply {t : ℕ} (f₂ : FeedbackEncoder M₂ X₂ Y t)
    (y : Fin t → Y) (τ : Fin t) (m₂ : M₂) :
    encoderHistory2 f₂ y τ m₂ = f₂ τ m₂ (historyPrefix τ y) := by rfl

/-- User 1 private belief rollout $\hat{\pi}^1_t$ along $(m^1, y_{1:t})$ (Equations (16)–(19)). -/
@[expose] def rolloutPrivateBelief1 [Fintype M₁] {t : ℕ} (πhat₀₁ : PMF M₁)
    (f₁ : FeedbackEncoder M₁ X₁ Y t) (m₁ : M₁) (y : Fin t → Y) : PMF M₁ :=
  iteratedPrivateBelief πhat₀₁ (encoderHistory1 f₁ y) (transmittedWord f₁ m₁ y)

/-- User 2 private belief rollout $\hat{\pi}^2_t$ along $(m^2, y_{1:t})$ (Equations (16)–(19)). -/
@[expose] def rolloutPrivateBelief2 [Fintype M₂] {t : ℕ} (πhat₀₂ : PMF M₂)
    (f₂ : FeedbackEncoder M₂ X₂ Y t) (m₂ : M₂) (y : Fin t → Y) : PMF M₂ :=
  iteratedPrivateBelief πhat₀₂ (encoderHistory2 f₂ y) (transmittedWord f₂ m₂ y)

/-- Partial encoding pair $e_t = (\phi^1_t[y_{1:t-1}], \phi^2_t[y_{1:t-1}])$ at step `Fin.last t`
(Section III.C, line 355). -/
@[expose] def stepEncoderPair {t : ℕ} (f₁ : FeedbackEncoder M₁ X₁ Y (t + 1))
    (f₂ : FeedbackEncoder M₂ X₂ Y (t + 1)) (yPrev : Fin t → Y) : PartialEncoderPair M₁ M₂ X₁ X₂ :=
  (fun m₁ ↦ f₁ (Fin.last t) m₁ yPrev, fun m₂ ↦ f₂ (Fin.last t) m₂ yPrev)

/-- At horizon $0$, `rolloutPrivateBelief1` equals the prior $\hat{\pi}^1_0$. -/
@[simp, grind =]
theorem rolloutPrivateBelief1_zero [Fintype M₁] (πhat₀₁ : PMF M₁) (f₁ : FeedbackEncoder M₁ X₁ Y 0)
    (m₁ : M₁) (y : Fin 0 → Y) : rolloutPrivateBelief1 πhat₀₁ f₁ m₁ y = πhat₀₁ := by rfl

/-- At horizon $0$, `rolloutPrivateBelief2` equals the prior $\hat{\pi}^2_0$. -/
@[simp, grind =]
theorem rolloutPrivateBelief2_zero [Fintype M₂] (πhat₀₂ : PMF M₂) (f₂ : FeedbackEncoder M₂ X₂ Y 0)
    (m₂ : M₂) (y : Fin 0 → Y) : rolloutPrivateBelief2 πhat₀₂ f₂ m₂ y = πhat₀₂ := by rfl

/-- One-step recursion for `rolloutPrivateBelief1` on `Fin.snoc` (Equation (17)). -/
theorem rolloutPrivateBelief1_snoc [Fintype M₁] {t : ℕ} (πhat₀₁ : PMF M₁)
    (f₁ : FeedbackEncoder M₁ X₁ Y (t + 1)) (m₁ : M₁) (yPrev : Fin t → Y) (yLast : Y) :
    rolloutPrivateBelief1 πhat₀₁ f₁ m₁ (Fin.snoc yPrev yLast) =
      privateBeliefUpdate (rolloutPrivateBelief1 πhat₀₁ (initFeedbackEncoder f₁) m₁ yPrev)
        (fun m₁' ↦ f₁ (Fin.last t) m₁' yPrev) (f₁ (Fin.last t) m₁ yPrev) := by
  have he : encoderHistory1 f₁ (Fin.snoc yPrev yLast) =
      Fin.snoc (encoderHistory1 (initFeedbackEncoder f₁) yPrev)
        (fun m₁' ↦ f₁ (Fin.last t) m₁' yPrev) := by
    ext τ m₁'; refine Fin.lastCases ?_ ?_ τ <;>
      simp [encoderHistory1, historyPrefix_last_snoc, historyPrefix_castSucc_snoc]
  have hx : transmittedWord f₁ m₁ (Fin.snoc yPrev yLast) =
      Fin.snoc (transmittedWord (initFeedbackEncoder f₁) m₁ yPrev)
        (f₁ (Fin.last t) m₁ yPrev) := by
    ext τ; refine Fin.lastCases ?_ ?_ τ <;>
      simp [historyPrefix_last_snoc, historyPrefix_castSucc_snoc]
  rw [rolloutPrivateBelief1, he, hx, iteratedPrivateBelief_snoc, ← rolloutPrivateBelief1]

/-- One-step recursion for `rolloutPrivateBelief2` on `Fin.snoc` (Equation (17)). -/
theorem rolloutPrivateBelief2_snoc [Fintype M₂] {t : ℕ} (πhat₀₂ : PMF M₂)
    (f₂ : FeedbackEncoder M₂ X₂ Y (t + 1)) (m₂ : M₂) (yPrev : Fin t → Y) (yLast : Y) :
    rolloutPrivateBelief2 πhat₀₂ f₂ m₂ (Fin.snoc yPrev yLast) =
      privateBeliefUpdate (rolloutPrivateBelief2 πhat₀₂ (initFeedbackEncoder f₂) m₂ yPrev)
        (fun m₂' ↦ f₂ (Fin.last t) m₂' yPrev) (f₂ (Fin.last t) m₂ yPrev) := by
  have he : encoderHistory2 f₂ (Fin.snoc yPrev yLast) =
      Fin.snoc (encoderHistory2 (initFeedbackEncoder f₂) yPrev)
        (fun m₂' ↦ f₂ (Fin.last t) m₂' yPrev) := by
    ext τ m₂'; refine Fin.lastCases ?_ ?_ τ <;>
      simp [encoderHistory2, historyPrefix_last_snoc, historyPrefix_castSucc_snoc]
  have hx : transmittedWord f₂ m₂ (Fin.snoc yPrev yLast) =
      Fin.snoc (transmittedWord (initFeedbackEncoder f₂) m₂ yPrev)
        (f₂ (Fin.last t) m₂ yPrev) := by
    ext τ; refine Fin.lastCases ?_ ?_ τ <;>
      simp [historyPrefix_last_snoc, historyPrefix_castSucc_snoc]
  rw [rolloutPrivateBelief2, he, hx, iteratedPrivateBelief_snoc, ← rolloutPrivateBelief2]

private def channelWordLikelihood1 {t : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (f₁ : FeedbackEncoder M₁ X₁ Y t) (m₁ : M₁) (x₂ : Fin t → X₂) (y : Fin t → Y) : ℝ≥0∞ :=
  ∏ τ : Fin t, Q (f₁ τ m₁ (historyPrefix τ y), x₂ τ) (y τ)

private def channelWordLikelihood2 {t : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (f₂ : FeedbackEncoder M₂ X₂ Y t) (x₁ : Fin t → X₁) (m₂ : M₂) (y : Fin t → Y) : ℝ≥0∞ :=
  ∏ τ : Fin t, Q (x₁ τ, f₂ τ m₂ (historyPrefix τ y)) (y τ)

private lemma ite_transmittedWord2_schemeJointPMF [Fintype Y] [DecidableEq X₂] {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y t) (f₂ : FeedbackEncoder M₂ X₂ Y t)
    (x₂ : Fin t → X₂) (y : Fin t → Y) (m₁ : M₁) (m₂ : M₂) :
    (if transmittedWord f₂ m₂ y = x₂ then schemeJointPMF Q π₀ f₁ f₂ ((m₁, m₂), y) else 0) =
      (πhat₀.1 m₁ * channelWordLikelihood1 Q f₁ m₁ x₂ y) *
        iteratedPrivateBeliefNum πhat₀.2 (encoderHistory2 f₂ y) x₂ m₂ := by
  classical
  by_cases hx₂ : transmittedWord f₂ m₂ y = x₂
  · have hall : ∀ τ : Fin t, encoderHistory2 f₂ y τ m₂ = x₂ τ := fun τ ↦ congrFun hx₂ τ
    rw [ite_eq_left hx₂, iteratedPrivateBeliefNum, ite_eq_left hall, schemeJointPMF_apply,
      hπ₀ (m₁, m₂), outputLikelihood_def, channelWordLikelihood1]
    rw [show (∏ τ : Fin t, Q (f₁ τ m₁ (historyPrefix τ y), f₂ τ m₂ (historyPrefix τ y)) (y τ)) =
      ∏ τ : Fin t, Q (f₁ τ m₁ (historyPrefix τ y), x₂ τ) (y τ) from
      Finset.prod_congr rfl fun τ _ ↦ by rw [← hall τ]; rfl]; ring
  · have hnot : ¬(∀ τ : Fin t, encoderHistory2 f₂ y τ m₂ = x₂ τ) := fun h ↦ hx₂ (funext h)
    rw [ite_eq_right hx₂, iteratedPrivateBeliefNum, ite_eq_right hnot, mul_zero]

private lemma ite_transmittedWord1_schemeJointPMF [Fintype Y] [DecidableEq X₁] {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y t) (f₂ : FeedbackEncoder M₂ X₂ Y t)
    (x₁ : Fin t → X₁) (y : Fin t → Y) (m₁ : M₁) (m₂ : M₂) :
    (if transmittedWord f₁ m₁ y = x₁ then schemeJointPMF Q π₀ f₁ f₂ ((m₁, m₂), y) else 0) =
      (πhat₀.2 m₂ * channelWordLikelihood2 Q f₂ x₁ m₂ y) *
        iteratedPrivateBeliefNum πhat₀.1 (encoderHistory1 f₁ y) x₁ m₁ := by
  classical
  by_cases hx₁ : transmittedWord f₁ m₁ y = x₁
  · have hall : ∀ τ : Fin t, encoderHistory1 f₁ y τ m₁ = x₁ τ := fun τ ↦ congrFun hx₁ τ
    rw [ite_eq_left hx₁, iteratedPrivateBeliefNum, ite_eq_left hall, schemeJointPMF_apply,
      hπ₀ (m₁, m₂), outputLikelihood_def, channelWordLikelihood2]
    rw [show (∏ τ : Fin t, Q (f₁ τ m₁ (historyPrefix τ y), f₂ τ m₂ (historyPrefix τ y)) (y τ)) =
      ∏ τ : Fin t, Q (x₁ τ, f₂ τ m₂ (historyPrefix τ y)) (y τ) from
      Finset.prod_congr rfl fun τ _ ↦ by rw [← hall τ]; rfl]; ring
  · have hnot : ¬(∀ τ : Fin t, encoderHistory1 f₁ y τ m₁ = x₁ τ) := fun h ↦ hx₁ (funext h)
    rw [ite_eq_right hx₁, iteratedPrivateBeliefNum, ite_eq_right hnot, mul_zero]

variable [Fintype M₁] [Fintype M₂] [Fintype Y]

/-- **Equation (19) Marginal Posterior Identity for User 1**. -/
theorem eq19_privateBelief1_marginal_posterior [DecidableEq X₁] {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y t) (f₂ : FeedbackEncoder M₂ X₂ Y t)
    (x₁ : Fin t → X₁) (y : Fin t → Y) (m₁ : M₁) :
    (∑ m' : M₁ × M₂,
        if transmittedWord f₁ m'.1 y = x₁ then schemeJointPMF Q π₀ f₁ f₂ (m', y) else 0) *
      iteratedPrivateBelief πhat₀.1 (encoderHistory1 f₁ y) x₁ m₁ =
    ∑ m₂ : M₂,
      if transmittedWord f₁ m₁ y = x₁ then schemeJointPMF Q π₀ f₁ f₂ ((m₁, m₂), y) else 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [ite_transmittedWord1_schemeJointPMF Q π₀ πhat₀ hπ₀ f₁ f₂ x₁ y, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_iteratedPrivateBeliefNum_eq_iteratedPrivateFiberProb, mul_assoc,
    iteratedPrivateFiberProb_mul_iteratedPrivateBelief_apply]

/-- **Equation (19) Marginal Posterior Identity for User 2**. -/
theorem eq19_privateBelief2_marginal_posterior [DecidableEq X₂] {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y t) (f₂ : FeedbackEncoder M₂ X₂ Y t)
    (x₂ : Fin t → X₂) (y : Fin t → Y) (m₂ : M₂) :
    (∑ m' : M₁ × M₂,
        if transmittedWord f₂ m'.2 y = x₂ then schemeJointPMF Q π₀ f₁ f₂ (m', y) else 0) *
      iteratedPrivateBelief πhat₀.2 (encoderHistory2 f₂ y) x₂ m₂ =
    ∑ m₁ : M₁,
      if transmittedWord f₂ m₂ y = x₂ then schemeJointPMF Q π₀ f₁ f₂ ((m₁, m₂), y) else 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [ite_transmittedWord2_schemeJointPMF Q π₀ πhat₀ hπ₀ f₁ f₂ x₂ y, ← Finset.mul_sum,
    ← Finset.sum_mul, sum_iteratedPrivateBeliefNum_eq_iteratedPrivateFiberProb, mul_assoc,
    iteratedPrivateFiberProb_mul_iteratedPrivateBelief_apply]

/-- **Equation (19) Bayes Ratio Formula for User 1**. -/
theorem eq19_iteratedPrivateBelief1_eq_posterior [DecidableEq X₁] {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y t) (f₂ : FeedbackEncoder M₂ X₂ Y t)
    (x₁ : Fin t → X₁) (y : Fin t → Y)
    (hx₁ : (∑ m' : M₁ × M₂,
      if transmittedWord f₁ m'.1 y = x₁ then schemeJointPMF Q π₀ f₁ f₂ (m', y) else 0) ≠ 0)
    (m₁ : M₁) :
    iteratedPrivateBelief πhat₀.1 (encoderHistory1 f₁ y) x₁ m₁ =
      (∑ m₂ : M₂,
        if transmittedWord f₁ m₁ y = x₁ then schemeJointPMF Q π₀ f₁ f₂ ((m₁, m₂), y) else 0) /
      (∑ m' : M₁ × M₂,
        if transmittedWord f₁ m'.1 y = x₁ then schemeJointPMF Q π₀ f₁ f₂ (m', y) else 0) := by
  have htop : (∑ m' : M₁ × M₂,
      if transmittedWord f₁ m'.1 y = x₁ then schemeJointPMF Q π₀ f₁ f₂ (m', y) else 0) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun m' _ ↦ by
      split_ifs <;> [exact (schemeJointPMF Q π₀ f₁ f₂).apply_ne_top _; exact ENNReal.zero_ne_top]
  rw [← eq19_privateBelief1_marginal_posterior Q π₀ πhat₀ hπ₀ f₁ f₂ x₁ y m₁, div_eq_mul_inv,
    mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel hx₁ htop, one_mul]

/-- **Equation (19) Bayes Ratio Formula for User 2**. -/
theorem eq19_iteratedPrivateBelief2_eq_posterior [DecidableEq X₂] {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y t) (f₂ : FeedbackEncoder M₂ X₂ Y t)
    (x₂ : Fin t → X₂) (y : Fin t → Y)
    (hx₂ : (∑ m' : M₁ × M₂,
      if transmittedWord f₂ m'.2 y = x₂ then schemeJointPMF Q π₀ f₁ f₂ (m', y) else 0) ≠ 0)
    (m₂ : M₂) :
    iteratedPrivateBelief πhat₀.2 (encoderHistory2 f₂ y) x₂ m₂ =
      (∑ m₁ : M₁,
        if transmittedWord f₂ m₂ y = x₂ then schemeJointPMF Q π₀ f₁ f₂ ((m₁, m₂), y) else 0) /
      (∑ m' : M₁ × M₂,
        if transmittedWord f₂ m'.2 y = x₂ then schemeJointPMF Q π₀ f₁ f₂ (m', y) else 0) := by
  have htop : (∑ m' : M₁ × M₂,
      if transmittedWord f₂ m'.2 y = x₂ then schemeJointPMF Q π₀ f₁ f₂ (m', y) else 0) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun m' _ ↦ by
      split_ifs <;> [exact (schemeJointPMF Q π₀ f₁ f₂).apply_ne_top _; exact ENNReal.zero_ne_top]
  rw [← eq19_privateBelief2_marginal_posterior Q π₀ πhat₀ hπ₀ f₁ f₂ x₂ y m₂, div_eq_mul_inv,
    mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel hx₂ htop, one_mul]

/-- **Clearing-denominator product-prior joint message factorization on User 2 fibers**. -/
theorem fiberProb2_mul_iteratedPrivateBelief_mul_condMessage1PMF [DecidableEq X₂] {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y t) (f₂ : FeedbackEncoder M₂ X₂ Y t)
    (x₂ : Fin t → X₂) (y : Fin t → Y) (m₁ : M₁) (m₂ : M₂) :
    (∑ m' : M₁ × M₂,
        if transmittedWord f₂ m'.2 y = x₂ then schemeJointPMF Q π₀ f₁ f₂ (m', y) else 0) *
      iteratedPrivateBelief πhat₀.2 (encoderHistory2 f₂ y) x₂ m₂ *
      condMessage1PMF (rolloutCommonBelief Q π₀ f₁ f₂ y) m₂ m₁ =
    if transmittedWord f₂ m₂ y = x₂ then schemeJointPMF Q π₀ f₁ f₂ ((m₁, m₂), y) else 0 := by
  rw [eq19_privateBelief2_marginal_posterior Q π₀ πhat₀ hπ₀ f₁ f₂ x₂ y m₂]
  by_cases hx₂ : transmittedWord f₂ m₂ y = x₂
  · simp_rw [ite_eq_left hx₂,
      schemeJointPMF_eq_schemeOutputPMF_mul_rolloutCommonBelief Q π₀ f₁ f₂ _ y,
      ← Finset.mul_sum, mul_assoc, sum_mul_condMessage1PMF_apply]
  · simp [hx₂]

/-- **Clearing-denominator product-prior joint message factorization on User 1 fibers**. -/
theorem fiberProb1_mul_iteratedPrivateBelief_mul_condMessage2PMF [DecidableEq X₁] {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y t) (f₂ : FeedbackEncoder M₂ X₂ Y t)
    (x₁ : Fin t → X₁) (y : Fin t → Y) (m₁ : M₁) (m₂ : M₂) :
    (∑ m' : M₁ × M₂,
        if transmittedWord f₁ m'.1 y = x₁ then schemeJointPMF Q π₀ f₁ f₂ (m', y) else 0) *
      iteratedPrivateBelief πhat₀.1 (encoderHistory1 f₁ y) x₁ m₁ *
      condMessage2PMF (rolloutCommonBelief Q π₀ f₁ f₂ y) m₁ m₂ =
    if transmittedWord f₁ m₁ y = x₁ then schemeJointPMF Q π₀ f₁ f₂ ((m₁, m₂), y) else 0 := by
  rw [eq19_privateBelief1_marginal_posterior Q π₀ πhat₀ hπ₀ f₁ f₂ x₁ y m₁]
  by_cases hx₁ : transmittedWord f₁ m₁ y = x₁
  · simp_rw [ite_eq_left hx₁,
      schemeJointPMF_eq_schemeOutputPMF_mul_rolloutCommonBelief Q π₀ f₁ f₂ _ y,
      ← Finset.mul_sum, mul_assoc, sum_mul_condMessage2PMF_apply]
  · simp [hx₁]

omit [Fintype Y] in
private lemma condStepPMF1_apply [DecidableEq X₁] [DecidableEq X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (πhat₂ : PMF M₂) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (z : X₁ × Y × X₂) :
    condStepPMF1 Q πhat₂ π e z =
      ∑ m : M₁ × M₂,
        if e.1 m.1 = z.1 ∧ e.2 m.2 = z.2.2 then
          πhat₂ m.2 * condMessage1PMF π m.2 m.1 * Q (e.1 m.1, e.2 m.2) z.2.1 else 0 := by
  classical
  rw [condStepPMF1, PMF.bind_apply, tsum_fintype (L := SummationFilter.unconditional _),
    Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
  rw [PMF.bind_apply, tsum_fintype (L := SummationFilter.unconditional _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_; rw [PMF.map_apply, tsum_eq_single z.2.1]
  · rcases z with ⟨x₁, y, x₂⟩; by_cases h : e.1 m₁ = x₁ ∧ e.2 m₂ = x₂
    · rw [ite_eq_left (by simp [h.1, h.2]), ite_eq_left h, mul_assoc]
    · rw [ite_eq_right (by simpa [eq_comm] using h), ite_eq_right h, mul_zero, mul_zero]
  · intro y' hy'; exact ite_eq_right fun h ↦ hy' (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1.symm

omit [Fintype Y] in
private lemma condStepPMF2_apply [DecidableEq X₁] [DecidableEq X₂]
    (Q : DiscreteMAC X₁ X₂ Y) (πhat₁ : PMF M₁) (π : PMF (M₁ × M₂))
    (e : PartialEncoderPair M₁ M₂ X₁ X₂) (z : X₂ × Y × X₁) :
    condStepPMF2 Q πhat₁ π e z =
      ∑ m : M₁ × M₂,
        if e.2 m.2 = z.1 ∧ e.1 m.1 = z.2.2 then
          πhat₁ m.1 * condMessage2PMF π m.1 m.2 * Q (e.1 m.1, e.2 m.2) z.2.1 else 0 := by
  classical
  rw [condStepPMF2, PMF.bind_apply, tsum_fintype (L := SummationFilter.unconditional _),
    Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [PMF.bind_apply, tsum_fintype (L := SummationFilter.unconditional _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ ↦ ?_; rw [PMF.map_apply, tsum_eq_single z.2.1]
  · rcases z with ⟨x₂, y, x₁⟩; by_cases h : e.2 m₂ = x₂ ∧ e.1 m₁ = x₁
    · rw [ite_eq_left (by simp [h.1, h.2]), ite_eq_left h, mul_assoc]
    · rw [ite_eq_right (by simpa [eq_comm] using h), ite_eq_right h, mul_zero, mul_zero]
  · intro y' hy'; exact ite_eq_right fun h ↦ hy' (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1.symm

private lemma fin_last_and_init_eq_iff {α : Type*} {t : ℕ} (y : Fin (t + 1) → α)
    (yLast : α) (yPrev : Fin t → α) :
    (y (Fin.last t) = yLast ∧ Fin.init y = yPrev) ↔ y = Fin.snoc yPrev yLast :=
  ⟨fun ⟨hl, hi⟩ ↦ by rw [← hi, ← hl, Fin.snoc_init_self], fun h ↦ by
    subst h; exact ⟨@Fin.snoc_last t (fun _ ↦ α) yLast yPrev,
      @Fin.init_snoc t (fun _ ↦ α) yLast yPrev⟩⟩

private lemma sum_schemeJointPMF_snoc_ite [DecidableEq Y] {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (f₁ : FeedbackEncoder M₁ X₁ Y (t + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (t + 1))
    (P_m : M₁ × M₂ → Prop) [DecidablePred P_m] (yPrev : Fin t → Y) (yLast : Y) :
    (∑ ω : (M₁ × M₂) × (Fin (t + 1) → Y),
      if P_m ω.1 ∧ ω.2 (Fin.last t) = yLast ∧ Fin.init ω.2 = yPrev then
        schemeJointPMF Q π₀ f₁ f₂ ω else 0) =
    ∑ m : M₁ × M₂,
      if P_m m then
        schemeJointPMF Q π₀ (initFeedbackEncoder f₁) (initFeedbackEncoder f₂) (m, yPrev) *
          Q ((stepEncoderPair f₁ f₂ yPrev).1 m.1, (stepEncoderPair f₁ f₂ yPrev).2 m.2) yLast
      else 0 := by
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single (Fin.snoc yPrev yLast)]
  · simp only [@Fin.snoc_last t (fun _ ↦ Y) yLast yPrev, @Fin.init_snoc t (fun _ ↦ Y) yLast yPrev,
      and_self, and_true, schemeJointPMF_apply, outputLikelihood_snoc, ← mul_assoc]; rfl
  · intro y _ hy; exact ite_eq_right fun h ↦ hy ((fin_last_and_init_eq_iff y yLast yPrev).mp h.2)
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma sum_prod_fiberWeight_toReal_mul {A B X : Type*} [Fintype A] [Fintype B]
    [DecidableEq X] [inst : Fintype (X × B)]
    (p : PMF (A × B)) (ϕ : A → B → X) (g : X → B → ℝ) :
    (@Finset.sum (X × B) ℝ _ (@Finset.univ (X × B) inst) fun c ↦
      (∑ a : A, if ϕ a c.2 = c.1 then p (a, c.2) else 0).toReal * g c.1 c.2) =
    ∑ ab : A × B, (p ab).toReal * g (ϕ ab.1 ab.2) ab.2 := by
  classical
  have h1 : ∀ c : X × B,
      (∑ a : A, if ϕ a c.2 = c.1 then p (a, c.2) else 0).toReal =
        ∑ ab : A × B, if (ϕ ab.1 ab.2, ab.2) = c then (p ab).toReal else 0 := fun ⟨x, b⟩ ↦ by
    rw [ENNReal.toReal_sum fun a _ ↦ by
      split_ifs <;> [exact p.apply_ne_top _; exact ENNReal.zero_ne_top],
      Fintype.sum_prod_type_right, Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_; by_cases h : ϕ a b = x <;> simp [h]
    · intro b' _ hb'; exact Finset.sum_eq_zero fun a _ ↦
        ite_eq_right fun h ↦ hb' (Prod.ext_iff.mp h).2
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_; rw [Finset.sum_eq_single (ϕ ab.1 ab.2, ab.2)]
  · rw [ite_eq_left rfl]
  · intro c _ hc; rw [ite_eq_right (Ne.symm hc), zero_mul]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

variable [Fintype X₁] [Fintype X₂]

/-- **Fact 2 Equation (20a) (, , `main.tex:414`)**. -/
theorem fact2_step_condMutualInfo1_eq {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y (t + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (t + 1)) :
    let f₁' := initFeedbackEncoder f₁; let f₂' := initFeedbackEncoder f₂
    let P := @PMF.toMeasure ((M₁ × M₂) × (Fin (t + 1) → Y)) ⊤ (schemeJointPMF Q π₀ f₁ f₂)
    @condMutualInfoBase2 ((M₁ × M₂) × (Fin (t + 1) → Y))
      X₁ Y (X₂ × ((Fin t → X₂) × (Fin t → Y))) ⊤ _ _ _ ⊤ ⊤ ⊤
      (fun ω ↦ f₁ (Fin.last t) ω.1.1 (Fin.init ω.2)) (fun ω ↦ ω.2 (Fin.last t))
      (fun ω ↦ (f₂ (Fin.last t) ω.1.2 (Fin.init ω.2),
        (transmittedWord f₂' ω.1.2 (Fin.init ω.2), Fin.init ω.2))) P =
    ∑ my : (M₁ × M₂) × (Fin t → Y),
      (schemeJointPMF Q π₀ f₁' f₂' my).toReal *
        instMutualInfo1 Q (rolloutPrivateBelief2 πhat₀.2 f₂' my.1.2 my.2)
          (rolloutCommonBelief Q π₀ f₁' f₂' my.2) (stepEncoderPair f₁ f₂ my.2) := by
  classical
  intro f₁' f₂' P
  rw [condMutualInfoBase2_toMeasure_disintegration (schemeJointPMF Q π₀ f₁ f₂)
    (fun ω ↦ f₁ (Fin.last t) ω.1.1 (Fin.init ω.2)) (fun ω ↦ ω.2 (Fin.last t))
    (fun ω ↦ f₂ (Fin.last t) ω.1.2 (Fin.init ω.2))
    (fun ω ↦ (transmittedWord f₂' ω.1.2 (Fin.init ω.2), Fin.init ω.2))
    (fun c ↦ ∑ m : M₁ × M₂,
      if transmittedWord f₂' m.2 c.2 = c.1 then schemeJointPMF Q π₀ f₁' f₂' (m, c.2) else 0)
    (fun c ↦ condStepPMF1 Q (iteratedPrivateBelief πhat₀.2 (encoderHistory2 f₂' c.2) c.1)
      (rolloutCommonBelief Q π₀ f₁' f₂' c.2) (stepEncoderPair f₁ f₂ c.2))]
  · exact sum_prod_fiberWeight_toReal_mul (schemeJointPMF Q π₀ f₁' f₂')
      (fun m yPrev ↦ transmittedWord f₂' m.2 yPrev)
      (fun x₂Prev yPrev ↦ instMutualInfo1 Q
        (iteratedPrivateBelief πhat₀.2 (encoderHistory2 f₂' yPrev) x₂Prev)
        (rolloutCommonBelief Q π₀ f₁' f₂' yPrev) (stepEncoderPair f₁ f₂ yPrev))
  · intro x₁Last yLast x₂Last ⟨x₂Prev, yPrev⟩
    have hcond : ∀ ω : (M₁ × M₂) × (Fin (t + 1) → Y),
        (f₁ (Fin.last t) ω.1.1 (Fin.init ω.2) = x₁Last ∧ ω.2 (Fin.last t) = yLast ∧
          f₂ (Fin.last t) ω.1.2 (Fin.init ω.2) = x₂Last ∧
          (transmittedWord f₂' ω.1.2 (Fin.init ω.2), Fin.init ω.2) = (x₂Prev, yPrev)) ↔
        (((stepEncoderPair f₁ f₂ yPrev).1 ω.1.1 = x₁Last ∧
            (stepEncoderPair f₁ f₂ yPrev).2 ω.1.2 = x₂Last) ∧
          transmittedWord f₂' ω.1.2 yPrev = x₂Prev) ∧
          ω.2 (Fin.last t) = yLast ∧ Fin.init ω.2 = yPrev := fun ω ↦ by
      rw [Prod.ext_iff]; dsimp [stepEncoderPair]
      exact ⟨by rintro ⟨h1, h2, h3, h4, rfl⟩; exact ⟨⟨⟨h1, h3⟩, h4⟩, h2, rfl⟩,
        by rintro ⟨⟨⟨h1, h3⟩, h4⟩, h2, rfl⟩; exact ⟨h1, h2, h3, h4, rfl⟩⟩
    simp_rw [hcond]
    rw [sum_schemeJointPMF_snoc_ite (P_m := fun m ↦
      ((stepEncoderPair f₁ f₂ yPrev).1 m.1 = x₁Last ∧
        (stepEncoderPair f₁ f₂ yPrev).2 m.2 = x₂Last) ∧
      transmittedWord f₂' m.2 yPrev = x₂Prev), condStepPMF1_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only
    by_cases he : (stepEncoderPair f₁ f₂ yPrev).1 m.1 = x₁Last ∧
        (stepEncoderPair f₁ f₂ yPrev).2 m.2 = x₂Last
    · rw [ite_eq_left he, ← mul_assoc, ← mul_assoc,
        fiberProb2_mul_iteratedPrivateBelief_mul_condMessage1PMF Q π₀ πhat₀ hπ₀ f₁' f₂' x₂Prev
          yPrev m.1 m.2]
      by_cases hx : transmittedWord f₂' m.2 yPrev = x₂Prev
      · rw [ite_eq_left ⟨he, hx⟩, ite_eq_left hx]
      · rw [ite_eq_right (fun h ↦ hx h.2), ite_eq_right hx, zero_mul]
    · rw [ite_eq_right (fun h ↦ he h.1), ite_eq_right he, mul_zero]

/-- **Fact 2 Equation (20b) (, `main.tex:415`)**. -/
theorem fact2_step_condMutualInfo2_eq {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y (t + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (t + 1)) :
    let f₁' := initFeedbackEncoder f₁; let f₂' := initFeedbackEncoder f₂
    let P := @PMF.toMeasure ((M₁ × M₂) × (Fin (t + 1) → Y)) ⊤ (schemeJointPMF Q π₀ f₁ f₂)
    @condMutualInfoBase2 ((M₁ × M₂) × (Fin (t + 1) → Y))
      X₂ Y (X₁ × ((Fin t → X₁) × (Fin t → Y))) ⊤ _ _ _ ⊤ ⊤ ⊤
      (fun ω ↦ f₂ (Fin.last t) ω.1.2 (Fin.init ω.2)) (fun ω ↦ ω.2 (Fin.last t))
      (fun ω ↦ (f₁ (Fin.last t) ω.1.1 (Fin.init ω.2),
        (transmittedWord f₁' ω.1.1 (Fin.init ω.2), Fin.init ω.2))) P =
    ∑ my : (M₁ × M₂) × (Fin t → Y),
      (schemeJointPMF Q π₀ f₁' f₂' my).toReal *
        instMutualInfo2 Q (rolloutPrivateBelief1 πhat₀.1 f₁' my.1.1 my.2)
          (rolloutCommonBelief Q π₀ f₁' f₂' my.2) (stepEncoderPair f₁ f₂ my.2) := by
  classical
  intro f₁' f₂' P
  rw [condMutualInfoBase2_toMeasure_disintegration (schemeJointPMF Q π₀ f₁ f₂)
    (fun ω ↦ f₂ (Fin.last t) ω.1.2 (Fin.init ω.2)) (fun ω ↦ ω.2 (Fin.last t))
    (fun ω ↦ f₁ (Fin.last t) ω.1.1 (Fin.init ω.2))
    (fun ω ↦ (transmittedWord f₁' ω.1.1 (Fin.init ω.2), Fin.init ω.2))
    (fun c ↦ ∑ m : M₁ × M₂,
      if transmittedWord f₁' m.1 c.2 = c.1 then schemeJointPMF Q π₀ f₁' f₂' (m, c.2) else 0)
    (fun c ↦ condStepPMF2 Q (iteratedPrivateBelief πhat₀.1 (encoderHistory1 f₁' c.2) c.1)
      (rolloutCommonBelief Q π₀ f₁' f₂' c.2) (stepEncoderPair f₁ f₂ c.2))]
  · exact sum_prod_fiberWeight_toReal_mul (schemeJointPMF Q π₀ f₁' f₂')
      (fun m yPrev ↦ transmittedWord f₁' m.1 yPrev)
      (fun x₁Prev yPrev ↦ instMutualInfo2 Q
        (iteratedPrivateBelief πhat₀.1 (encoderHistory1 f₁' yPrev) x₁Prev)
        (rolloutCommonBelief Q π₀ f₁' f₂' yPrev) (stepEncoderPair f₁ f₂ yPrev))
  · intro x₂Last yLast x₁Last ⟨x₁Prev, yPrev⟩
    have hcond : ∀ ω : (M₁ × M₂) × (Fin (t + 1) → Y),
        (f₂ (Fin.last t) ω.1.2 (Fin.init ω.2) = x₂Last ∧ ω.2 (Fin.last t) = yLast ∧
          f₁ (Fin.last t) ω.1.1 (Fin.init ω.2) = x₁Last ∧
          (transmittedWord f₁' ω.1.1 (Fin.init ω.2), Fin.init ω.2) = (x₁Prev, yPrev)) ↔
        (((stepEncoderPair f₁ f₂ yPrev).2 ω.1.2 = x₂Last ∧
            (stepEncoderPair f₁ f₂ yPrev).1 ω.1.1 = x₁Last) ∧
          transmittedWord f₁' ω.1.1 yPrev = x₁Prev) ∧
          ω.2 (Fin.last t) = yLast ∧ Fin.init ω.2 = yPrev := fun ω ↦ by
      rw [Prod.ext_iff]; dsimp [stepEncoderPair]
      exact ⟨by rintro ⟨h1, h2, h3, h4, rfl⟩; exact ⟨⟨⟨h1, h3⟩, h4⟩, h2, rfl⟩,
        by rintro ⟨⟨⟨h1, h3⟩, h4⟩, h2, rfl⟩; exact ⟨h1, h2, h3, h4, rfl⟩⟩
    simp_rw [hcond]
    rw [sum_schemeJointPMF_snoc_ite (P_m := fun m ↦
      ((stepEncoderPair f₁ f₂ yPrev).2 m.2 = x₂Last ∧
        (stepEncoderPair f₁ f₂ yPrev).1 m.1 = x₁Last) ∧
      transmittedWord f₁' m.1 yPrev = x₁Prev), condStepPMF2_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only
    by_cases he : (stepEncoderPair f₁ f₂ yPrev).2 m.2 = x₂Last ∧
        (stepEncoderPair f₁ f₂ yPrev).1 m.1 = x₁Last
    · rw [ite_eq_left he, ← mul_assoc, ← mul_assoc,
        fiberProb1_mul_iteratedPrivateBelief_mul_condMessage2PMF Q π₀ πhat₀ hπ₀ f₁' f₂' x₁Prev
          yPrev m.1 m.2]
      by_cases hx : transmittedWord f₁' m.1 yPrev = x₁Prev
      · rw [ite_eq_left ⟨he, hx⟩, ite_eq_left hx]
      · rw [ite_eq_right (fun h ↦ hx h.2), ite_eq_right hx, zero_mul]
    · rw [ite_eq_right (fun h ↦ he h.1), ite_eq_right he, mul_zero]

/-- **Fact 2 Equation (20c) (, `main.tex:416`)**. -/
theorem fact2_step_condMutualInfo3_eq {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (π₀ : PMF (M₁ × M₂))
    (f₁ : FeedbackEncoder M₁ X₁ Y (t + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (t + 1)) :
    let f₁' := initFeedbackEncoder f₁; let f₂' := initFeedbackEncoder f₂
    let P := @PMF.toMeasure ((M₁ × M₂) × (Fin (t + 1) → Y)) ⊤ (schemeJointPMF Q π₀ f₁ f₂)
    @condMutualInfoBase2 ((M₁ × M₂) × (Fin (t + 1) → Y))
      (X₁ × X₂) Y (Fin t → Y) ⊤ _ _ _ ⊤ ⊤ ⊤
      (fun ω ↦ (f₁ (Fin.last t) ω.1.1 (Fin.init ω.2), f₂ (Fin.last t) ω.1.2 (Fin.init ω.2)))
      (fun ω ↦ ω.2 (Fin.last t)) (fun ω ↦ Fin.init ω.2) P =
    ∑ my : (M₁ × M₂) × (Fin t → Y),
      (schemeJointPMF Q π₀ f₁' f₂' my).toReal *
        instMutualInfo3 Q (rolloutCommonBelief Q π₀ f₁' f₂' my.2) (stepEncoderPair f₁ f₂ my.2) := by
  classical
  intro f₁' f₂' P
  rw [condMutualInfoBase2_toMeasure_disintegration_channelMutualInfo (schemeJointPMF Q π₀ f₁ f₂)
    (fun ω ↦ (f₁ (Fin.last t) ω.1.1 (Fin.init ω.2), f₂ (Fin.last t) ω.1.2 (Fin.init ω.2)))
    (fun ω ↦ ω.2 (Fin.last t)) (fun ω ↦ Fin.init ω.2) (schemeOutputPMF Q π₀ f₁' f₂')
    (fun yPrev ↦
      jointInputPMF (rolloutCommonBelief Q π₀ f₁' f₂' yPrev) (stepEncoderPair f₁ f₂ yPrev)) Q]
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun yPrev _ ↦ ?_; dsimp only
    rw [← instMutualInfo3_def, ← Finset.sum_mul]; congr 1
    simp_rw [schemeJointPMF_eq_schemeOutputPMF_mul_rolloutCommonBelief, ENNReal.toReal_mul,
      ← Finset.mul_sum, sum_toReal_pmf_eq_one (rolloutCommonBelief Q π₀ f₁' f₂' yPrev), mul_one]
  · intro ⟨x₁Last, x₂Last⟩ yLast yPrev
    have hcond : ∀ ω : (M₁ × M₂) × (Fin (t + 1) → Y),
        ((f₁ (Fin.last t) ω.1.1 (Fin.init ω.2), f₂ (Fin.last t) ω.1.2 (Fin.init ω.2)) =
            (x₁Last, x₂Last) ∧ ω.2 (Fin.last t) = yLast ∧ Fin.init ω.2 = yPrev) ↔
        ((stepEncoderPair f₁ f₂ yPrev).1 ω.1.1 = x₁Last ∧
          (stepEncoderPair f₁ f₂ yPrev).2 ω.1.2 = x₂Last) ∧
          ω.2 (Fin.last t) = yLast ∧ Fin.init ω.2 = yPrev := fun ω ↦ by
      rw [Prod.ext_iff]; dsimp [stepEncoderPair]
      exact ⟨by rintro ⟨⟨h1, h2⟩, h3, rfl⟩; exact ⟨⟨h1, h2⟩, h3, rfl⟩,
        by rintro ⟨⟨h1, h2⟩, h3, rfl⟩; exact ⟨⟨h1, h2⟩, h3, rfl⟩⟩
    simp_rw [hcond]
    rw [sum_schemeJointPMF_snoc_ite (P_m := fun m ↦
      (stepEncoderPair f₁ f₂ yPrev).1 m.1 = x₁Last ∧
      (stepEncoderPair f₁ f₂ yPrev).2 m.2 = x₂Last), channelJointPMF_apply, jointInputPMF_def,
      PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _), Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases he : (stepEncoderPair f₁ f₂ yPrev).1 m.1 = x₁Last ∧
        (stepEncoderPair f₁ f₂ yPrev).2 m.2 = x₂Last
    · rw [ite_eq_left he, ite_eq_left (by simp [he.1, he.2]), ← mul_assoc,
        ← schemeJointPMF_eq_schemeOutputPMF_mul_rolloutCommonBelief, he.1, he.2]
    · have hne : ¬(x₁Last, x₂Last) =
          ((stepEncoderPair f₁ f₂ yPrev).1 m.1, (stepEncoderPair f₁ f₂ yPrev).2 m.2) :=
        fun h ↦ he ⟨(Prod.ext_iff.mp h).1.symm, (Prod.ext_iff.mp h).2.symm⟩
      rw [ite_eq_right he, ite_eq_right hne, zero_mul, mul_zero]

/-- **Fact 2 Equation (22) (, , `main.tex:440-442`)**. -/
theorem fact2_step_weighted_condMutualInfo_eq {t : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (lam : RateWeights)
    (π₀ : PMF (M₁ × M₂)) (πhat₀ : PMF M₁ × PMF M₂)
    (hπ₀ : ∀ m, π₀ m = πhat₀.1 m.1 * πhat₀.2 m.2)
    (f₁ : FeedbackEncoder M₁ X₁ Y (t + 1)) (f₂ : FeedbackEncoder M₂ X₂ Y (t + 1)) :
    let f₁' := initFeedbackEncoder f₁; let f₂' := initFeedbackEncoder f₂
    let P := @PMF.toMeasure ((M₁ × M₂) × (Fin (t + 1) → Y)) ⊤ (schemeJointPMF Q π₀ f₁ f₂)
    lam.lam₁ *
        @condMutualInfoBase2 ((M₁ × M₂) × (Fin (t + 1) → Y))
          X₁ Y (X₂ × ((Fin t → X₂) × (Fin t → Y))) ⊤ _ _ _ ⊤ ⊤ ⊤
          (fun ω ↦ f₁ (Fin.last t) ω.1.1 (Fin.init ω.2)) (fun ω ↦ ω.2 (Fin.last t))
          (fun ω ↦ (f₂ (Fin.last t) ω.1.2 (Fin.init ω.2),
            (transmittedWord f₂' ω.1.2 (Fin.init ω.2), Fin.init ω.2))) P +
      lam.lam₂ *
        @condMutualInfoBase2 ((M₁ × M₂) × (Fin (t + 1) → Y))
          X₂ Y (X₁ × ((Fin t → X₁) × (Fin t → Y))) ⊤ _ _ _ ⊤ ⊤ ⊤
          (fun ω ↦ f₂ (Fin.last t) ω.1.2 (Fin.init ω.2)) (fun ω ↦ ω.2 (Fin.last t))
          (fun ω ↦ (f₁ (Fin.last t) ω.1.1 (Fin.init ω.2),
            (transmittedWord f₁' ω.1.1 (Fin.init ω.2), Fin.init ω.2))) P +
      lam.lam₃ *
        @condMutualInfoBase2 ((M₁ × M₂) × (Fin (t + 1) → Y))
          (X₁ × X₂) Y (Fin t → Y) ⊤ _ _ _ ⊤ ⊤ ⊤
          (fun ω ↦ (f₁ (Fin.last t) ω.1.1 (Fin.init ω.2), f₂ (Fin.last t) ω.1.2 (Fin.init ω.2)))
          (fun ω ↦ ω.2 (Fin.last t)) (fun ω ↦ Fin.init ω.2) P =
    ∑ my : (M₁ × M₂) × (Fin t → Y),
      (schemeJointPMF Q π₀ f₁' f₂' my).toReal *
        instWeightedMutualInfo Q lam (rolloutCommonBelief Q π₀ f₁' f₂' my.2)
          (rolloutPrivateBelief1 πhat₀.1 f₁' my.1.1 my.2,
           rolloutPrivateBelief2 πhat₀.2 f₂' my.1.2 my.2)
          (stepEncoderPair f₁ f₂ my.2) := by
  intro f₁' f₂' P
  rw [fact2_step_condMutualInfo1_eq Q π₀ πhat₀ hπ₀ f₁ f₂,
    fact2_step_condMutualInfo2_eq Q π₀ πhat₀ hπ₀ f₁ f₂,
    fact2_step_condMutualInfo3_eq Q π₀ f₁ f₂]
  exact (fact2_step_mutualInfo_eq_instMutualInfo (schemeJointPMF Q π₀ f₁' f₂') Q lam
    (fun my ↦ rolloutCommonBelief Q π₀ f₁' f₂' my.2)
    (fun my ↦ (rolloutPrivateBelief1 πhat₀.1 f₁' my.1.1 my.2,
      rolloutPrivateBelief2 πhat₀.2 f₂' my.1.2 my.2))
    (fun my ↦ stepEncoderPair f₁ f₂ my.2)).symm

end PrivateBeliefRolloutAndFact2

end Papers.arxiv_2202_02320
