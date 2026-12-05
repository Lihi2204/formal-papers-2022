module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Cai, Stef van Buuren, Gerko Vink,
   "Joint distribution properties of Fully Conditional Specification under the normal linear
   model with normal inverse-gamma priors", arXiv:2208.12930 (v1),
   https://arxiv.org/abs/2208.12930, DOI: https://doi.org/10.1038/s41598-023-27786-y. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import Papers.arxiv_2208_12930.GibbsConditional

import PaperLib.Probability.ReversibleDiffusion.Ergodicity
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Convergence of Fully Conditional Specification and Disappearance of Order Effects

Formalizes the ergodic convergence of the variable-wise Fully Conditional Specification (FCS)
Markov chain under the Normal--Inverse-Wishart / Normal--Inverse-Gamma prior and the asymptotic
disappearance of sweep order effects in Cai, van Buuren, and Vink (`arXiv:2208.12930v1`,
Sections 2–4), under standard Lean axioms:

1. **Arbitrary-order FCS sweeps and partial sequences**: `fcsSequenceKernel`, `fcsPrefixKernel`,
   and `fcsSweepKernel`, together with Markovianity and exact invariance of the joint modeling
   posterior predictive measure `jmMissingPredictive`.
2. **Full-sweep Lebesgue transition density**: `sweepPiMeasurableEquiv`, `sweepSplice`,
   `fcsCondDensity`, `fcsSweepDensity`, strict positivity and finiteness of `fcsSweepDensity`,
   and the exact density identity `fcsSweepKernel_eq_withDensity`.
3. **Absolute continuity, irreducibility, Harris recurrence, ergodicity, and SLLN**:
   `absolutelyContinuous_fcsSweepKernel`, `isIrreducible_fcsSweepKernel`,
   `isHarrisRecurrent_fcsSweepKernel`, `unique_invariant_fcsSweepKernel`,
   `ergodic_fcsSweepKernel`, and `ae_tendsto_cesaro_fcsSweepKernel`.
4. **Compact unit-box Doeblin minorization and total-variation convergence**: `unitMissingBox`,
   `exists_isSmallSetDoeblinMinorized_fcsSweepKernel`, pointwise and law-level convergence in
   total variation (`tendsto_tvDist_fcsSweepKernel_pointwise`,
   `tendsto_tvDist_fcsSweepKernel_comp`), general disappearance of sweep and mid-sweep order
   effects (`tendsto_tvDist_order_effect_disappearance`,
   `tendsto_tvDist_mid_sweep_order_effect_disappearance`,
   `tendsto_eventProb_order_effect_disappearance`), and specialization to the Section 4.2
   simulation study (`sec4_order_effect_disappearance`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_12930

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology

section ArbitraryOrderSweeps

/-- Variable-wise FCS transition kernel executing the column updates listed in `seq` from left
to right (`j :: rest` runs column `j` first, then `rest`). -/
def fcsSequenceKernel {n q : ℕ} (seq : List (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    Kernel (MissingCoord obsMask → ℝ) (MissingCoord obsMask → ℝ) :=
  match seq with
  | [] => Kernel.id
  | j :: rest =>
    fcsSequenceKernel rest obsMask yObs μ₀ τ m Λ ∘ₖ
      fcsColumnStepKernel j obsMask yObs μ₀ τ m Λ

@[simp]
theorem fcsSequenceKernel_nil {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    fcsSequenceKernel [] obsMask yObs μ₀ τ m Λ = Kernel.id := by unfold fcsSequenceKernel; rfl

@[simp]
theorem fcsSequenceKernel_cons {n q : ℕ} (j : Fin (q + 1)) (rest : List (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    fcsSequenceKernel (j :: rest) obsMask yObs μ₀ τ m Λ =
      fcsSequenceKernel rest obsMask yObs μ₀ τ m Λ ∘ₖ
        fcsColumnStepKernel j obsMask yObs μ₀ τ m Λ := by
  conv_lhs => unfold fcsSequenceKernel

@[simp]
theorem fcsSequenceKernel_append {n q : ℕ} (seq₁ seq₂ : List (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    fcsSequenceKernel (seq₁ ++ seq₂) obsMask yObs μ₀ τ m Λ =
      fcsSequenceKernel seq₂ obsMask yObs μ₀ τ m Λ ∘ₖ
        fcsSequenceKernel seq₁ obsMask yObs μ₀ τ m Λ := by
  induction seq₁ with
  | nil => simp [Kernel.comp_id]
  | cons j rest ih => simp [List.cons_append, ih, Kernel.comp_assoc]

theorem isMarkovKernel_fcsSequenceKernel {n q : ℕ} (seq : List (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    IsMarkovKernel (fcsSequenceKernel seq obsMask yObs μ₀ τ m Λ) := by
  induction seq with
  | nil => rw [fcsSequenceKernel_nil]; infer_instance
  | cons j rest ih =>
    have := isMarkovKernel_fcsColumnStepKernel j obsMask yObs μ₀ hτ hm hΛ
    rw [fcsSequenceKernel_cons]
    infer_instance

theorem invariant_fcsSequenceKernel {n q : ℕ} (seq : List (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    (fcsSequenceKernel seq obsMask yObs μ₀ τ m Λ).Invariant
      (jmMissingPredictive obsMask yObs μ₀ τ m Λ) := by
  induction seq with
  | nil => rw [fcsSequenceKernel_nil]; exact Measure.id_comp
  | cons j rest ih =>
    rw [fcsSequenceKernel_cons]
    exact ih.comp (invariant_fcsColumnStepKernel j obsMask yObs μ₀ hτ hm hΛ)

/-- Partial-sweep FCS kernel executing the first `min k (q + 1)` variable updates along a visit
permutation `σ : Equiv.Perm (Fin (q + 1))`. -/
def fcsPrefixKernel {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    ℕ → Kernel (MissingCoord obsMask → ℝ) (MissingCoord obsMask → ℝ)
  | 0 => Kernel.id
  | k + 1 =>
    if hk : k < q + 1 then
      fcsColumnStepKernel (σ ⟨k, hk⟩) obsMask yObs μ₀ τ m Λ ∘ₖ
        fcsPrefixKernel σ obsMask yObs μ₀ τ m Λ k
    else
      fcsPrefixKernel σ obsMask yObs μ₀ τ m Λ k

@[simp]
theorem fcsPrefixKernel_zero {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    fcsPrefixKernel σ obsMask yObs μ₀ τ m Λ 0 = Kernel.id := by unfold fcsPrefixKernel; rfl

theorem fcsPrefixKernel_succ_of_lt {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) {k : ℕ} (hk : k < q + 1) :
    fcsPrefixKernel σ obsMask yObs μ₀ τ m Λ (k + 1) =
      fcsColumnStepKernel (σ ⟨k, hk⟩) obsMask yObs μ₀ τ m Λ ∘ₖ
        fcsPrefixKernel σ obsMask yObs μ₀ τ m Λ k := by
  conv_lhs => unfold fcsPrefixKernel
  exact dite_eq_left hk

theorem fcsPrefixKernel_succ_of_le {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) {k : ℕ} (hk : q + 1 ≤ k) :
    fcsPrefixKernel σ obsMask yObs μ₀ τ m Λ (k + 1) =
      fcsPrefixKernel σ obsMask yObs μ₀ τ m Λ k := by
  conv_lhs => unfold fcsPrefixKernel
  exact dite_eq_right (not_lt.mpr hk)

theorem isMarkovKernel_fcsPrefixKernel {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) (k : ℕ) :
    IsMarkovKernel (fcsPrefixKernel σ obsMask yObs μ₀ τ m Λ k) := by
  induction k with
  | zero => rw [fcsPrefixKernel_zero]; infer_instance
  | succ k ih =>
    by_cases hk : k < q + 1
    · rw [fcsPrefixKernel_succ_of_lt σ obsMask yObs μ₀ τ m Λ hk]
      have := isMarkovKernel_fcsColumnStepKernel (σ ⟨k, hk⟩) obsMask yObs μ₀ hτ hm hΛ
      infer_instance
    · rw [fcsPrefixKernel_succ_of_le σ obsMask yObs μ₀ τ m Λ (not_lt.mp hk)]; exact ih

theorem invariant_fcsPrefixKernel {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) (k : ℕ) :
    (fcsPrefixKernel σ obsMask yObs μ₀ τ m Λ k).Invariant
      (jmMissingPredictive obsMask yObs μ₀ τ m Λ) := by
  induction k with
  | zero => rw [fcsPrefixKernel_zero]; exact Measure.id_comp
  | succ k ih =>
    by_cases hk : k < q + 1
    · rw [fcsPrefixKernel_succ_of_lt σ obsMask yObs μ₀ τ m Λ hk]
      exact (invariant_fcsColumnStepKernel (σ ⟨k, hk⟩) obsMask yObs μ₀ hτ hm hΛ).comp ih
    · rw [fcsPrefixKernel_succ_of_le σ obsMask yObs μ₀ τ m Λ (not_lt.mp hk)]; exact ih

/-- Full-sweep FCS Markov transition kernel visiting all `q + 1` variables in permutation order
`σ 0, σ 1, ..., σ q`. -/
def fcsSweepKernel {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    Kernel (MissingCoord obsMask → ℝ) (MissingCoord obsMask → ℝ) :=
  fcsPrefixKernel σ obsMask yObs μ₀ τ m Λ (q + 1)

theorem fcsSweepKernel_def {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    fcsSweepKernel σ obsMask yObs μ₀ τ m Λ =
      fcsPrefixKernel σ obsMask yObs μ₀ τ m Λ (q + 1) := by unfold fcsSweepKernel; rfl

theorem isMarkovKernel_fcsSweepKernel {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    IsMarkovKernel (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ) :=
  isMarkovKernel_fcsPrefixKernel σ obsMask yObs μ₀ hτ hm hΛ (q + 1)

theorem invariant_fcsSweepKernel {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ).Invariant
      (jmMissingPredictive obsMask yObs μ₀ τ m Λ) :=
  invariant_fcsPrefixKernel σ obsMask yObs μ₀ hτ hm hΛ (q + 1)

private lemma fcsPrefixKernel_eq_fcsSequenceKernel_of_le {n q : ℕ}
    (σ : Equiv.Perm (Fin (q + 1))) (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ q + 1),
      fcsPrefixKernel σ obsMask yObs μ₀ τ m Λ k =
        fcsSequenceKernel
          (List.ofFn fun i : Fin k ↦ σ ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
          obsMask yObs μ₀ τ m Λ
  | 0, _ => by simp
  | k + 1, hk => by
    have hk_lt : k < q + 1 := Nat.lt_of_succ_le hk
    rw [fcsPrefixKernel_succ_of_lt σ obsMask yObs μ₀ τ m Λ hk_lt,
      fcsPrefixKernel_eq_fcsSequenceKernel_of_le σ obsMask yObs μ₀ τ m Λ k hk_lt.le,
      List.ofFn_succ', List.concat_eq_append, fcsSequenceKernel_append]
    simp [Fin.last, Fin.castSucc]

theorem fcsSweepKernel_eq_fcsSequenceKernel {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    fcsSweepKernel σ obsMask yObs μ₀ τ m Λ =
      fcsSequenceKernel (List.ofFn σ) obsMask yObs μ₀ τ m Λ := by
  rw [fcsSweepKernel_def,
    fcsPrefixKernel_eq_fcsSequenceKernel_of_le σ obsMask yObs μ₀ τ m Λ (q + 1) le_rfl]

end ArbitraryOrderSweeps

section SweepTransitionDensity

private lemma sweep_apply_symm {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool)
    (z : ∀ r : Fin (q + 1), ColMissingIndex obsMask (σ r) → ℝ)
    (r : Fin (q + 1)) (i : Fin n) (hi : obsMask i (σ r) = false)
    (hi' : obsMask i (σ (σ.symm (σ r))) = false) :
    z (σ.symm (σ r)) ⟨i, hi'⟩ = z r ⟨i, hi⟩ := by
  have h : ∀ r' : Fin (q + 1), r' = r → ∀ h' : obsMask i (σ r') = false,
      z r' ⟨i, h'⟩ = z r ⟨i, hi⟩ := by
    rintro r' rfl h'
    rfl
  exact h (σ.symm (σ r)) (σ.symm_apply_apply r) hi'

/-- Measurable equivalence splitting missing values `yMis : MissingCoord obsMask → ℝ` into
column-by-column blocks `(ColMissingIndex obsMask (σ r) → ℝ)` ordered by `σ`. -/
def sweepPiMeasurableEquiv {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) :
    (MissingCoord obsMask → ℝ) ≃ᵐ
      (∀ r : Fin (q + 1), ColMissingIndex obsMask (σ r) → ℝ) where
  toFun yMis r i := yMis ⟨(i.1, σ r), i.2⟩
  invFun z c := z (σ.symm c.1.2) ⟨c.1.1, by rw [Equiv.apply_symm_apply]; exact c.2⟩
  left_inv yMis := by
    funext ⟨⟨i, c⟩, hc⟩
    dsimp only
    congr 1
    exact Subtype.ext (Prod.ext rfl (σ.apply_symm_apply c))
  right_inv z := by
    funext r ⟨i, hi⟩
    exact sweep_apply_symm σ obsMask z r i hi _
  measurable_toFun :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun c ↦ ?_
    exact (measurable_pi_apply (⟨c.1.1, by
      rw [Equiv.apply_symm_apply]; exact c.2⟩ : ColMissingIndex obsMask (σ (σ.symm c.1.2)))).comp
      (measurable_pi_apply (σ.symm c.1.2))

@[simp]
theorem sweepPiMeasurableEquiv_apply {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yMis : MissingCoord obsMask → ℝ)
    (r : Fin (q + 1)) (i : ColMissingIndex obsMask (σ r)) :
    sweepPiMeasurableEquiv σ obsMask yMis r i = yMis ⟨(i.1, σ r), i.2⟩ := by
  unfold sweepPiMeasurableEquiv; rfl

@[simp]
theorem sweepPiMeasurableEquiv_symm_apply {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool)
    (z : ∀ r : Fin (q + 1), ColMissingIndex obsMask (σ r) → ℝ)
    (c : MissingCoord obsMask) :
    (sweepPiMeasurableEquiv σ obsMask).symm z c =
      z (σ.symm c.1.2) ⟨c.1.1, by rw [Equiv.apply_symm_apply]; exact c.2⟩ := by
  unfold sweepPiMeasurableEquiv; rfl

theorem measurePreserving_sweepPiMeasurableEquiv {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) :
    MeasurePreserving (sweepPiMeasurableEquiv σ obsMask) volume volume := by
  let f : MissingCoord obsMask → Fin (q + 1) := fun c ↦ σ.symm c.1.2
  let e_r (r : Fin (q + 1)) :
      {c : MissingCoord obsMask // f c = r} ≃ ColMissingIndex obsMask (σ r) :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨c.1.1, by
        have h : σ (σ.symm c.1.2) = σ r := congrArg σ hc
        rw [Equiv.apply_symm_apply] at h; rw [← h]; exact c.2⟩
      invFun := fun i ↦ ⟨⟨(i.1, σ r), i.2⟩, σ.symm_apply_apply r⟩
      left_inv := fun ⟨⟨⟨i, c⟩, hc⟩, hcr⟩ ↦ by
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        have h : σ (σ.symm c) = σ r := congrArg σ hcr
        rw [Equiv.apply_symm_apply] at h; exact h.symm
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let g (r : Fin (q + 1)) :
      (∀ _ : {c : MissingCoord obsMask // f c = r}, ℝ) →
        (ColMissingIndex obsMask (σ r) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (e_r r)
  have hg' (r : Fin (q + 1)) :
      MeasurePreserving (g r)
        (Measure.pi fun _ : {c : MissingCoord obsMask // f c = r} ↦ (volume : Measure ℝ))
        (volume : Measure (ColMissingIndex obsMask (σ r) → ℝ)) := by
    simpa [volume_pi] using volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (e_r r)
  have hfib := TauCeti.measurePreserving_pi_fiberwise f (fun _ ↦ (volume : Measure ℝ))
    (fun r ↦ (volume : Measure (ColMissingIndex obsMask (σ r) → ℝ))) hg'
  have hfun : (fun (x : MissingCoord obsMask → ℝ) (r : Fin (q + 1)) ↦
      g r fun i ↦ x i.1) = ⇑(sweepPiMeasurableEquiv σ obsMask) := by
    funext x r i
    calc g r (fun j ↦ x j.1) i
        = g r (fun j ↦ x j.1) ((e_r r) ((e_r r).symm i)) := by rw [(e_r r).apply_symm_apply]
      _ = x ((e_r r).symm i).1 :=
          MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) (e_r r)
            (fun j ↦ x j.1) ((e_r r).symm i)
      _ = sweepPiMeasurableEquiv σ obsMask x r i := by rw [sweepPiMeasurableEquiv_apply]; rfl
  rw [hfun] at hfib; simpa [volume_pi] using hfib

/-- Splices missing entries at sweep prefix `k`: coordinates `c` visited strictly before step `k`
(`(σ.symm c.1.2 : ℕ) < k`) are read from `y`, and all remaining coordinates from `x`. -/
def sweepSplice {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (k : ℕ)
    (x y : MissingCoord obsMask → ℝ) : MissingCoord obsMask → ℝ :=
  fun c ↦ if (σ.symm c.1.2 : ℕ) < k then y c else x c

theorem sweepSplice_def {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (k : ℕ)
    (x y : MissingCoord obsMask → ℝ) :
    sweepSplice σ obsMask k x y =
      fun c ↦ if (σ.symm c.1.2 : ℕ) < k then y c else x c := by unfold sweepSplice; rfl

@[simp]
theorem sweepSplice_apply {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (k : ℕ)
    (x y : MissingCoord obsMask → ℝ) (c : MissingCoord obsMask) :
    sweepSplice σ obsMask k x y c =
      if (σ.symm c.1.2 : ℕ) < k then y c else x c := by unfold sweepSplice; rfl

@[simp]
theorem sweepSplice_zero {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (x y : MissingCoord obsMask → ℝ) :
    sweepSplice σ obsMask 0 x y = x := by ext c; simp

@[simp]
theorem sweepSplice_of_ge {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) {k : ℕ} (hk : q + 1 ≤ k)
    (x y : MissingCoord obsMask → ℝ) :
    sweepSplice σ obsMask k x y = y := by
  ext c; simp [lt_of_lt_of_le (σ.symm c.1.2).isLt hk]

@[fun_prop]
theorem measurable_sweepSplice_right {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (k : ℕ) (x : MissingCoord obsMask → ℝ) :
    Measurable (sweepSplice σ obsMask k x) := by
  refine measurable_pi_iff.mpr fun c ↦ ?_
  by_cases h : (σ.symm c.1.2 : ℕ) < k
  · simp only [sweepSplice_apply, h, ↓reduceIte]; exact measurable_pi_apply c
  · simp only [sweepSplice_apply, h, ↓reduceIte]; exact measurable_const

@[fun_prop]
theorem measurable_uncurry_sweepSplice {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (k : ℕ) :
    Measurable fun p : (MissingCoord obsMask → ℝ) × (MissingCoord obsMask → ℝ) ↦
      sweepSplice σ obsMask k p.1 p.2 := by
  refine measurable_pi_iff.mpr fun c ↦ ?_
  by_cases h : (σ.symm c.1.2 : ℕ) < k
  · simp only [sweepSplice_apply, h, ↓reduceIte]
    exact (measurable_pi_apply c).comp measurable_snd
  · simp only [sweepSplice_apply, h, ↓reduceIte]
    exact (measurable_pi_apply c).comp measurable_fst

/-- Full-conditional Lebesgue density of `jmMissingDensity` on column `j` evaluated at `yMis`. -/
def fcsCondDensity {n q : ℕ} (j : Fin (q + 1)) (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (yMis : MissingCoord obsMask → ℝ) : ℝ≥0∞ :=
  (∫⁻ z : ColMissingIndex obsMask j → ℝ,
      jmMissingDensity obsMask yObs μ₀ τ m Λ
        ((colSplitMeasurableEquiv j obsMask).symm
          (z, (colSplitMeasurableEquiv j obsMask yMis).2)) ∂volume)⁻¹ *
    jmMissingDensity obsMask yObs μ₀ τ m Λ yMis

theorem fcsCondDensity_def {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (yMis : MissingCoord obsMask → ℝ) :
    fcsCondDensity j obsMask yObs μ₀ τ m Λ yMis =
      (∫⁻ z : ColMissingIndex obsMask j → ℝ,
          jmMissingDensity obsMask yObs μ₀ τ m Λ
            ((colSplitMeasurableEquiv j obsMask).symm
              (z, (colSplitMeasurableEquiv j obsMask yMis).2)) ∂volume)⁻¹ *
        jmMissingDensity obsMask yObs μ₀ τ m Λ yMis := by unfold fcsCondDensity; rfl

@[fun_prop]
theorem measurable_fcsCondDensity {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    Measurable (fcsCondDensity j obsMask yObs μ₀ τ m Λ) := by
  have hunc : Measurable fun p : (MissingCoord obsMask → ℝ) ×
      (ColMissingIndex obsMask j → ℝ) ↦
      jmMissingDensity obsMask yObs μ₀ τ m Λ
        ((colSplitMeasurableEquiv j obsMask).symm
          (p.2, (colSplitMeasurableEquiv j obsMask p.1).2)) :=
    (measurable_jmMissingDensity obsMask yObs μ₀ τ m Λ).comp
      ((colSplitMeasurableEquiv j obsMask).symm.measurable.comp
        (measurable_snd.prodMk
          (measurable_snd.comp ((colSplitMeasurableEquiv j obsMask).measurable.comp
            measurable_fst))))
  exact hunc.lintegral_prod_right'.inv.mul (measurable_jmMissingDensity obsMask yObs μ₀ τ m Λ)

theorem fcsCondDensity_pos {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (yMis : MissingCoord obsMask → ℝ) :
    0 < fcsCondDensity j obsMask yObs μ₀ τ m Λ yMis := by
  rw [fcsCondDensity_def]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ?_)
    (jmMissingDensity_pos obsMask yObs μ₀ hτ hm hΛ yMis).ne'
  exact (fcsColumnRawKernel_slice_const_lt_top j obsMask yObs μ₀ hτ hm hΛ _).ne

theorem fcsCondDensity_lt_top {n q : ℕ} (j : Fin (q + 1))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (yMis : MissingCoord obsMask → ℝ) :
    fcsCondDensity j obsMask yObs μ₀ τ m Λ yMis < ⊤ := by
  rw [fcsCondDensity_def]
  refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr ?_)
    (jmMissingDensity_ne_top obsMask yObs μ₀ hτ hm hΛ yMis).lt_top
  exact fcsColumnRawKernel_slice_const_pos j obsMask yObs μ₀ hτ hm hΛ _

/-- Exact Lebesgue transition kernel density `p_σ(x, y)` of one full FCS sweep in order `σ`. -/
def fcsSweepDensity {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (x y : MissingCoord obsMask → ℝ) : ℝ≥0∞ :=
  ∏ r : Fin (q + 1),
    fcsCondDensity (σ r) obsMask yObs μ₀ τ m Λ
      (sweepSplice σ obsMask ((r : ℕ) + 1) x y)

theorem fcsSweepDensity_def {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (x y : MissingCoord obsMask → ℝ) :
    fcsSweepDensity σ obsMask yObs μ₀ τ m Λ x y =
      ∏ r : Fin (q + 1),
        fcsCondDensity (σ r) obsMask yObs μ₀ τ m Λ
          (sweepSplice σ obsMask ((r : ℕ) + 1) x y) := by unfold fcsSweepDensity; rfl

@[fun_prop]
theorem measurable_fcsSweepDensity {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (x : MissingCoord obsMask → ℝ) :
    Measurable (fcsSweepDensity σ obsMask yObs μ₀ τ m Λ x) :=
  Finset.measurable_prod Finset.univ fun r _ ↦
    (measurable_fcsCondDensity (σ r) obsMask yObs μ₀ τ m Λ).comp
      (measurable_sweepSplice_right σ obsMask ((r : ℕ) + 1) x)

theorem measurable_uncurry_fcsSweepDensity {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    Measurable (Function.uncurry (fcsSweepDensity σ obsMask yObs μ₀ τ m Λ)) :=
  Finset.measurable_prod Finset.univ fun r _ ↦
    (measurable_fcsCondDensity (σ r) obsMask yObs μ₀ τ m Λ).comp
      (measurable_uncurry_sweepSplice σ obsMask ((r : ℕ) + 1))

theorem fcsSweepDensity_pos {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (x y : MissingCoord obsMask → ℝ) :
    0 < fcsSweepDensity σ obsMask yObs μ₀ τ m Λ x y := by
  rw [fcsSweepDensity_def, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro r _
  exact (fcsCondDensity_pos (σ r) obsMask yObs μ₀ hτ hm hΛ _).ne'

theorem fcsSweepDensity_lt_top {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (x y : MissingCoord obsMask → ℝ) :
    fcsSweepDensity σ obsMask yObs μ₀ τ m Λ x y < ⊤ := by
  rw [fcsSweepDensity_def]
  exact ENNReal.prod_lt_top fun r _ ↦
    fcsCondDensity_lt_top (σ r) obsMask yObs μ₀ hτ hm hΛ _

private def prefixFactorMeasure {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (x : MissingCoord obsMask → ℝ) (k : ℕ)
    (r : Fin (q + 1)) : Measure (ColMissingIndex obsMask (σ r) → ℝ) :=
  if (r : ℕ) < k then volume else Measure.dirac (sweepPiMeasurableEquiv σ obsMask x r)

private instance instSigmaFinitePrefixFactorMeasure {n q : ℕ}
    (σ : Equiv.Perm (Fin (q + 1))) (obsMask : Fin n → Fin (q + 1) → Bool)
    (x : MissingCoord obsMask → ℝ) (k : ℕ) (r : Fin (q + 1)) :
    SigmaFinite (prefixFactorMeasure σ obsMask x k r) := by
  dsimp only [prefixFactorMeasure]; split_ifs <;> infer_instance

private def prefixDensity {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (k : ℕ)
    (x y : MissingCoord obsMask → ℝ) : ℝ≥0∞ :=
  ∏ r : Fin (q + 1),
    if (r : ℕ) < k then
      fcsCondDensity (σ r) obsMask yObs μ₀ τ m Λ
        (sweepSplice σ obsMask ((r : ℕ) + 1) x y)
    else 1

private lemma measurable_prefixDensity {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (k : ℕ)
    (x : MissingCoord obsMask → ℝ) :
    Measurable (prefixDensity σ obsMask yObs μ₀ τ m Λ k x) := by
  refine Finset.measurable_prod Finset.univ fun r _ ↦ ?_
  by_cases hr : (r : ℕ) < k
  · simp only [hr, ↓reduceIte]
    exact (measurable_fcsCondDensity (σ r) obsMask yObs μ₀ τ m Λ).comp
      (measurable_sweepSplice_right σ obsMask ((r : ℕ) + 1) x)
  · simp only [hr, ↓reduceIte]; exact measurable_const

private lemma other_eq_of_piSplitAt_symm {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (r₀ : Fin (q + 1))
    (yCol : ColMissingIndex obsMask (σ r₀) → ℝ)
    (w : ∀ s : {r : Fin (q + 1) // r ≠ r₀}, ColMissingIndex obsMask (σ s.1) → ℝ) :
    (colSplitMeasurableEquiv (σ r₀) obsMask
        ((sweepPiMeasurableEquiv σ obsMask).symm
          ((Equiv.piSplitAt r₀ (fun r ↦ ColMissingIndex obsMask (σ r) → ℝ)).symm
            (yCol, w)))).2 =
      fun c : OtherMissingCoord obsMask (σ r₀) ↦
        w ⟨σ.symm c.1.2, fun h ↦ c.2.2 ((Equiv.symm_apply_eq σ).mp h)⟩
          ⟨c.1.1, by rw [Equiv.apply_symm_apply]; exact c.2.1⟩ := by
  funext c
  rw [colSplitMeasurableEquiv_snd_apply, sweepPiMeasurableEquiv_symm_apply]
  have hne : σ.symm c.1.2 ≠ r₀ := fun h ↦ c.2.2 ((Equiv.symm_apply_eq σ).mp h)
  rw [Equiv.piSplitAt_symm_apply, dite_eq_right hne]

private lemma piSplitAt_symm_eq_colSplit {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (r₀ : Fin (q + 1))
    (yCol' yCol : ColMissingIndex obsMask (σ r₀) → ℝ)
    (w : ∀ s : {r : Fin (q + 1) // r ≠ r₀}, ColMissingIndex obsMask (σ s.1) → ℝ) :
    sweepPiMeasurableEquiv σ obsMask
        ((colSplitMeasurableEquiv (σ r₀) obsMask).symm
          (yCol', (colSplitMeasurableEquiv (σ r₀) obsMask
            ((sweepPiMeasurableEquiv σ obsMask).symm
              ((Equiv.piSplitAt r₀ (fun r ↦ ColMissingIndex obsMask (σ r) → ℝ)).symm
                (yCol, w)))).2)) =
      (Equiv.piSplitAt r₀ (fun r ↦ ColMissingIndex obsMask (σ r) → ℝ)).symm (yCol', w) := by
  let w_ext : ∀ r : Fin (q + 1), ColMissingIndex obsMask (σ r) → ℝ :=
    fun r i ↦ if h : r = r₀ then 0 else w ⟨r, h⟩ i
  funext r i
  rw [sweepPiMeasurableEquiv_apply]
  by_cases hr : r = r₀
  · subst hr
    rw [colSplitMeasurableEquiv_symm_of_eq (σ r) obsMask _ _ rfl, Equiv.piSplitAt_symm_apply]
    simp
  · have hσ : σ r ≠ σ r₀ := σ.injective.ne hr
    rw [colSplitMeasurableEquiv_symm_of_ne (σ r₀) obsMask _ _ hσ,
      other_eq_of_piSplitAt_symm σ obsMask r₀ yCol w, Equiv.piSplitAt_symm_apply,
      dite_eq_right hr]
    have hsw := sweep_apply_symm σ obsMask w_ext r i.1 i.2
      (by rw [Equiv.apply_symm_apply]; exact i.2)
    have hne1 : σ.symm (σ r) ≠ r₀ := by rwa [Equiv.symm_apply_apply]
    dsimp only [w_ext] at hsw
    rwa [dite_eq_right hne1, dite_eq_right hr] at hsw

private lemma measurable_piSplitAt_symm {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (i₀ : ι) :
    Measurable (Equiv.piSplitAt i₀ α).symm := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i = i₀
  · subst hi; simpa [Equiv.piSplitAt_symm_apply] using measurable_fst
  · have heq : (fun p : α i₀ × (∀ j : {j // j ≠ i₀}, α j) ↦
        (Equiv.piSplitAt i₀ α).symm p i) = fun p ↦ p.2 ⟨i, hi⟩ := by
      funext p; simp [Equiv.piSplitAt_symm_apply, hi]
    rw [heq]; exact (measurable_pi_apply (⟨i, hi⟩ : {j // j ≠ i₀})).comp measurable_snd

private lemma ae_pi_dirac_of_not_lt {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (x : MissingCoord obsMask → ℝ)
    {k : ℕ} (hk : k < q + 1) :
    let r₀ : Fin (q + 1) := ⟨k, hk⟩
    ∀ᵐ w ∂(Measure.pi fun s : {r : Fin (q + 1) // r ≠ r₀} ↦
        prefixFactorMeasure σ obsMask x k s.1),
      ∀ s : {r : Fin (q + 1) // r ≠ r₀}, ¬ (s.1 : ℕ) < k →
        w s = sweepPiMeasurableEquiv σ obsMask x s.1 := by
  intro r₀; rw [ae_all_iff]; intro s
  by_cases hlt : (s.1 : ℕ) < k
  · exact ae_of_all _ fun _ h ↦ absurd hlt h
  · let a := sweepPiMeasurableEquiv σ obsMask x s.1
    have hset :
        {w : ∀ s' : {r : Fin (q + 1) // r ≠ r₀}, ColMissingIndex obsMask (σ s'.1) → ℝ |
          ¬ (¬ (s.1 : ℕ) < k → w s = a)} =
        Set.univ.pi (Function.update
          (fun s' ↦ (Set.univ : Set (ColMissingIndex obsMask (σ s'.1) → ℝ)))
          s ({a}ᶜ : Set (ColMissingIndex obsMask (σ s.1) → ℝ))) := by
      ext w
      simp only [Set.mem_ofPred_eq, hlt, not_false_eq_true, true_imp_iff, Set.mem_pi,
        Set.mem_univ]
      refine ⟨fun hne t ↦ ?_, fun h ↦ by simpa [Function.update_self] using h s⟩
      by_cases ht : t = s
      · subst ht; simpa [Function.update_self] using hne
      · simp [Function.update_of_ne ht]
    rw [ae_iff, hset, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    rw [Function.update_self, prefixFactorMeasure, ite_eq_right hlt,
      Measure.dirac_apply' _ (measurableSet_singleton a).compl]
    dsimp only [a]
    simp

private lemma prefixDensity_succ_eq_mul_of_ae {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (x : MissingCoord obsMask → ℝ)
    {k : ℕ} (hk : k < q + 1) (yCol' : ColMissingIndex obsMask (σ ⟨k, hk⟩) → ℝ)
    (w : ∀ s : {r : Fin (q + 1) // r ≠ ⟨k, hk⟩}, ColMissingIndex obsMask (σ s.1) → ℝ)
    (hw : ∀ s : {r : Fin (q + 1) // r ≠ ⟨k, hk⟩}, ¬ (s.1 : ℕ) < k →
      w s = sweepPiMeasurableEquiv σ obsMask x s.1) :
    let e := sweepPiMeasurableEquiv σ obsMask
    let r₀ : Fin (q + 1) := ⟨k, hk⟩
    let φ := Equiv.piSplitAt r₀ (fun r ↦ ColMissingIndex obsMask (σ r) → ℝ)
    let z := φ.symm (yCol', w)
    prefixDensity σ obsMask yObs μ₀ τ m Λ (k + 1) x (e.symm z) =
      prefixDensity σ obsMask yObs μ₀ τ m Λ k x (e.symm z) *
        fcsCondDensity (σ r₀) obsMask yObs μ₀ τ m Λ (e.symm z) := by
  intro e r₀ φ z
  have hsplice : sweepSplice σ obsMask (k + 1) x (e.symm z) = e.symm z := by
    ext c; rw [sweepSplice_apply]
    by_cases hlt : (σ.symm c.1.2 : ℕ) < k + 1
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right hlt]
      have hne_r0 : σ.symm c.1.2 ≠ r₀ := fun h ↦
        hlt (by simpa [r₀] using Nat.lt_succ_of_le (congrArg Fin.val h).le)
      have hz_eq : z (σ.symm c.1.2) = e x (σ.symm c.1.2) := by
        dsimp only [z, φ]
        rw [Equiv.piSplitAt_symm_apply, dite_eq_right hne_r0]
        exact hw ⟨σ.symm c.1.2, hne_r0⟩ (fun h ↦ hlt (Nat.lt_succ_of_lt h))
      symm; rw [sweepPiMeasurableEquiv_symm_apply, hz_eq, sweepPiMeasurableEquiv_apply]
      congr 1; exact Subtype.ext (Prod.ext rfl (σ.apply_symm_apply c.1.2))
  dsimp only [prefixDensity]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
    ite_eq_left (Nat.lt_succ_self k), ite_eq_right (Nat.lt_irrefl k), one_mul,
    show (r₀ : ℕ) + 1 = k + 1 from rfl, hsplice]
  have hrest : (∏ r ∈ Finset.univ.erase r₀,
      if (r : ℕ) < k + 1 then
        fcsCondDensity (σ r) obsMask yObs μ₀ τ m Λ
          (sweepSplice σ obsMask ((r : ℕ) + 1) x (e.symm z))
      else 1) =
      ∏ r ∈ Finset.univ.erase r₀,
        if (r : ℕ) < k then
          fcsCondDensity (σ r) obsMask yObs μ₀ τ m Λ
            (sweepSplice σ obsMask ((r : ℕ) + 1) x (e.symm z))
        else 1 := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hne : (r : ℕ) ≠ k := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
    have hiff : (r : ℕ) < k + 1 ↔ (r : ℕ) < k :=
      Nat.lt_succ_iff_lt_or_eq.trans ⟨fun h ↦ h.resolve_right hne, Or.inl⟩
    simp_rw [hiff]
  rw [hrest, mul_comm]

private lemma map_fcsPrefixKernel_eq {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (x : MissingCoord obsMask → ℝ) :
    ∀ (k : ℕ), k ≤ q + 1 →
      (fcsPrefixKernel σ obsMask yObs μ₀ τ m Λ k x).map (sweepPiMeasurableEquiv σ obsMask) =
        (Measure.pi (prefixFactorMeasure σ obsMask x k)).withDensity
          (fun z ↦ prefixDensity σ obsMask yObs μ₀ τ m Λ k x
            ((sweepPiMeasurableEquiv σ obsMask).symm z))
  | 0, _ => by
    let e := sweepPiMeasurableEquiv σ obsMask
    have hD0 : (fun z ↦ prefixDensity σ obsMask yObs μ₀ τ m Λ 0 x (e.symm z)) = 1 :=
      funext fun z ↦ by simp [prefixDensity]
    rw [fcsPrefixKernel_zero, Kernel.id_apply, hD0, withDensity_one,
      Measure.map_dirac' e.measurable x]
    refine Measure.ext_pi fun s hs ↦ ?_
    rw [Measure.pi_pi]
    by_cases hmem : ∀ r : Fin (q + 1), e x r ∈ s r
    · have hmem_pi : e x ∈ Set.univ.pi s := fun r _ ↦ hmem r
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs),
        Set.indicator_of_mem hmem_pi, Pi.one_apply]
      symm
      refine Finset.prod_eq_one fun r _ ↦ ?_
      have hmem_r : sweepPiMeasurableEquiv σ obsMask x r ∈ s r := hmem r
      rw [prefixFactorMeasure, ite_eq_right (Nat.not_lt_zero _),
        Measure.dirac_apply' _ (hs r), Set.indicator_of_mem hmem_r, Pi.one_apply]
    · push Not at hmem
      rcases hmem with ⟨r₀, hr₀⟩
      have hnot : e x ∉ Set.univ.pi s := fun h ↦ hr₀ (h r₀ (Set.mem_univ r₀))
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs),
        Set.indicator_of_notMem hnot]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      have hr₀' : sweepPiMeasurableEquiv σ obsMask x r₀ ∉ s r₀ := hr₀
      rw [prefixFactorMeasure, ite_eq_right (Nat.not_lt_zero _),
        Measure.dirac_apply' _ (hs r₀), Set.indicator_of_notMem hr₀']
  | k + 1, hk => by
    let e := sweepPiMeasurableEquiv σ obsMask
    have hk_lt : k < q + 1 := Nat.lt_of_succ_le hk
    let r₀ : Fin (q + 1) := ⟨k, hk_lt⟩
    let j : Fin (q + 1) := σ r₀
    have ih : (fcsPrefixKernel σ obsMask yObs μ₀ τ m Λ k x).map e =
        (Measure.pi (prefixFactorMeasure σ obsMask x k)).withDensity
          (fun z ↦ prefixDensity σ obsMask yObs μ₀ τ m Λ k x (e.symm z)) :=
      map_fcsPrefixKernel_eq σ obsMask yObs μ₀ hτ hm hΛ x k hk_lt.le
    let φ := Equiv.piSplitAt r₀ (fun r ↦ ColMissingIndex obsMask (σ r) → ℝ)
    have hφ_mp_k : MeasurePreserving φ
        (Measure.pi (prefixFactorMeasure σ obsMask x k))
        ((prefixFactorMeasure σ obsMask x k r₀).prod
          (Measure.pi fun s : {r : Fin (q + 1) // r ≠ r₀} ↦
            prefixFactorMeasure σ obsMask x k s.1)) :=
      TauCeti.measurePreserving_piSplitAt (prefixFactorMeasure σ obsMask x k) r₀
    have hφ_mp_k1 : MeasurePreserving φ
        (Measure.pi (prefixFactorMeasure σ obsMask x (k + 1)))
        ((prefixFactorMeasure σ obsMask x (k + 1) r₀).prod
          (Measure.pi fun s : {r : Fin (q + 1) // r ≠ r₀} ↦
            prefixFactorMeasure σ obsMask x (k + 1) s.1)) :=
      TauCeti.measurePreserving_piSplitAt (prefixFactorMeasure σ obsMask x (k + 1)) r₀
    have hφ_symm : Measurable φ.symm := measurable_piSplitAt_symm r₀
    have hfactor_r0_k : prefixFactorMeasure σ obsMask x k r₀ = Measure.dirac (e x r₀) := by
      dsimp only [prefixFactorMeasure, r₀]; rw [ite_eq_right (Nat.lt_irrefl k)]
    have hfactor_r0_k1 : prefixFactorMeasure σ obsMask x (k + 1) r₀ = volume := by
      simp [prefixFactorMeasure, r₀]
    have hfactor_ne (s : {r : Fin (q + 1) // r ≠ r₀}) :
        prefixFactorMeasure σ obsMask x (k + 1) s.1 =
          prefixFactorMeasure σ obsMask x k s.1 := by
      have hne : (s.1 : ℕ) ≠ k := fun h ↦ s.2 (Fin.ext h)
      have hiff : (s.1 : ℕ) < k + 1 ↔ (s.1 : ℕ) < k :=
        Nat.lt_succ_iff_lt_or_eq.trans ⟨fun h ↦ h.resolve_right hne, Or.inl⟩
      simp [prefixFactorMeasure, hiff]
    let ν_other : Measure (∀ s : {r : Fin (q + 1) // r ≠ r₀},
        ColMissingIndex obsMask (σ s.1) → ℝ) :=
      Measure.pi fun s ↦ prefixFactorMeasure σ obsMask x k s.1
    have hν_eq : (Measure.pi fun s : {r : Fin (q + 1) // r ≠ r₀} ↦
        prefixFactorMeasure σ obsMask x (k + 1) s.1) = ν_other :=
      congr_arg Measure.pi (funext hfactor_ne)
    have : IsMarkovKernel (fcsPrefixKernel σ obsMask yObs μ₀ τ m Λ k) :=
      isMarkovKernel_fcsPrefixKernel σ obsMask yObs μ₀ hτ hm hΛ k
    have : IsMarkovKernel (fcsColumnStepKernel j obsMask yObs μ₀ τ m Λ) :=
      isMarkovKernel_fcsColumnStepKernel j obsMask yObs μ₀ hτ hm hΛ
    have hD_meas := measurable_prefixDensity σ obsMask yObs μ₀ τ m Λ k x
    have hD1_meas := measurable_prefixDensity σ obsMask yObs μ₀ τ m Λ (k + 1) x
    ext A hA
    rw [fcsPrefixKernel_succ_of_lt σ obsMask yObs μ₀ τ m Λ hk_lt,
      Kernel.comp_apply, Measure.map_apply e.measurable hA,
      Measure.bind_apply (e.measurable hA) (Kernel.measurable _).aemeasurable]
    have hker_meas : Measurable fun z : (∀ r, ColMissingIndex obsMask (σ r) → ℝ) ↦
        fcsColumnStepKernel j obsMask yObs μ₀ τ m Λ (e.symm z) (e ⁻¹' A) :=
      (Kernel.measurable_coe _ (e.measurable hA)).comp e.symm.measurable
    have hch1 : (∫⁻ yMis, fcsColumnStepKernel j obsMask yObs μ₀ τ m Λ yMis (e ⁻¹' A)
          ∂(fcsPrefixKernel σ obsMask yObs μ₀ τ m Λ k x)) =
        ∫⁻ z, prefixDensity σ obsMask yObs μ₀ τ m Λ k x (e.symm z) *
          fcsColumnStepKernel j obsMask yObs μ₀ τ m Λ (e.symm z) (e ⁻¹' A)
          ∂(Measure.pi (prefixFactorMeasure σ obsMask x k)) := by
      have hmap := lintegral_map hker_meas e.measurable
        (μ := fcsPrefixKernel σ obsMask yObs μ₀ τ m Λ k x)
      simp_rw [e.symm_apply_apply] at hmap
      rw [← hmap, ih]
      exact lintegral_withDensity_eq_lintegral_mul₀
        (hD_meas.comp e.symm.measurable).aemeasurable hker_meas.aemeasurable
    have hprod_meas : Measurable fun p : (ColMissingIndex obsMask j → ℝ) ×
        (∀ s : {r : Fin (q + 1) // r ≠ r₀}, ColMissingIndex obsMask (σ s.1) → ℝ) ↦
        prefixDensity σ obsMask yObs μ₀ τ m Λ k x (e.symm (φ.symm p)) *
          fcsColumnStepKernel j obsMask yObs μ₀ τ m Λ (e.symm (φ.symm p)) (e ⁻¹' A) :=
      ((hD_meas.comp e.symm.measurable).mul hker_meas).comp hφ_symm
    have hch2 : (∫⁻ z, prefixDensity σ obsMask yObs μ₀ τ m Λ k x (e.symm z) *
          fcsColumnStepKernel j obsMask yObs μ₀ τ m Λ (e.symm z) (e ⁻¹' A)
          ∂(Measure.pi (prefixFactorMeasure σ obsMask x k))) =
        ∫⁻ w, prefixDensity σ obsMask yObs μ₀ τ m Λ k x (e.symm (φ.symm (e x r₀, w))) *
          fcsColumnStepKernel j obsMask yObs μ₀ τ m Λ
            (e.symm (φ.symm (e x r₀, w))) (e ⁻¹' A) ∂ν_other := by
      have hmap2 := lintegral_map (μ := Measure.pi (prefixFactorMeasure σ obsMask x k))
        hprod_meas hφ_mp_k.measurable
      simp_rw [φ.symm_apply_apply] at hmap2
      rw [← hmap2, hφ_mp_k.map_eq, hfactor_r0_k, lintegral_prod _ hprod_meas.aemeasurable]
      exact lintegral_dirac' (e x r₀) hprod_meas.lintegral_prod_right'
    have hD_indep (yCol' : ColMissingIndex obsMask j → ℝ)
        (w : ∀ s : {r : Fin (q + 1) // r ≠ r₀}, ColMissingIndex obsMask (σ s.1) → ℝ) :
        prefixDensity σ obsMask yObs μ₀ τ m Λ k x (e.symm (φ.symm (e x r₀, w))) =
          prefixDensity σ obsMask yObs μ₀ τ m Λ k x (e.symm (φ.symm (yCol', w))) := by
      dsimp only [prefixDensity]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      by_cases hr : (r : ℕ) < k
      · simp only [hr, ↓reduceIte]; congr 1; ext c; simp only [sweepSplice_apply]
        by_cases hc : (σ.symm c.1.2 : ℕ) < (r : ℕ) + 1
        · simp only [hc, ↓reduceIte, e, sweepPiMeasurableEquiv_symm_apply]
          have hne_r0 : σ.symm c.1.2 ≠ r₀ := fun h ↦ by
            have h' : (r₀ : ℕ) < (r : ℕ) + 1 := h ▸ hc
            dsimp only [r₀] at h'
            omega
          simp [φ, Equiv.piSplitAt_symm_apply, hne_r0]
        · simp only [hc, ↓reduceIte]
      · simp [hr]
    have hstep_w (w : ∀ s : {r : Fin (q + 1) // r ≠ r₀},
        ColMissingIndex obsMask (σ s.1) → ℝ) :
        prefixDensity σ obsMask yObs μ₀ τ m Λ k x (e.symm (φ.symm (e x r₀, w))) *
          fcsColumnStepKernel j obsMask yObs μ₀ τ m Λ
            (e.symm (φ.symm (e x r₀, w))) (e ⁻¹' A) =
          ∫⁻ yCol', A.indicator (fun z ↦ prefixDensity σ obsMask yObs μ₀ τ m Λ k x (e.symm z) *
            fcsCondDensity j obsMask yObs μ₀ τ m Λ (e.symm z)) (φ.symm (yCol', w)) ∂volume := by
      let yMis₀ := e.symm (φ.symm (e x r₀, w))
      let yOther := (colSplitMeasurableEquiv j obsMask yMis₀).2
      have hce (yCol' : ColMissingIndex obsMask j → ℝ) :
          e ((colSplitMeasurableEquiv j obsMask).symm (yCol', yOther)) = φ.symm (yCol', w) := by
        dsimp only [e, φ, yOther, yMis₀, j]
        exact piSplitAt_symm_eq_colSplit σ obsMask r₀ yCol' (e x r₀) w
      have hset_eq : {yCol' : ColMissingIndex obsMask j → ℝ |
          (colSplitMeasurableEquiv j obsMask).symm (yCol', yOther) ∈ e ⁻¹' A} =
          {yCol' | φ.symm (yCol', w) ∈ A} := by
        ext yCol'
        change ((colSplitMeasurableEquiv j obsMask).symm (yCol', yOther) ∈ e ⁻¹' A) ↔
          φ.symm (yCol', w) ∈ A
        rw [Set.mem_preimage, hce yCol']
      have hset_meas : MeasurableSet {yCol' : ColMissingIndex obsMask j → ℝ |
          φ.symm (yCol', w) ∈ A} :=
        (hφ_symm.comp measurable_prodMk_right) hA
      have hce_symm (yCol' : ColMissingIndex obsMask j → ℝ) :
          (colSplitMeasurableEquiv j obsMask).symm (yCol', yOther) =
            e.symm (φ.symm (yCol', w)) :=
        (e.symm_apply_apply _).symm.trans (congrArg e.symm (hce yCol'))
      have hfcs_eq (yCol' : ColMissingIndex obsMask j → ℝ) :
          (∫⁻ z, jmMissingDensity obsMask yObs μ₀ τ m Λ
              ((colSplitMeasurableEquiv j obsMask).symm (z, yOther)) ∂volume)⁻¹ *
            jmMissingDensity obsMask yObs μ₀ τ m Λ
              ((colSplitMeasurableEquiv j obsMask).symm (yCol', yOther)) =
            fcsCondDensity j obsMask yObs μ₀ τ m Λ (e.symm (φ.symm (yCol', w))) := by
        rw [fcsCondDensity_def, ← hce_symm yCol', MeasurableEquiv.apply_symm_apply]
      have hfcs_meas : Measurable fun yCol' : ColMissingIndex obsMask j → ℝ ↦
          fcsCondDensity j obsMask yObs μ₀ τ m Λ (e.symm (φ.symm (yCol', w))) :=
        (measurable_fcsCondDensity j obsMask yObs μ₀ τ m Λ).comp
          (e.symm.measurable.comp (hφ_symm.comp measurable_prodMk_right))
      rw [fcsColumnStepKernel_apply j obsMask yObs μ₀ τ m Λ yMis₀ (e.measurable hA), hset_eq,
        fcsColumnRawKernel_eq_gibbsConditional j obsMask yObs μ₀ hτ hm hΛ yOther,
        withDensity_apply _ hset_meas, ← lintegral_indicator hset_meas]
      simp_rw [hfcs_eq]
      rw [← lintegral_const_mul _ (hfcs_meas.indicator hset_meas)]
      refine lintegral_congr fun yCol' ↦ ?_
      by_cases hy : φ.symm (yCol', w) ∈ A
      · simp [hy, hD_indep yCol' w]
      · simp [hy]
    rw [hch1, hch2]; simp_rw [hstep_w]
    have hrhs_meas : Measurable fun p : (ColMissingIndex obsMask j → ℝ) ×
        (∀ s : {r : Fin (q + 1) // r ≠ r₀}, ColMissingIndex obsMask (σ s.1) → ℝ) ↦
        A.indicator (fun z ↦ prefixDensity σ obsMask yObs μ₀ τ m Λ (k + 1) x (e.symm z))
          (φ.symm p) :=
      ((hD1_meas.comp e.symm.measurable).indicator hA).comp hφ_symm
    have hrhs_eq : ((Measure.pi (prefixFactorMeasure σ obsMask x (k + 1))).withDensity
          (fun z ↦ prefixDensity σ obsMask yObs μ₀ τ m Λ (k + 1) x (e.symm z))) A =
        ∫⁻ w, ∫⁻ yCol', A.indicator (fun z ↦
          prefixDensity σ obsMask yObs μ₀ τ m Λ (k + 1) x (e.symm z)) (φ.symm (yCol', w))
          ∂volume ∂ν_other := by
      rw [withDensity_apply _ hA, ← lintegral_indicator hA]
      have hmap_k1 := lintegral_map (μ := Measure.pi (prefixFactorMeasure σ obsMask x (k + 1)))
        hrhs_meas hφ_mp_k1.measurable
      simp_rw [φ.symm_apply_apply] at hmap_k1
      rw [← hmap_k1, hφ_mp_k1.map_eq, hfactor_r0_k1, hν_eq,
        lintegral_prod_symm _ hrhs_meas.aemeasurable]
    rw [hrhs_eq]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pi_dirac_of_not_lt σ obsMask x hk_lt] with w hw
    refine lintegral_congr fun yCol' ↦ ?_
    by_cases hy : φ.symm (yCol', w) ∈ A
    · simp only [Set.indicator_of_mem hy]
      exact (prefixDensity_succ_eq_mul_of_ae σ obsMask yObs μ₀ τ m Λ x hk_lt yCol' w hw).symm
    · simp [hy]

/-- **Closed-form Lebesgue transition density of one full FCS sweep**: for any variable visit
order `σ : Equiv.Perm (Fin (q + 1))`, `fcsSweepKernel σ ... x` has exact Lebesgue density
`fcsSweepDensity σ ... x` everywhere on `MissingCoord obsMask → ℝ`. -/
theorem fcsSweepKernel_eq_withDensity {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (x : MissingCoord obsMask → ℝ) :
    fcsSweepKernel σ obsMask yObs μ₀ τ m Λ x =
      volume.withDensity (fcsSweepDensity σ obsMask yObs μ₀ τ m Λ x) := by
  have he := measurePreserving_sweepPiMeasurableEquiv σ obsMask
  have hmap := map_fcsPrefixKernel_eq σ obsMask yObs μ₀ hτ hm hΛ x (q + 1) le_rfl
  have hpi : Measure.pi (prefixFactorMeasure σ obsMask x (q + 1)) = volume := by
    have hfac : prefixFactorMeasure σ obsMask x (q + 1) = fun _ ↦ volume :=
      funext fun r ↦ by simp [prefixFactorMeasure, r.isLt]
    rw [hfac, ← volume_pi]
  have hdens : ∀ z, prefixDensity σ obsMask yObs μ₀ τ m Λ (q + 1) x
        ((sweepPiMeasurableEquiv σ obsMask).symm z) =
      fcsSweepDensity σ obsMask yObs μ₀ τ m Λ x
        ((sweepPiMeasurableEquiv σ obsMask).symm z) := fun z ↦ by
    dsimp only [prefixDensity, fcsSweepDensity]
    exact Finset.prod_congr rfl fun r _ ↦ by simp [r.isLt]
  rw [← fcsSweepKernel_def, hpi] at hmap
  simp_rw [hdens] at hmap
  have hmap_symm := congrArg (Measure.map (sweepPiMeasurableEquiv σ obsMask).symm) hmap
  rw [Measure.map_map (sweepPiMeasurableEquiv σ obsMask).symm.measurable
      (sweepPiMeasurableEquiv σ obsMask).measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id,
    MeasurableEquiv.map_withDensity, he.symm.map_eq] at hmap_symm
  simpa using hmap_symm

end SweepTransitionDensity

section HarrisRecurrenceAndErgodicity

private lemma volume_absolutelyContinuous_jmMissingPredictive {n q : ℕ}
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    (volume : Measure (MissingCoord obsMask → ℝ)) ≪
      jmMissingPredictive obsMask yObs μ₀ τ m Λ := by
  rw [jmMissingPredictive_eq_withDensity obsMask yObs μ₀ hτ hm hΛ]
  exact withDensity_absolutelyContinuous'
    (measurable_jmMissingDensity obsMask yObs μ₀ τ m Λ).aemeasurable
    (ae_of_all _ fun y ↦ (jmMissingDensity_pos obsMask yObs μ₀ hτ hm hΛ y).ne')

/-- Every one-sweep FCS transition kernel `fcsSweepKernel σ ... x` is absolutely continuous with
respect to the joint modeling posterior predictive distribution `jmMissingPredictive`. -/
theorem absolutelyContinuous_fcsSweepKernel {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (x : MissingCoord obsMask → ℝ) :
    fcsSweepKernel σ obsMask yObs μ₀ τ m Λ x ≪
      jmMissingPredictive obsMask yObs μ₀ τ m Λ := by
  rw [fcsSweepKernel_eq_withDensity σ obsMask yObs μ₀ hτ hm hΛ x]
  exact (withDensity_absolutelyContinuous volume _).trans
    (volume_absolutelyContinuous_jmMissingPredictive obsMask yObs μ₀ hτ hm hΛ)

/-- Every full-sweep FCS Markov kernel is irreducible with respect to `jmMissingPredictive`. -/
theorem isIrreducible_fcsSweepKernel {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ).IsIrreducible
      (jmMissingPredictive obsMask yObs μ₀ τ m Λ) := by
  rw [Kernel.isIrreducible_iff]
  intro A _ hjm_pos x
  have hjm_ac : jmMissingPredictive obsMask yObs μ₀ τ m Λ ≪ volume := by
    rw [jmMissingPredictive_eq_withDensity obsMask yObs μ₀ hτ hm hΛ]
    exact withDensity_absolutelyContinuous volume _
  have hvol_pos : 0 < (volume : Measure (MissingCoord obsMask → ℝ)) A :=
    pos_iff_ne_zero.mpr fun h0 ↦ hjm_pos.ne' (hjm_ac h0)
  have hvol_ac : (volume : Measure (MissingCoord obsMask → ℝ)) ≪
      fcsSweepKernel σ obsMask yObs μ₀ τ m Λ x := by
    rw [fcsSweepKernel_eq_withDensity σ obsMask yObs μ₀ hτ hm hΛ x]
    exact withDensity_absolutelyContinuous'
      (measurable_fcsSweepDensity σ obsMask yObs μ₀ τ m Λ x).aemeasurable
      (ae_of_all _ fun y ↦ (fcsSweepDensity_pos σ obsMask yObs μ₀ hτ hm hΛ x y).ne')
  refine ⟨1, ?_⟩
  rw [pow_one]
  exact pos_iff_ne_zero.mpr fun h0 ↦ hvol_pos.ne' (hvol_ac h0)

/-- **Global Harris recurrence of the FCS Markov chain**: for every visit order `σ` on the valid
NIW hyperparameter domain, `fcsSweepKernel σ` is globally `jmMissingPredictive`-Harris
recurrent. -/
theorem isHarrisRecurrent_fcsSweepKernel {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    have : IsMarkovKernel (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ) :=
      isMarkovKernel_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ
    (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ).IsHarrisRecurrent
      (jmMissingPredictive obsMask yObs μ₀ τ m Λ) := by
  have : IsMarkovKernel (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ) :=
    isMarkovKernel_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ
  have : IsProbabilityMeasure (jmMissingPredictive obsMask yObs μ₀ τ m Λ) :=
    isProbabilityMeasure_jmMissingPredictive obsMask yObs μ₀ hτ hm hΛ
  have : Kernel.IsIrreducible (jmMissingPredictive obsMask yObs μ₀ τ m Λ)
      (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ) :=
    isIrreducible_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ
  exact Kernel.isHarrisRecurrent_of_invariant_absolutelyContinuous
    (invariant_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ)
    (absolutelyContinuous_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ)

/-- **Uniqueness of the stationary distribution**: `jmMissingPredictive` is the unique invariant
probability measure of `fcsSweepKernel σ`. -/
theorem unique_invariant_fcsSweepKernel {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    {μ : Measure (MissingCoord obsMask → ℝ)} [IsProbabilityMeasure μ]
    (hμ : (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ).Invariant μ) :
    μ = jmMissingPredictive obsMask yObs μ₀ τ m Λ := by
  have : IsMarkovKernel (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ) :=
    isMarkovKernel_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ
  have : IsProbabilityMeasure (jmMissingPredictive obsMask yObs μ₀ τ m Λ) :=
    isProbabilityMeasure_jmMissingPredictive obsMask yObs μ₀ hτ hm hΛ
  exact (isHarrisRecurrent_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ).eq_of_invariant
    (invariant_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ) hμ

/-- **Ergodicity of the stationary FCS path law**: the shift map on path space is ergodic under
`markovChainLaw (jmMissingPredictive ...) (fcsSweepKernel σ ...)`. -/
theorem ergodic_fcsSweepKernel {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    have : IsMarkovKernel (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ) :=
      isMarkovKernel_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ
    Ergodic (shift (MissingCoord obsMask → ℝ))
      (markovChainLaw (jmMissingPredictive obsMask yObs μ₀ τ m Λ)
        (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ)) := by
  have : IsMarkovKernel (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ) :=
    isMarkovKernel_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ
  have : IsProbabilityMeasure (jmMissingPredictive obsMask yObs μ₀ τ m Λ) :=
    isProbabilityMeasure_jmMissingPredictive obsMask yObs μ₀ hτ hm hΛ
  exact (isHarrisRecurrent_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ).ergodic_shift_markovChainLaw
    (invariant_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ)

/-- **Strong law of large numbers (Harris ergodic theorem) for FCS**: from any initial probability
distribution `μ`, Cesaro averages of any `jmMissingPredictive`-integrable functional `f` converge
almost surely to `∫ y, f y ∂(jmMissingPredictive ...)`. -/
theorem ae_tendsto_cesaro_fcsSweepKernel {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    {f : (MissingCoord obsMask → ℝ) → ℝ}
    (hf : Integrable f (jmMissingPredictive obsMask yObs μ₀ τ m Λ))
    (μ : Measure (MissingCoord obsMask → ℝ)) [IsProbabilityMeasure μ] :
    have : IsMarkovKernel (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ) :=
      isMarkovKernel_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ
    ∀ᵐ ω ∂markovChainLaw μ (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, f (ω t))
        atTop (𝓝 (∫ y, f y ∂(jmMissingPredictive obsMask yObs μ₀ τ m Λ))) := by
  have : IsMarkovKernel (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ) :=
    isMarkovKernel_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ
  have : IsProbabilityMeasure (jmMissingPredictive obsMask yObs μ₀ τ m Λ) :=
    isProbabilityMeasure_jmMissingPredictive obsMask yObs μ₀ hτ hm hΛ
  exact (isHarrisRecurrent_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ).ae_tendsto_cesaro
    (invariant_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ) hf μ

/-- Pointwise-start (Dirac) form of the FCS strong law of large numbers. -/
theorem ae_tendsto_cesaro_fcsSweepKernel_dirac {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    {f : (MissingCoord obsMask → ℝ) → ℝ}
    (hf : Integrable f (jmMissingPredictive obsMask yObs μ₀ τ m Λ))
    (x₀ : MissingCoord obsMask → ℝ) :
    have : IsMarkovKernel (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ) :=
      isMarkovKernel_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x₀) (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, f (ω t))
        atTop (𝓝 (∫ y, f y ∂(jmMissingPredictive obsMask yObs μ₀ τ m Λ))) :=
  ae_tendsto_cesaro_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ hf (Measure.dirac x₀)

end HarrisRecurrenceAndErgodicity

section DoeblinMinorizationAndTVConvergence

/-- Compact unit cube `[-1, 1]^{MissingCoord obsMask}` serving as an accessible Doeblin small set
for the FCS transition kernel. -/
def unitMissingBox {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool) :
    Set (MissingCoord obsMask → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1

theorem unitMissingBox_def {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool) :
    unitMissingBox obsMask = Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1 := by
  unfold unitMissingBox; rfl

theorem measurableSet_unitMissingBox {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool) :
    MeasurableSet (unitMissingBox obsMask) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

theorem isCompact_unitMissingBox {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool) :
    IsCompact (unitMissingBox obsMask) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem zero_mem_unitMissingBox {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool) :
    (0 : MissingCoord obsMask → ℝ) ∈ unitMissingBox obsMask :=
  fun _ _ ↦ ⟨by norm_num, by norm_num⟩

theorem volume_unitMissingBox_pos {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool) :
    0 < (volume : Measure (MissingCoord obsMask → ℝ)) (unitMissingBox obsMask) := by
  rw [unitMissingBox_def, volume_pi, Measure.pi_pi]
  have hvol : (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) = 2 := by rw [Real.volume_Icc]; norm_num
  simp_rw [hvol, Finset.prod_const, Finset.card_univ]
  exact ENNReal.pow_pos two_pos _

theorem volume_unitMissingBox_lt_top {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool) :
    (volume : Measure (MissingCoord obsMask → ℝ)) (unitMissingBox obsMask) < ⊤ := by
  rw [unitMissingBox_def, volume_pi, Measure.pi_pi]
  have hvol : (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) = 2 := by rw [Real.volume_Icc]; norm_num
  simp_rw [hvol, Finset.prod_const, Finset.card_univ]
  exact ENNReal.pow_lt_top ENNReal.ofNat_lt_top

theorem jmMissingPredictive_unitMissingBox_pos {n q : ℕ}
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    0 < jmMissingPredictive obsMask yObs μ₀ τ m Λ (unitMissingBox obsMask) :=
  pos_iff_ne_zero.mpr fun h0 ↦ (volume_unitMissingBox_pos obsMask).ne'
    (volume_absolutelyContinuous_jmMissingPredictive obsMask yObs μ₀ hτ hm hΛ h0)

/-- **One-step Doeblin minorization of `fcsSweepKernel` on `unitMissingBox`**: there exist
`0 < δ ≤ 1` and a probability measure `ν` with `0 < ν (unitMissingBox obsMask)` (namely normalized
Lebesgue measure on `unitMissingBox obsMask`) minorizing `fcsSweepKernel σ` on
`unitMissingBox obsMask`. -/
theorem exists_isSmallSetDoeblinMinorized_fcsSweepKernel {n q : ℕ}
    (σ : Equiv.Perm (Fin (q + 1))) (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1)))
    {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    ∃ (δ : ℝ) (ν : Measure (MissingCoord obsMask → ℝ)),
      0 < δ ∧ δ ≤ 1 ∧ 0 < ν (unitMissingBox obsMask) ∧ IsProbabilityMeasure ν ∧
        IsSmallSetDoeblinMinorized (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ)
          (unitMissingBox obsMask) δ ν := by
  let g : (MissingCoord obsMask → ℝ) → ℝ := fun yMis ↦
    niwMarginalLikelihoodReal μ₀ τ m Λ (completeDataMatrix obsMask yObs yMis)
  have hg_cont : Continuous g :=
    continuous_niwMarginalLikelihoodReal_completeDataMatrix obsMask yObs μ₀ hτ hΛ
  obtain ⟨y_min, _, hy_min⟩ := (isCompact_unitMissingBox obsMask).exists_isMinOn
    ⟨0, zero_mem_unitMissingBox obsMask⟩ hg_cont.continuousOn
  have hm' : ((q + 1 : ℕ) : ℝ) - 1 < m := by push_cast; linarith
  have hg_pos : 0 < g y_min := niwMarginalLikelihoodReal_pos μ₀ hτ hm' hΛ _
  let Z := incompleteDataPartition obsMask yObs μ₀ τ m Λ
  have hZ_pos : 0 < Z := incompleteDataPartition_pos' obsMask yObs μ₀ hτ hm hΛ
  have hZ_top : Z < ⊤ := incompleteDataPartition_lt_top' obsMask yObs μ₀ hτ hm hΛ
  have hZr_pos : 0 < Z.toReal := ENNReal.toReal_pos hZ_pos.ne' hZ_top.ne
  let c_min : ℝ := Z.toReal⁻¹ * g y_min
  have hc_pos : 0 < c_min := mul_pos (inv_pos.mpr hZr_pos) hg_pos
  have hjm_lb : ∀ y ∈ unitMissingBox obsMask,
      ENNReal.ofReal c_min ≤ jmMissingDensity obsMask yObs μ₀ τ m Λ y := by
    intro y hy
    rw [jmMissingDensity_eq_niwMarginal obsMask yObs μ₀ hτ hm hΛ]
    have hZ_inv : Z⁻¹ = ENNReal.ofReal Z.toReal⁻¹ := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hZ_top.ne]
      exact (ENNReal.ofReal_inv_of_pos hZr_pos).symm
    change ENNReal.ofReal (Z.toReal⁻¹ * g y_min) ≤ Z⁻¹ * ENNReal.ofReal (g y)
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hZr_pos.le), ← hZ_inv]
    gcongr; exact hy_min hy
  let otherBox (j : Fin (q + 1)) : Set (OtherMissingCoord obsMask j → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hother_compact (j : Fin (q + 1)) : IsCompact (otherBox j) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hD_ex : ∀ j : Fin (q + 1), ∃ D_max : ℝ, 0 < D_max ∧
      ∀ yOther ∈ otherBox j,
        ∫⁻ z, jmMissingDensity obsMask yObs μ₀ τ m Λ
          ((colSplitMeasurableEquiv j obsMask).symm (z, yOther)) ∂volume ≤
          ENNReal.ofReal D_max :=
    fun j ↦ gibbsConditionalSliceBound j obsMask yObs μ₀ hτ hm hΛ (hother_compact j)
  choose D_max hD_pos hD_le using hD_ex
  have hcond_lb (j : Fin (q + 1)) {yMis : MissingCoord obsMask → ℝ}
      (hyMis : yMis ∈ unitMissingBox obsMask) :
      ENNReal.ofReal ((D_max j)⁻¹ * c_min) ≤
        fcsCondDensity j obsMask yObs μ₀ τ m Λ yMis := by
    have hother_mem : (colSplitMeasurableEquiv j obsMask yMis).2 ∈ otherBox j := fun c _ ↦ by
      rw [colSplitMeasurableEquiv_snd_apply]; exact hyMis ⟨c.1, c.2.1⟩ (Set.mem_univ _)
    have hD_inv : ENNReal.ofReal (D_max j)⁻¹ ≤
        (∫⁻ z, jmMissingDensity obsMask yObs μ₀ τ m Λ
          ((colSplitMeasurableEquiv j obsMask).symm
            (z, (colSplitMeasurableEquiv j obsMask yMis).2)) ∂volume)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (hD_pos j)]
      exact ENNReal.inv_le_inv.mpr (hD_le j _ hother_mem)
    rw [fcsCondDensity_def, ENNReal.ofReal_mul (inv_nonneg.mpr (hD_pos j).le)]
    exact mul_le_mul' hD_inv (hjm_lb yMis hyMis)
  let ε_min : ℝ := ∏ r : Fin (q + 1), (D_max (σ r))⁻¹ * c_min
  have hε_pos : 0 < ε_min := Finset.prod_pos fun r _ ↦ mul_pos (inv_pos.mpr (hD_pos (σ r))) hc_pos
  have hdens_lb : ∀ x ∈ unitMissingBox obsMask, ∀ y ∈ unitMissingBox obsMask,
      ENNReal.ofReal ε_min ≤ fcsSweepDensity σ obsMask yObs μ₀ τ m Λ x y := by
    intro x hx y hy
    have hsplice_mem (k : ℕ) :
        sweepSplice σ obsMask k x y ∈ unitMissingBox obsMask := fun c _ ↦ by
      rw [sweepSplice_apply]; split_ifs
      · exact hy c (Set.mem_univ c)
      · exact hx c (Set.mem_univ c)
    rw [fcsSweepDensity_def]; dsimp only [ε_min]
    rw [ENNReal.ofReal_prod_of_nonneg (fun r _ ↦
      mul_nonneg (inv_nonneg.mpr (hD_pos (σ r)).le) hc_pos.le)]
    exact Finset.prod_le_prod fun r _ ↦ hcond_lb (σ r) (hsplice_mem ((r : ℕ) + 1))
  let V : ℝ≥0∞ := (volume : Measure (MissingCoord obsMask → ℝ)) (unitMissingBox obsMask)
  have hV_pos : 0 < V := volume_unitMissingBox_pos obsMask
  have hV_top : V < ⊤ := volume_unitMissingBox_lt_top obsMask
  have hVr_pos : 0 < V.toReal := ENNReal.toReal_pos hV_pos.ne' hV_top.ne
  let ν : Measure (MissingCoord obsMask → ℝ) := V⁻¹ • volume.restrict (unitMissingBox obsMask)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.inv_mul_cancel hV_pos.ne' hV_top.ne⟩
  have hν_box : 0 < ν (unitMissingBox obsMask) := by
    rw [_root_.smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_unitMissingBox obsMask), Set.inter_self,
      ENNReal.inv_mul_cancel hV_pos.ne' hV_top.ne]
    exact one_pos
  let δ : ℝ := min 1 (ε_min * V.toReal)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (mul_pos hε_pos hVr_pos)
  refine ⟨δ, ν, hδ_pos, min_le_left 1 _, hν_box, hν_prob,
    isSmallSetDoeblinMinorized_iff.mpr ⟨hδ_pos.le, hν_prob, fun x hx B hB ↦ ?_⟩⟩
  calc ENNReal.ofReal δ * ν B
      ≤ ENNReal.ofReal (ε_min * V.toReal) * (V⁻¹ * volume (B ∩ unitMissingBox obsMask)) := by
        rw [_root_.smul_apply, smul_eq_mul,
          Measure.restrict_apply' (measurableSet_unitMissingBox obsMask)]
        gcongr; exact min_le_right 1 _
    _ = ENNReal.ofReal ε_min * (V * V⁻¹) * volume (B ∩ unitMissingBox obsMask) := by
        rw [ENNReal.ofReal_mul hε_pos.le, ENNReal.ofReal_toReal hV_top.ne]; ring
    _ = ENNReal.ofReal ε_min * volume (B ∩ unitMissingBox obsMask) := by
        rw [ENNReal.mul_inv_cancel hV_pos.ne' hV_top.ne, mul_one]
    _ = ∫⁻ _ in B ∩ unitMissingBox obsMask, ENNReal.ofReal ε_min ∂volume := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ y in B ∩ unitMissingBox obsMask,
          fcsSweepDensity σ obsMask yObs μ₀ τ m Λ x y ∂volume :=
        setLIntegral_mono_ae (measurable_fcsSweepDensity σ obsMask yObs μ₀ τ m Λ x).aemeasurable
          (ae_of_all _ fun y hy ↦ hdens_lb x hx y hy.2)
    _ ≤ ∫⁻ y in B, fcsSweepDensity σ obsMask yObs μ₀ τ m Λ x y ∂volume :=
        lintegral_mono_set Set.inter_subset_left
    _ = fcsSweepKernel σ obsMask yObs μ₀ τ m Λ x B := by
        rw [fcsSweepKernel_eq_withDensity σ obsMask yObs μ₀ hτ hm hΛ x, withDensity_apply _ hB]

/-- **Pointwise total-variation convergence of FCS**: for every visit order `σ` and every starting
configuration `x`, the `t`-step FCS distribution converges in total variation to
`jmMissingPredictive`. -/
theorem tendsto_tvDist_fcsSweepKernel_pointwise {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (x : MissingCoord obsMask → ℝ) :
    Tendsto (fun t : ℕ ↦
        tvDist ((fcsSweepKernel σ obsMask yObs μ₀ τ m Λ ^ t) x)
          (jmMissingPredictive obsMask yObs μ₀ τ m Λ))
      atTop (𝓝 0) := by
  have : IsMarkovKernel (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ) :=
    isMarkovKernel_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ
  have : IsProbabilityMeasure (jmMissingPredictive obsMask yObs μ₀ τ m Λ) :=
    isProbabilityMeasure_jmMissingPredictive obsMask yObs μ₀ hτ hm hΛ
  obtain ⟨δ, ν, hδ_pos, hδ_le, hνC, _, hmin⟩ :=
    exists_isSmallSetDoeblinMinorized_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ
  exact (isHarrisRecurrent_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ
      ).tendsto_tvDist_pow_of_smallSet_pos
    (invariant_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ)
    (measurableSet_unitMissingBox obsMask) hδ_pos hδ_le hmin
    (jmMissingPredictive_unitMissingBox_pos obsMask yObs μ₀ hτ hm hΛ) hνC x

/-- **Law-level total-variation convergence of FCS**: for every visit order `σ` and every initial
probability distribution `μ`, the `t`-sweep FCS law converges in total variation to
`jmMissingPredictive`. -/
theorem tendsto_tvDist_fcsSweepKernel_comp {n q : ℕ} (σ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (μ : Measure (MissingCoord obsMask → ℝ)) [IsProbabilityMeasure μ] :
    Tendsto (fun t : ℕ ↦
        tvDist ((fcsSweepKernel σ obsMask yObs μ₀ τ m Λ ^ t : Kernel _ _) ∘ₘ μ)
          (jmMissingPredictive obsMask yObs μ₀ τ m Λ))
      atTop (𝓝 0) := by
  have : IsMarkovKernel (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ) :=
    isMarkovKernel_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ
  have : IsProbabilityMeasure (jmMissingPredictive obsMask yObs μ₀ τ m Λ) :=
    isProbabilityMeasure_jmMissingPredictive obsMask yObs μ₀ hτ hm hΛ
  obtain ⟨δ, ν, hδ_pos, hδ_le, hνC, _, hmin⟩ :=
    exists_isSmallSetDoeblinMinorized_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ
  exact (isHarrisRecurrent_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ
      ).tendsto_tvDist_pow_comp_of_smallSet_pos
    (invariant_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ)
    (measurableSet_unitMissingBox obsMask) hδ_pos hδ_le hmin
    (jmMissingPredictive_unitMissingBox_pos obsMask yObs μ₀ hτ hm hΛ) hνC μ

/-- **Disappearance of full-sweep order effects**: any two variable visit orders `σ₁, σ₂` and
initial laws `μ₁, μ₂` converge to zero total-variation discrepancy as the iteration count
`t → ∞`. -/
theorem tendsto_tvDist_order_effect_disappearance {n q : ℕ}
    (σ₁ σ₂ : Equiv.Perm (Fin (q + 1))) (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1)))
    {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (μ₁ μ₂ : Measure (MissingCoord obsMask → ℝ))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    Tendsto (fun t : ℕ ↦
        tvDist ((fcsSweepKernel σ₁ obsMask yObs μ₀ τ m Λ ^ t : Kernel _ _) ∘ₘ μ₁)
          ((fcsSweepKernel σ₂ obsMask yObs μ₀ τ m Λ ^ t : Kernel _ _) ∘ₘ μ₂))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (jmMissingPredictive obsMask yObs μ₀ τ m Λ) :=
    isProbabilityMeasure_jmMissingPredictive obsMask yObs μ₀ hτ hm hΛ
  have h1 := tendsto_tvDist_fcsSweepKernel_comp σ₁ obsMask yObs μ₀ hτ hm hΛ μ₁
  have h2 := tendsto_tvDist_fcsSweepKernel_comp σ₂ obsMask yObs μ₀ hτ hm hΛ μ₂
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun t ↦ ?_) (by simpa using h1.add h2)
  refine (tvDist_triangle _ (jmMissingPredictive obsMask yObs μ₀ τ m Λ) _).trans_eq ?_
  rw [tvDist_comm (jmMissingPredictive obsMask yObs μ₀ τ m Λ)]

/-- **Mid-sweep total-variation convergence to JM**: after `t` full sweeps in order `σ` followed
by any partial update list `seq`, the resulting imputed-data law converges in total variation to
`jmMissingPredictive`. -/
theorem tendsto_tvDist_mid_sweep_to_jm {n q : ℕ} (seq : List (Fin (q + 1)))
    (σ : Equiv.Perm (Fin (q + 1))) (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1)))
    {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (μ : Measure (MissingCoord obsMask → ℝ)) [IsProbabilityMeasure μ] :
    Tendsto (fun t : ℕ ↦
        tvDist ((fcsSequenceKernel seq obsMask yObs μ₀ τ m Λ ∘ₖ
          (fcsSweepKernel σ obsMask yObs μ₀ τ m Λ ^ t)) ∘ₘ μ)
          (jmMissingPredictive obsMask yObs μ₀ τ m Λ))
      atTop (𝓝 0) := by
  let κ := fcsSweepKernel σ obsMask yObs μ₀ τ m Λ
  let η := fcsSequenceKernel seq obsMask yObs μ₀ τ m Λ
  let π := jmMissingPredictive obsMask yObs μ₀ τ m Λ
  have : IsMarkovKernel κ := isMarkovKernel_fcsSweepKernel σ obsMask yObs μ₀ hτ hm hΛ
  have : IsMarkovKernel η := isMarkovKernel_fcsSequenceKernel seq obsMask yObs μ₀ hτ hm hΛ
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_jmMissingPredictive obsMask yObs μ₀ hτ hm hΛ
  have hinv_η : η.Invariant π := invariant_fcsSequenceKernel seq obsMask yObs μ₀ hτ hm hΛ
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun t ↦ ?_)
    (tendsto_tvDist_fcsSweepKernel_comp σ obsMask yObs μ₀ hτ hm hΛ μ)
  have : IsProbabilityMeasure ((κ ^ t : Kernel _ _) ∘ₘ μ) := inferInstance
  change tvDist ((η ∘ₖ (κ ^ t : Kernel _ _)) ∘ₘ μ) π ≤
    tvDist ((κ ^ t : Kernel _ _) ∘ₘ μ) π
  conv_lhs => rw [← Measure.comp_assoc, ← hinv_η.def]
  exact tvDist_comp_le η (μ := (κ ^ t : Kernel _ _) ∘ₘ μ) (μ' := π)
    (by rw [measure_univ, measure_univ])

/-- **Disappearance of mid-sweep order effects (Section 4.2)**: comparing any two partial update
prefixes `seq₁, seq₂` after `t` sweeps under arbitrary visit orders `σ₁, σ₂` and initial laws
`μ₁, μ₂`, their total-variation distance vanishes as `t → ∞`. -/
theorem tendsto_tvDist_mid_sweep_order_effect_disappearance {n q : ℕ}
    (seq₁ seq₂ : List (Fin (q + 1))) (σ₁ σ₂ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (μ₁ μ₂ : Measure (MissingCoord obsMask → ℝ))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    Tendsto (fun t : ℕ ↦
        tvDist ((fcsSequenceKernel seq₁ obsMask yObs μ₀ τ m Λ ∘ₖ
            (fcsSweepKernel σ₁ obsMask yObs μ₀ τ m Λ ^ t)) ∘ₘ μ₁)
          ((fcsSequenceKernel seq₂ obsMask yObs μ₀ τ m Λ ∘ₖ
            (fcsSweepKernel σ₂ obsMask yObs μ₀ τ m Λ ^ t)) ∘ₘ μ₂))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (jmMissingPredictive obsMask yObs μ₀ τ m Λ) :=
    isProbabilityMeasure_jmMissingPredictive obsMask yObs μ₀ hτ hm hΛ
  have h1 := tendsto_tvDist_mid_sweep_to_jm seq₁ σ₁ obsMask yObs μ₀ hτ hm hΛ μ₁
  have h2 := tendsto_tvDist_mid_sweep_to_jm seq₂ σ₂ obsMask yObs μ₀ hτ hm hΛ μ₂
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun t ↦ ?_) (by simpa using h1.add h2)
  refine (tvDist_triangle _ (jmMissingPredictive obsMask yObs μ₀ τ m Λ) _).trans_eq ?_
  rw [tvDist_comm (jmMissingPredictive obsMask yObs μ₀ τ m Λ)]

/-- **Asymptotic disappearance of event-probability discrepancies across mid-sweep stages**: for
any measurable event `A` (such as regression-coefficient or confidence-interval events), the
absolute difference between the probabilities under two mid-sweep FCS chains vanishes as
`t → ∞`. -/
theorem tendsto_eventProb_order_effect_disappearance {n q : ℕ}
    (seq₁ seq₂ : List (Fin (q + 1))) (σ₁ σ₂ : Equiv.Perm (Fin (q + 1)))
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (μ₁ μ₂ : Measure (MissingCoord obsMask → ℝ))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {A : Set (MissingCoord obsMask → ℝ)} (hA : MeasurableSet A) :
    Tendsto (fun t : ℕ ↦
        |((fcsSequenceKernel seq₁ obsMask yObs μ₀ τ m Λ ∘ₖ
            (fcsSweepKernel σ₁ obsMask yObs μ₀ τ m Λ ^ t)) ∘ₘ μ₁).real A -
          ((fcsSequenceKernel seq₂ obsMask yObs μ₀ τ m Λ ∘ₖ
            (fcsSweepKernel σ₂ obsMask yObs μ₀ τ m Λ ^ t)) ∘ₘ μ₂).real A|)
      atTop (𝓝 0) := by
  have : IsMarkovKernel (fcsSweepKernel σ₁ obsMask yObs μ₀ τ m Λ) :=
    isMarkovKernel_fcsSweepKernel σ₁ obsMask yObs μ₀ hτ hm hΛ
  have : IsMarkovKernel (fcsSweepKernel σ₂ obsMask yObs μ₀ τ m Λ) :=
    isMarkovKernel_fcsSweepKernel σ₂ obsMask yObs μ₀ hτ hm hΛ
  have : IsMarkovKernel (fcsSequenceKernel seq₁ obsMask yObs μ₀ τ m Λ) :=
    isMarkovKernel_fcsSequenceKernel seq₁ obsMask yObs μ₀ hτ hm hΛ
  have : IsMarkovKernel (fcsSequenceKernel seq₂ obsMask yObs μ₀ τ m Λ) :=
    isMarkovKernel_fcsSequenceKernel seq₂ obsMask yObs μ₀ hτ hm hΛ
  have htv := tendsto_tvDist_mid_sweep_order_effect_disappearance seq₁ seq₂ σ₁ σ₂
    obsMask yObs μ₀ hτ hm hΛ μ₁ μ₂
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun t ↦ ?_) htv
  have : IsProbabilityMeasure ((fcsSequenceKernel seq₁ obsMask yObs μ₀ τ m Λ ∘ₖ
      (fcsSweepKernel σ₁ obsMask yObs μ₀ τ m Λ ^ t)) ∘ₘ μ₁) := inferInstance
  have : IsProbabilityMeasure ((fcsSequenceKernel seq₂ obsMask yObs μ₀ τ m Λ ∘ₖ
      (fcsSweepKernel σ₂ obsMask yObs μ₀ τ m Λ ^ t)) ∘ₘ μ₂) := inferInstance
  exact MeasureTheory.abs_measureReal_sub_le_tvDist hA

/-- Section 4.2 simulation visit permutation `(z, x, y)` on `Fin 3` (`0 ↦ x, 1 ↦ y, 2 ↦ z`). -/
def sec4OrderZXY : Equiv.Perm (Fin 3) where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp] theorem sec4OrderZXY_zero : sec4OrderZXY 0 = 2 := by unfold sec4OrderZXY; rfl
@[simp] theorem sec4OrderZXY_one : sec4OrderZXY 1 = 0 := by unfold sec4OrderZXY; rfl
@[simp] theorem sec4OrderZXY_two : sec4OrderZXY 2 = 1 := by unfold sec4OrderZXY; rfl

theorem list_ofFn_sec4OrderZXY : List.ofFn sec4OrderZXY = [2, 0, 1] := by
  simp [List.ofFn_succ]

theorem fcsSweepKernel_sec4OrderZXY {n : ℕ} (obsMask : Fin n → Fin 3 → Bool)
    (yObs : Fin n → Fin 3 → ℝ) (μ₀ : EuclideanSpace ℝ (Fin 3)) (τ m : ℝ)
    (Λ : Matrix (Fin 3) (Fin 3) ℝ) :
    fcsSweepKernel sec4OrderZXY obsMask yObs μ₀ τ m Λ =
      fcsSequenceKernel [(2 : Fin 3), 0, 1] obsMask yObs μ₀ τ m Λ := by
  rw [fcsSweepKernel_eq_fcsSequenceKernel, list_ofFn_sec4OrderZXY]

/-- **Section 4.2 asymptotic disappearance of order effects**: under the Section 4 simulation NIW
prior `(sec4PriorMean, sec4PriorTau, sec4PriorDf, sec4PriorScatter)` and visit sequence
`(z, x, y)`, the post-`z` mid-sweep law (`seq₁ = [2]`) and post-`x` mid-sweep law
(`seq₂ = [2, 0]`) both converge in total variation to `jmMissingPredictive`, their mutual
total-variation distance vanishes as `t → ∞`, and their event-probability discrepancy vanishes on
every measurable event `A`. -/
theorem sec4_order_effect_disappearance {n : ℕ} (obsMask : Fin n → Fin 3 → Bool)
    (yObs : Fin n → Fin 3 → ℝ) (μ : Measure (MissingCoord obsMask → ℝ))
    [IsProbabilityMeasure μ] {A : Set (MissingCoord obsMask → ℝ)} (hA : MeasurableSet A) :
    Tendsto (fun t : ℕ ↦
        tvDist
          ((fcsSequenceKernel [(2 : Fin 3)] obsMask yObs sec4PriorMean sec4PriorTau
              sec4PriorDf sec4PriorScatter ∘ₖ
            (fcsSweepKernel sec4OrderZXY obsMask yObs sec4PriorMean sec4PriorTau
              sec4PriorDf sec4PriorScatter ^ t)) ∘ₘ μ)
          ((fcsSequenceKernel [(2 : Fin 3), (0 : Fin 3)] obsMask yObs sec4PriorMean
              sec4PriorTau sec4PriorDf sec4PriorScatter ∘ₖ
            (fcsSweepKernel sec4OrderZXY obsMask yObs sec4PriorMean sec4PriorTau
              sec4PriorDf sec4PriorScatter ^ t)) ∘ₘ μ))
      atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ ↦
        tvDist
          ((fcsSequenceKernel [(2 : Fin 3)] obsMask yObs sec4PriorMean sec4PriorTau
              sec4PriorDf sec4PriorScatter ∘ₖ
            (fcsSweepKernel sec4OrderZXY obsMask yObs sec4PriorMean sec4PriorTau
              sec4PriorDf sec4PriorScatter ^ t)) ∘ₘ μ)
          (jmMissingPredictive obsMask yObs sec4PriorMean sec4PriorTau
            sec4PriorDf sec4PriorScatter))
      atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ ↦
        tvDist
          ((fcsSequenceKernel [(2 : Fin 3), (0 : Fin 3)] obsMask yObs sec4PriorMean
              sec4PriorTau sec4PriorDf sec4PriorScatter ∘ₖ
            (fcsSweepKernel sec4OrderZXY obsMask yObs sec4PriorMean sec4PriorTau
              sec4PriorDf sec4PriorScatter ^ t)) ∘ₘ μ)
          (jmMissingPredictive obsMask yObs sec4PriorMean sec4PriorTau
            sec4PriorDf sec4PriorScatter))
      atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ ↦
        |((fcsSequenceKernel [(2 : Fin 3)] obsMask yObs sec4PriorMean sec4PriorTau
              sec4PriorDf sec4PriorScatter ∘ₖ
            (fcsSweepKernel sec4OrderZXY obsMask yObs sec4PriorMean sec4PriorTau
              sec4PriorDf sec4PriorScatter ^ t)) ∘ₘ μ).real A -
          ((fcsSequenceKernel [(2 : Fin 3), (0 : Fin 3)] obsMask yObs sec4PriorMean
              sec4PriorTau sec4PriorDf sec4PriorScatter ∘ₖ
            (fcsSweepKernel sec4OrderZXY obsMask yObs sec4PriorMean sec4PriorTau
              sec4PriorDf sec4PriorScatter ^ t)) ∘ₘ μ).real A|)
      atTop (𝓝 0) := by
  have hv := sec4_valid_niw
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tendsto_tvDist_mid_sweep_order_effect_disappearance [(2 : Fin 3)] [(2 : Fin 3), 0]
      sec4OrderZXY sec4OrderZXY obsMask yObs sec4PriorMean hv.1 hv.2.1 hv.2.2 μ μ
  · exact tendsto_tvDist_mid_sweep_to_jm [(2 : Fin 3)] sec4OrderZXY obsMask yObs
      sec4PriorMean hv.1 hv.2.1 hv.2.2 μ
  · exact tendsto_tvDist_mid_sweep_to_jm [(2 : Fin 3), 0] sec4OrderZXY obsMask yObs
      sec4PriorMean hv.1 hv.2.1 hv.2.2 μ
  · exact tendsto_eventProb_order_effect_disappearance [(2 : Fin 3)] [(2 : Fin 3), 0]
      sec4OrderZXY sec4OrderZXY obsMask yObs sec4PriorMean hv.1 hv.2.1 hv.2.2 μ μ hA

end DoeblinMinorizationAndTVConvergence

end Papers.arxiv_2208_12930
