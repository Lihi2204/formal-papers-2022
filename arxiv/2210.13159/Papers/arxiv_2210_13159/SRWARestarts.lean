module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Hendrik Lorenz, Florian Wörz, "Towards
   an Understanding of Long-Tailed Runtimes of SLS Algorithms", arXiv:2210.13159 (v1),
   https://arxiv.org/abs/2210.13159. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13159.SRWARuntime

/-!
# Restarted SRWA Markov Chain and Modular Counter Recursion

Formalization of Appendix A.4 (`app:AllowingRestarts`): flip-indexed restarted `SRWA` with
remaining-flips counter `T ∈ Fin (t_restart + 1)`, zero-cost restarts at `T = 0`, the exact
modular counter recursion for arbitrary flip counts `c : ℕ` (including multi-restart regimes
`c + 1 > d`), and a concrete multi-restart non-vacuity witness.

## Main declarations

- `SRWARestartState`, `restartRemAfter`, `srwaRestartedStepPMF`, `srwaRestartedKernel`,
  `srwaRestartedPathLaw`, `srwaRestartedFlipsReal`, `srwaRestartedER`, `srwaRestartedER_zero`,
  `restartedSelInd`, `restartedFirstSelEvent`, `restartedWalkAtEvent`, `restartedFlipAtEvent`,
  `srwaRestartedER_counter_recursion`, `srwaRestartedER_counter_recursion_multiRestart_nonvacuity`.

## Source correspondence

`main.tex`: `\label{app:AllowingRestarts}`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_13159

open BooleanFunction

section AllowingRestarts

variable {n : ℕ}

/-- Flip-indexed state of restarted `SRWA` with restart bound `t_restart`: current assignment
`assign`, pre-flip assignment `preAssign` at the start of the most recent flip, clause `chosen`
selected in that flip (`none` at initialization or upon absorbing at a satisfying assignment),
and remaining flips `rem` until the next restart (`app:AllowingRestarts`). -/
structure SRWARestartState (n t_restart : ℕ) where
  /-- Assignment after the most recent step. -/
  assign : Fin n → Bool
  /-- Assignment at the beginning of the most recent flip (after any due restart). -/
  preAssign : Fin n → Bool
  /-- Clause selected during the most recent flip, or `none` if no flip occurred. -/
  chosen : Option (Clause n)
  /-- Remaining flips before the next restart. -/
  rem : Fin (t_restart + 1)
  deriving DecidableEq

/-- Equivalence between `SRWARestartState n t_restart` and an explicit finite product. -/
def SRWARestartState.equivProd (n t_restart : ℕ) :
    SRWARestartState n t_restart ≃
      ((Fin n → Bool) × (Fin n → Bool)) × (Option (Clause n) × Fin (t_restart + 1)) where
  toFun s := ((s.assign, s.preAssign), (s.chosen, s.rem))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeSRWARestartState (n t_restart : ℕ) :
    Fintype (SRWARestartState n t_restart) :=
  Fintype.ofEquiv _ (SRWARestartState.equivProd n t_restart).symm

instance instMeasurableSpaceSRWARestartState (n t_restart : ℕ) :
    MeasurableSpace (SRWARestartState n t_restart) := ⊤

instance instDiscreteMeasurableSpaceSRWARestartState (n t_restart : ℕ) :
    DiscreteMeasurableSpace (SRWARestartState n t_restart) := ⟨fun _ ↦ trivial⟩

/-- Modular remaining-flips counter `(d - k) mod t_restart` in `Fin (t_restart + 1)`
(`app:AllowingRestarts`). -/
def restartRemAfter {t_restart : ℕ} (ht : 0 < t_restart) (d : Fin (t_restart + 1)) (k : ℕ) :
    Fin (t_restart + 1) :=
  ⟨(((d.val : ℤ) - (k : ℤ)) % (t_restart : ℤ)).toNat, by
    have hpos : (0 : ℤ) < (t_restart : ℤ) := Int.natCast_pos.mpr ht
    have h1 : 0 ≤ ((d.val : ℤ) - (k : ℤ)) % (t_restart : ℤ) := Int.emod_nonneg _ hpos.ne'
    have h2 : ((d.val : ℤ) - (k : ℤ)) % (t_restart : ℤ) < (t_restart : ℤ) :=
      Int.emod_lt_of_pos _ hpos
    omega⟩
lemma restartRemAfter_val {t_restart : ℕ} (ht : 0 < t_restart) (d : Fin (t_restart + 1)) (k : ℕ) :
    (restartRemAfter ht d k).val = (((d.val : ℤ) - (k : ℤ)) % (t_restart : ℤ)).toNat := by
  rw [restartRemAfter]

private lemma restartRemAfter_step {t_restart : ℕ} (ht : 0 < t_restart) (r : Fin (t_restart + 1)) :
    (if r.val = 0 then t_restart - 1 else r.val - 1) = (restartRemAfter ht r 1).val := by
  rw [restartRemAfter_val]
  have hpos : (0 : ℤ) < (t_restart : ℤ) := Int.natCast_pos.mpr ht
  by_cases h0 : r.val = 0
  · simp only [h0, ↓reduceIte, Nat.cast_zero, zero_sub, Nat.cast_one]
    have hmod : (-1 : ℤ) % (t_restart : ℤ) = (t_restart : ℤ) - 1 := by
      have hsub : (-1 : ℤ) = (-1) * (t_restart : ℤ) + ((t_restart : ℤ) - 1) := by ring
      rw [hsub, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]; omega
  · simp only [h0, ↓reduceIte, Nat.cast_one]
    have hr : r.val ≤ t_restart := Nat.le_of_lt_succ r.isLt
    have hmod : ((r.val : ℤ) - 1) % (t_restart : ℤ) = (r.val : ℤ) - 1 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]; omega

private lemma restartRemAfter_add_one {t_restart : ℕ} (ht : 0 < t_restart)
    (d : Fin (t_restart + 1)) (k : ℕ) :
    restartRemAfter ht (restartRemAfter ht d k) 1 = restartRemAfter ht d (k + 1) := by
  apply Fin.ext
  rw [restartRemAfter_val, restartRemAfter_val, restartRemAfter_val]
  have hpos : (0 : ℤ) < (t_restart : ℤ) := Int.natCast_pos.mpr ht
  have hnn : 0 ≤ ((d.val : ℤ) - (k : ℤ)) % (t_restart : ℤ) := Int.emod_nonneg _ hpos.ne'
  rw [Int.toNat_of_nonneg hnn, Nat.cast_one]
  have heq : ((((d.val : ℤ) - (k : ℤ)) % (t_restart : ℤ)) - 1) % (t_restart : ℤ) =
      ((d.val : ℤ) - ((k + 1 : ℕ) : ℤ)) % (t_restart : ℤ) := by
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]; push_cast; ring_nf
  rw [heq]

private def oneFlipPMF (G : CNFFormula n) (hG : SatisfiableCNF G) (t_restart : ℕ)
    (γ : Fin n → Bool) (r : Fin (t_restart + 1)) : PMF (SRWARestartState n t_restart) :=
  if evalCNF G γ = true then PMF.pure ⟨γ, γ, none, r⟩
  else (srwaStepPMF G hG ⟨γ, none⟩).map
    fun s' ↦ ⟨s'.assign, γ, s'.chosen, ⟨r.val - 1, by omega⟩⟩

/-- Flip-indexed one-step transition `PMF` of restarted `SRWA` (`algo:schoening`,
`app:AllowingRestarts`): when `s.rem = 0`, a fresh uniform assignment `γ` is sampled with counter
`t_restart`, absorbing with `0` flips if `G γ = true` and otherwise performing one flip from `γ`
(leaving counter `t_restart - 1`); when `s.rem > 0`, it absorbs if `G s.assign = true` and
otherwise performs one flip from `s.assign` (decrementing `s.rem` by `1`). -/
def srwaRestartedStepPMF (G : CNFFormula n) (hG : SatisfiableCNF G) (t_restart : ℕ)
    (s : SRWARestartState n t_restart) : PMF (SRWARestartState n t_restart) :=
  if s.rem.val = 0 then
    (uniformFintypePMF (Fin n → Bool)).bind fun γ ↦
      oneFlipPMF G hG t_restart γ ⟨t_restart, Nat.lt_succ_self _⟩
  else oneFlipPMF G hG t_restart s.assign s.rem
lemma srwaRestartedStepPMF_def (G : CNFFormula n) (hG : SatisfiableCNF G) (t_restart : ℕ)
    (s : SRWARestartState n t_restart) :
    srwaRestartedStepPMF G hG t_restart s =
      if s.rem.val = 0 then
        (uniformFintypePMF (Fin n → Bool)).bind fun γ ↦
          if evalCNF G γ = true then PMF.pure ⟨γ, γ, none, ⟨t_restart, Nat.lt_succ_self _⟩⟩
          else (srwaStepPMF G hG ⟨γ, none⟩).map
            fun s' ↦ ⟨s'.assign, γ, s'.chosen, ⟨t_restart - 1, by omega⟩⟩
      else if evalCNF G s.assign = true then PMF.pure ⟨s.assign, s.assign, none, s.rem⟩
      else (srwaStepPMF G hG ⟨s.assign, none⟩).map
        fun s' ↦ ⟨s'.assign, s.assign, s'.chosen, ⟨s.rem.val - 1, by omega⟩⟩ := by
  simp only [srwaRestartedStepPMF, oneFlipPMF]
lemma srwaRestartedStepPMF_congr (G : CNFFormula n) (hG : SatisfiableCNF G) (t_restart : ℕ)
    {s₁ s₂ : SRWARestartState n t_restart}
    (ha : s₁.assign = s₂.assign) (hr : s₁.rem = s₂.rem) :
    srwaRestartedStepPMF G hG t_restart s₁ = srwaRestartedStepPMF G hG t_restart s₂ := by
  rw [srwaRestartedStepPMF, srwaRestartedStepPMF, ha, hr]

/-- Markov transition kernel of flip-indexed restarted `SRWA`. -/
def srwaRestartedKernel (G : CNFFormula n) (hG : SatisfiableCNF G) (t_restart : ℕ) :
    Kernel (SRWARestartState n t_restart) (SRWARestartState n t_restart) :=
  Kernel.ofPMF (srwaRestartedStepPMF G hG t_restart)
lemma srwaRestartedKernel_def (G : CNFFormula n) (hG : SatisfiableCNF G) (t_restart : ℕ) :
    srwaRestartedKernel G hG t_restart = Kernel.ofPMF (srwaRestartedStepPMF G hG t_restart) := by
  rw [srwaRestartedKernel]
@[simp] lemma srwaRestartedKernel_apply (G : CNFFormula n) (hG : SatisfiableCNF G)
    (t_restart : ℕ) (s : SRWARestartState n t_restart) :
    srwaRestartedKernel G hG t_restart s = (srwaRestartedStepPMF G hG t_restart s).toMeasure := by
  rw [srwaRestartedKernel_def, Kernel.ofPMF_apply]
lemma srwaRestartedKernel_congr (G : CNFFormula n) (hG : SatisfiableCNF G) (t_restart : ℕ)
    {s₁ s₂ : SRWARestartState n t_restart}
    (h : (s₁.assign, s₁.rem) = (s₂.assign, s₂.rem)) :
    srwaRestartedKernel G hG t_restart s₁ = srwaRestartedKernel G hG t_restart s₂ := by
  rw [srwaRestartedKernel_apply, srwaRestartedKernel_apply,
    srwaRestartedStepPMF_congr G hG t_restart (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2]
instance instIsMarkovKernelSrwaRestartedKernel (G : CNFFormula n) (hG : SatisfiableCNF G)
    (t_restart : ℕ) : IsMarkovKernel (srwaRestartedKernel G hG t_restart) := by
  rw [srwaRestartedKernel_def]; infer_instance

/-- Path law of flip-indexed restarted `SRWA` started from assignment `α` and counter `d`. -/
def srwaRestartedPathLaw (G : CNFFormula n) (hG : SatisfiableCNF G) (t_restart : ℕ)
    (α : Fin n → Bool) (d : Fin (t_restart + 1)) :
    Measure (ℕ → SRWARestartState n t_restart) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac ⟨α, α, none, d⟩)
    (srwaRestartedKernel G hG t_restart)
lemma srwaRestartedPathLaw_def (G : CNFFormula n) (hG : SatisfiableCNF G) (t_restart : ℕ)
    (α : Fin n → Bool) (d : Fin (t_restart + 1)) :
    srwaRestartedPathLaw G hG t_restart α d =
      TauCeti.Probability.markovChainLaw (Measure.dirac ⟨α, α, none, d⟩)
        (srwaRestartedKernel G hG t_restart) := by rw [srwaRestartedPathLaw]
instance instIsProbabilityMeasureSrwaRestartedPathLaw (G : CNFFormula n) (hG : SatisfiableCNF G)
    (t_restart : ℕ) (α : Fin n → Bool) (d : Fin (t_restart + 1)) :
    IsProbabilityMeasure (srwaRestartedPathLaw G hG t_restart α d) := by
  rw [srwaRestartedPathLaw_def]; infer_instance

/-- Total flip count (`ℝ≥0∞`, excluding zero-cost restarts) along a flip-indexed restarted `SRWA`
path: each step `m → m + 1` performs a flip iff `(ω (m + 1)).chosen.isSome`. -/
def srwaRestartedFlipsReal {t_restart : ℕ}
    (ω : ℕ → SRWARestartState n t_restart) : ℝ≥0∞ :=
  ∑' m : ℕ, if (ω (m + 1)).chosen.isSome then 1 else 0
lemma srwaRestartedFlipsReal_def {t_restart : ℕ} :
    srwaRestartedFlipsReal (n := n) (t_restart := t_restart) =
      fun ω ↦ ∑' m : ℕ, if (ω (m + 1)).chosen.isSome then 1 else 0 := by
  ext ω; rw [srwaRestartedFlipsReal]
@[simp] lemma srwaRestartedFlipsReal_apply {t_restart : ℕ}
    (ω : ℕ → SRWARestartState n t_restart) :
    srwaRestartedFlipsReal ω = ∑' m : ℕ, if (ω (m + 1)).chosen.isSome then 1 else 0 := by
  rw [srwaRestartedFlipsReal_def]

lemma measurable_srwaRestartedFlipsReal {t_restart : ℕ} :
    Measurable (srwaRestartedFlipsReal (n := n) (t_restart := t_restart)) := by
  rw [srwaRestartedFlipsReal_def]
  refine Measurable.tsum fun m ↦ Measurable.ite ?_ measurable_const measurable_const
  exact ((measurable_of_countable (fun s : SRWARestartState n t_restart ↦ s.chosen.isSome)).comp
    (measurable_pi_apply (m + 1))) (measurableSet_singleton true)

private lemma srwaRestartedFlipsReal_consPath {t_restart : ℕ}
    (s₀ : SRWARestartState n t_restart) (ω : ℕ → SRWARestartState n t_restart) :
    srwaRestartedFlipsReal (consPath s₀ ω) =
      (if (ω 0).chosen.isSome then 1 else 0) + srwaRestartedFlipsReal ω := by
  rw [srwaRestartedFlipsReal_apply, tsum_eq_zero_add' CompleteLattice.summable]
  simp only [zero_add, consPath_succ, srwaRestartedFlipsReal_apply]

lemma srwaRestartedFlipsReal_shiftN {t_restart : ℕ}
    {ω : ℕ → SRWARestartState n t_restart} {k : ℕ}
    (hk : ∀ j < k, (ω (j + 1)).chosen.isSome = true) :
    srwaRestartedFlipsReal ω = (k : ℝ≥0∞) + srwaRestartedFlipsReal (shiftN _ k ω) := by
  induction k generalizing ω with
  | zero => simp [shiftN_zero]
  | succ k ih =>
    have hsh : consPath (ω 0) (shiftN _ 1 ω) = ω := by funext m; cases m <;> simp
    have h0 : (shiftN _ 1 ω 0).chosen.isSome = true := by simpa using hk 0 (Nat.succ_pos k)
    have hs1 := ih (ω := shiftN _ 1 ω) fun j hj ↦ by
      simpa [shiftN_apply, Nat.add_assoc, Nat.add_comm] using hk (j + 1) (Nat.succ_lt_succ hj)
    have hsc : shiftN _ k (shiftN _ 1 ω) = shiftN _ (k + 1) ω := by
      funext m; simp [← Nat.add_assoc, Nat.add_comm]
    conv_lhs => rw [← hsh]
    rw [srwaRestartedFlipsReal_consPath, hs1, hsc]
    simp only [h0, ↓reduceIte, Nat.cast_add, Nat.cast_one]; rw [add_left_comm, ← add_assoc]

/-- Projection of flip count onto `(assign, rem)` trajectories (used to transfer the Markov shift
law across states sharing `(assign, rem)`). -/
def assignRemFlips (G : CNFFormula n) (t_restart : ℕ)
    (q : ℕ → (Fin n → Bool) × Fin (t_restart + 1)) : ℝ≥0∞ :=
  ∑' m : ℕ, if (if (q m).2.val = 0 then (q (m + 1)).2.val < t_restart
    else evalCNF G (q m).1 = false) then 1 else 0
lemma assignRemFlips_def (G : CNFFormula n) (t_restart : ℕ) :
    assignRemFlips G t_restart = fun q ↦ ∑' m : ℕ,
      if (if (q m).2.val = 0 then (q (m + 1)).2.val < t_restart
        else evalCNF G (q m).1 = false) then 1 else 0 := by
  ext q; rw [assignRemFlips]

lemma measurable_assignRemFlips (G : CNFFormula n) (t_restart : ℕ) :
    Measurable (assignRemFlips G t_restart) := by
  rw [assignRemFlips_def]
  refine Measurable.tsum fun m ↦ Measurable.ite ?_ measurable_const measurable_const
  let f : (ℕ → (Fin n → Bool) × Fin (t_restart + 1)) →
      ((Fin n → Bool) × Fin (t_restart + 1)) × ((Fin n → Bool) × Fin (t_restart + 1)) :=
    fun q ↦ (q m, q (m + 1))
  let S : Set (((Fin n → Bool) × Fin (t_restart + 1)) × ((Fin n → Bool) × Fin (t_restart + 1))) :=
    {p | if p.1.2.val = 0 then p.2.2.val < t_restart else evalCNF G p.1.1 = false}
  have hf : Measurable f := (measurable_pi_apply m).prodMk (measurable_pi_apply (m + 1))
  exact hf (Set.to_countable S).measurableSet

/-- Expected runtime (`ℝ≥0∞`) of restarted `SRWA` started at `α` with counter `d`. -/
def srwaRestartedER (G : CNFFormula n) (hG : SatisfiableCNF G) (t_restart : ℕ)
    (α : Fin n → Bool) (d : Fin (t_restart + 1)) : ℝ≥0∞ :=
  ∫⁻ ω, srwaRestartedFlipsReal ω ∂(srwaRestartedPathLaw G hG t_restart α d)
lemma srwaRestartedER_def (G : CNFFormula n) (hG : SatisfiableCNF G) (t_restart : ℕ)
    (α : Fin n → Bool) (d : Fin (t_restart + 1)) :
    srwaRestartedER G hG t_restart α d =
      ∫⁻ ω, srwaRestartedFlipsReal ω ∂(srwaRestartedPathLaw G hG t_restart α d) := by
  rw [srwaRestartedER]
@[simp] lemma srwaRestartedER_apply (G : CNFFormula n) (hG : SatisfiableCNF G) (t_restart : ℕ)
    (α : Fin n → Bool) (d : Fin (t_restart + 1)) :
    srwaRestartedER G hG t_restart α d =
      ∫⁻ ω, srwaRestartedFlipsReal ω ∂(srwaRestartedPathLaw G hG t_restart α d) := by
  rw [srwaRestartedER_def]

/-- Restart equation at `T = 0` (`app:AllowingRestarts`, `main.tex:3410`): when the counter reaches
`0`, restarted `SRWA` resamples a uniform assignment `β ∈ {0, 1}^n` with counter `t_restart`. -/
theorem srwaRestartedER_zero (G : CNFFormula n) (hG : SatisfiableCNF G) (t_restart : ℕ)
    (ht : 0 < t_restart) (α : Fin n → Bool) :
    srwaRestartedER G hG t_restart α 0 = ∑ β : Fin n → Bool, (2 ^ n : ℝ≥0∞)⁻¹ *
      srwaRestartedER G hG t_restart β ⟨t_restart, Nat.lt_succ_self t_restart⟩ := by
  let κ := srwaRestartedKernel G hG t_restart
  let f : SRWARestartState n t_restart → ℝ≥0∞ := fun s₁ ↦
    ∫⁻ ω', ((if s₁.chosen.isSome then (1 : ℝ≥0∞) else 0) + srwaRestartedFlipsReal ω')
      ∂(TauCeti.Probability.markovChainLaw (Measure.dirac s₁) κ)
  have hunfold : ∀ (γ : Fin n → Bool) (d : Fin (t_restart + 1)),
      srwaRestartedER G hG t_restart γ d = ∑ s₁, κ ⟨γ, γ, none, d⟩ {s₁} * f s₁ := fun γ d ↦ by
    rw [srwaRestartedER_apply, srwaRestartedPathLaw_def,
      markovChainLaw_dirac_lintegral_unfold κ ⟨γ, γ, none, d⟩ measurable_srwaRestartedFlipsReal]
    refine Finset.sum_congr rfl fun s₁ _ ↦ congrArg (κ ⟨γ, γ, none, d⟩ {s₁} * ·) ?_
    have hae : ∀ᵐ ω' ∂(TauCeti.Probability.markovChainLaw (Measure.dirac s₁) κ),
        srwaRestartedFlipsReal (consPath ⟨γ, γ, none, d⟩ ω') =
          (if s₁.chosen.isSome then (1 : ℝ≥0∞) else 0) + srwaRestartedFlipsReal ω' :=
      (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ s₁).mono fun ω' h0 ↦ by
        rw [srwaRestartedFlipsReal_consPath, h0]
    exact lintegral_congr_ae hae
  rw [hunfold α 0]
  simp_rw [hunfold _ ⟨t_restart, Nat.lt_succ_self t_restart⟩, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  have hker : κ ⟨α, α, none, 0⟩ {s₁} =
      ∑ β : Fin n → Bool, (2 ^ n : ℝ≥0∞)⁻¹ *
        κ ⟨β, β, none, ⟨t_restart, Nat.lt_succ_self t_restart⟩⟩ {s₁} := by
    simp only [κ, srwaRestartedKernel_apply, PMF.toMeasure_apply_singleton _ _
      (measurableSet_singleton _)]
    rw [srwaRestartedStepPMF, ite_eq_left_iff.mpr (by simp), PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [uniformFintypePMF_apply, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_fin, Nat.cast_pow, Nat.cast_ofNat, srwaRestartedStepPMF,
      ite_eq_right_iff.mpr fun hh ↦ (Nat.ne_of_gt ht hh).elim]
  rw [hker, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ ↦ by ring

/-- Selector indicator along flip-indexed restarted `SRWA` paths. -/
def restartedSelInd {t_restart : ℕ} (L : CNFFormula n) (c : ℕ)
    (ω : ℕ → SRWARestartState n t_restart) : ℕ :=
  if ∃ K ∈ L, (ω c).chosen = some K then 1 else 0
lemma restartedSelInd_def {t_restart : ℕ} (L : CNFFormula n) (c : ℕ) :
    restartedSelInd (t_restart := t_restart) L c =
      fun ω ↦ if ∃ K ∈ L, (ω c).chosen = some K then 1 else 0 := by ext ω; rw [restartedSelInd]
@[simp] lemma restartedSelInd_apply {t_restart : ℕ} (L : CNFFormula n) (c : ℕ)
    (ω : ℕ → SRWARestartState n t_restart) :
    restartedSelInd L c ω = if ∃ K ∈ L, (ω c).chosen = some K then 1 else 0 := by
  rw [restartedSelInd_def]

/-- First-selection event along flip-indexed restarted `SRWA` paths (`\NoSel{c}`). -/
def restartedFirstSelEvent {t_restart : ℕ} (L : CNFFormula n) (c : ℕ) :
    Set (ℕ → SRWARestartState n t_restart) :=
  {ω | restartedSelInd L (c + 1) ω = 1 ∧ ∀ j ∈ Finset.Icc 1 c, restartedSelInd L j ω = 0}
lemma restartedFirstSelEvent_def {t_restart : ℕ} (L : CNFFormula n) (c : ℕ) :
    restartedFirstSelEvent (t_restart := t_restart) L c =
      {ω | restartedSelInd L (c + 1) ω = 1 ∧ ∀ j ∈ Finset.Icc 1 c, restartedSelInd L j ω = 0} := by
  rw [restartedFirstSelEvent]
@[simp] lemma mem_restartedFirstSelEvent_iff {t_restart : ℕ} {L : CNFFormula n} {c : ℕ}
    {ω : ℕ → SRWARestartState n t_restart} : ω ∈ restartedFirstSelEvent L c ↔
      restartedSelInd L (c + 1) ω = 1 ∧ ∀ j ∈ Finset.Icc 1 c, restartedSelInd L j ω = 0 := by
  rw [restartedFirstSelEvent_def]; rfl

/-- Walk-position event (`\Wa{c}{\beta}`): the assignment at the beginning of the `(c + 1)`-th
flip (after any due restart) is `β`. -/
def restartedWalkAtEvent {t_restart : ℕ} (c : ℕ) (β : Fin n → Bool) :
    Set (ℕ → SRWARestartState n t_restart) :=
  {ω | (ω (c + 1)).preAssign = β}
lemma restartedWalkAtEvent_def {t_restart : ℕ} (c : ℕ) (β : Fin n → Bool) :
    restartedWalkAtEvent (t_restart := t_restart) c β = {ω | (ω (c + 1)).preAssign = β} := by
  rw [restartedWalkAtEvent]
@[simp] lemma mem_restartedWalkAtEvent_iff {t_restart : ℕ} {c : ℕ} {β : Fin n → Bool}
    {ω : ℕ → SRWARestartState n t_restart} :
    ω ∈ restartedWalkAtEvent c β ↔ (ω (c + 1)).preAssign = β := by
  rw [restartedWalkAtEvent_def]; rfl

/-- Flip event (`\Flip{c}{\beta}{x}`): the `(c + 1)`-th flip starts at `β` and flips `x` to
`flipVar β x`. -/
def restartedFlipAtEvent {t_restart : ℕ} (c : ℕ) (β : Fin n → Bool) (x : Fin n) :
    Set (ℕ → SRWARestartState n t_restart) :=
  {ω | (ω (c + 1)).preAssign = β ∧ (ω (c + 1)).assign = flipVar β x}
lemma restartedFlipAtEvent_def {t_restart : ℕ} (c : ℕ) (β : Fin n → Bool) (x : Fin n) :
    restartedFlipAtEvent (t_restart := t_restart) c β x =
      {ω | (ω (c + 1)).preAssign = β ∧ (ω (c + 1)).assign = flipVar β x} := by
  rw [restartedFlipAtEvent]
@[simp] lemma mem_restartedFlipAtEvent_iff {t_restart : ℕ} {c : ℕ} {β : Fin n → Bool} {x : Fin n}
    {ω : ℕ → SRWARestartState n t_restart} : ω ∈ restartedFlipAtEvent c β x ↔
      (ω (c + 1)).preAssign = β ∧ (ω (c + 1)).assign = flipVar β x := by
  rw [restartedFlipAtEvent_def]; rfl

private lemma measurableSet_restartedEvents {t_restart : ℕ} (L : CNFFormula n) (c : ℕ)
    (β : Fin n → Bool) (x : Fin n) :
    MeasurableSet (restartedFirstSelEvent (t_restart := t_restart) L c ∩
      restartedWalkAtEvent c β ∩ restartedFlipAtEvent c β x) := by
  have hs : ∀ k v, MeasurableSet {ω : ℕ → SRWARestartState n t_restart |
      restartedSelInd L k ω = v} := fun k v ↦ by
    rw [show {ω : ℕ → SRWARestartState n t_restart | restartedSelInd L k ω = v} =
        (fun ω ↦ ω k) ⁻¹' {s | (if ∃ K ∈ L, s.chosen = some K then 1 else 0) = v} by
      ext ω; simp [restartedSelInd_apply]]
    exact (measurable_pi_apply k) (Set.to_countable _).measurableSet
  have hm_step : ∀ (P : SRWARestartState n t_restart → Prop),
      MeasurableSet {ω : ℕ → SRWARestartState n t_restart | P (ω (c + 1))} := fun P ↦
    (measurable_pi_apply (c + 1)) (Set.to_countable {s | P s}).measurableSet
  refine MeasurableSet.inter ?_ (hm_step fun s ↦ s.preAssign = β ∧ s.assign = flipVar β x)
  rw [show restartedFirstSelEvent (t_restart := t_restart) L c =
      {ω | restartedSelInd L (c + 1) ω = 1} ∩
        ⋂ j ∈ Finset.Icc 1 c, {ω | restartedSelInd L j ω = 0} by ext ω; simp]
  exact ((hs (c + 1) 1).inter (Finset.measurableSet_biInter _ fun j _ ↦ hs j 0)).inter
    (hm_step fun s ↦ s.preAssign = β)

private lemma oneFlipPMF_support_rel (G : CNFFormula n) (hG : SatisfiableCNF G) (t_restart : ℕ)
    (γ : Fin n → Bool) (r : Fin (t_restart + 1))
    (s₂ : SRWARestartState n t_restart) (hpos : oneFlipPMF G hG t_restart γ r s₂ ≠ 0) :
    (evalCNF G γ = true ∧ s₂ = ⟨γ, γ, none, r⟩) ∨
      (evalCNF G γ = false ∧ ∃ K ∈ unsatClauses G γ, ∃ u ∈ K,
        s₂ = ⟨flipVar γ u.var, γ, some K, ⟨r.val - 1, by omega⟩⟩) := by
  have hmem : s₂ ∈ (oneFlipPMF G hG t_restart γ r).support := (PMF.mem_support_iff _ _).mpr hpos
  rw [oneFlipPMF] at hmem
  by_cases hsat : evalCNF G γ = true
  · simp only [hsat, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hmem
    exact Or.inl ⟨hsat, hmem⟩
  · have hunsat : evalCNF G γ = false := Bool.eq_false_iff.mpr hsat
    simp only [hunsat, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨s', hs'_mem, rfl⟩
    rw [srwaStepPMF_of_evalCNF_false hG hunsat, PMF.mem_support_bind_iff] at hs'_mem
    rcases hs'_mem with ⟨K, hKsupp, hs'_mem2⟩
    have hK : K ∈ unsatClauses G γ := by
      rw [uniformFinsetPMF_support] at hKsupp; exact hKsupp
    simp only [hK, ↓reduceDIte, PMF.mem_support_map_iff] at hs'_mem2
    rcases hs'_mem2 with ⟨u, husupp, rfl⟩
    have hu : u ∈ K := by rw [uniformFinsetPMF_support] at husupp; exact husupp
    exact Or.inr ⟨hunsat, K, hK, u, hu, rfl⟩

/-- Almost-everywhere one-step support invariant along a flip-indexed restarted `SRWA` path. -/
lemma ae_srwaRestarted_step_support (G : CNFFormula n) (hG : SatisfiableCNF G) (t_restart : ℕ)
    (ν : Measure (SRWARestartState n t_restart)) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw ν (srwaRestartedKernel G hG t_restart)),
      ∀ t : ℕ, if (ω t).rem.val = 0 then
        ∃ γ : Fin n → Bool,
          (evalCNF G γ = true ∧ ω (t + 1) = ⟨γ, γ, none, ⟨t_restart, Nat.lt_succ_self _⟩⟩) ∨
          (evalCNF G γ = false ∧ ∃ K ∈ unsatClauses G γ, ∃ u ∈ K,
            ω (t + 1) = ⟨flipVar γ u.var, γ, some K, ⟨t_restart - 1, by omega⟩⟩)
      else
        (evalCNF G (ω t).assign = true ∧
          ω (t + 1) = ⟨(ω t).assign, (ω t).assign, none, (ω t).rem⟩) ∨
        (evalCNF G (ω t).assign = false ∧ ∃ K ∈ unsatClauses G (ω t).assign, ∃ u ∈ K,
          ω (t + 1) = ⟨flipVar (ω t).assign u.var, (ω t).assign, some K,
            ⟨(ω t).rem.val - 1, by omega⟩⟩) := by
  let R : SRWARestartState n t_restart → SRWARestartState n t_restart → Prop := fun s₁ s₂ ↦
    if s₁.rem.val = 0 then
      ∃ γ : Fin n → Bool,
        (evalCNF G γ = true ∧ s₂ = ⟨γ, γ, none, ⟨t_restart, Nat.lt_succ_self _⟩⟩) ∨
        (evalCNF G γ = false ∧ ∃ K ∈ unsatClauses G γ, ∃ u ∈ K,
          s₂ = ⟨flipVar γ u.var, γ, some K, ⟨t_restart - 1, by omega⟩⟩)
    else
      (evalCNF G s₁.assign = true ∧ s₂ = ⟨s₁.assign, s₁.assign, none, s₁.rem⟩) ∨
      (evalCNF G s₁.assign = false ∧ ∃ K ∈ unsatClauses G s₁.assign, ∃ u ∈ K,
        s₂ = ⟨flipVar s₁.assign u.var, s₁.assign, some K, ⟨s₁.rem.val - 1, by omega⟩⟩)
  refine ae_markovChainLaw_step_rel ν (srwaRestartedKernel G hG t_restart) R fun s₁ ↦ ?_
  rw [srwaRestartedKernel_apply,
    PMF.toMeasure_apply_eq_zero_iff _ (Set.to_countable _).measurableSet, Set.disjoint_left]
  intro s₂ hs₂ hnotR
  have hpos : srwaRestartedStepPMF G hG t_restart s₁ s₂ ≠ 0 := (PMF.mem_support_iff _ _).mp hs₂
  refine hnotR ?_
  dsimp only [R]
  rw [srwaRestartedStepPMF] at hpos
  by_cases h0 : s₁.rem.val = 0
  · simp only [h0, ↓reduceIte] at hpos ⊢
    have hmem : s₂ ∈ ((uniformFintypePMF (Fin n → Bool)).bind fun γ ↦
        oneFlipPMF G hG t_restart γ ⟨t_restart, Nat.lt_succ_self _⟩).support :=
      (PMF.mem_support_iff _ _).mpr hpos
    rw [PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨γ, _, hγs₂⟩
    exact ⟨γ, oneFlipPMF_support_rel G hG t_restart γ ⟨t_restart, Nat.lt_succ_self _⟩ s₂
      ((PMF.mem_support_iff _ _).mp hγs₂)⟩
  · simp only [h0, ↓reduceIte] at hpos ⊢
    exact oneFlipPMF_support_rel G hG t_restart s₁.assign s₁.rem s₂ hpos

private lemma ae_srwaRestartedFlipsReal_eq_assignRemFlips (G : CNFFormula n) (hG : SatisfiableCNF G)
    (t_restart : ℕ) (ht : 0 < t_restart) (ν : Measure (SRWARestartState n t_restart)) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw ν (srwaRestartedKernel G hG t_restart)),
      srwaRestartedFlipsReal ω =
        assignRemFlips G t_restart (fun t ↦ ((ω t).assign, (ω t).rem)) := by
  filter_upwards [ae_srwaRestarted_step_support G hG t_restart ν] with ω hstep
  rw [srwaRestartedFlipsReal_apply, assignRemFlips_def]
  refine tsum_congr fun m ↦ ?_
  have hm := hstep m
  by_cases h0 : (ω m).rem.val = 0
  · simp only [h0, ↓reduceIte] at hm ⊢
    rcases hm with ⟨γ, ⟨_, hnext⟩ | ⟨_, K, _, u, _, hnext⟩⟩
    · rw [hnext]; simp
    · rw [hnext]; simp [show t_restart - 1 < t_restart by omega]
  · simp only [h0, ↓reduceIte] at hm ⊢
    rcases hm with ⟨hsat, hnext⟩ | ⟨hunsat, K, _, u, _, hnext⟩
    · rw [hnext, hsat]; simp
    · rw [hnext, hunsat]; simp

private def restartedFiniteCaseCyl {t_restart : ℕ} (ht : 0 < t_restart) (L : CNFFormula n)
    (d : Fin (t_restart + 1)) (c : ℕ) (β : Fin n → Bool) (x : Fin n) :
    Set (Fin (c + 2) → SRWARestartState n t_restart) :=
  {w | (∃ K ∈ L, (w (Fin.last (c + 1))).chosen = some K) ∧
    (∀ j : Fin (c + 2), 1 ≤ j.1 → j.1 ≤ c → ¬∃ K ∈ L, (w j).chosen = some K) ∧
    (w (Fin.last (c + 1))).preAssign = β ∧
    (w (Fin.last (c + 1))).assign = flipVar β x ∧
    (w (Fin.last (c + 1))).rem = restartRemAfter ht d (c + 1)}

/-- Counter recursion for restarted `SRWA` (`app:AllowingRestarts`, `main.tex:3413-3416`), valid
for every flip index `c : ℕ` and every initial counter `d : Fin (t_restart + 1)` (including
multi-restart regimes `c + 1 > d.val`): conditioning on `FirstSel(c + 1) ∩ FromToIn_c(β) ∩
Flip(c, β, x)` adds `c + 1` flips and restarts the residual expectation from `flipVar β x` with
exact modular counter `restartRemAfter ht d (c + 1) = (d - (c + 1)) mod t_restart`. -/
theorem srwaRestartedER_counter_recursion (F L : CNFFormula n) (hFL : SatisfiableCNF (F ∪ L))
    (t_restart : ℕ) (ht : 0 < t_restart) (α β : Fin n → Bool) (d : Fin (t_restart + 1))
    (c : ℕ) (x : Fin n)
    (hE : srwaRestartedPathLaw (F ∪ L) hFL t_restart α d
      (restartedFirstSelEvent L c ∩ restartedWalkAtEvent c β ∩ restartedFlipAtEvent c β x) ≠ 0) :
    ∫⁻ ω, srwaRestartedFlipsReal ω
        ∂((srwaRestartedPathLaw (F ∪ L) hFL t_restart α d)[|
          restartedFirstSelEvent L c ∩ restartedWalkAtEvent c β ∩ restartedFlipAtEvent c β x]) =
      (c + 1 : ℝ≥0∞) + srwaRestartedER (F ∪ L) hFL t_restart (flipVar β x)
        (restartRemAfter ht d (c + 1)) := by
  let μ := srwaRestartedPathLaw (F ∪ L) hFL t_restart α d
  let E : Set (ℕ → SRWARestartState n t_restart) :=
    restartedFirstSelEvent L c ∩ restartedWalkAtEvent c β ∩ restartedFlipAtEvent c β x
  let A := restartedFiniteCaseCyl ht L d c β x
  let pre := TauCeti.Probability.prefixProj (SRWARestartState n t_restart) (c + 2) ⁻¹' A
  let d' : Fin (t_restart + 1) := restartRemAfter ht d (c + 1)
  have hae : ∀ᵐ ω ∂μ, (ω ∈ E ↔ ω ∈ pre) ∧
      (ω ∈ E → ∀ j < c + 1, (ω (j + 1)).chosen.isSome = true) ∧
      srwaRestartedFlipsReal (shiftN _ (c + 1) ω) =
        assignRemFlips (F ∪ L) t_restart
          (fun t ↦ ((shiftN _ (c + 1) ω t).assign, (shiftN _ (c + 1) ω t).rem)) := by
    dsimp only [μ]; rw [srwaRestartedPathLaw_def]
    filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
        (srwaRestartedKernel (F ∪ L) hFL t_restart) ⟨α, α, none, d⟩,
      ae_srwaRestarted_step_support (F ∪ L) hFL t_restart _] with ω h0 hstep
    have hnone_abs : ∀ m : ℕ, 1 ≤ m → (ω m).chosen = none →
        ∀ k, m ≤ k → (ω k).chosen = none ∧ 0 < (ω k).rem.val ∧
          evalCNF (F ∪ L) (ω k).assign = true := by
      intro m hm hch k hmk
      have hbase : (ω m).chosen = none ∧ 0 < (ω m).rem.val ∧
          evalCNF (F ∪ L) (ω m).assign = true := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have hs := hstep m'
        by_cases hrem0 : (ω m').rem.val = 0
        · simp only [hrem0, ↓reduceIte] at hs
          rcases hs with ⟨γ, ⟨hsat, hnext⟩ | ⟨_, K, _, u, _, hnext⟩⟩
          · rw [hnext]; exact ⟨rfl, ht, hsat⟩
          · rw [hnext] at hch; cases hch
        · simp only [hrem0, ↓reduceIte] at hs
          rcases hs with ⟨hsat, hnext⟩ | ⟨_, K, _, u, _, hnext⟩
          · rw [hnext]; exact ⟨rfl, Nat.pos_of_ne_zero hrem0, hsat⟩
          · rw [hnext] at hch; cases hch
      induction k with
      | zero => omega
      | succ k ihk =>
        rcases Nat.eq_or_lt_of_le hmk with rfl | hlt
        · exact hbase
        · obtain ⟨_, hremk, hsatk⟩ := ihk (by omega)
          have hs := hstep k
          simp only [Nat.ne_of_gt hremk, ↓reduceIte] at hs
          rcases hs with ⟨_, hnext⟩ | ⟨hunsat, _⟩
          · rw [hnext]; exact ⟨rfl, hremk, hsatk⟩
          · rw [hsatk] at hunsat; cases hunsat
    have hflips_and_rem : ω ∈ E → ∀ k ≤ c + 1,
        (1 ≤ k → (ω k).chosen.isSome = true ∧ (ω k).rem = restartRemAfter ht d k) := by
      intro hmem k hkc hk1
      have hsel := (mem_restartedFirstSelEvent_iff.mp hmem.1.1).1
      rw [restartedSelInd_apply] at hsel
      have hex : ∃ K ∈ L, (ω (c + 1)).chosen = some K := by by_contra h; simp [h] at hsel
      rcases hex with ⟨K, _, hKch⟩
      have hsome : ∀ m, 1 ≤ m → m ≤ c + 1 → (ω m).chosen.isSome = true := fun m hm1 hmc ↦ by
        cases hcm : (ω m).chosen with
        | none =>
          have hbad := (hnone_abs m hm1 hcm (c + 1) hmc).1
          rw [hKch] at hbad; cases hbad
        | some _ => rfl
      refine ⟨hsome k hk1 hkc, ?_⟩
      induction k with
      | zero => omega
      | succ k ihk =>
        have hstepk := hstep k
        have hch_some : (ω (k + 1)).chosen.isSome = true := hsome (k + 1) (Nat.succ_pos _) hkc
        have hnext_rem : (ω (k + 1)).rem = restartRemAfter ht (ω k).rem 1 := by
          apply Fin.ext
          rw [← restartRemAfter_step ht (ω k).rem]
          by_cases hrem0 : (ω k).rem.val = 0
          · simp only [hrem0, ↓reduceIte] at hstepk ⊢
            rcases hstepk with ⟨γ, ⟨_, hnext⟩ | ⟨_, _, _, _, _, hnext⟩⟩
            · rw [hnext] at hch_some; simp at hch_some
            · rw [hnext]
          · simp only [hrem0, ↓reduceIte] at hstepk ⊢
            rcases hstepk with ⟨_, hnext⟩ | ⟨_, _, _, _, _, hnext⟩
            · rw [hnext] at hch_some; simp at hch_some
            · rw [hnext]
        cases k with
        | zero => rw [hnext_rem, h0]
        | succ k' =>
          rw [hnext_rem, ihk (by omega) (Nat.succ_pos _), restartRemAfter_add_one]
    have hshift_eq : srwaRestartedFlipsReal (shiftN _ (c + 1) ω) =
        assignRemFlips (F ∪ L) t_restart
          (fun t ↦ ((shiftN _ (c + 1) ω t).assign, (shiftN _ (c + 1) ω t).rem)) := by
      rw [srwaRestartedFlipsReal_apply, assignRemFlips_def]
      refine tsum_congr fun m ↦ ?_
      simp only [shiftN_apply]
      have hm := hstep (m + (c + 1))
      rw [show m + 1 + (c + 1) = m + (c + 1) + 1 by omega]
      by_cases hrem0 : (ω (m + (c + 1))).rem.val = 0
      · simp only [hrem0, ↓reduceIte] at hm ⊢
        rcases hm with ⟨γ, ⟨_, hnext⟩ | ⟨_, _, _, _, _, hnext⟩⟩
        · rw [hnext]; simp
        · rw [hnext]; simp [show t_restart - 1 < t_restart by omega]
      · simp only [hrem0, ↓reduceIte] at hm ⊢
        rcases hm with ⟨hsat, hnext⟩ | ⟨hunsat, _, _, _, _, hnext⟩
        · rw [hnext, hsat]; simp
        · rw [hnext, hunsat]; simp
    refine ⟨⟨fun hmem ↦ ?_, fun hpre ↦ ?_⟩,
      fun hmem j hj ↦ (hflips_and_rem hmem (j + 1) (by omega) (Nat.succ_pos _)).1, hshift_eq⟩
    · have hsel := (mem_restartedFirstSelEvent_iff.mp hmem.1.1).1
      rw [restartedSelInd_apply] at hsel
      have hex : ∃ K ∈ L, (ω (c + 1)).chosen = some K := by by_contra h; simp [h] at hsel
      refine ⟨hex, fun j hj1 hjc ↦ ?_, mem_restartedWalkAtEvent_iff.mp hmem.1.2,
        (mem_restartedFlipAtEvent_iff.mp hmem.2).2,
        (hflips_and_rem hmem (c + 1) le_rfl (Nat.succ_pos _)).2⟩
      have hj0 :=
        (mem_restartedFirstSelEvent_iff.mp hmem.1.1).2 j.1 (Finset.mem_Icc.mpr ⟨hj1, hjc⟩)
      rw [restartedSelInd_apply] at hj0; by_contra h
      simp only [TauCeti.Probability.prefixProj_apply] at h
      rw [ite_eq_left_iff.mpr fun nh ↦ (nh h).elim] at hj0; exact Nat.one_ne_zero hj0
    · rcases hpre with ⟨hc1, hj, hβ, hx, _⟩
      refine ⟨⟨⟨ite_eq_left_iff.mpr fun nh ↦ (nh hc1).elim, fun j hjm ↦ ?_⟩, hβ⟩, hβ, hx⟩
      have hjm' := Finset.mem_Icc.mp hjm
      exact ite_eq_right_iff.mpr fun hh ↦ (hj ⟨j, by omega⟩ hjm'.1 hjm'.2 hh).elim
  have hEeq : (E : Set (ℕ → SRWARestartState n t_restart)) =ᵐ[μ] pre :=
    hae.mono fun ω hω ↦ hω.1
  have hμE : μ E = μ pre := measure_congr hEeq
  have hmul : μ E * ∫⁻ ω, srwaRestartedFlipsReal ω ∂(μ[|E]) =
      μ E * ((c + 1 : ℝ≥0∞) + srwaRestartedER (F ∪ L) hFL t_restart (flipVar β x) d') := by
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hE (measure_ne_top _ _), one_mul]
    have haerest : ∀ᵐ ω ∂(μ.restrict E), srwaRestartedFlipsReal ω = (c + 1 : ℝ≥0∞) +
        assignRemFlips (F ∪ L) t_restart
          (fun t ↦ ((shiftN _ (c + 1) ω t).assign, (shiftN _ (c + 1) ω t).rem)) := by
      rw [ae_restrict_iff' (measurableSet_restartedEvents L c β x)]
      filter_upwards [hae] with ω hω hmem
      rw [srwaRestartedFlipsReal_shiftN (hω.2.1 hmem), hω.2.2, Nat.cast_add, Nat.cast_one]
    rw [lintegral_congr_ae haerest, lintegral_add_left measurable_const, lintegral_const,
      Measure.restrict_apply_univ, mul_add, mul_comm _ (μ E), hμE, Measure.restrict_congr_set hEeq]
    congr 1
    dsimp only [pre, μ]; rw [srwaRestartedPathLaw_def]
    have hlast : ∀ w ∈ A, ((w (Fin.last (c + 1))).assign, (w (Fin.last (c + 1))).rem) =
        (flipVar β x, d') := fun w hw ↦ Prod.ext hw.2.2.2.1 hw.2.2.2.2
    rw [markovChainLaw_dirac_setLIntegral_prefixProj_shiftN
      (srwaRestartedKernel (F ∪ L) hFL t_restart)
      (fun s ↦ (s.assign, s.rem)) (measurable_of_countable _)
      (fun _ _ h ↦ srwaRestartedKernel_congr _ _ _ h) (c + 1) ⟨α, α, none, d⟩
      ⟨flipVar β x, flipVar β x, none, d'⟩ (flipVar β x, d') rfl (A := A)
      (Set.to_countable _).measurableSet hlast (measurable_assignRemFlips _ _)]
    congr 1
    rw [srwaRestartedER_apply, srwaRestartedPathLaw_def]
    exact (lintegral_congr_ae
      (ae_srwaRestartedFlipsReal_eq_assignRemFlips (F ∪ L) hFL t_restart ht _)).symm
  exact (ENNReal.mul_right_inj hE (measure_ne_top _ _)).mp hmul

/-- Concrete multi-restart non-vacuity witness for `srwaRestartedER_counter_recursion`:
with `t_restart = 2`, initial counter `d = 1`, and `c = 1` (`c + 1 = 2 > 1 = d`, so a restart
occurs between flip 1 and flip 2), the conditioning event on `exampleBaseFormula ∪ {(y)}` has
strictly positive probability and satisfies the modular counter recursion with residue `1`. -/
theorem srwaRestartedER_counter_recursion_multiRestart_nonvacuity :
    ∃ (n t_restart : ℕ) (ht : 0 < t_restart) (F L : CNFFormula n)
      (hFL : SatisfiableCNF (F ∪ L)) (α β : Fin n → Bool) (d : Fin (t_restart + 1))
      (c : ℕ) (x : Fin n),
      IsProperCNF F ∧ SatisfiableCNF F ∧ Disjoint F L ∧ EntailsSet F L ∧
      d.val < c + 1 ∧ (restartRemAfter ht d (c + 1)).val = 1 ∧
      srwaRestartedPathLaw (F ∪ L) hFL t_restart α d
        (restartedFirstSelEvent L c ∩ restartedWalkAtEvent c β ∩ restartedFlipAtEvent c β x) ≠ 0 ∧
      ∫⁻ ω, srwaRestartedFlipsReal ω
          ∂((srwaRestartedPathLaw (F ∪ L) hFL t_restart α d)[|
            restartedFirstSelEvent L c ∩ restartedWalkAtEvent c β ∩ restartedFlipAtEvent c β x]) =
        (c + 1 : ℝ≥0∞) + srwaRestartedER (F ∪ L) hFL t_restart (flipVar β x)
          (restartRemAfter ht d (c + 1)) := by
  let F : CNFFormula 2 := exampleBaseFormula
  let cly : Clause 2 := {⟨1, true⟩}
  let L : CNFFormula 2 := {cly}
  let cl00 : Clause 2 := {⟨0, true⟩, ⟨1, true⟩}
  let hB := exampleBaseFormula_nonvacuity
  have hFsat : SatisfiableCNF F := hB.2.2.1
  have hLyMem : cly ∈ resIter 2 1 F \ F := hB.2.2.2.2.1
  have hDisj : Disjoint F L := Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp hLyMem).2
  have hEnt : EntailsSet F L := (entailsSet_iff F L).mpr fun K hK ↦ by
    rw [Finset.mem_singleton.mp hK]
    exact (entailsSet_iff _ _).mp (entailsSet_resIter 2 1 F) _ (Finset.mem_sdiff.mp hLyMem).1
  have hFL : SatisfiableCNF (F ∪ L) := satisfiableCNF_union_of_entailsSet hFsat hEnt
  let α : Fin 2 → Bool := fun _ ↦ false
  let γ₁ : Fin 2 → Bool := flipVar α 0
  let γ₂ : Fin 2 → Bool := flipVar α 1
  let d : Fin 3 := ⟨1, by omega⟩
  let s₀ : SRWARestartState 2 2 := ⟨α, α, none, d⟩
  let s₁ : SRWARestartState 2 2 := ⟨γ₁, α, some cl00, ⟨0, by omega⟩⟩
  let s₂ : SRWARestartState 2 2 := ⟨γ₂, α, some cly, ⟨1, by omega⟩⟩
  let κ := srwaRestartedKernel (F ∪ L) hFL 2
  have hstep01 : κ s₀ {s₁} ≠ 0 := by
    rw [srwaRestartedKernel_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      srwaRestartedStepPMF_def]
    have hunsat : evalCNF (F ∪ L) α = false := by
      dsimp only [F, L, cly, α]; rw [evalCNF_apply, exampleBaseFormula_def]; decide
    simp only [s₀, d, Nat.one_ne_zero, ↓reduceIte, hunsat, Bool.false_eq_true]
    have hcl00 : cl00 ∈ unsatClauses (F ∪ L) α := by
      dsimp only [F, L, cly, cl00, α]; rw [mem_unsatClauses_iff, exampleBaseFormula_def]; decide
    have hu0 : (⟨0, true⟩ : Literal 2) ∈ cl00 := by decide
    have hs1_supp : s₁ ∈ ((srwaStepPMF (F ∪ L) hFL ⟨α, none⟩).map
        fun s' ↦ ⟨s'.assign, α, s'.chosen, ⟨0, by omega⟩⟩).support := by
      rw [PMF.mem_support_map_iff]
      refine ⟨⟨γ₁, some cl00⟩, ?_, rfl⟩
      rw [srwaStepPMF_of_evalCNF_false hFL hunsat, PMF.mem_support_bind_iff]
      refine ⟨cl00, ?_, ?_⟩
      · rw [uniformFinsetPMF_support]; exact hcl00
      · simp only [hcl00, ↓reduceDIte, PMF.mem_support_map_iff]
        exact ⟨⟨0, true⟩, by rw [uniformFinsetPMF_support]; exact hu0, rfl⟩
    exact (PMF.mem_support_iff _ _).mp hs1_supp
  have hstep12 : κ s₁ {s₂} ≠ 0 := by
    rw [srwaRestartedKernel_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      srwaRestartedStepPMF_def]
    simp only [s₁, ↓reduceIte]
    have hunsat : evalCNF (F ∪ L) α = false := by
      dsimp only [F, L, cly, α]; rw [evalCNF_apply, exampleBaseFormula_def]; decide
    have hcly : cly ∈ unsatClauses (F ∪ L) α := by
      dsimp only [F, L, cly, α]; rw [mem_unsatClauses_iff, exampleBaseFormula_def]; decide
    have hu1 : (⟨1, true⟩ : Literal 2) ∈ cly := by decide
    have hs2_supp : s₂ ∈ ((uniformFintypePMF (Fin 2 → Bool)).bind fun γ ↦
        if evalCNF (F ∪ L) γ = true then PMF.pure ⟨γ, γ, none, ⟨2, by omega⟩⟩
        else (srwaStepPMF (F ∪ L) hFL ⟨γ, none⟩).map
          fun s' ↦ ⟨s'.assign, γ, s'.chosen, ⟨1, by omega⟩⟩).support := by
      rw [PMF.mem_support_bind_iff]
      refine ⟨α, ?_, ?_⟩
      · rw [PMF.mem_support_iff, uniformFintypePMF_apply]; simp
      · simp only [hunsat, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff]
        refine ⟨⟨γ₂, some cly⟩, ?_, rfl⟩
        rw [srwaStepPMF_of_evalCNF_false hFL hunsat, PMF.mem_support_bind_iff]
        refine ⟨cly, ?_, ?_⟩
        · rw [uniformFinsetPMF_support]; exact hcly
        · simp only [hcly, ↓reduceDIte, PMF.mem_support_map_iff]
          exact ⟨⟨1, true⟩, by rw [uniformFinsetPMF_support]; exact hu1, rfl⟩
    exact (PMF.mem_support_iff _ _).mp hs2_supp
  let E : Set (ℕ → SRWARestartState 2 2) :=
    restartedFirstSelEvent L 1 ∩ restartedWalkAtEvent 1 α ∩ restartedFlipAtEvent 1 α 1
  have hE : srwaRestartedPathLaw (F ∪ L) hFL 2 α d E ≠ 0 := by
    let P2 : Set (ℕ → SRWARestartState 2 2) := {ω | ω 1 = s₁ ∧ ω 2 = s₂}
    have hsub : P2 ⊆ E := fun ω ⟨h1, h2⟩ ↦ by
      have hcl_not_L : cl00 ∉ L := by dsimp only [L, cl00, cly]; decide
      refine ⟨⟨⟨?_, fun j hj ↦ ?_⟩, ?_⟩, ?_, ?_⟩
      · rw [restartedSelInd_apply, h2]; simp [s₂, L]
      · have hj1 : j = 1 := by have := Finset.mem_Icc.mp hj; omega
        subst hj1; rw [restartedSelInd_apply, h1]
        exact ite_eq_right_iff.mpr fun ⟨K, hKL, hKeq⟩ ↦
          (hcl_not_L (Option.some.inj hKeq ▸ hKL)).elim
      · rw [mem_restartedWalkAtEvent_iff, h2]
      · rw [h2]
      · rw [h2]
    have hP2_pos : srwaRestartedPathLaw (F ∪ L) hFL 2 α d P2 ≠ 0 := by
      rw [srwaRestartedPathLaw_def]
      have hcyl : P2 = (fun ω : ℕ → SRWARestartState 2 2 ↦ (ω 1, ω 2)) ⁻¹' {(s₁, s₂)} := by
        ext ω; simp [P2]
      rw [hcyl]
      have hstep_pos : κ s₀ {s₁} * κ s₁ {s₂} ≤
          TauCeti.Probability.markovChainLaw (Measure.dirac s₀) κ
            ((fun ω ↦ (ω 1, ω 2)) ⁻¹' {(s₁, s₂)}) := by
        have h1 := markovChainLaw_dirac_lintegral_unfold κ s₀
          ((measurable_const (a := (1 : ℝ≥0∞))).indicator
            ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)
              (measurableSet_singleton (s₁, s₂))))
        rw [lintegral_indicator_const ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)
          (measurableSet_singleton (s₁, s₂))), one_mul] at h1
        rw [h1]
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ s₁))
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        have h2 := markovChainLaw_dirac_lintegral_unfold κ s₁
          ((measurable_const (a := (1 : ℝ≥0∞))).indicator
            (((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
              (measurableSet_singleton (s₁, s₂))))
        have hpre1 : ∀ ω', Set.indicator ((fun ω ↦ (ω 1, ω 2)) ⁻¹' {(s₁, s₂)}) (fun _ ↦ (1 : ℝ≥0∞))
            (consPath s₀ ω') = Set.indicator ((fun ω ↦ (ω 0, ω 1)) ⁻¹' {(s₁, s₂)})
            (fun _ ↦ (1 : ℝ≥0∞)) ω' := fun ω' ↦ by
          by_cases h : (ω' 0, ω' 1) = (s₁, s₂) <;>
            simp [Set.indicator, Set.mem_preimage, consPath_succ, h]
        simp_rw [hpre1]
        rw [h2]
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ s₂))
        have hpre2 : ∀ ω', Set.indicator ((fun ω ↦ (ω 0, ω 1)) ⁻¹' {(s₁, s₂)}) (fun _ ↦ (1 : ℝ≥0∞))
            (consPath s₁ ω') = Set.indicator {ω | ω 0 = s₂} (fun _ ↦ (1 : ℝ≥0∞)) ω' := fun ω' ↦ by
          by_cases h : ω' 0 = s₂ <;>
            simp [Set.indicator, Set.mem_preimage, consPath_zero, consPath_succ, h]
        simp_rw [hpre2]
        have hae2 : ∀ᵐ ω' ∂(TauCeti.Probability.markovChainLaw (Measure.dirac s₂) κ),
            Set.indicator {ω | ω 0 = s₂} (fun _ ↦ (1 : ℝ≥0∞)) ω' = 1 :=
          (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ s₂).mono fun ω' h0' ↦ by
            simp [h0']
        rw [lintegral_congr_ae hae2, lintegral_const, measure_univ, mul_one, mul_one]
      exact ne_of_gt (lt_of_lt_of_le (ENNReal.mul_pos hstep01 hstep12) hstep_pos)
    exact fun h0 ↦ hP2_pos (measure_mono_null hsub h0)
  exact ⟨2, 2, zero_lt_two, F, L, hFL, α, α, d, 1, 1, hB.1, hFsat, hDisj, hEnt, by decide,
    by rw [restartRemAfter_val]; decide, hE,
    srwaRestartedER_counter_recursion F L hFL 2 zero_lt_two α α d 1 1 hE⟩

end AllowingRestarts

end Papers.arxiv_2210_13159
