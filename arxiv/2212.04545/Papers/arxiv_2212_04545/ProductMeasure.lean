module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F Rousse, M Carlsson, M Ogren, B Kalischer
   Wellander, "The role of super-spreaders in modeling of SARS-CoV-2", arXiv:2212.04545 (v1),
   https://arxiv.org/abs/2212.04545, DOI: https://doi.org/10.1016/j.idm.2022.10.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04545.Distributions
public import Papers.arxiv_2212_04545.LimitLemmas


/-!
# Product Probability Space and Perturbation Bounds for AB-Model 1

This module constructs the canonical discrete product probability measure `abmMeasure` for
Agent-Based Model 1 on `(Fin N → ℕ) × (Fin T → StepData N)` (i.i.d. offspring capacities
`X_k ~ ν`, uniform daily contact permutations, and independent daily Bernoulli `E → I` and `I → R`
transitions), proves coordinate-marginalization formulas (`tsum_iidPMF_coord_mul`), and bounds
the expected state-perturbation count (`expected_stateDiffCount_le`).

All declarations are confined to `namespace Papers.arxiv_2212_04545`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2212_04545

@[expose] public section

/-! ### Finite-Horizon Product Probability Measure for AB-Model 1 -/

/-- Finite-horizon sample space `(Fin N → ℕ) × (Fin T → StepData N)` for `N` agents over `T`
days in Agent-Based Model 1. -/
abbrev ABMSampleSpace (N T : ℕ) : Type :=
  (Fin N → ℕ) × (Fin T → StepData N)

/-- Default deterministic step data used to pad `Fin T → StepData N` to `ℕ → StepData N` beyond
the horizon `T`. -/
def defaultStepData (N : ℕ) : StepData N :=
  (Equiv.refl (Fin N), fun _ ↦ false, fun _ ↦ false)

/-- Extend a finite-horizon sequence `steps : Fin T → StepData N` to `ℕ → StepData N`. -/
def extendSteps {N T : ℕ} (steps : Fin T → StepData N) (t : ℕ) : StepData N :=
  if h : t < T then steps ⟨t, h⟩ else defaultStepData N

lemma extendSteps_def {N T : ℕ} (steps : Fin T → StepData N) (t : ℕ) :
    extendSteps steps t = if h : t < T then steps ⟨t, h⟩ else defaultStepData N := rfl

/-- `abmState` at day `t` unfolds `extendSteps`. -/
theorem abmState_extendSteps_eq {N T : ℕ} (γ ε : ℝ) (x : Fin N → ℕ)
    (steps : Fin T → StepData N) (t : ℕ) :
    abmState N γ ε x (extendSteps steps) t =
      abmState N γ ε x (fun r ↦ if h : r < T then steps ⟨r, h⟩ else defaultStepData N) t := rfl

/-- Product `PMF` of `n` i.i.d. draws from `ν : PMF α`. -/
noncomputable def iidPMF {α : Type*} : (n : ℕ) → PMF α → PMF (Fin n → α)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, ν => ν.bind fun a ↦ (iidPMF n ν).map fun f ↦ Fin.cons a f

/-- Exact product formula `iidPMF n ν f = ∏ i : Fin n, ν (f i)`. -/
theorem iidPMF_apply {α : Type*} (n : ℕ) (ν : PMF α) (f : Fin n → α) :
    iidPMF n ν f = ∏ i : Fin n, ν (f i) := by
  classical
  induction n with
  | zero =>
    have hf : f = Fin.elim0 := Subsingleton.elim f Fin.elim0
    subst hf
    simp [iidPMF]
  | succ n ih =>
    unfold iidPMF
    rw [PMF.bind_apply, Fin.prod_univ_succ]
    have hinner : ∀ a : α,
        ((iidPMF n ν).map (Fin.cons a)) f =
          if a = f 0 then iidPMF n ν (Fin.tail f) else 0 := by
      intro a
      rw [PMF.map_apply]
      by_cases ha : a = f 0
      · subst ha
        rw [ite_eq_left rfl, tsum_eq_single (Fin.tail f)]
        · simp
        · intro g hg
          have hne : f ≠ Fin.cons (f 0) g := by
            intro heq
            apply hg
            have htail := congrArg Fin.tail heq
            simpa using htail.symm
          simp [hne]
      · rw [ite_eq_right ha]
        refine tsum_eq_zero_iff.mpr fun g ↦ ?_
        have hne : f ≠ Fin.cons a g := by
          intro heq
          apply ha
          have h0 := congrArg (fun h ↦ h 0) heq
          simpa using h0.symm
        simp [hne]
    simp_rw [hinner]
    rw [tsum_eq_single (f 0)]
    · rw [ite_eq_left rfl, ih (Fin.tail f)]
      rfl
    · intro a ha
      rw [ite_eq_right ha]
      simp

/-- Bernoulli `PMF` on `Bool` with success probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliBoolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one])

/-- Uniform `PMF` on permutations `Equiv.Perm (Fin N)`. -/
noncomputable def uniformPermPMF (N : ℕ) : PMF (Equiv.Perm (Fin N)) :=
  PMF.ofFintype (fun _ : Equiv.Perm (Fin N) ↦ (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel]
    · exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    · exact ENNReal.natCast_ne_top _)

/-- Single-day randomness `PMF` on `StepData N`. -/
noncomputable def stepPMF (N : ℕ) (σ γ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : PMF (StepData N) :=
  (uniformPermPMF N).bind fun perm ↦
    (iidPMF N (bernoulliBoolPMF σ hσ0 hσ1)).bind fun coinEI ↦
      (iidPMF N (bernoulliBoolPMF γ hγ0 hγ1)).map fun coinIR ↦
        (perm, coinEI, coinIR)

lemma stepPMF_def (N : ℕ) (σ γ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 =
      (uniformPermPMF N).bind fun perm ↦
        (iidPMF N (bernoulliBoolPMF σ hσ0 hσ1)).bind fun coinEI ↦
          (iidPMF N (bernoulliBoolPMF γ hγ0 hγ1)).map fun coinIR ↦
            (perm, coinEI, coinIR) := rfl

/-- Joint `PMF` on `ABMSampleSpace N T`. -/
noncomputable def abmTrajectoryPMF (N T : ℕ) (ν : PMF ℕ) (σ γ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    PMF (ABMSampleSpace N T) :=
  (iidPMF N ν).bind fun x ↦
    (iidPMF T (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1)).map fun steps ↦ (x, steps)

/-- Measurability on discrete `ABMSampleSpace N T` (equipped with `⊤` measurable space). -/
instance instMeasurableSpaceABMSampleSpace (N T : ℕ) : MeasurableSpace (ABMSampleSpace N T) := ⊤

theorem measurable_of_abmSampleSpace {N T : ℕ} {β : Type*} [MeasurableSpace β]
    (f : ABMSampleSpace N T → β) : Measurable f :=
  measurable_from_top

/-- Canonical probability measure `abmMeasure` on `ABMSampleSpace N T`. -/
noncomputable def abmMeasure (N T : ℕ) (ν : PMF ℕ) (σ γ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Measure (ABMSampleSpace N T) :=
  (abmTrajectoryPMF N T ν σ γ hσ0 hσ1 hγ0 hγ1).toMeasure

lemma abmMeasure_def (N T : ℕ) (ν : PMF ℕ) (σ γ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    abmMeasure N T ν σ γ hσ0 hσ1 hγ0 hγ1 =
      (abmTrajectoryPMF N T ν σ γ hσ0 hσ1 hγ0 hγ1).toMeasure := rfl

instance instIsProbabilityMeasureAbmMeasure (N T : ℕ) (ν : PMF ℕ) (σ γ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsProbabilityMeasure (abmMeasure N T ν σ γ hσ0 hσ1 hγ0 hγ1) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Product decomposition of `abmTrajectoryPMF N T ν σ γ (x, steps)`. -/
theorem abmTrajectoryPMF_apply (N T : ℕ) (ν : PMF ℕ) (σ γ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (x : Fin N → ℕ) (steps : Fin T → StepData N) :
    abmTrajectoryPMF N T ν σ γ hσ0 hσ1 hγ0 hγ1 (x, steps) =
      iidPMF N ν x * iidPMF T (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1) steps := by
  unfold abmTrajectoryPMF
  rw [PMF.bind_apply]
  have hinner : ∀ x' : Fin N → ℕ,
      ((iidPMF T (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1)).map fun s ↦ (x', s)) (x, steps) =
        if x' = x then iidPMF T (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1) steps else 0 := by
    intro x'
    rw [PMF.map_apply]
    by_cases hx : x' = x
    · subst hx
      rw [ite_eq_left rfl, tsum_eq_single steps]
      · simp
      · intro s hs
        simp [hs.symm]
    · rw [ite_eq_right hx]
      refine tsum_eq_zero_iff.mpr fun s ↦ ?_
      simp [Ne.symm hx]
  simp_rw [hinner]
  rw [tsum_eq_single x]
  · simp
  · intro x' hx'
    simp [hx']

private def insertNthEquiv {n : ℕ} (k : Fin (n + 1)) :
    (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) where
  toFun p := Fin.insertNth (α := fun _ ↦ ℕ) k p.1 p.2
  invFun x := (x k, fun i ↦ x (k.succAbove i))
  left_inv p := by
    ext
    · exact Fin.insertNth_apply_same (α := fun _ ↦ ℕ) k p.1 p.2
    · next i => exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) k p.1 p.2 i
  right_inv x := by
    ext m
    refine Fin.succAboveCases k ?_ ?_ m
    · exact Fin.insertNth_apply_same (α := fun _ ↦ ℕ) k (x k) _
    · intro i
      exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) k (x k) _ i

private lemma insertNth_eq_update {n : ℕ} (k : Fin (n + 1)) (a : ℕ) (y : Fin n → ℕ) :
    Fin.insertNth (α := fun _ ↦ ℕ) k a y =
      Function.update (Fin.insertNth (α := fun _ ↦ ℕ) k 0 y) k a := by
  ext m
  refine Fin.succAboveCases k ?_ ?_ m
  · rw [Fin.insertNth_apply_same (α := fun _ ↦ ℕ) k a y, Function.update_self]
  · intro i
    rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) k a y i,
      Function.update_of_ne (k.succAbove_ne i),
      Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) k 0 y i]

private lemma summable_fin_prod (n : ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hf : Summable f) :
    Summable (fun y : Fin n → ℕ ↦ ∏ m : Fin n, f (y m)) := by
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    have h0 : (fun y : Fin 0 → ℕ ↦ ∏ m : Fin 0, f (y m)) = fun _ ↦ 1 := by
      ext y; simp
    rw [h0]
    exact hasSum_single (0 : Fin 0 → ℕ) (fun y hy ↦ absurd (Subsingleton.elim y 0) hy)
  | succ n ih =>
    let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
      { toFun := fun y ↦ (y 0, Fin.tail y)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun y ↦ Fin.cons_self_tail y
        right_inv := fun ⟨a, z⟩ ↦ by ext i <;> simp }
    have hcongr : (fun p : ℕ × (Fin n → ℕ) ↦ ∏ m : Fin (n + 1), f (e.symm p m)) =
        (fun p : ℕ × (Fin n → ℕ) ↦ f p.1 * ∏ m : Fin n, f (p.2 m)) := by
      ext ⟨a, z⟩
      exact Fin.prod_univ_succ (fun m : Fin (n + 1) ↦ f (Fin.cons (α := fun _ ↦ ℕ) a z m))
    have hprod : Summable (fun p : ℕ × (Fin n → ℕ) ↦ f p.1 * ∏ m : Fin n, f (p.2 m)) :=
      Summable.mul_of_nonneg hf ih hf0 (fun z ↦ Finset.prod_nonneg fun _ _ ↦ hf0 _)
    rw [← hcongr] at hprod
    exact (e.symm.summable_iff).mp hprod

private lemma summable_prod_mul_bounded {α β : Type*} (u : α → ℝ) (v : β → ℝ) (w : β → ℝ)
    (hu0 : ∀ a, 0 ≤ u a) (hu : Summable u)
    (hv0 : ∀ b, 0 ≤ v b) (hv : Summable v)
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ b, |w b| ≤ C) :
    Summable (fun p : α × β ↦ u p.1 * (v p.2 * w p.2)) := by
  refine Summable.of_norm_bounded
    (Summable.mul_of_nonneg hu (hv.mul_right C) hu0 (fun _ ↦ mul_nonneg (hv0 _) hC))
    (fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hu0 p.1), abs_of_nonneg (hv0 p.2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw p.2) (hv0 p.2)) (hu0 p.1)

private lemma tsum_prod_factor {α β : Type*} (u : α → ℝ) (v : β → ℝ)
    (hu : Summable u) (hv : Summable v) (huv : Summable (fun p : α × β ↦ u p.1 * v p.2)) :
    ∑' p : α × β, u p.1 * v p.2 = (∑' a : α, u a) * (∑' b : β, v b) :=
  (hu.tsum_mul_tsum hv huv).symm

/-! ### Independent Coordinate Integration for `iidPMF` -/

/-- Marginalization of `iidPMF N ν` along a single coordinate `k : Fin N`: if `h : (Fin N → ℕ) → ℝ`
is independent of `x k`, then `∑' x, (iidPMF N ν x).toReal * g (x k) * h x` equals
`(∑' a, (ν a).toReal * g a) * ∑' x, (iidPMF N ν x).toReal * h x`. -/
theorem tsum_iidPMF_coord_mul {N : ℕ} {ν : PMF ℕ} (k : Fin N)
    {g : ℕ → ℝ} (hg : Summable (fun a : ℕ ↦ (ν a).toReal * |g a|))
    {h : (Fin N → ℕ) → ℝ} (hh_bound : ∃ C : ℝ, ∀ x, |h x| ≤ C)
    (hh_indep : ∀ x : Fin N → ℕ, ∀ a : ℕ, h (Function.update x k a) = h x) :
    ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal * g (x k) * h x =
      (∑' a : ℕ, (ν a).toReal * g a) *
        (∑' x : Fin N → ℕ, (iidPMF N ν x).toReal * h x) := by
  cases N with
  | zero => exact Fin.elim0 k
  | succ n =>
    have hprod_split : ∀ (a : ℕ) (y : Fin n → ℕ),
        (iidPMF (n + 1) ν (Fin.insertNth (α := fun _ ↦ ℕ) k a y)).toReal =
          (ν a).toReal * (∏ i : Fin n, (ν (y i)).toReal) := by
      intro a y
      rw [iidPMF_apply, ENNReal.toReal_prod, Fin.prod_univ_succAbove _ k,
        Fin.insertNth_apply_same (α := fun _ ↦ ℕ) k a y]
      have hsub : (∏ i : Fin n,
          (ν (Fin.insertNth (α := fun _ ↦ ℕ) k a y (k.succAbove i))).toReal) =
          ∏ i : Fin n, (ν (y i)).toReal :=
        Finset.prod_congr rfl fun i _ ↦ by
          rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) k a y i]
      rw [hsub]
    have hpmf : Summable (fun a : ℕ ↦ (ν a).toReal) :=
      ENNReal.summable_toReal (by rw [ν.tsum_coe]; exact ENNReal.one_ne_top)
    have hrest_sum :=
      summable_fin_prod n (fun a ↦ (ν a).toReal) (fun _ ↦ ENNReal.toReal_nonneg) hpmf
    obtain ⟨C, hC⟩ := hh_bound
    set C' : ℝ := max C 0
    have hC'_nonneg : 0 ≤ C' := le_max_right C 0
    have hh_le_C' : ∀ y : Fin n → ℕ, |h (Fin.insertNth (α := fun _ ↦ ℕ) k 0 y)| ≤ C' :=
      fun y ↦ (hC _).trans (le_max_left C 0)
    have hh_rest : Summable (fun y : Fin n → ℕ ↦
        (∏ i : Fin n, (ν (y i)).toReal) * h (Fin.insertNth (α := fun _ ↦ ℕ) k 0 y)) := by
      refine Summable.of_norm_bounded (hrest_sum.mul_right C') (fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
        (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
      exact mul_le_mul_of_nonneg_left (hh_le_C' y)
        (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    have hinv_eq : ∀ (a : ℕ) (y : Fin n → ℕ),
        h (Fin.insertNth (α := fun _ ↦ ℕ) k a y) = h (Fin.insertNth (α := fun _ ↦ ℕ) k 0 y) := by
      intro a y
      rw [insertNth_eq_update, hh_indep]
    let F1 : ℕ × (Fin n → ℕ) → ℝ := fun p ↦
      ((ν p.1).toReal * g p.1) *
        ((∏ i : Fin n, (ν (p.2 i)).toReal) * h (Fin.insertNth (α := fun _ ↦ ℕ) k 0 p.2))
    have h1_eq : (fun p : ℕ × (Fin n → ℕ) ↦
        (iidPMF (n + 1) ν (insertNthEquiv k p)).toReal *
          g (insertNthEquiv k p k) * h (insertNthEquiv k p)) = F1 := by
      ext ⟨a, y⟩
      change (iidPMF (n + 1) ν (Fin.insertNth (α := fun _ ↦ ℕ) k a y)).toReal *
        g (Fin.insertNth (α := fun _ ↦ ℕ) k a y k) *
        h (Fin.insertNth (α := fun _ ↦ ℕ) k a y) = F1 (a, y)
      rw [hprod_split a y, Fin.insertNth_apply_same (α := fun _ ↦ ℕ) k a y, hinv_eq a y]
      dsimp only [F1]
      ring
    have h1 :
        ∑' x : Fin (n + 1) → ℕ, (iidPMF (n + 1) ν x).toReal * g (x k) * h x = ∑' p, F1 p :=
      ((insertNthEquiv k).tsum_eq _).symm.trans (congrArg tsum h1_eq)
    let F2 : ℕ × (Fin n → ℕ) → ℝ := fun p ↦
      (ν p.1).toReal *
        ((∏ i : Fin n, (ν (p.2 i)).toReal) * h (Fin.insertNth (α := fun _ ↦ ℕ) k 0 p.2))
    have hprod_sum2 :=
      summable_prod_mul_bounded (fun a ↦ (ν a).toReal)
        (fun y : Fin n → ℕ ↦ ∏ i : Fin n, (ν (y i)).toReal)
        (fun y : Fin n → ℕ ↦ h (Fin.insertNth (α := fun _ ↦ ℕ) k 0 y))
        (fun _ ↦ ENNReal.toReal_nonneg) hpmf
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hrest_sum
        hC'_nonneg hh_le_C'
    have h2_eq : (fun p : ℕ × (Fin n → ℕ) ↦
        (iidPMF (n + 1) ν (insertNthEquiv k p)).toReal * h (insertNthEquiv k p)) = F2 := by
      ext ⟨a, y⟩
      change (iidPMF (n + 1) ν (Fin.insertNth (α := fun _ ↦ ℕ) k a y)).toReal *
        h (Fin.insertNth (α := fun _ ↦ ℕ) k a y) = F2 (a, y)
      rw [hprod_split a y, hinv_eq a y]
      dsimp only [F2]
      ring
    have h2 :
        ∑' x : Fin (n + 1) → ℕ, (iidPMF (n + 1) ν x).toReal * h x =
          (∑' a : ℕ, (ν a).toReal) *
            (∑' y : Fin n → ℕ,
              (∏ i : Fin n, (ν (y i)).toReal) * h (Fin.insertNth (α := fun _ ↦ ℕ) k 0 y)) :=
      (((insertNthEquiv k).tsum_eq _).symm.trans (congrArg tsum h2_eq)).trans
        (tsum_prod_factor _ _ hpmf hh_rest hprod_sum2)
    have hsum1 : ∑' a : ℕ, (ν a).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), ν.tsum_coe, ENNReal.toReal_one]
    have hprod_sum1_bound :=
      summable_prod_mul_bounded (fun a ↦ (ν a).toReal * |g a|)
        (fun y : Fin n → ℕ ↦ ∏ i : Fin n, (ν (y i)).toReal)
        (fun y : Fin n → ℕ ↦ |h (Fin.insertNth (α := fun _ ↦ ℕ) k 0 y)|)
        (fun _ ↦ by positivity) hg
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hrest_sum
        hC'_nonneg (fun y ↦ by rw [abs_abs]; exact hh_le_C' y)
    have hprod_sum1 : Summable (fun p : ℕ × (Fin n → ℕ) ↦
        ((ν p.1).toReal * g p.1) *
          ((∏ i : Fin n, (ν (p.2 i)).toReal) * h (Fin.insertNth (α := fun _ ↦ ℕ) k 0 p.2))) := by
      refine hprod_sum1_bound.of_norm_bounded (fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
    have hg_abs : Summable (fun a ↦ |(ν a).toReal * g a|) := by
      convert hg using 1
      ext a
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [h1, h2, hsum1, one_mul]
    exact tsum_prod_factor (fun a ↦ (ν a).toReal * g a)
      (fun y : Fin n → ℕ ↦
        (∏ i : Fin n, (ν (y i)).toReal) * h (Fin.insertNth (α := fun _ ↦ ℕ) k 0 y))
      hg_abs.of_abs hh_rest hprod_sum1

/-- Zero-mean centered offspring variable `Y_k = X_k - R₀` has zero product expectation against any
bounded functional independent of `X_k`. -/
theorem tsum_iidPMF_centered_mul_eq_zero {N : ℕ} {ν : PMF ℕ} (hν : HasFiniteOffspringVariance ν)
    (k : Fin N) {h : (Fin N → ℕ) → ℝ} (hh_bound : ∃ C : ℝ, ∀ x, |h x| ≤ C)
    (hh_indep : ∀ x : Fin N → ℕ, ∀ a : ℕ, h (Function.update x k a) = h x) :
    ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal * ((x k : ℝ) - offspringMean ν) * h x = 0 := by
  have hm := hν.summable_mean
  have h1 : Summable (fun a : ℕ ↦ (ν a).toReal) :=
    ENNReal.summable_toReal (by rw [ν.tsum_coe]; exact ENNReal.one_ne_top)
  have hsum1 : ∑' a : ℕ, (ν a).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), ν.tsum_coe, ENNReal.toReal_one]
  have hg_abs : Summable (fun a : ℕ ↦ (ν a).toReal * |(a : ℝ) - offspringMean ν|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun a ↦ ?_)
      (hm.add (h1.mul_left |offspringMean ν|))
    have habs : |(a : ℝ) - offspringMean ν| ≤ (a : ℝ) + |offspringMean ν| := by
      have := abs_sub_le (a : ℝ) 0 (offspringMean ν)
      simpa using this
    calc
      (ν a).toReal * |(a : ℝ) - offspringMean ν|
        ≤ (ν a).toReal * ((a : ℝ) + |offspringMean ν|) :=
          mul_le_mul_of_nonneg_left habs ENNReal.toReal_nonneg
      _ = (a : ℝ) * (ν a).toReal + |offspringMean ν| * (ν a).toReal := by ring
  rw [tsum_iidPMF_coord_mul k hg_abs hh_bound hh_indep]
  have hzero : ∑' a : ℕ, (ν a).toReal * ((a : ℝ) - offspringMean ν) = 0 := by
    have heq : (fun a : ℕ ↦ (ν a).toReal * ((a : ℝ) - offspringMean ν)) =
        (fun a : ℕ ↦ (a : ℝ) * (ν a).toReal - offspringMean ν * (ν a).toReal) := by
      ext a; ring
    rw [heq, Summable.tsum_sub hm (h1.mul_left _), tsum_mul_left, hsum1]
    rw [offspringMean_def]; ring
  rw [hzero, zero_mul]

/-! ### `L²` Convergence of `p(t) - α i(t)` and Proposition `p1` -/

/-- Number of agents whose compartment at day `t` differs between offspring vectors `x` and `x'`. -/
noncomputable def stateDiffCount (N : ℕ) (γ ε : ℝ) (x x' : Fin N → ℕ)
    (steps : ℕ → StepData N) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun m : Fin N ↦
    abmState N γ ε x steps t m ≠ abmState N γ ε x' steps t m).card

lemma stateDiffCount_def (N : ℕ) (γ ε : ℝ) (x x' : Fin N → ℕ)
    (steps : ℕ → StepData N) (t : ℕ) :
    stateDiffCount N γ ε x x' steps t =
      (Finset.univ.filter fun m : Fin N ↦
        abmState N γ ε x steps t m ≠ abmState N γ ε x' steps t m).card := rfl

/-- Single-step perturbation bound for `nContactsStep` when only `x k` is zeroed out:
`|N_r(x) - N_r(x^{(k)})| ≤ γ x_k + 1 + γ ∑_{m ≠ k} x_m 1_{z_{m,r}(x) ≠ z_{m,r}(x^{(k)})}`. -/
theorem nContactsStep_diff_update_zero {N : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (x : Fin N → ℕ) (k : Fin N) (z z' : Fin N → Compartment) :
    ((nContactsStep N γ x z : ℝ) - (nContactsStep N γ (Function.update x k 0) z' : ℝ)) ≤
      γ * (x k : ℝ) + 1 +
        γ * ∑ m ∈ Finset.univ.erase k,
          if z m ≠ z' m then (x m : ℝ) else 0 := by
  let A : ℝ := γ * ∑ m : Fin N, if z m = .I then (x m : ℝ) else 0
  let B : ℝ := γ * ∑ m : Fin N, if z' m = .I then (Function.update x k 0 m : ℝ) else 0
  have hA0 : 0 ≤ A := mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  have hB0 : 0 ≤ B := mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  have hAB : A - B ≤ γ * (x k : ℝ) + γ * ∑ m ∈ Finset.univ.erase k,
      if z m ≠ z' m then (x m : ℝ) else 0 := by
    dsimp only [A, B]
    rw [← mul_sub, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hk_le : (if z k = .I then (x k : ℝ) else 0) -
        (if z' k = .I then (Function.update x k 0 k : ℝ) else 0) ≤ (x k : ℝ) := by
      simp only [Function.update_self, Nat.cast_zero, ite_self, sub_zero]
      split_ifs <;> simp [Nat.cast_nonneg]
    have hrest_le :
        (∑ m ∈ Finset.univ.erase k,
          ((if z m = .I then (x m : ℝ) else 0) -
            (if z' m = .I then (Function.update x k 0 m : ℝ) else 0))) ≤
        ∑ m ∈ Finset.univ.erase k, if z m ≠ z' m then (x m : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro m hm
      have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
      rw [Function.update_of_ne hmk]
      by_cases hzm : z m = z' m
      · rw [hzm, sub_self]; simp
      · rw [ite_eq_left hzm]
        have h2 : 0 ≤ if z' m = .I then (x m : ℝ) else 0 := by split_ifs <;> positivity
        have h1 : (if z m = .I then (x m : ℝ) else 0) ≤ (x m : ℝ) := by
          split_ifs <;> simp [Nat.cast_nonneg]
        linarith
    have hsum_le :
        ((if z k = .I then (x k : ℝ) else 0) -
          (if z' k = .I then (Function.update x k 0 k : ℝ) else 0)) +
        (∑ m ∈ Finset.univ.erase k,
          ((if z m = .I then (x m : ℝ) else 0) -
            (if z' m = .I then (Function.update x k 0 m : ℝ) else 0))) ≤
        (x k : ℝ) + ∑ m ∈ Finset.univ.erase k, if z m ≠ z' m then (x m : ℝ) else 0 :=
      add_le_add hk_le hrest_le
    calc
      γ * _ ≤ γ * ((x k : ℝ) + ∑ m ∈ Finset.univ.erase k, if z m ≠ z' m then (x m : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left hsum_le hγ
      _ = γ * (x k : ℝ) + γ * ∑ m ∈ Finset.univ.erase k, if z m ≠ z' m then (x m : ℝ) else 0 :=
        mul_add _ _ _
  have hflA : (Int.toNat ⌊A⌋ : ℝ) ≤ A := by
    have hnat : ((Int.toNat ⌊A⌋ : ℤ) : ℝ) = (⌊A⌋ : ℝ) := by
      rw [Int.toNat_of_nonneg (Int.floor_nonneg.mpr hA0)]
    rw [← Int.cast_natCast, hnat]
    exact Int.floor_le A
  have hflB : B - 1 ≤ (Int.toNat ⌊B⌋ : ℝ) := by
    have hnat : ((Int.toNat ⌊B⌋ : ℤ) : ℝ) = (⌊B⌋ : ℝ) := by
      rw [Int.toNat_of_nonneg (Int.floor_nonneg.mpr hB0)]
    rw [← Int.cast_natCast, hnat]
    exact (Int.sub_one_lt_floor B).le
  rw [nContactsStep_def, nContactsStep_def]
  dsimp only [A, B] at hflA hflB hAB
  push_cast
  have hmin1 : min (Int.toNat ⌊A⌋ : ℝ) (N : ℝ) ≤ (Int.toNat ⌊A⌋ : ℝ) := min_le_left _ _
  have hmin2 : min (B - 1) (N : ℝ) ≤ min (Int.toNat ⌊B⌋ : ℝ) (N : ℝ) :=
    min_le_min_right (N : ℝ) hflB
  by_cases hBN : B - 1 ≤ (N : ℝ)
  · rw [min_eq_left hBN] at hmin2
    linarith
  · push Not at hBN
    have hminN : min (B - 1) (N : ℝ) = (N : ℝ) := min_eq_right hBN.le
    rw [hminN] at hmin2
    have hmin1R : min (Int.toNat ⌊A⌋ : ℝ) (N : ℝ) ≤ (N : ℝ) := min_le_right _ _
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.univ.erase k, if z m ≠ z' m then (x m : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    linarith [mul_nonneg hγ (Nat.cast_nonneg (x k)), mul_nonneg hγ hsum_nn]

/-- Deterministic one-day growth bound for `stateDiffCount` under single-agent zeroing
`x' = Function.update x k 0`:
`stateDiffCount (t + 1) ≤ stateDiffCount t + |N_t(x) - N_t(x')|`. -/
theorem stateDiffCount_succ_le {N : ℕ} (γ ε : ℝ) (x x' : Fin N → ℕ)
    (steps : ℕ → StepData N) (t : ℕ) :
    stateDiffCount N γ ε x x' steps (t + 1) ≤
      stateDiffCount N γ ε x x' steps t +
        Int.natAbs ((nContactsStep N γ x (abmState N γ ε x steps t) : ℤ) -
          (nContactsStep N γ x' (abmState N γ ε x' steps t) : ℤ)) := by
  set z := abmState N γ ε x steps t
  set z' := abmState N γ ε x' steps t
  set n₁ := nContactsStep N γ x z
  set n₂ := nContactsStep N γ x' z'
  let D_t := Finset.univ.filter fun m : Fin N ↦ z m ≠ z' m
  let B_t := Finset.univ.filter fun m : Fin N ↦
    min n₁ n₂ ≤ ((steps t).1.symm m).val ∧ ((steps t).1.symm m).val < max n₁ n₂
  have hsub :
      (Finset.univ.filter fun m : Fin N ↦
        abmState N γ ε x steps (t + 1) m ≠ abmState N γ ε x' steps (t + 1) m) ⊆
      D_t ∪ B_t := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, D_t, B_t] at hm ⊢
    by_cases hzm : z m = z' m
    · right
      have hstep : abmStep N γ x (steps t) z m ≠ abmStep N γ x' (steps t) z' m := hm
      rw [abmStep_apply, abmStep_apply, hzm] at hstep
      cases hzk : z' m <;> rw [hzk] at hstep
      · by_cases h1 : ((steps t).1.symm m).val < n₁ <;>
        by_cases h2 : ((steps t).1.symm m).val < n₂
        · rw [ite_eq_left h1, ite_eq_left h2] at hstep; exact absurd rfl hstep
        · exact ⟨le_trans (min_le_right _ _) (le_of_not_gt h2),
            lt_of_lt_of_le h1 (le_max_left _ _)⟩
        · exact ⟨le_trans (min_le_left _ _) (le_of_not_gt h1),
            lt_of_lt_of_le h2 (le_max_right _ _)⟩
        · rw [ite_eq_right h1, ite_eq_right h2] at hstep; exact absurd rfl hstep
      · simp at hstep
      · simp at hstep
      · simp at hstep
    · left; exact hzm
  have hB_card : B_t.card ≤ Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) := by
    let img := B_t.image (fun m : Fin N ↦ ((steps t).1.symm m).val)
    have hinj : Set.InjOn (fun m : Fin N ↦ ((steps t).1.symm m).val) B_t := by
      intro a _ b _ hab
      exact (steps t).1.symm.injective (Fin.ext hab)
    rw [← Finset.card_image_of_injOn hinj]
    have hsub_ico : img ⊆ Finset.Ico (min n₁ n₂) (max n₁ n₂) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hm).2
    calc
      img.card ≤ (Finset.Ico (min n₁ n₂) (max n₁ n₂)).card := Finset.card_le_card hsub_ico
      _ = max n₁ n₂ - min n₁ n₂ := Nat.card_Ico _ _
      _ = Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) := by omega
  unfold stateDiffCount
  calc
    (Finset.univ.filter fun m : Fin N ↦
      abmState N γ ε x steps (t + 1) m ≠ abmState N γ ε x' steps (t + 1) m).card
      ≤ (D_t ∪ B_t).card := Finset.card_le_card hsub
    _ ≤ D_t.card + B_t.card := Finset.card_union_le _ _
    _ ≤ D_t.card + Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) := Nat.add_le_add_left hB_card _

/-- Expected perturbation count bound:
`∑' x, (iidPMF N ν x).toReal * stateDiffCount N γ ε x (Function.update x k 0) steps t ≤`
`(2t + 1)(1 + 2γ R₀)^t - 1`. -/
theorem expected_stateDiffCount_le {N : ℕ} {ν : PMF ℕ} (hν : HasFiniteOffspringVariance ν)
    {γ : ℝ} (hγ : 0 ≤ γ) (ε : ℝ) (k : Fin N) (steps : ℕ → StepData N) (t : ℕ) :
    ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal *
        (stateDiffCount N γ ε x (Function.update x k 0) steps t : ℝ) ≤
      (2 * (t : ℝ) + 1) * (1 + 2 * γ * offspringMean ν) ^ t - 1 := by
  have hm := hν.summable_mean
  have h1 : Summable (fun a : ℕ ↦ (ν a).toReal) :=
    ENNReal.summable_toReal (by rw [ν.tsum_coe]; exact ENNReal.one_ne_top)
  have hsum1 : ∑' a : ℕ, (ν a).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), ν.tsum_coe, ENNReal.toReal_one]
  have hR0 : 0 ≤ offspringMean ν :=
    tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  induction t with
  | zero =>
    have h0 : ∀ x : Fin N → ℕ, stateDiffCount N γ ε x (Function.update x k 0) steps 0 = 0 := by
      intro x
      unfold stateDiffCount
      simp [abmState_zero]
    simp [h0]
  | succ t ih =>
    have hstep_pt : ∀ x : Fin N → ℕ,
        (stateDiffCount N γ ε x (Function.update x k 0) steps (t + 1) : ℝ) ≤
        (stateDiffCount N γ ε x (Function.update x k 0) steps t : ℝ) +
          (γ * (x k : ℝ) + 1 +
            γ * ∑ m ∈ Finset.univ.erase k,
              if abmState N γ ε x steps t m ≠
                  abmState N γ ε (Function.update x k 0) steps t m then (x m : ℝ) else 0) +
          (γ * (Function.update x k 0 k : ℝ) + 1 +
            γ * ∑ m ∈ Finset.univ.erase k,
              if abmState N γ ε (Function.update x k 0) steps t m ≠
                  abmState N γ ε x steps t m then (Function.update x k 0 m : ℝ) else 0) := by
      intro x
      have hnat : (stateDiffCount N γ ε x (Function.update x k 0) steps (t + 1) : ℝ) ≤
          (stateDiffCount N γ ε x (Function.update x k 0) steps t : ℝ) +
            (Int.natAbs ((nContactsStep N γ x (abmState N γ ε x steps t) : ℤ) -
              (nContactsStep N γ (Function.update x k 0)
                (abmState N γ ε (Function.update x k 0) steps t) : ℤ)) : ℝ) := by
        exact_mod_cast stateDiffCount_succ_le γ ε x (Function.update x k 0) steps t
      have b1 := nContactsStep_diff_update_zero hγ x k
        (abmState N γ ε x steps t) (abmState N γ ε (Function.update x k 0) steps t)
      have b2 :
          (nContactsStep N γ (Function.update x k 0)
              (abmState N γ ε (Function.update x k 0) steps t) : ℝ) -
            (nContactsStep N γ x (abmState N γ ε x steps t) : ℝ) ≤
          γ * (Function.update x k 0 k : ℝ) + 1 +
            γ * ∑ m ∈ Finset.univ.erase k,
              if abmState N γ ε (Function.update x k 0) steps t m ≠
                  abmState N γ ε x steps t m then (Function.update x k 0 m : ℝ) else 0 := by
        set z₁ := abmState N γ ε (Function.update x k 0) steps t
        set z₂ := abmState N γ ε x steps t
        let A' : ℝ := γ * ∑ m : Fin N, if z₁ m = .I then (Function.update x k 0 m : ℝ) else 0
        let B' : ℝ := γ * ∑ m : Fin N, if z₂ m = .I then (x m : ℝ) else 0
        have hA0' : 0 ≤ A' :=
          mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
        have hB0' : 0 ≤ B' :=
          mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
        have hAB' : A' - B' ≤ γ * ∑ m ∈ Finset.univ.erase k,
            if z₁ m ≠ z₂ m then (Function.update x k 0 m : ℝ) else 0 := by
          dsimp only [A', B']
          rw [← mul_sub, ← Finset.sum_sub_distrib,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
          have hk0' : (if z₁ k = .I then (Function.update x k 0 k : ℝ) else 0) -
              (if z₂ k = .I then (x k : ℝ) else 0) ≤ 0 := by
            simp only [Function.update_self, Nat.cast_zero, ite_self, zero_sub]
            split_ifs <;> simp [Nat.cast_nonneg]
          have hrest' :
              (∑ m ∈ Finset.univ.erase k,
                ((if z₁ m = .I then (Function.update x k 0 m : ℝ) else 0) -
                  (if z₂ m = .I then (x m : ℝ) else 0))) ≤
              ∑ m ∈ Finset.univ.erase k,
                if z₁ m ≠ z₂ m then (Function.update x k 0 m : ℝ) else 0 := by
            apply Finset.sum_le_sum
            intro m hm
            have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
            rw [Function.update_of_ne hmk]
            by_cases hzm : z₁ m = z₂ m
            · rw [hzm, sub_self]; simp
            · rw [ite_eq_left hzm]
              have h2 : 0 ≤ if z₂ m = .I then (x m : ℝ) else 0 := by split_ifs <;> positivity
              have h1 : (if z₁ m = .I then (x m : ℝ) else 0) ≤ (x m : ℝ) := by
                split_ifs <;> simp [Nat.cast_nonneg]
              linarith
          exact mul_le_mul_of_nonneg_left (by linarith) hγ
        have hflA' : (Int.toNat ⌊A'⌋ : ℝ) ≤ A' := by
          have hnat' : ((Int.toNat ⌊A'⌋ : ℤ) : ℝ) = (⌊A'⌋ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hA0')
          rw [← Int.cast_natCast, hnat']
          exact Int.floor_le A'
        have hflB' : B' - 1 ≤ (Int.toNat ⌊B'⌋ : ℝ) := by
          have hnat' : ((Int.toNat ⌊B'⌋ : ℤ) : ℝ) = (⌊B'⌋ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hB0')
          rw [← Int.cast_natCast, hnat']
          exact (Int.sub_one_lt_floor B').le
        rw [nContactsStep_def, nContactsStep_def]
        dsimp only [A', B'] at hflA' hflB' hAB'
        push_cast
        have hmin1' : min (Int.toNat ⌊A'⌋ : ℝ) (N : ℝ) ≤ (Int.toNat ⌊A'⌋ : ℝ) := min_le_left _ _
        have hmin2' : min (B' - 1) (N : ℝ) ≤ min (Int.toNat ⌊B'⌋ : ℝ) (N : ℝ) :=
          min_le_min_right (N : ℝ) hflB'
        have hsum_nn' : 0 ≤ ∑ m ∈ Finset.univ.erase k,
            if z₁ m ≠ z₂ m then (Function.update x k 0 m : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        by_cases hBN' : B' - 1 ≤ (N : ℝ)
        · rw [min_eq_left hBN'] at hmin2'
          linarith [mul_nonneg hγ (Nat.cast_nonneg (Function.update x k 0 k)),
            mul_nonneg hγ hsum_nn']
        · push Not at hBN'
          rw [min_eq_right hBN'.le] at hmin2'
          have hmin1R' : min (Int.toNat ⌊A'⌋ : ℝ) (N : ℝ) ≤ (N : ℝ) := min_le_right _ _
          linarith [mul_nonneg hγ (Nat.cast_nonneg (Function.update x k 0 k)),
            mul_nonneg hγ hsum_nn']
      have hB1_nn :
          0 ≤ γ * (x k : ℝ) + 1 +
            γ * ∑ m ∈ Finset.univ.erase k,
              if abmState N γ ε x steps t m ≠
                  abmState N γ ε (Function.update x k 0) steps t m then (x m : ℝ) else 0 := by
        have hs : 0 ≤ ∑ m ∈ Finset.univ.erase k,
            if abmState N γ ε x steps t m ≠
                abmState N γ ε (Function.update x k 0) steps t m then (x m : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        linarith [mul_nonneg hγ (Nat.cast_nonneg (x k)), mul_nonneg hγ hs]
      have hB2_nn :
          0 ≤ γ * (Function.update x k 0 k : ℝ) + 1 +
            γ * ∑ m ∈ Finset.univ.erase k,
              if abmState N γ ε (Function.update x k 0) steps t m ≠
                  abmState N γ ε x steps t m then (Function.update x k 0 m : ℝ) else 0 := by
        have hs : 0 ≤ ∑ m ∈ Finset.univ.erase k,
            if abmState N γ ε (Function.update x k 0) steps t m ≠
                abmState N γ ε x steps t m then (Function.update x k 0 m : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        linarith [mul_nonneg hγ (Nat.cast_nonneg (Function.update x k 0 k)), mul_nonneg hγ hs]
      have habs_le :
          (Int.natAbs ((nContactsStep N γ x (abmState N γ ε x steps t) : ℤ) -
            (nContactsStep N γ (Function.update x k 0)
              (abmState N γ ε (Function.update x k 0) steps t) : ℤ)) : ℝ) ≤
          (γ * (x k : ℝ) + 1 +
            γ * ∑ m ∈ Finset.univ.erase k,
              if abmState N γ ε x steps t m ≠
                  abmState N γ ε (Function.update x k 0) steps t m then (x m : ℝ) else 0) +
          (γ * (Function.update x k 0 k : ℝ) + 1 +
            γ * ∑ m ∈ Finset.univ.erase k,
              if abmState N γ ε (Function.update x k 0) steps t m ≠
                  abmState N γ ε x steps t m then (Function.update x k 0 m : ℝ) else 0) := by
        have hcast :
            (Int.natAbs ((nContactsStep N γ x (abmState N γ ε x steps t) : ℤ) -
              (nContactsStep N γ (Function.update x k 0)
                (abmState N γ ε (Function.update x k 0) steps t) : ℤ)) : ℝ) =
            |(nContactsStep N γ x (abmState N γ ε x steps t) : ℝ) -
              (nContactsStep N γ (Function.update x k 0)
                (abmState N γ ε (Function.update x k 0) steps t) : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub,
            Int.cast_natCast, Int.cast_natCast]
        rw [hcast]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hstep_clean : ∀ x : Fin N → ℕ,
        (stateDiffCount N γ ε x (Function.update x k 0) steps (t + 1) : ℝ) ≤
        (stateDiffCount N γ ε x (Function.update x k 0) steps t : ℝ) +
          γ * (x k : ℝ) + 2 +
          2 * γ * ∑ m ∈ Finset.univ.erase k,
            (x m : ℝ) *
              (if abmState N γ ε x steps t m ≠
                  abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0) := by
      intro x
      have h0 := hstep_pt x
      have hupd_self : (Function.update x k 0 k : ℝ) = 0 := by simp
      have hsum_eq :
          (∑ m ∈ Finset.univ.erase k,
            if abmState N γ ε (Function.update x k 0) steps t m ≠
                abmState N γ ε x steps t m then (Function.update x k 0 m : ℝ) else 0) =
          ∑ m ∈ Finset.univ.erase k,
            if abmState N γ ε x steps t m ≠
                abmState N γ ε (Function.update x k 0) steps t m then (x m : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro m hm
        have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
        rw [Function.update_of_ne hmk]
        by_cases hne :
            abmState N γ ε (Function.update x k 0) steps t m = abmState N γ ε x steps t m
        · simp [hne]
        · simp [hne, Ne.symm hne]
      have hsum_mul :
          (∑ m ∈ Finset.univ.erase k,
            if abmState N γ ε x steps t m ≠
                abmState N γ ε (Function.update x k 0) steps t m then (x m : ℝ) else 0) =
          ∑ m ∈ Finset.univ.erase k,
            (x m : ℝ) *
              (if abmState N γ ε x steps t m ≠
                  abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro m _
        split_ifs <;> ring
      rw [hupd_self, hsum_eq, hsum_mul] at h0
      linarith
    have htot : Summable (fun x : Fin N → ℕ ↦ (iidPMF N ν x).toReal) :=
      ENNReal.summable_toReal (by rw [(iidPMF N ν).tsum_coe]; exact ENNReal.one_ne_top)
    have htot_sum : ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _),
        (iidPMF N ν).tsum_coe, ENNReal.toReal_one]
    have hmean_abs : Summable (fun a : ℕ ↦ (ν a).toReal * |(a : ℝ)|) := by
      simpa [mul_comm] using hm
    have hxk_eval :
        ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal * (x k : ℝ) = offspringMean ν := by
      have h := tsum_iidPMF_coord_mul (g := fun a : ℕ ↦ (a : ℝ)) (h := fun _ : Fin N → ℕ ↦ (1 : ℝ))
        k hmean_abs ⟨1, fun _ ↦ by norm_num⟩ (fun _ _ ↦ rfl)
      simp only [mul_one, htot_sum] at h
      rw [h, offspringMean_def]
      congr 1; ext a; ring
    have hxm_eval : ∀ m ∈ Finset.univ.erase k,
        ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal * (x m : ℝ) *
          (if abmState N γ ε x steps t m ≠
              abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0) =
        offspringMean ν *
          ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal *
            (if abmState N γ ε x steps t m ≠
                abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0) := by
      intro m hm
      have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
      have hindep : ∀ x : Fin N → ℕ, ∀ a : ℕ,
          (if abmState N γ ε (Function.update x m a) steps t m ≠
              abmState N γ ε (Function.update (Function.update x m a) k 0) steps t m
            then (1 : ℝ) else 0) =
          (if abmState N γ ε x steps t m ≠
              abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0) := by
        intro x a
        have h1 := abmState_apply_indep_own_x (N := N) (γ := γ) (ε := ε)
          (x := x) (x' := Function.update x m a) (k := m)
          (fun j hj ↦ Function.update_of_ne hj a x) steps t
        have hupd_comm : Function.update (Function.update x m a) k 0 =
            Function.update (Function.update x k 0) m a :=
          Function.update_comm hmk a 0 x
        have h2 := abmState_apply_indep_own_x (N := N) (γ := γ) (ε := ε)
          (x := Function.update x k 0) (x' := Function.update (Function.update x k 0) m a) (k := m)
          (fun j hj ↦ Function.update_of_ne hj a (Function.update x k 0)) steps t
        rw [h1, hupd_comm, h2]
      have h := tsum_iidPMF_coord_mul (g := fun a : ℕ ↦ (a : ℝ))
        (h := fun x : Fin N → ℕ ↦
          if abmState N γ ε x steps t m ≠
              abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0)
        m hmean_abs ⟨1, fun _ ↦ by split_ifs <;> norm_num⟩ hindep
      rw [h, offspringMean_def]
      congr 1; congr 1; ext a; ring
    have hsum_m_eq :
        (∑ m ∈ Finset.univ.erase k,
          ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal *
            (if abmState N γ ε x steps t m ≠
                abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0)) ≤
        ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal *
          (stateDiffCount N γ ε x (Function.update x k 0) steps t : ℝ) := by
      have hsumm_m : ∀ m ∈ Finset.univ.erase k,
          Summable (fun x : Fin N → ℕ ↦ (iidPMF N ν x).toReal *
            (if abmState N γ ε x steps t m ≠
                abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0)) := by
        intro m _
        refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun x ↦ ?_) htot
        split_ifs <;> simp [ENNReal.toReal_nonneg]
      rw [← Summable.tsum_finsetSum hsumm_m]
      refine Summable.tsum_le_tsum (fun x ↦ ?_)
        (summable_sum hsumm_m)
        (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (fun x ↦ mul_le_mul_of_nonneg_left
            (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp : Finset.univ.card ≤ N))
            ENNReal.toReal_nonneg)
          (htot.mul_right (N : ℝ)))
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hcard_eq :
          (stateDiffCount N γ ε x (Function.update x k 0) steps t : ℝ) =
            ∑ m : Fin N,
              if abmState N γ ε x steps t m ≠
                  abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0 := by
        unfold stateDiffCount
        rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro m _; split_ifs <;> simp
      rw [hcard_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ ↦ by split_ifs <;> positivity)
    have hsumm_lhs :
        Summable (fun x : Fin N → ℕ ↦ (iidPMF N ν x).toReal *
          (stateDiffCount N γ ε x (Function.update x k 0) steps (t + 1) : ℝ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun x ↦ mul_le_mul_of_nonneg_left
          (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp : Finset.univ.card ≤ N))
          ENNReal.toReal_nonneg)
        (htot.mul_right (N : ℝ))
    have hsumm_dt :
        Summable (fun x : Fin N → ℕ ↦ (iidPMF N ν x).toReal *
          (stateDiffCount N γ ε x (Function.update x k 0) steps t : ℝ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun x ↦ mul_le_mul_of_nonneg_left
          (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp : Finset.univ.card ≤ N))
          ENNReal.toReal_nonneg)
        (htot.mul_right (N : ℝ))
    have hsumm_coord : ∀ m : Fin N,
        Summable (fun x : Fin N → ℕ ↦ (iidPMF N ν x).toReal * (x m : ℝ)) := by
      intro m
      cases N with
      | zero => exact Fin.elim0 m
      | succ n =>
        have hprod_split :
            (fun p : ℕ × (Fin n → ℕ) ↦
              (iidPMF (n + 1) ν (insertNthEquiv m p)).toReal *
                (insertNthEquiv m p m : ℝ)) =
            (fun p : ℕ × (Fin n → ℕ) ↦
              ((p.1 : ℝ) * (ν p.1).toReal) * (∏ j : Fin n, (ν (p.2 j)).toReal)) := by
          ext ⟨a, y⟩
          change (iidPMF (n + 1) ν (Fin.insertNth (α := fun _ ↦ ℕ) m a y)).toReal *
            (Fin.insertNth (α := fun _ ↦ ℕ) m a y m : ℝ) =
            ((a : ℝ) * (ν a).toReal) * (∏ j : Fin n, (ν (y j)).toReal)
          rw [iidPMF_apply, ENNReal.toReal_prod, Fin.prod_univ_succAbove _ m,
            Fin.insertNth_apply_same (α := fun _ ↦ ℕ) m a y]
          have hsub : (∏ j : Fin n,
              (ν (Fin.insertNth (α := fun _ ↦ ℕ) m a y (m.succAbove j))).toReal) =
              ∏ j : Fin n, (ν (y j)).toReal :=
            Finset.prod_congr rfl fun j _ ↦ by
              rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) m a y j]
          rw [hsub]; ring
        have hrest_m :=
          summable_fin_prod n (fun a ↦ (ν a).toReal) (fun _ ↦ ENNReal.toReal_nonneg) h1
        have hprod_m : Summable (fun p : ℕ × (Fin n → ℕ) ↦
            ((p.1 : ℝ) * (ν p.1).toReal) * (∏ j : Fin n, (ν (p.2 j)).toReal)) :=
          Summable.mul_of_nonneg hm hrest_m
            (fun _ ↦ by positivity) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        rw [← hprod_split] at hprod_m
        exact ((insertNthEquiv m).summable_iff).mp hprod_m
    have hsumm_xk :
        Summable (fun x : Fin N → ℕ ↦ (iidPMF N ν x).toReal * (x k : ℝ)) :=
      hsumm_coord k
    have hsumm_xm : ∀ m ∈ Finset.univ.erase k,
        Summable (fun x : Fin N → ℕ ↦ (iidPMF N ν x).toReal * (x m : ℝ) *
          (if abmState N γ ε x steps t m ≠
              abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0)) := by
      intro m _
      refine (hsumm_coord m).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun x ↦ ?_)
      split_ifs
      · simp
      · simp only [mul_zero]; positivity
    have hrhs_sum :
        Summable (fun x : Fin N → ℕ ↦
          (iidPMF N ν x).toReal * (stateDiffCount N γ ε x (Function.update x k 0) steps t : ℝ) +
          γ * ((iidPMF N ν x).toReal * (x k : ℝ)) +
          2 * (iidPMF N ν x).toReal +
          2 * γ * ∑ m ∈ Finset.univ.erase k,
            (iidPMF N ν x).toReal * (x m : ℝ) *
              (if abmState N γ ε x steps t m ≠
                  abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0)) :=
      ((hsumm_dt.add (hsumm_xk.mul_left γ)).add (htot.mul_left 2)).add
        ((summable_sum hsumm_xm).mul_left (2 * γ))
    have hle_int := Summable.tsum_le_tsum (fun x ↦ by
      have h :=
        mul_le_mul_of_nonneg_left (hstep_clean x) (ENNReal.toReal_nonneg (a := iidPMF N ν x))
      have hsum_term :
          (iidPMF N ν x).toReal *
            (2 * γ * ∑ m ∈ Finset.univ.erase k,
              (x m : ℝ) *
                (if abmState N γ ε x steps t m ≠
                    abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0)) =
          2 * γ * ∑ m ∈ Finset.univ.erase k,
            (iidPMF N ν x).toReal * (x m : ℝ) *
              (if abmState N γ ε x steps t m ≠
                  abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        symm
        rw [Finset.mul_sum]
        symm
        apply Finset.sum_congr rfl
        intro m _
        ring
      have hdist :
          (iidPMF N ν x).toReal *
            ((stateDiffCount N γ ε x (Function.update x k 0) steps t : ℝ) +
              γ * (x k : ℝ) + 2 +
              2 * γ * ∑ m ∈ Finset.univ.erase k,
                (x m : ℝ) *
                  (if abmState N γ ε x steps t m ≠
                      abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0)) =
          (iidPMF N ν x).toReal * (stateDiffCount N γ ε x (Function.update x k 0) steps t : ℝ) +
            γ * ((iidPMF N ν x).toReal * (x k : ℝ)) +
            2 * (iidPMF N ν x).toReal +
            2 * γ * ∑ m ∈ Finset.univ.erase k,
              (iidPMF N ν x).toReal * (x m : ℝ) *
                (if abmState N γ ε x steps t m ≠
                    abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0) := by
        rw [mul_add, mul_add, mul_add, hsum_term]
        ring
      rwa [hdist] at h) hsumm_lhs hrhs_sum
    rw [Summable.tsum_add ((hsumm_dt.add (hsumm_xk.mul_left γ)).add (htot.mul_left 2))
          ((summable_sum hsumm_xm).mul_left (2 * γ)),
        Summable.tsum_add (hsumm_dt.add (hsumm_xk.mul_left γ)) (htot.mul_left 2),
        Summable.tsum_add hsumm_dt (hsumm_xk.mul_left γ),
        tsum_mul_left, tsum_mul_left, tsum_mul_left,
        Summable.tsum_finsetSum hsumm_xm,
        hxk_eval, htot_sum] at hle_int
    have hsum_rewrite :
        (∑ m ∈ Finset.univ.erase k,
          ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal * (x m : ℝ) *
            (if abmState N γ ε x steps t m ≠
                abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0)) =
        offspringMean ν *
          (∑ m ∈ Finset.univ.erase k,
            ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal *
              (if abmState N γ ε x steps t m ≠
                  abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hxm_eval
    rw [hsum_rewrite] at hle_int
    have hmul_bound :
        2 * γ * (offspringMean ν *
          ∑ m ∈ Finset.univ.erase k,
            ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal *
              (if abmState N γ ε x steps t m ≠
                  abmState N γ ε (Function.update x k 0) steps t m then (1 : ℝ) else 0)) ≤
        2 * γ * offspringMean ν *
          ((2 * (t : ℝ) + 1) * (1 + 2 * γ * offspringMean ν) ^ t - 1) := by
      have hprod_le := mul_le_mul_of_nonneg_left (hsum_m_eq.trans ih)
        (by positivity : 0 ≤ 2 * γ * offspringMean ν)
      linarith
    have hpow :
        ((2 * (t : ℝ) + 1) * (1 + 2 * γ * offspringMean ν) ^ t - 1) +
          γ * offspringMean ν + 2 +
          2 * γ * offspringMean ν *
            ((2 * (t : ℝ) + 1) * (1 + 2 * γ * offspringMean ν) ^ t - 1) ≤
        (2 * ((t + 1 : ℕ) : ℝ) + 1) * (1 + 2 * γ * offspringMean ν) ^ (t + 1) - 1 := by
      set q : ℝ := 1 + 2 * γ * offspringMean ν
      have hq1 : 1 ≤ q := by linarith [mul_nonneg hγ hR0]
      have hqt : 1 ≤ q ^ t := one_le_pow₀ hq1
      have hqt1 : 1 ≤ q ^ (t + 1) := one_le_pow₀ hq1
      have hstep_alg :
          ((2 * (t : ℝ) + 1) * q ^ t - 1) + γ * offspringMean ν + 2 +
            2 * γ * offspringMean ν * ((2 * (t : ℝ) + 1) * q ^ t - 1) =
          (2 * (t : ℝ) + 1) * q ^ (t + 1) - γ * offspringMean ν + 1 := by
        dsimp only [q]
        rw [pow_succ]
        ring
      rw [hstep_alg]
      push_cast
      have hR0γ : 0 ≤ γ * offspringMean ν := mul_nonneg hγ hR0
      nlinarith
    linarith


end

end Papers.arxiv_2212_04545
