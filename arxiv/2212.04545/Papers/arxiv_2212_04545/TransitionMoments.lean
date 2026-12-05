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

public import Papers.arxiv_2212_04545.Propositions
public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic

/-!
# Conditional Transition Moments and Sampling-Without-Replacement Coupling for AB-Model 1

This module establishes the step-level independence decomposition along a finite horizon
`Fin T → StepData N` together with the exact conditional expectations and variance bounds for the
daily compartment transitions `m_{se}(t + 1)`, `m_{ei}(t + 1)`, and `m_{ir}(t + 1)` given the
agent configuration `z_t` at day `t`.

All declarations are confined to `namespace Papers.arxiv_2212_04545`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2212_04545

public section

/-! ### Finite-Horizon Independence and Past-Step Restriction -/

/-- Trajectory `abmState N γ ε x (extendSteps steps) r` depends only on `steps` at indices `< r`.
In particular, replacing `steps` at day `t` preserves `abmState ... r` for all `r ≤ t`. -/
lemma abmState_extendSteps_eq_of_lt {N T : ℕ} (γ ε : ℝ) (x : Fin N → ℕ)
    (steps steps' : Fin T → StepData N) {t : ℕ}
    (hagree : ∀ r : Fin T, r.val < t → steps' r = steps r) :
    ∀ r ≤ t, abmState N γ ε x (extendSteps steps') r = abmState N γ ε x (extendSteps steps) r := by
  intro r hr
  induction r with
  | zero => simp [abmState_zero]
  | succ r ih =>
    have ihr := ih (Nat.le_of_succ_le hr)
    simp only [abmState_succ, ihr]
    congr 1
    rw [extendSteps_def, extendSteps_def]
    split_ifs with hlt
    · exact hagree ⟨r, hlt⟩ hr
    · rfl

private def finInsertNthStep {N T : ℕ} (t : Fin (T + 1)) :
    StepData N × (Fin T → StepData N) ≃ (Fin (T + 1) → StepData N) where
  toFun p := Fin.insertNth (α := fun _ ↦ StepData N) t p.1 p.2
  invFun s := (s t, fun i ↦ s (t.succAbove i))
  left_inv p := by
    ext i <;> simp
  right_inv s := by
    ext i
    · refine Fin.succAboveCases t ?_ ?_ i <;> simp
    · refine Fin.succAboveCases t ?_ ?_ i <;> simp
    · refine Fin.succAboveCases t ?_ ?_ i <;> simp

private lemma finInsertNthStep_apply_same {N T : ℕ} (t : Fin (T + 1))
    (step : StepData N) (rest : Fin T → StepData N) :
    finInsertNthStep t (step, rest) t = step :=
  Fin.insertNth_apply_same (α := fun _ ↦ StepData N) t step rest

private lemma finInsertNthStep_apply_succAbove {N T : ℕ} (t : Fin (T + 1))
    (step : StepData N) (rest : Fin T → StepData N) (i : Fin T) :
    finInsertNthStep t (step, rest) (t.succAbove i) = rest i :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ StepData N) t step rest i

private lemma iidPMF_stepData_split {N T : ℕ} (p : PMF (StepData N)) (t : Fin (T + 1))
    (step : StepData N) (rest : Fin T → StepData N) :
    (iidPMF (T + 1) p (finInsertNthStep t (step, rest))).toReal =
      (p step).toReal * ∏ i : Fin T, (p (rest i)).toReal := by
  change (iidPMF (T + 1) p (Fin.insertNth (α := fun _ ↦ StepData N) t step rest)).toReal = _
  rw [iidPMF_apply, ENNReal.toReal_prod, Fin.prod_univ_succAbove _ t,
    Fin.insertNth_apply_same (α := fun _ ↦ StepData N) t step rest]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ StepData N) t step rest i]

private lemma stepPMF_split {N : ℕ} (σ γ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (perm : Equiv.Perm (Fin N)) (coinEI coinIR : Fin N → Bool) :
    (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (perm, coinEI, coinIR)).toReal =
      (uniformPermPMF N perm).toReal *
        (iidPMF N (bernoulliBoolPMF σ hσ0 hσ1) coinEI).toReal *
        (iidPMF N (bernoulliBoolPMF γ hγ0 hγ1) coinIR).toReal := by
  rw [stepPMF_def, PMF.bind_apply]
  have h1 : ∀ perm' : Equiv.Perm (Fin N),
      ((iidPMF N (bernoulliBoolPMF σ hσ0 hσ1)).bind fun c1 ↦
        (iidPMF N (bernoulliBoolPMF γ hγ0 hγ1)).map fun c2 ↦ (perm', c1, c2))
          (perm, coinEI, coinIR) =
      if perm' = perm then
        iidPMF N (bernoulliBoolPMF σ hσ0 hσ1) coinEI *
          iidPMF N (bernoulliBoolPMF γ hγ0 hγ1) coinIR
      else 0 := by
    intro perm'
    rw [PMF.bind_apply]
    have h2 : ∀ c1 : Fin N → Bool,
        ((iidPMF N (bernoulliBoolPMF γ hγ0 hγ1)).map fun c2 ↦ (perm', c1, c2))
            (perm, coinEI, coinIR) =
        if perm' = perm ∧ c1 = coinEI then
          iidPMF N (bernoulliBoolPMF γ hγ0 hγ1) coinIR
        else 0 := by
      intro c1
      rw [PMF.map_apply]
      by_cases hpc : perm' = perm ∧ c1 = coinEI
      · rcases hpc with ⟨rfl, rfl⟩
        rw [ite_eq_left ⟨rfl, rfl⟩, tsum_eq_single coinIR]
        · simp
        · intro c2 hc2
          simp [hc2.symm]
      · rw [ite_eq_right hpc]
        refine tsum_eq_zero_iff.mpr fun c2 ↦ ?_
        have hne : (perm, coinEI, coinIR) ≠ (perm', c1, c2) := by
          intro heq
          apply hpc
          exact ⟨(congrArg Prod.fst heq).symm, (congrArg (fun q ↦ q.2.1) heq).symm⟩
        simp [hne]
    simp_rw [h2]
    by_cases hp : perm' = perm
    · subst hp
      simp only [true_and, ite_eq_left]
      rw [tsum_eq_single coinEI]
      · simp
      · intro c1 hc1
        simp [hc1]
    · simp [hp]
  simp_rw [h1]
  rw [tsum_eq_single perm]
  · simp [ENNReal.toReal_mul, mul_assoc]
  · intro perm' hp'
    simp [hp']

private lemma stepPMF_sum_toReal {N : ℕ} (σ γ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ s : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 s).toReal = 1 := by
  have ht := (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1).tsum_coe
  rw [tsum_fintype] at ht
  have h2 := congrArg ENNReal.toReal ht
  rwa [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at h2

private lemma iidPMF_bernoulli_sum_toReal (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ c : Fin N → Bool, (iidPMF N (bernoulliBoolPMF p hp0 hp1) c).toReal = 1 := by
  have ht := (iidPMF N (bernoulliBoolPMF p hp0 hp1)).tsum_coe
  rw [tsum_fintype] at ht
  have h2 := congrArg ENNReal.toReal ht
  rwa [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at h2

private lemma uniformPermPMF_sum_toReal (N : ℕ) :
    ∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal = 1 := by
  have ht := (uniformPermPMF N).tsum_coe
  rw [tsum_fintype] at ht
  have h2 := congrArg ENNReal.toReal ht
  rwa [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at h2

private lemma bernoulliBoolPMF_apply_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBoolPMF p hp0 hp1 true).toReal = p := by
  change (ENNReal.ofReal (if true then p else 1 - p)).toReal = p
  simp [ENNReal.toReal_ofReal hp0]

private lemma uniformPermPMF_toReal_eq (N : ℕ) (s : Equiv.Perm (Fin N)) :
    (uniformPermPMF N s).toReal = ((Fintype.card (Fin N)).factorial : ℝ)⁻¹ := by
  change ((Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹).toReal = _
  rw [Fintype.card_perm, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma uniformPermPMF_real_setOf {N : ℕ} (P : Equiv.Perm (Fin N) → Prop)
    [DecidablePred P] :
    (∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
        (if P perm then (1 : ℝ) else 0)) =
      let _mPerm : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
      (@Equiv.Perm.uniformMeasure (Fin N) _).real {σ : Equiv.Perm (Fin N) | P σ} := by
  let _mPerm : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  have hsing : @MeasurableSingletonClass (Equiv.Perm (Fin N)) _mPerm := ⟨fun _ ↦ trivial⟩
  rw [@Equiv.Perm.uniformMeasure_real_setOf (Fin N) _ _ _ _ P _]
  simp_rw [uniformPermPMF_toReal_eq N]
  rw [Finset.card_filter, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro perm _; split_ifs <;> simp [mul_comm]

/-- Single-coordinate expectation of `if coin k then 1 else 0` under `iidPMF N (bernoulliBoolPMF p)`
equals `p`. -/
private lemma sum_iidPMF_bernoulli_single {N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Fin N) :
    ∑ coin : Fin N → Bool, (iidPMF N (bernoulliBoolPMF p hp0 hp1) coin).toReal *
        (if coin k then (1 : ℝ) else 0) = p := by
  cases N with
  | zero => exact Fin.elim0 k
  | succ n =>
    let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun q ↦ Fin.insertNth (α := fun _ ↦ Bool) k q.1 q.2
        invFun := fun c ↦ (c k, fun i ↦ c (k.succAbove i))
        left_inv := fun q ↦ by
          ext
          · exact Fin.insertNth_apply_same (α := fun _ ↦ Bool) k q.1 q.2
          · next i => exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) k q.1 q.2 i
        right_inv := fun c ↦ by
          ext j
          refine Fin.succAboveCases k ?_ ?_ j
          · exact Fin.insertNth_apply_same (α := fun _ ↦ Bool) k (c k) _
          · intro i
            exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) k (c k) _ i }
    rw [← e.sum_comp]
    have hsplit : ∀ b : Bool, ∀ y : Fin n → Bool,
        (iidPMF (n + 1) (bernoulliBoolPMF p hp0 hp1) (e (b, y))).toReal *
          (if e (b, y) k then (1 : ℝ) else 0) =
        ((bernoulliBoolPMF p hp0 hp1 b).toReal * (if b then (1 : ℝ) else 0)) *
          (∏ i : Fin n, (bernoulliBoolPMF p hp0 hp1 (y i)).toReal) := by
      intro b y
      change (iidPMF (n + 1) (bernoulliBoolPMF p hp0 hp1)
          (Fin.insertNth (α := fun _ ↦ Bool) k b y)).toReal *
        (if Fin.insertNth (α := fun _ ↦ Bool) k b y k then (1 : ℝ) else 0) = _
      rw [iidPMF_apply, ENNReal.toReal_prod, Fin.prod_univ_succAbove _ k,
        Fin.insertNth_apply_same (α := fun _ ↦ Bool) k b y]
      have hsub : (∏ i : Fin n, (bernoulliBoolPMF p hp0 hp1
          (Fin.insertNth (α := fun _ ↦ Bool) k b y (k.succAbove i))).toReal) =
          ∏ i : Fin n, (bernoulliBoolPMF p hp0 hp1 (y i)).toReal :=
        Finset.prod_congr rfl fun i _ ↦ by
          rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) k b y i]
      rw [hsub]; ring
    rw [Fintype.sum_prod_type]
    simp_rw [hsplit]
    have hprod_sum : (∑ y : Fin n → Bool,
        ∏ i : Fin n, (bernoulliBoolPMF p hp0 hp1 (y i)).toReal) = 1 := by
      have ht := (iidPMF n (bernoulliBoolPMF p hp0 hp1)).tsum_coe
      rw [tsum_fintype] at ht
      have h2 := congrArg ENNReal.toReal ht
      rw [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at h2
      simpa [iidPMF_apply, ENNReal.toReal_prod] using h2
    simp_rw [← Finset.mul_sum, hprod_sum, mul_one, Fintype.sum_bool]
    simp [bernoulliBoolPMF_apply_true]

/-- Off-diagonal independence `𝔼[1_{coin j} * 1_{coin k}] = p^2` for `j ≠ k` under
`iidPMF N (bernoulliBoolPMF p)`. -/
private lemma sum_iidPMF_bernoulli_pair {N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {j k : Fin N} (hjk : j ≠ k) :
    ∑ coin : Fin N → Bool, (iidPMF N (bernoulliBoolPMF p hp0 hp1) coin).toReal *
        ((if coin j then (1 : ℝ) else 0) * (if coin k then (1 : ℝ) else 0)) = p ^ 2 := by
  cases N with
  | zero => exact Fin.elim0 j
  | succ n =>
    cases n with
    | zero => exact absurd (Fin.ext (by omega : j.val = k.val)) hjk
    | succ m =>
      obtain ⟨k', hk'⟩ : ∃ k' : Fin (m + 1), j.succAbove k' = k :=
        Fin.succAboveCases j (fun h : j ≠ j ↦ absurd rfl h)
          (fun i (_ : j ≠ j.succAbove i) ↦
            (⟨i, rfl⟩ : ∃ k' : Fin (m + 1), j.succAbove k' = j.succAbove i))
          k hjk
      let e1 : Bool × (Fin (m + 1) → Bool) ≃ (Fin (m + 2) → Bool) :=
        { toFun := fun q ↦ Fin.insertNth (α := fun _ ↦ Bool) j q.1 q.2
          invFun := fun c ↦ (c j, fun i ↦ c (j.succAbove i))
          left_inv := fun q ↦ by
            ext
            · exact Fin.insertNth_apply_same (α := fun _ ↦ Bool) j q.1 q.2
            · next i => exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) j q.1 q.2 i
          right_inv := fun c ↦ by
            ext l
            refine Fin.succAboveCases j ?_ ?_ l
            · exact Fin.insertNth_apply_same (α := fun _ ↦ Bool) j (c j) _
            · intro i
              exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) j (c j) _ i }
      rw [← e1.sum_comp, Fintype.sum_prod_type]
      have hsplit1 : ∀ a : Bool, ∀ y : Fin (m + 1) → Bool,
          (iidPMF (m + 2) (bernoulliBoolPMF p hp0 hp1) (e1 (a, y))).toReal *
            ((if e1 (a, y) j then (1 : ℝ) else 0) * (if e1 (a, y) k then (1 : ℝ) else 0)) =
          ((bernoulliBoolPMF p hp0 hp1 a).toReal * (if a then (1 : ℝ) else 0)) *
            ((iidPMF (m + 1) (bernoulliBoolPMF p hp0 hp1) y).toReal *
              (if y k' then (1 : ℝ) else 0)) := by
        intro a y
        change (iidPMF (m + 2) (bernoulliBoolPMF p hp0 hp1)
            (Fin.insertNth (α := fun _ ↦ Bool) j a y)).toReal *
          ((if Fin.insertNth (α := fun _ ↦ Bool) j a y j then (1 : ℝ) else 0) *
            (if Fin.insertNth (α := fun _ ↦ Bool) j a y k then (1 : ℝ) else 0)) = _
        rw [iidPMF_apply, iidPMF_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
          Fin.prod_univ_succAbove _ j,
          Fin.insertNth_apply_same (α := fun _ ↦ Bool) j a y, ← hk',
          Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) j a y k']
        have hsub : (∏ i : Fin (m + 1), (bernoulliBoolPMF p hp0 hp1
            (Fin.insertNth (α := fun _ ↦ Bool) j a y (j.succAbove i))).toReal) =
            ∏ i : Fin (m + 1), (bernoulliBoolPMF p hp0 hp1 (y i)).toReal :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) j a y i]
        rw [hsub]; ring
      simp_rw [hsplit1, ← Finset.mul_sum,
        sum_iidPMF_bernoulli_single p hp0 hp1 k', ← Finset.sum_mul, Fintype.sum_bool]
      simp [bernoulliBoolPMF_apply_true, sq]

/-- Exact binomial conditional moments for a fixed active subset `A : Finset (Fin N)`:
the fraction `(#(A.filter fun k ↦ coin k) : ℝ) / N` has mean `p * (#A / N)` and second moment
`p * (1 - p) * (#A / N^2) + (p * (#A / N))^2` under `iidPMF N (bernoulliBoolPMF p)`. -/
lemma iidPMF_bernoulli_subset_moments {N : ℕ} (hN : 1 ≤ N) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Finset (Fin N)) :
    (∑ coin : Fin N → Bool, (iidPMF N (bernoulliBoolPMF p hp0 hp1) coin).toReal *
        (((A.filter fun k ↦ coin k).card : ℝ) / (N : ℝ)) =
      p * ((A.card : ℝ) / (N : ℝ))) ∧
    (∑ coin : Fin N → Bool, (iidPMF N (bernoulliBoolPMF p hp0 hp1) coin).toReal *
        ((((A.filter fun k ↦ coin k).card : ℝ) / (N : ℝ)) ^ 2) =
      p * (1 - p) * ((A.card : ℝ) / ((N : ℝ) ^ 2)) +
        (p * ((A.card : ℝ) / (N : ℝ))) ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hrew : ∀ coin : Fin N → Bool,
      ((A.filter fun k ↦ coin k).card : ℝ) = ∑ k ∈ A, (if coin k then (1 : ℝ) else 0) := by
    intro coin
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro k _; split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · simp_rw [hrew, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ k ∈ A,
        (∑ coin : Fin N → Bool, (iidPMF N (bernoulliBoolPMF p hp0 hp1) coin).toReal *
          ((if coin k then (1 : ℝ) else 0) * (N : ℝ)⁻¹)) = p * (N : ℝ)⁻¹ := by
      intro k _
      have hmul : ∀ coin : Fin N → Bool,
          (iidPMF N (bernoulliBoolPMF p hp0 hp1) coin).toReal *
            ((if coin k then (1 : ℝ) else 0) * (N : ℝ)⁻¹) =
          ((iidPMF N (bernoulliBoolPMF p hp0 hp1) coin).toReal *
            (if coin k then (1 : ℝ) else 0)) * (N : ℝ)⁻¹ := fun _ ↦ by ring
      simp_rw [hmul, ← Finset.sum_mul, sum_iidPMF_bernoulli_single]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  · have hsq_rew : ∀ coin : Fin N → Bool,
        (((A.filter fun k ↦ coin k).card : ℝ) / (N : ℝ)) ^ 2 =
        ((N : ℝ) ^ 2)⁻¹ * ∑ j ∈ A, ∑ k ∈ A,
          ((if coin j then (1 : ℝ) else 0) * (if coin k then (1 : ℝ) else 0)) := by
      intro coin
      rw [hrew coin, div_pow, div_eq_inv_mul, sq (∑ j ∈ A, _)]
      apply congrArg (((N : ℝ) ^ 2)⁻¹ * ·)
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
    have hpull : ∀ coin : Fin N → Bool,
        (iidPMF N (bernoulliBoolPMF p hp0 hp1) coin).toReal *
          (((N : ℝ) ^ 2)⁻¹ * ∑ j ∈ A, ∑ k ∈ A,
            ((if coin j then (1 : ℝ) else 0) * (if coin k then (1 : ℝ) else 0))) =
        ((N : ℝ) ^ 2)⁻¹ * ∑ j ∈ A, ∑ k ∈ A,
          (iidPMF N (bernoulliBoolPMF p hp0 hp1) coin).toReal *
            ((if coin j then (1 : ℝ) else 0) * (if coin k then (1 : ℝ) else 0)) := by
      intro coin
      rw [← mul_assoc, mul_comm _ ((N : ℝ) ^ 2)⁻¹, mul_assoc, Finset.mul_sum]
      apply congrArg (((N : ℝ) ^ 2)⁻¹ * ·)
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
    simp_rw [hsq_rew, hpull]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hcomm2 :
        (∑ j ∈ A, ∑ coin : Fin N → Bool, ∑ k ∈ A,
          (iidPMF N (bernoulliBoolPMF p hp0 hp1) coin).toReal *
            ((if coin j then (1 : ℝ) else 0) * (if coin k then (1 : ℝ) else 0))) =
        ∑ j ∈ A, ∑ k ∈ A, ∑ coin : Fin N → Bool,
          (iidPMF N (bernoulliBoolPMF p hp0 hp1) coin).toReal *
            ((if coin j then (1 : ℝ) else 0) * (if coin k then (1 : ℝ) else 0)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hcomm2]
    have hsplit_j : ∀ j ∈ A,
        (∑ k ∈ A, ∑ coin : Fin N → Bool,
          (iidPMF N (bernoulliBoolPMF p hp0 hp1) coin).toReal *
            ((if coin j then (1 : ℝ) else 0) * (if coin k then (1 : ℝ) else 0))) =
        p + ((A.card : ℝ) - 1) * p ^ 2 := by
      intro j hj
      rw [← Finset.add_sum_erase A _ hj]
      have hdiag :
          (∑ coin : Fin N → Bool, (iidPMF N (bernoulliBoolPMF p hp0 hp1) coin).toReal *
            ((if coin j then (1 : ℝ) else 0) * (if coin j then (1 : ℝ) else 0))) = p := by
        have h1 : ∀ coin : Fin N → Bool,
            (if coin j then (1 : ℝ) else 0) * (if coin j then (1 : ℝ) else 0) =
            if coin j then (1 : ℝ) else 0 := fun coin ↦ by split_ifs <;> ring
        simp_rw [h1, sum_iidPMF_bernoulli_single]
      have hoff : ∀ k ∈ A.erase j,
          (∑ coin : Fin N → Bool, (iidPMF N (bernoulliBoolPMF p hp0 hp1) coin).toReal *
            ((if coin j then (1 : ℝ) else 0) * (if coin k then (1 : ℝ) else 0))) = p ^ 2 := by
        intro k hk
        exact sum_iidPMF_bernoulli_pair p hp0 hp1 (Finset.ne_of_mem_erase hk).symm
      rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const,
        Finset.card_erase_of_mem hj, nsmul_eq_mul, Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩),
        Nat.cast_one]
    have hsum_A :
        (∑ j ∈ A, ∑ k ∈ A, ∑ coin : Fin N → Bool,
          (iidPMF N (bernoulliBoolPMF p hp0 hp1) coin).toReal *
            ((if coin j then (1 : ℝ) else 0) * (if coin k then (1 : ℝ) else 0))) =
        (A.card : ℝ) * (p + ((A.card : ℝ) - 1) * p ^ 2) := by
      rw [Finset.sum_congr rfl hsplit_j, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_A]
    field_simp [hNpos.ne']
    ring

/-! ### Conditional Sampling-Without-Replacement Moments for `S → E` Transitions -/

private lemma uniformPermPMF_sampling_single {N : ℕ}
    (nt : ℕ) (hnt : nt ≤ N) (k : Fin N) :
    (∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
      (if (perm.symm k).val < nt then (1 : ℝ) else 0)) = (nt : ℝ) / (N : ℝ) := by
  have hsplit : ∀ perm : Equiv.Perm (Fin N),
      (if (perm.symm k).val < nt then (1 : ℝ) else 0) =
      ∑ r : Fin N, if r.val < nt then if perm.symm k = r then (1 : ℝ) else 0 else 0 := by
    intro perm
    by_cases hlt : (perm.symm k).val < nt
    · rw [ite_eq_left hlt, Finset.sum_eq_single (perm.symm k)]
      · simp [hlt]
      · intro r _ hr
        split_ifs with h1 h2
        · exact absurd h2.symm hr
        · rfl
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right hlt]
      symm
      apply Finset.sum_eq_zero; intro r _
      split_ifs with hr hpr
      · exfalso; rw [← hpr] at hr; exact hlt hr
      · rfl
      · rfl
  simp_rw [hsplit, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ r : Fin N,
      (∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
        (if r.val < nt then if perm.symm k = r then (1 : ℝ) else 0 else 0)) =
      if r.val < nt then (N : ℝ)⁻¹ else 0 := by
    intro r
    by_cases hr : r.val < nt
    · simp_rw [ite_eq_left hr]
      have hperm_inv :
          (∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
            (if perm.symm k = r then (1 : ℝ) else 0)) =
          ∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
            (if perm r = k then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro perm _
        by_cases hpk : perm r = k
        · have : perm.symm k = r := perm.symm_apply_eq.mpr hpk.symm
          simp [hpk, this]
        · have : perm.symm k ≠ r := fun h ↦ hpk (perm.symm_apply_eq.mp h).symm
          simp [hpk, this]
      rw [hperm_inv, uniformPermPMF_real_setOf]
      let _mPerm : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
      have hsing : @MeasurableSingletonClass (Equiv.Perm (Fin N)) _mPerm := ⟨fun _ ↦ trivial⟩
      rw [@Equiv.Perm.uniformMeasure_real_apply_eq (Fin N) _ _ _ r k, Fintype.card_fin]
    · simp only [ite_eq_right hr, mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
  have hcard_lt : (Finset.univ.filter fun r : Fin N ↦ r.val < nt).card = nt := by
    have himg : (Finset.univ.filter fun r : Fin N ↦ r.val < nt).image Fin.val =
        Finset.range nt := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨_, hr, he⟩ ↦ he ▸ hr, fun hm ↦ ⟨⟨m, lt_of_lt_of_le hm hnt⟩, hm, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  rw [← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul, div_eq_mul_inv]

/-- Exact first moment for `#{k ∈ Sset | (perm⁻¹ k).val < nt} / N` under `uniformPermPMF N`
for any `1 ≤ N`. -/
lemma uniformPermPMF_sampling_mean {N : ℕ} (hN : 1 ≤ N)
    (Sset : Finset (Fin N)) (nt : ℕ) (hnt : nt ≤ N) :
    ∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
        (((Sset.filter fun k ↦ (perm.symm k).val < nt).card : ℝ) / (N : ℝ)) =
      ((nt : ℝ) / (N : ℝ)) * ((Sset.card : ℝ) / (N : ℝ)) := by
  have _hne : NeZero N := ⟨by omega⟩
  have hrew : ∀ perm : Equiv.Perm (Fin N),
      ((Sset.filter fun k ↦ (perm.symm k).val < nt).card : ℝ) =
      ∑ k ∈ Sset, (if (perm.symm k).val < nt then (1 : ℝ) else 0) := by
    intro perm
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro k _; split_ifs <;> simp
  simp_rw [hrew, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ k ∈ Sset,
      (∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
        ((if (perm.symm k).val < nt then (1 : ℝ) else 0) * (N : ℝ)⁻¹)) =
      ((nt : ℝ) / (N : ℝ)) * (N : ℝ)⁻¹ := by
    intro k _
    have hmul : ∀ perm : Equiv.Perm (Fin N),
        (uniformPermPMF N perm).toReal *
          ((if (perm.symm k).val < nt then (1 : ℝ) else 0) * (N : ℝ)⁻¹) =
        ((uniformPermPMF N perm).toReal *
          (if (perm.symm k).val < nt then (1 : ℝ) else 0)) * (N : ℝ)⁻¹ := fun _ ↦ by ring
    simp_rw [hmul, ← Finset.sum_mul, uniformPermPMF_sampling_single nt hnt k]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Exact first and second moment formulas for the number of sampled `S`-agents
`#{k ∈ S_set | (perm⁻¹ k).val < n_t}` under a uniform permutation `perm : Equiv.Perm (Fin N)`
(`Appendix A.4`, `\eqref{pdeff}`), derived directly from 1- and 2-point permutation marginals. -/
lemma uniformPermPMF_sampling_moments {N : ℕ} (hN : 2 ≤ N)
    (Sset : Finset (Fin N)) (nt : ℕ) (hnt : nt ≤ N) :
    (∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
        (((Sset.filter fun k ↦ (perm.symm k).val < nt).card : ℝ) / (N : ℝ)) =
      ((nt : ℝ) / (N : ℝ)) * ((Sset.card : ℝ) / (N : ℝ))) ∧
    (∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
        ((((Sset.filter fun k ↦ (perm.symm k).val < nt).card : ℝ) / (N : ℝ)) ^ 2) =
      ((nt : ℝ) / (N : ℝ)) * ((Sset.card : ℝ) / (N : ℝ)) *
        (1 - (Sset.card : ℝ) / (N : ℝ)) * (1 - (nt : ℝ) / (N : ℝ)) / ((N : ℝ) - 1) +
        (((nt : ℝ) / (N : ℝ)) * ((Sset.card : ℝ) / (N : ℝ))) ^ 2) := by
  have _hne : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    linarith
  have hsingle := uniformPermPMF_sampling_single (N := N) nt hnt
  have hpair : ∀ {j k : Fin N}, j ≠ k →
      (∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
        ((if (perm.symm j).val < nt then (1 : ℝ) else 0) *
          (if (perm.symm k).val < nt then (1 : ℝ) else 0))) =
      ((nt : ℝ) * ((nt : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    intro j k hjk
    have hsplit : ∀ perm : Equiv.Perm (Fin N),
        ((if (perm.symm j).val < nt then (1 : ℝ) else 0) *
          (if (perm.symm k).val < nt then (1 : ℝ) else 0)) =
        ∑ r₁ : Fin N, ∑ r₂ ∈ Finset.univ.erase r₁,
          if r₁.val < nt ∧ r₂.val < nt then
            (if perm.symm j = r₁ ∧ perm.symm k = r₂ then (1 : ℝ) else 0) else 0 := by
      intro perm
      by_cases hlt : (perm.symm j).val < nt ∧ (perm.symm k).val < nt
      · have h1' : (if (perm.symm j).val < nt then (1 : ℝ) else 0) *
            (if (perm.symm k).val < nt then (1 : ℝ) else 0) = 1 := by
          simp [hlt.1, hlt.2]
        rw [h1']
        have hne_sym : perm.symm j ≠ perm.symm k := fun h ↦ hjk (perm.symm.injective h)
        symm
        rw [Finset.sum_eq_single (perm.symm j)]
        · rw [Finset.sum_eq_single (perm.symm k)]
          · simp [hlt.1, hlt.2]
          · intro r₂ _ hr₂; split_ifs with ha hb
            · exfalso; exact hr₂ hb.2.symm
            · rfl
            · rfl
          · intro hnot; exfalso; exact hnot (Finset.mem_erase.mpr ⟨hne_sym.symm, Finset.mem_univ _⟩)
        · intro r₁ _ hr₁
          apply Finset.sum_eq_zero; intro r₂ _
          split_ifs with ha hb
          · exfalso; exact hr₁ hb.1.symm
          · rfl
          · rfl
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have h0' : (if (perm.symm j).val < nt then (1 : ℝ) else 0) *
            (if (perm.symm k).val < nt then (1 : ℝ) else 0) = 0 := by
          by_cases hj' : (perm.symm j).val < nt <;> by_cases hk' : (perm.symm k).val < nt
          · exact absurd ⟨hj', hk'⟩ hlt
          · simp [hj', hk']
          · simp [hj', hk']
          · simp [hj', hk']
        rw [h0']
        symm
        apply Finset.sum_eq_zero; intro r₁ _
        apply Finset.sum_eq_zero; intro r₂ _
        split_ifs with ha hb
        · exfalso; rw [← hb.1, ← hb.2] at ha; exact hlt ha
        · rfl
        · rfl
    simp_rw [hsplit, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner_comm : ∀ r₁ : Fin N,
        (∑ perm : Equiv.Perm (Fin N), ∑ r₂ ∈ Finset.univ.erase r₁,
          (uniformPermPMF N perm).toReal *
            (if r₁.val < nt ∧ r₂.val < nt then
              if perm.symm j = r₁ ∧ perm.symm k = r₂ then (1 : ℝ) else 0 else 0)) =
        ∑ r₂ ∈ Finset.univ.erase r₁, ∑ perm : Equiv.Perm (Fin N),
          (uniformPermPMF N perm).toReal *
            (if r₁.val < nt ∧ r₂.val < nt then
              if perm.symm j = r₁ ∧ perm.symm k = r₂ then (1 : ℝ) else 0 else 0) :=
      fun _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl fun r₁ _ ↦ hinner_comm r₁]
    have hterm : ∀ r₁ : Fin N, ∀ r₂ ∈ Finset.univ.erase r₁,
        (∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
          (if r₁.val < nt ∧ r₂.val < nt then
            if perm.symm j = r₁ ∧ perm.symm k = r₂ then (1 : ℝ) else 0 else 0)) =
        if r₁.val < nt ∧ r₂.val < nt then ((N : ℝ) * ((N : ℝ) - 1))⁻¹ else 0 := by
      intro r₁ r₂ hr₂
      have hr12 : r₁ ≠ r₂ := (Finset.mem_erase.mp hr₂).1.symm
      by_cases hlt : r₁.val < nt ∧ r₂.val < nt
      · simp_rw [ite_eq_left hlt]
        have hperm_inv :
            (∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
              (if perm.symm j = r₁ ∧ perm.symm k = r₂ then (1 : ℝ) else 0)) =
            ∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
              (if perm r₁ = j ∧ perm r₂ = k then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl; intro perm _
          have heqv : (perm.symm j = r₁ ∧ perm.symm k = r₂) ↔ (perm r₁ = j ∧ perm r₂ = k) :=
            and_congr (perm.symm_apply_eq.trans eq_comm) (perm.symm_apply_eq.trans eq_comm)
          simp [heqv]
        rw [hperm_inv, uniformPermPMF_real_setOf]
        let _mPerm : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
        have hsing : @MeasurableSingletonClass (Equiv.Perm (Fin N)) _mPerm := ⟨fun _ ↦ trivial⟩
        rw [@Equiv.Perm.uniformMeasure_real_apply_pair_eq (Fin N) _ _ _ r₁ r₂ j k hr12 hjk,
          Fintype.card_fin, one_div]
      · simp only [ite_eq_right hlt, mul_zero, Finset.sum_const_zero]
    have hsum_r :
        (∑ r₁ : Fin N, ∑ r₂ ∈ Finset.univ.erase r₁,
          ∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
            (if r₁.val < nt ∧ r₂.val < nt then
              if perm.symm j = r₁ ∧ perm.symm k = r₂ then (1 : ℝ) else 0 else 0)) =
        ∑ r₁ : Fin N, ∑ r₂ ∈ Finset.univ.erase r₁,
          if r₁.val < nt ∧ r₂.val < nt then ((N : ℝ) * ((N : ℝ) - 1))⁻¹ else 0 := by
      apply Finset.sum_congr rfl; intro r₁ _
      exact Finset.sum_congr rfl fun r₂ hr₂ ↦ hterm r₁ r₂ hr₂
    rw [hsum_r]
    have hcard_lt : (Finset.univ.filter fun r : Fin N ↦ r.val < nt).card = nt := by
      have himg : (Finset.univ.filter fun r : Fin N ↦ r.val < nt).image Fin.val =
          Finset.range nt := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨r, hr, rfl⟩; exact hr
        · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm hnt⟩, hm, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    have hsplit_sum :
        (∑ r₁ : Fin N, ∑ r₂ ∈ Finset.univ.erase r₁,
          if r₁.val < nt ∧ r₂.val < nt then ((N : ℝ) * ((N : ℝ) - 1))⁻¹ else 0) =
        (nt : ℝ) * ((nt : ℝ) - 1) * ((N : ℝ) * ((N : ℝ) - 1))⁻¹ := by
      let A := Finset.univ.filter fun r : Fin N ↦ r.val < nt
      have h1' : ∀ r₁ : Fin N,
          (∑ r₂ ∈ Finset.univ.erase r₁,
            if r₁.val < nt ∧ r₂.val < nt then ((N : ℝ) * ((N : ℝ) - 1))⁻¹ else 0) =
          if r₁ ∈ A then ((nt : ℝ) - 1) * ((N : ℝ) * ((N : ℝ) - 1))⁻¹ else 0 := by
        intro r₁
        by_cases hr₁ : r₁ ∈ A
        · have hr1_lt : r₁.val < nt := (Finset.mem_filter.mp hr₁).2
          rw [ite_eq_left hr₁]
          have hfilter :
              (∑ r₂ ∈ Finset.univ.erase r₁,
                if r₁.val < nt ∧ r₂.val < nt then ((N : ℝ) * ((N : ℝ) - 1))⁻¹ else 0) =
              ∑ _r₂ ∈ A.erase r₁, ((N : ℝ) * ((N : ℝ) - 1))⁻¹ := by
            rw [← Finset.sum_filter]
            have hfeq2 :
                ((Finset.univ.erase r₁).filter fun r₂ ↦ r₁.val < nt ∧ r₂.val < nt) =
                A.erase r₁ := by
              ext r₂
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, A]
              tauto
            rw [hfeq2]
          rw [hfilter, Finset.sum_const, Finset.card_erase_of_mem hr₁, nsmul_eq_mul]
          have hnt1 : 1 ≤ nt := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hr1_lt)
          rw [hcard_lt, Nat.cast_sub hnt1, Nat.cast_one]
        · rw [ite_eq_right hr₁]
          apply Finset.sum_eq_zero; intro r₂ _
          have hnot : ¬ (r₁.val < nt ∧ r₂.val < nt) := fun h ↦
            hr₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩)
          simp [hnot]
      rw [Finset.sum_congr rfl fun r₁ _ ↦ h1' r₁, ← Finset.sum_filter]
      have hfeq : (Finset.univ.filter fun r₁ : Fin N ↦ r₁ ∈ A) = A := by ext r₁; simp
      rw [hfeq, Finset.sum_const, hcard_lt, nsmul_eq_mul, mul_assoc]
    rw [hsplit_sum, div_eq_mul_inv]
  have hrew : ∀ perm : Equiv.Perm (Fin N),
      ((Sset.filter fun k ↦ (perm.symm k).val < nt).card : ℝ) =
      ∑ k ∈ Sset, (if (perm.symm k).val < nt then (1 : ℝ) else 0) := by
    intro perm
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro k _; split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · simp_rw [hrew, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ k ∈ Sset,
        (∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
          ((if (perm.symm k).val < nt then (1 : ℝ) else 0) * (N : ℝ)⁻¹)) =
        ((nt : ℝ) / (N : ℝ)) * (N : ℝ)⁻¹ := by
      intro k _
      have hmul : ∀ perm : Equiv.Perm (Fin N),
          (uniformPermPMF N perm).toReal *
            ((if (perm.symm k).val < nt then (1 : ℝ) else 0) * (N : ℝ)⁻¹) =
          ((uniformPermPMF N perm).toReal *
            (if (perm.symm k).val < nt then (1 : ℝ) else 0)) * (N : ℝ)⁻¹ := fun _ ↦ by ring
      simp_rw [hmul, ← Finset.sum_mul, hsingle k]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  · have hsq_rew : ∀ perm : Equiv.Perm (Fin N),
        (((Sset.filter fun k ↦ (perm.symm k).val < nt).card : ℝ) / (N : ℝ)) ^ 2 =
        ((N : ℝ) ^ 2)⁻¹ * ∑ j ∈ Sset, ∑ k ∈ Sset,
          ((if (perm.symm j).val < nt then (1 : ℝ) else 0) *
            (if (perm.symm k).val < nt then (1 : ℝ) else 0)) := by
      intro perm
      rw [hrew perm, div_pow, div_eq_inv_mul, sq (∑ j ∈ Sset, _)]
      apply congrArg (((N : ℝ) ^ 2)⁻¹ * ·)
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
    have hpull : ∀ perm : Equiv.Perm (Fin N),
        (uniformPermPMF N perm).toReal *
          (((N : ℝ) ^ 2)⁻¹ * ∑ j ∈ Sset, ∑ k ∈ Sset,
            ((if (perm.symm j).val < nt then (1 : ℝ) else 0) *
              (if (perm.symm k).val < nt then (1 : ℝ) else 0))) =
        ((N : ℝ) ^ 2)⁻¹ * ∑ j ∈ Sset, ∑ k ∈ Sset,
          (uniformPermPMF N perm).toReal *
            ((if (perm.symm j).val < nt then (1 : ℝ) else 0) *
              (if (perm.symm k).val < nt then (1 : ℝ) else 0)) := by
      intro perm
      rw [← mul_assoc, mul_comm _ ((N : ℝ) ^ 2)⁻¹, mul_assoc, Finset.mul_sum]
      apply congrArg (((N : ℝ) ^ 2)⁻¹ * ·)
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
    simp_rw [hsq_rew, hpull]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hcomm2 :
        (∑ j ∈ Sset, ∑ perm : Equiv.Perm (Fin N), ∑ k ∈ Sset,
          (uniformPermPMF N perm).toReal *
            ((if (perm.symm j).val < nt then (1 : ℝ) else 0) *
              (if (perm.symm k).val < nt then (1 : ℝ) else 0))) =
        ∑ j ∈ Sset, ∑ k ∈ Sset, ∑ perm : Equiv.Perm (Fin N),
          (uniformPermPMF N perm).toReal *
            ((if (perm.symm j).val < nt then (1 : ℝ) else 0) *
              (if (perm.symm k).val < nt then (1 : ℝ) else 0)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hcomm2]
    have hsplit_j : ∀ j ∈ Sset,
        (∑ k ∈ Sset, ∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
          ((if (perm.symm j).val < nt then (1 : ℝ) else 0) *
            (if (perm.symm k).val < nt then (1 : ℝ) else 0))) =
        (nt : ℝ) / (N : ℝ) +
          ((Sset.card : ℝ) - 1) * (((nt : ℝ) * ((nt : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))) := by
      intro j hj
      rw [← Finset.add_sum_erase Sset _ hj]
      have hdiag :
          (∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
            ((if (perm.symm j).val < nt then (1 : ℝ) else 0) *
              (if (perm.symm j).val < nt then (1 : ℝ) else 0))) = (nt : ℝ) / (N : ℝ) := by
        have h1' : ∀ perm : Equiv.Perm (Fin N),
            (if (perm.symm j).val < nt then (1 : ℝ) else 0) *
              (if (perm.symm j).val < nt then (1 : ℝ) else 0) =
            if (perm.symm j).val < nt then (1 : ℝ) else 0 := fun perm ↦ by split_ifs <;> ring
        simp_rw [h1', hsingle j]
      have hoff : ∀ k ∈ Sset.erase j,
          (∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal *
            ((if (perm.symm j).val < nt then (1 : ℝ) else 0) *
              (if (perm.symm k).val < nt then (1 : ℝ) else 0))) =
          ((nt : ℝ) * ((nt : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
        intro k hk
        exact hpair (Finset.ne_of_mem_erase hk).symm
      rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const,
        Finset.card_erase_of_mem hj, nsmul_eq_mul, Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩),
        Nat.cast_one]
    have hsum_S :
        (∑ j ∈ Sset, ∑ k ∈ Sset, ∑ perm : Equiv.Perm (Fin N),
          (uniformPermPMF N perm).toReal *
            ((if (perm.symm j).val < nt then (1 : ℝ) else 0) *
              (if (perm.symm k).val < nt then (1 : ℝ) else 0))) =
        (Sset.card : ℝ) * ((nt : ℝ) / (N : ℝ) +
          ((Sset.card : ℝ) - 1) *
            (((nt : ℝ) * ((nt : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)))) := by
      rw [Finset.sum_congr rfl hsplit_j, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_S]
    field_simp [hNpos.ne', hN1pos.ne']
    ring

/-! ### Conditional Expectation and Variance of Normalized Compartment Transitions -/

private lemma abmState_succ_filter_SE {N : ℕ} (γ ε : ℝ) (x : Fin N → ℕ)
    (steps : ℕ → StepData N) (t : ℕ) :
    (Finset.univ.filter fun k : Fin N ↦
      abmState N γ ε x steps t k = .S ∧ abmState N γ ε x steps (t + 1) k = .E) =
    (Finset.univ.filter fun k : Fin N ↦ abmState N γ ε x steps t k = .S).filter
      (fun k ↦ ((steps t).1.symm k).val < nContactsStep N γ x (abmState N γ ε x steps t)) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [abmState_succ, abmStep_apply]
  constructor
  · rintro ⟨hS, hE⟩
    refine ⟨hS, ?_⟩
    rw [hS] at hE
    dsimp only at hE
    by_contra hnot
    rw [ite_eq_right hnot] at hE
    cases hE
  · rintro ⟨hS, hlt⟩
    refine ⟨hS, ?_⟩
    rw [hS]
    dsimp only
    rw [ite_eq_left hlt]

private lemma abmState_succ_filter_EI {N : ℕ} (γ ε : ℝ) (x : Fin N → ℕ)
    (steps : ℕ → StepData N) (t : ℕ) :
    (Finset.univ.filter fun k : Fin N ↦
      abmState N γ ε x steps t k = .E ∧ abmState N γ ε x steps (t + 1) k = .I) =
    (Finset.univ.filter fun k : Fin N ↦ abmState N γ ε x steps t k = .E).filter
      (fun k ↦ (steps t).2.1 k) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [abmState_succ, abmStep_apply]
  constructor
  · rintro ⟨hE, hI⟩
    refine ⟨hE, ?_⟩
    rw [hE] at hI
    dsimp only at hI
    by_contra hnot
    have hf : (steps t).2.1 k = false := Bool.eq_false_iff.mpr hnot
    simp [hf] at hI
  · rintro ⟨hE, hc⟩
    refine ⟨hE, ?_⟩
    rw [hE]
    dsimp only
    simp [hc]

private lemma abmState_succ_filter_IR {N : ℕ} (γ ε : ℝ) (x : Fin N → ℕ)
    (steps : ℕ → StepData N) (t : ℕ) :
    (Finset.univ.filter fun k : Fin N ↦
      abmState N γ ε x steps t k = .I ∧ abmState N γ ε x steps (t + 1) k = .R) =
    (Finset.univ.filter fun k : Fin N ↦ abmState N γ ε x steps t k = .I).filter
      (fun k ↦ (steps t).2.2 k) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [abmState_succ, abmStep_apply]
  constructor
  · rintro ⟨hI, hR⟩
    refine ⟨hI, ?_⟩
    rw [hI] at hR
    dsimp only at hR
    by_contra hnot
    have hf : (steps t).2.2 k = false := Bool.eq_false_iff.mpr hnot
    simp [hf] at hR
  · rintro ⟨hI, hc⟩
    refine ⟨hI, ?_⟩
    rw [hI]
    dsimp only
    simp [hc]

private lemma abmState_finInsertNthStep_le {N T' : ℕ} (γ ε : ℝ) (x : Fin N → ℕ)
    (tFin : Fin (T' + 1)) (step : StepData N) (rest : Fin T' → StepData N) :
    abmState N γ ε x (extendSteps (finInsertNthStep tFin (step, rest))) tFin.val =
      abmState N γ ε x
        (extendSteps (finInsertNthStep tFin (defaultStepData N, rest))) tFin.val := by
  refine abmState_extendSteps_eq_of_lt γ ε x
    (finInsertNthStep tFin (defaultStepData N, rest))
    (finInsertNthStep tFin (step, rest)) (fun r hr ↦ ?_) tFin.val le_rfl
  have hr_ne : r ≠ tFin := Fin.ne_of_lt hr
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr_ne
  rw [finInsertNthStep_apply_succAbove, finInsertNthStep_apply_succAbove]

private lemma integrable_of_bounded_abm {N T : ℕ} (ν : PMF ℕ) (σ γ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : ABMSampleSpace N T → ℝ) {B : ℝ} (hf : ∀ ω, |f ω| ≤ B) :
    Integrable f (abmMeasure N T ν σ γ hσ0 hσ1 hγ0 hγ1) :=
  Integrable.of_bound (measurable_of_abmSampleSpace f).aestronglyMeasurable B
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hf ω)

private lemma memLp_of_bounded_abm {N T : ℕ} (ν : PMF ℕ) (σ γ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : ABMSampleSpace N T → ℝ) {B : ℝ} (hf : ∀ ω, |f ω| ≤ B) :
    MemLp f 2 (abmMeasure N T ν σ γ hσ0 hσ1 hγ0 hγ1) :=
  MemLp.of_bound (measurable_of_abmSampleSpace f).aestronglyMeasurable B
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hf ω)

private lemma iidPMF_stepData_sum_toReal {N T' : ℕ} (σ γ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ rest : Fin T' → StepData N,
      ∏ i : Fin T', (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (rest i)).toReal = 1 := by
  have ht := (iidPMF T' (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1)).tsum_coe
  rw [tsum_fintype] at ht
  have h2 := congrArg ENNReal.toReal ht
  rw [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at h2
  simpa [iidPMF_apply, ENNReal.toReal_prod] using h2

private lemma integral_abm_split_step {N T' : ℕ} (ν : PMF ℕ) (σ γ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (tFin : Fin (T' + 1)) (F : ABMSampleSpace N (T' + 1) → ℝ) {B : ℝ} (hF : ∀ ω, |F ω| ≤ B) :
    (∫ ω : ABMSampleSpace N (T' + 1), F ω
        ∂(abmMeasure N (T' + 1) ν σ γ hσ0 hσ1 hγ0 hγ1)) =
      ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal *
        ∑ rest : Fin T' → StepData N,
          (∏ i : Fin T', (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (rest i)).toReal) *
          ∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal *
            F (x, finInsertNthStep tFin (step, rest)) := by
  let pM := abmTrajectoryPMF N (T' + 1) ν σ γ hσ0 hσ1 hγ0 hγ1
  have hint : Integrable F pM.toMeasure :=
    integrable_of_bounded_abm ν σ γ hσ0 hσ1 hγ0 hγ1 F hF
  have hμ : pM.toMeasure = Measure.sum (fun ω ↦ pM ω • Measure.dirac ω) := by
    rw [← pM.toMeasure.sum_smul_dirac]
    congr 1; ext ω
    rw [pM.toMeasure_apply_singleton ω (measurableSet_singleton ω)]
  have htsum_eq : ∫ ω, F ω ∂pM.toMeasure = ∑' ω, (pM ω).toReal * F ω := by
    rw [integral_countable hint]
    congr 1; ext ω
    simp [Measure.real, PMF.toMeasure_apply_singleton, smul_eq_mul]
  have hsumm_all : Summable (fun ω : ABMSampleSpace N (T' + 1) ↦ (pM ω).toReal * F ω) := by
    rw [hμ] at hint
    have h1 := (integrable_sum_dirac_iff (fun _ ↦ PMF.apply_ne_top _ _)).mp hint
    refine h1.of_norm_bounded (fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact le_rfl
  have hsumm_slice : ∀ x : Fin N → ℕ,
      Summable (fun steps : Fin (T' + 1) → StepData N ↦ (pM (x, steps)).toReal * F (x, steps)) :=
    fun _ ↦ Summable.of_finite
  change ∫ ω, F ω ∂pM.toMeasure = _
  rw [htsum_eq, Summable.tsum_prod' hsumm_all hsumm_slice]
  congr 1; ext x
  rw [tsum_fintype, ← (finInsertNthStep tFin).sum_comp, Fintype.sum_prod_type]
  have hstep_sum :
      (∑ step : StepData N, ∑ rest : Fin T' → StepData N,
        (pM (x, finInsertNthStep tFin (step, rest))).toReal *
          F (x, finInsertNthStep tFin (step, rest))) =
      ∑ rest : Fin T' → StepData N,
        (iidPMF N ν x).toReal *
          ((∏ i : Fin T', (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (rest i)).toReal) *
          (∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal *
            F (x, finInsertNthStep tFin (step, rest)))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro rest _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro step _
    dsimp only [pM]
    rw [abmTrajectoryPMF_apply, ENNReal.toReal_mul, iidPMF_stepData_split]
    ring
  rw [hstep_sum, ← Finset.mul_sum]

private lemma sum_stepPMF_perm_only {N : ℕ} (σ γ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (g : Equiv.Perm (Fin N) → ℝ) :
    (∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal * g step.1) =
      ∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal * g perm := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro perm _
  have hcongr :
      (∑ coinEI : Fin N → Bool, ∑ coinIR : Fin N → Bool,
        (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (perm, coinEI, coinIR)).toReal * g perm) =
      ∑ coinEI : Fin N → Bool, ∑ coinIR : Fin N → Bool,
        (uniformPermPMF N perm).toReal *
          ((iidPMF N (bernoulliBoolPMF σ hσ0 hσ1) coinEI).toReal *
            ((iidPMF N (bernoulliBoolPMF γ hγ0 hγ1) coinIR).toReal * g perm)) := by
    apply Finset.sum_congr rfl; intro coinEI _
    apply Finset.sum_congr rfl; intro coinIR _
    rw [stepPMF_split]; ring
  rw [hcongr]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, iidPMF_bernoulli_sum_toReal, one_mul]

private lemma sum_stepPMF_coinEI_only {N : ℕ} (σ γ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (g : (Fin N → Bool) → ℝ) :
    (∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal * g step.2.1) =
      ∑ coinEI : Fin N → Bool,
        (iidPMF N (bernoulliBoolPMF σ hσ0 hσ1) coinEI).toReal * g coinEI := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hpull :
      (∑ perm : Equiv.Perm (Fin N), ∑ coinEI : Fin N → Bool, ∑ coinIR : Fin N → Bool,
        (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (perm, coinEI, coinIR)).toReal * g coinEI) =
      (∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal) *
        (∑ coinEI : Fin N → Bool,
          ((iidPMF N (bernoulliBoolPMF σ hσ0 hσ1) coinEI).toReal * g coinEI) *
            (∑ coinIR : Fin N → Bool,
              (iidPMF N (bernoulliBoolPMF γ hγ0 hγ1) coinIR).toReal)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro perm _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro coinEI _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro coinIR _
    rw [stepPMF_split]; ring
  rw [hpull, uniformPermPMF_sum_toReal, one_mul]
  simp_rw [iidPMF_bernoulli_sum_toReal, mul_one]

private lemma sum_stepPMF_coinIR_only {N : ℕ} (σ γ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (g : (Fin N → Bool) → ℝ) :
    (∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal * g step.2.2) =
      ∑ coinIR : Fin N → Bool,
        (iidPMF N (bernoulliBoolPMF γ hγ0 hγ1) coinIR).toReal * g coinIR := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hpull :
      (∑ perm : Equiv.Perm (Fin N), ∑ coinEI : Fin N → Bool, ∑ coinIR : Fin N → Bool,
        (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (perm, coinEI, coinIR)).toReal * g coinIR) =
      (∑ perm : Equiv.Perm (Fin N), (uniformPermPMF N perm).toReal) *
        ((∑ coinEI : Fin N → Bool, (iidPMF N (bernoulliBoolPMF σ hσ0 hσ1) coinEI).toReal) *
          (∑ coinIR : Fin N → Bool,
            (iidPMF N (bernoulliBoolPMF γ hγ0 hγ1) coinIR).toReal * g coinIR)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro perm _
    apply Finset.sum_congr rfl; intro coinEI _
    apply Finset.sum_congr rfl; intro coinIR _
    rw [stepPMF_split]; ring
  rw [hpull, uniformPermPMF_sum_toReal, iidPMF_bernoulli_sum_toReal, one_mul, one_mul]

private lemma frac_bound_unit {N : ℕ} {A : Finset (Fin N)} (hN : 1 ≤ N) :
    0 ≤ (A.card : ℝ) / (N : ℝ) ∧ (A.card : ℝ) / (N : ℝ) ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, ?_⟩
  rw [div_le_one hNpos]
  exact_mod_cast (Finset.card_le_univ A).trans_eq (Fintype.card_fin N)

private lemma mFrac_abs_le_one {N : ℕ} (m : ℕ) (hm : m ≤ N) :
    |(m : ℝ) / (N : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  cases N with
  | zero => simp
  | succ n =>
    have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_one hNpos]
    exact_mod_cast hm

private lemma prod_unit_le_one {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha1 hb0).trans (by linarith)

/-- Generic total-expectation and total-variance transfer lemma for a bounded functional
`Y : ABMSampleSpace N (T' + 1) → ℝ` whose step-`tFin` conditional expectation is `M` (which
depends only on the steps prior to `tFin`) and whose conditional second moment satisfies
`𝔼[Y^2 | past] ≤ c + M^2` with `0 ≤ c`. -/
private lemma expectation_and_variance_of_step_cond {N T' : ℕ} (ν : PMF ℕ)
    (σ γ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (tFin : Fin (T' + 1)) (Y M : ABMSampleSpace N (T' + 1) → ℝ)
    (hY_bound : ∀ ω, |Y ω| ≤ 1) (hM_bound : ∀ ω, |M ω| ≤ 1)
    (hcond_M : ∀ x : Fin N → ℕ, ∀ rest : Fin T' → StepData N, ∀ step : StepData N,
      M (x, finInsertNthStep tFin (step, rest)) =
        M (x, finInsertNthStep tFin (defaultStepData N, rest)))
    {c : ℝ} (hc0 : 0 ≤ c)
    (hstep_eval : ∀ x : Fin N → ℕ, ∀ rest : Fin T' → StepData N,
      (∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal *
          Y (x, finInsertNthStep tFin (step, rest)) =
        M (x, finInsertNthStep tFin (defaultStepData N, rest))) ∧
      (∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal *
          (Y (x, finInsertNthStep tFin (step, rest))) ^ 2 ≤
        c + (M (x, finInsertNthStep tFin (defaultStepData N, rest))) ^ 2)) :
    let μ := abmMeasure N (T' + 1) ν σ γ hσ0 hσ1 hγ0 hγ1
    (∫ ω, Y ω ∂μ = ∫ ω, M ω ∂μ) ∧
    ProbabilityTheory.variance Y μ ≤ c + ProbabilityTheory.variance M μ := by
  let μ := abmMeasure N (T' + 1) ν σ γ hσ0 hσ1 hγ0 hγ1
  have hexp_eq : ∫ ω, Y ω ∂μ = ∫ ω, M ω ∂μ := by
    rw [integral_abm_split_step ν σ γ hσ0 hσ1 hγ0 hγ1 tFin Y hY_bound,
      integral_abm_split_step ν σ γ hσ0 hσ1 hγ0 hγ1 tFin M hM_bound]
    congr 1; ext x; congr 1
    apply Finset.sum_congr rfl; intro rest _
    congr 1
    rw [(hstep_eval x rest).1]
    have hconst :
        (∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal *
          M (x, finInsertNthStep tFin (step, rest))) =
        M (x, finInsertNthStep tFin (defaultStepData N, rest)) := by
      have heq : ∀ step : StepData N,
          (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal *
            M (x, finInsertNthStep tFin (step, rest)) =
          (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal *
            M (x, finInsertNthStep tFin (defaultStepData N, rest)) :=
        fun step ↦ by rw [hcond_M x rest step]
      simp_rw [heq, ← Finset.sum_mul, stepPMF_sum_toReal, one_mul]
    exact hconst.symm
  refine ⟨hexp_eq, ?_⟩
  have hY_mem : MemLp Y 2 μ := memLp_of_bounded_abm ν σ γ hσ0 hσ1 hγ0 hγ1 Y hY_bound
  have hM_mem : MemLp M 2 μ := memLp_of_bounded_abm ν σ γ hσ0 hσ1 hγ0 hγ1 M hM_bound
  rw [variance_eq_sub hY_mem, variance_eq_sub hM_mem]
  have hsq1 : ∫ ω, (Y ^ 2) ω ∂μ = ∫ ω, (Y ω) ^ 2 ∂μ := rfl
  have hsq2 : ∫ ω, (M ^ 2) ω ∂μ = ∫ ω, (M ω) ^ 2 ∂μ := rfl
  rw [hsq1, hsq2, hexp_eq]
  have hrest_sum1 := iidPMF_stepData_sum_toReal (N := N) (T' := T') σ γ hσ0 hσ1 hγ0 hγ1
  have hx_sum1 : ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), (iidPMF N ν).tsum_coe,
      ENNReal.toReal_one]
  have hsq_le : ∫ ω, (Y ω) ^ 2 ∂μ ≤ c + ∫ ω, (M ω) ^ 2 ∂μ := by
    rw [integral_abm_split_step ν σ γ hσ0 hσ1 hγ0 hγ1 tFin (fun ω ↦ (Y ω) ^ 2)
        (fun ω ↦ by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hY_bound ω)),
      integral_abm_split_step ν σ γ hσ0 hσ1 hγ0 hγ1 tFin (fun ω ↦ (M ω) ^ 2)
        (fun ω ↦ by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hM_bound ω))]
    have hconst_term :
        (∑' x : Fin N → ℕ, (iidPMF N ν x).toReal *
          ∑ rest : Fin T' → StepData N,
            (∏ i : Fin T', (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (rest i)).toReal) *
            (c + (M (x, finInsertNthStep tFin (defaultStepData N, rest))) ^ 2)) =
        c +
        (∑' x : Fin N → ℕ, (iidPMF N ν x).toReal *
          ∑ rest : Fin T' → StepData N,
            (∏ i : Fin T', (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (rest i)).toReal) *
            ∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal *
              (M (x, finInsertNthStep tFin (step, rest))) ^ 2) := by
      have hpull_rest : ∀ x : Fin N → ℕ,
          (∑ rest : Fin T' → StepData N,
            (∏ i : Fin T', (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (rest i)).toReal) *
            (c + (M (x, finInsertNthStep tFin (defaultStepData N, rest))) ^ 2)) =
          c +
          ∑ rest : Fin T' → StepData N,
            (∏ i : Fin T', (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (rest i)).toReal) *
            ∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal *
              (M (x, finInsertNthStep tFin (step, rest))) ^ 2 := by
        intro x
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hrest_sum1, one_mul]
        congr 1
        apply Finset.sum_congr rfl; intro rest _
        congr 1
        have heq : ∀ step : StepData N,
            (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal *
              (M (x, finInsertNthStep tFin (step, rest))) ^ 2 =
            (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal *
              (M (x, finInsertNthStep tFin (defaultStepData N, rest))) ^ 2 :=
          fun step ↦ by rw [hcond_M x rest step]
        simp_rw [heq, ← Finset.sum_mul, stepPMF_sum_toReal, one_mul]
      simp_rw [hpull_rest, mul_add]
      have htot : Summable (fun x : Fin N → ℕ ↦ (iidPMF N ν x).toReal) :=
        ENNReal.summable_toReal (by rw [(iidPMF N ν).tsum_coe]; exact ENNReal.one_ne_top)
      have hsumm_x1 : Summable (fun x : Fin N → ℕ ↦ (iidPMF N ν x).toReal * c) :=
        htot.mul_right c
      have hsumm_x2 : Summable (fun x : Fin N → ℕ ↦
          (iidPMF N ν x).toReal *
            ∑ rest : Fin T' → StepData N,
              (∏ i : Fin T', (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (rest i)).toReal) *
              ∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal *
                (M (x, finInsertNthStep tFin (step, rest))) ^ 2) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_) (htot.mul_right 1)
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        calc
          ∑ rest : Fin T' → StepData N,
              (∏ i : Fin T', (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (rest i)).toReal) *
              ∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal *
                (M (x, finInsertNthStep tFin (step, rest))) ^ 2
            ≤ ∑ rest : Fin T' → StepData N,
                (∏ i : Fin T', (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (rest i)).toReal) * 1 := by
              refine Finset.sum_le_sum fun rest _ ↦
                mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
              calc
                ∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal *
                    (M (x, finInsertNthStep tFin (step, rest))) ^ 2
                  ≤ ∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal * 1 := by
                    refine Finset.sum_le_sum fun step _ ↦
                      mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                    rw [← sq_abs]
                    exact pow_le_one₀ (abs_nonneg _) (hM_bound _)
                _ = 1 := by simp [stepPMF_sum_toReal]
          _ = 1 := by simp [hrest_sum1]
      rw [Summable.tsum_add hsumm_x1 hsumm_x2, tsum_mul_right, hx_sum1, one_mul]
    rw [← hconst_term]
    have htot : Summable (fun x : Fin N → ℕ ↦ (iidPMF N ν x).toReal) :=
      ENNReal.summable_toReal (by rw [(iidPMF N ν).tsum_coe]; exact ENNReal.one_ne_top)
    have hsumm_lhs : Summable (fun x : Fin N → ℕ ↦ (iidPMF N ν x).toReal *
        ∑ rest : Fin T' → StepData N,
          (∏ i : Fin T', (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (rest i)).toReal) *
          ∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal *
            (Y (x, finInsertNthStep tFin (step, rest))) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_) (htot.mul_right 1)
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      calc
        ∑ rest : Fin T' → StepData N,
            (∏ i : Fin T', (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (rest i)).toReal) *
            ∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal *
              (Y (x, finInsertNthStep tFin (step, rest))) ^ 2
          ≤ ∑ rest : Fin T' → StepData N,
              (∏ i : Fin T', (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (rest i)).toReal) * 1 := by
            refine Finset.sum_le_sum fun rest _ ↦
              mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
            calc
              ∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal *
                  (Y (x, finInsertNthStep tFin (step, rest))) ^ 2
                ≤ ∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal * 1 := by
                  refine Finset.sum_le_sum fun step _ ↦
                    mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                  rw [← sq_abs]
                  exact pow_le_one₀ (abs_nonneg _) (hY_bound _)
              _ = 1 := by simp [stepPMF_sum_toReal]
        _ = 1 := by simp [hrest_sum1]
    have hsumm_rhs : Summable (fun x : Fin N → ℕ ↦ (iidPMF N ν x).toReal *
        ∑ rest : Fin T' → StepData N,
          (∏ i : Fin T', (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (rest i)).toReal) *
          (c + (M (x, finInsertNthStep tFin (defaultStepData N, rest))) ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
        (htot.mul_right (c + 1))
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      calc
        ∑ rest : Fin T' → StepData N,
            (∏ i : Fin T', (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (rest i)).toReal) *
            (c + (M (x, finInsertNthStep tFin (defaultStepData N, rest))) ^ 2)
          ≤ ∑ rest : Fin T' → StepData N,
              (∏ i : Fin T', (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 (rest i)).toReal) * (c + 1) := by
            refine Finset.sum_le_sum fun rest _ ↦
              mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
            have : (M (x, finInsertNthStep tFin (defaultStepData N, rest))) ^ 2 ≤ 1 := by
              rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hM_bound _)
            linarith
        _ = c + 1 := by rw [← Finset.sum_mul, hrest_sum1, one_mul]
    refine Summable.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
      hsumm_lhs hsumm_rhs
    refine Finset.sum_le_sum fun rest _ ↦
      mul_le_mul_of_nonneg_left (hstep_eval x rest).2
        (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  linarith

private lemma coinTransition_expectation_and_variance {N T t : ℕ} (hN : 1 ≤ N)
    (ht : t < T) (ν : PMF ℕ) {σ γ ε : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (comp : Compartment) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (coinOf : StepData N → Fin N → Bool)
    (hsum_coin : ∀ g : (Fin N → Bool) → ℝ,
      (∑ step : StepData N, (stepPMF N σ γ hσ0 hσ1 hγ0 hγ1 step).toReal * g (coinOf step)) =
        ∑ coin : Fin N → Bool, (iidPMF N (bernoulliBoolPMF p hp0 hp1) coin).toReal * g coin)
    (Y : ABMSampleSpace N T → ℝ)
    (hY_def : ∀ ω : ABMSampleSpace N T,
      Y ω = (((Finset.univ.filter fun k : Fin N ↦
        abmState N γ ε ω.1 (extendSteps ω.2) t k = comp).filter
          fun k ↦ coinOf (extendSteps ω.2 t) k).card : ℝ) / (N : ℝ)) :
    let μ := abmMeasure N T ν σ γ hσ0 hσ1 hγ0 hγ1
    let CFrac : ABMSampleSpace N T → ℝ := fun ω ↦
      ((Finset.univ.filter fun k : Fin N ↦
        abmState N γ ε ω.1 (extendSteps ω.2) t k = comp).card : ℝ) / (N : ℝ)
    (∫ ω, Y ω ∂μ = p * ∫ ω, CFrac ω ∂μ) ∧
    ProbabilityTheory.variance Y μ ≤
      1 / (N : ℝ) + ProbabilityTheory.variance (fun ω ↦ p * CFrac ω) μ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨T', hT'⟩ : ∃ T', T = T' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  subst hT'
  let tFin : Fin (T' + 1) := ⟨t, ht⟩
  let CFrac : ABMSampleSpace N (T' + 1) → ℝ := fun ω ↦
    ((Finset.univ.filter fun k : Fin N ↦
      abmState N γ ε ω.1 (extendSteps ω.2) t k = comp).card : ℝ) / (N : ℝ)
  let M : ABMSampleSpace N (T' + 1) → ℝ := fun ω ↦ p * CFrac ω
  have hY_bound : ∀ ω, |Y ω| ≤ 1 := fun ω ↦ by
    rw [hY_def]
    exact mFrac_abs_le_one _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
  have hM_bound : ∀ ω, |M ω| ≤ 1 := by
    intro ω
    dsimp only [M, CFrac]
    have hc0 : 0 ≤ ((Finset.univ.filter fun k : Fin N ↦
        abmState N γ ε ω.1 (extendSteps ω.2) t k = comp).card : ℝ) / (N : ℝ) := by positivity
    have hc1 : ((Finset.univ.filter fun k : Fin N ↦
        abmState N γ ε ω.1 (extendSteps ω.2) t k = comp).card : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
    rw [abs_of_nonneg (mul_nonneg hp0 hc0)]
    exact prod_unit_le_one hp1 hc0 hc1
  have hcond_M : ∀ x : Fin N → ℕ, ∀ rest : Fin T' → StepData N, ∀ step : StepData N,
      M (x, finInsertNthStep tFin (step, rest)) =
        M (x, finInsertNthStep tFin (defaultStepData N, rest)) := by
    intro x rest step
    have hz := abmState_finInsertNthStep_le γ ε x tFin step rest
    dsimp only [M, CFrac]
    rw [hz]
  have hres := expectation_and_variance_of_step_cond ν σ γ hσ0 hσ1 hγ0 hγ1 tFin Y M
    hY_bound hM_bound hcond_M (div_nonneg zero_le_one hNpos.le) (fun x rest ↦ by
      let z := abmState N γ ε x
        (extendSteps (finInsertNthStep tFin (defaultStepData N, rest))) tFin.val
      let Cset := Finset.univ.filter fun k : Fin N ↦ z k = comp
      have hY_eq : ∀ step : StepData N,
          Y (x, finInsertNthStep tFin (step, rest)) =
            ((Cset.filter fun k ↦ coinOf step k).card : ℝ) / (N : ℝ) := by
        intro step
        rw [hY_def]
        have hz' := abmState_finInsertNthStep_le γ ε x tFin step rest
        have hst : extendSteps (finInsertNthStep tFin (step, rest)) t = step := by
          rw [extendSteps_def, dite_eq_left ht]
          exact finInsertNthStep_apply_same tFin step rest
        dsimp only [Cset, z]
        rw [hz', hst]
      have hM_eq : M (x, finInsertNthStep tFin (defaultStepData N, rest)) =
          p * ((Cset.card : ℝ) / (N : ℝ)) := rfl
      obtain ⟨hm1, hm2⟩ := iidPMF_bernoulli_subset_moments hN p hp0 hp1 Cset
      refine ⟨?_, ?_⟩
      · simp_rw [hY_eq]
        rw [hsum_coin (fun c ↦ ((Cset.filter fun k ↦ c k).card : ℝ) / (N : ℝ)), hm1, hM_eq]
      · simp_rw [hY_eq]
        rw [hsum_coin (fun c ↦ (((Cset.filter fun k ↦ c k).card : ℝ) / (N : ℝ)) ^ 2), hm2, hM_eq]
        have hc01 := frac_bound_unit (A := Cset) hN
        have hterm_le :
            p * (1 - p) * ((Cset.card : ℝ) / ((N : ℝ) ^ 2)) ≤ 1 / (N : ℝ) := by
          have hrew : p * (1 - p) * ((Cset.card : ℝ) / ((N : ℝ) ^ 2)) =
              (p * (1 - p) * ((Cset.card : ℝ) / (N : ℝ))) / (N : ℝ) := by ring
          rw [hrew]
          apply div_le_div_of_nonneg_right _ hNpos.le
          have h1 : p * (1 - p) ≤ 1 := prod_unit_le_one hp1 (by linarith) (by linarith)
          exact prod_unit_le_one h1 hc01.1 hc01.2
        linarith)
  refine ⟨hres.1.trans (integral_const_mul p _), hres.2⟩

/-- Exact expectation and variance decomposition for the `S → E` transition fraction `m_{se}(t + 1)`
(`Appendix A.4`, `\eqref{bogota}` and the total-variance equation on line 885):
`𝔼[m_{se}(t + 1)] = 𝔼[n(t) s(t)]`, and for `2 ≤ N`,
`Var(m_{se}(t + 1)) ≤ 1 / (N - 1) + Var(n(t) s(t))`. -/
theorem mSEFrac_expectation_and_variance {N T t : ℕ} (hN : 2 ≤ N) (ht : t < T)
    (ν : PMF ℕ) {σ γ ε : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let μ := abmMeasure N T ν σ γ hσ0 hσ1 hγ0 hγ1
    (∫ ω, mSEFrac N γ ε ω.1 (extendSteps ω.2) t ∂μ =
      ∫ ω, nContactsFrac N γ ε ω.1 (extendSteps ω.2) t *
        sFrac N γ ε ω.1 (extendSteps ω.2) t ∂μ) ∧
    ProbabilityTheory.variance (fun ω ↦ mSEFrac N γ ε ω.1 (extendSteps ω.2) t) μ ≤
      1 / ((N : ℝ) - 1) +
        ProbabilityTheory.variance
          (fun ω ↦ nContactsFrac N γ ε ω.1 (extendSteps ω.2) t *
            sFrac N γ ε ω.1 (extendSteps ω.2) t) μ := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    linarith
  obtain ⟨T', hT'⟩ : ∃ T', T = T' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  subst hT'
  let tFin : Fin (T' + 1) := ⟨t, ht⟩
  let Y : ABMSampleSpace N (T' + 1) → ℝ := fun ω ↦ mSEFrac N γ ε ω.1 (extendSteps ω.2) t
  let M : ABMSampleSpace N (T' + 1) → ℝ := fun ω ↦
    nContactsFrac N γ ε ω.1 (extendSteps ω.2) t * sFrac N γ ε ω.1 (extendSteps ω.2) t
  have hY_bound : ∀ ω, |Y ω| ≤ 1 := fun ω ↦ by
    dsimp only [Y]; rw [mSEFrac_def]
    exact mFrac_abs_le_one _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
  have hM_bound : ∀ ω, |M ω| ≤ 1 := by
    intro ω
    dsimp only [M]
    have hn0 : 0 ≤ nContactsFrac N γ ε ω.1 (extendSteps ω.2) t := by
      rw [nContactsFrac_def]; positivity
    have hn1 : nContactsFrac N γ ε ω.1 (extendSteps ω.2) t ≤ 1 := by
      rw [nContactsFrac_def, div_le_one hNpos, nContactsStep_def]
      exact_mod_cast min_le_right _ N
    have hs0 : 0 ≤ sFrac N γ ε ω.1 (extendSteps ω.2) t := by
      rw [sFrac_def]; positivity
    have hs1 : sFrac N γ ε ω.1 (extendSteps ω.2) t ≤ 1 := by
      rw [sFrac_def, div_le_one hNpos, sCount_def]
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
    rw [abs_of_nonneg (mul_nonneg hn0 hs0)]
    exact prod_unit_le_one hn1 hs0 hs1
  have hcond_M : ∀ x : Fin N → ℕ, ∀ rest : Fin T' → StepData N, ∀ step : StepData N,
      M (x, finInsertNthStep tFin (step, rest)) =
        M (x, finInsertNthStep tFin (defaultStepData N, rest)) := by
    intro x rest step
    have hz := abmState_finInsertNthStep_le γ ε x tFin step rest
    change nContactsFrac N γ ε x (extendSteps (finInsertNthStep tFin (step, rest))) tFin.val *
        sFrac N γ ε x (extendSteps (finInsertNthStep tFin (step, rest))) tFin.val =
      nContactsFrac N γ ε x (extendSteps (finInsertNthStep tFin (defaultStepData N, rest)))
        tFin.val *
        sFrac N γ ε x (extendSteps (finInsertNthStep tFin (defaultStepData N, rest))) tFin.val
    rw [nContactsFrac_def, nContactsFrac_def, sFrac_def, sFrac_def, sCount_def, sCount_def, hz]
  refine expectation_and_variance_of_step_cond ν σ γ hσ0 hσ1 hγ0 hγ1 tFin Y M
    hY_bound hM_bound hcond_M (div_nonneg zero_le_one hN1pos.le) (fun x rest ↦ ?_)
  let z := abmState N γ ε x (extendSteps (finInsertNthStep tFin (defaultStepData N, rest))) tFin.val
  let Sset := Finset.univ.filter fun k : Fin N ↦ z k = .S
  let nt := nContactsStep N γ x z
  have hnt_le : nt ≤ N := by
    dsimp only [nt]; rw [nContactsStep_def]; exact min_le_right _ N
  have hY_eq : ∀ step : StepData N,
      Y (x, finInsertNthStep tFin (step, rest)) =
        ((Sset.filter fun k ↦ (step.1.symm k).val < nt).card : ℝ) / (N : ℝ) := by
    intro step
    dsimp only [Y]
    rw [mSEFrac_def, mSE_def, abmState_succ_filter_SE]
    have hz' := abmState_finInsertNthStep_le γ ε x tFin step rest
    have hst : extendSteps (finInsertNthStep tFin (step, rest)) t = step := by
      rw [extendSteps_def, dite_eq_left ht]
      exact finInsertNthStep_apply_same tFin step rest
    change (((Finset.univ.filter fun k : Fin N ↦
        abmState N γ ε x (extendSteps (finInsertNthStep tFin (step, rest))) tFin.val k = .S).filter
          fun k ↦ ((extendSteps (finInsertNthStep tFin (step, rest)) tFin.val).1.symm k).val <
            nContactsStep N γ x
              (abmState N γ ε x (extendSteps (finInsertNthStep tFin (step, rest)))
                tFin.val)).card : ℝ) / (N : ℝ) = _
    rw [hz', hst]
  have hM_eq : M (x, finInsertNthStep tFin (defaultStepData N, rest)) =
      ((nt : ℝ) / (N : ℝ)) * ((Sset.card : ℝ) / (N : ℝ)) := by
    dsimp only [M]; rw [nContactsFrac_def, sFrac_def, sCount_def]
  obtain ⟨hm1, hm2⟩ := uniformPermPMF_sampling_moments hN Sset nt hnt_le
  refine ⟨?_, ?_⟩
  · simp_rw [hY_eq]
    rw [sum_stepPMF_perm_only (N := N) σ γ hσ0 hσ1 hγ0 hγ1
      (fun perm ↦ ((Sset.filter fun k ↦ (perm.symm k).val < nt).card : ℝ) / (N : ℝ)),
      hm1, hM_eq]
  · simp_rw [hY_eq]
    rw [sum_stepPMF_perm_only (N := N) σ γ hσ0 hσ1 hγ0 hγ1
      (fun perm ↦ (((Sset.filter fun k ↦ (perm.symm k).val < nt).card : ℝ) / (N : ℝ)) ^ 2),
      hm2, hM_eq]
    have hn0 : 0 ≤ (nt : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg nt) hNpos.le
    have hn_le1 : (nt : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hnt_le)
    have hs01 := frac_bound_unit (A := Sset) hN1
    have hterm_le1 :
        ((nt : ℝ) / (N : ℝ)) * ((Sset.card : ℝ) / (N : ℝ)) *
          (1 - (Sset.card : ℝ) / (N : ℝ)) * (1 - (nt : ℝ) / (N : ℝ)) / ((N : ℝ) - 1) ≤
        1 / ((N : ℝ) - 1) := by
      apply div_le_div_of_nonneg_right _ hN1pos.le
      have hns : ((nt : ℝ) / (N : ℝ)) * ((Sset.card : ℝ) / (N : ℝ)) ≤ 1 :=
        prod_unit_le_one hn_le1 hs01.1 hs01.2
      have hns1 : ((nt : ℝ) / (N : ℝ)) * ((Sset.card : ℝ) / (N : ℝ)) *
          (1 - (Sset.card : ℝ) / (N : ℝ)) ≤ 1 :=
        prod_unit_le_one hns (by linarith [hs01.2]) (by linarith [hs01.1])
      exact prod_unit_le_one hns1 (by linarith [hn_le1]) (by linarith [hn0])
    linarith

/-- Exact expectation and variance bound for `m_{ei}(t + 1)` (`E → I` transitions):
`𝔼[m_{ei}(t + 1)] = σ 𝔼[e(t)]` and `Var(m_{ei}(t + 1)) ≤ 1 / N + Var(σ e(t))`. -/
theorem mEIFrac_expectation_and_variance {N T t : ℕ} (hN : 1 ≤ N) (ht : t < T)
    (ν : PMF ℕ) {σ γ ε : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let μ := abmMeasure N T ν σ γ hσ0 hσ1 hγ0 hγ1
    (∫ ω, mEIFrac N γ ε ω.1 (extendSteps ω.2) t ∂μ =
      σ * ∫ ω, eFrac N γ ε ω.1 (extendSteps ω.2) t ∂μ) ∧
    ProbabilityTheory.variance (fun ω ↦ mEIFrac N γ ε ω.1 (extendSteps ω.2) t) μ ≤
      1 / (N : ℝ) +
        ProbabilityTheory.variance (fun ω ↦ σ * eFrac N γ ε ω.1 (extendSteps ω.2) t) μ := by
  exact coinTransition_expectation_and_variance hN ht ν hσ0 hσ1 hγ0 hγ1
    .E σ hσ0 hσ1 (fun s ↦ s.2.1) (sum_stepPMF_coinEI_only σ γ hσ0 hσ1 hγ0 hγ1)
    (fun ω ↦ mEIFrac N γ ε ω.1 (extendSteps ω.2) t)
    (fun ω ↦ by rw [mEIFrac_def, mEI_def, abmState_succ_filter_EI])

/-- Exact expectation and variance bound for `m_{ir}(t + 1)` (`I → R` transitions):
`𝔼[m_{ir}(t + 1)] = γ 𝔼[i(t)]` and `Var(m_{ir}(t + 1)) ≤ 1 / N + Var(γ i(t))`. -/
theorem mIRFrac_expectation_and_variance {N T t : ℕ} (hN : 1 ≤ N) (ht : t < T)
    (ν : PMF ℕ) {σ γ ε : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let μ := abmMeasure N T ν σ γ hσ0 hσ1 hγ0 hγ1
    (∫ ω, mIRFrac N γ ε ω.1 (extendSteps ω.2) t ∂μ =
      γ * ∫ ω, iFrac N γ ε ω.1 (extendSteps ω.2) t ∂μ) ∧
    ProbabilityTheory.variance (fun ω ↦ mIRFrac N γ ε ω.1 (extendSteps ω.2) t) μ ≤
      1 / (N : ℝ) +
        ProbabilityTheory.variance (fun ω ↦ γ * iFrac N γ ε ω.1 (extendSteps ω.2) t) μ := by
  exact coinTransition_expectation_and_variance hN ht ν hσ0 hσ1 hγ0 hγ1
    .I γ hγ0 hγ1 (fun s ↦ s.2.2) (sum_stepPMF_coinIR_only σ γ hσ0 hσ1 hγ0 hγ1)
    (fun ω ↦ mIRFrac N γ ε ω.1 (extendSteps ω.2) t)
    (fun ω ↦ by rw [mIRFrac_def, mIR_def, abmState_succ_filter_IR])

end

end Papers.arxiv_2212_04545
