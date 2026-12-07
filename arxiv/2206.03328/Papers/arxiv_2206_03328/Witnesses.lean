module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaan Ul Haque, Vivek Borkar,
   "Concentration bounds for SSP Q-learning for average cost MDPs", arXiv:2206.03328 (v2),
   https://arxiv.org/abs/2206.03328. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2206_03328.MDPWitness
public import «Papers».arxiv_2206_03328.MainTheorem

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Concrete Non-Degenerate Stochastic CoupledMarkovSA Witness

Constructs a genuine, non-degenerate infinite-horizon stochastic 2D `CoupledMarkovSA` system
(`witnessCoupledSA`) on the product probability space `ℕ → (ℝ × Bool)` with non-constant weight
`![1, 2]`, state-varying unichain transition matrix `P_w`, state-dependent contraction `F`,
genuinely random martingale difference noise `M`, strict two-sided slope gap `L₅ = 1 < 2 = L₆`,
and joint instantiation of **Lemma 1**, **Theorem 2**, **Lemma 2**, and **Theorem 1(a)–(b)** with
strictly positive tail lower bounds, while publicly re-exporting `MDPWitness`.

## Main declarations

* `Papers.«arxiv-2206.03328».witnessWeight`, `Papers.«arxiv-2206.03328».WitnessOmega`,
  `Papers.«arxiv-2206.03328».witnessCoupledSA`,
  `Papers.«arxiv-2206.03328».witnessCoupledSA_nontrivial`,
  `Papers.«arxiv-2206.03328».witnessCoupledSA_instantiates_all_theorems`: concrete stochastic
  2D `CoupledMarkovSA` witness and joint instantiation of all concentration bounds.

## Source correspondence

* `main.tex` (`arXiv:2206.03328v2`):
  * Sections 3–4 (`witnessCoupledSA`, `witnessCoupledSA_instantiates_all_theorems`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory Topology

namespace Papers.arxiv_2206_03328

section CoupledSAWitness

/-- Non-constant weight vector `![1, 2]` on `Fin 2`. -/
@[expose] def witnessWeight : Fin 2 → ℝ := ![1, 2]

lemma witnessWeight_def : witnessWeight = ![1, 2] := by rfl

@[simp, grind =]
lemma witnessWeight_apply (i : Fin 2) : witnessWeight i = (![1, 2] : Fin 2 → ℝ) i := by rfl

lemma witnessWeight_zero_ne_one : witnessWeight 0 ≠ witnessWeight 1 := by
  norm_num [witnessWeight]

/-- Pointwise positivity of `witnessWeight`. -/
instance instIsPosWeightWitnessWeight : MeasureTheory.IsPosWeight witnessWeight :=
  MeasureTheory.isPosWeight_iff.mpr fun i ↦ by fin_cases i <;> norm_num

/-- Local Borel `MeasurableSpace` instance on `WeightedSupFun (Fin 2) witnessWeight`. -/
noncomputable local instance instMeasurableSpaceWitnessWeight :
    MeasurableSpace (WeightedSupFun (Fin 2) witnessWeight) :=
  borel (WeightedSupFun (Fin 2) witnessWeight)

/-- Local `BorelSpace` instance on `WeightedSupFun (Fin 2) witnessWeight`. -/
local instance instBorelSpaceWitnessWeight :
    BorelSpace (WeightedSupFun (Fin 2) witnessWeight) :=
  ⟨rfl⟩

/-- Sample path space `ℕ → (ℝ × Bool)` supporting infinitely many i.i.d. uniform-coin shocks. -/
abbrev WitnessOmega : Type := ℕ → (ℝ × Bool)

private lemma fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private noncomputable def mkW (r₀ r₁ : ℝ) : WeightedSupFun (Fin 2) witnessWeight :=
  WeightedSupFun.ofFun ![r₀, r₁] (C := max |r₀| |r₁|) (le_max_of_le_left (abs_nonneg r₀)) fun i ↦ by
    fin_cases i
    · simp
    · simp only [witnessWeight_apply]
      change |r₁| ≤ max |r₀| |r₁| * 2
      nlinarith [le_max_right |r₀| |r₁|, abs_nonneg r₁]

@[simp]
private lemma mkW_zero (r₀ r₁ : ℝ) : mkW r₀ r₁ 0 = r₀ := rfl

@[simp]
private lemma mkW_one (r₀ r₁ : ℝ) : mkW r₀ r₁ 1 = r₁ := rfl

private lemma norm_mkW_le {r₀ r₁ C : ℝ} (hC : 0 ≤ C) (h0 : |r₀| ≤ C) (h1 : |r₁| ≤ 2 * C) :
    ‖mkW r₀ r₁‖ ≤ C := by
  refine (WeightedSupFun.norm_le_iff hC).mpr fun i ↦ ?_
  fin_cases i
  · simpa [witnessWeight_apply] using h0
  · simpa [witnessWeight_apply] using (by linarith : |r₁| ≤ C * 2)

private lemma abs_apply_zero_le_norm (x : WeightedSupFun (Fin 2) witnessWeight) :
    |x 0| ≤ ‖x‖ := by
  simpa [witnessWeight_apply] using WeightedSupFun.abs_apply_le_norm_mul x 0

private lemma abs_apply_one_le_two_mul_norm (x : WeightedSupFun (Fin 2) witnessWeight) :
    |x 1| ≤ 2 * ‖x‖ := by
  simpa [witnessWeight_apply, mul_comm] using WeightedSupFun.abs_apply_le_norm_mul x 1

private lemma continuous_mkW_pair : Continuous (fun p : ℝ × ℝ ↦ mkW p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨a, b⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨a', b'⟩ hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp
  rw [dist_eq_norm]
  have hsub : mkW a' b' - mkW a b = mkW (a' - a) (b' - b) := by
    ext i; fin_cases i <;> simp
  rw [hsub]
  have hle : ‖mkW (a' - a) (b' - b)‖ ≤ max |a' - a| (|b' - b| / 2) := by
    refine norm_mkW_le (le_max_of_le_left (abs_nonneg _)) (le_max_left _ _) ?_
    linarith [le_max_right |a' - a| (|b' - b| / 2)]
  exact hle.trans_lt (max_lt (hp.1.trans_le (by linarith)) (by linarith [hp.2]))

private noncomputable def unitIntervalProb : Measure ℝ :=
  Measure.restrict volume (Set.Icc (0 : ℝ) 1)

private local instance instIsProbabilityMeasureUnitIntervalProb :
    IsProbabilityMeasure unitIntervalProb := by
  refine ⟨?_⟩
  rw [unitIntervalProb, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private noncomputable def fairCoinProb : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private local instance instIsProbabilityMeasureFairCoinProb :
    IsProbabilityMeasure fairCoinProb := by
  refine ⟨?_⟩
  simp [fairCoinProb, ENNReal.inv_two_add_inv_two]

private noncomputable def stepMeasure : Measure (ℝ × Bool) :=
  unitIntervalProb.prod fairCoinProb

private local instance instIsProbabilityMeasureStepMeasure :
    IsProbabilityMeasure stepMeasure :=
  inferInstanceAs (IsProbabilityMeasure (unitIntervalProb.prod fairCoinProb))

private noncomputable def witnessμ : Measure WitnessOmega :=
  Measure.infinitePi (fun _ : ℕ ↦ stepMeasure)

private local instance instIsProbabilityMeasureWitnessμ :
    IsProbabilityMeasure witnessμ :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ stepMeasure)))

private def witnessCoord (k : ℕ) (ω : WitnessOmega) : ℝ × Bool := ω k

private def witnessFiltration : Filtration ℕ (inferInstance : MeasurableSpace WitnessOmega) where
  seq n := TauCeti.Probability.blockSigma witnessCoord (Set.Iic n)
  mono' _ _ hij := TauCeti.Probability.blockSigma_mono (Set.Iic_subset_Iic.mpr hij)
  le' n := TauCeti.Probability.blockSigma_le (Set.Iic n) fun k _ ↦ measurable_pi_apply k

private noncomputable def pTrans (w : WeightedSupFun (Fin 2) witnessWeight) : ℝ :=
  1 / 2 + (1 / 4) * max (-1) (min 1 (w 0))

private lemma pTrans_mem_Icc (w : WeightedSupFun (Fin 2) witnessWeight) :
    pTrans w ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  have h1 : (-1 : ℝ) ≤ max (-1) (min 1 (w 0)) := le_max_left _ _
  have h2 : max (-1) (min 1 (w 0)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  dsimp only [pTrans]
  exact ⟨by linarith, by linarith⟩

private lemma abs_pTrans_sub_le (w u : WeightedSupFun (Fin 2) witnessWeight) :
    |pTrans w - pTrans u| ≤ (1 / 4) * ‖w - u‖ := by
  have hmin : |min 1 (w 0) - min 1 (u 0)| ≤ |w 0 - u 0| := by
    cases le_total 1 (w 0) <;> cases le_total 1 (u 0) <;>
      simp only [min_eq_left, min_eq_right, *] <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (w 0 - u 0), neg_le_abs (w 0 - u 0)]
  have hmax : |max (-1) (min 1 (w 0)) - max (-1) (min 1 (u 0))| ≤
      |min 1 (w 0) - min 1 (u 0)| := by
    cases le_total (-1) (min 1 (w 0)) <;> cases le_total (-1) (min 1 (u 0)) <;>
      simp only [max_eq_left, max_eq_right, *] <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (min 1 (w 0) - min 1 (u 0)), neg_le_abs (min 1 (w 0) - min 1 (u 0))]
  have hdiff : pTrans w - pTrans u =
      (1 / 4) * (max (-1) (min 1 (w 0)) - max (-1) (min 1 (u 0))) := by
    dsimp only [pTrans]; ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hw : |w 0 - u 0| ≤ ‖w - u‖ := by
    simpa [WeightedSupFun.coe_sub] using abs_apply_zero_le_norm (w - u)
  linarith

private lemma continuous_pTrans : Continuous pTrans :=
  continuous_const.add (continuous_const.mul (continuous_const.max (continuous_const.min
    (WeightedSupFun.continuous_apply 0))))

private noncomputable def witnessP (w : WeightedSupFun (Fin 2) witnessWeight) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![pTrans w, 1 - pTrans w], ![1 / 2, 1 / 2]]

private lemma witnessP_isUnichain (w : WeightedSupFun (Fin 2) witnessWeight) :
    (witnessP w).IsUnichain := by
  have hp := pTrans_mem_Icc w
  have hStoch : IsStochasticMatrix (witnessP w) := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [witnessP] <;> linarith [hp.1, hp.2]
    · fin_cases i <;> simp [witnessP, Fin.sum_univ_two]; norm_num
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨0, fun i ↦ ⟨1, ?_⟩⟩
  rw [pow_one]
  fin_cases i <;> simp [witnessP]; linarith [hp.1]

private noncomputable def witnessF (x : WeightedSupFun (Fin 2) witnessWeight) (i : Fin 2)
    (lam : ℝ) : WeightedSupFun (Fin 2) witnessWeight :=
  match i with
  | 0 => mkW ((1 / 4) * (x 0 + lam) - lam) ((1 / 2) * (x 1 + lam) - lam)
  | 1 => mkW ((1 / 2) * (x 0 + lam) - lam) ((1 / 4) * (x 1 + lam) - lam)

private noncomputable def witnessM :
    ℕ → WitnessOmega → WeightedSupFun (Fin 2) witnessWeight →
      WeightedSupFun (Fin 2) witnessWeight
  | 0, _, _ => 0
  | n + 1, ω, x => (if (ω (n + 1)).2 then (1 / 8 : ℝ) else -(1 / 8 : ℝ)) • x

private noncomputable def witness_f (x : WeightedSupFun (Fin 2) witnessWeight) : ℝ :=
  min (x 0 + 1 / 2) (2 * (x 0 + 1 / 2))

private def witnessΓ (u : ℝ) : ℝ := max (-2) (min 2 u)

private noncomputable def witnessA (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private noncomputable def witnessA' (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2) ^ 2

private noncomputable def witnessXStar (lam : ℝ) : WeightedSupFun (Fin 2) witnessWeight :=
  mkW (-lam) (-lam)

private noncomputable def witnessStepWithFlags (n : ℕ)
    (t : Fin 2 × WeightedSupFun (Fin 2) witnessWeight × ℝ) (b₁ b₂ : Bool) :
    Fin 2 × WeightedSupFun (Fin 2) witnessWeight × ℝ :=
  let y' : Fin 2 := if b₁ then 0 else 1
  let m : WeightedSupFun (Fin 2) witnessWeight :=
    (if b₂ then (1 / 8 : ℝ) else -(1 / 8 : ℝ)) • t.2.1
  let x' : WeightedSupFun (Fin 2) witnessWeight :=
    t.2.1 + witnessA n • (witnessF t.2.1 t.1 t.2.2 - t.2.1 + m)
  let lam' : ℝ := witnessΓ (t.2.2 + witnessA' n * witness_f t.2.1)
  (y', x', lam')

private noncomputable def witnessStateRec :
    ℕ → WitnessOmega → Fin 2 × WeightedSupFun (Fin 2) witnessWeight × ℝ
  | 0, _ => (0, mkW 1 0, 0)
  | n + 1, ω =>
    let t := witnessStateRec n ω
    witnessStepWithFlags n t (decide ((ω (n + 1)).1 ≤ witnessP t.2.1 t.1 0)) (ω (n + 1)).2

private noncomputable def witnessY (n : ℕ) (ω : WitnessOmega) : Fin 2 :=
  (witnessStateRec n ω).1

private lemma witnessStateRec_eq_iters (n : ℕ) (ω : WitnessOmega) :
    (witnessStateRec n ω).2.1 =
      saFastIter witnessF witnessM witness_f witnessΓ witnessA witnessA' witnessY
        (fun _ ↦ mkW 1 0) (fun _ ↦ 0) n ω ∧
    (witnessStateRec n ω).2.2 =
      saSlowIter witnessF witnessM witness_f witnessΓ witnessA witnessA' witnessY
        (fun _ ↦ mkW 1 0) (fun _ ↦ 0) n ω := by
  induction n with
  | zero => simp [witnessStateRec, saFastIter_zero, saSlowIter_zero]
  | succ k ih =>
    rcases ih with ⟨ihx, ihlam⟩
    rw [saFastIter_succ, saSlowIter_succ, ← ihx, ← ihlam]
    constructor <;> simp [witnessStateRec, witnessStepWithFlags, witnessY, witnessM]

private noncomputable def replayState :
    ∀ k : ℕ, (Fin k → Bool × Bool) → Fin 2 × WeightedSupFun (Fin 2) witnessWeight × ℝ
  | 0, _ => (0, mkW 1 0, 0)
  | k + 1, f =>
    witnessStepWithFlags k (replayState k (f ∘ Fin.castSucc))
      (f (Fin.last k)).1 (f (Fin.last k)).2

private noncomputable def histBool : ∀ k : ℕ, WitnessOmega → (Fin k → Bool × Bool)
  | 0, _ => Fin.elim0
  | k + 1, ω =>
    Fin.snoc (histBool k ω)
      (decide ((ω (k + 1)).1 ≤ witnessP (witnessStateRec k ω).2.1 (witnessStateRec k ω).1 0),
        (ω (k + 1)).2)

private lemma replayState_histBool (n : ℕ) (ω : WitnessOmega) :
    replayState n (histBool n ω) = witnessStateRec n ω := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [replayState, histBool, witnessStateRec]
    have hpre : (Fin.snoc (histBool k ω)
        (decide ((ω (k + 1)).1 ≤ witnessP (witnessStateRec k ω).2.1
          (witnessStateRec k ω).1 0), (ω (k + 1)).2)) ∘ Fin.castSucc = histBool k ω := by
      funext i
      exact Fin.snoc_castSucc _ _ i
    rw [hpre, ih, Fin.snoc_last]

private lemma witnessM_eq_ite (k : ℕ)
    (x : WitnessOmega → WeightedSupFun (Fin 2) witnessWeight) :
    (fun ω ↦ witnessM (k + 1) ω (x ω)) =
      fun ω ↦ if (ω (k + 1)).2 = true then (1 / 8 : ℝ) • x ω else (-(1 / 8 : ℝ)) • x ω := by
  funext ω
  rcases h : (ω (k + 1)).2 with _ | _ <;> simp [witnessM, h]

private lemma continuous_witnessF (s : Fin 2) :
    Continuous (fun p : WeightedSupFun (Fin 2) witnessWeight × ℝ ↦ witnessF p.1 s p.2) := by
  have hx0 : Continuous (fun p : WeightedSupFun (Fin 2) witnessWeight × ℝ ↦ p.1 0) :=
    (WeightedSupFun.continuous_apply 0).comp continuous_fst
  have hx1 : Continuous (fun p : WeightedSupFun (Fin 2) witnessWeight × ℝ ↦ p.1 1) :=
    (WeightedSupFun.continuous_apply 1).comp continuous_fst
  fin_cases s
  · refine continuous_mkW_pair.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_const.mul (hx0.add continuous_snd)).sub continuous_snd
    · exact (continuous_const.mul (hx1.add continuous_snd)).sub continuous_snd
  · refine continuous_mkW_pair.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_const.mul (hx0.add continuous_snd)).sub continuous_snd
    · exact (continuous_const.mul (hx1.add continuous_snd)).sub continuous_snd

private lemma continuous_witness_f : Continuous witness_f :=
  ((WeightedSupFun.continuous_apply 0).add continuous_const).min
    (continuous_const.mul ((WeightedSupFun.continuous_apply 0).add continuous_const))

private lemma continuous_witnessΓ : Continuous witnessΓ :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma measurable_witnessP_zero {m : MeasurableSpace WitnessOmega}
    {st : WitnessOmega → Fin 2 × WeightedSupFun (Fin 2) witnessWeight × ℝ}
    (hst : Measurable[m] st) :
    Measurable[m] (fun ω ↦ witnessP (st ω).2.1 (st ω).1 0) := by
  let _ : MeasurableSpace WitnessOmega := m
  have hy : Measurable (fun ω ↦ (st ω).1) := measurable_fst.comp hst
  have hx : Measurable (fun ω ↦ (st ω).2.1) := measurable_fst.comp (measurable_snd.comp hst)
  have heq : (fun ω ↦ witnessP (st ω).2.1 (st ω).1 0) =
      fun ω ↦ if (st ω).1 = 0 then pTrans (st ω).2.1 else 1 / 2 := by
    funext ω
    rcases fin2_eq (st ω).1 with h | h <;> simp [witnessP, h]
  rw [heq]
  exact Measurable.ite (hy (measurableSet_singleton 0))
    (continuous_pTrans.measurable.comp hx) measurable_const

private lemma measurable_witnessStateRec (n : ℕ) :
    Measurable[witnessFiltration n] (witnessStateRec n) := by
  induction n with
  | zero => exact measurable_const
  | succ k ih =>
    let _ : MeasurableSpace WitnessOmega := witnessFiltration (k + 1)
    have hprev : Measurable (witnessStateRec k) :=
      ih.mono (witnessFiltration.mono (Nat.le_succ k)) le_rfl
    have hcoord : Measurable (witnessCoord (k + 1)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_Iic.mpr le_rfl)
    have hω1 : Measurable (fun ω ↦ (witnessCoord (k + 1) ω).1) := measurable_fst.comp hcoord
    have hω2 : Measurable (fun ω ↦ (witnessCoord (k + 1) ω).2) := measurable_snd.comp hcoord
    have hyk : Measurable (fun ω ↦ (witnessStateRec k ω).1) := measurable_fst.comp hprev
    have hxk : Measurable (fun ω ↦ (witnessStateRec k ω).2.1) :=
      measurable_fst.comp (measurable_snd.comp hprev)
    have hlamk : Measurable (fun ω ↦ (witnessStateRec k ω).2.2) :=
      measurable_snd.comp (measurable_snd.comp hprev)
    have hp0 : Measurable (fun ω ↦
        witnessP (witnessStateRec k ω).2.1 (witnessStateRec k ω).1 0) :=
      measurable_witnessP_zero hprev
    have hset_le : MeasurableSet {ω | (ω (k + 1)).1 ≤
        witnessP (witnessStateRec k ω).2.1 (witnessStateRec k ω).1 0} :=
      measurableSet_le hω1 hp0
    have hset_dec : MeasurableSet {ω | decide ((ω (k + 1)).1 ≤
        witnessP (witnessStateRec k ω).2.1 (witnessStateRec k ω).1 0) = true} := by
      simpa only [decide_eq_true_eq] using hset_le
    have hy' : Measurable (fun ω ↦ (witnessStateRec (k + 1) ω).1) :=
      Measurable.ite hset_dec measurable_const measurable_const
    have hF_meas : Measurable (fun ω ↦
        witnessF (witnessStateRec k ω).2.1 (witnessStateRec k ω).1 (witnessStateRec k ω).2.2) := by
      have hset0 : MeasurableSet {ω | (witnessStateRec k ω).1 = 0} :=
        hyk (measurableSet_singleton 0)
      have heq : (fun ω ↦ witnessF (witnessStateRec k ω).2.1 (witnessStateRec k ω).1
            (witnessStateRec k ω).2.2) =
          fun ω ↦ if (witnessStateRec k ω).1 = 0 then
            witnessF (witnessStateRec k ω).2.1 0 (witnessStateRec k ω).2.2
          else witnessF (witnessStateRec k ω).2.1 1 (witnessStateRec k ω).2.2 := by
        funext ω
        rcases fin2_eq (witnessStateRec k ω).1 with h | h <;> simp [h]
      rw [heq]
      exact Measurable.ite hset0 ((continuous_witnessF 0).measurable.comp (hxk.prodMk hlamk))
        ((continuous_witnessF 1).measurable.comp (hxk.prodMk hlamk))
    have hm_meas : Measurable (fun ω ↦ witnessM (k + 1) ω (witnessStateRec k ω).2.1) := by
      rw [witnessM_eq_ite k (fun ω ↦ (witnessStateRec k ω).2.1)]
      exact Measurable.ite (hω2 (measurableSet_singleton true))
        ((continuous_const_smul (1 / 8 : ℝ)).measurable.comp hxk)
        ((continuous_const_smul (-(1 / 8 : ℝ))).measurable.comp hxk)
    have hx' : Measurable (fun ω ↦ (witnessStateRec (k + 1) ω).2.1) := by
      change Measurable (fun ω ↦ (witnessStateRec k ω).2.1 + witnessA k •
        (witnessF (witnessStateRec k ω).2.1 (witnessStateRec k ω).1 (witnessStateRec k ω).2.2 -
          (witnessStateRec k ω).2.1 + witnessM (k + 1) ω (witnessStateRec k ω).2.1))
      exact hxk.add (Measurable.const_smul ((hF_meas.sub hxk).add hm_meas) (witnessA k))
    have hlam' : Measurable (fun ω ↦ (witnessStateRec (k + 1) ω).2.2) :=
      continuous_witnessΓ.measurable.comp
        (hlamk.add (measurable_const.mul (continuous_witness_f.measurable.comp hxk)))
    exact hy'.prodMk (hx'.prodMk hlam')

private lemma measurable_histBool (n : ℕ) :
    Measurable[witnessFiltration n] (histBool n) := by
  induction n with
  | zero => exact measurable_const
  | succ k ih =>
    let _ : MeasurableSpace WitnessOmega := witnessFiltration (k + 1)
    have hk_prev : Measurable (histBool k) :=
      ih.mono (witnessFiltration.mono (Nat.le_succ k)) le_rfl
    have hst : Measurable (witnessStateRec k) :=
      (measurable_witnessStateRec k).mono (witnessFiltration.mono (Nat.le_succ k)) le_rfl
    have hcoord : Measurable (witnessCoord (k + 1)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_Iic.mpr le_rfl)
    have hω1 : Measurable (fun ω ↦ (witnessCoord (k + 1) ω).1) := measurable_fst.comp hcoord
    have hω2 : Measurable (fun ω ↦ (witnessCoord (k + 1) ω).2) := measurable_snd.comp hcoord
    have hp0 : Measurable (fun ω ↦
        witnessP (witnessStateRec k ω).2.1 (witnessStateRec k ω).1 0) :=
      measurable_witnessP_zero hst
    have hb1 : Measurable (fun ω ↦
        decide ((ω (k + 1)).1 ≤ witnessP (witnessStateRec k ω).2.1 (witnessStateRec k ω).1 0)) := by
      have heq : (fun ω ↦ decide ((ω (k + 1)).1 ≤
            witnessP (witnessStateRec k ω).2.1 (witnessStateRec k ω).1 0)) =
          fun ω ↦ if (ω (k + 1)).1 ≤
            witnessP (witnessStateRec k ω).2.1 (witnessStateRec k ω).1 0 then true else false := by
        funext ω; simp
      rw [heq]
      exact Measurable.ite (measurableSet_le hω1 hp0) measurable_const measurable_const
    change Measurable (histBool (k + 1))
    refine Measurable.of_eval fun i ↦ ?_
    refine Fin.lastCases ?_ ?_ i
    · have hlast : (fun c ↦ histBool (k + 1) c (Fin.last k)) =
          fun c ↦ (decide ((c (k + 1)).1 ≤
            witnessP (witnessStateRec k c).2.1 (witnessStateRec k c).1 0),
            (witnessCoord (k + 1) c).2) := by
        funext c; simp [histBool, Fin.snoc_last, witnessCoord]
      rw [hlast]
      exact hb1.prodMk hω2
    · intro j
      have hcast : (fun c ↦ histBool (k + 1) c j.castSucc) = fun c ↦ histBool k c j := by
        funext c; simp [histBool, Fin.snoc_castSucc]
      rw [hcast]
      exact (measurable_pi_apply j).comp hk_prev

private lemma witnessY_markov (n : ℕ) (j : Fin 2) :
    witnessμ[Set.indicator {ω | witnessY (n + 1) ω = j} (1 : WitnessOmega → ℝ) |
        witnessFiltration n] =ᵐ[witnessμ]
      fun ω ↦ witnessP
        (saFastIter witnessF witnessM witness_f witnessΓ witnessA witnessA' witnessY
          (fun _ ↦ mkW 1 0) (fun _ ↦ 0) n ω)
        (witnessY n ω) j := by
  let A : (Fin n → Bool × Bool) → Set WitnessOmega := fun f ↦ {ω | histBool n ω = f}
  let B : (Fin n → Bool × Bool) → Set WitnessOmega := fun f ↦
    {ω | (if (ω (n + 1)).1 ≤ witnessP (replayState n f).2.1 (replayState n f).1 0
      then (0 : Fin 2) else 1) = j}
  have h_decomp : Set.indicator {ω | witnessY (n + 1) ω = j} (1 : WitnessOmega → ℝ) =
      ∑ f : Fin n → Bool × Bool, fun ω ↦ (A f).indicator (1 : WitnessOmega → ℝ) ω *
        (B f).indicator (1 : WitnessOmega → ℝ) ω := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (histBool n ω)]
    · have hA1 : (A (histBool n ω)).indicator (1 : WitnessOmega → ℝ) ω = 1 := by simp [A]
      rw [hA1, one_mul]
      have hy1 : witnessY (n + 1) ω =
          if (ω (n + 1)).1 ≤ witnessP (replayState n (histBool n ω)).2.1
            (replayState n (histBool n ω)).1 0 then 0 else 1 := by
        rw [replayState_histBool]
        simp [witnessY, witnessStateRec, witnessStepWithFlags]
      by_cases hω : witnessY (n + 1) ω = j
      · have hB1 : (B (histBool n ω)).indicator (1 : WitnessOmega → ℝ) ω = 1 :=
          Set.indicator_of_mem (by simpa [B, hy1] using hω) _
        rw [hB1, Set.indicator_of_mem hω]; rfl
      · have hB0 : (B (histBool n ω)).indicator (1 : WitnessOmega → ℝ) ω = 0 :=
          Set.indicator_of_notMem (by simpa [B, hy1] using hω) _
        rw [hB0, Set.indicator_of_notMem hω]
    · intro f _ hf
      have hA0 : (A f).indicator (1 : WitnessOmega → ℝ) ω = 0 :=
        Set.indicator_of_notMem (fun (hmem : ω ∈ A f) ↦ hf hmem.symm) _
      rw [hA0, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hmA_n : ∀ f, MeasurableSet[witnessFiltration n] (A f) := fun f ↦ by
    let _ : MeasurableSpace WitnessOmega := witnessFiltration n
    exact (measurable_histBool n) (measurableSet_singleton f)
  have hA_sm : ∀ f, StronglyMeasurable[witnessFiltration n]
      ((A f).indicator (1 : WitnessOmega → ℝ)) := fun f ↦
    stronglyMeasurable_const.indicator (hmA_n f)
  have hB_sm : ∀ f, StronglyMeasurable[TauCeti.Probability.blockSigma witnessCoord {n + 1}]
      ((B f).indicator (1 : WitnessOmega → ℝ)) := fun f ↦ by
    have hcoord : Measurable[TauCeti.Probability.blockSigma witnessCoord {n + 1}]
        (witnessCoord (n + 1)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton (n + 1))
    have hmB : MeasurableSet[TauCeti.Probability.blockSigma witnessCoord {n + 1}] (B f) := by
      let _ : MeasurableSpace WitnessOmega := TauCeti.Probability.blockSigma witnessCoord {n + 1}
      have hω1 : Measurable (fun ω ↦ (witnessCoord (n + 1) ω).1) := measurable_fst.comp hcoord
      have heqB : B f = (fun ω ↦ (witnessCoord (n + 1) ω).1) ⁻¹'
          {u : ℝ | (if u ≤ witnessP (replayState n f).2.1 (replayState n f).1 0
            then (0 : Fin 2) else 1) = j} := rfl
      rw [heqB]
      rcases fin2_eq j with rfl | rfl
      · have hset0 : {u : ℝ | (if u ≤ witnessP (replayState n f).2.1 (replayState n f).1 0
            then (0 : Fin 2) else 1) = 0} =
            Set.Iic (witnessP (replayState n f).2.1 (replayState n f).1 0) := by
          ext u; simp
        rw [hset0]; exact hω1 measurableSet_Iic
      · have hset1 : {u : ℝ | (if u ≤ witnessP (replayState n f).2.1 (replayState n f).1 0
            then (0 : Fin 2) else 1) = 1} =
            Set.Ioi (witnessP (replayState n f).2.1 (replayState n f).1 0) := by
          ext u; simp
        rw [hset1]; exact hω1 measurableSet_Ioi
    exact stronglyMeasurable_const.indicator hmB
  have hle_B : TauCeti.Probability.blockSigma witnessCoord {n + 1} ≤
      (inferInstance : MeasurableSpace WitnessOmega) :=
    TauCeti.Probability.blockSigma_le {n + 1} fun k _ ↦ measurable_pi_apply k
  have hindep_coord : iIndepFun witnessCoord witnessμ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ stepMeasure) (X := fun _ ↦ id) fun _ ↦ measurable_id
  have hindep_B : Indep (TauCeti.Probability.blockSigma witnessCoord {n + 1})
      (witnessFiltration n) witnessμ :=
    TauCeti.Probability.indep_blockSigma_of_disjoint hindep_coord
      (fun k ↦ measurable_pi_apply k) (Set.disjoint_singleton_left.mpr (by simp))
  have hB_int_val : ∀ f, ∫ ω, (B f).indicator (1 : WitnessOmega → ℝ) ω ∂witnessμ =
      witnessP (replayState n f).2.1 (replayState n f).1 j := fun f ↦ by
    let p := (replayState n f).2.1
    let y := (replayState n f).1
    let S_j : Set (ℝ × Bool) := {s | (if s.1 ≤ witnessP p y 0 then (0 : Fin 2) else 1) = j}
    have hmS : MeasurableSet S_j := by
      rcases fin2_eq j with rfl | rfl
      · have hS0 : S_j = Set.Iic (witnessP p y 0) ×ˢ (Set.univ : Set Bool) := by
          ext ⟨u, b⟩; simp [S_j]
        rw [hS0]; exact measurableSet_Iic.prod MeasurableSet.univ
      · have hS1 : S_j = Set.Ioi (witnessP p y 0) ×ˢ (Set.univ : Set Bool) := by
          ext ⟨u, b⟩; simp [S_j]
        rw [hS1]; exact measurableSet_Ioi.prod MeasurableSet.univ
    have hmB : MeasurableSet (B f) := by
      change MeasurableSet ((fun ω : WitnessOmega ↦ ω (n + 1)) ⁻¹' S_j)
      exact (measurable_pi_apply (n + 1)) hmS
    rw [show (1 : WitnessOmega → ℝ) = fun _ ↦ 1 from rfl,
      integral_indicator_const _ hmB, smul_eq_mul, mul_one]
    have hmap : witnessμ (B f) = stepMeasure S_j := by
      have heq_pre : B f = (fun ω : WitnessOmega ↦ ω (n + 1)) ⁻¹' S_j := rfl
      rw [heq_pre, ← Measure.map_apply (measurable_pi_apply (n + 1)) hmS,
        witnessμ, Measure.infinitePi_map_eval]
    rw [Measure.real_def, hmap]
    have hp_mem := pTrans_mem_Icc p
    have hq_mem : witnessP p y 0 ∈ Set.Icc (0 : ℝ) 1 := by
      rcases fin2_eq y with hy | hy
      · simp only [witnessP, hy, Matrix.of_apply, Matrix.cons_val_zero, Set.mem_Icc]
        exact ⟨by linarith [hp_mem.1], by linarith [hp_mem.2]⟩
      · simp [witnessP, hy]; norm_num
    have hIic : unitIntervalProb (Set.Iic (witnessP p y 0)) =
        ENNReal.ofReal (witnessP p y 0) := by
      rw [unitIntervalProb, Measure.restrict_apply measurableSet_Iic]
      have hinter : Set.Iic (witnessP p y 0) ∩ Set.Icc (0 : ℝ) 1 =
          Set.Icc 0 (witnessP p y 0) := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, h1.trans hq_mem.2⟩⟩
      rw [hinter, Real.volume_Icc, sub_zero]
    have hIoi : unitIntervalProb (Set.Ioi (witnessP p y 0)) =
        ENNReal.ofReal (1 - witnessP p y 0) := by
      rw [unitIntervalProb, Measure.restrict_apply measurableSet_Ioi]
      have hinter : Set.Ioi (witnessP p y 0) ∩ Set.Icc (0 : ℝ) 1 =
          Set.Ioc (witnessP p y 0) 1 := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hq_mem.1.trans h1.le, h2⟩⟩
      rw [hinter, Real.volume_Ioc]
    rcases fin2_eq j with rfl | rfl
    · have hS0 : S_j = Set.Iic (witnessP p y 0) ×ˢ (Set.univ : Set Bool) := by
        ext ⟨u, b⟩; simp [S_j]
      rw [hS0, stepMeasure, Measure.prod_prod, measure_univ, mul_one, hIic,
        ENNReal.toReal_ofReal hq_mem.1]
    · have hS1 : S_j = Set.Ioi (witnessP p y 0) ×ˢ (Set.univ : Set Bool) := by
        ext ⟨u, b⟩; simp [S_j]
      rw [hS1, stepMeasure, Measure.prod_prod, measure_univ, mul_one, hIoi,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hq_mem.2)]
      change 1 - witnessP p y 0 = witnessP p y 1
      rcases fin2_eq y with hy | hy <;> simp [witnessP, hy]; norm_num
  have hint_B : ∀ f, Integrable ((B f).indicator (1 : WitnessOmega → ℝ)) witnessμ := fun f ↦
    Integrable.of_bound ((hB_sm f).mono hle_B).aestronglyMeasurable 1
      (ae_of_all witnessμ fun ω ↦ by
        by_cases hω : ω ∈ B f <;> simp [hω])
  have hint_prod : ∀ f, Integrable (fun ω ↦ (A f).indicator (1 : WitnessOmega → ℝ) ω *
      (B f).indicator (1 : WitnessOmega → ℝ) ω) witnessμ := fun f ↦
    (hint_B f).bdd_mul (c := (1 : ℝ))
      (((hA_sm f).mono (witnessFiltration.le' n)).aestronglyMeasurable)
      (ae_of_all witnessμ fun ω ↦ by by_cases hω : ω ∈ A f <;> simp [hω])
  have hsum_ce := condExp_finsetSum (μ := witnessμ) (s := Finset.univ)
    (fun f _ ↦ hint_prod f) (witnessFiltration n)
  have hterm_ce : ∀ f,
      witnessμ[fun ω ↦ (A f).indicator (1 : WitnessOmega → ℝ) ω *
          (B f).indicator (1 : WitnessOmega → ℝ) ω | witnessFiltration n] =ᵐ[witnessμ]
        fun ω ↦ (A f).indicator (1 : WitnessOmega → ℝ) ω *
          witnessP (replayState n f).2.1 (replayState n f).1 j := fun f ↦ by
    have hpull := condExp_mul_of_stronglyMeasurable_left (hA_sm f) (hint_prod f) (hint_B f)
    have hindep := condExp_indep_eq hle_B (witnessFiltration.le' n) (hB_sm f) hindep_B
    filter_upwards [hpull, hindep] with ω hp hi
    change witnessμ[(A f).indicator (1 : WitnessOmega → ℝ) *
        (B f).indicator (1 : WitnessOmega → ℝ) | witnessFiltration n] ω = _
    rw [hp, Pi.mul_apply, hi, hB_int_val f]
  have hall_ce : ∀ᵐ ω ∂witnessμ, ∀ f : Fin n → Bool × Bool,
      witnessμ[fun ω' ↦ (A f).indicator (1 : WitnessOmega → ℝ) ω' *
          (B f).indicator (1 : WitnessOmega → ℝ) ω' | witnessFiltration n] ω =
        (A f).indicator (1 : WitnessOmega → ℝ) ω *
          witnessP (replayState n f).2.1 (replayState n f).1 j :=
    ae_all_iff.mpr hterm_ce
  rw [h_decomp]
  filter_upwards [hsum_ce, hall_ce] with ω hsum hall
  change witnessμ[∑ f : Fin n → Bool × Bool,
      fun ω' ↦ (A f).indicator (1 : WitnessOmega → ℝ) ω' *
        (B f).indicator (1 : WitnessOmega → ℝ) ω' | witnessFiltration n] ω = _
  rw [hsum, Finset.sum_apply]
  have hsum_eq : (∑ f : Fin n → Bool × Bool,
      witnessμ[fun ω' ↦ (A f).indicator (1 : WitnessOmega → ℝ) ω' *
          (B f).indicator (1 : WitnessOmega → ℝ) ω' | witnessFiltration n] ω) =
      ∑ f : Fin n → Bool × Bool,
        (A f).indicator (1 : WitnessOmega → ℝ) ω *
          witnessP (replayState n f).2.1 (replayState n f).1 j :=
    Finset.sum_congr rfl fun f _ ↦ hall f
  rw [hsum_eq, Finset.sum_eq_single (histBool n ω)]
  · have hA1 : (A (histBool n ω)).indicator (1 : WitnessOmega → ℝ) ω = 1 := by simp [A]
    rw [hA1, one_mul, replayState_histBool, (witnessStateRec_eq_iters n ω).1]
    rfl
  · intro f _ hf
    have hA0 : (A f).indicator (1 : WitnessOmega → ℝ) ω = 0 :=
      Set.indicator_of_notMem (fun (hmem : ω ∈ A f) ↦ hf hmem.symm) _
    rw [hA0, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

private lemma witnessM_mds (x : WeightedSupFun (Fin 2) witnessWeight) :
    IsMartingaleDifference (fun n ω ↦ witnessM (n + 1) ω x) witnessFiltration witnessμ := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hcoord : Measurable[witnessFiltration (n + 1)] (witnessCoord (n + 1)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_Iic.mpr le_rfl)
    have hset : MeasurableSet[witnessFiltration (n + 1)]
        {ω : WitnessOmega | (ω (n + 1)).2 = true} :=
      (measurable_snd.comp hcoord) (measurableSet_singleton true)
    rw [witnessM_eq_ite n (fun _ ↦ x)]
    exact StronglyMeasurable.ite hset stronglyMeasurable_const stronglyMeasurable_const
  · have hcoord : Measurable (witnessCoord (n + 1)) := measurable_pi_apply (n + 1)
    have hset : MeasurableSet {ω : WitnessOmega | (ω (n + 1)).2 = true} :=
      (measurable_snd.comp hcoord) (measurableSet_singleton true)
    have hsm : StronglyMeasurable (fun ω ↦ witnessM (n + 1) ω x) := by
      rw [witnessM_eq_ite n (fun _ ↦ x)]
      exact StronglyMeasurable.ite hset stronglyMeasurable_const stronglyMeasurable_const
    refine Integrable.of_bound hsm.aestronglyMeasurable ((1 / 8 : ℝ) * ‖x‖)
      (ae_of_all witnessμ fun ω ↦ ?_)
    dsimp only [witnessM]
    rw [norm_smul, Real.norm_eq_abs]
    cases (ω (n + 1)).2 <;> norm_num
  · have hcoord : Measurable[TauCeti.Probability.blockSigma witnessCoord {n + 1}]
        (witnessCoord (n + 1)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton (n + 1))
    have hset_blk : MeasurableSet[TauCeti.Probability.blockSigma witnessCoord {n + 1}]
        {ω : WitnessOmega | (ω (n + 1)).2 = true} :=
      (measurable_snd.comp hcoord) (measurableSet_singleton true)
    have hsm_blk : StronglyMeasurable[TauCeti.Probability.blockSigma witnessCoord {n + 1}]
        (fun ω ↦ witnessM (n + 1) ω x) := by
      rw [witnessM_eq_ite n (fun _ ↦ x)]
      exact StronglyMeasurable.ite hset_blk stronglyMeasurable_const stronglyMeasurable_const
    have hle_blk : TauCeti.Probability.blockSigma witnessCoord {n + 1} ≤
        (inferInstance : MeasurableSpace WitnessOmega) :=
      TauCeti.Probability.blockSigma_le {n + 1} fun k _ ↦ measurable_pi_apply k
    have hindep_coord : iIndepFun witnessCoord witnessμ :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ stepMeasure) (X := fun _ ↦ id) fun _ ↦ measurable_id
    have hindep : Indep (TauCeti.Probability.blockSigma witnessCoord {n + 1})
        (witnessFiltration n) witnessμ :=
      TauCeti.Probability.indep_blockSigma_of_disjoint hindep_coord
        (fun k ↦ measurable_pi_apply k) (Set.disjoint_singleton_left.mpr (by simp))
    have hce := condExp_indep_eq hle_blk (witnessFiltration.le' n) hsm_blk hindep
    have hint0 : ∫ ω, witnessM (n + 1) ω x ∂witnessμ = 0 := by
      let sgn : WitnessOmega → ℝ := fun ω ↦ if (ω (n + 1)).2 then 1 / 8 else -(1 / 8)
      have heq_smul : (fun ω ↦ witnessM (n + 1) ω x) = fun ω ↦ sgn ω • x := rfl
      rw [heq_smul, integral_smul_const]
      suffices hs0 : ∫ ω, sgn ω ∂witnessμ = 0 by rw [hs0, zero_smul]
      let T₁ : Set WitnessOmega := {ω | (ω (n + 1)).2 = true}
      let T₂ : Set WitnessOmega := {ω | (ω (n + 1)).2 = false}
      have hT₁ : MeasurableSet T₁ :=
        (measurable_snd.comp (measurable_pi_apply (n + 1))) (measurableSet_singleton true)
      have hT₂ : MeasurableSet T₂ :=
        (measurable_snd.comp (measurable_pi_apply (n + 1))) (measurableSet_singleton false)
      have hsgn : sgn = fun ω ↦ T₁.indicator (fun _ ↦ (1 / 8 : ℝ)) ω -
          T₂.indicator (fun _ ↦ (1 / 8 : ℝ)) ω := by
        funext ω
        rcases h : (ω (n + 1)).2 with _ | _ <;> simp [sgn, T₁, T₂, h]
      rw [hsgn, integral_sub ((integrable_const _).indicator hT₁)
          ((integrable_const _).indicator hT₂),
        integral_indicator_const _ hT₁, integral_indicator_const _ hT₂, smul_eq_mul, smul_eq_mul]
      have hmeas_eq : witnessμ T₁ = witnessμ T₂ := by
        have hm₁ : MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool)) :=
          MeasurableSet.univ.prod (measurableSet_singleton true)
        have hm₂ : MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({false} : Set Bool)) :=
          MeasurableSet.univ.prod (measurableSet_singleton false)
        have hp₁ : T₁ = (fun ω : WitnessOmega ↦ ω (n + 1)) ⁻¹'
            ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool)) := by
          ext ω; simp [T₁]
        have hp₂ : T₂ = (fun ω : WitnessOmega ↦ ω (n + 1)) ⁻¹'
            ((Set.univ : Set ℝ) ×ˢ ({false} : Set Bool)) := by
          ext ω; simp [T₂]
        rw [hp₁, hp₂, ← Measure.map_apply (measurable_pi_apply (n + 1)) hm₁,
          ← Measure.map_apply (measurable_pi_apply (n + 1)) hm₂,
          witnessμ, Measure.infinitePi_map_eval, stepMeasure, Measure.prod_prod, Measure.prod_prod]
        simp [fairCoinProb]
      simp [Measure.real_def, hmeas_eq]
    filter_upwards [hce] with ω hω
    rw [hω, hint0]
    rfl

private lemma witnessΓ_mem (u : ℝ) : witnessΓ u ∈ Set.Icc (-2 : ℝ) 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma witnessΓ_fix {u : ℝ} (hu : u ∈ Set.Icc (-2 : ℝ) 2) : witnessΓ u = u := by
  rw [witnessΓ, min_eq_right hu.2, max_eq_right hu.1]

private lemma witnessΓ_lip (u v : ℝ) : |witnessΓ u - witnessΓ v| ≤ |u - v| := by
  have hmin : |min 2 u - min 2 v| ≤ |u - v| := by
    cases le_total 2 u <;> cases le_total 2 v <;>
      simp only [min_eq_left, min_eq_right, *] <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  dsimp only [witnessΓ]
  cases le_total (-2) (min 2 u) <;> cases le_total (-2) (min 2 v) <;>
    simp only [max_eq_left, max_eq_right, *] <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (min 2 u - min 2 v), neg_le_abs (min 2 u - min 2 v)]

/-- Concrete genuinely stochastic, non-degenerate two-dimensional `CoupledMarkovSA` system over
the weighted supremum space `WeightedSupFun (Fin 2) ![1, 2]` and infinite-horizon product space
`WitnessOmega = ℕ → (ℝ × Bool)`. -/
noncomputable def witnessCoupledSA :
    CoupledMarkovSA WitnessOmega (Fin 2) (Fin 2) witnessWeight where
  μ := witnessμ
  ℱ := witnessFiltration
  P := witnessP
  F := witnessF
  M := witnessM
  f := witness_f
  Γ := witnessΓ
  a := witnessA
  a' := witnessA'
  Y := witnessY
  x₀ := fun _ ↦ mkW 1 0
  lam₀ := fun _ ↦ 0
  xStar := witnessXStar
  β := 1 / 2
  L₁ := 1 / 2
  K₀ := 1 / 4
  α := 5 / 8
  L₃ := 1
  L_lam := 1
  K := 4
  g := 2
  L₄ := 2
  L₅ := 1
  L₆ := 2
  d₁ := 1 / 2
  d₂ := 1
  d₃ := 1
  nStar := 1
  nDagger := 0
  n₁ := 2
  n₂ := 1
  hP_uni := witnessP_isUnichain
  hL₁ := by norm_num
  hP_lip := fun w u i ↦ by
    rcases fin2_eq i with rfl | rfl
    · rw [Fin.sum_univ_two]
      change |witnessP w 0 0 - witnessP u 0 0| + |witnessP w 0 1 - witnessP u 0 1| ≤
        (1 / 2 : ℝ) * ‖w - u‖
      simp only [witnessP, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (1 - pTrans w) - (1 - pTrans u) = -(pTrans w - pTrans u) by ring, abs_neg]
      linarith [abs_pTrans_sub_le w u]
    · rw [Fin.sum_univ_two]
      change |witnessP w 1 0 - witnessP u 1 0| + |witnessP w 1 1 - witnessP u 1 1| ≤
        (1 / 2 : ℝ) * ‖w - u‖
      simp [witnessP, norm_nonneg]
  hY_meas := fun n ↦ measurable_fst.comp (measurable_witnessStateRec n)
  hx₀_meas := measurable_const
  hlam₀_meas := measurable_const
  hM_meas := fun n x ↦ by
    cases n with
    | zero => exact measurable_const
    | succ k =>
      have hcoord : Measurable[witnessFiltration (k + 1)] (witnessCoord (k + 1)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_Iic.mpr le_rfl)
      have hset : MeasurableSet[witnessFiltration (k + 1)]
          {ω : WitnessOmega | (ω (k + 1)).2 = true} :=
        (measurable_snd.comp hcoord) (measurableSet_singleton true)
      rw [witnessM_eq_ite k (fun _ ↦ x)]
      exact Measurable.ite hset measurable_const measurable_const
  hM_cont := fun n ω ↦ by
    cases n with
    | zero => exact continuous_const
    | succ k => exact continuous_const_smul _
  hY_markov := witnessY_markov
  hM_mds := witnessM_mds
  hK₀ := by norm_num
  hM_bd := fun n x ℓ ↦ ae_of_all witnessμ fun ω ↦ by
    cases n with
    | zero =>
      dsimp only [witnessM]
      rw [WeightedSupFun.coe_zero, abs_zero]
      positivity
    | succ k =>
      have hwt : witnessWeight ℓ ≤ 2 := by fin_cases ℓ <;> norm_num [witnessWeight]
      have hnorm := WeightedSupFun.abs_apply_le_norm_mul x ℓ
      have hx_le : |x ℓ| ≤ 2 * ‖x‖ := hnorm.trans (by nlinarith [norm_nonneg x])
      have hsgn : |if (ω (k + 1)).2 then (1 / 8 : ℝ) else -(1 / 8 : ℝ)| = 1 / 8 := by
        cases (ω (k + 1)).2 <;> norm_num
      dsimp only [witnessM]
      rw [WeightedSupFun.coe_smul, abs_mul, hsgn]
      linarith [norm_nonneg x]
  hα_nn := by norm_num
  hα_lt := by norm_num
  hF_contr := fun x z w lam ↦ by
    refine (WeightedSupFun.norm_le_iff (mul_nonneg (by norm_num) (norm_nonneg _))).mpr fun ℓ ↦ ?_
    let π := (witnessP_isUnichain w).stationary
    have hπ0 : 0 ≤ π 0 := (witnessP_isUnichain w).isProbDist_stationary.nonneg 0
    have hπ1 : 0 ≤ π 1 := (witnessP_isUnichain w).isProbDist_stationary.nonneg 1
    have hπ_sum : π 0 + π 1 = 1 := by
      simpa [Fin.sum_univ_two] using (witnessP_isUnichain w).isProbDist_stationary.sum_eq_one
    rw [Fin.sum_univ_two, WeightedSupFun.coe_add, WeightedSupFun.coe_smul,
      WeightedSupFun.coe_smul, WeightedSupFun.coe_sub, WeightedSupFun.coe_sub]
    rcases fin2_eq ℓ with rfl | rfl
    · have hc : π 0 * (1 / 4 : ℝ) + π 1 * (1 / 2) ≤ 1 / 2 := by nlinarith
      have hcn : 0 ≤ π 0 * (1 / 4 : ℝ) + π 1 * (1 / 2) := by positivity
      have heq : π 0 * (witnessF x 0 lam 0 - witnessF z 0 lam 0) +
          π 1 * (witnessF x 1 lam 0 - witnessF z 1 lam 0) =
          (π 0 * (1 / 4 : ℝ) + π 1 * (1 / 2)) * (x 0 - z 0) := by
        simp [witnessF, mkW]; ring
      rw [heq, abs_mul, abs_of_nonneg hcn, witnessWeight_apply]
      have hx0 : |x 0 - z 0| ≤ ‖x - z‖ := by
        simpa [WeightedSupFun.coe_sub] using abs_apply_zero_le_norm (x - z)
      have h1 : (π 0 * (1 / 4 : ℝ) + π 1 * (1 / 2)) * |x 0 - z 0| ≤ (1 / 2) * ‖x - z‖ :=
        mul_le_mul hc hx0 (abs_nonneg _) (by norm_num)
      change _ ≤ (5 / 8 : ℝ) * ‖x - z‖ * 1
      linarith [norm_nonneg (x - z)]
    · have hc : π 0 * (1 / 2 : ℝ) + π 1 * (1 / 4) ≤ 1 / 2 := by nlinarith
      have hcn : 0 ≤ π 0 * (1 / 2 : ℝ) + π 1 * (1 / 4) := by positivity
      have heq : π 0 * (witnessF x 0 lam 1 - witnessF z 0 lam 1) +
          π 1 * (witnessF x 1 lam 1 - witnessF z 1 lam 1) =
          (π 0 * (1 / 2 : ℝ) + π 1 * (1 / 4)) * (x 1 - z 1) := by
        simp [witnessF, mkW]; ring
      rw [heq, abs_mul, abs_of_nonneg hcn, witnessWeight_apply]
      have hx1 : |x 1 - z 1| ≤ 2 * ‖x - z‖ := by
        simpa [WeightedSupFun.coe_sub] using abs_apply_one_le_two_mul_norm (x - z)
      have h1 : (π 0 * (1 / 2 : ℝ) + π 1 * (1 / 4)) * |x 1 - z 1| ≤ ‖x - z‖ := by
        nlinarith [mul_le_mul hc hx1 (abs_nonneg _) (by norm_num)]
      change _ ≤ (5 / 8 : ℝ) * ‖x - z‖ * 2
      linarith [norm_nonneg (x - z)]
  hF_fp := fun w lam ↦ by
    have hfix : ∀ i : Fin 2, witnessF (witnessXStar lam) i lam = witnessXStar lam := fun i ↦ by
      ext ℓ
      fin_cases i <;> fin_cases ℓ <;> simp [witnessF, witnessXStar, mkW]
    simp_rw [hfix, ← Finset.sum_smul, (witnessP_isUnichain w).isProbDist_stationary.sum_eq_one,
      one_smul]
  hL₃ := by norm_num
  hF_lip_x := fun x z i lam ℓ ↦ by
    have hx0 : |x 0 - z 0| ≤ ‖x - z‖ := by
      simpa [WeightedSupFun.coe_sub] using abs_apply_zero_le_norm (x - z)
    have hx1 : |x 1 - z 1| ≤ 2 * ‖x - z‖ := by
      simpa [WeightedSupFun.coe_sub] using abs_apply_one_le_two_mul_norm (x - z)
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq ℓ with rfl | rfl
    · rw [show witnessF x 0 lam 0 - witnessF z 0 lam 0 = (1 / 4 : ℝ) * (x 0 - z 0) by
        simp [witnessF, mkW]; ring, abs_mul, abs_of_pos (by norm_num)]
      linarith [norm_nonneg (x - z)]
    · rw [show witnessF x 0 lam 1 - witnessF z 0 lam 1 = (1 / 2 : ℝ) * (x 1 - z 1) by
        simp [witnessF, mkW]; ring, abs_mul, abs_of_pos (by norm_num)]
      linarith
    · rw [show witnessF x 1 lam 0 - witnessF z 1 lam 0 = (1 / 2 : ℝ) * (x 0 - z 0) by
        simp [witnessF, mkW]; ring, abs_mul, abs_of_pos (by norm_num)]
      linarith [norm_nonneg (x - z)]
    · rw [show witnessF x 1 lam 1 - witnessF z 1 lam 1 = (1 / 4 : ℝ) * (x 1 - z 1) by
        simp [witnessF, mkW]; ring, abs_mul, abs_of_pos (by norm_num)]
      linarith [norm_nonneg (x - z)]
  hL_lam := by norm_num
  hF_lip_lam := fun x i lam₁ lam₂ ↦ by
    refine (WeightedSupFun.norm_le_iff (mul_nonneg zero_le_one (abs_nonneg _))).mpr fun ℓ ↦ ?_
    rw [WeightedSupFun.coe_sub, one_mul]
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq ℓ with rfl | rfl
    · rw [show witnessF x 0 lam₁ 0 - witnessF x 0 lam₂ 0 = -(3 / 4 : ℝ) * (lam₁ - lam₂) by
        simp [witnessF, mkW]; ring, abs_mul, abs_neg, abs_of_pos (by norm_num), witnessWeight_apply]
      change _ ≤ |lam₁ - lam₂| * 1
      linarith [abs_nonneg (lam₁ - lam₂)]
    · rw [show witnessF x 0 lam₁ 1 - witnessF x 0 lam₂ 1 = -(1 / 2 : ℝ) * (lam₁ - lam₂) by
        simp [witnessF, mkW]; ring, abs_mul, abs_neg, abs_of_pos (by norm_num), witnessWeight_apply]
      change _ ≤ |lam₁ - lam₂| * 2
      linarith [abs_nonneg (lam₁ - lam₂)]
    · rw [show witnessF x 1 lam₁ 0 - witnessF x 1 lam₂ 0 = -(1 / 2 : ℝ) * (lam₁ - lam₂) by
        simp [witnessF, mkW]; ring, abs_mul, abs_neg, abs_of_pos (by norm_num), witnessWeight_apply]
      change _ ≤ |lam₁ - lam₂| * 1
      linarith [abs_nonneg (lam₁ - lam₂)]
    · rw [show witnessF x 1 lam₁ 1 - witnessF x 1 lam₂ 1 = -(3 / 4 : ℝ) * (lam₁ - lam₂) by
        simp [witnessF, mkW]; ring, abs_mul, abs_neg, abs_of_pos (by norm_num), witnessWeight_apply]
      change _ ≤ |lam₁ - lam₂| * 2
      linarith [abs_nonneg (lam₁ - lam₂)]
  hK := by norm_num
  hg := by norm_num
  hΓ_mem := witnessΓ_mem
  hΓ_fix := fun _ hu ↦ witnessΓ_fix hu
  hΓ_lip := witnessΓ_lip
  hF_tilde := fun n x lam hlam ↦ ae_of_all witnessμ fun ω ↦ by
    have hlam_abs : |lam| ≤ 2 := abs_le.mpr hlam
    have hF_bd : ‖witnessF x (witnessY n ω) lam‖ ≤ 3 / 2 + (1 / 2) * ‖x‖ := by
      refine (WeightedSupFun.norm_le_iff (by positivity)).mpr fun ℓ ↦ ?_
      have hx0 : |x 0| ≤ ‖x‖ := abs_apply_zero_le_norm x
      have hx1 : |x 1| ≤ 2 * ‖x‖ := abs_apply_one_le_two_mul_norm x
      rcases fin2_eq (witnessY n ω) with hy | hy <;> rw [hy] <;>
        rcases fin2_eq ℓ with rfl | rfl <;>
        simp only [witnessF, mkW_zero, mkW_one, witnessWeight_apply]
      · have htri : |(1 / 4 : ℝ) * (x 0 + lam) - lam| ≤ (1 / 4) * |x 0| + (3 / 4) * |lam| := by
          rw [show (1 / 4 : ℝ) * (x 0 + lam) - lam = (1 / 4) * x 0 + -(3 / 4) * lam by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_neg]
          norm_num
        change _ ≤ (3 / 2 + (1 / 2) * ‖x‖) * 1
        linarith [norm_nonneg x]
      · have htri : |(1 / 2 : ℝ) * (x 1 + lam) - lam| ≤ (1 / 2) * |x 1| + (1 / 2) * |lam| := by
          rw [show (1 / 2 : ℝ) * (x 1 + lam) - lam = (1 / 2) * x 1 + -(1 / 2) * lam by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_neg]
          norm_num
        change _ ≤ (3 / 2 + (1 / 2) * ‖x‖) * 2
        linarith [norm_nonneg x]
      · have htri : |(1 / 2 : ℝ) * (x 0 + lam) - lam| ≤ (1 / 2) * |x 0| + (1 / 2) * |lam| := by
          rw [show (1 / 2 : ℝ) * (x 0 + lam) - lam = (1 / 2) * x 0 + -(1 / 2) * lam by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_neg]
          norm_num
        change _ ≤ (3 / 2 + (1 / 2) * ‖x‖) * 1
        linarith [norm_nonneg x]
      · have htri : |(1 / 4 : ℝ) * (x 1 + lam) - lam| ≤ (1 / 4) * |x 1| + (3 / 4) * |lam| := by
          rw [show (1 / 4 : ℝ) * (x 1 + lam) - lam = (1 / 4) * x 1 + -(3 / 4) * lam by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_neg]
          norm_num
        change _ ≤ (3 / 2 + (1 / 2) * ‖x‖) * 2
        linarith [norm_nonneg x]
    have hM_bd : ‖witnessM (n + 1) ω x‖ ≤ (1 / 8) * ‖x‖ := by
      dsimp only [witnessM]
      rw [norm_smul, Real.norm_eq_abs]
      cases (ω (n + 1)).2 <;> norm_num
    calc ‖witnessF x (witnessY n ω) lam + witnessM (n + 1) ω x‖
        ≤ ‖witnessF x (witnessY n ω) lam‖ + ‖witnessM (n + 1) ω x‖ := norm_add_le _ _
      _ ≤ (3 / 2 + (1 / 2) * ‖x‖) + (1 / 8) * ‖x‖ := add_le_add hF_bd hM_bd
      _ ≤ 4 + (5 / 8) * ‖x‖ := by linarith
  hL₄ := by norm_num
  hf_lip := fun x y ↦ by
    have hx : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [WeightedSupFun.coe_sub] using abs_apply_zero_le_norm (x - y)
    dsimp only [witness_f]
    cases le_total (x 0 + 1 / 2) (2 * (x 0 + 1 / 2)) <;>
      cases le_total (y 0 + 1 / 2) (2 * (y 0 + 1 / 2)) <;>
      simp only [min_eq_left, min_eq_right, *] <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (x 0 - y 0), neg_le_abs (x 0 - y 0)]
  hβ_mem := ⟨by norm_num, by norm_num⟩
  hf_root := by simp [witness_f, witnessXStar, mkW]
  hL₅ := by norm_num
  hL₅₆ := by norm_num
  hf_slope_ge := fun lam hlam ↦ by
    have hle : 2 * (-lam + 1 / 2) ≤ -lam + 1 / 2 := by linarith
    simp only [witness_f, witnessXStar, mkW_zero, min_eq_right hle]
    constructor <;> linarith
  hf_slope_le := fun lam hlam ↦ by
    have hle : -lam + 1 / 2 ≤ 2 * (-lam + 1 / 2) := by linarith
    simp only [witness_f, witnessXStar, mkW_zero, min_eq_left hle]
    constructor <;> linarith
  ha_nn := fun _ ↦ by dsimp only [witnessA]; positivity
  ha_tendsto := by
    have hrm := isRobbinsMonroStepSize_polyStepSize_one (c := 1) (γ := 2) one_pos (by norm_num)
    exact hrm.tendsto_zero.congr fun n ↦ by simp [witnessA, polyStepSize_apply]
  ha_not_summable := by
    have hrm := isRobbinsMonroStepSize_polyStepSize_one (c := 1) (γ := 2) one_pos (by norm_num)
    exact (hrm.not_summable · |> fun h ↦ h) |> fun _ ↦ by
      rw [show witnessA = polyStepSize 1 2 1 from funext fun n ↦ by simp [witnessA]]
      exact hrm.not_summable
  hnStar := le_rfl
  ha_antitone := fun n _ ↦ by
    dsimp only [witnessA]
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  ha_lt_one := fun n _ ↦ by
    dsimp only [witnessA]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  hd₁ := by norm_num
  ha_lower := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [witnessA]
    rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
    linarith
  hd₂_pos := by norm_num
  hd₂_le := le_rfl
  hd₃ := by norm_num
  ha_upper := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    dsimp only [witnessA]
    rw [Real.rpow_one, one_mul]
    exact one_div_le_one_div_of_le hn_pos (by linarith)
  ha'_nn := fun _ ↦ by dsimp only [witnessA']; positivity
  ha'_ratio := by
    have hrm := isRobbinsMonroStepSize_polyStepSize_one (c := 1) (γ := 2) one_pos (by norm_num)
    refine hrm.tendsto_zero.congr fun n ↦ ?_
    simp only [witnessA, witnessA', polyStepSize_apply, Real.rpow_one]
    have hn : ((n : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hn]

/-- Non-degeneracy witnesses for `witnessCoupledSA`: `P_w` depends nontrivially on `w`, `F`
depends nontrivially on the Markov state `i`, the slow drift exhibits strict slope gap
`L₅ < L₆`, and the martingale difference noise `M_1` is nonzero with positive probability. -/
theorem witnessCoupledSA_nontrivial :
    witnessCoupledSA.P 0 ≠ witnessCoupledSA.P (saOneVec (Fin 2) witnessWeight) ∧
      witnessCoupledSA.F (saOneVec (Fin 2) witnessWeight) 0 0 ≠
        witnessCoupledSA.F (saOneVec (Fin 2) witnessWeight) 1 0 ∧
      witnessCoupledSA.L₅ < witnessCoupledSA.L₆ ∧
      0 < witnessCoupledSA.μ.real
        {ω | witnessCoupledSA.M 1 ω (saOneVec (Fin 2) witnessWeight) ≠ 0} := by
  refine ⟨?_, ?_, by norm_num [witnessCoupledSA], ?_⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    change witnessP 0 0 0 = witnessP (saOneVec (Fin 2) witnessWeight) 0 0 at h00
    simp [witnessP, pTrans] at h00
  · intro h
    have h0 := congrArg (fun W : WeightedSupFun (Fin 2) witnessWeight ↦ W 0) h
    change witnessF (saOneVec (Fin 2) witnessWeight) 0 0 0 =
      witnessF (saOneVec (Fin 2) witnessWeight) 1 0 0 at h0
    simp [witnessF, mkW] at h0
  · have huniv : {ω : WitnessOmega |
        witnessCoupledSA.M 1 ω (saOneVec (Fin 2) witnessWeight) ≠ 0} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h0
      have h0_coord := congrArg (fun W : WeightedSupFun (Fin 2) witnessWeight ↦ W 0) h0
      change witnessM 1 ω (saOneVec (Fin 2) witnessWeight) 0 = 0 at h0_coord
      dsimp only [witnessM] at h0_coord
      rw [WeightedSupFun.coe_smul, saOneVec_apply, mul_one] at h0_coord
      rcases h : (ω 1).2 with _ | _ <;> norm_num [h] at h0_coord
    rw [huniv]
    exact measureReal_univ_pos

/-- Joint end-to-end instantiation of **Lemma 1** (`ae_iSup_norm_fastIter_le`), **Theorem 2**
(`chandak_th`), **Lemma 2** (`norm_xStar_slowIter_succ_sub_le`), and **Theorem 1(a)–(b)**
(`shaan_th`, `shaan_th_of_const_init`) on `witnessCoupledSA`, together with an explicit regime
`δ > C` on every `n > n₀ ≥ N'` where `concTailBound D C n₀ n δ > 0`, ensuring strictly positive
probability in `(0, 1]` for both fast- and slow-timescale concentration events. -/
theorem witnessCoupledSA_instantiates_all_theorems :
    (∀ᵐ ω ∂witnessCoupledSA.μ,
      (⨆ n : {n : ℕ // witnessCoupledSA.threshold ≤ n},
        ‖witnessCoupledSA.fastIter n.1 ω‖) ≤
        ‖witnessCoupledSA.fastIter witnessCoupledSA.threshold ω‖ +
          witnessCoupledSA.K / (1 - witnessCoupledSA.α)) ∧
    (∀ (n : ℕ) (ω : WitnessOmega),
      ‖witnessCoupledSA.xStar (witnessCoupledSA.slowIter (n + 1) ω) -
          witnessCoupledSA.xStar (witnessCoupledSA.slowIter n ω)‖ ≤
        (witnessCoupledSA.L_lam / (1 - witnessCoupledSA.α)) *
          |witnessCoupledSA.slowIter (n + 1) ω - witnessCoupledSA.slowIter n ω|) ∧
    (∃ c₁ c₂ D : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < D ∧
      ∀ {n₀ n : ℕ}, witnessCoupledSA.threshold ≤ n₀ → n₀ ≤ n → ∀ {δ : ℝ}, 0 < δ →
        let C := Real.exp (witnessCoupledSA.kappa *
          (witnessCoupledSA.K₀ * (1 + witnessCoupledSA.normXThreshold +
            witnessCoupledSA.K / (1 - witnessCoupledSA.α)) + c₂))
        witnessCoupledSA.concTailBound D C n₀ n δ ≤
          witnessCoupledSA.μ.real {ω | ∀ m ∈ Finset.Icc n₀ n,
            ‖witnessCoupledSA.fastIter m ω - witnessCoupledSA.detIter n₀ m ω‖ ≤
              (δ + witnessCoupledSA.a n₀ * c₁) / (1 - witnessCoupledSA.α)}) ∧
    (∃ (c₁ c₂ c₃ c₄ c₅ D : ℝ) (N' : ℕ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧ 0 < D ∧
      witnessCoupledSA.threshold ≤ N' ∧
      let C := Real.exp (witnessCoupledSA.kappa *
        (witnessCoupledSA.K₀ * (1 + witnessCoupledSA.normXThreshold +
          witnessCoupledSA.K / (1 - witnessCoupledSA.α)) + c₂))
      (∀ {n₀ n : ℕ}, N' ≤ n₀ → n₀ < n → ∃ δ > C,
        0 < witnessCoupledSA.concTailBound D C n₀ n δ ∧
        witnessCoupledSA.concTailBound D C n₀ n δ <
          witnessCoupledSA.μ.real (witnessCoupledSA.fastTrackingEvent c₁ c₃ n₀ n δ) ∧
        witnessCoupledSA.μ.real (witnessCoupledSA.fastTrackingEvent c₁ c₃ n₀ n δ) ≤ 1 ∧
        witnessCoupledSA.concTailBound D C n₀ n δ <
          witnessCoupledSA.μ.real (witnessCoupledSA.slowTrackingEvent c₁ c₃ c₄ c₅ n₀ n δ) ∧
        witnessCoupledSA.μ.real (witnessCoupledSA.slowTrackingEvent c₁ c₃ c₄ c₅ n₀ n δ) ≤ 1)) := by
  have hx0_lp : MemLp witnessCoupledSA.x₀ ∞ witnessCoupledSA.μ := memLp_const (mkW 1 0)
  have hlam0_lp : MemLp witnessCoupledSA.lam₀ ∞ witnessCoupledSA.μ := memLp_const (0 : ℝ)
  have hxN_lp : MemLp (witnessCoupledSA.fastIter witnessCoupledSA.threshold) ∞ witnessCoupledSA.μ :=
    witnessCoupledSA.memLp_top_fastIter hx0_lp hlam0_lp witnessCoupledSA.threshold
  obtain ⟨c₁t, c₂t, Dt, hc₁t, hc₂t, hDt, hchandak⟩ := witnessCoupledSA.chandak_th hxN_lp
  obtain ⟨c₁, c₂, c₃, c₄, c₅, D, N', hc₁, hc₂, hc₃, hc₄, hc₅, hD, hN', ha, hb⟩ :=
    witnessCoupledSA.shaan_th_of_const_init ⟨mkW 1 0, 0, rfl, rfl⟩
  refine ⟨witnessCoupledSA.ae_iSup_norm_fastIter_le,
    fun n ω ↦ witnessCoupledSA.norm_xStar_slowIter_succ_sub_le n ω,
    ⟨c₁t, c₂t, Dt, hc₁t, hc₂t, hDt, fun {n₀ n} hn₀N hn₀n {δ} hδ ↦ (hchandak hn₀N hn₀n hδ).1⟩,
    ⟨c₁, c₂, c₃, c₄, c₅, D, N', hc₁, hc₂, hc₃, hc₄, hc₅, hD, hN', ?_⟩⟩
  intro C n₀ n hn₀N' hlt
  have hn₀N : witnessCoupledSA.threshold ≤ n₀ := hN'.trans hn₀N'
  have hn₀1 : 1 ≤ n₀ := witnessCoupledSA.one_le_threshold.trans hn₀N
  set δ : ℝ := max (C + 1) ((8 * ((n - n₀ : ℕ) : ℝ) + 1) / D)
  have hCδ : C < δ := by
    have h1 : C < C + 1 := lt_add_one C
    exact h1.trans_le (le_max_left _ _)
  have hδ_pos : 0 < δ := by
    have hpos : 0 < (8 * ((n - n₀ : ℕ) : ℝ) + 1) / D := by positivity
    exact hpos.trans_le (le_max_right _ _)
  have hDδ : 8 * ((n - n₀ : ℕ) : ℝ) + 1 ≤ D * δ := by
    have h1 : (8 * ((n - n₀ : ℕ) : ℝ) + 1) / D ≤ δ := le_max_right _ _
    exact (div_le_iff₀' hD).mp h1
  have hexp_bound : Real.exp (-D * δ) ≤ 1 / (8 * ((n - n₀ : ℕ) : ℝ) + 2) := by
    rw [show -D * δ = -(D * δ) by ring, Real.exp_neg, one_div]
    refine inv_anti₀ (by positivity) ?_
    linarith [Real.add_one_le_exp (D * δ)]
  have hterm_le : ∀ m ∈ Finset.Icc (n₀ + 1) n,
      Real.exp (-D * δ / witnessCoupledSA.polyScale n₀ m) ≤ Real.exp (-D * δ) := by
    intro m hm
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hps_le : witnessCoupledSA.polyScale n₀ m ≤ 1 := by
      rw [CoupledMarkovSA.polyScale_def, saPolyScale_def]
      change (if (1 / 2 : ℝ) ≤ 1 then
        1 / ((n₀ : ℝ) ^ ((1 : ℝ) - 1 / 2) * (m : ℝ) ^ (1 / 2 : ℝ))
        else 1 / (m : ℝ) ^ (1 : ℝ)) ≤ 1
      have hif : (if (1 / 2 : ℝ) ≤ 1 then
          1 / ((n₀ : ℝ) ^ ((1 : ℝ) - 1 / 2) * (m : ℝ) ^ (1 / 2 : ℝ))
          else 1 / (m : ℝ) ^ (1 : ℝ)) =
          1 / ((n₀ : ℝ) ^ ((1 : ℝ) - 1 / 2) * (m : ℝ) ^ (1 / 2 : ℝ)) := by
        split_ifs with hcond
        · rfl
        · exfalso; linarith
      rw [hif]
      have hn₀_r : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀1
      have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have hpow1 : (1 : ℝ) ≤ (n₀ : ℝ) ^ ((1 : ℝ) - 1 / 2) :=
        Real.one_le_rpow hn₀_r (by norm_num)
      have hpow2 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow hm_r (by norm_num)
      exact div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le hpow1 hpow2) (by positivity)
    have hps_pos : 0 < witnessCoupledSA.polyScale n₀ m := witnessCoupledSA.polyScale_pos hn₀1 hm1
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_iff₀ hps_pos]
    have hneg : -D * δ ≤ 0 := by linarith
    nlinarith
  have hcard : (Finset.Icc (n₀ + 1) n).card = n - n₀ := by
    rw [Nat.card_Icc]; omega
  have hsum_le :
      ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ / witnessCoupledSA.polyScale n₀ m) ≤
        ((n - n₀ : ℕ) : ℝ) / (8 * ((n - n₀ : ℕ) : ℝ) + 2) := by
    calc ∑ m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ / witnessCoupledSA.polyScale n₀ m)
        ≤ ∑ _m ∈ Finset.Icc (n₀ + 1) n, Real.exp (-D * δ) := Finset.sum_le_sum hterm_le
      _ = ((n - n₀ : ℕ) : ℝ) * Real.exp (-D * δ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ((n - n₀ : ℕ) : ℝ) * (1 / (8 * ((n - n₀ : ℕ) : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hexp_bound (Nat.cast_nonneg _)
      _ = ((n - n₀ : ℕ) : ℝ) / (8 * ((n - n₀ : ℕ) : ℝ) + 2) := by ring
  have htail_pos : 0 < witnessCoupledSA.concTailBound D C n₀ n δ := by
    rw [witnessCoupledSA.concTailBound_of_gt hCδ]
    have hcard_fin2 : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
    rw [hcard_fin2]
    have h4 : 4 * (((n - n₀ : ℕ) : ℝ) / (8 * ((n - n₀ : ℕ) : ℝ) + 2)) < 1 := by
      rw [mul_div_assoc', div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) (n - n₀)]
    linarith
  obtain ⟨_, hfast_lt⟩ := ha hn₀N hlt.le hδ_pos
  obtain ⟨_, hslow_lt⟩ := hb hn₀N' hlt.le hδ_pos
  refine ⟨δ, hCδ, htail_pos, ?_, measureReal_le_one, ?_, measureReal_le_one⟩
  · simpa only [← witnessCoupledSA.fastTrackingEvent_def] using hfast_lt hlt
  · simpa only [← witnessCoupledSA.slowTrackingEvent_def] using hslow_lt hlt

end CoupledSAWitness

end Papers.arxiv_2206_03328
