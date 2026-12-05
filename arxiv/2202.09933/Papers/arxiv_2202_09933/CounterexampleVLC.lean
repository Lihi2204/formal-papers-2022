module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Achilleas Anastasopoulos,
   S. Sandeep Pradhan, "Upper Bounds on the Feedback Error Exponent of Channels With States and
   Memory", arXiv:2202.09933 (v1), https://arxiv.org/abs/2202.09933. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2202_09933.CounterexampleChannel
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexample Witness Domain and Bhattacharyya Codebooks (`arXiv:2202.09933v1`)

Proves non-vacuity of the valid stopping-time domain for `delayChannel`
(`delayChannel_valid_domain_nonempty`), constructs the auxiliary binary symmetric channel
`delayBSC` and fixed-length embedding `codebookVLC`, relates `VLC.errorProb` to
`avgBlockError delayBSC`, and proves the Bhattacharyya random-coding union bound
(`exists_good_delay_vlc`).

All results use only standard Lean axioms.

## Formalization notes

See `Papers/arxiv_2202_09933/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for the refuted claims of `arXiv:2202.09933v1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2202_09933

/-! ### Non-vacuity witness for the 1-step input-delay channel -/

section DomainNonempty

/-- Witness input strategy on `Bool`: uniform `X_0`, copy `X_1 = X_0`, then `false` for
`t ≥ 2`. -/
def delayWitnessInput : InputStrategy Bool Bool
  | 0, _, _ => PMF.uniformFintype Bool
  | 1, xPrev, _ => PMF.pure (xPrev ⟨0, Nat.zero_lt_one⟩)
  | _ + 2, _, _ => PMF.pure false

/-- At `t = 0`, `delayWitnessInput` is uniform on `Bool`. -/
@[simp]
lemma delayWitnessInput_zero (xPrev yPrev : Fin 0 → Bool) :
    delayWitnessInput 0 xPrev yPrev = PMF.uniformFintype Bool := by rfl

/-- At `t = 1`, `delayWitnessInput` repeats `xPrev 0`. -/
@[simp]
lemma delayWitnessInput_one (xPrev yPrev : Fin 1 → Bool) :
    delayWitnessInput 1 xPrev yPrev = PMF.pure (xPrev ⟨0, Nat.zero_lt_one⟩) := by rfl

/-- At `t + 2`, `delayWitnessInput` emits `PMF.pure false`. -/
@[simp]
lemma delayWitnessInput_succ_succ (t : ℕ) (xPrev yPrev : Fin (t + 2) → Bool) :
    delayWitnessInput (t + 2) xPrev yPrev = PMF.pure false := by rfl

private lemma witness_sum_map_eval (g : Bool × Bool × Bool → ℝ) :
    (∑ z : Fin 3 → Bool × Bool × Bool,
        (feasibleJointPMF delayChannel delayStateKernel delayWitnessInput 3 z).toReal *
          g ((z 0).2.2, (z 1).1, (z 1).2.2)) =
      ∑ x0 : Bool, (1 / 2 : ℝ) * ∑ y0 : Bool, (delayChannel false x0 y0).toReal *
        ∑ y1 : Bool, (delayChannel x0 x0 y1).toReal * g (y0, x0, y1) := by
  let P2 := feasibleJointPMF delayChannel delayStateKernel delayWitnessInput 2
  have hmap : (feasibleJointPMF delayChannel delayStateKernel delayWitnessInput 3).map
      (takePrefix 2 (by decide : 2 ≤ 3)) = P2 :=
    feasibleJointPMF_map_takePrefix delayChannel delayStateKernel delayWitnessInput (by decide)
  have hcomp : ∀ z : Fin 3 → Bool × Bool × Bool,
      g ((z 0).2.2, (z 1).1, (z 1).2.2) =
        (fun w : Fin 2 → Bool × Bool × Bool ↦ g ((w 0).2.2, (w 1).1, (w 1).2.2))
          (takePrefix 2 (by decide : 2 ≤ 3) z) := fun z ↦ by
    simp only [takePrefix_apply]; rfl
  simp_rw [hcomp]
  rw [sum_mul_toReal_eq_sum_map _ (takePrefix 2 (by decide : 2 ≤ 3))
      (fun w : Fin 2 → Bool × Bool × Bool ↦ g ((w 0).2.2, (w 1).1, (w 1).2.2)),
    hmap]
  dsimp only [P2]
  rw [feasibleJointPMF_succ, sum_toReal_bind]
  have hstep1 : ∀ z1 : Fin 1 → Bool × Bool × Bool,
      (∑ w : Fin 2 → Bool × Bool × Bool,
        (((delayWitnessInput 1 (fun i ↦ (z1 i).1) (fun i ↦ (z1 i).2.2)).bind fun x1 ↦
          (delayStateKernel 1 (fun i ↦ (z1 i).2.1) (fun i ↦ (z1 i).1)).bind fun s1 ↦
            (delayChannel s1 x1).map fun y1 ↦ Fin.snoc z1 (x1, s1, y1)) w).toReal *
          g ((w 0).2.2, (w 1).1, (w 1).2.2)) =
        ∑ y1 : Bool, (delayChannel (z1 0).1 (z1 0).1 y1).toReal *
          g ((z1 0).2.2, (z1 0).1, y1) := fun z1 ↦ by
    rw [delayWitnessInput_one, sum_toReal_bind, sum_toReal_pure,
      delayStateKernel_succ, sum_toReal_bind, sum_toReal_pure, ← sum_mul_toReal_eq_sum_map]
    refine Finset.sum_congr rfl fun y1 _ ↦ ?_
    simp [Fin.snoc]
  simp_rw [hstep1]
  rw [feasibleJointPMF_succ, feasibleJointPMF_zero, PMF.pure_bind,
    delayWitnessInput_zero, sum_toReal_bind]
  refine Finset.sum_congr rfl fun x0 _ ↦ ?_
  rw [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    show (2 : ℝ≥0∞).toReal = 2 by simp, one_div]
  congr 1
  rw [delayStateKernel_zero, sum_toReal_bind, sum_toReal_pure, ← sum_mul_toReal_eq_sum_map]
  refine Finset.sum_congr rfl fun y0 _ ↦ ?_
  simp [Fin.snoc]

/-- Non-vacuity witness for `delayChannel`: there exist `N = 3`, a feasible joint distribution
`P ∈ 𝒫^3`, and causal stopping times `T₁ ≤ T ≤ 3` with `0 < E[T₁]`, `0 < E[T - T₁]`, and
`0 < I(X^{T₁} → Y^{T₁}) / E[T₁]`. -/
theorem delayChannel_valid_domain_nonempty :
    ∃ (N : ℕ) (P : PMF (Fin N → Bool × Bool × Bool))
      (T T₁ : (Fin N → Bool × Bool × Bool) → ℕ),
      0 < N ∧
      IsFeasibleJointPMF delayChannel delayStateKernel N P ∧
      IsCausalStopTime N T ∧ IsCausalStopTime N T₁ ∧
      (∀ z, 1 ≤ T₁ z ∧ T₁ z ≤ T z ∧ T z ≤ N) ∧
      0 < (∑ z : Fin N → Bool × Bool × Bool, (P z).toReal * (T₁ z : ℝ)) ∧
      0 < (∑ z : Fin N → Bool × Bool × Bool, (P z).toReal * ((T z - T₁ z : ℕ) : ℝ)) ∧
      0 < paperStoppedDirectedMI P T₁ /
        (∑ z : Fin N → Bool × Bool × Bool, (P z).toReal * (T₁ z : ℝ)) := by
  let P := feasibleJointPMF delayChannel delayStateKernel delayWitnessInput 3
  let T : (Fin 3 → Bool × Bool × Bool) → ℕ := fun _ ↦ 3
  let T₁ : (Fin 3 → Bool × Bool × Bool) → ℕ := fun _ ↦ 2
  have hET1 : (∑ z : Fin 3 → Bool × Bool × Bool, (P z).toReal * (T₁ z : ℝ)) = 2 := by
    simp_rw [T₁, Nat.cast_ofNat, ← Finset.sum_mul, P.sum_toReal_eq_one, one_mul]
  have hETdiff :
      (∑ z : Fin 3 → Bool × Bool × Bool, (P z).toReal * ((T z - T₁ z : ℕ) : ℝ)) = 1 := by
    simp_rw [T, T₁, show 3 - 2 = 1 by rfl, Nat.cast_one, mul_one, P.sum_toReal_eq_one]
  have hMI_pos : 0 < paperStoppedDirectedMI P T₁ := by
    classical
    let z₀ : Fin 3 → Bool × Bool × Bool :=
      ![(true, false, false), (true, true, false), (false, true, false)]
    have hPz₀_pos : 0 < (P z₀).toReal := by
      refine ENNReal.toReal_pos ?_ (P.apply_ne_top z₀)
      dsimp only [P]; rw [feasibleJointPMF_apply, Fin.prod_univ_three]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
        simp [z₀, PMF.uniformFintype_apply, delayDelta_pos,
          (by linarith [delayDelta_lt_half] : delayDelta < 1)]
    let r₁ : Fin 3 := ⟨1, by decide⟩
    let yPref : (Fin 3 → Bool × Bool × Bool) → (Fin 1 → Bool) :=
      fun z ↦ takePrefix 1 (by decide : 1 ≤ 3) (fun i ↦ (z i).2.2)
    let yPrev₀ : Fin 1 → Bool := fun _ ↦ false
    have hyPref_z₀ : yPref z₀ = yPrev₀ := by
      ext i; fin_cases i; simp [yPref, yPrev₀, z₀]
    have hy_iff : ∀ z, yPref z = yPrev₀ ↔ (z 0).2.2 = false := fun z ↦
      ⟨fun h ↦ by simpa [yPref, yPrev₀, takePrefix_apply] using congr_fun h 0,
       fun h ↦ funext fun i ↦ by fin_cases i; simpa [yPref, yPrev₀, takePrefix_apply] using h⟩
    have hden : (P.map yPref yPrev₀).toReal = 10000 / 10001 := by
      have h1 : (P.map yPref yPrev₀).toReal = ∑ z : Fin 3 → Bool × Bool × Bool,
          (P z).toReal * if (z 0).2.2 = false then (1 : ℝ) else 0 := by
        rw [toReal_map_eq_sum_fiber]
        exact Finset.sum_congr rfl fun z _ ↦ by simp only [hy_iff z]; split_ifs <;> ring
      dsimp only [P] at h1
      rw [h1, witness_sum_map_eval (fun w ↦ if w.1 = false then (1 : ℝ) else 0)]
      simp only [Fintype.sum_bool, toReal_delayChannel_apply, delayDelta_def]; norm_num
    have hyPrev_ne : P.map yPref yPrev₀ ≠ 0 := fun h ↦ by
      rw [h, ENNReal.toReal_zero] at hden; norm_num at hden
    have hatom_pos : 0 < condMutualInfoAtom P r₁ yPrev₀ := by
      let _ : MeasurableSpace Bool := ⊤
      let _ : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩
      let _ : MeasurableSpace (Fin 3 → Bool × Bool × Bool) := ⊤
      let _ : MeasurableSingletonClass (Fin 3 → Bool × Bool × Bool) := ⟨fun _ ↦ trivial⟩
      let ν := (P.fiberCond yPref yPrev₀ hyPrev_ne).toMeasure
      let X₁ : (Fin 3 → Bool × Bool × Bool) → Bool := fun z ↦ (z r₁).1
      let Y₁ : (Fin 3 → Bool × Bool × Bool) → Bool := fun z ↦ (z r₁).2.2
      rw [condMutualInfoAtom_def]; dsimp only
      rw [dite_eq_left hyPrev_ne]
      refine ENNReal.toReal_pos ?_ (mutualInfoRV_ne_top_of_fintype X₁ Y₁ ν)
      intro h0
      have hmX : Measurable X₁ := fun _ _ ↦ trivial
      have hmY : Measurable Y₁ := fun _ _ ↦ trivial
      have hindep := (mutualInfoRV_eq_zero_iff_indepFun hmX.aemeasurable hmY.aemeasurable).mp h0
      have heqReal : ν.real (X₁ ⁻¹' {true} ∩ Y₁ ⁻¹' {false}) =
          ν.real (X₁ ⁻¹' {true}) * ν.real (Y₁ ⁻¹' {false}) := by
        simpa only [Measure.real, ENNReal.toReal_mul] using congrArg ENNReal.toReal
          ((indepFun_iff_measure_inter_preimage_eq_mul.mp hindep)
            ({true} : Set Bool) ({false} : Set Bool) trivial trivial)
      change ν.real {z | (z 1).1 = true ∧ (z 1).2.2 = false} =
        ν.real {z | (z 1).1 = true} * ν.real {z | (z 1).2.2 = false} at heqReal
      have hν_eval : ∀ (q : Bool × Bool → Prop) [DecidablePred q],
          ν.real {z | q ((z 1).1, (z 1).2.2)} =
            (∑ x0 : Bool, (1 / 2 : ℝ) * ∑ y0 : Bool, (delayChannel false x0 y0).toReal *
              ∑ y1 : Bool, (delayChannel x0 x0 y1).toReal *
                if q (x0, y1) ∧ y0 = false then (1 : ℝ) else 0) / (10000 / 10001 : ℝ) := by
        intro q _
        rw [← hden, Measure.real, PMF.toMeasure_apply_fintype]
        have hts : (∑ z : Fin 3 → Bool × Bool × Bool,
              ({z | q ((z 1).1, (z 1).2.2)} : Set (Fin 3 → Bool × Bool × Bool)).indicator
                (P.fiberCond yPref yPrev₀ hyPrev_ne) z) =
            (∑ z : Fin 3 → Bool × Bool × Bool,
              if q ((z 1).1, (z 1).2.2) ∧ (z 0).2.2 = false then P z else 0) *
              (P.map yPref yPrev₀)⁻¹ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ ↦ ?_
          by_cases hq : q ((z 1).1, (z 1).2.2) <;> by_cases hy : (z 0).2.2 = false
          · have hm1 : z ∈ {z | q ((z 1).1, (z 1).2.2)} := hq
            have hm2 : z ∈ yPref ⁻¹' {yPrev₀} := (hy_iff z).2 hy
            rw [Set.indicator_of_mem hm1, PMF.fiberCond_apply, Set.indicator_of_mem hm2,
              ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hq, hy⟩ hn)]
          · have hm1 : z ∈ {z | q ((z 1).1, (z 1).2.2)} := hq
            have hnm2 : z ∉ yPref ⁻¹' {yPrev₀} := fun hm ↦ hy ((hy_iff z).1 hm)
            rw [Set.indicator_of_mem hm1, PMF.fiberCond_apply, Set.indicator_of_notMem hnm2,
              zero_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hy), zero_mul]
          · have hnm1 : z ∉ {z | q ((z 1).1, (z 1).2.2)} := hq
            rw [Set.indicator_of_notMem hnm1,
              ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hq), zero_mul]
          · have hnm1 : z ∉ {z | q ((z 1).1, (z 1).2.2)} := hq
            rw [Set.indicator_of_notMem hnm1,
              ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hq), zero_mul]
        have hnum : (∑ z : Fin 3 → Bool × Bool × Bool,
              (if q ((z 1).1, (z 1).2.2) ∧ (z 0).2.2 = false then P z else 0).toReal) =
            ∑ x0 : Bool, (1 / 2 : ℝ) * ∑ y0 : Bool, (delayChannel false x0 y0).toReal *
              ∑ y1 : Bool, (delayChannel x0 x0 y1).toReal *
                if q (x0, y1) ∧ y0 = false then (1 : ℝ) else 0 := by
          rw [← witness_sum_map_eval (fun w ↦ if q (w.2.1, w.2.2) ∧ w.1 = false then 1 else 0)]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          dsimp only [P]; split_ifs <;> simp
        rw [hts, ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_mul_inv,
          ENNReal.toReal_sum fun z _ ↦ by split_ifs <;> simp [P.apply_ne_top], hnum]
      rw [hν_eval (fun w ↦ w.1 = true ∧ w.2 = false), hν_eval (fun w ↦ w.1 = true),
        hν_eval (fun w ↦ w.2 = false)] at heqReal
      simp only [Fintype.sum_bool, toReal_delayChannel_apply, delayDelta_def] at heqReal
      norm_num at heqReal
    rw [paperStoppedDirectedMI_def]
    have hnonneg : ∀ z ∈ (Finset.univ : Finset (Fin 3 → Bool × Bool × Bool)),
        0 ≤ (P z).toReal * ∑ r : Fin 3, if r.1 < T₁ z then
          condMutualInfoAtom P r (takePrefix r.1 r.2.le (fun i ↦ (z i).2.2)) else 0 :=
      fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun r _ ↦ by
        split_ifs <;> [exact condMutualInfoAtom_nonneg _ _ _; exact le_rfl])
    have hrnonneg : ∀ r ∈ (Finset.univ : Finset (Fin 3)),
        0 ≤ if r.1 < T₁ z₀ then
          condMutualInfoAtom P r (takePrefix r.1 r.2.le (fun i ↦ (z₀ i).2.2)) else 0 :=
      fun r _ ↦ by split_ifs <;> [exact condMutualInfoAtom_nonneg _ _ _; exact le_rfl]
    have hle_z₀ := Finset.single_le_sum hnonneg (Finset.mem_univ z₀)
    have hle_r₁ := Finset.single_le_sum hrnonneg (Finset.mem_univ r₁)
    have hr1_lt : r₁.1 < T₁ z₀ := by decide
    have hy_eq : takePrefix r₁.1 r₁.2.le (fun i ↦ (z₀ i).2.2) = yPrev₀ := hyPref_z₀
    simp only [hr1_lt, ↓reduceIte, hy_eq] at hle_r₁
    exact lt_of_lt_of_le (mul_pos hPz₀_pos hatom_pos)
      ((mul_le_mul_of_nonneg_left hle_r₁ ENNReal.toReal_nonneg).trans hle_z₀)
  refine ⟨3, P, T, T₁, by decide, (isFeasibleJointPMF_iff _ _ _ _).2 ⟨delayWitnessInput, rfl⟩,
    (isCausalStopTime_iff 3 T).2 ⟨fun _ ↦ le_rfl, fun _ _ _ _ _ ↦ Iff.rfl⟩,
    (isCausalStopTime_iff 3 T₁).2 ⟨fun _ ↦ by decide, fun _ _ _ _ _ ↦ Iff.rfl⟩,
    fun _ ↦ by decide, by linarith [hET1], by linarith [hETdiff], ?_⟩
  rw [hET1]; exact div_pos hMI_pos (by norm_num)

end DomainNonempty

/-! ### Binary symmetric channel on `delayDelta`, ML decoding, and `codebookVLC` -/

section CodebookVLC

/-- Crossover-`delayDelta` binary symmetric channel `BSC(delayDelta)`. -/
def delayBSC : DiscreteChannel Bool Bool :=
  binarySymmetricChannel delayDelta delayDelta_nonneg delayDelta_le_one

/-- Definitional unfolding of `delayBSC`. -/
lemma delayBSC_def :
    delayBSC = binarySymmetricChannel delayDelta delayDelta_nonneg delayDelta_le_one := by rfl

/-- Pointwise evaluation of `delayBSC`. -/
@[simp]
lemma delayBSC_apply (x y : Bool) :
    delayBSC x y = ENNReal.ofReal (if y = x then 1 - delayDelta else delayDelta) := by
  rw [delayBSC_def]
  exact binarySymmetricChannel_apply delayDelta delayDelta_nonneg delayDelta_le_one x y

/-- Real-valued pointwise evaluation of `delayBSC`. -/
lemma toReal_delayBSC_apply (x y : Bool) :
    (delayBSC x y).toReal = if y = x then 1 - delayDelta else delayDelta := by
  rw [delayBSC_def]
  exact toReal_binarySymmetricChannel_apply delayDelta delayDelta_nonneg delayDelta_le_one x y

/-- Exact formula for `(dmcExtend K delayBSC u y).toReal` in terms of Hamming distance. -/
theorem toReal_dmcExtend_delayBSC (K : ℕ) (u y : Fin K → Bool) :
    (dmcExtend K delayBSC u y).toReal =
      (1 - delayDelta) ^ K * (delayDelta / (1 - delayDelta)) ^ hammingDist u y := by
  have h1d : 1 - delayDelta ≠ 0 := by linarith [delayDelta_lt_half]
  rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
  have hfac : ∀ i : Fin K, (delayBSC (u i) (y i)).toReal =
      (1 - delayDelta) * (if u i ≠ y i then delayDelta / (1 - delayDelta) else 1) := fun i ↦ by
    rw [toReal_delayBSC_apply]
    by_cases hi : y i = u i
    · simp [hi]
    · have hi' : u i ≠ y i := Ne.symm hi
      simp [hi, hi', mul_div_cancel₀ _ h1d]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rfl

/-- Minimum-Hamming-distance (maximum-likelihood) decoder for a length-`K` binary codebook. -/
def mlCodebookDecoder {K M : ℕ} [NeZero M] (c : Fin M → (Fin K → Bool))
    (y : Fin K → Bool) : Fin M :=
  (Finset.exists_min_image Finset.univ (fun w : Fin M ↦ hammingDist (c w) y)
    Finset.univ_nonempty).choose

/-- `mlCodebookDecoder` minimizes `hammingDist (c w) y` over all `w : Fin M`. -/
lemma mlCodebookDecoder_le_hammingDist {K M : ℕ} [NeZero M] (c : Fin M → (Fin K → Bool))
    (y : Fin K → Bool) (w : Fin M) :
    hammingDist (c (mlCodebookDecoder c y)) y ≤ hammingDist (c w) y :=
  (Finset.exists_min_image Finset.univ (fun w' : Fin M ↦ hammingDist (c w') y)
    Finset.univ_nonempty).choose_spec.2 w (Finset.mem_univ w)

/-- Maximum-likelihood property of `mlCodebookDecoder` on `dmcExtend K delayBSC`. -/
lemma dmcExtend_le_mlCodebookDecoder {K M : ℕ} [NeZero M] (c : Fin M → (Fin K → Bool))
    (y : Fin K → Bool) (w : Fin M) :
    (dmcExtend K delayBSC (c w) y).toReal ≤
      (dmcExtend K delayBSC (c (mlCodebookDecoder c y)) y).toReal := by
  rw [toReal_dmcExtend_delayBSC, toReal_dmcExtend_delayBSC]
  have h1d_pos : 0 < 1 - delayDelta := by linarith [delayDelta_lt_half]
  have hratio_le : delayDelta / (1 - delayDelta) ≤ 1 := by
    rw [div_le_one h1d_pos]; linarith [delayDelta_lt_half]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (div_nonneg delayDelta_nonneg h1d_pos.le)
    hratio_le (mlCodebookDecoder_le_hammingDist c y w)) (pow_nonneg h1d_pos.le K)

/-- Deterministic fixed-length `VLC Bool Bool M (K + 1)` implementing a length-`K` codebook `c`
and decoder `dec` over `delayChannel` (using `t = 0..K-1` to load state `S_1..S_K`, and reading
`Y_1..Y_K`). -/
def codebookVLC {K M : ℕ} [NeZero M] (c : Fin M → (Fin K → Bool))
    (dec : (Fin K → Bool) → Fin M) : VLC Bool Bool M (K + 1) where
  encoder t w _ := if ht : t.1 < K then c w ⟨t.1, ht⟩ else false
  decoder t yPref :=
    if _ht : t.1 = K then dec (fun j : Fin K ↦ yPref ⟨j.1 + 1, by omega⟩) else 0
  stopTime _ := K + 1
  stopTime_pos _ := Nat.le_add_left 1 K
  stopTime_le _ := le_rfl
  stopTime_causal _ _ _ _ _ := Iff.rfl

/-- `codebookVLC` has constant expected stopping time `K + 1`. -/
theorem codebookVLC_expectedStopTime {K M : ℕ} [NeZero M] (c : Fin M → (Fin K → Bool))
    (dec : (Fin K → Bool) → Fin M) :
    (codebookVLC c dec).expectedStopTime delayChannel delayStateKernel = (K + 1 : ℝ) := by
  rw [VLC.expectedStopTime_def]
  have hstop : ∀ ω : Fin M × (Fin (K + 1) → Bool × Bool × Bool),
      ((codebookVLC c dec).stopTime (fun i ↦ (ω.2 i).2.2) : ℝ) = (K + 1 : ℝ) := fun _ ↦ by
    dsimp [codebookVLC]; norm_cast
  simp_rw [hstop, ← Finset.sum_mul,
    (vlcJointPMF delayChannel delayStateKernel _).sum_toReal_eq_one, one_mul]

/-- Every `VLC` with `2 ≤ M` on `delayChannel` has strictly positive error probability. -/
theorem vlc_errorProb_pos_of_two_le {M N : ℕ} [NeZero M] (hM : 2 ≤ M) (vlc : VLC Bool Bool M N) :
    0 < vlc.errorProb delayChannel delayStateKernel := by
  let y₀ : Fin N → Bool := fun _ ↦ false
  have hex_w : ∃ w₀ : Fin M, w₀ ≠ vlc.decode y₀ := by
    by_cases h0 : vlc.decode y₀ = 0
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
      have hv := congrArg Fin.val (h.trans h0)
      simp only [Fin.val_zero] at hv
      exact Nat.one_ne_zero hv
    · exact ⟨0, Ne.symm h0⟩
  obtain ⟨w₀, hw₀⟩ := hex_w
  have hpath : ∀ k (hk : k ≤ N), ∃ z : Fin k → Bool × Bool × Bool, (∀ i, (z i).2.2 = false) ∧
      0 < vlcConditionalPathPMF delayChannel delayStateKernel vlc w₀ k hk z := by
    intro k
    induction k with
    | zero =>
      intro hk; refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
      rw [vlcConditionalPathPMF_zero, PMF.pure_apply_self]; exact zero_lt_one
    | succ k ih =>
      intro hk
      obtain ⟨z, hzy, hzpos⟩ := ih (Nat.le_of_succ_le hk)
      let x : Bool := vlc.encoder ⟨k, hk⟩ w₀ (fun i ↦ (z i).2.2)
      let s : Bool := match k with | 0 => false | t + 1 => (z ⟨t, Nat.lt_succ_self t⟩).1
      have hsk : delayStateKernel k (fun i ↦ (z i).2.1) (fun i ↦ (z i).1) s = 1 := by
        cases k with
        | zero => rw [delayStateKernel_zero, PMF.pure_apply_self]
        | succ t => rw [delayStateKernel_succ, PMF.pure_apply_self]
      refine ⟨Fin.snoc z (x, s, false), fun i ↦ Fin.lastCases
        (by simp [Fin.snoc_last]) (fun j ↦ by simp [Fin.snoc_castSucc, hzy j]) i, ?_⟩
      rw [vlcConditionalPathPMF_snoc]; simp only [x, ↓reduceIte, hsk, mul_one]
      exact ENNReal.mul_pos hzpos.ne' (delayChannel_pos s x false).ne'
  obtain ⟨z₀, hz₀y, hz₀pos⟩ := hpath N le_rfl
  have hz₀_eq : (fun i : Fin N ↦ (z₀ i).2.2) = y₀ := funext hz₀y
  have hjoint_pos : 0 < vlcJointPMF delayChannel delayStateKernel vlc (w₀, z₀) := by
    rw [vlcJointPMF_apply]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top M)) hz₀pos.ne'
  have hreal_pos : 0 < (vlcJointPMF delayChannel delayStateKernel vlc (w₀, z₀)).toReal :=
    ENNReal.toReal_pos hjoint_pos.ne' ((vlcJointPMF _ _ _).apply_ne_top _)
  rw [VLC.errorProb_def]
  have hle := Finset.single_le_sum (f := fun ω : Fin M × (Fin N → Bool × Bool × Bool) ↦
      if vlc.decode (fun i ↦ (ω.2 i).2.2) ≠ ω.1 then
        (vlcJointPMF delayChannel delayStateKernel vlc ω).toReal else 0)
    (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    (Finset.mem_univ (w₀, z₀))
  simp only [hz₀_eq, hw₀.symm, ne_eq, not_false_eq_true, ↓reduceIte] at hle
  exact lt_of_lt_of_le hreal_pos hle

private lemma pmf_pi_snoc {α : Type*} (k : ℕ) (p : Fin (k + 1) → PMF α) :
    PMF.pi p = (PMF.pi (fun i : Fin k ↦ p i.castSucc)).bind fun f ↦
      (p (Fin.last k)).map fun a ↦ Fin.snoc f a := by
  classical
  ext g
  conv_lhs => rw [(Fin.snoc_init_self g).symm, PMF.pi_apply, Fin.prod_univ_castSucc]
  rw [PMF.bind_apply, tsum_eq_single (Fin.init g)]
  · rw [PMF.map_apply, tsum_eq_single (g (Fin.last k))]
    · rw [PMF.pi_apply]
      split_ifs with h
      · simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.init_def]
      · exact absurd (Fin.snoc_init_self g).symm h
    · intro a ha
      have hne : g ≠ Fin.snoc (Fin.init g) a := fun h ↦ ha <| by
        simpa [Fin.snoc_last] using (congrArg (fun f : Fin (k + 1) → α ↦ f (Fin.last k)) h).symm
      simp [hne]
  · intro f hf
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]; intro a
    have hne : g ≠ Fin.snoc f a := fun h ↦ hf <| funext fun i ↦ by
      simpa [Fin.snoc_castSucc, Fin.init_def] using
        (congrArg (fun q : Fin (k + 1) → α ↦ q i.castSucc) h).symm
    simp [hne]

private lemma pmf_pi_map_succ {α : Type*} [Finite α] (K : ℕ) (p : Fin (K + 1) → PMF α) :
    (PMF.pi p).map (fun y (j : Fin K) ↦ y j.succ) = PMF.pi (fun j : Fin K ↦ p j.succ) := by
  classical
  let _ := Fintype.ofFinite α
  ext yTail
  rw [PMF.map_apply, tsum_fintype]
  have hsum_eq : (∑ y : Fin (K + 1) → α,
        @ite ℝ≥0∞ (yTail = fun j : Fin K ↦ y j.succ) (Classical.propDecidable _) (PMF.pi p y) 0) =
      ∑ p0 : α × (Fin K → α),
        if yTail = fun j : Fin K ↦ (Fin.cons p0.1 p0.2 : Fin (K + 1) → α) j.succ then
          PMF.pi p (Fin.cons p0.1 p0.2) else 0 :=
    (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (K + 1) ↦ α))
      (fun p0 ↦ if yTail = fun j : Fin K ↦ (Fin.cons p0.1 p0.2 : Fin (K + 1) → α) j.succ then
        PMF.pi p (Fin.cons p0.1 p0.2) else 0)
      (fun y ↦ @ite ℝ≥0∞ (yTail = fun j : Fin K ↦ y j.succ)
        (Classical.propDecidable _) (PMF.pi p y) 0)
      fun x ↦ by
        simp only [Fin.consEquiv_apply]
        by_cases h : yTail = fun j : Fin K ↦ (Fin.cons x.1 x.2 : Fin (K + 1) → α) j.succ <;>
          simp [h]).symm
  rw [hsum_eq, Fintype.sum_prod_type]
  have hcond : ∀ (y0 : α) (yt : Fin K → α),
      (yTail = fun j : Fin K ↦ (Fin.cons y0 yt : Fin (K + 1) → α) j.succ) ↔ yTail = yt :=
    fun y0 yt ↦ by simp [Fin.cons_succ]
  simp_rw [hcond, PMF.pi_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Finset.sum_comm]
  refine (Finset.sum_eq_single yTail (fun yt _ hne ↦ by simp [hne.symm]) (by simp)).trans ?_
  simp only [↓reduceIte]; rw [← Finset.sum_mul]
  have hts : (∑' y0 : α, p 0 y0) = ∑ y0 : α, p 0 y0 := tsum_fintype _
  have hsum1 : ∑ y0 : α, p 0 y0 = 1 := hts.symm.trans (p 0).tsum_coe
  rw [hsum1, one_mul]

/-- The error probability of `codebookVLC c dec` on `delayChannel` equals `avgBlockError delayBSC
⟨c, dec⟩`. -/
theorem codebookVLC_errorProb_eq {K M : ℕ} [NeZero M] (c : Fin M → (Fin K → Bool))
    (dec : (Fin K → Bool) → Fin M) :
    (codebookVLC c dec).errorProb delayChannel delayStateKernel =
      avgBlockError delayBSC ⟨c, dec⟩ := by
  let xDet : Fin M → ℕ → Bool := fun w t ↦ if ht : t < K then c w ⟨t, ht⟩ else false
  let sDet : Fin M → ℕ → Bool := fun w t ↦ match t with | 0 => false | t + 1 => xDet w t
  let pathDet : Fin M → ∀ k : ℕ, (Fin k → Bool) → (Fin k → Bool × Bool × Bool) :=
    fun w _ y i ↦ (xDet w i.1, sDet w i.1, y i)
  have hpath : ∀ (w : Fin M) (k : ℕ) (hk : k ≤ K + 1),
      vlcConditionalPathPMF delayChannel delayStateKernel (codebookVLC c dec) w k hk =
        (PMF.pi (fun i : Fin k ↦ delayBSC (sDet w i.1))).map (pathDet w k) := by
    intro w k
    induction k with
    | zero =>
      intro hk; rw [vlcConditionalPathPMF_zero]
      ext z; rw [Subsingleton.elim z Fin.elim0, PMF.pure_apply_self, PMF.map_apply,
        tsum_eq_single Fin.elim0]
      · simp [PMF.pi_apply, Subsingleton.elim (pathDet w 0 Fin.elim0) Fin.elim0]
      · intro y hy; exact absurd (Subsingleton.elim y Fin.elim0) hy
    | succ k ih =>
      intro hk
      rw [vlcConditionalPathPMF_succ, ih (Nat.le_of_succ_le hk), PMF.bind_map]
      have hbody : (fun yPref : Fin k → Bool ↦
          let z := pathDet w k yPref
          let x := (codebookVLC c dec).encoder ⟨k, hk⟩ w fun i ↦ (z i).2.2
          (delayStateKernel k (fun i ↦ (z i).2.1) (fun i ↦ (z i).1)).bind fun s ↦
            (delayChannel s x).map fun y ↦ Fin.snoc z (x, s, y)) =
          fun yPref : Fin k → Bool ↦
            (delayBSC (sDet w k)).map fun yk ↦ pathDet w (k + 1) (Fin.snoc yPref yk) := by
        funext yPref
        have hx_eq : (codebookVLC c dec).encoder ⟨k, hk⟩ w
            (fun i ↦ (pathDet w k yPref i).2.2) = xDet w k := rfl
        have hs_eq : delayStateKernel k (fun i ↦ (pathDet w k yPref i).2.1)
            (fun i ↦ (pathDet w k yPref i).1) = PMF.pure (sDet w k) := by
          cases k with
          | zero => rw [delayStateKernel_zero]
          | succ t => rw [delayStateKernel_succ]
        dsimp only; rw [hx_eq, hs_eq, PMF.pure_bind, delayChannel_def, ← delayBSC_def]
        refine congrArg ((delayBSC (sDet w k)).map) (funext fun yk ↦ funext fun i ↦ ?_)
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [pathDet]
      dsimp only [Function.comp_def]
      rw [hbody, pmf_pi_snoc k (fun i : Fin (k + 1) ↦ delayBSC (sDet w i.1)), PMF.map_bind]
      congr 1; funext yPref; rw [PMF.map_comp]; rfl
  have hmarg : ∀ w : Fin M,
      (vlcConditionalPathPMF delayChannel delayStateKernel (codebookVLC c dec) w
        (K + 1) le_rfl).map (fun z (j : Fin K) ↦ (z ⟨j.1 + 1, by omega⟩).2.2) =
        dmcExtend K delayBSC (c w) := fun w ↦ by
    rw [hpath w (K + 1) le_rfl, PMF.map_comp]
    have hcomp : ((fun z (j : Fin K) ↦ (z ⟨j.1 + 1, by omega⟩).2.2) ∘ pathDet w (K + 1)) =
        fun y (j : Fin K) ↦ y j.succ := funext fun y ↦ funext fun j ↦ by simp [pathDet, Fin.succ]
    rw [hcomp, pmf_pi_map_succ K (fun i : Fin (K + 1) ↦ delayBSC (sDet w i.1)), dmcExtend_def]
    congr 1; funext j; simp [sDet, xDet, j.2]
  rw [VLC.errorProb_def, avgBlockError_def, div_eq_inv_mul, Fintype.sum_prod_type]
  have hterm : ∀ (w : Fin M) (z : Fin (K + 1) → Bool × Bool × Bool),
      (if (codebookVLC c dec).decode (fun i ↦ (z i).2.2) ≠ w then
          (vlcJointPMF delayChannel delayStateKernel (codebookVLC c dec) (w, z)).toReal
        else 0) =
        (M : ℝ)⁻¹ *
          ((vlcConditionalPathPMF delayChannel delayStateKernel (codebookVLC c dec) w
              (K + 1) le_rfl z).toReal *
            (if dec (fun j : Fin K ↦ (z ⟨j.1 + 1, by omega⟩).2.2) ≠ w then
              (1 : ℝ) else 0)) := by
    intro w z
    have hdec : (codebookVLC c dec).decode (fun i ↦ (z i).2.2) =
        dec (fun j : Fin K ↦ (z ⟨j.1 + 1, by omega⟩).2.2) := by
      rw [VLC.decode_def]
      simp [codebookVLC]
    rw [hdec, vlcJointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      show ((M : ℝ≥0∞)).toReal = (M : ℝ) by simp]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hpush := sum_mul_toReal_eq_sum_map
    (vlcConditionalPathPMF delayChannel delayStateKernel (codebookVLC c dec) w (K + 1) le_rfl)
    (fun z (j : Fin K) ↦ (z ⟨j.1 + 1, by omega⟩).2.2)
    (fun y ↦ if dec y ≠ w then (1 : ℝ) else 0)
  rw [hpush, hmarg w, codeWordError_def]
  refine Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring

end CodebookVLC

/-! ### Bhattacharyya random-coding union bound -/

section BhattacharyyaBound

private def bhattFactor (a a' b : Bool) : ℝ :=
  if a = a' then (if b = a then 1 - delayDelta else delayDelta) else 100 / 10001

private lemma bhattFactor_nonneg (a a' b : Bool) : 0 ≤ bhattFactor a a' b := by
  dsimp only [bhattFactor]; split_ifs <;> linarith [delayDelta_nonneg, delayDelta_lt_half]

private lemma bhattFactor_sq (a a' b : Bool) :
    (bhattFactor a a' b) ^ 2 = (delayBSC a b).toReal * (delayBSC a' b).toReal := by
  cases a <;> cases a' <;> cases b <;>
    simp only [bhattFactor, toReal_delayBSC_apply, delayDelta_def] <;> norm_num

private lemma bhattFactor_double_sum (b : Bool) :
    (∑ a : Bool, ∑ a' : Bool, bhattFactor a a' b) = 1 + 200 / 10001 := by
  cases b <;> simp only [Fintype.sum_bool, bhattFactor, delayDelta_def] <;> norm_num

private def splitTwoCodewords {α : Type*} {M : ℕ} (w w' : Fin M) (hw : w ≠ w') :
    (α × α × ({m : Fin M // m ≠ w ∧ m ≠ w'} → α)) ≃ (Fin M → α) where
  toFun p m :=
    if h1 : m = w then p.1 else if h2 : m = w' then p.2.1 else p.2.2 ⟨m, h1, h2⟩
  invFun c := (c w, c w', fun m ↦ c m.1)
  left_inv p := by
    rcases p with ⟨u, v, rest⟩
    refine Prod.ext (by simp) (Prod.ext (by simp [hw.symm]) (funext fun m ↦ ?_))
    simp [m.2.1, m.2.2]
  right_inv c := funext fun m ↦ by
    dsimp only; split_ifs with h1 h2
    · exact congrArg c h1.symm
    · exact congrArg c h2.symm
    · rfl

private lemma splitTwoCodewords_left {α : Type*} {M : ℕ} (w w' : Fin M) (hw : w ≠ w')
    (p : α × α × ({m : Fin M // m ≠ w ∧ m ≠ w'} → α)) :
    splitTwoCodewords w w' hw p w = p.1 := by
  simp [splitTwoCodewords]

private lemma splitTwoCodewords_right {α : Type*} {M : ℕ} (w w' : Fin M) (hw : w ≠ w')
    (p : α × α × ({m : Fin M // m ≠ w ∧ m ≠ w'} → α)) :
    splitTwoCodewords w w' hw p w' = p.2.1 := by
  simp [splitTwoCodewords, hw.symm]

private lemma prod_bhattFactor_avg (K M : ℕ) (w w' : Fin M) (hw : w ≠ w') :
    (∑ c : Fin M → (Fin K → Bool), ∑ y : Fin K → Bool,
        ∏ j : Fin K, bhattFactor (c w j) (c w' j) (y j)) =
      (Fintype.card (Fin M → (Fin K → Bool)) : ℝ) * ((1 + 200 / 10001 : ℝ) / 2) ^ K := by
  let α := Fin K → Bool
  let R := {m : Fin M // m ≠ w ∧ m ≠ w'} → α
  have hcard : (Fintype.card (Fin M → α) : ℝ) =
      (Fintype.card α : ℝ) ^ 2 * (Fintype.card R : ℝ) := by
    have he := Fintype.card_congr (splitTwoCodewords (α := α) w w' hw)
    rw [← he, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]; ring
  rw [Finset.sum_comm]
  have hsum_y : (∑ y : α, ∑ c : Fin M → α, ∏ j : Fin K, bhattFactor (c w j) (c w' j) (y j)) =
      (Fintype.card α : ℝ) * ((Fintype.card R : ℝ) * (1 + 200 / 10001 : ℝ) ^ K) := by
    have hinner : ∀ y : α,
        (∑ c : Fin M → α, ∏ j : Fin K, bhattFactor (c w j) (c w' j) (y j)) =
          (Fintype.card R : ℝ) * (1 + 200 / 10001 : ℝ) ^ K := fun y ↦ by
      rw [← Equiv.sum_comp (splitTwoCodewords (α := α) w w' hw)]
      simp_rw [splitTwoCodewords_left, splitTwoCodewords_right]
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp_rw [← Finset.mul_sum]
      congr 1
      have hv : ∀ u : Fin K → Bool,
          (∑ v : Fin K → Bool, ∏ j : Fin K, bhattFactor (u j) (v j) (y j)) =
            ∏ j : Fin K, ∑ a' : Bool, bhattFactor (u j) a' (y j) := fun u ↦ by
        rw [← Fintype.prod_sum (fun j a' ↦ bhattFactor (u j) a' (y j))]
      change (∑ u : Fin K → Bool,
          ∑ v : Fin K → Bool, ∏ j : Fin K, bhattFactor (u j) (v j) (y j)) = _
      simp_rw [hv]
      rw [← Fintype.prod_sum (fun j a ↦ ∑ a' : Bool, bhattFactor a a' (y j))]
      simp_rw [bhattFactor_double_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (∑ y : α, ∑ c : Fin M → α, ∏ j : Fin K, bhattFactor (c w j) (c w' j) (y j)) = _
  have hcard_a : (Fintype.card α : ℝ) = (2 : ℝ) ^ K := by
    dsimp only [α]; simp [Fintype.card_bool, Fintype.card_fin]
  rw [hsum_y, hcard, hcard_a]
  calc (2 : ℝ) ^ K * ((Fintype.card R : ℝ) * (1 + 200 / 10001 : ℝ) ^ K)
      = (2 : ℝ) ^ K * (Fintype.card R : ℝ) *
          ((2 : ℝ) * ((1 + 200 / 10001 : ℝ) / 2)) ^ K := by
        rw [mul_div_cancel₀ _ (by norm_num)]; ring
    _ = ((2 : ℝ) ^ K) ^ 2 * (Fintype.card R : ℝ) * ((1 + 200 / 10001 : ℝ) / 2) ^ K := by
        rw [mul_pow]; ring

/-- Existence of a deterministic `VLC` of size `2 ^ (3 * n + 1)` and blocklength `4 * n + 1` with
`0 < errorProb ≤ 2 * (3 / 5) ^ n` and `expectedStopTime = 4 * n + 1`. -/
theorem exists_good_delay_vlc (n : ℕ) :
    ∃ vlc : VLC Bool Bool (2 ^ (3 * n + 1)) (4 * n + 1),
      0 < vlc.errorProb delayChannel delayStateKernel ∧
      vlc.errorProb delayChannel delayStateKernel ≤ 2 * (3 / 5 : ℝ) ^ n ∧
      vlc.expectedStopTime delayChannel delayStateKernel = (4 * n + 1 : ℝ) := by
  let M := 2 ^ (3 * n + 1)
  let K := 4 * n
  have _ : NeZero M := ⟨by positivity⟩
  have hpair : ∀ (c : Fin M → (Fin K → Bool)) (w : Fin M) (y : Fin K → Bool),
      mlCodebookDecoder c y ≠ w → (dmcExtend K delayBSC (c w) y).toReal ≤
        ∏ j : Fin K, bhattFactor (c w j) (c (mlCodebookDecoder c y) j) (y j) := by
    intro c w y _
    set w' := mlCodebookDecoder c y
    have hpw_nn : 0 ≤ (dmcExtend K delayBSC (c w) y).toReal := ENNReal.toReal_nonneg
    have hprod_nn : 0 ≤ ∏ j : Fin K, bhattFactor (c w j) (c w' j) (y j) :=
      Finset.prod_nonneg fun j _ ↦ bhattFactor_nonneg _ _ _
    have hsq : (dmcExtend K delayBSC (c w) y).toReal ^ 2 ≤
        (∏ j : Fin K, bhattFactor (c w j) (c w' j) (y j)) ^ 2 := by
      rw [← Finset.prod_pow, show (∏ j : Fin K, (bhattFactor (c w j) (c w' j) (y j)) ^ 2) =
          (dmcExtend K delayBSC (c w) y).toReal * (dmcExtend K delayBSC (c w') y).toReal by
        simp_rw [bhattFactor_sq, Finset.prod_mul_distrib, dmcExtend_apply, PMF.pi_apply,
          ENNReal.toReal_prod], sq]
      exact mul_le_mul_of_nonneg_left (dmcExtend_le_mlCodebookDecoder c y w) hpw_nn
    nlinarith
  have hcw : ∀ (c : Fin M → (Fin K → Bool)) (w : Fin M),
      codeWordError delayBSC ⟨c, mlCodebookDecoder c⟩ w ≤
        ∑ w' ∈ Finset.univ.erase w, ∑ y : Fin K → Bool,
          ∏ j : Fin K, bhattFactor (c w j) (c w' j) (y j) := fun c w ↦ by
    rw [codeWordError_def, Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hne : mlCodebookDecoder c y ≠ w
    · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
      exact (hpair c w y hne).trans (Finset.single_le_sum
        (f := fun w' : Fin M ↦ ∏ j : Fin K, bhattFactor (c w j) (c w' j) (y j))
        (fun w' _ ↦ Finset.prod_nonneg fun j _ ↦ bhattFactor_nonneg _ _ _)
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩))
    · simp only [hne, ↓reduceIte]
      exact Finset.sum_nonneg fun w' _ ↦ Finset.prod_nonneg fun j _ ↦ bhattFactor_nonneg _ _ _
  let C : (Fin M → (Fin K → Bool)) → ChannelBlockCode Bool Bool K M :=
    fun c ↦ ⟨c, mlCodebookDecoder c⟩
  have hsum_c : (∑ c : Fin M → (Fin K → Bool), avgBlockError delayBSC (C c)) ≤
      (Fintype.card (Fin M → (Fin K → Bool)) : ℝ) *
        ((M - 1 : ℝ) * ((1 + 200 / 10001 : ℝ) / 2) ^ K) := by
    have hstep : ∀ c : Fin M → (Fin K → Bool), avgBlockError delayBSC (C c) ≤
        ((M : ℝ)⁻¹) * ∑ w : Fin M, ∑ w' ∈ Finset.univ.erase w, ∑ y : Fin K → Bool,
          ∏ j : Fin K, bhattFactor (c w j) (c w' j) (y j) := fun c ↦ by
      rw [avgBlockError_def, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ hcw c w) (by positivity)
    refine (Finset.sum_le_sum fun c _ ↦ hstep c).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner_w : ∀ w : Fin M,
        (∑ c : Fin M → (Fin K → Bool), ∑ w' ∈ Finset.univ.erase w, ∑ y : Fin K → Bool,
            ∏ j : Fin K, bhattFactor (c w j) (c w' j) (y j)) =
          (Fintype.card (Fin M → (Fin K → Bool)) : ℝ) *
            ((M - 1 : ℝ) * ((1 + 200 / 10001 : ℝ) / 2) ^ K) := fun w ↦ by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun w' hw' ↦
          prod_bhattFactor_avg K M w w' (Finset.ne_of_mem_erase hw').symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (NeZero.pos M), Nat.cast_one]
      ring
    simp_rw [hinner_w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne M)), one_mul]
  have hex_c : ∃ c : Fin M → (Fin K → Bool),
      avgBlockError delayBSC (C c) ≤ (M - 1 : ℝ) * ((1 + 200 / 10001 : ℝ) / 2) ^ K := by
    by_contra hnot; push Not at hnot
    have hgt := Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty (α := Fin M → Fin K → Bool)) fun c _ ↦ hnot c
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hgt; linarith
  obtain ⟨c, hc⟩ := hex_c
  have hbound : (M - 1 : ℝ) * ((1 + 200 / 10001 : ℝ) / 2) ^ K ≤ 2 * (3 / 5 : ℝ) ^ n := by
    have hMle : (M : ℝ) - 1 ≤ (2 : ℝ) * 8 ^ n := by
      have : (M : ℝ) = 2 * (8 : ℝ) ^ n := by
        dsimp only [M]; push_cast; rw [pow_add, pow_one, mul_comm, pow_mul]; norm_num
      linarith
    have hpow : 8 ^ n * ((1 + 200 / 10001 : ℝ) / 2) ^ (4 * n) =
        (8 * ((1 + 200 / 10001 : ℝ) / 2) ^ 4) ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm 4 n]
    have hrhs : (2 : ℝ) * 8 ^ n * ((1 + 200 / 10001 : ℝ) / 2) ^ (4 * n) ≤
        2 * (3 / 5 : ℝ) ^ n := by
      rw [mul_assoc, hpow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by norm_num) n) (by norm_num)
    exact (mul_le_mul_of_nonneg_right hMle (by positivity)).trans hrhs
  refine ⟨codebookVLC c (mlCodebookDecoder c), ?_, ?_, ?_⟩
  · exact vlc_errorProb_pos_of_two_le
      (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))) _
  · rw [codebookVLC_errorProb_eq]; exact hc.trans hbound
  · rw [codebookVLC_expectedStopTime]; push_cast; ring

end BhattacharyyaBound

end Papers.arxiv_2202_09933

end
