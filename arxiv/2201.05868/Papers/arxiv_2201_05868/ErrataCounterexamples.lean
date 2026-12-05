module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan Wan, L. Jeff Hong, "Large-Scale
   Inventory Optimization: A Recurrent-Neural-Networks-Inspired Simulation Approach",
   arXiv:2201.05868v1, https://arxiv.org/abs/2201.05868. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05868.SimulationModel
public import Papers.arxiv_2201_05868.GradientIPA
public import Papers.arxiv_2201_05868.GradientBP
public import Papers.arxiv_2201_05868.Complexity
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Discrepancies in `arXiv:2201.05868v1`

Genuine-carrier Bill-of-Materials (BOM) networks and multi-period inventory trajectories verifying
each mathematical erratum in `README.md#formalization-notes` for Tan Wan and L. Jeff Hong,
*Large-Scale Inventory Optimization: A Recurrent-Neural-Networks-Inspired Simulation Approach*
(`arXiv:2201.05868v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2201_05868

open Asymptotics BigOperators Filter Matrix

private lemma bomWalk_lt_of_strictUpper {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hup : ∀ i j : Fin n, 0 < A i j → i.1 < j.1) :
    ∀ {r : ℕ} {i j : Fin n}, BomWalk A (r + 1) i j → i.1 < j.1
  | 0, _, _, .cons hik (.nil _) => hup _ _ hik
  | _ + 1, _, _, .cons hik w => (hup _ _ hik).trans (bomWalk_lt_of_strictUpper hup w)

private lemma isAcyclicBom_of_strictUpper {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hup : ∀ i j : Fin n, 0 < A i j → i.1 < j.1) : IsAcyclicBom A :=
  (isAcyclicBom_iff A).mpr fun _ i ↦ ⟨fun w ↦ Nat.lt_irrefl i.1 (bomWalk_lt_of_strictUpper hup w)⟩

private lemma simStep_fields {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (iInit : Fin n → ℝ)
    (dOut : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) (h p : Fin n → ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    let prev := tensorizedSimRun A iInit dOut leadTime h p s t
    let cur := tensorizedSimRun A iInit dOut leadTime h p s (t + 1)
    cur.ip = prev.ip + prev.ord - (prev.ord ᵥ* Aᵀ) - effDemand dOut t ∧
      cur.ord = iterOrderVec A cur.ip (dOut (t + 1)) s.ofLp (bomLayerCount A - 1) ∧
      cur.iTemp = prev.inv + prev.arrivals (t + 1) - prev.bOut - dOut (t + 1) ∧
      cur.i0 = (fun i ↦ max 0 (cur.iTemp i)) ∧ cur.bOut = (fun i ↦ -min 0 (cur.iTemp i)) ∧
      cur.iNeed = (cur.ord + prev.ordBacklog) ᵥ* Aᵀ ∧ cur.fill = fillRateVec cur.i0 cur.iNeed ∧
      cur.prod = prodQtyVec A cur.fill cur.ord prev.ordBacklog ∧
      cur.ordBacklog = cur.ord + prev.ordBacklog - cur.prod ∧
      cur.inv = cur.i0 - (cur.prod ᵥ* Aᵀ) ∧
      cur.arrivals = (fun τ i ↦ prev.arrivals τ i +
        if τ = t + 1 + leadTime (t + 1) i then shippedQtyVec A cur.ord cur.prod i else 0) := by
  dsimp only; rw [tensorizedSimRun_succ, tensorizedSimStep_def]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Item 1: Transposed BOM Index in Equation (`eq.Mti`, `main.tex:230`) -/

/-- Three-item serial BOM network `0 → 1 → 2` (`A_{0,1} = 1`, `A_{1,2} = 1`, `0` elsewhere). -/
def chainBom3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0
@[simp] theorem chainBom3_apply (i j : Fin 3) :
    chainBom3 i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0 := by rfl
/-- All entries of `chainBom3` are non-negative. -/
theorem chainBom3_nonneg (i j : Fin 3) : 0 ≤ chainBom3 i j := by
  rw [chainBom3_apply]; split_ifs <;> norm_num
/-- The three-item serial BOM `chainBom3` is acyclic. -/
theorem chainBom3_isAcyclicBom : IsAcyclicBom chainBom3 :=
  isAcyclicBom_of_strictUpper fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢

/-- Counterexample for Equation (`eq.Mti`, `main.tex:230`): on `chainBom3` (`0 → 1 → 2`), literal
downstream indexing (`a_{i,j} ≠ 0`) assigns item `1` item `2`'s fill rate `1` instead of upstream
item `0`'s fill rate `0`, yielding ending inventory `-1 < 0` on item `0`, whereas Algorithm 1's
upstream-indexed `prodQtyVec` (`a_{j,i} ≠ 0`, `main.tex:413`) keeps all inventories `≥ 0`. -/
theorem errata_eq4_downstream_index_negative_inventory :
    let i0 : Fin 3 → ℝ := ![0, 2, 2]; let ord : Fin 3 → ℝ := ![1, 1, 1]
    let obPrev : Fin 3 → ℝ := ![0, 0, 0]; let iNeed : Fin 3 → ℝ := (ord + obPrev) ᵥ* chainBom3ᵀ
    let r : Fin 3 → ℝ := fillRateVec i0 iNeed
    (∀ i j, 0 ≤ chainBom3 i j) ∧ IsAcyclicBom chainBom3 ∧
      prodQtyVecDownstreamLiteral chainBom3 r ord obPrev 1 = 1 ∧
      i0 0 - (prodQtyVecDownstreamLiteral chainBom3 r ord obPrev ᵥ* chainBom3ᵀ) 0 = -1 ∧
      i0 0 - (prodQtyVecDownstreamLiteral chainBom3 r ord obPrev ᵥ* chainBom3ᵀ) 0 < 0 ∧
      (∀ i : Fin 3, 0 ≤ i0 i - (prodQtyVec chainBom3 r ord obPrev ᵥ* chainBom3ᵀ) i) := by
  dsimp only
  set i0 : Fin 3 → ℝ := ![0, 2, 2]; set ord : Fin 3 → ℝ := ![1, 1, 1]
  set obPrev : Fin 3 → ℝ := ![0, 0, 0]; set iNeed : Fin 3 → ℝ := (ord + obPrev) ᵥ* chainBom3ᵀ
  have hiN : iNeed 0 = 1 ∧ iNeed 1 = 1 ∧ iNeed 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [iNeed, Matrix.vecMul, dotProduct, ord, obPrev]
  have hr0 : fillRateScalar (i0 0) (iNeed 0) = 0 := by
    rw [hiN.1, fillRateScalar_of_pos _ (by norm_num)]; norm_num [i0]
  have hr1 : fillRateScalar (i0 1) (iNeed 1) = 1 := by
    rw [hiN.2.1, fillRateScalar_of_pos _ (by norm_num)]; norm_num [i0]
  have hr2 : fillRateScalar (i0 2) (iNeed 2) = 1 := by
    rw [hiN.2.2, fillRateScalar_of_nonpos _ le_rfl]
  have hdown1 : downstreamItems chainBom3 1 = {2} := by
    ext j; rw [mem_downstreamItems_iff, Finset.mem_singleton]; fin_cases j <;> simp
  have hmlit1 :
      prodQtyVecDownstreamLiteral chainBom3 (fillRateVec i0 iNeed) ord obPrev 1 = 1 := by
    rw [prodQtyVecDownstreamLiteral_of_nonempty _ _ _ _ (by simp [hdown1])]
    simp [hdown1, hr2, ord, obPrev]
  have hinv_lit : i0 0 - (prodQtyVecDownstreamLiteral chainBom3
      (fillRateVec i0 iNeed) ord obPrev ᵥ* chainBom3ᵀ) 0 = -1 := by
    simp [Matrix.vecMul, dotProduct, hmlit1, i0]
  have hm0 : prodQtyVec chainBom3 (fillRateVec i0 iNeed) ord obPrev 0 = 0 :=
    prodQtyVec_of_isRawMaterial _ _ _ _
      ((isRawMaterial_iff _ _).mpr fun j ↦ by fin_cases j <;> rfl)
  have hup1 : upstreamItems chainBom3 1 = {0} := by
    ext j; rw [mem_upstreamItems_iff, Finset.mem_singleton]; fin_cases j <;> simp
  have hup2 : upstreamItems chainBom3 2 = {1} := by
    ext j; rw [mem_upstreamItems_iff, Finset.mem_singleton]; fin_cases j <;> simp
  have hm1 : prodQtyVec chainBom3 (fillRateVec i0 iNeed) ord obPrev 1 = 0 := by
    have hne : (upstreamItems chainBom3 1).Nonempty := by simp [hup1]
    rw [prodQtyVec_of_isProductionItem _ _ _ _ ((upstreamItems_nonempty_iff _ _).mp hne),
      minUpstreamFillRate_of_nonempty _ _ hne]; simp [hup1, hr0]
  have hm2 : prodQtyVec chainBom3 (fillRateVec i0 iNeed) ord obPrev 2 = 1 := by
    have hne : (upstreamItems chainBom3 2).Nonempty := by simp [hup2]
    rw [prodQtyVec_of_isProductionItem _ _ _ _ ((upstreamItems_nonempty_iff _ _).mp hne),
      minUpstreamFillRate_of_nonempty _ _ hne]; simp [hup2, hr1, ord, obPrev]
  refine ⟨chainBom3_nonneg, chainBom3_isAcyclicBom, hmlit1, hinv_lit, by linarith, fun i ↦ ?_⟩
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply, hm0, hm1, hm2]
  fin_cases i <;> norm_num [i0]

/-! ### Item 2: Unsigned Need Derivative in Algorithm 3 (`main.tex:548`) & Crossing Lead Times -/

/-- Two-item serial BOM network `0 → 1` (`A_{0,1} = 1`, `0` elsewhere). -/
def twoStageBom : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
@[simp] theorem twoStageBom_apply (i j : Fin 2) :
    twoStageBom i j = if i = 0 ∧ j = 1 then 1 else 0 := by rfl
/-- All entries of `twoStageBom` are non-negative. -/
theorem twoStageBom_nonneg (i j : Fin 2) : 0 ≤ twoStageBom i j := by
  rw [twoStageBom_apply]; split_ifs <;> norm_num
/-- The two-item BOM `twoStageBom` is acyclic. -/
theorem twoStageBom_isAcyclicBom : IsAcyclicBom twoStageBom :=
  isAcyclicBom_of_strictUpper fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢
/-- The BOM layer count of `twoStageBom` is `2`. -/
theorem twoStageBom_bomLayerCount : bomLayerCount twoStageBom = 2 := by
  have hle := bomLayerCount_le_card (by omega) twoStageBom_nonneg twoStageBom_isAcyclicBom
  have hge : 1 ≤ sSup {r : ℕ | ∃ i j : Fin 2, 0 < (twoStageBom ^ r) i j} :=
    le_csSup (bddAbove_posPowSet_of_isAcyclicBom twoStageBom_nonneg twoStageBom_isAcyclicBom)
      ⟨0, 1, by simp [pow_one]⟩
  rw [bomLayerCount_def] at hle ⊢; omega

/-- Outside demand schedule (`dOut 1 = ![0, 1]`, `dOut 2 = ![1, 10]`, and `0` otherwise). -/
def twoStageDemand (t : ℕ) : Fin 2 → ℝ :=
  if t = 1 then ![0, 1] else if t = 2 then ![1, 10] else 0
@[simp] theorem twoStageDemand_apply (t : ℕ) (i : Fin 2) :
    twoStageDemand t i = (if t = 1 then ![0, 1] else if t = 2 then ![1, 10] else 0) i := by rfl
@[simp] theorem twoStageDemand_one : twoStageDemand 1 = ![0, 1] := by rfl
@[simp] theorem twoStageDemand_two : twoStageDemand 2 = ![1, 10] := by rfl

section TwoStage
private def twoStageS : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 4]
@[simp] private lemma twoStageS_ofLp : twoStageS.ofLp = ![5, 4] := rfl
@[simp] private lemma twoStageS_apply (i : Fin 2) : twoStageS i = (![5, 4] : Fin 2 → ℝ) i := rfl
local notation "sim2" =>
  tensorizedSimRun twoStageBom ![2, 0] twoStageDemand (fun _ _ ↦ 1) 0 ![0, 1] twoStageS
local notation "ipa2" =>
  ipaRun twoStageBom ![2, 0] twoStageDemand (fun _ _ ↦ 1) 0 ![0, 1] twoStageS
local notation "tapeLit" =>
  bpPart1Literal twoStageBom ![2, 0] twoStageDemand (fun _ _ ↦ 1) 0 ![0, 1] twoStageS
private lemma vecMul_twoStage_tr (v : Fin 2 → ℝ) : v ᵥ* twoStageBomᵀ = ![v 1, 0] := by
  ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct]
private lemma vecMul_twoStage (v : Fin 2 → ℝ) : v ᵥ* twoStageBom = ![0, v 0] := by
  ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct]
private lemma twoStage_up1_eq : upstreamItems twoStageBom 1 = {0} := by
  ext j; rw [mem_upstreamItems_iff, Finset.mem_singleton]; fin_cases j <;> simp
private lemma twoStage_raw0 : IsRawMaterial twoStageBom 0 :=
  (isRawMaterial_iff _ _).mpr fun j ↦ by fin_cases j <;> simp

private lemma ipaStep_fields (t : ℕ) :
    let ps := sim2 t; let cs := sim2 (t + 1); let pi := ipa2 t; let ci := ipa2 (t + 1)
    ci.dO = iterOrderJacobian twoStageBom cs.ip (twoStageDemand (t + 1)) twoStageS.ofLp
        (pi.dIP + pi.dO - twoStageBom * pi.dO) (bomLayerCount twoStageBom - 1) ∧
      ci.dBOut = diagNegIndLeZero cs.iTemp * (pi.dI + pi.dP (t + 1) - pi.dBOut) ∧
      ci.dM = (Matrix.of fun i m ↦ by
        classical exact if (upstreamItems twoStageBom i).Nonempty then
          (cs.ord i + ps.ordBacklog i) * (minFillIndicatorVec twoStageBom cs.fill i ᵥ*
            (diagFillDerivI0 cs.i0 cs.iNeed *
              (diagIndGtZero cs.iTemp * (pi.dI + pi.dP (t + 1) - pi.dBOut)) +
              diagFillDerivINeed cs.i0 cs.iNeed * (twoStageBom * (ci.dO + pi.dOB)))) m +
            minUpstreamFillRate twoStageBom cs.fill i * (ci.dO i m + pi.dOB i m) else 0) ∧
      ci.dP = (fun τ ↦ pi.dP τ + Matrix.of fun i m ↦ if τ = t + 1 + 1 then
        (by classical
          exact if (upstreamItems twoStageBom i).Nonempty then ci.dM i m else ci.dO i m)
        else 0) ∧
      ci.dI = diagIndGtZero cs.iTemp * (pi.dI + pi.dP (t + 1) - pi.dBOut) - twoStageBom * ci.dM ∧
      ci.dCSum = pi.dCSum + (0 ᵥ* ci.dI + ![0, 1] ᵥ* ci.dBOut) := by
  dsimp only; rw [ipaRun_succ, ipaStep_def]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma twoStage_sim_trace :
    (sim2 1).ip = ![2, 0] ∧
      iterOrderVec twoStageBom (sim2 1).ip (twoStageDemand 1) twoStageS.ofLp 0 = ![3, 5] ∧
      (sim2 1).ord = ![8, 5] ∧ (sim2 1).iTemp = ![2, -1] ∧ (sim2 1).i0 = ![2, 0] ∧
      (sim2 1).iNeed = ![5, 0] ∧ (sim2 1).fill = ![2 / 5, 1] ∧ (sim2 1).prod = ![0, 2] ∧
      (sim2 2).ip = ![5, 4] ∧
      iterOrderVec twoStageBom (sim2 2).ip (twoStageDemand 2) twoStageS.ofLp 0 = ![1, 10] ∧
      (sim2 2).iTemp = ![7, -9] ∧ (sim2 2).i0 = ![7, 0] ∧ (sim2 2).iNeed = ![13, 0] := by
  have hinner : bomLayerCount twoStageBom - 1 = 1 := by rw [twoStageBom_bomLayerCount]
  obtain ⟨f1_ip, f1_ord, f1_it, f1_i0, f1_bo, f1_in, f1_fl, f1_pr, f1_ob, f1_iv, f1_ar⟩ :=
    simStep_fields twoStageBom ![2, 0] twoStageDemand (fun _ _ ↦ 1) 0 ![0, 1] twoStageS 0
  obtain ⟨f2_ip, f2_ord, f2_it, f2_i0, _, f2_in, _, _, _, _, _⟩ :=
    simStep_fields twoStageBom ![2, 0] twoStageDemand (fun _ _ ↦ 1) 0 ![0, 1] twoStageS 1
  have hip1 : (sim2 1).ip = ![2, 0] := by rw [f1_ip]; ext i; fin_cases i <;> simp
  have ho1_0 : iterOrderVec twoStageBom (sim2 1).ip (twoStageDemand 1) twoStageS.ofLp 0 =
      ![3, 5] := by
    ext i; rw [iterOrderVec_zero, initialOrderVec_apply, hip1]; fin_cases i <;> norm_num
  have ho1 : (sim2 1).ord = ![8, 5] := by
    rw [f1_ord, hinner, iterOrderVec_succ, ho1_0, hip1]
    ext i; rw [baseStockOrderMap_apply, vecMul_twoStage_tr]; fin_cases i <;> norm_num
  have hitemp1 : (sim2 1).iTemp = ![2, -1] := by rw [f1_it]; ext i; fin_cases i <;> simp
  have hi0_1 : (sim2 1).i0 = ![2, 0] := by rw [f1_i0, hitemp1]; ext i; fin_cases i <;> norm_num
  have hbOut1 : (sim2 1).bOut = ![0, 1] := by rw [f1_bo, hitemp1]; ext i; fin_cases i <;> norm_num
  have hineed1 : (sim2 1).iNeed = ![5, 0] := by
    rw [f1_in, ho1, tensorizedSimRun_zero, initPeriodVariables_ordBacklog, add_zero,
      vecMul_twoStage_tr]; norm_num
  have hfill1 : (sim2 1).fill = ![2 / 5, 1] := by
    rw [f1_fl, hi0_1, hineed1]; ext i; fin_cases i <;> norm_num [fillRateScalar_def]
  have hprod1 : (sim2 1).prod = ![0, 2] := by
    rw [f1_pr, hfill1, ho1, tensorizedSimRun_zero, initPeriodVariables_ordBacklog]; ext i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp [prodQtyVec_of_isRawMaterial _ _ _ _ twoStage_raw0]
    · have hne : (upstreamItems twoStageBom 1).Nonempty := by simp [twoStage_up1_eq]
      rw [prodQtyVec_of_isProductionItem _ _ _ _ ((upstreamItems_nonempty_iff _ _).mp hne),
        minUpstreamFillRate_of_nonempty _ _ hne]; simp [twoStage_up1_eq]
  have hob1 : (sim2 1).ordBacklog = ![8, 3] := by
    rw [f1_ob, ho1, tensorizedSimRun_zero, initPeriodVariables_ordBacklog, add_zero, hprod1]
    ext i; fin_cases i <;> norm_num
  have hinv1 : (sim2 1).inv = ![0, 0] := by
    rw [f1_iv, hi0_1, hprod1, vecMul_twoStage_tr]; ext i; fin_cases i <;> norm_num
  have harr1 : (sim2 1).arrivals 2 = ![8, 2] := by
    ext i; rw [congr_fun (congr_fun f1_ar 2) i, tensorizedSimRun_zero,
      initPeriodVariables_arrivals, ho1, hprod1]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp [shippedQtyVec_of_isRawMaterial _ _ _ twoStage_raw0]
    · have hp1 : IsProductionItem twoStageBom 1 :=
        (upstreamItems_nonempty_iff _ _).mp (by simp [twoStage_up1_eq])
      simp [shippedQtyVec_of_isProductionItem _ _ _ hp1]
  have hip2 : (sim2 2).ip = ![5, 4] := by
    rw [f2_ip, hip1, ho1, vecMul_twoStage_tr]; ext i; fin_cases i <;> norm_num
  have ho2_0 : iterOrderVec twoStageBom (sim2 2).ip (twoStageDemand 2) twoStageS.ofLp 0 =
      ![1, 10] := by
    ext i; rw [iterOrderVec_zero, initialOrderVec_apply, hip2]; fin_cases i <;> norm_num
  have ho2 : (sim2 2).ord = ![11, 10] := by
    rw [f2_ord, hinner, iterOrderVec_succ, ho2_0, hip2]
    ext i; rw [baseStockOrderMap_apply, vecMul_twoStage_tr]; fin_cases i <;> norm_num
  have hitemp2 : (sim2 2).iTemp = ![7, -9] := by
    rw [f2_it, hinv1, harr1, hbOut1]; ext i; fin_cases i <;> norm_num
  have hi0_2 : (sim2 2).i0 = ![7, 0] := by rw [f2_i0, hitemp2]; ext i; fin_cases i <;> norm_num
  have hineed2 : (sim2 2).iNeed = ![13, 0] := by
    rw [f2_in, ho2, hob1, vecMul_twoStage_tr]; ext i; fin_cases i <;> norm_num
  exact ⟨hip1, ho1_0, ho1, hitemp1, hi0_1, hineed1, hfill1, hprod1, hip2, ho2_0, hitemp2,
    hi0_2, hineed2⟩

private lemma twoStage_isNonDegenerate :
    IsNonDegenerateSamplePath twoStageBom ![2, 0] twoStageDemand (fun _ _ ↦ 1) 0 ![0, 1] 2
      twoStageS := by
  obtain ⟨hip1, ho1_0, _, hitemp1, hi0_1, hineed1, _, _, hip2, ho2_0, hitemp2, hi0_2, hineed2⟩ :=
    twoStage_sim_trace
  rw [isNonDegenerateSamplePath_iff]; intro t ht1 ht2
  have hlt : bomLayerCount twoStageBom - 1 = 1 := by rw [twoStageBom_bomLayerCount]
  have hpu (r : Fin 2 → ℝ) (i : Fin 2) (hi : IsProductionItem twoStageBom i) :
      ∃ jStar ∈ upstreamItems twoStageBom i,
        ∀ j ∈ upstreamItems twoStageBom i, j ≠ jStar → r jStar < r j := by
    fin_cases i
    · rw [isProductionItem_iff] at hi; obtain ⟨j, hj⟩ := hi; fin_cases j <;> simp at hj
    · exact ⟨0, by simp [twoStage_up1_eq], fun j hj hne ↦ by simp [twoStage_up1_eq] at hj; omega⟩
  interval_cases t <;>
    refine ⟨fun i ↦ ?_, fun k hk i ↦ ?_, fun i ↦ ?_, fun j hj ↦ ?_, fun i hi _ ↦ hpu _ i hi⟩
  · rw [hip1]; fin_cases i <;> norm_num
  · rw [hlt] at hk; obtain rfl : k = 0 := by omega
    rw [ho1_0, hip1, vecMul_twoStage_tr]; fin_cases i <;> norm_num
  · rw [hitemp1]; fin_cases i <;> norm_num
  · rw [hineed1] at hj; rw [hi0_1, hineed1]; fin_cases j <;> [norm_num; norm_num at hj]
  · rw [hip2]; fin_cases i <;> norm_num
  · rw [hlt] at hk; obtain rfl : k = 0 := by omega
    rw [ho2_0, hip2, vecMul_twoStage_tr]; fin_cases i <;> norm_num
  · rw [hitemp2]; fin_cases i <;> norm_num
  · rw [hineed2] at hj; rw [hi0_2, hineed2]; fin_cases j <;> [norm_num; norm_num at hj]

private lemma twoStage_ipaGradient_eq_zero :
    ipaGradient twoStageBom ![2, 0] twoStageDemand (fun _ _ ↦ 1) 0 ![0, 1] 2 twoStageS = 0 := by
  obtain ⟨hip1, ho1_0, ho1, _, hi0_1, hineed1, hfill1, _, _, _, hitemp2, _, _⟩ :=
    twoStage_sim_trace
  obtain ⟨i1_dO, i1_dB, i1_dM, i1_dP, i1_dI, i1_dCS⟩ := ipaStep_fields 0
  obtain ⟨_, i2_dB, _, _, _, i2_dCS⟩ := ipaStep_fields 1
  have hinner : bomLayerCount twoStageBom - 1 = 1 := by rw [twoStageBom_bomLayerCount]
  have hdO1 : (ipa2 1).dO = !![1, 1; 0, 1] := by
    have h0 : iterOrderVec twoStageBom ![2, 0] (twoStageDemand 1) twoStageS.ofLp 0 = ![3, 5] := by
      rwa [← hip1]
    rw [i1_dO, hinner, hip1, ipaRun_zero, initIPAVariables_dIP, initIPAVariables_dO, add_zero,
      Matrix.mul_zero, sub_zero, iterOrderJacobian_succ, iterOrderJacobian_zero, h0,
      vecMul_twoStage_tr]
    ext i m; simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply,
      Fin.sum_univ_two]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl <;>
      norm_num [diagNegIndLtZero_apply_same, diagNegIndLtZero_apply_of_ne]
  have hdB1 : (ipa2 1).dBOut = 0 := by rw [i1_dB]; simp
  have hdM1 : (ipa2 1).dM = 0 := by
    rw [i1_dM, hdO1, ho1, hi0_1, hineed1, hfill1]
    ext i m; rw [Matrix.of_apply, Matrix.zero_apply]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp
    · have hne : (upstreamItems twoStageBom 1).Nonempty := by simp [twoStage_up1_eq]
      have hk : minUpstreamFillRate twoStageBom ![2 / 5, 1] 1 = 2 / 5 := by
        rw [minUpstreamFillRate_of_nonempty _ _ hne]; simp [twoStage_up1_eq]
      simp only [hne, ↓reduceIte, tensorizedSimRun_zero, initPeriodVariables_ordBacklog,
        ipaRun_zero, initIPAVariables_dI, initIPAVariables_dP, initIPAVariables_dBOut,
        initIPAVariables_dOB, hk, Pi.zero_apply, Matrix.zero_apply, add_zero, sub_zero,
        Matrix.mul_zero, zero_add]
      rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl <;>
        norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
          minFillIndicatorVec_apply, hk, diagFillDerivINeed_apply_same,
          diagFillDerivINeed_apply_of_ne]
  have hdI1 : (ipa2 1).dI = 0 := by rw [i1_dI, hdM1]; simp
  have hdC1 : (ipa2 1).dCSum = 0 := by rw [i1_dCS, hdI1, hdB1]; simp
  have hdP1_1 (m : Fin 2) : (ipa2 1).dP 2 1 m = 0 := by
    rw [congr_fun (congr_fun (congr_fun i1_dP 2) 1) m, hdM1]; simp
  have hdB2 : (ipa2 2).dBOut = 0 := by
    rw [i2_dB, hitemp2, hdI1, hdB1, zero_add, sub_zero]
    ext i m; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl <;>
      (simp only [hdP1_1]; norm_num [diagNegIndLeZero_apply_same, diagNegIndLeZero_apply_of_ne])
  rw [ipaGradient_def, i2_dCS, hdC1, hdB2]; simp

private lemma twoStage_bpGradientLiteral_one :
    bpGradientLiteral twoStageBom ![2, 0] twoStageDemand (fun _ _ ↦ 1) 0 ![0, 1] 2 twoStageS 1 =
      -4 / 5 := by
  obtain ⟨hip1, ho1_0, ho1, _, hi0_1, hineed1, hfill1, hprod1, _, _, hitemp2, _, _⟩ :=
    twoStage_sim_trace
  have hinner : bomLayerCount twoStageBom - 1 = 1 := by rw [twoStageBom_bomLayerCount]
  have hstk1 : (tapeLit 1).stack1 =
      [diagNegIndLtZero (![2, 0] - twoStageDemand 1 - ![5, 0] - twoStageS.ofLp),
       diagNegIndLtZero (![2, 0] - twoStageDemand 1 - twoStageS.ofLp)] := by
    rw [bpPart1Literal_succ, bpPart1StepAux_def]; dsimp only
    rw [hinner, periodOrderStackPushes_succ, periodOrderStackPushes_zero, ho1_0, hip1,
      vecMul_twoStage_tr]; simp
  have hstk2 : (tapeLit 2).stack1 =
      periodOrderStackPushes twoStageBom (sim2 2).ip (twoStageDemand 2) twoStageS.ofLp 1 ++
        (tapeLit 1).stack1 := by
    rw [bpPart1Literal_succ, bpPart1StepAux_def]; dsimp only; rw [hinner]
  have hdB2 : (tapeLit 2).dBOut_dITemp 2 = diagNegIndLeZero ![7, -9] := by
    rw [bpPart1Literal_succ, bpPart1StepAux_def, hitemp2]; simp
  have harr2 : (tapeLit 2).procArrivals 2 = [(0, 1)] ∧ (tapeLit 2).prodArrivals 2 = [(1, 1)] := by
    rw [bpPart1Literal_succ, bpPart1StepAux_def, bpPart1Literal_succ, bpPart1StepAux_def]
    dsimp only; rw [ho1, hprod1]; constructor <;> simp [List.finRange_succ]
  let adj1 :=
    bpPart2Step twoStageBom 1 0 ![0, 1] (tapeLit 2) 2 (initBPAdjointVariables (tapeLit 2).stack1)
  have hadj1 : adj1.stack1 = (tapeLit 1).stack1 ∧ adj1.gITempNext = ![0, -1] ∧
      adj1.gIP = 0 ∧ adj1.gS = 0 ∧ adj1.gOB = 0 ∧ adj1.gO 1 = 0 ∧ adj1.gM 1 = ![0, -1] := by
    have hdef : adj1 = _ := bpPart2Step_def twoStageBom 1 0 ![0, 1] (tapeLit 2) 2
      (initBPAdjointVariables (tapeLit 2).stack1)
    have hgIT2 : (![0, 1] : Fin 2 → ℝ) ᵥ* diagNegIndLeZero ![7, -9] = ![0, -1] := by
      ext m; rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl <;>
        norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          diagNegIndLeZero_apply_same, diagNegIndLeZero_apply_of_ne]
    have hfold0 (l : List (Fin 2)) : l.foldl (fun (acc : Fin 2 → ℝ) _ ↦ acc) 0 = 0 := by
      induction l <;> simp [*]
    rw [hdef]; dsimp only
    simp only [initBPAdjointVariables_gITempNext, initBPAdjointVariables_gM,
      initBPAdjointVariables_gOB, initBPAdjointVariables_gO, initBPAdjointVariables_gIP,
      initBPAdjointVariables_gS, initBPAdjointVariables_stack1, Pi.zero_apply, add_zero, zero_add,
      sub_zero, Matrix.zero_vecMul, zero_smul, hfold0, hdB2, hgIT2, hstk2,
      periodOrderStackPushes_succ, periodOrderStackPushes_zero, bpInnerOrderLoop_succ,
      bpInnerOrderLoop_zero, List.cons_append, List.headD_cons, List.tail_cons, neg_zero, harr2.1,
      harr2.2, List.foldl_cons, List.foldl_nil]
    refine ⟨rfl, trivial, trivial, trivial, trivial, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp)
  have hk : minUpstreamFillRate twoStageBom ![2 / 5, 1] 1 = 2 / 5 := by
    rw [minUpstreamFillRate_of_nonempty _ _ (by simp [twoStage_up1_eq])]; simp [twoStage_up1_eq]
  obtain ⟨hact1, hkVal1, hdMdr1, hdrNeed1⟩ : (tapeLit 2).activeProdItems 1 = [1] ∧
      (tapeLit 2).kVal 1 = ![0, 2 / 5] ∧ (tapeLit 2).dM_dr 1 1 = ![5, 0] ∧
      (tapeLit 2).dr_dINeed 1 = diagFillDerivINeedLiteral ![2, 0] ![5, 0] := by
    have ht : (tapeLit 2).activeProdItems 1 = (tapeLit 1).activeProdItems 1 ∧
        (tapeLit 2).kVal 1 = (tapeLit 1).kVal 1 ∧ (tapeLit 2).dM_dr 1 = (tapeLit 1).dM_dr 1 ∧
        (tapeLit 2).dr_dINeed 1 = (tapeLit 1).dr_dINeed 1 := by
      rw [bpPart1Literal_succ, bpPart1StepAux_def]; dsimp only; simp
    rw [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, bpPart1Literal_succ, bpPart1StepAux_def]; dsimp only
    simp only [Function.update_self, hprod1, ho1, hfill1, hi0_1, hineed1]
    refine ⟨by simp [List.finRange_succ], ?_, ?_, trivial⟩
    · ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [hk]
    · ext j; rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
        simp [minFillIndicatorVec_apply, hk]
  have hvd : (![0, -1] : Fin 2 → ℝ) ᵥ* diagonal ![0, 2 / 5] = ![0, -(2 / 5)] := by
    ext i; fin_cases i <;> simp [Matrix.vecMul_diagonal]
  rw [bpGradientLiteral_def]; dsimp only; rw [hinner, bpPart2_succ, bpPart2_succ, bpPart2_zero]
  change (bpPart2Step twoStageBom 1 0 ![0, 1] (tapeLit 2) 1 adj1).gS 1 = -4 / 5
  rw [bpPart2Step_def]; dsimp only
  rw [hadj1.1, hstk1, hadj1.2.1, hadj1.2.2.1, hadj1.2.2.2.1, hadj1.2.2.2.2.1, hadj1.2.2.2.2.2.1,
    hadj1.2.2.2.2.2.2, hact1, hkVal1, hdrNeed1]
  simp only [zero_add, sub_zero, List.foldl_cons, List.foldl_nil, hdMdr1, bpInnerOrderLoop_succ,
    bpInnerOrderLoop_zero, List.headD_cons, List.tail_cons, Matrix.zero_vecMul, vecMul_twoStage]
  simp [hvd, Matrix.vecMul, dotProduct, Fin.sum_univ_two, diagFillDerivINeedLiteral_apply_same,
    diagFillDerivINeedLiteral_apply_of_ne, diagNegIndLtZero_apply_same,
    diagNegIndLtZero_apply_of_ne]
  norm_num
end TwoStage

/-- Counterexample for Algorithm 3 (`alg:bp-part1`, `main.tex:548`): on `twoStageBom` (`0 → 1`)
at `s = WithLp.toLp 2 ![5, 4]` with unit lead times and a non-degenerate sample path,
`ipaGradient`, sign-repaired `bpGradient`, and `gradient (cumulativeCost ...)` all equal `0`,
while `bpGradientLiteral` (unsigned `∂r_t / ∂I_t^{need}`) evaluates to `-4 / 5` on item `1`. -/
theorem errata_alg3_unsigned_need_deriv_wrong_gradient :
    let iInit : Fin 2 → ℝ := ![2, 0]; let leadTime : ℕ → Fin 2 → ℕ := fun _ _ ↦ 1
    let h : Fin 2 → ℝ := 0; let p : Fin 2 → ℝ := ![0, 1]
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 4]
    (∀ i j, 0 ≤ twoStageBom i j) ∧ IsAcyclicBom twoStageBom ∧ bomLayerCount twoStageBom = 2 ∧
      NonCrossingLeadTimes 2 leadTime ∧
      IsNonDegenerateSamplePath twoStageBom iInit twoStageDemand leadTime h p 2 s ∧
      ipaGradient twoStageBom iInit twoStageDemand leadTime h p 2 s = 0 ∧
      bpGradient twoStageBom iInit twoStageDemand leadTime h p 2 s = 0 ∧
      gradient (cumulativeCost twoStageBom iInit twoStageDemand leadTime h p 2) s = 0 ∧
      bpGradientLiteral twoStageBom iInit twoStageDemand leadTime h p 2 s 1 = -4 / 5 ∧
      bpGradientLiteral twoStageBom iInit twoStageDemand leadTime h p 2 s ≠
        ipaGradient twoStageBom iInit twoStageDemand leadTime h p 2 s ∧
      WithLp.toLp 2 (bpGradientLiteral twoStageBom iInit twoStageDemand leadTime h p 2 s) ≠
        gradient (cumulativeCost twoStageBom iInit twoStageDemand leadTime h p 2) s := by
  dsimp only
  have hs : (WithLp.toLp 2 (![5, 4] : Fin 2 → ℝ)) = twoStageS := rfl
  rw [hs]
  have hnd := twoStage_isNonDegenerate; have hipa := twoStage_ipaGradient_eq_zero
  have hlit := twoStage_bpGradientLiteral_one
  have hbp : bpGradient twoStageBom ![2, 0] twoStageDemand (fun _ _ ↦ 1) 0 ![0, 1] 2
      twoStageS = 0 := by
    rw [bpGradient_eq_ipaGradient _ twoStageBom_nonneg _ _ _ (fun _ _ ↦ le_rfl), hipa]
  have hgrad : gradient (cumulativeCost twoStageBom ![2, 0] twoStageDemand (fun _ _ ↦ 1) 0 ![0, 1]
      2) twoStageS = 0 := by
    rw [gradient_cumulativeCost_eq_ipaGradient twoStageBom_nonneg _ _ _ _ _ 2 hnd, hipa]; simp
  refine ⟨twoStageBom_nonneg, twoStageBom_isAcyclicBom, twoStageBom_bomLayerCount,
    nonCrossingLeadTimes_of_const 2 (fun _ : Fin 2 ↦ 1), hnd, hipa, hbp, hgrad, hlit,
    fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h1 := congr_fun heq 1; rw [hlit, hipa] at h1; norm_num at h1
  · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp only [hgrad] at h1; change _ = (0 : ℝ) at h1; rw [hlit] at h1; norm_num at h1

/-- Literal overwrite pipeline-arrival assignment from Algorithm 1 (`main.tex:409, 414`), writing
`P_{t + l_{t,i}, i} ← ship_{t,i}` rather than accumulating simultaneous arrivals. -/
noncomputable def overwriteArrivals {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ord prod : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) : ℕ → ℕ → Fin n → ℝ
  | 0, _, _ => 0
  | t + 1, τ, i =>
      if τ = t + 1 + leadTime (t + 1) i then shippedQtyVec A (ord (t + 1)) (prod (t + 1)) i
      else overwriteArrivals A ord prod leadTime t τ i
@[simp] theorem overwriteArrivals_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ord prod : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) (τ : ℕ) (i : Fin n) :
    overwriteArrivals A ord prod leadTime 0 τ i = 0 := by rfl
@[simp] theorem overwriteArrivals_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ord prod : ℕ → Fin n → ℝ) (leadTime : ℕ → Fin n → ℕ) (t τ : ℕ) (i : Fin n) :
    overwriteArrivals A ord prod leadTime (t + 1) τ i =
      if τ = t + 1 + leadTime (t + 1) i then shippedQtyVec A (ord (t + 1)) (prod (t + 1)) i
      else overwriteArrivals A ord prod leadTime t τ i := by rfl

/-- Crossing random lead times (`l_{1,0} = 2`, `l_{2,0} = 1`, both arriving at `t = 3`):
overwriting `P_{3,0} ← O_{2,0}` instead of accumulating `O_{1,0} + O_{2,0}` loses period `1`'s
shipment and violates `onOrderQty` conservation at `t = 4` (`2 ≠ 0`). -/
theorem errata_crossing_leadTimes_overwrite_violates_onOrderQty :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let dOut : ℕ → Fin 1 → ℝ := fun t ↦ if t = 1 ∨ t = 2 then ![1] else 0
    let leadTime : ℕ → Fin 1 → ℕ := fun t _ ↦ if t = 1 then 2 else 1
    let s : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let run := tensorizedSimRun A ![0] dOut leadTime 0 0 s
    let arrAdd : ℕ → Fin 1 → ℝ := fun u ↦ (run (u - 1)).arrivals u
    let arrOvr : ℕ → Fin 1 → ℝ := fun u ↦
      overwriteArrivals A (fun v ↦ (run v).ord) (fun v ↦ (run v).prod) leadTime (u - 1) u
    ¬ NonCrossingLeadTimes 2 leadTime ∧
      (run 1).ord 0 = 2 ∧ (run 2).ord 0 = 1 ∧ (run 3).ord 0 = 0 ∧
      arrAdd 3 0 = (run 1).ord 0 + (run 2).ord 0 ∧ arrOvr 3 0 = (run 2).ord 0 ∧
      onOrderQty (fun u ↦ (run u).ord) arrAdd 4 0 = 0 ∧
      onOrderQty (fun u ↦ (run u).ord) arrOvr 4 0 = 2 := by
  dsimp only
  set dOut : ℕ → Fin 1 → ℝ := fun t ↦ if t = 1 ∨ t = 2 then ![1] else 0
  set lt : ℕ → Fin 1 → ℕ := fun t _ ↦ if t = 1 then 2 else 1
  set s1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hraw0 : IsRawMaterial (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 :=
    (isRawMaterial_iff _ _).mpr fun _ ↦ rfl
  have hinner : bomLayerCount (0 : Matrix (Fin 1) (Fin 1) ℝ) - 1 = 0 := by
    have hle := bomLayerCount_le_card (n := 1) (A := (0 : Matrix (Fin 1) (Fin 1) ℝ)) le_rfl
      (fun _ _ ↦ by simp) (isAcyclicBom_of_strictUpper fun _ _ h ↦ by simp at h)
    omega
  have hcross : ¬ NonCrossingLeadTimes 2 lt := fun h ↦ by
    have := (nonCrossingLeadTimes_iff 2 lt).mp h 0 (u₁ := 1) (u₂ := 2)
      (by omega) (by omega) (by omega) (by omega) (by simp [lt])
    omega
  obtain ⟨f1_ip, f1_ord, _, _, _, _, _, _, _, _, f1_ar⟩ := simStep_fields 0 ![0] dOut lt 0 0 s1 0
  obtain ⟨f2_ip, f2_ord, _, _, _, _, _, _, _, _, f2_ar⟩ := simStep_fields 0 ![0] dOut lt 0 0 s1 1
  obtain ⟨f3_ip, f3_ord, _, _, _, _, _, _, _, _, _⟩ := simStep_fields 0 ![0] dOut lt 0 0 s1 2
  have hip1 : (tensorizedSimRun 0 ![0] dOut lt 0 0 s1 1).ip 0 = 0 := by rw [f1_ip]; simp
  have ho1 : (tensorizedSimRun 0 ![0] dOut lt 0 0 s1 1).ord 0 = 2 := by
    rw [f1_ord, hinner, iterOrderVec_zero, initialOrderVec_apply, hip1]; norm_num [dOut, s1]
  have hip2 : (tensorizedSimRun 0 ![0] dOut lt 0 0 s1 2).ip 0 = 1 := by
    rw [congr_fun f2_ip 0, effDemand_of_pos _ (by omega : 0 < 1)]
    simp only [Pi.add_apply, Pi.sub_apply, hip1, ho1, Matrix.transpose_zero,
      Matrix.vecMul_zero, Pi.zero_apply]; norm_num [dOut]
  have ho2 : (tensorizedSimRun 0 ![0] dOut lt 0 0 s1 2).ord 0 = 1 := by
    rw [f2_ord, hinner, iterOrderVec_zero, initialOrderVec_apply, hip2]; norm_num [dOut, s1]
  have hip3 : (tensorizedSimRun 0 ![0] dOut lt 0 0 s1 3).ip 0 = 1 := by
    rw [congr_fun f3_ip 0, effDemand_of_pos _ (by omega : 0 < 2)]
    simp only [Pi.add_apply, Pi.sub_apply, hip2, ho2, Matrix.transpose_zero,
      Matrix.vecMul_zero, Pi.zero_apply]; norm_num [dOut]
  have ho3 : (tensorizedSimRun 0 ![0] dOut lt 0 0 s1 3).ord 0 = 0 := by
    rw [f3_ord, hinner, iterOrderVec_zero, initialOrderVec_apply, hip3]; norm_num [dOut, s1]
  have ha0_1 : (tensorizedSimRun 0 ![0] dOut lt 0 0 s1 0).arrivals 1 0 = 0 := by simp
  have ha1_2 : (tensorizedSimRun 0 ![0] dOut lt 0 0 s1 1).arrivals 2 0 = 0 := by
    rw [congr_fun (congr_fun f1_ar 2) 0, tensorizedSimRun_zero, initPeriodVariables_arrivals]
    norm_num [lt]
  have ha1_3 : (tensorizedSimRun 0 ![0] dOut lt 0 0 s1 1).arrivals 3 0 = 2 := by
    rw [congr_fun (congr_fun f1_ar 3) 0, tensorizedSimRun_zero, initPeriodVariables_arrivals,
      shippedQtyVec_of_isRawMaterial _ _ _ hraw0, ho1]; norm_num [lt]
  have ha2_3 : (tensorizedSimRun 0 ![0] dOut lt 0 0 s1 2).arrivals 3 0 = 3 := by
    rw [congr_fun (congr_fun f2_ar 3) 0, ha1_3, shippedQtyVec_of_isRawMaterial _ _ _ hraw0, ho2]
    norm_num [lt]
  have hIco : Finset.Ico 1 4 = {1, 2, 3} := by decide
  refine ⟨hcross, ho1, ho2, ho3, by linarith, ?_, ?_, ?_⟩
  · rw [overwriteArrivals_succ]; simp only [Nat.reduceAdd, lt, OfNat.ofNat_ne_one,
      ↓reduceIte, shippedQtyVec_of_isRawMaterial _ _ _ hraw0]
  · rw [onOrderQty_apply, hIco]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.reduceSub]
    rw [ho1, ho2, ho3, ha0_1, ha1_2, ha2_3]; norm_num
  · rw [onOrderQty_apply, hIco]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.reduceSub,
      overwriteArrivals_succ, overwriteArrivals_zero, lt, Nat.reduceAdd, ↓reduceIte,
      OfNat.ofNat_ne_one, shippedQtyVec_of_isRawMaterial _ _ _ hraw0]
    rw [ho1, ho2, ho3]; norm_num

/-! ### Item 3: Unbounded Layer Count & Sublinear Edge Density in Theorems 1–3 -/

/-- `n`-item serial supply chain (`main.tex:280`) with `A_{i, i+1} = 1` and `0` elsewhere. -/
def serialBom (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else 0
@[simp] theorem serialBom_apply {n : ℕ} (i j : Fin n) :
    serialBom n i j = if i.1 + 1 = j.1 then 1 else 0 := by rfl
/-- All entries of `serialBom n` are non-negative. -/
theorem serialBom_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ serialBom n i j := by
  rw [serialBom_apply]; split_ifs <;> norm_num

private lemma serialBom_pow_apply {n : ℕ} (r : ℕ) (i j : Fin n) :
    (serialBom n ^ r) i j = if i.1 + r = j.1 then 1 else 0 := by
  induction r generalizing i with
  | zero => rw [pow_zero, Matrix.one_apply]; simp [Fin.ext_iff]
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply]
    by_cases hij : i.1 + (r + 1) = j.1
    · simp only [hij, ↓reduceIte]; let k₀ : Fin n := ⟨i.1 + 1, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · simp [serialBom_apply, ih, k₀, show i.1 + 1 + r = j.1 by omega]
      · intro k _ hk; simp [serialBom_apply, show i.1 + 1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)]
      · intro h; exact False.elim (h (Finset.mem_univ k₀))
    · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [serialBom_apply, ih]; split_ifs <;> [omega; ring; ring; ring]

/-- For every `n`, `serialBom n` is acyclic. -/
theorem serialBom_isAcyclicBom (n : ℕ) : IsAcyclicBom (serialBom n) :=
  isAcyclicBom_of_strictUpper fun i j h ↦ by
    rw [serialBom_apply] at h; split_ifs at h <;> [omega; linarith]

/-- For `1 ≤ n`, `serialBom n` has `bomLayerCount (serialBom n) = n`. -/
theorem serialBom_bomLayerCount {n : ℕ} (hn : 1 ≤ n) : bomLayerCount (serialBom n) = n := by
  have hle := bomLayerCount_le_card hn (serialBom_nonneg n) (serialBom_isAcyclicBom n)
  have hge : n - 1 ≤ sSup {r : ℕ | ∃ i j : Fin n, 0 < (serialBom n ^ r) i j} :=
    le_csSup (bddAbove_posPowSet_of_isAcyclicBom (serialBom_nonneg n) (serialBom_isAcyclicBom n))
      ⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩, by simp [serialBom_pow_apply]⟩
  rw [bomLayerCount_def] at hle ⊢; omega

/-- For `2 ≤ n`, `serialBom n` satisfies `(n : ℝ) * bomDensity (serialBom n) = 1`. -/
theorem serialBom_mul_bomDensity {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * bomDensity (serialBom n) = 1 := by
  have hD : ∀ i : Fin n, serialBom n i i = 0 := fun _ ↦ by simp [serialBom_apply]
  have hcard : bomEdgeCount (serialBom n) = n - 1 := by
    rw [← sum_card_upstreamItems_eq_bomEdgeCount (serialBom_nonneg n) hD]
    have hup (j : Fin n) : (upstreamItems (serialBom n) j).card = if 0 < j.1 then 1 else 0 := by
      by_cases hj : 0 < j.1
      · rw [show upstreamItems (serialBom n) j = {⟨j.1 - 1, by omega⟩} by
          ext x; simp only [mem_upstreamItems_iff, Finset.mem_singleton, Fin.ext_iff,
            serialBom_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]; omega]
        simp [hj]
      · rw [show upstreamItems (serialBom n) j = ∅ by
          ext x; simp only [mem_upstreamItems_iff, Finset.notMem_empty, iff_false, not_not,
            serialBom_apply, ite_eq_right_iff, one_ne_zero, imp_false]; omega]
        simp [hj]
    simp_rw [hup]; rw [Fin.sum_univ_eq_sum_range (fun m ↦ if 0 < m then 1 else 0) n]
    rcases n with _ | m; · omega
    rw [Finset.sum_range_succ']; simp
  rw [bomDensity_of_two_le hn, hcard, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  field_simp

private lemma not_isBigO_pow_of_sub_one_mul_pow_le (f : ℕ → ℕ) (p : ℕ)
    (hle : ∀ n : ℕ, 2 ≤ n → (n - 1) * n ^ p ≤ f n) :
    ¬ ((fun n : ℕ ↦ (f n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ p)) := by
  intro hO; obtain ⟨C, hC⟩ := hO.bound; obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hC
  let N : ℕ := max (max N₀ 2) (Nat.ceil C + 2)
  have hN2 : 2 ≤ N := le_trans (le_max_right N₀ 2) (le_max_left _ _)
  have hup := hN₀ N (le_trans (le_max_left N₀ 2) (le_max_left _ _))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg N) p)] at hup
  have hlo : (((N - 1 : ℕ) : ℝ)) * (N : ℝ) ^ p ≤ (f N : ℝ) := by exact_mod_cast hle N hN2
  have hC_lt : C < ((N - 1 : ℕ) : ℝ) := by
    have hNcast : (Nat.ceil C : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast (le_max_right _ _ : _ ≤ N)
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; linarith [Nat.le_ceil C]
  linarith [mul_lt_mul_of_pos_right hC_lt (pow_pos (Nat.cast_pos.mpr (by omega : 0 < N)) p)]

/-- Counterexample for Theorems 1, 2, and 3 (`main.tex:432-435, 504-507, 614-617`) without a
bounded layer-count hypothesis: on `serialBom n` (`n_l = n`, `n * ρ = 1`), all six single-period
(`T = 1`) dense and constant-degree sparse asymptotic bounds fail along `Filter.atTop`. -/
theorem errata_theorems123_unbounded_layers :
    (∀ n i j, 0 ≤ serialBom n i j) ∧ (∀ n, IsAcyclicBom (serialBom n)) ∧
      (∀ n : ℕ, 1 ≤ n → bomLayerCount (serialBom n) = n) ∧
      (∀ n : ℕ, 2 ≤ n → (n : ℝ) * bomDensity (serialBom n) = 1) ∧
      ¬ ((fun n : ℕ ↦ (alg1DenseOpCount (serialBom n) 1 : ℝ)) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ 2)) ∧
      ¬ ((fun n : ℕ ↦ (alg1SparseOpCount (serialBom n) 1 : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
      ¬ ((fun n : ℕ ↦ (alg2DenseOpCount (serialBom n) 1 : ℝ)) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ 3)) ∧
      ¬ ((fun n : ℕ ↦ (alg2SparseOpCount (serialBom n) 1 : ℝ)) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ 2)) ∧
      ¬ ((fun n : ℕ ↦ (bpDenseOpCount (serialBom n) 1 : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)) ∧
      ¬ ((fun n : ℕ ↦ (bpSparseOpCount (serialBom n) 1 : ℝ)) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ))) := by
  refine ⟨serialBom_nonneg, serialBom_isAcyclicBom, fun _ ↦ serialBom_bomLayerCount,
    fun _ ↦ serialBom_mul_bomDensity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_isBigO_pow_of_sub_one_mul_pow_le _ 2 fun n hn ↦ by
      have h := alg1DenseOpCount_ge (serialBom n) 1
      rw [serialBom_bomLayerCount (by omega), one_mul] at h; nlinarith
  · simpa only [pow_one] using not_isBigO_pow_of_sub_one_mul_pow_le
      (fun n ↦ alg1SparseOpCount (serialBom n) 1) 1 fun n hn ↦ by
        rw [pow_one]; have h := alg1SparseOpCount_ge_layers (serialBom n) 1
        rw [serialBom_bomLayerCount (by omega), one_mul] at h; nlinarith
  · exact not_isBigO_pow_of_sub_one_mul_pow_le _ 3 fun n hn ↦ by
      have h := alg2DenseOpCount_ge (serialBom n) 1
      rw [serialBom_bomLayerCount (by omega), one_mul] at h; nlinarith
  · exact not_isBigO_pow_of_sub_one_mul_pow_le _ 2 fun n hn ↦ by
      have h := alg2SparseOpCount_ge_layers (serialBom n) 1
      rw [serialBom_bomLayerCount (by omega), one_mul] at h; nlinarith
  · exact not_isBigO_pow_of_sub_one_mul_pow_le _ 2 fun n hn ↦ by
      have h := bpDenseOpCount_ge (serialBom n) 1
      rw [serialBom_bomLayerCount (by omega), one_mul] at h; nlinarith
  · simpa only [pow_one] using not_isBigO_pow_of_sub_one_mul_pow_le
      (fun n ↦ bpSparseOpCount (serialBom n) 1) 1 fun n hn ↦ by
        rw [pow_one]; have h := bpSparseOpCount_ge_layers (serialBom n) 1
        rw [serialBom_bomLayerCount (by omega), one_mul] at h; nlinarith

/-- `n`-item BOM network with a single directed edge `0 → 1` (`m = 1`, `n_l = 2` for `n ≥ 2`). -/
def singleEdgeBom (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 1 else 0
@[simp] theorem singleEdgeBom_apply {n : ℕ} (i j : Fin n) :
    singleEdgeBom n i j = if i.1 = 0 ∧ j.1 = 1 then 1 else 0 := by rfl
/-- All entries of `singleEdgeBom n` are non-negative. -/
theorem singleEdgeBom_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ singleEdgeBom n i j := by
  rw [singleEdgeBom_apply]; split_ifs <;> norm_num
private lemma singleEdgeBom_sq (n : ℕ) : singleEdgeBom n ^ 2 = 0 := by
  ext i j; rw [sq, Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [singleEdgeBom_apply, singleEdgeBom_apply]; split_ifs <;> [omega; ring; ring; ring]
/-- For every `n`, `singleEdgeBom n` is acyclic. -/
theorem singleEdgeBom_isAcyclicBom (n : ℕ) : IsAcyclicBom (singleEdgeBom n) :=
  isAcyclicBom_of_strictUpper fun i j h ↦ by
    rw [singleEdgeBom_apply] at h; split_ifs at h <;> [omega; linarith]

/-- For `2 ≤ n`, `singleEdgeBom n` has layer depth `bomLayerCount (singleEdgeBom n) = 2`. -/
theorem singleEdgeBom_bomLayerCount {n : ℕ} (hn : 2 ≤ n) :
    bomLayerCount (singleEdgeBom n) = 2 := by
  rw [bomLayerCount_def]
  have hle : sSup {r : ℕ | ∃ i j : Fin n, 0 < (singleEdgeBom n ^ r) i j} ≤ 1 := by
    refine csSup_le ⟨0, ⟨0, by omega⟩, ⟨0, by omega⟩, by simp⟩ fun r ⟨_, _, hpos⟩ ↦ ?_
    rcases r with _ | _ | r <;> [omega; omega; skip]
    rw [show r + 1 + 1 = 2 + r by omega, pow_add, singleEdgeBom_sq n,
      Matrix.zero_mul, Matrix.zero_apply] at hpos; linarith
  have hge : 1 ≤ sSup {r : ℕ | ∃ i j : Fin n, 0 < (singleEdgeBom n ^ r) i j} :=
    le_csSup
      (bddAbove_posPowSet_of_isAcyclicBom (singleEdgeBom_nonneg n) (singleEdgeBom_isAcyclicBom n))
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [pow_one, singleEdgeBom_apply]⟩
  omega

/-- For `2 ≤ n`, `singleEdgeBom n` has exactly `1` directed BOM edge. -/
theorem singleEdgeBom_bomEdgeCount {n : ℕ} (hn : 2 ≤ n) : bomEdgeCount (singleEdgeBom n) = 1 := by
  rw [bomEdgeCount_def, show bomEdgeSet (singleEdgeBom n) = {(⟨0, by omega⟩, ⟨1, by omega⟩)} by
    ext ⟨i, j⟩; simp only [mem_bomEdgeSet_iff, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff,
      singleEdgeBom_apply]
    by_cases h : i.1 = 0 ∧ j.1 = 1
    · simp [h.1, h.2, show i ≠ j from fun heq ↦ by rw [heq] at h; omega]
    · simp only [h, ↓reduceIte, lt_self_iff_false, and_false]]
  exact Finset.card_singleton _

/-- For `2 ≤ n`, `singleEdgeBom n` has strictly positive density `ρ = 1 / (n * (n - 1)) > 0`. -/
theorem singleEdgeBom_bomDensity_pos {n : ℕ} (hn : 2 ≤ n) : 0 < bomDensity (singleEdgeBom n) := by
  rw [bomDensity_of_two_le hn, singleEdgeBom_bomEdgeCount hn, Nat.cast_one]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_pos zero_lt_one (mul_pos (by linarith) (by linarith))

private lemma not_isBigO_singleEdge_sparse (f : ℕ → ℕ) (p : ℕ) (hp : 1 ≤ p)
    (hle : ∀ n : ℕ, n ^ p ≤ f n) :
    ¬ ((fun n : ℕ ↦ (f n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ bomDensity (singleEdgeBom n) * (n : ℝ) ^ (p + 1))) := fun hO ↦ by
  have hg : (fun n : ℕ ↦ bomDensity (singleEdgeBom n) * (n : ℝ) ^ (p + 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (p - 1)) := by
    refine IsBigO.of_bound 2 (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (mul_nonneg (bomDensity_nonneg _) (pow_nonneg (Nat.cast_nonneg n) _)),
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) _), bomDensity_of_two_le hn,
      singleEdgeBom_bomEdgeCount hn, Nat.cast_one, show p + 1 = 2 + (p - 1) by omega, pow_add,
      div_mul_eq_mul_div, one_mul, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_le_mul_of_nonneg_right
      (by nlinarith : (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) * ((n : ℝ) - 1)))
      (pow_nonneg (by linarith : (0 : ℝ) ≤ n) (p - 1))]
  exact not_isBigO_pow_of_sub_one_mul_pow_le f (p - 1) (fun n hn ↦ by
    calc (n - 1) * n ^ (p - 1) ≤ n * n ^ (p - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = n ^ p := by conv_rhs => rw [show p = 1 + (p - 1) by omega, pow_add, pow_one]
      _ ≤ f n := hle n) (hO.trans hg)

/-- Counterexample for the sparse bounds `O(T * ρ * n^2)` and `O(T * ρ * n^3)` of Theorems 1, 2,
and 3 (`main.tex:432-435, 504-507, 614-617`) without a linear edge-count lower bound `c ≤ n * ρ`:
on `singleEdgeBom n` (`n_l = 2`, `m = 1`, `ρ = 1 / (n * (n - 1)) > 0`), all three single-period
(`T = 1`) sparse bounds fail along `Filter.atTop`. -/
theorem errata_theorems123_sublinear_edges :
    (∀ n : ℕ, 2 ≤ n → (∀ i j, 0 ≤ singleEdgeBom n i j) ∧ IsAcyclicBom (singleEdgeBom n) ∧
      bomLayerCount (singleEdgeBom n) = 2 ∧ bomEdgeCount (singleEdgeBom n) = 1 ∧
      0 < bomDensity (singleEdgeBom n)) ∧
    ¬ ((fun n : ℕ ↦ (alg1SparseOpCount (singleEdgeBom n) 1 : ℝ)) =O[atTop]
        (fun n : ℕ ↦ bomDensity (singleEdgeBom n) * (n : ℝ) ^ 2)) ∧
    ¬ ((fun n : ℕ ↦ (alg2SparseOpCount (singleEdgeBom n) 1 : ℝ)) =O[atTop]
        (fun n : ℕ ↦ bomDensity (singleEdgeBom n) * (n : ℝ) ^ 3)) ∧
    ¬ ((fun n : ℕ ↦ (bpSparseOpCount (singleEdgeBom n) 1 : ℝ)) =O[atTop]
        (fun n : ℕ ↦ bomDensity (singleEdgeBom n) * (n : ℝ) ^ 2)) := by
  refine ⟨fun n hn ↦ ⟨singleEdgeBom_nonneg n, singleEdgeBom_isAcyclicBom n,
    singleEdgeBom_bomLayerCount hn, singleEdgeBom_bomEdgeCount hn,
    singleEdgeBom_bomDensity_pos hn⟩, ?_, ?_, ?_⟩
  · exact not_isBigO_singleEdge_sparse _ 1 le_rfl fun n ↦ by
      simpa using alg1SparseOpCount_ge (singleEdgeBom n) 1
  · exact not_isBigO_singleEdge_sparse _ 2 (by omega) fun n ↦ by
      simpa using alg2SparseOpCount_ge (singleEdgeBom n) 1
  · exact not_isBigO_singleEdge_sparse _ 1 le_rfl fun n ↦ by
      simpa using bpSparseOpCount_ge (singleEdgeBom n) 1

end Papers.arxiv_2201_05868
