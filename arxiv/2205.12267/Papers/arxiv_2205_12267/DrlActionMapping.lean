module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Wanchun Liu, Yonghui Li,
   Branka Vucetic, "DRL-based Resource Allocation in Remote State Estimation", arXiv:2205.12267
   (v1), https://arxiv.org/abs/2205.12267. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12267.OmaNomaAccess
public import Papers.arxiv_2205_12267.IrcNomaAccess
public import Papers.arxiv_2205_12267.PlantDynamics
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise

/-!
# PPO Training Formulas, Action Mapping Schemes, Non-Vacuity Witnesses, and Counterexamples

Formalizes the PPO actor–critic training objectives, the continuous-to-real action mapping schemes
and their surjectivity across all three multiple-access scenarios, non-vacuity and sharpness
witnesses for the remote estimation stability criteria, and explicit counterexamples to the literal
recursive NOMA-2 failure probability and unshifted error-covariance index formulas, under standard
Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_12267
open Matrix

/-! ### 1. PPO Training Formulas -/
section PpoTraining

/-- Generalized advantage estimator `A(t)` over the rollout interval `[t, T)`. -/
def gaeAdvantage (β α : ℝ) (r V : ℕ → ℝ) (T t : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico t T, (β * α) ^ (k - t) * (r k + β * V (k + 1) - V k)
/-- Definitional equality for `gaeAdvantage`. -/
theorem gaeAdvantage_def (β α : ℝ) (r V : ℕ → ℝ) (T t : ℕ) : gaeAdvantage β α r V T t =
    ∑ k ∈ Finset.Ico t T, (β * α) ^ (k - t) * (r k + β * V (k + 1) - V k) := by rfl
/-- Evaluation lemma for `gaeAdvantage`. -/
@[simp] theorem gaeAdvantage_apply (β α : ℝ) (r V : ℕ → ℝ) (T t : ℕ) :
    gaeAdvantage β α r V T t =
      ∑ k ∈ Finset.Ico t T, (β * α) ^ (k - t) * (r k + β * V (k + 1) - V k) := by rfl
/-- At or beyond the horizon `T`, the generalized advantage vanishes. -/
theorem gaeAdvantage_self (β α : ℝ) (r V : ℕ → ℝ) {T t : ℕ} (ht : T ≤ t) :
    gaeAdvantage β α r V T t = 0 := by
  rw [gaeAdvantage_apply, Finset.Ico_eq_empty_of_le ht, Finset.sum_empty]
/-- One-step backward recurrence for the generalized advantage estimator when `t < T`. -/
theorem gaeAdvantage_succ (β α : ℝ) (r V : ℕ → ℝ) {T t : ℕ} (ht : t < T) :
    gaeAdvantage β α r V T t =
      (r t + β * V (t + 1) - V t) + β * α * gaeAdvantage β α r V T (t + 1) := by
  rw [gaeAdvantage_apply, gaeAdvantage_apply, Finset.sum_eq_sum_Ico_succ_bot ht, tsub_self,
    pow_zero, one_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkt : t + 1 ≤ k := (Finset.mem_Ico.mp hk).1
  rw [show k - t = (k - (t + 1)) + 1 by omega, pow_succ', mul_assoc]
/-- When `α = 1`, the generalized advantage telescopes to the discounted reward sum plus the
discounted terminal value minus the initial value. -/
theorem gaeAdvantage_one_eq_telescope (β : ℝ) (r V : ℕ → ℝ) {T t : ℕ} (ht : t ≤ T) :
    gaeAdvantage β 1 r V T t =
      (∑ k ∈ Finset.Ico t T, β ^ (k - t) * r k) + β ^ (T - t) * V T - V t := by
  induction T, ht using Nat.le_induction with
  | base => simp
  | succ T hT ih =>
    rw [gaeAdvantage_apply] at ih ⊢
    rw [Finset.sum_Ico_succ_top hT, Finset.sum_Ico_succ_top hT]
    simp only [mul_one] at ih ⊢
    rw [ih, show T + 1 - t = (T - t) + 1 by omega, pow_succ']; ring

/-- One-step temporal-difference reward-to-go target `r(t) + β V(t + 1)`. -/
def rewardToGo (β : ℝ) (r V : ℕ → ℝ) (t : ℕ) : ℝ := r t + β * V (t + 1)
/-- Definitional equality for `rewardToGo`. -/
theorem rewardToGo_def (β : ℝ) (r V : ℕ → ℝ) :
    rewardToGo β r V = fun t ↦ r t + β * V (t + 1) := by rfl
/-- Evaluation lemma for `rewardToGo`. -/
@[simp] theorem rewardToGo_apply (β : ℝ) (r V : ℕ → ℝ) (t : ℕ) :
    rewardToGo β r V t = r t + β * V (t + 1) := by rfl

/-- Mini-batch mean-squared temporal-difference loss for updating the critic network. -/
def criticLoss {B : ℕ} (R Vhat : Fin B → ℝ) : ℝ :=
  ((B : ℝ)⁻¹) * ∑ i : Fin B, (R i - Vhat i) ^ 2
/-- Definitional equality for `criticLoss`. -/
theorem criticLoss_def {B : ℕ} (R Vhat : Fin B → ℝ) :
    criticLoss R Vhat = ((B : ℝ)⁻¹) * ∑ i : Fin B, (R i - Vhat i) ^ 2 := by rfl
/-- Evaluation lemma for `criticLoss`. -/
@[simp] theorem criticLoss_apply {B : ℕ} (R Vhat : Fin B → ℝ) :
    criticLoss R Vhat = ((B : ℝ)⁻¹) * ∑ i : Fin B, (R i - Vhat i) ^ 2 := by rfl
/-- The critic network MSE loss is always nonnegative. -/
theorem criticLoss_nonneg {B : ℕ} (R Vhat : Fin B → ℝ) : 0 ≤ criticLoss R Vhat :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- PPO clipped probability ratio `max (min ρ (1 + ω)) (1 - ω)`. -/
def clipSurrogateRatio (ρ ω : ℝ) : ℝ := max (min ρ (1 + ω)) (1 - ω)
/-- Definitional equality for `clipSurrogateRatio`. -/
theorem clipSurrogateRatio_def (ρ ω : ℝ) :
    clipSurrogateRatio ρ ω = max (min ρ (1 + ω)) (1 - ω) := by rfl
/-- Evaluation lemma for `clipSurrogateRatio`. -/
@[simp] theorem clipSurrogateRatio_apply (ρ ω : ℝ) :
    clipSurrogateRatio ρ ω = max (min ρ (1 + ω)) (1 - ω) := by rfl
/-- For any `ω ≥ 0`, `clipSurrogateRatio ρ ω` lies in `[1 - ω, 1 + ω]`. -/
theorem clipSurrogateRatio_mem_Icc {ρ ω : ℝ} (hω : 0 ≤ ω) :
    clipSurrogateRatio ρ ω ∈ Set.Icc (1 - ω) (1 + ω) :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
/-- Within `[1 - ω, 1 + ω]`, `clipSurrogateRatio` acts as the identity. -/
theorem clipSurrogateRatio_eq_self {ρ ω : ℝ} (hρ : ρ ∈ Set.Icc (1 - ω) (1 + ω)) :
    clipSurrogateRatio ρ ω = ρ := by
  rw [clipSurrogateRatio_apply, min_eq_left hρ.2, max_eq_left hρ.1]

/-- Mini-batch clipped PPO actor loss with entropy regularization weight `w`. -/
def actorLoss {B : ℕ} (p c A ent : Fin B → ℝ) (w : ℝ) : ℝ :=
  ((B : ℝ)⁻¹) * ∑ i : Fin B, (min (p i * A i) (c i * A i) + w * ent i)
/-- Definitional equality for `actorLoss`. -/
theorem actorLoss_def {B : ℕ} (p c A ent : Fin B → ℝ) (w : ℝ) : actorLoss p c A ent w =
    ((B : ℝ)⁻¹) * ∑ i : Fin B, (min (p i * A i) (c i * A i) + w * ent i) := by rfl
/-- Evaluation lemma for `actorLoss`. -/
@[simp] theorem actorLoss_apply {B : ℕ} (p c A ent : Fin B → ℝ) (w : ℝ) :
    actorLoss p c A ent w =
      ((B : ℝ)⁻¹) * ∑ i : Fin B, (min (p i * A i) (c i * A i) + w * ent i) := by rfl
/-- The clipped actor objective never exceeds its unclipped counterpart. -/
theorem actorLoss_le_unclipped {B : ℕ} (p c A ent : Fin B → ℝ) (w : ℝ) :
    actorLoss p c A ent w ≤ ((B : ℝ)⁻¹) * ∑ i : Fin B, (p i * A i + w * ent i) :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ add_le_add (min_le_left _ _) le_rfl)
    (inv_nonneg.mpr (Nat.cast_nonneg B))

end PpoTraining

/-! ### 2. Continuous-to-Real Action Mapping Schemes -/
section ActionMappings

/-- Truncation operator clamping a real scalar to the interval `[-1, 1]`. -/
def clampUnit (x : ℝ) : ℝ := max (-1) (min 1 x)
/-- Definitional equality for `clampUnit`. -/
theorem clampUnit_def (x : ℝ) : clampUnit x = max (-1) (min 1 x) := by rfl
/-- Evaluation lemma for `clampUnit`. -/
@[simp] theorem clampUnit_apply (x : ℝ) : clampUnit x = max (-1) (min 1 x) := by rfl
/-- Lower bound `-1 ≤ clampUnit x`. -/
theorem neg_one_le_clampUnit (x : ℝ) : -1 ≤ clampUnit x := le_max_left _ _
/-- Upper bound `clampUnit x ≤ 1`. -/
theorem clampUnit_le_one (x : ℝ) : clampUnit x ≤ 1 := max_le (by norm_num) (min_le_left _ _)
/-- On `[-1, 1]`, `clampUnit` is the identity. -/
theorem clampUnit_eq_self {x : ℝ} (h₁ : -1 ≤ x) (h₂ : x ≤ 1) : clampUnit x = x := by
  rw [clampUnit_apply, min_eq_right h₂, max_eq_right h₁]
/-- Rescaling `(clampUnit x + 1) / 2` is always nonnegative. -/
theorem zero_le_clampUnit_add_one_div_two (x : ℝ) : 0 ≤ (clampUnit x + 1) / 2 := by
  linarith [neg_one_le_clampUnit x]
/-- Rescaling `(clampUnit x + 1) / 2` is always at most `1`. -/
theorem clampUnit_add_one_div_two_le_one (x : ℝ) : (clampUnit x + 1) / 2 ≤ 1 := by
  linarith [clampUnit_le_one x]
private lemma clampUnit_scale_unit {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    (clampUnit (2 * y - 1) + 1) / 2 = y := by
  rw [clampUnit_eq_self (by linarith) (by linarith)]; ring

/-- Scenario 1 (OMA) action mapping sorting the `N` continuous virtual actions in descending order
and assigning the top `M` sensors to channels `0, ..., M - 1`. -/
def omaActionMap {N M : ℕ} (hMN : M ≤ N) (a : Fin N → ℝ) : OmaAction N M :=
  (omaActionEquivEmbedding N M).symm
    ((⟨Fin.castLE hMN, Fin.castLE_injective hMN⟩ : Fin M ↪ Fin N).trans
      (noma2SicOrder a).toEmbedding)
/-- Definitional equality for `omaActionMap`. -/
theorem omaActionMap_def {N M : ℕ} (hMN : M ≤ N) (a : Fin N → ℝ) :
    omaActionMap hMN a = (omaActionEquivEmbedding N M).symm
      ((⟨Fin.castLE hMN, Fin.castLE_injective hMN⟩ : Fin M ↪ Fin N).trans
        (noma2SicOrder a).toEmbedding) := by rfl
/-- Binary assignment matrix entry produced by `omaActionMap`. -/
@[simp] theorem omaActionMap_d {N M : ℕ} (hMN : M ≤ N) (a : Fin N → ℝ) (n : Fin N) (m : Fin M) :
    (omaActionMap hMN a).d n m = decide (noma2SicOrder a (Fin.castLE hMN m) = n) := by
  rw [omaActionMap_def, omaActionEquivEmbedding_symm_d]; rfl

/-- Surjectivity of the Scenario 1 continuous-to-discrete action mapping whenever `M ≤ N`. -/
theorem omaActionMap_surjective {N M : ℕ} (hMN : M ≤ N) :
    Function.Surjective (omaActionMap (N := N) (M := M) hMN) := by
  classical
  intro act
  let ι : Fin M ↪ Fin N := omaActionEquivEmbedding N M act
  let a : Fin N → ℝ := fun n ↦
    if h : ∃ m : Fin M, ι m = n then (M : ℝ) - ((Classical.choose h).val : ℝ) + 1 else 0
  have ha_mem (m : Fin M) : a (ι m) = (M : ℝ) - (m.val : ℝ) + 1 := by
    have hex : ∃ m' : Fin M, ι m' = ι m := ⟨m, rfl⟩
    dsimp only [a]; rw [dite_eq_left hex, ι.injective (Classical.choose_spec hex)]
  have ha_pos (m : Fin M) : 0 < a (ι m) := by
    have : (m.val : ℝ) < (M : ℝ) := Nat.cast_lt.mpr m.isLt; rw [ha_mem]; linarith
  have ha_strict {m₁ m₂ : Fin M} (hlt : m₁ < m₂) : a (ι m₂) < a (ι m₁) := by
    have : (m₁.val : ℝ) < (m₂.val : ℝ) := Nat.cast_lt.mpr hlt; rw [ha_mem, ha_mem]; linarith
  let σ : Equiv.Perm (Fin N) := noma2SicOrder a
  have hσ_eq : ∀ k (hk : k < M), σ ⟨k, hk.trans_le hMN⟩ = ι ⟨k, hk⟩ := fun k ↦ by
    induction k using Nat.strong_induction_on with | ind k ih =>
    intro hk; let m₀ : Fin M := ⟨k, hk⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin N, σ i = ι m₀ := ⟨σ.symm (ι m₀), σ.apply_symm_apply _⟩
    have hi_ge : k ≤ i.val := by
      by_contra hlt; have hik : i.val < k := Nat.lt_of_not_le hlt
      exact hik.ne (congrArg Fin.val (ι.injective
        (hi.symm.trans (by simpa using ih i.val hik (hik.trans hk))))).symm
    have hale : a (ι m₀) ≤ a (σ ⟨k, hk.trans_le hMN⟩) :=
      hi ▸ noma2SicOrder_antitone a ⟨k, hk.trans_le hMN⟩ i hi_ge
    by_cases hex : ∃ m : Fin M, ι m = σ ⟨k, hk.trans_le hMN⟩
    · obtain ⟨m, hm⟩ := hex; rw [← hm] at hale
      have hmk : k ≤ m.val := by
        by_contra hlt; have hmk' : m.val < k := Nat.lt_of_not_le hlt
        exact hmk'.ne (congrArg Fin.val (σ.injective ((ih m.val hmk' m.isLt).trans hm)))
      have hm_le : m.val ≤ k := by
        by_contra hgt; exact (ha_strict (Nat.lt_of_not_le hgt)).not_ge hale
      exact hm.symm.trans (congrArg ι (Fin.ext (le_antisymm hm_le hmk)))
    · have ha0 : a (σ ⟨k, hk.trans_le hMN⟩) = 0 := by dsimp only [a]; rw [dite_eq_right hex]
      exact absurd (ha0 ▸ hale) (ha_pos m₀).not_ge
  refine ⟨a, ?_⟩; rw [omaActionMap_def]
  rw [show ((⟨Fin.castLE hMN, Fin.castLE_injective hMN⟩ : Fin M ↪ Fin N).trans
      (noma2SicOrder a).toEmbedding) = ι from Function.Embedding.ext fun m ↦ hσ_eq m.val m.isLt]
  exact (omaActionEquivEmbedding N M).symm_apply_apply act

/-- Big-endian binary-to-decimal conversion of a `K`-bit vector `bits : Fin K → Bool`. -/
def bitsToNat {K : ℕ} (bits : Fin K → Bool) : ℕ :=
  ∑ k : Fin K, if bits k then 2 ^ (K - 1 - k.val) else 0
/-- Definitional equality for `bitsToNat`. -/
theorem bitsToNat_def {K : ℕ} (bits : Fin K → Bool) :
    bitsToNat bits = ∑ k : Fin K, if bits k then 2 ^ (K - 1 - k.val) else 0 := by rfl
/-- Evaluation lemma for `bitsToNat`. -/
@[simp] theorem bitsToNat_apply {K : ℕ} (bits : Fin K → Bool) :
    bitsToNat bits = ∑ k : Fin K, if bits k then 2 ^ (K - 1 - k.val) else 0 := by rfl

private lemma sum_range_two_pow : ∀ K : ℕ, ∑ j ∈ Finset.range K, 2 ^ j < 2 ^ K
  | 0 => by simp
  | K + 1 => by rw [Finset.sum_range_succ, pow_succ]; have := sum_range_two_pow K; omega

/-- Any `K`-bit vector decodes to a natural number strictly less than `2 ^ K`. -/
theorem bitsToNat_lt_two_pow {K : ℕ} (bits : Fin K → Bool) : bitsToNat bits < 2 ^ K := by
  have hle : bitsToNat bits ≤ ∑ k : Fin K, 2 ^ (K - 1 - k.val) := by
    rw [bitsToNat_apply]; exact Finset.sum_le_sum fun k _ ↦ by split_ifs <;> simp
  have hrev : (∑ k : Fin K, 2 ^ (K - 1 - k.val)) = ∑ j : Fin K, 2 ^ j.val :=
    Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ by
      simp only [Fin.revPerm_apply, Fin.val_rev]; congr 1; omega
  have hgeom := sum_range_two_pow K; rw [← Fin.sum_univ_eq_sum_range (fun j ↦ 2 ^ j) K] at hgeom
  exact hle.trans_lt (hrev ▸ hgeom)

private lemma sum_univ_testBit_two_pow :
    ∀ (K c : ℕ), c < 2 ^ K → ∑ j : Fin K, (if c.testBit j.val then 2 ^ j.val else 0) = c
  | 0, c, hc => by simp only [Finset.univ_eq_empty, Finset.sum_empty]; omega
  | K + 1, c, hc => by
    rw [Fin.sum_univ_succ]
    induction c using Nat.binaryRec with
    | zero => simp
    | bit b q _ =>
      have hq : q < 2 ^ K := by
        rw [pow_succ'] at hc; cases b <;> simp [Nat.bit, two_mul] at hc <;> omega
      have htail : (∑ j : Fin K,
          if (Nat.bit b q).testBit (j.succ : ℕ) then 2 ^ (j.succ : ℕ) else 0) = 2 * q := by
        have hc' (j : Fin K) : (if (Nat.bit b q).testBit (j.succ : ℕ) then 2 ^ (j.succ : ℕ)
            else 0) = 2 * (if q.testBit j.val then 2 ^ j.val else 0) := by
          rw [Fin.val_succ, Nat.testBit_bit_succ, pow_succ']; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun j _ ↦ hc' j, ← Finset.mul_sum,
          sum_univ_testBit_two_pow K q hq]
      rw [Fin.val_zero, Nat.testBit_bit_zero, htail]
      cases b <;> simp [Nat.bit, two_mul]; ring

/-- Decoding the big-endian `Nat.testBit` sequence of `c < 2 ^ K` recovers `c`. -/
theorem bitsToNat_testBit {K c : ℕ} (hc : c < 2 ^ K) :
    bitsToNat (fun k : Fin K ↦ c.testBit (K - 1 - k.val)) = c := by
  rw [bitsToNat_apply, Fintype.sum_equiv Fin.revPerm _ (fun j ↦
    if c.testBit j.val then 2 ^ j.val else 0) fun k ↦ by
    simp only [Fin.revPerm_apply, Fin.val_rev, show K - 1 - k.val = K - (k.val + 1) by omega]]
  exact sum_univ_testBit_two_pow K c hc

/-- Scenario 2 binary quantization and binary-to-decimal channel selector mapping `⌈log₂(M+1)⌉`
real virtual outputs to `Option (Fin M)` (`0` and values `> M` map to `none`). -/
def noma2BinaryChannel {M : ℕ} (v : Fin (Nat.clog 2 (M + 1)) → ℝ) : Option (Fin M) :=
  let c := bitsToNat (fun k ↦ decide (0 ≤ v k))
  if hc : 0 < c ∧ c ≤ M then some ⟨c - 1, by omega⟩ else none
/-- Definitional equality for `noma2BinaryChannel`. -/
theorem noma2BinaryChannel_def {M : ℕ} (v : Fin (Nat.clog 2 (M + 1)) → ℝ) :
    noma2BinaryChannel v =
      let c := bitsToNat (fun k ↦ decide (0 ≤ v k))
      if hc : 0 < c ∧ c ≤ M then some ⟨c - 1, by omega⟩ else none := by rfl
/-- Evaluation lemma for `noma2BinaryChannel`. -/
@[simp] theorem noma2BinaryChannel_apply {M : ℕ} (v : Fin (Nat.clog 2 (M + 1)) → ℝ) :
    noma2BinaryChannel v =
      let c := bitsToNat (fun k ↦ decide (0 ≤ v k))
      if hc : 0 < c ∧ c ≤ M then some ⟨c - 1, by omega⟩ else none := by rfl

private lemma bitsToNat_two_eq (b : Fin (Nat.clog 2 (2 + 1)) → Bool) :
    bitsToNat b = (if b ⟨0, by decide⟩ then 2 else 0) + (if b ⟨1, by decide⟩ then 1 else 0) := by
  have huniv : (Finset.univ : Finset (Fin (Nat.clog 2 (2 + 1)))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  rw [bitsToNat_apply, huniv, Finset.sum_pair (by decide)]
  simp [show Nat.clog 2 (2 + 1) = 2 by decide]

private lemma noma2BinaryChannel_two_vec (a b : ℝ) (c : ℕ) {r : Option (Fin 2)}
    (hc : (if 0 ≤ a then 2 else 0) + (if 0 ≤ b then 1 else 0) = c)
    (hr : (if h : 0 < c ∧ c ≤ 2 then some ⟨c - 1, by omega⟩ else none) = r) :
    noma2BinaryChannel (M := 2) ![a, b] = r := by
  have hb : bitsToNat (fun k ↦ decide (0 ≤ (![a, b] : Fin (Nat.clog 2 (2 + 1)) → ℝ) k)) = c :=
    (bitsToNat_two_eq _).trans (by
      have h0 : (![a, b] : Fin (Nat.clog 2 (2 + 1)) → ℝ) ⟨0, by decide⟩ = a := rfl
      have h1 : (![a, b] : Fin (Nat.clog 2 (2 + 1)) → ℝ) ⟨1, by decide⟩ = b := rfl
      change (if decide (0 ≤ (![a, b] : Fin (Nat.clog 2 (2 + 1)) → ℝ) ⟨0, by decide⟩) then 2
        else 0) + (if decide (0 ≤ (![a, b] : Fin (Nat.clog 2 (2 + 1)) → ℝ) ⟨1, by decide⟩)
        then 1 else 0) = c
      rw [h0, h1]; simpa using hc)
  exact (noma2BinaryChannel_apply (M := 2) ![a, b]).trans
    ((fun _ hx ↦ hx ▸ hr : ∀ x : ℕ, x = c → (if h : 0 < x ∧ x ≤ 2 then
      (some ⟨x - 1, by omega⟩ : Option (Fin 2)) else none) = r) _ hb)

/-- Concrete two-channel verification of `noma2BinaryChannel`: `00 ↦ none`, `01 ↦ some 0`,
`10 ↦ some 1`, and `11 ↦ none`. -/
theorem noma2BinaryChannel_two_cases :
    noma2BinaryChannel (M := 2) ![-1, -1] = none ∧
      noma2BinaryChannel (M := 2) ![-1, 1] = some ⟨0, by omega⟩ ∧
      noma2BinaryChannel (M := 2) ![0.2, -0.5] = some ⟨1, by omega⟩ ∧
      noma2BinaryChannel (M := 2) ![1, 1] = none :=
  ⟨noma2BinaryChannel_two_vec (-1) (-1) 0 (by norm_num) rfl,
    noma2BinaryChannel_two_vec (-1) 1 1 (by norm_num) rfl,
    noma2BinaryChannel_two_vec 0.2 (-0.5) 2 (by norm_num) rfl,
    noma2BinaryChannel_two_vec 1 1 3 (by norm_num) rfl⟩

/-- Scenario 2 hybrid action mapping sending continuous channel and power outputs to
`Noma2Action N M Pmax`. -/
def noma2ActionMap {N M : ℕ} {Pmax : ℝ} (hP : 0 ≤ Pmax)
    (vChan : Fin N → Fin (Nat.clog 2 (M + 1)) → ℝ) (vPow : Fin N → ℝ) : Noma2Action N M Pmax where
  discrete := (noma2DiscreteEquiv N M).symm (fun n ↦ noma2BinaryChannel (vChan n))
  power n := Pmax * (clampUnit (vPow n) + 1) / 2
  power_nonneg n := div_nonneg (mul_nonneg hP (by linarith [neg_one_le_clampUnit (vPow n)]))
    zero_le_two
  power_le n := (div_le_iff₀ zero_lt_two).mpr (by nlinarith [clampUnit_le_one (vPow n)])
/-- Definitional equality for `noma2ActionMap`. -/
theorem noma2ActionMap_def {N M : ℕ} {Pmax : ℝ} (hP : 0 ≤ Pmax)
    (vChan : Fin N → Fin (Nat.clog 2 (M + 1)) → ℝ) (vPow : Fin N → ℝ) :
    noma2ActionMap hP vChan vPow =
      { discrete := (noma2DiscreteEquiv N M).symm (fun n ↦ noma2BinaryChannel (vChan n))
        power := fun n ↦ Pmax * (clampUnit (vPow n) + 1) / 2
        power_nonneg := fun n ↦
          div_nonneg (mul_nonneg hP (by linarith [neg_one_le_clampUnit (vPow n)])) zero_le_two
        power_le := fun n ↦ (div_le_iff₀ zero_lt_two).mpr
          (by nlinarith [clampUnit_le_one (vPow n)]) } := by rfl
/-- Discrete assignment component of `noma2ActionMap`. -/
@[simp] theorem noma2ActionMap_discrete {N M : ℕ} {Pmax : ℝ} (hP : 0 ≤ Pmax)
    (vChan : Fin N → Fin (Nat.clog 2 (M + 1)) → ℝ) (vPow : Fin N → ℝ) :
    (noma2ActionMap hP vChan vPow).discrete =
      (noma2DiscreteEquiv N M).symm (fun n ↦ noma2BinaryChannel (vChan n)) := by rfl
/-- Transmit power component of `noma2ActionMap`. -/
@[simp] theorem noma2ActionMap_power {N M : ℕ} {Pmax : ℝ} (hP : 0 ≤ Pmax)
    (vChan : Fin N → Fin (Nat.clog 2 (M + 1)) → ℝ) (vPow : Fin N → ℝ) (n : Fin N) :
    (noma2ActionMap hP vChan vPow).power n = Pmax * (clampUnit (vPow n) + 1) / 2 := by rfl

/-- Surjectivity of the Scenario 2 action mapping whenever `0 < Pmax`. -/
theorem noma2ActionMap_surjective {N M : ℕ} {Pmax : ℝ} (hP : 0 < Pmax)
    (act : Noma2Action N M Pmax) : ∃ vChan vPow, noma2ActionMap hP.le vChan vPow = act := by
  let K : ℕ := Nat.clog 2 (M + 1)
  let c : Fin N → ℕ := fun n ↦ match noma2DiscreteEquiv N M act.discrete n with
    | none => 0 | some m => m.val + 1
  let vChan : Fin N → Fin K → ℝ := fun n k ↦
    if (c n).testBit (K - 1 - k.val) then 1 else -1
  let vPow : Fin N → ℝ := fun n ↦ 2 * (act.power n / Pmax) - 1
  refine ⟨vChan, vPow, Noma2Action.ext ?_ (funext fun n ↦ ?_)⟩
  · have hc_lt (n : Fin N) : c n < 2 ^ K := by
      have hle : c n ≤ M := by
        dsimp only [c]; cases noma2DiscreteEquiv N M act.discrete n with
        | none => exact Nat.zero_le M | some ch => exact ch.isLt
      exact (Nat.lt_succ_of_le hle).trans_le (Nat.le_pow_clog one_lt_two (M + 1))
    have hbin (n : Fin N) :
        noma2BinaryChannel (vChan n) = noma2DiscreteEquiv N M act.discrete n := by
      have hbits : bitsToNat (fun k ↦ decide (0 ≤ vChan n k)) = c n := by
        have hdec : (fun k : Fin K ↦ decide (0 ≤ vChan n k)) =
            fun k : Fin K ↦ (c n).testBit (K - 1 - k.val) := funext fun k ↦ by
          dsimp only [vChan]; by_cases hbit : (c n).testBit (K - 1 - k.val) = true <;> simp [hbit]
        rw [hdec]; exact bitsToNat_testBit (hc_lt n)
      have hres : ∀ (x : ℕ) (y : Option (Fin M)),
          x = (match y with | none => 0 | some m => m.val + 1) →
          (if hx : 0 < x ∧ x ≤ M then (some ⟨x - 1, by omega⟩ : Option (Fin M)) else none) =
            y := by
        rintro x (_ | ch) rfl
        · simp
        · rw [dite_eq_left ⟨Nat.succ_pos _, ch.isLt⟩]; congr 1
      rw [noma2BinaryChannel_apply]; exact hres _ _ hbits
    rw [noma2ActionMap_discrete, funext hbin, (noma2DiscreteEquiv N M).symm_apply_apply]
  · rw [noma2ActionMap_power, mul_div_assoc, clampUnit_scale_unit
      (div_nonneg (act.power_nonneg n) hP.le) ((div_le_one hP).mpr (act.power_le n)),
      mul_div_cancel₀ _ hP.ne']

/-- Scenario 3 continuous action mapping normalizing per-channel power ratios and scaling by the
clamped per-sensor total power budget. -/
def noma3ActionMap {N M : ℕ} {Pmax : ℝ} (hP : 0 ≤ Pmax)
    (v : Fin N → Fin (M + 1) → ℝ) : Noma3Action N M Pmax :=
  let tot (n : Fin N) : ℝ := Pmax * (clampUnit (v n ⟨M, Nat.lt_succ_self M⟩) + 1) / 2
  let w (n : Fin N) (m : Fin M) : ℝ := (clampUnit (v n m.castSucc) + 1) / 2
  let sumW (n : Fin N) : ℝ := ∑ m : Fin M, w n m
  { power := fun n m ↦ if sumW n = 0 then 0 else (w n m / sumW n) * tot n
    power_nonneg := fun n m ↦ by
      split_ifs with hz
      · exact le_rfl
      · exact mul_nonneg (div_nonneg (zero_le_clampUnit_add_one_div_two _) (Finset.sum_nonneg
          fun _ _ ↦ zero_le_clampUnit_add_one_div_two _)) (div_nonneg (mul_nonneg hP
          (by linarith [neg_one_le_clampUnit (v n ⟨M, Nat.lt_succ_self M⟩)])) zero_le_two)
    power_sum_le := fun n ↦ by
      by_cases hz : sumW n = 0
      · simp [hz, hP]
      · have htot : tot n ≤ Pmax := (div_le_iff₀ zero_lt_two).mpr
          (by nlinarith [clampUnit_le_one (v n ⟨M, Nat.lt_succ_self M⟩)])
        have hsum_eq :
            (∑ m : Fin M, if sumW n = 0 then 0 else (w n m / sumW n) * tot n) = tot n := by
          simp only [hz, ↓reduceIte, ← Finset.sum_mul, ← Finset.sum_div]
          change (sumW n / sumW n) * tot n = tot n; rw [div_self hz, one_mul]
        exact hsum_eq.le.trans htot }
/-- Definitional equality for `noma3ActionMap`. -/
theorem noma3ActionMap_def {N M : ℕ} {Pmax : ℝ} (hP : 0 ≤ Pmax) (v : Fin N → Fin (M + 1) → ℝ) :
    (noma3ActionMap hP v).power = fun n m ↦
      let tot := Pmax * (clampUnit (v n ⟨M, Nat.lt_succ_self M⟩) + 1) / 2
      let w := fun k : Fin M ↦ (clampUnit (v n k.castSucc) + 1) / 2
      let sumW := ∑ k : Fin M, w k
      if sumW = 0 then 0 else (w m / sumW) * tot := by rfl
/-- Entrywise power evaluation of `noma3ActionMap`. -/
@[simp] theorem noma3ActionMap_power {N M : ℕ} {Pmax : ℝ} (hP : 0 ≤ Pmax)
    (v : Fin N → Fin (M + 1) → ℝ) (n : Fin N) (m : Fin M) :
    (noma3ActionMap hP v).power n m =
      let tot := Pmax * (clampUnit (v n ⟨M, Nat.lt_succ_self M⟩) + 1) / 2
      let w := fun k : Fin M ↦ (clampUnit (v n k.castSucc) + 1) / 2
      let sumW := ∑ k : Fin M, w k
      if sumW = 0 then 0 else (w m / sumW) * tot := by rfl

/-- Surjectivity of the Scenario 3 continuous action mapping whenever `0 < Pmax`. -/
theorem noma3ActionMap_surjective {N M : ℕ} {Pmax : ℝ} (hP : 0 < Pmax) :
    Function.Surjective (noma3ActionMap (N := N) (M := M) hP.le) := by
  intro act
  let S : Fin N → ℝ := fun n ↦ ∑ m : Fin M, act.power n m
  let v : Fin N → Fin (M + 1) → ℝ := fun n ↦ Fin.lastCases (2 * (S n / Pmax) - 1)
    (fun m ↦ if S n = 0 then -1 else 2 * (act.power n m / S n) - 1)
  refine ⟨v, ?_⟩; ext n m
  have hS_nn : 0 ≤ S n := Finset.sum_nonneg fun k _ ↦ act.power_nonneg n k
  have htot : Pmax * (clampUnit (v n ⟨M, Nat.lt_succ_self M⟩) + 1) / 2 = S n := by
    rw [show v n ⟨M, Nat.lt_succ_self M⟩ = 2 * (S n / Pmax) - 1 from Fin.lastCases_last,
      mul_div_assoc, clampUnit_scale_unit (div_nonneg hS_nn hP.le)
        ((div_le_one hP).mpr (act.power_sum_le n)), mul_div_cancel₀ _ hP.ne']
  rw [noma3ActionMap_power]; dsimp only
  by_cases hS0 : S n = 0
  · have hsum0 : (∑ k : Fin M, (clampUnit (v n k.castSucc) + 1) / 2) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [show v n k.castSucc = -1 by
          dsimp only [v]; rw [Fin.lastCases_castSucc, ite_eq_left_iff.mpr fun h ↦ absurd hS0 h],
          clampUnit_eq_self le_rfl (by norm_num)]; norm_num
    have hap0 : act.power n m = 0 := (Finset.sum_eq_zero_iff_of_nonneg
      fun k _ ↦ act.power_nonneg n k).mp hS0 m (Finset.mem_univ m)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsum0 h, hap0]
  · have hS_pos : 0 < S n := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hw_eq (k : Fin M) : (clampUnit (v n k.castSucc) + 1) / 2 = act.power n k / S n := by
      rw [show v n k.castSucc = 2 * (act.power n k / S n) - 1 by
        dsimp only [v]; rw [Fin.lastCases_castSucc, ite_eq_right_iff.mpr fun h ↦ absurd h hS0]]
      exact clampUnit_scale_unit (div_nonneg (act.power_nonneg n k) hS_nn) ((div_le_one hS_pos).mpr
        (Finset.single_le_sum (fun j _ ↦ act.power_nonneg n j) (Finset.mem_univ k)))
    have hsum1 : (∑ k : Fin M, (clampUnit (v n k.castSucc) + 1) / 2) = 1 := by
      simp_rw [hw_eq, ← Finset.sum_div]; exact div_self hS0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (hsum1.symm.trans h) one_ne_zero, hsum1, div_one,
      hw_eq m, htot, div_mul_cancel₀ _ hS0]

end ActionMappings

/-! ### 3. Non-Vacuity Witnesses, Sharpness Counterexamples, and Source Discrepancies -/
section WitnessesAndErrata

private lemma le_perronRoot_diag {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (hnn : ∀ i j, 0 ≤ A i j) (i₀ : n) (hi₀ : 0 < A i₀ i₀) : A i₀ i₀ ≤ perronRoot A := by
  classical
  let S : Set n := {i₀}
  have hnnS : ∀ x y : S, 0 ≤ submatrixClass A S x y := fun x y ↦ hnn x.1 y.1
  have hirr : (submatrixClass A S).IsIrreducible := by
    rw [isIrreducible_iff_forall_hasAccess hnnS]; intro x y; refine ⟨1, le_rfl, ?_⟩
    rw [pow_one, submatrixClass_apply, x.2, y.2]; exact hi₀
  have heig : submatrixClass A S *ᵥ (fun _ : S ↦ (1 : ℝ)) =
      A i₀ i₀ • (fun _ : S ↦ (1 : ℝ)) := by
    ext x
    have huniv : (Finset.univ : Finset S) = {⟨i₀, rfl⟩} := by ext y; simp [S, Subtype.ext_iff]
    simp only [mulVec, dotProduct, huniv, Finset.sum_singleton, submatrixClass_apply,
      Pi.smul_apply, smul_eq_mul, mul_one]; rw [x.2]
  exact (perronRoot_eq_of_isIrreducible_mulVec hirr hi₀.le (fun _ ↦ zero_lt_one) heig) ▸
    perronRoot_submatrixClass_le hnn S

private lemma posDef_two_by_two (a b d : ℝ) (ha : 0 < a) (hdet : b ^ 2 < a * d) :
    (Matrix.of ![![a, b], ![b, d]]).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, d]]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (M *ᵥ x) = a * x 0 ^ 2 + 2 * b * (x 0 * x 1) + d * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, M, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hquad]
  have hsq : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; exact hx (by ext i; fin_cases i <;> simp [h])
  have hcomp : a * (a * x 0 ^ 2 + 2 * b * (x 0 * x 1) + d * x 1 ^ 2) =
      (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2 := by ring
  have hpos_prod : 0 < (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2 := by
    by_cases hx1 : x 1 = 0
    · exact (show (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2 = (a * x 0) ^ 2 by
        simp [hx1]) ▸ sq_pos_of_ne_zero (mul_ne_zero ha.ne' (hsq.resolve_right (not_not.mpr hx1)))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hx1))
  exact pos_of_mul_pos_right (hcomp ▸ hpos_prod) ha.le

/-- Concrete non-vacuity plant matrix `[[1.1, 0.2], [0, 1]]`. -/
def exPlantA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(11 / 10 : ℝ), 1 / 5], ![0, 1]]
/-- Concrete positive-definite steady-state local Kalman filter covariance `Pbar`. -/
def exPlantPbar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
/-- Concrete positive-definite process noise covariance `W = 2 Pbar - A Pbar A^T`. -/
def exPlantW : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • exPlantPbar - exPlantA * exPlantPbar * exPlantAᵀ
/-- Concrete positive-definite measurement noise covariance `V = 2 Pbar` for `C = I`. -/
def exPlantV : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • exPlantPbar
/-- Non-constant positive channel gain function on `Bool`. -/
def exGain : Bool → ℝ := fun b ↦ if b then 10 else 1 / 10
/-- Complex channel gain coefficient matching `exGain`. -/
def exCoeff : Bool → ℂ := fun b ↦ ((Real.sqrt (exGain b) : ℝ) : ℂ)
/-- Non-uniform `4 × 4` positive stochastic Markov matrix on `Fin 2 → Bool` (`0.4` diagonal, `0.2`
off-diagonal). -/
def exChannelMat : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ :=
  Matrix.of fun i j ↦ if i = j then (2 / 5 : ℝ) else 1 / 5

/-- Joint non-vacuity witness for a `3`-sensor, `2`-channel system with non-trivial `2 × 2` plant
dynamics, positive-definite steady-state Kalman covariances, non-uniform irreducible Markov fading
channels, and joint spectral stability `< 1`. -/
theorem nonvacuity_sufficient_witness :
    let N : ℕ := 3; let M : ℕ := 2
    let Pmax : ℝ := 100; let σSq : ℝ := 1; let b : ℝ := 1; let l : ℝ := 10
    let A : Fin N → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ exPlantA
    let W : Fin N → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ exPlantW
    let Pbar : Fin N → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ exPlantPbar
    let Mmat : Fin N → Matrix (Fin M → Bool) (Fin M → Bool) ℝ := fun _ ↦ exChannelMat
    M < N ∧ 0 < Pmax ∧ 0 < σSq ∧ 0 ≤ b ∧ 0 < l ∧
      (∀ s : Bool, 0 < exGain s) ∧ (∀ s : Bool, ‖exCoeff s‖ ^ 2 = exGain s) ∧
      (∀ n : Fin N, (W n).PosDef ∧ (Pbar n).PosDef ∧ exPlantV.PosDef ∧
        IsSteadyStateKfCov (A n) (1 : Matrix (Fin 2) (Fin 2) ℝ) (W n) exPlantV (Pbar n)) ∧
      (∀ n : Fin N, (∀ i j, 0 ≤ Mmat n i j) ∧ (∀ i, ∑ j, Mmat n i j = 1) ∧
        (Mmat n).IsIrreducible) ∧
      (Finset.univ.sup' Finset.univ_nonempty (fun n ↦ plantSpectralRadius (A n) ^ 2) *
        Finset.univ.sup' Finset.univ_nonempty
          (fun n ↦ channelStabilityRadius exGain Pmax σSq b l (Mmat n))) < 1 := by
  intro N M Pmax σSq b l A W Pbar Mmat
  have hgain : ∀ s : Bool, 0 < exGain s := fun s ↦ by cases s <;> norm_num [exGain]
  have hcoeff : ∀ s : Bool, ‖exCoeff s‖ ^ 2 = exGain s := fun s ↦ by
    dsimp only [exCoeff]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hgain s).le]
  have hPbar_pd : exPlantPbar.PosDef := posDef_two_by_two 2 1 2 (by norm_num) (by norm_num)
  have hW_eq : exPlantW = Matrix.of ![![(53 / 50 : ℝ), 1 / 2], ![1 / 2, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> (
      simp only [exPlantW, exPlantPbar, exPlantA, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  have hW_pd : exPlantW.PosDef :=
    hW_eq ▸ posDef_two_by_two (53 / 50) (1 / 2) 2 (by norm_num) (by norm_num)
  have hKF : IsSteadyStateKfCov exPlantA (1 : Matrix (Fin 2) (Fin 2) ℝ) exPlantW exPlantV
      exPlantPbar := by
    rw [isSteadyStateKfCov_def, localKfPriorCov_eq, localKfPosteriorCov_eq_sub,
      ProbabilityTheory.kalmanFilterGain_def]
    have hprior : exPlantA * exPlantPbar * exPlantAᵀ + exPlantW = (2 : ℝ) • exPlantPbar := by
      dsimp only [exPlantW]; abel
    have hsum : (2 : ℝ) • exPlantPbar + exPlantV = (4 : ℝ) • exPlantPbar := by
      dsimp only [exPlantV]; ext i j; simp; ring
    rw [hprior, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one, hsum]
    have hexInv : Invertible exPlantPbar := hPbar_pd.isUnit.invertible
    rw [show ((4 : ℝ) • exPlantPbar)⁻¹ = (4 : ℝ)⁻¹ • exPlantPbar⁻¹ from Matrix.inv_eq_right_inv
      (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_inv_of_invertible]; norm_num)]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_inv_of_invertible,
      Matrix.one_mul]; ext i j; simp; ring
  have hM_nn (i j) : 0 ≤ exChannelMat i j := by dsimp [exChannelMat]; split_ifs <;> norm_num
  have hM_row (i : Fin 2 → Bool) : ∑ j : Fin 2 → Bool, exChannelMat i j = 1 := by
    rw [Finset.sum_congr rfl fun j _ ↦ show exChannelMat i j =
        (1 / 5 : ℝ) + (if j = i then 1 / 5 else 0) by
      by_cases hij : i = j <;> simp [exChannelMat, hij, eq_comm]; norm_num]
    simp [Finset.sum_add_distrib, Fintype.card_bool]; norm_num
  have hM_irr : exChannelMat.IsIrreducible := (Matrix.isIrreducible_iff_exists_pow_pos hM_nn).mpr
    fun i j ↦ ⟨1, one_pos, by rw [pow_one]; dsimp [exChannelMat]; split_ifs <;> norm_num⟩
  have hρ2 : plantSpectralRadius exPlantA ^ 2 < 49 / 25 := by
    have hAnn (i j : Fin 2) : 0 ≤ exPlantA i j := by
      fin_cases i <;> fin_cases j <;> (dsimp [exPlantA]; norm_num)
    have hlt : plantSpectralRadius exPlantA < 7 / 5 := by
      have hrow (i : Fin 2) : ∑ j : Fin 2, (exPlantA ^ 1) i j < 7 / 5 := by
        rw [pow_one, Fin.sum_univ_two]; fin_cases i <;> simp [exPlantA] <;> norm_num
      rw [plantSpectralRadius_def, ← pow_one (perronRoot exPlantA)]
      exact Matrix.perronRoot_lt_of_pow_rowSum_lt hAnn one_pos hrow
    have hnn : 0 ≤ plantSpectralRadius exPlantA :=
      plantSpectralRadius_def exPlantA ▸ perronRoot_nonneg _
    nlinarith
  have hψ_lt (g : Fin 2 → Bool) : psiEntry exGain Pmax σSq b l g < 1 / 2 := by
    rw [psiEntry_apply]
    have hγ_lb : (10 : ℝ) ≤ bestChannelGain exGain g * Pmax / σSq := by
      have hgl : (1 / 10 : ℝ) ≤ exGain (g 0) := by cases g 0 <;> norm_num [exGain]
      have := hgl.trans (le_bestChannelGain exGain g 0); dsimp only [Pmax, σSq]; linarith
    rw [shortPacketBler_of_pos (by linarith), ← ProbabilityTheory.gaussianQ_zero]
    refine ProbabilityTheory.strictAnti_gaussianQ ?_; rw [shortPacketArg_apply]
    have hcap : (1 : ℝ) < shannonCapacity (bestChannelGain exGain g * Pmax / σSq) := by
      rw [shannonCapacity_apply]
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
        _ < Real.logb 2 (1 + bestChannelGain exGain g * Pmax / σSq) :=
          Real.logb_lt_logb one_lt_two zero_lt_two (by linarith)
    exact div_pos (by dsimp only [b, l]; linarith) (Real.sqrt_pos.mpr
      (div_pos (channelDispersion_pos_of_pos (by linarith)) (by norm_num [l])))
  have hlam_lt : channelStabilityRadius exGain Pmax σSq b l exChannelMat < 1 / 2 := by
    rw [channelStabilityRadius_def, ← pow_one (perronRoot _)]
    exact Matrix.perronRoot_lt_of_pow_rowSum_lt
      (weightedChannelMatrix_nonneg exGain Pmax σSq b l hM_nn) one_pos fun i ↦ by
        rw [pow_one]; simpa only [weightedChannelMatrix_apply, ← Finset.mul_sum, hM_row i,
          mul_one] using hψ_lt i
  refine ⟨by omega, by norm_num, by norm_num, by norm_num, by norm_num, hgain, hcoeff,
    fun _ ↦ ⟨hW_pd, hPbar_pd, hPbar_pd.smul (by norm_num), hKF⟩,
    fun _ ↦ ⟨hM_nn, hM_row, hM_irr⟩, ?_⟩
  simp only [A, Mmat, Finset.sup'_const]
  nlinarith [channelStabilityRadius_nonneg exGain Pmax σSq b l exChannelMat]

/-- Concrete upper-triangular plant matrix `[[2, 1], [0, 2]]` for necessity sharpness. -/
def sharpPlantA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![0, 2]]
/-- Concrete two-state symmetric irreducible stochastic channel matrix for necessity sharpness. -/
def sharpChannelMat : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℝ := Matrix.of fun _ _ ↦ 1 / 2

/-- Sharpness witness for the necessary stability condition (`N = 2, M = 1`,
`A = [[2, 1], [0, 2]]`, `b = 100, l = 1, Pmax = 1, σSq = 1`), showing that all model hypotheses hold
while `ρ(A)^2 λ > 1`. -/
theorem sharpness_necessity_witness :
    let N : ℕ := 2; let M : ℕ := 1
    let Pmax : ℝ := 1; let σSq : ℝ := 1; let b : ℝ := 100; let l : ℝ := 1
    let gain : Bool → ℝ := fun _ ↦ 1; let coeff : Bool → ℂ := fun _ ↦ 1
    let A : Fin N → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ sharpPlantA
    let W : Fin N → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Pbar : Fin N → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Mmat : Fin N → Matrix (Fin M → Bool) (Fin M → Bool) ℝ := fun _ ↦ sharpChannelMat
    M < N ∧ 0 < Pmax ∧ 0 < σSq ∧ 0 ≤ b ∧ 0 < l ∧
      (∀ s : Bool, 0 < gain s) ∧ (∀ s : Bool, ‖coeff s‖ ^ 2 = gain s) ∧
      (∀ n : Fin N, (W n).PosDef ∧ (Pbar n).PosDef) ∧
      (∀ n : Fin N, (∀ i j, 0 ≤ Mmat n i j) ∧ (∀ i, ∑ j, Mmat n i j = 1) ∧
        (Mmat n).IsIrreducible) ∧
      ∀ n : Fin N, 1 < plantSpectralRadius (A n) ^ 2 *
        channelStabilityRadius gain Pmax σSq b l (Mmat n) := by
  intro N M Pmax σSq b l gain coeff A W Pbar Mmat
  have hM_nn (i j) : 0 ≤ sharpChannelMat i j := by simp [sharpChannelMat]
  have hM_row (i : Fin 1 → Bool) : ∑ j : Fin 1 → Bool, sharpChannelMat i j = 1 := by
    have hval (j : Fin 1 → Bool) : sharpChannelMat i j = 1 / 2 := rfl
    simp_rw [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, pow_one]
    norm_num
  have hM_irr : sharpChannelMat.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hM_nn]; intro i j; refine ⟨1, one_pos, ?_⟩
    rw [pow_one]; norm_num [sharpChannelMat]
  have hρ_ge : (2 : ℝ) ≤ plantSpectralRadius sharpPlantA := by
    rw [plantSpectralRadius_def]; exact le_perronRoot_diag sharpPlantA
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sharpPlantA]) 0 (by simp [sharpPlantA])
  have hψ_gt (g : Fin 1 → Bool) : (1 / 2 : ℝ) < psiEntry gain Pmax σSq b l g := by
    rw [psiEntry_apply, show bestChannelGain gain g = 1 by simp [bestChannelGain_apply, gain]]
    dsimp only [Pmax, σSq, b, l]; rw [mul_one, div_one, shortPacketBler_of_pos zero_lt_one]
    refine ProbabilityTheory.half_lt_gaussianQ_of_neg ?_
    rw [shortPacketArg_apply, shannonCapacity_apply, show Real.logb 2 (1 + 1) = 1 by
      rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two], div_one]
    exact div_neg_of_neg_of_pos (by norm_num)
      (Real.sqrt_pos.mpr (div_pos (channelDispersion_pos_of_pos zero_lt_one) zero_lt_one))
  have hlam_ge : (1 / 2 : ℝ) ≤ channelStabilityRadius gain Pmax σSq b l sharpChannelMat := by
    rw [channelStabilityRadius_def]
    refine Matrix.le_perronRoot_of_le_rowSum
      (weightedChannelMatrix_nonneg gain Pmax σSq b l hM_nn) (by norm_num) fun i ↦ ?_
    simpa only [weightedChannelMatrix_apply, ← Finset.mul_sum, hM_row i, mul_one]
      using (hψ_gt i).le
  refine ⟨by omega, by norm_num, by norm_num, by norm_num, by norm_num, fun _ ↦ zero_lt_one,
    fun _ ↦ by norm_num [coeff, gain], fun _ ↦ ⟨Matrix.PosDef.one, Matrix.PosDef.one⟩,
    fun _ ↦ ⟨hM_nn, hM_row, hM_irr⟩, fun _ ↦ ?_⟩
  change 1 < plantSpectralRadius sharpPlantA ^ 2 *
    channelStabilityRadius gain Pmax σSq b l sharpChannelMat; nlinarith

/-- Compiling counterexample to the literal NOMA-2 decoding failure probability formula: for
`N = 3, M = 1` with all three sensors sharing channel `0` at equal positive power and gain,
the literal formula differs from the repaired product formula at the third sensor. -/
theorem errata_eq12_counterexample :
    let gain : Bool → ℝ := fun _ ↦ 1
    let g : Fin 3 → Fin 1 → Bool := fun _ _ ↦ true
    let a : Noma2Action 3 1 1 :=
      { discrete := (noma2DiscreteEquiv 3 1).symm (fun _ ↦ some 0)
        power := fun _ ↦ 1
        power_nonneg := fun _ ↦ zero_le_one
        power_le := fun _ ↦ le_rfl }
    noma2FailProb gain 1 0 1 g a ⟨2, by omega⟩ ≠
      noma2FailProbRepaired gain 1 0 1 g a ⟨2, by omega⟩ := by
  intro gain g a
  have hrx : noma2RxPower gain g a = fun _ ↦ 1 := by
    funext n; simp [noma2RxPower_apply, a, gain]
  have hord : noma2SicOrder (noma2RxPower gain g a) = Equiv.refl (Fin 3) := by
    rw [hrx]; exact noma2SicOrder_eq_refl_of_antitone fun _ _ _ ↦ le_rfl
  have hsame (i j : Fin 3) : noma2SameChannel a.discrete i j = 1 := by
    rw [noma2SameChannel_eq_ite]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨0, by simp [a], by simp [a]⟩ h
  have hsinr (k : Fin 3) :
      noma2RankSinr gain 1 g a k = 1 / ((∑ i : Fin 3, if k < i then (1 : ℝ) else 0) + 1) := by
    rw [noma2RankSinr_apply]; dsimp only
    rw [hrx, show noma2SicOrder (fun _ : Fin 3 ↦ (1 : ℝ)) = Equiv.refl (Fin 3) from hrx ▸ hord]
    simp only [Equiv.refl_apply, hsame, one_mul]
  have hsinr0 : noma2RankSinr gain 1 g a 0 = 1 / 3 := by
    rw [hsinr, Fin.sum_univ_three]; simp; norm_num
  have hsinr1 : noma2RankSinr gain 1 g a 1 = 1 / 2 := by
    rw [hsinr, Fin.sum_univ_three]; simp; norm_num
  have hsinr2 : noma2RankSinr gain 1 g a 2 = 1 := by rw [hsinr, Fin.sum_univ_three]; simp
  set ε0 := shortPacketBler 0 1 (1 / 3); set ε1 := shortPacketBler 0 1 (1 / 2)
  set ε2 := shortPacketBler 0 1 1
  have hlit0 : noma2FailProbRank gain 1 0 1 g a 0 = ε0 := by
    rw [show (0 : Fin 3) = ⟨0, by omega⟩ from rfl, noma2FailProbRank_zero gain 1 0 1 g a
      (by omega), show noma2RankSinr gain 1 g a ⟨0, by omega⟩ = 1 / 3 from hsinr0]
  have hlit1 : noma2FailProbRank gain 1 0 1 g a 1 = 1 - (1 - ε0) * (1 - ε1) := by
    rw [noma2FailProbRank_eq_one_sub_prod, show Finset.Iic (1 : Fin 3) = {0, 1} by decide,
      Finset.prod_pair (by decide), noma2LitCoeff_apply_lt (by decide : (0 : Fin 3) < 1),
      noma2LitCoeff_apply_self, hord]
    simp only [Equiv.refl_apply, hsame, one_mul, hlit0, hsinr1]; rfl
  have hlit2 : noma2FailProb gain 1 0 1 g a 2 = 1 - (1 - ε0) ^ 2 * (1 - ε1) * (1 - ε2) := by
    rw [noma2FailProb_apply, hord, Equiv.refl_symm, Equiv.refl_apply,
      noma2FailProbRank_eq_one_sub_prod, show Finset.Iic (2 : Fin 3) = {0, 1, 2} by decide,
      Finset.prod_insert (by decide), Finset.prod_pair (by decide),
      noma2LitCoeff_apply_lt (by decide : (0 : Fin 3) < 2),
      noma2LitCoeff_apply_lt (by decide : (1 : Fin 3) < 2), noma2LitCoeff_apply_self, hord]
    simp only [Equiv.refl_apply, hsame, one_mul, hlit0, hlit1, hsinr2]; ring
  have hrep2 : noma2FailProbRepaired gain 1 0 1 g a 2 = 1 - (1 - ε0) * (1 - ε1) * (1 - ε2) := by
    rw [noma2FailProbRepaired_apply, hord, Equiv.refl_symm, Equiv.refl_apply,
      noma2FailProbRepairedRank_eq_one_sub_prod, show Finset.Iic (2 : Fin 3) = {0, 1, 2} by decide,
      Finset.prod_insert (by decide), Finset.prod_pair (by decide),
      noma2RepairedCoeff_apply_lt (by decide : (0 : Fin 3) < 2),
      noma2RepairedCoeff_apply_lt (by decide : (1 : Fin 3) < 2),
      noma2RepairedCoeff_apply_self, hord]
    simp only [Equiv.refl_apply, hsame, one_mul, hsinr0, hsinr1, hsinr2]; ring
  change noma2FailProb gain 1 0 1 g a 2 ≠ noma2FailProbRepaired gain 1 0 1 g a 2
  rw [hlit2, hrep2]
  have h1 : 0 < 1 - ε0 := sub_pos.mpr (shortPacketBler_lt_one_of_pos (by norm_num))
  have h2 : 0 < 1 - ε1 := sub_pos.mpr (shortPacketBler_lt_one_of_pos (by norm_num))
  have h3 : 0 < 1 - ε2 := sub_pos.mpr (shortPacketBler_lt_one_of_pos zero_lt_one)
  have hε0 : 0 < ε0 := shortPacketBler_pos _ _ _
  intro heq; exact (by positivity : 0 < (1 - ε0) * ε0 * (1 - ε1) * (1 - ε2)).ne' (by linarith)

/-- Compiling counterexample to the unshifted time-index mismatch between the same-slot covariance
reset rule and the one-step-delayed AoI covariance formula `f_n^1(Pbar) = A Pbar A^T + W`: for the
positive-definite steady-state system `(A, C, W, V, Pbar) = (1, 1, 1, 2, 1)`,
`IsSteadyStateKfCov A C W V Pbar` holds while `covIterate A W 1 Pbar = 2 ≠ 1 = Pbar`. -/
theorem errata_eq20_eq22_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let V : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let Pbar : Matrix (Fin 1) (Fin 1) ℝ := 1
    W.PosDef ∧ V.PosDef ∧ Pbar.PosDef ∧ IsSteadyStateKfCov A C W V Pbar ∧
      (covIterate A W 1 Pbar) 0 0 = 2 ∧ Pbar 0 0 = 1 ∧
      (covIterate A W 1 Pbar) 0 0 ≠ Pbar 0 0 ∧ plantCost A W Pbar 1 ≠ Pbar.trace := by
  intro A C W V Pbar
  have hV_pd : V.PosDef := Matrix.PosDef.one.smul zero_lt_two
  have hKF : IsSteadyStateKfCov A C W V Pbar := by
    rw [isSteadyStateKfCov_def, localKfPriorCov_eq, localKfPosteriorCov_eq_sub,
      ProbabilityTheory.kalmanFilterGain_def]
    have hprior : A * Pbar * Aᵀ + W = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [A, W, Pbar]; norm_num
    have hsum : (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + V =
        (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      dsimp only [V]; ext i j; simp; ring
    rw [hprior, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one, hsum]
    have hinv : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        (4 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := Matrix.inv_eq_right_inv (by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]; norm_num)
    rw [hinv]; ext i j; fin_cases i; fin_cases j; simp [Pbar]; norm_num
  have hcov : covIterate A W 1 Pbar = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [covIterate_one]; ext i j; fin_cases i; fin_cases j; simp [A, W, Pbar]; norm_num
  have h00 : (covIterate A W 1 Pbar) 0 0 = 2 := by rw [hcov]; simp
  have hcost : plantCost A W Pbar 1 = 2 := by
    rw [plantCost_def, PNat.val_ofNat, hcov, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin]; norm_num
  exact ⟨Matrix.PosDef.one, hV_pd, Matrix.PosDef.one, hKF, h00, by simp [Pbar],
    by simp [h00, Pbar], by simp [hcost, Pbar]⟩

/-- Compiling counterexample to the claimed Scenario 2 actor output dimension `2 N ⌈log₂(M + 1)⌉`:
because each sensor receives `⌈log₂(M + 1)⌉` binary channel bits plus `1` power-control scalar and
the Gaussian actor outputs mean and standard deviation per virtual coordinate, the actual output
count is `2 N (⌈log₂(M + 1)⌉ + 1)` (`18 ≠ 12` for `N = 3, M = 2`, and strictly larger for all
`N > 0`). -/
theorem errata_noma2_actor_dim_counterexample :
    (∀ N M : ℕ, 0 < N →
      2 * N * Nat.clog 2 (M + 1) < 2 * (N * Nat.clog 2 (M + 1) + N)) ∧
    (2 * 3 * Nat.clog 2 (2 + 1) = 12 ∧ 2 * (3 * Nat.clog 2 (2 + 1) + 3) = 18) := by
  refine ⟨fun N M hN ↦ ?_, by decide, by decide⟩
  nlinarith

/-- Compiling counterexample to the claim that the Scenario 3 IRC combiner
`c_n(t)^T = h_n^H R_n⁻¹` lies in `ℝ^M`: for `N = 1, M = 1, σ² = 1, Pmax = 1` with unit-gain
complex channel coefficient `I`, the combiner coordinate has imaginary part `-1 ≠ 0`. -/
theorem errata_eq18_combiner_complex :
    let a : Noma3Action 1 1 1 :=
      { power := fun _ _ ↦ 1
        power_nonneg := fun _ _ ↦ zero_le_one
        power_sum_le := fun _ ↦ by simp }
    let coeff : Unit → ℂ := fun _ ↦ Complex.I
    let g : Fin 1 → Fin 1 → Unit := fun _ _ ↦ ()
    ‖coeff ()‖ ^ 2 = (1 : ℝ) ∧
      (ircCombiner 1 a coeff g 0 ∅ 0).im = -1 ∧ (ircCombiner 1 a coeff g 0 ∅ 0).im ≠ 0 := by
  intro a coeff g
  have hcov : ircInterfCov 1 a coeff g (∅ : Finset (Fin 1)) = 1 := by
    rw [ircInterfCov_eq_smul_one_of_zero 1 a coeff g ∅ (by simp), Complex.ofReal_one, one_smul]
  have him : (ircCombiner 1 a coeff g 0 ∅ 0).im = -1 := by
    rw [ircCombiner_apply, hcov, Matrix.inv_eq_right_inv (Matrix.mul_one 1), Matrix.vecMul_one,
      Pi.star_apply, noma3SignalVec_apply]
    simp [a, coeff]
  exact ⟨by simp [coeff], him, by rw [him]; norm_num⟩

end WitnessesAndErrata
end Papers.arxiv_2205_12267
end
end
