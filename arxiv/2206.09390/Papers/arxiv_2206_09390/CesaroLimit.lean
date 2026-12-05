module

public import Papers.arxiv_2206_09390.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Existence of the Cesàro Risk Limit and $\delta$-Restart Perturbation

Proof of existence of the finite-horizon Cesàro quadratic risk limit for every deterministic
$S$-state estimation procedure and every $\theta \in [0, 1]$ (`arXiv:2206.09390v1`, Section 1,
`eq:MSE`, footnote 1, line 89), together with the reachable subspace restriction and
$\delta$-restart perturbation continuity as $\delta \to 0^+$ used in the Leighton–Rivest lower
bound.

## Main declarations

* `Papers.arxiv_2206_09390.tendsto_cesaroRiskAt`: convergence of `cesaroRiskAt proc θ n` to
  `asymptoticRisk proc θ` for all $\theta \in [0, 1]$.
* `Papers.arxiv_2206_09390.ReachState`, `restartMat`, `restartStat`, `restartRisk`:
  reachable subspace and $\delta$-restart perturbation chain.
* `Papers.arxiv_2206_09390.tendsto_restartRisk_nhdsWithin_zero`: continuity of the perturbed
  stationary quadratic risk at $\delta \to 0^+$.

## Source correspondence

`estimation_colt.tex` (`arXiv:2206.09390v1`):
* Section 1 (`eq:MSE`, footnote 1, line 89): `tendsto_cesaroRiskAt`.
* Section 1 (lines 114 & 135–140, citing Leighton & Rivest 1986): $\delta$-restart perturbation
  reduction (`tendsto_restartRisk_nhdsWithin_zero`).
-/

public section

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2206_09390
/-! ### 1. Existence of the Cesàro Risk Limit for Finite-State Chains -/

private noncomputable def cesaroMat {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (n : ℕ) : Matrix V V ℝ :=
  (1 / (n : ℝ)) • ∑ t ∈ Finset.range n, P ^ t

private lemma pow_apply_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsStochasticMatrix P) (k : ℕ) (i j : V) :
    (P ^ k) i j ≤ 1 :=
  (Finset.single_le_sum (fun m _ ↦ (hP.pow k).1 i m) (Finset.mem_univ j)).trans_eq
    ((hP.pow k).2 i)

private lemma cesaroMat_mem_box {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsStochasticMatrix P) {n : ℕ} (hn : 1 ≤ n) :
    cesaroMat P n ∈ {A : Matrix V V ℝ | ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1} := by
  intro i j
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  simp only [cesaroMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Set.mem_Icc]
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ (hP.pow t).1 i j), ?_⟩
  rw [one_div, inv_mul_le_iff₀ hnpos]
  exact (Finset.sum_le_sum fun t _ ↦ pow_apply_le_one hP t i j).trans_eq (by simp)

private lemma isCompact_stochBox (V : Type*) :
    IsCompact {A : Matrix V V ℝ | ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1} := by
  have heq : {A : Matrix V V ℝ | ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1} =
      Set.pi Set.univ fun _ : V ↦ Set.pi Set.univ fun _ : V ↦ Set.Icc (0 : ℝ) 1 := by
    ext A; exact ⟨fun h i _ j _ ↦ h i j, fun h i j ↦ h i trivial j trivial⟩
  rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma tendsto_matrix_mul {V : Type*} [Fintype V]
    {A B : ℕ → Matrix V V ℝ} {A₀ B₀ : Matrix V V ℝ}
    (hA : Tendsto A atTop (𝓝 A₀)) (hB : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (fun n ↦ A n * B n) atTop (𝓝 (A₀ * B₀)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum Finset.univ fun k _ ↦
    ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hA) i)) k).mul
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hB) k)) j)

private lemma cesaroMat_mul_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (n : ℕ) :
    cesaroMat P n * (1 - P) = (1 / (n : ℝ)) • (1 - P ^ n) := by
  rw [cesaroMat, Matrix.smul_mul]; congr 1
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sum_mul]; simp_rw [← pow_succ]
  have htel := Finset.sum_range_sub' (fun t ↦ P ^ t) n
  rwa [Finset.sum_sub_distrib, pow_zero] at htel

private lemma sub_one_mul_cesaroMat {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (n : ℕ) :
    (1 - P) * cesaroMat P n = (1 / (n : ℝ)) • (1 - P ^ n) := by
  rw [cesaroMat, Matrix.mul_smul]; congr 1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sum]; simp_rw [← pow_succ']
  have htel := Finset.sum_range_sub' (fun t ↦ P ^ t) n
  rwa [Finset.sum_sub_distrib, pow_zero] at htel

private lemma tendsto_one_div_smul_sub_pow {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsStochasticMatrix P) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) • (1 - P ^ n)) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul]
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ 2 * (1 / (n : ℝ))) ?_ ?_
  · refine Eventually.of_forall fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have h01 : (1 : Matrix V V ℝ) i j ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [Matrix.one_apply]; split_ifs <;> norm_num
    have h2 : 0 ≤ (P ^ n) i j := (hP.pow n).1 i j
    have h3 : (P ^ n) i j ≤ 1 := pow_apply_le_one hP n i j
    have habs : |(1 : Matrix V V ℝ) i j - (P ^ n) i j| ≤ 2 :=
      abs_le.mpr ⟨by linarith [h01.1], by linarith [h01.2]⟩
    calc _ ≤ (1 / (n : ℝ)) * 2 := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = 2 * (1 / (n : ℝ)) := mul_comm _ _
  · simpa [mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat

private lemma cesaroMat_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    {P P_lim : Matrix V V ℝ} (hP : IsStochasticMatrix P)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (fun k ↦ cesaroMat P (φ k)) atTop (𝓝 P_lim)) :
    P_lim * P = P_lim ∧ P * P_lim = P_lim := by
  have h1 : Tendsto (fun k ↦ cesaroMat P (φ k) * (1 - P)) atTop (𝓝 0) := by
    simp_rw [cesaroMat_mul_sub_one]; exact (tendsto_one_div_smul_sub_pow hP).comp hφ
  have h2 : Tendsto (fun k ↦ (1 - P) * cesaroMat P (φ k)) atTop (𝓝 0) := by
    simp_rw [sub_one_mul_cesaroMat]; exact (tendsto_one_div_smul_sub_pow hP).comp hφ
  have hsub1 : P_lim * (1 - P) = 0 :=
    tendsto_nhds_unique (tendsto_matrix_mul hlim tendsto_const_nhds) h1
  have hsub2 : (1 - P) * P_lim = 0 :=
    tendsto_nhds_unique (tendsto_matrix_mul tendsto_const_nhds hlim) h2
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hsub1
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hsub2
  exact ⟨hsub1.symm, hsub2.symm⟩

private lemma mul_cesaroMat_of_mul_eq {V : Type*} [Fintype V] [DecidableEq V]
    {P P_lim : Matrix V V ℝ} (hPP1 : P_lim * P = P_lim) (hPP2 : P * P_lim = P_lim)
    {m : ℕ} (hm : 1 ≤ m) :
    P_lim * cesaroMat P m = P_lim ∧ cesaroMat P m * P_lim = P_lim := by
  have hpow : ∀ t : ℕ, P_lim * P ^ t = P_lim ∧ P ^ t * P_lim = P_lim := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => exact ⟨by rw [pow_succ', ← Matrix.mul_assoc, hPP1, ih.1],
        by rw [pow_succ, Matrix.mul_assoc, hPP2, ih.2]⟩
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_⟩
  · rw [cesaroMat, Matrix.mul_smul, Matrix.mul_sum]
    simp_rw [(hpow _).1, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, one_div_mul_cancel hmpos.ne', one_smul]
  · rw [cesaroMat, Matrix.smul_mul, Matrix.sum_mul]
    simp_rw [(hpow _).2, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, one_div_mul_cancel hmpos.ne', one_smul]

private lemma exists_tendsto_cesaroMat {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : IsStochasticMatrix P) :
    ∃ P_lim : Matrix V V ℝ, Tendsto (cesaroMat P) atTop (𝓝 P_lim) := by
  have : FirstCountableTopology (Matrix V V ℝ) :=
    inferInstanceAs (FirstCountableTopology (V → V → ℝ))
  obtain ⟨P_lim, _, φ₀, hφ₀_mono, hφ₀_lim⟩ := (isCompact_stochBox V).tendsto_subseq
    (x := fun k ↦ cesaroMat P (k + 1)) fun k ↦ cesaroMat_mem_box hP (by omega)
  obtain ⟨hPP1, hPP2⟩ := cesaroMat_mul_self hP
    (Filter.tendsto_atTop_mono (fun k ↦ Nat.le_add_right (φ₀ k) 1) hφ₀_mono.tendsto_atTop) hφ₀_lim
  refine ⟨P_lim, tendsto_of_subseq_tendsto fun ns hns ↦ ?_⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hns.eventually (eventually_ge_atTop 1))
  obtain ⟨P_lim', _, ψ, hψ_mono, hψ_lim⟩ := (isCompact_stochBox V).tendsto_subseq
    (x := fun k ↦ cesaroMat P (ns (k + K₀))) fun k ↦
      cesaroMat_mem_box hP (hK₀ (k + K₀) (by omega))
  let ms : ℕ → ℕ := fun k ↦ ψ k + K₀
  obtain ⟨hP'P1, hP'P2⟩ := cesaroMat_mul_self hP
    (hns.comp (Filter.tendsto_atTop_mono (fun k ↦ Nat.le_add_right (ψ k) K₀)
      hψ_mono.tendsto_atTop)) hψ_lim
  have heq : P_lim = P_lim' := by
    have hconst1 : ∀ᶠ k in atTop, P_lim = P_lim * cesaroMat P (ns (ms k)) :=
      Eventually.of_forall fun k ↦
        (mul_cesaroMat_of_mul_eq hPP1 hPP2 (hK₀ _ (by dsimp [ms]; omega))).1.symm
    have h12 : P_lim = P_lim * P_lim' :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' hconst1)
        (tendsto_matrix_mul tendsto_const_nhds hψ_lim)
    have hconst2 : ∀ k : ℕ, P_lim' = cesaroMat P (φ₀ k + 1) * P_lim' :=
      fun k ↦ (mul_cesaroMat_of_mul_eq hP'P1 hP'P2 (by omega)).2.symm
    have h21 : P_lim' = P_lim * P_lim' :=
      tendsto_nhds_unique (tendsto_const_nhds.congr hconst2)
        (tendsto_matrix_mul hφ₀_lim tendsto_const_nhds)
    exact h12.trans h21.symm
  exact ⟨ms, by rwa [heq]⟩

/-- For every deterministic $S$-state estimation procedure and every $\theta \in [0, 1]$, the
finite-horizon Cesàro quadratic risk converges to `asymptoticRisk proc θ`. -/
theorem tendsto_cesaroRiskAt {S : ℕ} (proc : EstimationProcedure S) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (cesaroRiskAt proc θ) atTop (𝓝 (asymptoticRisk proc θ)) := by
  let P : Matrix (Fin S) (Fin S) ℝ := transitionMatrix proc.update θ
  obtain ⟨P_lim, hP_lim⟩ :=
    exists_tendsto_cesaroMat (isStochasticMatrix_transitionMatrix proc.update hθ)
  have hentry : ∀ (n : ℕ) (s : Fin S),
      ∑ x : Fin S, cesaroMat P n proc.s_init x * P x s =
        (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (P ^ (t + 1)) proc.s_init s := by
    intro n s
    simp only [cesaroMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hterm : ∀ n : ℕ, cesaroRiskAt proc θ n =
      ∑ s : Fin S, (∑ x : Fin S, cesaroMat P n proc.s_init x * P x s) *
        (proc.est s - θ) ^ 2 := by
    intro n; rw [cesaroRiskAt_eq_range]
    simp_rw [hentry n, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hconv : Tendsto (cesaroRiskAt proc θ) atTop
      (𝓝 (∑ s : Fin S, (∑ x : Fin S, P_lim proc.s_init x * P x s) * (proc.est s - θ) ^ 2)) := by
    rw [funext hterm]
    exact tendsto_finsetSum Finset.univ fun s _ ↦ Tendsto.mul_const _
      (tendsto_finsetSum Finset.univ fun x _ ↦ Tendsto.mul_const _
        ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hP_lim) proc.s_init)) x))
  rwa [asymptoticRisk_eq_of_tendsto proc θ hconv]

/-! ### 2. Reachable Subspace and $\delta$-Restart Perturbation -/

private lemma mul_pos_iff_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a * b ↔ 0 < a ∧ 0 < b :=
  ⟨fun h ↦ ⟨pos_of_mul_pos_left h hb, pos_of_mul_pos_right h ha⟩, fun h ↦ mul_pos h.1 h.2⟩

/-- Set of states of `proc` reachable from `proc.s_init` with positive probability for
$\theta \in (0, 1)$ (equivalently at $\theta = 1/2$). -/
@[expose] noncomputable def reachableSet {S : ℕ} (proc : EstimationProcedure S) :
    Finset (Fin S) := by
  classical
  exact Finset.univ.filter fun y ↦
    ∃ n : ℕ, 0 < ((transitionMatrix proc.update (1 / 2)) ^ n) proc.s_init y

/-- Subtype of states reachable from the initial state `proc.s_init`. -/
abbrev ReachState {S : ℕ} (proc : EstimationProcedure S) :=
  {y : Fin S // y ∈ reachableSet proc}

private lemma mem_reachableSet_iff {S : ℕ} (proc : EstimationProcedure S) (y : Fin S) :
    y ∈ reachableSet proc ↔
      ∃ n : ℕ, 0 < ((transitionMatrix proc.update (1 / 2)) ^ n) proc.s_init y := by
  classical
  simp [reachableSet]

lemma s_init_mem_reachableSet {S : ℕ} (proc : EstimationProcedure S) :
    proc.s_init ∈ reachableSet proc :=
  (mem_reachableSet_iff proc proc.s_init).mpr ⟨0, by simp⟩

/-- Initial state `proc.s_init` packaged as a member of `ReachState proc`. -/
@[expose] noncomputable def sInitReach {S : ℕ} (proc : EstimationProcedure S) : ReachState proc :=
  ⟨proc.s_init, s_init_mem_reachableSet proc⟩

noncomputable instance instNonemptyReachState {S : ℕ} (proc : EstimationProcedure S) :
    Nonempty (ReachState proc) := ⟨sInitReach proc⟩

lemma card_reachState_pos {S : ℕ} (proc : EstimationProcedure S) :
    0 < Fintype.card (ReachState proc) := Fintype.card_pos

lemma card_reachState_le {S : ℕ} (proc : EstimationProcedure S) :
    Fintype.card (ReachState proc) ≤ S := by
  simpa using Fintype.card_subtype_le (fun y : Fin S ↦ y ∈ reachableSet proc)

lemma transitionMatrix_pos_iff_half {S : ℕ} (f : Fin S → Bool → Fin S) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (i j : Fin S) :
    0 < transitionMatrix f θ i j ↔ 0 < transitionMatrix f (1 / 2) i j := by
  simp only [transitionMatrix_apply]
  by_cases h0 : f i false = j <;> by_cases h1 : f i true = j <;>
    simp only [h0, h1, ↓reduceIte, add_zero, zero_add] <;>
    constructor <;> intro _ <;> linarith [hθ.1, hθ.2]

private lemma transitionMatrix_pow_pos_of_pos {S : ℕ} (f : Fin S → Bool → Fin S)
    {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) (i j : Fin S) (h : 0 < ((transitionMatrix f a) ^ n) i j) :
    0 < ((transitionMatrix f b) ^ n) i j := by
  have hPa := isStochasticMatrix_transitionMatrix f ⟨ha.1.le, ha.2.le⟩
  have hPb := isStochasticMatrix_transitionMatrix f ⟨hb.1.le, hb.2.le⟩
  induction n generalizing i j with
  | zero => simpa [pow_zero] using h
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply] at h ⊢
    obtain ⟨k, _, hk⟩ := (Finset.sum_pos_iff_of_nonneg
      fun k _ ↦ mul_nonneg ((hPa.pow n).1 i k) (hPa.1 k j)).mp h
    have hk1 : 0 < ((transitionMatrix f b) ^ n) i k :=
      ih i k (pos_of_mul_pos_left hk (hPa.1 k j))
    have hk2 : 0 < transitionMatrix f b k j :=
      (transitionMatrix_pos_iff_half f hb k j).mpr
        ((transitionMatrix_pos_iff_half f ha k j).mp
          (pos_of_mul_pos_right hk ((hPa.pow n).1 i k)))
    exact Finset.sum_pos' (fun m _ ↦ mul_nonneg ((hPb.pow n).1 i m) (hPb.1 m j))
      ⟨k, Finset.mem_univ k, mul_pos hk1 hk2⟩

private lemma transitionMatrix_pow_pos_iff_half {S : ℕ} (f : Fin S → Bool → Fin S) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (i j : Fin S) :
    0 < ((transitionMatrix f θ) ^ n) i j ↔ 0 < ((transitionMatrix f (1 / 2)) ^ n) i j :=
  ⟨transitionMatrix_pow_pos_of_pos f hθ ⟨by norm_num, by norm_num⟩ n i j,
   transitionMatrix_pow_pos_of_pos f ⟨by norm_num, by norm_num⟩ hθ n i j⟩

lemma reachableSet_closed {S : ℕ} (proc : EstimationProcedure S) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {x y : Fin S}
    (hx : x ∈ reachableSet proc) (hy : y ∉ reachableSet proc) :
    transitionMatrix proc.update θ x y = 0 := by
  have hP := isStochasticMatrix_transitionMatrix proc.update hθ
  by_contra hne
  have hpos : 0 < transitionMatrix proc.update θ x y := lt_of_le_of_ne (hP.1 x y) (Ne.symm hne)
  have hpos_half : 0 < transitionMatrix proc.update (1 / 2) x y := by
    simp only [transitionMatrix_apply] at hpos ⊢
    by_cases h0 : proc.update x false = y <;> by_cases h1 : proc.update x true = y <;>
      simp only [h0, h1, ↓reduceIte, add_zero, zero_add] at hpos ⊢ <;> linarith
  obtain ⟨n, hn⟩ := (mem_reachableSet_iff proc x).mp hx
  have hPh :=
    isStochasticMatrix_transitionMatrix proc.update (θ := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hreach_y : 0 < ((transitionMatrix proc.update (1 / 2)) ^ (n + 1)) proc.s_init y := by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg ((hPh.pow n).1 proc.s_init k) (hPh.1 k y))
      ⟨x, Finset.mem_univ x, mul_pos hn hpos_half⟩
  exact hy ((mem_reachableSet_iff proc y).mpr ⟨n + 1, hreach_y⟩)

/-- Restriction of `transitionMatrix proc.update θ` to the reachable subtype `ReachState proc`. -/
@[expose] noncomputable def restrictMat {S : ℕ} (proc : EstimationProcedure S) (θ : ℝ) :
    Matrix (ReachState proc) (ReachState proc) ℝ :=
  fun x y ↦ transitionMatrix proc.update θ x.1 y.1

lemma restrictMat_def {S : ℕ} (proc : EstimationProcedure S) (θ : ℝ) (x y : ReachState proc) :
    restrictMat proc θ x y = transitionMatrix proc.update θ x.1 y.1 :=
  rfl

lemma isStochasticMatrix_restrictMat {S : ℕ} (proc : EstimationProcedure S) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsStochasticMatrix (restrictMat proc θ) := by
  classical
  have hP := isStochasticMatrix_transitionMatrix proc.update hθ
  refine ⟨fun x y ↦ hP.1 x.1 y.1, fun x ↦ ?_⟩
  change ∑ y : ReachState proc, transitionMatrix proc.update θ x.1 y.1 = 1
  rw [← Finset.sum_subtype (reachableSet proc) (fun _ ↦ Iff.rfl)
    (fun z ↦ transitionMatrix proc.update θ x.1 z)]
  exact (Finset.sum_subset (Finset.subset_univ (reachableSet proc))
    (fun z _ hz ↦ reachableSet_closed proc hθ x.2 hz)).trans (hP.2 x.1)

lemma restrictMat_pow_apply {S : ℕ} (proc : EstimationProcedure S) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (x y : ReachState proc) :
    ((restrictMat proc θ) ^ n) x y = ((transitionMatrix proc.update θ) ^ n) x.1 y.1 := by
  classical
  have hclosed_pow : ∀ k : ℕ, ∀ u : ReachState proc, ∀ z ∉ reachableSet proc,
      ((transitionMatrix proc.update θ) ^ k) u.1 z = 0 := by
    intro k; induction k with
    | zero => intro u z hz; simp [pow_zero, show u.1 ≠ z from fun h ↦ hz (h ▸ u.2)]
    | succ k ih =>
      intro u z hz; rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hw : w ∈ reachableSet proc
      · rw [reachableSet_closed proc hθ hw hz, mul_zero]
      · rw [ih u w hw, zero_mul]
  induction n generalizing x y with
  | zero => simp only [pow_zero, Matrix.one_apply, Subtype.ext_iff]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    conv_rhs => rw [pow_succ, Matrix.mul_apply]
    have h1 : ∑ w : ReachState proc,
        (restrictMat proc θ ^ n) x w * restrictMat proc θ w y =
        ∑ w ∈ reachableSet proc,
          ((transitionMatrix proc.update θ ^ n) x.1 w) *
            transitionMatrix proc.update θ w y.1 := by
      rw [Finset.sum_subtype (reachableSet proc) (fun _ ↦ Iff.rfl)
        (fun w ↦ ((transitionMatrix proc.update θ) ^ n) x.1 w *
          transitionMatrix proc.update θ w y.1)]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [ih x w]; rfl
    rw [h1]
    exact Finset.sum_subset (Finset.subset_univ (reachableSet proc))
      (fun w _ hw ↦ by rw [hclosed_pow n x w hw, zero_mul])

/-- $\delta$-restart perturbation of `restrictMat proc θ` that resets to `sInitReach proc` with
probability $\delta$. -/
@[expose] noncomputable def restartMat {S : ℕ} (proc : EstimationProcedure S) (δ θ : ℝ) :
    Matrix (ReachState proc) (ReachState proc) ℝ :=
  fun x y ↦ (1 - δ) * restrictMat proc θ x y + if y = sInitReach proc then δ else 0

lemma restartMat_def {S : ℕ} (proc : EstimationProcedure S) (δ θ : ℝ) (x y : ReachState proc) :
    restartMat proc δ θ x y =
      (1 - δ) * restrictMat proc θ x y + if y = sInitReach proc then δ else 0 :=
  rfl

lemma isStochasticMatrix_restartMat {S : ℕ} (proc : EstimationProcedure S) {δ θ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsStochasticMatrix (restartMat proc δ θ) := by
  have hPR := isStochasticMatrix_restrictMat proc hθ
  refine ⟨fun x y ↦ add_nonneg (mul_nonneg (by linarith [hδ.2]) (hPR.1 x y)) ?_, fun x ↦ ?_⟩
  · split_ifs <;> linarith [hδ.1]
  · simp only [restartMat, Finset.sum_add_distrib, ← Finset.mul_sum, hPR.2 x, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

lemma restartMat_pow_ge {S : ℕ} (proc : EstimationProcedure S) {δ θ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    (x y : ReachState proc) :
    (1 - δ) ^ n * ((restrictMat proc θ) ^ n) x y ≤ ((restartMat proc δ θ) ^ n) x y := by
  have hPR := isStochasticMatrix_restrictMat proc hθ
  have hQ := isStochasticMatrix_restartMat proc hδ hθ
  have hstep : ∀ u v : ReachState proc,
      (1 - δ) * restrictMat proc θ u v ≤ restartMat proc δ θ u v := by
    intro u v
    simp only [restartMat, le_add_iff_nonneg_right]
    split_ifs <;> linarith [hδ.1]
  induction n generalizing x y with
  | zero => simp [pow_zero]
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    calc ((1 - δ) ^ n * (1 - δ)) * (((restrictMat proc θ) ^ n) x z * restrictMat proc θ z y)
        = ((1 - δ) ^ n * ((restrictMat proc θ) ^ n) x z) * ((1 - δ) * restrictMat proc θ z y) := by
          ring
      _ ≤ ((restartMat proc δ θ) ^ n) x z * restartMat proc δ θ z y :=
          mul_le_mul (ih x z) (hstep z y) (mul_nonneg (by linarith [hδ.2]) (hPR.1 z y))
            ((hQ.pow n).1 x z)

lemma isIrreducible_restartMat {S : ℕ} (proc : EstimationProcedure S) {δ θ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    (restartMat proc δ θ).IsIrreducible := by
  have hQ := isStochasticMatrix_restartMat proc hδ ⟨hθ.1.le, hθ.2.le⟩
  rw [Matrix.isIrreducible_iff_exists_pow_pos hQ.1]
  intro x y
  obtain ⟨n, hn⟩ := (mem_reachableSet_iff proc y.1).mp y.2
  have hPRn : 0 < ((restrictMat proc θ) ^ n) (sInitReach proc) y := by
    rw [restrictMat_pow_apply proc ⟨hθ.1.le, hθ.2.le⟩ n (sInitReach proc) y]
    exact (transitionMatrix_pow_pos_iff_half proc.update hθ n proc.s_init y.1).mpr hn
  have hQn : 0 < ((restartMat proc δ θ) ^ n) (sInitReach proc) y :=
    lt_of_lt_of_le (mul_pos (pow_pos (by linarith [hδ.2]) n) hPRn)
      (restartMat_pow_ge proc hδ ⟨hθ.1.le, hθ.2.le⟩ n (sInitReach proc) y)
  have hQ1 : 0 < restartMat proc δ θ x (sInitReach proc) := by
    have hPR := isStochasticMatrix_restrictMat proc ⟨hθ.1.le, hθ.2.le⟩
    simp only [restartMat, ↓reduceIte]
    linarith [mul_nonneg (show 0 ≤ 1 - δ by linarith [hδ.2]) (hPR.1 x (sInitReach proc)), hδ.1]
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  rw [pow_succ', Matrix.mul_apply]
  exact Finset.sum_pos' (fun z _ ↦ mul_nonneg (hQ.1 x z) ((hQ.pow n).1 z y))
    ⟨sInitReach proc, Finset.mem_univ _, mul_pos hQ1 hQn⟩

/-- Unique stationary distribution of the irreducible $\delta$-restart chain
`restartMat proc δ θ`. -/
@[expose] noncomputable def restartStat {S : ℕ} (proc : EstimationProcedure S) {δ θ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ReachState proc → ℝ :=
  ((isIrreducible_restartMat proc hδ hθ).isUnichain
    (isStochasticMatrix_restartMat proc hδ ⟨hθ.1.le, hθ.2.le⟩)).stationary

lemma restartStat_isProbDist {S : ℕ} (proc : EstimationProcedure S) {δ θ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbDist (restartStat proc hδ hθ) :=
  ((isIrreducible_restartMat proc hδ hθ).isUnichain
    (isStochasticMatrix_restartMat proc hδ ⟨hθ.1.le, hθ.2.le⟩)).isProbDist_stationary

lemma restartStat_isStationary {S : ℕ} (proc : EstimationProcedure S) {δ θ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    IsStationaryMeasure (restartMat proc δ θ) (restartStat proc hδ hθ) :=
  ((isIrreducible_restartMat proc hδ hθ).isUnichain
    (isStochasticMatrix_restartMat proc hδ ⟨hθ.1.le, hθ.2.le⟩)).isStationaryMeasure_stationary

/-- Stationary quadratic risk under the $\delta$-restart chain `restartMat proc δ θ`. -/
@[expose] noncomputable def restartRisk {S : ℕ} (proc : EstimationProcedure S) {δ θ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : ℝ :=
  ∑ r : ReachState proc, restartStat proc hδ hθ r * (proc.est r.1 - θ) ^ 2

lemma restartRisk_def {S : ℕ} (proc : EstimationProcedure S) {δ θ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    restartRisk proc hδ hθ =
      ∑ r : ReachState proc, restartStat proc hδ hθ r * (proc.est r.1 - θ) ^ 2 :=
  rfl

lemma restartStat_expand {S : ℕ} (proc : EstimationProcedure S) {δ θ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ)
    (y : ReachState proc) :
    restartStat proc hδ hθ y =
      (1 - δ) ^ (N + 1) * (restartStat proc hδ hθ ᵥ* (restrictMat proc θ ^ (N + 1))) y +
      (if y = sInitReach proc then δ else 0) +
      δ * ∑ i ∈ Finset.range N,
        (1 - δ) ^ (i + 1) * ((restrictMat proc θ ^ (i + 1)) (sInitReach proc) y) := by
  have hprob := restartStat_isProbDist proc hδ hθ
  have hstat := restartStat_isStationary proc hδ hθ
  have h1 : ∀ z : ReachState proc, restartStat proc hδ hθ z =
      (1 - δ) * (restartStat proc hδ hθ ᵥ* restrictMat proc θ) z +
        (if z = sInitReach proc then δ else 0) := by
    intro z; have hz := congrFun hstat z
    simp only [Matrix.vecMul, dotProduct, restartMat, mul_add, Finset.sum_add_distrib] at hz ⊢
    have hsum1 : ∑ x : ReachState proc, restartStat proc hδ hθ x *
        ((1 - δ) * restrictMat proc θ x z) =
        (1 - δ) * ∑ x : ReachState proc, restartStat proc hδ hθ x * restrictMat proc θ x z := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum1] at hz
    by_cases hzs : z = sInitReach proc
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hzs h] at hz ⊢
      have hsum2 : ∑ x : ReachState proc, restartStat proc hδ hθ x * δ = δ := by
        rw [← Finset.sum_mul, hprob.2, one_mul]
      linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzs] at hz ⊢
      simp only [mul_zero, Finset.sum_const_zero, add_zero] at hz; linarith
  induction N generalizing y with
  | zero => simp [pow_one, h1 y]
  | succ N ih =>
    have hstep : (restartStat proc hδ hθ ᵥ* (restrictMat proc θ ^ (N + 1))) y =
        (1 - δ) * (restartStat proc hδ hθ ᵥ* (restrictMat proc θ ^ (N + 2))) y +
          δ * ((restrictMat proc θ ^ (N + 1)) (sInitReach proc) y) := by
      simp only [Matrix.vecMul, dotProduct]
      calc _ = ∑ x : ReachState proc,
              ((1 - δ) * (∑ w : ReachState proc,
                restartStat proc hδ hθ w * restrictMat proc θ w x) +
                (if x = sInitReach proc then δ else 0)) *
              ((restrictMat proc θ ^ (N + 1)) x y) :=
            Finset.sum_congr rfl fun x _ ↦ by rw [h1 x]; simp [Matrix.vecMul, dotProduct]
        _ = (1 - δ) * ∑ w : ReachState proc, restartStat proc hδ hθ w *
              ((restrictMat proc θ ^ (N + 2)) w y) +
            δ * ((restrictMat proc θ ^ (N + 1)) (sInitReach proc) y) := by
            simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
            congr 1; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            have hpow_rw : restrictMat proc θ ^ (N + 2) =
                restrictMat proc θ * restrictMat proc θ ^ (N + 1) := by
              rw [show N + 2 = (N + 1) + 1 by omega, pow_succ']
            rw [hpow_rw, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [ih y, hstep, Finset.sum_range_succ]; ring

private lemma abel_sum_range (f : ℕ → ℝ) (q : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, q ^ (i + 1) * f i =
      q ^ N * (∑ k ∈ Finset.range N, f k) +
        (1 - q) * ∑ i ∈ Finset.range N, q ^ i * (∑ k ∈ Finset.range i, f k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
      Finset.sum_range_succ (fun i ↦ q ^ i * ∑ k ∈ Finset.range i, f k)]; ring

lemma tendsto_restartRisk_nhdsWithin_zero {S : ℕ} (proc : EstimationProcedure S) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun δ : ℝ ↦ if hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) then restartRisk proc hδ hθ else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (asymptoticRisk proc θ)) := by
  classical
  have hθc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le⟩
  set L := asymptoticRisk proc θ
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_cesaroRiskAt proc hθc) (η / 4) (by linarith)
  set M₀ := max N₀ 1
  have hM₀_ge : ∀ n : ℕ, M₀ ≤ n → |cesaroRiskAt proc θ n - L| ≤ η / 4 :=
    fun n hn ↦ (Real.dist_eq _ _ ▸ hN₀ n ((le_max_left _ _).trans hn)).le
  let c : ReachState proc → ℝ := fun r ↦ (proc.est r.1 - θ) ^ 2
  have hc_mem : ∀ r : ReachState proc, c r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦
    ⟨sq_nonneg _, by
      have : -1 ≤ proc.est r.1 - θ := by linarith [proc.est_nonneg r.1, hθ.2]
      have : proc.est r.1 - θ ≤ 1 := by linarith [proc.est_le_one r.1, hθ.1]
      nlinarith⟩
  have hL_mem : L ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨asymptoticRisk_nonneg proc hθc, asymptoticRisk_le_one proc hθc⟩
  let r_inst : ℕ → ℝ := fun i ↦
    ∑ s : Fin S, ((transitionMatrix proc.update θ ^ i) proc.s_init s) * (proc.est s - θ) ^ 2
  have hstep_risk : ∀ i : ℕ,
      ∑ r : ReachState proc, ((restrictMat proc θ ^ i) (sInitReach proc) r) * c r = r_inst i := by
    intro i
    have hcongr : ∑ r : ReachState proc, ((restrictMat proc θ ^ i) (sInitReach proc) r) * c r =
        ∑ r : ReachState proc,
          ((transitionMatrix proc.update θ ^ i) proc.s_init r.1) * (proc.est r.1 - θ) ^ 2 :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [restrictMat_pow_apply proc hθc i (sInitReach proc) r]; rfl
    rw [hcongr, ← Finset.sum_subtype (reachableSet proc) (fun _ ↦ Iff.rfl)
      (fun s ↦ ((transitionMatrix proc.update θ ^ i) proc.s_init s) * (proc.est s - θ) ^ 2)]
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
    have h0 : ((transitionMatrix proc.update θ ^ i) proc.s_init s) = 0 := by
      by_contra hne
      have hP := (isStochasticMatrix_transitionMatrix proc.update hθc).pow i
      have hpos : 0 < ((transitionMatrix proc.update θ ^ i) proc.s_init s) :=
        lt_of_le_of_ne (hP.1 proc.s_init s) (Ne.symm hne)
      exact hs ((mem_reachableSet_iff proc s).mpr
        ⟨i, (transitionMatrix_pow_pos_iff_half proc.update hθ i proc.s_init s).mp hpos⟩)
    rw [h0, zero_mul]
  have hsum_cesaro : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, r_inst (k + 1) = (n : ℝ) * cesaroRiskAt proc θ n := by
    intro n; by_cases hn : n = 0
    · subst hn; simp
    · rw [cesaroRiskAt_eq_range]; dsimp [r_inst]
      field_simp [(Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)).ne']
  have habel_risk : ∀ (δ : ℝ) (N : ℕ),
      δ * ∑ i ∈ Finset.range N, (1 - δ) ^ (i + 1) * r_inst (i + 1) =
      δ * (N : ℝ) * (1 - δ) ^ N * cesaroRiskAt proc θ N +
      δ ^ 2 * ∑ i ∈ Finset.range N, (i : ℝ) * (1 - δ) ^ i * cesaroRiskAt proc θ i := by
    intro δ N; have h := abel_sum_range (fun i ↦ r_inst (i + 1)) (1 - δ) N
    simp only [sub_sub_cancel, hsum_cesaro] at h
    rw [h, mul_add]; congr 1
    · ring
    · rw [Finset.mul_sum (a := δ ^ 2), ← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hidentity : ∀ (δ : ℝ) (N : ℕ),
      δ + δ * (N : ℝ) * (1 - δ) ^ N +
      δ ^ 2 * ∑ i ∈ Finset.range N, (i : ℝ) * (1 - δ) ^ i + (1 - δ) ^ (N + 1) = 1 := by
    intro δ N
    have hgeom : δ + δ * ∑ i ∈ Finset.range N, (1 - δ) ^ (i + 1) + (1 - δ) ^ (N + 1) = 1 := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, pow_succ (1 - δ) (N + 1)]
        linarith [show δ * ((∑ i ∈ Finset.range N, (1 - δ) ^ (i + 1)) + (1 - δ) ^ (N + 1)) =
          δ * ∑ i ∈ Finset.range N, (1 - δ) ^ (i + 1) + δ * (1 - δ) ^ (N + 1) by ring]
    have h := abel_sum_range (fun _ ↦ (1 : ℝ)) (1 - δ) N
    simp only [sub_sub_cancel, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
    have hmul : δ * ∑ i ∈ Finset.range N, (1 - δ) ^ (i + 1) =
        δ * (N : ℝ) * (1 - δ) ^ N + δ ^ 2 * ∑ i ∈ Finset.range N, (i : ℝ) * (1 - δ) ^ i := by
      rw [h, mul_add]; congr 1
      · ring
      · rw [Finset.mul_sum (a := δ ^ 2), ← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hbound_delta : ∀ {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)),
      |restartRisk proc hδ hθ - L| ≤ δ + δ ^ 2 * (M₀ : ℝ) ^ 2 + η / 4 := by
    intro δ hδ
    have hδ0 : 0 < δ := hδ.1
    have h1δ0 : 0 < 1 - δ := by linarith [hδ.2]
    have h1δ1 : 1 - δ < 1 := by linarith [hδ.1]
    have hlim1 : Tendsto (fun N : ℕ ↦ δ * (N : ℝ) * (1 - δ) ^ N) atTop (𝓝 0) := by
      simpa [mul_assoc, mul_zero] using
        (tendsto_const_nhds (x := δ)).mul (tendsto_self_mul_const_pow_of_lt_one h1δ0.le h1δ1)
    have hlim2 : Tendsto (fun N : ℕ ↦ (1 - δ) ^ (N + 1)) atTop (𝓝 0) := by
      simpa [pow_succ, zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one h1δ0.le h1δ1).mul_const (1 - δ)
    have hev_N : ∀ᶠ N : ℕ in atTop,
        |restartRisk proc hδ hθ - L| ≤
          δ + δ * (N : ℝ) * (1 - δ) ^ N + δ ^ 2 * (M₀ : ℝ) ^ 2 + η / 4 + (1 - δ) ^ (N + 1) := by
      refine (eventually_ge_atTop M₀).mono fun N hN ↦ ?_
      set tail := ∑ r : ReachState proc,
        (restartStat proc hδ hθ ᵥ* (restrictMat proc θ ^ (N + 1))) r * c r
      have hdecomp : restartRisk proc hδ hθ =
          (1 - δ) ^ (N + 1) * tail + δ * c (sInitReach proc) +
          (δ * (N : ℝ) * (1 - δ) ^ N * cesaroRiskAt proc θ N +
            δ ^ 2 * ∑ i ∈ Finset.range N, (i : ℝ) * (1 - δ) ^ i * cesaroRiskAt proc θ i) := by
        have hrow : ∀ r : ReachState proc, restartStat proc hδ hθ r * c r =
            (1 - δ) ^ (N + 1) *
              ((restartStat proc hδ hθ ᵥ* (restrictMat proc θ ^ (N + 1))) r * c r) +
            (if r = sInitReach proc then δ * c (sInitReach proc) else 0) +
            (δ * ∑ i ∈ Finset.range N,
              (1 - δ) ^ (i + 1) * ((restrictMat proc θ ^ (i + 1)) (sInitReach proc) r)) * c r := by
          intro r; rw [restartStat_expand proc hδ hθ N r]
          by_cases hrs : r = sInitReach proc <;> simp [hrs] <;> ring
        rw [restartRisk, Finset.sum_congr rfl fun r _ ↦ hrow r, Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_ite_eq' Finset.univ (sInitReach proc) (fun _ ↦ δ * c (sInitReach proc))]
        simp only [Finset.mem_univ, ↓reduceIte]
        have hswap : ∑ r : ReachState proc,
            (δ * ∑ i ∈ Finset.range N,
              (1 - δ) ^ (i + 1) * ((restrictMat proc θ ^ (i + 1)) (sInitReach proc) r)) * c r =
            δ * ∑ i ∈ Finset.range N, (1 - δ) ^ (i + 1) * r_inst (i + 1) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hstep_risk (i + 1), Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hswap, habel_risk δ N]
      have htail_mem : tail ∈ Set.Icc (0 : ℝ) 1 := by
        have hprob := restartStat_isProbDist proc hδ hθ
        have hPR := (isStochasticMatrix_restrictMat proc hθc).pow (N + 1)
        have hvec_nn : ∀ r : ReachState proc,
            0 ≤ (restartStat proc hδ hθ ᵥ* (restrictMat proc θ ^ (N + 1))) r := fun r ↦ by
          simp only [Matrix.vecMul, dotProduct]
          exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hprob.1 x) (hPR.1 x r)
        refine ⟨Finset.sum_nonneg fun r _ ↦ mul_nonneg (hvec_nn r) (hc_mem r).1, ?_⟩
        calc tail ≤ ∑ r : ReachState proc,
              (restartStat proc hδ hθ ᵥ* (restrictMat proc θ ^ (N + 1))) r * 1 :=
              Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hc_mem r).2 (hvec_nn r)
          _ = 1 := by
              simp only [mul_one, Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum, hPR.2, mul_one, hprob.2]
      have hdiff : restartRisk proc hδ hθ - L =
          (1 - δ) ^ (N + 1) * (tail - L) + δ * (c (sInitReach proc) - L) +
          δ * (N : ℝ) * (1 - δ) ^ N * (cesaroRiskAt proc θ N - L) +
          δ ^ 2 * ∑ i ∈ Finset.range N,
            (i : ℝ) * (1 - δ) ^ i * (cesaroRiskAt proc θ i - L) := by
        calc _ = restartRisk proc hδ hθ - (δ + δ * (N : ℝ) * (1 - δ) ^ N +
              δ ^ 2 * ∑ i ∈ Finset.range N, (i : ℝ) * (1 - δ) ^ i +
              (1 - δ) ^ (N + 1)) * L := by rw [hidentity δ N, one_mul]
          _ = (1 - δ) ^ (N + 1) * (tail - L) + δ * (c (sInitReach proc) - L) +
              δ * (N : ℝ) * (1 - δ) ^ N * (cesaroRiskAt proc θ N - L) +
              δ ^ 2 * ((∑ i ∈ Finset.range N, (i : ℝ) * (1 - δ) ^ i * cesaroRiskAt proc θ i) -
                (∑ i ∈ Finset.range N, (i : ℝ) * (1 - δ) ^ i) * L) := by rw [hdecomp]; ring
          _ = _ := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              congr 2; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have habs_unit : ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - L| ≤ 1 := fun x hx ↦
        abs_le.mpr ⟨by linarith [hx.1, hL_mem.2], by linarith [hx.2, hL_mem.1]⟩
      have hsplit_rng := Finset.sum_range_add_sum_Ico
        (fun i ↦ (i : ℝ) * (1 - δ) ^ i * (cesaroRiskAt proc θ i - L)) hN
      have hlow_sum : |∑ i ∈ Finset.range M₀,
          (i : ℝ) * (1 - δ) ^ i * (cesaroRiskAt proc θ i - L)| ≤ (M₀ : ℝ) ^ 2 := by
        calc _ ≤ ∑ i ∈ Finset.range M₀,
                |(i : ℝ) * (1 - δ) ^ i * (cesaroRiskAt proc θ i - L)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Finset.range M₀, (M₀ : ℝ) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi_le : (i : ℝ) ≤ (M₀ : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hi).le
              have hri_le := habs_unit (cesaroRiskAt proc θ i)
                ⟨cesaroRiskAt_nonneg proc hθc i, cesaroRiskAt_le_one proc hθc i⟩
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg i),
                abs_of_nonneg (pow_nonneg h1δ0.le i)]
              calc _ ≤ (i : ℝ) * 1 * 1 := mul_le_mul
                    (mul_le_mul_of_nonneg_left (pow_le_one₀ h1δ0.le h1δ1.le) (Nat.cast_nonneg i))
                    hri_le (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg i) zero_le_one)
                _ ≤ (M₀ : ℝ) := by linarith
          _ = (M₀ : ℝ) ^ 2 := by simp [Finset.sum_const, Finset.card_range, sq]
      have hhigh_sum : |∑ i ∈ Finset.Ico M₀ N,
          (i : ℝ) * (1 - δ) ^ i * (cesaroRiskAt proc θ i - L)| ≤
          (∑ i ∈ Finset.Ico M₀ N, (i : ℝ) * (1 - δ) ^ i) * (η / 4) := by
        calc _ ≤ ∑ i ∈ Finset.Ico M₀ N,
                |(i : ℝ) * (1 - δ) ^ i * (cesaroRiskAt proc θ i - L)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.Ico M₀ N, (i : ℝ) * (1 - δ) ^ i * (η / 4) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg i),
                abs_of_nonneg (pow_nonneg h1δ0.le i)]
              exact mul_le_mul_of_nonneg_left (hM₀_ge i (Finset.mem_Ico.mp hi).1)
                (mul_nonneg (Nat.cast_nonneg i) (pow_nonneg h1δ0.le i))
          _ = _ := (Finset.sum_mul ..).symm
      have hcoeff_le : δ ^ 2 * ∑ i ∈ Finset.Ico M₀ N, (i : ℝ) * (1 - δ) ^ i ≤ 1 := by
        have hsub_sum : ∑ i ∈ Finset.Ico M₀ N, (i : ℝ) * (1 - δ) ^ i ≤
            ∑ i ∈ Finset.range N, (i : ℝ) * (1 - δ) ^ i := by
          rw [← Finset.sum_range_add_sum_Ico (fun i ↦ (i : ℝ) * (1 - δ) ^ i) hN]
          linarith [Finset.sum_nonneg (s := Finset.range M₀)
            (fun i _ ↦ mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (pow_nonneg h1δ0.le i))]
        have := mul_le_mul_of_nonneg_left hsub_sum (sq_nonneg δ)
        have : 0 ≤ δ * (N : ℝ) * (1 - δ) ^ N := by positivity
        have : 0 ≤ (1 - δ) ^ (N + 1) := by positivity
        linarith [hidentity δ N]
      have hmul_b : ∀ {a b : ℝ}, 0 ≤ a → |b| ≤ 1 → |a * b| ≤ a := fun ha hb ↦ by
        rw [abs_mul, abs_of_nonneg ha]; exact mul_le_of_le_one_right ha hb
      have ht4 : |δ ^ 2 * ∑ i ∈ Finset.range N,
          (i : ℝ) * (1 - δ) ^ i * (cesaroRiskAt proc θ i - L)| ≤
          δ ^ 2 * (M₀ : ℝ) ^ 2 + η / 4 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg δ), ← hsplit_rng]
        have h1 := mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans (add_le_add hlow_sum hhigh_sum)) (sq_nonneg δ)
        have h2 : δ ^ 2 * ((∑ i ∈ Finset.Ico M₀ N, (i : ℝ) * (1 - δ) ^ i) * (η / 4)) ≤
            η / 4 := by
          calc _ = (δ ^ 2 * ∑ i ∈ Finset.Ico M₀ N, (i : ℝ) * (1 - δ) ^ i) * (η / 4) := by ring
            _ ≤ 1 * (η / 4) := mul_le_mul_of_nonneg_right hcoeff_le (by linarith)
            _ = η / 4 := one_mul _
        linarith [show δ ^ 2 * ((M₀ : ℝ) ^ 2 +
            (∑ i ∈ Finset.Ico M₀ N, (i : ℝ) * (1 - δ) ^ i) * (η / 4)) =
          δ ^ 2 * (M₀ : ℝ) ^ 2 +
            δ ^ 2 * ((∑ i ∈ Finset.Ico M₀ N, (i : ℝ) * (1 - δ) ^ i) * (η / 4)) by ring]
      have htri : |restartRisk proc hδ hθ - L| ≤
          |(1 - δ) ^ (N + 1) * (tail - L)| + |δ * (c (sInitReach proc) - L)| +
          |δ * (N : ℝ) * (1 - δ) ^ N * (cesaroRiskAt proc θ N - L)| +
          |δ ^ 2 * ∑ i ∈ Finset.range N,
            (i : ℝ) * (1 - δ) ^ i * (cesaroRiskAt proc θ i - L)| := by
        rw [hdiff]
        have ha1 := abs_add_le ((1 - δ) ^ (N + 1) * (tail - L) +
          δ * (c (sInitReach proc) - L) +
          δ * (N : ℝ) * (1 - δ) ^ N * (cesaroRiskAt proc θ N - L))
          (δ ^ 2 * ∑ i ∈ Finset.range N, (i : ℝ) * (1 - δ) ^ i * (cesaroRiskAt proc θ i - L))
        have ha2 := abs_add_le ((1 - δ) ^ (N + 1) * (tail - L) + δ * (c (sInitReach proc) - L))
          (δ * (N : ℝ) * (1 - δ) ^ N * (cesaroRiskAt proc θ N - L))
        have ha3 := abs_add_le ((1 - δ) ^ (N + 1) * (tail - L)) (δ * (c (sInitReach proc) - L))
        linarith
      linarith [hmul_b (pow_nonneg h1δ0.le (N + 1)) (habs_unit tail htail_mem),
        hmul_b hδ0.le (habs_unit (c (sInitReach proc)) (hc_mem (sInitReach proc))),
        hmul_b (show 0 ≤ δ * (N : ℝ) * (1 - δ) ^ N by positivity)
          (habs_unit _ ⟨cesaroRiskAt_nonneg proc hθc N, cesaroRiskAt_le_one proc hθc N⟩)]
    have hlim_rhs : Tendsto (fun N : ℕ ↦
        δ + δ * (N : ℝ) * (1 - δ) ^ N + δ ^ 2 * (M₀ : ℝ) ^ 2 + η / 4 + (1 - δ) ^ (N + 1))
        atTop (𝓝 (δ + 0 + δ ^ 2 * (M₀ : ℝ) ^ 2 + η / 4 + 0)) :=
      (((tendsto_const_nhds.add hlim1).add tendsto_const_nhds).add
        tendsto_const_nhds).add hlim2
    linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs hev_N]
  set δ₀ := min (1 / 4 : ℝ) (η / (2 * (1 + (M₀ : ℝ) ^ 2)))
  refine ⟨δ₀, lt_min (by norm_num) (by positivity), fun {δ} hδ_gt hδ_lt ↦ ?_⟩
  rw [Real.dist_eq] at hδ_lt ⊢
  have hδ_lt' : δ < δ₀ := by rwa [sub_zero, abs_of_pos hδ_gt] at hδ_lt
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨hδ_gt, lt_of_lt_of_le (hδ_lt'.trans_le (min_le_left _ _)) (by norm_num)⟩
  simp only [hδ_mem, ↓reduceDIte]
  have hδ1 : δ ^ 2 ≤ δ := by nlinarith [hδ_mem.1, hδ_mem.2]
  have h1 : δ + δ ^ 2 * (M₀ : ℝ) ^ 2 ≤ δ * (1 + (M₀ : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (M₀ : ℝ)]
  have h2 : δ * (1 + (M₀ : ℝ) ^ 2) < η / 2 := by
    have := (lt_div_iff₀ (show 0 < 2 * (1 + (M₀ : ℝ) ^ 2) by positivity)).mp
      (hδ_lt'.trans_le (min_le_right _ _))
    linarith
  linarith [hbound_delta hδ_mem]


end Papers.arxiv_2206_09390
