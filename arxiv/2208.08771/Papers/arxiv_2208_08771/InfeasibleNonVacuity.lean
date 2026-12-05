module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Francisco N. C. Sobral,
   "Polynomial worst-case iteration complexity of quasi-Newton primal-dual interior point
   algorithms for linear programming", arXiv:2208.08771, https://arxiv.org/abs/2208.08771.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08771.InfeasibleComplexity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infeasible Non-Vacuity Witness (`arXiv:2208.08771`)

Concrete `Fin 3` linear-programming witness establishing joint non-vacuity of the infeasible
symmetric-neighborhood analysis in `Papers.arxiv_2208_08771.InfeasibleComplexity`:

- `exists_infeasible_nonvacuity_fin_three`: realizes a non-degenerate 3D linear program
  (`min x₁ + x₂` subject to `x₀ + x₁ + x₂ = 3`, `x ≥ 0`), a full `IsAlgo1Trace` satisfying the
  `O(n⁵)` step-size rules, `InInfeasibleNsNbhd`, `InfSufficientDecrease`, and all hypotheses of
  `infeasible_qn_sufficient_decrease` and `infeasible_O_n5_complexity` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_08771

open Optimization.InteriorPoint
open scoped Matrix

section NonVacuity

private noncomputable def infNewtonDir {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (hA : A.HasFullRowRank)
    (x : n → ℝ) (lam : m → ℝ) (z : n → ℝ) (σ : ℝ) : (n → ℝ) × (m → ℝ) × (n → ℝ) :=
  @dite _ ((∀ j, 0 < x j) ∧ (∀ j, 0 < z j)) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_isUnreducedNewtonStep Matrix.PosSemidef.zero hA
      (fun j ↦ ⟨h.1 j, h.2 j⟩) (primalResidual A b x) (dualResidual 0 A c x lam z)
      (compResidual x z σ (compMeasure x z))).exists)
    (fun _ ↦ (0, 0, 0))

private theorem infNewtonDir_spec {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} (hA : A.HasFullRowRank)
    {x : n → ℝ} (lam : m → ℝ) {z : n → ℝ} {σ : ℝ} (hx : ∀ j, 0 < x j) (hz : ∀ j, 0 < z j) :
    let d := infNewtonDir A b c hA x lam z σ
    IsNewtonStep A b c x lam z σ d.1 d.2.1 d.2.2 := by
  dsimp only [infNewtonDir]; split_ifs with h
  · rw [isNewtonStep_def]
    exact Classical.choose_spec (existsUnique_isUnreducedNewtonStep Matrix.PosSemidef.zero hA
      (fun j ↦ ⟨hx j, hz j⟩) (primalResidual A b x) (dualResidual 0 A c x lam z)
      (compResidual x z σ (compMeasure x z))).exists
  · exact absurd ⟨hx, hz⟩ h

private noncomputable def infQNDir {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (xk : n → ℝ) (lamk : m → ℝ) (zk : n → ℝ) (αk : ℝ)
    (dxk : n → ℝ) (dlamk : m → ℝ) (dzk : n → ℝ)
    (xk1 : n → ℝ) (lamk1 : m → ℝ) (zk1 : n → ℝ) (σk1 : ℝ) : (n → ℝ) × (m → ℝ) × (n → ℝ) :=
  let v := broydenBadStep (kktJacobian A xk zk)⁻¹ (secantS αk dxk dlamk dzk)
      (secantY A b c xk lamk zk xk1 lamk1 zk1) *ᵥ newtonRhs A b c xk1 lamk1 zk1 σk1
  (v ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inr)

private theorem infQNDir_spec {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (xk : n → ℝ) (lamk : m → ℝ) (zk : n → ℝ) (αk : ℝ)
    (dxk : n → ℝ) (dlamk : m → ℝ) (dzk : n → ℝ)
    (xk1 : n → ℝ) (lamk1 : m → ℝ) (zk1 : n → ℝ) (σk1 : ℝ) :
    let d := infQNDir A b c xk lamk zk αk dxk dlamk dzk xk1 lamk1 zk1 σk1
    IsQNStep A b c (kktJacobian A xk zk)⁻¹ (secantS αk dxk dlamk dzk)
      (secantY A b c xk lamk zk xk1 lamk1 zk1) xk1 lamk1 zk1 σk1 d.1 d.2.1 d.2.2 := by
  rw [isQNStep_iff]; ext (i | p | q) <;>
    simp only [infQNDir, packKKT_inl, packKKT_inr_inl, packKKT_inr_inr, Function.comp_apply]

private noncomputable def infPairState {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (hA : A.HasFullRowRank) (x0 : n → ℝ) (lam0 : m → ℝ) (z0 : n → ℝ)
    (σ : ℕ → ℝ) (αEven αOdd : ℝ) : ℕ → (n → ℝ) × (m → ℝ) × (n → ℝ)
  | 0 => (x0, lam0, z0)
  | j + 1 =>
    let s0 := infPairState A b c hA x0 lam0 z0 σ αEven αOdd j
    let d0 := infNewtonDir A b c hA s0.1 s0.2.1 s0.2.2 (σ (2 * j))
    let s1 := (s0.1 + αEven • d0.1, s0.2.1 + αEven • d0.2.1, s0.2.2 + αEven • d0.2.2)
    let d1 := infQNDir A b c s0.1 s0.2.1 s0.2.2 αEven d0.1 d0.2.1 d0.2.2
      s1.1 s1.2.1 s1.2.2 (σ (2 * j + 1))
    (s1.1 + αOdd • d1.1, s1.2.1 + αOdd • d1.2.1, s1.2.2 + αOdd • d1.2.2)

private def evenOddSeq {α : Type*} (f g : ℕ → α) (k : ℕ) : α :=
  if k % 2 = 0 then f (k / 2) else g (k / 2)

private theorem evenOddSeq_even {α : Type*} (f g : ℕ → α) (j : ℕ) :
    evenOddSeq f g (2 * j) = f j := by
  dsimp only [evenOddSeq]; split_ifs with h
  · rw [Nat.mul_div_right _ two_pos]
  · omega

private theorem evenOddSeq_zero {α : Type*} (f g : ℕ → α) : evenOddSeq f g 0 = f 0 :=
  evenOddSeq_even f g 0

private theorem evenOddSeq_odd {α : Type*} (f g : ℕ → α) (j : ℕ) :
    evenOddSeq f g (2 * j + 1) = g j := by
  dsimp only [evenOddSeq]; split_ifs with h
  · omega
  · rw [show (2 * j + 1) / 2 = j by omega]

private theorem exists_infeasible_algo1Trace {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x0 xStar z0 zStar : n → ℝ} {lam0 lamStar : m → ℝ}
    {σ : ℕ → ℝ} {γ β ξ σMin σMax αDec : ℝ}
    (hA : A.HasFullRowRank) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ : 1 ≤ β) (hξ : 0 < ξ)
    (hσMin : 0 < σMin) (hσMax : σMax < 1) (hσ : ∀ k, σMin ≤ σ k ∧ σ k ≤ σMax)
    (hαDec : 0 < αDec) (hdec_p : αDec + σMax ≤ 1 - σMin)
    (hγ_low : infeasibleGammaLowerBound β σMin ≤ γ)
    (hx0 : x0 = infeasibleStartX n ξ) (hz0 : z0 = infeasibleStartX n ξ)
    (hpStar : A *ᵥ xStar = b) (hdStar : Aᵀ *ᵥ lamStar + zStar = c)
    (hStar : ∀ j, 0 ≤ xStar j ∧ xStar j ≤ ξ ∧ 0 ≤ zStar j ∧ zStar j ≤ ξ)
    (hcompStar : xStar ⬝ᵥ zStar = 0)
    (hr0 : combinedResidual A b c x0 lam0 z0 ≠ 0)
    (h0 : InInfeasibleNsNbhd A b c γ β
      (vecNorm (combinedResidual A b c x0 lam0 z0)) (ξ ^ 2) x0 lam0 z0) :
    let r0Norm := vecNorm (combinedResidual A b c x0 lam0 z0)
    let C3 := infeasibleC3 γ β r0Norm ξ αDec
    let ω := infeasibleOmega γ β
    let C6 := infeasibleC6 γ β σMax C3
    let κ := infeasibleKappa ω C6
    let C5 := infeasibleC5 γ C3 σMin κ
    ∃ (x : ℕ → n → ℝ) (lam : ℕ → m → ℝ) (z : ℕ → n → ℝ)
      (dx : ℕ → n → ℝ) (dlam : ℕ → m → ℝ) (dz : ℕ → n → ℝ) (α : ℕ → ℝ),
      x 0 = x0 ∧ lam 0 = lam0 ∧ z 0 = z0 ∧ IsAlgo1Trace A b c x lam z dx dlam dz α σ ∧
      (∀ j, α (2 * j) =
        min 1 (min (((1 + C3) * ω ^ 2)⁻¹) (C5 / (Fintype.card n : ℝ) ^ 5))) ∧
      (∀ j, α (2 * j + 1) = C3⁻¹ * α (2 * j)) := by
  set r0Norm := vecNorm (combinedResidual A b c x0 lam0 z0)
  set C3 := infeasibleC3 γ β r0Norm ξ αDec
  set ω := infeasibleOmega γ β
  set C6 := infeasibleC6 γ β σMax C3
  set κ := infeasibleKappa ω C6
  set C5 := infeasibleC5 γ C3 σMin κ
  set N := (Fintype.card n : ℝ)
  obtain ⟨_, hC3_ge1, hC3_pos, _, _, hC5_pos, hdelta_le, hC5_inv_lt, hC5_le1⟩ :=
    infeasible_constants_valid (r0Norm := r0Norm) (ξ := ξ) hγ0 hγ1 hβ hσMin hσMax
      ((hσ 0).1.trans (hσ 0).2) hαDec hdec_p
  have hN_ge1 : 1 ≤ N := show (1 : ℝ) ≤ (Fintype.card n : ℝ) from by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hN_pos : 0 < N := by linarith
  have hN2_le_N5 : N ^ 2 ≤ N ^ 5 := pow_le_pow_right₀ hN_ge1 (by norm_num)
  set αEven : ℝ := min 1 (min (((1 + C3) * ω ^ 2)⁻¹) (C5 / N ^ 5))
  set αOdd : ℝ := C3⁻¹ * αEven
  have hαEven_eq : αEven = C5 / N ^ 5 := by
    have hN5_ge1 : (1 : ℝ) ≤ N ^ 5 := one_le_pow₀ hN_ge1
    have hle1 : C5 / N ^ 5 ≤ 1 := (div_le_self hC5_pos.le hN5_ge1).trans hC5_le1
    have hle2 : C5 / N ^ 5 ≤ ((1 + C3) * ω ^ 2)⁻¹ :=
      (div_le_self hC5_pos.le hN5_ge1).trans hC5_inv_lt.le
    rw [show αEven = min 1 (min (((1 + C3) * ω ^ 2)⁻¹) (C5 / N ^ 5)) from rfl,
      min_eq_right hle2, min_eq_right hle1]
  have hαEven_pos : 0 < αEven := by rw [hαEven_eq]; positivity
  have hαEven_le1 : αEven ≤ 1 := min_le_left _ _
  have hαEven_delta : αEven ≤ infeasibleNewtonDelta γ β σMin σMax αDec / N ^ 2 := by
    rw [hαEven_eq]
    exact (div_le_div_of_nonneg_left hC5_pos.le (pow_pos hN_pos 2) hN2_le_N5).trans
      (div_le_div_of_nonneg_right hdelta_le (sq_nonneg N))
  have hαOdd_nn : 0 ≤ αOdd := by dsimp only [αOdd]; positivity
  have hαOdd_le1 : αOdd ≤ 1 := by
    have hinv : C3⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC3_ge1
    exact (mul_le_mul hinv hαEven_le1 hαEven_pos.le zero_le_one).trans_eq (one_mul 1)
  have hαOdd_lb : (C3 * C5)⁻¹ * N ^ 5 * αEven ^ 2 ≤ αOdd := by
    dsimp only [αOdd]
    rw [hαEven_eq]
    have hC3ne := hC3_pos.ne'; have hC5ne := hC5_pos.ne'
    have hNne : N ^ 5 ≠ 0 := by positivity
    field_simp; exact le_rfl
  have hαOdd_ub : αOdd ≤ C3⁻¹ * αEven := le_rfl
  set q : ℝ := (1 - αEven) * (1 - αOdd)
  have hq_nn : 0 ≤ q := mul_nonneg (sub_nonneg.mpr hαEven_le1) (sub_nonneg.mpr hαOdd_le1)
  have hq_le1 : q ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hαOdd_le1) (sub_le_self _ hαEven_pos.le)).trans
      (sub_le_self _ hαOdd_nn)
  let st := infPairState A b c hA x0 lam0 z0 σ αEven αOdd
  let dir0 : ℕ → (n → ℝ) × (m → ℝ) × (n → ℝ) := fun j ↦
    infNewtonDir A b c hA (st j).1 (st j).2.1 (st j).2.2 (σ (2 * j))
  let mid : ℕ → (n → ℝ) × (m → ℝ) × (n → ℝ) := fun j ↦
    ((st j).1 + αEven • (dir0 j).1, (st j).2.1 + αEven • (dir0 j).2.1,
      (st j).2.2 + αEven • (dir0 j).2.2)
  let dir1 : ℕ → (n → ℝ) × (m → ℝ) × (n → ℝ) := fun j ↦
    infQNDir A b c (st j).1 (st j).2.1 (st j).2.2 αEven (dir0 j).1 (dir0 j).2.1 (dir0 j).2.2
      (mid j).1 (mid j).2.1 (mid j).2.2 (σ (2 * j + 1))
  have hstate : ∀ j,
      InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2) (st j).1 (st j).2.1 (st j).2.2 ∧
      combinedResidual A b c (st j).1 (st j).2.1 (st j).2.2 =
        q ^ j • combinedResidual A b c x0 lam0 z0 ∧
      InfSufficientDecrease A b c γ β r0Norm (ξ ^ 2) αDec
        (st j).1 (st j).2.1 (st j).2.2 (dir0 j).1 (dir0 j).2.1 (dir0 j).2.2 αEven := by
    intro j
    induction j with
    | zero =>
      have h0' : InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2) (st 0).1 (st 0).2.1 (st 0).2.2 := h0
      have hcomb0 : combinedResidual A b c (st 0).1 (st 0).2.1 (st 0).2.2 =
          q ^ 0 • combinedResidual A b c x0 lam0 z0 := by
        simp only [pow_zero, one_smul]; rfl
      have hN0 := infNewtonDir_spec hA (st 0).2.1 h0'.x_pos h0'.z_pos
        (b := b) (c := c) (σ := σ (2 * 0))
      obtain ⟨hdx0, hdz0⟩ := infeasible_newton_scaled_dir_bound hγ0 hγ1.le hβ hξ
        (by linarith [hσ (2 * 0)]) ((hσ (2 * 0)).2.trans hσMax.le) hx0 hz0 hpStar hdStar hStar
        hcompStar zero_le_one le_rfl hr0 (by simpa only [pow_zero] using hcomb0) h0' hN0
      have hsuf0 := (infeasible_newton_sufficient_decrease hγ0 hγ1 hβ (vecNorm_nonneg _) hξ hσMin
        (hσ (2 * 0)).1 (hσ (2 * 0)).2 hαDec (by linarith) h0' hN0 hdx0 hdz0
        ⟨hαEven_pos.le, hαEven_delta⟩).1
      exact ⟨h0', hcomb0, hsuf0⟩
    | succ j ih =>
      obtain ⟨hnbhd_j, hcomb_j, hsuf_j⟩ := ih
      have hnbhd_mid :
          InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2) (mid j).1 (mid j).2.1 (mid j).2.2 :=
        (infSufficientDecrease_iff.mp hsuf_j).1
      have hN_j := infNewtonDir_spec hA (st j).2.1 hnbhd_j.x_pos hnbhd_j.z_pos
        (b := b) (c := c) (σ := σ (2 * j))
      have hQ_j := infQNDir_spec A b c (st j).1 (st j).2.1 (st j).2.2 αEven
        (dir0 j).1 (dir0 j).2.1 (dir0 j).2.2 (mid j).1 (mid j).2.1 (mid j).2.2 (σ (2 * j + 1))
      have hp_j : IsNewtonQNPair A b c (st j).1 (st j).2.1 (st j).2.2 (σ (2 * j)) αEven
          (dir0 j).1 (dir0 j).2.1 (dir0 j).2.2 (mid j).1 (mid j).2.1 (mid j).2.2
          (σ (2 * j + 1)) αOdd (dir1 j).1 (dir1 j).2.1 (dir1 j).2.2
          (st (j + 1)).1 (st (j + 1)).2.1 (st (j + 1)).2.2 := isNewtonQNPair_iff.mpr
        ⟨hnbhd_j.x_pos, hnbhd_j.z_pos, hnbhd_mid.x_pos, hnbhd_mid.z_pos,
          hN_j, rfl, rfl, rfl, hQ_j, rfl, rfl, rfl⟩
      have hqj0 : 0 ≤ q ^ j := pow_nonneg hq_nn j
      have hqj1 : q ^ j ≤ 1 := pow_le_one₀ hq_nn hq_le1
      have hsuf_qn := infeasible_qn_sufficient_decrease hA hp_j hγ0 hγ1 hβ hξ hσMin
        (hσ (2 * j)).1 (hσ (2 * j)).2 (hσ (2 * j + 1)).1 (hσ (2 * j + 1)).2 hαDec hdec_p
        hγ_low hx0 hz0 hpStar hdStar hStar hcompStar hqj0 hqj1 hr0 hcomb_j hnbhd_j hsuf_j
        hαEven_pos le_rfl hαOdd_lb hαOdd_ub
      have hnbhd_next : InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2)
          (st (j + 1)).1 (st (j + 1)).2.1 (st (j + 1)).2.2 :=
        (infSufficientDecrease_iff.mp hsuf_qn).1
      have hp_mid : primalResidual A b (mid j).1 = (1 - αEven) • primalResidual A b (st j).1 :=
        primalResidual_step_eq hN_j.primal_eq
      have hd_mid : dualResidual 0 A c (mid j).1 (mid j).2.1 (mid j).2.2 =
          (1 - αEven) • dualResidual 0 A c (st j).1 (st j).2.1 (st j).2.2 :=
        dualResidual_step_eq hN_j.dual_eq
      have hcomb_mid : combinedResidual A b c (mid j).1 (mid j).2.1 (mid j).2.2 =
          (1 - αEven) • combinedResidual A b c (st j).1 (st j).2.1 (st j).2.2 :=
        combinedResidual_smul A b c hp_mid hd_mid
      have hjac := hQ_j.kktJacobian_prev_mulVec hA hnbhd_j.x_pos hnbhd_j.z_pos rfl rfl rfl
      have hp_next : primalResidual A b (st (j + 1)).1 =
          (1 - αOdd) • primalResidual A b (mid j).1 :=
        primalResidual_step_eq hjac.2.1
      have hd_next : dualResidual 0 A c (st (j + 1)).1 (st (j + 1)).2.1 (st (j + 1)).2.2 =
          (1 - αOdd) • dualResidual 0 A c (mid j).1 (mid j).2.1 (mid j).2.2 :=
        dualResidual_step_eq hjac.1
      have hcomb_next : combinedResidual A b c (st (j + 1)).1 (st (j + 1)).2.1 (st (j + 1)).2.2 =
          q ^ (j + 1) • combinedResidual A b c x0 lam0 z0 := by
        rw [combinedResidual_smul A b c hp_next hd_next, hcomb_mid, hcomb_j, smul_smul, smul_smul,
          pow_succ']
        congr 1; ring
      have hqj1_0 : 0 ≤ q ^ (j + 1) := pow_nonneg hq_nn _
      have hqj1_1 : q ^ (j + 1) ≤ 1 := pow_le_one₀ hq_nn hq_le1
      have hN_next := infNewtonDir_spec hA (st (j + 1)).2.1 hnbhd_next.x_pos hnbhd_next.z_pos
        (b := b) (c := c) (σ := σ (2 * (j + 1)))
      obtain ⟨hdx_next, hdz_next⟩ := infeasible_newton_scaled_dir_bound hγ0 hγ1.le hβ hξ
        (by linarith [hσ (2 * (j + 1))]) ((hσ (2 * (j + 1))).2.trans hσMax.le) hx0 hz0 hpStar
        hdStar hStar hcompStar hqj1_0 hqj1_1 hr0 hcomb_next hnbhd_next hN_next
      have hsuf_next := (infeasible_newton_sufficient_decrease hγ0 hγ1 hβ (vecNorm_nonneg _) hξ
        hσMin (hσ (2 * (j + 1))).1 (hσ (2 * (j + 1))).2 hαDec (by linarith) hnbhd_next hN_next
        hdx_next hdz_next ⟨hαEven_pos.le, hαEven_delta⟩).1
      exact ⟨hnbhd_next, hcomb_next, hsuf_next⟩
  let state := evenOddSeq st mid; let dir := evenOddSeq dir0 dir1
  let α := evenOddSeq (fun _ ↦ αEven) (fun _ ↦ αOdd)
  let x : ℕ → n → ℝ := fun k ↦ (state k).1; let lam : ℕ → m → ℝ := fun k ↦ (state k).2.1
  let z : ℕ → n → ℝ := fun k ↦ (state k).2.2; let dx : ℕ → n → ℝ := fun k ↦ (dir k).1
  let dlam : ℕ → m → ℝ := fun k ↦ (dir k).2.1; let dz : ℕ → n → ℝ := fun k ↦ (dir k).2.2
  have hα_Icc : ∀ k, α k ∈ Set.Icc 0 1 := fun k ↦ by
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [show α (2 * j) = αEven from evenOddSeq_even _ _ j]
      exact ⟨hαEven_pos.le, hαEven_le1⟩
    · rw [show α (2 * j + 1) = αOdd from evenOddSeq_odd _ _ j]
      exact ⟨hαOdd_nn, hαOdd_le1⟩
  refine ⟨x, lam, z, dx, dlam, dz, α,
    by dsimp only [x, state]; rw [evenOddSeq_zero]; rfl,
    by dsimp only [lam, state]; rw [evenOddSeq_zero]; rfl,
    by dsimp only [z, state]; rw [evenOddSeq_zero]; rfl,
    ?_, fun j ↦ by dsimp only [α]; rw [evenOddSeq_even],
    fun j ↦ by dsimp only [α]; rw [evenOddSeq_odd, evenOddSeq_even]⟩
  rw [isAlgo1Trace_iff]
  refine ⟨by dsimp only [x, state]; rw [evenOddSeq_zero]; exact (hstate 0).1.x_pos,
    by dsimp only [z, state]; rw [evenOddSeq_zero]; exact (hstate 0).1.z_pos,
    fun k ↦ ?_⟩
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hN := infNewtonDir_spec hA (st j).2.1 (hstate j).1.x_pos (hstate j).1.z_pos
      (b := b) (c := c) (σ := σ (2 * j))
    have hmid_nbhd :
        InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2) (mid j).1 (mid j).2.1 (mid j).2.2 :=
      (infSufficientDecrease_iff.mp (hstate j).2.2).1
    rw [isAlgo1Step_iff]
    refine ⟨fun _ ↦ ?_, fun hodd ↦ absurd (even_two_mul j) (Nat.not_even_iff_odd.mpr hodd),
      ?_, ?_, ?_, hα_Icc (2 * j), ?_, ?_⟩
    · simpa only [x, lam, z, dx, dlam, dz, state, dir, evenOddSeq_even] using hN
    · simp only [x, dx, state, dir, α, evenOddSeq_odd, evenOddSeq_even, mid]
    · simp only [lam, dlam, state, dir, α, evenOddSeq_odd, evenOddSeq_even, mid]
    · simp only [z, dz, state, dir, α, evenOddSeq_odd, evenOddSeq_even, mid]
    · simpa only [x, state, evenOddSeq_odd] using hmid_nbhd.x_pos
    · simpa only [z, state, evenOddSeq_odd] using hmid_nbhd.z_pos
  · have hQ := infQNDir_spec A b c (st j).1 (st j).2.1 (st j).2.2 αEven
      (dir0 j).1 (dir0 j).2.1 (dir0 j).2.2 (mid j).1 (mid j).2.1 (mid j).2.2 (σ (2 * j + 1))
    have h2j2 : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
    rw [isAlgo1Step_iff]
    refine ⟨fun heven ↦ absurd heven (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩), fun _ ↦ ?_,
      ?_, ?_, ?_, hα_Icc (2 * j + 1), ?_, ?_⟩
    · simpa only [Nat.add_sub_cancel, x, lam, z, dx, dlam, dz, state, dir, α,
        evenOddSeq_even, evenOddSeq_odd] using hQ
    · simp only [h2j2, x, dx, state, dir, α, evenOddSeq_even, evenOddSeq_odd]; rfl
    · simp only [h2j2, lam, dlam, state, dir, α, evenOddSeq_even, evenOddSeq_odd]; rfl
    · simp only [h2j2, z, dz, state, dir, α, evenOddSeq_even, evenOddSeq_odd]; rfl
    · rw [h2j2]; simpa only [x, state, evenOddSeq_even] using (hstate (j + 1)).1.x_pos
    · rw [h2j2]; simpa only [z, state, evenOddSeq_even] using (hstate (j + 1)).1.z_pos

/-- Concrete non-vacuity witness on a genuine non-degenerate three-dimensional linear program
(`min x₁ + x₂` subject to `x₀ + x₁ + x₂ = 3`, `x ≥ 0`), simultaneously satisfying all hypotheses of
`infeasible_qn_sufficient_decrease` and `infeasible_O_n5_complexity` under standard Lean
axioms. -/
theorem exists_infeasible_nonvacuity_fin_three :
    ∃ (A : Matrix (Fin 1) (Fin 3) ℝ) (b : Fin 1 → ℝ) (c xStar zStar : Fin 3 → ℝ)
      (lamStar : Fin 1 → ℝ)
      (x : ℕ → Fin 3 → ℝ) (lam : ℕ → Fin 1 → ℝ) (z : ℕ → Fin 3 → ℝ)
      (dx : ℕ → Fin 3 → ℝ) (dlam : ℕ → Fin 1 → ℝ) (dz : ℕ → Fin 3 → ℝ)
      (α σ : ℕ → ℝ) (γ β ξ σMin σMax αDec : ℝ),
      let r0Norm := vecNorm (combinedResidual A b c (x 0) (lam 0) (z 0))
      let C3 := infeasibleC3 γ β r0Norm ξ αDec
      let ω := infeasibleOmega γ β
      let C6 := infeasibleC6 γ β σMax C3
      let κ := infeasibleKappa ω C6
      let C5 := infeasibleC5 γ C3 σMin κ
      A.HasFullRowRank ∧
      0 < γ ∧ γ < 1 ∧ 1 ≤ β ∧ 0 < ξ ∧
      0 < σMin ∧ σMax < 1 ∧ (∀ k, σMin ≤ σ k ∧ σ k ≤ σMax) ∧
      0 < αDec ∧ αDec + σMax ≤ 1 - σMin ∧
      infeasibleGammaLowerBound β σMin ≤ γ ∧
      x 0 = infeasibleStartX (Fin 3) ξ ∧ z 0 = infeasibleStartX (Fin 3) ξ ∧
      A *ᵥ xStar = b ∧ Aᵀ *ᵥ lamStar + zStar = c ∧
      (∀ j, 0 ≤ xStar j ∧ xStar j ≤ ξ ∧ 0 ≤ zStar j ∧ zStar j ≤ ξ) ∧
      xStar ⬝ᵥ zStar = 0 ∧
      combinedResidual A b c (x 0) (lam 0) (z 0) ≠ 0 ∧
      IsAlgo1Trace A b c x lam z dx dlam dz α σ ∧
      IsNewtonQNPair A b c (x 0) (lam 0) (z 0) (σ 0) (α 0) (dx 0) (dlam 0) (dz 0)
        (x 1) (lam 1) (z 1) (σ 1) (α 1) (dx 1) (dlam 1) (dz 1) (x 2) (lam 2) (z 2) ∧
      InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2) (x 0) (lam 0) (z 0) ∧
      InfSufficientDecrease A b c γ β r0Norm (ξ ^ 2) αDec
        (x 0) (lam 0) (z 0) (dx 0) (dlam 0) (dz 0) (α 0) ∧
      InfSufficientDecrease A b c γ β r0Norm (ξ ^ 2) αDec
        (x 1) (lam 1) (z 1) (dx 1) (dlam 1) (dz 1) (α 1) ∧
      (∀ j, α (2 * j) =
        min 1 (min (((1 + C3) * ω ^ 2)⁻¹) (C5 / (Fintype.card (Fin 3) : ℝ) ^ 5))) ∧
      (∀ j, α (2 * j + 1) = C3⁻¹ * α (2 * j)) ∧
      0 < α 0 ∧ (C3 * C5)⁻¹ * (Fintype.card (Fin 3) : ℝ) ^ 5 * α 0 ^ 2 ≤ α 1 ∧
      α 1 ≤ C3⁻¹ * α 0 := by
  let A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of (fun _ _ ↦ 1)
  let b : Fin 1 → ℝ := fun _ ↦ 3
  let c : Fin 3 → ℝ := fun j ↦ if j = 0 then 0 else 1
  let xStar : Fin 3 → ℝ := fun j ↦ if j = 0 then 3 else 0
  let lamStar : Fin 1 → ℝ := 0
  let zStar : Fin 3 → ℝ := fun j ↦ if j = 0 then 0 else 1
  let x0 : Fin 3 → ℝ := infeasibleStartX (Fin 3) 3
  let lam0 : Fin 1 → ℝ := 0
  let z0 : Fin 3 → ℝ := infeasibleStartX (Fin 3) 3
  let σ : ℕ → ℝ := fun _ ↦ (1 / 100 : ℝ)
  have hA : A.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y; refine ⟨fun j ↦ if j = 0 then y 0 else 0, ?_⟩
    ext i; rw [Fin.eq_zero i]
    simp [A, Matrix.mulVec, dotProduct]
  have hpStar : A *ᵥ xStar = b := by
    ext i; rw [Fin.eq_zero i]
    simp only [A, xStar, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three]
    norm_num
  have hdStar : Aᵀ *ᵥ lamStar + zStar = c := by
    ext j; fin_cases j <;> simp [lamStar, zStar, c, Matrix.mulVec_zero]
  have hStar : ∀ j : Fin 3, 0 ≤ xStar j ∧ xStar j ≤ 3 ∧ 0 ≤ zStar j ∧ zStar j ≤ 3 := by
    intro j; fin_cases j <;> norm_num [xStar, zStar]
  have hcompStar : xStar ⬝ᵥ zStar = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, xStar, zStar]; norm_num
  have hr0_ne : combinedResidual A b c x0 lam0 z0 ≠ 0 := by
    intro h0
    have h0' := congrFun h0 (Sum.inl 0)
    simp only [combinedResidual_inl, A, x0, b, Matrix.mulVec, dotProduct, Matrix.of_apply,
      infeasibleStartX_apply, Fin.sum_univ_three, Pi.zero_apply] at h0'
    norm_num at h0'
  have hγ_low : infeasibleGammaLowerBound (1 : ℝ) (1 / 100) ≤ 9 / 10 := by
    rw [infeasibleGammaLowerBound_def]
    have hsq : (92 / 9 : ℝ) ^ 2 ≤ (8 * (1 : ℝ) + 2) ^ 2 + 4 / (3 * (1 / 100)) := by norm_num
    have hrt_le : (92 / 9 : ℝ) ≤ Real.sqrt ((8 * (1 : ℝ) + 2) ^ 2 + 4 / (3 * (1 / 100))) :=
      Real.le_sqrt_of_sq_le hsq
    have hden_ge : (20 / 9 : ℝ) ≤
        -(8 * (1 : ℝ)) + Real.sqrt ((8 * (1 : ℝ) + 2) ^ 2 + 4 / (3 * (1 / 100))) := by
      linarith only [hrt_le]
    rw [div_le_iff₀ (by linarith only [hden_ge])]
    linarith only [hden_ge]
  have hμ0 : compMeasure x0 z0 = 3 ^ 2 := infeasibleStartComp (3 : ℝ)
  have h0_nbhd : InInfeasibleNsNbhd A b c (9 / 10) 1
      (vecNorm (combinedResidual A b c x0 lam0 z0)) (3 ^ 2) x0 lam0 z0 := by
    rw [inInfeasibleNsNbhd_iff, hμ0]
    refine ⟨?_, fun j ↦ by simp [x0], fun j ↦ by simp [z0], fun j ↦ ?_⟩
    · have heq : (vecNorm (combinedResidual A b c x0 lam0 z0) / 3 ^ 2) * 1 * 3 ^ 2 =
          vecNorm (combinedResidual A b c x0 lam0 z0) := by ring
      rw [heq]
    · simp only [x0, z0, infeasibleStartX_apply]; norm_num
  obtain ⟨x, lam, z, dx, dlam, dz, α, hx0_eq, hlam0_eq, hz0_eq, ht, hα_even, hα_odd⟩ :=
    exists_infeasible_algo1Trace (γ := (9 / 10 : ℝ)) (β := 1) (ξ := 3) (σMin := 1 / 100)
      (σMax := 1 / 100) (αDec := 1 / 2) hA (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩) (by norm_num) (by norm_num)
      hγ_low rfl rfl hpStar hdStar hStar hcompStar hr0_ne h0_nbhd
  have hr0_eq : vecNorm (combinedResidual A b c (x 0) (lam 0) (z 0)) =
      vecNorm (combinedResidual A b c x0 lam0 z0) := by
    rw [hx0_eq, hlam0_eq, hz0_eq]
  have hr0_ne' : combinedResidual A b c (x 0) (lam 0) (z 0) ≠ 0 := by
    simpa only [hx0_eq, hlam0_eq, hz0_eq] using hr0_ne
  have h0_nbhd' : InInfeasibleNsNbhd A b c (9 / 10) 1
      (vecNorm (combinedResidual A b c (x 0) (lam 0) (z 0))) (3 ^ 2) (x 0) (lam 0) (z 0) := by
    simpa only [hx0_eq, hlam0_eq, hz0_eq] using h0_nbhd
  set r0Norm := vecNorm (combinedResidual A b c (x 0) (lam 0) (z 0))
  set C3 := infeasibleC3 (9 / 10) 1 r0Norm 3 (1 / 2)
  set ω := infeasibleOmega (9 / 10) 1
  set C6 := infeasibleC6 (9 / 10) 1 (1 / 100) C3
  set κ := infeasibleKappa ω C6
  set C5 := infeasibleC5 (9 / 10) C3 (1 / 100) κ
  obtain ⟨_, _, hC3_pos, _, _, hC5_pos, hdelta_le, hC5_inv_lt, hC5_le1⟩ :=
    infeasible_constants_valid (γ := 9 / 10) (β := 1) (r0Norm := r0Norm) (ξ := 3)
      (σMin := 1 / 100) (σMax := 1 / 100) (αDec := 1 / 2)
      (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
      (by norm_num) (by norm_num)
  have hN_ge1 : (1 : ℝ) ≤ (Fintype.card (Fin 3) : ℝ) := by norm_num
  have hN5_ge1 : (1 : ℝ) ≤ (Fintype.card (Fin 3) : ℝ) ^ 5 := one_le_pow₀ hN_ge1
  have hα_even' : ∀ j, α (2 * j) =
      min 1 (min (((1 + C3) * ω ^ 2)⁻¹) (C5 / (Fintype.card (Fin 3) : ℝ) ^ 5)) := by
    intro j; simpa only [r0Norm, C3, ω, C6, κ, C5, hr0_eq] using hα_even j
  have hα_odd' : ∀ j, α (2 * j + 1) = C3⁻¹ * α (2 * j) := by
    intro j; simpa only [r0Norm, C3, hr0_eq] using hα_odd j
  have hα0_eq : α 0 = C5 / (Fintype.card (Fin 3) : ℝ) ^ 5 := by
    rw [hα_even' 0]
    have hle1 : C5 / (Fintype.card (Fin 3) : ℝ) ^ 5 ≤ 1 :=
      (div_le_self hC5_pos.le hN5_ge1).trans hC5_le1
    have hle2 : C5 / (Fintype.card (Fin 3) : ℝ) ^ 5 ≤ ((1 + C3) * ω ^ 2)⁻¹ :=
      (div_le_self hC5_pos.le hN5_ge1).trans hC5_inv_lt.le
    rw [min_eq_right hle2, min_eq_right hle1]
  have hα0_pos : 0 < α 0 := by rw [hα0_eq]; positivity
  have hα0_delta : α 0 ≤
      infeasibleNewtonDelta (9 / 10) 1 (1 / 100) (1 / 100) (1 / 2) /
        (Fintype.card (Fin 3) : ℝ) ^ 2 := by
    rw [hα0_eq]
    have hN25 : (Fintype.card (Fin 3) : ℝ) ^ 2 ≤ (Fintype.card (Fin 3) : ℝ) ^ 5 := by norm_num
    exact (div_le_div_of_nonneg_left hC5_pos.le (by norm_num) hN25).trans
      (div_le_div_of_nonneg_right hdelta_le (sq_nonneg _))
  have hN0 := (isAlgo1Step_iff.mp ((isAlgo1Trace_iff.mp ht).2.2 0)).1 ⟨0, rfl⟩
  obtain ⟨hdx0, hdz0⟩ := infeasible_newton_scaled_dir_bound (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) hx0_eq hz0_eq hpStar hdStar hStar hcompStar
    zero_le_one le_rfl hr0_ne' (by simp) h0_nbhd' hN0
  have hsuf0 : InfSufficientDecrease A b c (9 / 10) 1 r0Norm (3 ^ 2) (1 / 2)
      (x 0) (lam 0) (z 0) (dx 0) (dlam 0) (dz 0) (α 0) :=
    (infeasible_newton_sufficient_decrease (by norm_num) (by norm_num) le_rfl
      (vecNorm_nonneg _) (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
      h0_nbhd' hN0 hdx0 hdz0 ⟨hα0_pos.le, hα0_delta⟩).1
  have hα1_lb : (C3 * C5)⁻¹ * (Fintype.card (Fin 3) : ℝ) ^ 5 * α 0 ^ 2 ≤ α 1 := by
    rw [hα_odd' 0, hα0_eq]
    have hC3ne := hC3_pos.ne'; have hC5ne := hC5_pos.ne'
    have hNne : (Fintype.card (Fin 3) : ℝ) ^ 5 ≠ 0 := by norm_num
    field_simp; exact le_rfl
  have hα1_ub : α 1 ≤ C3⁻¹ * α 0 := (hα_odd' 0).le
  have hqn0 := ht.newtonQNPair_at_two_mul 0
  have hsuf1 : InfSufficientDecrease A b c (9 / 10) 1 r0Norm (3 ^ 2) (1 / 2)
      (x 1) (lam 1) (z 1) (dx 1) (dlam 1) (dz 1) (α 1) :=
    infeasible_qn_sufficient_decrease hA hqn0 (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num) le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) hγ_low hx0_eq hz0_eq
      hpStar hdStar hStar hcompStar zero_le_one le_rfl hr0_ne' (by simp) h0_nbhd' hsuf0
      hα0_pos (hα_even' 0).le hα1_lb hα1_ub
  refine ⟨A, b, c, xStar, zStar, lamStar, x, lam, z, dx, dlam, dz, α, σ,
    9 / 10, 1, 3, 1 / 100, 1 / 100, 1 / 2,
    hA, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num,
    fun _ ↦ ⟨le_rfl, le_rfl⟩, by norm_num, by norm_num, hγ_low, hx0_eq, hz0_eq,
    hpStar, hdStar, hStar, hcompStar, hr0_ne', ht, hqn0, h0_nbhd', hsuf0, hsuf1,
    hα_even', hα_odd', hα0_pos, hα1_lb, hα1_ub⟩

end NonVacuity

end Papers.arxiv_2208_08771
