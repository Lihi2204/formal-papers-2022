module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanyukta Deshpande, Lavanya Marla, Alan
   Scheller-Wolf, Siddharth Prakash Singh, "Capacity Management in a Pandemic with Endogenous
   Patient Choices and Flows", arXiv:2207.05016 (v1), https://arxiv.org/abs/2207.05016.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05016.Defs
import Mathlib.Topology.Order.Compact

/-!
# Single-Period Decomposition and Existence for arXiv:2207.05016

Formalization of Sections 3.2 and 4.1–4.2 of `arXiv:2207.05016v1`: exhaustive decomposition
(`lem: exhaustive`), capacity contiguity (`lem: contiguity of feasible`), regimes 1–5
(`lem: 1to5feasible`), boundary degeneracy (`lem: Degeneracy`), existence (`lem: existencelemma`,
`thm: existence`), full capacity utilization (`lem: fullcapacity`), and source discrepancy
witnesses for `(eq: IndicatorLP2)`, `(eq: LPEDextracases)`, and `lem: 1to5feasible`.
-/

namespace Papers.arxiv_2207_05016

public section

open Matrix
open scoped Topology

/-! ### 1. Monotonicity, Objective Nonnegativity, and Exhaustive Decomposition -/

/-- Capacity monotonicity of feasibility (`lem: contiguity of feasible`). -/
theorem IsFeasible.mono_cap {P : HospitalParams} {Gam1 Gam2 : ℝ} {x : FluidState}
    (hGam : Gam1 ≤ Gam2) (hx : IsFeasible P Gam1 x) : IsFeasible P Gam2 x :=
  { hx with cap_le := hx.cap_le.trans hGam }

/-- Capacity monotonicity of restricted feasibility (`lem: contiguity of feasible`). -/
theorem Combination.isFeasibleIn_mono_cap {P : HospitalParams} {Gam1 Gam2 : ℝ}
    {c : Combination} {x : FluidState} (hGam : Gam1 ≤ Gam2)
    (hx : Combination.IsFeasibleIn P Gam1 c x) : Combination.IsFeasibleIn P Gam2 c x :=
  ⟨hx.1.mono_cap hGam, hx.2⟩

/-- If a combination is feasible at `Gam1`, it remains feasible for all `Gam2 >= Gam1`
(`lem: contiguity of feasible`). -/
theorem Combination.exists_isFeasibleIn_mono_cap {P : HospitalParams} {Gam1 Gam2 : ℝ}
    {c : Combination} (hGam : Gam1 ≤ Gam2) (h : ∃ x, Combination.IsFeasibleIn P Gam1 c x) :
    ∃ x, Combination.IsFeasibleIn P Gam2 c x :=
  let ⟨x, hx⟩ := h; ⟨x, Combination.isFeasibleIn_mono_cap hGam hx⟩

/-- Under standing well-posedness, the objective is nonnegative on any feasible state. -/
theorem IsFeasible.objective_nonneg {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : IsFeasible P Gam x) : 0 ≤ objective P x := by
  rw [objective_def]
  have := add_nonneg hP.d10_nonneg (mul_nonneg hP.s1_pos.le hP.sig1_pos.le)
  have := mul_nonneg hP.s2_pos.le hP.sig2_pos.le; have := mul_nonneg hP.s3_pos.le hP.sig3_pos.le
  rcases hx.h_nonneg with ⟨_, _, _, _⟩; nlinarith

/-- Any feasible state achieving objective `0` is globally optimal. -/
theorem IsFeasible.isOptimal_of_objective_eq_zero {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {x : FluidState} (hx : IsFeasible P Gam x) (h0 : objective P x = 0) :
    IsOptimal P Gam x := ⟨hx, fun _ hy ↦ h0.symm ▸ hy.objective_nonneg hP⟩

private lemma exists_inComb_of_bounds {x : FluidState} (ha1 : 0 ≤ x.aE1 ∧ x.aE1 ≤ 1)
    (ha2 : 0 ≤ x.aE2 ∧ x.aE2 ≤ 1) (ha3 : 0 ≤ x.aE3 ∧ x.aE3 ≤ 1)
    (haC : 0 ≤ x.aC ∧ x.aC ≤ 1) (haN : 0 ≤ x.aN ∧ x.aN ≤ 1) (hord : x.aE2 ≤ x.aE3)
    (hp1 : x.aE1 < 1 → x.aE3 = 0) (hp3 : x.aE3 < 1 → x.aE2 = 0) :
    ∃ c : Combination, Combination.InComb c x := by
  have mk (k1 k2 k3 k4 : Combination) (h1 : x.aC = 1 ∧ x.aN = 1 → Combination.InComb k1 x)
      (h2 : (0 ≤ x.aC ∧ x.aC < 1) ∧ x.aN = 1 → Combination.InComb k2 x)
      (h3 : x.aC = 1 ∧ (0 ≤ x.aN ∧ x.aN < 1) → Combination.InComb k3 x)
      (h4 : (0 ≤ x.aC ∧ x.aC < 1) ∧ (0 ≤ x.aN ∧ x.aN < 1) → Combination.InComb k4 x) :
      ∃ c, Combination.InComb c x := by
    rcases eq_or_lt_of_le haC.2 with hC | hC <;> rcases eq_or_lt_of_le haN.2 with hN | hN
    · exact ⟨k1, h1 ⟨hC, hN⟩⟩
    · exact ⟨k3, h3 ⟨hC, haN.1, hN⟩⟩
    · exact ⟨k2, h2 ⟨⟨haC.1, hC⟩, hN⟩⟩
    · exact ⟨k4, h4 ⟨⟨haC.1, hC⟩, ⟨haN.1, hN⟩⟩⟩
  rcases eq_or_lt_of_le ha1.2 with h1 | h1
  · rcases eq_or_lt_of_le ha3.2 with h3 | h3
    · rcases eq_or_lt_of_le ha2.2 with h2 | h2
      · exact mk .c1 .c2 .c3 .c4 (fun h ↦ ⟨⟨h1, h2, h3⟩, h⟩) (fun h ↦ ⟨⟨h1, h2, h3⟩, h⟩)
          (fun h ↦ ⟨⟨h1, h2, h3⟩, h⟩) (fun h ↦ ⟨⟨h1, h2, h3⟩, h⟩)
      · exact mk .c5 .c6 .c7 .c8 (fun h ↦ ⟨⟨h1, ⟨ha2.1, h2⟩, h3⟩, h⟩)
          (fun h ↦ ⟨⟨h1, ⟨ha2.1, h2⟩, h3⟩, h⟩) (fun h ↦ ⟨⟨h1, ⟨ha2.1, h2⟩, h3⟩, h⟩)
          (fun h ↦ ⟨⟨h1, ⟨ha2.1, h2⟩, h3⟩, h⟩)
    · exact mk .c9 .c10 .c11 .c12 (fun h ↦ ⟨⟨h1, hp3 h3, ha3.1, h3⟩, h⟩)
        (fun h ↦ ⟨⟨h1, hp3 h3, ha3.1, h3⟩, h⟩) (fun h ↦ ⟨⟨h1, hp3 h3, ha3.1, h3⟩, h⟩)
        (fun h ↦ ⟨⟨h1, hp3 h3, ha3.1, h3⟩, h⟩)
  · have h3 := hp1 h1; have h2 : x.aE2 = 0 := le_antisymm (hord.trans h3.le) ha2.1
    exact mk .c13 .c14 .c15 .c16 (fun h ↦ ⟨⟨⟨ha1.1, h1⟩, h2, h3⟩, h⟩)
      (fun h ↦ ⟨⟨⟨ha1.1, h1⟩, h2, h3⟩, h⟩) (fun h ↦ ⟨⟨⟨ha1.1, h1⟩, h2, h3⟩, h⟩)
      (fun h ↦ ⟨⟨⟨ha1.1, h1⟩, h2, h3⟩, h⟩)

/-- Mutual exclusivity of the combinatorial congestion regimes (`lem: exhaustive`). -/
theorem Combination.mutuallyExclusive {k1 k2 : Combination} {x : FluidState}
    (h1 : Combination.InComb k1 x) (h2 : Combination.InComb k2 x) : k1 = k2 := by
  rw [Combination.inComb_def] at h1 h2
  cases k1 <;> cases k2 <;> simp only at h1 h2 <;> first | rfl | exact False.elim (by linarith)

/-- Every feasible state lies in at least one combination (`lem: exhaustive`). -/
theorem Combination.exhaustive {P : HospitalParams} {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) : ∃ c : Combination, Combination.IsFeasibleIn P Gam c x :=
  let ⟨c, hc⟩ := exists_inComb_of_bounds hx.aE1_mem hx.aE2_mem hx.aE3_mem hx.aC_mem hx.aN_mem
    hx.aE_order.1 hx.hped_prio_aE hx.lped_prio_aE
  ⟨c, hx, hc⟩

/-- Every feasible state belongs to a unique combination (`lem: exhaustive`). -/
theorem Combination.existsUnique_isFeasibleIn {P : HospitalParams} {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) : ∃! c : Combination, Combination.IsFeasibleIn P Gam c x :=
  let ⟨c, hc⟩ := Combination.exhaustive hx
  ⟨c, hc, fun _ hc' ↦ Combination.mutuallyExclusive hc'.2 hc.2⟩

/-! ### 2. Relaxed Feasibility and Private Matrix / State Helpers -/

/-- Closed relaxation of `IsFeasible`, replacing discontinuous zero-queue rules at unit
efficiency with closed indicator and bound constraints. -/
structure IsRelaxedFeasible (P : HospitalParams) (Gam : ℝ) (x : FluidState) : Prop where
  aE1_mem : 0 ≤ x.aE1 ∧ x.aE1 ≤ 1
  aE2_mem : 0 ≤ x.aE2 ∧ x.aE2 ≤ 1
  aE3_mem : 0 ≤ x.aE3 ∧ x.aE3 ≤ 1
  aC_mem : 0 ≤ x.aC ∧ x.aC ≤ 1
  aN_mem : 0 ≤ x.aN ∧ x.aN ≤ 1
  aE_order : x.aE2 ≤ x.aE3 ∧ x.aE3 ≤ x.aE1
  prio : (1 - x.aE1) * x.aE3 = 0 ∧ (1 - x.aE1) * x.muE23 = 0 ∧ (1 - x.aE3) * x.aE2 = 0
  mu_nonneg : 0 ≤ x.muE1 ∧ 0 ≤ x.muE23 ∧ 0 ≤ x.muC ∧ 0 ≤ x.muN
  q_nonneg : 0 ≤ x.qE1 ∧ 0 ≤ x.qE23 ∧ 0 ≤ x.qC ∧ 0 ≤ x.qN
  h_nonneg : 0 ≤ x.h1 ∧ 0 ≤ x.h2C ∧ 0 ≤ x.h2N ∧ 0 ≤ x.h3
  flows : flowHPEq P x ∧ flowLPEq P x ∧ flowCEq P x ∧ flowNEq P x ∧
    flowH1Eq P x ∧ flowH2CEq P x ∧ flowH2NEq P x ∧ flowH3Eq P x
  q_le : x.qE1 ≤ x.muE1 * P.tauE1 ∧ x.qE23 ≤ x.muE23 * P.tauE3 ∧
    x.qC ≤ x.muC * P.tauC ∧ x.qN ≤ x.muN * P.tauN
  inds : (1 - x.aE1) * (x.qE1 - x.muE1 * P.tauE1) = 0 ∧ x.qE1 * x.muE23 = 0 ∧
    x.aE2 * (1 - x.aE2) * (x.qE23 - x.muE23 * P.tauE2) = 0 ∧
    x.aE3 * (1 - x.aE3) * (x.qE23 - x.muE23 * P.tauE3) = 0 ∧
    (1 - x.aC) * (x.qC - x.muC * P.tauC) = 0 ∧ (1 - x.aN) * (x.qN - x.muN * P.tauN) = 0
  cap_le : x.totalCap ≤ Gam

private lemma tauN_pos {P : HospitalParams} (hP : P.WellPosed) : 0 < P.tauN := by
  rw [HospitalParams.tauN_def]; exact div_pos hP.B_pos (mul_pos hP.phi_pos hP.s2_pos)

private lemma zero_prod_of_lt {a b : ℝ} (ha : a ≤ 1) (hb : a < 1 → b = 0) : (1 - a) * b = 0 := by
  rcases eq_or_lt_of_le ha with h | h <;> [rw [h, sub_self, zero_mul]; rw [hb h, mul_zero]]

private lemma q_le_of_cases {a q mu tau : ℝ} (ha : a ≤ 1) (hm : 0 ≤ mu) (ht : 0 ≤ tau)
    (h1 : a = 1 → q = 0) (h2 : a < 1 → q = mu * tau) : q ≤ mu * tau := by
  rcases eq_or_lt_of_le ha with h | h <;> [exact (h1 h).symm ▸ mul_nonneg hm ht; rw [h2 h]]

/-- Every feasible state satisfies `IsRelaxedFeasible`. -/
theorem IsFeasible.isRelaxedFeasible {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : IsFeasible P Gam x) : IsRelaxedFeasible P Gam x :=
  { aE1_mem := hx.aE1_mem, aE2_mem := hx.aE2_mem, aE3_mem := hx.aE3_mem,
    aC_mem := hx.aC_mem, aN_mem := hx.aN_mem, aE_order := hx.aE_order,
    prio := ⟨zero_prod_of_lt hx.aE1_mem.2 hx.hped_prio_aE,
      zero_prod_of_lt hx.aE1_mem.2 hx.hped_prio_mu, zero_prod_of_lt hx.aE3_mem.2 hx.lped_prio_aE⟩,
    mu_nonneg := hx.mu_nonneg, q_nonneg := hx.q_nonneg, h_nonneg := hx.h_nonneg,
    flows := ⟨hx.flowHP, hx.flowLP, hx.flowC, hx.flowN,
      hx.flowH1, hx.flowH2C, hx.flowH2N, hx.flowH3⟩,
    q_le := ⟨q_le_of_cases hx.aE1_mem.2 hx.mu_nonneg.1 hP.tauE1_pos.le hx.qE1_full hx.qE1_cong,
      by rcases eq_or_lt_of_le hx.aE1_mem.2 with h1 | h1
         · rcases eq_or_lt_of_le hx.aE3_mem.2 with h3 | h3
           · rcases eq_or_lt_of_le hx.aE2_mem.2 with h2 | h2
             · exact (hx.qE23_full h2).symm ▸ mul_nonneg hx.mu_nonneg.2.1 hP.tauE3_pos.le
             · rw [hx.qE23_s2_cong h3 h2]
               exact mul_le_mul_of_nonneg_left hP.tauE2_lt_tauE3.le hx.mu_nonneg.2.1
           · rw [hx.qE23_s3_cong h1 h3]
         · exact (hx.qE23_hped_cong h1).symm ▸ mul_nonneg hx.mu_nonneg.2.1 hP.tauE3_pos.le,
      q_le_of_cases hx.aC_mem.2 hx.mu_nonneg.2.2.1 hP.tauC_pos.le hx.qC_full hx.qC_cong,
      q_le_of_cases hx.aN_mem.2 hx.mu_nonneg.2.2.2 (tauN_pos hP).le hx.qN_full hx.qN_cong⟩,
    inds := ⟨hx.indHP, hx.indLP1, hx.indLP2_repaired, hx.indLP3_repaired, hx.indC, hx.indN⟩,
    cap_le := hx.cap_le }

/-- Every relaxed-feasible state lies in a unique combination (`InComb`). -/
theorem IsRelaxedFeasible.exhaustive {P : HospitalParams} {Gam : ℝ} {x : FluidState}
    (hx : IsRelaxedFeasible P Gam x) : ∃! c : Combination, Combination.InComb c x := by
  have hp1 : x.aE1 < 1 → x.aE3 = 0 := fun hlt ↦
    (mul_eq_zero.mp hx.prio.1).resolve_left (sub_ne_zero.mpr hlt.ne')
  have hp3 : x.aE3 < 1 → x.aE2 = 0 := fun hlt ↦
    (mul_eq_zero.mp hx.prio.2.2).resolve_left (sub_ne_zero.mpr hlt.ne')
  obtain ⟨c, hc⟩ := exists_inComb_of_bounds hx.aE1_mem hx.aE2_mem hx.aE3_mem hx.aC_mem
    hx.aN_mem hx.aE_order.1 hp1 hp3
  exact ⟨c, hc, fun _ hc' ↦ Combination.mutuallyExclusive hc' hc⟩

private lemma forall_fin4 {p : Fin 4 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) :
    ∀ i, p i := fun i ↦ by fin_cases i <;> assumption

private lemma vec4_congr {a0 a1 a2 a3 b0 b1 b2 b3 : ℝ}
    (h : (![a0, a1, a2, a3] : Fin 4 → ℝ) = ![b0, b1, b2, b3]) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 :=
  ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩

private lemma eps_mul_le_gap {g d r : ℝ} (hd : 0 < d) : min r (g / d) * d ≤ g :=
  (mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le).trans (by rw [div_mul_cancel₀ _ hd.ne'])

private lemma inv_diag_pos_of_isZMatrix {A : Matrix (Fin 4) (Fin 4) ℝ} (hZ : A.IsZMatrix)
    (hdiag : ∀ i, 0 < A i i) (hdet : IsUnit A.det) (hinv : A⁻¹.IsEntrywiseNonneg) (i : Fin 4) :
    0 < A⁻¹ i i := by
  have hrow := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M i i) (Matrix.nonsing_inv_mul _ hdet)
  rw [Matrix.mul_apply, Matrix.one_apply_eq,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hrow
  have : ∑ k ∈ Finset.univ.erase i, A⁻¹ i k * A k i ≤ 0 := Finset.sum_nonpos fun k hk ↦
    mul_nonpos_of_nonneg_of_nonpos (hinv i k)
      ((Matrix.isZMatrix_iff.mp hZ) (Finset.mem_erase.mp hk).1)
  exact pos_of_mul_pos_left (by linarith) (hdiag i).le

private lemma inv_nonneg_of_exists_pos_mulVec_pos {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hZ : A.IsZMatrix) (hdiag : ∀ i, 0 < A i i) {w : Fin 4 → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∀ i, 0 < (A *ᵥ w) i) :
    IsUnit A.det ∧ A⁻¹.IsEntrywiseNonneg ∧ ∀ i, 0 < A⁻¹ i i := by
  have hZ' := Matrix.isZMatrix_iff.mp hZ
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by
    have h1 := hw i
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h1
    have : ∑ j ∈ Finset.univ.erase i, A i j * w j ≤ 0 := Finset.sum_nonpos fun j hj ↦
      mul_nonpos_of_nonpos_of_nonneg (hZ' (Finset.mem_erase.mp hj).1.symm) (hw0 j)
    exact pos_of_mul_pos_right (by linarith) (hdiag i).le
  let B := A * diagonal w
  have hBZ : Bᵀ.IsZMatrix := Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
    change B j i ≤ 0; simp only [B, Matrix.mul_diagonal]
    exact mul_nonpos_of_nonpos_of_nonneg (hZ' hij.symm) (hw0 i)
  have hBdiag : ∀ i, 0 < Bᵀ i i := fun i ↦ by
    change 0 < B i i; simp only [B, Matrix.mul_diagonal]; exact mul_pos (hdiag i) (hw_pos i)
  have hBdom : Bᵀ.IsStrictlyColDiagDominant := Matrix.isStrictlyColDiagDominant_iff.mpr fun i ↦ by
    rw [Matrix.offDiagColSum_def, Real.norm_of_nonneg (hBdiag i).le]
    have h1 : ∑ j ∈ Finset.univ.erase i, ‖Bᵀ j i‖ = -∑ j ∈ Finset.univ.erase i, A i j * w j := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j hj ↦ by
        change ‖B i j‖ = -(A i j * w j); simp only [B, Matrix.mul_diagonal, Real.norm_eq_abs]
        exact abs_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (hZ' (Finset.mem_erase.mp hj).1.symm) (hw0 j))
    have hsum := hw i
    rw [Matrix.mulVec, dotProduct,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum
    change _ < B i i; simp only [B, Matrix.mul_diagonal]; linarith
  obtain ⟨hBM, hBinv⟩ := inv_isEntrywiseNonneg_of_colDiagDom hBZ hBdom hBdiag
  let C := (Bᵀ)⁻¹ᵀ
  have hBC : B * C = 1 := by
    simpa [C, Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose
      (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hBM.isUnit))
  have hAC : A * (diagonal w * C) = 1 := by rwa [← Matrix.mul_assoc]
  have hAdet : IsUnit A.det := isUnit_iff_exists_inv.mpr
    ⟨(diagonal w * C).det, by rw [← Matrix.det_mul, hAC, Matrix.det_one]⟩
  have hAinv : A⁻¹ = diagonal w * C := by
    calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (A⁻¹ * A) * (diagonal w * C) := by rw [← hAC, Matrix.mul_assoc]
      _ = diagonal w * C := by rw [Matrix.nonsing_inv_mul _ hAdet, Matrix.one_mul]
  have hAnn : A⁻¹.IsEntrywiseNonneg :=
    hAinv ▸ (Matrix.IsEntrywiseNonneg.diagonal hw0).mul hBinv.transpose
  exact ⟨hAdet, hAnn, inv_diag_pos_of_isZMatrix hZ hdiag hAdet hAnn⟩

private lemma repoMatrixAlpha_inv_nonneg {P : HospitalParams} (hP : P.WellPosed)
    {aE1 aE2 aE3 aC aN : ℝ} (ha1 : 0 ≤ aE1) (ha2 : 0 ≤ aE2 ∧ aE2 ≤ 1) (ha3 : 0 ≤ aE3)
    (haC : 0 ≤ aC ∧ aC ≤ 1) (haN : 0 ≤ aN ∧ aN ≤ 1) :
    IsUnit (repoMatrixAlpha P aE1 aE2 aE3 aC aN).det ∧
      (repoMatrixAlpha P aE1 aE2 aE3 aC aN)⁻¹.IsEntrywiseNonneg ∧
      ∀ i, 0 < (repoMatrixAlpha P aE1 aE2 aE3 aC aN)⁻¹ i i := by
  obtain ⟨hZ, hdom, hdiag⟩ := repoMatrixAlpha_isStrictlyColDiagDominant hP ha1 ha2 ha3 haC haN
  obtain ⟨hM, hinv⟩ := inv_isEntrywiseNonneg_of_colDiagDom hZ hdom hdiag
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  exact ⟨hdet, hinv, inv_diag_pos_of_isZMatrix hZ hdiag hdet hinv⟩

private lemma mulVec_le_and_lt_at {M M' : Matrix (Fin 4) (Fin 4) ℝ}
    (hMM' : ∀ i j, M i j ≤ M' i j) (hdet : IsUnit M'.det) (hinv : M'⁻¹.IsEntrywiseNonneg)
    (hdiag : ∀ i, 0 < M'⁻¹ i i) {v v' b b' : Fin 4 → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hMv : M *ᵥ v = b) (hM'v' : M' *ᵥ v' = b') (hb : ∀ i, b' i ≤ b i) :
    (∀ i, v' i ≤ v i) ∧ ∀ k, b' k < b k → v' k < v k := by
  let r : Fin 4 → ℝ := (M' - M) *ᵥ v + (b - b')
  have hM_nn : ∀ i, 0 ≤ ((M' - M) *ᵥ v) i := fun i ↦ by
    rw [Matrix.mulVec, dotProduct]; exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hMM' i j)) (hv j)
  have hr_nn : ∀ i, 0 ≤ r i := fun i ↦ add_nonneg (hM_nn i) (sub_nonneg.mpr (hb i))
  have hv_eq : v - v' = M'⁻¹ *ᵥ r := by
    have hMr : M' *ᵥ (v - v') = r := by
      simp only [r, Matrix.mulVec_sub, Matrix.sub_mulVec, hMv, hM'v']; abel
    rw [← hMr, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hdiff : ∀ j, v j - v' j = (M'⁻¹ *ᵥ r) j := fun j ↦ congrFun hv_eq j
  refine ⟨fun i ↦ by linarith [hinv.mulVec_nonneg hr_nn i, hdiff i], fun k hk ↦ ?_⟩
  have hk_pos : 0 < r k := by change 0 < ((M' - M) *ᵥ v) k + (b k - b' k); linarith [hM_nn k]
  have hsum : (M'⁻¹ *ᵥ r) k = M'⁻¹ k k * r k + ∑ j ∈ Finset.univ.erase k, M'⁻¹ k j * r j := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have hpos : 0 < (M'⁻¹ *ᵥ r) k := hsum ▸ add_pos_of_pos_of_nonneg (mul_pos (hdiag k) hk_pos)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hinv k j) (hr_nn j))
  linarith [hdiff k]

private lemma repoMatrixAlpha_mulVec_apply (P : HospitalParams) (a1 a2 a3 aC aN : ℝ)
    (h : Fin 4 → ℝ) : repoMatrixAlpha P a1 a2 a3 aC aN *ᵥ h =
      ![(P.sig1 + P.d12 + P.d10 + a1 * P.b1) * h 0 - P.d21 * h 1 - P.d21 * h 2,
        -P.d12 * P.pc * h 0 + (P.sig2 + P.d23 + P.d21 + (1 - (1 - a2) * (1 - aC)) * P.b2) *
          h 1 - P.d32 * P.pc * h 3,
        -P.d12 * (1 - P.pc) * h 0 + (P.sig2 + P.d23 + P.d21 +
          (1 - (1 - a2) * (1 - aN)) * P.b2) * h 2 - P.d32 * (1 - P.pc) * h 3,
        -P.d23 * h 1 - P.d23 * h 2 + (P.d32 + P.d34 + P.sig3 + a3 * P.b3) * h 3] := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      repoMatrixAlpha_def, repoMatrixFree_def] <;> ring

private lemma repoMatrixAlpha_mulVec_of_flows {P : HospitalParams} {x : FluidState}
    (h1 : flowH1Eq P x) (h2C : flowH2CEq P x) (h2N : flowH2NEq P x) (h3 : flowH3Eq P x) :
    repoMatrixAlpha P x.aE1 x.aE2 x.aE3 x.aC x.aN *ᵥ x.repoVec =
      ![(P.lam1 + (x.qC + x.qN) * P.d21) * (1 - x.aE1),
        (1 - x.aE2) * (1 - x.aC) * P.pc * P.lam2,
        (1 - x.aE2) * (1 - x.aN) * (1 - P.pc) * P.lam2, P.lam3 * (1 - x.aE3)] := by
  rw [repoMatrixAlpha_mulVec_apply, flowH1Eq_def] at *
  rw [flowH2CEq_def] at h2C; rw [flowH2NEq_def] at h2N; rw [flowH3Eq_def] at h3
  ext i; fin_cases i <;> simp <;> linarith

private lemma weighted_repo_conservation_of_flows (P : HospitalParams) (x : FluidState)
    (hHP : flowHPEq P x) (hLP : flowLPEq P x) (hC : flowCEq P x) (hN : flowNEq P x)
    (h1 : flowH1Eq P x) (h2C : flowH2CEq P x) (h2N : flowH2NEq P x) (h3 : flowH3Eq P x) :
    (P.sig1 + P.d10) * x.h1 + P.sig2 * (x.h2C + x.h2N) + (P.d34 + P.sig3) * x.h3 =
      P.lam + (x.qC + x.qN) * P.d21 - x.totalCap := by
  rw [flowHPEq_def] at hHP; rw [flowLPEq_def] at hLP; rw [flowCEq_def] at hC
  rw [flowNEq_def] at hN; rw [flowH1Eq_def] at h1; rw [flowH2CEq_def] at h2C
  rw [flowH2NEq_def] at h2N; rw [flowH3Eq_def] at h3
  rw [FluidState.totalCap_def, HospitalParams.lam_def]; linarith

private noncomputable abbrev effRhsED1 (P : HospitalParams) (aE2 aE3 aC aN : ℝ) : Fin 4 → ℝ :=
  ![0, (1 - aE2) * (1 - aC) * P.pc * P.lam2, (1 - aE2) * (1 - aN) * (1 - P.pc) * P.lam2,
    P.lam3 * (1 - aE3)]

private noncomputable def buildState (P : HospitalParams) (aE1 aE2 aE3 aC aN : ℝ)
    (h : Fin 4 → ℝ) : FluidState :=
  let muC := aC * (P.p * P.lam2 * P.pc + P.p * P.b2 * h 1 +
    ((1 - P.p) * P.lam2 * P.pc + (1 - P.p) * P.b2 * h 1) * (1 - aE2))
  let muN := aN * (P.p * P.lam2 * (1 - P.pc) + P.p * P.b2 * h 2 +
    ((1 - P.p) * P.lam2 * (1 - P.pc) + (1 - P.p) * P.b2 * h 2) * (1 - aE2))
  let qC := if aC = 1 then 0 else muC * P.tauC; let qN := if aN = 1 then 0 else muN * P.tauN
  let muE1 := (P.lam1 + P.b1 * h 0 + (qC + qN) * P.d21) * aE1
  let muE23 := (1 - P.p) * (P.lam2 + P.b2 * h 1 + P.b2 * h 2) * aE2 +
    (P.lam3 + P.b3 * h 3) * aE3 + (P.p * P.lam2 * P.pc + P.p * P.b2 * h 1) * (1 - aC) * aE2 +
    (P.p * P.lam2 * (1 - P.pc) + P.p * P.b2 * h 2) * (1 - aN) * aE2
  let qE1 := if aE1 < 1 then muE1 * P.tauE1 else 0
  let qE23 := if aE1 < 1 then 0 else if aE3 < 1 then muE23 * P.tauE3
    else if aE2 < 1 then muE23 * P.tauE2 else 0
  { aE1 := aE1, aE2 := aE2, aE3 := aE3, aC := aC, aN := aN, muE1 := muE1, muE23 := muE23,
    muC := muC, muN := muN, qE1 := qE1, qE23 := qE23, qC := qC, qN := qN,
    h1 := h 0, h2C := h 1, h2N := h 2, h3 := h 3 }

private lemma buildState_nonneg {P : HospitalParams} (hP : P.WellPosed) {a1 a2 a3 aC aN : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2 ∧ a2 ≤ 1) (ha3 : 0 ≤ a3) (haC : 0 ≤ aC ∧ aC ≤ 1)
    (haN : 0 ≤ aN ∧ aN ≤ 1) {h : Fin 4 → ℝ} (hh : ∀ i, 0 ≤ h i) :
    let x := buildState P a1 a2 a3 aC aN h
    (0 ≤ x.muE1 ∧ 0 ≤ x.muE23 ∧ 0 ≤ x.muC ∧ 0 ≤ x.muN) ∧
      (0 ≤ x.qE1 ∧ 0 ≤ x.qE23 ∧ 0 ≤ x.qC ∧ 0 ≤ x.qN) := by
  have := hP.p_nonneg; have := sub_nonneg.mpr hP.p_le_one; have := hP.lam1_pos.le
  have := hP.lam2_pos.le; have := hP.lam3_pos.le; have := hP.pc_pos.le
  have := sub_nonneg.mpr hP.pc_lt_one.le; have := hP.b1_nonneg; have := hP.b2_nonneg
  have := hP.b3_nonneg; have := hP.d21_nonneg; have := hP.tauC_pos.le; have := (tauN_pos hP).le
  have := hP.tauE1_pos.le; have := hP.tauE2_pos.le; have := hP.tauE3_pos.le; have := ha1
  have := ha2.1; have := ha3; have := haC.1; have := haN.1; have := sub_nonneg.mpr ha2.2
  have := sub_nonneg.mpr haC.2; have := sub_nonneg.mpr haN.2; have := hh 0; have := hh 1
  have := hh 2; have := hh 3
  have hqC : 0 ≤ (buildState P a1 a2 a3 aC aN h).qC := by
    dsimp [buildState]; split_ifs <;> positivity
  have hqN : 0 ≤ (buildState P a1 a2 a3 aC aN h).qN := by
    dsimp [buildState]; split_ifs <;> positivity
  have hmuE1 : 0 ≤ (buildState P a1 a2 a3 aC aN h).muE1 := by
    dsimp [buildState] at hqC hqN ⊢; positivity
  exact ⟨⟨hmuE1, by dsimp [buildState]; positivity, by dsimp [buildState]; positivity,
    by dsimp [buildState]; positivity⟩, ⟨by dsimp [buildState]; split_ifs <;> positivity,
    by dsimp [buildState]; split_ifs <;> positivity, hqC, hqN⟩⟩

private lemma buildState_isFeasible {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {aE1 aE2 aE3 aC aN : ℝ} (ha1 : 0 ≤ aE1 ∧ aE1 ≤ 1) (ha2 : 0 ≤ aE2 ∧ aE2 ≤ 1)
    (ha3 : 0 ≤ aE3 ∧ aE3 ≤ 1) (haC : 0 ≤ aC ∧ aC ≤ 1) (haN : 0 ≤ aN ∧ aN ≤ 1)
    (hord : aE2 ≤ aE3 ∧ aE3 ≤ aE1) (hp1 : aE1 < 1 → aE3 = 0) (hp3 : aE3 < 1 → aE2 = 0)
    {h : Fin 4 → ℝ} (hh : ∀ i, 0 ≤ h i)
    (hsol : repoMatrixAlpha P aE1 aE2 aE3 aC aN *ᵥ h =
      ![(P.lam1 + ((buildState P aE1 aE2 aE3 aC aN h).qC +
          (buildState P aE1 aE2 aE3 aC aN h).qN) * P.d21) * (1 - aE1),
        (1 - aE2) * (1 - aC) * P.pc * P.lam2, (1 - aE2) * (1 - aN) * (1 - P.pc) * P.lam2,
        P.lam3 * (1 - aE3)])
    (hcap : (buildState P aE1 aE2 aE3 aC aN h).totalCap ≤ Gam) :
    IsFeasible P Gam (buildState P aE1 aE2 aE3 aC aN h) := by
  have hnn := buildState_nonneg hP ha1.1 ha2 ha3.1 haC haN hh
  rw [repoMatrixAlpha_mulVec_apply] at hsol; obtain ⟨hf1, hf2C, hf2N, hf3⟩ := vec4_congr hsol
  exact
    { aE1_mem := ha1, aE2_mem := ha2, aE3_mem := ha3, aC_mem := haC, aN_mem := haN,
      aE_order := hord, hped_prio_aE := hp1, lped_prio_aE := hp3,
      hped_prio_mu := fun hlt ↦ by
        have h3 := hp1 hlt; have h2 : aE2 = 0 := le_antisymm (hord.1.trans h3.le) ha2.1
        dsimp [buildState]; rw [h3, h2]; ring,
      mu_nonneg := hnn.1, q_nonneg := hnn.2, h_nonneg := ⟨hh 0, hh 1, hh 2, hh 3⟩,
      flowHP := by rw [flowHPEq_def]; dsimp [buildState]; ring,
      flowLP := by rw [flowLPEq_def]; dsimp [buildState]; ring,
      flowC := by rw [flowCEq_def]; dsimp [buildState]; ring,
      flowN := by rw [flowNEq_def]; dsimp [buildState]; ring,
      flowH1 := by
        change (P.lam1 + h 0 * P.b1 + ((buildState P aE1 aE2 aE3 aC aN h).qC +
          (buildState P aE1 aE2 aE3 aC aN h).qN) * P.d21) * (1 - aE1) + h 1 * P.d21 +
          h 2 * P.d21 - h 0 * (P.sig1 + P.d12 + P.d10 + P.b1) = 0; linear_combination -hf1,
      flowH2C := by
        change (P.pc * P.lam2 + h 1 * P.b2) * (1 - aE2) * (1 - aC) +
          (h 3 * P.d32 + h 0 * P.d12) * P.pc - h 1 * (P.sig2 + P.d23 + P.d21 + P.b2) = 0
        linear_combination -hf2C,
      flowH2N := by
        change ((1 - P.pc) * P.lam2 + h 2 * P.b2) * (1 - aE2) * (1 - aN) +
          (h 3 * P.d32 + h 0 * P.d12) * (1 - P.pc) - h 2 * (P.sig2 + P.d23 + P.d21 + P.b2) = 0
        linear_combination -hf2N,
      flowH3 := by
        change (P.lam3 + h 3 * P.b3) * (1 - aE3) + P.d23 * h 1 + P.d23 * h 2 -
          h 3 * (P.d32 + P.d34 + P.sig3 + P.b3) = 0; linear_combination -hf3,
      qE1_full := fun h1 ↦ by dsimp [buildState] at h1 ⊢; simp [h1],
      qE1_cong := fun h1 ↦ by dsimp [buildState] at h1 ⊢; simp [h1],
      qE23_full := fun h2 ↦ by
        dsimp [buildState] at h2 ⊢
        simp [not_lt_of_ge (h2 ▸ hord.1.trans hord.2), not_lt_of_ge (h2 ▸ hord.1),
          not_lt_of_ge h2.ge],
      qE23_hped_cong := fun h1 ↦ by dsimp [buildState] at h1 ⊢; simp [h1],
      qE23_s2_cong := fun h3 h2 ↦ by
        dsimp [buildState] at h3 h2 ⊢; simp [not_lt_of_ge (h3 ▸ hord.2), not_lt_of_ge h3.ge, h2],
      qE23_s3_cong := fun h1 h3 ↦ by dsimp [buildState] at h1 h3 ⊢; simp [h1, h3],
      qC_full := fun hC ↦ by dsimp [buildState] at hC ⊢; simp [hC],
      qC_cong := fun hC ↦ by dsimp [buildState] at hC ⊢; simp [hC.ne],
      qN_full := fun hN ↦ by dsimp [buildState] at hN ⊢; simp [hN],
      qN_cong := fun hN ↦ by dsimp [buildState] at hN ⊢; simp [hN.ne], cap_le := hcap }

private noncomputable def effMatrixHPED (P : HospitalParams) (aE1 aC aN : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  repoMatrixAlpha P aE1 0 0 aC aN - Matrix.of fun (i j : Fin 4) ↦
    if i = 0 ∧ j = 1 then (1 - aE1) * P.d21 * (if aC = 1 then 0 else aC * P.tauC) * P.b2
    else if i = 0 ∧ j = 2 then (1 - aE1) * P.d21 * (if aN = 1 then 0 else aN * P.tauN) * P.b2
    else 0

private lemma effMatrixHPED_mulVec_apply (P : HospitalParams) (a1 aC aN : ℝ) (h : Fin 4 → ℝ) :
    effMatrixHPED P a1 aC aN *ᵥ h = repoMatrixAlpha P a1 0 0 aC aN *ᵥ h -
      ![(1 - a1) * P.d21 * ((if aC = 1 then 0 else aC * P.tauC) * P.b2 * h 1 +
          (if aN = 1 then 0 else aN * P.tauN) * P.b2 * h 2), 0, 0, 0] := by
  rw [effMatrixHPED, Matrix.sub_mulVec]; congr 1
  by_cases hC : aC = 1 <;> by_cases hN : aN = 1 <;>
    ext i <;> fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hC, hN] <;> ring

private noncomputable abbrev effRhsHPED (P : HospitalParams) (aE1 aC aN : ℝ) : Fin 4 → ℝ :=
  ![(1 - aE1) * (P.lam1 + ((if aC = 1 then 0 else aC * P.tauC) * P.lam2 * P.pc +
      (if aN = 1 then 0 else aN * P.tauN) * P.lam2 * (1 - P.pc)) * P.d21),
    (1 - aC) * P.pc * P.lam2, (1 - aN) * (1 - P.pc) * P.lam2, P.lam3]

private lemma buildState_hped_sol {P : HospitalParams} {aE1 aC aN : ℝ} {h : Fin 4 → ℝ}
    (hsol : effMatrixHPED P aE1 aC aN *ᵥ h = effRhsHPED P aE1 aC aN) :
    repoMatrixAlpha P aE1 0 0 aC aN *ᵥ h =
      ![(P.lam1 + ((buildState P aE1 0 0 aC aN h).qC +
          (buildState P aE1 0 0 aC aN h).qN) * P.d21) * (1 - aE1),
        (1 - 0) * (1 - aC) * P.pc * P.lam2, (1 - 0) * (1 - aN) * (1 - P.pc) * P.lam2,
        P.lam3 * (1 - 0)] := by
  rw [effMatrixHPED_mulVec_apply] at hsol; refine funext (forall_fin4 ?_ ?_ ?_ ?_)
  · have h0 := congrFun hsol 0
    change (repoMatrixAlpha P aE1 0 0 aC aN *ᵥ h) 0 - (1 - aE1) * P.d21 *
      ((if aC = 1 then 0 else aC * P.tauC) * P.b2 * h 1 +
       (if aN = 1 then 0 else aN * P.tauN) * P.b2 * h 2) = effRhsHPED P aE1 aC aN 0 at h0
    by_cases hC : aC = 1 <;> by_cases hN : aN = 1 <;>
      (dsimp [buildState] at h0 ⊢; simp only [hC, hN, ↓reduceIte, sub_zero, zero_mul, add_zero,
        zero_add] at h0 ⊢; linarith)
  · have h1 := congrFun hsol 1
    change (repoMatrixAlpha P aE1 0 0 aC aN *ᵥ h) 1 - 0 = (1 - aC) * P.pc * P.lam2 at h1
    change (repoMatrixAlpha P aE1 0 0 aC aN *ᵥ h) 1 = (1 - 0) * (1 - aC) * P.pc * P.lam2; linarith
  · have h2 := congrFun hsol 2
    change (repoMatrixAlpha P aE1 0 0 aC aN *ᵥ h) 2 - 0 = (1 - aN) * (1 - P.pc) * P.lam2 at h2
    change (repoMatrixAlpha P aE1 0 0 aC aN *ᵥ h) 2 =
      (1 - 0) * (1 - aN) * (1 - P.pc) * P.lam2; linarith
  · have h3 := congrFun hsol 3
    change (repoMatrixAlpha P aE1 0 0 aC aN *ᵥ h) 3 - 0 = P.lam3 at h3
    change (repoMatrixAlpha P aE1 0 0 aC aN *ᵥ h) 3 = P.lam3 * (1 - 0); linarith

private lemma effMatrixHPED_isZMatrix_diag_pos {P : HospitalParams} (hP : P.WellPosed)
    {aE1 aC aN : ℝ} (ha1 : 0 ≤ aE1 ∧ aE1 ≤ 1) (haC : 0 ≤ aC ∧ aC ≤ 1) (haN : 0 ≤ aN ∧ aN ≤ 1) :
    (effMatrixHPED P aE1 aC aN).IsZMatrix ∧ ∀ i, 0 < effMatrixHPED P aE1 aC aN i i := by
  obtain ⟨hZ0, _, hdiag0⟩ :=
    repoMatrixAlpha_isStrictlyColDiagDominant hP ha1.1 ⟨le_rfl, zero_le_one⟩ le_rfl haC haN
  have := sub_nonneg.mpr ha1.2; have := hP.d21_nonneg; have := hP.b2_nonneg; have := haC.1
  have := haN.1; have := hP.tauC_pos.le; have := (tauN_pos hP).le
  refine ⟨Matrix.isZMatrix_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hb := Matrix.isZMatrix_iff.mp hZ0 hij
    fin_cases i <;> fin_cases j <;> simp only [effMatrixHPED, Matrix.sub_apply, Matrix.of_apply]
    all_goals first | exact False.elim (hij rfl) |
      exact sub_nonpos.mpr (hb.trans (by split_ifs <;> positivity))
  · fin_cases i <;> simpa [effMatrixHPED] using hdiag0 _

private lemma q_le_of_ind {a q mu tau mu' : ℝ} (hq : 0 ≤ q) (htau : 0 ≤ tau)
    (hind : (1 - a) * (q - mu * tau) = 0) (hmu : mu' ≤ mu) :
    (if a = 1 then 0 else mu' * tau) ≤ q := by
  split_ifs with h
  · exact hq
  · have : q = mu * tau := by
      linarith [(mul_eq_zero.mp hind).resolve_left (sub_ne_zero.mpr (Ne.symm h))]
    rw [this]; exact mul_le_mul_of_nonneg_right hmu htau

private lemma clinic_rate_le {p l b h1 h2 a1 a2 : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hl : 0 ≤ l)
    (hb : 0 ≤ b) (hh2 : 0 ≤ h2) (ha1 : a1 ≤ 1) (ha : a2 ≤ a1) (hh : h1 ≤ h2) :
    p * l + p * b * h1 + ((1 - p) * l + (1 - p) * b * h1) * (1 - a1) ≤
      p * l + p * b * h2 + ((1 - p) * l + (1 - p) * b * h2) * (1 - a2) := by
  have := sub_nonneg.mpr hp1; have := sub_nonneg.mpr ha1
  have : 0 ≤ (1 - p) * l + (1 - p) * b * h2 := by positivity
  gcongr

private lemma buildState_clinic_le {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : IsRelaxedFeasible P Gam x) (a1' a2' a3' : ℝ)
    (ha2le : x.aE2 ≤ a2') (ha2' : 0 ≤ a2' ∧ a2' ≤ 1) {h' : Fin 4 → ℝ} (hh' : ∀ i, 0 ≤ h' i)
    (hle : ∀ i, h' i ≤ x.repoVec i) :
    let x' := buildState P a1' a2' a3' x.aC x.aN h'
    x'.muC ≤ x.muC ∧ x'.muN ≤ x.muN ∧ x'.qC ≤ x.qC ∧ x'.qN ≤ x.qN ∧
      (0 ≤ a1' → a1' ≤ x.aE1 → x'.muE1 ≤ x.muE1) := by
  have h1 := hle 1; have h2 := hle 2; have h0 := hle 0
  simp only [FluidState.repoVec_zero, FluidState.repoVec_one, FluidState.repoVec_two] at h0 h1 h2
  have hmuC : (buildState P a1' a2' a3' x.aC x.aN h').muC ≤ x.muC := by
    have h := hx.flows.2.2.1; rw [flowCEq_def] at h; dsimp [buildState]
    nlinarith [mul_le_mul_of_nonneg_left (clinic_rate_le hP.p_nonneg hP.p_le_one
      (mul_nonneg hP.lam2_pos.le hP.pc_pos.le) hP.b2_nonneg hx.h_nonneg.2.1 ha2'.2 ha2le h1)
      hx.aC_mem.1]
  have hmuN : (buildState P a1' a2' a3' x.aC x.aN h').muN ≤ x.muN := by
    have h := hx.flows.2.2.2.1; rw [flowNEq_def] at h; dsimp [buildState]
    nlinarith [mul_le_mul_of_nonneg_left (clinic_rate_le hP.p_nonneg hP.p_le_one
      (mul_nonneg hP.lam2_pos.le (sub_nonneg.mpr hP.pc_lt_one.le)) hP.b2_nonneg
      hx.h_nonneg.2.2.1 ha2'.2 ha2le h2) hx.aN_mem.1]
  have hqC := q_le_of_ind hx.q_nonneg.2.2.1 hP.tauC_pos.le hx.inds.2.2.2.2.1 hmuC
  have hqN := q_le_of_ind hx.q_nonneg.2.2.2 (tauN_pos hP).le hx.inds.2.2.2.2.2 hmuN
  refine ⟨hmuC, hmuN, hqC, hqN, fun ha1' ha1le ↦ ?_⟩
  have := hP.p_nonneg; have := sub_nonneg.mpr hP.p_le_one; have := hP.lam2_pos.le
  have := hP.pc_pos.le; have := sub_nonneg.mpr hP.pc_lt_one.le; have := hP.b2_nonneg
  have := sub_nonneg.mpr ha2'.2; have := hh' 1; have := hh' 2; have := ha2'.1
  have := hx.aC_mem.1; have := hx.aN_mem.1; have := hP.tauC_pos.le; have := (tauN_pos hP).le
  have := hP.b1_nonneg; have := hP.d21_nonneg; have := hP.lam1_pos.le; have := hh' 0
  have : 0 ≤ (buildState P a1' a2' a3' x.aC x.aN h').qC := by
    dsimp [buildState]; split_ifs <;> positivity
  have : 0 ≤ (buildState P a1' a2' a3' x.aC x.aN h').qN := by
    dsimp [buildState]; split_ifs <;> positivity
  change (buildState P a1' a2' a3' x.aC x.aN h').qC ≤ x.qC at hqC
  change (buildState P a1' a2' a3' x.aC x.aN h').qN ≤ x.qN at hqN
  have hp1 : P.lam1 + P.b1 * h' 0 + ((buildState P a1' a2' a3' x.aC x.aN h').qC +
      (buildState P a1' a2' a3' x.aC x.aN h').qN) * P.d21 ≤
      P.lam1 + P.b1 * x.h1 + (x.qC + x.qN) * P.d21 := by gcongr
  have hmul := mul_le_mul hp1 ha1le ha1' (by
    have := hx.h_nonneg.1; have := hx.q_nonneg.2.2.1; have := hx.q_nonneg.2.2.2; positivity)
  have h := hx.flows.1; rw [flowHPEq_def] at h; dsimp only [buildState] at hmul ⊢; linarith

/-! ### 3. Combinations 1–5 (`lem: 1to5feasible`) -/

/-- Exact characterization of feasible states in combinations 1–5 (`lem: 1to5feasible`). -/
theorem isFeasibleIn_one_to_five {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {c : Combination} (hc : c = .c1 ∨ c = .c2 ∨ c = .c3 ∨ c = .c4 ∨ c = .c5)
    {x : FluidState} (hx : Combination.IsFeasibleIn P Gam c x) :
    x.repoVec = 0 ∧ objective P x = 0 ∧
      x.totalCap = P.lam + (x.qC + x.qN) * P.d21 ∧ P.lam ≤ x.totalCap ∧ P.lam ≤ Gam := by
  have hxF := hx.1
  have hM := repoMatrixAlpha_mulVec_of_flows hxF.flowH1 hxF.flowH2C hxF.flowH2N hxF.flowH3
  have haE1 : x.aE1 = 1 := by rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact hx.2.1.1
  have haE3 : x.aE3 = 1 := by rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact hx.2.1.2.2
  have h2C : (1 - x.aE2) * (1 - x.aC) = 0 := by
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [hx.2.1.2.1, hx.2.2.1]
  have h2N : (1 - x.aE2) * (1 - x.aN) = 0 := by
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [hx.2.1.2.1, hx.2.2.2]
  have hzero : repoMatrixAlpha P x.aE1 x.aE2 x.aE3 x.aC x.aN *ᵥ x.repoVec = 0 := by
    rw [hM, haE1, haE3, sub_self, mul_zero, mul_zero]; ext i; fin_cases i <;> simp [h2C, h2N]
  have hdet := (repoMatrixAlpha_inv_nonneg hP hxF.aE1_mem.1 hxF.aE2_mem hxF.aE3_mem.1
    hxF.aC_mem hxF.aN_mem).1
  have hrepo : x.repoVec = 0 := by
    rw [← Matrix.one_mulVec x.repoVec, ← Matrix.nonsing_inv_mul _ hdet,
      ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
  have hh1 : x.h1 = 0 := congrFun hrepo 0; have hh2C : x.h2C = 0 := congrFun hrepo 1
  have hh2N : x.h2N = 0 := congrFun hrepo 2; have hh3 : x.h3 = 0 := congrFun hrepo 3
  have hcons := weighted_repo_conservation hxF; rw [hh1, hh2C, hh2N, hh3] at hcons
  have hlam : P.lam ≤ x.totalCap := by
    linarith [mul_nonneg (add_nonneg hxF.q_nonneg.2.2.1 hxF.q_nonneg.2.2.2) hP.d21_nonneg]
  exact ⟨hrepo, by rw [objective_def, hh1, hh2C, hh2N, hh3]; ring,
    by linarith, hlam, hlam.trans hxF.cap_le⟩

/-- Sharp converse of `lem: 1to5feasible`: whenever `P.lam <= Gam`, each of combinations 1–5
is feasible and globally optimal with objective `0`. -/
theorem exists_isOptimal_of_one_to_five {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {c : Combination} (hc : c = .c1 ∨ c = .c2 ∨ c = .c3 ∨ c = .c4 ∨ c = .c5)
    (hGam : P.lam ≤ Gam) :
    ∃ x, Combination.IsFeasibleIn P Gam c x ∧ IsOptimal P Gam x ∧ objective P x = 0 := by
  let a2 : ℝ := if c = .c5 then 0 else 1
  let aC : ℝ := if c = .c2 ∨ c = .c4 then 0 else 1
  let aN : ℝ := if c = .c3 ∨ c = .c4 then 0 else 1
  let x := buildState P 1 a2 1 aC aN 0
  have ha2 : 0 ≤ a2 ∧ a2 ≤ 1 := by dsimp [a2]; split_ifs <;> norm_num
  have haC : 0 ≤ aC ∧ aC ≤ 1 := by dsimp [aC]; split_ifs <;> norm_num
  have haN : 0 ≤ aN ∧ aN ≤ 1 := by dsimp [aN]; split_ifs <;> norm_num
  have ha2C : a2 = 1 ∨ aC = 1 := by rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [a2, aC]
  have ha2N : a2 = 1 ∨ aN = 1 := by rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [a2, aN]
  have hqC : x.qC = 0 := by rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [x, buildState, aC]
  have hqN : x.qN = 0 := by rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [x, buildState, aN]
  have hsol : repoMatrixAlpha P 1 a2 1 aC aN *ᵥ (0 : Fin 4 → ℝ) =
      ![(P.lam1 + (x.qC + x.qN) * P.d21) * (1 - 1), (1 - a2) * (1 - aC) * P.pc * P.lam2,
        (1 - a2) * (1 - aN) * (1 - P.pc) * P.lam2, P.lam3 * (1 - 1)] := by
    rw [Matrix.mulVec_zero]; refine funext (forall_fin4 (by simp) ?_ ?_ (by simp))
    · rcases ha2C with h | h <;> simp [h]
    · rcases ha2N with h | h <;> simp [h]
  have hx_cap : x.totalCap = P.lam := by
    have hcons := weighted_repo_conservation_of_flows P x
      (by rw [flowHPEq_def]; dsimp [x, buildState]; ring)
      (by rw [flowLPEq_def]; dsimp [x, buildState]; ring)
      (by rw [flowCEq_def]; dsimp [x, buildState]; ring)
      (by rw [flowNEq_def]; dsimp [x, buildState]; ring)
      (by rw [flowH1Eq_def]; dsimp [x, buildState]; ring)
      (by rcases ha2C with h | h <;> simp [flowH2CEq_def, x, buildState, h])
      (by rcases ha2N with h | h <;> simp [flowH2NEq_def, x, buildState, h])
      (by rw [flowH3Eq_def]; dsimp [x, buildState]; ring)
    have : x.h1 = 0 ∧ x.h2C = 0 ∧ x.h2N = 0 ∧ x.h3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
    rw [this.1, this.2.1, this.2.2.1, this.2.2.2, hqC, hqN] at hcons; linarith
  have hxF := buildState_isFeasible hP ⟨zero_le_one, le_rfl⟩ ha2 ⟨zero_le_one, le_rfl⟩ haC haN
    ⟨ha2.2, le_rfl⟩ (fun h ↦ absurd h (lt_irrefl _)) (fun h ↦ absurd h (lt_irrefl _))
    (fun _ ↦ le_rfl) hsol (hx_cap ▸ hGam)
  have hobj : objective P x = 0 := by rw [objective_def]; dsimp [x, buildState]; ring
  have hc_in : Combination.InComb c x := by
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      simp [Combination.inComb_def, x, buildState, a2, aC, aN]
  exact ⟨x, ⟨hxF, hc_in⟩, hxF.isOptimal_of_objective_eq_zero hP hobj, hobj⟩

/-- When `Gam < P.lam`, combinations 1–5 are infeasible (`lem: 1to5feasible`). -/
theorem not_isFeasibleIn_one_to_five_of_lt_lam {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hGam : Gam < P.lam) {c : Combination}
    (hc : c = .c1 ∨ c = .c2 ∨ c = .c3 ∨ c = .c4 ∨ c = .c5) (x : FluidState) :
    ¬ Combination.IsFeasibleIn P Gam c x := fun hx ↦
  not_le_of_gt hGam (isFeasibleIn_one_to_five hP hc hx).2.2.2.2

/-! ### 4. Boundary Degeneracy (`lem: Degeneracy`), Combination 16, and Existence -/

/-- Combination 16 is feasible for every nonnegative capacity (`lem: existencelemma`). -/
theorem exists_feasible_c16 {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hGam : 0 ≤ Gam) : ∃ x, Combination.IsFeasibleIn P Gam .c16 x := by
  let b : Fin 4 → ℝ := ![P.lam1, P.lam2 * P.pc, P.lam2 * (1 - P.pc), P.lam3]
  have hb : ∀ i, 0 ≤ b i := forall_fin4 hP.lam1_pos.le (mul_nonneg hP.lam2_pos.le hP.pc_pos.le)
    (mul_nonneg hP.lam2_pos.le (sub_nonneg.mpr hP.pc_lt_one.le)) hP.lam3_pos.le
  let h := (repoMatrixFree P)⁻¹ *ᵥ b
  have hh := (repoMatrixFree_isNonsingularMMatrix_and_inv_nonneg hP).2.mulVec_nonneg hb
  have hsol : effMatrixHPED P 0 0 0 *ᵥ h = effRhsHPED P 0 0 0 := by
    have hmul : repoMatrixFree P *ᵥ h = b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (repoMatrixFree_isUnit_det hP),
        Matrix.one_mulVec]
    have hM_eq : effMatrixHPED P 0 0 0 = repoMatrixFree P := by
      rw [effMatrixHPED, repoMatrixAlpha_def]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hb_eq : effRhsHPED P 0 0 0 = b := by ext i; fin_cases i <;> simp [b, mul_comm]
    rw [hM_eq, hb_eq, hmul]
  let x := buildState P 0 0 0 0 0 h
  have hcap : x.totalCap ≤ Gam := by
    have : x.totalCap = 0 := by rw [FluidState.totalCap_def]; dsimp [x, buildState]; ring
    exact this ▸ hGam
  exact ⟨x, buildState_isFeasible hP ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
    ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, le_rfl⟩
    (fun _ ↦ rfl) (fun _ ↦ rfl) hh (buildState_hped_sol hsol) hcap,
    ⟨⟨le_rfl, zero_lt_one⟩, rfl, rfl⟩, ⟨le_rfl, zero_lt_one⟩, ⟨le_rfl, zero_lt_one⟩⟩

private lemma q_decomp {a q mu tau rate b h : ℝ} (hind : (1 - a) * (q - mu * tau) = 0)
    (hmu : a * (rate + b * h) - mu = 0) : q = (if a = 1 then q else 0) +
      (if a = 1 then 0 else a * tau) * rate + (if a = 1 then 0 else a * tau) * b * h := by
  by_cases h1 : a = 1
  · simp [h1]
  · have hq : q = mu * tau := by
      linarith [(mul_eq_zero.mp hind).resolve_left (sub_ne_zero.mpr (Ne.symm h1))]
    have hm : mu = a * (rate + b * h) := by linarith
    simp only [h1, ↓reduceIte, hq, hm]; ring

private lemma exists_pos_mulVec_pos_effMatrixHPED {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {x : FluidState} (hx : IsRelaxedFeasible P Gam x) (ha1 : x.aE1 < 1) :
    effMatrixHPED P x.aE1 x.aC x.aN *ᵥ x.repoVec = effRhsHPED P x.aE1 x.aC x.aN +
      ![(1 - x.aE1) * ((if x.aC = 1 then x.qC else 0) +
        (if x.aN = 1 then x.qN else 0)) * P.d21, 0, 0, 0] ∧
    ∃ w : Fin 4 → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ i, 0 < (effMatrixHPED P x.aE1 x.aC x.aN *ᵥ w) i := by
  have ha3 : x.aE3 = 0 := (mul_eq_zero.mp hx.prio.1).resolve_left (sub_ne_zero.mpr ha1.ne')
  have ha2 : x.aE2 = 0 := le_antisymm (hx.aE_order.1.trans ha3.le) hx.aE2_mem.1
  have hM := repoMatrixAlpha_mulVec_of_flows hx.flows.2.2.2.2.1 hx.flows.2.2.2.2.2.1
    hx.flows.2.2.2.2.2.2.1 hx.flows.2.2.2.2.2.2.2
  rw [ha2, ha3] at hM
  have hC_fl : x.aC * (P.lam2 * P.pc + P.b2 * x.h2C) - x.muC = 0 := by
    have h := hx.flows.2.2.1; rw [flowCEq_def, ha2, sub_zero] at h; linarith
  have hN_fl : x.aN * (P.lam2 * (1 - P.pc) + P.b2 * x.h2N) - x.muN = 0 := by
    have h := hx.flows.2.2.2.1; rw [flowNEq_def, ha2, sub_zero] at h; linarith
  have hqC_eq := q_decomp hx.inds.2.2.2.2.1 hC_fl
  have hqN_eq := q_decomp hx.inds.2.2.2.2.2 hN_fl
  have hsol : effMatrixHPED P x.aE1 x.aC x.aN *ᵥ x.repoVec =
      effRhsHPED P x.aE1 x.aC x.aN + ![(1 - x.aE1) * ((if x.aC = 1 then x.qC else 0) +
        (if x.aN = 1 then x.qN else 0)) * P.d21, 0, 0, 0] := by
    rw [effMatrixHPED_mulVec_apply, hM]; refine funext (forall_fin4 ?_ ?_ ?_ ?_)
    · rw [hqC_eq, hqN_eq]
      by_cases hC : x.aC = 1 <;> by_cases hN : x.aN = 1 <;> simp [hC, hN] <;> ring
    · by_cases hC : x.aC = 1 <;> simp [hC]
    · by_cases hN : x.aN = 1 <;> simp [hN]
    · simp
  refine ⟨hsol, ?_⟩
  let r0 := (1 - x.aE1) * P.lam1
  have hr0 : 0 < r0 := mul_pos (sub_pos.mpr ha1) hP.lam1_pos
  let eps := min (r0 / (4 * (P.d21 + 1))) (P.lam3 / (4 * (P.d23 + 1)))
  have heps : 0 < eps := lt_min (div_pos hr0 (by linarith [hP.d21_nonneg]))
    (div_pos hP.lam3_pos (by linarith [hP.d23_nonneg]))
  let u1 : ℝ := if x.aC = 1 then 1 else 0; let u2 : ℝ := if x.aN = 1 then 1 else 0
  have hu1 : 0 ≤ u1 ∧ u1 ≤ 1 := by dsimp [u1]; split_ifs <;> norm_num
  have hu2 : 0 ≤ u2 ∧ u2 ≤ 1 := by dsimp [u2]; split_ifs <;> norm_num
  have hMu : effMatrixHPED P x.aE1 x.aC x.aN *ᵥ ![0, u1, u2, 0] =
      ![-P.d21 * u1 - P.d21 * u2, (P.sig2 + P.d23 + P.d21 + x.aC * P.b2) * u1,
        (P.sig2 + P.d23 + P.d21 + x.aN * P.b2) * u2, -P.d23 * u1 - P.d23 * u2] := by
    rw [effMatrixHPED_mulVec_apply, repoMatrixAlpha_mulVec_apply]
    by_cases hC : x.aC = 1 <;> by_cases hN : x.aN = 1 <;>
      ext i <;> fin_cases i <;> simp [u1, u2, hC, hN]
  refine ⟨x.repoVec + eps • ![0, u1, u2, 0], forall_fin4
    (add_nonneg hx.h_nonneg.1 (mul_nonneg heps.le (by simp)))
    (add_nonneg hx.h_nonneg.2.1 (mul_nonneg heps.le hu1.1))
    (add_nonneg hx.h_nonneg.2.2.1 (mul_nonneg heps.le hu2.1))
    (add_nonneg hx.h_nonneg.2.2.2 (mul_nonneg heps.le (by simp))), ?_⟩
  rw [Matrix.mulVec_add, hsol, Matrix.mulVec_smul, hMu]
  have := sub_nonneg.mpr ha1.le; have := hP.lam2_pos.le; have := hP.pc_pos.le
  have := sub_nonneg.mpr hP.pc_lt_one.le; have := hP.d21_nonneg; have := hx.aC_mem.1
  have := hx.aN_mem.1; have := hP.tauC_pos.le; have := (tauN_pos hP).le
  have := hx.q_nonneg.2.2.1; have := hx.q_nonneg.2.2.2
  have he0 : eps * (2 * P.d21) < r0 := by
    have hpos : 0 < 4 * (P.d21 + 1) := by linarith
    nlinarith [min_le_left (r0 / (4 * (P.d21 + 1))) (P.lam3 / (4 * (P.d23 + 1))),
      div_mul_cancel₀ r0 hpos.ne']
  have he3 : eps * (2 * P.d23) < P.lam3 := by
    have hpos : 0 < 4 * (P.d23 + 1) := by linarith [hP.d23_nonneg]
    nlinarith [min_le_right (r0 / (4 * (P.d21 + 1))) (P.lam3 / (4 * (P.d23 + 1))),
      div_mul_cancel₀ P.lam3 hpos.ne']
  have := mul_le_of_le_one_right hP.d21_nonneg hu1.2
  have := mul_le_of_le_one_right hP.d21_nonneg hu2.2
  have := mul_le_of_le_one_right hP.d23_nonneg hu1.2
  have := mul_le_of_le_one_right hP.d23_nonneg hu2.2
  refine forall_fin4 ?_ ?_ ?_ ?_
  · dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, effRhsHPED]
    change 0 < _ + _ + eps * (-P.d21 * u1 - P.d21 * u2)
    have : 0 ≤ (if x.aC = 1 then 0 else x.aC * P.tauC) := by split_ifs <;> positivity
    have : 0 ≤ (if x.aN = 1 then 0 else x.aN * P.tauN) := by split_ifs <;> positivity
    have : 0 ≤ if x.aC = 1 then x.qC else 0 := by split_ifs <;> positivity
    have : 0 ≤ if x.aN = 1 then x.qN else 0 := by split_ifs <;> positivity
    have hr0_eq : (1 - x.aE1) * P.lam1 = r0 := rfl
    have htail : 0 ≤ (1 - x.aE1) * (((if x.aC = 1 then 0 else x.aC * P.tauC) * P.lam2 * P.pc +
      (if x.aN = 1 then 0 else x.aN * P.tauN) * P.lam2 * (1 - P.pc)) * P.d21) := by positivity
    have hrem : 0 ≤ (1 - x.aE1) * ((if x.aC = 1 then x.qC else 0) +
      (if x.aN = 1 then x.qN else 0)) * P.d21 := by positivity
    have hsplit : (![(1 - x.aE1) * (P.lam1 + ((if x.aC = 1 then 0 else x.aC * P.tauC) *
        P.lam2 * P.pc + (if x.aN = 1 then 0 else x.aN * P.tauN) * P.lam2 * (1 - P.pc)) *
        P.d21), (1 - x.aC) * P.pc * P.lam2, (1 - x.aN) * (1 - P.pc) * P.lam2, P.lam3] :
        Fin 4 → ℝ) 0 + ![(1 - x.aE1) * ((if x.aC = 1 then x.qC else 0) +
        (if x.aN = 1 then x.qN else 0)) * P.d21, 0, 0, 0] 0 =
      r0 + (1 - x.aE1) * (((if x.aC = 1 then 0 else x.aC * P.tauC) * P.lam2 * P.pc +
        (if x.aN = 1 then 0 else x.aN * P.tauN) * P.lam2 * (1 - P.pc)) * P.d21) +
        (1 - x.aE1) * ((if x.aC = 1 then x.qC else 0) +
          (if x.aN = 1 then x.qN else 0)) * P.d21 := by
      dsimp only [Matrix.cons_val_zero, r0]; ring
    rw [hsplit]; nlinarith
  · change 0 < (1 - x.aC) * P.pc * P.lam2 + 0 + eps * ((P.sig2 + P.d23 + P.d21 + x.aC * P.b2) * u1)
    by_cases hC : x.aC = 1
    · simp only [u1, hC, ↓reduceIte, sub_self, zero_mul, add_zero, zero_add, mul_one]
      exact mul_pos heps (by linarith [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg, hP.b2_nonneg])
    · simp only [u1, hC, ↓reduceIte, mul_zero, add_zero]
      exact mul_pos (mul_pos (sub_pos.mpr (lt_of_le_of_ne hx.aC_mem.2 hC)) hP.pc_pos) hP.lam2_pos
  · change 0 < (1 - x.aN) * (1 - P.pc) * P.lam2 + 0 +
      eps * ((P.sig2 + P.d23 + P.d21 + x.aN * P.b2) * u2)
    by_cases hN : x.aN = 1
    · simp only [u2, hN, ↓reduceIte, sub_self, zero_mul, add_zero, zero_add, mul_one]
      exact mul_pos heps (by linarith [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg, hP.b2_nonneg])
    · simp only [u2, hN, ↓reduceIte, mul_zero, add_zero]
      exact mul_pos (mul_pos (sub_pos.mpr (lt_of_le_of_ne hx.aN_mem.2 hN))
        (sub_pos.mpr hP.pc_lt_one)) hP.lam2_pos
  · change 0 < P.lam3 + 0 + eps * (-P.d23 * u1 - P.d23 * u2); nlinarith

private lemma hped_solve_and_compare {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : IsRelaxedFeasible P Gam x) (ha1 : x.aE1 < 1)
    {a1' : ℝ} (hle1 : x.aE1 ≤ a1') (ha1' : a1' ≤ 1)
    (hcap : ∀ h' : Fin 4 → ℝ, (∀ i, 0 ≤ h' i) → (∀ i, h' i ≤ x.repoVec i) →
      let x' := buildState P a1' 0 0 x.aC x.aN h'
      x'.muC ≤ x.muC → x'.muN ≤ x.muN → x'.qC ≤ x.qC → x'.qN ≤ x.qN → x'.totalCap ≤ Gam) :
    ∃ x' : FluidState, IsFeasible P Gam x' ∧ x'.aE1 = a1' ∧ x'.aE2 = 0 ∧ x'.aE3 = 0 ∧
      x'.aC = x.aC ∧ x'.aN = x.aN ∧ (∀ i, x'.repoVec i ≤ x.repoVec i) ∧
      (x.aE1 < a1' → x'.repoVec 0 < x.repoVec 0) := by
  have ha3 : x.aE3 = 0 := (mul_eq_zero.mp hx.prio.1).resolve_left (sub_ne_zero.mpr ha1.ne')
  have ha2 : x.aE2 = 0 := le_antisymm (hx.aE_order.1.trans ha3.le) hx.aE2_mem.1
  have ha10 : 0 ≤ a1' := hx.aE1_mem.1.trans hle1
  obtain ⟨hsol, w, hw0, hw⟩ := exists_pos_mulVec_pos_effMatrixHPED hP hx ha1
  obtain ⟨hZ, hdiag⟩ := effMatrixHPED_isZMatrix_diag_pos hP ⟨ha10, ha1'⟩ hx.aC_mem hx.aN_mem
  have := hP.d21_nonneg; have := hP.b1_nonneg; have := hP.b2_nonneg; have := hP.tauC_pos.le
  have := (tauN_pos hP).le; have := hx.aC_mem.1; have := hx.aN_mem.1
  have hm01 (a : ℝ) : effMatrixHPED P a x.aC x.aN 0 1 = repoMatrixFree P 0 1 -
      (if x.aC = 1 then 0 else (1 - a) * P.d21 * (x.aC * P.tauC) * P.b2) := by
    simp only [effMatrixHPED, repoMatrixAlpha_def, Matrix.sub_apply, Matrix.add_apply,
      Matrix.of_apply, diagonal_apply_ne _ (by decide : (0 : Fin 4) ≠ 1), add_zero]
    by_cases hC : x.aC = 1 <;> simp [hC]
  have hm02 (a : ℝ) : effMatrixHPED P a x.aC x.aN 0 2 = repoMatrixFree P 0 2 -
      (if x.aN = 1 then 0 else (1 - a) * P.d21 * (x.aN * P.tauN) * P.b2) := by
    simp only [effMatrixHPED, repoMatrixAlpha_def, Matrix.sub_apply, Matrix.add_apply,
      Matrix.of_apply, diagonal_apply_ne _ (by decide : (0 : Fin 4) ≠ 2), add_zero]
    by_cases hN : x.aN = 1 <;> simp [hN]
  have hMM' : ∀ i j, effMatrixHPED P x.aE1 x.aC x.aN i j ≤ effMatrixHPED P a1' x.aC x.aN i j := by
    intro i j; fin_cases i
    · fin_cases j
      · change _ + x.aE1 * P.b1 - 0 ≤ _ + a1' * P.b1 - 0; gcongr
      · change effMatrixHPED P x.aE1 x.aC x.aN 0 1 ≤ effMatrixHPED P a1' x.aC x.aN 0 1
        rw [hm01, hm01]; split_ifs <;> [exact le_rfl; gcongr]
      · change effMatrixHPED P x.aE1 x.aC x.aN 0 2 ≤ effMatrixHPED P a1' x.aC x.aN 0 2
        rw [hm02, hm02]; split_ifs <;> [exact le_rfl; gcongr]
      · exact le_rfl
    all_goals exact le_rfl
  have hw' : ∀ i, 0 < (effMatrixHPED P a1' x.aC x.aN *ᵥ w) i := fun i ↦ lt_of_lt_of_le (hw i)
    (by rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hMM' i j) (hw0 j))
  obtain ⟨hdet, hinv, hinv_diag⟩ := inv_nonneg_of_exists_pos_mulVec_pos hZ hdiag hw0 hw'
  let h' := (effMatrixHPED P a1' x.aC x.aN)⁻¹ *ᵥ effRhsHPED P a1' x.aC x.aN
  have hsol' : effMatrixHPED P a1' x.aC x.aN *ᵥ h' = effRhsHPED P a1' x.aC x.aN := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hh' : ∀ i, 0 ≤ h' i := hinv.mulVec_nonneg (by
    have := sub_nonneg.mpr ha1'; have := hP.lam1_pos.le; have := hP.lam2_pos.le
    have := hP.lam3_pos.le; have := hP.pc_pos.le; have := sub_nonneg.mpr hP.pc_lt_one.le
    have := sub_nonneg.mpr hx.aC_mem.2; have := sub_nonneg.mpr hx.aN_mem.2
    refine forall_fin4 ?_ (by change 0 ≤ (1 - x.aC) * P.pc * P.lam2; positivity)
      (by change 0 ≤ (1 - x.aN) * (1 - P.pc) * P.lam2; positivity)
      (by change 0 ≤ P.lam3; positivity)
    change 0 ≤ (1 - a1') * (P.lam1 + ((if x.aC = 1 then 0 else x.aC * P.tauC) * P.lam2 * P.pc +
      (if x.aN = 1 then 0 else x.aN * P.tauN) * P.lam2 * (1 - P.pc)) * P.d21)
    split_ifs <;> positivity)
  have htail_nn : 0 ≤ ((if x.aC = 1 then 0 else x.aC * P.tauC) * P.lam2 * P.pc +
      (if x.aN = 1 then 0 else x.aN * P.tauN) * P.lam2 * (1 - P.pc)) * P.d21 := by
    have := hP.lam2_pos.le; have := hP.pc_pos.le; have := sub_nonneg.mpr hP.pc_lt_one.le
    split_ifs <;> positivity
  have hrem_nn : 0 ≤ (1 - x.aE1) * ((if x.aC = 1 then x.qC else 0) +
      (if x.aN = 1 then x.qN else 0)) * P.d21 := by
    have := sub_nonneg.mpr ha1.le; have := hx.q_nonneg.2.2.1; have := hx.q_nonneg.2.2.2
    split_ifs <;> positivity
  have hble : ∀ i, effRhsHPED P a1' x.aC x.aN i ≤
      (effRhsHPED P x.aE1 x.aC x.aN + ![(1 - x.aE1) * ((if x.aC = 1 then x.qC else 0) +
        (if x.aN = 1 then x.qN else 0)) * P.d21, 0, 0, 0]) i :=
    forall_fin4 (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (sub_le_sub_left hle1 1)
      (add_nonneg hP.lam1_pos.le htail_nn)) hrem_nn)
      (by change (1 - x.aC) * P.pc * P.lam2 ≤ (1 - x.aC) * P.pc * P.lam2 + 0; rw [add_zero])
      (by change (1 - x.aN) * (1 - P.pc) * P.lam2 ≤ (1 - x.aN) * (1 - P.pc) * P.lam2 + 0
          rw [add_zero]) (by change P.lam3 ≤ P.lam3 + 0; rw [add_zero])
  have hv_nn : ∀ i, 0 ≤ x.repoVec i :=
    forall_fin4 hx.h_nonneg.1 hx.h_nonneg.2.1 hx.h_nonneg.2.2.1 hx.h_nonneg.2.2.2
  have hcmp := mulVec_le_and_lt_at hMM' hdet hinv hinv_diag hv_nn hsol hsol' hble
  let x' := buildState P a1' 0 0 x.aC x.aN h'
  obtain ⟨hmuC, hmuN, hqC, hqN, _⟩ :=
    buildState_clinic_le hP hx a1' 0 0 ha2.le ⟨le_rfl, zero_le_one⟩ hh' hcmp.1
  have hxF' := buildState_isFeasible hP ⟨ha10, ha1'⟩ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
    hx.aC_mem hx.aN_mem ⟨le_rfl, ha10⟩ (fun _ ↦ rfl) (fun _ ↦ rfl) hh'
    (buildState_hped_sol hsol') (hcap h' hh' hcmp.1 hmuC hmuN hqC hqN)
  have hx'v : x'.repoVec = h' := by ext i; fin_cases i <;> rfl
  refine ⟨x', hxF', rfl, rfl, rfl, rfl, rfl, hx'v ▸ hcmp.1, fun hlt1 ↦ hx'v ▸ hcmp.2 0 ?_⟩
  exact lt_add_of_lt_of_nonneg (mul_lt_mul_of_pos_right (sub_lt_sub_left hlt1 1)
    (add_pos_of_pos_of_nonneg hP.lam1_pos htail_nn)) hrem_nn

/-- Boundary repair and candidate dominance (`lem: Degeneracy`): every relaxed-feasible state
projects to a feasible state with the same efficiency tuple and weakly smaller objective. -/
theorem IsRelaxedFeasible.exists_isFeasible_le {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {x : FluidState} (hx : IsRelaxedFeasible P Gam x) :
    ∃ x' : FluidState, IsFeasible P Gam x' ∧ x'.aE1 = x.aE1 ∧ x'.aE2 = x.aE2 ∧
      x'.aE3 = x.aE3 ∧ x'.aC = x.aC ∧ x'.aN = x.aN ∧ objective P x' ≤ objective P x := by
  have hv_nn : ∀ i, 0 ≤ x.repoVec i :=
    forall_fin4 hx.h_nonneg.1 hx.h_nonneg.2.1 hx.h_nonneg.2.2.1 hx.h_nonneg.2.2.2
  rcases eq_or_lt_of_le hx.aE1_mem.2 with ha1 | ha1
  · let x' := buildState P 1 x.aE2 x.aE3 x.aC x.aN x.repoVec
    have hM := repoMatrixAlpha_mulVec_of_flows hx.flows.2.2.2.2.1 hx.flows.2.2.2.2.2.1
      hx.flows.2.2.2.2.2.2.1 hx.flows.2.2.2.2.2.2.2
    rw [ha1, sub_self, mul_zero] at hM
    have hsol : repoMatrixAlpha P 1 x.aE2 x.aE3 x.aC x.aN *ᵥ x.repoVec =
        ![(P.lam1 + (x'.qC + x'.qN) * P.d21) * (1 - 1),
          (1 - x.aE2) * (1 - x.aC) * P.pc * P.lam2,
          (1 - x.aE2) * (1 - x.aN) * (1 - P.pc) * P.lam2, P.lam3 * (1 - x.aE3)] := by
      rw [hM]; simp
    have hp3 : x.aE3 < 1 → x.aE2 = 0 := fun hlt ↦
      (mul_eq_zero.mp hx.prio.2.2).resolve_left (sub_ne_zero.mpr hlt.ne')
    obtain ⟨_, _, _, _, hmuE1⟩ := buildState_clinic_le hP hx 1 x.aE2 x.aE3 le_rfl
      hx.aE2_mem hv_nn (fun _ ↦ le_rfl)
    have hmuE23 : x'.muE23 = x.muE23 := by
      have h := hx.flows.2.1; rw [flowLPEq_def] at h; dsimp [x', buildState]; linarith
    have hcap : x'.totalCap ≤ Gam := by
      change x'.muE1 + x'.muE23 + x'.muC + x'.muN ≤ Gam
      linarith [hmuE1 zero_le_one ha1.ge, hx.cap_le,
        show x.totalCap = x.muE1 + x.muE23 + x.muC + x.muN from rfl]
    exact ⟨x', buildState_isFeasible hP ⟨zero_le_one, le_rfl⟩ hx.aE2_mem hx.aE3_mem hx.aC_mem
      hx.aN_mem ⟨hx.aE_order.1, hx.aE3_mem.2⟩ (fun h ↦ absurd h (lt_irrefl _)) hp3 hv_nn hsol
      hcap, ha1.symm, rfl, rfl, rfl, rfl, le_rfl⟩
  · have ha3 := (mul_eq_zero.mp hx.prio.1).resolve_left (sub_ne_zero.mpr ha1.ne')
    have ha2 : x.aE2 = 0 := le_antisymm (hx.aE_order.1.trans ha3.le) hx.aE2_mem.1
    obtain ⟨x', hxF', ha1', ha2', ha3', haC', haN', hle, _⟩ :=
      hped_solve_and_compare hP hx ha1 le_rfl ha1.le fun h' hh' hle _ _ _ _ ↦ by
        obtain ⟨_, _, _, _, hmuE1⟩ := buildState_clinic_le hP hx x.aE1 0 0 ha2.le
          ⟨le_rfl, zero_le_one⟩ hh' hle
        have hmu23 : (buildState P x.aE1 0 0 x.aC x.aN h').muE23 = 0 := by dsimp [buildState]; ring
        change _ + _ + _ + _ ≤ Gam
        linarith [hmuE1 hx.aE1_mem.1 le_rfl, hx.cap_le, hx.mu_nonneg.2.1,
          show x.totalCap = x.muE1 + x.muE23 + x.muC + x.muN from rfl]
    have hobj_le : objective P x' ≤ objective P x := by
      rw [objective_def, objective_def]
      have := add_nonneg hP.d10_nonneg (mul_nonneg hP.s1_pos.le hP.sig1_pos.le)
      have := mul_nonneg hP.s2_pos.le hP.sig2_pos.le; have := mul_nonneg hP.s3_pos.le hP.sig3_pos.le
      have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
      simp only [FluidState.repoVec_zero, FluidState.repoVec_one,
        FluidState.repoVec_two, FluidState.repoVec_three] at h0 h1 h2 h3
      nlinarith
    exact ⟨x', hxF', ha1', ha2' ▸ ha2.symm, ha3' ▸ ha3.symm, haC', haN', hobj_le⟩

/-- Embed a `FluidState` into Euclidean space `Fin 17 -> ℝ` for topological compactness. -/
def FluidState.toVec (x : FluidState) : Fin 17 → ℝ :=
  ![x.aE1, x.aE2, x.aE3, x.aC, x.aN, x.muE1, x.muE23, x.muC, x.muN,
    x.qE1, x.qE23, x.qC, x.qN, x.h1, x.h2C, x.h2N, x.h3]

theorem FluidState.toVec_def (x : FluidState) :
    x.toVec = ![x.aE1, x.aE2, x.aE3, x.aC, x.aN, x.muE1, x.muE23, x.muC, x.muN,
      x.qE1, x.qE23, x.qC, x.qN, x.h1, x.h2C, x.h2N, x.h3] := by rfl

private abbrev vecToState (v : Fin 17 → ℝ) : FluidState where
  aE1 := v 0; aE2 := v 1; aE3 := v 2; aC := v 3; aN := v 4
  muE1 := v 5; muE23 := v 6; muC := v 7; muN := v 8
  qE1 := v 9; qE23 := v 10; qC := v 11; qN := v 12
  h1 := v 13; h2C := v 14; h2N := v 15; h3 := v 16

private lemma toVec_vecToState (v : Fin 17 → ℝ) : (vecToState v).toVec = v := by
  ext i; fin_cases i <;> rfl

private noncomputable def upperBound (P : HospitalParams) (Gam : ℝ) : Fin 17 → ℝ :=
  let BH := P.lam + (Gam * P.tauC + Gam * P.tauN) * P.d21
  ![1, 1, 1, 1, 1, Gam, Gam, Gam, Gam,
    Gam * P.tauE1, Gam * P.tauE3, Gam * P.tauC, Gam * P.tauN,
    BH / P.sig1, BH / P.sig2, BH / P.sig2, BH / P.sig3]

private lemma toVec_mem_Icc_of_isRelaxedFeasible {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {x : FluidState} (hx : IsRelaxedFeasible P Gam x) :
    x.toVec ∈ Set.Icc 0 (upperBound P Gam) := by
  have hm := hx.mu_nonneg; have hq := hx.q_nonneg; have hh := hx.h_nonneg
  have hcap := hx.cap_le; have hcap_def : x.totalCap = x.muE1 + x.muE23 + x.muC + x.muN := rfl
  have hmE1 : x.muE1 ≤ Gam := by linarith
  have hmE23 : x.muE23 ≤ Gam := by linarith
  have hmC : x.muC ≤ Gam := by linarith
  have hmN : x.muN ≤ Gam := by linarith
  have hcons := weighted_repo_conservation_of_flows P x hx.flows.1 hx.flows.2.1 hx.flows.2.2.1
    hx.flows.2.2.2.1 hx.flows.2.2.2.2.1 hx.flows.2.2.2.2.2.1 hx.flows.2.2.2.2.2.2.1
    hx.flows.2.2.2.2.2.2.2
  have hBH : (P.sig1 + P.d10) * x.h1 + P.sig2 * (x.h2C + x.h2N) + (P.d34 + P.sig3) * x.h3 ≤
      P.lam + (Gam * P.tauC + Gam * P.tauN) * P.d21 := by
    have := mul_le_mul_of_nonneg_right hmC hP.tauC_pos.le
    have := mul_le_mul_of_nonneg_right hmN (tauN_pos hP).le
    nlinarith [hx.q_le.2.2.1, hx.q_le.2.2.2, hP.d21_nonneg]
  have hs : P.sig1 * x.h1 ≤ P.lam + (Gam * P.tauC + Gam * P.tauN) * P.d21 ∧
      P.sig2 * x.h2C ≤ P.lam + (Gam * P.tauC + Gam * P.tauN) * P.d21 ∧
      P.sig2 * x.h2N ≤ P.lam + (Gam * P.tauC + Gam * P.tauN) * P.d21 ∧
      P.sig3 * x.h3 ≤ P.lam + (Gam * P.tauC + Gam * P.tauN) * P.d21 := by
    have := mul_nonneg hP.d10_nonneg hh.1; have := mul_nonneg hP.sig1_pos.le hh.1
    have := mul_nonneg hP.sig2_pos.le hh.2.1; have := mul_nonneg hP.sig2_pos.le hh.2.2.1
    have := mul_nonneg hP.sig3_pos.le hh.2.2.2; have := mul_nonneg hP.d34_nonneg hh.2.2.2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> simp [FluidState.toVec, hx.aE1_mem.1, hx.aE2_mem.1, hx.aE3_mem.1,
      hx.aC_mem.1, hx.aN_mem.1, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hq.1, hq.2.1, hq.2.2.1,
      hq.2.2.2, hh.1, hh.2.1, hh.2.2.1, hh.2.2.2]
  · fin_cases i <;> simp only [FluidState.toVec, upperBound] <;>
      first | exact hx.aE1_mem.2 | exact hx.aE2_mem.2 | exact hx.aE3_mem.2 | exact hx.aC_mem.2 |
        exact hx.aN_mem.2 | exact hmE1 | exact hmE23 | exact hmC | exact hmN |
        exact hx.q_le.1.trans (mul_le_mul_of_nonneg_right hmE1 hP.tauE1_pos.le) |
        exact hx.q_le.2.1.trans (mul_le_mul_of_nonneg_right hmE23 hP.tauE3_pos.le) |
        exact hx.q_le.2.2.1.trans (mul_le_mul_of_nonneg_right hmC hP.tauC_pos.le) |
        exact hx.q_le.2.2.2.trans (mul_le_mul_of_nonneg_right hmN (tauN_pos hP).le) |
        exact (le_div_iff₀' hP.sig1_pos).mpr hs.1 | exact (le_div_iff₀' hP.sig2_pos).mpr hs.2.1 |
        exact (le_div_iff₀' hP.sig2_pos).mpr hs.2.2.1 |
        exact (le_div_iff₀' hP.sig3_pos).mpr hs.2.2.2

private lemma isClosed_isRelaxedFeasible (P : HospitalParams) (Gam : ℝ) :
    IsClosed {v : Fin 17 → ℝ | IsRelaxedFeasible P Gam (vecToState v)} := by
  refine IsSeqClosed.isClosed fun u x hu hlim ↦ ?_
  have hc {f : (Fin 17 → ℝ) → ℝ} (hf : Continuous f) :
      Filter.Tendsto (fun n ↦ f (u n)) Filter.atTop (𝓝 (f x)) := (hf.tendsto x).comp hlim
  have c0 {i : Fin 17} (h : ∀ n, 0 ≤ u n i) : 0 ≤ x i :=
    ge_of_tendsto (hc (continuous_apply i)) (Filter.Eventually.of_forall h)
  have cm (i : Fin 17) (h : ∀ n, 0 ≤ u n i ∧ u n i ≤ 1) : 0 ≤ x i ∧ x i ≤ 1 :=
    ⟨c0 fun n ↦ (h n).1, le_of_tendsto (hc (continuous_apply i))
      (Filter.Eventually.of_forall fun n ↦ (h n).2)⟩
  have ceq (f : FluidState → ℝ) (hf : Continuous fun v ↦ f (vecToState v))
      (h : ∀ n, f (vecToState (u n)) = 0) : f (vecToState x) = 0 :=
    (isClosed_eq hf continuous_const).mem_of_tendsto hlim (Filter.Eventually.of_forall h)
  have cf {p : FluidState → Prop} {g : FluidState → ℝ} (hiff : ∀ s, p s ↔ g s = 0)
      (hg : Continuous fun v ↦ g (vecToState v)) (h : ∀ n, p (vecToState (u n))) :
      p (vecToState x) := (hiff _).mpr (ceq g hg fun n ↦ (hiff _).mp (h n))
  have cle (f g : FluidState → ℝ) (hf : Continuous fun v ↦ f (vecToState v))
      (hg : Continuous fun v ↦ g (vecToState v))
      (h : ∀ n, f (vecToState (u n)) ≤ g (vecToState (u n))) :
      f (vecToState x) ≤ g (vecToState x) :=
    (isClosed_le hf hg).mem_of_tendsto hlim (Filter.Eventually.of_forall h)
  exact
    { aE1_mem := cm 0 fun n ↦ (hu n).aE1_mem, aE2_mem := cm 1 fun n ↦ (hu n).aE2_mem,
      aE3_mem := cm 2 fun n ↦ (hu n).aE3_mem, aC_mem := cm 3 fun n ↦ (hu n).aC_mem,
      aN_mem := cm 4 fun n ↦ (hu n).aN_mem,
      aE_order := ⟨cle (·.aE2) (·.aE3) (by fun_prop) (by fun_prop) fun n ↦ (hu n).aE_order.1,
        cle (·.aE3) (·.aE1) (by fun_prop) (by fun_prop) fun n ↦ (hu n).aE_order.2⟩,
      prio := ⟨ceq (fun s ↦ (1 - s.aE1) * s.aE3) (by fun_prop) fun n ↦ (hu n).prio.1,
        ceq (fun s ↦ (1 - s.aE1) * s.muE23) (by fun_prop) fun n ↦ (hu n).prio.2.1,
        ceq (fun s ↦ (1 - s.aE3) * s.aE2) (by fun_prop) fun n ↦ (hu n).prio.2.2⟩,
      mu_nonneg := ⟨c0 fun n ↦ (hu n).mu_nonneg.1, c0 fun n ↦ (hu n).mu_nonneg.2.1,
        c0 fun n ↦ (hu n).mu_nonneg.2.2.1, c0 fun n ↦ (hu n).mu_nonneg.2.2.2⟩,
      q_nonneg := ⟨c0 fun n ↦ (hu n).q_nonneg.1, c0 fun n ↦ (hu n).q_nonneg.2.1,
        c0 fun n ↦ (hu n).q_nonneg.2.2.1, c0 fun n ↦ (hu n).q_nonneg.2.2.2⟩,
      h_nonneg := ⟨c0 fun n ↦ (hu n).h_nonneg.1, c0 fun n ↦ (hu n).h_nonneg.2.1,
        c0 fun n ↦ (hu n).h_nonneg.2.2.1, c0 fun n ↦ (hu n).h_nonneg.2.2.2⟩,
      flows := ⟨cf (flowHPEq_def P) (by fun_prop) fun n ↦ (hu n).flows.1,
        cf (flowLPEq_def P) (by fun_prop) fun n ↦ (hu n).flows.2.1,
        cf (flowCEq_def P) (by fun_prop) fun n ↦ (hu n).flows.2.2.1,
        cf (flowNEq_def P) (by fun_prop) fun n ↦ (hu n).flows.2.2.2.1,
        cf (flowH1Eq_def P) (by fun_prop) fun n ↦ (hu n).flows.2.2.2.2.1,
        cf (flowH2CEq_def P) (by fun_prop) fun n ↦ (hu n).flows.2.2.2.2.2.1,
        cf (flowH2NEq_def P) (by fun_prop) fun n ↦ (hu n).flows.2.2.2.2.2.2.1,
        cf (flowH3Eq_def P) (by fun_prop) fun n ↦ (hu n).flows.2.2.2.2.2.2.2⟩,
      q_le := ⟨cle (·.qE1) (fun s ↦ s.muE1 * P.tauE1) (by fun_prop) (by fun_prop)
          fun n ↦ (hu n).q_le.1,
        cle (·.qE23) (fun s ↦ s.muE23 * P.tauE3) (by fun_prop) (by fun_prop)
          fun n ↦ (hu n).q_le.2.1,
        cle (·.qC) (fun s ↦ s.muC * P.tauC) (by fun_prop) (by fun_prop) fun n ↦ (hu n).q_le.2.2.1,
        cle (·.qN) (fun s ↦ s.muN * P.tauN) (by fun_prop) (by fun_prop)
          fun n ↦ (hu n).q_le.2.2.2⟩,
      inds := ⟨ceq (fun s ↦ (1 - s.aE1) * (s.qE1 - s.muE1 * P.tauE1)) (by fun_prop)
          fun n ↦ (hu n).inds.1,
        ceq (fun s ↦ s.qE1 * s.muE23) (by fun_prop) fun n ↦ (hu n).inds.2.1,
        ceq (fun s ↦ s.aE2 * (1 - s.aE2) * (s.qE23 - s.muE23 * P.tauE2)) (by fun_prop)
          fun n ↦ (hu n).inds.2.2.1,
        ceq (fun s ↦ s.aE3 * (1 - s.aE3) * (s.qE23 - s.muE23 * P.tauE3)) (by fun_prop)
          fun n ↦ (hu n).inds.2.2.2.1,
        ceq (fun s ↦ (1 - s.aC) * (s.qC - s.muC * P.tauC)) (by fun_prop)
          fun n ↦ (hu n).inds.2.2.2.2.1,
        ceq (fun s ↦ (1 - s.aN) * (s.qN - s.muN * P.tauN)) (by fun_prop)
          fun n ↦ (hu n).inds.2.2.2.2.2⟩,
      cap_le := cle FluidState.totalCap (fun _ ↦ Gam)
        (by simp only [FluidState.totalCap_def]; fun_prop) (by fun_prop) fun n ↦ (hu n).cap_le }

/-- Boundary dominance (`lem: Degeneracy`): if a sequence of feasible states in combination `c`
converges to a boundary state `x` outside `InComb c`, another combination `c' ≠ c` admits a
feasible state `x'` with at most the same objective. -/
theorem combination_dominates_of_boundary {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {c : Combination} {u : ℕ → FluidState} {x : FluidState}
    (hu : ∀ n, Combination.IsFeasibleIn P Gam c (u n))
    (hlim : Filter.Tendsto (fun n ↦ (u n).toVec) Filter.atTop (𝓝 x.toVec))
    (hbnd : ¬ Combination.InComb c x)
    (hmin : ∀ y, Combination.IsFeasibleIn P Gam c y → objective P x ≤ objective P y) :
    ∃ c' ≠ c, ∃ x', Combination.IsFeasibleIn P Gam c' x' ∧
      ∀ y, Combination.IsFeasibleIn P Gam c y → objective P x' ≤ objective P y := by
  have hrel : IsRelaxedFeasible P Gam x :=
    (isClosed_isRelaxedFeasible P Gam).mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun n ↦ (hu n).1.isRelaxedFeasible hP)
  obtain ⟨c', hc', _⟩ := hrel.exhaustive
  have hne : c' ≠ c := fun heq ↦ hbnd (heq ▸ hc')
  obtain ⟨x', hxF, ha1, ha2, ha3, haC, haN, hobj⟩ := hrel.exists_isFeasible_le hP
  have hc'x' : Combination.InComb c' x' := by
    rw [Combination.inComb_def, ha1, ha2, ha3, haC, haN]; exact hc'
  exact ⟨c', hne, x', ⟨hxF, hc'x'⟩, fun y hy ↦ hobj.trans (hmin y hy)⟩

/-- Existence of an optimal solution for every nonnegative capacity (`lem: existencelemma`). -/
theorem exists_isOptimal {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hGam : 0 ≤ Gam) : ∃ x : FluidState, IsOptimal P Gam x := by
  let S : Set (Fin 17 → ℝ) := {v | IsRelaxedFeasible P Gam (vecToState v)}
  have hsub : S ⊆ Set.Icc 0 (upperBound P Gam) := fun v hv ↦ by
    simpa [toVec_vecToState] using toVec_mem_Icc_of_isRelaxedFeasible hP hv
  have hcomp : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (isClosed_isRelaxedFeasible P Gam) hsub
  obtain ⟨x0, hx0⟩ := exists_feasible_c16 hP hGam
  let obj : (Fin 17 → ℝ) → ℝ := fun v ↦ objective P (vecToState v)
  have hcont : Continuous obj := by simp only [obj, objective_def]; fun_prop
  obtain ⟨v0, hv0, hmin⟩ := hcomp.exists_isMinOn ⟨x0.toVec, hx0.1.isRelaxedFeasible hP⟩
    hcont.continuousOn
  obtain ⟨x', hxF, _, _, _, _, _, hobj⟩ := hv0.exists_isFeasible_le hP
  exact ⟨x', hxF, fun y hy ↦ hobj.trans (hmin (show y.toVec ∈ S from hy.isRelaxedFeasible hP))⟩

/-- Main decomposition and existence theorem (`thm: existence`). -/
theorem thm_existence {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} (hGam : 0 ≤ Gam) :
    (∀ x : FluidState, IsFeasible P Gam x →
      ∃! c : Combination, Combination.IsFeasibleIn P Gam c x) ∧
    (∃ x : FluidState, IsOptimal P Gam x) ∧
    (Gam < P.lam → ∀ x : FluidState, IsOptimal P Gam x →
      ∃ c : Combination, c ∉ ({.c1, .c2, .c3, .c4, .c5} : Finset Combination) ∧
        Combination.IsFeasibleIn P Gam c x) := by
  refine ⟨fun _ hx ↦ Combination.existsUnique_isFeasibleIn hx, exists_isOptimal hP hGam,
    fun hlt _ hx ↦ ?_⟩
  obtain ⟨c, hc⟩ := Combination.exhaustive hx.1
  refine ⟨c, fun hmem ↦ ?_, hc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact not_isFeasibleIn_one_to_five_of_lt_lam hP hlt hmem _ hc

/-! ### 5. Full Capacity Utilization (`lem: fullcapacity`) -/

private lemma objective_lt_of_repoVec_le_lt {P : HospitalParams} (hP : P.WellPosed)
    {x x' : FluidState} (hle : ∀ i, x'.repoVec i ≤ x.repoVec i)
    (hk : ∃ k : Fin 4, x'.repoVec k < x.repoVec k) : objective P x' < objective P x := by
  rcases hk with ⟨k, hk⟩
  rw [objective_eq_dotProduct, objective_eq_dotProduct, dotProduct, dotProduct]
  have hcw : ∀ i, 0 < costWeights P i := forall_fin4
    (add_pos_of_nonneg_of_pos hP.d10_nonneg (mul_pos hP.s1_pos hP.sig1_pos))
    (mul_pos hP.s2_pos hP.sig2_pos) (mul_pos hP.s2_pos hP.sig2_pos)
    (mul_pos hP.s3_pos hP.sig3_pos)
  exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hcw i).le)
    ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left hk (hcw k)⟩

private lemma lt_lam_ed1_contradiction {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : IsOptimal P Gam x) (ha1 : x.aE1 = 1)
    {a2' a3' : ℝ} (ha2le : x.aE2 ≤ a2') (ha2' : 0 ≤ a2' ∧ a2' ≤ 1) (ha3' : 0 ≤ a3' ∧ a3' ≤ 1)
    (hord' : a2' ≤ a3') (hp3' : a3' < 1 → a2' = 0)
    (hMM' : ∀ i j, repoMatrixAlpha P 1 x.aE2 x.aE3 x.aC x.aN i j ≤
      repoMatrixAlpha P 1 a2' a3' x.aC x.aN i j)
    (hble : ∀ i, effRhsED1 P a2' a3' x.aC x.aN i ≤ effRhsED1 P x.aE2 x.aE3 x.aC x.aN i)
    (hk : ∃ k : Fin 4, effRhsED1 P a2' a3' x.aC x.aN k < effRhsED1 P x.aE2 x.aE3 x.aC x.aN k)
    (hmu23 : ∀ h' : Fin 4 → ℝ, (∀ i, 0 ≤ h' i) → (∀ i, h' i ≤ x.repoVec i) →
      (buildState P 1 a2' a3' x.aC x.aN h').muE23 ≤ x.muE23 + (Gam - x.totalCap)) : False := by
  have hxF := hx.1
  have hv_nn : ∀ i, 0 ≤ x.repoVec i :=
    forall_fin4 hxF.h_nonneg.1 hxF.h_nonneg.2.1 hxF.h_nonneg.2.2.1 hxF.h_nonneg.2.2.2
  have hsol : repoMatrixAlpha P 1 x.aE2 x.aE3 x.aC x.aN *ᵥ x.repoVec =
      effRhsED1 P x.aE2 x.aE3 x.aC x.aN := by
    have hM := repoMatrixAlpha_mulVec_of_flows hxF.flowH1 hxF.flowH2C hxF.flowH2N hxF.flowH3
    rw [ha1, sub_self, mul_zero] at hM; exact hM
  obtain ⟨hdet, hinv, hdiag⟩ :=
    repoMatrixAlpha_inv_nonneg hP zero_le_one ha2' ha3'.1 hxF.aC_mem hxF.aN_mem
  let h' := (repoMatrixAlpha P 1 a2' a3' x.aC x.aN)⁻¹ *ᵥ effRhsED1 P a2' a3' x.aC x.aN
  have hsol' : repoMatrixAlpha P 1 a2' a3' x.aC x.aN *ᵥ h' = effRhsED1 P a2' a3' x.aC x.aN := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hh' : ∀ i, 0 ≤ h' i := hinv.mulVec_nonneg (by
    have := sub_nonneg.mpr ha2'.2; have := sub_nonneg.mpr ha3'.2
    have := sub_nonneg.mpr hxF.aC_mem.2; have := sub_nonneg.mpr hxF.aN_mem.2
    have := hP.pc_pos.le; have := sub_nonneg.mpr hP.pc_lt_one.le
    have := hP.lam2_pos.le; have := hP.lam3_pos.le
    exact forall_fin4 le_rfl (by change 0 ≤ (1 - a2') * (1 - x.aC) * P.pc * P.lam2; positivity)
      (by change 0 ≤ (1 - a2') * (1 - x.aN) * (1 - P.pc) * P.lam2; positivity)
      (by change 0 ≤ P.lam3 * (1 - a3'); positivity))
  have hcmp := mulVec_le_and_lt_at hMM' hdet hinv hdiag hv_nn hsol hsol' hble
  let x' := buildState P 1 a2' a3' x.aC x.aN h'
  obtain ⟨hmuC, hmuN, _, _, hmuE1⟩ := buildState_clinic_le hP (hxF.isRelaxedFeasible hP)
    1 a2' a3' ha2le ha2' hh' hcmp.1
  have hcap : x'.totalCap ≤ Gam := by
    have h1 := hmuE1 zero_le_one (ha1 ▸ le_rfl); have h23 := hmu23 h' hh' hcmp.1
    change x'.muE1 + x'.muE23 + x'.muC + x'.muN ≤ Gam
    linarith [show x.totalCap = x.muE1 + x.muE23 + x.muC + x.muN from rfl]
  have hsol_b : repoMatrixAlpha P 1 a2' a3' x.aC x.aN *ᵥ h' =
      ![(P.lam1 + (x'.qC + x'.qN) * P.d21) * (1 - 1),
        (1 - a2') * (1 - x.aC) * P.pc * P.lam2, (1 - a2') * (1 - x.aN) * (1 - P.pc) * P.lam2,
        P.lam3 * (1 - a3')] := by
    rw [hsol']; exact funext (forall_fin4 (by change (0 : ℝ) = _ * (1 - 1); ring) rfl rfl rfl)
  have hxF' := buildState_isFeasible hP ⟨zero_le_one, le_rfl⟩ ha2' ha3' hxF.aC_mem hxF.aN_mem
    ⟨hord', ha3'.2⟩ (fun hlt ↦ absurd hlt (lt_irrefl _)) hp3' hh' hsol_b hcap
  have hx'v : x'.repoVec = h' := by ext i; fin_cases i <;> rfl
  rcases hk with ⟨k, hk⟩
  exact absurd (hx.2 x' hxF')
    (not_le_of_gt (objective_lt_of_repoVec_le_lt hP (hx'v ▸ hcmp.1) ⟨k, hx'v ▸ hcmp.2 k hk⟩))

private lemma lt_lam_case_aE1 {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : IsOptimal P Gam x) (hlt : x.totalCap < Gam) (ha1 : x.aE1 < 1) :
    False := by
  have hxF := hx.1; let D := P.lam1 + P.b1 * x.h1 + (x.qC + x.qN) * P.d21
  have hD : 0 < D := by
    have := hP.lam1_pos; have := hP.b1_nonneg; have := hxF.h_nonneg.1
    have := hxF.q_nonneg.2.2.1; have := hxF.q_nonneg.2.2.2; have := hP.d21_nonneg
    dsimp [D]; positivity
  let eps := min ((1 - x.aE1) / 2) ((Gam - x.totalCap) / D)
  have heps : 0 < eps := lt_min (by linarith) (div_pos (by linarith) hD)
  let a1' := x.aE1 + eps
  have ha1' : a1' ≤ 1 := by linarith [min_le_left ((1 - x.aE1) / 2) ((Gam - x.totalCap) / D)]
  obtain ⟨x', hxF', _, _, _, _, _, hle, hk0⟩ :=
    hped_solve_and_compare hP (hxF.isRelaxedFeasible hP) ha1 (by linarith) ha1'
      fun h' _ hcmp _ _ hqC hqN ↦ by
        let y := buildState P a1' 0 0 x.aC x.aN h'
        have h := hxF.flowHP; rw [flowHPEq_def] at h
        have h0 := hcmp 0; simp only [FluidState.repoVec_zero] at h0
        have h_in : P.lam1 + P.b1 * h' 0 + (y.qC + y.qN) * P.d21 ≤ D := by
          dsimp [D]; nlinarith [hP.b1_nonneg, hP.d21_nonneg]
        have hmul := mul_le_mul_of_nonneg_right h_in (by linarith [hxF.aE1_mem.1] : 0 ≤ a1')
        have hmuE1 : y.muE1 ≤ x.muE1 + eps * D := by
          have hy_def : y.muE1 = (P.lam1 + P.b1 * h' 0 + (y.qC + y.qN) * P.d21) * a1' := rfl
          have hDx : D * x.aE1 = x.muE1 := by dsimp [D]; linarith
          dsimp only [a1'] at hmul hy_def; linarith
        have hD_le : eps * D ≤ Gam - x.totalCap := eps_mul_le_gap hD
        have h23 : y.muE23 = 0 := by dsimp [y, buildState]; ring
        change y.muE1 + y.muE23 + y.muC + y.muN ≤ Gam
        linarith [hxF.mu_nonneg.2.1, show x.totalCap = x.muE1 + x.muE23 + x.muC + x.muN from rfl]
  exact absurd (hx.2 x' hxF')
    (not_le_of_gt (objective_lt_of_repoVec_le_lt hP hle ⟨0, hk0 (by linarith)⟩))

private lemma clinic_coef_le {p q l b h1 h2 a : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hl : 0 ≤ l) (hb : 0 ≤ b) (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2)
    (ha : 0 ≤ a) : (p * l * q + p * b * h1) * (1 - a) ≤ l + b * (h1 + h2) := by
  have ha' : p * l * q ≤ l :=
    (mul_le_of_le_one_right (by positivity) hq1).trans (mul_le_of_le_one_left hl hp1)
  have hb' : p * b * h1 ≤ b * (h1 + h2) := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hb hh1) hp1).trans (by linarith [mul_nonneg hb hh2])
  exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans (add_le_add ha' hb')

/-- When `Gam < P.lam`, every optimal solution uses full capacity `totalCap = Gam`
(`lem: fullcapacity`). -/
theorem IsOptimal.totalCap_eq_of_lt_lam {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hGam : Gam < P.lam) {x : FluidState} (hx : IsOptimal P Gam x) : x.totalCap = Gam := by
  by_contra hne
  have hxF := hx.1; have hlt : x.totalCap < Gam := lt_of_le_of_ne hxF.cap_le hne
  rcases eq_or_lt_of_le hxF.aE1_mem.2 with ha1 | ha1
  · rcases eq_or_lt_of_le hxF.aE3_mem.2 with ha3 | ha3
    · have ha2 : x.aE2 < 1 := lt_of_le_of_ne hxF.aE2_mem.2 fun h2 ↦ by
        obtain ⟨c, hc⟩ := Combination.exhaustive hxF
        refine not_isFeasibleIn_one_to_five_of_lt_lam hP hGam ?_ x hc
        have hc2 := hc.2; rw [Combination.inComb_def] at hc2
        cases c <;> simp at hc2 ⊢ <;> linarith
      have hCN : x.aC < 1 ∨ x.aN < 1 := by
        by_contra h
        exact not_isFeasibleIn_one_to_five_of_lt_lam hP hGam (.inr (.inr (.inr (.inr rfl)))) x
          ⟨hxF, ⟨ha1, ⟨hxF.aE2_mem.1, ha2⟩, ha3⟩,
            le_antisymm hxF.aC_mem.2 (le_of_not_gt (not_or.mp h).1),
            le_antisymm hxF.aN_mem.2 (le_of_not_gt (not_or.mp h).2)⟩
      let D := 3 * P.lam2 + 3 * P.b2 * (x.h2C + x.h2N) + 1
      have hD : 0 < D := by
        have := hP.lam2_pos; have := hP.b2_nonneg; have := hxF.h_nonneg.2.1
        have := hxF.h_nonneg.2.2.1; positivity
      let eps := min ((1 - x.aE2) / 2) ((Gam - x.totalCap) / D)
      have heps : 0 < eps := lt_min (by linarith) (div_pos (by linarith) hD)
      let a2' := x.aE2 + eps
      have ha2' : 0 ≤ a2' ∧ a2' ≤ 1 := ⟨by linarith [hxF.aE2_mem.1],
        by linarith [min_le_left ((1 - x.aE2) / 2) ((Gam - x.totalCap) / D)]⟩
      refine lt_lam_ed1_contradiction hP hx ha1 (by linarith) ha2' ⟨zero_le_one, le_rfl⟩ ha2'.2
        (fun h ↦ absurd h (lt_irrefl _)) ?_ ?_ ?_ fun h' _ hle ↦ ?_
      · simp_rw [repoMatrixAlpha_def]; intro i j
        fin_cases i <;> fin_cases j <;> first
          | exact le_rfl
          | (rw [ha3]; exact le_rfl)
          | (change _ + (1 - (1 - x.aE2) * (1 - x.aC)) * P.b2 ≤
                _ + (1 - (1 - a2') * (1 - x.aC)) * P.b2
             have := sub_nonneg.mpr hxF.aC_mem.2; have := hP.b2_nonneg; gcongr; linarith)
          | (change _ + (1 - (1 - x.aE2) * (1 - x.aN)) * P.b2 ≤
                _ + (1 - (1 - a2') * (1 - x.aN)) * P.b2
             have := sub_nonneg.mpr hxF.aN_mem.2; have := hP.b2_nonneg; gcongr; linarith)
      · refine forall_fin4 le_rfl ?_ ?_
          (by change P.lam3 * (1 - 1) ≤ P.lam3 * (1 - x.aE3); rw [ha3])
        · change (1 - a2') * (1 - x.aC) * P.pc * P.lam2 ≤
            (1 - x.aE2) * (1 - x.aC) * P.pc * P.lam2
          have := sub_nonneg.mpr hxF.aC_mem.2; have := hP.pc_pos.le; have := hP.lam2_pos.le
          gcongr; linarith
        · change (1 - a2') * (1 - x.aN) * (1 - P.pc) * P.lam2 ≤
            (1 - x.aE2) * (1 - x.aN) * (1 - P.pc) * P.lam2
          have := sub_nonneg.mpr hxF.aN_mem.2; have := sub_nonneg.mpr hP.pc_lt_one.le
          have := hP.lam2_pos.le; gcongr; linarith
      · rcases hCN with hC | hN
        · refine ⟨1, ?_⟩
          change (1 - a2') * (1 - x.aC) * P.pc * P.lam2 <
            (1 - x.aE2) * (1 - x.aC) * P.pc * P.lam2
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
            (by linarith) (sub_pos.mpr hC)) hP.pc_pos) hP.lam2_pos
        · refine ⟨2, ?_⟩
          change (1 - a2') * (1 - x.aN) * (1 - P.pc) * P.lam2 <
            (1 - x.aE2) * (1 - x.aN) * (1 - P.pc) * P.lam2
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
            (by linarith) (sub_pos.mpr hN)) (sub_pos.mpr hP.pc_lt_one)) hP.lam2_pos
      · have hLP := hxF.flowLP; rw [flowLPEq_def, ha3] at hLP
        have h1p := sub_nonneg.mpr hP.p_le_one; have h1C := sub_nonneg.mpr hxF.aC_mem.2
        have h1N := sub_nonneg.mpr hxF.aN_mem.2; have hp := hP.p_nonneg
        have hpc := hP.pc_pos.le; have h1pc := sub_nonneg.mpr hP.pc_lt_one.le
        have hb2 := hP.b2_nonneg; have hb3 := hP.b3_nonneg; have ha2'_0 := ha2'.1
        have hx2C := hxF.h_nonneg.2.1; have hx2N := hxF.h_nonneg.2.2.1; have hl2 := hP.lam2_pos.le
        have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
        simp only [FluidState.repoVec_one, FluidState.repoVec_two,
          FluidState.repoVec_three] at h1 h2 h3
        let K := (1 - P.p) * (P.lam2 + P.b2 * x.h2C + P.b2 * x.h2N) +
          (P.p * P.lam2 * P.pc + P.p * P.b2 * x.h2C) * (1 - x.aC) +
          (P.p * P.lam2 * (1 - P.pc) + P.p * P.b2 * x.h2N) * (1 - x.aN)
        have h_x' : (buildState P 1 a2' 1 x.aC x.aN h').muE23 ≤
            K * a2' + (P.lam3 + P.b3 * x.h3) * 1 := by
          have hb : (1 - P.p) * (P.lam2 + P.b2 * h' 1 + P.b2 * h' 2) * a2' +
              (P.lam3 + P.b3 * h' 3) * 1 +
              (P.p * P.lam2 * P.pc + P.p * P.b2 * h' 1) * (1 - x.aC) * a2' +
              (P.p * P.lam2 * (1 - P.pc) + P.p * P.b2 * h' 2) * (1 - x.aN) * a2' ≤
              (1 - P.p) * (P.lam2 + P.b2 * x.h2C + P.b2 * x.h2N) * a2' +
              (P.lam3 + P.b3 * x.h3) * 1 +
              (P.p * P.lam2 * P.pc + P.p * P.b2 * x.h2C) * (1 - x.aC) * a2' +
              (P.p * P.lam2 * (1 - P.pc) + P.p * P.b2 * x.h2N) * (1 - x.aN) * a2' := by gcongr
          dsimp [buildState, K]; linarith
        have ht1 : (1 - P.p) * (P.lam2 + P.b2 * x.h2C + P.b2 * x.h2N) ≤
            P.lam2 + P.b2 * (x.h2C + x.h2N) :=
          (mul_le_of_le_one_left (by positivity) (by linarith)).trans (by linarith)
        have ht2 := clinic_coef_le hp hP.p_le_one hpc hP.pc_lt_one.le hl2 hb2 hx2C hx2N hxF.aC_mem.1
        have ht3 := clinic_coef_le hp hP.p_le_one h1pc (by linarith) hl2 hb2 hx2N hx2C
          hxF.aN_mem.1
        have h_coef : K ≤ D := by dsimp [K, D]; linarith
        have hmul := mul_le_mul_of_nonneg_left h_coef heps.le
        have hD_le : eps * D ≤ Gam - x.totalCap := eps_mul_le_gap hD
        have hx_eq : x.muE23 = K * x.aE2 + (P.lam3 + P.b3 * x.h3) * 1 := by dsimp [K]; linarith
        have ha2'_mul : K * a2' = K * x.aE2 + K * eps := by dsimp only [a2']; ring
        linarith
    · have ha2 := hxF.lped_prio_aE ha3
      let D := P.lam3 + P.b3 * x.h3
      have hD : 0 < D := by linarith [hP.lam3_pos, mul_nonneg hP.b3_nonneg hxF.h_nonneg.2.2.2]
      let eps := min ((1 - x.aE3) / 2) ((Gam - x.totalCap) / D)
      have heps : 0 < eps := lt_min (by linarith) (div_pos (by linarith) hD)
      let a3' := x.aE3 + eps
      have ha3' : 0 ≤ a3' ∧ a3' ≤ 1 := ⟨by linarith [hxF.aE3_mem.1],
        by linarith [min_le_left ((1 - x.aE3) / 2) ((Gam - x.totalCap) / D)]⟩
      refine lt_lam_ed1_contradiction hP hx ha1 ha2.le ⟨le_rfl, zero_le_one⟩ ha3' ha3'.1
        (fun _ ↦ rfl) ?_ ?_ ⟨3, mul_lt_mul_of_pos_left (by linarith) hP.lam3_pos⟩
        fun h' _ hle ↦ ?_
      · simp_rw [repoMatrixAlpha_def]; intro i j
        fin_cases i <;> fin_cases j <;> first
          | exact le_rfl
          | (rw [ha2]; exact le_rfl)
          | (change _ + x.aE3 * P.b3 ≤ _ + a3' * P.b3; gcongr <;> linarith [hP.b3_nonneg])
      · exact forall_fin4 le_rfl
          (by change (1 - 0) * (1 - x.aC) * P.pc * P.lam2 ≤
                (1 - x.aE2) * (1 - x.aC) * P.pc * P.lam2; rw [ha2])
          (by change (1 - 0) * (1 - x.aN) * (1 - P.pc) * P.lam2 ≤
                (1 - x.aE2) * (1 - x.aN) * (1 - P.pc) * P.lam2; rw [ha2])
          (mul_le_mul_of_nonneg_left (by linarith) hP.lam3_pos.le)
      · have hLP := hxF.flowLP; rw [flowLPEq_def, ha2] at hLP
        have h3 := hle 3; rw [FluidState.repoVec_three] at h3
        have h3' : (P.lam3 + P.b3 * h' 3) * a3' ≤ (P.lam3 + P.b3 * x.h3) * a3' :=
          mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left h3 hP.b3_nonneg])
            ha3'.1
        have hD_le : eps * D ≤ Gam - x.totalCap := eps_mul_le_gap hD
        dsimp [buildState, D] at h3' ⊢; nlinarith
  · exact lt_lam_case_aE1 hP hx hlt ha1

/-! ### 6. Source Discrepancy Witnesses and Repairs -/

/-- `(eq: IndicatorLP3)` holds automatically for all `IsFeasible` states, whereas
`(eq: IndicatorLP2)` fails in Combinations 9–12 whenever `mu_{2,3}^E > 0`. -/
theorem indicatorLP3_holds_of_isFeasible {P : HospitalParams} {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) : (1 - x.aE3) * (x.qE23 - x.muE23 * P.tauE3) = 0 := by
  rcases eq_or_lt_of_le hx.aE3_mem.2 with ha3 | ha3lt
  · rw [ha3]; ring
  · rcases eq_or_lt_of_le hx.aE1_mem.2 with ha1 | ha1lt
    · rw [hx.qE23_s3_cong ha1 ha3lt]; ring
    · rw [hx.hped_prio_mu ha1lt, hx.qE23_hped_cong ha1lt]; ring

/-- Counterexample to literal `(eq: IndicatorLP2)` at a genuine feasible Combination 9 state,
while `IsFeasible.indLP2_repaired` holds. -/
theorem counterexample_indicatorLP2 :
    ∃ P : HospitalParams, ∃ Gam : ℝ, ∃ x : FluidState,
      P.WellPosed ∧ Combination.IsFeasibleIn P Gam .c9 x ∧ 0 < x.muE23 ∧
        (1 - x.aE2) * (x.qE23 - x.muE23 * P.tauE2) ≠ 0 ∧
        x.aE2 * (1 - x.aE2) * (x.qE23 - x.muE23 * P.tauE2) = 0 := by
  have hP := ex1Params_wellPosed
  obtain ⟨hdet, hinv, _⟩ := repoMatrixAlpha_inv_nonneg hP zero_le_one ⟨le_rfl, zero_le_one⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
  let h := (repoMatrixAlpha ex1Params 1 0 (1 / 2) 1 1)⁻¹ *ᵥ effRhsED1 ex1Params 0 (1 / 2) 1 1
  have hh : ∀ i, 0 ≤ h i := hinv.mulVec_nonneg (forall_fin4 le_rfl
    (by change 0 ≤ (1 - 0 : ℝ) * (1 - 1) * ex1Params.pc * ex1Params.lam2
        simp only [sub_self, mul_zero, zero_mul, le_refl])
    (by change 0 ≤ (1 - 0 : ℝ) * (1 - 1) * (1 - ex1Params.pc) * ex1Params.lam2
        simp only [sub_self, mul_zero, zero_mul, le_refl])
    (mul_nonneg hP.lam3_pos.le (by norm_num)))
  have hsol : repoMatrixAlpha ex1Params 1 0 (1 / 2) 1 1 *ᵥ h =
      ![(ex1Params.lam1 + ((buildState ex1Params 1 0 (1 / 2) 1 1 h).qC +
          (buildState ex1Params 1 0 (1 / 2) 1 1 h).qN) * ex1Params.d21) * (1 - 1),
        (1 - 0) * (1 - 1) * ex1Params.pc * ex1Params.lam2,
        (1 - 0) * (1 - 1) * (1 - ex1Params.pc) * ex1Params.lam2,
        ex1Params.lam3 * (1 - 1 / 2)] := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    exact funext (forall_fin4 (by change (0 : ℝ) = _ * (1 - 1); ring) rfl rfl rfl)
  let x := buildState ex1Params 1 0 (1 / 2) 1 1 h
  have hxF := buildState_isFeasible hP ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ (by norm_num)
    ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ (by norm_num) (fun h ↦ absurd h (lt_irrefl _))
    (fun _ ↦ rfl) hh hsol (le_rfl : x.totalCap ≤ x.totalCap)
  have hmu : 0 < x.muE23 := by
    dsimp [x, buildState]; linarith [hP.lam3_pos, mul_nonneg hP.b3_nonneg (hh 3)]
  have hq : x.qE23 = x.muE23 * ex1Params.tauE3 :=
    hxF.qE23_s3_cong rfl (by norm_num [x, buildState])
  have hne : (1 - x.aE2) * (x.qE23 - x.muE23 * ex1Params.tauE2) ≠ 0 := by
    change (1 - 0 : ℝ) * (x.qE23 - x.muE23 * ex1Params.tauE2) ≠ 0
    rw [hq, sub_zero, one_mul, ← mul_sub]
    exact mul_ne_zero hmu.ne' (sub_pos.mpr hP.tauE2_lt_tauE3).ne'
  exact ⟨ex1Params, x.totalCap, x, hP,
    ⟨hxF, ⟨rfl, rfl, by norm_num [x, buildState], by norm_num [x, buildState]⟩, rfl, rfl⟩,
    hmu, hne, hxF.indLP2_repaired⟩

/-- Counterexamples to literal `(eq: LPEDextracases)` (`alpha_2^E < alpha_3^E`) in both
Combination 1 and Combination 16. -/
theorem counterexample_LPEDextracases :
    (∃ P : HospitalParams, ∃ Gam : ℝ, ∃ x : FluidState,
      P.WellPosed ∧ Combination.IsFeasibleIn P Gam .c1 x ∧ ¬ (x.aE2 < x.aE3)) ∧
    (∃ P : HospitalParams, ∃ Gam : ℝ, ∃ x : FluidState,
      P.WellPosed ∧ Combination.IsFeasibleIn P Gam .c16 x ∧ ¬ (x.aE2 < x.aE3)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, _, _⟩ :=
      exists_isOptimal_of_one_to_five ex1Params_wellPosed (.inl rfl) (le_refl ex1Params.lam)
    exact ⟨ex1Params, ex1Params.lam, x, ex1Params_wellPosed, hx,
      by rw [hx.2.1.2.1, hx.2.1.2.2]; exact lt_irrefl _⟩
  · obtain ⟨x, hx⟩ := exists_feasible_c16 ex1Params_wellPosed le_rfl
    exact ⟨ex1Params, 0, x, ex1Params_wellPosed, hx,
      by rw [hx.2.1.2.1, hx.2.1.2.2]; exact lt_irrefl _⟩

/-- Counterexamples to the `Gam = lam` proof claims in `lem: 1to5feasible`. -/
theorem counterexample_1to5_discrepancy :
    (∃ P : HospitalParams, ∃ Gam : ℝ, ∃ x : FluidState,
      P.WellPosed ∧ P.lam < Gam ∧ Combination.IsFeasibleIn P Gam .c1 x ∧ IsOptimal P Gam x) ∧
    (∃ P : HospitalParams, ∃ Gam : ℝ, ∃ x : FluidState,
      P.WellPosed ∧ 0 < P.d21 ∧ Combination.IsFeasibleIn P Gam .c2 x ∧ IsOptimal P Gam x ∧
        0 < x.aC ∧ x.aC < 1 ∧ P.lam < x.totalCap ∧ x.totalCap = P.lam + x.qC * P.d21) := by
  have hP := ex1Params_wellPosed
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hxF, hxO, _⟩ := exists_isOptimal_of_one_to_five hP (.inl rfl)
      (by linarith : ex1Params.lam ≤ ex1Params.lam + 1)
    exact ⟨ex1Params, ex1Params.lam + 1, x, hP, by linarith, hxF, hxO⟩
  · let x := buildState ex1Params 1 1 1 (1 / 2) 1 0
    have hsol : repoMatrixAlpha ex1Params 1 1 1 (1 / 2) 1 *ᵥ (0 : Fin 4 → ℝ) =
        ![(ex1Params.lam1 + (x.qC + x.qN) * ex1Params.d21) * (1 - 1),
          (1 - 1) * (1 - 1 / 2) * ex1Params.pc * ex1Params.lam2,
          (1 - 1) * (1 - 1) * (1 - ex1Params.pc) * ex1Params.lam2,
          ex1Params.lam3 * (1 - 1)] := by
      rw [Matrix.mulVec_zero]; ext i; fin_cases i <;> simp
    have hxF := buildState_isFeasible hP ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
      ⟨zero_le_one, le_rfl⟩ (by norm_num) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, le_rfl⟩
      (fun h ↦ absurd h (lt_irrefl _)) (fun h ↦ absurd h (lt_irrefl _)) (fun _ ↦ le_rfl)
      hsol (le_rfl : x.totalCap ≤ x.totalCap)
    have hc2 : Combination.IsFeasibleIn ex1Params x.totalCap .c2 x :=
      ⟨hxF, ⟨rfl, rfl, rfl⟩, ⟨by norm_num [x, buildState], by norm_num [x, buildState]⟩, rfl⟩
    obtain ⟨_, hobj0, hcap, _, _⟩ := isFeasibleIn_one_to_five hP (.inr (.inl rfl)) hc2
    have hqC : 0 < x.qC := by
      dsimp [x, buildState]; split_ifs with h
      · norm_num at h
      · exact mul_pos (by rw [ex1Params_p, ex1Params_lam2, ex1Params_pc]; norm_num) hP.tauC_pos
    have hqN : x.qN = 0 := hxF.qN_full rfl
    have hd21 : 0 < ex1Params.d21 := by rw [ex1Params_d21]; norm_num
    rw [hqN, add_zero] at hcap
    exact ⟨ex1Params, x.totalCap, x, hP, hd21, hc2, hxF.isOptimal_of_objective_eq_zero hP hobj0,
      by norm_num [x, buildState], by norm_num [x, buildState],
      by linarith [mul_pos hqC hd21], hcap⟩

end

end Papers.arxiv_2207_05016
