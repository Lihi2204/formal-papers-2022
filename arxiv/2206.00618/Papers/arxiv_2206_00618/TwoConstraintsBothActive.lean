module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa M. Bednarczuk and Giovanni Bruccola, "Finding global solutions for a class of possibly
nonconvex QCQP problems through the S-lemma", arXiv:2206.00618 (v1),
https://arxiv.org/abs/2206.00618. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_00618.ProjectionP1

/-!
# Two-Active-Constraint KKT System for `(P1)` (`I = {1, 2}`)

Formalization of the two-active-constraint KKT analysis (`I = {1, 2}`) from Section 6.1.2 of
Bednarczuk and Bruccola (`arXiv:2206.00618v1`):

- Positivity of multipliers (`exists_kkt_both_active`, Thm. 15) and `w > 0`
  (`w_pos_of_linearIndependent_isKKTZeroCenter`).
- Exact polynomial/linear system (`p1_two_active_polynomial_system_iff`, `\eqref{systemof1}`),
  global optimality (`p1_two_active_globalMin_of_exact_system`, Thm. 16), and
  `exists_exact_two_active_system_of_no_single_active`.
- Non-degenerate witnesses (`exists_both_active_exact_witness`,
  `exists_both_active_a2_zero_witness`) and `\eqref{systemof1}` counterexamples
  (`exists_wpos_system_paper_counterexample`,
  `exists_wpos_system_written_a2_zero_infeasible_counterexample`,
  `exists_wpos_system_written_infeasible_counterexample`).

See `Papers/arxiv_2206_00618/README.md` for formalization notes on `\eqref{systemof1}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00618

section TwoConstraintsBothActive

variable {n : Type*} [Fintype n]

private lemma isFeasible_zero_not_of_pos (P : P1Problem n (Fin 2))
    (k : Fin 2) (hk : 0 < P.const k) : ¬ P.IsFeasible 0 := fun h ↦ by
  have h0 := h k
  simp only [P1Problem.conEval_def, dotProduct_zero, mul_zero, zero_add] at h0
  linarith

private lemma hasSlater_fin4_of_witness (P : P1Problem (Fin 4) (Fin 2)) (x₀ : Fin 4 → ℝ)
    (h0 : P.conEval 0 x₀ < 0) (h1 : P.conEval 1 x₀ < 0) : P.HasSlater :=
  ⟨x₀, fun k ↦ by fin_cases k <;> assumption⟩

private lemma linearIndependent_diag_pair (b₁ b₂ : Fin 4 → ℝ) (hb₁₀ : b₁ 0 ≠ 0) (hb₁₁ : b₁ 1 = 0)
    (hb₂₁ : b₂ 1 ≠ 0) : LinearIndependent ℝ ![b₁, b₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congr_fun hc 0; have h1 := congr_fun hc 1
  simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at h0 h1
  rw [hb₁₁, mul_zero, zero_add] at h1
  have hc1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right hb₂₁
  rw [hc1, zero_mul, add_zero] at h0
  have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right hb₁₀
  fin_cases i <;> assumption

private lemma quad_norm_eq_iff_of_dot (a w c bdot udot xnorm : ℝ) (ha : a ≠ 0) (hw : w ≠ 0)
    (hbx : bdot = -udot / w) :
    a * xnorm + bdot + c = 0 ↔ xnorm = (1 / (a * w)) * udot - c / a := by
  rw [hbx]
  constructor <;> intro h
  · have h1 : a * w * xnorm = udot - w * c := by
      have hmul := congrArg (w * ·) h
      rw [show w * (a * xnorm + -udot / w + c) = a * w * xnorm - udot + w * c by
        field_simp [hw]; ring, mul_zero] at hmul
      linarith
    have hdiv := congrArg (· / (a * w)) h1
    rw [mul_div_cancel_left₀ _ (mul_ne_zero ha hw)] at hdiv
    rw [hdiv]; field_simp [ha, hw]
  · have hmul := congrArg (a * ·) h
    rw [show a * ((1 / (a * w)) * udot - c / a) = udot / w - c by field_simp [ha, hw]] at hmul
    have h2 : a * xnorm + -udot / w + c = a * xnorm - (udot / w - c) := by ring
    linarith

private lemma no_kkt_second_of_diag (P : P1Problem (Fin 4) (Fin 2)) (ha₀ : 0 ≤ P.quadCoeff 0)
    (hc₀ : 0 < P.const 0) (hb₁ : ∀ i : Fin 4, i ≠ 0 → P.lin 0 i = 0)
    (hb₂₀ : P.lin 1 0 = 0) (hb₂₁ : P.lin 1 1 ≠ 0) :
    ¬ ∃ x γ, 0 < γ ∧ P.IsKKTZeroCenter x ![0, γ] := by
  rintro ⟨x, γ, hγ, hkkt⟩
  rw [P1Problem.isKKTZeroCenter_def] at hkkt
  have hstat := hkkt.2.2.2.2; have hfeas0 := hkkt.2.2.1 0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, zero_add, zero_smul] at hstat
  have hw_ne : 1 + 2 * (γ * P.quadCoeff 1) ≠ 0 := fun hw0 ↦ by
    have h1 := congr_fun hstat 1
    simp only [hw0, zero_smul, Pi.zero_apply, neg_zero, Pi.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).elim hγ.ne' hb₂₁
  have hx0 : x 0 = 0 := by
    have h0 := congr_fun hstat 0
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hb₂₀, mul_zero] at h0
    exact (mul_eq_zero.mp (by linarith)).resolve_left hw_ne
  have hdot0 : P.lin 0 ⬝ᵥ x = 0 := by
    simp only [dotProduct, Fin.sum_univ_four, hx0, mul_zero, zero_add]
    simp [hb₁ 1 (by decide), hb₁ 2 (by decide), hb₁ 3 (by decide)]
  rw [P1Problem.conEval_def, hdot0, add_zero] at hfeas0
  have hq : 0 ≤ P.quadCoeff 0 * (x ⬝ᵥ x) := mul_nonneg ha₀ (dotProduct_self_star_nonneg x)
  linarith

/-- **Existence of a KKT point with both multipliers strictly positive**:
when `P.center = 0`, `3 < Fintype.card n`, Slater holds, `0` is not feasible, and no KKT point
exists for a single active constraint (`γ₁ > 0, γ₂ = 0` or `γ₁ = 0, γ₂ > 0`), there exists a
global minimizer `xStar` and strictly positive KKT multipliers `γ₁ > 0, γ₂ > 0`. -/
theorem exists_kkt_both_active (P : P1Problem n (Fin 2)) (hz : P.center = 0)
    (hdim : 3 < Fintype.card n) (hSlater : P.HasSlater) (h0_infeas : ¬ P.IsFeasible 0)
    (hno₁ : ¬ ∃ x γ₁, 0 < γ₁ ∧ P.IsKKTZeroCenter x ![γ₁, 0])
    (hno₂ : ¬ ∃ x γ₂, 0 < γ₂ ∧ P.IsKKTZeroCenter x ![0, γ₂]) :
    ∃ (xStar : n → ℝ) (γ₁ γ₂ : ℝ),
      0 < γ₁ ∧ 0 < γ₂ ∧ P.IsKKTZeroCenter xStar ![γ₁, γ₂] ∧ P.IsGlobalMin xStar := by
  have ⟨x₀, hx₀⟩ := hSlater
  obtain ⟨xStar, hmin⟩ := P.exists_globalMin_of_feasible ⟨x₀, fun k ↦ le_of_lt (hx₀ k)⟩
  obtain ⟨γ, hkkt⟩ :=
    (P.isGlobalMin_iff_exists_isKKT (by simpa using hdim) hSlater hmin.1).mp hmin
  have hkkt0 : P.IsKKTZeroCenter xStar γ := (P.isKKTZeroCenter_iff_isKKT hz xStar γ).mpr hkkt
  have hγ_nn : ∀ k : Fin 2, 0 ≤ γ k := hkkt0.1
  have hne_both_zero : γ 0 ≠ 0 ∨ γ 1 ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hstat := hkkt0.2.2.2.2
    simp only [Fin.sum_univ_two, hboth.1, hboth.2, zero_smul, add_zero, zero_mul, mul_zero,
      one_smul] at hstat
    have hx0 : xStar = 0 := by simpa using (congrArg Neg.neg hstat).symm
    exact h0_infeas (hx0 ▸ hmin.1)
  have hγ₀_pos : 0 < γ 0 := (hγ_nn 0).lt_of_ne' fun h0 ↦ by
    have h1_pos : 0 < γ 1 := lt_of_le_of_ne (hγ_nn 1) fun h1 ↦ by
      rcases hne_both_zero with h0' | h1' <;> [exact h0' h0; exact h1' h1.symm]
    exact hno₂ ⟨xStar, γ 1, h1_pos,
      (show ![0, γ 1] = γ by ext k; fin_cases k <;> [exact h0.symm; rfl]) ▸ hkkt0⟩
  have hγ₁_pos : 0 < γ 1 := (hγ_nn 1).lt_of_ne' fun h0 ↦ hno₁ ⟨xStar, γ 0, hγ₀_pos,
    (show ![γ 0, 0] = γ by ext k; fin_cases k <;> [rfl; exact h0.symm]) ▸ hkkt0⟩
  exact ⟨xStar, γ 0, γ 1, hγ₀_pos, hγ₁_pos,
    (show ![γ 0, γ 1] = γ by ext k; fin_cases k <;> rfl) ▸ hkkt0, hmin⟩

/-- If `b₁, b₂` are linearly independent and `(γ₁, γ₂) ≠ (0, 0)`, then under `P.IsKKTZeroCenter`,
`w = 1 + 2(γ₁ a₁ + γ₂ a₂)` must be strictly positive. -/
lemma w_pos_of_linearIndependent_isKKTZeroCenter (P : P1Problem n (Fin 2))
    (hind : LinearIndependent ℝ ![P.lin 0, P.lin 1]) {xStar : n → ℝ} {γ₁ γ₂ : ℝ}
    (hne : γ₁ ≠ 0 ∨ γ₂ ≠ 0) (hkkt : P.IsKKTZeroCenter xStar ![γ₁, γ₂]) :
    0 < 1 + 2 * (γ₁ * P.quadCoeff 0 + γ₂ * P.quadCoeff 1) := by
  have hw_nn : 0 ≤ 1 + 2 * (γ₁ * P.quadCoeff 0 + γ₂ * P.quadCoeff 1) := by
    rw [P1Problem.isKKTZeroCenter_def] at hkkt; simpa [Fin.sum_univ_two] using hkkt.2.1
  refine lt_of_le_of_ne hw_nn (fun hw0 ↦ ?_)
  rw [P1Problem.isKKTZeroCenter_def] at hkkt
  have hstat := hkkt.2.2.2.2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hstat
  rw [hw0.symm, zero_smul, neg_zero] at hstat
  have hcoeff0 := (Fintype.linearIndependent_iff.mp hind) ![γ₁, γ₂]
    (by simpa [Fin.sum_univ_two] using hstat)
  rcases hne with h1 | h2
  · exact h1 (by simpa using hcoeff0 0)
  · exact h2 (by simpa using hcoeff0 1)

/-- **Exact polynomial and linear complementarity reformulation for two active constraints**:
when `a₁ ≠ 0`, `w = 1 + 2 γ₁ a₁ + 2 γ₂ a₂ > 0`, and `x* = (-1 / w) (γ₁ b₁ + γ₂ b₂)`,
`f₁(x*) = 0 ∧ f₂(x*) = 0` is equivalent to the exact linear/rational equation in `u = γ₁ b₁ + γ₂ b₂`
(branched on `a₂ ≠ 0` vs `a₂ = 0`) together with the exact quadratic equation in `(γ₁, γ₂)`. -/
theorem p1_two_active_polynomial_system_iff (P : P1Problem n (Fin 2)) (ha₁ : P.quadCoeff 0 ≠ 0)
    {γ₁ γ₂ : ℝ} (hw : 0 < 1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1) :
    let w : ℝ := 1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1
    let a₁ := P.quadCoeff 0
    let a₂ := P.quadCoeff 1
    let b₁ := P.lin 0
    let b₂ := P.lin 1
    let c₁ := P.const 0
    let c₂ := P.const 1
    let u := γ₁ • b₁ + γ₂ • b₂
    let xStar : n → ℝ := (-1 / w) • u
    (P.conEval 0 xStar = 0 ∧ P.conEval 1 xStar = 0) ↔
      ((if a₂ ≠ 0 then
          (1 / (a₁ * w)) * (b₁ ⬝ᵥ u) - c₁ / a₁ = (1 / (a₂ * w)) * (b₂ ⬝ᵥ u) - c₂ / a₂
        else (-1 / w) * (b₂ ⬝ᵥ u) + c₂ = 0) ∧
      ((4 * a₁ * c₁ - b₁ ⬝ᵥ b₁) * γ₁ ^ 2 +
        (b₂ ⬝ᵥ b₂ - 2 * (a₂ / a₁) * (b₁ ⬝ᵥ b₂) + 4 * (c₁ / a₁) * a₂ ^ 2) * γ₂ ^ 2 +
        2 * (4 * a₂ * c₁ - (a₂ / a₁) * (b₁ ⬝ᵥ b₁)) * γ₁ * γ₂ +
        (4 * c₁ - (b₁ ⬝ᵥ b₁) / a₁) * γ₁ +
        (4 * (c₁ / a₁) * a₂ - (b₁ ⬝ᵥ b₂) / a₁) * γ₂ + c₁ / a₁ = 0)) := by
  intro w a₁ a₂ b₁ b₂ c₁ c₂ u xStar
  have hw_ne : w ≠ 0 := ne_of_gt hw; have ha₁_ne : a₁ ≠ 0 := ha₁
  have hcomm : b₂ ⬝ᵥ b₁ = b₁ ⬝ᵥ b₂ := dotProduct_comm b₂ b₁
  have hnorm_x : xStar ⬝ᵥ xStar = (u ⬝ᵥ u) / w ^ 2 := by
    simp only [xStar, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc (-1 / w), show (-1 / w) * (-1 / w) = 1 / w ^ 2 by
      rw [div_mul_div_comm, neg_mul_neg, one_mul, ← sq]]; ring
  have hbx₁ : b₁ ⬝ᵥ xStar = -(b₁ ⬝ᵥ u) / w := by
    simp only [xStar, dotProduct_smul, smul_eq_mul]; ring
  have hbx₂ : b₂ ⬝ᵥ xStar = -(b₂ ⬝ᵥ u) / w := by
    simp only [xStar, dotProduct_smul, smul_eq_mul]; ring
  have hpoly_iff : P.conEval 0 xStar = 0 ↔
      (4 * a₁ * c₁ - b₁ ⬝ᵥ b₁) * γ₁ ^ 2 +
        (b₂ ⬝ᵥ b₂ - 2 * (a₂ / a₁) * (b₁ ⬝ᵥ b₂) + 4 * (c₁ / a₁) * a₂ ^ 2) * γ₂ ^ 2 +
        2 * (4 * a₂ * c₁ - (a₂ / a₁) * (b₁ ⬝ᵥ b₁)) * γ₁ * γ₂ +
        (4 * c₁ - (b₁ ⬝ᵥ b₁) / a₁) * γ₁ +
        (4 * (c₁ / a₁) * a₂ - (b₁ ⬝ᵥ b₂) / a₁) * γ₂ + c₁ / a₁ = 0 := by
    rw [P1Problem.conEval_def]; change a₁ * (xStar ⬝ᵥ xStar) + b₁ ⬝ᵥ xStar + c₁ = 0 ↔ _
    rw [hnorm_x, hbx₁]
    have hdiv : a₁ * ((u ⬝ᵥ u) / w ^ 2) + -(b₁ ⬝ᵥ u) / w + c₁ =
        (a₁ / w ^ 2) * ((u ⬝ᵥ u) - (w / a₁) * (b₁ ⬝ᵥ u) + w ^ 2 * (c₁ / a₁)) := by
      have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw_ne
      field_simp [ha₁_ne, hw2]; ring
    rw [hdiv, mul_eq_zero, or_iff_right (div_ne_zero ha₁_ne (pow_ne_zero 2 hw_ne))]
    have huu : u ⬝ᵥ u =
        γ₁ ^ 2 * (b₁ ⬝ᵥ b₁) + 2 * γ₁ * γ₂ * (b₁ ⬝ᵥ b₂) + γ₂ ^ 2 * (b₂ ⬝ᵥ b₂) := by
      simp only [u, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hcomm]; ring
    have hbu : b₁ ⬝ᵥ u = γ₁ * (b₁ ⬝ᵥ b₁) + γ₂ * (b₁ ⬝ᵥ b₂) := by
      simp only [u, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hw_def : w = 1 + 2 * γ₁ * a₁ + 2 * γ₂ * a₂ := rfl
    rw [show (u ⬝ᵥ u) - (w / a₁) * (b₁ ⬝ᵥ u) + w ^ 2 * (c₁ / a₁) =
        (4 * a₁ * c₁ - b₁ ⬝ᵥ b₁) * γ₁ ^ 2 +
          (b₂ ⬝ᵥ b₂ - 2 * (a₂ / a₁) * (b₁ ⬝ᵥ b₂) + 4 * (c₁ / a₁) * a₂ ^ 2) * γ₂ ^ 2 +
          2 * (4 * a₂ * c₁ - (a₂ / a₁) * (b₁ ⬝ᵥ b₁)) * γ₁ * γ₂ +
          (4 * c₁ - (b₁ ⬝ᵥ b₁) / a₁) * γ₁ +
          (4 * (c₁ / a₁) * a₂ - (b₁ ⬝ᵥ b₂) / a₁) * γ₂ + c₁ / a₁ by
      rw [huu, hbu, hw_def]; field_simp [ha₁_ne]; ring]
  have hnorm_iff : P.conEval 0 xStar = 0 →
      xStar ⬝ᵥ xStar = (1 / (a₁ * w)) * (b₁ ⬝ᵥ u) - c₁ / a₁ := fun hf₀ ↦
    (quad_norm_eq_iff_of_dot a₁ w c₁ (b₁ ⬝ᵥ xStar) (b₁ ⬝ᵥ u) (xStar ⬝ᵥ xStar)
      ha₁_ne hw_ne hbx₁).mp (by rwa [P1Problem.conEval_def] at hf₀)
  have hlin_con2 (hf₀' : xStar ⬝ᵥ xStar = (1 / (a₁ * w)) * (b₁ ⬝ᵥ u) - c₁ / a₁) :
      P.conEval 1 xStar = 0 ↔
        if a₂ ≠ 0 then
          (1 / (a₁ * w)) * (b₁ ⬝ᵥ u) - c₁ / a₁ = (1 / (a₂ * w)) * (b₂ ⬝ᵥ u) - c₂ / a₂
        else (-1 / w) * (b₂ ⬝ᵥ u) + c₂ = 0 := by
    split_ifs with ha₂
    · rw [← hf₀', P1Problem.conEval_def]
      exact quad_norm_eq_iff_of_dot a₂ w c₂ (b₂ ⬝ᵥ xStar) (b₂ ⬝ᵥ u) (xStar ⬝ᵥ xStar)
        ha₂ hw_ne hbx₂
    · push Not at ha₂
      rw [P1Problem.conEval_def]
      change a₂ * (xStar ⬝ᵥ xStar) + b₂ ⬝ᵥ xStar + c₂ = 0 ↔ _
      rw [ha₂, zero_mul, zero_add, hbx₂,
        show -(b₂ ⬝ᵥ u) / w + c₂ = (-1 / w) * (b₂ ⬝ᵥ u) + c₂ by ring]
  constructor
  · rintro ⟨hf₀, hf₁⟩; exact ⟨(hlin_con2 (hnorm_iff hf₀)).mp hf₁, hpoly_iff.mp hf₀⟩
  · rintro ⟨h1, h2⟩
    have hf₀ : P.conEval 0 xStar = 0 := hpoly_iff.mpr h2
    exact ⟨hf₀, (hlin_con2 (hnorm_iff hf₀)).mpr h1⟩

/-- **Global optimality from solutions of the exact two-constraint KKT system**:
when `P.center = 0`, `a₁ ≠ 0`, `γ₁, γ₂ ≥ 0`, `w = 1 + 2 γ₁ a₁ + 2 γ₂ a₂ > 0`, and `(γ₁, γ₂)`
solves the exact system of `p1_two_active_polynomial_system_iff`, `x* = (-1 / w)(γ₁ b₁ + γ₂ b₂)`
is a global minimizer of `P` and `(x*, ![γ₁, γ₂])` satisfies `P.IsKKTZeroCenter`. -/
theorem p1_two_active_globalMin_of_exact_system (P : P1Problem n (Fin 2)) (hz : P.center = 0)
    (ha₁ : P.quadCoeff 0 ≠ 0) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hw : 0 < 1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1)
    (h1 : if P.quadCoeff 1 ≠ 0 then
        (1 / (P.quadCoeff 0 * (1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1))) *
          (P.lin 0 ⬝ᵥ (γ₁ • P.lin 0 + γ₂ • P.lin 1)) - P.const 0 / P.quadCoeff 0 =
        (1 / (P.quadCoeff 1 * (1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1))) *
          (P.lin 1 ⬝ᵥ (γ₁ • P.lin 0 + γ₂ • P.lin 1)) - P.const 1 / P.quadCoeff 1
      else (-1 / (1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1)) *
        (P.lin 1 ⬝ᵥ (γ₁ • P.lin 0 + γ₂ • P.lin 1)) + P.const 1 = 0)
    (h2 :
      (4 * P.quadCoeff 0 * P.const 0 - P.lin 0 ⬝ᵥ P.lin 0) * γ₁ ^ 2 +
        (P.lin 1 ⬝ᵥ P.lin 1 - 2 * (P.quadCoeff 1 / P.quadCoeff 0) * (P.lin 0 ⬝ᵥ P.lin 1) +
          4 * (P.const 0 / P.quadCoeff 0) * P.quadCoeff 1 ^ 2) * γ₂ ^ 2 +
        2 * (4 * P.quadCoeff 1 * P.const 0 -
          (P.quadCoeff 1 / P.quadCoeff 0) * (P.lin 0 ⬝ᵥ P.lin 0)) * γ₁ * γ₂ +
        (4 * P.const 0 - (P.lin 0 ⬝ᵥ P.lin 0) / P.quadCoeff 0) * γ₁ +
        (4 * (P.const 0 / P.quadCoeff 0) * P.quadCoeff 1 -
          (P.lin 0 ⬝ᵥ P.lin 1) / P.quadCoeff 0) * γ₂ + P.const 0 / P.quadCoeff 0 = 0) :
    let w : ℝ := 1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1
    let xStar : n → ℝ := (-1 / w) • (γ₁ • P.lin 0 + γ₂ • P.lin 1)
    P.IsKKTZeroCenter xStar ![γ₁, γ₂] ∧ P.IsGlobalMin xStar := by
  let w : ℝ := 1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1
  let xStar : n → ℝ := (-1 / w) • (γ₁ • P.lin 0 + γ₂ • P.lin 1)
  have hf := (p1_two_active_polynomial_system_iff P ha₁ hw).mpr ⟨h1, h2⟩
  have hw_sum : 1 + 2 * ∑ k : Fin 2, (![γ₁, γ₂] : Fin 2 → ℝ) k * P.quadCoeff k = w := by
    simp [w, Fin.sum_univ_two]; ring
  have hkkt0 : P.IsKKTZeroCenter xStar ![γ₁, γ₂] := by
    rw [P1Problem.isKKTZeroCenter_def]
    refine ⟨fun k ↦ ?_, hw_sum ▸ le_of_lt hw, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · fin_cases k <;> assumption
    · fin_cases k <;> [exact le_of_eq hf.1; exact le_of_eq hf.2]
    · fin_cases k <;> [exact mul_eq_zero_of_right _ hf.1; exact mul_eq_zero_of_right _ hf.2]
    · rw [hw_sum]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, xStar]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      have hw_ne : w ≠ 0 := ne_of_gt hw; field_simp [hw_ne]
  exact ⟨hkkt0, P.isGlobalMin_of_isKKT ((P.isKKTZeroCenter_iff_isKKT hz xStar ![γ₁, γ₂]).mp hkkt0)⟩

/-- **End-to-end two-active-constraint existence and polynomial-system theorem**:
under `P.center = 0`, `3 < Fintype.card n`, Slater's condition, `¬ P.IsFeasible 0`,
`b₁, b₂` linearly independent, `a₁ ≠ 0`, and no single-active KKT point, there exist
`γ₁ > 0, γ₂ > 0` with `w = 1 + 2 γ₁ a₁ + 2 γ₂ a₂ > 0` solving the exact system of
`p1_two_active_polynomial_system_iff` and yielding a global minimizer
`x* = (-1 / w)(γ₁ b₁ + γ₂ b₂)`. -/
theorem exists_exact_two_active_system_of_no_single_active (P : P1Problem n (Fin 2))
    (hz : P.center = 0) (hdim : 3 < Fintype.card n) (hSlater : P.HasSlater)
    (h0_infeas : ¬ P.IsFeasible 0) (hind : LinearIndependent ℝ ![P.lin 0, P.lin 1])
    (ha₁ : P.quadCoeff 0 ≠ 0)
    (hno₁ : ¬ ∃ x γ₁, 0 < γ₁ ∧ P.IsKKTZeroCenter x ![γ₁, 0])
    (hno₂ : ¬ ∃ x γ₂, 0 < γ₂ ∧ P.IsKKTZeroCenter x ![0, γ₂]) :
    ∃ (γ₁ γ₂ : ℝ),
      0 < γ₁ ∧ 0 < γ₂ ∧ 0 < 1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1 ∧
      P.IsGlobalMin ((-1 / (1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1)) •
          (γ₁ • P.lin 0 + γ₂ • P.lin 1)) ∧
      (let w := 1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1
       let u := γ₁ • P.lin 0 + γ₂ • P.lin 1
       (if P.quadCoeff 1 ≠ 0 then
          (1 / (P.quadCoeff 0 * w)) * (P.lin 0 ⬝ᵥ u) - P.const 0 / P.quadCoeff 0 =
          (1 / (P.quadCoeff 1 * w)) * (P.lin 1 ⬝ᵥ u) - P.const 1 / P.quadCoeff 1
        else (-1 / w) * (P.lin 1 ⬝ᵥ u) + P.const 1 = 0) ∧
       ((4 * P.quadCoeff 0 * P.const 0 - P.lin 0 ⬝ᵥ P.lin 0) * γ₁ ^ 2 +
         (P.lin 1 ⬝ᵥ P.lin 1 - 2 * (P.quadCoeff 1 / P.quadCoeff 0) * (P.lin 0 ⬝ᵥ P.lin 1) +
           4 * (P.const 0 / P.quadCoeff 0) * P.quadCoeff 1 ^ 2) * γ₂ ^ 2 +
         2 * (4 * P.quadCoeff 1 * P.const 0 -
           (P.quadCoeff 1 / P.quadCoeff 0) * (P.lin 0 ⬝ᵥ P.lin 0)) * γ₁ * γ₂ +
         (4 * P.const 0 - (P.lin 0 ⬝ᵥ P.lin 0) / P.quadCoeff 0) * γ₁ +
         (4 * (P.const 0 / P.quadCoeff 0) * P.quadCoeff 1 -
           (P.lin 0 ⬝ᵥ P.lin 1) / P.quadCoeff 0) * γ₂ + P.const 0 / P.quadCoeff 0 = 0)) := by
  obtain ⟨xStar, γ₁, γ₂, hγ₁_pos, hγ₂_pos, hkkt0, hmin⟩ :=
    exists_kkt_both_active P hz hdim hSlater h0_infeas hno₁ hno₂
  have hw_pos : 0 < 1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1 := by
    linarith [w_pos_of_linearIndependent_isKKTZeroCenter P hind (Or.inl hγ₁_pos.ne') hkkt0]
  rw [P1Problem.isKKTZeroCenter_def] at hkkt0
  have hx_eq : xStar = (-1 / (1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1)) •
      (γ₁ • P.lin 0 + γ₂ • P.lin 1) := by
    have hstat := hkkt0.2.2.2.2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hstat
    ext i; have hi := congr_fun hstat i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
    rw [show 1 + 2 * (γ₁ * P.quadCoeff 0 + γ₂ * P.quadCoeff 1) =
        1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1 by ring] at hi
    field_simp [hw_pos.ne']; linarith
  have hcomp0 : P.conEval 0 xStar = 0 :=
    (mul_eq_zero.mp (by simpa using hkkt0.2.2.2.1 0)).resolve_left hγ₁_pos.ne'
  have hcomp1 : P.conEval 1 xStar = 0 :=
    (mul_eq_zero.mp (by simpa using hkkt0.2.2.2.1 1)).resolve_left hγ₂_pos.ne'
  rw [hx_eq] at hmin hcomp0 hcomp1
  exact ⟨γ₁, γ₂, hγ₁_pos, hγ₂_pos, hw_pos, hmin,
    (p1_two_active_polynomial_system_iff P ha₁ hw_pos).mp ⟨hcomp0, hcomp1⟩⟩

private def exactWitnessProblem : P1Problem (Fin 4) (Fin 2) :=
  { center := 0, quadCoeff := ![1, -1], lin := ![![1, 0, 0, 0], ![0, 1, 0, 0]],
    const := ![3 / 16, 9 / 16] }

private lemma exactWitnessProblem_core :
    exactWitnessProblem.quadCoeff 0 ≠ 0 ∧ exactWitnessProblem.quadCoeff 1 ≠ 0 ∧
      LinearIndependent ℝ ![exactWitnessProblem.lin 0, exactWitnessProblem.lin 1] ∧
      ¬ exactWitnessProblem.IsFeasible 0 ∧ exactWitnessProblem.HasSlater ∧
      0 < 1 + 2 * (1 : ℝ) * exactWitnessProblem.quadCoeff 0 +
        2 * (1 / 2 : ℝ) * exactWitnessProblem.quadCoeff 1 ∧
      (![-1 / 2, -1 / 4, 0, 0] : Fin 4 → ℝ) =
        (-1 / (1 + 2 * (1 : ℝ) * exactWitnessProblem.quadCoeff 0 +
          2 * (1 / 2 : ℝ) * exactWitnessProblem.quadCoeff 1)) •
        ((1 : ℝ) • exactWitnessProblem.lin 0 + (1 / 2 : ℝ) • exactWitnessProblem.lin 1) ∧
      exactWitnessProblem.conEval 0 ![-1 / 2, -1 / 4, 0, 0] = 0 ∧
      exactWitnessProblem.conEval 1 ![-1 / 2, -1 / 4, 0, 0] = 0 ∧
      exactWitnessProblem.IsKKTZeroCenter ![-1 / 2, -1 / 4, 0, 0] ![1, 1 / 2] ∧
      exactWitnessProblem.IsGlobalMin ![-1 / 2, -1 / 4, 0, 0] := by
  have ha₁ : exactWitnessProblem.quadCoeff 0 ≠ 0 := by simp [exactWitnessProblem]
  have hw_pos : 0 < 1 + 2 * (1 : ℝ) * exactWitnessProblem.quadCoeff 0 +
      2 * (1 / 2 : ℝ) * exactWitnessProblem.quadCoeff 1 := by simp [exactWitnessProblem]
  have hx_eq : (![-1 / 2, -1 / 4, 0, 0] : Fin 4 → ℝ) =
      (-1 / (1 + 2 * (1 : ℝ) * exactWitnessProblem.quadCoeff 0 +
        2 * (1 / 2 : ℝ) * exactWitnessProblem.quadCoeff 1)) •
      ((1 : ℝ) • exactWitnessProblem.lin 0 + (1 / 2 : ℝ) • exactWitnessProblem.lin 1) := by
    ext i; fin_cases i <;> simp [exactWitnessProblem]; norm_num
  have hf0 : exactWitnessProblem.conEval 0 ![-1 / 2, -1 / 4, 0, 0] = 0 := by
    simp [exactWitnessProblem, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four]; norm_num
  have hf1 : exactWitnessProblem.conEval 1 ![-1 / 2, -1 / 4, 0, 0] = 0 := by
    simp [exactWitnessProblem, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four]; norm_num
  have hsys := (p1_two_active_polynomial_system_iff exactWitnessProblem ha₁ hw_pos).mp
    ⟨hx_eq ▸ hf0, hx_eq ▸ hf1⟩
  have hres := p1_two_active_globalMin_of_exact_system exactWitnessProblem rfl ha₁
    (by norm_num) (by norm_num) hw_pos hsys.1 hsys.2
  refine ⟨ha₁, by simp [exactWitnessProblem],
    linearIndependent_diag_pair _ _ (by simp [exactWitnessProblem])
      (by simp [exactWitnessProblem]) (by simp [exactWitnessProblem]),
    isFeasible_zero_not_of_pos exactWitnessProblem 0 (by simp [exactWitnessProblem]),
    hasSlater_fin4_of_witness exactWitnessProblem ![-65 / 100, -15 / 100, 0, 0]
      (by simp [exactWitnessProblem, P1Problem.conEval_def, dotProduct,
        Fin.sum_univ_four]; norm_num)
      (by simp [exactWitnessProblem, P1Problem.conEval_def, dotProduct,
        Fin.sum_univ_four]; norm_num),
    hw_pos, hx_eq, hf0, hf1, hx_eq ▸ hres.1, hx_eq ▸ hres.2⟩

/-- **Unconditional non-degenerate witness for two active constraints with `a₁ ≠ 0, a₂ ≠ 0`**:
on `ℝ⁴`, with `z = 0`, `a₁ = 1, a₂ = -1`, orthonormal `b₁ = e₀, b₂ = e₁`, and
`c₁ = 3/16, c₂ = 9/16`, `0` is infeasible, Slater holds, no single-active KKT point exists, and
`γ₁ = 1, γ₂ = 1/2` gives `w = 2 > 0`, `x* = (-1/2, -1/4, 0, 0) ≠ 0`, a solution to the exact
two-active polynomial system, `P.IsKKTZeroCenter x* ![γ₁, γ₂]`, and `P.IsGlobalMin x*`. -/
theorem exists_both_active_exact_witness :
    ∃ (P : P1Problem (Fin 4) (Fin 2)) (γ₁ γ₂ : ℝ) (xStar : Fin 4 → ℝ),
      P.center = 0 ∧ P.quadCoeff 0 ≠ 0 ∧ P.quadCoeff 1 ≠ 0 ∧
      LinearIndependent ℝ ![P.lin 0, P.lin 1] ∧ ¬ P.IsFeasible 0 ∧ P.HasSlater ∧
      (¬ ∃ x γ, 0 < γ ∧ P.IsKKTZeroCenter x ![γ, 0]) ∧
      (¬ ∃ x γ, 0 < γ ∧ P.IsKKTZeroCenter x ![0, γ]) ∧
      0 < γ₁ ∧ 0 < γ₂ ∧ 0 < 1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1 ∧ xStar ≠ 0 ∧
      xStar = (-1 / (1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1)) •
        (γ₁ • P.lin 0 + γ₂ • P.lin 1) ∧
      ((1 / (P.quadCoeff 0 * (1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1))) *
          (P.lin 0 ⬝ᵥ (γ₁ • P.lin 0 + γ₂ • P.lin 1)) - P.const 0 / P.quadCoeff 0 =
        (1 / (P.quadCoeff 1 * (1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1))) *
          (P.lin 1 ⬝ᵥ (γ₁ • P.lin 0 + γ₂ • P.lin 1)) - P.const 1 / P.quadCoeff 1) ∧
      ((4 * P.quadCoeff 0 * P.const 0 - P.lin 0 ⬝ᵥ P.lin 0) * γ₁ ^ 2 +
        (P.lin 1 ⬝ᵥ P.lin 1 - 2 * (P.quadCoeff 1 / P.quadCoeff 0) * (P.lin 0 ⬝ᵥ P.lin 1) +
          4 * (P.const 0 / P.quadCoeff 0) * P.quadCoeff 1 ^ 2) * γ₂ ^ 2 +
        2 * (4 * P.quadCoeff 1 * P.const 0 -
          (P.quadCoeff 1 / P.quadCoeff 0) * (P.lin 0 ⬝ᵥ P.lin 0)) * γ₁ * γ₂ +
        (4 * P.const 0 - (P.lin 0 ⬝ᵥ P.lin 0) / P.quadCoeff 0) * γ₁ +
        (4 * (P.const 0 / P.quadCoeff 0) * P.quadCoeff 1 -
          (P.lin 0 ⬝ᵥ P.lin 1) / P.quadCoeff 0) * γ₂ + P.const 0 / P.quadCoeff 0 = 0) ∧
      P.IsKKTZeroCenter xStar ![γ₁, γ₂] ∧ P.IsGlobalMin xStar := by
  obtain ⟨ha₁, ha₂, hli, h0, hSl, hw, hxs, hf0, hf1, hkkt, hmin⟩ := exactWitnessProblem_core
  have hsys := (p1_two_active_polynomial_system_iff exactWitnessProblem ha₁ hw).mp
    ⟨hxs ▸ hf0, hxs ▸ hf1⟩
  have hno₁ : ¬ ∃ x γ, 0 < γ ∧ exactWitnessProblem.IsKKTZeroCenter x ![γ, 0] := by
    rintro ⟨x, γ, hγ, hk⟩
    rw [P1Problem.isKKTZeroCenter_def] at hk
    have hstat := hk.2.2.2.2; have hfeas1 := hk.2.2.1 1
    simp only [exactWitnessProblem, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero, zero_smul,
      mul_one] at hstat
    have hw_pos' : 0 < 1 + 2 * γ := by linarith
    have hx0 : x 0 = -γ / (1 + 2 * γ) := eq_div_of_mul_eq hw_pos'.ne' (by
      have h0' := congr_fun hstat 0
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0'
      linarith)
    have hxi : ∀ i : Fin 4, i ≠ 0 → x i = 0 := fun i hi ↦ by
      have hi' := congr_fun hstat i
      have hbi : (![1, 0, 0, 0] : Fin 4 → ℝ) i = 0 := by fin_cases i <;> simp at hi ⊢
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hbi, mul_zero] at hi'
      exact (mul_eq_zero.mp (by linarith)).resolve_left hw_pos'.ne'
    have hx0_sq : x 0 * x 0 < 1 / 4 := by
      rw [hx0, div_mul_div_comm, div_lt_div_iff₀ (mul_pos hw_pos' hw_pos') (by norm_num)]
      nlinarith
    rw [P1Problem.conEval_def] at hfeas1
    simp only [exactWitnessProblem, dotProduct, Fin.sum_univ_four, hxi 1 (by decide),
      hxi 2 (by decide), hxi 3 (by decide), Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, mul_zero, add_zero, zero_mul] at hfeas1
    linarith
  have hno₂ : ¬ ∃ x γ, 0 < γ ∧ exactWitnessProblem.IsKKTZeroCenter x ![0, γ] :=
    no_kkt_second_of_diag exactWitnessProblem (by simp [exactWitnessProblem])
      (by simp [exactWitnessProblem])
      (fun i hi ↦ by fin_cases i <;> simp [exactWitnessProblem] at hi ⊢)
      (by simp [exactWitnessProblem]) (by simp [exactWitnessProblem])
  have h1_exact := hsys.1
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ha₂ h] at h1_exact
  exact ⟨exactWitnessProblem, 1, 1 / 2, ![-1 / 2, -1 / 4, 0, 0], rfl, ha₁, ha₂, hli, h0, hSl,
    hno₁, hno₂, by norm_num, by norm_num, hw,
    fun h ↦ by have h0' := congr_fun h 0; norm_num at h0', hxs, h1_exact, hsys.2, hkkt, hmin⟩

/-- **Unconditional non-degenerate witness for two active constraints in the `a₂ = 0` branch**:
on `ℝ⁴`, with `z = 0`, `a₁ = 1, a₂ = 0`, `b₁ = (2, 0, 0, 0), b₂ = (0, 2, 0, 0)`, `c₁ = 1/2, c₂ = 1`,
`0` is infeasible, Slater holds, no single-active KKT point exists, and `(γ₁, γ₂) = (1/2, 1/2)`
yields `w = 2 > 0`, `x* = (-1/2, -1/2, 0, 0) ≠ 0`, a solution to the exact `a₂ = 0` system,
`P.IsKKTZeroCenter x* ![γ₁, γ₂]`, and `P.IsGlobalMin x*`. -/
theorem exists_both_active_a2_zero_witness :
    ∃ (P : P1Problem (Fin 4) (Fin 2)) (γ₁ γ₂ : ℝ) (xStar : Fin 4 → ℝ),
      P.center = 0 ∧ P.quadCoeff 0 ≠ 0 ∧ P.quadCoeff 1 = 0 ∧
      LinearIndependent ℝ ![P.lin 0, P.lin 1] ∧ ¬ P.IsFeasible 0 ∧ P.HasSlater ∧
      (¬ ∃ x γ, 0 < γ ∧ P.IsKKTZeroCenter x ![γ, 0]) ∧
      (¬ ∃ x γ, 0 < γ ∧ P.IsKKTZeroCenter x ![0, γ]) ∧
      0 < γ₁ ∧ 0 < γ₂ ∧ 0 < 1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1 ∧ xStar ≠ 0 ∧
      xStar = (-1 / (1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1)) •
        (γ₁ • P.lin 0 + γ₂ • P.lin 1) ∧
      ((-1 / (1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1)) *
        (P.lin 1 ⬝ᵥ (γ₁ • P.lin 0 + γ₂ • P.lin 1)) + P.const 1 = 0) ∧
      ((4 * P.quadCoeff 0 * P.const 0 - P.lin 0 ⬝ᵥ P.lin 0) * γ₁ ^ 2 +
        (P.lin 1 ⬝ᵥ P.lin 1 - 2 * (P.quadCoeff 1 / P.quadCoeff 0) * (P.lin 0 ⬝ᵥ P.lin 1) +
          4 * (P.const 0 / P.quadCoeff 0) * P.quadCoeff 1 ^ 2) * γ₂ ^ 2 +
        2 * (4 * P.quadCoeff 1 * P.const 0 -
          (P.quadCoeff 1 / P.quadCoeff 0) * (P.lin 0 ⬝ᵥ P.lin 0)) * γ₁ * γ₂ +
        (4 * P.const 0 - (P.lin 0 ⬝ᵥ P.lin 0) / P.quadCoeff 0) * γ₁ +
        (4 * (P.const 0 / P.quadCoeff 0) * P.quadCoeff 1 -
          (P.lin 0 ⬝ᵥ P.lin 1) / P.quadCoeff 0) * γ₂ + P.const 0 / P.quadCoeff 0 = 0) ∧
      P.IsKKTZeroCenter xStar ![γ₁, γ₂] ∧ P.IsGlobalMin xStar := by
  let b₁ : Fin 4 → ℝ := ![2, 0, 0, 0]; let b₂ : Fin 4 → ℝ := ![0, 2, 0, 0]
  let P : P1Problem (Fin 4) (Fin 2) :=
    { center := 0, quadCoeff := ![1, 0], lin := ![b₁, b₂], const := ![1 / 2, 1] }
  let γ₁ : ℝ := 1 / 2; let γ₂ : ℝ := 1 / 2; let xStar : Fin 4 → ℝ := ![-1 / 2, -1 / 2, 0, 0]
  have ha₁ : P.quadCoeff 0 ≠ 0 := by simp [P]
  have hw_pos : 0 < 1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1 := by simp [P, γ₁, γ₂]
  have hx_eq : xStar = (-1 / (1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1)) •
      (γ₁ • P.lin 0 + γ₂ • P.lin 1) := by
    ext i; fin_cases i <;> simp [xStar, P, b₁, b₂, γ₁, γ₂] <;> norm_num
  have hf0 : P.conEval 0 xStar = 0 := by
    simp [P, b₁, xStar, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four]; norm_num
  have hf1 : P.conEval 1 xStar = 0 := by
    simp [P, b₂, xStar, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four]; norm_num
  have hsys := (p1_two_active_polynomial_system_iff P ha₁ hw_pos).mp ⟨hx_eq ▸ hf0, hx_eq ▸ hf1⟩
  have hres := p1_two_active_globalMin_of_exact_system P rfl ha₁
    (by norm_num [γ₁]) (by norm_num [γ₂]) hw_pos hsys.1 hsys.2
  have hno₁ : ¬ ∃ x γ, 0 < γ ∧ P.IsKKTZeroCenter x ![γ, 0] := by
    rintro ⟨x, γ, hγ, hk⟩
    rw [P1Problem.isKKTZeroCenter_def] at hk
    have hstat := hk.2.2.2.2; have hfeas1 := hk.2.2.1 1
    simp only [P, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero, zero_smul, mul_one] at hstat
    have hx1 : x 1 = 0 := by
      have h1 := congr_fun hstat 1
      simp only [b₁, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_zero] at h1
      exact (mul_eq_zero.mp (by linarith : (1 + 2 * γ) * x 1 = 0)).resolve_left (by linarith)
    simp [P, b₂, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four, hx1] at hfeas1
    linarith
  have hno₂ : ¬ ∃ x γ, 0 < γ ∧ P.IsKKTZeroCenter x ![0, γ] :=
    no_kkt_second_of_diag P (by simp [P]) (by simp [P])
      (fun i hi ↦ by fin_cases i <;> simp [P, b₁] at hi ⊢) (by simp [P, b₂]) (by simp [P, b₂])
  have h1_exact := hsys.1
  rw [ite_eq_right_iff.mpr fun h ↦ absurd (by simp [P]) h] at h1_exact
  exact ⟨P, γ₁, γ₂, xStar, rfl, ha₁, by simp [P],
    linearIndependent_diag_pair b₁ b₂ (by simp [b₁]) (by simp [b₁]) (by simp [b₂]),
    isFeasible_zero_not_of_pos P 0 (by simp [P]),
    hasSlater_fin4_of_witness P ![-1, -2 / 3, 0, 0]
      (by simp [P, b₁, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four]; norm_num)
      (by simp [P, b₂, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four]; norm_num),
    hno₁, hno₂, by norm_num [γ₁], by norm_num [γ₂], hw_pos,
    fun h ↦ by have h0 := congr_fun h 0; simp [xStar] at h0,
    hx_eq, h1_exact, hsys.2, hx_eq ▸ hres.1, hx_eq ▸ hres.2⟩

/-- **Counterexample to the written quadratic equation**:
on `ℝ⁴`, with `z = 0`, `a₁ = 1, a₂ = -1`, orthonormal `b₁ = e₀, b₂ = e₁`, and
`c₁ = 3/16, c₂ = 9/16`, `0` is infeasible, Slater holds, `γ₁ = 1, γ₂ = 1/2` gives `w = 2 > 0`
and a global minimizer `x* = (-1/2, -1/4, 0, 0)` with `f₁(x*) = f₂(x*) = 0`, yet the written
polynomial equation evaluates to `19/4 ≠ 0`. -/
theorem exists_wpos_system_paper_counterexample :
    ∃ (P : P1Problem (Fin 4) (Fin 2)) (γ₁ γ₂ : ℝ) (xStar : Fin 4 → ℝ),
      P.center = 0 ∧ LinearIndependent ℝ ![P.lin 0, P.lin 1] ∧ ¬ P.IsFeasible 0 ∧ P.HasSlater ∧
      P.quadCoeff 0 ≠ 0 ∧ 0 < γ₁ ∧ 0 < γ₂ ∧
      0 < 1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1 ∧
      xStar = (-1 / (1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1)) •
        (γ₁ • P.lin 0 + γ₂ • P.lin 1) ∧
      P.IsKKTZeroCenter xStar ![γ₁, γ₂] ∧ P.IsGlobalMin xStar ∧
      P.conEval 0 xStar = 0 ∧ P.conEval 1 xStar = 0 ∧
      ((γ₁ ^ 2 * (P.lin 0 ⬝ᵥ P.lin 0 - 2 * (P.quadCoeff 0 / P.quadCoeff 0) *
          (P.lin 0 ⬝ᵥ P.lin 0) + 4 * (P.const 0 / P.quadCoeff 0) * P.quadCoeff 0 ^ 2) +
        γ₂ ^ 2 * (P.lin 1 ⬝ᵥ P.lin 1 - 2 * (P.quadCoeff 1 / P.quadCoeff 0) *
          (P.lin 0 ⬝ᵥ P.lin 1) + 4 * (P.const 0 / P.quadCoeff 0) * P.quadCoeff 1 ^ 2)) +
        (γ₁ * (4 * P.quadCoeff 0 * (P.const 0 / P.quadCoeff 0) -
            (P.lin 0 ⬝ᵥ P.lin 0) / P.quadCoeff 0) +
        γ₂ * (4 * P.quadCoeff 1 * (P.const 0 / P.quadCoeff 0) -
            (P.lin 0 ⬝ᵥ P.lin 1) / P.quadCoeff 0)) -
        2 * γ₁ * γ₂ * ((P.quadCoeff 1 / P.quadCoeff 0) * (P.lin 0 ⬝ᵥ P.lin 0) +
          4 * P.quadCoeff 0 * P.quadCoeff 1) + P.const 0 / P.quadCoeff 0) ≠ 0 := by
  obtain ⟨ha₁, _, hli, h0, hSl, hw, hxs, hf0, hf1, hkkt, hmin⟩ := exactWitnessProblem_core
  refine ⟨exactWitnessProblem, 1, 1 / 2, ![-1 / 2, -1 / 4, 0, 0], rfl, hli, h0, hSl, ha₁,
    by norm_num, by norm_num, hw, hxs, hkkt, hmin, hf0, hf1, ?_⟩
  simp [exactWitnessProblem, dotProduct, Fin.sum_univ_four]; norm_num

/-- **Counterexample to the written `a₂ = 0` sign**:
on `ℝ⁴`, take `a₁ = -1, a₂ = 0`, `b₁ = (-16, 0, 0, 0), b₂ = (1, 1, 0, 0)`, `c₁ = 136, c₂ = 4`.
At `(γ₁, γ₂) = (1/4, 1)`, `w = 1/2 > 0`, `x* = (6, -2, 0, 0)`, the written `a₂ = 0` equation
`+(1 / w) b₂ᵀ(γ₁ b₁ + γ₂ b₂) + c₂ = 0` and written quadratic equation both hold, yet
`f₂(x*) = 8 > 0` so `x*` is infeasible. -/
theorem exists_wpos_system_written_a2_zero_infeasible_counterexample :
    ∃ (P : P1Problem (Fin 4) (Fin 2)) (γ₁ γ₂ : ℝ) (xStar : Fin 4 → ℝ),
      P.center = 0 ∧ LinearIndependent ℝ ![P.lin 0, P.lin 1] ∧ ¬ P.IsFeasible 0 ∧ P.HasSlater ∧
      P.quadCoeff 0 ≠ 0 ∧ P.quadCoeff 1 = 0 ∧ 0 < γ₁ ∧ 0 < γ₂ ∧
      0 < 1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1 ∧
      xStar = (-1 / (1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1)) •
        (γ₁ • P.lin 0 + γ₂ • P.lin 1) ∧
      (1 / (1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1)) *
          (P.lin 1 ⬝ᵥ (γ₁ • P.lin 0 + γ₂ • P.lin 1)) + P.const 1 = 0 ∧
      ((γ₁ ^ 2 * (P.lin 0 ⬝ᵥ P.lin 0 - 2 * (P.quadCoeff 0 / P.quadCoeff 0) *
          (P.lin 0 ⬝ᵥ P.lin 0) + 4 * (P.const 0 / P.quadCoeff 0) * P.quadCoeff 0 ^ 2) +
        γ₂ ^ 2 * (P.lin 1 ⬝ᵥ P.lin 1 - 2 * (P.quadCoeff 1 / P.quadCoeff 0) *
          (P.lin 0 ⬝ᵥ P.lin 1) + 4 * (P.const 0 / P.quadCoeff 0) * P.quadCoeff 1 ^ 2)) +
        (γ₁ * (4 * P.quadCoeff 0 * (P.const 0 / P.quadCoeff 0) -
            (P.lin 0 ⬝ᵥ P.lin 0) / P.quadCoeff 0) +
        γ₂ * (4 * P.quadCoeff 1 * (P.const 0 / P.quadCoeff 0) -
            (P.lin 0 ⬝ᵥ P.lin 1) / P.quadCoeff 0)) -
        2 * γ₁ * γ₂ * ((P.quadCoeff 1 / P.quadCoeff 0) * (P.lin 0 ⬝ᵥ P.lin 0) +
          4 * P.quadCoeff 0 * P.quadCoeff 1) + P.const 0 / P.quadCoeff 0) = 0 ∧
      ¬ P.IsFeasible xStar := by
  let b₁ : Fin 4 → ℝ := ![-16, 0, 0, 0]; let b₂ : Fin 4 → ℝ := ![1, 1, 0, 0]
  let P : P1Problem (Fin 4) (Fin 2) :=
    { center := 0, quadCoeff := ![-1, 0], lin := ![b₁, b₂], const := ![136, 4] }
  let γ₁ : ℝ := 1 / 4; let γ₂ : ℝ := 1; let xStar : Fin 4 → ℝ := ![6, -2, 0, 0]
  refine ⟨P, γ₁, γ₂, xStar, rfl,
    linearIndependent_diag_pair b₁ b₂ (by simp [b₁]) (by simp [b₁]) (by simp [b₂]),
    isFeasible_zero_not_of_pos P 0 (by simp [P]),
    hasSlater_fin4_of_witness P ![-100, 0, 0, 0]
      (by simp [P, b₁, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four]; norm_num)
      (by simp [P, b₂, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four]; norm_num),
    by simp [P], by simp [P], by norm_num [γ₁], by norm_num [γ₂], by simp [P, γ₁, γ₂]; norm_num,
    by ext i; fin_cases i <;> simp [xStar, P, b₁, b₂, γ₁, γ₂] <;> norm_num,
    by simp [P, b₁, b₂, γ₁, γ₂, dotProduct, Fin.sum_univ_four]; norm_num,
    by simp [P, b₁, b₂, γ₁, γ₂, dotProduct, Fin.sum_univ_four]; norm_num,
    fun hfeas ↦ by
      have hf₂ := hfeas 1
      simp [P, b₂, xStar, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four] at hf₂
      norm_num at hf₂⟩

/-- **Counterexample showing that solving the written `a₂ ≠ 0` system does not imply feasibility**:
on `ℝ⁴`, take `a₁ = 1, a₂ = -1`, `b₁ = (2, 0, 0, 0), b₂ = (0, 2, 0, 0)`, `c₁ = -1/8, c₂ = 25/8`.
At `(γ₁, γ₂) = (1, 1/2)`, `w = 2 > 0`, both written equations vanish, yet `f₂(x*) = 7/8 > 0`
so `x* = (-1, -1/2, 0, 0)` is infeasible. -/
theorem exists_wpos_system_written_infeasible_counterexample :
    ∃ (P : P1Problem (Fin 4) (Fin 2)) (γ₁ γ₂ : ℝ) (xStar : Fin 4 → ℝ),
      P.center = 0 ∧ LinearIndependent ℝ ![P.lin 0, P.lin 1] ∧ ¬ P.IsFeasible 0 ∧ P.HasSlater ∧
      P.quadCoeff 0 ≠ 0 ∧ P.quadCoeff 1 ≠ 0 ∧ 0 < γ₁ ∧ 0 < γ₂ ∧
      0 < 1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1 ∧
      xStar = (-1 / (1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1)) •
        (γ₁ • P.lin 0 + γ₂ • P.lin 1) ∧
      ((1 / (P.quadCoeff 0 * (1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1))) *
          (P.lin 0 ⬝ᵥ (γ₁ • P.lin 0 + γ₂ • P.lin 1)) - P.const 0 / P.quadCoeff 0 =
        (1 / (P.quadCoeff 1 * (1 + 2 * γ₁ * P.quadCoeff 0 + 2 * γ₂ * P.quadCoeff 1))) *
          (P.lin 1 ⬝ᵥ (γ₁ • P.lin 0 + γ₂ • P.lin 1)) - P.const 1 / P.quadCoeff 1) ∧
      ((γ₁ ^ 2 * (P.lin 0 ⬝ᵥ P.lin 0 - 2 * (P.quadCoeff 0 / P.quadCoeff 0) *
          (P.lin 0 ⬝ᵥ P.lin 0) + 4 * (P.const 0 / P.quadCoeff 0) * P.quadCoeff 0 ^ 2) +
        γ₂ ^ 2 * (P.lin 1 ⬝ᵥ P.lin 1 - 2 * (P.quadCoeff 1 / P.quadCoeff 0) *
          (P.lin 0 ⬝ᵥ P.lin 1) + 4 * (P.const 0 / P.quadCoeff 0) * P.quadCoeff 1 ^ 2)) +
        (γ₁ * (4 * P.quadCoeff 0 * (P.const 0 / P.quadCoeff 0) -
            (P.lin 0 ⬝ᵥ P.lin 0) / P.quadCoeff 0) +
        γ₂ * (4 * P.quadCoeff 1 * (P.const 0 / P.quadCoeff 0) -
            (P.lin 0 ⬝ᵥ P.lin 1) / P.quadCoeff 0)) -
        2 * γ₁ * γ₂ * ((P.quadCoeff 1 / P.quadCoeff 0) * (P.lin 0 ⬝ᵥ P.lin 0) +
          4 * P.quadCoeff 0 * P.quadCoeff 1) + P.const 0 / P.quadCoeff 0) = 0 ∧
      ¬ P.IsFeasible xStar := by
  let b₁ : Fin 4 → ℝ := ![2, 0, 0, 0]; let b₂ : Fin 4 → ℝ := ![0, 2, 0, 0]
  let P : P1Problem (Fin 4) (Fin 2) :=
    { center := 0, quadCoeff := ![1, -1], lin := ![b₁, b₂], const := ![-1 / 8, 25 / 8] }
  let γ₁ : ℝ := 1; let γ₂ : ℝ := 1 / 2; let xStar : Fin 4 → ℝ := ![-1, -1 / 2, 0, 0]
  refine ⟨P, γ₁, γ₂, xStar, rfl,
    linearIndependent_diag_pair b₁ b₂ (by simp [b₁]) (by simp [b₁]) (by simp [b₂]),
    isFeasible_zero_not_of_pos P 1 (by simp [P]),
    hasSlater_fin4_of_witness P ![-1, -1, 0, 0]
      (by simp [P, b₁, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four]; norm_num)
      (by simp [P, b₂, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four]; norm_num),
    by simp [P], by simp [P], by norm_num [γ₁], by norm_num [γ₂], by simp [P, γ₁, γ₂],
    by ext i; fin_cases i <;> simp [xStar, P, b₁, b₂, γ₁, γ₂],
    by simp [P, b₁, b₂, γ₁, γ₂, dotProduct, Fin.sum_univ_four]; norm_num,
    by simp [P, b₁, b₂, γ₁, γ₂, dotProduct, Fin.sum_univ_four]; norm_num,
    fun hfeas ↦ by
      have hf₂ := hfeas 1
      simp [P, b₂, xStar, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four] at hf₂
      norm_num at hf₂⟩

end TwoConstraintsBothActive

end Papers.arxiv_2206_00618
