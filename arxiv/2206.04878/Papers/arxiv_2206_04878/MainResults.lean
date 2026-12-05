/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Manish Krishan Lal,
   Xianfu Wang, "Projecting onto rectangular hyperbolic paraboloids in Hilbert space",
   arXiv:2206.04878, https://arxiv.org/abs/2206.04878, DOI:
   https://doi.org/10.23952/asvao.5.2023.2.04. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04878.StandardParaboloid

/-!
# Metric Projection onto the Rectangular Hyperbolic Paraboloid

This module formalizes Theorem 4.1 of Bauschke, Lal, and Wang (*Projecting onto rectangular
hyperbolic paraboloids in Hilbert space*, `arXiv:2206.04878`, Section 4) under standard Lean
axioms, deriving the complete four-case formula for
`VariationalAnalysis.nearestPts (hyperParaboloid X hβ α)` from Theorem 3.1 by conjugating across
the $\pi/4$ unitary rotation `rotOp X hβ` via `nearestPts_hyperParaboloid_eq_rotOp_image`:

- **Case (i)** (`hyperParaboloid_nearestPts_case1`, `_eq`): $x_0 \neq \pm y_0$.
- **Case (ii)** (`hyperParaboloid_nearestPts_case2a`, `_eq`, `case2b`, `case2b_subsingleton_iff`):
  $y_0 = -x_0 \neq 0$.
- **Case (iii)** (`hyperParaboloid_nearestPts_case3a`, `_eq`, `case3b`,
  `case3b_subsingleton_iff`): $y_0 = x_0 \neq 0$.
- **Case (iv)** (`hyperParaboloid_nearestPts_case4a`, `case4b`, `case4c`): $x_0 = y_0 = 0$.
- **Bundled Theorem 4.1** (`theorem4_1_hyperParaboloid_nearestPts`).

## Source correspondence

- `submitted.tex:1721-1809`: Theorem 4.1 and Cases (i)–(iv).
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2206_04878

/-! ### Private Algebraic Conjugation Helpers -/

section Helpers

private lemma inv_sqrt2_ne_zero : (√2)⁻¹ ≠ 0 := by
  positivity

private lemma inv_sqrt2_sq : (√2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]

private lemma inv_sqrt2_mul_self : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← sq, inv_sqrt2_sq]

private lemma rotOp_symm_norm_sq_sub {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (x₀ y₀ : X) :
    ‖(√2)⁻¹ • (x₀ + y₀)‖ ^ 2 - ‖(√2)⁻¹ • (-x₀ + y₀)‖ ^ 2 = 2 * ⟪x₀, y₀⟫ := by
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_sqrt2_sq,
    show -x₀ + y₀ = y₀ - x₀ by abel, norm_add_sq_real, norm_sub_sq_real, real_inner_comm y₀ x₀]
  ring

private lemma rotOp_symm_norm_sq_add {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (x₀ y₀ : X) :
    ‖(√2)⁻¹ • (x₀ + y₀)‖ ^ 2 + ‖(√2)⁻¹ • (-x₀ + y₀)‖ ^ 2 = ‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 := by
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_sqrt2_sq,
    show -x₀ + y₀ = y₀ - x₀ by abel, norm_add_sq_real, norm_sub_sq_real, real_inner_comm y₀ x₀]
  ring

private lemma rotOp_symm_norm_sq_neg_self {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (x₀ : X) :
    ‖(√2)⁻¹ • (-x₀ + -x₀)‖ ^ 2 = 2 * ‖x₀‖ ^ 2 := by
  rw [show -x₀ + -x₀ = (-2 : ℝ) • x₀ by rw [neg_smul, two_smul]; abel,
    norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), show ‖(-2 : ℝ)‖ = 2 by norm_num,
    mul_pow, mul_pow, inv_sqrt2_sq]
  ring

private lemma rotOp_symm_norm_sq_self {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (x₀ : X) :
    ‖(√2)⁻¹ • (x₀ + x₀)‖ ^ 2 = 2 * ‖x₀‖ ^ 2 := by
  rw [show x₀ + x₀ = (2 : ℝ) • x₀ by rw [two_smul],
    norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by norm_num),
    mul_pow, mul_pow, inv_sqrt2_sq]
  ring

private lemma rotOp_case1_vec {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) (x₀ y₀ : X) (γ₀ lam α : ℝ) (hlam : lam ∈ Set.Ioo (-1 : ℝ) 1) :
    rotOp X hβ ⟨(1 + lam)⁻¹ • ((√2)⁻¹ • (x₀ + y₀)),
        (1 - lam)⁻¹ • ((√2)⁻¹ • (-x₀ + y₀)), γ₀ + lam * α / β ^ 2⟩ =
      ⟨(1 - lam ^ 2)⁻¹ • (x₀ - lam • y₀), (1 - lam ^ 2)⁻¹ • (y₀ - lam • x₀),
        γ₀ + lam * α / β ^ 2⟩ := by
  have h1p : 1 + lam ≠ 0 := by linarith [hlam.1]
  have h1m : 1 - lam ≠ 0 := by linarith [hlam.2]
  have h1pm : 1 - lam ^ 2 ≠ 0 := by
    rw [show 1 - lam ^ 2 = (1 - lam) * (1 + lam) by ring]; positivity
  have hc₁ : (√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹ + (1 - lam)⁻¹ * (√2)⁻¹) = (1 - lam ^ 2)⁻¹ := by
    rw [show (√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹ + (1 - lam)⁻¹ * (√2)⁻¹) =
        ((√2)⁻¹ * (√2)⁻¹) * ((1 + lam)⁻¹ + (1 - lam)⁻¹) by ring, inv_sqrt2_mul_self]
    field_simp [h1p, h1m, h1pm]
    ring
  have hc₂ : (√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹ - (1 - lam)⁻¹ * (√2)⁻¹) =
      -((1 - lam ^ 2)⁻¹ * lam) := by
    rw [show (√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹ - (1 - lam)⁻¹ * (√2)⁻¹) =
        ((√2)⁻¹ * (√2)⁻¹) * ((1 + lam)⁻¹ - (1 - lam)⁻¹) by ring, inv_sqrt2_mul_self]
    field_simp [h1p, h1m, h1pm]
    ring
  rw [rotOp_apply]
  ext <;> dsimp only
  · have hlin : (√2)⁻¹ • ((1 + lam)⁻¹ • ((√2)⁻¹ • (x₀ + y₀)) -
        (1 - lam)⁻¹ • ((√2)⁻¹ • (-x₀ + y₀))) =
        ((√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹ + (1 - lam)⁻¹ * (√2)⁻¹)) • x₀ +
        ((√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹ - (1 - lam)⁻¹ * (√2)⁻¹)) • y₀ := by
      simp only [smul_add, smul_sub, smul_neg, smul_smul]
      module
    rw [hlin, hc₁, hc₂, smul_sub, smul_smul, neg_smul, ← sub_eq_add_neg]
  · have hlin : (√2)⁻¹ • ((1 + lam)⁻¹ • ((√2)⁻¹ • (x₀ + y₀)) +
        (1 - lam)⁻¹ • ((√2)⁻¹ • (-x₀ + y₀))) =
        ((√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹ - (1 - lam)⁻¹ * (√2)⁻¹)) • x₀ +
        ((√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹ + (1 - lam)⁻¹ * (√2)⁻¹)) • y₀ := by
      simp only [smul_add, smul_neg, smul_smul]
      module
    rw [hlin, hc₁, hc₂, smul_sub, smul_smul, neg_smul, add_comm, ← sub_eq_add_neg]

private lemma rotOp_case2a_vec {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) (x₀ : X) (γ₀ lam α : ℝ) :
    rotOp X hβ ⟨0, (1 - lam)⁻¹ • ((√2)⁻¹ • (-x₀ + -x₀)), γ₀ + lam * α / β ^ 2⟩ =
      ⟨(1 - lam)⁻¹ • x₀, (1 - lam)⁻¹ • (-x₀), γ₀ + lam * α / β ^ 2⟩ := by
  have hc : (√2)⁻¹ * ((1 - lam)⁻¹ * ((√2)⁻¹ * 2)) = (1 - lam)⁻¹ := by
    rw [show (√2)⁻¹ * ((1 - lam)⁻¹ * ((√2)⁻¹ * 2)) =
        ((√2)⁻¹ * (√2)⁻¹ * 2) * (1 - lam)⁻¹ by ring, inv_sqrt2_mul_self]
    ring
  rw [rotOp_apply]
  ext <;> dsimp only
  · rw [zero_sub, show -x₀ + -x₀ = -((2 : ℝ) • x₀) by rw [two_smul]; abel]
    simp only [smul_neg, neg_neg, smul_smul]
    rw [hc]
  · rw [zero_add, show -x₀ + -x₀ = (2 : ℝ) • (-x₀) by rw [two_smul]]
    simp only [smul_smul]
    rw [hc]

private lemma rotOp_case3a_vec {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) (x₀ : X) (γ₀ lam α : ℝ) :
    rotOp X hβ ⟨(1 + lam)⁻¹ • ((√2)⁻¹ • (x₀ + x₀)), 0, γ₀ + lam * α / β ^ 2⟩ =
      ⟨(1 + lam)⁻¹ • x₀, (1 + lam)⁻¹ • x₀, γ₀ + lam * α / β ^ 2⟩ := by
  have hc : (√2)⁻¹ * (1 + lam)⁻¹ * (√2)⁻¹ * 2 = (1 + lam)⁻¹ := by
    rw [show (√2)⁻¹ * (1 + lam)⁻¹ * (√2)⁻¹ * 2 =
        ((√2)⁻¹ * (√2)⁻¹ * 2) * (1 + lam)⁻¹ by ring, inv_sqrt2_mul_self]
    ring
  rw [rotOp_apply]
  ext <;> dsimp only
  · rw [sub_zero, show x₀ + x₀ = (2 : ℝ) • x₀ by rw [two_smul],
      smul_smul, smul_smul, smul_smul, hc]
  · rw [add_zero, show x₀ + x₀ = (2 : ℝ) • x₀ by rw [two_smul],
      smul_smul, smul_smul, smul_smul, hc]

private lemma half_smul_inv_sqrt2_neg_self {X : Type*} [AddCommGroup X] [Module ℝ X] (x₀ : X) :
    (1 / 2 : ℝ) • ((√2)⁻¹ • (-x₀ + -x₀)) = -((√2)⁻¹ • x₀) := by
  rw [show -x₀ + -x₀ = -((2 : ℝ) • x₀) by rw [two_smul]; abel, smul_neg, smul_neg,
    smul_smul, smul_smul, show (1 / 2 : ℝ) * (√2)⁻¹ * 2 = (√2)⁻¹ by ring]

private lemma half_smul_inv_sqrt2_self {X : Type*} [AddCommGroup X] [Module ℝ X] (x₀ : X) :
    (1 / 2 : ℝ) • ((√2)⁻¹ • (x₀ + x₀)) = (√2)⁻¹ • x₀ := by
  rw [show x₀ + x₀ = (2 : ℝ) • x₀ by rw [two_smul], smul_smul, smul_smul,
    show (1 / 2 : ℝ) * (√2)⁻¹ * 2 = (√2)⁻¹ by ring]

end Helpers

/-! ### Case (i): `x₀ ≠ y₀, x₀ ≠ -y₀` -/

/-- Exact projection formula onto $C_\alpha$ when $x_0 \neq \pm y_0$, for any root
`lam ∈ (-1, 1)` of `quinticFun`. -/
theorem hyperParaboloid_nearestPts_case1_eq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {x₀ y₀ : X}
    (hplus : x₀ ≠ y₀) (hminus : x₀ ≠ -y₀) {γ₀ lam : ℝ} (hlam : lam ∈ Set.Ioo (-1 : ℝ) 1)
    (hroot : quinticFun α β (2 * ⟪x₀, y₀⟫) (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) γ₀ lam = 0) :
    VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) ⟨x₀, y₀, γ₀⟩ =
      {⟨(1 - lam ^ 2)⁻¹ • (x₀ - lam • y₀), (1 - lam ^ 2)⁻¹ • (y₀ - lam • x₀),
        γ₀ + lam * α / β ^ 2⟩} := by
  have hu₀ : (√2)⁻¹ • (x₀ + y₀) ≠ 0 := by
    intro h
    have hsum := (smul_eq_zero.mp h).resolve_left inv_sqrt2_ne_zero
    exact hminus (eq_neg_of_add_eq_zero_left hsum)
  have hv₀ : (√2)⁻¹ • (-x₀ + y₀) ≠ 0 := by
    intro h
    have hdiff := (smul_eq_zero.mp h).resolve_left inv_sqrt2_ne_zero
    exact hplus (sub_eq_zero.mp (by rw [sub_eq_neg_add]; exact hdiff)).symm
  rw [← rotOp_symm_norm_sq_sub x₀ y₀, ← rotOp_symm_norm_sq_add x₀ y₀] at hroot
  rw [nearestPts_hyperParaboloid_eq_rotOp_image, rotOp_symm_apply]
  dsimp only
  rw [stdHyperParaboloid_nearestPts_case1_eq hα hu₀ hv₀ hlam hroot, Set.image_singleton,
    rotOp_case1_vec hβ x₀ y₀ γ₀ lam α hlam]

/-- When $x_0 \neq \pm y_0$, there exists a unique `lam ∈ (-1, 1)` solving `quinticFun`, and
`nearestPts (hyperParaboloid X hβ α) ⟨x₀, y₀, γ₀⟩` is the corresponding singleton. -/
theorem hyperParaboloid_nearestPts_case1 {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {x₀ y₀ : X}
    (hplus : x₀ ≠ y₀) (hminus : x₀ ≠ -y₀) (γ₀ : ℝ) :
    ∃! lam ∈ Set.Ioo (-1 : ℝ) 1,
      quinticFun α β (2 * ⟪x₀, y₀⟫) (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) γ₀ lam = 0 ∧
        VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) ⟨x₀, y₀, γ₀⟩ =
          {⟨(1 - lam ^ 2)⁻¹ • (x₀ - lam • y₀), (1 - lam ^ 2)⁻¹ • (y₀ - lam • x₀),
            γ₀ + lam * α / β ^ 2⟩} := by
  have hu₀ : (√2)⁻¹ • (x₀ + y₀) ≠ 0 := by
    intro h
    have hsum := (smul_eq_zero.mp h).resolve_left inv_sqrt2_ne_zero
    exact hminus (eq_neg_of_add_eq_zero_left hsum)
  have hv₀ : (√2)⁻¹ • (-x₀ + y₀) ≠ 0 := by
    intro h
    have hdiff := (smul_eq_zero.mp h).resolve_left inv_sqrt2_ne_zero
    exact hplus (sub_eq_zero.mp (by rw [sub_eq_neg_add]; exact hdiff)).symm
  obtain ⟨lam, ⟨hlam, hroot, _⟩, huniq⟩ :=
    stdHyperParaboloid_nearestPts_case1 (hβ := hβ) hα hu₀ hv₀ γ₀
  rw [rotOp_symm_norm_sq_sub, rotOp_symm_norm_sq_add] at hroot
  refine ⟨lam, ⟨hlam, hroot, hyperParaboloid_nearestPts_case1_eq hα hplus hminus hlam hroot⟩, ?_⟩
  intro mu ⟨hmu, hmu_root, _⟩
  rw [← rotOp_symm_norm_sq_sub x₀ y₀, ← rotOp_symm_norm_sq_add x₀ y₀] at hmu_root
  exact huniq mu ⟨hmu, hmu_root, stdHyperParaboloid_nearestPts_case1_eq hα hu₀ hv₀ hmu hmu_root⟩

/-! ### Case (ii): `y₀ = -x₀, x₀ ≠ 0` -/

/-- Exact projection formula onto $C_\alpha$ when $y_0 = -x_0 \neq 0$, for any root
`lam ∈ (-1, 1)` of `cubicFun₁`. -/
theorem hyperParaboloid_nearestPts_case2a_eq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {x₀ : X}
    (hx₀ : x₀ ≠ 0) {γ₀ lam : ℝ} (hlam : lam ∈ Set.Ioo (-1 : ℝ) 1)
    (hroot : cubicFun₁ α β (2 * ‖x₀‖ ^ 2) γ₀ lam = 0) :
    VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) ⟨x₀, -x₀, γ₀⟩ =
      {⟨(1 - lam)⁻¹ • x₀, (1 - lam)⁻¹ • (-x₀), γ₀ + lam * α / β ^ 2⟩} := by
  have hv₀ : (√2)⁻¹ • (-x₀ + -x₀) ≠ 0 := by
    intro h
    have h2 := (smul_eq_zero.mp h).resolve_left inv_sqrt2_ne_zero
    rw [show -x₀ + -x₀ = (-2 : ℝ) • x₀ by rw [neg_smul, two_smul]; abel] at h2
    exact hx₀ ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  rw [← rotOp_symm_norm_sq_neg_self x₀] at hroot
  rw [nearestPts_hyperParaboloid_eq_rotOp_image, rotOp_symm_apply]
  dsimp only
  rw [add_neg_cancel, smul_zero,
    stdHyperParaboloid_nearestPts_case2a_eq hα hv₀ hlam hroot, Set.image_singleton,
    rotOp_case2a_vec hβ x₀ γ₀ lam α]

/-- When $y_0 = -x_0 \neq 0$ and $\alpha(\gamma_0 - \alpha/\beta^2) < -\|x_0\|^2/4$, there exists
a unique `lam ∈ (-1, 1)` solving `cubicFun₁`, and
`nearestPts (hyperParaboloid X hβ α) ⟨x₀, -x₀, γ₀⟩` is the corresponding singleton. -/
theorem hyperParaboloid_nearestPts_case2a {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {x₀ : X}
    (hx₀ : x₀ ≠ 0) {γ₀ : ℝ} (hcrit : α * (γ₀ - α / β ^ 2) < -(‖x₀‖ ^ 2 / 4)) :
    ∃! lam ∈ Set.Ioo (-1 : ℝ) 1,
      cubicFun₁ α β (2 * ‖x₀‖ ^ 2) γ₀ lam = 0 ∧
        VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) ⟨x₀, -x₀, γ₀⟩ =
          {⟨(1 - lam)⁻¹ • x₀, (1 - lam)⁻¹ • (-x₀), γ₀ + lam * α / β ^ 2⟩} := by
  have hv₀ : (√2)⁻¹ • (-x₀ + -x₀) ≠ 0 := by
    intro h
    have h2 := (smul_eq_zero.mp h).resolve_left inv_sqrt2_ne_zero
    rw [show -x₀ + -x₀ = (-2 : ℝ) • x₀ by rw [neg_smul, two_smul]; abel] at h2
    exact hx₀ ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  have hcrit' : α * (γ₀ - α / β ^ 2) < -(‖(√2)⁻¹ • (-x₀ + -x₀)‖ ^ 2 / 8) := by
    rw [rotOp_symm_norm_sq_neg_self]; linarith
  obtain ⟨lam, ⟨hlam, hroot, _⟩, huniq⟩ :=
    stdHyperParaboloid_nearestPts_case2a (hβ := hβ) hα hv₀ hcrit'
  rw [rotOp_symm_norm_sq_neg_self] at hroot
  refine ⟨lam, ⟨hlam, hroot, hyperParaboloid_nearestPts_case2a_eq hα hx₀ hlam hroot⟩, ?_⟩
  intro mu ⟨hmu, hmu_root, _⟩
  rw [← rotOp_symm_norm_sq_neg_self x₀] at hmu_root
  exact huniq mu ⟨hmu, hmu_root, stdHyperParaboloid_nearestPts_case2a_eq hα hv₀ hmu hmu_root⟩

/-- Explicit sphere description of `nearestPts (hyperParaboloid X hβ α) ⟨x₀, -x₀, γ₀⟩` when
$y_0 = -x_0 \neq 0$ and $-\|x_0\|^2/4 \le \alpha(\gamma_0 - \alpha/\beta^2)$. -/
theorem hyperParaboloid_nearestPts_case2b {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {x₀ : X}
    (hx₀ : x₀ ≠ 0) {γ₀ : ℝ} (hcrit : -(‖x₀‖ ^ 2 / 4) ≤ α * (γ₀ - α / β ^ 2)) :
    VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) ⟨x₀, -x₀, γ₀⟩ =
      {z : BetaSpace X hβ |
        ∃ u : X, ‖u‖ = √(2 * α * (γ₀ - α / β ^ 2) + ‖x₀‖ ^ 2 / 2) ∧
          z = ⟨(1 / 2 : ℝ) • x₀ + (√2)⁻¹ • u, -((1 / 2 : ℝ) • x₀) + (√2)⁻¹ • u,
            γ₀ - α / β ^ 2⟩} := by
  let v₀ : X := (√2)⁻¹ • (-x₀ + -x₀)
  have hv₀ : v₀ ≠ 0 := by
    intro h
    have h2 := (smul_eq_zero.mp h).resolve_left inv_sqrt2_ne_zero
    rw [show -x₀ + -x₀ = (-2 : ℝ) • x₀ by rw [neg_smul, two_smul]; abel] at h2
    exact hx₀ ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  have hcrit' : -(‖v₀‖ ^ 2 / 8) ≤ α * (γ₀ - α / β ^ 2) := by
    dsimp [v₀]; rw [rotOp_symm_norm_sq_neg_self]; linarith
  have hrad : 2 * α * (γ₀ - α / β ^ 2) + ‖v₀‖ ^ 2 / 4 =
      2 * α * (γ₀ - α / β ^ 2) + ‖x₀‖ ^ 2 / 2 := by
    dsimp [v₀]; rw [rotOp_symm_norm_sq_neg_self]; ring
  rw [nearestPts_hyperParaboloid_eq_rotOp_image, rotOp_symm_apply]
  dsimp only
  rw [add_neg_cancel, smul_zero, stdHyperParaboloid_nearestPts_case2b hα hv₀ hcrit']
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨hwx, hwy, hwγ⟩, rfl⟩
    refine ⟨w.x, ?_, ?_⟩
    · rwa [← hrad]
    · rw [rotOp_apply]
      ext <;> dsimp only
      · rw [hwy, half_smul_inv_sqrt2_neg_self, sub_neg_eq_add, smul_add, smul_smul,
          inv_sqrt2_mul_self, add_comm]
      · rw [hwy, half_smul_inv_sqrt2_neg_self, smul_add, smul_neg, smul_smul,
          inv_sqrt2_mul_self, add_comm]
      · exact hwγ
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨u, (1 / 2 : ℝ) • v₀, γ₀ - α / β ^ 2⟩, ⟨?_, rfl, rfl⟩, ?_⟩
    · change ‖u‖ = _
      rwa [hrad]
    · rw [rotOp_apply]
      ext <;> dsimp only
      · rw [half_smul_inv_sqrt2_neg_self, sub_neg_eq_add, smul_add, smul_smul,
          inv_sqrt2_mul_self, add_comm]
      · rw [half_smul_inv_sqrt2_neg_self, smul_add, smul_neg, smul_smul,
          inv_sqrt2_mul_self, add_comm]

/-- Singleton criterion for `nearestPts (hyperParaboloid X hβ α) ⟨x₀, -x₀, γ₀⟩` when
$y_0 = -x_0 \neq 0$ and $-\|x_0\|^2/4 \le \alpha(\gamma_0 - \alpha/\beta^2)$. -/
theorem hyperParaboloid_nearestPts_case2b_subsingleton_iff {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β}
    {x₀ : X} (hx₀ : x₀ ≠ 0) {γ₀ : ℝ} (hcrit : -(‖x₀‖ ^ 2 / 4) ≤ α * (γ₀ - α / β ^ 2)) :
    (VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) ⟨x₀, -x₀, γ₀⟩).Subsingleton ↔
      α * (γ₀ - α / β ^ 2) = -(‖x₀‖ ^ 2 / 4) := by
  let v₀ : X := (√2)⁻¹ • (-x₀ + -x₀)
  have hv₀ : v₀ ≠ 0 := by
    intro h
    have h2 := (smul_eq_zero.mp h).resolve_left inv_sqrt2_ne_zero
    rw [show -x₀ + -x₀ = (-2 : ℝ) • x₀ by rw [neg_smul, two_smul]; abel] at h2
    exact hx₀ ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  have hcrit' : -(‖v₀‖ ^ 2 / 8) ≤ α * (γ₀ - α / β ^ 2) := by
    dsimp [v₀]; rw [rotOp_symm_norm_sq_neg_self]; linarith
  rw [nearestPts_hyperParaboloid_eq_rotOp_image,
    (rotOp X hβ).injective.subsingleton_image_iff, rotOp_symm_apply]
  dsimp only
  rw [add_neg_cancel, smul_zero,
    stdHyperParaboloid_nearestPts_case2b_subsingleton_iff hα hv₀ hcrit']
  dsimp [v₀]; rw [rotOp_symm_norm_sq_neg_self]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Case (iii): `y₀ = x₀, x₀ ≠ 0` -/

/-- Exact projection formula onto $C_\alpha$ when $y_0 = x_0 \neq 0$, for any root
`lam ∈ (-1, 1)` of `cubicFun₂`. -/
theorem hyperParaboloid_nearestPts_case3a_eq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {x₀ : X}
    (hx₀ : x₀ ≠ 0) {γ₀ lam : ℝ} (hlam : lam ∈ Set.Ioo (-1 : ℝ) 1)
    (hroot : cubicFun₂ α β (2 * ‖x₀‖ ^ 2) γ₀ lam = 0) :
    VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) ⟨x₀, x₀, γ₀⟩ =
      {⟨(1 + lam)⁻¹ • x₀, (1 + lam)⁻¹ • x₀, γ₀ + lam * α / β ^ 2⟩} := by
  have hu₀ : (√2)⁻¹ • (x₀ + x₀) ≠ 0 := by
    intro h
    have h2 := (smul_eq_zero.mp h).resolve_left inv_sqrt2_ne_zero
    rw [show x₀ + x₀ = (2 : ℝ) • x₀ by rw [two_smul]] at h2
    exact hx₀ ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  rw [← rotOp_symm_norm_sq_self x₀] at hroot
  rw [nearestPts_hyperParaboloid_eq_rotOp_image, rotOp_symm_apply]
  dsimp only
  rw [neg_add_cancel, smul_zero,
    stdHyperParaboloid_nearestPts_case3a_eq hα hu₀ hlam hroot, Set.image_singleton,
    rotOp_case3a_vec hβ x₀ γ₀ lam α]

/-- When $y_0 = x_0 \neq 0$ and $\|x_0\|^2/4 < \alpha(\gamma_0 + \alpha/\beta^2)$, there exists a
unique `lam ∈ (-1, 1)` solving `cubicFun₂`, and
`nearestPts (hyperParaboloid X hβ α) ⟨x₀, x₀, γ₀⟩` is the corresponding singleton. -/
theorem hyperParaboloid_nearestPts_case3a {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {x₀ : X}
    (hx₀ : x₀ ≠ 0) {γ₀ : ℝ} (hcrit : ‖x₀‖ ^ 2 / 4 < α * (γ₀ + α / β ^ 2)) :
    ∃! lam ∈ Set.Ioo (-1 : ℝ) 1,
      cubicFun₂ α β (2 * ‖x₀‖ ^ 2) γ₀ lam = 0 ∧
        VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) ⟨x₀, x₀, γ₀⟩ =
          {⟨(1 + lam)⁻¹ • x₀, (1 + lam)⁻¹ • x₀, γ₀ + lam * α / β ^ 2⟩} := by
  have hu₀ : (√2)⁻¹ • (x₀ + x₀) ≠ 0 := by
    intro h
    have h2 := (smul_eq_zero.mp h).resolve_left inv_sqrt2_ne_zero
    rw [show x₀ + x₀ = (2 : ℝ) • x₀ by rw [two_smul]] at h2
    exact hx₀ ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hcrit' : ‖(√2)⁻¹ • (x₀ + x₀)‖ ^ 2 / 8 < α * (γ₀ + α / β ^ 2) := by
    rw [rotOp_symm_norm_sq_self]; linarith
  obtain ⟨lam, ⟨hlam, hroot, _⟩, huniq⟩ :=
    stdHyperParaboloid_nearestPts_case3a (hβ := hβ) hα hu₀ hcrit'
  rw [rotOp_symm_norm_sq_self] at hroot
  refine ⟨lam, ⟨hlam, hroot, hyperParaboloid_nearestPts_case3a_eq hα hx₀ hlam hroot⟩, ?_⟩
  intro mu ⟨hmu, hmu_root, _⟩
  rw [← rotOp_symm_norm_sq_self x₀] at hmu_root
  exact huniq mu ⟨hmu, hmu_root, stdHyperParaboloid_nearestPts_case3a_eq hα hu₀ hmu hmu_root⟩

/-- Explicit sphere description of `nearestPts (hyperParaboloid X hβ α) ⟨x₀, x₀, γ₀⟩` when
$y_0 = x_0 \neq 0$ and $\alpha(\gamma_0 + \alpha/\beta^2) \le \|x_0\|^2/4$. -/
theorem hyperParaboloid_nearestPts_case3b {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {x₀ : X}
    (hx₀ : x₀ ≠ 0) {γ₀ : ℝ} (hcrit : α * (γ₀ + α / β ^ 2) ≤ ‖x₀‖ ^ 2 / 4) :
    VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) ⟨x₀, x₀, γ₀⟩ =
      {z : BetaSpace X hβ |
        ∃ v : X, ‖v‖ = √(-2 * α * (γ₀ + α / β ^ 2) + ‖x₀‖ ^ 2 / 2) ∧
          z = ⟨(1 / 2 : ℝ) • x₀ - (√2)⁻¹ • v, (1 / 2 : ℝ) • x₀ + (√2)⁻¹ • v,
            γ₀ + α / β ^ 2⟩} := by
  let u₀ : X := (√2)⁻¹ • (x₀ + x₀)
  have hu₀ : u₀ ≠ 0 := by
    intro h
    have h2 := (smul_eq_zero.mp h).resolve_left inv_sqrt2_ne_zero
    rw [show x₀ + x₀ = (2 : ℝ) • x₀ by rw [two_smul]] at h2
    exact hx₀ ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hcrit' : α * (γ₀ + α / β ^ 2) ≤ ‖u₀‖ ^ 2 / 8 := by
    dsimp [u₀]; rw [rotOp_symm_norm_sq_self]; linarith
  have hrad : -2 * α * (γ₀ + α / β ^ 2) + ‖u₀‖ ^ 2 / 4 =
      -2 * α * (γ₀ + α / β ^ 2) + ‖x₀‖ ^ 2 / 2 := by
    dsimp [u₀]; rw [rotOp_symm_norm_sq_self]; ring
  rw [nearestPts_hyperParaboloid_eq_rotOp_image, rotOp_symm_apply]
  dsimp only
  rw [neg_add_cancel, smul_zero, stdHyperParaboloid_nearestPts_case3b hα hu₀ hcrit']
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨hwx, hwy, hwγ⟩, rfl⟩
    refine ⟨w.y, ?_, ?_⟩
    · rwa [← hrad]
    · rw [rotOp_apply]
      ext <;> dsimp only
      · rw [hwx, half_smul_inv_sqrt2_self, smul_sub, smul_smul, inv_sqrt2_mul_self]
      · rw [hwx, half_smul_inv_sqrt2_self, smul_add, smul_smul, inv_sqrt2_mul_self]
      · exact hwγ
  · rintro ⟨v, hv, rfl⟩
    refine ⟨⟨(1 / 2 : ℝ) • u₀, v, γ₀ + α / β ^ 2⟩, ⟨rfl, ?_, rfl⟩, ?_⟩
    · change ‖v‖ = _
      rwa [hrad]
    · rw [rotOp_apply]
      ext <;> dsimp only
      · rw [half_smul_inv_sqrt2_self, smul_sub, smul_smul, inv_sqrt2_mul_self]
      · rw [half_smul_inv_sqrt2_self, smul_add, smul_smul, inv_sqrt2_mul_self]

/-- Singleton criterion for `nearestPts (hyperParaboloid X hβ α) ⟨x₀, x₀, γ₀⟩` when
$y_0 = x_0 \neq 0$ and $\alpha(\gamma_0 + \alpha/\beta^2) \le \|x_0\|^2/4$. -/
theorem hyperParaboloid_nearestPts_case3b_subsingleton_iff {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β}
    {x₀ : X} (hx₀ : x₀ ≠ 0) {γ₀ : ℝ} (hcrit : α * (γ₀ + α / β ^ 2) ≤ ‖x₀‖ ^ 2 / 4) :
    (VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) ⟨x₀, x₀, γ₀⟩).Subsingleton ↔
      α * (γ₀ + α / β ^ 2) = ‖x₀‖ ^ 2 / 4 := by
  let u₀ : X := (√2)⁻¹ • (x₀ + x₀)
  have hu₀ : u₀ ≠ 0 := by
    intro h
    have h2 := (smul_eq_zero.mp h).resolve_left inv_sqrt2_ne_zero
    rw [show x₀ + x₀ = (2 : ℝ) • x₀ by rw [two_smul]] at h2
    exact hx₀ ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hcrit' : α * (γ₀ + α / β ^ 2) ≤ ‖u₀‖ ^ 2 / 8 := by
    dsimp [u₀]; rw [rotOp_symm_norm_sq_self]; linarith
  rw [nearestPts_hyperParaboloid_eq_rotOp_image,
    (rotOp X hβ).injective.subsingleton_image_iff, rotOp_symm_apply]
  dsimp only
  rw [neg_add_cancel, smul_zero,
    stdHyperParaboloid_nearestPts_case3b_subsingleton_iff hα hu₀ hcrit']
  dsimp [u₀]; rw [rotOp_symm_norm_sq_self]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Case (iv): `x₀ = 0, y₀ = 0` -/

/-- Explicit non-singleton sphere description of
`nearestPts (hyperParaboloid X hβ α) ⟨0, 0, γ₀⟩` when $\alpha^2/\beta^2 < \alpha\gamma_0$ in a
nontrivial inner product space. -/
theorem hyperParaboloid_nearestPts_case4a {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {γ₀ : ℝ}
    (hcrit : α ^ 2 / β ^ 2 < α * γ₀) :
    VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) ⟨0, 0, γ₀⟩ =
      {z : BetaSpace X hβ |
        ∃ u : X, ‖u‖ = √(2 * α * (γ₀ - α / β ^ 2)) ∧
          z = ⟨(√2)⁻¹ • u, (√2)⁻¹ • u, γ₀ - α / β ^ 2⟩} ∧
      ¬ (VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) ⟨0, 0, γ₀⟩).Subsingleton := by
  obtain ⟨heq', hns'⟩ := stdHyperParaboloid_nearestPts_case4a (X := X) (hβ := hβ) hα hcrit
  have hsymm : (rotOp X hβ).symm ⟨0, 0, γ₀⟩ = ⟨0, 0, γ₀⟩ := by
    rw [rotOp_symm_apply]; ext <;> simp
  refine ⟨?_, ?_⟩
  · rw [nearestPts_hyperParaboloid_eq_rotOp_image, hsymm, heq']
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨hwx, hwy, hwγ⟩, rfl⟩
      refine ⟨w.x, hwx, ?_⟩
      rw [rotOp_apply]
      ext <;> dsimp only
      · rw [hwy, sub_zero]
      · rw [hwy, add_zero]
      · exact hwγ
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨u, 0, γ₀ - α / β ^ 2⟩, ⟨hu, rfl, rfl⟩, ?_⟩
      rw [rotOp_apply]
      ext <;> simp
  · rw [nearestPts_hyperParaboloid_eq_rotOp_image,
      (rotOp X hβ).injective.subsingleton_image_iff, hsymm]
    exact hns'

/-- Singleton projection `{0}` onto $C_\alpha$ from `(0, 0, γ₀)` when
$|\alpha \gamma_0| \le \alpha^2 / \beta^2$, valid for every inner product space `X` without
requiring `[Nontrivial X]`. -/
theorem hyperParaboloid_nearestPts_case4b {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {γ₀ : ℝ}
    (hcrit : |α * γ₀| ≤ α ^ 2 / β ^ 2) :
    VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) ⟨0, 0, γ₀⟩ = {0} := by
  have hsymm : (rotOp X hβ).symm ⟨0, 0, γ₀⟩ = ⟨0, 0, γ₀⟩ := by
    rw [rotOp_symm_apply]; ext <;> simp
  rw [nearestPts_hyperParaboloid_eq_rotOp_image, hsymm,
    stdHyperParaboloid_nearestPts_case4b hα hcrit, Set.image_singleton, map_zero]

/-- Explicit non-singleton sphere description of
`nearestPts (hyperParaboloid X hβ α) ⟨0, 0, γ₀⟩` when $\alpha\gamma_0 < -\alpha^2/\beta^2$ in a
nontrivial inner product space. -/
theorem hyperParaboloid_nearestPts_case4c {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {γ₀ : ℝ}
    (hcrit : α * γ₀ < -(α ^ 2 / β ^ 2)) :
    VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) ⟨0, 0, γ₀⟩ =
      {z : BetaSpace X hβ |
        ∃ v : X, ‖v‖ = √(-2 * α * (γ₀ + α / β ^ 2)) ∧
          z = ⟨-((√2)⁻¹ • v), (√2)⁻¹ • v, γ₀ + α / β ^ 2⟩} ∧
      ¬ (VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) ⟨0, 0, γ₀⟩).Subsingleton := by
  obtain ⟨heq', hns'⟩ := stdHyperParaboloid_nearestPts_case4c (X := X) (hβ := hβ) hα hcrit
  have hsymm : (rotOp X hβ).symm ⟨0, 0, γ₀⟩ = ⟨0, 0, γ₀⟩ := by
    rw [rotOp_symm_apply]; ext <;> simp
  refine ⟨?_, ?_⟩
  · rw [nearestPts_hyperParaboloid_eq_rotOp_image, hsymm, heq']
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨hwx, hwy, hwγ⟩, rfl⟩
      refine ⟨w.y, hwy, ?_⟩
      rw [rotOp_apply]
      ext <;> dsimp only
      · rw [hwx, zero_sub, smul_neg]
      · rw [hwx, zero_add]
      · exact hwγ
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨0, v, γ₀ + α / β ^ 2⟩, ⟨rfl, hv, rfl⟩, ?_⟩
      rw [rotOp_apply]
      ext <;> simp
  · rw [nearestPts_hyperParaboloid_eq_rotOp_image,
      (rotOp X hβ).injective.subsingleton_image_iff, hsymm]
    exact hns'

/-! ### Unified Theorem 4.1 -/

/-- Complete four-case characterization of `VariationalAnalysis.nearestPts` onto the rectangular
hyperbolic paraboloid $C_\alpha$ in a nontrivial inner product space. -/
theorem theorem4_1_hyperParaboloid_nearestPts {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β}
    (z₀ : BetaSpace X hβ) :
    (z₀.x ≠ z₀.y → z₀.x ≠ -z₀.y →
      ∃! lam ∈ Set.Ioo (-1 : ℝ) 1,
        quinticFun α β (2 * ⟪z₀.x, z₀.y⟫) (‖z₀.x‖ ^ 2 + ‖z₀.y‖ ^ 2) z₀.γ lam = 0 ∧
          VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) z₀ =
            {⟨(1 - lam ^ 2)⁻¹ • (z₀.x - lam • z₀.y),
              (1 - lam ^ 2)⁻¹ • (z₀.y - lam • z₀.x), z₀.γ + lam * α / β ^ 2⟩}) ∧
    (z₀.y = -z₀.x → z₀.x ≠ 0 →
      (α * (z₀.γ - α / β ^ 2) < -(‖z₀.x‖ ^ 2 / 4) →
        ∃! lam ∈ Set.Ioo (-1 : ℝ) 1,
          cubicFun₁ α β (2 * ‖z₀.x‖ ^ 2) z₀.γ lam = 0 ∧
            VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) z₀ =
              {⟨(1 - lam)⁻¹ • z₀.x, (1 - lam)⁻¹ • (-z₀.x), z₀.γ + lam * α / β ^ 2⟩}) ∧
      (-(‖z₀.x‖ ^ 2 / 4) ≤ α * (z₀.γ - α / β ^ 2) →
        VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) z₀ =
          {z : BetaSpace X hβ |
            ∃ u : X, ‖u‖ = √(2 * α * (z₀.γ - α / β ^ 2) + ‖z₀.x‖ ^ 2 / 2) ∧
              z = ⟨(1 / 2 : ℝ) • z₀.x + (√2)⁻¹ • u, -((1 / 2 : ℝ) • z₀.x) + (√2)⁻¹ • u,
                z₀.γ - α / β ^ 2⟩} ∧
        ((VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) z₀).Subsingleton ↔
          α * (z₀.γ - α / β ^ 2) = -(‖z₀.x‖ ^ 2 / 4)))) ∧
    (z₀.y = z₀.x → z₀.x ≠ 0 →
      (‖z₀.x‖ ^ 2 / 4 < α * (z₀.γ + α / β ^ 2) →
        ∃! lam ∈ Set.Ioo (-1 : ℝ) 1,
          cubicFun₂ α β (2 * ‖z₀.x‖ ^ 2) z₀.γ lam = 0 ∧
            VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) z₀ =
              {⟨(1 + lam)⁻¹ • z₀.x, (1 + lam)⁻¹ • z₀.x, z₀.γ + lam * α / β ^ 2⟩}) ∧
      (α * (z₀.γ + α / β ^ 2) ≤ ‖z₀.x‖ ^ 2 / 4 →
        VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) z₀ =
          {z : BetaSpace X hβ |
            ∃ v : X, ‖v‖ = √(-2 * α * (z₀.γ + α / β ^ 2) + ‖z₀.x‖ ^ 2 / 2) ∧
              z = ⟨(1 / 2 : ℝ) • z₀.x - (√2)⁻¹ • v, (1 / 2 : ℝ) • z₀.x + (√2)⁻¹ • v,
                z₀.γ + α / β ^ 2⟩} ∧
        ((VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) z₀).Subsingleton ↔
          α * (z₀.γ + α / β ^ 2) = ‖z₀.x‖ ^ 2 / 4))) ∧
    (z₀.x = 0 → z₀.y = 0 →
      (α ^ 2 / β ^ 2 < α * z₀.γ →
        VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) z₀ =
          {z : BetaSpace X hβ |
            ∃ u : X, ‖u‖ = √(2 * α * (z₀.γ - α / β ^ 2)) ∧
              z = ⟨(√2)⁻¹ • u, (√2)⁻¹ • u, z₀.γ - α / β ^ 2⟩} ∧
          ¬ (VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) z₀).Subsingleton) ∧
      (|α * z₀.γ| ≤ α ^ 2 / β ^ 2 →
        VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) z₀ = {0}) ∧
      (α * z₀.γ < -(α ^ 2 / β ^ 2) →
        VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) z₀ =
          {z : BetaSpace X hβ |
            ∃ v : X, ‖v‖ = √(-2 * α * (z₀.γ + α / β ^ 2)) ∧
              z = ⟨-((√2)⁻¹ • v), (√2)⁻¹ • v, z₀.γ + α / β ^ 2⟩} ∧
          ¬ (VariationalAnalysis.nearestPts (hyperParaboloid X hβ α) z₀).Subsingleton)) := by
  rcases z₀ with ⟨x₀, y₀, γ₀⟩
  refine ⟨fun hplus hminus ↦ hyperParaboloid_nearestPts_case1 hα hplus hminus γ₀,
    fun hy hx₀ ↦ ?_, fun hy hx₀ ↦ ?_, fun hx₀ hy₀ ↦ ?_⟩
  · dsimp only at hy hx₀ ⊢
    subst hy
    exact ⟨fun h ↦ hyperParaboloid_nearestPts_case2a hα hx₀ h,
      fun h ↦ ⟨hyperParaboloid_nearestPts_case2b hα hx₀ h,
        hyperParaboloid_nearestPts_case2b_subsingleton_iff hα hx₀ h⟩⟩
  · dsimp only at hy hx₀ ⊢
    subst hy
    exact ⟨fun h ↦ hyperParaboloid_nearestPts_case3a hα hx₀ h,
      fun h ↦ ⟨hyperParaboloid_nearestPts_case3b hα hx₀ h,
        hyperParaboloid_nearestPts_case3b_subsingleton_iff hα hx₀ h⟩⟩
  · dsimp only at hx₀ hy₀ ⊢
    subst hx₀ hy₀
    exact ⟨fun h ↦ hyperParaboloid_nearestPts_case4a hα h,
      fun h ↦ hyperParaboloid_nearestPts_case4b hα h,
      fun h ↦ hyperParaboloid_nearestPts_case4c hα h⟩

end Papers.arxiv_2206_04878
