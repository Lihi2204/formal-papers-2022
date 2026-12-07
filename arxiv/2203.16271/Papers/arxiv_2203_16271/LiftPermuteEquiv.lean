module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, and Tao Zhang, "Alternating
   direction method of multipliers for convex programming: a lift-and-permute scheme",
   arXiv:2203.16271 (v1), https://arxiv.org/abs/2203.16271. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16271.LiftPermute

/-!
# Lift-and-Permute ADMM, BALM, DP-BALM & Compact Dual ADMM Equivalences (`arXiv:2203.16271v1`)

Formalization of Sections 3.1 and 3.2 of Shiru Li, Yong Xia, and Tao Zhang, *Alternating direction
method of multipliers for convex programming: a lift-and-permute scheme* (`arXiv:2203.16271v1`),
under standard Lean axioms:

- **Section 3.1 (Orders 1–4 and equivalences with Balanced ALM and Dual-Primal Balanced ALM)**:
  - Order 1 (`{u - x̄ - v - λ - ȳ}`, Algorithm 1): `IsAlgo1Step`, variational equivalence
    `isAlgo1Step_iff_var`, multiplier identities `algo1_yBar_eq_b`,
    `algo1_v_eq_lam_of_yBar_eq_b`, unconditional $k \ge 1$ trajectory identities
    `algo1_traj_yBar_eq_b` / `algo1_traj_v_eq_lam` (Lemma 1), and equivalences
    `algo1_equiv_balm` / `algo1_traj_balmStep` (Theorem 3) with `IsBalmStep` (Eq. (1)).
  - Order 2 (`{u - v - λ - x̄ - ȳ}`, Algorithm 2): `IsAlgo2Step`, `isAlgo2Step_iff_var`,
    `algo2_yBar_eq_b`, `algo2_v_eq_lam_of_yBar_eq_b`, unconditional $k \ge 1$ trajectory
    identities `algo2_traj_yBar_eq_b` / `algo2_traj_v_eq_lam` (Lemma 2), and equivalences
    `algo2_equiv_dpBalm` / `algo2_traj_dpBalmStep` (Theorem 4) with `IsDpBalmStep` (Eq. (4)).
  - Order 3 (`{u - x̄ - λ - v - ȳ}`, Algorithm 3): `IsAlgo4Step`,
    `isAlgo4Step_iff_var`, and bidirectional equivalence `algo4_equiv_balm` (Theorem 5)
    with `IsBalmStep`.
  - Order 4 (`{u - λ - v - x̄ - ȳ}`, Algorithm 4): `IsAlgo5Step`,
    `isAlgo5Step_iff_var`, and bidirectional equivalence `algo5_equiv_dpBalm` (Theorem 6)
    with `IsDpBalmStep`.
- **Section 3.2 (Compact dual proximal ADMM on Eq. (66))**:
  - Order $u - \bar{x} - \lambda$ (Algorithm 5): `IsDualProxAdmm12Step`,
    `isDualProxAdmm12Step_iff_var`, and equivalence `balm_equiv_dualProxAdmm12` (Corollary 1).
  - Order $u - \lambda - \bar{x}$ (Algorithm 6): `IsDualProxAdmm22Step`,
    `isDualProxAdmm22Step_iff_var`, and equivalence `dpBalm_equiv_dualProxAdmm22` (Corollary 2).
-/

public section

noncomputable section

open Matrix Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2203_16271

/-! ### Private EReal and quadratic optimality helpers -/

section PrivateHelpers

private lemma isMinOn_univ_add_coe_iff {E : Type*} (g : E → EReal) (c : ℝ) (x₀ : E) :
    IsMinOn (fun x ↦ g x + (c : EReal)) Set.univ x₀ ↔ IsMinOn g Set.univ x₀ := by
  simp only [isMinOn_univ_iff]
  refine forall_congr' fun x ↦ ?_; cases g x <;> cases g x₀ <;> simp [← EReal.coe_add]

private lemma isMinOn_univ_coe_iff {E : Type*} (g : E → ℝ) (x₀ : E) :
    IsMinOn (fun x ↦ ((g x : ℝ) : EReal)) Set.univ x₀ ↔ ∀ x, g x₀ ≤ g x := by
  simp only [isMinOn_univ_iff, EReal.coe_le_coe_iff]

private lemma forall_inner_add_quad_nonneg_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E) (Q : E → ℝ) (hQ_nonneg : ∀ d, 0 ≤ Q d)
    (hQ_smul : ∀ (t : ℝ) (d : E), Q (t • d) = t ^ 2 * Q d) :
    (∀ d : E, 0 ≤ ⟪d, g⟫_ℝ + Q d) ↔ g = 0 := by
  refine ⟨fun h ↦ ?_, fun hg d ↦ by rw [hg, inner_zero_right, zero_add]; exact hQ_nonneg d⟩
  by_contra hg
  have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hQg : 0 ≤ Q g := hQ_nonneg g
  set t : ℝ := ‖g‖ ^ 2 / (2 * (Q g + 1))
  have ht_pos : 0 < t := div_pos hg_pos (by linarith)
  have hspec := h (-t • g)
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hQ_smul] at hspec
  have ht_eq : 2 * (Q g + 1) * t = ‖g‖ ^ 2 := by
    dsimp only [t]; field_simp [(by linarith : 2 * (Q g + 1) ≠ 0)]
  have hmul : 2 * (Q g + 1) * (-t * ‖g‖ ^ 2 + (-t) ^ 2 * Q g) < 0 := by
    nlinarith [sq_pos_of_pos ht_pos]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * (Q g + 1) by linarith) hspec]

private lemma isMinOn_quad_v_iff {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (a : EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) (lam v' : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun v : EuclideanSpace ℝ (Fin m) ↦
        ⟪a, v⟫_ℝ + (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 + (β₂ / 2) * ‖v - lam‖ ^ 2)
        Set.univ v' ↔
      a + β₁ • A.toEuclideanLin u + β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin v') +
        β₂ • (v' - lam) = 0 := by
  simp only [isMinOn_univ_iff]
  set g : EuclideanSpace ℝ (Fin m) := a + β₁ • A.toEuclideanLin u +
    β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin v') + β₂ • (v' - lam)
  set Q : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun d ↦ (β₁ / 2) * ‖Aᵀ.toEuclideanLin d‖ ^ 2 + (β₂ / 2) * ‖d‖ ^ 2
  have hdiff : ∀ v : EuclideanSpace ℝ (Fin m),
      (⟪a, v⟫_ℝ + (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 + (β₂ / 2) * ‖v - lam‖ ^ 2) -
      (⟪a, v'⟫_ℝ + (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v'‖ ^ 2 + (β₂ / 2) * ‖v' - lam‖ ^ 2) =
      ⟪v - v', g⟫_ℝ + Q (v - v') := by
    intro v; set d : EuclideanSpace ℝ (Fin m) := v - v'
    have hv : v = v' + d := by dsimp only [d]; module
    have h1 : ⟪a, v⟫_ℝ - ⟪a, v'⟫_ℝ = ⟪d, a⟫_ℝ := by
      rw [hv, inner_add_right, real_inner_comm a d]; ring
    have hcross : ⟪u + Aᵀ.toEuclideanLin v', Aᵀ.toEuclideanLin d⟫_ℝ =
        ⟪d, A.toEuclideanLin u + A.toEuclideanLin (Aᵀ.toEuclideanLin v')⟫_ℝ := by
      rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, Matrix.transpose_transpose,
        map_add, real_inner_comm]
    have h3 : (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 -
        (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v'‖ ^ 2 =
        ⟪d, β₁ • A.toEuclideanLin u + β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin v')⟫_ℝ +
          (β₁ / 2) * ‖Aᵀ.toEuclideanLin d‖ ^ 2 := by
      rw [show u + Aᵀ.toEuclideanLin v = (u + Aᵀ.toEuclideanLin v') + Aᵀ.toEuclideanLin d by
          rw [hv, map_add]; module,
        norm_add_sq_real, hcross]
      simp only [inner_add_right, inner_smul_right]; ring
    have h4 : (β₂ / 2) * ‖v - lam‖ ^ 2 - (β₂ / 2) * ‖v' - lam‖ ^ 2 =
        ⟪d, β₂ • (v' - lam)⟫_ℝ + (β₂ / 2) * ‖d‖ ^ 2 := by
      rw [show v - lam = (v' - lam) + d by rw [hv]; module,
        norm_add_sq_real, inner_smul_right, real_inner_comm (v' - lam) d]; ring
    dsimp only [g, Q]; simp only [inner_add_right] at h3 ⊢; linarith
  have hiff : (∀ v,
      ⟪a, v'⟫_ℝ + (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v'‖ ^ 2 + (β₂ / 2) * ‖v' - lam‖ ^ 2 ≤
      ⟪a, v⟫_ℝ + (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 + (β₂ / 2) * ‖v - lam‖ ^ 2) ↔
      ∀ d : EuclideanSpace ℝ (Fin m), 0 ≤ ⟪d, g⟫_ℝ + Q d :=
    ⟨fun h d ↦ by have := h (v' + d); have hq := hdiff (v' + d); rw [add_sub_cancel_left] at hq
                  linarith,
     fun h v ↦ by have := h (v - v'); have hq := hdiff v; linarith⟩
  rw [hiff, forall_inner_add_quad_nonneg_iff g Q (fun d ↦ by dsimp only [Q]; positivity)
    (fun t d ↦ by dsimp only [Q]; rw [map_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs]; ring)]

end PrivateHelpers

/-! ### Section 3.1: Equivalences with Balanced ALM and Dual-Primal Balanced ALM -/

section Section31Equivalences

variable {n m : ℕ}

private lemma add5_assoc_25 {α : Type*} [AddCommSemigroup α] (a b c d e : α) :
    a + b + c + d + e = a + (b + e) + c + d := by
  rw [add_right_comm (a + b + c) d e, add_right_comm (a + b) c e, add_assoc a b e]

private lemma dualLift_sub_v_lam_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (u₁ x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (v₀ v₁ lam₀ lam₁ y₀ : EuclideanSpace ℝ (Fin m)) :
    (-(x₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₀)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) u₁ ∧
      A.toEuclideanLin x₁ + y₀ + β₁ • A.toEuclideanLin u₁ +
        β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin v₁) + β₂ • (v₁ - lam₀) = 0 ∧
      b - y₀ - β₂ • (v₁ - lam₁) = 0) ↔
    (IsMinOn (fun u' ↦ dualLiftLag f A b β₁ β₂ u' v₀ lam₀ x₀ y₀) Set.univ u₁ ∧
      IsMinOn (fun v' ↦ dualLiftLag f A b β₁ β₂ u₁ v' lam₀ x₁ y₀) Set.univ v₁ ∧
      IsMinOn (fun lam' ↦ dualLiftLag f A b β₁ β₂ u₁ v₁ lam' x₁ y₀) Set.univ lam₁) := by
  rw [isMinOn_dualLiftLag_u_iff hf A b hβ₁ v₀ lam₀ x₀ y₀ u₁]
  refine ⟨fun ⟨hu, hv, hlam⟩ ↦ ?_, fun ⟨hu, hv, hlam⟩ ↦ ?_⟩
  · have hfin := TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) hu
    exact ⟨hu, (isMinOn_dualLiftLag_v_iff hf A b hβ₁ hβ₂ hfin lam₀ x₁ y₀ v₁).mpr hv,
      (isMinOn_dualLiftLag_lam_iff hf A b β₁ hβ₂ hfin v₁ x₁ y₀ lam₁).mpr hlam⟩
  · have hfin := TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) hu
    exact ⟨hu, (isMinOn_dualLiftLag_v_iff hf A b hβ₁ hβ₂ hfin lam₀ x₁ y₀ v₁).mp hv,
      (isMinOn_dualLiftLag_lam_iff hf A b β₁ hβ₂ hfin v₁ x₁ y₀ lam₁).mp hlam⟩

private lemma dualLift_sub_lam_v_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (u₁ x₀ x₁ : EuclideanSpace ℝ (Fin n))
    (v₀ v₁ lam₀ lam₁ y₀ : EuclideanSpace ℝ (Fin m)) :
    (-(x₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₀)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) u₁ ∧
      b - y₀ - β₂ • (v₀ - lam₁) = 0 ∧
      A.toEuclideanLin x₁ + y₀ + β₁ • A.toEuclideanLin u₁ +
        β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin v₁) + β₂ • (v₁ - lam₁) = 0) ↔
    (IsMinOn (fun u' ↦ dualLiftLag f A b β₁ β₂ u' v₀ lam₀ x₀ y₀) Set.univ u₁ ∧
      IsMinOn (fun lam' ↦ dualLiftLag f A b β₁ β₂ u₁ v₀ lam' x₁ y₀) Set.univ lam₁ ∧
      IsMinOn (fun v' ↦ dualLiftLag f A b β₁ β₂ u₁ v' lam₁ x₁ y₀) Set.univ v₁) := by
  rw [isMinOn_dualLiftLag_u_iff hf A b hβ₁ v₀ lam₀ x₀ y₀ u₁]
  refine ⟨fun ⟨hu, hlam, hv⟩ ↦ ?_, fun ⟨hu, hlam, hv⟩ ↦ ?_⟩
  · have hfin := TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) hu
    exact ⟨hu, (isMinOn_dualLiftLag_lam_iff hf A b β₁ hβ₂ hfin v₀ x₁ y₀ lam₁).mpr hlam,
      (isMinOn_dualLiftLag_v_iff hf A b hβ₁ hβ₂ hfin lam₁ x₁ y₀ v₁).mpr hv⟩
  · have hfin := TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) hu
    exact ⟨hu, (isMinOn_dualLiftLag_lam_iff hf A b β₁ hβ₂ hfin v₀ x₁ y₀ lam₁).mp hlam,
      (isMinOn_dualLiftLag_v_iff hf A b hβ₁ hβ₂ hfin lam₁ x₁ y₀ v₁).mp hv⟩

private lemma eq_neg_r_smul_sub_add_transpose_of_xBarNext {r : ℝ} (hr : r ≠ 0)
    (A : Matrix (Fin m) (Fin n) ℝ) (uNext xBar xBarNext : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m))
    (hxBar : xBarNext = xBar + r⁻¹ • (uNext + Aᵀ.toEuclideanLin v)) :
    uNext = -(r • ((-xBarNext) - (-xBar)) + Aᵀ.toEuclideanLin v) := by
  have h1 : r⁻¹ • uNext = xBarNext - xBar - r⁻¹ • Aᵀ.toEuclideanLin v := by
    rw [hxBar, smul_add]; abel
  calc uNext = r • (r⁻¹ • uNext) := by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
    _ = -(r • ((-xBarNext) - (-xBar)) + Aᵀ.toEuclideanLin v) := by
        simp only [h1, smul_sub, smul_neg, smul_smul, mul_inv_cancel₀ hr, one_smul]; abel

private lemma balm_dual_mul_eq_iff {r δ : ℝ} (hr : r ≠ 0) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x xNext : EuclideanSpace ℝ (Fin n))
    (v vNext : EuclideanSpace ℝ (Fin m)) :
    A.toEuclideanLin (-xNext) + (b + δ • (vNext - v)) +
        r⁻¹ • A.toEuclideanLin (-(r • (xNext - x) + Aᵀ.toEuclideanLin v)) +
        r⁻¹ • A.toEuclideanLin (Aᵀ.toEuclideanLin vNext) = 0 ↔
      (balmPrecond A r⁻¹ δ).toEuclideanLin (vNext - v) -
        (A.toEuclideanLin ((2 : ℝ) • xNext - x) - b) = 0 := by
  simp only [balmPrecond_toEuclideanLin_apply, map_add, map_sub, map_smul, map_neg, two_smul,
    smul_add, smul_sub, smul_neg, smul_smul, inv_mul_cancel₀ hr, one_smul]
  refine iff_of_eq (congrArg (· = 0) ?_); abel

private lemma dpBalm_dual_mul_eq_iff {r δ : ℝ} (hr : r ≠ 0) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x xNext : EuclideanSpace ℝ (Fin n))
    (vPrev v vNext : EuclideanSpace ℝ (Fin m)) :
    A.toEuclideanLin (-x + r⁻¹ • Aᵀ.toEuclideanLin (v - vPrev)) + (b + δ • (vNext - v)) +
        r⁻¹ • A.toEuclideanLin (-(r • (xNext - x) + Aᵀ.toEuclideanLin ((2 : ℝ) • v - vPrev))) +
        r⁻¹ • A.toEuclideanLin (Aᵀ.toEuclideanLin vNext) = 0 ↔
      (balmPrecond A r⁻¹ δ).toEuclideanLin (vNext - v) = A.toEuclideanLin xNext - b := by
  rw [← sub_eq_zero (a := (balmPrecond A r⁻¹ δ).toEuclideanLin (vNext - v))]
  simp only [balmPrecond_toEuclideanLin_apply, map_add, map_sub, map_smul, map_neg, two_smul,
    smul_add, smul_sub, smul_neg, smul_smul, inv_mul_cancel₀ hr, one_smul]
  refine iff_of_eq (congrArg (· = 0) ?_); abel

private lemma dpBalm_forward_alg_ids {r : ℝ} (hr : r ≠ 0) (A : Matrix (Fin m) (Fin n) ℝ)
    (uNext xBar xBarNext x : EuclideanSpace ℝ (Fin n)) (vPrev v vNext : EuclideanSpace ℝ (Fin m))
    (hxBar : xBar = -x + r⁻¹ • Aᵀ.toEuclideanLin (v - vPrev))
    (hxBarNext : xBarNext = xBar + r⁻¹ • (uNext + Aᵀ.toEuclideanLin vNext)) :
    let xNext := -(xBar + r⁻¹ • (uNext + Aᵀ.toEuclideanLin v))
    uNext = -(r • (xNext - x) + Aᵀ.toEuclideanLin ((2 : ℝ) • v - vPrev)) ∧
      xBarNext = -xNext + r⁻¹ • Aᵀ.toEuclideanLin (vNext - v) := by
  dsimp only; set xNext := -(xBar + r⁻¹ • (uNext + Aᵀ.toEuclideanLin v))
  have h1 : r⁻¹ • uNext = -xNext - xBar - r⁻¹ • Aᵀ.toEuclideanLin v := by
    dsimp only [xNext]; rw [smul_add]; abel
  refine ⟨?_, ?_⟩
  · calc uNext = r • (r⁻¹ • uNext) := by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
      _ = -(r • (xNext - x) + Aᵀ.toEuclideanLin ((2 : ℝ) • v - vPrev)) := by
          simp only [h1, hxBar, map_add, map_sub, two_smul, smul_add, smul_sub, smul_neg,
            smul_smul, mul_inv_cancel₀ hr, one_smul]; abel
  · rw [hxBarNext]; dsimp only [xNext]; simp only [map_sub, smul_add, smul_sub]; abel

private lemma dpBalm_backward_alg_ids {r : ℝ} (hr : r ≠ 0) (A : Matrix (Fin m) (Fin n) ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) (vPrev v vNext : EuclideanSpace ℝ (Fin m)) :
    let xBar := -x + r⁻¹ • Aᵀ.toEuclideanLin (v - vPrev)
    let xBarNext := -xNext + r⁻¹ • Aᵀ.toEuclideanLin (vNext - v)
    let uNext := -(r • (xNext - x) + Aᵀ.toEuclideanLin ((2 : ℝ) • v - vPrev))
    xBar + r⁻¹ • (uNext + Aᵀ.toEuclideanLin v) = -xNext ∧
      xBarNext = xBar + r⁻¹ • (uNext + Aᵀ.toEuclideanLin vNext) := by
  dsimp only
  have hxEq : (-x + r⁻¹ • Aᵀ.toEuclideanLin (v - vPrev)) +
      r⁻¹ • (-(r • (xNext - x) + Aᵀ.toEuclideanLin ((2 : ℝ) • v - vPrev)) +
        Aᵀ.toEuclideanLin v) = -xNext := by
    simp only [map_add, map_sub, two_smul, smul_add, smul_sub, smul_neg, smul_smul,
      inv_mul_cancel₀ hr, one_smul]; abel
  refine ⟨hxEq, ?_⟩
  calc -xNext + r⁻¹ • Aᵀ.toEuclideanLin (vNext - v)
      = ((-x + r⁻¹ • Aᵀ.toEuclideanLin (v - vPrev)) +
          r⁻¹ • (-(r • (xNext - x) + Aᵀ.toEuclideanLin ((2 : ℝ) • v - vPrev)) +
            Aᵀ.toEuclideanLin v)) +
        r⁻¹ • Aᵀ.toEuclideanLin (vNext - v) := by rw [hxEq]
    _ = _ := by simp only [map_sub, smul_add, smul_sub]; abel

private lemma aux_yBar_lam_step_ids {δ : ℝ} (hδ : δ ≠ 0)
    (b yBar v vNext : EuclideanSpace ℝ (Fin m)) :
    b - yBar - δ • (v - (v + δ⁻¹ • (yBar - b))) = 0 ∧
      b + δ • (vNext - v) = yBar + δ • (vNext - (v + δ⁻¹ • (yBar - b))) := by
  refine ⟨?_, ?_⟩
  · simp only [sub_add_cancel_left, smul_neg, smul_smul, mul_inv_cancel₀ hδ, one_smul]; abel
  · simp only [sub_add_eq_sub_sub, smul_sub, smul_smul, mul_inv_cancel₀ hδ, one_smul]; abel

private lemma algo12_yBar_eq {β₂ : ℝ} {b yBar yBarNext v lamNext : EuclideanSpace ℝ (Fin m)}
    (hlam : b - yBar - β₂ • (v - lamNext) = 0)
    (hyBar : yBarNext = yBar + β₂ • (v - lamNext)) : yBarNext = b := by
  rw [hyBar, ← sub_eq_zero.mp hlam]; abel

private lemma algo12_v_eq_lam {β₂ : ℝ} (hβ₂ : β₂ ≠ 0)
    {b yBar vNext lamNext : EuclideanSpace ℝ (Fin m)}
    (hlam : b - yBar - β₂ • (vNext - lamNext) = 0) (hyBar : yBar = b) : vNext = lamNext := by
  rw [hyBar, sub_self, zero_sub, neg_eq_zero, smul_eq_zero] at hlam
  exact sub_eq_zero.mp (hlam.resolve_left hβ₂)

private lemma algo45_yBarNext_eq {δ : ℝ}
    {b yBar yBarNext v vNext lamNext : EuclideanSpace ℝ (Fin m)}
    (hlam : b - yBar - δ • (v - lamNext) = 0) (hyBar : yBarNext = yBar + δ • (vNext - lamNext)) :
    yBarNext = b + δ • (vNext - v) := by
  calc yBarNext = (yBar + δ • (vNext - lamNext)) + (b - yBar - δ • (v - lamNext)) := by
        rw [hyBar, hlam, add_zero]
    _ = b + δ • (vNext - v) := by rw [smul_sub, smul_sub, smul_sub]; abel

/-! #### Order 1 (`{u - x̄ - v - λ - ȳ}`) and Equivalence with Balanced ALM -/

/-- First-order optimality system of Algorithm 1 defining a single step $s \mapsto s'$
in update order `{u - x̄ - v - λ - ȳ}`. -/
def IsAlgo1Step (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (s sNext : DualLiftState n m) : Prop :=
  -(s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin s.v)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) sNext.u ∧
    sNext.xBar = s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin s.v) ∧
    A.toEuclideanLin sNext.xBar + s.yBar + β₁ • A.toEuclideanLin sNext.u +
      β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin sNext.v) + β₂ • (sNext.v - s.lam) = 0 ∧
    b - s.yBar - β₂ • (sNext.v - sNext.lam) = 0 ∧
    sNext.yBar = s.yBar + β₂ • (sNext.v - sNext.lam)

/-- Definitional unfolding of `IsAlgo1Step`. -/
theorem isAlgo1Step_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (s sNext : DualLiftState n m) :
    IsAlgo1Step f A b β₁ β₂ s sNext =
      (-(s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin s.v)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) sNext.u ∧
        sNext.xBar = s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin s.v) ∧
        A.toEuclideanLin sNext.xBar + s.yBar + β₁ • A.toEuclideanLin sNext.u +
          β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin sNext.v) + β₂ • (sNext.v - s.lam) = 0 ∧
        b - s.yBar - β₂ • (sNext.v - sNext.lam) = 0 ∧
        sNext.yBar = s.yBar + β₂ • (sNext.v - sNext.lam)) := by
  rfl

/-- Equivalence between `IsAlgo1Step` and the variational subproblem characterization
Algorithm 1 for closed proper convex `f` and `β₁, β₂ > 0`. -/
theorem isAlgo1Step_iff_var {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (s sNext : DualLiftState n m) :
    IsAlgo1Step f A b β₁ β₂ s sNext ↔
      IsMinOn (fun u' ↦ dualLiftLag f A b β₁ β₂ u' s.v s.lam s.xBar s.yBar) Set.univ sNext.u ∧
        sNext.xBar = s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin s.v) ∧
        IsMinOn (fun v' ↦ dualLiftLag f A b β₁ β₂ sNext.u v' s.lam sNext.xBar s.yBar)
          Set.univ sNext.v ∧
        IsMinOn (fun lam' ↦ dualLiftLag f A b β₁ β₂ sNext.u sNext.v lam' sNext.xBar s.yBar)
          Set.univ sNext.lam ∧
        sNext.yBar = s.yBar + β₂ • (sNext.v - sNext.lam) := by
  rw [isAlgo1Step_def]
  have := dualLift_sub_v_lam_iff hf A b hβ₁ hβ₂ sNext.u s.xBar sNext.xBar
    s.v sNext.v s.lam sNext.lam s.yBar
  tauto

/-- Multiplier identity $\bar{y}^{k+1} = b$ holding at every iteration step of Order 1. -/
theorem algo1_yBar_eq_b {f : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ} {s sNext : DualLiftState n m}
    (hstep : IsAlgo1Step f A b β₁ β₂ s sNext) : sNext.yBar = b :=
  algo12_yBar_eq hstep.2.2.2.1 hstep.2.2.2.2

/-- Dual multiplier equality $v^{k+1} = \lambda^{k+1}$ for Order 1 whenever $\beta_2 \ne 0$
and $\bar{y}^k = b$ (hence at every step $k \ge 1$, and at $k = 0$ if $\bar{y}^0 = b$). -/
theorem algo1_v_eq_lam_of_yBar_eq_b {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ} (hβ₂ : β₂ ≠ 0)
    {s sNext : DualLiftState n m} (hstep : IsAlgo1Step f A b β₁ β₂ s sNext)
    (hyBar : s.yBar = b) : sNext.v = sNext.lam :=
  algo12_v_eq_lam hβ₂ hstep.2.2.2.1 hyBar

private lemma algo1_to_balm {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) {s sNext : DualLiftState n m} (hstep : IsAlgo1Step f A b r⁻¹ δ s sNext)
    (hyBar : s.yBar = b) (hv : s.v = s.lam) :
    IsBalmStep f A b r δ (-s.xBar) (-sNext.xBar) s.lam sNext.lam := by
  have hvNext := algo1_v_eq_lam_of_yBar_eq_b hδ.ne' hstep hyBar
  rcases hstep with ⟨hu_sub, hxBar, hv_eq, _, _⟩
  have huNext := eq_neg_r_smul_sub_add_transpose_of_xBarNext hr.ne' A _ _ _ _ (hv ▸ hxBar)
  rw [show -(s.xBar + r⁻¹ • (sNext.u + Aᵀ.toEuclideanLin s.v)) = -sNext.xBar by rw [← hxBar]]
    at hu_sub
  refine ⟨?_, ?_⟩
  · rw [← huNext]; exact (mem_subdifferential_iff_mem_subdifferential_conjugate hf _ _).mpr hu_sub
  · rw [hyBar, hvNext, huNext,
      show A.toEuclideanLin sNext.xBar = A.toEuclideanLin (-(-sNext.xBar)) by rw [neg_neg],
      add5_assoc_25] at hv_eq
    exact (balm_dual_mul_eq_iff hr.ne' A b (-s.xBar) (-sNext.xBar) s.lam sNext.lam).mp hv_eq

private lemma balm_to_algo1 {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {r δ : ℝ} (hr : 0 < r)
    (x xNext : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m))
    (hbalm : IsBalmStep f A b r δ x xNext lam lamNext) (u : EuclideanSpace ℝ (Fin n)) :
    IsAlgo1Step f A b r⁻¹ δ ⟨u, lam, lam, -x, b⟩
      ⟨-(r • (xNext - x) + Aᵀ.toEuclideanLin lam), lamNext, lamNext, -xNext, b⟩ := by
  rcases hbalm with ⟨hx_sub, hlam_eq⟩
  have hxBar : -xNext = -x + r⁻¹ • (-(r • (xNext - x) + Aᵀ.toEuclideanLin lam) +
      Aᵀ.toEuclideanLin lam) := by
    rw [neg_add, neg_add_cancel_right, smul_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    abel
  refine ⟨?_, hxBar, ?_, by simp, by simp⟩
  · dsimp only; rw [← hxBar, neg_neg]
    exact (mem_subdifferential_iff_mem_subdifferential_conjugate hf _ _).mp hx_sub
  · dsimp only; rw [add5_assoc_25]
    exact (balm_dual_mul_eq_iff hr.ne' A b x xNext lam lamNext).mpr hlam_eq

/-- Full bidirectional equivalence between Order 1 with $\beta_1 = 1/r, \beta_2 = \delta$ and
Balanced ALM `IsBalmStep`. -/
theorem algo1_equiv_balm {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (x xNext : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    (∃ u uNext v vNext yBar yBarNext, yBar = b ∧ v = lam ∧
      IsAlgo1Step f A b r⁻¹ δ ⟨u, v, lam, -x, yBar⟩ ⟨uNext, vNext, lamNext, -xNext, yBarNext⟩) ↔
      IsBalmStep f A b r δ x xNext lam lamNext :=
  ⟨fun ⟨_, _, _, _, _, _, hyBar, hv, hstep⟩ ↦ by
      simpa only [neg_neg] using algo1_to_balm hf A b hr hδ hstep hyBar hv,
    fun hbalm ↦ ⟨0, -(r • (xNext - x) + Aᵀ.toEuclideanLin lam), lam, lamNext, b, b,
      rfl, rfl, balm_to_algo1 hf A b hr x xNext lam lamNext hbalm 0⟩⟩

/-- Unconditional trajectory form of Lemma 1 (`\bar{y}^{k+1} = b` for all $k \ge 0$): holds along
any `IsAlgo1Step` trajectory without assuming $\bar{y}^0 = b$. -/
theorem algo1_traj_yBar_eq_b {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ}
    {s : ℕ → DualLiftState n m} (htraj : ∀ k, IsAlgo1Step f A b β₁ β₂ (s k) (s (k + 1)))
    (k : ℕ) : (s (k + 1)).yBar = b :=
  algo1_yBar_eq_b (htraj k)

/-- Unconditional $k \ge 1$ trajectory form of Lemma 1 ($v^{k+1} = \lambda^{k+1}$ for all
$k \ge 1$): holds along any `IsAlgo1Step` trajectory with $\beta_2 \ne 0$ without assuming
$\bar{y}^0 = b$. -/
theorem algo1_traj_v_eq_lam {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ} (hβ₂ : β₂ ≠ 0)
    {s : ℕ → DualLiftState n m} (htraj : ∀ k, IsAlgo1Step f A b β₁ β₂ (s k) (s (k + 1)))
    {k : ℕ} (hk : 1 ≤ k) : (s (k + 1)).v = (s (k + 1)).lam := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact algo1_v_eq_lam_of_yBar_eq_b hβ₂ (htraj (j + 1)) (algo1_traj_yBar_eq_b htraj j)

/-- Unconditional $k \ge 2$ trajectory equivalence for Theorem 3: any `IsAlgo1Step` trajectory
with $\beta_1 = 1/r, \beta_2 = \delta$ satisfies `IsBalmStep` for all $k \ge 2$ without any
initialization assumption on `s 0`. -/
theorem algo1_traj_balmStep {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) {s : ℕ → DualLiftState n m}
    (htraj : ∀ k, IsAlgo1Step f A b r⁻¹ δ (s k) (s (k + 1))) {k : ℕ} (hk : 2 ≤ k) :
    IsBalmStep f A b r δ (-(s k).xBar) (-(s (k + 1)).xBar) (s k).lam (s (k + 1)).lam := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact algo1_to_balm hf A b hr hδ (htraj (j + 2))
    (algo1_traj_yBar_eq_b htraj (j + 1)) (algo1_traj_v_eq_lam hδ.ne' htraj (by omega))

/-! #### Order 2 (`{u - v - λ - x̄ - ȳ}`) and Equivalence with DP-BALM -/

/-- First-order optimality system of Algorithm 2 defining a single step $s \mapsto s'$
in update order `{u - v - λ - x̄ - ȳ}`. -/
def IsAlgo2Step (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (s sNext : DualLiftState n m) : Prop :=
  -(s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin s.v)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) sNext.u ∧
    A.toEuclideanLin s.xBar + s.yBar + β₁ • A.toEuclideanLin sNext.u +
      β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin sNext.v) + β₂ • (sNext.v - s.lam) = 0 ∧
    b - s.yBar - β₂ • (sNext.v - sNext.lam) = 0 ∧
    sNext.xBar = s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin sNext.v) ∧
    sNext.yBar = s.yBar + β₂ • (sNext.v - sNext.lam)

/-- Definitional unfolding of `IsAlgo2Step`. -/
theorem isAlgo2Step_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (s sNext : DualLiftState n m) :
    IsAlgo2Step f A b β₁ β₂ s sNext =
      (-(s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin s.v)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) sNext.u ∧
        A.toEuclideanLin s.xBar + s.yBar + β₁ • A.toEuclideanLin sNext.u +
          β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin sNext.v) + β₂ • (sNext.v - s.lam) = 0 ∧
        b - s.yBar - β₂ • (sNext.v - sNext.lam) = 0 ∧
        sNext.xBar = s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin sNext.v) ∧
        sNext.yBar = s.yBar + β₂ • (sNext.v - sNext.lam)) := by
  rfl

/-- Equivalence between `IsAlgo2Step` and its variational subproblem characterization for closed
proper convex `f` and `β₁, β₂ > 0`. -/
theorem isAlgo2Step_iff_var {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (s sNext : DualLiftState n m) :
    IsAlgo2Step f A b β₁ β₂ s sNext ↔
      IsMinOn (fun u' ↦ dualLiftLag f A b β₁ β₂ u' s.v s.lam s.xBar s.yBar) Set.univ sNext.u ∧
        IsMinOn (fun v' ↦ dualLiftLag f A b β₁ β₂ sNext.u v' s.lam s.xBar s.yBar)
          Set.univ sNext.v ∧
        IsMinOn (fun lam' ↦ dualLiftLag f A b β₁ β₂ sNext.u sNext.v lam' s.xBar s.yBar)
          Set.univ sNext.lam ∧
        sNext.xBar = s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin sNext.v) ∧
        sNext.yBar = s.yBar + β₂ • (sNext.v - sNext.lam) := by
  rw [isAlgo2Step_def]
  have hiff := dualLift_sub_v_lam_iff hf A b hβ₁ hβ₂ sNext.u s.xBar s.xBar
    s.v sNext.v s.lam sNext.lam s.yBar
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦
      let ⟨q1, q2, q3⟩ := hiff.mp ⟨h1, h2, h3⟩
      ⟨q1, q2, q3, h4, h5⟩,
    fun ⟨q1, q2, q3, h4, h5⟩ ↦
      let ⟨h1, h2, h3⟩ := hiff.mpr ⟨q1, q2, q3⟩
      ⟨h1, h2, h3, h4, h5⟩⟩

/-- Multiplier identity $\bar{y}^{k+1} = b$ holding at every iteration step of Order 2. -/
theorem algo2_yBar_eq_b {f : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ} {s sNext : DualLiftState n m}
    (hstep : IsAlgo2Step f A b β₁ β₂ s sNext) : sNext.yBar = b :=
  algo12_yBar_eq hstep.2.2.1 hstep.2.2.2.2

/-- Dual multiplier equality $v^{k+1} = \lambda^{k+1}$ for Order 2 whenever $\beta_2 \ne 0$
and $\bar{y}^k = b$ (hence at every step $k \ge 1$, and at $k = 0$ if $\bar{y}^0 = b$). -/
theorem algo2_v_eq_lam_of_yBar_eq_b {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ} (hβ₂ : β₂ ≠ 0)
    {s sNext : DualLiftState n m} (hstep : IsAlgo2Step f A b β₁ β₂ s sNext)
    (hyBar : s.yBar = b) : sNext.v = sNext.lam :=
  algo12_v_eq_lam hβ₂ hstep.2.2.1 hyBar

private lemma dpBalm_to_algo2 {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {r δ : ℝ} (hr : 0 < r)
    (x xNext : EuclideanSpace ℝ (Fin n)) (lamPrev lam lamNext : EuclideanSpace ℝ (Fin m))
    (hdp : IsDpBalmStep f A b r δ x xNext lamPrev lam lamNext) (u : EuclideanSpace ℝ (Fin n)) :
    IsAlgo2Step f A b r⁻¹ δ
      ⟨u, lam, lam, -x + r⁻¹ • Aᵀ.toEuclideanLin (lam - lamPrev), b⟩
      ⟨-(r • (xNext - x) + Aᵀ.toEuclideanLin ((2 : ℝ) • lam - lamPrev)),
        lamNext, lamNext, -xNext + r⁻¹ • Aᵀ.toEuclideanLin (lamNext - lam), b⟩ := by
  rcases hdp with ⟨hx_sub, hlam_eq⟩
  obtain ⟨hxEq, hxBarNext⟩ := dpBalm_backward_alg_ids hr.ne' A x xNext lamPrev lam lamNext
  refine ⟨?_, ?_, by simp, hxBarNext, by simp⟩
  · dsimp only; rw [hxEq, neg_neg]
    exact (mem_subdifferential_iff_mem_subdifferential_conjugate hf _ _).mp hx_sub
  · dsimp only; rw [add5_assoc_25]
    exact (dpBalm_dual_mul_eq_iff hr.ne' A b x xNext lamPrev lam lamNext).mpr hlam_eq

/-- Full bidirectional equivalence between Order 2 with $\beta_1 = 1/r, \beta_2 = \delta$ and
Dual-Primal Balanced ALM `IsDpBalmStep`. -/
theorem algo2_equiv_dpBalm {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (x xNext : EuclideanSpace ℝ (Fin n))
    (lamPrev lam lamNext : EuclideanSpace ℝ (Fin m)) :
    (∃ u uNext v vNext yBar yBarNext, yBar = b ∧ v = lam ∧
      IsAlgo2Step f A b r⁻¹ δ
        ⟨u, v, lam, -x + r⁻¹ • Aᵀ.toEuclideanLin (lam - lamPrev), yBar⟩
        ⟨uNext, vNext, lamNext, -xNext + r⁻¹ • Aᵀ.toEuclideanLin (lamNext - lam), yBarNext⟩) ↔
      IsDpBalmStep f A b r δ x xNext lamPrev lam lamNext := by
  refine ⟨?_, fun hdp ↦ ⟨0, -(r • (xNext - x) + Aᵀ.toEuclideanLin ((2 : ℝ) • lam - lamPrev)),
    lam, lamNext, b, b, rfl, rfl, dpBalm_to_algo2 hf A b hr x xNext lamPrev lam lamNext hdp 0⟩⟩
  rintro ⟨u, uNext, v, vNext, yBar, yBarNext, hyBar, hv, hstep⟩
  have hvNext := algo2_v_eq_lam_of_yBar_eq_b hδ.ne' hstep hyBar
  rcases hstep with ⟨hu_sub, hv_eq, _, hxBarNext, _⟩
  dsimp only at hvNext hu_sub hv_eq hxBarNext
  obtain ⟨huNext, hxBarEq⟩ := dpBalm_forward_alg_ids hr.ne' A uNext _ _ x lamPrev v vNext
    (hv ▸ rfl) hxBarNext
  rw [hv, hvNext] at hxBarEq
  have hxEq : -((-x + r⁻¹ • Aᵀ.toEuclideanLin (lam - lamPrev)) +
      r⁻¹ • (uNext + Aᵀ.toEuclideanLin lam)) = xNext := by
    have hsub := congrArg (· - r⁻¹ • Aᵀ.toEuclideanLin (lamNext - lam)) hxBarEq
    simp only [add_sub_cancel_right] at hsub
    have h1 := congrArg Neg.neg hsub
    simp only [neg_neg] at h1
    exact h1.symm
  rw [hv, hxEq] at huNext hu_sub
  refine ⟨?_, ?_⟩
  · rw [← huNext]; exact (mem_subdifferential_iff_mem_subdifferential_conjugate hf _ _).mpr hu_sub
  · rw [hyBar, hvNext, huNext, add5_assoc_25] at hv_eq
    exact (dpBalm_dual_mul_eq_iff hr.ne' A b x xNext lamPrev lam lamNext).mp hv_eq

/-- Unconditional trajectory form of Lemma 2 (`\bar{y}^{k+1} = b` for all $k \ge 0$): holds along
any `IsAlgo2Step` trajectory without assuming $\bar{y}^0 = b$. -/
theorem algo2_traj_yBar_eq_b {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ}
    {s : ℕ → DualLiftState n m} (htraj : ∀ k, IsAlgo2Step f A b β₁ β₂ (s k) (s (k + 1)))
    (k : ℕ) : (s (k + 1)).yBar = b :=
  algo2_yBar_eq_b (htraj k)

/-- Unconditional $k \ge 1$ trajectory form of Lemma 2 ($v^{k+1} = \lambda^{k+1}$ for all
$k \ge 1$): holds along any `IsAlgo2Step` trajectory with $\beta_2 \ne 0$ without assuming
$\bar{y}^0 = b$. -/
theorem algo2_traj_v_eq_lam {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ} (hβ₂ : β₂ ≠ 0)
    {s : ℕ → DualLiftState n m} (htraj : ∀ k, IsAlgo2Step f A b β₁ β₂ (s k) (s (k + 1)))
    {k : ℕ} (hk : 1 ≤ k) : (s (k + 1)).v = (s (k + 1)).lam := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact algo2_v_eq_lam_of_yBar_eq_b hβ₂ (htraj (j + 1)) (algo2_traj_yBar_eq_b htraj j)

/-- Unconditional $k \ge 2$ trajectory equivalence for Theorem 4: any `IsAlgo2Step` trajectory
with $\beta_1 = 1/r, \beta_2 = \delta$ satisfies `IsDpBalmStep` for all $k \ge 2$ without any
initialization assumption on `s 0`. -/
theorem algo2_traj_dpBalmStep {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) {s : ℕ → DualLiftState n m}
    (htraj : ∀ k, IsAlgo2Step f A b r⁻¹ δ (s k) (s (k + 1))) {k : ℕ} (hk : 2 ≤ k) :
    IsDpBalmStep f A b r δ
      (-(s k).xBar + r⁻¹ • Aᵀ.toEuclideanLin ((s k).lam - (s (k - 1)).lam))
      (-(s (k + 1)).xBar + r⁻¹ • Aᵀ.toEuclideanLin ((s (k + 1)).lam - (s k).lam))
      (s (k - 1)).lam (s k).lam (s (k + 1)).lam := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hyk : (s (j + 2)).yBar = b := algo2_traj_yBar_eq_b htraj (j + 1)
  have hvk : (s (j + 2)).v = (s (j + 2)).lam := algo2_traj_v_eq_lam hδ.ne' htraj (by omega)
  have hstep : IsAlgo2Step f A b r⁻¹ δ
      ⟨(s (j + 2)).u, (s (j + 2)).v, (s (j + 2)).lam,
        -(-(s (j + 2)).xBar + r⁻¹ • Aᵀ.toEuclideanLin ((s (j + 2)).lam - (s (j + 1)).lam)) +
          r⁻¹ • Aᵀ.toEuclideanLin ((s (j + 2)).lam - (s (j + 1)).lam),
        (s (j + 2)).yBar⟩
      ⟨(s (j + 3)).u, (s (j + 3)).v, (s (j + 3)).lam,
        -(-(s (j + 3)).xBar + r⁻¹ • Aᵀ.toEuclideanLin ((s (j + 3)).lam - (s (j + 2)).lam)) +
          r⁻¹ • Aᵀ.toEuclideanLin ((s (j + 3)).lam - (s (j + 2)).lam),
        (s (j + 3)).yBar⟩ := by
    convert htraj (j + 2) using 2 <;> ext <;> simp
  exact (algo2_equiv_dpBalm hf A b hr hδ _ _ _ _ _).mp
    ⟨_, _, _, _, _, _, hyk, hvk, hstep⟩

/-! #### Order 3 (`{u - x̄ - λ - v - ȳ}`) and Equivalence with Balanced ALM -/

/-- First-order optimality system of Algorithm 3 defining a single step $s \mapsto s'$
in update order `{u - x̄ - λ - v - ȳ}`. -/
def IsAlgo4Step (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (s sNext : DualLiftState n m) : Prop :=
  -(s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin s.v)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) sNext.u ∧
    sNext.xBar = s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin s.v) ∧
    b - s.yBar - β₂ • (s.v - sNext.lam) = 0 ∧
    A.toEuclideanLin sNext.xBar + s.yBar + β₁ • A.toEuclideanLin sNext.u +
      β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin sNext.v) + β₂ • (sNext.v - sNext.lam) = 0 ∧
    sNext.yBar = s.yBar + β₂ • (sNext.v - sNext.lam)

/-- Definitional unfolding of `IsAlgo4Step`. -/
theorem isAlgo4Step_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (s sNext : DualLiftState n m) :
    IsAlgo4Step f A b β₁ β₂ s sNext =
      (-(s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin s.v)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) sNext.u ∧
        sNext.xBar = s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin s.v) ∧
        b - s.yBar - β₂ • (s.v - sNext.lam) = 0 ∧
        A.toEuclideanLin sNext.xBar + s.yBar + β₁ • A.toEuclideanLin sNext.u +
          β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin sNext.v) + β₂ • (sNext.v - sNext.lam) = 0 ∧
        sNext.yBar = s.yBar + β₂ • (sNext.v - sNext.lam)) := by
  rfl

/-- Equivalence between `IsAlgo4Step` and its variational subproblem characterization for closed
proper convex `f` and `β₁, β₂ > 0`. -/
theorem isAlgo4Step_iff_var {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (s sNext : DualLiftState n m) :
    IsAlgo4Step f A b β₁ β₂ s sNext ↔
      IsMinOn (fun u' ↦ dualLiftLag f A b β₁ β₂ u' s.v s.lam s.xBar s.yBar) Set.univ sNext.u ∧
        sNext.xBar = s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin s.v) ∧
        IsMinOn (fun lam' ↦ dualLiftLag f A b β₁ β₂ sNext.u s.v lam' sNext.xBar s.yBar)
          Set.univ sNext.lam ∧
        IsMinOn (fun v' ↦ dualLiftLag f A b β₁ β₂ sNext.u v' sNext.lam sNext.xBar s.yBar)
          Set.univ sNext.v ∧
        sNext.yBar = s.yBar + β₂ • (sNext.v - sNext.lam) := by
  rw [isAlgo4Step_def]
  have := dualLift_sub_lam_v_iff hf A b hβ₁ hβ₂ sNext.u s.xBar sNext.xBar
    s.v sNext.v s.lam sNext.lam s.yBar
  tauto

/-- Full bidirectional equivalence between Order 3 with $\beta_1 = 1/r, \beta_2 = \delta$ and
Balanced ALM `IsBalmStep`. -/
theorem algo4_equiv_balm {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (x xNext : EuclideanSpace ℝ (Fin n)) (v vNext : EuclideanSpace ℝ (Fin m)) :
    (∃ u uNext lam lamNext yBar yBarNext,
      IsAlgo4Step f A b r⁻¹ δ ⟨u, v, lam, -x, yBar⟩ ⟨uNext, vNext, lamNext, -xNext, yBarNext⟩) ↔
      IsBalmStep f A b r δ x xNext v vNext := by
  constructor
  · rintro ⟨u, uNext, lam, lamNext, yBar, yBarNext, hu_sub, hxBar, hlam_eq, hv_eq, hyBarNext⟩
    dsimp only at hu_sub hxBar hlam_eq hv_eq hyBarNext
    have huNext := eq_neg_r_smul_sub_add_transpose_of_xBarNext hr.ne' A _ _ _ _ hxBar
    simp only [neg_neg] at huNext; rw [← hxBar, neg_neg] at hu_sub
    refine ⟨?_, ?_⟩
    · rw [← huNext]; exact (mem_subdifferential_iff_mem_subdifferential_conjugate hf _ _).mpr hu_sub
    · rw [add5_assoc_25, ← hyBarNext, algo45_yBarNext_eq hlam_eq hyBarNext, huNext] at hv_eq
      exact (balm_dual_mul_eq_iff hr.ne' A b x xNext v vNext).mp hv_eq
  · rintro ⟨hx_sub, hv_eq⟩
    obtain ⟨hlam, hyBar⟩ := aux_yBar_lam_step_ids hδ.ne' b b v vNext
    have hxBar : -xNext = -x + r⁻¹ • (-(r • (xNext - x) + Aᵀ.toEuclideanLin v) +
        Aᵀ.toEuclideanLin v) := by
      simp only [smul_add, smul_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]; abel
    refine ⟨0, -(r • (xNext - x) + Aᵀ.toEuclideanLin v), v, v + δ⁻¹ • (b - b), b,
      b + δ • (vNext - v), ?_, hxBar, hlam, ?_, hyBar⟩
    · dsimp only; rw [← hxBar, neg_neg]
      exact (mem_subdifferential_iff_mem_subdifferential_conjugate hf _ _).mp hx_sub
    · dsimp only; rw [add5_assoc_25, ← hyBar]
      exact (balm_dual_mul_eq_iff hr.ne' A b x xNext v vNext).mpr hv_eq

/-! #### Order 4 (`{u - λ - v - x̄ - ȳ}`) and Equivalence with DP-BALM -/

/-- First-order optimality system of Algorithm 4 defining a single step $s \mapsto s'$
in update order `{u - λ - v - x̄ - ȳ}`. -/
def IsAlgo5Step (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (s sNext : DualLiftState n m) : Prop :=
  -(s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin s.v)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) sNext.u ∧
    b - s.yBar - β₂ • (s.v - sNext.lam) = 0 ∧
    A.toEuclideanLin s.xBar + s.yBar + β₁ • A.toEuclideanLin sNext.u +
      β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin sNext.v) + β₂ • (sNext.v - sNext.lam) = 0 ∧
    sNext.xBar = s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin sNext.v) ∧
    sNext.yBar = s.yBar + β₂ • (sNext.v - sNext.lam)

/-- Definitional unfolding of `IsAlgo5Step`. -/
theorem isAlgo5Step_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (s sNext : DualLiftState n m) :
    IsAlgo5Step f A b β₁ β₂ s sNext =
      (-(s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin s.v)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) sNext.u ∧
        b - s.yBar - β₂ • (s.v - sNext.lam) = 0 ∧
        A.toEuclideanLin s.xBar + s.yBar + β₁ • A.toEuclideanLin sNext.u +
          β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin sNext.v) + β₂ • (sNext.v - sNext.lam) = 0 ∧
        sNext.xBar = s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin sNext.v) ∧
        sNext.yBar = s.yBar + β₂ • (sNext.v - sNext.lam)) := by
  rfl

/-- Equivalence between `IsAlgo5Step` and its variational subproblem characterization for closed
proper convex `f` and `β₁, β₂ > 0`. -/
theorem isAlgo5Step_iff_var {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (s sNext : DualLiftState n m) :
    IsAlgo5Step f A b β₁ β₂ s sNext ↔
      IsMinOn (fun u' ↦ dualLiftLag f A b β₁ β₂ u' s.v s.lam s.xBar s.yBar) Set.univ sNext.u ∧
        IsMinOn (fun lam' ↦ dualLiftLag f A b β₁ β₂ sNext.u s.v lam' s.xBar s.yBar)
          Set.univ sNext.lam ∧
        IsMinOn (fun v' ↦ dualLiftLag f A b β₁ β₂ sNext.u v' sNext.lam s.xBar s.yBar)
          Set.univ sNext.v ∧
        sNext.xBar = s.xBar + β₁ • (sNext.u + Aᵀ.toEuclideanLin sNext.v) ∧
        sNext.yBar = s.yBar + β₂ • (sNext.v - sNext.lam) := by
  rw [isAlgo5Step_def]
  have := dualLift_sub_lam_v_iff hf A b hβ₁ hβ₂ sNext.u s.xBar s.xBar
    s.v sNext.v s.lam sNext.lam s.yBar
  tauto

/-- Full bidirectional equivalence between Order 4 with $\beta_1 = 1/r, \beta_2 = \delta$ and
Dual-Primal Balanced ALM `IsDpBalmStep`. -/
theorem algo5_equiv_dpBalm {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (x xNext : EuclideanSpace ℝ (Fin n))
    (vPrev v vNext : EuclideanSpace ℝ (Fin m)) :
    (∃ u uNext lam lamNext yBar yBarNext,
      IsAlgo5Step f A b r⁻¹ δ
        ⟨u, v, lam, -x + r⁻¹ • Aᵀ.toEuclideanLin (v - vPrev), yBar⟩
        ⟨uNext, vNext, lamNext, -xNext + r⁻¹ • Aᵀ.toEuclideanLin (vNext - v), yBarNext⟩) ↔
      IsDpBalmStep f A b r δ x xNext vPrev v vNext := by
  constructor
  · rintro ⟨u, uNext, lam, lamNext, yBar, yBarNext, hu_sub, hlam_eq, hv_eq, hxBarNext, hyBarNext⟩
    dsimp only at hu_sub hlam_eq hv_eq hxBarNext hyBarNext
    obtain ⟨huNext, hxBarEq⟩ := dpBalm_forward_alg_ids hr.ne' A uNext _ _ x vPrev v vNext
      rfl hxBarNext
    have hxEq : -((-x + r⁻¹ • Aᵀ.toEuclideanLin (v - vPrev)) +
        r⁻¹ • (uNext + Aᵀ.toEuclideanLin v)) = xNext := by
      have hsub := congrArg (· - r⁻¹ • Aᵀ.toEuclideanLin (vNext - v)) hxBarEq
      simp only [add_sub_cancel_right] at hsub
      have h1 := congrArg Neg.neg hsub
      simp only [neg_neg] at h1
      exact h1.symm
    rw [hxEq] at huNext hu_sub
    refine ⟨?_, ?_⟩
    · rw [← huNext]; exact (mem_subdifferential_iff_mem_subdifferential_conjugate hf _ _).mpr hu_sub
    · rw [add5_assoc_25, ← hyBarNext, algo45_yBarNext_eq hlam_eq hyBarNext, huNext] at hv_eq
      exact (dpBalm_dual_mul_eq_iff hr.ne' A b x xNext vPrev v vNext).mp hv_eq
  · rintro ⟨hx_sub, hv_eq⟩
    obtain ⟨hxEq, hxBarNext⟩ := dpBalm_backward_alg_ids hr.ne' A x xNext vPrev v vNext
    obtain ⟨hlam, hyBar⟩ := aux_yBar_lam_step_ids hδ.ne' b b v vNext
    refine ⟨0, -(r • (xNext - x) + Aᵀ.toEuclideanLin ((2 : ℝ) • v - vPrev)),
      v, v + δ⁻¹ • (b - b), b, b + δ • (vNext - v), ?_, hlam, ?_, hxBarNext, hyBar⟩
    · dsimp only; rw [hxEq, neg_neg]
      exact (mem_subdifferential_iff_mem_subdifferential_conjugate hf _ _).mp hx_sub
    · dsimp only; rw [add5_assoc_25, ← hyBar]
      exact (dpBalm_dual_mul_eq_iff hr.ne' A b x xNext vPrev v vNext).mpr hv_eq

end Section31Equivalences

/-! ### Section 3.2: Compact Dual Proximal ADMM Equivalences -/

section Section32CompactDual

variable {n m : ℕ}

private lemma isMinOn_compact_u_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    (lam : EuclideanSpace ℝ (Fin m)) (xBar uNext : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun u' ↦ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u' +
        ((⟪xBar, u'⟫_ℝ + (β₁ / 2) * ‖u' + Aᵀ.toEuclideanLin lam‖ ^ 2 : ℝ) : EReal))
        Set.univ uNext ↔
      -(xBar + β₁ • (uNext + Aᵀ.toEuclideanLin lam)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) uNext := by
  have hrew : (fun u' ↦ dualLiftLag f A 0 β₁ 1 u' lam lam xBar 0) =
      fun u' ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u' +
        ((⟪xBar, u'⟫_ℝ + (β₁ / 2) * ‖u' + Aᵀ.toEuclideanLin lam‖ ^ 2 : ℝ) : EReal)) +
        ((⟪xBar, Aᵀ.toEuclideanLin lam⟫_ℝ : ℝ) : EReal) := by
    funext u'
    rw [dualLiftLag_def,
      add_assoc (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u'),
      ← EReal.coe_add]
    congr 2
    simp only [inner_zero_right, sub_self, norm_zero, inner_add_right]
    ring
  have hiff := isMinOn_dualLiftLag_u_iff hf A 0 (β₂ := 1) hβ₁ lam lam xBar 0 uNext
  rw [hrew, isMinOn_univ_add_coe_iff] at hiff; exact hiff

private lemma isMinOn_compact_lam_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (uNext xBar : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun lam' : EuclideanSpace ℝ (Fin m) ↦
        ⟪b, lam'⟫_ℝ + ⟪A.toEuclideanLin xBar, lam'⟫_ℝ +
          (β₁ / 2) * ‖uNext + Aᵀ.toEuclideanLin lam'‖ ^ 2 +
          (β₂ / 2) * ‖lam' - lam‖ ^ 2) Set.univ lamNext ↔
      A.toEuclideanLin xBar + b + β₁ • A.toEuclideanLin uNext +
        β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin lamNext) + β₂ • (lamNext - lam) = 0 := by
  have hrew : (fun lam' : EuclideanSpace ℝ (Fin m) ↦
      ⟪b, lam'⟫_ℝ + ⟪A.toEuclideanLin xBar, lam'⟫_ℝ +
        (β₁ / 2) * ‖uNext + Aᵀ.toEuclideanLin lam'‖ ^ 2 + (β₂ / 2) * ‖lam' - lam‖ ^ 2) =
      fun lam' ↦ ⟪A.toEuclideanLin xBar + b, lam'⟫_ℝ +
        (β₁ / 2) * ‖uNext + Aᵀ.toEuclideanLin lam'‖ ^ 2 + (β₂ / 2) * ‖lam' - lam‖ ^ 2 := by
    funext lam'; rw [inner_add_left]; ring
  rw [hrew]; exact isMinOn_quad_v_iff A hβ₁ hβ₂ (A.toEuclideanLin xBar + b) uNext lam lamNext

/-- First-order optimality system for compact dual proximal ADMM (update order
$u - \bar{x} - \lambda$) on Eq. (66). -/
def IsDualProxAdmm12Step (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (lam : EuclideanSpace ℝ (Fin m))
    (xBar uNext : EuclideanSpace ℝ (Fin n)) (lamNext : EuclideanSpace ℝ (Fin m))
    (xBarNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  -(xBar + β₁ • (uNext + Aᵀ.toEuclideanLin lam)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) uNext ∧
    xBarNext = xBar + β₁ • (uNext + Aᵀ.toEuclideanLin lam) ∧
    A.toEuclideanLin xBarNext + b + β₁ • A.toEuclideanLin uNext +
      β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin lamNext) + β₂ • (lamNext - lam) = 0

/-- Definitional unfolding of `IsDualProxAdmm12Step`. -/
theorem isDualProxAdmm12Step_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (xBar uNext : EuclideanSpace ℝ (Fin n))
    (lamNext : EuclideanSpace ℝ (Fin m)) (xBarNext : EuclideanSpace ℝ (Fin n)) :
    IsDualProxAdmm12Step f A b β₁ β₂ lam xBar uNext lamNext xBarNext =
      (-(xBar + β₁ • (uNext + Aᵀ.toEuclideanLin lam)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) uNext ∧
        xBarNext = xBar + β₁ • (uNext + Aᵀ.toEuclideanLin lam) ∧
        A.toEuclideanLin xBarNext + b + β₁ • A.toEuclideanLin uNext +
          β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin lamNext) + β₂ • (lamNext - lam) = 0) := by
  rfl

/-- Equivalence between `IsDualProxAdmm12Step` and its variational subproblem characterization
for closed proper convex `f` and `β₁, β₂ > 0`. -/
theorem isDualProxAdmm12Step_iff_var {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (lam : EuclideanSpace ℝ (Fin m))
    (xBar uNext : EuclideanSpace ℝ (Fin n)) (lamNext : EuclideanSpace ℝ (Fin m))
    (xBarNext : EuclideanSpace ℝ (Fin n)) :
    IsDualProxAdmm12Step f A b β₁ β₂ lam xBar uNext lamNext xBarNext ↔
      IsMinOn (fun u' ↦ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u' +
          ((⟪xBar, u'⟫_ℝ + (β₁ / 2) * ‖u' + Aᵀ.toEuclideanLin lam‖ ^ 2 : ℝ) : EReal))
          Set.univ uNext ∧
        xBarNext = xBar + β₁ • (uNext + Aᵀ.toEuclideanLin lam) ∧
        IsMinOn (fun lam' : EuclideanSpace ℝ (Fin m) ↦
          ⟪b, lam'⟫_ℝ + ⟪A.toEuclideanLin xBarNext, lam'⟫_ℝ +
            (β₁ / 2) * ‖uNext + Aᵀ.toEuclideanLin lam'‖ ^ 2 +
            (β₂ / 2) * ‖lam' - lam‖ ^ 2) Set.univ lamNext := by
  rw [isDualProxAdmm12Step_def, isMinOn_compact_u_iff hf A hβ₁ lam xBar uNext,
    isMinOn_compact_lam_iff A b hβ₁ hβ₂ uNext xBarNext lam lamNext]

/-- Full bidirectional equivalence between Balanced ALM `IsBalmStep` and compact
dual proximal ADMM `IsDualProxAdmm12Step` with $\beta_1 = 1/r, \beta_2 = \delta$ and
$x^k = -\bar{x}^k$. -/
theorem balm_equiv_dualProxAdmm12 {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (x xNext : EuclideanSpace ℝ (Fin n))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    (∃ uNext, IsDualProxAdmm12Step f A b r⁻¹ δ lam (-x) uNext lamNext (-xNext)) ↔
      IsBalmStep f A b r δ x xNext lam lamNext := by
  refine ⟨?_, fun hbalm ↦ ?_⟩
  · rintro ⟨uNext, hu, hx, hlam⟩
    have hstep : IsAlgo1Step f A b r⁻¹ δ ⟨0, lam, lam, -x, b⟩
        ⟨uNext, lamNext, lamNext, -xNext, b⟩ := ⟨hu, hx, hlam, by simp, by simp⟩
    simpa only [neg_neg] using algo1_to_balm hf A b hr hδ hstep rfl rfl
  · obtain ⟨hu, hx, hlam, _, _⟩ := balm_to_algo1 hf A b hr x xNext lam lamNext hbalm 0
    exact ⟨-(r • (xNext - x) + Aᵀ.toEuclideanLin lam), hu, hx, hlam⟩

/-- First-order optimality system for compact dual proximal ADMM (update order
$u - \lambda - \bar{x}$) on Eq. (66). -/
def IsDualProxAdmm22Step (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (lam : EuclideanSpace ℝ (Fin m))
    (xBar uNext : EuclideanSpace ℝ (Fin n)) (lamNext : EuclideanSpace ℝ (Fin m))
    (xBarNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  -(xBar + β₁ • (uNext + Aᵀ.toEuclideanLin lam)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) uNext ∧
    A.toEuclideanLin xBar + b + β₁ • A.toEuclideanLin uNext +
      β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin lamNext) + β₂ • (lamNext - lam) = 0 ∧
    xBarNext = xBar + β₁ • (uNext + Aᵀ.toEuclideanLin lamNext)

/-- Definitional unfolding of `IsDualProxAdmm22Step`. -/
theorem isDualProxAdmm22Step_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (xBar uNext : EuclideanSpace ℝ (Fin n))
    (lamNext : EuclideanSpace ℝ (Fin m)) (xBarNext : EuclideanSpace ℝ (Fin n)) :
    IsDualProxAdmm22Step f A b β₁ β₂ lam xBar uNext lamNext xBarNext =
      (-(xBar + β₁ • (uNext + Aᵀ.toEuclideanLin lam)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) uNext ∧
        A.toEuclideanLin xBar + b + β₁ • A.toEuclideanLin uNext +
          β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin lamNext) + β₂ • (lamNext - lam) = 0 ∧
        xBarNext = xBar + β₁ • (uNext + Aᵀ.toEuclideanLin lamNext)) := by
  rfl

/-- Equivalence between `IsDualProxAdmm22Step` and its variational subproblem characterization
for closed proper convex `f` and `β₁, β₂ > 0`. -/
theorem isDualProxAdmm22Step_iff_var {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (lam : EuclideanSpace ℝ (Fin m))
    (xBar uNext : EuclideanSpace ℝ (Fin n)) (lamNext : EuclideanSpace ℝ (Fin m))
    (xBarNext : EuclideanSpace ℝ (Fin n)) :
    IsDualProxAdmm22Step f A b β₁ β₂ lam xBar uNext lamNext xBarNext ↔
      IsMinOn (fun u' ↦ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u' +
          ((⟪xBar, u'⟫_ℝ + (β₁ / 2) * ‖u' + Aᵀ.toEuclideanLin lam‖ ^ 2 : ℝ) : EReal))
          Set.univ uNext ∧
        IsMinOn (fun lam' : EuclideanSpace ℝ (Fin m) ↦
          ⟪b, lam'⟫_ℝ + ⟪A.toEuclideanLin xBar, lam'⟫_ℝ +
            (β₁ / 2) * ‖uNext + Aᵀ.toEuclideanLin lam'‖ ^ 2 +
            (β₂ / 2) * ‖lam' - lam‖ ^ 2) Set.univ lamNext ∧
        xBarNext = xBar + β₁ • (uNext + Aᵀ.toEuclideanLin lamNext) := by
  rw [isDualProxAdmm22Step_def, isMinOn_compact_u_iff hf A hβ₁ lam xBar uNext,
    isMinOn_compact_lam_iff A b hβ₁ hβ₂ uNext xBar lam lamNext]

/-- Full bidirectional equivalence between Dual-Primal Balanced ALM `IsDpBalmStep`
and compact dual proximal ADMM `IsDualProxAdmm22Step` with $\beta_1 = 1/r, \beta_2 = \delta$. -/
theorem dpBalm_equiv_dualProxAdmm22 {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (x xNext : EuclideanSpace ℝ (Fin n))
    (lamPrev lam lamNext : EuclideanSpace ℝ (Fin m)) :
    (∃ uNext, IsDualProxAdmm22Step f A b r⁻¹ δ lam
      (-x + r⁻¹ • Aᵀ.toEuclideanLin (lam - lamPrev)) uNext lamNext
      (-xNext + r⁻¹ • Aᵀ.toEuclideanLin (lamNext - lam))) ↔
      IsDpBalmStep f A b r δ x xNext lamPrev lam lamNext := by
  refine ⟨fun ⟨uNext, hu, hlam, hx⟩ ↦ (algo2_equiv_dpBalm hf A b hr hδ x xNext lamPrev lam
      lamNext).mp ⟨0, uNext, lam, lamNext, b, b, rfl, rfl, ⟨hu, hlam, by simp, hx, by simp⟩⟩,
    fun hdp ↦ ?_⟩
  obtain ⟨hu, hlam, _, hx, _⟩ := dpBalm_to_algo2 hf A b hr x xNext lamPrev lam lamNext hdp 0
  exact ⟨-(r • (xNext - x) + Aᵀ.toEuclideanLin ((2 : ℝ) • lam - lamPrev)), hu, hlam, hx⟩

end Section32CompactDual

section IntendedDomainWitness

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` jointly inhabiting `IsAlgo1Step`,
`IsAlgo2Step`, `IsAlgo4Step`, `IsAlgo5Step`, `IsDualProxAdmm12Step`, and `IsDualProxAdmm22Step`
with non-zero iterates via `exists_nontrivial_balm_dpBalm_fin2`. -/
theorem exists_nontrivial_algo_steps_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EReal) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (r δ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin 2))
      (lam₀ lam₁ lam₁' : EuclideanSpace ℝ (Fin 2))
      (s₁ s₁' s₂ s₂' s₄ s₄' s₅ s₅' : DualLiftState 2 2)
      (u₁₂ u₂₂ : EuclideanSpace ℝ (Fin 2)),
      IsClosedProperConvex f ∧ 0 < r ∧ 0 < δ ∧ x₁ ≠ 0 ∧
        IsAlgo1Step f A b r⁻¹ δ s₁ s₁' ∧
        IsAlgo2Step f A b r⁻¹ δ s₂ s₂' ∧
        IsAlgo4Step f A b r⁻¹ δ s₄ s₄' ∧
        IsAlgo5Step f A b r⁻¹ δ s₅ s₅' ∧
        IsDualProxAdmm12Step f A b r⁻¹ δ lam₀ (-x₀) u₁₂ lam₁ (-x₁) ∧
        IsDualProxAdmm22Step f A b r⁻¹ δ lam₀
          (-x₀ + r⁻¹ • Aᵀ.toEuclideanLin (lam₀ - lam₀)) u₂₂ lam₁'
          (-x₁ + r⁻¹ • Aᵀ.toEuclideanLin (lam₁' - lam₀)) := by
  obtain ⟨f, A, b, r, δ, x₀, x₁, lam₀, lam₁, lam₁', hf, hr, hδ, _, _, hbalm, hdp, hx1_ne⟩ :=
    exists_nontrivial_balm_dpBalm_fin2
  obtain ⟨u₁, u₁', v₁, v₁', y₁, y₁', -, -, h1⟩ :=
    (algo1_equiv_balm hf A b hr hδ x₀ x₁ lam₀ lam₁).mpr hbalm
  obtain ⟨u₂, u₂', v₂, v₂', y₂, y₂', -, -, h2⟩ :=
    (algo2_equiv_dpBalm hf A b hr hδ x₀ x₁ lam₀ lam₀ lam₁').mpr hdp
  obtain ⟨u₄, u₄', l₄, l₄', y₄, y₄', h4⟩ :=
    (algo4_equiv_balm hf A b hr hδ x₀ x₁ lam₀ lam₁).mpr hbalm
  obtain ⟨u₅, u₅', l₅, l₅', y₅, y₅', h5⟩ :=
    (algo5_equiv_dpBalm hf A b hr hδ x₀ x₁ lam₀ lam₀ lam₁').mpr hdp
  obtain ⟨u₁₂, h12⟩ := (balm_equiv_dualProxAdmm12 hf A b hr hδ x₀ x₁ lam₀ lam₁).mpr hbalm
  obtain ⟨u₂₂, h22⟩ :=
    (dpBalm_equiv_dualProxAdmm22 hf A b hr hδ x₀ x₁ lam₀ lam₀ lam₁').mpr hdp
  exact ⟨f, A, b, r, δ, x₀, x₁, lam₀, lam₁, lam₁', _, _, _, _, _, _, _, _, u₁₂, u₂₂,
    hf, hr, hδ, hx1_ne, h1, h2, h4, h5, h12, h22⟩

/-- Non-vacuity trajectory witness on `EuclideanSpace ℝ (Fin 2)` jointly inhabiting
`algo1_traj_*` and `algo2_traj_*` (`∀ k, IsAlgo1Step ...` and `∀ k, IsAlgo2Step ...`) with
`b ≠ 0` and non-zero state `(s 0).xBar ≠ 0`. -/
theorem exists_nontrivial_algo12_traj_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EReal) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (r δ : ℝ) (s : ℕ → DualLiftState 2 2),
      IsClosedProperConvex f ∧ 0 < r ∧ 0 < δ ∧ b ≠ 0 ∧ (s 0).xBar ≠ 0 ∧
        (∀ k, IsAlgo1Step f A b r⁻¹ δ (s k) (s (k + 1))) ∧
        (∀ k, IsAlgo2Step f A b r⁻¹ δ (s k) (s (k + 1))) := by
  let f : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hsc : VariationalAnalysis.IsStronglyConvexWith 1 f :=
    VariationalAnalysis.isStronglyConvexWith_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 2)) 1
  have hf : IsClosedProperConvex f :=
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, hsc.convex_epigraph zero_le_one,
      Continuous.lowerSemicontinuous
        (EReal.continuous_coe_iff.mpr (continuous_const.mul (continuous_norm.pow 2)))⟩
  have hA_one : ∀ z : EuclideanSpace ℝ (Fin 2), A.toEuclideanLin z = z := fun z ↦ by
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hAT_one : ∀ z : EuclideanSpace ℝ (Fin 2), Aᵀ.toEuclideanLin z = z := fun z ↦ by
    simp [A, Matrix.transpose_one, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hsub_f : b ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f b := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply]
    have hid : (1 / 2 : ℝ) * ‖b‖ ^ 2 + ⟪z - b, b⟫_ℝ + (1 / 2 : ℝ) * ‖z - b‖ ^ 2 =
        (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
      rw [norm_sub_sq_real z b, inner_sub_left, real_inner_self_eq_norm_sq]; ring
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖z - b‖ ^ 2 := by positivity
    linarith
  have hsub_conj :
      b ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f) b :=
    (mem_subdifferential_iff_mem_subdifferential_conjugate hf b b).mp hsub_f
  let s₀ : DualLiftState 2 2 := ⟨b, -b, -b, -b, b⟩
  let s : ℕ → DualLiftState 2 2 := fun _ ↦ s₀
  have hb_ne : b ≠ 0 := by
    intro hb0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hb0
    simp [b] at h0
  have hx_ne : (s 0).xBar ≠ 0 := neg_ne_zero.mpr hb_ne
  refine ⟨f, A, b, 1, 1, s, hf, one_pos, one_pos, hb_ne, hx_ne, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [isAlgo1Step_def]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [s, s₀, hAT_one] using hsub_conj
    · simp [s, s₀, hAT_one]
    · simp [s, s₀, hA_one, hAT_one]
    · simp [s, s₀]
    · simp [s, s₀]
  · rw [isAlgo2Step_def]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [s, s₀, hAT_one] using hsub_conj
    · simp [s, s₀, hA_one, hAT_one]
    · simp [s, s₀]
    · simp [s, s₀, hAT_one]
    · simp [s, s₀]

end IntendedDomainWitness

end Papers.arxiv_2203_16271
