module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Jiang, Lieven Vandenberghe, "Bregman
   three-operator splitting methods", arXiv:2203.00252 (v4), https://arxiv.org/abs/2203.00252,
   DOI: https://doi.org/10.1007/s10957-022-02125-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00252.BregmanPD3OKernels
public import Papers.arxiv_2203_00252.CondatVuModel
public import Papers.arxiv_2203_00252.Merit

import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Bregman PD3O Convergence, Algorithmic Reductions, and Errata (Sections 7.1.2–7.2)

Formalizes Sections 7.1.2–7.2 of Xin Jiang and Lieven Vandenberghe,
*"Bregman three-operator splitting methods"* (`arXiv:2203.00252`), proved under standard Lean
axioms:

* One-iteration analysis `bregmanPD3OStep_one_iter` `(e-bpd3o-conv-i)` and nonnegativity drop
  `bregmanPD3OStep_one_iter_le` (Section 7.1.2), plus ergodic `O(1/k)` convergence
  `bregmanPD3OSeq_ergodic_le` and saddle-point specialization `bregmanPD3OSeq_ergodic_saddle_le`
  (Section 7.1.3).
* All eight reduction arrows of Figure 8 (`t-sum-bpd3o`, Section 7.2): `IsBregmanPDHGStep`
  (`isBregmanPD3OStep_zero_h_iff`), Bregman proximal gradient (`isBregmanPD3OStep_zero_g_iff`),
  `IsBregmanLVStep` (`(e-blv)`, `isBregmanPD3OStep_zero_f_iff`), `IsNewBregmanPGStep` (`(e-bpg)`,
  `isBregmanLVStep_id_iff`, `isBregmanPD3OStep_zero_f_id_iff`, and Moreau recovery
  `isNewBregmanPGStep_halfNormSq_proximalGrad`), `IsBregmanDYSStep` (`isBregmanPD3OStep_id_iff`),
  and `IsBregmanDRSStep` (`isBregmanPDHGStep_id_iff`, `isBregmanDYSStep_zero_h_iff`, and
  `isBregmanDYSStep_zero_f_iff`).
* Source discrepancy counterexamples on `ℝ` under all standing assumptions:
  - `pd3oDist_printed_bound_counterexample`: refutes both printed intermediate inequalities in
    Section 7.1.3 (which drop `τ` on `‖A‖ ‖y - y'‖ ‖z - z'‖_d` and print `1 / (2 * τ)` instead of
    `τ / 2` on `‖y - y'‖²`), whereas `pd3oDist_le_three_mul` proves the valid factor-3 upper bound.
  - `bregmanLV_printed_sign_counterexample`: shows that the printed `- Aᵀ z^{(k)}` sign in
    `(e-blv)` and `(e-bpg)` moves the primal–dual optimum `(x⋆, z⋆) = (1, 1)` to `x₁ = 3 ≠ 1`,
    whereas `IsBregmanLVStep` and `IsNewBregmanPGStep` keep `(1, 1)` fixed.
-/

public section

noncomputable section

open Filter Set Topology
open TauCeti (IsDualNormPair fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 proximalOp halfNormSq charIndicator)
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2203_00252

section OneIterAndErgodic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- One-iteration Lagrangian inequality for Bregman PD3O: for every `x ∈ effDom f ∩ effDom φP` and
`z ∈ effDom g⋆ ∩ effDom φD`,
`L(x₁, z) - L(x, z₁) ≤ d_pd3o(x, ∇h(x), z; x₀, ∇h(x₀), z₀)
  - d_pd3o(x, ∇h(x), z; x₁, ∇h(x₁), z₁) - d_pd3o(x₁, ∇h(x), z₁; x₀, ∇h(x₀), z₀)`. -/
theorem bregmanPD3OStep_one_iter {φP f : E → EReal} {φD g : F → EReal} {h : E → ℝ}
    {A : E →L[ℝ] F} {L τ σ : ℝ}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hφD_conv : ConvexOn ℝ (effDom φD) (fun v ↦ (φD v).toReal))
    (hφD_diff : ∀ v ∈ interior (effDom φD), DifferentiableAt ℝ (fun w ↦ (φD w).toReal) v)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hh_conv : ConvexOn ℝ univ h)
    (hh_diff : ∀ u : E, DifferentiableAt ℝ h u) (hL : 0 < L)
    (hh_ub : ∀ u v : E, h v - h u - ⟪gradient h u, v - u⟫_ℝ ≤ (L / 2) * ‖v - u‖ ^ 2)
    (hτ : 0 < τ) (hσ : 0 < σ) (hτL : τ ≤ 1 / L) {x₀ x₁ : E} {z₀ z₁ : F}
    (hx₀ : x₀ ∈ interior (effDom φP)) (hz₀ : z₀ ∈ interior (effDom φD))
    (hstep : IsBregmanPD3OStep φP f φD g h A τ σ x₀ z₀ x₁ z₁)
    {x : E} (hx : x ∈ effDom f ∩ effDom φP)
    {z : F} (hz : z ∈ effDom (fenchelConjugate (innerₗ F) g) ∩ effDom φD) :
    lagrangian f g h A x₁ z - lagrangian f g h A x z₁ ≤
      pd3oDist φP φD A τ σ x (gradient h x) z x₀ (gradient h x₀) z₀ -
        pd3oDist φP φD A τ σ x (gradient h x) z x₁ (gradient h x₁) z₁ -
        pd3oDist φP φD A τ σ x₁ (gradient h x) z₁ x₀ (gradient h x₀) z₀ := by
  obtain ⟨hstep_p, hstep_d⟩ := isBregmanPD3OStep_iff.1 hstep
  obtain ⟨y₀, hy₀⟩ := hg_prop
  have hgs_bot : ∀ v, fenchelConjugate (innerₗ F) g v ≠ ⊥ := fun v ↦
    TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ v
  have hgs_conv : Convex ℝ {p : F × ℝ | fenchelConjugate (innerₗ F) g p.1 ≤ (p.2 : EReal)} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ F) g
  have hp3 := bregmanProx_smul_three_point hφP_conv hφP_diff hf_bot hf_conv hτ hx₀ hstep_p hx
  have hd3 := bregmanProx_smul_three_point hφD_conv hφD_diff hgs_bot hgs_conv hσ hz₀ hstep_d hz
  have hp_div : (f x₁).toReal - (f x).toReal ≤
      (1 / τ) * (bregmanDist φP x x₀ - bregmanDist φP x₁ x₀ - bregmanDist φP x x₁) +
        ⟪ContinuousLinearMap.adjoint A z₀, x - x₁⟫_ℝ + ⟪gradient h x₀, x - x₁⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hp3 (one_div_nonneg.2 hτ.le)
    rw [← mul_assoc, one_div_mul_cancel hτ.ne', one_mul, inner_add_left, real_inner_smul_left,
      real_inner_smul_left] at hmul
    field_simp [hτ.ne'] at hmul ⊢; linarith
  have hd_div : (fenchelConjugate (innerₗ F) g z₁).toReal -
      (fenchelConjugate (innerₗ F) g z).toReal ≤
      (1 / σ) * (bregmanDist φD z z₀ - bregmanDist φD z₁ z₀ - bregmanDist φD z z₁) -
        ⟪A ((2 : ℝ) • x₁ - x₀ + τ • (gradient h x₀ - gradient h x₁)), z - z₁⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hd3 (one_div_nonneg.2 hσ.le)
    rw [← mul_assoc, one_div_mul_cancel hσ.ne', one_mul, inner_neg_left,
      real_inner_smul_left] at hmul
    field_simp [hσ.ne'] at hmul ⊢; linarith
  have hnes := div_two_mul_norm_grad_sub_sq_le_bregman_of_quad_upper hL hh_conv hh_diff hh_ub x₁ x
  have hτ_le : (τ / 2) * ‖gradient h x - gradient h x₁‖ ^ 2 ≤
      (1 / (2 * L)) * ‖gradient h x - gradient h x₁‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_le_div_iff₀ two_pos (by positivity : (0 : ℝ) < 2 * L)]
    linarith [(le_div_iff₀ hL).1 hτL]
  have hcross :
      ⟪ContinuousLinearMap.adjoint A z₀, x - x₁⟫_ℝ -
        ⟪A ((2 : ℝ) • x₁ - x₀ + τ • (gradient h x₀ - gradient h x₁)), z - z₁⟫_ℝ +
        ⟪z, A x₁⟫_ℝ - ⟪z₁, A x⟫_ℝ =
      -⟪z - z₀, A (x - x₀)⟫_ℝ + ⟪z - z₁, A (x - x₁)⟫_ℝ + ⟪z₁ - z₀, A (x₁ - x₀)⟫_ℝ -
        τ * ⟪z - z₁, A (gradient h x₀ - gradient h x₁)⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left,
      real_inner_comm (z - z₁) (A ((2 : ℝ) • x₁ - x₀ + τ • (gradient h x₀ - gradient h x₁)))]
    simp only [map_add, map_sub, map_smul, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_right]; ring
  have hgrad_id :
      ⟪gradient h x₀, x - x₁⟫_ℝ - τ * ⟪z - z₁, A (gradient h x₀ - gradient h x₁)⟫_ℝ =
      -⟪gradient h x - gradient h x₀, x - x₀⟫_ℝ + ⟪gradient h x - gradient h x₁, x - x₁⟫_ℝ +
        ⟪gradient h x - gradient h x₀, x₁ - x₀⟫_ℝ +
        τ * ⟪z - z₀, A (gradient h x - gradient h x₀)⟫_ℝ -
        τ * ⟪z - z₁, A (gradient h x - gradient h x₁)⟫_ℝ -
        τ * ⟪z₁ - z₀, A (gradient h x - gradient h x₀)⟫_ℝ + ⟪gradient h x₁, x - x₁⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]; ring
  rw [lagrangian_apply, lagrangian_apply, pd3oDist_apply, pd3oDist_apply, pd3oDist_apply]
  linarith

/-- Telescoping one-iteration inequality for Bregman PD3O obtained by dropping the nonnegative
residual distance term under 1-strong convexity and `BregmanPD3OStepCond`:
`L(x₁, z) - L(x, z₁) ≤ d_pd3o(x, ∇h(x), z; x₀, ∇h(x₀), z₀)
  - d_pd3o(x, ∇h(x), z; x₁, ∇h(x₁), z₁)`. -/
theorem bregmanPD3OStep_one_iter_le {φP f : E → EReal} {φD g : F → EReal} {h : E → ℝ}
    {q qStar : F → ℝ} (hq : IsDualNormPair q qStar) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * ‖u‖) {L τ σ : ℝ}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hφD_conv : ConvexOn ℝ (effDom φD) (fun v ↦ (φD v).toReal))
    (hφD_diff : ∀ v ∈ interior (effDom φD), DifferentiableAt ℝ (fun w ↦ (φD w).toReal) v)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hh_conv : ConvexOn ℝ univ h)
    (hh_diff : ∀ u : E, DifferentiableAt ℝ h u) (hL : 0 < L)
    (hh_ub : ∀ u v : E, h v - h u - ⟪gradient h u, v - u⟫_ℝ ≤ (L / 2) * ‖v - u‖ ^ 2)
    (hcond : BregmanPD3OStepCond q A L τ σ) {x₀ x₁ : E} {z₀ z₁ : F}
    (hx₀ : x₀ ∈ interior (effDom φP)) (hz₀ : z₀ ∈ interior (effDom φD))
    (hφP_sc : (1 / 2 : ℝ) * ‖x₁ - x₀‖ ^ 2 ≤ bregmanDist φP x₁ x₀)
    (hφD_sc : (1 / 2 : ℝ) * (q (z₁ - z₀)) ^ 2 ≤ bregmanDist φD z₁ z₀)
    (hstep : IsBregmanPD3OStep φP f φD g h A τ σ x₀ z₀ x₁ z₁)
    {x : E} (hx : x ∈ effDom f ∩ effDom φP)
    {z : F} (hz : z ∈ effDom (fenchelConjugate (innerₗ F) g) ∩ effDom φD) :
    lagrangian f g h A x₁ z - lagrangian f g h A x z₁ ≤
      pd3oDist φP φD A τ σ x (gradient h x) z x₀ (gradient h x₀) z₀ -
        pd3oDist φP φD A τ σ x (gradient h x) z x₁ (gradient h x₁) z₁ := by
  obtain ⟨hτ, hσ, hstepA, hτL⟩ := bregmanPD3OStepCond_iff.1 hcond
  have h1 := bregmanPD3OStep_one_iter hφP_conv hφP_diff hφD_conv hφD_diff hf_bot hf_conv hg_prop
    hh_conv hh_diff hL hh_ub hτ hσ hτL hx₀ hz₀ hstep hx hz
  have hnn := pd3oDist_nonneg (y := gradient h x) (y' := gradient h x₀) hq hbdd hτ hσ hstepA
    hφP_sc hφD_sc
  linarith

private lemma sum_range_sub_succ (D : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, (D j - D (j + 1)) = D 0 - D k := by
  induction k with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private lemma isBregmanPD3OSeq_mem_effDom {φP f : E → EReal} {φD g : F → EReal} {h : E → ℝ}
    {A : E →L[ℝ] F} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) {xSeq : ℕ → E} {zSeq : ℕ → F}
    (hseq : IsBregmanPD3OSeq φP f φD g h A τ σ xSeq zSeq) {i : ℕ} (hi : 1 ≤ i) :
    xSeq i ∈ effDom f ∧ zSeq i ∈ effDom (fenchelConjugate (innerₗ F) g) := by
  obtain ⟨_, _, hsteps⟩ := isBregmanPD3OSeq_iff.1 hseq
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨hp, hd⟩ := isBregmanPD3OStep_iff.1 (hsteps j)
  have hmp := mem_effDom_iff.1 (isBregmanProx_iff.1 hp).1.1
  have hmd := mem_effDom_iff.1 (isBregmanProx_iff.1 hd).1.1
  exact ⟨mem_effDom_iff.2 fun ht ↦ hmp (by rw [ht, EReal.coe_mul_top_of_pos hτ]),
    mem_effDom_iff.2 fun ht ↦ hmd (by rw [ht, EReal.coe_mul_top_of_pos hσ])⟩

/-- Ergodic `O(1/k)` convergence of Bregman PD3O: for every `k ≥ 1`, `x ∈ effDom f ∩ effDom φP`,
and `z ∈ effDom g⋆ ∩ effDom φD`, the Cesàro averages over `1 ≤ i ≤ k` satisfy
`L(x_avg^{(k)}, z) - L(x, z_avg^{(k)}) ≤ (3 / k) * ((2 / τ) d_p(x, x₀) + (1 / σ) d_d(z, z₀))`. -/
theorem bregmanPD3OSeq_ergodic_le {φP f : E → EReal} {φD g : F → EReal} {h : E → ℝ}
    {q qStar : F → ℝ} (hq : IsDualNormPair q qStar) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * ‖u‖) {L τ σ : ℝ}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hφD_conv : ConvexOn ℝ (effDom φD) (fun v ↦ (φD v).toReal))
    (hφD_diff : ∀ v ∈ interior (effDom φD), DifferentiableAt ℝ (fun w ↦ (φD w).toReal) v)
    (hφP_sc : ∀ u ∈ effDom φP, ∀ u' ∈ interior (effDom φP),
      (1 / 2 : ℝ) * ‖u - u'‖ ^ 2 ≤ bregmanDist φP u u')
    (hφD_sc : ∀ v ∈ effDom φD, ∀ v' ∈ interior (effDom φD),
      (1 / 2 : ℝ) * (q (v - v')) ^ 2 ≤ bregmanDist φD v v')
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hh_conv : ConvexOn ℝ univ h)
    (hh_diff : ∀ u : E, DifferentiableAt ℝ h u) (hL : 0 < L)
    (hh_ub : ∀ u v : E, h v - h u - ⟪gradient h u, v - u⟫_ℝ ≤ (L / 2) * ‖v - u‖ ^ 2)
    (hcond : BregmanPD3OStepCond q A L τ σ) {xSeq : ℕ → E} {zSeq : ℕ → F}
    (hseq : IsBregmanPD3OSeq φP f φD g h A τ σ xSeq zSeq) {k : ℕ} (hk : 1 ≤ k)
    {x : E} (hx : x ∈ effDom f ∩ effDom φP)
    {z : F} (hz : z ∈ effDom (fenchelConjugate (innerₗ F) g) ∩ effDom φD) :
    lagrangian f g h A ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xSeq i) z -
        lagrangian f g h A x ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i) ≤
      (3 / (k : ℝ)) * ((2 / τ) * bregmanDist φP x (xSeq 0) +
        (1 / σ) * bregmanDist φD z (zSeq 0)) := by
  obtain ⟨hτ_pos, hσ_pos, hstepA, hτL⟩ := bregmanPD3OStepCond_iff.1 hcond
  obtain ⟨hx0_int, hz0_int, hsteps⟩ := isBregmanPD3OSeq_iff.1 hseq
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsum_w : ∑ _i ∈ Finset.Icc 1 k, (k : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_inv_cancel₀ hk_pos.ne']
  have hjensen_x : lagrangian f g h A ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xSeq i) z ≤
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, lagrangian f g h A (xSeq i) z := by
    have hj := (lagrangian_convex_left (g := g) A hf_bot hf_conv hh_conv z).map_sum_le
      (fun _ _ ↦ inv_nonneg.2 hk_pos.le) hsum_w (fun i hi ↦
        ⟨(isBregmanPD3OSeq_mem_effDom hτ_pos hσ_pos hseq (Finset.mem_Icc.1 hi).1).1, mem_univ _⟩)
    rw [← Finset.smul_sum] at hj; simpa only [smul_eq_mul, ← Finset.mul_sum] using hj
  have hjensen_z : (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, lagrangian f g h A x (zSeq i) ≤
      lagrangian f g h A x ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i) := by
    have hj := (lagrangian_concave_right (f := f) (h := h) A hg_prop x).le_map_sum
      (fun _ _ ↦ inv_nonneg.2 hk_pos.le) hsum_w (fun i hi ↦
        (isBregmanPD3OSeq_mem_effDom hτ_pos hσ_pos hseq (Finset.mem_Icc.1 hi).1).2)
    rw [← Finset.smul_sum (r := (k : ℝ)⁻¹) (f := zSeq)] at hj
    simpa only [smul_eq_mul, ← Finset.mul_sum] using hj
  set D : ℕ → ℝ := fun j ↦
    pd3oDist φP φD A τ σ x (gradient h x) z (xSeq j) (gradient h (xSeq j)) (zSeq j)
  have hstep_le : ∀ j : ℕ, lagrangian f g h A (xSeq (j + 1)) z -
      lagrangian f g h A x (zSeq (j + 1)) ≤ D j - D (j + 1) := fun j ↦ by
    have hint := isBregmanPD3OSeq_mem_interior hseq j
    have hint1 := isBregmanPD3OSeq_mem_interior hseq (j + 1)
    exact bregmanPD3OStep_one_iter_le hq hbdd hφP_conv hφP_diff hφD_conv hφD_diff hf_bot hf_conv
      hg_prop hh_conv hh_diff hL hh_ub hcond hint.1 hint.2 (hφP_sc _ (interior_subset hint1.1) _
      hint.1) (hφD_sc _ (interior_subset hint1.2) _ hint.2) (hsteps j) hx hz
  have hsum_eq : ∑ i ∈ Finset.Icc 1 k, (lagrangian f g h A (xSeq i) z -
        lagrangian f g h A x (zSeq i)) = ∑ j ∈ Finset.range k,
        (lagrangian f g h A (xSeq (j + 1)) z - lagrangian f g h A x (zSeq (j + 1))) :=
    Finset.sum_bij (fun i _ ↦ i - 1)
      (fun i hi ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hi; omega))
      (fun i₁ hi₁ i₂ hi₂ _ ↦ by have := Finset.mem_Icc.1 hi₁; have := Finset.mem_Icc.1 hi₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hj; omega⟩,
        by omega⟩) (fun i hi ↦ by rw [show i - 1 + 1 = i by have := Finset.mem_Icc.1 hi; omega])
  have hsum_le : ∑ i ∈ Finset.Icc 1 k,
      (lagrangian f g h A (xSeq i) z - lagrangian f g h A x (zSeq i)) ≤ D 0 := by
    have ht := (Finset.sum_le_sum fun j _ ↦ hstep_le j).trans_eq (sum_range_sub_succ D k)
    have hDk := pd3oDist_nonneg (y := gradient h x) (y' := gradient h (xSeq k)) hq hbdd
      hτ_pos hσ_pos hstepA (hφP_sc x hx.2 (xSeq k) (isBregmanPD3OSeq_mem_interior hseq k).1)
      (hφD_sc z hz.2 (zSeq k) (isBregmanPD3OSeq_mem_interior hseq k).2)
    linarith [hsum_eq]
  have hD0_le : D 0 ≤
      3 * ((2 / τ) * bregmanDist φP x (xSeq 0) + (1 / σ) * bregmanDist φD z (zSeq 0)) := by
    have h3 := pd3oDist_le_three_mul (y := gradient h x) (y' := gradient h (xSeq 0)) hq hbdd
      hτ_pos hσ_pos hstepA (hφP_sc x hx.2 (xSeq 0) hx0_int) (hφD_sc z hz.2 (zSeq 0) hz0_int)
    have hlip := norm_grad_sub_le_of_quad_upper hL hh_conv hh_diff hh_ub x (xSeq 0)
    have hlip_sq : ‖gradient h x - gradient h (xSeq 0)‖ ^ 2 ≤ L ^ 2 * ‖x - xSeq 0‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip 2
    have hτL_sq : τ * L ^ 2 ≤ 1 / τ := by
      have hsq1 := pow_le_pow_left₀ (mul_nonneg hτ_pos.le hL.le) ((le_div_iff₀ hL).1 hτL) 2
      rw [le_div_iff₀ hτ_pos]; nlinarith
    have hgrad_bound : (3 * τ / 2) * ‖gradient h x - gradient h (xSeq 0)‖ ^ 2 ≤
        (3 / τ) * bregmanDist φP x (xSeq 0) := by
      have hm1 := mul_le_mul_of_nonneg_left hlip_sq (by positivity : (0 : ℝ) ≤ 3 * τ / 2)
      have hm2 := mul_le_mul (mul_le_mul_of_nonneg_left hτL_sq (by norm_num : (0 : ℝ) ≤ 3))
        (hφP_sc x hx.2 (xSeq 0) hx0_int) (by positivity) (by positivity)
      linarith [show (3 * τ / 2) * (L ^ 2 * ‖x - xSeq 0‖ ^ 2) =
          3 * (τ * L ^ 2) * ((1 / 2 : ℝ) * ‖x - xSeq 0‖ ^ 2) by ring,
        show 3 * (1 / τ) * bregmanDist φP x (xSeq 0) = (3 / τ) * bregmanDist φP x (xSeq 0) by ring]
    linarith [show (3 / τ) * bregmanDist φP x (xSeq 0) + (3 / σ) * bregmanDist φD z (zSeq 0) +
        (3 / τ) * bregmanDist φP x (xSeq 0) =
        3 * ((2 / τ) * bregmanDist φP x (xSeq 0) + (1 / σ) * bregmanDist φD z (zSeq 0)) by ring]
  have hdiff_sum : (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, lagrangian f g h A (xSeq i) z -
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, lagrangian f g h A x (zSeq i) = (k : ℝ)⁻¹ *
      ∑ i ∈ Finset.Icc 1 k, (lagrangian f g h A (xSeq i) z - lagrangian f g h A x (zSeq i)) := by
    rw [Finset.sum_sub_distrib, mul_sub]
  linarith [mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hk_pos.le),
    mul_le_mul_of_nonneg_left hD0_le (inv_nonneg.2 hk_pos.le),
    show (k : ℝ)⁻¹ * (3 * ((2 / τ) * bregmanDist φP x (xSeq 0) +
      (1 / σ) * bregmanDist φD z (zSeq 0))) = (3 / (k : ℝ)) *
      ((2 / τ) * bregmanDist φP x (xSeq 0) + (1 / σ) * bregmanDist φD z (zSeq 0)) by ring]

/-- Saddle-point specialization of `bregmanPD3OSeq_ergodic_le`: at any saddle point
`(xStar, zStar) ∈ effDom φP × effDom φD`, the ergodic primal–dual gap is nonnegative and bounded
by `(3 / k) * ((2 / τ) d_p(xStar, x₀) + (1 / σ) d_d(zStar, z₀))`. -/
theorem bregmanPD3OSeq_ergodic_saddle_le {φP f : E → EReal} {φD g : F → EReal} {h : E → ℝ}
    {q qStar : F → ℝ} (hq : IsDualNormPair q qStar) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * ‖u‖) {L τ σ : ℝ}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hφD_conv : ConvexOn ℝ (effDom φD) (fun v ↦ (φD v).toReal))
    (hφD_diff : ∀ v ∈ interior (effDom φD), DifferentiableAt ℝ (fun w ↦ (φD w).toReal) v)
    (hφP_sc : ∀ u ∈ effDom φP, ∀ u' ∈ interior (effDom φP),
      (1 / 2 : ℝ) * ‖u - u'‖ ^ 2 ≤ bregmanDist φP u u')
    (hφD_sc : ∀ v ∈ effDom φD, ∀ v' ∈ interior (effDom φD),
      (1 / 2 : ℝ) * (q (v - v')) ^ 2 ≤ bregmanDist φD v v')
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hh_conv : ConvexOn ℝ univ h)
    (hh_diff : ∀ u : E, DifferentiableAt ℝ h u) (hL : 0 < L)
    (hh_ub : ∀ u v : E, h v - h u - ⟪gradient h u, v - u⟫_ℝ ≤ (L / 2) * ‖v - u‖ ^ 2)
    (hcond : BregmanPD3OStepCond q A L τ σ) {xSeq : ℕ → E} {zSeq : ℕ → F}
    (hseq : IsBregmanPD3OSeq φP f φD g h A τ σ xSeq zSeq) {k : ℕ} (hk : 1 ≤ k)
    {xStar : E} {zStar : F} (hsad : IsSaddlePoint f g univ h A xStar zStar)
    (hxStar : xStar ∈ effDom φP) (hzStar : zStar ∈ effDom φD) :
    0 ≤ lagrangian f g h A ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xSeq i) zStar -
          lagrangian f g h A xStar ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i) ∧
      lagrangian f g h A ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xSeq i) zStar -
          lagrangian f g h A xStar ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i) ≤
        (3 / (k : ℝ)) * ((2 / τ) * bregmanDist φP xStar (xSeq 0) +
          (1 / σ) * bregmanDist φD zStar (zSeq 0)) := by
  obtain ⟨hτ_pos, hσ_pos, _, _⟩ := bregmanPD3OStepCond_iff.1 hcond
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsum_w : ∑ _i ∈ Finset.Icc 1 k, (k : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_inv_cancel₀ hk_pos.ne']
  have hdom_f : Convex ℝ (effDom f) := by
    simpa [effDom_def] using TauCeti.convex_setOf_ne_top hf_conv
  have hdom_gs : Convex ℝ (effDom (fenchelConjugate (innerₗ F) g)) := by
    simpa [effDom_def] using
      TauCeti.convex_setOf_ne_top (TauCeti.convex_epigraph_fenchelConjugate (innerₗ F) g)
  have hx_avg_dom : ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xSeq i) ∈ effDom f ∩ (univ : Set E) := by
    refine ⟨?_, mem_univ _⟩; rw [Finset.smul_sum]
    exact hdom_f.sum_mem (fun _ _ ↦ inv_nonneg.2 hk_pos.le) hsum_w fun i hi ↦
      (isBregmanPD3OSeq_mem_effDom hτ_pos hσ_pos hseq (Finset.mem_Icc.1 hi).1).1
  have hz_avg_dom : ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i) ∈
      effDom (fenchelConjugate (innerₗ F) g) := by
    rw [Finset.smul_sum]
    exact hdom_gs.sum_mem (fun _ _ ↦ inv_nonneg.2 hk_pos.le) hsum_w fun i hi ↦
      (isBregmanPD3OSeq_mem_effDom hτ_pos hσ_pos hseq (Finset.mem_Icc.1 hi).1).2
  obtain ⟨hxS_dom, hzS_dom, hmax_z, hmin_x⟩ := isSaddlePoint_iff.1 hsad
  have h1 := hmax_z ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i)
  have h2 := hmin_x ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xSeq i)
  rw [erealLagrangian_of_mem_mem hxS_dom hz_avg_dom,
    erealLagrangian_of_mem_mem hxS_dom hzS_dom, EReal.coe_le_coe_iff] at h1
  rw [erealLagrangian_of_mem_mem hxS_dom hzS_dom,
    erealLagrangian_of_mem_mem hx_avg_dom hzS_dom, EReal.coe_le_coe_iff] at h2
  exact ⟨by linarith, bregmanPD3OSeq_ergodic_le hq hbdd hφP_conv hφP_diff hφD_conv hφD_diff
    hφP_sc hφD_sc hf_bot hf_conv hg_prop hh_conv hh_diff hL hh_ub hcond hseq hk
    ⟨hxS_dom.1, hxStar⟩ ⟨hzS_dom, hzStar⟩⟩

/-- Restricted merit-function `O(1/k)` convergence for Bregman PD3O ergodic iterates on compact
subsets `X ⊆ effDom φP` and `Z ⊆ effDom φD`. -/
theorem bregmanPD3OSeq_meritFun_ergodic_le {φP f : E → EReal} {φD g : F → EReal} {h : E → ℝ}
    {q qStar : F → ℝ} (hq : IsDualNormPair q qStar) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * ‖u‖) {L τ σ : ℝ}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hφP_cont : ContinuousOn (fun u ↦ (φP u).toReal) (effDom φP))
    (hφD_conv : ConvexOn ℝ (effDom φD) (fun v ↦ (φD v).toReal))
    (hφD_diff : ∀ v ∈ interior (effDom φD), DifferentiableAt ℝ (fun w ↦ (φD w).toReal) v)
    (hφD_cont : ContinuousOn (fun v ↦ (φD v).toReal) (effDom φD))
    (hφP_sc : ∀ u ∈ effDom φP, ∀ u' ∈ interior (effDom φP),
      (1 / 2 : ℝ) * ‖u - u'‖ ^ 2 ≤ bregmanDist φP u u')
    (hφD_sc : ∀ v ∈ effDom φD, ∀ v' ∈ interior (effDom φD),
      (1 / 2 : ℝ) * (q (v - v')) ^ 2 ≤ bregmanDist φD v v')
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hh_conv : ConvexOn ℝ univ h)
    (hh_diff : ∀ u : E, DifferentiableAt ℝ h u) (hL : 0 < L)
    (hh_ub : ∀ u v : E, h v - h u - ⟪gradient h u, v - u⟫_ℝ ≤ (L / 2) * ‖v - u‖ ^ 2)
    (hcond : BregmanPD3OStepCond q A L τ σ) {xSeq : ℕ → E} {zSeq : ℕ → F}
    (hseq : IsBregmanPD3OSeq φP f φD g h A τ σ xSeq zSeq) {k : ℕ} (hk : 1 ≤ k)
    {X : Set E} {Z : Set F} (hX_comp : IsCompact X) (hZ_comp : IsCompact Z)
    (hX_sub : X ⊆ effDom φP) (hZ_sub : Z ⊆ effDom φD) :
    meritFun f g univ h A X Z ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xSeq i)
        ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i) ≤
      (((3 / (k : ℝ)) * ((2 / τ) * sSup ((fun x ↦ bregmanDist φP x (xSeq 0)) '' X) +
        (1 / σ) * sSup ((fun z ↦ bregmanDist φD z (zSeq 0)) '' Z)) : ℝ) : EReal) := by
  obtain ⟨hτ_pos, hσ_pos, _, _⟩ := bregmanPD3OStepCond_iff.1 hcond
  obtain ⟨hx0_int, hz0_int, _⟩ := isBregmanPD3OSeq_iff.1 hseq
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsum_w : ∑ _i ∈ Finset.Icc 1 k, (k : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_inv_cancel₀ hk_pos.ne']
  have hdom_f : Convex ℝ (effDom f) := by
    simpa [effDom_def] using TauCeti.convex_setOf_ne_top hf_conv
  have hdom_gs : Convex ℝ (effDom (fenchelConjugate (innerₗ F) g)) := by
    simpa [effDom_def] using
      TauCeti.convex_setOf_ne_top (TauCeti.convex_epigraph_fenchelConjugate (innerₗ F) g)
  have hx_avg_dom : ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xSeq i) ∈ effDom f ∩ (univ : Set E) := by
    refine ⟨?_, mem_univ _⟩; rw [Finset.smul_sum]
    exact hdom_f.sum_mem (fun _ _ ↦ inv_nonneg.2 hk_pos.le) hsum_w fun i hi ↦
      (isBregmanPD3OSeq_mem_effDom hτ_pos hσ_pos hseq (Finset.mem_Icc.1 hi).1).1
  have hz_avg_dom : ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i) ∈
      effDom (fenchelConjugate (innerₗ F) g) := by
    rw [Finset.smul_sum]
    exact hdom_gs.sum_mem (fun _ _ ↦ inv_nonneg.2 hk_pos.le) hsum_w fun i hi ↦
      (isBregmanPD3OSeq_mem_effDom hτ_pos hσ_pos hseq (Finset.mem_Icc.1 hi).1).2
  have hcont_bregP : ContinuousOn (fun x ↦ bregmanDist φP x (xSeq 0)) (effDom φP) :=
    (hφP_cont.sub ((by fun_prop : Continuous fun x : E ↦
      (φP (xSeq 0)).toReal +
        ⟪gradient (fun w ↦ (φP w).toReal) (xSeq 0), x - xSeq 0⟫_ℝ).continuousOn)).congr
        fun x _ ↦ by
      dsimp only [Pi.sub_apply]; rw [bregmanDist_eq_inner (hφP_diff _ hx0_int) x]; ring
  have hcont_bregD : ContinuousOn (fun z ↦ bregmanDist φD z (zSeq 0)) (effDom φD) :=
    (hφD_cont.sub ((by fun_prop : Continuous fun z : F ↦
      (φD (zSeq 0)).toReal +
        ⟪gradient (fun w ↦ (φD w).toReal) (zSeq 0), z - zSeq 0⟫_ℝ).continuousOn)).congr
        fun z _ ↦ by
      dsimp only [Pi.sub_apply]; rw [bregmanDist_eq_inner (hφD_diff _ hz0_int) z]; ring
  have hX_bdd := (hX_comp.image_of_continuousOn (hcont_bregP.mono hX_sub)).bddAbove
  have hZ_bdd := (hZ_comp.image_of_continuousOn (hcont_bregD.mono hZ_sub)).bddAbove
  set c : ℝ := (3 / (k : ℝ)) * ((2 / τ) * sSup ((fun x ↦ bregmanDist φP x (xSeq 0)) '' X) +
    (1 / σ) * sSup ((fun z ↦ bregmanDist φD z (zSeq 0)) '' Z))
  have hpair : ∀ z' ∈ Z, ∀ x' ∈ X,
      erealLagrangian f g univ h A ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xSeq i) z' -
        erealLagrangian f g univ h A x' ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i) ≤
          (c : EReal) := fun z' hz'Z x' hx'X ↦ by
    by_cases hz' : z' ∈ effDom (fenchelConjugate (innerₗ F) g)
    · by_cases hx' : x' ∈ effDom f ∩ (univ : Set E)
      · rw [erealLagrangian_of_mem_mem hx_avg_dom hz', erealLagrangian_of_mem_mem hx' hz_avg_dom,
          ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have h1 := bregmanPD3OSeq_ergodic_le hq hbdd hφP_conv hφP_diff hφD_conv hφD_diff
          hφP_sc hφD_sc hf_bot hf_conv hg_prop hh_conv hh_diff hL hh_ub hcond hseq hk
          ⟨hx'.1, hX_sub hx'X⟩ ⟨hz', hZ_sub hz'Z⟩
        have hdx := le_csSup hX_bdd ⟨x', hx'X, rfl⟩
        have hdz := le_csSup hZ_bdd ⟨z', hz'Z, rfl⟩
        exact h1.trans (by dsimp only [c]; gcongr)
      · rw [erealLagrangian_of_notMem hx', EReal.sub_top]; exact bot_le
    · rw [erealLagrangian_of_mem_notMem hx_avg_dom hz', EReal.bot_sub]; exact bot_le
  rw [meritFun_apply]
  set S := ⨆ z' ∈ Z, erealLagrangian f g univ h A ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xSeq i) z'
  set I := ⨅ x' ∈ X, erealLagrangian f g univ h A x' ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i)
  by_cases hI_top : I = ⊤; · rw [hI_top, EReal.sub_top]; exact bot_le
  by_cases hS_bot : S = ⊥; · rw [hS_bot, EReal.bot_sub]; exact bot_le
  obtain ⟨x₀, hx₀X, hx₀_top⟩ : ∃ x' ∈ X,
      erealLagrangian f g univ h A x' ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i) ≠ ⊤ := by
    by_contra hno; push Not at hno
    exact hI_top (eq_top_iff.2 (le_iInf₂ fun x hx ↦ (hno x hx).ge))
  obtain ⟨z₀, hz₀Z, _⟩ : ∃ z' ∈ Z,
      erealLagrangian f g univ h A ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xSeq i) z' ≠ ⊥ := by
    by_contra hno; push Not at hno
    exact hS_bot (eq_bot_iff.2 (iSup₂_le fun z hz ↦ (hno z hz).le))
  have hne_bot : ∀ x' ∈ X,
      erealLagrangian f g univ h A x' ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i) ≠ ⊥ := by
    intro x' hx' hb
    have hzx := hpair z₀ hz₀Z x' hx'; rw [hb, sub_eq_add_neg, EReal.neg_bot] at hzx
    cases hz : erealLagrangian f g univ h A ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xSeq i) z₀ <;>
      simp_all
  have hS_le : ∀ x' ∈ X,
      erealLagrangian f g univ h A x' ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i) ≠ ⊤ →
      S ≤ (c : EReal) +
        erealLagrangian f g univ h A x' ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i) := by
    intro x' hx' hvt
    refine iSup₂_le fun z' hz' ↦ ?_
    have h' := hpair z' hz' x' hx'
    rw [← EReal.coe_toReal hvt (hne_bot x' hx')] at h' ⊢
    exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1 h'
  have hS_top : S ≠ ⊤ := fun hSt ↦ by
    have h0 := hS_le x₀ hx₀X hx₀_top
    rw [hSt, ← EReal.coe_toReal hx₀_top (hne_bot x₀ hx₀X), ← EReal.coe_add, top_le_iff] at h0
    exact EReal.coe_ne_top _ h0
  have hI_ge : ((S.toReal - c : ℝ) : EReal) ≤ I := le_iInf₂ fun x' hx' ↦ by
    rcases eq_or_ne
        (erealLagrangian f g univ h A x' ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i)) ⊤ with
      hvt | hvt
    · rw [hvt]; exact le_top
    have hS_x := hS_le x' hx' hvt; have hvb := hne_bot x' hx'
    rw [← EReal.coe_toReal hS_top hS_bot, ← EReal.coe_toReal hvt hvb, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hS_x
    rw [← EReal.coe_toReal hvt hvb, EReal.coe_le_coe_iff]; linarith
  have hI_bot : I ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot _ (le_bot_iff.1 (hI_ge.trans_eq hb))
  rw [← EReal.coe_toReal hS_top hS_bot, ← EReal.coe_toReal hI_top hI_bot, ← EReal.coe_sub,
    EReal.coe_le_coe_iff]
  rw [← EReal.coe_toReal hI_top hI_bot, EReal.coe_le_coe_iff] at hI_ge; linarith

/-- Restricted merit-function `O(1/k)` convergence with nonnegativity at any saddle point
`(xStar, zStar) ∈ X × Z` for Bregman PD3O ergodic iterates. -/
theorem bregmanPD3OSeq_meritFun_ergodic_saddle_le {φP f : E → EReal} {φD g : F → EReal}
    {h : E → ℝ} {q qStar : F → ℝ} (hq : IsDualNormPair q qStar) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * ‖u‖) {L τ σ : ℝ}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hφP_cont : ContinuousOn (fun u ↦ (φP u).toReal) (effDom φP))
    (hφD_conv : ConvexOn ℝ (effDom φD) (fun v ↦ (φD v).toReal))
    (hφD_diff : ∀ v ∈ interior (effDom φD), DifferentiableAt ℝ (fun w ↦ (φD w).toReal) v)
    (hφD_cont : ContinuousOn (fun v ↦ (φD v).toReal) (effDom φD))
    (hφP_sc : ∀ u ∈ effDom φP, ∀ u' ∈ interior (effDom φP),
      (1 / 2 : ℝ) * ‖u - u'‖ ^ 2 ≤ bregmanDist φP u u')
    (hφD_sc : ∀ v ∈ effDom φD, ∀ v' ∈ interior (effDom φD),
      (1 / 2 : ℝ) * (q (v - v')) ^ 2 ≤ bregmanDist φD v v')
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hh_conv : ConvexOn ℝ univ h)
    (hh_diff : ∀ u : E, DifferentiableAt ℝ h u) (hL : 0 < L)
    (hh_ub : ∀ u v : E, h v - h u - ⟪gradient h u, v - u⟫_ℝ ≤ (L / 2) * ‖v - u‖ ^ 2)
    (hcond : BregmanPD3OStepCond q A L τ σ) {xSeq : ℕ → E} {zSeq : ℕ → F}
    (hseq : IsBregmanPD3OSeq φP f φD g h A τ σ xSeq zSeq) {k : ℕ} (hk : 1 ≤ k)
    {X : Set E} {Z : Set F} (hX_comp : IsCompact X) (hZ_comp : IsCompact Z)
    (hX_sub : X ⊆ effDom φP) (hZ_sub : Z ⊆ effDom φD)
    {xStar : E} {zStar : F} (hsad : IsSaddlePoint f g univ h A xStar zStar)
    (hxStar : xStar ∈ X) (hzStar : zStar ∈ Z) :
    0 ≤ meritFun f g univ h A X Z ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xSeq i)
          ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i) ∧
      meritFun f g univ h A X Z ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, xSeq i)
          ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, zSeq i) ≤
        (((3 / (k : ℝ)) * ((2 / τ) * sSup ((fun x ↦ bregmanDist φP x (xSeq 0)) '' X) +
          (1 / σ) * sSup ((fun z ↦ bregmanDist φD z (zSeq 0)) '' Z)) : ℝ) : EReal) :=
  ⟨meritFun_nonneg_of_mem hsad hxStar hzStar _ _,
    bregmanPD3OSeq_meritFun_ergodic_le hq hbdd hφP_conv hφP_diff hφP_cont hφD_conv hφD_diff
      hφD_cont hφP_sc hφD_sc hf_bot hf_conv hg_prop hh_conv hh_diff hL hh_ub hcond hseq hk
      hX_comp hZ_comp hX_sub hZ_sub⟩

end OneIterAndErgodic

section Reductions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma gradient_const_zero (u : E) : gradient (fun _ : E ↦ (0 : ℝ)) u = 0 := by
  have hg : HasGradientAt (fun _ : E ↦ (0 : ℝ)) (0 : E) u := by
    rw [hasGradientAt_iff_hasFDerivAt]; simpa using hasFDerivAt_const (0 : ℝ) u
  exact hg.gradient

/-- One step of the Bregman primal PDHG algorithm:
`x₁ = prox_{τ f}^{φP}(x₀, τ Aᵀ z₀)` and `z₁ = prox_{σ g⋆}^{φD}(z₀, -σ A(2 x₁ - x₀))`. -/
def IsBregmanPDHGStep (φP f : E → EReal) (φD g : F → EReal) (A : E →L[ℝ] F) (τ σ : ℝ)
    (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) : Prop :=
  IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • ContinuousLinearMap.adjoint A z₀) x₁ ∧
    IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
      (-(σ • A ((2 : ℝ) • x₁ - x₀))) z₁

theorem isBregmanPDHGStep_def (φP f : E → EReal) (φD g : F → EReal) (A : E →L[ℝ] F) (τ σ : ℝ)
    (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsBregmanPDHGStep φP f φD g A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • ContinuousLinearMap.adjoint A z₀) x₁ ∧
        IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
          (-(σ • A ((2 : ℝ) • x₁ - x₀))) z₁ := by rfl

@[simp, grind =] theorem isBregmanPDHGStep_iff {φP f : E → EReal} {φD g : F → EReal}
    {A : E →L[ℝ] F} {τ σ : ℝ} {x₀ : E} {z₀ : F} {x₁ : E} {z₁ : F} :
    IsBregmanPDHGStep φP f φD g A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • ContinuousLinearMap.adjoint A z₀) x₁ ∧
        IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
          (-(σ • A ((2 : ℝ) • x₁ - x₀))) z₁ := by rfl

/-- Setting `h = 0` reduces Bregman PD3O to Bregman primal PDHG. -/
theorem isBregmanPD3OStep_zero_h_iff (φP f : E → EReal) (φD g : F → EReal) (A : E →L[ℝ] F)
    (τ σ : ℝ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsBregmanPD3OStep φP f φD g (fun _ ↦ (0 : ℝ)) A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanPDHGStep φP f φD g A τ σ x₀ z₀ x₁ z₁ := by
  simp [isBregmanPD3OStep_iff, isBregmanPDHGStep_iff, gradient_const_zero]

/-- Setting `g = 0` with `z₀ = 0` forces `z₁ = 0` and reduces the primal update of Bregman PD3O to
the Bregman proximal gradient step `x₁ = prox_{τ f}^{φP}(x₀, τ ∇h(x₀))`. -/
theorem isBregmanPD3OStep_zero_g_iff {φP f : E → EReal} {φD : F → EReal} {h : E → ℝ}
    {A : E →L[ℝ] F} {τ σ : ℝ} (hσ : 0 < σ) (h0_int : (0 : F) ∈ interior (effDom φD))
    (x₀ x₁ : E) (z₁ : F) :
    IsBregmanPD3OStep φP f φD (fun _ ↦ (0 : EReal)) h A τ σ x₀ 0 x₁ z₁ ↔
      IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • gradient h x₀) x₁ ∧ z₁ = 0 := by
  rw [isBregmanPD3OStep_iff, map_zero, smul_zero, zero_add,
    VariationalAnalysis.fenchelConjugate_const_zero]
  refine and_congr Iff.rfl ?_; rw [isBregmanProx_iff]
  refine ⟨fun ⟨⟨hz_dom, _⟩, _⟩ ↦ ?_, ?_⟩
  · by_contra hne
    rw [mem_effDom_iff, VariationalAnalysis.charIndicator_of_notMem (by simpa using hne),
      EReal.coe_mul_top_of_pos hσ] at hz_dom; exact hz_dom rfl
  · rintro rfl; refine ⟨⟨?_, h0_int⟩, fun v hv ↦ ?_⟩
    · rw [mem_effDom_iff, VariationalAnalysis.charIndicator_of_mem (mem_singleton 0), mul_zero]
      exact EReal.coe_ne_top 0
    · have hv0 : v = 0 := by
        by_contra hne; have hdom := hv.1
        rw [mem_effDom_iff, VariationalAnalysis.charIndicator_of_notMem (by simpa using hne),
          EReal.coe_mul_top_of_pos hσ] at hdom; exact hdom rfl
      subst hv0; exact le_rfl

/-- One step of the Bregman Loris–Verhoeven algorithm:
`x₁ ∈ argmin_{x ∈ effDom φP} (⟪∇h(x₀) + Aᵀ z₀, x⟫ + (1/τ) d_p(x, x₀))` with
`x₁ ∈ interior (effDom φP)`, and
`z₁ = prox_{σ g⋆}^{φD}(z₀, -σ A(2 x₁ - x₀ + τ (∇h(x₀) - ∇h(x₁))))`. -/
def IsBregmanLVStep (φP : E → EReal) (φD g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F)
    (τ σ : ℝ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) : Prop :=
  (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
      ⟪gradient h x₀ + ContinuousLinearMap.adjoint A z₀, x₁⟫_ℝ + (1 / τ) * bregmanDist φP x₁ x₀ ≤
        ⟪gradient h x₀ + ContinuousLinearMap.adjoint A z₀, x⟫_ℝ + (1 / τ) * bregmanDist φP x x₀) ∧
    IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
      (-(σ • A ((2 : ℝ) • x₁ - x₀ + τ • (gradient h x₀ - gradient h x₁)))) z₁

theorem isBregmanLVStep_def (φP : E → EReal) (φD g : F → EReal) (h : E → ℝ) (A : E →L[ℝ] F)
    (τ σ : ℝ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsBregmanLVStep φP φD g h A τ σ x₀ z₀ x₁ z₁ ↔
      (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
          ⟪gradient h x₀ + ContinuousLinearMap.adjoint A z₀, x₁⟫_ℝ +
              (1 / τ) * bregmanDist φP x₁ x₀ ≤
            ⟪gradient h x₀ + ContinuousLinearMap.adjoint A z₀, x⟫_ℝ +
              (1 / τ) * bregmanDist φP x x₀) ∧
        IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
          (-(σ • A ((2 : ℝ) • x₁ - x₀ + τ • (gradient h x₀ - gradient h x₁)))) z₁ := by rfl

@[simp, grind =] theorem isBregmanLVStep_iff {φP : E → EReal} {φD g : F → EReal} {h : E → ℝ}
    {A : E →L[ℝ] F} {τ σ : ℝ} {x₀ : E} {z₀ : F} {x₁ : E} {z₁ : F} :
    IsBregmanLVStep φP φD g h A τ σ x₀ z₀ x₁ z₁ ↔
      (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
          ⟪gradient h x₀ + ContinuousLinearMap.adjoint A z₀, x₁⟫_ℝ +
              (1 / τ) * bregmanDist φP x₁ x₀ ≤
            ⟪gradient h x₀ + ContinuousLinearMap.adjoint A z₀, x⟫_ℝ +
              (1 / τ) * bregmanDist φP x x₀) ∧
        IsBregmanProx φD (fun v ↦ (σ : EReal) * fenchelConjugate (innerₗ F) g v) z₀
          (-(σ • A ((2 : ℝ) • x₁ - x₀ + τ • (gradient h x₀ - gradient h x₁)))) z₁ := by rfl

/-- Setting `f = 0` for `τ > 0` reduces Bregman PD3O to the Bregman Loris–Verhoeven algorithm
`IsBregmanLVStep`. -/
theorem isBregmanPD3OStep_zero_f_iff {φP : E → EReal} {φD g : F → EReal} {h : E → ℝ}
    {A : E →L[ℝ] F} {τ σ : ℝ} (hτ : 0 < τ) (x₀ : E) (z₀ : F) (x₁ : E) (z₁ : F) :
    IsBregmanPD3OStep φP (fun _ ↦ (0 : EReal)) φD g h A τ σ x₀ z₀ x₁ z₁ ↔
      IsBregmanLVStep φP φD g h A τ σ x₀ z₀ x₁ z₁ := by
  rw [isBregmanPD3OStep_iff, isBregmanLVStep_iff]
  refine and_congr ?_ Iff.rfl; rw [isBregmanProx_iff]
  have hdom : effDom (fun _ : E ↦ (τ : EReal) * (0 : EReal)) = univ := by
    ext u; simp [mem_effDom_iff]
  rw [hdom, univ_inter, univ_inter]
  refine and_congr Iff.rfl (forall₂_congr fun x _ ↦ ?_)
  simp only [mul_zero, EReal.toReal_zero, zero_add, inner_add_left, real_inner_smul_left]
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hle (one_div_nonneg.2 hτ.le)
    field_simp [hτ.ne'] at hmul ⊢; linarith
  · have hmul := mul_le_mul_of_nonneg_left hle hτ.le
    field_simp [hτ.ne'] at hmul ⊢; linarith

/-- One step of the new Bregman proximal gradient variant:
`x₁ ∈ argmin_{x ∈ effDom φP} (⟪∇h(x₀) + z₀, x⟫ + (1/τ) d_p(x, x₀))` with
`x₁ ∈ interior (effDom φP)`, and
`z₁ = prox_{τ⁻¹ g⋆}^{φD}(z₀, -(1/τ)(2 x₁ - x₀) - (∇h(x₀) - ∇h(x₁)))`. -/
def IsNewBregmanPGStep (φP φD g : E → EReal) (h : E → ℝ) (τ : ℝ) (x₀ z₀ x₁ z₁ : E) : Prop :=
  (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
      ⟪gradient h x₀ + z₀, x₁⟫_ℝ + (1 / τ) * bregmanDist φP x₁ x₀ ≤
        ⟪gradient h x₀ + z₀, x⟫_ℝ + (1 / τ) * bregmanDist φP x x₀) ∧
    IsBregmanProx φD (fun v ↦ ((1 / τ : ℝ) : EReal) * fenchelConjugate (innerₗ E) g v) z₀
      (-((1 / τ) • ((2 : ℝ) • x₁ - x₀)) - (gradient h x₀ - gradient h x₁)) z₁

theorem isNewBregmanPGStep_def (φP φD g : E → EReal) (h : E → ℝ) (τ : ℝ) (x₀ z₀ x₁ z₁ : E) :
    IsNewBregmanPGStep φP φD g h τ x₀ z₀ x₁ z₁ ↔
      (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
          ⟪gradient h x₀ + z₀, x₁⟫_ℝ + (1 / τ) * bregmanDist φP x₁ x₀ ≤
            ⟪gradient h x₀ + z₀, x⟫_ℝ + (1 / τ) * bregmanDist φP x x₀) ∧
        IsBregmanProx φD (fun v ↦ ((1 / τ : ℝ) : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-((1 / τ) • ((2 : ℝ) • x₁ - x₀)) - (gradient h x₀ - gradient h x₁)) z₁ := by rfl

@[simp, grind =] theorem isNewBregmanPGStep_iff {φP φD g : E → EReal} {h : E → ℝ} {τ : ℝ}
    {x₀ z₀ x₁ z₁ : E} :
    IsNewBregmanPGStep φP φD g h τ x₀ z₀ x₁ z₁ ↔
      (x₁ ∈ interior (effDom φP) ∧ ∀ x ∈ effDom φP,
          ⟪gradient h x₀ + z₀, x₁⟫_ℝ + (1 / τ) * bregmanDist φP x₁ x₀ ≤
            ⟪gradient h x₀ + z₀, x⟫_ℝ + (1 / τ) * bregmanDist φP x x₀) ∧
        IsBregmanProx φD (fun v ↦ ((1 / τ : ℝ) : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-((1 / τ) • ((2 : ℝ) • x₁ - x₀)) - (gradient h x₀ - gradient h x₁)) z₁ := by rfl

/-- Setting `A = I` and `σ = 1 / τ` (`τ > 0`) reduces Bregman Loris–Verhoeven to the new Bregman
proximal gradient algorithm `IsNewBregmanPGStep`. -/
theorem isBregmanLVStep_id_iff {φP φD g : E → EReal} {h : E → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (x₀ z₀ x₁ z₁ : E) :
    IsBregmanLVStep φP φD g h (ContinuousLinearMap.id ℝ E) τ (1 / τ) x₀ z₀ x₁ z₁ ↔
      IsNewBregmanPGStep φP φD g h τ x₀ z₀ x₁ z₁ := by
  have hadj : ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ E) =
      ContinuousLinearMap.id ℝ E := ContinuousLinearMap.adjoint_id
  have hvec : -((1 / τ) • ((2 : ℝ) • x₁ - x₀ + τ • (gradient h x₀ - gradient h x₁))) =
      -((1 / τ) • ((2 : ℝ) • x₁ - x₀)) - (gradient h x₀ - gradient h x₁) := by
    rw [smul_add, smul_smul, one_div_mul_cancel hτ.ne', one_smul, neg_add, ← sub_eq_add_neg]
  simp only [isBregmanLVStep_iff, isNewBregmanPGStep_iff, hadj, ContinuousLinearMap.id_apply, hvec]

/-- Setting `f = 0`, `A = I`, and `σ = 1 / τ` (`τ > 0`) reduces Bregman PD3O directly to
`IsNewBregmanPGStep`. -/
theorem isBregmanPD3OStep_zero_f_id_iff {φP φD g : E → EReal} {h : E → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (x₀ z₀ x₁ z₁ : E) :
    IsBregmanPD3OStep φP (fun _ ↦ (0 : EReal)) φD g h (ContinuousLinearMap.id ℝ E) τ (1 / τ)
        x₀ z₀ x₁ z₁ ↔
      IsNewBregmanPGStep φP φD g h τ x₀ z₀ x₁ z₁ :=
  (isBregmanPD3OStep_zero_f_iff hτ x₀ z₀ x₁ z₁).trans (isBregmanLVStep_id_iff hτ x₀ z₀ x₁ z₁)

/-- Euclidean recovery of the classical proximal gradient method from `IsNewBregmanPGStep` via
Moreau decomposition: when `φP = φD = halfNormSq`, `g ∈ Γ₀(E)`, and `τ > 0`, a step
`(x₀, z₀) ↦ (x₁, z₁)` satisfies `x₁ = x₀ - τ • (z₀ + ∇h(x₀))` and
`x₁ - τ • (z₁ + ∇h(x₁)) = proximalOp g τ (x₁ - τ • ∇h(x₁))`. -/
theorem isNewBregmanPGStep_halfNormSq_proximalGrad {g : E → EReal} (hg : InGamma0 g)
    {h : E → ℝ} {τ : ℝ≥0} (hτ : 0 < τ) {x₀ z₀ x₁ z₁ : E}
    (hstep : IsNewBregmanPGStep halfNormSq halfNormSq g h (τ : ℝ) x₀ z₀ x₁ z₁) :
    x₁ = x₀ - (τ : ℝ) • (z₀ + gradient h x₀) ∧
      x₁ - (τ : ℝ) • (z₁ + gradient h x₁) = proximalOp g τ (x₁ - (τ : ℝ) • gradient h x₁) := by
  obtain ⟨⟨_, hmin_p⟩, hdual⟩ := isNewBregmanPGStep_iff.1 hstep
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.2 hτ
  have hdom : effDom (halfNormSq : E → EReal) = univ := by
    ext u; simp [mem_effDom_iff, VariationalAnalysis.halfNormSq_ne_top]
  have hprimal_prox : IsBregmanProx halfNormSq (fun _ : E ↦ (0 : EReal)) x₀
      ((τ : ℝ) • (gradient h x₀ + z₀)) x₁ := by
    rw [isBregmanProx_iff, hdom, interior_univ]
    refine ⟨⟨by simp [mem_effDom_iff], mem_univ _⟩, fun x _ ↦ ?_⟩
    have hmul := mul_le_mul_of_nonneg_left (hmin_p x (by rw [hdom]; exact mem_univ x)) hτ_pos.le
    rw [real_inner_smul_left, real_inner_smul_left, EReal.toReal_zero, zero_add, zero_add]
    field_simp [hτ_pos.ne'] at hmul ⊢; linarith
  have hx1 : x₁ = x₀ - (τ : ℝ) • (z₀ + gradient h x₀) := by
    have hprox_eq := (isBregmanProx_halfNormSq_iff VariationalAnalysis.inGamma0_const_zero
      x₀ ((τ : ℝ) • (gradient h x₀ + z₀)) x₁).1 hprimal_prox
    set y₀ : E := x₀ - (τ : ℝ) • (gradient h x₀ + z₀)
    have hzero_prox : y₀ = proximalOp (fun _ : E ↦ (0 : EReal)) 1 y₀ :=
      (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
        ((VariationalAnalysis.isProperPotential_def _).mpr
          ⟨fun _ ↦ EReal.zero_ne_bot, (0 : E), EReal.zero_ne_top⟩)
        VariationalAnalysis.inGamma0_const_zero.convex_epigraph
        VariationalAnalysis.inGamma0_const_zero.lowerSemicontinuous zero_lt_one).2
        (by rw [sub_self, smul_zero, TauCeti.mem_subdifferential_iff]
            exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun _ ↦ by simp⟩)
    rw [hprox_eq, ← hzero_prox]; dsimp only [y₀]; rw [add_comm (gradient h x₀) z₀]
  have hz1_prox : z₁ = proximalOp (fenchelConjugate (innerₗ E) g) τ⁻¹
      ((τ : ℝ)⁻¹ • (x₁ - (τ : ℝ) • gradient h x₁)) := by
    have harg : -((1 / (τ : ℝ)) • ((2 : ℝ) • x₁ - x₀)) - (gradient h x₀ - gradient h x₁) =
        ((τ⁻¹ : ℝ≥0) : ℝ) • (-((2 : ℝ) • x₁ - x₀ + (τ : ℝ) • (gradient h x₀ - gradient h x₁))) := by
      rw [NNReal.coe_inv, smul_neg, smul_add, smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul,
        one_div, neg_add, ← sub_eq_add_neg]
    rw [harg, show (fun v ↦ ((1 / (τ : ℝ) : ℝ) : EReal) * fenchelConjugate (innerₗ E) g v) =
        fun v ↦ (((τ⁻¹ : ℝ≥0) : ℝ) : EReal) * fenchelConjugate (innerₗ E) g v by
        ext v; simp [one_div]] at hdual
    have heq := (isBregmanProx_halfNormSq_smul_iff hg.fenchelConjugate (inv_pos.2 hτ) z₀
      (-((2 : ℝ) • x₁ - x₀ + (τ : ℝ) • (gradient h x₀ - gradient h x₁))) z₁).1 hdual
    have hsub : (2 : ℝ) • x₁ - x₀ + (τ : ℝ) • (gradient h x₀ - gradient h x₁) =
        x₁ - (τ : ℝ) • z₀ - (τ : ℝ) • gradient h x₁ := by
      rw [show (2 : ℝ) • x₁ - x₀ = x₁ + (x₁ - x₀) by module,
        show x₁ - x₀ = -((τ : ℝ) • (z₀ + gradient h x₀)) by rw [hx1]; abel]; module
    rwa [show z₀ - ((τ⁻¹ : ℝ≥0) : ℝ) •
        (-((2 : ℝ) • x₁ - x₀ + (τ : ℝ) • (gradient h x₀ - gradient h x₁))) =
        (τ : ℝ)⁻¹ • (x₁ - (τ : ℝ) • gradient h x₁) by
      rw [NNReal.coe_inv, smul_neg, sub_neg_eq_add, hsub, smul_sub, smul_sub, smul_smul,
        inv_mul_cancel₀ hτ_pos.ne', one_smul]; module] at heq
  refine ⟨hx1, ?_⟩
  have hmoreau := VariationalAnalysis.moreau_decomposition_proximalOp
    ((VariationalAnalysis.isProperPotential_def _).mpr ⟨hg.ne_bot, hg.exists_ne_top⟩)
    hg.convex_epigraph hg.lowerSemicontinuous hτ (x₁ - (τ : ℝ) • gradient h x₁)
  rw [← hz1_prox] at hmoreau
  rw [show x₁ - (τ : ℝ) • (z₁ + gradient h x₁) =
      (x₁ - (τ : ℝ) • gradient h x₁) - (τ : ℝ) • z₁ by module]
  exact (eq_sub_of_add_eq hmoreau.symm).symm

/-- One step of the Bregman Davis–Yin algorithm:
`x₁ = prox_{τ f}^{φP}(x₀, τ z₀ + τ ∇h(x₀))` and
`z₁ = prox_{τ⁻¹ g⋆}^{φD}(z₀, -(1/τ)(2 x₁ - x₀) - (∇h(x₀) - ∇h(x₁)))`. -/
def IsBregmanDYSStep (φP f φD g : E → EReal) (h : E → ℝ) (τ : ℝ) (x₀ z₀ x₁ z₁ : E) : Prop :=
  IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • z₀ + τ • gradient h x₀) x₁ ∧
    IsBregmanProx φD (fun v ↦ ((1 / τ : ℝ) : EReal) * fenchelConjugate (innerₗ E) g v) z₀
      (-((1 / τ) • ((2 : ℝ) • x₁ - x₀)) - (gradient h x₀ - gradient h x₁)) z₁

theorem isBregmanDYSStep_def (φP f φD g : E → EReal) (h : E → ℝ) (τ : ℝ) (x₀ z₀ x₁ z₁ : E) :
    IsBregmanDYSStep φP f φD g h τ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • z₀ + τ • gradient h x₀) x₁ ∧
        IsBregmanProx φD (fun v ↦ ((1 / τ : ℝ) : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-((1 / τ) • ((2 : ℝ) • x₁ - x₀)) - (gradient h x₀ - gradient h x₁)) z₁ := by rfl

@[simp, grind =] theorem isBregmanDYSStep_iff {φP f φD g : E → EReal} {h : E → ℝ} {τ : ℝ}
    {x₀ z₀ x₁ z₁ : E} :
    IsBregmanDYSStep φP f φD g h τ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • z₀ + τ • gradient h x₀) x₁ ∧
        IsBregmanProx φD (fun v ↦ ((1 / τ : ℝ) : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-((1 / τ) • ((2 : ℝ) • x₁ - x₀)) - (gradient h x₀ - gradient h x₁)) z₁ := by rfl

/-- Setting `A = I` and `σ = 1 / τ` (`τ > 0`) reduces Bregman PD3O to the Bregman Davis–Yin
algorithm `IsBregmanDYSStep`. -/
theorem isBregmanPD3OStep_id_iff {φP f φD g : E → EReal} {h : E → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (x₀ z₀ x₁ z₁ : E) :
    IsBregmanPD3OStep φP f φD g h (ContinuousLinearMap.id ℝ E) τ (1 / τ) x₀ z₀ x₁ z₁ ↔
      IsBregmanDYSStep φP f φD g h τ x₀ z₀ x₁ z₁ := by
  have hadj : ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ E) =
      ContinuousLinearMap.id ℝ E := ContinuousLinearMap.adjoint_id
  have hvec : -((1 / τ) • ((2 : ℝ) • x₁ - x₀ + τ • (gradient h x₀ - gradient h x₁))) =
      -((1 / τ) • ((2 : ℝ) • x₁ - x₀)) - (gradient h x₀ - gradient h x₁) := by
    rw [smul_add, smul_smul, one_div_mul_cancel hτ.ne', one_smul, neg_add, ← sub_eq_add_neg]
  simp only [isBregmanPD3OStep_iff, isBregmanDYSStep_iff, hadj, ContinuousLinearMap.id_apply, hvec]

/-- One step of the Bregman primal Douglas–Rachford splitting algorithm:
`x₁ = prox_{τ f}^{φP}(x₀, τ z₀)` and `z₁ = prox_{τ⁻¹ g⋆}^{φD}(z₀, -(1/τ)(2 x₁ - x₀))`. -/
def IsBregmanDRSStep (φP f φD g : E → EReal) (τ : ℝ) (x₀ z₀ x₁ z₁ : E) : Prop :=
  IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • z₀) x₁ ∧
    IsBregmanProx φD (fun v ↦ ((1 / τ : ℝ) : EReal) * fenchelConjugate (innerₗ E) g v) z₀
      (-((1 / τ) • ((2 : ℝ) • x₁ - x₀))) z₁

omit [CompleteSpace E] in
theorem isBregmanDRSStep_def (φP f φD g : E → EReal) (τ : ℝ) (x₀ z₀ x₁ z₁ : E) :
    IsBregmanDRSStep φP f φD g τ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • z₀) x₁ ∧
        IsBregmanProx φD (fun v ↦ ((1 / τ : ℝ) : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-((1 / τ) • ((2 : ℝ) • x₁ - x₀))) z₁ := by rfl

omit [CompleteSpace E] in
@[simp, grind =] theorem isBregmanDRSStep_iff {φP f φD g : E → EReal} {τ : ℝ} {x₀ z₀ x₁ z₁ : E} :
    IsBregmanDRSStep φP f φD g τ x₀ z₀ x₁ z₁ ↔
      IsBregmanProx φP (fun u ↦ (τ : EReal) * f u) x₀ (τ • z₀) x₁ ∧
        IsBregmanProx φD (fun v ↦ ((1 / τ : ℝ) : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-((1 / τ) • ((2 : ℝ) • x₁ - x₀))) z₁ := by rfl

/-- Setting `A = I` and `σ = 1 / τ` reduces `IsBregmanPDHGStep` to `IsBregmanDRSStep`. -/
theorem isBregmanPDHGStep_id_iff (φP f φD g : E → EReal) (τ : ℝ) (x₀ z₀ x₁ z₁ : E) :
    IsBregmanPDHGStep φP f φD g (ContinuousLinearMap.id ℝ E) τ (1 / τ) x₀ z₀ x₁ z₁ ↔
      IsBregmanDRSStep φP f φD g τ x₀ z₀ x₁ z₁ := by
  simp only [isBregmanPDHGStep_iff, isBregmanDRSStep_iff, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply]

/-- Setting `h = 0` reduces `IsBregmanDYSStep` to `IsBregmanDRSStep`. -/
theorem isBregmanDYSStep_zero_h_iff (φP f φD g : E → EReal) (τ : ℝ) (x₀ z₀ x₁ z₁ : E) :
    IsBregmanDYSStep φP f φD g (fun _ ↦ (0 : ℝ)) τ x₀ z₀ x₁ z₁ ↔
      IsBregmanDRSStep φP f φD g τ x₀ z₀ x₁ z₁ := by
  simp [isBregmanDYSStep_iff, isBregmanDRSStep_iff, gradient_const_zero]

/-- Setting `f = 0` (`τ > 0`) reduces `IsBregmanDYSStep` to `IsNewBregmanPGStep`. -/
theorem isBregmanDYSStep_zero_f_iff {φP φD g : E → EReal} {h : E → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (x₀ z₀ x₁ z₁ : E) :
    IsBregmanDYSStep φP (fun _ ↦ (0 : EReal)) φD g h τ x₀ z₀ x₁ z₁ ↔
      IsNewBregmanPGStep φP φD g h τ x₀ z₀ x₁ z₁ :=
  (isBregmanPD3OStep_id_iff hτ x₀ z₀ x₁ z₁).symm.trans
    (isBregmanPD3OStep_zero_f_id_iff hτ x₀ z₀ x₁ z₁)

end Reductions

section ErrataCounterexamples

private lemma real_inner_mul (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by simp [mul_comm]

private lemma hasGradientAt_half_sq_sub_two (u : ℝ) :
    HasGradientAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 2) ^ 2) (u - 2) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasDerivAt (fun x : ℝ ↦ x - 2) 1 u := (hasDerivAt_id u).sub_const 2
  have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 2) ^ 2) (u - 2) u := by
    have h2 := (h1.mul h1).const_mul (1 / 2 : ℝ)
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv (by ring)
    change (1 / 2 : ℝ) * (x - 2) ^ 2 = (1 / 2 : ℝ) * ((x - 2) * (x - 2)); ring
  convert hd.hasFDerivAt using 1; ext; simp [InnerProductSpace.toDual_apply_apply]

private lemma fenchelConjugate_charIndicator_singleton_one (z : ℝ) :
    fenchelConjugate (innerₗ ℝ) (charIndicator ({(1 : ℝ)} : Set ℝ)) z = (z : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun y ↦ ?_) ?_
  · by_cases hy : y = 1
    · subst hy; simp [VariationalAnalysis.charIndicator_of_mem, innerₗ_apply_apply]
    · rw [VariationalAnalysis.charIndicator_of_notMem (by simpa using hy), EReal.sub_top]
      exact bot_le
  · refine le_trans ?_ (le_iSup (fun y : ℝ ↦
      ((innerₗ ℝ y z : ℝ) : EReal) - charIndicator ({(1 : ℝ)} : Set ℝ) y) 1)
    simp [VariationalAnalysis.charIndicator_of_mem, innerₗ_apply_apply]

/-- Concrete counterexample on `ℝ` showing that the printed `- Aᵀ z₀` sign in the Bregman
Loris–Verhoeven primal objective fails stationarity at a primal–dual optimum under all standing
assumptions: for `φP = φD = halfNormSq`, `f = 0`, `g = charIndicator {1}`,
`h(x) = (1 / 2) * (x - 2) ^ 2`, `A = id`, and `L = τ = σ = 1`, `(1, 1)` satisfies `IsOptimalPair`
and is fixed by `IsBregmanLVStep`, whereas minimizing the `- Aᵀ z₀` objective from `(1, 1)`
uniquely produces `x₁ = 3 ≠ 1` and violates `IsBregmanPD3OStep`. -/
theorem bregmanLV_printed_sign_counterexample :
    let φ : ℝ → EReal := halfNormSq; let f₀ : ℝ → EReal := fun _ ↦ 0
    let g₁ : ℝ → EReal := charIndicator ({(1 : ℝ)} : Set ℝ)
    let h₂ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (x - 2) ^ 2
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    ConvexOn ℝ univ h₂ ∧
      (∀ u v : ℝ, h₂ v - h₂ u - ⟪gradient h₂ u, v - u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖v - u‖ ^ 2) ∧
      BregmanPD3OStepCond (norm : ℝ → ℝ) A 1 1 1 ∧ IsOptimalPair f₀ g₁ univ h₂ A 1 1 ∧
      IsBregmanLVStep φ φ g₁ h₂ A 1 1 1 1 1 1 ∧
      (∀ x₁ : ℝ, (∀ x ∈ effDom φ, ⟪gradient h₂ 1 - ContinuousLinearMap.adjoint A 1, x₁⟫_ℝ +
          (1 / (1 : ℝ)) * bregmanDist φ x₁ 1 ≤
        ⟪gradient h₂ 1 - ContinuousLinearMap.adjoint A 1, x⟫_ℝ +
          (1 / (1 : ℝ)) * bregmanDist φ x 1) ↔ x₁ = 3) ∧
      (∀ z₁ : ℝ, ¬ IsBregmanPD3OStep φ f₀ φ g₁ h₂ A 1 1 1 1 3 z₁) := by
  intro φ f₀ g₁ h₂ A
  have hgrad : ∀ u : ℝ, gradient h₂ u = u - 2 := fun u ↦ (hasGradientAt_half_sq_sub_two u).gradient
  have hdomφ : effDom φ = univ := by
    ext u; simp [φ, mem_effDom_iff, VariationalAnalysis.halfNormSq_ne_top]
  have hadj : ContinuousLinearMap.adjoint A = A := ContinuousLinearMap.adjoint_id
  have hconv_h₂ : ConvexOn ℝ univ h₂ := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    dsimp only [h₂]; simp only [smul_eq_mul]
    rw [show a * u + b * v - 2 = a * (u - 2) + b * (v - 2) by linarith]
    have hsq : 0 ≤ a * b * ((u - 2) - (v - 2)) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : (a + b) * (a * (u - 2) ^ 2 + b * (v - 2) ^ 2) -
        (a * (u - 2) + b * (v - 2)) ^ 2 = a * b * ((u - 2) - (v - 2)) ^ 2 := by ring
    rw [hab, one_mul] at hid; linarith
  have hub_h₂ : ∀ u v : ℝ, h₂ v - h₂ u - ⟪gradient h₂ u, v - u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖v - u‖ ^ 2 := by
    intro u v; rw [hgrad u, real_inner_mul, Real.norm_eq_abs, sq_abs]; dsimp only [h₂]; linarith
  have hcond : BregmanPD3OStepCond (norm : ℝ → ℝ) A 1 1 1 := by
    rw [bregmanPD3OStepCond_iff, dualPairOpNorm_eq_norm]
    dsimp only [A]; rw [ContinuousLinearMap.norm_id]; norm_num
  have hopt : IsOptimalPair f₀ g₁ univ h₂ A 1 1 := by
    rw [isOptimalPair_iff, hadj, hgrad 1]; refine ⟨mem_univ 1, ?_, ?_⟩
    · rw [show -((A 1 : ℝ) + (1 - 2)) = 0 by dsimp [A]; norm_num, TauCeti.mem_subdifferential_iff]
      exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun y ↦ by simp [f₀]⟩
    · rw [TauCeti.mem_subdifferential_iff]; dsimp only [A, g₁]
      simp only [ContinuousLinearMap.id_apply, fenchelConjugate_charIndicator_singleton_one,
        innerₗ_apply_apply, real_inner_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ by linarith⟩
  have hlv : IsBregmanLVStep φ φ g₁ h₂ A 1 1 1 1 1 1 := by
    rw [isBregmanLVStep_iff, hadj, hgrad 1]
    refine ⟨⟨by rw [hdomφ, interior_univ]; exact mem_univ 1, fun x _ ↦ ?_⟩, ?_⟩
    · simp only [A, ContinuousLinearMap.id_apply, φ, bregmanDist_halfNormSq, real_inner_mul,
        Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (x - 1)]
    · rw [isBregmanProx_iff]
      have hdom_gs : effDom (fun v : ℝ ↦ ((1 : ℝ) : EReal) * fenchelConjugate (innerₗ ℝ) g₁ v) =
          univ := by
        ext v; dsimp only [g₁]; simp [mem_effDom_iff, fenchelConjugate_charIndicator_singleton_one]
      rw [hdom_gs, hdomφ, univ_inter, interior_univ]
      refine ⟨mem_univ 1, fun z _ ↦ ?_⟩; dsimp only [A, g₁, φ]
      simp only [ContinuousLinearMap.id_apply, EReal.coe_one, one_mul, sub_self, add_zero,
        fenchelConjugate_charIndicator_singleton_one, EReal.toReal_coe, EReal.toReal_one,
        smul_eq_mul, bregmanDist_halfNormSq, real_inner_mul, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (z - 1)]
  have hprinted : ∀ x₁ : ℝ, (∀ x ∈ effDom φ,
        ⟪gradient h₂ 1 - ContinuousLinearMap.adjoint A 1, x₁⟫_ℝ +
          (1 / (1 : ℝ)) * bregmanDist φ x₁ 1 ≤
        ⟪gradient h₂ 1 - ContinuousLinearMap.adjoint A 1, x⟫_ℝ +
          (1 / (1 : ℝ)) * bregmanDist φ x 1) ↔ x₁ = 3 := by
    intro x₁; rw [hdomφ, hadj, hgrad 1]; refine ⟨fun hmin ↦ ?_, ?_⟩
    · have h3 := hmin 3 (mem_univ 3)
      simp only [A, ContinuousLinearMap.id_apply, φ, bregmanDist_halfNormSq, real_inner_mul,
        Real.norm_eq_abs, sq_abs] at h3; nlinarith [sq_nonneg (x₁ - 3)]
    · rintro rfl x _
      simp only [A, ContinuousLinearMap.id_apply, φ, bregmanDist_halfNormSq, real_inner_mul,
        Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (x - 3)]
  have hnot_pd3o : ∀ z₁ : ℝ, ¬ IsBregmanPD3OStep φ f₀ φ g₁ h₂ A 1 1 1 1 3 z₁ := by
    intro z₁ hstep
    have hlv3 := isBregmanLVStep_iff.1 ((isBregmanPD3OStep_zero_f_iff zero_lt_one 1 1 3 z₁).1 hstep)
    have hle := hlv3.1.2 1 (by rw [hdomφ]; exact mem_univ 1)
    rw [hadj, hgrad 1] at hle
    simp only [A, ContinuousLinearMap.id_apply, φ, bregmanDist_halfNormSq, real_inner_mul,
      Real.norm_eq_abs, sq_abs] at hle; norm_num at hle
  exact ⟨hconv_h₂, hub_h₂, hcond, hopt, hlv, hprinted, hnot_pd3o⟩

private lemma fenchelConjugate_halfNormSq_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) :
    fenchelConjugate (innerₗ E) (halfNormSq : E → EReal) v = halfNormSq v := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · rw [VariationalAnalysis.halfNormSq_apply, VariationalAnalysis.halfNormSq_apply,
      innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hns : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖x - v‖ ^ 2 := by positivity
    rw [norm_sub_sq_real] at hns
    linarith
  · refine le_trans ?_ (le_iSup (fun x : E ↦
      ((innerₗ E x v : ℝ) : EReal) - (halfNormSq : E → EReal) x) v)
    rw [VariationalAnalysis.halfNormSq_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

private lemma hasGradientAt_half_norm_sq_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u : E) :
    HasGradientAt (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) u u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_half_norm_sq u using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- Concrete 1D Euclidean counterexample on `EuclideanSpace ℝ (Fin 1)` for the printed Bregman
proximal gradient update `(e-bpg)` (`breg-3op.tex:2537–2546`): for `φP = φD = halfNormSq`,
`f = 0`, `g = halfNormSq`, `h(x) = (1 / 2) * ‖x‖ ^ 2`, `A = id`, `τ = 1 / 2` (`σ = 1 / τ = 2`,
`L = 1`), and `(x₀, z₀) = (1, 1)`, the true Bregman DYS specialization `IsBregmanDYSStep`
uniquely produces `(x₁_true, z₁_true) = (0, 0)`, whereas the printed `(e-bpg)` step (with the
`- z₀` sign typo in the primal `argmin`) uniquely produces `(x₁_printed, z₁_printed) = (1, 1)`,
so `x₁_true ≠ x₁_printed`, `z₁_true ≠ z₁_printed`, and `(x₁_printed, z₁_printed)` violates
`IsBregmanDYSStep`. -/
theorem bregmanPG_printed_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let φ : E → EReal := halfNormSq
    let f₀ : E → EReal := fun _ ↦ 0
    let g : E → EReal := halfNormSq
    let h : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let τ : ℝ := 1 / 2
    let x₀ : E := WithLp.toLp 2 (fun _ ↦ 1)
    let z₀ : E := WithLp.toLp 2 (fun _ ↦ 1)
    let x₁_true : E := 0
    let z₁_true : E := 0
    let x₁_printed : E := x₀
    let z₁_printed : E := z₀
    ConvexOn ℝ univ h ∧
      (∀ u v : E, h v - h u - ⟪gradient h u, v - u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖v - u‖ ^ 2) ∧
      BregmanPD3OStepCond (norm : E → ℝ) A 1 τ (1 / τ) ∧
      (∀ x₁ z₁ : E, IsBregmanDYSStep φ f₀ φ g h τ x₀ z₀ x₁ z₁ ↔
        x₁ = x₁_true ∧ z₁ = z₁_true) ∧
      (∀ x₁ z₁ : E,
        ((x₁ ∈ interior (effDom φ) ∧ ∀ x ∈ effDom φ,
            ⟪gradient h x₀ - z₀, x₁⟫_ℝ + (1 / τ) * bregmanDist φ x₁ x₀ ≤
              ⟪gradient h x₀ - z₀, x⟫_ℝ + (1 / τ) * bregmanDist φ x x₀) ∧
          IsBregmanProx φ (fun v ↦ ((1 / τ : ℝ) : EReal) * fenchelConjugate (innerₗ E) g v) z₀
            (-((1 / τ) • A ((2 : ℝ) • x₁ - x₀)) - A (gradient h x₀ - gradient h x₁)) z₁) ↔
          x₁ = x₁_printed ∧ z₁ = z₁_printed) ∧
      x₁_true ≠ x₁_printed ∧ z₁_true ≠ z₁_printed ∧
      ¬ IsBregmanDYSStep φ f₀ φ g h τ x₀ z₀ x₁_printed z₁_printed := by
  intro E φ f₀ g h A τ x₀ z₀ x₁_true z₁_true x₁_printed z₁_printed
  have hgrad : ∀ u : E, gradient h u = u := fun u ↦ (hasGradientAt_half_norm_sq_self u).gradient
  have hdomφ : effDom φ = univ := by
    ext u; simp [φ, mem_effDom_iff, VariationalAnalysis.halfNormSq_ne_top]
  have hdom_gs : effDom (fun v : E ↦ ((1 / τ : ℝ) : EReal) * fenchelConjugate (innerₗ E) g v) =
      univ := by
    ext v
    simp only [mem_effDom_iff, mem_univ, iff_true]
    dsimp only [g]
    rw [fenchelConjugate_halfNormSq_self, VariationalAnalysis.halfNormSq_apply, ← EReal.coe_mul]
    exact EReal.coe_ne_top _
  have hconv_h : ConvexOn ℝ univ h :=
    (convexOn_univ_iff_bregmanDivergence_nonneg
      (fun u ↦ (hasGradientAt_half_norm_sq_self u).differentiableAt)).2 fun u v ↦ by
      rw [bregmanDivergence_half_norm_sq]; positivity
  have hub_h : ∀ u v : E, h v - h u - ⟪gradient h u, v - u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖v - u‖ ^ 2 := by
    intro u v
    rw [hgrad u]
    have hns : (1 / 2 : ℝ) * ‖v - u‖ ^ 2 = h v - h u - ⟪u, v - u⟫_ℝ := by
      dsimp only [h]
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm u v]
      ring
    linarith
  have hcond : BregmanPD3OStepCond (norm : E → ℝ) A 1 τ (1 / τ) := by
    rw [bregmanPD3OStepCond_iff, dualPairOpNorm_eq_norm]
    dsimp only [A, τ]
    rw [ContinuousLinearMap.norm_id]
    norm_num
  have heuc_norm : ∀ u : E, ‖u‖ ^ 2 = (u 0) ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have heuc_inner : ∀ u v : E, ⟪u, v⟫_ℝ = u 0 * v 0 := fun u v ↦ by
    rw [PiLp.inner_apply]; simp [mul_comm]
  have hadd0 : ∀ u v : E, (u + v) 0 = u 0 + v 0 := fun _ _ ↦ rfl
  have hsub0 : ∀ u v : E, (u - v) 0 = u 0 - v 0 := fun _ _ ↦ rfl
  have hneg0 : ∀ u : E, (-u) 0 = -(u 0) := fun _ ↦ rfl
  have hsmul0 : ∀ (c : ℝ) (u : E), (c • u) 0 = c * u 0 := fun _ _ ↦ rfl
  have hzero0 : (0 : E) 0 = 0 := rfl
  have hx0_0 : x₀ 0 = 1 := rfl
  have hz0_0 : z₀ 0 = 1 := rfl
  have hdual_val : ∀ v : E,
      (((1 / τ : ℝ) : EReal) * fenchelConjugate (innerₗ E) g v).toReal = v 0 ^ 2 := fun v ↦ by
    dsimp only [g, τ]
    rw [fenchelConjugate_halfNormSq_self, VariationalAnalysis.halfNormSq_apply, ← EReal.coe_mul,
      EReal.toReal_coe, heuc_norm]
    ring
  have hdual_eq : ∀ a z₁ : E,
      IsBregmanProx φ (fun v ↦ ((1 / τ : ℝ) : EReal) * fenchelConjugate (innerₗ E) g v) z₀ a z₁ ↔
        z₁ 0 = (z₀ 0 - a 0) / 3 := by
    intro a z₁
    rw [isBregmanProx_iff, hdom_gs, hdomφ, univ_inter, interior_univ]
    simp only [univ_inter, mem_univ, true_and]
    constructor
    · intro hmin
      set w : E := WithLp.toLp 2 (fun _ : Fin 1 ↦ (z₀ 0 - a 0) / 3)
      have hle := hmin w (mem_univ w)
      have hw0 : w 0 = (z₀ 0 - a 0) / 3 := rfl
      simp only [hdual_val, φ, bregmanDist_halfNormSq, heuc_norm, heuc_inner, hsub0, hw0] at hle
      have hsq : (z₁ 0 - (z₀ 0 - a 0) / 3) ^ 2 ≤ 0 := by nlinarith
      have h0 : z₁ 0 - (z₀ 0 - a 0) / 3 = 0 := sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
      linarith
    · intro hz1 z _
      simp only [hdual_val, φ, bregmanDist_halfNormSq, heuc_norm, heuc_inner, hsub0, hz1]
      nlinarith [sq_nonneg (z 0 - (z₀ 0 - a 0) / 3)]
  have htrue : ∀ x₁ z₁ : E, IsBregmanDYSStep φ f₀ φ g h τ x₀ z₀ x₁ z₁ ↔
      x₁ = x₁_true ∧ z₁ = z₁_true := by
    intro x₁ z₁
    rw [isBregmanDYSStep_iff, isBregmanProx_iff, hdomφ, interior_univ]
    have hdom_f : effDom (fun u : E ↦ (τ : EReal) * f₀ u) = univ := by
      ext u; simp [f₀, mem_effDom_iff]
    rw [hdom_f, univ_inter, hdual_eq]
    simp only [mem_univ, true_and, f₀, mul_zero, EReal.toReal_zero, zero_add, hgrad]
    constructor
    · rintro ⟨hp, hd⟩
      have hpx := hp 0 (mem_univ 0)
      simp only [φ, bregmanDist_halfNormSq, heuc_norm, heuc_inner, hadd0, hsub0, hsmul0, hzero0,
        hx0_0, hz0_0, τ] at hpx
      have hx1_sq : (x₁ 0) ^ 2 ≤ 0 := by nlinarith
      have hx1_0 : x₁ 0 = 0 := sq_eq_zero_iff.1 (le_antisymm hx1_sq (sq_nonneg _))
      have hx1_eq : x₁ = x₁_true := by ext i; fin_cases i; exact hx1_0
      subst hx1_eq
      have hz1_0 : z₁ 0 = 0 := by
        simp only [hsub0, hneg0, hsmul0, hx0_0, hz0_0, τ] at hd
        linarith
      have hz1_eq : z₁ = z₁_true := by ext i; fin_cases i; exact hz1_0
      exact ⟨rfl, hz1_eq⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨fun x _ ↦ ?_, ?_⟩
      · simp only [φ, bregmanDist_halfNormSq, heuc_norm, heuc_inner, hadd0, hsub0, hsmul0,
          x₁_true, hzero0, hx0_0, hz0_0, τ]
        nlinarith [sq_nonneg (x 0)]
      · simp only [hsub0, hneg0, hsmul0, x₁_true, z₁_true, hzero0, hx0_0, hz0_0, τ]
        norm_num
  have hprinted : ∀ x₁ z₁ : E,
      ((x₁ ∈ interior (effDom φ) ∧ ∀ x ∈ effDom φ,
          ⟪gradient h x₀ - z₀, x₁⟫_ℝ + (1 / τ) * bregmanDist φ x₁ x₀ ≤
            ⟪gradient h x₀ - z₀, x⟫_ℝ + (1 / τ) * bregmanDist φ x x₀) ∧
        IsBregmanProx φ (fun v ↦ ((1 / τ : ℝ) : EReal) * fenchelConjugate (innerₗ E) g v) z₀
          (-((1 / τ) • A ((2 : ℝ) • x₁ - x₀)) - A (gradient h x₀ - gradient h x₁)) z₁) ↔
        x₁ = x₁_printed ∧ z₁ = z₁_printed := by
    intro x₁ z₁
    rw [hdomφ, interior_univ, hdual_eq]
    simp only [mem_univ, true_and, hgrad, A, ContinuousLinearMap.id_apply]
    constructor
    · rintro ⟨hp, hd⟩
      have hpx := hp x₀ (mem_univ x₀)
      simp only [φ, bregmanDist_halfNormSq, heuc_norm, heuc_inner, hsub0, hx0_0, hz0_0, τ] at hpx
      have hx1_sq : (x₁ 0 - 1) ^ 2 ≤ 0 := by nlinarith
      have hx1_0 : x₁ 0 = 1 := by
        have := sq_eq_zero_iff.1 (le_antisymm hx1_sq (sq_nonneg _)); linarith
      have hx1_eq : x₁ = x₁_printed := by ext i; fin_cases i; exact hx1_0
      subst hx1_eq
      have hz1_0 : z₁ 0 = 1 := by
        simp only [hsub0, hneg0, hsmul0, hx0_0, hz0_0, τ] at hd
        linarith
      have hz1_eq : z₁ = z₁_printed := by ext i; fin_cases i; exact hz1_0
      exact ⟨rfl, hz1_eq⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨fun x _ ↦ ?_, ?_⟩
      · simp only [φ, bregmanDist_halfNormSq, heuc_norm, heuc_inner, hsub0, hx0_0, hz0_0, τ]
        nlinarith [sq_nonneg (x 0 - 1)]
      · simp only [hsub0, hneg0, hsmul0, hx0_0, hz0_0, τ]
        norm_num
  have hne_x : x₁_true ≠ x₁_printed := by
    intro h_eq
    have h0 := congrArg (fun v : E ↦ v 0) h_eq
    change (0 : ℝ) = 1 at h0
    norm_num at h0
  have hne_z : z₁_true ≠ z₁_printed := by
    intro h_eq
    have h0 := congrArg (fun v : E ↦ v 0) h_eq
    change (0 : ℝ) = 1 at h0
    norm_num at h0
  have hnot_dys : ¬ IsBregmanDYSStep φ f₀ φ g h τ x₀ z₀ x₁_printed z₁_printed := by
    intro hstep
    exact hne_x ((htrue x₁_printed z₁_printed).1 hstep).1.symm
  exact ⟨hconv_h, hub_h, hcond, htrue, hprinted, hne_x, hne_z, hnot_dys⟩

/-- Concrete counterexample on `ℝ` refuting both printed intermediate upper bounds on `pd3oDist`
under all standing assumptions: for `φP = φD = halfNormSq`, `q = norm`, `A = id`, `L = 1 / 4`,
`τ = 4`, `σ = 1 / 4`, and `(x, y, z; x', y', z') = (-4, 1, 1; 0, 0, 0)`, `BregmanPD3OStepCond`
holds and `pd3oDist = 18`, whereas the first printed bound (missing `τ` on
`‖A‖ ‖y - y'‖ ‖z - z'‖_d`) evaluates to `15 < 18` and the second printed bound (printing
`1 / (2 * τ)` instead of `τ / 2` on `‖y - y'‖²`) evaluates to `129 / 8 < 18`. -/
theorem pd3oDist_printed_bound_counterexample :
    let φ : ℝ → EReal := halfNormSq; let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let τ : ℝ := 4; let σ : ℝ := 1 / 4; let x : ℝ := -4; let y : ℝ := 1; let z : ℝ := 1
    let M : ℝ := dualPairOpNorm (norm : ℝ → ℝ) (norm : ℝ → ℝ) A
    BregmanPD3OStepCond (norm : ℝ → ℝ) A (1 / 4) τ σ ∧ pd3oDist φ φ A τ σ x y z 0 0 0 = 18 ∧
      (1 / τ) * bregmanDist φ x 0 + (1 / σ) * bregmanDist φ z 0 + (τ / 2) * ‖y - 0‖ ^ 2 +
          ‖y - 0‖ * ‖x - 0‖ + M * ‖x - 0‖ * ‖z - 0‖ + M * ‖y - 0‖ * ‖z - 0‖ <
        pd3oDist φ φ A τ σ x y z 0 0 0 ∧
      (1 / τ) * bregmanDist φ x 0 + (1 / σ) * bregmanDist φ z 0 + (τ / 2) * ‖y - 0‖ ^ 2 +
          (1 / (2 * τ)) * ‖x - 0‖ ^ 2 + (τ / 2) * ‖y - 0‖ ^ 2 + (1 / (2 * τ)) * ‖x - 0‖ ^ 2 +
          (1 / (2 * σ)) * ‖z - 0‖ ^ 2 + (1 / (2 * τ)) * ‖y - 0‖ ^ 2 +
          (1 / (2 * σ)) * ‖z - 0‖ ^ 2 < pd3oDist φ φ A τ σ x y z 0 0 0 := by
  intro φ A τ σ x y z M
  have hM : M = 1 := by dsimp only [M, A]; rw [dualPairOpNorm_eq_norm, ContinuousLinearMap.norm_id]
  have hcond : BregmanPD3OStepCond (norm : ℝ → ℝ) A (1 / 4) τ σ := by
    rw [bregmanPD3OStepCond_iff]
    change 0 < τ ∧ 0 < σ ∧ σ * τ * M ^ 2 ≤ 1 ∧ τ ≤ 1 / (1 / 4 : ℝ)
    rw [hM]; dsimp only [τ, σ]; norm_num
  have hdist : pd3oDist φ φ A τ σ x y z 0 0 0 = 18 := by
    simp only [pd3oDist_apply, φ, bregmanDist_halfNormSq, A, ContinuousLinearMap.id_apply,
      real_inner_mul, Real.norm_eq_abs, τ, σ, x, y, z]; norm_num
  refine ⟨hcond, hdist, ?_, ?_⟩
  · rw [hdist, hM]; simp only [φ, bregmanDist_halfNormSq, Real.norm_eq_abs, τ, σ, x, y, z]; norm_num
  · rw [hdist]; simp only [φ, bregmanDist_halfNormSq, Real.norm_eq_abs, τ, σ, x, y, z]; norm_num

end ErrataCounterexamples

section SmoothnessComparison

/-- `IsRelativelySmooth φP domH h L` (`(e-bcv-lip)`) deduced from the Euclidean quadratic upper
bound `(e-bpd3o-lip-1)`, `effDom φP ⊆ domH`, and 1-strong convexity of `φP`. -/
theorem isRelativelySmooth_of_quad_upper {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {φP : E → EReal} {domH : Set E}
    {h : E → ℝ} (hL : 0 ≤ L) (hdom : effDom φP ⊆ domH)
    (hφP_sc : ∀ x ∈ effDom φP, ∀ x' ∈ interior (effDom φP),
      (1 / 2 : ℝ) * ‖x - x'‖ ^ 2 ≤ bregmanDist φP x x')
    (hh_ub : ∀ u v : E, h v - h u - ⟪gradient h u, v - u⟫_ℝ ≤ (L / 2) * ‖v - u‖ ^ 2) :
    IsRelativelySmooth φP domH h L :=
  isRelativelySmooth_iff.2 ⟨hdom, fun x hx x' hx' ↦
    quad_upper_imp_relSmooth' hL hφP_sc hh_ub x hx x' hx'⟩

end SmoothnessComparison

end Papers.arxiv_2203_00252

end

end
