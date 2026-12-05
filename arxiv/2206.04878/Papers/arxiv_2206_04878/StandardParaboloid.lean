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

public import Papers.arxiv_2206_04878.Auxiliary
public import Papers.arxiv_2206_04878.RootEquations

/-!
# Metric Projection onto the Standard Rectangular Hyperbolic Paraboloid

This module proves Theorem 3.1 of Bauschke, Lal, and Wang (*Projecting onto rectangular hyperbolic
paraboloids in Hilbert space*, `arXiv:2206.04878`, Section 3) under standard Lean axioms, giving
the complete four-case formula for `VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α)`:

- **Case (i)** (`stdHyperParaboloid_nearestPts_case1`, `_eq`): $u_0 \neq 0, v_0 \neq 0$.
- **Case (ii)** (`stdHyperParaboloid_nearestPts_case2a`, `_eq`, `case2b`,
  `case2b_subsingleton_iff`): $u_0 = 0, v_0 \neq 0$.
- **Case (iii)** (`stdHyperParaboloid_nearestPts_case3a`, `_eq`, `case3b`,
  `case3b_subsingleton_iff`): $u_0 \neq 0, v_0 = 0$, derived from Case (ii) via the isometric
  swap $(u, v, \gamma) \mapsto (v, u, \gamma)$.
- **Case (iv)** (`stdHyperParaboloid_nearestPts_case4a`, `case4b`, `case4c`): $u_0 = v_0 = 0$.
- **Bundled Theorem 3.1** (`theorem3_1_stdHyperParaboloid_nearestPts`).

## Source correspondence

- `submitted.tex:1033-1593`: Theorem 3.1 and Cases (i)–(iv).
-/

public section

namespace Papers.arxiv_2206_04878

/-! ### Private Helpers and Swap Isometry -/

private lemma eq_norm_div_norm_smul_of_conicallyDependent {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {u u₀ : X} (hu₀ : u₀ ≠ 0) (hc : ConicallyDependent u u₀) :
    u = (‖u‖ / ‖u₀‖) • u₀ := by
  rcases conicallyDependent_iff.mp hc with ⟨s, hs, rfl | h⟩
  · rw [norm_smul, Real.norm_of_nonneg hs,
      mul_div_cancel_right₀ _ (norm_pos_iff.mpr hu₀).ne']
  · have hs_ne : s ≠ 0 := by rintro rfl; rw [zero_smul] at h; exact hu₀ h
    have hu : u = s⁻¹ • u₀ := by rw [h, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
    rw [hu, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs),
      mul_div_cancel_right₀ _ (norm_pos_iff.mpr hu₀).ne']

private lemma quintic_norm_sq_sub {α β a₀ b₀ γ₀ lam : ℝ} (hβ : 0 < β)
    (hlam : lam ∈ Set.Ioo (-1 : ℝ) 1)
    (hroot : quinticFun α β (a₀ ^ 2 - b₀ ^ 2) (a₀ ^ 2 + b₀ ^ 2) γ₀ lam = 0) :
    (a₀ / (1 + lam)) ^ 2 - (b₀ / (1 - lam)) ^ 2 = 2 * α * (γ₀ + lam * α / β ^ 2) := by
  have h1p : 0 < 1 + lam := by linarith [hlam.1]
  have h1m : 0 < 1 - lam := by linarith [hlam.2]
  have h1pm : 1 - lam ^ 2 ≠ 0 := by
    rw [show 1 - lam ^ 2 = (1 - lam) * (1 + lam) by ring]; positivity
  rw [quinticFun_def] at hroot
  have hid : ((lam ^ 2 + 1) * (a₀ ^ 2 - b₀ ^ 2) - 2 * lam * (a₀ ^ 2 + b₀ ^ 2)) /
      (1 - lam ^ 2) ^ 2 = a₀ ^ 2 / (1 + lam) ^ 2 - b₀ ^ 2 / (1 - lam) ^ 2 := by
    field_simp [h1p.ne', h1m.ne', h1pm]; ring
  rw [hid] at hroot
  have hsq : a₀ ^ 2 / (1 + lam) ^ 2 - b₀ ^ 2 / (1 - lam) ^ 2 =
      2 * lam * α ^ 2 / β ^ 2 + 2 * α * γ₀ := by linarith
  rw [div_pow, div_pow, hsq]; field_simp [hβ.ne']; ring

private lemma cubicFun₁_norm_sq_neg {α β b₀ γ₀ lam : ℝ} (hβ : 0 < β)
    (hroot : cubicFun₁ α β (b₀ ^ 2) γ₀ lam = 0) :
    -(b₀ / (1 - lam)) ^ 2 = 2 * α * (γ₀ + lam * α / β ^ 2) := by
  rw [cubicFun₁_def] at hroot
  have hsq : -(b₀ ^ 2 / (1 - lam) ^ 2) = 2 * lam * α ^ 2 / β ^ 2 + 2 * α * γ₀ := by linarith
  rw [div_pow, hsq]; field_simp [hβ.ne']; ring

private lemma exists_norm_eq_and_ne_neg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {w : X} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ u : X, ‖u‖ = r ∧ ‖-u‖ = r ∧ u ≠ -u := by
  let u : X := (r / ‖w‖) • w
  have hu : ‖u‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_pos_iff.mpr hw).ne']
  refine ⟨u, hu, (norm_neg u).trans hu, fun h ↦ ?_⟩
  have h2 : (2 : ℝ) • u = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
  have hu0 : u = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hu0, norm_zero] at hu; linarith

private noncomputable def swapOp (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) : BetaSpace X hβ ≃ₗᵢ[ℝ] BetaSpace X hβ where
  toFun z := ⟨z.y, z.x, z.γ⟩
  invFun z := ⟨z.y, z.x, z.γ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), BetaSpace.norm_sq_eq, BetaSpace.norm_sq_eq]
    change ‖z.y‖ ^ 2 + ‖z.x‖ ^ 2 + β ^ 2 * |z.γ| ^ 2 = _
    ring

private lemma swapOp_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {β : ℝ} (hβ : 0 < β) (z : BetaSpace X hβ) :
    swapOp X hβ z = ⟨z.y, z.x, z.γ⟩ := rfl

private lemma swapOp_mem_stdHyperParaboloid_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} {hβ : 0 < β} {α : ℝ} {z : BetaSpace X hβ} :
    swapOp X hβ z ∈ stdHyperParaboloid X hβ (-α) ↔ z ∈ stdHyperParaboloid X hβ α := by
  rw [mem_stdHyperParaboloid_iff, mem_stdHyperParaboloid_iff, swapOp_apply]
  change ‖z.y‖ ^ 2 - ‖z.x‖ ^ 2 = 2 * (-α) * z.γ ↔ ‖z.x‖ ^ 2 - ‖z.y‖ ^ 2 = 2 * α * z.γ
  constructor <;> intro h <;> linarith

private lemma mem_nearestPts_stdHyperParaboloid_swap_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} {hβ : 0 < β} (α : ℝ) (z₀ z : BetaSpace X hβ) :
    z ∈ VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) z₀ ↔
      swapOp X hβ z ∈
        VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ (-α)) (swapOp X hβ z₀) := by
  rw [VariationalAnalysis.mem_nearestPts_iff, VariationalAnalysis.mem_nearestPts_iff,
    swapOp_mem_stdHyperParaboloid_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · have hsw : swapOp X hβ w ∈ stdHyperParaboloid X hβ α :=
      (swapOp_mem_stdHyperParaboloid_iff (z := swapOp X hβ w)).mp hw
    calc dist (swapOp X hβ z₀) (swapOp X hβ z)
        = dist z₀ z := (swapOp X hβ).dist_map z₀ z
      _ ≤ dist z₀ (swapOp X hβ w) := h (swapOp X hβ w) hsw
      _ = dist (swapOp X hβ z₀) w := ((swapOp X hβ).dist_map z₀ (swapOp X hβ w)).symm
  · calc dist z₀ z
        = dist (swapOp X hβ z₀) (swapOp X hβ z) := ((swapOp X hβ).dist_map z₀ z).symm
      _ ≤ dist (swapOp X hβ z₀) (swapOp X hβ w) :=
        h (swapOp X hβ w) (swapOp_mem_stdHyperParaboloid_iff.mpr hw)
      _ = dist z₀ w := (swapOp X hβ).dist_map z₀ w

private lemma nearestPts_stdHyperParaboloid_eq_swapOp_image {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {β : ℝ} {hβ : 0 < β} (α : ℝ) (z₀ : BetaSpace X hβ) :
    VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) z₀ =
      swapOp X hβ ''
        VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ (-α)) (swapOp X hβ z₀) := by
  ext z; rw [Set.mem_image]
  constructor
  · intro hz
    exact ⟨swapOp X hβ z, (mem_nearestPts_stdHyperParaboloid_swap_iff α z₀ z).mp hz, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact (mem_nearestPts_stdHyperParaboloid_swap_iff α z₀ (swapOp X hβ w)).mpr hw

/-! ### Case (i): `u₀ ≠ 0, v₀ ≠ 0` -/

/-- Exact projection formula onto $\widetilde{C}_\alpha$ when $u_0 \neq 0$ and $v_0 \neq 0$,
for any root `lam ∈ (-1, 1)` of `quinticFun`. -/
theorem stdHyperParaboloid_nearestPts_case1_eq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {u₀ v₀ : X}
    (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) {γ₀ lam : ℝ} (hlam : lam ∈ Set.Ioo (-1 : ℝ) 1)
    (hroot : quinticFun α β (‖u₀‖ ^ 2 - ‖v₀‖ ^ 2) (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) γ₀ lam = 0) :
    VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ⟨u₀, v₀, γ₀⟩ =
      {⟨(1 + lam)⁻¹ • u₀, (1 - lam)⁻¹ • v₀, γ₀ + lam * α / β ^ 2⟩} := by
  let _ : Nontrivial X := ⟨⟨u₀, 0, hu₀⟩⟩
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have h1p : 0 < 1 + lam := by linarith [hlam.1]
  have h1m : 0 < 1 - lam := by linarith [hlam.2]
  have hanti := quinticFun_strictAntiOn_Ioo α β (‖u₀‖ ^ 2 - ‖v₀‖ ^ 2) (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2)
    γ₀ hα hβ (by nlinarith) (by nlinarith)
  ext z
  rw [mem_nearestPts_stdHyperParaboloid_iff_of_nontrivial hα, Set.mem_singleton_iff]
  dsimp only
  constructor
  · rintro ⟨hz_mem, hcx, hcy, hmin⟩
    obtain ⟨mu, hmu, hmu_root, hxy⟩ :=
      (isMinOn_scalarObj_iff_case1 hα hβ hu₀_pos hv₀_pos).mp
        ⟨Set.mk_mem_prod (norm_nonneg _) (norm_nonneg _), hmin⟩
    have hmu_eq : mu = lam := hanti.injOn hmu hlam (hmu_root.trans hroot.symm)
    rw [hmu_eq] at hxy
    have hzx_norm : ‖z.x‖ = ‖u₀‖ / (1 + lam) := congrArg Prod.fst hxy
    have hzy_norm : ‖z.y‖ = ‖v₀‖ / (1 - lam) := congrArg Prod.snd hxy
    have hzx : z.x = (1 + lam)⁻¹ • u₀ := by
      rw [eq_norm_div_norm_smul_of_conicallyDependent hu₀ hcx, hzx_norm]
      congr 1; field_simp [hu₀_pos.ne']
    have hzy : z.y = (1 - lam)⁻¹ • v₀ := by
      rw [eq_norm_div_norm_smul_of_conicallyDependent hv₀ hcy, hzy_norm]
      congr 1; field_simp [hv₀_pos.ne']
    have hzγ : z.γ = γ₀ + lam * α / β ^ 2 := by
      have hmem := mem_stdHyperParaboloid_iff.mp hz_mem
      rw [hzx_norm, hzy_norm, quintic_norm_sq_sub hβ hlam hroot] at hmem
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hα) hmem.symm
    exact BetaSpace.ext hzx hzy hzγ
  · rintro rfl
    have hnx : ‖(1 + lam)⁻¹ • u₀‖ = ‖u₀‖ / (1 + lam) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1p.le), div_eq_inv_mul]
    have hny : ‖(1 - lam)⁻¹ • v₀‖ = ‖v₀‖ / (1 - lam) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1m.le), div_eq_inv_mul]
    refine ⟨mem_stdHyperParaboloid_iff.mpr ?_,
      conicallyDependent_iff.mpr ⟨(1 + lam)⁻¹, inv_nonneg.mpr h1p.le, Or.inl rfl⟩,
      conicallyDependent_iff.mpr ⟨(1 - lam)⁻¹, inv_nonneg.mpr h1m.le, Or.inl rfl⟩, ?_⟩
    · dsimp only; rw [hnx, hny, quintic_norm_sq_sub hβ hlam hroot]
    · have hmin := (isMinOn_scalarObj_iff_case1 hα hβ hu₀_pos hv₀_pos).mpr ⟨lam, hlam, hroot, rfl⟩
      simpa only [hnx, hny] using hmin.2

/-- When $u_0 \neq 0$ and $v_0 \neq 0$, there exists a unique `lam ∈ (-1, 1)` solving
`quinticFun`, and `nearestPts (stdHyperParaboloid X hβ α) ⟨u₀, v₀, γ₀⟩` is the corresponding
singleton. -/
theorem stdHyperParaboloid_nearestPts_case1 {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {u₀ v₀ : X}
    (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (γ₀ : ℝ) :
    ∃! lam ∈ Set.Ioo (-1 : ℝ) 1,
      quinticFun α β (‖u₀‖ ^ 2 - ‖v₀‖ ^ 2) (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) γ₀ lam = 0 ∧
        VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ⟨u₀, v₀, γ₀⟩ =
          {⟨(1 + lam)⁻¹ • u₀, (1 - lam)⁻¹ • v₀, γ₀ + lam * α / β ^ 2⟩} := by
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  obtain ⟨lam, ⟨hlam, hroot⟩, huniq⟩ := existsUnique_root_quinticFun α β
    (‖u₀‖ ^ 2 - ‖v₀‖ ^ 2) (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) γ₀ hα hβ (by nlinarith) (by nlinarith)
  exact ⟨lam, ⟨hlam, hroot, stdHyperParaboloid_nearestPts_case1_eq hα hu₀ hv₀ hlam hroot⟩,
    fun mu ⟨hmu, hmu_root, _⟩ ↦ huniq mu ⟨hmu, hmu_root⟩⟩

/-! ### Case (ii): `u₀ = 0, v₀ ≠ 0` -/

/-- Exact projection formula onto $\widetilde{C}_\alpha$ when $u_0 = 0$ and $v_0 \neq 0$, for any
root `lam ∈ (-1, 1)` of `cubicFun₁`. -/
theorem stdHyperParaboloid_nearestPts_case2a_eq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {v₀ : X}
    (hv₀ : v₀ ≠ 0) {γ₀ lam : ℝ} (hlam : lam ∈ Set.Ioo (-1 : ℝ) 1)
    (hroot : cubicFun₁ α β (‖v₀‖ ^ 2) γ₀ lam = 0) :
    VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ⟨0, v₀, γ₀⟩ =
      {⟨0, (1 - lam)⁻¹ • v₀, γ₀ + lam * α / β ^ 2⟩} := by
  let _ : Nontrivial X := ⟨⟨v₀, 0, hv₀⟩⟩
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have h1m : 0 < 1 - lam := by linarith [hlam.2]
  have hmono := cubicFun₁_strictMonoOn_Iio α β (‖v₀‖ ^ 2) γ₀ hα hβ (sq_nonneg _)
  have hneg1_lt : cubicFun₁ α β (‖v₀‖ ^ 2) γ₀ (-1) < 0 := by
    rw [← hroot]; exact hmono (by norm_num : (-1 : ℝ) < 1) hlam.2 hlam.1
  have hcrit : α * (γ₀ - α / β ^ 2) < -‖v₀‖ ^ 2 / 8 := by
    rw [cubicFun₁_neg_one] at hneg1_lt; linarith
  ext z
  rw [mem_nearestPts_stdHyperParaboloid_iff_of_nontrivial hα, Set.mem_singleton_iff]
  dsimp only; rw [norm_zero]
  constructor
  · rintro ⟨hz_mem, _, hcy, hmin⟩
    obtain ⟨mu, hmu, hmu_root, hxy⟩ := (isMinOn_scalarObj_iff_case2a hα hβ hv₀_pos hcrit).mp
      ⟨Set.mk_mem_prod (norm_nonneg _) (norm_nonneg _), hmin⟩
    have hmu_eq : mu = lam := hmono.injOn hmu.2 hlam.2 (hmu_root.trans hroot.symm)
    rw [hmu_eq] at hxy
    have hzx_norm : ‖z.x‖ = 0 := congrArg Prod.fst hxy
    have hzy_norm : ‖z.y‖ = ‖v₀‖ / (1 - lam) := congrArg Prod.snd hxy
    have hzx : z.x = 0 := norm_eq_zero.mp hzx_norm
    have hzy : z.y = (1 - lam)⁻¹ • v₀ := by
      rw [eq_norm_div_norm_smul_of_conicallyDependent hv₀ hcy, hzy_norm]
      congr 1; field_simp [hv₀_pos.ne']
    have hzγ : z.γ = γ₀ + lam * α / β ^ 2 := by
      have hmem := mem_stdHyperParaboloid_iff.mp hz_mem
      rw [hzx_norm, zero_pow (by norm_num), zero_sub, hzy_norm,
        cubicFun₁_norm_sq_neg hβ hroot] at hmem
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hα) hmem.symm
    exact BetaSpace.ext hzx hzy hzγ
  · rintro rfl
    have hny : ‖(1 - lam)⁻¹ • v₀‖ = ‖v₀‖ / (1 - lam) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1m.le), div_eq_inv_mul]
    refine ⟨mem_stdHyperParaboloid_iff.mpr ?_, conicallyDependent_zero_left 0,
      conicallyDependent_iff.mpr ⟨(1 - lam)⁻¹, inv_nonneg.mpr h1m.le, Or.inl rfl⟩, ?_⟩
    · dsimp only
      rw [norm_zero, zero_pow (by norm_num), zero_sub, hny, cubicFun₁_norm_sq_neg hβ hroot]
    · have hmin := (isMinOn_scalarObj_iff_case2a hα hβ hv₀_pos hcrit).mpr ⟨lam, hlam, hroot, rfl⟩
      simpa only [norm_zero, hny] using hmin.2

/-- When $u_0 = 0$, $v_0 \neq 0$, and $\alpha(\gamma_0 - \alpha/\beta^2) < -\|v_0\|^2/8$,
there exists a unique `lam ∈ (-1, 1)` solving `cubicFun₁`, and
`nearestPts (stdHyperParaboloid X hβ α) ⟨0, v₀, γ₀⟩` is the corresponding singleton. -/
theorem stdHyperParaboloid_nearestPts_case2a {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {v₀ : X}
    (hv₀ : v₀ ≠ 0) {γ₀ : ℝ} (hcrit : α * (γ₀ - α / β ^ 2) < -(‖v₀‖ ^ 2 / 8)) :
    ∃! lam ∈ Set.Ioo (-1 : ℝ) 1,
      cubicFun₁ α β (‖v₀‖ ^ 2) γ₀ lam = 0 ∧
        VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ⟨0, v₀, γ₀⟩ =
          {⟨0, (1 - lam)⁻¹ • v₀, γ₀ + lam * α / β ^ 2⟩} := by
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  obtain ⟨lam, ⟨hlam, hroot⟩, huniq⟩ := existsUnique_root_cubicFun₁_Ioo α β (‖v₀‖ ^ 2) γ₀ hα hβ
    (sq_pos_of_pos hv₀_pos) (by linarith)
  exact ⟨lam, ⟨hlam, hroot, stdHyperParaboloid_nearestPts_case2a_eq hα hv₀ hlam hroot⟩,
    fun mu ⟨hmu, hmu_root, _⟩ ↦ huniq mu ⟨hmu, hmu_root⟩⟩

/-- Explicit sphere description of `nearestPts (stdHyperParaboloid X hβ α) ⟨0, v₀, γ₀⟩` when
$v_0 \neq 0$ and $-\|v_0\|^2/8 \le \alpha(\gamma_0 - \alpha/\beta^2)$. -/
theorem stdHyperParaboloid_nearestPts_case2b {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {v₀ : X}
    (hv₀ : v₀ ≠ 0) {γ₀ : ℝ} (hcrit : -(‖v₀‖ ^ 2 / 8) ≤ α * (γ₀ - α / β ^ 2)) :
    VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ⟨0, v₀, γ₀⟩ =
      {z : BetaSpace X hβ |
        ‖z.x‖ = √(2 * α * (γ₀ - α / β ^ 2) + ‖v₀‖ ^ 2 / 4) ∧
          z.y = (1 / 2 : ℝ) • v₀ ∧ z.γ = γ₀ - α / β ^ 2} := by
  let _ : Nontrivial X := ⟨⟨v₀, 0, hv₀⟩⟩
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hr_nonneg : 0 ≤ 2 * α * (γ₀ - α / β ^ 2) + ‖v₀‖ ^ 2 / 4 := by linarith
  have hcond : -‖v₀‖ ^ 2 / 8 ≤ α * (γ₀ - α / β ^ 2) := by linarith
  ext z
  rw [mem_nearestPts_stdHyperParaboloid_iff_of_nontrivial hα, Set.mem_ofPred_eq]
  dsimp only; rw [norm_zero]
  constructor
  · rintro ⟨hz_mem, _, hcy, hmin⟩
    obtain ⟨_, hynorm, hxsq⟩ := (isMinOn_scalarObj_iff_case2b hα hβ hv₀_pos hcond).mp
      ⟨Set.mk_mem_prod (norm_nonneg _) (norm_nonneg _), hmin⟩
    dsimp only at hynorm hxsq
    have hzx : ‖z.x‖ = √(2 * α * (γ₀ - α / β ^ 2) + ‖v₀‖ ^ 2 / 4) := by
      rw [← hxsq, Real.sqrt_sq (norm_nonneg _)]
    have hzy : z.y = (1 / 2 : ℝ) • v₀ := by
      rw [eq_norm_div_norm_smul_of_conicallyDependent hv₀ hcy, hynorm]
      congr 1; field_simp [hv₀_pos.ne']
    have hzγ : z.γ = γ₀ - α / β ^ 2 := by
      have hmem := mem_stdHyperParaboloid_iff.mp hz_mem
      rw [hxsq, hynorm] at hmem
      have hid : 2 * α * (γ₀ - α / β ^ 2) + ‖v₀‖ ^ 2 / 4 - (‖v₀‖ / 2) ^ 2 =
          2 * α * (γ₀ - α / β ^ 2) := by ring
      rw [hid] at hmem
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hα) hmem.symm
    exact ⟨hzx, hzy, hzγ⟩
  · rintro ⟨hzx, hzy, hzγ⟩
    have hxsq : ‖z.x‖ ^ 2 = 2 * α * (γ₀ - α / β ^ 2) + ‖v₀‖ ^ 2 / 4 := by
      rw [hzx, Real.sq_sqrt hr_nonneg]
    have hynorm : ‖z.y‖ = ‖v₀‖ / 2 := by
      rw [hzy, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
    refine ⟨mem_stdHyperParaboloid_iff.mpr ?_, conicallyDependent_zero_right z.x,
      conicallyDependent_iff.mpr ⟨1 / 2, by norm_num, Or.inl hzy⟩, ?_⟩
    · rw [hxsq, hynorm, hzγ]; ring
    · exact ((isMinOn_scalarObj_iff_case2b hα hβ hv₀_pos hcond).mpr
        ⟨norm_nonneg _, hynorm, hxsq⟩).2

/-- Singleton criterion for `nearestPts (stdHyperParaboloid X hβ α) ⟨0, v₀, γ₀⟩` when
$v_0 \neq 0$ and $-\|v_0\|^2/8 \le \alpha(\gamma_0 - \alpha/\beta^2)$. -/
theorem stdHyperParaboloid_nearestPts_case2b_subsingleton_iff {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β}
    {v₀ : X} (hv₀ : v₀ ≠ 0) {γ₀ : ℝ}
    (hcrit : -(‖v₀‖ ^ 2 / 8) ≤ α * (γ₀ - α / β ^ 2)) :
    (VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ⟨0, v₀, γ₀⟩).Subsingleton ↔
      α * (γ₀ - α / β ^ 2) = -(‖v₀‖ ^ 2 / 8) := by
  rw [stdHyperParaboloid_nearestPts_case2b hα hv₀ hcrit]
  let r : ℝ := √(2 * α * (γ₀ - α / β ^ 2) + ‖v₀‖ ^ 2 / 4)
  constructor
  · intro hsub
    by_contra hne
    have hlt : -(‖v₀‖ ^ 2 / 8) < α * (γ₀ - α / β ^ 2) := lt_of_le_of_ne hcrit (Ne.symm hne)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr
      (by linarith [show 2 * α * (γ₀ - α / β ^ 2) = 2 * (α * (γ₀ - α / β ^ 2)) by ring])
    obtain ⟨u, hu1, hu2, hune⟩ := exists_norm_eq_and_ne_neg hv₀ hr_pos
    let z₁ : BetaSpace X hβ := ⟨u, (1 / 2 : ℝ) • v₀, γ₀ - α / β ^ 2⟩
    let z₂ : BetaSpace X hβ := ⟨-u, (1 / 2 : ℝ) • v₀, γ₀ - α / β ^ 2⟩
    have hz₁ : z₁ ∈ {z : BetaSpace X hβ |
        ‖z.x‖ = r ∧ z.y = (1 / 2 : ℝ) • v₀ ∧ z.γ = γ₀ - α / β ^ 2} := ⟨hu1, rfl, rfl⟩
    have hz₂ : z₂ ∈ {z : BetaSpace X hβ |
        ‖z.x‖ = r ∧ z.y = (1 / 2 : ℝ) • v₀ ∧ z.γ = γ₀ - α / β ^ 2} := ⟨hu2, rfl, rfl⟩
    exact hune (congrArg BetaSpace.x (hsub hz₁ hz₂))
  · intro heq z₁ hz₁ z₂ hz₂
    have hr0 : r = 0 := by
      dsimp [r]; rw [show 2 * α * (γ₀ - α / β ^ 2) + ‖v₀‖ ^ 2 / 4 = 0 by linarith, Real.sqrt_zero]
    exact BetaSpace.ext ((norm_eq_zero.mp (hz₁.1.trans hr0)).trans
      (norm_eq_zero.mp (hz₂.1.trans hr0)).symm) (hz₁.2.1.trans hz₂.2.1.symm)
      (hz₁.2.2.trans hz₂.2.2.symm)

/-! ### Case (iii): `u₀ ≠ 0, v₀ = 0` -/

/-- Exact projection formula onto $\widetilde{C}_\alpha$ when $u_0 \neq 0$ and $v_0 = 0$, for any
root `lam ∈ (-1, 1)` of `cubicFun₂`. -/
theorem stdHyperParaboloid_nearestPts_case3a_eq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {u₀ : X}
    (hu₀ : u₀ ≠ 0) {γ₀ lam : ℝ} (hlam : lam ∈ Set.Ioo (-1 : ℝ) 1)
    (hroot : cubicFun₂ α β (‖u₀‖ ^ 2) γ₀ lam = 0) :
    VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ⟨u₀, 0, γ₀⟩ =
      {⟨(1 + lam)⁻¹ • u₀, 0, γ₀ + lam * α / β ^ 2⟩} := by
  have hlam' : -lam ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hlam.2], by linarith [hlam.1]⟩
  have hroot' : cubicFun₁ (-α) β (‖u₀‖ ^ 2) γ₀ (-lam) = 0 := by rwa [← cubicFun₂_eq_cubicFun₁_neg]
  rw [nearestPts_stdHyperParaboloid_eq_swapOp_image, swapOp_apply]
  dsimp only
  rw [stdHyperParaboloid_nearestPts_case2a_eq (neg_ne_zero.mpr hα) hu₀ hlam' hroot',
    Set.image_singleton, swapOp_apply]
  dsimp only
  rw [show (1 - -lam : ℝ) = 1 + lam by ring,
    show γ₀ + -lam * -α / β ^ 2 = γ₀ + lam * α / β ^ 2 by ring]

/-- When $u_0 \neq 0$, $v_0 = 0$, and $\|u_0\|^2/8 < \alpha(\gamma_0 + \alpha/\beta^2)$, there
exists a unique `lam ∈ (-1, 1)` solving `cubicFun₂`, and
`nearestPts (stdHyperParaboloid X hβ α) ⟨u₀, 0, γ₀⟩` is the corresponding singleton. -/
theorem stdHyperParaboloid_nearestPts_case3a {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {u₀ : X}
    (hu₀ : u₀ ≠ 0) {γ₀ : ℝ} (hcrit : ‖u₀‖ ^ 2 / 8 < α * (γ₀ + α / β ^ 2)) :
    ∃! lam ∈ Set.Ioo (-1 : ℝ) 1,
      cubicFun₂ α β (‖u₀‖ ^ 2) γ₀ lam = 0 ∧
        VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ⟨u₀, 0, γ₀⟩ =
          {⟨(1 + lam)⁻¹ • u₀, 0, γ₀ + lam * α / β ^ 2⟩} := by
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
  obtain ⟨lam, ⟨hlam, hroot⟩, huniq⟩ := existsUnique_root_cubicFun₂_Ioo α β (‖u₀‖ ^ 2) γ₀ hα hβ
    (sq_pos_of_pos hu₀_pos) hcrit
  exact ⟨lam, ⟨hlam, hroot, stdHyperParaboloid_nearestPts_case3a_eq hα hu₀ hlam hroot⟩,
    fun mu ⟨hmu, hmu_root, _⟩ ↦ huniq mu ⟨hmu, hmu_root⟩⟩

/-- Explicit sphere description of `nearestPts (stdHyperParaboloid X hβ α) ⟨u₀, 0, γ₀⟩` when
$u_0 \neq 0$ and $\alpha(\gamma_0 + \alpha/\beta^2) \le \|u_0\|^2/8$. -/
theorem stdHyperParaboloid_nearestPts_case3b {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {u₀ : X}
    (hu₀ : u₀ ≠ 0) {γ₀ : ℝ} (hcrit : α * (γ₀ + α / β ^ 2) ≤ ‖u₀‖ ^ 2 / 8) :
    VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ⟨u₀, 0, γ₀⟩ =
      {z : BetaSpace X hβ |
        z.x = (1 / 2 : ℝ) • u₀ ∧
          ‖z.y‖ = √(-2 * α * (γ₀ + α / β ^ 2) + ‖u₀‖ ^ 2 / 4) ∧ z.γ = γ₀ + α / β ^ 2} := by
  have hcrit' : -(‖u₀‖ ^ 2 / 8) ≤ (-α) * (γ₀ - (-α) / β ^ 2) := by
    linarith [show (-α) * (γ₀ - (-α) / β ^ 2) = -(α * (γ₀ + α / β ^ 2)) by ring]
  ext z
  rw [mem_nearestPts_stdHyperParaboloid_swap_iff, swapOp_apply]
  dsimp only
  rw [stdHyperParaboloid_nearestPts_case2b (neg_ne_zero.mpr hα) hu₀ hcrit',
    Set.mem_ofPred_eq, Set.mem_ofPred_eq, swapOp_apply]
  dsimp only
  rw [show 2 * (-α) * (γ₀ - (-α) / β ^ 2) + ‖u₀‖ ^ 2 / 4 =
      -2 * α * (γ₀ + α / β ^ 2) + ‖u₀‖ ^ 2 / 4 by ring,
    show γ₀ - (-α) / β ^ 2 = γ₀ + α / β ^ 2 by ring]
  tauto

/-- Singleton criterion for `nearestPts (stdHyperParaboloid X hβ α) ⟨u₀, 0, γ₀⟩` when
$u_0 \neq 0$ and $\alpha(\gamma_0 + \alpha/\beta^2) \le \|u_0\|^2/8$. -/
theorem stdHyperParaboloid_nearestPts_case3b_subsingleton_iff {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β}
    {u₀ : X} (hu₀ : u₀ ≠ 0) {γ₀ : ℝ}
    (hcrit : α * (γ₀ + α / β ^ 2) ≤ ‖u₀‖ ^ 2 / 8) :
    (VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ⟨u₀, 0, γ₀⟩).Subsingleton ↔
      α * (γ₀ + α / β ^ 2) = ‖u₀‖ ^ 2 / 8 := by
  have hcrit' : -(‖u₀‖ ^ 2 / 8) ≤ (-α) * (γ₀ - (-α) / β ^ 2) := by
    linarith [show (-α) * (γ₀ - (-α) / β ^ 2) = -(α * (γ₀ + α / β ^ 2)) by ring]
  rw [nearestPts_stdHyperParaboloid_eq_swapOp_image,
    (swapOp X hβ).injective.subsingleton_image_iff, swapOp_apply]
  dsimp only
  rw [stdHyperParaboloid_nearestPts_case2b_subsingleton_iff (neg_ne_zero.mpr hα) hu₀ hcrit',
    show (-α) * (γ₀ - (-α) / β ^ 2) = -(α * (γ₀ + α / β ^ 2)) by ring]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Case (iv): `u₀ = 0, v₀ = 0` -/

/-- Explicit non-singleton sphere description of
`nearestPts (stdHyperParaboloid X hβ α) ⟨0, 0, γ₀⟩` when $\alpha^2/\beta^2 < \alpha\gamma_0$
in a nontrivial inner product space. -/
theorem stdHyperParaboloid_nearestPts_case4a {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {γ₀ : ℝ}
    (hcrit : α ^ 2 / β ^ 2 < α * γ₀) :
    VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ⟨0, 0, γ₀⟩ =
      {z : BetaSpace X hβ |
        ‖z.x‖ = √(2 * α * (γ₀ - α / β ^ 2)) ∧ z.y = 0 ∧ z.γ = γ₀ - α / β ^ 2} ∧
      ¬ (VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ⟨0, 0, γ₀⟩).Subsingleton := by
  have hr_sq_pos : 0 < 2 * α * (γ₀ - α / β ^ 2) := by
    linarith [show 2 * α * (γ₀ - α / β ^ 2) = 2 * (α * γ₀ - α ^ 2 / β ^ 2) by ring]
  have heq : VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ⟨0, 0, γ₀⟩ =
      {z : BetaSpace X hβ |
        ‖z.x‖ = √(2 * α * (γ₀ - α / β ^ 2)) ∧ z.y = 0 ∧ z.γ = γ₀ - α / β ^ 2} := by
    ext z
    rw [mem_nearestPts_stdHyperParaboloid_iff_of_nontrivial hα, Set.mem_ofPred_eq]
    dsimp only; rw [norm_zero]
    constructor
    · rintro ⟨hz_mem, _, _, hmin⟩
      obtain ⟨_, hxsq, hynorm⟩ := (isMinOn_scalarObj_iff_case4a hα hβ hcrit).mp
        ⟨Set.mk_mem_prod (norm_nonneg _) (norm_nonneg _), hmin⟩
      dsimp only at hxsq hynorm
      have hzx : ‖z.x‖ = √(2 * α * (γ₀ - α / β ^ 2)) := by
        rw [← hxsq, Real.sqrt_sq (norm_nonneg _)]
      have hzy : z.y = 0 := norm_eq_zero.mp hynorm
      have hzγ : z.γ = γ₀ - α / β ^ 2 := by
        have hmem := mem_stdHyperParaboloid_iff.mp hz_mem
        rw [hxsq, hynorm, zero_pow (by norm_num), sub_zero] at hmem
        exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hα) hmem.symm
      exact ⟨hzx, hzy, hzγ⟩
    · rintro ⟨hzx, hzy, hzγ⟩
      have hxsq : ‖z.x‖ ^ 2 = 2 * α * (γ₀ - α / β ^ 2) := by rw [hzx, Real.sq_sqrt hr_sq_pos.le]
      have hynorm : ‖z.y‖ = 0 := by rw [hzy, norm_zero]
      refine ⟨mem_stdHyperParaboloid_iff.mpr ?_, conicallyDependent_zero_right z.x,
        conicallyDependent_zero_right z.y, ?_⟩
      · rw [hxsq, hynorm, zero_pow (by norm_num), sub_zero, hzγ]
      · exact ((isMinOn_scalarObj_iff_case4a hα hβ hcrit).mpr ⟨norm_nonneg _, hxsq, hynorm⟩).2
  refine ⟨heq, ?_⟩
  rw [heq]; intro hsub
  obtain ⟨w, hw⟩ := exists_ne (0 : X)
  let r : ℝ := √(2 * α * (γ₀ - α / β ^ 2))
  obtain ⟨u, hu1, hu2, hune⟩ := exists_norm_eq_and_ne_neg hw (Real.sqrt_pos.mpr hr_sq_pos)
  let z₁ : BetaSpace X hβ := ⟨u, 0, γ₀ - α / β ^ 2⟩
  let z₂ : BetaSpace X hβ := ⟨-u, 0, γ₀ - α / β ^ 2⟩
  have hz₁ : z₁ ∈ {z : BetaSpace X hβ |
      ‖z.x‖ = r ∧ z.y = 0 ∧ z.γ = γ₀ - α / β ^ 2} := ⟨hu1, rfl, rfl⟩
  have hz₂ : z₂ ∈ {z : BetaSpace X hβ |
      ‖z.x‖ = r ∧ z.y = 0 ∧ z.γ = γ₀ - α / β ^ 2} := ⟨hu2, rfl, rfl⟩
  exact hune (congrArg BetaSpace.x (hsub hz₁ hz₂))

/-- Singleton projection `{0}` onto $\widetilde{C}_\alpha$ from `(0, 0, γ₀)` when
$|\alpha \gamma_0| \le \alpha^2 / \beta^2$, valid for every inner product space `X` without
requiring `[Nontrivial X]`. -/
theorem stdHyperParaboloid_nearestPts_case4b {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {γ₀ : ℝ}
    (hcrit : |α * γ₀| ≤ α ^ 2 / β ^ 2) :
    VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ⟨0, 0, γ₀⟩ = {0} := by
  have hmin0 : IsMinOn (fun p : ℝ × ℝ ↦ scalarObj α β 0 0 γ₀ p.1 p.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) (0, 0) :=
    ((isMinOn_scalarObj_iff_case4b hα hβ hcrit).mpr rfl).2
  have h0_mem : (0 : BetaSpace X hβ) ∈ stdHyperParaboloid X hβ α := by
    simp [mem_stdHyperParaboloid_iff]
  have h0_obj : stdProjObj hβ (⟨0, 0, γ₀⟩ : BetaSpace X hβ) 0 = scalarObj α β 0 0 γ₀ 0 0 := by
    rw [stdProjObj_apply, scalarObj_def]; simp
  ext z
  rw [VariationalAnalysis.mem_nearestPts_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz_mem, hz_min⟩
    have hdist : dist (⟨0, 0, γ₀⟩ : BetaSpace X hβ) z ≤ dist (⟨0, 0, γ₀⟩ : BetaSpace X hβ) 0 :=
      hz_min 0 h0_mem
    rw [dist_comm _ z, dist_comm _ 0, dist_eq_norm, dist_eq_norm] at hdist
    have hproj : stdProjObj hβ (⟨0, 0, γ₀⟩ : BetaSpace X hβ) z ≤
        stdProjObj hβ (⟨0, 0, γ₀⟩ : BetaSpace X hβ) 0 := by
      rw [stdProjObj_def, stdProjObj_def]; exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have hsc_le : scalarObj α β 0 0 γ₀ ‖z.x‖ ‖z.y‖ ≤ scalarObj α β 0 0 γ₀ 0 0 := by
      have h1 := scalarObj_le_stdProjObj_of_mem hα (⟨0, 0, γ₀⟩ : BetaSpace X hβ) hz_mem
      dsimp only at h1; rw [norm_zero] at h1; linarith
    have hxy := (isMinOn_scalarObj_iff_case4b hα hβ hcrit).mp
      ⟨Set.mk_mem_prod (norm_nonneg _) (norm_nonneg _), fun p hp ↦ hsc_le.trans (hmin0 hp)⟩
    have hzx : z.x = 0 := norm_eq_zero.mp (congrArg Prod.fst hxy)
    have hzy : z.y = 0 := norm_eq_zero.mp (congrArg Prod.snd hxy)
    have hzγ : z.γ = 0 := by
      have hmem := mem_stdHyperParaboloid_iff.mp hz_mem
      rw [hzx, hzy, norm_zero, zero_pow (by norm_num), sub_self] at hmem
      exact (mul_eq_zero.mp hmem.symm).resolve_left (mul_ne_zero two_ne_zero hα)
    exact BetaSpace.ext hzx hzy hzγ
  · rintro rfl
    refine ⟨h0_mem, fun w hw ↦ ?_⟩
    have hsc : scalarObj α β 0 0 γ₀ 0 0 ≤ scalarObj α β 0 0 γ₀ ‖w.x‖ ‖w.y‖ :=
      hmin0 (Set.mk_mem_prod (norm_nonneg _) (norm_nonneg _))
    have h1 := scalarObj_le_stdProjObj_of_mem hα (⟨0, 0, γ₀⟩ : BetaSpace X hβ) hw
    dsimp only at h1; rw [norm_zero] at h1
    have hobj : stdProjObj hβ (⟨0, 0, γ₀⟩ : BetaSpace X hβ) 0 ≤
        stdProjObj hβ (⟨0, 0, γ₀⟩ : BetaSpace X hβ) w := by linarith
    rw [stdProjObj_def, stdProjObj_def] at hobj
    rw [dist_comm _ 0, dist_comm _ w, dist_eq_norm, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hobj

/-- Explicit non-singleton sphere description of
`nearestPts (stdHyperParaboloid X hβ α) ⟨0, 0, γ₀⟩` when $\alpha\gamma_0 < -\alpha^2/\beta^2$
in a nontrivial inner product space. -/
theorem stdHyperParaboloid_nearestPts_case4c {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β} {γ₀ : ℝ}
    (hcrit : α * γ₀ < -(α ^ 2 / β ^ 2)) :
    VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ⟨0, 0, γ₀⟩ =
      {z : BetaSpace X hβ |
        z.x = 0 ∧ ‖z.y‖ = √(-2 * α * (γ₀ + α / β ^ 2)) ∧ z.γ = γ₀ + α / β ^ 2} ∧
      ¬ (VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ⟨0, 0, γ₀⟩).Subsingleton := by
  have hcrit' : (-α) ^ 2 / β ^ 2 < (-α) * γ₀ := by
    linarith [show (-α) ^ 2 / β ^ 2 = α ^ 2 / β ^ 2 by ring,
      show (-α) * γ₀ = -(α * γ₀) by ring]
  obtain ⟨heq', hns'⟩ := stdHyperParaboloid_nearestPts_case4a (X := X) (hβ := hβ)
    (neg_ne_zero.mpr hα) hcrit'
  have heq : VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) ⟨0, 0, γ₀⟩ =
      {z : BetaSpace X hβ |
        z.x = 0 ∧ ‖z.y‖ = √(-2 * α * (γ₀ + α / β ^ 2)) ∧ z.γ = γ₀ + α / β ^ 2} := by
    ext z
    rw [mem_nearestPts_stdHyperParaboloid_swap_iff, swapOp_apply]
    dsimp only
    rw [heq', Set.mem_ofPred_eq, Set.mem_ofPred_eq, swapOp_apply]
    dsimp only
    rw [show 2 * (-α) * (γ₀ - (-α) / β ^ 2) = -2 * α * (γ₀ + α / β ^ 2) by ring,
      show γ₀ - (-α) / β ^ 2 = γ₀ + α / β ^ 2 by ring]
    tauto
  refine ⟨heq, ?_⟩
  rw [nearestPts_stdHyperParaboloid_eq_swapOp_image,
    (swapOp X hβ).injective.subsingleton_image_iff, swapOp_apply]
  exact hns'

/-! ### Unified Theorem 3.1 -/

/-- Complete four-case characterization of `VariationalAnalysis.nearestPts` onto the standard
rectangular hyperbolic paraboloid $\widetilde{C}_\alpha$ in a nontrivial inner product space. -/
theorem theorem3_1_stdHyperParaboloid_nearestPts {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] {α β : ℝ} (hα : α ≠ 0) {hβ : 0 < β}
    (z₀ : BetaSpace X hβ) :
    (z₀.x ≠ 0 → z₀.y ≠ 0 →
      ∃! lam ∈ Set.Ioo (-1 : ℝ) 1,
        quinticFun α β (‖z₀.x‖ ^ 2 - ‖z₀.y‖ ^ 2) (‖z₀.x‖ ^ 2 + ‖z₀.y‖ ^ 2) z₀.γ lam = 0 ∧
          VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) z₀ =
            {⟨(1 + lam)⁻¹ • z₀.x, (1 - lam)⁻¹ • z₀.y, z₀.γ + lam * α / β ^ 2⟩}) ∧
    (z₀.x = 0 → z₀.y ≠ 0 →
      (α * (z₀.γ - α / β ^ 2) < -(‖z₀.y‖ ^ 2 / 8) →
        ∃! lam ∈ Set.Ioo (-1 : ℝ) 1,
          cubicFun₁ α β (‖z₀.y‖ ^ 2) z₀.γ lam = 0 ∧
            VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) z₀ =
              {⟨0, (1 - lam)⁻¹ • z₀.y, z₀.γ + lam * α / β ^ 2⟩}) ∧
      (-(‖z₀.y‖ ^ 2 / 8) ≤ α * (z₀.γ - α / β ^ 2) →
        VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) z₀ =
          {z : BetaSpace X hβ |
            ‖z.x‖ = √(2 * α * (z₀.γ - α / β ^ 2) + ‖z₀.y‖ ^ 2 / 4) ∧
              z.y = (1 / 2 : ℝ) • z₀.y ∧ z.γ = z₀.γ - α / β ^ 2} ∧
        ((VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) z₀).Subsingleton ↔
          α * (z₀.γ - α / β ^ 2) = -(‖z₀.y‖ ^ 2 / 8)))) ∧
    (z₀.x ≠ 0 → z₀.y = 0 →
      (‖z₀.x‖ ^ 2 / 8 < α * (z₀.γ + α / β ^ 2) →
        ∃! lam ∈ Set.Ioo (-1 : ℝ) 1,
          cubicFun₂ α β (‖z₀.x‖ ^ 2) z₀.γ lam = 0 ∧
            VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) z₀ =
              {⟨(1 + lam)⁻¹ • z₀.x, 0, z₀.γ + lam * α / β ^ 2⟩}) ∧
      (α * (z₀.γ + α / β ^ 2) ≤ ‖z₀.x‖ ^ 2 / 8 →
        VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) z₀ =
          {z : BetaSpace X hβ |
            z.x = (1 / 2 : ℝ) • z₀.x ∧
              ‖z.y‖ = √(-2 * α * (z₀.γ + α / β ^ 2) + ‖z₀.x‖ ^ 2 / 4) ∧
              z.γ = z₀.γ + α / β ^ 2} ∧
        ((VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) z₀).Subsingleton ↔
          α * (z₀.γ + α / β ^ 2) = ‖z₀.x‖ ^ 2 / 8))) ∧
    (z₀.x = 0 → z₀.y = 0 →
      (α ^ 2 / β ^ 2 < α * z₀.γ →
        VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) z₀ =
          {z : BetaSpace X hβ |
            ‖z.x‖ = √(2 * α * (z₀.γ - α / β ^ 2)) ∧ z.y = 0 ∧ z.γ = z₀.γ - α / β ^ 2} ∧
          ¬ (VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) z₀).Subsingleton) ∧
      (|α * z₀.γ| ≤ α ^ 2 / β ^ 2 →
        VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) z₀ = {0}) ∧
      (α * z₀.γ < -(α ^ 2 / β ^ 2) →
        VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) z₀ =
          {z : BetaSpace X hβ |
            z.x = 0 ∧ ‖z.y‖ = √(-2 * α * (z₀.γ + α / β ^ 2)) ∧ z.γ = z₀.γ + α / β ^ 2} ∧
          ¬ (VariationalAnalysis.nearestPts (stdHyperParaboloid X hβ α) z₀).Subsingleton)) := by
  rcases z₀ with ⟨u₀, v₀, γ₀⟩
  refine ⟨fun hu₀ hv₀ ↦ stdHyperParaboloid_nearestPts_case1 hα hu₀ hv₀ γ₀,
    fun hu₀ hv₀ ↦ ?_, fun hu₀ hv₀ ↦ ?_, fun hu₀ hv₀ ↦ ?_⟩
  · subst hu₀
    exact ⟨fun h ↦ stdHyperParaboloid_nearestPts_case2a hα hv₀ h,
      fun h ↦ ⟨stdHyperParaboloid_nearestPts_case2b hα hv₀ h,
        stdHyperParaboloid_nearestPts_case2b_subsingleton_iff hα hv₀ h⟩⟩
  · subst hv₀
    exact ⟨fun h ↦ stdHyperParaboloid_nearestPts_case3a hα hu₀ h,
      fun h ↦ ⟨stdHyperParaboloid_nearestPts_case3b hα hu₀ h,
        stdHyperParaboloid_nearestPts_case3b_subsingleton_iff hα hu₀ h⟩⟩
  · subst hu₀ hv₀
    exact ⟨fun h ↦ stdHyperParaboloid_nearestPts_case4a hα h,
      fun h ↦ stdHyperParaboloid_nearestPts_case4b hα h,
      fun h ↦ stdHyperParaboloid_nearestPts_case4c hα h⟩

end Papers.arxiv_2206_04878
