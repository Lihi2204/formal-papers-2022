/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemal Rogava, Mikheil Tsiklauri, Zurab
   Vashakidze, "On stability and convergence of a three-layer semi-discrete scheme for an
   abstract analogue of the Ball integro-differential equation", arXiv:2201.12345 (v1),
   https://arxiv.org/abs/2201.12345, DOI: https://doi.org/10.1016/j.jmaa.2022.126664. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12345.PicardIteration

/-!
# Contraction and Geometric Convergence of the Picard Iteration

Uniform Lipschitz contraction and geometric convergence of the Picard-type iterative method for
Rogava, Tsiklauri, and Vashakidze (`arXiv:2201.12345v1`,
`Rogava_Tsiklauri_Vashakidze_-_Article_Ball_Eq._2022-Updt.tex`).
Single-step Banach fixed-point solvability, multi-step global discrete existence, and the
$\ell^2(\mathbb{N}, \mathbb{R})$ large-step divergence counterexample live in
`Papers.arxiv_2201_12345.DiscreteSolvability`. All declarations are verified under standard Lean
axioms.

## Main declarations

* `picardStepTwoLip`: local Lipschitz contraction estimate for `picardIterStep` in $B^{1/2}$-norm.
* `picard_iter_step_two_contraction`, `picard_iter_geometric_convergence`.

## Source correspondence

* Section 7, Step 2 (`i2.43`, `i2.45`, `i45.3`–`i7.25`): `picardStepTwoLip`,
  `picard_iter_step_two_contraction`, `picard_iter_geometric_convergence`.

## Formalization Notes

* Proof-internal index typo at line 968: line 968 writes
  $Z_{k+1}^{(m)} = B^{1/2}(v_{k+1} - v_{k+1}^{(m+1)})$, whereas `i2.43` (line 970), `i7.11`
  (line 1052), and `i7.25` (line 1071) use
  $Z_{k+1}^{(m)} = B^{1/2}(v_{k+1} - v_{k+1}^{(m)}) = w_{k+1} - w_{k+1}^{(m)}$.
* Erratum 3c (`README.md#formalization-notes`): `theorem7.4` (line 1081) omits from its
  displayed statement the smallness conditions $\sqrt{\tau} M_3 \le q_0 < 1$ and
  $\sqrt{\tau} K_0 \le q < 1$ assumed in its proof at lines 960 and 1075 (see
  `Papers.arxiv_2201_12345.DiscreteSolvability`).
-/

public section

noncomputable section

namespace Papers.arxiv_2201_12345

open Filter LinearPMap MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace LinearPMap NNReal ENNReal

private lemma pmap_congr_arg {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E →ₗ.[ℝ] E}
    {x y : E} (hxy : x = y) (hx : x ∈ f.domain) (hy : y ∈ f.domain) :
    f ⟨x, hx⟩ = f ⟨y, hy⟩ := by subst hxy; rfl

/-- Coercive domination bound $\|u\| \le m_B^{-1/2} \|B^{1/2} u\|$ for $u \in D(B^{1/2})$. -/
lemma norm_le_inv_sqrt_mul_posRpow_half {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {B : H →ₗ.[ℝ] H}
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (u : (B.posRpow (1 / 2)).domain) :
    ‖(u : H)‖ ≤ (1 / Real.sqrt mB) * ‖B.posRpow (1 / 2) u‖ := by
  have h := B.norm_le_inv_rpow_mul_norm_posRpow hB hmB_pos hmB (by positivity : (0 : ℝ) ≤ 1 / 2) u
  rwa [Real.rpow_neg hmB_pos.le, ← Real.sqrt_eq_rpow, ← one_div] at h

/-- Geometric contraction iterate bound $a_m \le q^m a_0$ from $a_{m+1} \le q a_m$ ($q \ge 0$). -/
lemma geom_contraction_iterate_bound {q : ℝ} (hq0 : 0 ≤ q) {a : ℕ → ℝ}
    (ha : ∀ m, a (m + 1) ≤ q * a m) : ∀ m, a m ≤ q ^ m * a 0 := fun m ↦ by
  induction m with
  | zero => simp
  | succ m ih => exact (ha m).trans ((mul_le_mul_of_nonneg_left ih hq0).trans_eq (by ring))

/-! ### 1. Step 2 Lipschitz Contraction and Geometric Convergence -/

section ContractionHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma picardAlpha_sub_abs_le {ψ₃ : ℝ → ℝ} {L₃ : ℝ} (hL₃_nn : 0 ≤ L₃)
    {U_max : ℝ}
    (hL₃ : ∀ {x₁ y₁ x₂ y₂ : ℝ}, x₁ ∈ Icc 0 U_max → y₁ ∈ Icc 0 U_max → x₂ ∈ Icc 0 U_max →
      y₂ ∈ Icc 0 U_max →
      |integralMean ψ₃ x₁ y₁ - integralMean ψ₃ x₂ y₂| ≤ L₃ * (|x₁ - x₂| + |y₁ - y₂|))
    {cB RB R₇ τ t_bar M_diff : ℝ} (hcB : 0 ≤ cB) (hRB : 0 ≤ RB) (hR₇ : 0 ≤ R₇)
    (hτ : 0 < τ) (hτ_le : τ ≤ t_bar) (ht_bar : 0 < t_bar)
    {u_prev v₁ v₂ : H} (hu_H : ‖u_prev‖ ≤ cB * (2 * R₇ + RB))
    (hc₁ : ‖(2 : ℝ) • v₁ - u_prev‖ ≤ cB * (2 * R₇ + RB))
    (hc₂ : ‖(2 : ℝ) • v₂ - u_prev‖ ≤ cB * (2 * R₇ + RB))
    (hU : (cB * (2 * R₇ + RB)) ^ 2 = U_max)
    (hdiff : ‖v₁ - v₂‖ ≤ cB * M_diff) :
    |picardAlpha ψ₃ τ u_prev v₁ - picardAlpha ψ₃ τ u_prev v₂| ≤
      τ * (t_bar * L₃ * (4 * cB ^ 2 * (2 * R₇ + RB))) * M_diff := by
  have hsq_le : ∀ {x M' : ℝ}, 0 ≤ x → x ≤ M' → x ^ 2 ≤ M' ^ 2 := fun hx hle ↦
    sq_le_sq' (by linarith) hle
  rw [picardAlpha_def, picardAlpha_def,
    show (2 + τ ^ 2 * integralMean ψ₃ (‖u_prev‖ ^ 2) (‖(2 : ℝ) • v₁ - u_prev‖ ^ 2)) -
        (2 + τ ^ 2 * integralMean ψ₃ (‖u_prev‖ ^ 2) (‖(2 : ℝ) • v₂ - u_prev‖ ^ 2)) =
      τ * (τ * (integralMean ψ₃ (‖u_prev‖ ^ 2) (‖(2 : ℝ) • v₁ - u_prev‖ ^ 2) -
        integralMean ψ₃ (‖u_prev‖ ^ 2) (‖(2 : ℝ) • v₂ - u_prev‖ ^ 2))) by ring,
    abs_mul, abs_of_pos hτ, abs_mul, abs_of_pos hτ]
  have him := hL₃ ⟨sq_nonneg _, hU ▸ hsq_le (norm_nonneg _) hu_H⟩
    ⟨sq_nonneg _, hU ▸ hsq_le (norm_nonneg _) hc₁⟩
    ⟨sq_nonneg _, hU ▸ hsq_le (norm_nonneg _) hu_H⟩
    ⟨sq_nonneg _, hU ▸ hsq_le (norm_nonneg _) hc₂⟩
  rw [sub_self, abs_zero, zero_add] at him
  have hsq_diff : |‖(2 : ℝ) • v₁ - u_prev‖ ^ 2 - ‖(2 : ℝ) • v₂ - u_prev‖ ^ 2| ≤
      (4 * cB ^ 2 * (2 * R₇ + RB)) * M_diff := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    have h1 : ‖(2 : ℝ) • v₁ - u_prev‖ + ‖(2 : ℝ) • v₂ - u_prev‖ ≤ 2 * (cB * (2 * R₇ + RB)) := by
      linarith
    have h2 : |‖(2 : ℝ) • v₁ - u_prev‖ - ‖(2 : ℝ) • v₂ - u_prev‖| ≤ 2 * cB * M_diff := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [show ((2 : ℝ) • v₁ - u_prev) - ((2 : ℝ) • v₂ - u_prev) = (2 : ℝ) • (v₁ - v₂) by module,
        norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      linarith
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hτ_le
    (him.trans (mul_le_mul_of_nonneg_left hsq_diff hL₃_nn)) (abs_nonneg _) ht_bar.le)
    hτ.le).trans_eq (by ring)

private lemma picardGamma_sub_abs_le {A : H →ₗ.[ℝ] H} {ψ₁ ψ₂ : ℝ → ℝ} {L₁ L₂ : ℝ}
    (hL₁_nn : 0 ≤ L₁) (hL₂_nn : 0 ≤ L₂) {Γ_max : ℝ}
    (hL₁ : ∀ {x₁ y₁ x₂ y₂ : ℝ}, x₁ ∈ Icc 0 Γ_max → y₁ ∈ Icc 0 Γ_max → x₂ ∈ Icc 0 Γ_max →
      y₂ ∈ Icc 0 Γ_max →
      |integralMean ψ₁ x₁ y₁ - integralMean ψ₁ x₂ y₂| ≤ L₁ * (|x₁ - x₂| + |y₁ - y₂|))
    (hL₂ : ∀ {x₁ y₁ x₂ y₂ : ℝ}, x₁ ∈ Icc 0 Γ_max → y₁ ∈ Icc 0 Γ_max → x₂ ∈ Icc 0 Γ_max →
      y₂ ∈ Icc 0 Γ_max →
      |integralMean ψ₂ x₁ y₁ - integralMean ψ₂ x₂ y₂| ≤ L₂ * (|x₁ - x₂| + |y₁ - y₂|))
    {cA RB R₇ τ t_bar M_diff : ℝ} (hcA : 0 ≤ cA) (hRB : 0 ≤ RB) (hR₇ : 0 ≤ R₇)
    (hτ : 0 < τ) (hτ_le : τ ≤ t_bar) (ht_bar : 0 < t_bar)
    {up_Ah v₁_Ah v₂_Ah : (A.posRpow (1 / 2)).domain}
    (hup : ‖A.posRpow (1 / 2) up_Ah‖ ≤ cA * (2 * R₇ + RB))
    (hc₁ : ‖A.posRpow (1 / 2) ((2 : ℝ) • v₁_Ah - up_Ah)‖ ≤ cA * (2 * R₇ + RB))
    (hc₂ : ‖A.posRpow (1 / 2) ((2 : ℝ) • v₂_Ah - up_Ah)‖ ≤ cA * (2 * R₇ + RB))
    (hΓ : (cA * (2 * R₇ + RB)) ^ 2 = Γ_max)
    (hdiff : ‖A.posRpow (1 / 2) v₁_Ah - A.posRpow (1 / 2) v₂_Ah‖ ≤ cA * M_diff) :
    |picardGamma A ψ₁ ψ₂ τ up_Ah v₁_Ah - picardGamma A ψ₁ ψ₂ τ up_Ah v₂_Ah| ≤
      τ * ((t_bar * L₁ + L₂) * (4 * cA ^ 2 * (2 * R₇ + RB))) * M_diff := by
  have hsq_le : ∀ {x M' : ℝ}, 0 ≤ x → x ≤ M' → x ^ 2 ≤ M' ^ 2 := fun hx hle ↦
    sq_le_sq' (by linarith) hle
  rw [picardGamma_def, picardGamma_def]; dsimp only
  let g₁ := ‖A.posRpow (1 / 2) ((2 : ℝ) • v₁_Ah - up_Ah)‖ ^ 2
  let g₂ := ‖A.posRpow (1 / 2) ((2 : ℝ) • v₂_Ah - up_Ah)‖ ^ 2
  let gp := ‖A.posRpow (1 / 2) up_Ah‖ ^ 2
  have hg_diff : |g₁ - g₂| ≤ (4 * cA ^ 2 * (2 * R₇ + RB)) * M_diff := by
    dsimp only [g₁, g₂]; rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    have h1 : ‖A.posRpow (1 / 2) ((2 : ℝ) • v₁_Ah - up_Ah)‖ +
        ‖A.posRpow (1 / 2) ((2 : ℝ) • v₂_Ah - up_Ah)‖ ≤ 2 * (cA * (2 * R₇ + RB)) := by
      linarith
    have h2 : |‖A.posRpow (1 / 2) ((2 : ℝ) • v₁_Ah - up_Ah)‖ -
        ‖A.posRpow (1 / 2) ((2 : ℝ) • v₂_Ah - up_Ah)‖| ≤ 2 * cA * M_diff := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [(A.posRpow (1 / 2)).map_sub, (A.posRpow (1 / 2)).map_sub,
        (A.posRpow (1 / 2)).map_smul, (A.posRpow (1 / 2)).map_smul,
        show ((2 : ℝ) • A.posRpow (1 / 2) v₁_Ah - A.posRpow (1 / 2) up_Ah) -
          ((2 : ℝ) • A.posRpow (1 / 2) v₂_Ah - A.posRpow (1 / 2) up_Ah) =
          (2 : ℝ) • (A.posRpow (1 / 2) v₁_Ah - A.posRpow (1 / 2) v₂_Ah) by module,
        norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      linarith
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hgp_G : gp ∈ Icc 0 Γ_max := ⟨sq_nonneg _, hΓ ▸ hsq_le (norm_nonneg _) hup⟩
  have hg₁_G : g₁ ∈ Icc 0 Γ_max := ⟨sq_nonneg _, hΓ ▸ hsq_le (norm_nonneg _) hc₁⟩
  have hg₂_G : g₂ ∈ Icc 0 Γ_max := ⟨sq_nonneg _, hΓ ▸ hsq_le (norm_nonneg _) hc₂⟩
  have him1 := hL₁ hgp_G hg₁_G hgp_G hg₂_G
  rw [sub_self, abs_zero, zero_add] at him1
  have him2 := hL₂ hg₁_G hg₁_G hg₂_G hg₂_G
  rw [integralMean_self, integralMean_self] at him2
  have hterm1 :
      |τ * (integralMean ψ₁ gp g₁ - integralMean ψ₁ gp g₂)| ≤ t_bar * (L₁ * |g₁ - g₂|) := by
    rw [abs_mul, abs_of_pos hτ]
    exact mul_le_mul hτ_le him1 (abs_nonneg _) ht_bar.le
  have hterm2 : |(1 / 2 : ℝ) * (ψ₂ g₁ - ψ₂ g₂)| ≤ L₂ * |g₁ - g₂| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mul_le_mul_of_nonneg_left him2 (by norm_num)).trans_eq (by ring)
  rw [show τ * (τ * integralMean ψ₁ gp g₁ + 1 / 2 * ψ₂ g₁) -
      τ * (τ * integralMean ψ₁ gp g₂ + 1 / 2 * ψ₂ g₂) =
      τ * (τ * (integralMean ψ₁ gp g₁ - integralMean ψ₁ gp g₂) +
        (1 / 2 : ℝ) * (ψ₂ g₁ - ψ₂ g₂)) by ring, abs_mul, abs_of_pos hτ]
  have htri : |τ * (integralMean ψ₁ gp g₁ - integralMean ψ₁ gp g₂) +
      (1 / 2 : ℝ) * (ψ₂ g₁ - ψ₂ g₂)| ≤ (t_bar * L₁ + L₂) * |g₁ - g₂| :=
    (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_left (htri.trans (mul_le_mul_of_nonneg_left hg_diff
    (by positivity))) hτ.le).trans_eq (by ring)

/-- Uniform local Lipschitz bound for `picardIterStep` in $B^{1/2}$-norm on bounded
$B^{1/2}$-balls of radius $M_7$. -/
lemma picardStepTwoLip {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {K_M : ℝ≥0} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖)
    (hdom_eq : A.domain = (B.posRpow (1 / 2)).domain) (hM : LipschitzWith K_M M)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht_bar : 0 < t_bar)
    (hψ₁ : ContDiffOn ℝ 1 ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂ : ContDiffOn ℝ 1 ψ₂ (Ici 0)) (hψ₂_nn : ∀ s ≥ 0, 0 ≤ ψ₂ s)
    (hψ₃ : ContDiffOn ℝ 1 ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s)
    (R_B R_f M₇ : ℝ) :
    ∃ K₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ t_bar →
      ∀ (u_prev u_curr : B.domain) (f_k : H),
        ‖B.posRpow (1 / 2) ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩‖ ≤
          R_B →
        ‖B.posRpow (1 / 2) ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩‖ ≤
          R_B →
        ‖f_k‖ ≤ R_f →
        ∀ (v₁ v₂ : (B.posRpow (1 / 2)).domain),
          ‖B.posRpow (1 / 2) v₁‖ ≤ M₇ → ‖B.posRpow (1 / 2) v₂‖ ≤ M₇ →
          let step := picardIterStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC
            (A.domain_le_posRpow_half hA hmA_pos hmA) u_prev u_curr f_k
          ∃ h₁ : step (v₁ : H) ∈ B.domain, ∃ h₂ : step (v₂ : H) ∈ B.domain,
            ‖B.posRpow (1 / 2) ⟨step (v₁ : H), B.domain_le_posRpow_half hB hmB_pos hmB h₁⟩ -
              B.posRpow (1 / 2) ⟨step (v₂ : H), B.domain_le_posRpow_half hB hmB_pos hmB h₂⟩‖ ≤
              Real.sqrt τ * K₀ * ‖B.posRpow (1 / 2) v₁ - B.posRpow (1 / 2) v₂‖ := by
  let RB : ℝ := max R_B 0; let Rf : ℝ := max R_f 0; let R₇ : ℝ := max M₇ 0
  have hRB : 0 ≤ RB := le_max_right _ _; have hRf : 0 ≤ Rf := le_max_right _ _
  have hR₇ : 0 ≤ R₇ := le_max_right _ _
  let cA : ℝ := b₀ / Real.sqrt mA; let cB : ℝ := 1 / Real.sqrt mB
  let Γ_max : ℝ := (cA * (2 * R₇ + RB)) ^ 2; let U_max : ℝ := (cB * (2 * R₇ + RB)) ^ 2
  obtain ⟨M₂_raw, hM₂_bd⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := Γ_max)).exists_bound_of_continuousOn
      (hψ₂.continuousOn.mono Icc_subset_Ici_self)
  let M₂ : ℝ := max M₂_raw 0; have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  obtain ⟨L₁, hL₁_nn, hL₁⟩ := exists_abs_integralMean_sub_le hψ₁ (by positivity : 0 ≤ Γ_max)
  obtain ⟨L₂, hL₂_nn, hL₂⟩ := exists_abs_integralMean_sub_le hψ₂ (by positivity : 0 ≤ Γ_max)
  obtain ⟨L₃, hL₃_nn, hL₃⟩ := exists_abs_integralMean_sub_le hψ₃ (by positivity : 0 ≤ U_max)
  let ν₀ : ℝ := 1 / Real.sqrt (2 * a₁); have hν₀_pos : 0 < ν₀ := by positivity
  let G_bd : ℝ := t_bar * Rf + t_bar * ((K_M : ℝ) * (cB * RB) + ‖M 0‖) + ‖N‖ * (cB * RB) +
    t_bar * (a₀ * (b₀ * RB))
  let H_bd : ℝ := (1 / 2) * M₂ * b₀ * R₇ + ‖N‖ * cB * R₇ + G_bd
  let C_T : ℝ := (1 / 2) * t_bar * H_bd + Real.sqrt t_bar * (a₁ * ν₀ * RB) + RB * cB
  let C_A : ℝ := b₀ * (Real.sqrt t_bar * ν₀ * H_bd + RB) +
    (1 + b₀ * ‖baInvHalf A B‖) * (b₀ * RB)
  let K_α : ℝ := t_bar * L₃ * (4 * cB ^ 2 * (2 * R₇ + RB))
  let K_γ : ℝ := (t_bar * L₁ + L₂) * (4 * cA ^ 2 * (2 * R₇ + RB))
  let K₀ : ℝ := ν₀ * (K_α * C_T + K_γ * C_A + (1 / 2) * M₂ * b₀ + ‖N‖ * cB) + 1
  refine ⟨K₀, by positivity,
    fun {τ} hτ hτ_le u_prev u_curr f_k hup huc hf v₁ v₂ hv₁ hv₂ ↦ ?_⟩
  have hβ_ge : τ * a₁ ≤ τ * (a₁ + τ * a₂) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hτ.le ha₂.le)) hτ.le
  have hβ : 0 < τ * (a₁ + τ * a₂) := lt_of_lt_of_le (mul_pos hτ ha₁) hβ_ge
  have hdom_A_Ah := A.domain_le_posRpow_half hA hmA_pos hmA
  obtain ⟨h₁, hB₁⟩ := picardHalfMap_step_eq N M hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le hAB
    hdom_AC hdom_A_Ah hψ₁.continuousOn hψ₁_nn hψ₂_nn hψ₃.continuousOn hψ₃_nn hτ hβ u_prev u_curr
    f_k v₁
  obtain ⟨h₂, hB₂⟩ := picardHalfMap_step_eq N M hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le hAB
    hdom_AC hdom_A_Ah hψ₁.continuousOn hψ₁_nn hψ₂_nn hψ₃.continuousOn hψ₃_nn hτ hβ u_prev u_curr
    f_k v₂
  refine ⟨h₁, h₂, ?_⟩; rw [hB₁, hB₂]
  let hv₁A := posRpow_half_domain_le_of_isSelfAdjoint hA hB hmB_pos hmB hdom_BA hAB v₁.2
  let hv₂A := posRpow_half_domain_le_of_isSelfAdjoint hA hB hmB_pos hmB hdom_BA hAB v₂.2
  let up_Ah : (A.posRpow (1 / 2)).domain := ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩
  let v₁_Ah : (A.posRpow (1 / 2)).domain := ⟨(v₁ : H), hdom_A_Ah hv₁A⟩
  let v₂_Ah : (A.posRpow (1 / 2)).domain := ⟨(v₂ : H), hdom_A_Ah hv₂A⟩
  let α₁ := picardAlpha ψ₃ τ (u_prev : H) (v₁ : H)
  let α₂ := picardAlpha ψ₃ τ (u_prev : H) (v₂ : H)
  let β := τ * (a₁ + τ * a₂)
  let γ₁ := picardGamma A ψ₁ ψ₂ τ up_Ah v₁_Ah; let γ₂ := picardGamma A ψ₁ ψ₂ τ up_Ah v₂_Ah
  have hα₁_ge : 2 ≤ α₁ := two_le_picardAlpha hψ₃.continuousOn hψ₃_nn τ (u_prev : H) (v₁ : H)
  have hα₂_ge : 2 ≤ α₂ := two_le_picardAlpha hψ₃.continuousOn hψ₃_nn τ (u_prev : H) (v₂ : H)
  have hα₁ : 0 < α₁ := lt_of_lt_of_le two_pos hα₁_ge
  have hα₂ : 0 < α₂ := lt_of_lt_of_le two_pos hα₂_ge
  have hγ₁ : 0 ≤ γ₁ := picardGamma_nonneg hψ₁.continuousOn hψ₁_nn hψ₂_nn hτ.le up_Ah v₁_Ah
  have hγ₂ : 0 ≤ γ₂ := picardGamma_nonneg hψ₁.continuousOn hψ₁_nn hψ₂_nn hτ.le up_Ah v₂_Ah
  have hL_norm : ‖abInvHalf A B‖ ≤ b₀ := (abInvHalf_spec hA hB hmB_pos hmB hdom_BA hb₀.le hAB).1
  have hP_bd : ∀ {α' γ' : ℝ}, 2 ≤ α' → 0 ≤ γ' → ‖picardP A B α' β γ'‖ ≤ ν₀ / Real.sqrt τ := by
    intro α' γ' hα' hγ'
    have hα'_pos : 0 < α' := lt_of_lt_of_le two_pos hα'
    have h1 := (isSelfAdjoint_and_picardStepInv_spec hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le
      hAB hα'_pos hβ hγ').2.2.2.1
    have hmul_ab : 2 * a₁ * τ ≤ α' * β := by
      calc 2 * a₁ * τ = 2 * (τ * a₁) := by ring
        _ ≤ α' * β := mul_le_mul hα' hβ_ge (by positivity) hα'_pos.le
    refine h1.trans ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt hmul_ab)).trans_eq ?_)
    dsimp only [ν₀]; rw [div_div, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * a₁) τ]
  have hP₁_norm := hP_bd hα₁_ge hγ₁; have hP₂_norm := hP_bd hα₂_ge hγ₂
  have hup_RB :
      ‖B.posRpow (1 / 2) ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩‖ ≤ RB :=
    hup.trans (le_max_left _ _)
  have huc_RB :
      ‖B.posRpow (1 / 2) ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩‖ ≤ RB :=
    huc.trans (le_max_left _ _)
  have hv₁_R₇ : ‖B.posRpow (1 / 2) v₁‖ ≤ R₇ := hv₁.trans (le_max_left _ _)
  have hv₂_R₇ : ‖B.posRpow (1 / 2) v₂‖ ≤ R₇ := hv₂.trans (le_max_left _ _)
  have hcand_Bh : ∀ v : (B.posRpow (1 / 2)).domain, ‖B.posRpow (1 / 2) v‖ ≤ R₇ →
      ‖B.posRpow (1 / 2) ((2 : ℝ) • v - ⟨(u_prev : H),
        B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩)‖ ≤ 2 * R₇ + RB := fun v hv ↦ by
    rw [(B.posRpow (1 / 2)).map_sub, (B.posRpow (1 / 2)).map_smul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]; linarith
  have hcand_Ah : ∀ v : (B.posRpow (1 / 2)).domain, ‖B.posRpow (1 / 2) v‖ ≤ R₇ →
      let hvA' := posRpow_half_domain_le_of_isSelfAdjoint hA hB hmB_pos hmB hdom_BA hAB v.2
      ‖A.posRpow (1 / 2) ((2 : ℝ) • ⟨(v : H), hdom_A_Ah hvA'⟩ - up_Ah)‖ ≤ cA * (2 * R₇ + RB) :=
    fun v hv ↦ by
      have h1 := norm_posRpow_half_le_div_sqrt_mul_posRpow_half hA hmA_pos hmA hB hmB_pos hmB
        hdom_BA hb₀.le hAB ((2 : ℝ) • v - ⟨(u_prev : H),
          B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩)
      exact le_trans (le_of_eq (congrArg norm (pmap_congr_arg rfl _ _)))
        (h1.trans (mul_le_mul_of_nonneg_left (hcand_Bh v hv) (by positivity)))
  have hcand_H : ∀ v : (B.posRpow (1 / 2)).domain, ‖B.posRpow (1 / 2) v‖ ≤ R₇ →
      ‖(2 : ℝ) • (v : H) - (u_prev : H)‖ ≤ cB * (2 * R₇ + RB) := fun v hv ↦
    (norm_le_inv_sqrt_mul_posRpow_half hB hmB_pos hmB ((2 : ℝ) • v -
      ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩)).trans
      (mul_le_mul_of_nonneg_left (hcand_Bh v hv) (by positivity))
  have hup_Ah_le : ‖A.posRpow (1 / 2) up_Ah‖ ≤ cA * (2 * R₇ + RB) :=
    (norm_posRpow_half_le_div_sqrt_mul_posRpow_half hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le hAB
      ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hup_H_le : ‖(u_prev : H)‖ ≤ cB * (2 * R₇ + RB) :=
    (norm_le_inv_sqrt_mul_posRpow_half hB hmB_pos hmB
      ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hψ₂_le : ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2) ≤ M₂ := by
    have hsq : ‖A.posRpow (1 / 2) up_Ah‖ ^ 2 ≤ Γ_max :=
      sq_le_sq' (by linarith [norm_nonneg (A.posRpow (1 / 2) up_Ah)]) hup_Ah_le
    have h1 := hM₂_bd _ ⟨sq_nonneg _, hsq⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hψ₂_nn _ (sq_nonneg _))] at h1
    exact h1.trans (le_max_left _ _)
  have hdiff_H : ‖(v₁ : H) - (v₂ : H)‖ ≤ cB * ‖B.posRpow (1 / 2) v₁ - B.posRpow (1 / 2) v₂‖ := by
    have h := norm_le_inv_sqrt_mul_posRpow_half hB hmB_pos hmB (v₁ - v₂)
    rwa [(B.posRpow (1 / 2)).map_sub] at h
  have hdiff_Ah : ‖A.posRpow (1 / 2) v₁_Ah - A.posRpow (1 / 2) v₂_Ah‖ ≤
      cA * ‖B.posRpow (1 / 2) v₁ - B.posRpow (1 / 2) v₂‖ := by
    have h := norm_posRpow_half_le_div_sqrt_mul_posRpow_half hA hmA_pos hmA hB hmB_pos hmB hdom_BA
      hb₀.le hAB (v₁ - v₂)
    rw [(B.posRpow (1 / 2)).map_sub] at h
    exact ((pmap_congr_arg rfl _ _).symm.trans ((A.posRpow (1 / 2)).map_sub v₁_Ah v₂_Ah)).symm ▸ h
  have hα_lip : |α₁ - α₂| ≤ τ * K_α * ‖B.posRpow (1 / 2) v₁ - B.posRpow (1 / 2) v₂‖ :=
    picardAlpha_sub_abs_le hL₃_nn hL₃ (by positivity) hRB hR₇ hτ hτ_le ht_bar hup_H_le
      (hcand_H v₁ hv₁_R₇) (hcand_H v₂ hv₂_R₇) rfl hdiff_H
  have hγ_lip : |γ₁ - γ₂| ≤ τ * K_γ * ‖B.posRpow (1 / 2) v₁ - B.posRpow (1 / 2) v₂‖ :=
    picardGamma_sub_abs_le hL₁_nn hL₂_nn hL₁ hL₂ (by positivity) hRB hR₇ hτ hτ_le ht_bar hup_Ah_le
      (hcand_Ah v₁ hv₁_R₇) (hcand_Ah v₂ hv₂_R₇) rfl hdiff_Ah
  let g_k : H := τ • f_k - τ • M (u_curr : H) + N (u_prev : H) -
    τ • C ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩
  let h₁_vec : H := ((1 / 2 : ℝ) * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2)) •
      abInvHalf A B (B.posRpow (1 / 2) v₁) - N (v₁ : H) + g_k
  let h₂_vec : H := ((1 / 2 : ℝ) * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2)) •
      abInvHalf A B (B.posRpow (1 / 2) v₂) - N (v₂ : H) + g_k
  let rhs₁ : H := τ • h₁_vec + (τ * a₁) • B u_prev + (2 : ℝ) • (u_curr : H)
  let rhs₂ : H := τ • h₂_vec + (τ * a₁) • B u_prev + (2 : ℝ) • (u_curr : H)
  have hrhs_eq : ∀ v : (B.posRpow (1 / 2)).domain, ∀ h_vec : H,
      h_vec = ((1 / 2 : ℝ) * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2)) •
          abInvHalf A B (B.posRpow (1 / 2) v) - N (v : H) + g_k →
      ((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2)) •
          abInvHalf A B (B.posRpow (1 / 2) v) - τ • N (v : H) +
        picardRhsVec B C N M a₁ τ u_prev ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩ f_k =
        τ • h_vec + (τ * a₁) • B u_prev + (2 : ℝ) • (u_curr : H) := fun v h_vec hh ↦ by
    rw [hh, picardRhsVec_def]; dsimp only [g_k]; module
  rw [hrhs_eq v₁ h₁_vec rfl, hrhs_eq v₂ h₂_vec rfl]
  have hrhs_sub : rhs₁ - rhs₂ = τ • (h₁_vec - h₂_vec) := by dsimp only [rhs₁, rhs₂]; module
  have hdecom : picardP A B α₁ β γ₁ rhs₁ - picardP A B α₂ β γ₂ rhs₂ =
      (picardP A B α₁ β γ₁ rhs₁ - picardP A B α₂ β γ₂ rhs₁) +
        picardP A B α₂ β γ₂ (τ • (h₁_vec - h₂_vec)) := by
    rw [← hrhs_sub, _root_.map_sub (picardP A B α₂ β γ₂)]; abel
  rw [hdecom]
  obtain ⟨hz₂, hP_diff⟩ := picardP_sub_picardP_apply hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le
    hAB hα₁ hα₂ hβ hγ₁ hγ₂ rhs₁
  have hh₁_norm : ‖h₁_vec‖ ≤ H_bd := by
    have hup_n := (norm_le_inv_sqrt_mul_posRpow_half hB hmB_pos hmB
      ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩).trans
      (mul_le_mul_of_nonneg_left hup_RB (by positivity))
    have huc_n := (norm_le_inv_sqrt_mul_posRpow_half hB hmB_pos hmB
      ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩).trans
      (mul_le_mul_of_nonneg_left huc_RB (by positivity))
    have hAuc_n := (norm_apply_le_posRpow_half_of_isSelfAdjoint hA hB hmB_pos hmB hdom_BA hb₀.le hAB
      ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩).trans
      (mul_le_mul_of_nonneg_left huc_RB hb₀.le)
    have hCuc_n := (hCA ⟨(u_curr : H), hdom_BA u_curr.2⟩).trans
      (mul_le_mul_of_nonneg_left hAuc_n ha₀.le)
    have hMuc_n : ‖M (u_curr : H)‖ ≤ (K_M : ℝ) * (cB * RB) + ‖M 0‖ := by
      have hlip := hM.dist_le_mul (u_curr : H) 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at hlip
      have htri := norm_add_le (M (u_curr : H) - M 0) (M 0); rw [sub_add_cancel] at htri
      linarith [mul_le_mul_of_nonneg_left huc_n (NNReal.coe_nonneg K_M)]
    have hg_n : ‖g_k‖ ≤ G_bd := by
      have h1 : ‖g_k‖ ≤ τ * ‖f_k‖ + τ * ‖M (u_curr : H)‖ + ‖N (u_prev : H)‖ +
          τ * ‖C ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩‖ := by
        dsimp only [g_k]
        have hs1 := norm_sub_le (τ • f_k - τ • M (u_curr : H) + N (u_prev : H))
          (τ • C ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩)
        have ha1 := norm_add_le (τ • f_k - τ • M (u_curr : H)) (N (u_prev : H))
        have hs2 := norm_sub_le (τ • f_k) (τ • M (u_curr : H))
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hτ] at hs1 ha1 hs2; linarith
      have hm1 := mul_le_mul hτ_le (hf.trans (le_max_left R_f 0)) (norm_nonneg _) ht_bar.le
      have hm2 := mul_le_mul hτ_le hMuc_n (norm_nonneg _) ht_bar.le
      have hm3 := mul_le_mul hτ_le hCuc_n (norm_nonneg _) ht_bar.le
      have hNup := (N.le_opNorm (u_prev : H)).trans
        (mul_le_mul_of_nonneg_left hup_n (norm_nonneg N))
      dsimp only [G_bd]; linarith
    have hLv1 := (abInvHalf A B).le_opNorm (B.posRpow (1 / 2) v₁) |>.trans
      (mul_le_mul hL_norm hv₁_R₇ (norm_nonneg _) hb₀.le)
    have hNv1 := (N.le_opNorm (v₁ : H)).trans (mul_le_mul_of_nonneg_left
      ((norm_le_inv_sqrt_mul_posRpow_half hB hmB_pos hmB v₁).trans
        (mul_le_mul_of_nonneg_left hv₁_R₇ (by positivity))) (norm_nonneg N))
    have htri : ‖h₁_vec‖ ≤
        ‖((1 / 2 : ℝ) * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2)) •
            abInvHalf A B (B.posRpow (1 / 2) v₁)‖ + ‖N (v₁ : H)‖ + G_bd :=
      (norm_add_le _ g_k).trans (add_le_add (norm_sub_le _ _) hg_n)
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by positivity) (hψ₂_nn _ (sq_nonneg _)))] at htri
    have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hψ₂_le (by norm_num : (0 : ℝ) ≤ 1 / 2))
      hLv1 (norm_nonneg _) (by positivity)
    dsimp only [H_bd]; linarith
  have hT₂_norm : ‖picardStepInv A B α₂ β γ₂‖ ≤ 1 / 2 :=
    (isSelfAdjoint_and_picardStepInv_spec hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le hAB hα₂ hβ
      hγ₂).2.2.1.trans (one_div_le_one_div_of_le two_pos hα₂_ge)
  have hT₂_rhs₁ : ‖picardStepInv A B α₂ β γ₂ rhs₁‖ ≤ C_T := by
    dsimp only [rhs₁]
    rw [_root_.map_add, _root_.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_smul]
    have h1 : ‖τ • picardStepInv A B α₂ β γ₂ h₁_vec‖ ≤ (1 / 2) * t_bar * H_bd := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
      have h := (picardStepInv A B α₂ β γ₂).le_opNorm h₁_vec |>.trans
        (mul_le_mul hT₂_norm hh₁_norm (norm_nonneg _) (by positivity))
      exact (mul_le_mul hτ_le h (norm_nonneg _) ht_bar.le).trans_eq (by ring)
    have h2 : ‖(τ * a₁) • picardStepInv A B α₂ β γ₂ (B u_prev)‖ ≤
        Real.sqrt t_bar * (a₁ * ν₀ * RB) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hτ ha₁)]
      have hTB := (picardP_apply_B_and_norm_le hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le hAB hα₂
        hβ hγ₂ u_prev).2.2
      have h2a₁τ : 2 * a₁ * τ ≤ α₂ * β := by
        calc 2 * a₁ * τ = 2 * (τ * a₁) := by ring
          _ ≤ α₂ * β := mul_le_mul hα₂_ge hβ_ge (by positivity) hα₂.le
      have hinv : 1 / Real.sqrt (α₂ * β) ≤ ν₀ / Real.sqrt τ := by
        refine (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt h2a₁τ)).trans_eq ?_
        dsimp only [ν₀]; rw [div_div, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * a₁) τ]
      have h3 := mul_le_mul_of_nonneg_left (hTB.trans (mul_le_mul hinv hup_RB (norm_nonneg _)
        (by positivity))) (mul_pos hτ ha₁).le
      refine h3.trans ?_
      have hst : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
      have heq : τ * a₁ * (ν₀ / Real.sqrt τ * RB) = Real.sqrt τ * (a₁ * ν₀ * RB) := by
        field_simp [hst]; rw [Real.sq_sqrt hτ.le]
      rw [heq]; exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hτ_le) (by positivity)
    have h3 : ‖(2 : ℝ) • picardStepInv A B α₂ β γ₂ (u_curr : H)‖ ≤ RB * cB := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      have huc_n := (norm_le_inv_sqrt_mul_posRpow_half hB hmB_pos hmB
        ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩).trans
        (mul_le_mul_of_nonneg_left huc_RB (by positivity))
      have hT := (picardStepInv A B α₂ β γ₂).le_opNorm (u_curr : H) |>.trans
        (mul_le_mul hT₂_norm huc_n (norm_nonneg _) (by positivity))
      linarith
    have htri := (norm_add_le _ ((2 : ℝ) • picardStepInv A B α₂ β γ₂ (u_curr : H))).trans
      (add_le_add (norm_add_le (τ • picardStepInv A B α₂ β γ₂ h₁_vec)
        ((τ * a₁) • picardStepInv A B α₂ β γ₂ (B u_prev))) h3)
    dsimp only [C_T]; linarith
  have hAT₂_rhs₁ : ‖A ⟨picardStepInv A B α₂ β γ₂ rhs₁, hdom_BA hz₂⟩‖ ≤ C_A := by
    have hT₂_r := (isSelfAdjoint_and_picardStepInv_spec hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le
      hAB hα₂ hβ hγ₂).2.2.2.2.1
    obtain ⟨hza, -, -, hAa⟩ := hT₂_r (τ • h₁_vec + (τ * a₁) • B u_prev)
    obtain ⟨hzc, -, hAT_uc⟩ := (picardP_and_apply_A_mem_domain_A hA hmA_pos hmA hB hmB_pos hmB
      hdom_BA hb₀.le hAB hdom_eq hα₂ hβ hγ₂ ⟨(u_curr : H), hdom_BA u_curr.2⟩).2.2
    have hsplit_arg : (⟨picardStepInv A B α₂ β γ₂ rhs₁, hdom_BA hz₂⟩ : A.domain) =
        ⟨picardStepInv A B α₂ β γ₂ (τ • h₁_vec + (τ * a₁) • B u_prev), hdom_BA hza⟩ +
          (2 : ℝ) • ⟨picardStepInv A B α₂ β γ₂ (u_curr : H), hdom_BA hzc⟩ := by
      ext1; dsimp only [rhs₁]
      rw [_root_.map_add, ContinuousLinearMap.map_smul]; rfl
    rw [hsplit_arg, A.map_add, A.map_smul, hAa]
    have h1 : ‖abInvHalf A B (picardP A B α₂ β γ₂ (τ • h₁_vec + (τ * a₁) • B u_prev))‖ ≤
        b₀ * (Real.sqrt t_bar * ν₀ * H_bd + RB) := by
      refine (abInvHalf A B).le_opNorm _ |>.trans (mul_le_mul hL_norm ?_ (norm_nonneg _) hb₀.le)
      rw [_root_.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
      have ha : ‖τ • picardP A B α₂ β γ₂ h₁_vec‖ ≤ Real.sqrt t_bar * ν₀ * H_bd := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
        have hP := (picardP A B α₂ β γ₂).le_opNorm h₁_vec |>.trans
          (mul_le_mul hP₂_norm hh₁_norm (norm_nonneg _) (by positivity))
        refine (mul_le_mul_of_nonneg_left hP hτ.le).trans ?_
        have hst : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
        have heq : τ * (ν₀ / Real.sqrt τ * H_bd) = Real.sqrt τ * ν₀ * H_bd := by
          field_simp [hst]; rw [Real.sq_sqrt hτ.le]
        rw [heq]; gcongr
      have hb : ‖(τ * a₁) • picardP A B α₂ β γ₂ (B u_prev)‖ ≤ RB := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hτ ha₁)]
        have hPB := (picardP_apply_B_and_norm_le hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le hAB
          hα₂ hβ hγ₂ u_prev).2.1
        refine (mul_le_mul_of_nonneg_left (hPB.trans (mul_le_mul_of_nonneg_left hup_RB
          (by positivity))) (mul_pos hτ ha₁).le).trans ?_
        rw [← mul_assoc, mul_one_div]
        exact mul_le_of_le_one_left hRB ((div_le_one hβ).mpr hβ_ge)
      exact (norm_add_le _ _).trans (add_le_add ha hb)
    have h2 : ‖(2 : ℝ) • A ⟨picardStepInv A B α₂ β γ₂ (u_curr : H), hdom_BA hzc⟩‖ ≤
        (1 + b₀ * ‖baInvHalf A B‖) * (b₀ * RB) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      have hAuc := (norm_apply_le_posRpow_half_of_isSelfAdjoint hA hB hmB_pos hmB hdom_BA hb₀.le hAB
        ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩).trans
        (mul_le_mul_of_nonneg_left huc_RB hb₀.le)
      have h1α : 2 * (1 / α₂) ≤ 1 := by rw [mul_one_div]; exact (div_le_one hα₂).mpr hα₂_ge
      have h := mul_le_mul_of_nonneg_left (hAT_uc.trans (mul_le_mul_of_nonneg_left hAuc
        (by positivity))) two_pos.le
      refine h.trans ?_
      rw [show 2 * (1 / α₂ * (1 + b₀ * ‖baInvHalf A B‖) * (b₀ * RB)) =
        (2 * (1 / α₂)) * ((1 + b₀ * ‖baInvHalf A B‖) * (b₀ * RB)) by ring]
      exact mul_le_of_le_one_left (by positivity) h1α
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hpart1 : ‖picardP A B α₁ β γ₁ rhs₁ - picardP A B α₂ β γ₂ rhs₁‖ ≤
      Real.sqrt τ * (ν₀ * (K_α * C_T + K_γ * C_A)) *
        ‖B.posRpow (1 / 2) v₁ - B.posRpow (1 / 2) v₂‖ := by
    rw [hP_diff]
    have hst : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
    have ht1 : ‖-(α₁ - α₂) • picardP A B α₁ β γ₁ (picardStepInv A B α₂ β γ₂ rhs₁)‖ ≤
        Real.sqrt τ * (ν₀ * (K_α * C_T)) * ‖B.posRpow (1 / 2) v₁ - B.posRpow (1 / 2) v₂‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      have hPT := (picardP A B α₁ β γ₁).le_opNorm (picardStepInv A B α₂ β γ₂ rhs₁) |>.trans
        (mul_le_mul hP₁_norm hT₂_rhs₁ (norm_nonneg _) (by positivity))
      refine (mul_le_mul hα_lip hPT (norm_nonneg _) (by positivity)).trans_eq ?_
      field_simp [hst]; rw [Real.sq_sqrt hτ.le]; ring
    have ht2 : ‖(γ₁ - γ₂) • picardP A B α₁ β γ₁ (A ⟨picardStepInv A B α₂ β γ₂ rhs₁,
          hdom_BA hz₂⟩)‖ ≤
        Real.sqrt τ * (ν₀ * (K_γ * C_A)) * ‖B.posRpow (1 / 2) v₁ - B.posRpow (1 / 2) v₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hPA := (picardP A B α₁ β γ₁).le_opNorm
          (A ⟨picardStepInv A B α₂ β γ₂ rhs₁, hdom_BA hz₂⟩) |>.trans
        (mul_le_mul hP₁_norm hAT₂_rhs₁ (norm_nonneg _) (by positivity))
      refine (mul_le_mul hγ_lip hPA (norm_nonneg _) (by positivity)).trans_eq ?_
      field_simp [hst]; rw [Real.sq_sqrt hτ.le]; ring
    exact (norm_sub_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hpart2 : ‖picardP A B α₂ β γ₂ (τ • (h₁_vec - h₂_vec))‖ ≤
      Real.sqrt τ * (ν₀ * ((1 / 2) * M₂ * b₀ + ‖N‖ * cB)) *
        ‖B.posRpow (1 / 2) v₁ - B.posRpow (1 / 2) v₂‖ := by
    rw [ContinuousLinearMap.map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
    have hh_diff : ‖h₁_vec - h₂_vec‖ ≤ ((1 / 2) * M₂ * b₀ + ‖N‖ * cB) *
        ‖B.posRpow (1 / 2) v₁ - B.posRpow (1 / 2) v₂‖ := by
      have hsub : h₁_vec - h₂_vec = ((1 / 2 : ℝ) * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2)) •
          abInvHalf A B (B.posRpow (1 / 2) v₁ - B.posRpow (1 / 2) v₂) -
          N ((v₁ : H) - (v₂ : H)) := by
        dsimp only [h₁_vec, h₂_vec]; rw [_root_.map_sub, _root_.map_sub]; module
      rw [hsub]
      have hL_term : ‖((1 / 2 : ℝ) * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2)) •
            abInvHalf A B (B.posRpow (1 / 2) v₁ - B.posRpow (1 / 2) v₂)‖ ≤
          (1 / 2) * M₂ * b₀ * ‖B.posRpow (1 / 2) v₁ - B.posRpow (1 / 2) v₂‖ := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (by norm_num) (hψ₂_nn _ (sq_nonneg _)))]
        have hL := (abInvHalf A B).le_opNorm (B.posRpow (1 / 2) v₁ - B.posRpow (1 / 2) v₂) |>.trans
          (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _))
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hψ₂_le (by norm_num)) hL (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
      have hN_term : ‖N ((v₁ : H) - (v₂ : H))‖ ≤
          ‖N‖ * cB * ‖B.posRpow (1 / 2) v₁ - B.posRpow (1 / 2) v₂‖ :=
        ((N.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdiff_H (norm_nonneg N))).trans_eq
          (by ring)
      exact (norm_sub_le _ _).trans ((add_le_add hL_term hN_term).trans_eq (by ring))
    have hP := (picardP A B α₂ β γ₂).le_opNorm (h₁_vec - h₂_vec) |>.trans
      (mul_le_mul hP₂_norm hh_diff (norm_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left hP hτ.le).trans_eq (by
      have hst : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
      field_simp [hst]; rw [Real.sq_sqrt hτ.le])
  refine (norm_add_le _ _).trans ((add_le_add hpart1 hpart2).trans ?_)
  dsimp only [K₀]
  have h0 : 0 ≤ Real.sqrt τ * ‖B.posRpow (1 / 2) v₁ - B.posRpow (1 / 2) v₂‖ := by positivity
  linarith

end ContractionHelpers

section ConvergenceAndFixedPoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Uniform Lipschitz contraction of the Picard step operator on bounded $B^{1/2}$-balls and
geometric error decay for any discrete step solution $u_{\mathrm{next}} \in D(B)$ with midpoint
$v = \frac{1}{2}(u_{\mathrm{next}} + u_{\mathrm{prev}})$:
$\|Z^{(m+1)}\| \le \sqrt{\tau} K_0 \|Z^{(m)}\|$ and $\|Z^{(m)}\| \le q^m \|Z^{(0)}\|$ whenever
$\sqrt{\tau} K_0 \le q < 1$. -/
theorem picard_iter_step_two_contraction {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {K_M : ℝ≥0} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖)
    (hdom_eq : A.domain = (B.posRpow (1 / 2)).domain) (hM : LipschitzWith K_M M)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht_bar : 0 < t_bar)
    (hψ₁ : ContDiffOn ℝ 1 ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂ : ContDiffOn ℝ 1 ψ₂ (Ici 0)) (hψ₂_nn : ∀ s ≥ 0, 0 ≤ ψ₂ s)
    (hψ₃ : ContDiffOn ℝ 1 ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s)
    (R_B R_f M₇ : ℝ) :
    ∃ K₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ t_bar →
      ∀ (u_prev u_curr : B.domain) (f_k : H),
        ‖B.posRpow (1 / 2) ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩‖ ≤
          R_B →
        ‖B.posRpow (1 / 2) ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩‖ ≤
          R_B →
        ‖f_k‖ ≤ R_f →
        ∀ (v_sol : B.domain),
          let hdom_A_Ah := A.domain_le_posRpow_half hA hmA_pos hmA
          let up_Ah : (A.posRpow (1 / 2)).domain := ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩
          let vs_Ah : (A.posRpow (1 / 2)).domain := ⟨(v_sol : H), hdom_A_Ah (hdom_BA v_sol.2)⟩
          let α_s := picardAlpha ψ₃ τ (u_prev : H) (v_sol : H)
          let β := τ * (a₁ + τ * a₂)
          let γ_s := picardGamma A ψ₁ ψ₂ τ up_Ah vs_Ah
          picardStepOp A B hdom_BA α_s β γ_s
              ⟨(v_sol : H), mem_picardStepOp_domain hdom_BA α_s β γ_s v_sol.2⟩ =
            ((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2)) •
              A ⟨(v_sol : H), hdom_BA v_sol.2⟩ - τ • N (v_sol : H) +
              picardRhsVec B C N M a₁ τ u_prev ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩ f_k →
          ‖B.posRpow (1 / 2) ⟨(v_sol : H), B.domain_le_posRpow_half hB hmB_pos hmB v_sol.2⟩‖ ≤
            M₇ →
          let v_seq := picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah
            u_prev u_curr f_k
          ∃ hvB : ∀ m, v_seq m ∈ B.domain,
            (∀ m, ‖B.posRpow (1 / 2) ⟨v_seq m,
              B.domain_le_posRpow_half hB hmB_pos hmB (hvB m)⟩‖ ≤ M₇) →
            let Z : ℕ → H := fun m ↦ B.posRpow (1 / 2) ⟨(v_sol : H) - v_seq m,
              (B.posRpow (1 / 2)).domain.sub_mem
                (B.domain_le_posRpow_half hB hmB_pos hmB v_sol.2)
                (B.domain_le_posRpow_half hB hmB_pos hmB (hvB m))⟩
            (∀ m, ‖Z (m + 1)‖ ≤ Real.sqrt τ * K₀ * ‖Z m‖) ∧
              ∀ {q : ℝ}, Real.sqrt τ * K₀ ≤ q → ∀ m, ‖Z m‖ ≤ q ^ m * ‖Z 0‖ := by
  obtain ⟨K₀, hK₀, hlip⟩ := picardStepTwoLip (N := N) hA hmA_pos hmA hB hmB_pos hmB
    hdom_BA hb₀ hAB hdom_AC ha₀ hCA hdom_eq hM ha₁ ha₂ ht_bar hψ₁ hψ₁_nn hψ₂ hψ₂_nn hψ₃ hψ₃_nn
    R_B R_f M₇
  refine ⟨K₀, hK₀, fun {τ} hτ hτ_le u_prev u_curr f_k hup huc hf v_sol hsol hv_sol_bd ↦ ?_⟩
  have hβ : 0 < τ * (a₁ + τ * a₂) := mul_pos hτ (by positivity)
  have hdom_A_Ah := A.domain_le_posRpow_half hA hmA_pos hmA
  have hvB := (existsUnique_isPicardIterSeq N M hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le hAB
    hdom_AC hdom_A_Ah hψ₁.continuousOn hψ₁_nn hψ₂_nn hψ₃.continuousOn hψ₃_nn hτ hβ u_prev u_curr
    f_k).1
  refine ⟨hvB, fun hseq_bd ↦ ?_⟩
  have hfix : picardIterStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah u_prev u_curr f_k
      (v_sol : H) = (v_sol : H) := by
    rw [picardIterStep_def]; simp only [hdom_BA v_sol.2, ↓reduceDIte, ← hsol]
    have hα := lt_of_lt_of_le two_pos (two_le_picardAlpha hψ₃.continuousOn hψ₃_nn τ (u_prev : H)
      (v_sol : H))
    have hγ := picardGamma_nonneg hψ₁.continuousOn hψ₁_nn hψ₂_nn hτ.le
      ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩ ⟨(v_sol : H), hdom_A_Ah (hdom_BA v_sol.2)⟩
    exact ((isSelfAdjoint_and_picardStepInv_spec hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le hAB hα
      hβ hγ).2.2.2.2.2 v_sol).1
  have hstep : ∀ m,
      ‖B.posRpow (1 / 2) ⟨(v_sol : H) - picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC
          hdom_A_Ah u_prev u_curr f_k (m + 1),
        (B.posRpow (1 / 2)).domain.sub_mem (B.domain_le_posRpow_half hB hmB_pos hmB v_sol.2)
          (B.domain_le_posRpow_half hB hmB_pos hmB (hvB (m + 1)))⟩‖ ≤
      Real.sqrt τ * K₀ * ‖B.posRpow (1 / 2) ⟨(v_sol : H) - picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ
          hdom_BA hdom_AC hdom_A_Ah u_prev u_curr f_k m,
        (B.posRpow (1 / 2)).domain.sub_mem (B.domain_le_posRpow_half hB hmB_pos hmB v_sol.2)
          (B.domain_le_posRpow_half hB hmB_pos hmB (hvB m))⟩‖ := fun m ↦ by
    let vs_h : (B.posRpow (1 / 2)).domain :=
      ⟨(v_sol : H), B.domain_le_posRpow_half hB hmB_pos hmB v_sol.2⟩
    let vm_h : (B.posRpow (1 / 2)).domain := ⟨picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA
      hdom_AC hdom_A_Ah u_prev u_curr f_k m, B.domain_le_posRpow_half hB hmB_pos hmB (hvB m)⟩
    obtain ⟨h₁, h₂, hle⟩ :=
      hlip hτ hτ_le u_prev u_curr f_k hup huc hf vs_h vm_h hv_sol_bd (hseq_bd m)
    have hsucc : picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah u_prev
        u_curr f_k (m + 1) = picardIterStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC
        hdom_A_Ah u_prev u_curr f_k (vm_h : H) := by
      rw [picardIterSeq_def, Function.iterate_succ_apply', ← picardIterSeq_def]
    have hsub_lhs : B.posRpow (1 / 2) ⟨(v_sol : H) - picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ
          hdom_BA hdom_AC hdom_A_Ah u_prev u_curr f_k (m + 1),
          (B.posRpow (1 / 2)).domain.sub_mem (B.domain_le_posRpow_half hB hmB_pos hmB v_sol.2)
            (B.domain_le_posRpow_half hB hmB_pos hmB (hvB (m + 1)))⟩ =
        B.posRpow (1 / 2) ⟨_, B.domain_le_posRpow_half hB hmB_pos hmB h₁⟩ -
          B.posRpow (1 / 2) ⟨_, B.domain_le_posRpow_half hB hmB_pos hmB h₂⟩ := by
      rw [← (B.posRpow (1 / 2)).map_sub]
      refine pmap_congr_arg ?_ _ _
      have hvs : (vs_h : H) = (v_sol : H) := rfl
      have hlhs : (v_sol : H) - picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC
          hdom_A_Ah u_prev u_curr f_k (m + 1) =
          picardIterStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah u_prev u_curr f_k
            (vs_h : H) -
          picardIterStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah u_prev u_curr f_k
            (vm_h : H) := by rw [hvs, hfix, hsucc]
      exact hlhs
    have hsub_rhs : B.posRpow (1 / 2) ⟨(v_sol : H) - picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ
          hdom_BA hdom_AC hdom_A_Ah u_prev u_curr f_k m,
          (B.posRpow (1 / 2)).domain.sub_mem (B.domain_le_posRpow_half hB hmB_pos hmB v_sol.2)
            (B.domain_le_posRpow_half hB hmB_pos hmB (hvB m))⟩ =
        B.posRpow (1 / 2) vs_h - B.posRpow (1 / 2) vm_h := by
      rw [← (B.posRpow (1 / 2)).map_sub]; exact pmap_congr_arg rfl _ _
    rw [hsub_lhs, hsub_rhs]; exact hle
  exact ⟨hstep, fun {q} hq ↦ geom_contraction_iterate_bound (le_trans (by positivity) hq) fun m ↦
    (hstep m).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))⟩

/-- **Geometric convergence of the Picard-type step iteration:** under the standing coercive
self-adjoint operator hierarchy $D(B) \subseteq D(A) \subseteq D(C)$, the domain equality
$D(A) = D(B^{1/2})$, $C^1$ nonnegative coefficients $\psi_1, \psi_2, \psi_3$ with monotone
$\psi_2$, Lipschitz $M$, and uniform bounds on initial data and forcing, there exist positive
constants $M_3$ and $K_0$ (independent of $n$, $k$, $m$, $u$, and $f$) such that whenever
$n > 1$, $\tau = \bar{t}/n$, $1 - \tau \|N\| > 0$, $\sqrt{\tau} M_3 \le 1/2$, and
$\sqrt{\tau} K_0 \le q < 1$, every discrete solution $u$ satisfies at every step $1 \le k \le n - 1$
the geometric decay $\|Z_{k+1}^{(m+1)}\| \le \sqrt{\tau} K_0 \|Z_{k+1}^{(m)}\|$,
$\|Z_{k+1}^{(m)}\| \le q^m \|Z_{k+1}^{(0)}\|$, and
$\|u_{k+1} - (2 v_{k+1}^{(m)} - u_{k-1})\| \le (2 / \sqrt{m_B}) q^m \|Z_{k+1}^{(0)}\|$. -/
theorem picard_iter_geometric_convergence {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {K_M : ℝ≥0} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖)
    (hdom_eq : A.domain = (B.posRpow (1 / 2)).domain) (hM : LipschitzWith K_M M)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht_bar : 0 < t_bar)
    (hψ₁ : ContDiffOn ℝ 1 ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂ : ContDiffOn ℝ 1 ψ₂ (Ici 0)) (hψ₂_nn : ∀ s ≥ 0, 0 ≤ ψ₂ s)
    (hψ₂_mono : MonotoneOn ψ₂ (Ici 0))
    (hψ₃ : ContDiffOn ℝ 1 ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s)
    (R_d0 R_B0 R_B1 R_f : ℝ) :
    ∃ M₃ > 0, ∃ K₀ > 0,
      ∀ (n : ℕ) (hn : 1 < n),
        let τ : ℝ := t_bar / (n : ℝ)
        0 < 1 - τ * ‖N‖ → Real.sqrt τ * M₃ ≤ 1 / 2 →
        ∀ {q : ℝ}, Real.sqrt τ * K₀ ≤ q → q < 1 →
        ∀ (u f : ℕ → H) (hu : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u f),
          ‖forwardDiff τ u 0‖ ≤ R_d0 →
          ‖B.posRpow (1 / 2) ⟨u 0, hu.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le n)⟩‖ ≤ R_B0 →
          ‖B.posRpow (1 / 2) ⟨u 1, hu.mem_posRpow_half_B hB hmB_pos hmB hn.le⟩‖ ≤ R_B1 →
          (∀ k, 1 ≤ k → k ≤ n - 1 → ‖f k‖ ≤ R_f) →
          ∀ (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1),
            let u_prev : B.domain := ⟨u (k - 1), hu.mem_domain_B (by omega)⟩
            let u_curr : B.domain := ⟨u k, hu.mem_domain_B (by omega)⟩
            let v_seq := picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC
              (A.domain_le_posRpow_half hA hmA_pos hmA) u_prev u_curr (f k)
            ∃ hvB : ∀ m, v_seq m ∈ B.domain,
              let Z : ℕ → H := fun m ↦ B.posRpow (1 / 2) ⟨symAvg u k - v_seq m,
                (B.posRpow (1 / 2)).domain.sub_mem
                  (B.domain_le_posRpow_half hB hmB_pos hmB
                    (symAvg_mem (hu.mem_domain_B (by omega)) (hu.mem_domain_B (by omega))))
                  (B.domain_le_posRpow_half hB hmB_pos hmB (hvB m))⟩
              (∀ m, ‖Z (m + 1)‖ ≤ Real.sqrt τ * K₀ * ‖Z m‖) ∧
                (∀ m, ‖Z m‖ ≤ q ^ m * ‖Z 0‖) ∧
                ∀ m, ‖u (k + 1) - ((2 : ℝ) • v_seq m - u (k - 1))‖ ≤
                  (2 / Real.sqrt mB) * q ^ m * ‖Z 0‖ := by
  obtain ⟨_, _, c₂, hc₂_pos, h_unif⟩ := ball_discrete_uniform_bound hA hmA_pos hmA hB hmB_pos hmB
    hdom_BA hb₀ hAB hdom_AC ha₀ hCA hM ha₁ ha₂ ht_bar hψ₁.continuousOn hψ₁_nn hψ₂_mono
    hψ₃.continuousOn hψ₃_nn R_d0 R_B0 R_B1 R_f
  obtain ⟨M₃, hM₃, M₆, hM₆, hstep1⟩ := picard_iter_step_one_bound (N := N) hA hmA_pos hmA hB
    hmB_pos hmB hdom_BA hb₀ hAB hdom_AC ha₀ hCA hdom_eq hM ha₁ ha₂ ht_bar hψ₁.continuousOn hψ₁_nn
    hψ₂.continuousOn hψ₂_nn hψ₃.continuousOn hψ₃_nn c₂ R_f
  let M₇ : ℝ := c₂ + 2 * M₆
  obtain ⟨K₀, hK₀, hstep2⟩ := picard_iter_step_two_contraction (N := N) hA hmA_pos hmA hB hmB_pos
    hmB hdom_BA hb₀ hAB hdom_AC ha₀ hCA hdom_eq hM ha₁ ha₂ ht_bar hψ₁ hψ₁_nn hψ₂ hψ₂_nn hψ₃
    hψ₃_nn c₂ R_f M₇
  refine ⟨M₃, hM₃, K₀, hK₀, fun n hn hτN hτM₃ {q} hτK₀ hq1 u f hu hd0 hB0 hB1 hf k hk₁ hk₂ ↦ ?_⟩
  let τ : ℝ := t_bar / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans hn)
  have hτ : 0 < τ := div_pos ht_bar hn_pos
  have hτ_le : τ ≤ t_bar := div_le_self ht_bar.le (by exact_mod_cast (by omega : 1 ≤ n))
  have hc₂_bd := (h_unif n hn hτN u f hu hd0 hB0 hB1 hf).2
  let u_prev : B.domain := ⟨u (k - 1), hu.mem_domain_B (by omega)⟩
  let u_curr : B.domain := ⟨u k, hu.mem_domain_B (by omega)⟩
  have hup_bd :
      ‖B.posRpow (1 / 2) ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩‖ ≤ c₂ :=
    hc₂_bd (k - 1) (by omega)
  have huc_bd :
      ‖B.posRpow (1 / 2) ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩‖ ≤ c₂ :=
    hc₂_bd k (by omega)
  obtain ⟨hvB1, -, hgeom1⟩ := hstep1 hτ hτ_le u_prev u_curr (f k) hup_bd huc_bd (hf k hk₁ hk₂)
  have hsym_mem : symAvg u k ∈ B.domain :=
    symAvg_mem (hu.mem_domain_B (by omega)) (hu.mem_domain_B (by omega))
  let v_sol : B.domain := ⟨symAvg u k, hsym_mem⟩
  have hsol_eq := (discrete_step_iff_midpoint_eq N M ψ₁ ψ₂ ψ₃ a₁ a₂ hτ.ne' hdom_BA hdom_AC
    (A.domain_le_posRpow_half hA hmA_pos hmA) u k (f k) (hu.mem_domain_B (by omega))
    (hu.mem_domain_B (by omega)) (hu.mem_domain_B (by omega))).mp
    (hu.step_eq (fun j hj ↦ hu.mem_domain_B hj) (fun j hj ↦ hu.mem_domain_A hj)
      (fun j hj ↦ hu.mem_posRpow_half_A hj) (fun j hj ↦ hu.mem_domain_C hj) hk₁ hk₂)
  have hvs_bd :
      ‖B.posRpow (1 / 2) ⟨(v_sol : H), B.domain_le_posRpow_half hB hmB_pos hmB v_sol.2⟩‖ ≤ M₇ := by
    have hsplit : (⟨(v_sol : H), B.domain_le_posRpow_half hB hmB_pos hmB v_sol.2⟩ :
        (B.posRpow (1 / 2)).domain) = (2 : ℝ)⁻¹ • (⟨u (k + 1),
          hu.mem_posRpow_half_B hB hmB_pos hmB (by omega)⟩ + ⟨u (k - 1),
          hu.mem_posRpow_half_B hB hmB_pos hmB (by omega)⟩) := Subtype.ext (by
      rw [Submodule.coe_smul, Submodule.coe_add]; exact symAvg_def u k)
    rw [hsplit, (B.posRpow (1 / 2)).map_smul, (B.posRpow (1 / 2)).map_add, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
    have htri := norm_add_le
      (B.posRpow (1 / 2) ⟨u (k + 1), hu.mem_posRpow_half_B hB hmB_pos hmB (by omega)⟩)
      (B.posRpow (1 / 2) ⟨u (k - 1), hu.mem_posRpow_half_B hB hmB_pos hmB (by omega)⟩)
    have h1 := hc₂_bd (k + 1) (by omega); have h2 := hc₂_bd (k - 1) (by omega)
    dsimp only [M₇]; linarith
  have hseq_bd : ∀ m, ‖B.posRpow (1 / 2) ⟨picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC
      (A.domain_le_posRpow_half hA hmA_pos hmA) u_prev u_curr (f k) m,
      B.domain_le_posRpow_half hB hmB_pos hmB (hvB1 m)⟩‖ ≤ M₇ := fun m ↦ by
    have hbm := hgeom1 hτM₃ (by norm_num : (1 / 2 : ℝ) < 1) m
    have hw0_le : ‖B.posRpow (1 / 2) ⟨picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC
        (A.domain_le_posRpow_half hA hmA_pos hmA) u_prev u_curr (f k) 0,
        B.domain_le_posRpow_half hB hmB_pos hmB (hvB1 0)⟩‖ ≤ c₂ := by
      have h0 : (⟨picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC
            (A.domain_le_posRpow_half hA hmA_pos hmA) u_prev u_curr (f k) 0,
            B.domain_le_posRpow_half hB hmB_pos hmB (hvB1 0)⟩ : (B.posRpow (1 / 2)).domain) =
          (2 : ℝ)⁻¹ • (⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩ +
            ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩) := Subtype.ext (by
        dsimp only
        rw [picardIterSeq_def, Function.iterate_zero_apply, Submodule.coe_smul, Submodule.coe_add])
      rw [h0, (B.posRpow (1 / 2)).map_smul, (B.posRpow (1 / 2)).map_add, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
      linarith [norm_add_le
        (B.posRpow (1 / 2) ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩)
        (B.posRpow (1 / 2) ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩)]
    have hpow : ((1 / 2 : ℝ) ^ m) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have h1 := mul_le_mul hpow hw0_le (norm_nonneg _) zero_le_one
    have hdiv : M₆ / (1 - (1 / 2 : ℝ)) = 2 * M₆ := by ring
    rw [hdiv] at hbm; dsimp only [M₇]; linarith
  obtain ⟨hvB2, hcont⟩ := hstep2 hτ hτ_le u_prev u_curr (f k) hup_bd huc_bd (hf k hk₁ hk₂) v_sol
    hsol_eq hvs_bd
  obtain ⟨hstep_c, hgeom_c⟩ := hcont (fun m ↦
    le_of_eq_of_le (congrArg norm (pmap_congr_arg rfl _ _)) (hseq_bd m))
  refine ⟨hvB2, hstep_c, hgeom_c hτK₀, fun m ↦ ?_⟩
  have h2_id : u (k + 1) - ((2 : ℝ) • picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC
      (A.domain_le_posRpow_half hA hmA_pos hmA) u_prev u_curr (f k) m - u (k - 1)) =
      (2 : ℝ) • (symAvg u k - picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC
        (A.domain_le_posRpow_half hA hmA_pos hmA) u_prev u_curr (f k) m) := by
    rw [symAvg_def]; module
  rw [h2_id, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
  have hBinv := norm_le_inv_sqrt_mul_posRpow_half hB hmB_pos hmB
    ⟨symAvg u k - picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC
        (A.domain_le_posRpow_half hA hmA_pos hmA) u_prev u_curr (f k) m,
      (B.posRpow (1 / 2)).domain.sub_mem
        (B.domain_le_posRpow_half hB hmB_pos hmB hsym_mem)
        (B.domain_le_posRpow_half hB hmB_pos hmB (hvB2 m))⟩
  have hZm := hgeom_c hτK₀ m
  have hmul := mul_le_mul_of_nonneg_left
    (hBinv.trans (mul_le_mul_of_nonneg_left hZm (by positivity))) two_pos.le
  exact hmul.trans_eq (by ring)

end ConvergenceAndFixedPoint

end Papers.arxiv_2201_12345

end
