module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vance Faber, Jörg Liesen, Petr Tichý, "On
   the Forsythe conjecture", arXiv:2209.14579, https://arxiv.org/abs/2209.14579, DOI:
   https://doi.org/10.1007/s10543-023-00991-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14579.OrthogonalACI.BlockDiag

/-!
# Convergence of Orthogonal $\mathrm{ACI}(1)$ When $0 \notin F(A)$

Formalization of Lemmas 4.4–4.7 and Theorem 4.8 from Section 4.3 (,
lines 678–906 of `arXiv:2209.14579v1`) for block-diagonal real orthogonal matrices
$A = \mathrm{diag}([-1], G_1, \dots, G_m, [1])$ with eigenvalues having strictly positive (or
strictly negative) real parts:

- Limit-vector structure: every $v_* \in \Sigma_*^A$ has Krylov grade
  $d(A, v_*) = 2$, is supported on a single $2 \times 2$ block $j$, and $\alpha = \beta = c_j$.
- Rayleigh-quotient convergence: when $v_0^{(1)} \ne 0$,
  $\alpha_k, \beta_k \to c_1$ and every $v_* \in \Sigma_*^A$ is supported on block $1$.
- Linear decay of trailing blocks: there exist $k_0$ and $\varrho \in (0, 1)$
  such that $\|v_{k+1}^{(j)}\| \le \varrho \|v_k^{(j)}\|$ for $j \ge 2$ and $k \ge k_0$.
- Geometric Cauchy bound on the leading block:
  $\|v_{k+1}^{(1)} - v_k^{(1)}\| \le \varrho^{k - k_0}$ for $k \ge k_0$.
- Full convergence of $\{v_k\}$ to a single limit vector in both the
  positive-real-part and negative-real-part cases.

All proofs run under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_14579.orth_limit_krylovGrade_eq_two`: Lemma 4.4.
- `Papers.arxiv_2209_14579.orth_limit_first_block`: Lemma 4.5.
- `Papers.arxiv_2209_14579.orth_other_blocks_linear_decay`: Lemma 4.6.
- `Papers.arxiv_2209_14579.orth_first_block_diff_le_pow_sub`,
  `Papers.arxiv_2209_14579.orth_first_block_diff_le_pow`: Lemma 4.7.
- `Papers.arxiv_2209_14579.aciV_one_tendsto_of_orthBlockDiag_pos`,
  `Papers.arxiv_2209_14579.aciV_one_tendsto_of_orthBlockDiag_neg`: Theorem 4.8.

## Source correspondence

- `FabLieTic22_arXiv.tex` (`arXiv:2209.14579v1`), Section 4.3
  (, lines 678–906):
  - Lemma : `orth_limit_krylovGrade_eq_two`.
  - Lemma : `orth_limit_first_block`.
  - Lemma : `orth_other_blocks_linear_decay`.
  - Lemma : `orth_first_block_diff_le_pow_sub`,
    `orth_first_block_diff_le_pow`.
  - Theorem : `aciV_one_tendsto_of_orthBlockDiag_pos`,
    `aciV_one_tendsto_of_orthBlockDiag_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_14579

open Polynomial Matrix Filter
open scoped InnerProductSpace Topology

section PositiveOrthogonalLimit

private lemma pos_inner_orthBlockDiag_of_norm_one {m : ℕ} (c s : Fin m → ℝ)
    {hasNegOne hasOne : Bool} (hneg : hasNegOne = false) (hc_pos : ∀ j, 0 < c j)
    {x : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hx : ‖x‖ = 1) :
    0 < ⟪x, (orthBlockDiag c s hasNegOne hasOne).toEuclideanLin x⟫_ℝ := by
  subst hneg; rw [inner_orthBlockDiag_self]; simp only [Bool.false_eq_true, ↓reduceDIte, zero_add]
  have hsum := norm_sq_eq_sum_orthBlock x
  rw [hx, one_pow] at hsum; simp only [Bool.false_eq_true, ↓reduceDIte, zero_add] at hsum
  have h1 : ∀ j ∈ Finset.univ, 0 ≤ c j * ‖orthBlockVec x j‖ ^ 2 := fun j _ ↦
    mul_nonneg (hc_pos j).le (sq_nonneg _)
  have h2 : 0 ≤ (if h : hasOne = true then orthBlockOne x h ^ 2 else 0) := by
    split_ifs <;> positivity
  by_cases hb : ∃ j : Fin m, 0 < ‖orthBlockVec x j‖ ^ 2
  · rcases hb with ⟨j₀, hj₀⟩
    have hle := Finset.single_le_sum h1 (Finset.mem_univ j₀)
    have hp := mul_pos (hc_pos j₀) hj₀; linarith only [hp, hle, h2]
  · push Not at hb
    have hz1 : ∑ j : Fin m, ‖orthBlockVec x j‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (hb j) (sq_nonneg _)
    have hz2 : ∑ j : Fin m, c j * ‖orthBlockVec x j‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [le_antisymm (hb j) (sq_nonneg _), mul_zero]
    linarith only [hsum, hz1, hz2]

/-- Limit-vector structure for block-diagonal orthogonal matrices with positive real parts
(Lemma 4.4, ): every $v_* \in \Sigma_*^A$ has Krylov grade
$d(A, v_*) = 2$, is supported on a single $2 \times 2$ block $j$, and $\alpha = \beta = c_j$. -/
theorem orth_limit_krylovGrade_eq_two {m : ℕ} (c s : Fin m → ℝ)
    {hasNegOne hasOne : Bool} (hneg : hasNegOne = false)
    (hc_unit : ∀ j, c j ^ 2 + s j ^ 2 = 1) (hs_ne : ∀ j, s j ≠ 0)
    (hc_mono : StrictMono c) (hc_pos : ∀ j, 0 < c j)
    {v₀ v_star : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v₀)
    (hv_star : v_star ∈ aciLimitSet (orthBlockDiag c s hasNegOne hasOne) 1 v₀) :
    Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v_star = 2 ∧
    ∃ j : Fin m,
      (∀ k : Fin m, k ≠ j → orthBlockVec v_star k = 0) ∧
      (∀ h1 : hasOne = true, orthBlockOne v_star h1 = 0) ∧
      Filter.Tendsto (orthAlpha (orthBlockDiag c s hasNegOne hasOne) v₀) Filter.atTop (𝓝 (c j)) ∧
      Filter.Tendsto (orthBeta (orthBlockDiag c s hasNegOne hasOne) v₀) Filter.atTop (𝓝 (c j)) := by
  let _ := hs_ne; let A := orthBlockDiag c s hasNegOne hasOne
  have hA := orthBlockDiag_mem_orthogonalGroup c s hasNegOne hasOne hc_unit
  have hsd := one_lt_natDegree_minpoly_of_two_le_krylovGrade A hv₀_grade
  have hv_dom := aciLimitSet_subset_aciDomain A le_rfl hsd hv₀_norm hv₀_grade hv_star
  rw [mem_aciDomain_iff] at hv_dom
  rcases exists_tendsto_orthAlpha_orthBeta hA hv₀_norm hv₀_grade with
    ⟨α, hα_Ioo, β, _, habs_eq, hα_lim, hβ_lim⟩
  rcases orth_limit_pair_rayleigh hA hv₀_norm hv₀_grade hv_star hα_Ioo hα_lim hβ_lim with
    ⟨hα_star, w_star, hw_norm, _, hβ_star⟩
  have hα_pos : 0 < α := hα_star ▸ pos_inner_orthBlockDiag_of_norm_one c s hneg hc_pos hv_dom.1
  have hβ_pos : 0 < β := hβ_star ▸ pos_inner_orthBlockDiag_of_norm_one c s hneg hc_pos hw_norm
  rcases orth_limit_fixed_eq hA hv₀_norm hv₀_grade hv_star hα_Ioo habs_eq
    hα_lim hβ_lim hα_pos hβ_pos with ⟨hαβ, hv_step⟩
  have hv_ne : v_star ≠ 0 := by intro h0; simp [h0] at hv_dom
  have heig_half : ∀ k : Fin m, c k * ‖orthBlockVec v_star k‖ ^ 2 =
      α * ‖orthBlockVec v_star k‖ ^ 2 := fun k ↦ by
    have hk := congr_arg (fun u ↦ ⟪orthBlockVec v_star k, orthBlockVec u k⟫_ℝ) hv_step
    rw [orthBlockVec_step_toEuclideanLin, rotBlock2_step_inner_self (hc_unit k)] at hk
    have hleft : orthBlockVec ((1 - α ^ 2) • v_star) k = (1 - α ^ 2) • orthBlockVec v_star k :=
      WithLp.ofLp_injective 2 rfl
    rw [hleft, inner_smul_right, real_inner_self_eq_norm_sq] at hk
    nlinarith only [hk, hα_pos, sq_nonneg ‖orthBlockVec v_star k‖]
  have h1_zero : ∀ h1 : hasOne = true, orthBlockOne v_star h1 = 0 := fun h1 ↦ by
    have hk := congr_arg (fun u ↦ orthBlockOne u h1) hv_step
    rw [orthBlockOne_step_toEuclideanLin] at hk
    change (1 - α ^ 2) * orthBlockOne v_star h1 = (1 - α) * (1 - α) * orthBlockOne v_star h1 at hk
    have h1a : 0 < 1 - α := sub_pos.mpr hα_Ioo.2
    have hfac : (2 * α * (1 - α)) * orthBlockOne v_star h1 = 0 := by linarith only [hk]
    exact (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero hα_pos.ne') h1a.ne')
  have hex_j : ∃ j : Fin m, orthBlockVec v_star j ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv_ne ((orthBlock_eq_zero_iff v_star).mpr ⟨fun h0 ↦ by simp [hneg] at h0, hall, h1_zero⟩)
  rcases hex_j with ⟨j, hj_ne⟩
  have hcj_eq : c j = α :=
    mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hj_ne)) (heig_half j)
  have hother_zero : ∀ k : Fin m, k ≠ j → orthBlockVec v_star k = 0 := fun k hkj ↦ by
    by_contra hk_ne
    have hck_eq : c k = α :=
      mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk_ne)) (heig_half k)
    exact hkj (hc_mono.injective (hck_eq.trans hcj_eq.symm))
  have hquad : A.toEuclideanLin (A.toEuclideanLin v_star) -
      (2 * c j) • A.toEuclideanLin v_star + v_star = 0 := by
    refine (orthBlock_eq_zero_iff _).mpr ⟨fun h0 ↦ by simp [hneg] at h0, fun k ↦ ?_, fun h1 ↦ ?_⟩
    · have hvec : orthBlockVec
          (A.toEuclideanLin (A.toEuclideanLin v_star) -
            (2 * c j) • A.toEuclideanLin v_star + v_star) k =
          (rotBlock2 (c k) (s k)).toEuclideanLin
              ((rotBlock2 (c k) (s k)).toEuclideanLin (orthBlockVec v_star k)) -
            (2 * c j) • (rotBlock2 (c k) (s k)).toEuclideanLin (orthBlockVec v_star k) +
            orthBlockVec v_star k := by
        apply WithLp.ofLp_injective 2; ext r
        have h1 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp r)
          (orthBlockVec_toEuclideanLin c s (A.toEuclideanLin v_star) k)
        have h2 : ∀ r : Fin 2,
            ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin v_star).ofLp
              (Sum.inr (Sum.inl (k, r))) =
            ((rotBlock2 (c k) (s k)).toEuclideanLin
              (WithLp.toLp 2 fun r' ↦ v_star.ofLp (Sum.inr (Sum.inl (k, r'))))).ofLp r :=
          fun r' ↦ by
            simpa [orthBlockVec_def] using congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp r')
              (orthBlockVec_toEuclideanLin c s v_star k)
        simp only [orthBlockVec_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul] at h1 ⊢; dsimp only [A] at h1 ⊢; rw [h1]; simp only [h2]
      rw [hvec]
      by_cases hkj : k = j
      · subst hkj; apply WithLp.ofLp_injective 2; ext r
        have hm := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
          (M *ᵥ (orthBlockVec v_star k).ofLp) r) (rotBlock2_sq_sub_two_mul_add_one (hc_unit k))
        rw [sq, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          ← Matrix.mulVec_mulVec] at hm
        simpa [toEuclideanLin, toLpLin_apply, smul_eq_mul] using hm
      · rw [hother_zero k hkj, map_zero, map_zero, smul_zero, sub_zero, add_zero]
    · have h10 := h1_zero h1
      have h1a := orthBlockOne_toEuclideanLin c s (A.toEuclideanLin v_star) h1
      have h1b := orthBlockOne_toEuclideanLin c s v_star h1
      simp only [orthBlockOne_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul] at h10 h1a h1b ⊢; rw [h1a, h1b, h10]; ring
  exact ⟨le_antisymm (krylovGrade_le_two_of_quad_eq_zero A v_star (c j) hquad) hv_dom.2,
    j, hother_zero, h1_zero, hcj_eq ▸ hα_lim, (hαβ ▸ hcj_eq) ▸ hβ_lim⟩

private lemma orth_pos_rayleigh_ge_c0 {m : ℕ} (hm : 0 < m) (c s : Fin m → ℝ)
    {hasNegOne hasOne : Bool} (hneg : hasNegOne = false)
    (hc_unit : ∀ j, c j ^ 2 + s j ^ 2 = 1) (hc_pos : ∀ j, 0 < c j)
    {v₀ : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v₀)
    {L : ℝ} (hL : Filter.Tendsto (orthAlpha (orthBlockDiag c s hasNegOne hasOne) v₀)
      Filter.atTop (𝓝 L)) (k : ℕ) :
    L ≤ orthAlpha (orthBlockDiag c s hasNegOne hasOne) v₀ k ∧
      L ≤ orthBeta (orthBlockDiag c s hasNegOne hasOne) v₀ k := by
  let _ := hm; let A := orthBlockDiag c s hasNegOne hasOne
  have hA := orthBlockDiag_mem_orthogonalGroup c s hasNegOne hasOne hc_unit
  have hsd := one_lt_natDegree_minpoly_of_two_le_krylovGrade A hv₀_grade
  have hwd := aci_wellDefined A le_rfl hsd hv₀_norm hv₀_grade
  have hanti : Antitone (fun n ↦ |orthAlpha A v₀ n|) :=
    antitone_nat_of_succ_le fun n ↦
      (abs_orthAlpha_succ_le_abs_orthBeta hA hv₀_norm hv₀_grade n).trans
        (abs_orthBeta_le_abs_orthAlpha hA hv₀_norm hv₀_grade n)
  have hαk := pos_inner_orthBlockDiag_of_norm_one c s hneg hc_pos
    (aciV_one_norm_eq_one A hv₀_norm hv₀_grade k)
  have hβk := pos_inner_orthBlockDiag_of_norm_one c s hneg hc_pos (hwd.2.1 k)
  have hα1 := pos_inner_orthBlockDiag_of_norm_one c s hneg hc_pos (hwd.2.2.2.2.1 k)
  have hge : ∀ n, L ≤ orthAlpha A v₀ n := fun n ↦
    (le_abs_self L).trans ((le_of_tendsto' (hL.abs.comp (tendsto_add_atTop_nat n))
      fun p ↦ hanti (Nat.le_add_left n p)).trans (le_of_eq (abs_of_pos
        (pos_inner_orthBlockDiag_of_norm_one c s hneg hc_pos
          (aciV_one_norm_eq_one A hv₀_norm hv₀_grade n)))))
  have h1 := abs_orthAlpha_succ_le_abs_orthBeta hA hv₀_norm hv₀_grade k
  have hge1 := hge (k + 1)
  rw [orthAlpha_def, orthBeta_def, abs_of_pos hβk, abs_of_pos hα1] at h1
  rw [orthAlpha_def] at hge1
  rw [orthBeta_def]
  exact ⟨hge k, by linarith only [h1, hge1]⟩

private lemma orth_limit_first_block_rayleigh {m : ℕ} (hm : 0 < m) (c s : Fin m → ℝ)
    {hasNegOne hasOne : Bool} (hneg : hasNegOne = false)
    (hc_unit : ∀ j, c j ^ 2 + s j ^ 2 = 1) (hs_ne : ∀ j, s j ≠ 0)
    (hc_mono : StrictMono c) (hc_pos : ∀ j, 0 < c j)
    {v₀ : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v₀)
    (hv₀_0 : orthBlockVec v₀ ⟨0, hm⟩ ≠ 0) :
    Filter.Tendsto (orthAlpha (orthBlockDiag c s hasNegOne hasOne) v₀) Filter.atTop
      (𝓝 (c ⟨0, hm⟩)) ∧
    Filter.Tendsto (orthBeta (orthBlockDiag c s hasNegOne hasOne) v₀) Filter.atTop
      (𝓝 (c ⟨0, hm⟩)) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hsd := one_lt_natDegree_minpoly_of_two_le_krylovGrade
    (orthBlockDiag c s hasNegOne hasOne) hv₀_grade
  rcases (isConnected_aciLimitSet (orthBlockDiag c s hasNegOne hasOne) le_rfl hsd
    hv₀_norm hv₀_grade).1 with ⟨v_init, hv_init⟩
  rcases orth_limit_krylovGrade_eq_two c s hneg hc_unit hs_ne hc_mono hc_pos hv₀_norm
    hv₀_grade hv_init with ⟨_, ℓ, _, _, hα_lim, hβ_lim⟩
  have hℓ0 : ℓ = ⟨0, hm⟩ := by
    by_contra hne
    have hc0_lt : c ⟨0, hm⟩ < c ℓ := hc_mono (lt_of_le_of_ne (Fin.zero_le ℓ) (Ne.symm hne))
    have hcℓ_Ioo : c ℓ ∈ Set.Ioo (-1) 1 := ⟨by linarith only [hc_pos ℓ], by
      nlinarith only [sq_pos_of_ne_zero (hs_ne ℓ), hc_unit ℓ, hc_pos ℓ]⟩
    have hL_gt : 1 < blockMult (c ℓ) (c ℓ) (c ⟨0, hm⟩) := by
      have hden : 0 < 1 - c ℓ ^ 2 := by nlinarith only [hc_pos ℓ, hcℓ_Ioo.2]
      have hgt1 : 1 < (1 + c ℓ ^ 2 - 2 * c ℓ * c ⟨0, hm⟩) / (1 - c ℓ ^ 2) := by
        rw [one_lt_div hden]; nlinarith only [hc_pos ℓ, hc0_lt]
      rw [blockMult_def]
      exact one_lt_mul_of_lt_of_le hgt1 hgt1.le
    have hle1 := lim_le_one_of_blockVec_nz c s hasNegOne hasOne hc_unit hs_ne hv₀_norm
      hv₀_grade hcℓ_Ioo hcℓ_Ioo hα_lim hβ_lim ⟨0, hm⟩ hv₀_0
    linarith only [hL_gt, hle1]
  exact ⟨hℓ0 ▸ hα_lim, hℓ0 ▸ hβ_lim⟩

private lemma orth_norm_blockVec_zero_eq_one {m : ℕ} (hm : 0 < m)
    {hasNegOne hasOne : Bool} (hneg : hasNegOne = false)
    (v_star : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) (hv_norm : ‖v_star‖ = 1)
    (hother : ∀ k : Fin m, k ≠ ⟨0, hm⟩ → orthBlockVec v_star k = 0)
    (h1z : ∀ h1 : hasOne = true, orthBlockOne v_star h1 = 0) :
    ‖orthBlockVec v_star ⟨0, hm⟩‖ = 1 := by
  have hneg0 : (if h : hasNegOne = true then orthBlockNegOne v_star h ^ 2 else 0) = 0 := by
    split_ifs with h
    · exact absurd h (by simp [hneg])
    · rfl
  have hsum_j : ∑ k : Fin m, ‖orthBlockVec v_star k‖ ^ 2 = ‖orthBlockVec v_star ⟨0, hm⟩‖ ^ 2 :=
    Finset.sum_eq_single_of_mem (f := fun k : Fin m ↦ ‖orthBlockVec v_star k‖ ^ 2)
      ⟨0, hm⟩ (Finset.mem_univ _)
      (fun k _ hkj ↦ by rw [hother k hkj, norm_zero, sq, zero_mul])
  have hone0 : (if h : hasOne = true then orthBlockOne v_star h ^ 2 else 0) = 0 := by
    split_ifs with h1
    · simp only [h1z h1, sq, zero_mul]
    · rfl
  have hn : ‖orthBlockVec v_star ⟨0, hm⟩‖ ^ 2 = 1 := by
    calc ‖orthBlockVec v_star ⟨0, hm⟩‖ ^ 2
        = 0 + ‖orthBlockVec v_star ⟨0, hm⟩‖ ^ 2 + 0 := by ring
      _ = (if h : hasNegOne = true then orthBlockNegOne v_star h ^ 2 else 0) +
            (∑ k : Fin m, ‖orthBlockVec v_star k‖ ^ 2) +
            (if h : hasOne = true then orthBlockOne v_star h ^ 2 else 0) :=
          (congrArg₂ (· + ·) (congrArg₂ (· + ·) hneg0 hsum_j) hone0).symm
      _ = ‖v_star‖ ^ 2 := (norm_sq_eq_sum_orthBlock v_star).symm
      _ = 1 := by rw [hv_norm, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow]; exact hn)

/-- Convergence of Rayleigh quotients to $c_1$ and concentration on the first $2 \times 2$ block
for positive-real-part orthogonal matrices (Lemma 4.5, ). -/
theorem orth_limit_first_block {m : ℕ} (hm : 0 < m) (c s : Fin m → ℝ)
    {hasNegOne hasOne : Bool} (hneg : hasNegOne = false)
    (hc_unit : ∀ j, c j ^ 2 + s j ^ 2 = 1) (hs_ne : ∀ j, s j ≠ 0)
    (hc_mono : StrictMono c) (hc_pos : ∀ j, 0 < c j)
    {v₀ : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v₀)
    (hv₀_0 : orthBlockVec v₀ ⟨0, hm⟩ ≠ 0) :
    Filter.Tendsto (orthAlpha (orthBlockDiag c s hasNegOne hasOne) v₀) Filter.atTop
      (𝓝 (c ⟨0, hm⟩)) ∧
    Filter.Tendsto (orthBeta (orthBlockDiag c s hasNegOne hasOne) v₀) Filter.atTop
      (𝓝 (c ⟨0, hm⟩)) ∧
    ∀ v_star ∈ aciLimitSet (orthBlockDiag c s hasNegOne hasOne) 1 v₀,
      ‖orthBlockVec v_star ⟨0, hm⟩‖ = 1 ∧
      (∀ j : Fin m, j ≠ ⟨0, hm⟩ → orthBlockVec v_star j = 0) ∧
      (∀ h1 : hasOne = true, orthBlockOne v_star h1 = 0) := by
  have hsd := one_lt_natDegree_minpoly_of_two_le_krylovGrade
    (orthBlockDiag c s hasNegOne hasOne) hv₀_grade
  rcases orth_limit_first_block_rayleigh hm c s hneg hc_unit hs_ne hc_mono hc_pos hv₀_norm
    hv₀_grade hv₀_0 with ⟨hα_lim, hβ_lim⟩
  refine ⟨hα_lim, hβ_lim, fun v_star hv_star ↦ ?_⟩
  rcases orth_limit_krylovGrade_eq_two c s hneg hc_unit hs_ne hc_mono hc_pos hv₀_norm
    hv₀_grade hv_star with ⟨_, j, hother, h1z, hα_j, _⟩
  have hj0 : j = ⟨0, hm⟩ := hc_mono.injective (tendsto_nhds_unique hα_j hα_lim)
  subst hj0
  have hv_dom := aciLimitSet_subset_aciDomain (orthBlockDiag c s hasNegOne hasOne)
    le_rfl hsd hv₀_norm hv₀_grade hv_star
  rw [mem_aciDomain_iff] at hv_dom
  exact ⟨orth_norm_blockVec_zero_eq_one hm hneg v_star hv_dom.1 hother h1z, hother, h1z⟩

/-- Linear decay of all trailing blocks $j = 2, \dots, m + 1$ for $k \ge k_0$
(Lemma 4.6, ). -/
theorem orth_other_blocks_linear_decay {m : ℕ} (hm : 0 < m) (c s : Fin m → ℝ)
    {hasNegOne hasOne : Bool} (hneg : hasNegOne = false)
    (hc_unit : ∀ j, c j ^ 2 + s j ^ 2 = 1) (hs_ne : ∀ j, s j ≠ 0)
    (hc_mono : StrictMono c) (hc_pos : ∀ j, 0 < c j)
    {v₀ : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v₀)
    (hv₀_0 : orthBlockVec v₀ ⟨0, hm⟩ ≠ 0) :
    ∃ (k₀ : ℕ) (ϱ : ℝ), 0 < ϱ ∧ ϱ < 1 ∧ ∀ k ≥ k₀,
      (∀ j : Fin m, j ≠ ⟨0, hm⟩ →
        ‖orthBlockVec (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ (k + 1)) j‖ ≤
          ϱ * ‖orthBlockVec (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k) j‖) ∧
      (∀ h1 : hasOne = true,
        ‖orthBlockOne (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ (k + 1)) h1‖ ≤
          ϱ * ‖orthBlockOne (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k) h1‖) := by
  have : NeZero m := ⟨hm.ne'⟩
  let A := orthBlockDiag c s hasNegOne hasOne
  rcases orth_limit_first_block hm c s hneg hc_unit hs_ne hc_mono hc_pos hv₀_norm
    hv₀_grade hv₀_0 with ⟨hα_lim, hβ_lim, _⟩
  let c₀ := c ⟨0, hm⟩
  have hc₀_pos : 0 < c₀ := hc_pos ⟨0, hm⟩
  have hc₀_Ioo : c₀ ∈ Set.Ioo (-1) 1 := ⟨by linarith only [hc₀_pos], by
    have := sq_pos_of_ne_zero (hs_ne ⟨0, hm⟩); have := hc_unit ⟨0, hm⟩; nlinarith⟩
  let limOne : ℝ := ((1 - c₀) / (1 + c₀)) ^ 2
  have hlimOne_lt : limOne < 1 := by
    have h1 : 0 ≤ (1 - c₀) / (1 + c₀) :=
      div_nonneg (by linarith only [hc₀_Ioo.2]) (by linarith only [hc₀_pos])
    have h2 : (1 - c₀) / (1 + c₀) < 1 :=
      (div_lt_one (by linarith only [hc₀_pos])).mpr (by linarith only [hc₀_pos])
    dsimp [limOne]; nlinarith only [h1, h2]
  let limJ : Fin m → ℝ := fun j ↦ blockMult c₀ c₀ (c j)
  have hlimJ_lt : ∀ j : Fin m, j ≠ ⟨0, hm⟩ → limJ j < 1 := fun j hj ↦ by
    have h0_lt : c₀ < c j := hc_mono (lt_of_le_of_ne (Fin.zero_le j) (Ne.symm hj))
    have hcj_lt : c j < 1 := by
      have := sq_pos_of_ne_zero (hs_ne j); have := hc_unit j; have := hc_pos j; nlinarith
    have hden : 0 < 1 - c₀ ^ 2 := by nlinarith only [hc₀_pos, hc₀_Ioo.2]
    have hq0 : 0 ≤ (1 + c₀ ^ 2 - 2 * c₀ * c j) / (1 - c₀ ^ 2) :=
      div_nonneg (by nlinarith only [hc₀_pos, hc₀_Ioo.2, h0_lt, hcj_lt]) hden.le
    have hq1 : (1 + c₀ ^ 2 - 2 * c₀ * c j) / (1 - c₀ ^ 2) < 1 :=
      (div_lt_one hden).mpr (by nlinarith only [hc₀_pos, h0_lt])
    rw [show limJ j = blockMult c₀ c₀ (c j) from rfl, blockMult_def]; nlinarith only [hq0, hq1]
  have hqmax_ex : ∃ qmax : ℝ, 0 ≤ qmax ∧ qmax < 1 ∧ limOne ≤ qmax ∧
      ∀ j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), limJ j ≤ qmax := by
    by_cases hne : (Finset.univ.erase (⟨0, hm⟩ : Fin m)).Nonempty
    · refine ⟨(Finset.univ.erase (⟨0, hm⟩ : Fin m)).sup' hne limJ ⊔ limOne,
        le_trans (sq_nonneg ((1 - c₀) / (1 + c₀))) (le_max_right _ _),
        max_lt ((Finset.sup'_lt_iff hne).mpr fun j hj ↦
          hlimJ_lt j (Finset.mem_erase.mp hj).1) hlimOne_lt,
        le_max_right _ _, fun j hj ↦ (Finset.le_sup' limJ hj).trans (le_max_left _ _)⟩
    · refine ⟨limOne, sq_nonneg ((1 - c₀) / (1 + c₀)), hlimOne_lt, le_rfl,
        fun j hj ↦ False.elim (hne ⟨j, hj⟩)⟩
  rcases hqmax_ex with ⟨qmax, hqmax_nn, hqmax_lt, hlimOne_le, hlimJ_le⟩
  have hr_pos : 0 < (qmax + 1) / 2 := by linarith only [hqmax_nn]
  have hr_lt : (qmax + 1) / 2 < 1 := by linarith only [hqmax_lt]
  let ϱ : ℝ := Real.sqrt ((qmax + 1) / 2)
  have hϱ_pos : 0 < ϱ := Real.sqrt_pos.mpr hr_pos
  have hϱ_lt : ϱ < 1 :=
    (Real.sqrt_lt_sqrt hr_pos.le hr_lt).trans_eq Real.sqrt_one
  have hϱ_sq : ϱ ^ 2 = (qmax + 1) / 2 := Real.sq_sqrt hr_pos.le
  have hev_one : ∀ᶠ k in Filter.atTop,
      ((1 - orthBeta A v₀ k) * (1 - orthAlpha A v₀ k)) /
        ((1 + orthBeta A v₀ k) * (1 + orthAlpha A v₀ k)) ≤ ϱ ^ 2 := by
    have hcont : Filter.Tendsto (fun k ↦ ((1 - orthBeta A v₀ k) * (1 - orthAlpha A v₀ k)) /
        ((1 + orthBeta A v₀ k) * (1 + orthAlpha A v₀ k))) Filter.atTop (𝓝 limOne) := by
      have hdiv := (((tendsto_const_nhds (x := (1 : ℝ))).sub hβ_lim).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hα_lim)).div
        (((tendsto_const_nhds (x := (1 : ℝ))).add hβ_lim).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).add hα_lim))
        (mul_ne_zero (by linarith only [hc₀_pos]) (by linarith only [hc₀_pos]))
      convert hdiv using 1
      congr 1; dsimp only [limOne, c₀]; field_simp
    exact (hcont.eventually (ge_mem_nhds (by linarith only [hlimOne_le, hqmax_lt, hϱ_sq]))).mono
      fun _ h ↦ h
  have hev_j : ∀ j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), ∀ᶠ k in Filter.atTop,
      blockMult (orthAlpha A v₀ k) (orthBeta A v₀ k) (c j) ≤ ϱ ^ 2 := fun j hj ↦
    ((tendsto_blockMult hα_lim hβ_lim hc₀_Ioo hc₀_Ioo).eventually (ge_mem_nhds (by
      have := hlimJ_le j hj; dsimp only [limJ] at this
      linarith only [this, hqmax_lt, hϱ_sq]))).mono
      fun _ h ↦ h
  rcases Filter.eventually_atTop.mp (hev_one.and ((Filter.eventually_all_finset _).mpr hev_j)) with
    ⟨k₀, hk₀⟩
  refine ⟨k₀, ϱ, hϱ_pos, hϱ_lt, fun k hk ↦ ⟨fun j hj ↦ ?_, fun h1 ↦ ?_⟩⟩
  · have hmul := (hk₀ k hk).2 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hϱ_pos.le (norm_nonneg _))).mp ?_
    rw [orthBlockVec_aciV_succ_norm_sq c s hc_unit hv₀_norm hv₀_grade k j, mul_pow]
    exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hϱ_pos.le (norm_nonneg _))).mp ?_
    simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    rw [orthBlockOne_aciV_succ_norm_sq c s hc_unit hv₀_norm hv₀_grade k h1]
    exact mul_le_mul_of_nonneg_right (hk₀ k hk).1 (sq_nonneg _)

private lemma orth_tail_sum_le_pow {m : ℕ} (hm : 0 < m) (c s : Fin m → ℝ)
    {hasNegOne hasOne : Bool} (hneg : hasNegOne = false)
    {v₀ : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v₀)
    {k₀ : ℕ} {ϱ : ℝ} (hϱ_pos : 0 < ϱ)
    (hdecay : ∀ k ≥ k₀,
      (∀ j : Fin m, j ≠ ⟨0, hm⟩ →
        ‖orthBlockVec (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ (k + 1)) j‖ ≤
          ϱ * ‖orthBlockVec (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k) j‖) ∧
      (∀ h1 : hasOne = true,
        ‖orthBlockOne (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ (k + 1)) h1‖ ≤
          ϱ * ‖orthBlockOne (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k) h1‖)) :
    (∀ k ≥ k₀,
      (∀ j : Fin m, j ≠ ⟨0, hm⟩ →
        ‖orthBlockVec (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k) j‖ ≤
          ϱ ^ (k - k₀) * ‖orthBlockVec (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k₀) j‖) ∧
      (∀ h1 : hasOne = true,
        ‖orthBlockOne (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k) h1‖ ≤
          ϱ ^ (k - k₀) * ‖orthBlockOne (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k₀) h1‖)) ∧
    (∀ k ≥ k₀,
      1 - ‖orthBlockVec (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k) ⟨0, hm⟩‖ ^ 2 ≤
        (ϱ ^ (k - k₀)) ^ 2) := by
  let A := orthBlockDiag c s hasNegOne hasOne
  have hiter : ∀ t : ℕ,
      (∀ j : Fin m, j ≠ ⟨0, hm⟩ →
        ‖orthBlockVec (aciV A 1 v₀ (k₀ + t)) j‖ ≤ ϱ ^ t * ‖orthBlockVec (aciV A 1 v₀ k₀) j‖) ∧
      (∀ h1 : hasOne = true,
        ‖orthBlockOne (aciV A 1 v₀ (k₀ + t)) h1‖ ≤ ϱ ^ t * ‖orthBlockOne (aciV A 1 v₀ k₀) h1‖) := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc]; refine ⟨fun j hj ↦ ?_, fun h1 ↦ ?_⟩
      · calc ‖orthBlockVec (aciV A 1 v₀ (k₀ + t + 1)) j‖
          _ ≤ ϱ * ‖orthBlockVec (aciV A 1 v₀ (k₀ + t)) j‖ := (hdecay (k₀ + t) (by omega)).1 j hj
          _ ≤ ϱ * (ϱ ^ t * ‖orthBlockVec (aciV A 1 v₀ k₀) j‖) :=
              mul_le_mul_of_nonneg_left (ih.1 j hj) hϱ_pos.le
          _ = ϱ ^ (t + 1) * ‖orthBlockVec (aciV A 1 v₀ k₀) j‖ := by rw [pow_succ']; ring
      · calc ‖orthBlockOne (aciV A 1 v₀ (k₀ + t + 1)) h1‖
          _ ≤ ϱ * ‖orthBlockOne (aciV A 1 v₀ (k₀ + t)) h1‖ := (hdecay (k₀ + t) (by omega)).2 h1
          _ ≤ ϱ * (ϱ ^ t * ‖orthBlockOne (aciV A 1 v₀ k₀) h1‖) :=
              mul_le_mul_of_nonneg_left (ih.2 h1) hϱ_pos.le
          _ = ϱ ^ (t + 1) * ‖orthBlockOne (aciV A 1 v₀ k₀) h1‖ := by rw [pow_succ']; ring
  have hbound : ∀ k ≥ k₀,
      (∀ j : Fin m, j ≠ ⟨0, hm⟩ →
        ‖orthBlockVec (aciV A 1 v₀ k) j‖ ≤
          ϱ ^ (k - k₀) * ‖orthBlockVec (aciV A 1 v₀ k₀) j‖) ∧
      (∀ h1 : hasOne = true,
        ‖orthBlockOne (aciV A 1 v₀ k) h1‖ ≤
          ϱ ^ (k - k₀) * ‖orthBlockOne (aciV A 1 v₀ k₀) h1‖) := fun k hk ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk; simpa [Nat.add_sub_cancel_left] using hiter t
  refine ⟨hbound, fun k hk ↦ ?_⟩
  have hnk := norm_sq_eq_sum_orthBlock (aciV A 1 v₀ k)
  rw [aciV_one_norm_eq_one A hv₀_norm hv₀_grade k, one_pow] at hnk
  have hnk0 := norm_sq_eq_sum_orthBlock (aciV A 1 v₀ k₀)
  rw [aciV_one_norm_eq_one A hv₀_norm hv₀_grade k₀, one_pow] at hnk0
  have hneg0 : ∀ v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne),
      (if h : hasNegOne = true then orthBlockNegOne v h ^ 2 else 0) = 0 := fun _ ↦ by simp [hneg]
  rw [hneg0, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m))] at hnk hnk0
  have hsum_le : (∑ j ∈ Finset.univ.erase ⟨0, hm⟩, ‖orthBlockVec (aciV A 1 v₀ k) j‖ ^ 2) +
      (if h : hasOne = true then orthBlockOne (aciV A 1 v₀ k) h ^ 2 else 0) ≤
      (ϱ ^ (k - k₀)) ^ 2 *
        ((∑ j ∈ Finset.univ.erase ⟨0, hm⟩, ‖orthBlockVec (aciV A 1 v₀ k₀) j‖ ^ 2) +
         (if h : hasOne = true then orthBlockOne (aciV A 1 v₀ k₀) h ^ 2 else 0)) := by
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_) ?_
    · rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (pow_nonneg hϱ_pos.le _) (norm_nonneg _))).mpr
        ((hbound k hk).1 j (Finset.mem_erase.mp hj).1)
    · rcases eq_or_ne hasOne true with h1 | h1
      · simp only [h1, ↓reduceDIte]
        have hle := (hbound k hk).2 h1; simp only [Real.norm_eq_abs] at hle
        rw [← sq_abs (orthBlockOne (aciV A 1 v₀ k) h1),
          ← sq_abs (orthBlockOne (aciV A 1 v₀ k₀) h1), ← mul_pow]
        exact (sq_le_sq₀ (abs_nonneg _)
          (mul_nonneg (pow_nonneg hϱ_pos.le _) (abs_nonneg _))).mpr hle
      · simp only [h1, Bool.false_eq_true, ↓reduceDIte, mul_zero, le_refl]
  have h1 := mul_le_mul_of_nonneg_left
    (by have : 0 ≤ ‖orthBlockVec (aciV A 1 v₀ k₀) ⟨0, hm⟩‖ ^ 2 := sq_nonneg _
        linarith only [hnk0, this] :
      (∑ j ∈ Finset.univ.erase ⟨0, hm⟩, ‖orthBlockVec (aciV A 1 v₀ k₀) j‖ ^ 2) +
        (if h : hasOne = true then orthBlockOne (aciV A 1 v₀ k₀) h ^ 2 else 0) ≤ 1)
    (sq_nonneg (ϱ ^ (k - k₀)))
  linarith only [hnk, hsum_le, h1]

/-- Geometric Cauchy bound $\|v_{k+1}^{(1)} - v_k^{(1)}\| \le \varrho^{k - k_0}$ for all
$k \ge k_0$ (Lemma 4.7, ). -/
theorem orth_first_block_diff_le_pow_sub {m : ℕ} (hm : 0 < m) (c s : Fin m → ℝ)
    {hasNegOne hasOne : Bool} (hneg : hasNegOne = false)
    (hc_unit : ∀ j, c j ^ 2 + s j ^ 2 = 1) (hs_ne : ∀ j, s j ≠ 0)
    (hc_mono : StrictMono c) (hc_pos : ∀ j, 0 < c j)
    {v₀ : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v₀)
    (hv₀_0 : orthBlockVec v₀ ⟨0, hm⟩ ≠ 0)
    {k₀ : ℕ} {ϱ : ℝ} (hϱ_pos : 0 < ϱ)
    (hdecay : ∀ k ≥ k₀,
      (∀ j : Fin m, j ≠ ⟨0, hm⟩ →
        ‖orthBlockVec (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ (k + 1)) j‖ ≤
          ϱ * ‖orthBlockVec (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k) j‖) ∧
      (∀ h1 : hasOne = true,
        ‖orthBlockOne (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ (k + 1)) h1‖ ≤
          ϱ * ‖orthBlockOne (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k) h1‖))
    {k : ℕ} (hk : k₀ ≤ k) :
    ‖orthBlockVec (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ (k + 1)) ⟨0, hm⟩ -
      orthBlockVec (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k) ⟨0, hm⟩‖ ≤
      ϱ ^ (k - k₀) := by
  let A := orthBlockDiag c s hasNegOne hasOne
  have hA := orthBlockDiag_mem_orthogonalGroup c s hasNegOne hasOne hc_unit
  have hsd := one_lt_natDegree_minpoly_of_two_le_krylovGrade A hv₀_grade
  have hwd := aci_wellDefined A le_rfl hsd hv₀_norm hv₀_grade
  rcases orth_limit_first_block hm c s hneg hc_unit hs_ne hc_mono hc_pos hv₀_norm
    hv₀_grade hv₀_0 with ⟨hα_lim, _, _⟩
  have hge_c0 := orth_pos_rayleigh_ge_c0 hm c s hneg hc_unit hc_pos hv₀_norm hv₀_grade hα_lim k
  have htail := (orth_tail_sum_le_pow hm c s hneg hv₀_norm hv₀_grade hϱ_pos hdecay).2 k hk
  have hβ := orthBeta_mem_Ioo hA hv₀_norm hv₀_grade k
  have hαβ_abs := abs_orthBeta_le_abs_orthAlpha hA hv₀_norm hv₀_grade k
  have hβ_pos : 0 < orthBeta A v₀ k := (hc_pos ⟨0, hm⟩).trans_le hge_c0.2
  have hα_pos : 0 < orthAlpha A v₀ k := (hc_pos ⟨0, hm⟩).trans_le hge_c0.1
  rw [abs_of_pos hβ_pos, abs_of_pos hα_pos] at hαβ_abs
  have h1b2 : 0 < 1 - orthBeta A v₀ k ^ 2 := by nlinarith only [hβ.1, hβ.2]
  have hinner_ge : ‖orthBlockVec (aciV A 1 v₀ k) ⟨0, hm⟩‖ ^ 2 ≤
      ⟪orthBlockVec (aciV A 1 v₀ (k + 1)) ⟨0, hm⟩,
        orthBlockVec (aciV A 1 v₀ k) ⟨0, hm⟩⟫_ℝ := by
    rw [aciV_one_succ_eq_matrix A hv₀_norm hv₀_grade k]
    have hproj : orthBlockVec
        ((‖aciWTilde A 1 v₀ k‖ * ‖aciVTilde A 1 v₀ (k + 1)‖)⁻¹ •
          (((Aᵀ - orthBeta A v₀ k • 1) * (A - orthAlpha A v₀ k • 1)).toEuclideanLin
            (aciV A 1 v₀ k))) ⟨0, hm⟩ =
        (‖aciWTilde A 1 v₀ k‖ * ‖aciVTilde A 1 v₀ (k + 1)‖)⁻¹ •
          (((rotBlock2 (c ⟨0, hm⟩) (s ⟨0, hm⟩))ᵀ - orthBeta A v₀ k • 1) *
            (rotBlock2 (c ⟨0, hm⟩) (s ⟨0, hm⟩) - orthAlpha A v₀ k • 1)).toEuclideanLin
              (orthBlockVec (aciV A 1 v₀ k) ⟨0, hm⟩) := by
      rw [← orthBlockVec_step_toEuclideanLin]; exact WithLp.ofLp_injective 2 rfl
    rw [hproj, inner_smul_left, conj_trivial, real_inner_comm,
      rotBlock2_step_inner_self (hc_unit ⟨0, hm⟩)]
    have hnum_ge : 1 - orthBeta A v₀ k ^ 2 ≤
        1 - c ⟨0, hm⟩ * (orthAlpha A v₀ k + orthBeta A v₀ k) +
          orthAlpha A v₀ k * orthBeta A v₀ k := by nlinarith only [hge_c0.2, hα_pos, hβ_pos]
    have hden_pos : 0 < ‖aciWTilde A 1 v₀ k‖ * ‖aciVTilde A 1 v₀ (k + 1)‖ :=
      mul_pos (norm_pos_iff.mpr (hwd.1 k)) (norm_pos_iff.mpr (hwd.2.2.2.1 k))
    have hden_le : ‖aciWTilde A 1 v₀ k‖ * ‖aciVTilde A 1 v₀ (k + 1)‖ ≤ 1 - orthBeta A v₀ k ^ 2 := by
      have hsq1 : ‖aciWTilde A 1 v₀ k‖ ≤ Real.sqrt (1 - orthAlpha A v₀ k ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_aciWTilde_one_sq hA hv₀_norm hv₀_grade k]
      have hsq2 : ‖aciVTilde A 1 v₀ (k + 1)‖ ≤ Real.sqrt (1 - orthBeta A v₀ k ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_aciVTilde_one_succ_sq hA hv₀_norm hv₀_grade k]
      calc ‖aciWTilde A 1 v₀ k‖ * ‖aciVTilde A 1 v₀ (k + 1)‖
        _ ≤ Real.sqrt (1 - orthBeta A v₀ k ^ 2) * Real.sqrt (1 - orthBeta A v₀ k ^ 2) :=
            mul_le_mul (hsq1.trans (Real.sqrt_le_sqrt (by nlinarith only [hαβ_abs, hβ_pos])))
              hsq2 (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = 1 - orthBeta A v₀ k ^ 2 := Real.mul_self_sqrt h1b2.le
    have hratio : 1 ≤ (‖aciWTilde A 1 v₀ k‖ * ‖aciVTilde A 1 v₀ (k + 1)‖)⁻¹ *
        (1 - c ⟨0, hm⟩ * (orthAlpha A v₀ k + orthBeta A v₀ k) +
          orthAlpha A v₀ k * orthBeta A v₀ k) := by
      rw [← div_eq_inv_mul, one_le_div hden_pos]; exact hden_le.trans hnum_ge
    nlinarith only [hratio, sq_nonneg ‖orthBlockVec (aciV A 1 v₀ k) ⟨0, hm⟩‖]
  have hv1_bound := (orthBlock_norm_sq_le_of_norm_one (hwd.2.2.2.2.1 k)).2.1 ⟨0, hm⟩
  dsimp only [A] at hinner_ge hv1_bound
  exact (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hϱ_pos.le _)).mp
    (by rw [norm_sub_sq_real]; linarith only [hinner_ge, hv1_bound, htail])

/-- Specialization of `orth_first_block_diff_le_pow_sub` when $k_0 = 0$ (Lemma 4.7,
). -/
theorem orth_first_block_diff_le_pow {m : ℕ} (hm : 0 < m) (c s : Fin m → ℝ)
    {hasNegOne hasOne : Bool} (hneg : hasNegOne = false)
    (hc_unit : ∀ j, c j ^ 2 + s j ^ 2 = 1) (hs_ne : ∀ j, s j ≠ 0)
    (hc_mono : StrictMono c) (hc_pos : ∀ j, 0 < c j)
    {v₀ : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v₀)
    (hv₀_0 : orthBlockVec v₀ ⟨0, hm⟩ ≠ 0)
    {ϱ : ℝ} (hϱ_pos : 0 < ϱ)
    (hdecay : ∀ k : ℕ,
      (∀ j : Fin m, j ≠ ⟨0, hm⟩ →
        ‖orthBlockVec (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ (k + 1)) j‖ ≤
          ϱ * ‖orthBlockVec (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k) j‖) ∧
      (∀ h1 : hasOne = true,
        ‖orthBlockOne (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ (k + 1)) h1‖ ≤
          ϱ * ‖orthBlockOne (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k) h1‖))
    (k : ℕ) :
    ‖orthBlockVec (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ (k + 1)) ⟨0, hm⟩ -
      orthBlockVec (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k) ⟨0, hm⟩‖ ≤ ϱ ^ k := by
  simpa using orth_first_block_diff_le_pow_sub hm c s hneg hc_unit hs_ne hc_mono hc_pos
    hv₀_norm hv₀_grade hv₀_0 hϱ_pos (fun k _ ↦ hdecay k) (Nat.zero_le k)

/-- Full convergence of $\{v_k\}$ to a single limit vector for block-diagonal orthogonal
matrices with positive real parts $0 < c_1 < \dots < c_m < 1$ (Theorem 4.8,
). -/
theorem aciV_one_tendsto_of_orthBlockDiag_pos {m : ℕ} (hm : 0 < m) (c s : Fin m → ℝ)
    {hasNegOne hasOne : Bool} (hneg : hasNegOne = false)
    (hc_unit : ∀ j, c j ^ 2 + s j ^ 2 = 1) (hs_ne : ∀ j, s j ≠ 0)
    (hc_mono : StrictMono c) (hc_pos : ∀ j, 0 < c j)
    {v₀ : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v₀)
    (hv₀_0 : orthBlockVec v₀ ⟨0, hm⟩ ≠ 0) :
    ∃ v_star, Filter.Tendsto (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀)
      Filter.atTop (𝓝 v_star) := by
  let A := orthBlockDiag c s hasNegOne hasOne
  rcases orth_other_blocks_linear_decay hm c s hneg hc_unit hs_ne hc_mono hc_pos hv₀_norm
    hv₀_grade hv₀_0 with ⟨k₀, ϱ, hϱ_pos, hϱ_lt, hdecay⟩
  have htail_iter := (orth_tail_sum_le_pow hm c s hneg hv₀_norm hv₀_grade hϱ_pos hdecay).1
  have hstep_le : ∀ k ≥ k₀, ‖aciV A 1 v₀ (k + 1) - aciV A 1 v₀ k‖ ≤ 3 * ϱ ^ (k - k₀) := by
    intro k hk
    have hfirst := orth_first_block_diff_le_pow_sub hm c s hneg hc_unit hs_ne hc_mono hc_pos
      hv₀_norm hv₀_grade hv₀_0 hϱ_pos hdecay hk
    have hnorm_sub := norm_sq_eq_sum_orthBlock (aciV A 1 v₀ (k + 1) - aciV A 1 v₀ k)
    have hneg0 : ∀ v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne),
        (if h : hasNegOne = true then orthBlockNegOne v h ^ 2 else 0) = 0 := fun _ ↦ by simp [hneg]
    rw [hneg0, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m)),
      orthBlockVec_sub] at hnorm_sub
    have htail_j : ∑ j ∈ Finset.univ.erase ⟨0, hm⟩,
        ‖orthBlockVec (aciV A 1 v₀ (k + 1) - aciV A 1 v₀ k) j‖ ^ 2 ≤
        4 * (ϱ ^ (k - k₀)) ^ 2 *
          ∑ j ∈ Finset.univ.erase ⟨0, hm⟩, ‖orthBlockVec (aciV A 1 v₀ k₀) j‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjne := (Finset.mem_erase.mp hj).1; rw [orthBlockVec_sub]
      have ha_le : ‖orthBlockVec (aciV A 1 v₀ (k + 1)) j‖ ≤
          ϱ ^ (k - k₀) * ‖orthBlockVec (aciV A 1 v₀ k₀) j‖ :=
        ((hdecay k hk).1 j hjne).trans
          ((mul_le_mul_of_nonneg_left ((htail_iter k hk).1 j hjne) hϱ_pos.le).trans
            ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_left (pow_nonneg hϱ_pos.le _) hϱ_lt.le) (norm_nonneg _))))
      have hb_le := (htail_iter k hk).1 j hjne
      have hsq_sum : ‖orthBlockVec (aciV A 1 v₀ (k + 1)) j -
          orthBlockVec (aciV A 1 v₀ k) j‖ ^ 2 ≤
          2 * ‖orthBlockVec (aciV A 1 v₀ (k + 1)) j‖ ^ 2 +
            2 * ‖orthBlockVec (aciV A 1 v₀ k) j‖ ^ 2 := by
        have htri := norm_sub_le (orthBlockVec (aciV A 1 v₀ (k + 1)) j)
          (orthBlockVec (aciV A 1 v₀ k) j)
        have htri_sq := (sq_le_sq₀ (norm_nonneg _)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr htri
        nlinarith only [htri_sq,
          sq_nonneg (‖orthBlockVec (aciV A 1 v₀ (k + 1)) j‖ - ‖orthBlockVec (aciV A 1 v₀ k) j‖)]
      have ha_sq : ‖orthBlockVec (aciV A 1 v₀ (k + 1)) j‖ ^ 2 ≤
          (ϱ ^ (k - k₀)) ^ 2 * ‖orthBlockVec (aciV A 1 v₀ k₀) j‖ ^ 2 := by
        rw [← mul_pow]
        exact (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg (pow_nonneg hϱ_pos.le _) (norm_nonneg _))).mpr ha_le
      have hb_sq : ‖orthBlockVec (aciV A 1 v₀ k) j‖ ^ 2 ≤
          (ϱ ^ (k - k₀)) ^ 2 * ‖orthBlockVec (aciV A 1 v₀ k₀) j‖ ^ 2 := by
        rw [← mul_pow]
        exact (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg (pow_nonneg hϱ_pos.le _) (norm_nonneg _))).mpr hb_le
      rw [mul_assoc]
      linarith only [hsq_sum, ha_sq, hb_sq]
    have htail_1 : (if h1 : hasOne = true then
        orthBlockOne (aciV A 1 v₀ (k + 1) - aciV A 1 v₀ k) h1 ^ 2 else 0) ≤
        4 * (ϱ ^ (k - k₀)) ^ 2 *
          (if h1 : hasOne = true then orthBlockOne (aciV A 1 v₀ k₀) h1 ^ 2 else 0) := by
      rcases eq_or_ne hasOne true with h1 | h1
      · simp only [h1, ↓reduceDIte]
        rw [orthBlockOne_sub]
        have ha_le : |orthBlockOne (aciV A 1 v₀ (k + 1)) h1| ≤
            ϱ ^ (k - k₀) * |orthBlockOne (aciV A 1 v₀ k₀) h1| := by
          have h2 := (hdecay k hk).2 h1; have h3 := (htail_iter k hk).2 h1
          simp only [Real.norm_eq_abs] at h2 h3
          exact h2.trans ((mul_le_mul_of_nonneg_left h3 hϱ_pos.le).trans
            ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_left (pow_nonneg hϱ_pos.le _) hϱ_lt.le) (abs_nonneg _))))
        have hb_le : |orthBlockOne (aciV A 1 v₀ k) h1| ≤
            ϱ ^ (k - k₀) * |orthBlockOne (aciV A 1 v₀ k₀) h1| := by
          simpa only [Real.norm_eq_abs] using (htail_iter k hk).2 h1
        have ha_sq : orthBlockOne (aciV A 1 v₀ (k + 1)) h1 ^ 2 ≤
            (ϱ ^ (k - k₀)) ^ 2 * orthBlockOne (aciV A 1 v₀ k₀) h1 ^ 2 := by
          rw [← sq_abs (orthBlockOne (aciV A 1 v₀ (k + 1)) h1),
            ← sq_abs (orthBlockOne (aciV A 1 v₀ k₀) h1), ← mul_pow]
          exact (sq_le_sq₀ (abs_nonneg _)
            (mul_nonneg (pow_nonneg hϱ_pos.le _) (abs_nonneg _))).mpr ha_le
        have hb_sq : orthBlockOne (aciV A 1 v₀ k) h1 ^ 2 ≤
            (ϱ ^ (k - k₀)) ^ 2 * orthBlockOne (aciV A 1 v₀ k₀) h1 ^ 2 := by
          rw [← sq_abs (orthBlockOne (aciV A 1 v₀ k) h1),
            ← sq_abs (orthBlockOne (aciV A 1 v₀ k₀) h1), ← mul_pow]
          exact (sq_le_sq₀ (abs_nonneg _)
            (mul_nonneg (pow_nonneg hϱ_pos.le _) (abs_nonneg _))).mpr hb_le
        set a1 := orthBlockOne (aciV A 1 v₀ (k + 1)) h1
        set b1 := orthBlockOne (aciV A 1 v₀ k) h1
        have hsub1 : (a1 - b1) ^ 2 ≤ 2 * a1 ^ 2 + 2 * b1 ^ 2 := by
          nlinarith only [sq_nonneg (a1 + b1)]
        rw [mul_assoc]
        linarith only [hsub1, ha_sq, hb_sq]
      · simp only [h1, Bool.false_eq_true, ↓reduceDIte, mul_zero, le_refl]
    have hnk0 := norm_sq_eq_sum_orthBlock (aciV A 1 v₀ k₀)
    rw [aciV_one_norm_eq_one A hv₀_norm hv₀_grade k₀, one_pow, hneg0, zero_add,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m))] at hnk0
    have hsum0_le : (∑ j ∈ Finset.univ.erase ⟨0, hm⟩, ‖orthBlockVec (aciV A 1 v₀ k₀) j‖ ^ 2) +
        (if h1 : hasOne = true then orthBlockOne (aciV A 1 v₀ k₀) h1 ^ 2 else 0) ≤ 1 := by
      have : 0 ≤ ‖orthBlockVec (aciV A 1 v₀ k₀) ⟨0, hm⟩‖ ^ 2 := sq_nonneg _
      linarith only [hnk0, this]
    have hfirst_sq := (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hϱ_pos.le _)).mpr hfirst
    have hcomb := mul_le_mul_of_nonneg_left hsum0_le (by positivity : 0 ≤ 4 * (ϱ ^ (k - k₀)) ^ 2)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hϱ_pos.le _))).mp
      (by nlinarith only [hnorm_sub, hfirst_sq, htail_j, htail_1, hcomb, sq_nonneg (ϱ ^ (k - k₀))])
  have hsum_shift : Summable (fun t : ℕ ↦ ‖aciV A 1 v₀ (t + k₀ + 1) - aciV A 1 v₀ (t + k₀)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      ((summable_geometric_of_lt_one hϱ_pos.le hϱ_lt).mul_left 3)
    have h1 := hstep_le (t + k₀) (Nat.le_add_left k₀ t)
    rwa [Nat.add_sub_cancel] at h1
  have hsum_all : Summable (fun n : ℕ ↦ ‖aciV A 1 v₀ (n + 1) - aciV A 1 v₀ n‖) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ ‖aciV A 1 v₀ (n + 1) - aciV A 1 v₀ n‖) k₀).mp
      hsum_shift
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
    (hsum_all.congr fun n ↦ by rw [dist_eq_norm, Nat.succ_eq_add_one, norm_sub_rev]))

private lemma aciV_neg_matrix {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    aciV (-A) 1 v₀ k = aciV A 1 v₀ k := by
  induction k with
  | zero => rw [aciV_zero, aciV_zero]
  | succ k ih =>
    have hw : aciW (-A) 1 v₀ k = -aciW A 1 v₀ k := by
      have hwt : aciWTilde (-A) 1 v₀ k = -aciWTilde A 1 v₀ k := by
        rw [aciWTilde_def, aciWTilde_def, ih]
        by_cases h0 : aciV A 1 v₀ k = 0
        · simp [h0]
        · rw [(-A).arnoldiProj_one_eq_sub_rayleigh h0, A.arnoldiProj_one_eq_sub_rayleigh h0,
            map_neg Matrix.toEuclideanLin]
          simp only [LinearMap.neg_apply, inner_neg_right]; module
      rw [aciW_def, aciW_def, hwt, norm_neg, smul_neg]
    have hvt : aciVTilde (-A) 1 v₀ (k + 1) = aciVTilde A 1 v₀ (k + 1) := by
      rw [aciVTilde_succ, aciVTilde_succ, hw, Matrix.transpose_neg]
      by_cases h0 : aciW A 1 v₀ k = 0
      · simp [h0]
      · rw [(-Aᵀ).arnoldiProj_one_eq_sub_rayleigh (neg_ne_zero.mpr h0),
          Aᵀ.arnoldiProj_one_eq_sub_rayleigh h0, map_neg Matrix.toEuclideanLin]
        simp only [LinearMap.neg_apply, map_neg, inner_neg_left, inner_neg_right, neg_neg]; module
    rw [aciV_succ, aciV_succ, hvt]

private lemma krylovGrade_neg_le_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (T : Module.End ℝ V) (v : V) :
    Module.End.krylovGrade (-T) v ≤ Module.End.krylovGrade T v := by
  set d := Module.End.krylovGrade T v
  rcases (Module.End.exists_monic_aeval_eq_zero_iff_krylovGrade_le T v d).mpr le_rfl with
    ⟨p, hp_monic, hp_deg, hp_ann⟩
  let q : ℝ[X] := ((-1 : ℝ) ^ d) • p.comp (-X)
  have hq_deg : q.natDegree = d := by
    rw [Polynomial.natDegree_smul _ (pow_ne_zero d (by norm_num)),
      Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one, hp_deg]
  have hq_monic : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hq_deg]
    simp only [q, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← hp_deg]
    by_cases hd0 : p.natDegree = 0
    · have hpc := hp_monic.coeff_natDegree
      rw [hd0] at hpc
      rw [hd0, pow_zero, one_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
        Polynomial.eval_neg, Polynomial.eval_X, neg_zero, ← Polynomial.coeff_zero_eq_eval_zero, hpc]
    · conv_lhs =>
        rw [show p.natDegree = p.natDegree * (-X : ℝ[X]).natDegree by simp,
          Polynomial.coeff_comp_degree_mul_degree (by simp : (-X : ℝ[X]).natDegree ≠ 0)]
      simp only [Polynomial.natDegree_neg, Polynomial.natDegree_X, Polynomial.leadingCoeff_neg,
        Polynomial.leadingCoeff_X, Nat.mul_one]
      rw [hp_monic, one_mul, ← pow_add]
      exact (Even.neg_one_pow ⟨p.natDegree, rfl⟩ : (-1 : ℝ) ^ (p.natDegree + p.natDegree) = 1)
  refine (Module.End.exists_monic_aeval_eq_zero_iff_krylovGrade_le (-T) v d).mp
    ⟨q, hq_monic, hq_deg, ?_⟩
  simp [q, Polynomial.aeval_comp, hp_ann]

/-- Full convergence of $\{v_k\}$ to a single limit vector for block-diagonal orthogonal
matrices with negative real parts $-1 < c_1 < \dots < c_m < 0$ and optional $[-1]$ block
(Theorem 4.8, , negative-real-part case). -/
theorem aciV_one_tendsto_of_orthBlockDiag_neg {m : ℕ} (hm : 0 < m) (c s : Fin m → ℝ)
    {hasNegOne hasOne : Bool} (hone : hasOne = false)
    (hc_unit : ∀ j, c j ^ 2 + s j ^ 2 = 1) (hs_ne : ∀ j, s j ≠ 0)
    (hc_mono : StrictMono c) (hc_neg : ∀ j, c j < 0)
    {v₀ : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v₀)
    (hv₀_last : orthBlockVec v₀ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≠ 0) :
    ∃ v_star, Filter.Tendsto (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀)
      Filter.atTop (𝓝 v_star) := by
  let e : OrthBlockIdx m false hasNegOne ≃ OrthBlockIdx m hasNegOne hasOne :=
    { toFun := fun i ↦ match i with
        | Sum.inl u => Sum.inr (Sum.inr (cast (by simp [hone]) u))
        | Sum.inr (Sum.inl (j, r)) => Sum.inr (Sum.inl (Fin.rev j, r))
        | Sum.inr (Sum.inr u) => Sum.inl u
      invFun := fun i ↦ match i with
        | Sum.inl u => Sum.inr (Sum.inr u)
        | Sum.inr (Sum.inl (j, r)) => Sum.inr (Sum.inl (Fin.rev j, r))
        | Sum.inr (Sum.inr u) => Sum.inl (cast (by simp [hone]) u)
      left_inv := fun i ↦ by
        rcases i with u | ⟨⟨j, r⟩ | u⟩
        · exact Empty.elim u
        · simp
        · simp
      right_inv := fun i ↦ by
        rcases i with u | ⟨⟨j, r⟩ | u⟩
        · simp
        · simp
        · cases hasOne with | false => exact Empty.elim u | true => simp at hone }
  let c' : Fin m → ℝ := fun j ↦ -c (Fin.rev j)
  let s' : Fin m → ℝ := fun j ↦ -s (Fin.rev j)
  let A := orthBlockDiag c s hasNegOne hasOne
  let A' := orthBlockDiag c' s' false hasNegOne
  have hreidx : Matrix.reindex e.symm e.symm (-A) = A' := by
    ext i j; rcases i with u | ⟨⟨p, r⟩ | u⟩ <;> rcases j with v | ⟨⟨q, t⟩ | v⟩
    · exact Empty.elim u
    · exact Empty.elim u
    · exact Empty.elim u
    · exact Empty.elim v
    · simp only [A, A', e, c', s', Matrix.reindex_apply, orthBlockDiag_def, Matrix.of_apply]
      by_cases hpq : p = q
      · subst hpq; fin_cases r <;> fin_cases t <;> simp [rotBlock2_def]
      · simp [hpq]
    · simp [A, A', e, orthBlockDiag_def]
    · exact Empty.elim v
    · simp [A, A', e, orthBlockDiag_def]
    · cases hasNegOne with
      | false => exact Empty.elim u
      | true => cases u; cases v; simp [A, A', e, orthBlockDiag_def]
  let P : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (OrthBlockIdx m false hasNegOne) :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ v.ofLp (e i))
      invFun := fun w ↦ WithLp.toLp 2 (fun j ↦ w.ofLp (e.symm j))
      left_inv := fun v ↦ WithLp.ofLp_injective 2 (funext fun j ↦ by simp)
      right_inv := fun w ↦ WithLp.ofLp_injective 2 (funext fun i ↦ by simp)
      map_add' := fun u v ↦ WithLp.ofLp_injective 2 rfl
      map_smul' := fun r v ↦ WithLp.ofLp_injective 2 rfl
      norm_map' := fun v ↦ by
        have hsq : ‖WithLp.toLp 2 (fun i ↦ v.ofLp (e i))‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          exact Equiv.sum_comp e (fun j ↦ ‖v.ofLp j‖ ^ 2)
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hB : ∀ x, P ((-A).toEuclideanLin x) = A'.toEuclideanLin (P x) := fun x ↦ by
    ext i
    simp only [P, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      toEuclideanLin, toLpLin_apply, mulVec, dotProduct, ← hreidx, Matrix.reindex_apply]
    simpa [Equiv.apply_symm_apply] using
      (Equiv.sum_comp e fun z ↦ (-A) (e i) z * x.ofLp z).symm
  have hconj : P.toLinearEquiv.conj ((-A).toEuclideanLin) = A'.toEuclideanLin := by
    ext x i
    change (P ((-A).toEuclideanLin (P.symm x))).ofLp i = (A'.toEuclideanLin x).ofLp i
    rw [hB, P.apply_symm_apply]
  have hv₀'_grade : 2 ≤ Module.End.krylovGrade
      (A'.toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m false hasNegOne))) (P v₀) := by
    have hg : Module.End.krylovGrade ((-A).toEuclideanLin : Module.End ℝ _) v₀ =
        Module.End.krylovGrade (A'.toEuclideanLin : Module.End ℝ _) (P v₀) := by
      rw [← hconj]
      exact (Module.End.krylovGrade_conj P.toLinearEquiv ((-A).toEuclideanLin) v₀).symm
    have hneg_grade : Module.End.krylovGrade (A.toEuclideanLin : Module.End ℝ _) v₀ =
        Module.End.krylovGrade ((-A).toEuclideanLin : Module.End ℝ _) v₀ := by
      have hneg_end : ((-A).toEuclideanLin : Module.End ℝ _) =
          -(A.toEuclideanLin : Module.End ℝ _) := by
        ext x i; simp [toEuclideanLin, toLpLin_apply]
      rw [hneg_end]
      exact le_antisymm
        (by simpa using krylovGrade_neg_le_self (-(A.toEuclideanLin : Module.End ℝ _)) v₀)
        (krylovGrade_neg_le_self _ v₀)
    linarith only [hv₀_grade, hg, hneg_grade]
  have hv₀'_0 : orthBlockVec (P v₀) ⟨0, hm⟩ ≠ 0 := by
    intro h0; apply hv₀_last; apply WithLp.ofLp_injective 2; ext r
    have hr := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp r) h0
    have hrev : Fin.rev (⟨0, hm⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
      ext; simp [Fin.rev]
    simpa [P, orthBlockVec_def, e, hrev] using hr
  rcases aciV_one_tendsto_of_orthBlockDiag_pos hm c' s' rfl
    (fun j ↦ by dsimp [c', s']; linarith only [hc_unit (Fin.rev j)])
    (fun j ↦ neg_ne_zero.mpr (hs_ne (Fin.rev j)))
    (fun _ _ hij ↦ neg_lt_neg (hc_mono (Fin.rev_lt_rev.mpr hij)))
    (fun j ↦ neg_pos.mpr (hc_neg (Fin.rev j)))
    (by simpa using hv₀_norm) hv₀'_grade hv₀'_0 with ⟨v_star', hv_star'⟩
  refine ⟨P.symm v_star', ?_⟩
  have hseq : ∀ k, aciV A 1 v₀ k = P.symm (aciV A' 1 (P v₀) k) := fun k ↦ by
    rw [← aciV_neg_matrix A v₀ k, ← aciV_isometry_equiv P (-A) A' hB v₀ k, P.symm_apply_apply]
  exact ((P.symm.continuous.tendsto v_star').comp hv_star').congr fun k ↦ (hseq k).symm

end PositiveOrthogonalLimit

end Papers.arxiv_2209_14579
