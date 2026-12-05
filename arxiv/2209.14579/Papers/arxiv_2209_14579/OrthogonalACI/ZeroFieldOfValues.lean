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
# Orthogonal $\mathrm{ACI}(1)$ When $0 \in F(A)$ and Non-Minimal-Grade Counterexample

Formalization of Lemma 4.9 (, lines 920–952) and Example 4.10
(lines 969–979) from Section 4.3 of `arXiv:2209.14579v1`:

- Vanishing asymptotic Rayleigh quotients $\alpha = \beta = 0$ when $0 \in F(A)$ and $v_0$ has
  nontrivial support across opposite-sign real parts.
- The $4 \times 4$ block-diagonal orthogonal counterexample
  $A = \mathrm{diag}(G_1, G_2)$ with $c_2 = -c_1$ and $v_0^{(1)} = v_0^{(2)}$, showing that
  limit vectors can have Krylov grade $d(A, v_*) = 4 > 2$ when $0 \in F(A)$ (Example 4.10).

All proofs run under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_14579.orth_zero_fieldOfValues_rayleigh_tendsto`: Lemma 4.9.
- `Papers.arxiv_2209_14579.orth_zero_fieldOfValues_example`: Example 4.10 (lines 969–979).

## Source correspondence

- `FabLieTic22_arXiv.tex` (`arXiv:2209.14579v1`), Section 4.3
  (, lines 910–980):
  - Lemma : `orth_zero_fieldOfValues_rayleigh_tendsto`.
  - Example 4.10 (lines 969–979): `orth_zero_fieldOfValues_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_14579

open Polynomial Matrix Filter
open scoped InnerProductSpace Topology

section ZeroFieldOfValues

/-- Vanishing asymptotic Rayleigh quotients $\alpha = \beta = 0$ when $0 \in F(A)$
(Lemma 4.9, ). -/
theorem orth_zero_fieldOfValues_rayleigh_tendsto {m : ℕ} (hm : 0 < m) (c s : Fin m → ℝ)
    (hasNegOne hasOne : Bool)
    (hc_unit : ∀ j, c j ^ 2 + s j ^ 2 = 1) (hs_ne : ∀ j, s j ≠ 0)
    (hc_mono : StrictMono c) (hc_Ioo : ∀ j, c j ∈ Set.Ioo (-1 : ℝ) 1)
    {v₀ : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v₀)
    (ℓ : Fin m) (hv₀_ℓ : orthBlockVec v₀ ℓ ≠ 0)
    (hzero_foV :
      (0 ≤ c ℓ ∧ ((∃ h0 : hasNegOne = true, orthBlockNegOne v₀ h0 ≠ 0) ∨
        (∃ j : Fin m, orthBlockVec v₀ j ≠ 0 ∧ c j ≤ 0))) ∨
      (c ℓ ≤ 0 ∧ ((∃ h1 : hasOne = true, orthBlockOne v₀ h1 ≠ 0) ∨
        (∃ j : Fin m, orthBlockVec v₀ j ≠ 0 ∧ 0 ≤ c j)))) :
    Filter.Tendsto (orthAlpha (orthBlockDiag c s hasNegOne hasOne) v₀) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (orthBeta (orthBlockDiag c s hasNegOne hasOne) v₀) Filter.atTop (𝓝 0) := by
  let _ := hm; let _ := hc_mono; let A := orthBlockDiag c s hasNegOne hasOne
  have hA := orthBlockDiag_mem_orthogonalGroup c s hasNegOne hasOne hc_unit
  rcases exists_tendsto_orthAlpha_orthBeta hA hv₀_norm hv₀_grade with
    ⟨α, hα, β, _, habs_eq, hα_lim, hβ_lim⟩
  have hα0 : α = 0 := by
    by_contra hα_ne
    have h1a2 : 0 < 1 - α ^ 2 := by nlinarith only [hα.1, hα.2]
    rcases abs_eq_abs.mp habs_eq with hαβ | hαβ
    · have hβ_lim' : Filter.Tendsto (orthBeta A v₀) Filter.atTop (𝓝 α) := hαβ ▸ hβ_lim
      rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
      · have hge0 : (∃ h1 : hasOne = true, orthBlockOne v₀ h1 ≠ 0) ∨
            (∃ j : Fin m, orthBlockVec v₀ j ≠ 0 ∧ 0 ≤ c j) := by
          rcases hzero_foV with ⟨hcℓ, _⟩ | ⟨_, h⟩
          · exact Or.inr ⟨ℓ, hv₀_ℓ, hcℓ⟩
          · exact h
        rcases hge0 with ⟨h1, hv₀_1⟩ | ⟨j, hv₀_j, hcj⟩
        · have h1pα : 0 < 1 + α := by linarith only [hα.1]
          have hlim : Filter.Tendsto (fun k ↦
              ((1 - orthBeta A v₀ k) * (1 - orthAlpha A v₀ k)) /
              ((1 + orthBeta A v₀ k) * (1 + orthAlpha A v₀ k))) Filter.atTop
              (𝓝 (((1 - α) * (1 - α)) / ((1 + α) * (1 + α)))) :=
            ((tendsto_const_nhds.sub hβ_lim').mul (tendsto_const_nhds.sub hα_lim)).div
              ((tendsto_const_nhds.add hβ_lim').mul (tendsto_const_nhds.add hα_lim))
              (mul_ne_zero h1pα.ne' h1pα.ne')
          have hζ_pos : ∀ k, 0 < ((1 - orthBeta A v₀ k) * (1 - orthAlpha A v₀ k)) /
              ((1 + orthBeta A v₀ k) * (1 + orthAlpha A v₀ k)) := fun k ↦ by
            have hbk := orthBeta_mem_Ioo hA hv₀_norm hv₀_grade k
            have hak := orthAlpha_mem_Ioo hA hv₀_norm hv₀_grade k
            exact div_pos (mul_pos (sub_pos.mpr hbk.2) (sub_pos.mpr hak.2))
              (mul_pos (by linarith only [hbk.1]) (by linarith only [hak.1]))
          have hle1 := lim_le_one_of_sq_mul_bounded
            (x := fun k ↦ orthBlockOne (aciV A 1 v₀ k) h1 ^ 2)
            (by rw [aciV_zero]; exact sq_pos_of_ne_zero hv₀_1) hζ_pos
            (fun k ↦ (orthBlock_norm_sq_le_of_norm_one
              (aciV_one_norm_eq_one A hv₀_norm hv₀_grade k)).2.2 h1)
            (fun k ↦ orthBlockOne_aciV_succ_norm_sq c s hc_unit hv₀_norm hv₀_grade k h1) hlim
          rw [div_le_one (mul_pos h1pα h1pα)] at hle1; nlinarith only [hle1, hα_neg]
        · have hle1 := lim_le_one_of_blockVec_nz c s hasNegOne hasOne hc_unit hs_ne hv₀_norm
            hv₀_grade hα hα hα_lim hβ_lim' j hv₀_j
          rw [blockMult_def] at hle1
          rw [← sq, sq_le_one_iff_abs_le_one, abs_div, abs_of_pos h1a2] at hle1
          have hnum : 0 < 1 + α ^ 2 - 2 * α * c j := by nlinarith only [hα_neg, hcj]
          rw [abs_of_pos hnum, div_le_one h1a2] at hle1; nlinarith only [hle1, hα_neg, hcj]
      · have hle0 : (∃ h0 : hasNegOne = true, orthBlockNegOne v₀ h0 ≠ 0) ∨
            (∃ j : Fin m, orthBlockVec v₀ j ≠ 0 ∧ c j ≤ 0) := by
          rcases hzero_foV with ⟨_, h⟩ | ⟨hcℓ, _⟩
          · exact h
          · exact Or.inr ⟨ℓ, hv₀_ℓ, hcℓ⟩
        rcases hle0 with ⟨h0, hv₀_0⟩ | ⟨j, hv₀_j, hcj⟩
        · have h1mα : 0 < 1 - α := sub_pos.mpr hα.2
          have hlim : Filter.Tendsto (fun k ↦
              ((1 + orthBeta A v₀ k) * (1 + orthAlpha A v₀ k)) /
              ((1 - orthBeta A v₀ k) * (1 - orthAlpha A v₀ k))) Filter.atTop
              (𝓝 (((1 + α) * (1 + α)) / ((1 - α) * (1 - α)))) :=
            ((tendsto_const_nhds.add hβ_lim').mul (tendsto_const_nhds.add hα_lim)).div
              ((tendsto_const_nhds.sub hβ_lim').mul (tendsto_const_nhds.sub hα_lim))
              (mul_ne_zero h1mα.ne' h1mα.ne')
          have hζ_pos : ∀ k, 0 < ((1 + orthBeta A v₀ k) * (1 + orthAlpha A v₀ k)) /
              ((1 - orthBeta A v₀ k) * (1 - orthAlpha A v₀ k)) := fun k ↦ by
            have hbk := orthBeta_mem_Ioo hA hv₀_norm hv₀_grade k
            have hak := orthAlpha_mem_Ioo hA hv₀_norm hv₀_grade k
            exact div_pos (mul_pos (by linarith only [hbk.1]) (by linarith only [hak.1]))
              (mul_pos (sub_pos.mpr hbk.2) (sub_pos.mpr hak.2))
          have hle1 := lim_le_one_of_sq_mul_bounded
            (x := fun k ↦ orthBlockNegOne (aciV A 1 v₀ k) h0 ^ 2)
            (by rw [aciV_zero]; exact sq_pos_of_ne_zero hv₀_0) hζ_pos
            (fun k ↦ (orthBlock_norm_sq_le_of_norm_one
              (aciV_one_norm_eq_one A hv₀_norm hv₀_grade k)).1 h0)
            (fun k ↦ orthBlockNegOne_aciV_succ_norm_sq c s hc_unit hv₀_norm hv₀_grade k h0) hlim
          rw [div_le_one (mul_pos h1mα h1mα)] at hle1; nlinarith only [hle1, hα_pos]
        · have hle1 := lim_le_one_of_blockVec_nz c s hasNegOne hasOne hc_unit hs_ne hv₀_norm
            hv₀_grade hα hα hα_lim hβ_lim' j hv₀_j
          rw [blockMult_def] at hle1
          rw [← sq, sq_le_one_iff_abs_le_one, abs_div, abs_of_pos h1a2] at hle1
          have hnum : 0 < 1 + α ^ 2 - 2 * α * c j := by nlinarith only [hα_pos, hcj]
          rw [abs_of_pos hnum, div_le_one h1a2] at hle1; nlinarith only [hle1, hα_pos, hcj]
    · have hβ_lim' : Filter.Tendsto (orthBeta A v₀) Filter.atTop (𝓝 (-α)) :=
        (by linarith only [hαβ] : β = -α) ▸ hβ_lim
      have hle1 := lim_le_one_of_blockVec_nz c s hasNegOne hasOne hc_unit hs_ne hv₀_norm
        hv₀_grade hα ⟨by linarith only [hα.2], by linarith only [hα.1]⟩ hα_lim hβ_lim' ℓ hv₀_ℓ
      have h1c2 : 0 < 1 - c ℓ ^ 2 := by nlinarith only [(hc_Ioo ℓ).1, (hc_Ioo ℓ).2]
      have hprod_eq : blockMult α (-α) (c ℓ) =
          ((1 - α ^ 2) ^ 2 + 4 * α ^ 2 * (1 - c ℓ ^ 2)) / (1 - α ^ 2) ^ 2 := by
        rw [blockMult_def]; field_simp [h1a2.ne']; ring
      rw [hprod_eq, div_le_one (sq_pos_of_pos h1a2)] at hle1
      have hpos4 : 0 < 4 * α ^ 2 * (1 - c ℓ ^ 2) :=
        mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hα_ne)) h1c2
      linarith only [hle1, hpos4]
  have hβ0 : β = 0 := by rw [hα0, abs_zero, eq_comm, abs_eq_zero] at habs_eq; exact habs_eq
  exact ⟨hα0 ▸ hα_lim, hβ0 ▸ hβ_lim⟩

end ZeroFieldOfValues

section Example410

private lemma orthBlockVec_aeval_eq {m : ℕ} (c s : Fin m → ℝ) (hasNegOne hasOne : Bool)
    (p : ℝ[X]) (v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) (j : Fin m) :
    orthBlockVec ((aeval (orthBlockDiag c s hasNegOne hasOne) p).toEuclideanLin v) j =
      (aeval (rotBlock2 (c j) (s j)) p).toEuclideanLin (orthBlockVec v j) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, LinearMap.add_apply]
    apply WithLp.ofLp_injective 2; ext r; simp only [orthBlockVec_def, PiLp.add_apply]
    exact congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp r) (congr_arg₂ (· + ·) ihp ihq)
  | monomial n a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      map_smul, LinearMap.smul_apply]
    have hpow : ∀ (k : ℕ) (w : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)),
        orthBlockVec ((orthBlockDiag c s hasNegOne hasOne ^ k).toEuclideanLin w) j =
        (rotBlock2 (c j) (s j) ^ k).toEuclideanLin (orthBlockVec w j) := fun k ↦ by
      induction k with
      | zero =>
        intro w; apply WithLp.ofLp_injective 2; ext r
        simp [orthBlockVec_def, toEuclideanLin, toLpLin_one]
      | succ k ihk =>
        intro w; rw [pow_succ, pow_succ]
        have hc1 : ((orthBlockDiag c s hasNegOne hasOne ^ k *
            orthBlockDiag c s hasNegOne hasOne).toEuclideanLin w) =
            (orthBlockDiag c s hasNegOne hasOne ^ k).toEuclideanLin
              ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin w) := by
          change ((orthBlockDiag c s hasNegOne hasOne ^ k *
            orthBlockDiag c s hasNegOne hasOne).toEuclideanLin w) =
            ((orthBlockDiag c s hasNegOne hasOne ^ k).toEuclideanLin.comp
              (orthBlockDiag c s hasNegOne hasOne).toEuclideanLin) w
          rw [← toLpLin_mul_same]
        have hc2 : ((rotBlock2 (c j) (s j) ^ k * rotBlock2 (c j) (s j)).toEuclideanLin
            (orthBlockVec w j)) =
            (rotBlock2 (c j) (s j) ^ k).toEuclideanLin
              ((rotBlock2 (c j) (s j)).toEuclideanLin (orthBlockVec w j)) := by
          change ((rotBlock2 (c j) (s j) ^ k * rotBlock2 (c j) (s j)).toEuclideanLin
            (orthBlockVec w j)) =
            ((rotBlock2 (c j) (s j) ^ k).toEuclideanLin.comp
              (rotBlock2 (c j) (s j)).toEuclideanLin) (orthBlockVec w j)
          rw [← toLpLin_mul_same]
        rw [hc1, hc2, ← orthBlockVec_toEuclideanLin]
        exact ihk ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin w)
    apply WithLp.ofLp_injective 2; ext r
    have hna := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * y.ofLp r) (hpow n v)
    simp only [orthBlockVec_def] at hna ⊢
    exact hna

private lemma rotBlock2_dvd_of_aeval_apply_eq_zero {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hs : s ≠ 0) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) {p : ℝ[X]}
    (hp : (aeval (rotBlock2 c s) p).toEuclideanLin y = 0) :
    X ^ 2 - C (2 * c) * X + 1 ∣ p := by
  let q : ℝ[X] := X ^ 2 - C (2 * c) * X + 1
  have hq_monic : q.Monic := by
    dsimp [q]; rw [sub_eq_add_neg, add_assoc]
    refine (Polynomial.monic_X_pow 2).add_of_left ?_
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [Polynomial.degree_neg]
      exact (Polynomial.degree_C_mul_X_le _).trans_lt (WithBot.coe_lt_coe.mpr (by decide : 1 < 2))
    · exact Polynomial.degree_one_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide : 0 < 2))
  have hq_deg : q.degree = (2 : WithBot ℕ) := by
    dsimp [q]; rw [sub_eq_add_neg, add_assoc, Polynomial.degree_add_eq_left_of_degree_lt]
    · exact Polynomial.degree_X_pow 2
    · rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [Polynomial.degree_neg]
        exact (Polynomial.degree_C_mul_X_le _).trans_lt (WithBot.coe_lt_coe.mpr (by decide : 1 < 2))
      · exact Polynomial.degree_one_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide : 0 < 2))
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hq_monic]
  let rem := p %ₘ q
  have hrem_deg : rem.degree < (2 : WithBot ℕ) := by
    rw [← hq_deg]; exact Polynomial.degree_modByMonic_lt p hq_monic
  have hrem_eq : rem = C (rem.coeff 1) * X + C (rem.coeff 0) := by
    ext k; rcases k with _ | _ | k
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hrem_deg (WithBot.coe_le_coe.mpr (by omega : 2 ≤ k + 2)))]
  have hq_ann : aeval (rotBlock2 c s) q = 0 := by
    simp only [q, map_add, map_sub, map_pow, map_mul, map_one, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [← smul_assoc, smul_eq_mul]
    exact rotBlock2_sq_sub_two_mul_add_one hcs
  have hrem_apply : (aeval (rotBlock2 c s) rem).toEuclideanLin y = 0 := by
    have hp' := congr_arg (fun f : ℝ[X] ↦ (aeval (rotBlock2 c s) f).toEuclideanLin y)
      (Polynomial.modByMonic_add_div p q)
    simp only [map_add, map_mul, hq_ann, zero_mul, add_zero, toEuclideanLin] at hp'
    exact hp'.trans hp
  rw [hrem_eq] at hrem_apply
  have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hrem_apply
  have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hrem_apply
  simp only [map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, toEuclideanLin, LinearMap.add_apply, toLpLin_apply,
    mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
    zero_ne_one, one_ne_zero, ↓reduceIte, rotBlock2_apply_zero_zero, rotBlock2_apply_zero_one,
    rotBlock2_apply_one_zero, rotBlock2_apply_one_one, PiLp.add_apply, smul_eq_mul,
    mul_one, mul_zero, PiLp.zero_apply] at h0 h1
  have hy_norm_pos : 0 < y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 := by
    by_contra hle; push Not at hle
    have hy0 : y.ofLp 0 = 0 := by nlinarith only [hle, sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1)]
    have hy1 : y.ofLp 1 = 0 := by nlinarith only [hle, sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1)]
    exact hy (WithLp.ofLp_injective 2 (by ext r; fin_cases r <;> assumption))
  have ha0 : rem.coeff 1 = 0 := by
    have hcomb : rem.coeff 1 * s * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) = 0 := by
      linear_combination y.ofLp 1 * h0 - y.ofLp 0 * h1
    rcases mul_eq_zero.mp hcomb with h | h
    · rcases mul_eq_zero.mp h with ha | hs0
      · exact ha
      · exact absurd hs0 hs
    · linarith only [h, hy_norm_pos]
  have hb0 : rem.coeff 0 = 0 := by
    have hcomb : rem.coeff 0 * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) = 0 := by
      linear_combination y.ofLp 0 * h0 + y.ofLp 1 * h1 -
        (c * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)) * ha0
    rcases mul_eq_zero.mp hcomb with hb | h
    · exact hb
    · linarith only [h, hy_norm_pos]
  change rem = 0
  rw [hrem_eq, ha0, hb0]; simp

/-- $4 \times 4$ non-minimal-grade counterexample when $0 \in F(A)$ (Example 4.10,
lines 969–979): for $A = \mathrm{diag}(G_1, G_2)$ with $c_1 \in (-1, 0)$, $c_2 = -c_1$,
and $v_0^{(1)} = v_0^{(2)}$, the $\mathrm{ACI}(1)$ iterates remain stationary at $v_k = v_0$
with Krylov grade $d(A, v_0) = 4$. -/
theorem orth_zero_fieldOfValues_example {c₁ s₁ s₂ : ℝ}
    (hc₁ : c₁ ∈ Set.Ioo (-1 : ℝ) 0)
    (hcs₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (hcs₂ : c₁ ^ 2 + s₂ ^ 2 = 1)
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    {v₀ : EuclideanSpace ℝ (OrthBlockIdx 2 false false)}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_eq : orthBlockVec v₀ 0 = orthBlockVec v₀ 1) :
    let A := orthBlockDiag ![c₁, -c₁] ![s₁, s₂] false false
    orthAlpha A v₀ 0 = 0 ∧
    (∀ k : ℕ, aciV A 1 v₀ k = v₀) ∧
    (∀ k : ℕ, aciW A 1 v₀ k = A.toEuclideanLin v₀) ∧
    Filter.Tendsto (aciV A 1 v₀) Filter.atTop (𝓝 v₀) ∧
    Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx 2 false false))) v₀ = 4 := by
  let _ := hc₁.1
  let A := orthBlockDiag ![c₁, -c₁] ![s₁, s₂] false false
  have hA : A ∈ Matrix.orthogonalGroup (OrthBlockIdx 2 false false) ℝ :=
    orthBlockDiag_mem_orthogonalGroup ![c₁, -c₁] ![s₁, s₂] false false fun j ↦ by
      fin_cases j <;> simp [hcs₁, hcs₂]
  have hATA : Aᵀ * A = 1 := by
    rw [Matrix.mem_orthogonalGroup_iff] at hA; exact mul_eq_one_comm.mp hA
  have hcomp : Aᵀ.toEuclideanLin (A.toEuclideanLin v₀) = v₀ := by
    change (Aᵀ.toEuclideanLin.comp A.toEuclideanLin) v₀ = v₀
    rw [← toLpLin_mul_same, hATA]; simp [toLpLin_one]
  have hα0 : orthAlpha A v₀ 0 = 0 := by
    rw [orthAlpha_def, aciV_zero, inner_orthBlockDiag_self]
    simp [Fin.sum_univ_two, hv₀_eq]
  have hw0 : aciW A 1 v₀ 0 = A.toEuclideanLin v₀ := by
    have hwt : aciWTilde A 1 v₀ 0 = A.toEuclideanLin v₀ := by
      rw [aciWTilde_def, aciV_zero]
      have hv0_ne : v₀ ≠ 0 := by intro h0; simp [h0] at hv₀_norm
      rw [A.arnoldiProj_one_eq_sub_rayleigh hv0_ne, real_inner_self_eq_norm_sq,
        hv₀_norm, one_pow, div_one]
      have : ⟪v₀, A.toEuclideanLin v₀⟫_ℝ = 0 := by simpa [orthAlpha_def, aciV_zero] using hα0
      rw [this, zero_smul, sub_zero]
    rw [aciW_def, hwt, norm_toEuclideanLin_of_orthogonal hA v₀, hv₀_norm, inv_one, one_smul]
  have hβ0 : orthBeta A v₀ 0 = 0 := by
    rw [orthBeta_eq_inner_transpose A v₀ 0, hw0, hcomp, real_inner_comm]
    simpa [orthAlpha_def, aciV_zero] using hα0
  have hv1 : aciV A 1 v₀ 1 = v₀ := by
    have hvt : aciVTilde A 1 v₀ 1 = v₀ := by
      rw [aciVTilde_succ, hw0]
      have hAv_ne : A.toEuclideanLin v₀ ≠ 0 := by
        intro h0; have := norm_toEuclideanLin_of_orthogonal hA v₀
        rw [h0, norm_zero, hv₀_norm] at this
        exact zero_ne_one this
      rw [Aᵀ.arnoldiProj_one_eq_sub_rayleigh hAv_ne, real_inner_self_eq_norm_sq,
        norm_toEuclideanLin_of_orthogonal hA v₀, hv₀_norm, one_pow, div_one]
      have hb : ⟪A.toEuclideanLin v₀, Aᵀ.toEuclideanLin (A.toEuclideanLin v₀)⟫_ℝ = 0 := by
        rw [← hw0, ← orthBeta_eq_inner_transpose A v₀ 0]; exact hβ0
      rw [hb, hcomp, zero_smul, sub_zero]
    rw [aciV_succ, hvt, hv₀_norm, inv_one, one_smul]
  have hstat : ∀ k : ℕ, aciV A 1 v₀ k = v₀ ∧ aciW A 1 v₀ k = A.toEuclideanLin v₀ := fun k ↦ by
    induction k with
    | zero => exact ⟨aciV_zero A 1 v₀, hw0⟩
    | succ k ih =>
      have hvk1 : aciV A 1 v₀ (k + 1) = v₀ := by
        rw [aciV_succ, aciVTilde_succ, ih.2]; simpa [aciV_succ, aciVTilde_succ, hw0] using hv1
      have hwk1 : aciW A 1 v₀ (k + 1) = A.toEuclideanLin v₀ := by
        rw [aciW_def, aciWTilde_def, hvk1]; simpa [aciW_def, aciWTilde_def, aciV_zero] using hw0
      exact ⟨hvk1, hwk1⟩
  have hgrade : Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx 2 false false))) v₀ = 4 := by
    refine le_antisymm ?_ ?_
    · calc Module.End.krylovGrade
            (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx 2 false false))) v₀
        _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (OrthBlockIdx 2 false false)) :=
            Module.End.krylovGrade_le_finrank _ _
        _ = 4 := by simp [finrank_euclideanSpace, Fintype.card_sum]
    · by_contra hlt; push Not at hlt
      rcases (Module.End.exists_monic_aeval_eq_zero_iff_krylovGrade_le
        (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx 2 false false)))
        v₀ 3).mpr (by omega) with ⟨p, hp_monic, hp_deg, hp_eval⟩
      rw [Matrix.aeval_toEuclideanLin_eq] at hp_eval
      have hy_ne : orthBlockVec v₀ 0 ≠ 0 := by
        intro h0; have hn := norm_sq_eq_sum_orthBlock v₀; rw [hv₀_norm, one_pow] at hn
        simp [Fin.sum_univ_two, ← hv₀_eq, h0] at hn
      have hp0 : (aeval (rotBlock2 c₁ s₁) p).toEuclideanLin (orthBlockVec v₀ 0) = 0 := by
        have h := congr_arg (fun z ↦ orthBlockVec z 0) hp_eval
        rw [orthBlockVec_aeval_eq] at h
        apply WithLp.ofLp_injective 2; ext r
        simpa [orthBlockVec_def] using congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp r) h
      have hp1 : (aeval (rotBlock2 (-c₁) s₂) p).toEuclideanLin (orthBlockVec v₀ 0) = 0 := by
        have h := congr_arg (fun z ↦ orthBlockVec z 1) hp_eval
        rw [orthBlockVec_aeval_eq, ← hv₀_eq] at h
        apply WithLp.ofLp_injective 2; ext r
        simpa [orthBlockVec_def] using congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp r) h
      rcases rotBlock2_dvd_of_aeval_apply_eq_zero hcs₁ hs₁ hy_ne hp0 with ⟨u, rfl⟩
      have hdvd2 := rotBlock2_dvd_of_aeval_apply_eq_zero
        (by linarith only [hcs₂] : (-c₁) ^ 2 + s₂ ^ 2 = 1) hs₂ hy_ne hp1
      let q₁ : ℝ[X] := X ^ 2 - C (2 * c₁) * X + 1
      let q₂ : ℝ[X] := X ^ 2 - C (2 * -c₁) * X + 1
      have hq_diff : q₁ = q₂ + C (-4 * c₁) * X := by
        dsimp [q₁, q₂]; simp only [map_neg, map_mul, map_ofNat]; ring
      have hdvd_mul : q₂ ∣ C (-4 * c₁) * (X * u) := by
        refine (dvd_add_right (dvd_mul_right q₂ u)).mp ?_
        change q₂ ∣ q₂ * u + C (-4 * c₁) * (X * u)
        have hmul : q₂ * u + C (-4 * c₁) * (X * u) = q₁ * u := by rw [hq_diff]; ring
        rw [hmul]; exact hdvd2
      have hdvd_Xu : q₂ ∣ X * u := by
        have hc_ne : (-4 * c₁ : ℝ) ≠ 0 := by linarith only [hc₁.2]
        rcases hdvd_mul with ⟨w, hw⟩
        refine ⟨C (-4 * c₁)⁻¹ * w, ?_⟩
        calc X * u = C (-4 * c₁)⁻¹ * (C (-4 * c₁) * (X * u)) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
          _ = q₂ * (C (-4 * c₁)⁻¹ * w) := by rw [hw]; ring
      have hdvd_u : q₂ ∣ u :=
        IsCoprime.dvd_of_dvd_mul_left ⟨1, -(X - C (2 * -c₁)), by dsimp [q₂]; ring⟩ hdvd_Xu
      have hu_ne : u ≠ 0 := right_ne_zero_of_mul hp_monic.ne_zero
      have hq1_ne : q₁ ≠ 0 := left_ne_zero_of_mul hp_monic.ne_zero
      have hdeg_q1 : q₁.natDegree = 2 := by dsimp [q₁]; compute_degree!
      have hdeg_q2 : q₂.natDegree = 2 := by dsimp [q₂]; compute_degree!
      have hdeg_le : 2 ≤ u.natDegree := hdeg_q2 ▸ Polynomial.natDegree_le_of_dvd hdvd_u hu_ne
      have hdeg_prod : (q₁ * u).natDegree = q₁.natDegree + u.natDegree :=
        Polynomial.natDegree_mul hq1_ne hu_ne
      rw [hp_deg] at hdeg_prod
      omega
  exact ⟨hα0, fun k ↦ (hstat k).1, fun k ↦ (hstat k).2,
    tendsto_const_nhds.congr (fun k ↦ ((hstat k).1).symm), hgrade⟩

end Example410

end Papers.arxiv_2209_14579
