/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen, Marjan Sheibani, "The
   g-Drazin invertibility in a Banach algebra", arXiv:2203.07568,
   https://arxiv.org/abs/2203.07568. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2203_07568.OperatorMatrices

/-!
# Counterexamples to Unamended Statements in `arXiv:2203.07568`

Machine-checked counterexamples on the complex Banach spaces $\ell^\infty(\mathbb{Z}, \mathbb{C})$
(`BoundedContinuousFunction ℤ ℂ`) and $\ell^\infty(\mathbb{N}, \mathbb{C})$
(`BoundedContinuousFunction ℕ ℂ`) demonstrating that the auxiliary g-Drazin hypotheses
$(a b)^{\pi} a \in \mathcal{A}^d$, $(BC)^{\pi} A \in \mathcal{L}(X)^d$, and
$A - A B (CB)^d C \in \mathcal{L}(X)^d$ added in `AdditiveProperties` and `OperatorMatrices`
cannot be omitted from the compiled statements of `Theorem 3.1`, `Corollary 3.2`, `Theorem 3.3`,
`Corollary 3.4`, `Theorem 4.1`, `Corollary 4.2`, `Theorem 4.3`, `Corollary 4.4`, `Theorem 4.5`,
and `Corollary 4.6` in `main.tex` (`arXiv:2203.07568v1`).

## Main declarations

* `Papers.arxiv_2203_07568.exists_counterexample_section_4_1_to_4_4`: concrete bounded operator
  blocks $(A, B, C, 0)$ over $X = \ell^\infty(\mathbb{Z}, \mathbb{C})$ and
  $Y = \ell^\infty(\mathbb{N}, \mathbb{C})$ (with $A$ the invertible bilateral right shift, $B$
  zero-extension, and $C$ restriction to $\mathbb{N}$) satisfying all unamended hypotheses of
  Theorems 4.1 and 4.3 and Corollaries 4.2 and 4.4 while
  $\begin{pmatrix} A & B \\ C & 0 \end{pmatrix}$ is not g-Drazin invertible.
* `Papers.arxiv_2203_07568.exists_counterexample_theorem_3_1_and_3_3`: Banach-algebra elements
  $a, b \in \mathcal{L}(X \times Y)$ satisfying all unamended hypotheses of Theorems 3.1 and 3.3
  while $a + b$ is not g-Drazin invertible.
* `Papers.arxiv_2203_07568.exists_counterexample_corollary_3_2_and_3_4`: opposite-algebra
  elements $a, b \in \mathcal{L}(X \times Y)^{\mathrm{op}}$ satisfying all unamended hypotheses of
  Corollaries 3.2 and 3.4 while $a + b$ is not g-Drazin invertible.
* `Papers.arxiv_2203_07568.exists_counterexample_theorem_4_5_and_corollary_4_6`: concrete bounded
  operator blocks $(A, B, C, 0)$ satisfying all unamended hypotheses of Theorem 4.5 and
  Corollary 4.6 while $\begin{pmatrix} A & B \\ C & 0 \end{pmatrix}$ is not g-Drazin invertible.
-/

@[expose] public section

namespace Papers.arxiv_2203_07568

open Filter MulOpposite Topology

section Counterexamples

/-- Complex Banach space $\ell^\infty(\mathbb{Z}, \mathbb{C})$ of bounded bilateral sequences. -/
abbrev BiSeqBanach := BoundedContinuousFunction ℤ ℂ

/-- Complex Banach space $\ell^\infty(\mathbb{N}, \mathbb{C})$ of bounded one-sided sequences. -/
abbrev SeqBanach := BoundedContinuousFunction ℕ ℂ

private noncomputable def shiftRight : BiSeqBanach →L[ℂ] BiSeqBanach :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        BoundedContinuousFunction.mkOfBound
          ⟨fun k : ℤ ↦ x (k - 1), continuous_of_discreteTopology⟩ (2 * ‖x‖) fun k m ↦ by
            have h1 : ‖x (k - 1)‖ ≤ ‖x‖ := x.norm_coe_le_norm (k - 1)
            have h2 : ‖x (m - 1)‖ ≤ ‖x‖ := x.norm_coe_le_norm (m - 1)
            simpa [dist_eq_norm] using (norm_sub_le (x (k - 1)) (x (m - 1))).trans (by linarith)
      map_add' := fun x y ↦ by ext k; simp
      map_smul' := fun c x ↦ by ext k; simp }
    1 fun x ↦ by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg x)]
      intro k
      exact x.norm_coe_le_norm (k - 1)

private noncomputable def shiftLeft : BiSeqBanach →L[ℂ] BiSeqBanach :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        BoundedContinuousFunction.mkOfBound
          ⟨fun k : ℤ ↦ x (k + 1), continuous_of_discreteTopology⟩ (2 * ‖x‖) fun k m ↦ by
            have h1 : ‖x (k + 1)‖ ≤ ‖x‖ := x.norm_coe_le_norm (k + 1)
            have h2 : ‖x (m + 1)‖ ≤ ‖x‖ := x.norm_coe_le_norm (m + 1)
            simpa [dist_eq_norm] using (norm_sub_le (x (k + 1)) (x (m + 1))).trans (by linarith)
      map_add' := fun x y ↦ by ext k; simp
      map_smul' := fun c x ↦ by ext k; simp }
    1 fun x ↦ by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg x)]
      intro k
      exact x.norm_coe_le_norm (k + 1)

private lemma shiftRight_apply (x : BiSeqBanach) (k : ℤ) : shiftRight x k = x (k - 1) := rfl

private lemma shiftLeft_apply (x : BiSeqBanach) (k : ℤ) : shiftLeft x k = x (k + 1) := rfl

private lemma isGDrazinInvertible_shiftRight : IsGDrazinInvertible shiftRight := by
  refine ⟨shiftLeft, ?_, ?_, ?_⟩
  · ext x k; simp [shiftRight_apply, shiftLeft_apply]
  · ext x k; simp [shiftRight_apply, shiftLeft_apply]
  · have hsub : shiftRight - shiftRight ^ 2 * shiftLeft = 0 := by
      ext x k
      simp [sq, shiftRight_apply, shiftLeft_apply]
    rw [hsub]
    exact IsNilpotent.isQuasinilpotent ⟨1, by simp⟩

private noncomputable def extNat : SeqBanach →L[ℂ] BiSeqBanach :=
  LinearMap.mkContinuous
    { toFun := fun y ↦
        BoundedContinuousFunction.mkOfBound
          ⟨fun k : ℤ ↦ if 0 ≤ k then y k.toNat else 0, continuous_of_discreteTopology⟩
          (2 * ‖y‖) fun k m ↦ by
            have hle : ∀ j : ℤ, ‖if 0 ≤ j then y j.toNat else 0‖ ≤ ‖y‖ := fun j ↦ by
              split_ifs
              · exact y.norm_coe_le_norm j.toNat
              · simp
            simpa [dist_eq_norm] using
              (norm_sub_le (if 0 ≤ k then y k.toNat else 0)
                (if 0 ≤ m then y m.toNat else 0)).trans (by linarith [hle k, hle m])
      map_add' := fun y₁ y₂ ↦ by ext k; simp; split_ifs <;> simp
      map_smul' := fun c y ↦ by ext k; simp }
    1 fun y ↦ by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg y)]
      intro k
      change ‖if 0 ≤ k then y k.toNat else 0‖ ≤ ‖y‖
      split_ifs
      · exact y.norm_coe_le_norm k.toNat
      · simp

private noncomputable def restNat : BiSeqBanach →L[ℂ] SeqBanach :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        BoundedContinuousFunction.mkOfBound
          ⟨fun n : ℕ ↦ x (n : ℤ), continuous_of_discreteTopology⟩ (2 * ‖x‖) fun n m ↦ by
            have h1 : ‖x (n : ℤ)‖ ≤ ‖x‖ := x.norm_coe_le_norm (n : ℤ)
            have h2 : ‖x (m : ℤ)‖ ≤ ‖x‖ := x.norm_coe_le_norm (m : ℤ)
            simpa [dist_eq_norm] using (norm_sub_le (x (n : ℤ)) (x (m : ℤ))).trans (by linarith)
      map_add' := fun x₁ x₂ ↦ by ext n; simp
      map_smul' := fun c x ↦ by ext n; simp }
    1 fun x ↦ by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg x)]
      intro n
      exact x.norm_coe_le_norm (n : ℤ)

private lemma extNat_apply (y : SeqBanach) (k : ℤ) :
    extNat y k = if 0 ≤ k then y k.toNat else 0 := rfl

private lemma restNat_apply (x : BiSeqBanach) (n : ℕ) : restNat x n = x (n : ℤ) := rfl

private lemma restNat_comp_extNat : restNat.comp extNat = 1 := by
  ext y n
  simp [restNat_apply, extNat_apply]

private lemma extNat_restNat_idem : IsIdempotentElem (extNat.comp restNat) := by
  rw [IsIdempotentElem]
  ext x k
  simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, extNat_apply, restNat_apply]
  split_ifs with hk1 hk2
  · simp [Int.toNat_of_nonneg hk1]
  · exfalso; omega
  · rfl

private lemma shiftRight_ext_rest_fix (x : BiSeqBanach) :
    (extNat.comp restNat) (shiftRight ((extNat.comp restNat) x)) =
      shiftRight ((extNat.comp restNat) x) := by
  ext k
  simp only [ContinuousLinearMap.comp_apply, extNat_apply, restNat_apply, shiftRight_apply]
  by_cases hk : 0 ≤ k
  · have heq : (k.toNat : ℤ) - 1 = k - 1 := by omega
    simp only [hk, ↓reduceIte, heq]
  · have hk1 : ¬ 0 ≤ k - 1 := by omega
    simp only [hk, hk1, ↓reduceIte]

private lemma extNat_restNat_p_shift_ext :
    (gDrazinSpectralIdempotent (extNat.comp restNat)).comp (shiftRight.comp extNat) = 0 := by
  ext y k
  simp only [gDrazinSpectralIdempotent_def, extNat_restNat_idem.gDrazinInverse_eq_self,
    extNat_restNat_idem.eq, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self,
    zero_apply, sub_eq_zero]
  have h1 : extNat y = (extNat.comp restNat) (extNat y) := by
    change extNat y = extNat ((restNat.comp extNat) y)
    rw [restNat_comp_extNat]
    rfl
  conv_lhs => rw [h1]
  exact (congrArg (· k) (shiftRight_ext_rest_fix (extNat y))).symm

private lemma not_isGDrazinInvertible_shiftM :
    ¬ IsGDrazinInvertible
        (blockOpMatrix shiftRight extNat restNat (0 : SeqBanach →L[ℂ] SeqBanach)) := by
  intro hM
  rw [← ContinuousLinearMap.isGeneralizedDrazinInvertible_iff_isGDrazinInvertible] at hM
  obtain ⟨ε, hε, hinj⟩ := hM.exists_injective_smul_sub
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by positivity : 0 < ε)
  let n : ℕ := max 2 m
  have hn2 : 2 ≤ n := le_max_left 2 m
  let r : ℝ := ((n : ℝ) + 1)⁻¹
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 3 := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ n + 1)
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hn3
    linarith
  let q : ℝ := r / (1 - r ^ 2)
  have hden_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hq_nonneg : 0 ≤ q := div_nonneg hr_pos.le hden_pos.le
  have hq_le : q ≤ 3 / 8 := by
    rw [div_le_iff₀ hden_pos]
    nlinarith
  let c : ℂ := (r : ℂ)
  let cq : ℂ := (q : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hden_c_ne : (1 : ℂ) - c ^ 2 ≠ 0 := by
    have hcast : (1 : ℂ) - c ^ 2 = (((1 - r ^ 2 : ℝ) : ℂ)) := by dsimp [c]; push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
  let xFun : ℤ → ℂ := fun k ↦
    if 0 ≤ k then (-cq) ^ (k.toNat + 1) else c ^ ((-k - 1).toNat)
  have hx_bound : ∀ k : ℤ, ‖xFun k‖ ≤ 1 := fun k ↦ by
    dsimp [xFun]
    split_ifs with hk
    · rw [norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hq_nonneg]
      exact pow_le_one₀ hq_nonneg (by linarith)
    · rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact pow_le_one₀ hr_pos.le (by linarith)
  let x : BiSeqBanach :=
    BoundedContinuousFunction.mkOfBound ⟨xFun, continuous_of_discreteTopology⟩ 2 fun k m' ↦ by
      simpa [dist_eq_norm] using
        (norm_sub_le (xFun k) (xFun m')).trans (by linarith [hx_bound k, hx_bound m'])
  let yFun : ℕ → ℂ := fun j ↦ c⁻¹ * x (j : ℤ)
  have hy_bound : ∀ j : ℕ, ‖yFun j‖ ≤ 3 := fun j ↦ by
    dsimp [yFun]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hxj : ‖x (j : ℤ)‖ ≤ q := by
      have hxj_eq : xFun (j : ℤ) = (-cq) ^ (j + 1) := by simp [xFun]
      change ‖xFun (j : ℤ)‖ ≤ q
      rw [hxj_eq, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hq_nonneg, pow_succ]
      have hpow : q ^ j ≤ 1 := pow_le_one₀ hq_nonneg (by linarith)
      nlinarith
    have hinv_q : r⁻¹ * q = (1 - r ^ 2)⁻¹ := by
      dsimp [q]
      field_simp [hr_pos.ne', hden_pos.ne']
    have hinv_le : (1 - r ^ 2)⁻¹ ≤ 3 := by
      rw [inv_le_comm₀ hden_pos (by norm_num)]
      nlinarith
    calc r⁻¹ * ‖x (j : ℤ)‖ ≤ r⁻¹ * q := mul_le_mul_of_nonneg_left hxj (inv_nonneg.mpr hr_pos.le)
      _ = (1 - r ^ 2)⁻¹ := hinv_q
      _ ≤ 3 := hinv_le
  let y : SeqBanach :=
    BoundedContinuousFunction.mkOfBound ⟨yFun, continuous_of_discreteTopology⟩ 6 fun j₁ j₂ ↦ by
      simpa [dist_eq_norm] using
        (norm_sub_le (yFun j₁) (yFun j₂)).trans (by linarith [hy_bound j₁, hy_bound j₂])
  let v : BiSeqBanach × SeqBanach := (x, y)
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hxneg1 : x (-1) = 0 := congrArg (fun p : BiSeqBanach × SeqBanach ↦ p.1 (-1)) h0
    change xFun (-1) = 0 at hxneg1
    simp [xFun] at hxneg1
  have hcq_def : cq = c * (1 - c ^ 2)⁻¹ := by
    dsimp [cq, q, c]
    push_cast
    rw [div_eq_mul_inv]
  have hMv :
      blockOpMatrix shiftRight extNat restNat (0 : SeqBanach →L[ℂ] SeqBanach) v = c • v := by
    refine Prod.ext ?_ ?_
    · ext k
      simp only [v, blockOpMatrix_apply, add_apply, shiftRight_apply, extNat_apply]
      change xFun (k - 1) + (if 0 ≤ k then yFun k.toNat else 0) = c * xFun k
      by_cases hk : 0 ≤ k
      · rw [ite_eq_left_iff.mpr (by omega)]
        rcases eq_or_lt_of_le hk with rfl | hk_pos
        · have hneg1 : xFun (-1) = 1 := by simp [xFun]
          have h0 : xFun 0 = -cq := by simp [xFun]
          have hy0 : yFun 0 = c⁻¹ * (-cq) := by simp [yFun, x, h0]
          rw [show (0 : ℤ) - 1 = -1 from rfl, hneg1, Int.toNat_zero, hy0, h0, hcq_def]
          field_simp [hc_ne, hden_c_ne]
          ring
        · have hk1_nonneg : 0 ≤ k - 1 := by omega
          have htoNat : k.toNat = (k - 1).toNat + 1 := by omega
          have hkm1 : xFun (k - 1) = (-cq) ^ ((k - 1).toNat + 1) := by
            dsimp [xFun]; rw [ite_eq_left_iff.mpr (by omega)]
          have hxk : xFun k = (-cq) ^ ((k - 1).toNat + 2) := by
            dsimp [xFun]; rw [ite_eq_left_iff.mpr (by omega), htoNat]
          have hyk : yFun k.toNat = c⁻¹ * xFun k := by
            dsimp [yFun, x]
            rw [Int.ofNat_toNat, max_eq_left hk]
          rw [hyk, hkm1, hxk, pow_succ (-cq) ((k - 1).toNat + 1), hcq_def]
          field_simp [hc_ne, hden_c_ne]
          ring
      · rw [ite_eq_right_iff.mpr (by omega)]
        have hk1_neg : ¬ 0 ≤ k - 1 := by omega
        have htoNat : (-k - 1).toNat + 1 = (-(k - 1) - 1).toNat := by omega
        have hkm1 : xFun (k - 1) = c ^ ((-(k - 1) - 1).toNat) := by
          dsimp [xFun]; rw [ite_eq_right_iff.mpr (by omega)]
        have hxk : xFun k = c ^ ((-k - 1).toNat) := by
          dsimp [xFun]; rw [ite_eq_right_iff.mpr (by omega)]
        rw [hkm1, hxk, ← htoNat, pow_succ', add_zero]
    · ext j
      simp only [v, blockOpMatrix_apply, restNat_apply, zero_apply, add_zero]
      change x (j : ℤ) = c * (c⁻¹ * x (j : ℤ))
      rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  have hc_norm_pos : 0 < ‖c‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr_pos
  have hc_norm_lt : ‖c‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hnm : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (le_max_right 2 m)
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hnm
    have hm' : ((m : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hm
    linarith
  have hker :
      (c • (1 : (BiSeqBanach × SeqBanach) →L[ℂ] (BiSeqBanach × SeqBanach)) -
        blockOpMatrix shiftRight extNat restNat (0 : SeqBanach →L[ℂ] SeqBanach)) v = 0 := by
    simp [hMv]
  exact hv_ne (hinj c hc_norm_pos hc_norm_lt (hker.trans (map_zero _).symm))

/-- Concrete block operators $(A, B, C, 0)$ over $X = \ell^\infty(\mathbb{Z}, \mathbb{C})$ and
$Y = \ell^\infty(\mathbb{N}, \mathbb{C})$ satisfying all unamended hypotheses of Theorems 4.1
and 4.3 and Corollaries 4.2 and 4.4 while $M = \begin{pmatrix} A & B \\ C & 0 \end{pmatrix}$ is
not g-Drazin invertible. -/
theorem exists_counterexample_section_4_1_to_4_4 :
    ∃ (A : BiSeqBanach →L[ℂ] BiSeqBanach) (B : SeqBanach →L[ℂ] BiSeqBanach)
      (C : BiSeqBanach →L[ℂ] SeqBanach) (D : SeqBanach →L[ℂ] SeqBanach),
      IsGDrazinInvertible A ∧
      IsGDrazinInvertible D ∧
      IsGDrazinInvertible (B.comp C) ∧
      (gDrazinSpectralIdempotent (B.comp C)).comp (A.comp ((B.comp C).comp A)) = 0 ∧
      (gDrazinSpectralIdempotent (B.comp C)).comp (A.comp ((B.comp C).comp B)) = 0 ∧
      gDrazinSpectralIdempotent (B.comp C) * A * gDrazinInverse (B.comp C) = 0 ∧
      (gDrazinSpectralIdempotent (B.comp C)).comp ((B.comp C).comp A) = 0 ∧
      (gDrazinSpectralIdempotent (B.comp C)).comp ((B.comp C).comp B) = 0 ∧
      D.comp (C.comp A) = 0 ∧
      D.comp (C.comp B) = 0 ∧
      B.comp (D.comp C) = 0 ∧
      B.comp (D ^ 2) = 0 ∧
      ¬ IsGDrazinInvertible (blockOpMatrix A B C D) := by
  have hBCp_B : (gDrazinSpectralIdempotent (extNat.comp restNat)).comp extNat = 0 := by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    have h1 : (extNat.comp restNat) (extNat y) = extNat y := by
      change extNat ((restNat.comp extNat) y) = extNat y
      rw [restNat_comp_extNat]
      rfl
    simp [gDrazinSpectralIdempotent_def, extNat_restNat_idem.gDrazinInverse_eq_self, h1]
  refine ⟨shiftRight, extNat, restNat, 0,
    isGDrazinInvertible_shiftRight,
    isGDrazinInvertible_zero, extNat_restNat_idem.isGDrazinInvertible, ?_, ?_, ?_, ?_, ?_,
    by simp, by simp, by simp, by simp, not_isGDrazinInvertible_shiftM⟩
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    simpa using congrArg (· (restNat (shiftRight x))) extNat_restNat_p_shift_ext
  · refine ContinuousLinearMap.ext fun y ↦ ?_
    simpa using congrArg (· (restNat (extNat y))) extNat_restNat_p_shift_ext
  · rw [extNat_restNat_idem.gDrazinInverse_eq_self]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simpa [ContinuousLinearMap.mul_def] using congrArg (· (restNat x)) extNat_restNat_p_shift_ext
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    simpa using congrArg (· (restNat (shiftRight x))) hBCp_B
  · refine ContinuousLinearMap.ext fun y ↦ ?_
    simpa using congrArg (· (restNat (extNat y))) hBCp_B

/-- Banach-algebra elements $a, b \in \mathcal{L}(X \times Y)$ satisfying all unamended hypotheses
of Theorems 3.1 and 3.3 while $a + b$ is not g-Drazin invertible. -/
theorem exists_counterexample_theorem_3_1_and_3_3 :
    ∃ (a b : (BiSeqBanach × SeqBanach) →L[ℂ] (BiSeqBanach × SeqBanach)),
      IsGDrazinInvertible a ∧
      IsGDrazinInvertible b ∧
      IsGDrazinInvertible (a * b) ∧
      a * b ^ 2 = 0 ∧
      gDrazinSpectralIdempotent (a * b) * a * gDrazinInverse (a * b) = 0 ∧
      gDrazinSpectralIdempotent (a * b) * (a * b * a) = 0 ∧
      gDrazinSpectralIdempotent (a * b) * (a ^ 2 * b * a) = 0 ∧
      ¬ IsGDrazinInvertible (a + b) := by
  let a : (BiSeqBanach × SeqBanach) →L[ℂ] (BiSeqBanach × SeqBanach) :=
    blockOpMatrix shiftRight extNat 0 0
  let b : (BiSeqBanach × SeqBanach) →L[ℂ] (BiSeqBanach × SeqBanach) :=
    blockOpMatrix 0 0 restNat 0
  let p₁ : (BiSeqBanach × SeqBanach) →L[ℂ] (BiSeqBanach × SeqBanach) :=
    blockOpMatrix 1 0 0 0
  let aDiag : (BiSeqBanach × SeqBanach) →L[ℂ] (BiSeqBanach × SeqBanach) :=
    blockOpMatrix shiftRight 0 0 0
  let aDiagInv : (BiSeqBanach × SeqBanach) →L[ℂ] (BiSeqBanach × SeqBanach) :=
    blockOpMatrix shiftLeft 0 0 0
  have ha_inv : IsGDrazinInvertible a := by
    have hp₁ : IsIdempotentElem p₁ := by
      rw [IsIdempotentElem]
      refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_ <;>
        simp [p₁, blockOpMatrix_apply]
    have hp₁_a : p₁ * a * p₁ = aDiag := by
      refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_ <;>
        simp [p₁, a, aDiag, blockOpMatrix_apply]
    have h1p₁_a_1p₁ : (1 - p₁) * a * (1 - p₁) = 0 := by
      refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_ <;>
        simp [p₁, a, blockOpMatrix_apply]
    have h1p₁_a_p₁ : (1 - p₁) * a * p₁ = 0 := by
      refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_ <;>
        simp [p₁, a, blockOpMatrix_apply]
    refine isGDrazinInvertible_of_idempotent_one_sub_mul_eq_zero hp₁ h1p₁_a_p₁ ?_ ?_
    · rw [hp₁_a]
      refine isGDrazinInvertible_of_idempotent_one_sub_mul_eq_zero hp₁
        (by refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_ <;>
              simp [p₁, aDiag, blockOpMatrix_apply]) ?_ ?_
      · have hcorner : p₁ * aDiag * p₁ = aDiag := by
          refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_ <;>
            simp [p₁, aDiag, blockOpMatrix_apply]
        rw [hcorner]
        refine ⟨aDiagInv, ?_, ?_, ?_⟩
        · refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_
          · ext k; simp [aDiag, aDiagInv, blockOpMatrix_apply, shiftRight_apply, shiftLeft_apply]
          · simp [aDiag, aDiagInv, blockOpMatrix_apply]
        · refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_
          · ext k; simp [aDiag, aDiagInv, blockOpMatrix_apply, shiftRight_apply, shiftLeft_apply]
          · simp [aDiag, aDiagInv, blockOpMatrix_apply]
        · have hsub : aDiag - aDiag ^ 2 * aDiagInv = 0 := by
            refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_
            · ext k
              simp [sq, aDiag, aDiagInv, blockOpMatrix_apply, shiftRight_apply, shiftLeft_apply]
            · simp [sq, aDiag, aDiagInv, blockOpMatrix_apply]
          rw [hsub]
          exact IsNilpotent.isQuasinilpotent ⟨1, by simp⟩
      · have hzero : (1 - p₁) * aDiag * (1 - p₁) = 0 := by
          refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_ <;>
            simp [p₁, aDiag, blockOpMatrix_apply]
        rw [hzero]
        exact isGDrazinInvertible_zero
    · rw [h1p₁_a_1p₁]
      exact isGDrazinInvertible_zero
  have hb2 : b ^ 2 = 0 := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_ <;>
      simp [b, sq, blockOpMatrix_apply]
  have hab_idem : IsIdempotentElem (a * b) := by
    rw [IsIdempotentElem]
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_
    · simp only [mul_apply_eq_comp, a, b, blockOpMatrix_apply, zero_apply, map_zero, add_zero,
        zero_add]
      exact congrArg (· x) extNat_restNat_idem.eq
    · simp [a, b, blockOpMatrix_apply]
  have hab_inv : IsGDrazinInvertible (a * b) := hab_idem.isGDrazinInvertible
  have habd : gDrazinInverse (a * b) = a * b := hab_idem.gDrazinInverse_eq_self
  have habp_a_ab : gDrazinSpectralIdempotent (a * b) * a * (a * b) = 0 := by
    rw [gDrazinSpectralIdempotent_def, habd]
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_
    · have hfix : extNat (restNat (shiftRight (extNat (restNat x)))) =
          shiftRight (extNat (restNat x)) := shiftRight_ext_rest_fix x
      simp [a, b, blockOpMatrix_apply, hfix]
    · simp [a, b, blockOpMatrix_apply]
  have hab_eq_M :
      a + b = blockOpMatrix shiftRight extNat restNat (0 : SeqBanach →L[ℂ] SeqBanach) := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_ <;>
      simp [a, b, blockOpMatrix_apply]
  refine ⟨a, b,
    ha_inv,
    ⟨0, (IsNilpotent.isQuasinilpotent ⟨2, hb2⟩).isGDrazinInverseOf_zero⟩,
    hab_inv, by rw [hb2, mul_zero], ?_, ?_, ?_, ?_⟩
  · rw [habd]; exact habp_a_ab
  · calc gDrazinSpectralIdempotent (a * b) * (a * b * a)
        = (gDrazinSpectralIdempotent (a * b) * (a * b)) * a := by simp only [mul_assoc]
      _ = (gDrazinSpectralIdempotent (a * b) * gDrazinInverse (a * b)) * a := by rw [habd]
      _ = 0 * a := by rw [gDrazinSpectralIdempotent_mul_gDrazinInverse]
      _ = 0 := zero_mul a
  · calc gDrazinSpectralIdempotent (a * b) * (a ^ 2 * b * a)
        = (gDrazinSpectralIdempotent (a * b) * (a * (a * b))) * a := by
            simp only [sq, mul_assoc]
      _ = ((gDrazinSpectralIdempotent (a * b) * a) * (a * b)) * a := by
            simp only [mul_assoc]
      _ = 0 * a := by rw [habp_a_ab]
      _ = 0 := zero_mul a
  · rw [hab_eq_M]; exact not_isGDrazinInvertible_shiftM

/-- Opposite-algebra elements $a, b \in \mathcal{L}(X \times Y)^{\mathrm{op}}$ satisfying all
unamended hypotheses of Corollaries 3.2 and 3.4 while $a + b$ is not g-Drazin invertible. -/
theorem exists_counterexample_corollary_3_2_and_3_4 :
    ∃ (a b : ((BiSeqBanach × SeqBanach) →L[ℂ] (BiSeqBanach × SeqBanach))ᵐᵒᵖ),
      IsGDrazinInvertible a ∧
      IsGDrazinInvertible b ∧
      IsGDrazinInvertible (a * b) ∧
      a ^ 2 * b = 0 ∧
      gDrazinInverse (a * b) * b * gDrazinSpectralIdempotent (a * b) = 0 ∧
      b * a * b * gDrazinSpectralIdempotent (a * b) = 0 ∧
      b * a * b ^ 2 * gDrazinSpectralIdempotent (a * b) = 0 ∧
      ¬ IsGDrazinInvertible (a + b) := by
  obtain ⟨a₀, b₀, ha₀, hb₀, hab₀, hab2₀, habpabd₀, habpaba₀, habpa2ba₀, hnot₀⟩ :=
    exists_counterexample_theorem_3_1_and_3_3
  refine ⟨op b₀, op a₀,
    MulOpposite.isGDrazinInvertible_op_iff.mpr hb₀,
    MulOpposite.isGDrazinInvertible_op_iff.mpr ha₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← op_mul]; exact MulOpposite.isGDrazinInvertible_op_iff.mpr hab₀
  · rw [← op_pow, ← op_mul, hab2₀, op_zero]
  · rw [← op_mul, MulOpposite.gDrazinInverse_op, MulOpposite.gDrazinSpectralIdempotent_op,
      ← op_mul, ← op_mul]
    simp only [mul_assoc] at habpabd₀ ⊢
    rw [habpabd₀, op_zero]
  · rw [← op_mul, ← op_mul, ← op_mul, MulOpposite.gDrazinSpectralIdempotent_op, ← op_mul]
    simp only [mul_assoc] at habpaba₀ ⊢
    rw [habpaba₀, op_zero]
  · rw [← op_mul, ← op_pow, ← op_mul, ← op_mul, MulOpposite.gDrazinSpectralIdempotent_op, ← op_mul]
    simp only [mul_assoc] at habpa2ba₀ ⊢
    rw [habpa2ba₀, op_zero]
  · rw [← op_add, add_comm]
    exact fun h ↦ hnot₀ (MulOpposite.isGDrazinInvertible_op_iff.mp h)

/-- Concrete block operators $(A, B, C, 0)$ over $X = \ell^\infty(\mathbb{Z}, \mathbb{C})$ and
$Y = \ell^\infty(\mathbb{N}, \mathbb{C})$ satisfying all unamended hypotheses of Theorem 4.5
and Corollary 4.6 while $M = \begin{pmatrix} A & B \\ C & 0 \end{pmatrix}$ is not g-Drazin
invertible. -/
theorem exists_counterexample_theorem_4_5_and_corollary_4_6 :
    ∃ (A : BiSeqBanach →L[ℂ] BiSeqBanach) (B : SeqBanach →L[ℂ] BiSeqBanach)
      (C : BiSeqBanach →L[ℂ] SeqBanach) (D : SeqBanach →L[ℂ] SeqBanach),
      IsGDrazinInvertible A ∧
      IsGDrazinInvertible D ∧
      IsGDrazinInvertible (B.comp C) ∧
      (gDrazinSpectralIdempotent (C.comp B)).comp (C.comp (A.comp (B.comp C))) = 0 ∧
      A.comp ((gDrazinSpectralIdempotent (B.comp C)).comp (A.comp (B.comp C))) = 0 ∧
      A.comp (B.comp D) = 0 ∧
      C.comp (B.comp D) = 0 ∧
      B.comp (D.comp C) = 0 ∧
      B.comp (D ^ 2) = 0 ∧
      ¬ IsGDrazinInvertible (blockOpMatrix A B C D) := by
  have hBCp_ABC :
      (gDrazinSpectralIdempotent (extNat.comp restNat)).comp
        (shiftRight.comp (extNat.comp restNat)) = 0 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simpa using congrArg (· (restNat x)) extNat_restNat_p_shift_ext
  refine ⟨shiftRight, extNat, restNat, 0,
    isGDrazinInvertible_shiftRight,
    isGDrazinInvertible_zero, extNat_restNat_idem.isGDrazinInvertible, ?_, ?_,
    by simp, by simp, by simp, by simp, not_isGDrazinInvertible_shiftM⟩
  · rw [restNat_comp_extNat, gDrazinSpectralIdempotent_def, gDrazinInverse_one, mul_one, sub_self,
      ContinuousLinearMap.zero_comp]
  · rw [hBCp_ABC, ContinuousLinearMap.comp_zero]

end Counterexamples

end Papers.arxiv_2203_07568
