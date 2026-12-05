module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Yaras, Peng Wang, Zhihui Zhu, Laura
   Balzano, Qing Qu, "Neural Collapse with Normalized Features: A Geometric Analysis over the
   Riemannian Manifold", arXiv:2209.09211 (v2), https://arxiv.org/abs/2209.09211. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09211.Defs
public import Papers.arxiv_2209_09211.SimplexETF

/-!
# Global Optimality of Neural Collapse (`arXiv:2209.09211v2`)

This module establishes the global optimality characterization for the normalized unconstrained
feature model (UFM) over the product of oblique manifolds under cross-entropy loss, showing under
standard Lean axioms that global minimizers exist whenever `2 ≤ K ≤ d` and `1 ≤ n` and coincide
with Neural Collapse (`NC1`–`NC3`) configurations. It proves the supporting-hyperplane lower bound
on sample cross-entropy loss, the single-slice optimality characterization on `OB(d, K) × OB(d, K)`,
and the slice-replication reduction to the full UFM objective from Yaras, Wang, Zhu, Balzano, and Qu
(`arXiv:2209.09211v2`).

## Main declarations

- `Papers.arxiv_2209_09211.ceLoss_supporting_bound`: supporting-hyperplane lower bound and
  equality characterization for sample cross-entropy loss.
- `Papers.arxiv_2209_09211.ceLoss_simplexETFGram_self`: exact diagonal evaluation
  `ceLoss (Matrix.frameCol (τ • simplexETFGram K) k) k = ceOptimalValue K τ`.
- `Papers.arxiv_2209_09211.ceOptimalValue_le_ceBarObjective`,
  `Papers.arxiv_2209_09211.ceBarObjective_eq_ceOptimalValue_iff`,
  `Papers.arxiv_2209_09211.isMinOn_ceBarManifoldObjective_univ_iff`: global lower bound and
  minimizer characterization for the single-slice objective `\bar{f}`.
- `Papers.arxiv_2209_09211.isMinOn_ceManifoldObjective_replicateColumns`,
  `Papers.arxiv_2209_09211.ceOptimalValue_le_ceAmbientObjective`,
  `Papers.arxiv_2209_09211.ceAmbientObjective_eq_ceOptimalValue_iff_satisfiesNeuralCollapse`,
  `Papers.arxiv_2209_09211.ceManifoldObjective_ge_and_eq_iff`,
  `Papers.arxiv_2209_09211.isMinOn_ceManifoldObjective_univ_iff`: slice-replication optimality
  and global Neural Collapse characterization for the full UFM cross-entropy objective.

## Source correspondence

- `Sections_revised_main/results.tex`, lines 13–29 (`\label{thm:ce optim}`):
  `ceOptimalValue_le_ceAmbientObjective`,
  `ceAmbientObjective_eq_ceOptimalValue_iff_satisfiesNeuralCollapse`,
  `ceManifoldObjective_ge_and_eq_iff`, `isMinOn_ceManifoldObjective_univ_iff`.
- `Sections_revised_main/appendix.tex`, lines 192–208 (`\label{lem:f bar}`):
  `isMinOn_ceManifoldObjective_replicateColumns`.
- `Sections_revised_main/appendix.tex`, lines 210–256 (`\label{prop:ce opti}`,
  `\label{rst:ce opti}`): `ceLoss_supporting_bound`, `ceOptimalValue_le_ceBarObjective`,
  `ceBarObjective_eq_ceOptimalValue_iff`, `isMinOn_ceBarManifoldObjective_univ_iff`.
- `Sections_revised_main/appendix.tex`, lines 258–272 (`\label{app:thm global}`):
  `ceLoss_simplexETFGram_self`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_09211

open scoped BigOperators InnerProductSpace Matrix

private theorem inner_frameCol_real {d m n : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) (j : Fin m) (k : Fin n) :
    ⟪Matrix.frameCol A j, Matrix.frameCol B k⟫_ℝ = (Aᵀ * B) j k := by
  simp [PiLp.inner_apply, Matrix.frameCol_apply, Matrix.mul_apply, mul_comm]

/-! ### Supporting-Hyperplane Lower Bound on Sample Cross-Entropy Loss -/

private theorem ceLoss_eq_log_one_add_sum_erase {K : ℕ} (z : Fin K → ℝ) (k : Fin K) :
    ceLoss z k = Real.log (1 + ∑ ℓ ∈ Finset.univ.erase k, Real.exp (z ℓ - z k)) := by
  have hexp_pos : 0 < Real.exp (z k) := Real.exp_pos (z k)
  have hsplit :
      ∑ ℓ : Fin K, Real.exp (z ℓ) =
        Real.exp (z k) * (1 + ∑ ℓ ∈ Finset.univ.erase k, Real.exp (z ℓ - z k)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← Real.exp_add]
    ring_nf
  rw [ceLoss_def, hsplit, div_mul_eq_div_div, div_self hexp_pos.ne', one_div, Real.log_inv,
    neg_neg]

/-- Supporting-hyperplane lower bound and equality characterization for `ceLoss z k`. -/
theorem ceLoss_supporting_bound {K : ℕ} (hK : 2 ≤ K) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (z : Fin K → ℝ) (k : Fin K) :
    let c₂ : ℝ :=
      (1 + c₁)⁻¹ * Real.log ((1 + c₁) * ((K : ℝ) - 1)) +
        c₁ / (1 + c₁) * Real.log ((1 + c₁) / c₁)
    ∑ ℓ : Fin K, z ℓ - (K : ℝ) * z k ≤ (1 + c₁) * ((K : ℝ) - 1) * (ceLoss z k - c₂) ∧
      (∑ ℓ : Fin K, z ℓ - (K : ℝ) * z k = (1 + c₁) * ((K : ℝ) - 1) * (ceLoss z k - c₂) ↔
        (∀ i ∈ Finset.univ.erase k, ∀ j ∈ Finset.univ.erase k, z i = z j) ∧
          c₁ =
            (((K : ℝ) - 1) *
              Real.exp ((∑ ℓ : Fin K, z ℓ - (K : ℝ) * z k) / ((K : ℝ) - 1)))⁻¹) := by
  intro c₂
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  let m : ℝ := (K : ℝ) - 1
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hc1_1_pos : 0 < 1 + c₁ := by linarith
  let t : Finset (Fin K) := Finset.univ.erase k
  have ht_card : (t.card : ℝ) = m := by
    dsimp [t, m]
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  let S : ℝ := ∑ ℓ : Fin K, z ℓ - (K : ℝ) * z k
  let s : ℝ := S / m
  have hsum_sub : ∑ ℓ ∈ t, (z ℓ - z k) = S := by
    have hsplit : z k + ∑ ℓ ∈ t, z ℓ = ∑ ℓ : Fin K, z ℓ :=
      Finset.add_sum_erase _ _ (Finset.mem_univ k)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ht_card]
    dsimp [S, m]
    linarith
  have hsum_dev : ∑ ℓ ∈ t, (z ℓ - z k - s) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_sub, Finset.sum_const, nsmul_eq_mul, ht_card]
    dsimp [s]
    rw [mul_div_cancel₀ _ hm_pos.ne', sub_self]
  let E : ℝ := ∑ ℓ ∈ t, Real.exp (z ℓ - z k)
  let X : ℝ := m * Real.exp s
  have hX_pos : 0 < X := mul_pos hm_pos (Real.exp_pos s)
  have hjensen_diff :
      E - X = Real.exp s * ∑ ℓ ∈ t, (Real.exp (z ℓ - z k - s) - (z ℓ - z k - s + 1)) := by
    have hexp_shift : ∀ ℓ : Fin K, Real.exp (z ℓ - z k) = Real.exp s * Real.exp (z ℓ - z k - s) :=
      fun ℓ ↦ by rw [← Real.exp_add]; ring_nf
    calc
      E - X = Real.exp s * (∑ ℓ ∈ t, Real.exp (z ℓ - z k - s)) - m * Real.exp s := by
        dsimp [E, X]
        rw [Finset.sum_congr rfl fun ℓ _ ↦ hexp_shift ℓ, ← Finset.mul_sum]
      _ = Real.exp s * ((∑ ℓ ∈ t, Real.exp (z ℓ - z k - s)) -
            ((∑ ℓ ∈ t, (z ℓ - z k - s)) + (t.card : ℝ))) := by
        rw [hsum_dev, zero_add, ht_card]; ring
      _ = Real.exp s * ∑ ℓ ∈ t, (Real.exp (z ℓ - z k - s) - (z ℓ - z k - s + 1)) := by
        simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hX_le_E : X ≤ E := by
    have hnn : 0 ≤ ∑ ℓ ∈ t, (Real.exp (z ℓ - z k - s) - (z ℓ - z k - s + 1)) :=
      Finset.sum_nonneg fun ℓ _ ↦ sub_nonneg.mpr (Real.add_one_le_exp _)
    linarith [mul_nonneg (Real.exp_pos s).le hnn]
  have hX_eq_E_iff : X = E ↔ ∀ i ∈ t, ∀ j ∈ t, z i = z j := by
    constructor
    · intro hXE
      have hsum0 : ∑ ℓ ∈ t, (Real.exp (z ℓ - z k - s) - (z ℓ - z k - s + 1)) = 0 := by
        have hmul0 : Real.exp s * ∑ ℓ ∈ t, (Real.exp (z ℓ - z k - s) - (z ℓ - z k - s + 1)) = 0 :=
          by linarith
        exact (mul_eq_zero.mp hmul0).resolve_left (Real.exp_pos s).ne'
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun ℓ _ ↦
        sub_nonneg.mpr (Real.add_one_le_exp _)).mp hsum0
      have hdev0 : ∀ ℓ ∈ t, z ℓ - z k - s = 0 := by
        intro ℓ hℓ
        by_contra hne
        linarith [Real.add_one_lt_exp hne, sub_eq_zero.mp (hterm0 ℓ hℓ)]
      intro i hi j hj
      linarith [hdev0 i hi, hdev0 j hj]
    · intro heq
      have hdev0 : ∀ i ∈ t, z i - z k - s = 0 := by
        intro i hi
        have hconst : ∑ j ∈ t, (z j - z k) = m * (z i - z k) := by
          calc
            ∑ j ∈ t, (z j - z k) = ∑ _j ∈ t, (z i - z k) :=
              Finset.sum_congr rfl fun j hj ↦ by rw [heq j hj i hi]
            _ = m * (z i - z k) := by rw [Finset.sum_const, nsmul_eq_mul, ht_card]
        have hS_eq : S = m * (z i - z k) := by linarith
        dsimp [s]
        rw [hS_eq, mul_div_cancel_left₀ _ hm_pos.ne', sub_self]
      have hsum0 : ∑ ℓ ∈ t, (Real.exp (z ℓ - z k - s) - (z ℓ - z k - s + 1)) = 0 := by
        refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
        rw [hdev0 ℓ hℓ]; simp
      have hdiff0 : E - X = 0 := by rw [hjensen_diff, hsum0, mul_zero]
      linarith
  let p₁ : ℝ := ((1 + c₁) * X) / (1 + X)
  let p₂ : ℝ := (1 + c₁) / (c₁ * (1 + X))
  have h1X_pos : 0 < 1 + X := by linarith
  have hp₁_pos : 0 < p₁ := div_pos (mul_pos hc1_1_pos hX_pos) h1X_pos
  have hp₂_pos : 0 < p₂ := div_pos hc1_1_pos (mul_pos hc₁ h1X_pos)
  have hsupp_ident :
      s - (1 + c₁) * (Real.log (1 + X) - c₂) = Real.log p₁ + c₁ * Real.log p₂ := by
    have hc2_mul :
        (1 + c₁) * c₂ = Real.log ((1 + c₁) * m) + c₁ * Real.log ((1 + c₁) / c₁) := by
      dsimp [c₂, m]; field_simp [hc1_1_pos.ne']
    have hlog_p₁ : Real.log p₁ = s + Real.log ((1 + c₁) * m) - Real.log (1 + X) := by
      dsimp [p₁, X]
      rw [Real.log_div (mul_pos hc1_1_pos hX_pos).ne' h1X_pos.ne', ← mul_assoc,
        Real.log_mul (mul_pos hc1_1_pos hm_pos).ne' (Real.exp_pos s).ne', Real.log_exp]
      ring
    have hlog_p₂ : Real.log p₂ = Real.log ((1 + c₁) / c₁) - Real.log (1 + X) := by
      have hp₂_eq : p₂ = ((1 + c₁) / c₁) / (1 + X) := by dsimp [p₂]; rw [div_div]
      rw [hp₂_eq, Real.log_div (div_pos hc1_1_pos hc₁).ne' h1X_pos.ne']
    rw [mul_sub, hc2_mul, hlog_p₁, hlog_p₂]; ring
  have hp_lin_zero : (p₁ - 1) + c₁ * (p₂ - 1) = 0 := by
    dsimp [p₁, p₂]; field_simp [hc₁.ne', h1X_pos.ne']; ring
  have hsupp_le : s ≤ (1 + c₁) * (Real.log (1 + X) - c₂) := by
    have hl1 := Real.log_le_sub_one_of_pos hp₁_pos
    have hl2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp₂_pos) hc₁.le
    linarith
  have hsupp_eq_iff : s = (1 + c₁) * (Real.log (1 + X) - c₂) ↔ c₁ = X⁻¹ := by
    constructor
    · intro hseq
      have hl2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp₂_pos) hc₁.le
      have hp₁_one : p₁ = 1 := by
        by_contra hne
        linarith [Real.log_lt_sub_one_of_pos hp₁_pos hne]
      have hmul1 : (1 + c₁) * X = 1 + X := (div_eq_one_iff_eq h1X_pos.ne').mp hp₁_one
      exact eq_inv_of_mul_eq_one_left (by linarith)
    · intro hcX
      have hp₁_one : p₁ = 1 := by
        dsimp [p₁]; rw [div_eq_one_iff_eq h1X_pos.ne', hcX]; field_simp [hX_pos.ne']; ring
      have hp₂_one : p₂ = 1 := by
        dsimp [p₂]
        rw [div_eq_one_iff_eq (mul_pos hc₁ h1X_pos).ne', hcX]
        field_simp [hX_pos.ne']; ring
      have : s - (1 + c₁) * (Real.log (1 + X) - c₂) = 0 := by
        rw [hsupp_ident, hp₁_one, hp₂_one, Real.log_one, mul_zero, add_zero]
      linarith
  have hce_eq : ceLoss z k = Real.log (1 + E) := ceLoss_eq_log_one_add_sum_erase z k
  have hlog_le : Real.log (1 + X) ≤ ceLoss z k := by
    rw [hce_eq]; exact Real.log_le_log h1X_pos (by linarith)
  have hS_ms : S = m * s := by dsimp [s]; rw [mul_div_cancel₀ _ hm_pos.ne']
  have hmain_le : S ≤ (1 + c₁) * m * (ceLoss z k - c₂) := by
    have hs_ce : s ≤ (1 + c₁) * (ceLoss z k - c₂) :=
      hsupp_le.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hlog_le c₂) hc1_1_pos.le)
    linarith [mul_le_mul_of_nonneg_left hs_ce hm_pos.le]
  refine ⟨hmain_le, ?_⟩
  constructor
  · intro hmain_eq
    have hs_eq_ce : s = (1 + c₁) * (ceLoss z k - c₂) :=
      mul_left_cancel₀ hm_pos.ne' (by linarith)
    have hlog_eq : Real.log (1 + X) = ceLoss z k := by
      have hle2 : (1 + c₁) * (Real.log (1 + X) - c₂) ≤ (1 + c₁) * (ceLoss z k - c₂) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hlog_le c₂) hc1_1_pos.le
      have heq2 := le_antisymm hle2 (by linarith)
      linarith [mul_left_cancel₀ hc1_1_pos.ne' heq2]
    have hXE : X = E := by
      have hlog_XE : Real.log (1 + X) = Real.log (1 + E) := hlog_eq.trans hce_eq
      linarith [Real.log_injOn_pos h1X_pos (by linarith : 0 < 1 + E) hlog_XE]
    exact ⟨hX_eq_E_iff.mp hXE, hsupp_eq_iff.mp (hlog_eq.symm ▸ hs_eq_ce)⟩
  · rintro ⟨heq_off, hc1_eq⟩
    have hlog_eq : Real.log (1 + X) = ceLoss z k := by rw [hce_eq, hX_eq_E_iff.mpr heq_off]
    have hsupp_eq : s = (1 + c₁) * (ceLoss z k - c₂) := hlog_eq ▸ hsupp_eq_iff.mpr hc1_eq
    linarith [congrArg (m * ·) hsupp_eq]

/-! ### Single-Slice Global Optimality (`\bar{f}`) -/

/-- At a scaled simplex ETF Gram column `τ • simplexETFGram K`, the sample cross-entropy loss on
the diagonal class `k` equals `ceOptimalValue K τ`. -/
theorem ceLoss_simplexETFGram_self {K : ℕ} (hK : 2 ≤ K) (τ : ℝ) (k : Fin K) :
    ceLoss (Matrix.frameCol (τ • simplexETFGram K) k) k = ceOptimalValue K τ := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hm_ne : (K : ℝ) - 1 ≠ 0 := by linarith
  rw [ceLoss_eq_log_one_add_sum_erase, ceOptimalValue_def]
  congr 1; congr 1
  have hterm :
      ∀ ℓ ∈ Finset.univ.erase k,
        Real.exp (Matrix.frameCol (τ • simplexETFGram K) k ℓ -
          Matrix.frameCol (τ • simplexETFGram K) k k) =
          Real.exp (-(K : ℝ) * τ / ((K : ℝ) - 1)) := by
    intro ℓ hℓ
    simp only [Matrix.frameCol_apply, Matrix.smul_apply, smul_eq_mul,
      simplexETFGram_apply_of_ne (Finset.ne_of_mem_erase hℓ), simplexETFGram_apply_self hK]
    congr 1; field_simp [hm_ne]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]

private theorem ceBarObjective_of_eq_and_etf {d K : ℕ} (hK : 2 ≤ K) (τ : ℝ)
    {W Q : Matrix (Fin d) (Fin K) ℝ} (hQW : Q = W) (hGram : Qᵀ * Q = simplexETFGram K) :
    ceBarObjective τ W Q = ceOptimalValue K τ := by
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  subst hQW
  rw [ceBarObjective_def, hGram]
  simp only [ceLoss_simplexETFGram_self hK τ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hK_ne _

private theorem single_slice_quad_ident {d K : ℕ} (hK : 2 ≤ K)
    {W Q : Matrix (Fin d) (Fin K) ℝ} (hW : Matrix.IsOblique W) (hQ : Matrix.IsOblique Q) :
    2 * ((K : ℝ)⁻¹ * ∑ k : Fin K,
        (∑ ℓ : Fin K, (Wᵀ * Q) ℓ k - (K : ℝ) * (Wᵀ * Q) k k) + (K : ℝ)) =
      (∑ k : Fin K, ‖Matrix.frameCol W k -
          (Matrix.frameCol Q k - (K : ℝ)⁻¹ • ∑ ℓ : Fin K, Matrix.frameCol Q ℓ)‖ ^ 2) +
        (K : ℝ) * ‖(K : ℝ)⁻¹ • ∑ ℓ : Fin K, Matrix.frameCol Q ℓ‖ ^ 2 := by
  let qBar : EuclideanSpace ℝ (Fin d) := (K : ℝ)⁻¹ • ∑ ℓ : Fin K, Matrix.frameCol Q ℓ
  change 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K,
      (∑ ℓ : Fin K, (Wᵀ * Q) ℓ k - (K : ℝ) * (Wᵀ * Q) k k) + (K : ℝ)) =
    (∑ k : Fin K, ‖Matrix.frameCol W k - (Matrix.frameCol Q k - qBar)‖ ^ 2) +
      (K : ℝ) * ‖qBar‖ ^ 2
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hw_sq : ∀ k : Fin K, ‖Matrix.frameCol W k‖ ^ 2 = 1 := fun k ↦ by
    rw [Matrix.isOblique_iff.mp hW k, one_pow]
  have hq_sq : ∀ k : Fin K, ‖Matrix.frameCol Q k‖ ^ 2 = 1 := fun k ↦ by
    rw [Matrix.isOblique_iff.mp hQ k, one_pow]
  have hsum_q : ∑ ℓ : Fin K, Matrix.frameCol Q ℓ = (K : ℝ) • qBar := by
    simp [qBar, smul_smul, mul_inv_cancel₀ hK_ne]
  have hcross :
      (K : ℝ)⁻¹ * ∑ k : Fin K, (∑ ℓ : Fin K, (Wᵀ * Q) ℓ k - (K : ℝ) * (Wᵀ * Q) k k) =
        ∑ k : Fin K, ⟪Matrix.frameCol W k, qBar - Matrix.frameCol Q k⟫_ℝ := by
    have h1 :
        ∑ k : Fin K, ∑ ℓ : Fin K, (Wᵀ * Q) ℓ k =
          (K : ℝ) * ∑ k : Fin K, ⟪Matrix.frameCol W k, qBar⟫_ℝ := by
      rw [Finset.sum_comm]
      calc
        ∑ k : Fin K, ∑ ℓ : Fin K, (Wᵀ * Q) k ℓ
          = ∑ k : Fin K, ∑ ℓ : Fin K, ⟪Matrix.frameCol W k, Matrix.frameCol Q ℓ⟫_ℝ :=
              Finset.sum_congr rfl fun k _ ↦
                Finset.sum_congr rfl fun ℓ _ ↦ (inner_frameCol_real W Q k ℓ).symm
        _ = ∑ k : Fin K, ⟪Matrix.frameCol W k, ∑ ℓ : Fin K, Matrix.frameCol Q ℓ⟫_ℝ :=
              Finset.sum_congr rfl fun k _ ↦ (inner_sum _ _ _).symm
        _ = (K : ℝ) * ∑ k : Fin K, ⟪Matrix.frameCol W k, qBar⟫_ℝ := by
              simp [hsum_q, inner_smul_right, Finset.mul_sum]
    have h2 :
        ∑ k : Fin K, (Wᵀ * Q) k k =
          ∑ k : Fin K, ⟪Matrix.frameCol W k, Matrix.frameCol Q k⟫_ℝ :=
      Finset.sum_congr rfl fun k _ ↦ (inner_frameCol_real W Q k k).symm
    rw [Finset.sum_sub_distrib, h1, ← Finset.mul_sum, h2]
    simp only [inner_sub_right, Finset.sum_sub_distrib]
    field_simp [hK_ne]
  have hvar :
      ∑ k : Fin K, ‖Matrix.frameCol Q k - qBar‖ ^ 2 + (K : ℝ) * ‖qBar‖ ^ 2 = (K : ℝ) := by
    have hexp : ∀ k : Fin K,
        ‖Matrix.frameCol Q k - qBar‖ ^ 2 =
          1 - 2 * ⟪Matrix.frameCol Q k, qBar⟫_ℝ + ‖qBar‖ ^ 2 := fun k ↦ by
      rw [norm_sub_sq_real, hq_sq k]
    rw [Finset.sum_congr rfl fun k _ ↦ hexp k]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsum_in : ∑ k : Fin K, ⟪Matrix.frameCol Q k, qBar⟫_ℝ = (K : ℝ) * ‖qBar‖ ^ 2 := by
      rw [← sum_inner, hsum_q, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    rw [hsum_in]; ring
  have hnorm_sum :
      ∑ k : Fin K, ‖Matrix.frameCol W k - (Matrix.frameCol Q k - qBar)‖ ^ 2 =
        (K : ℝ) + 2 * ∑ k : Fin K, ⟪Matrix.frameCol W k, qBar - Matrix.frameCol Q k⟫_ℝ +
          ∑ k : Fin K, ‖Matrix.frameCol Q k - qBar‖ ^ 2 := by
    have hexp : ∀ k : Fin K,
        ‖Matrix.frameCol W k - (Matrix.frameCol Q k - qBar)‖ ^ 2 =
          1 + 2 * ⟪Matrix.frameCol W k, qBar - Matrix.frameCol Q k⟫_ℝ +
            ‖Matrix.frameCol Q k - qBar‖ ^ 2 := fun k ↦ by
      rw [norm_sub_sq_real, hw_sq k, ← neg_sub qBar (Matrix.frameCol Q k), inner_neg_right]
      ring
    rw [Finset.sum_congr rfl fun k _ ↦ hexp k]
    simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcross, hnorm_sum]; linarith

private theorem ceOptimalValue_supporting_ident {K : ℕ} (hK : 2 ≤ K) (τ : ℝ)
    {m c₁ c₂ : ℝ} (hm : m = (K : ℝ) - 1) (hc₁ : c₁ = (m * Real.exp (-(K : ℝ) * τ / m))⁻¹)
    (hc₂ : c₂ = (1 + c₁)⁻¹ * Real.log ((1 + c₁) * m) + c₁ / (1 + c₁) * Real.log ((1 + c₁) / c₁)) :
    -(K : ℝ) * τ = (1 + c₁) * m * (ceOptimalValue K τ - c₂) := by
  subst hm; subst hc₁; subst hc₂
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hm_pos : 0 < (K : ℝ) - 1 := by linarith
  have hc₁_pos : 0 < (((K : ℝ) - 1) * Real.exp (-(K : ℝ) * τ / ((K : ℝ) - 1)))⁻¹ :=
    inv_pos.mpr (mul_pos hm_pos (Real.exp_pos _))
  let k₀ : Fin K := ⟨0, by omega⟩
  let z₀ : Fin K → ℝ := Matrix.frameCol (τ • simplexETFGram K) k₀
  have hsum_z₀ : ∑ ℓ : Fin K, z₀ ℓ - (K : ℝ) * z₀ k₀ = -(K : ℝ) * τ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have hoff : ∑ ℓ ∈ Finset.univ.erase k₀, z₀ ℓ = ((K : ℝ) - 1) * (-τ * ((K : ℝ) - 1)⁻¹) := by
      have hterm : ∀ ℓ ∈ Finset.univ.erase k₀, z₀ ℓ = -τ * ((K : ℝ) - 1)⁻¹ := fun ℓ hℓ ↦ by
        simp [z₀, Matrix.frameCol_apply, simplexETFGram_apply_of_ne (Finset.ne_of_mem_erase hℓ),
          neg_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hdiag : z₀ k₀ = τ := by simp [z₀, Matrix.frameCol_apply, simplexETFGram_apply_self hK]
    rw [hoff, hdiag]; field_simp [hm_pos.ne']; ring
  have hoff_eq : ∀ i ∈ Finset.univ.erase k₀, ∀ j ∈ Finset.univ.erase k₀, z₀ i = z₀ j :=
    fun i hi j hj ↦ by
      simp [z₀, Matrix.frameCol_apply, simplexETFGram_apply_of_ne (Finset.ne_of_mem_erase hi),
        simplexETFGram_apply_of_ne (Finset.ne_of_mem_erase hj)]
  have hbound := (ceLoss_supporting_bound hK hc₁_pos z₀ k₀).2.mpr
    ⟨hoff_eq, by rw [hsum_z₀]⟩
  rwa [hsum_z₀, ceLoss_simplexETFGram_self hK τ k₀] at hbound

/-- Single-slice global lower bound: `ceOptimalValue K τ ≤ ceBarObjective τ W Q` for all
`W, Q ∈ OB(d, K)` when `2 ≤ K` and `0 < τ`. -/
theorem ceOptimalValue_le_ceBarObjective {d K : ℕ} {τ : ℝ} (hK : 2 ≤ K) (hτ : 0 < τ)
    {W Q : Matrix (Fin d) (Fin K) ℝ} (hW : Matrix.IsOblique W) (hQ : Matrix.IsOblique Q) :
    ceOptimalValue K τ ≤ ceBarObjective τ W Q := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK_pos : 0 < (K : ℝ) := by linarith
  let m : ℝ := (K : ℝ) - 1
  have hm_pos : 0 < m := by dsimp [m]; linarith
  let c₁ : ℝ := (m * Real.exp (-(K : ℝ) * τ / m))⁻¹
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (mul_pos hm_pos (Real.exp_pos _))
  let c₂ : ℝ :=
    (1 + c₁)⁻¹ * Real.log ((1 + c₁) * m) + c₁ / (1 + c₁) * Real.log ((1 + c₁) / c₁)
  have hopt_id := ceOptimalValue_supporting_ident hK τ (m := m) (c₁ := c₁) (c₂ := c₂) rfl rfl rfl
  have hsupp_sum :
      τ * ∑ k : Fin K, (∑ ℓ : Fin K, (Wᵀ * Q) ℓ k - (K : ℝ) * (Wᵀ * Q) k k) ≤
        (1 + c₁) * m * ∑ k : Fin K, (ceLoss (Matrix.frameCol (τ • (Wᵀ * Q)) k) k - c₂) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := (ceLoss_supporting_bound hK hc₁_pos (Matrix.frameCol (τ • (Wᵀ * Q)) k) k).1
    have hlhs :
        ∑ ℓ : Fin K, Matrix.frameCol (τ • (Wᵀ * Q)) k ℓ -
            (K : ℝ) * Matrix.frameCol (τ • (Wᵀ * Q)) k k =
          τ * (∑ ℓ : Fin K, (Wᵀ * Q) ℓ k - (K : ℝ) * (Wᵀ * Q) k k) := by
      simp [Matrix.frameCol_apply, ← Finset.mul_sum, mul_sub, mul_left_comm]
    exact hlhs ▸ hk
  have havg :
      τ * ((K : ℝ)⁻¹ * ∑ k : Fin K, (∑ ℓ : Fin K, (Wᵀ * Q) ℓ k - (K : ℝ) * (Wᵀ * Q) k k)) ≤
        (1 + c₁) * m * (ceBarObjective τ W Q - c₂) := by
    have hmul := mul_le_mul_of_nonneg_left hsupp_sum (inv_nonneg.mpr hK_pos.le)
    have hrhs :
        (K : ℝ)⁻¹ * ((1 + c₁) * m *
            ∑ k : Fin K, (ceLoss (Matrix.frameCol (τ • (Wᵀ * Q)) k) k - c₂)) =
          (1 + c₁) * m * (ceBarObjective τ W Q - c₂) := by
      rw [ceBarObjective_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hK_pos.ne']
    linarith
  have hquad := single_slice_quad_ident hK hW hQ
  have hquad_nn :
      0 ≤ (K : ℝ)⁻¹ * ∑ k : Fin K,
        (∑ ℓ : Fin K, (Wᵀ * Q) ℓ k - (K : ℝ) * (Wᵀ * Q) k k) + (K : ℝ) := by
    have hrhs_nn :
        0 ≤ (∑ k : Fin K, ‖Matrix.frameCol W k -
            (Matrix.frameCol Q k - (K : ℝ)⁻¹ • ∑ ℓ : Fin K, Matrix.frameCol Q ℓ)‖ ^ 2) +
          (K : ℝ) * ‖(K : ℝ)⁻¹ • ∑ ℓ : Fin K, Matrix.frameCol Q ℓ‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hK_pos.le (sq_nonneg _))
    linarith
  have hgap : 0 ≤ (1 + c₁) * m * (ceBarObjective τ W Q - ceOptimalValue K τ) := by
    linarith [mul_nonneg hτ.le hquad_nn]
  have hsub_nn := nonneg_of_mul_nonneg_right hgap (mul_pos (by linarith) hm_pos)
  linarith

/-- Single-slice equality characterization: `ceBarObjective τ W Q = ceOptimalValue K τ` on
`OB(d, K) × OB(d, K)` if and only if `Q = W` and `Qᵀ * Q = simplexETFGram K`. -/
theorem ceBarObjective_eq_ceOptimalValue_iff {d K : ℕ} {τ : ℝ} (hK : 2 ≤ K) (hτ : 0 < τ)
    {W Q : Matrix (Fin d) (Fin K) ℝ} (hW : Matrix.IsOblique W) (hQ : Matrix.IsOblique Q) :
    ceBarObjective τ W Q = ceOptimalValue K τ ↔ Q = W ∧ Qᵀ * Q = simplexETFGram K := by
  constructor
  · intro heq
    have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hK_pos : 0 < (K : ℝ) := by linarith
    let m : ℝ := (K : ℝ) - 1
    have hm_pos : 0 < m := by dsimp [m]; linarith
    let c₁ : ℝ := (m * Real.exp (-(K : ℝ) * τ / m))⁻¹
    have hc₁_pos : 0 < c₁ := inv_pos.mpr (mul_pos hm_pos (Real.exp_pos _))
    let c₂ : ℝ :=
      (1 + c₁)⁻¹ * Real.log ((1 + c₁) * m) + c₁ / (1 + c₁) * Real.log ((1 + c₁) / c₁)
    have hopt_id := ceOptimalValue_supporting_ident hK τ (m := m) (c₁ := c₁) (c₂ := c₂) rfl rfl rfl
    let gap : Fin K → ℝ := fun k ↦
      (1 + c₁) * m * (ceLoss (Matrix.frameCol (τ • (Wᵀ * Q)) k) k - c₂) -
        τ * (∑ ℓ : Fin K, (Wᵀ * Q) ℓ k - (K : ℝ) * (Wᵀ * Q) k k)
    have hgap_nn : ∀ k : Fin K, 0 ≤ gap k := fun k ↦ by
      have hk := (ceLoss_supporting_bound hK hc₁_pos (Matrix.frameCol (τ • (Wᵀ * Q)) k) k).1
      have hlhs :
          ∑ ℓ : Fin K, Matrix.frameCol (τ • (Wᵀ * Q)) k ℓ -
              (K : ℝ) * Matrix.frameCol (τ • (Wᵀ * Q)) k k =
            τ * (∑ ℓ : Fin K, (Wᵀ * Q) ℓ k - (K : ℝ) * (Wᵀ * Q) k k) := by
        simp [Matrix.frameCol_apply, ← Finset.mul_sum, mul_sub, mul_left_comm]
      dsimp [gap]; linarith
    let qBar : EuclideanSpace ℝ (Fin d) := (K : ℝ)⁻¹ • ∑ ℓ : Fin K, Matrix.frameCol Q ℓ
    let quadTerm : ℝ :=
      (∑ k : Fin K, ‖Matrix.frameCol W k - (Matrix.frameCol Q k - qBar)‖ ^ 2) +
        (K : ℝ) * ‖qBar‖ ^ 2
    have hquad_nn : 0 ≤ quadTerm :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hK_pos.le (sq_nonneg _))
    have hquad :
        2 * ((K : ℝ)⁻¹ * ∑ k : Fin K,
            (∑ ℓ : Fin K, (Wᵀ * Q) ℓ k - (K : ℝ) * (Wᵀ * Q) k k) + (K : ℝ)) =
          quadTerm := single_slice_quad_ident hK hW hQ
    have hsum_bar :
        (K : ℝ)⁻¹ * ∑ k : Fin K, (1 + c₁) * m *
            (ceLoss (Matrix.frameCol (τ • (Wᵀ * Q)) k) k - c₂) =
          (1 + c₁) * m * (ceBarObjective τ W Q - c₂) := by
      rw [← Finset.mul_sum, ceBarObjective_def, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hK_pos.ne']
    have hdecomp :
        (1 + c₁) * m * (ceBarObjective τ W Q - ceOptimalValue K τ) =
          (K : ℝ)⁻¹ * (∑ k : Fin K, gap k) + (τ / 2) * quadTerm := by
      have hgap_sum :
          (K : ℝ)⁻¹ * ∑ k : Fin K, gap k =
            (1 + c₁) * m * (ceBarObjective τ W Q - c₂) -
              τ * ((K : ℝ)⁻¹ * ∑ k : Fin K,
                (∑ ℓ : Fin K, (Wᵀ * Q) ℓ k - (K : ℝ) * (Wᵀ * Q) k k)) := by
        dsimp [gap]
        rw [Finset.sum_sub_distrib, mul_sub, hsum_bar, ← Finset.mul_sum]
        ring
      have hquad' :
          τ * ((K : ℝ)⁻¹ * ∑ k : Fin K,
              (∑ ℓ : Fin K, (Wᵀ * Q) ℓ k - (K : ℝ) * (Wᵀ * Q) k k) + (K : ℝ)) =
            (τ / 2) * quadTerm := by
        have h := congrArg (fun x ↦ (τ / 2) * x) hquad
        linarith
      linarith [hgap_sum, hopt_id, hquad']
    rw [heq, sub_self, mul_zero] at hdecomp
    have hsum_gap_nn : 0 ≤ ∑ k : Fin K, gap k := Finset.sum_nonneg fun k _ ↦ hgap_nn k
    have hinv_gap_nn : 0 ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, gap k :=
      mul_nonneg (inv_nonneg.mpr hK_pos.le) hsum_gap_nn
    have hquad_zero : quadTerm = 0 := by
      have h2 : (τ / 2) * quadTerm ≤ 0 := by linarith
      have h4 : (τ / 2) * quadTerm = 0 := le_antisymm h2 (mul_nonneg (by positivity) hquad_nn)
      exact (mul_eq_zero.mp h4).resolve_left (by positivity)
    have hgap_sum_zero : ∑ k : Fin K, gap k = 0 := by
      have h0 : (K : ℝ)⁻¹ * ∑ k : Fin K, gap k = 0 := by
        rw [hquad_zero, mul_zero, add_zero] at hdecomp
        exact hdecomp.symm
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hK_pos.ne')
    have hqBar_zero : qBar = 0 := by
      have h1 : 0 ≤ ∑ k : Fin K, ‖Matrix.frameCol W k - (Matrix.frameCol Q k - qBar)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2 : (K : ℝ) * ‖qBar‖ ^ 2 ≤ 0 := by dsimp [quadTerm] at hquad_zero; linarith
      have h3 : (K : ℝ) * ‖qBar‖ ^ 2 = 0 :=
        le_antisymm h2 (mul_nonneg hK_pos.le (sq_nonneg _))
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h3).resolve_left hK_pos.ne'))
    have hsum_Q_zero : ∑ ℓ : Fin K, Matrix.frameCol Q ℓ = 0 := by
      have hqBar_eq : (K : ℝ)⁻¹ • ∑ ℓ : Fin K, Matrix.frameCol Q ℓ = 0 := hqBar_zero
      exact (smul_eq_zero.mp hqBar_eq).resolve_left (inv_ne_zero hK_pos.ne')
    have hQW : Q = W := by
      have hnorm_sum_zero :
          ∑ k : Fin K, ‖Matrix.frameCol W k - Matrix.frameCol Q k‖ ^ 2 = 0 := by
        simpa [quadTerm, hqBar_zero] using hquad_zero
      have hcol_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        sq_nonneg ‖Matrix.frameCol W k - Matrix.frameCol Q k‖).mp hnorm_sum_zero
      ext r k
      have hk := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (hcol_zero k (Finset.mem_univ k))))
      simpa [Matrix.frameCol_apply] using congrArg (fun v ↦ v r) hk.symm
    subst hQW
    have hgap_k_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hgap_nn k).mp hgap_sum_zero
    have hoff_const :
        ∀ k : Fin K, ∀ i ∈ Finset.univ.erase k, ∀ j ∈ Finset.univ.erase k,
          (Qᵀ * Q) i k = (Qᵀ * Q) j k := by
      intro k i hi j hj
      have hk0 : gap k = 0 := hgap_k_zero k (Finset.mem_univ k)
      have heq_supp :
          ∑ ℓ : Fin K, Matrix.frameCol (τ • (Qᵀ * Q)) k ℓ -
              (K : ℝ) * Matrix.frameCol (τ • (Qᵀ * Q)) k k =
            (1 + c₁) * m * (ceLoss (Matrix.frameCol (τ • (Qᵀ * Q)) k) k - c₂) := by
        have hlhs :
            ∑ ℓ : Fin K, Matrix.frameCol (τ • (Qᵀ * Q)) k ℓ -
                (K : ℝ) * Matrix.frameCol (τ • (Qᵀ * Q)) k k =
              τ * (∑ ℓ : Fin K, (Qᵀ * Q) ℓ k - (K : ℝ) * (Qᵀ * Q) k k) := by
          simp [Matrix.frameCol_apply, ← Finset.mul_sum, mul_sub, mul_left_comm]
        dsimp [gap] at hk0; linarith
      have hij := ((ceLoss_supporting_bound hK hc₁_pos
        (Matrix.frameCol (τ • (Qᵀ * Q)) k) k).2.mp heq_supp).1 i hi j hj
      simp only [Matrix.frameCol_apply, Matrix.smul_apply, smul_eq_mul] at hij
      exact mul_left_cancel₀ hτ.ne' hij
    refine ⟨rfl, ?_⟩
    ext j k
    by_cases hjk : j = k
    · subst hjk
      rw [simplexETFGram_apply_self hK]
      exact congrFun (Matrix.isOblique_iff_diag_transpose_mul_self.mp hQ) j
    · rw [simplexETFGram_apply_of_ne hjk]
      have hj_mem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
      have hsum_col : ∑ i : Fin K, (Qᵀ * Q) i k = 0 := by
        calc
          ∑ i : Fin K, (Qᵀ * Q) i k
            = ∑ i : Fin K, ⟪Matrix.frameCol Q i, Matrix.frameCol Q k⟫_ℝ :=
                Finset.sum_congr rfl fun i _ ↦ (inner_frameCol_real Q Q i k).symm
          _ = ⟪∑ i : Fin K, Matrix.frameCol Q i, Matrix.frameCol Q k⟫_ℝ := (sum_inner _ _ _).symm
          _ = 0 := by rw [hsum_Q_zero, inner_zero_left]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum_col
      have hdiag_k : (Qᵀ * Q) k k = 1 :=
        congrFun (Matrix.isOblique_iff_diag_transpose_mul_self.mp hQ) k
      have herase_eq : ∑ i ∈ Finset.univ.erase k, (Qᵀ * Q) i k = m * (Qᵀ * Q) j k := by
        calc
          ∑ i ∈ Finset.univ.erase k, (Qᵀ * Q) i k
            = ∑ _i ∈ Finset.univ.erase k, (Qᵀ * Q) j k :=
                Finset.sum_congr rfl fun i hi ↦ hoff_const k i hi j hj_mem
          _ = m * (Qᵀ * Q) j k := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega),
                  Nat.cast_one]
      rw [hdiag_k, herase_eq] at hsum_col
      have hmul_neg1 : m * (Qᵀ * Q) j k = -1 := by linarith
      calc
        (Qᵀ * Q) j k = m⁻¹ * (m * (Qᵀ * Q) j k) := by rw [inv_mul_cancel_left₀ hm_pos.ne']
        _ = -m⁻¹ := by rw [hmul_neg1, mul_neg, mul_one]
  · rintro ⟨hQW, hGram⟩
    exact ceBarObjective_of_eq_and_etf hK τ hQW hGram

/-- Global minimizer characterization of `ceBarManifoldObjective d K τ` on
`ObliqueSpace d K × ObliqueSpace d K`. -/
theorem isMinOn_ceBarManifoldObjective_univ_iff {d K : ℕ} {τ : ℝ} (hK : 2 ≤ K) (hd : K ≤ d)
    (hτ : 0 < τ) (p : ObliqueSpace d K × ObliqueSpace d K) :
    IsMinOn (ceBarManifoldObjective d K τ) Set.univ p ↔
      pointMatrix p.2 = pointMatrix p.1 ∧
        (pointMatrix p.2)ᵀ * pointMatrix p.2 = simplexETFGram K := by
  rw [isMinOn_univ_iff, ← ceBarObjective_eq_ceOptimalValue_iff hK hτ
    (pointMatrix_isOblique p.1) (pointMatrix_isOblique p.2)]
  constructor
  · intro hmin
    obtain ⟨Φ, hΦ⟩ := exists_formsSphereSimplexETF hK hd
    have hΦ_gram := (formsSphereSimplexETF_iff.mp hΦ).1
    have hΦ_ob := (formsSphereSimplexETF_iff.mp hΦ).2
    let q : ObliqueSpace d K × ObliqueSpace d K := (mkObliquePoint Φ hΦ_ob, mkObliquePoint Φ hΦ_ob)
    have hle : ceBarObjective τ (pointMatrix p.1) (pointMatrix p.2) ≤ ceOptimalValue K τ := by
      have hmq := hmin q
      rwa [ceBarManifoldObjective_def, ceBarManifoldObjective_def, pointMatrix_mkObliquePoint,
        ceBarObjective_of_eq_and_etf hK τ rfl hΦ_gram] at hmq
    exact le_antisymm hle
      (ceOptimalValue_le_ceBarObjective hK hτ (pointMatrix_isOblique p.1)
        (pointMatrix_isOblique p.2))
  · intro heq q
    rw [ceBarManifoldObjective_def, ceBarManifoldObjective_def, heq]
    exact ceOptimalValue_le_ceBarObjective hK hτ (pointMatrix_isOblique q.1)
      (pointMatrix_isOblique q.2)

/-! ### Slice-Replication Optimality and Full UFM Global Minimizers -/

/-- Replicating the second factor of any global minimizer of `ceBarManifoldObjective` yields a
global minimizer of `ceManifoldObjective` on `UFMManifold d K n`. -/
theorem isMinOn_ceManifoldObjective_replicateColumns {d K n : ℕ} (hn : 1 ≤ n) (τ : ℝ)
    {p : ObliqueSpace d K × ObliqueSpace d K}
    (hp : IsMinOn (ceBarManifoldObjective d K τ) Set.univ p) :
    IsMinOn (ceManifoldObjective d K n τ) Set.univ
      (p.1, mkObliquePoint (replicateColumns n (pointMatrix p.2))
        (replicateColumns_isOblique (pointMatrix_isOblique p.2))) := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [isMinOn_univ_iff] at hp ⊢
  intro q
  rw [ceManifoldObjective_def, ceManifoldObjective_def, ceAmbientObjective_eq_avg_slices,
    ceAmbientObjective_eq_avg_slices, pointMatrix_mkObliquePoint]
  simp only [sampleSlice_replicateColumns]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hn_pos.le)
  let qi : ObliqueSpace d K × ObliqueSpace d K :=
    (q.1, mkObliquePoint (sampleSlice (pointMatrix q.2) i)
      (sampleSlice_isOblique (pointMatrix_isOblique q.2) i))
  simpa [qi, ceBarManifoldObjective_def] using hp qi

/-- Full UFM global lower bound: `ceOptimalValue K τ ≤ ceAmbientObjective τ W H` for all
`W ∈ OB(d, K)` and `H ∈ OB(d, K * n)` when `2 ≤ K`, `1 ≤ n`, and `0 < τ`. -/
theorem ceOptimalValue_le_ceAmbientObjective {d K n : ℕ} {τ : ℝ} (hK : 2 ≤ K) (hn : 1 ≤ n)
    (hτ : 0 < τ) {W : Matrix (Fin d) (Fin K) ℝ} {H : Matrix (Fin d) (Fin (K * n)) ℝ}
    (hW : Matrix.IsOblique W) (hH : Matrix.IsOblique H) :
    ceOptimalValue K τ ≤ ceAmbientObjective τ W H := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [ceAmbientObjective_eq_avg_slices]
  have hsum :
      (n : ℝ) * ceOptimalValue K τ ≤ ∑ i : Fin n, ceBarObjective τ W (sampleSlice H i) := by
    calc
      (n : ℝ) * ceOptimalValue K τ = ∑ _i : Fin n, ceOptimalValue K τ := by simp
      _ ≤ ∑ i : Fin n, ceBarObjective τ W (sampleSlice H i) :=
          Finset.sum_le_sum fun i _ ↦
            ceOptimalValue_le_ceBarObjective hK hτ hW (sampleSlice_isOblique hH i)
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
  rwa [inv_mul_cancel_left₀ hn_pos.ne'] at hmul

private theorem ceAmbientObjective_of_satisfiesNeuralCollapse {d K n : ℕ} (hK : 2 ≤ K)
    (hn : 1 ≤ n) (τ : ℝ) {W : Matrix (Fin d) (Fin K) ℝ} {H : Matrix (Fin d) (Fin (K * n)) ℝ}
    (hNC : SatisfiesNeuralCollapse W H) :
    ceAmbientObjective τ W H = ceOptimalValue K τ := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨rfl, hETF⟩ := (satisfiesNeuralCollapse_iff_replicateColumns_and_etf hn).mp hNC
  have hGram := (formsSphereSimplexETF_iff.mp hETF).1
  rw [ceAmbientObjective_eq_avg_slices]
  simp only [sampleSlice_replicateColumns, ceBarObjective_of_eq_and_etf hK τ rfl hGram,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hn_ne _

/-- Full UFM equality characterization: `ceAmbientObjective τ W H = ceOptimalValue K τ` on
`OB(d, K) × OB(d, K * n)` if and only if `SatisfiesNeuralCollapse W H`. -/
theorem ceAmbientObjective_eq_ceOptimalValue_iff_satisfiesNeuralCollapse {d K n : ℕ} {τ : ℝ}
    (hK : 2 ≤ K) (hn : 1 ≤ n) (hτ : 0 < τ)
    {W : Matrix (Fin d) (Fin K) ℝ} {H : Matrix (Fin d) (Fin (K * n)) ℝ}
    (hW : Matrix.IsOblique W) (hH : Matrix.IsOblique H) :
    ceAmbientObjective τ W H = ceOptimalValue K τ ↔ SatisfiesNeuralCollapse W H := by
  constructor
  · intro heq
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [ceAmbientObjective_eq_avg_slices] at heq
    have hsum_diff :
        ∑ i : Fin n, (ceBarObjective τ W (sampleSlice H i) - ceOptimalValue K τ) = 0 := by
      have hsum_eq : ∑ i : Fin n, ceBarObjective τ W (sampleSlice H i) =
          (n : ℝ) * ceOptimalValue K τ := by
        calc
          ∑ i : Fin n, ceBarObjective τ W (sampleSlice H i)
            = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ceBarObjective τ W (sampleSlice H i)) := by
                rw [mul_inv_cancel_left₀ hn_pos.ne']
          _ = (n : ℝ) * ceOptimalValue K τ := by rw [heq]
      simp [Finset.sum_sub_distrib, hsum_eq]
    have hslice_eq := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      sub_nonneg.mpr (ceOptimalValue_le_ceBarObjective hK hτ hW (sampleSlice_isOblique hH i))).mp
      hsum_diff
    have hslice_opt :
        ∀ i : Fin n,
          sampleSlice H i = W ∧ (sampleSlice H i)ᵀ * sampleSlice H i = simplexETFGram K :=
      fun i ↦ (ceBarObjective_eq_ceOptimalValue_iff hK hτ hW (sampleSlice_isOblique hH i)).mp
        (sub_eq_zero.mp (hslice_eq i (Finset.mem_univ i)))
    rw [satisfiesNeuralCollapse_iff_replicateColumns_and_etf hn]
    refine ⟨?_, ?_⟩
    · ext r idx
      simpa using congrArg (fun M ↦ M r (sampleClass idx)) (hslice_opt (sampleWithin idx)).1
    · obtain ⟨hi₀, hgram₀⟩ := hslice_opt ⟨0, hn⟩
      rw [hi₀] at hgram₀
      exact formsSphereSimplexETF_iff.mpr ⟨hgram₀, hW⟩
  · exact ceAmbientObjective_of_satisfiesNeuralCollapse hK hn τ

/-- Global minimizer characterization of `ceManifoldObjective d K n τ` on `UFMManifold d K n`:
global minimizers coincide with Neural Collapse configurations. -/
theorem isMinOn_ceManifoldObjective_univ_iff {d K n : ℕ} {τ : ℝ} (hK : 2 ≤ K) (hn : 1 ≤ n)
    (hd : K ≤ d) (hτ : 0 < τ) (p : UFMManifold d K n) :
    IsMinOn (ceManifoldObjective d K n τ) Set.univ p ↔
      SatisfiesNeuralCollapse (pointMatrix p.1) (pointMatrix p.2) := by
  rw [isMinOn_univ_iff,
    ← ceAmbientObjective_eq_ceOptimalValue_iff_satisfiesNeuralCollapse hK hn hτ
      (pointMatrix_isOblique p.1) (pointMatrix_isOblique p.2)]
  constructor
  · intro hmin
    obtain ⟨q, hq⟩ := exists_satisfiesNeuralCollapse_ufmManifold hK hn hd
    have hle : ceAmbientObjective τ (pointMatrix p.1) (pointMatrix p.2) ≤ ceOptimalValue K τ := by
      have hmq := hmin q
      rwa [ceManifoldObjective_def, ceManifoldObjective_def,
        ceAmbientObjective_of_satisfiesNeuralCollapse hK hn τ hq] at hmq
    exact le_antisymm hle
      (ceOptimalValue_le_ceAmbientObjective hK hn hτ (pointMatrix_isOblique p.1)
        (pointMatrix_isOblique p.2))
  · intro heq q
    rw [ceManifoldObjective_def, ceManifoldObjective_def, heq]
    exact ceOptimalValue_le_ceAmbientObjective hK hn hτ (pointMatrix_isOblique q.1)
      (pointMatrix_isOblique q.2)

/-- Combined manifold lower bound and Neural Collapse equality characterization for
`ceManifoldObjective d K n τ` on `UFMManifold d K n`. -/
theorem ceManifoldObjective_ge_and_eq_iff {d K n : ℕ} {τ : ℝ} (hK : 2 ≤ K) (hn : 1 ≤ n)
    (hd : K ≤ d) (hτ : 0 < τ) (p : UFMManifold d K n) :
    ceOptimalValue K τ ≤ ceManifoldObjective d K n τ p ∧
      (ceManifoldObjective d K n τ p = ceOptimalValue K τ ↔
        SatisfiesNeuralCollapse (pointMatrix p.1) (pointMatrix p.2)) := by
  obtain ⟨q, hq⟩ := exists_satisfiesNeuralCollapse_ufmManifold hK hn hd
  have hq_min := (isMinOn_ceManifoldObjective_univ_iff hK hn hd hτ q).mpr hq
  have hq_val : ceManifoldObjective d K n τ q = ceOptimalValue K τ := by
    rw [ceManifoldObjective_def]
    exact ceAmbientObjective_of_satisfiesNeuralCollapse hK hn τ hq
  have hle : ceOptimalValue K τ ≤ ceManifoldObjective d K n τ p := by
    rw [← hq_val]; exact isMinOn_univ_iff.mp hq_min p
  refine ⟨hle, ?_⟩
  rw [← isMinOn_ceManifoldObjective_univ_iff hK hn hd hτ p, isMinOn_univ_iff]
  constructor
  · intro heq r; rw [heq, ← hq_val]; exact isMinOn_univ_iff.mp hq_min r
  · intro hmin; exact le_antisymm (hq_val ▸ hmin q) hle

end Papers.arxiv_2209_09211

end

