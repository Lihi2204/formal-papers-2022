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
public import Papers.arxiv_2209_09211.FirstOrderOptimality
public import Papers.arxiv_2209_09211.RiemannianCalculus
public import Papers.arxiv_2209_09211.RiemannianGradient

import Mathlib.Analysis.Matrix.Spectrum
import Papers.arxiv_2209_09211.CrossEntropyCalculus
import Papers.arxiv_2209_09211.GlobalOptimality
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# Global Landscape Analysis, Strict Saddle Property, and Witnesses (`arXiv:2209.09211v2`)

This module proves the Riemannian strict-saddle property and absence of spurious local minima for
`ceManifoldObjective d K n τ` on `UFMManifold d K n = OB(d, K) × OB(d, K * n)` when `2 ≤ K`,
`1 ≤ n`, `K < d`, and `0 < τ < landscapeTempBound d K`, together with concrete non-vacuity and
counterexample witnesses under standard Lean axioms
(`Sections_revised_main/{results,appendix}.tex`).

## Main declarations

- `Papers.arxiv_2209_09211.exists_unit_orthogonal_forall_temp`,
  `Papers.arxiv_2209_09211.exists_unit_orthogonal_and_sum_inner_sq_lt`: spectral orthogonal
  unit vector `a` with `‖Hᵀ a‖₂² < Γ`.
- `Papers.arxiv_2209_09211.exists_hessian_lt_zero_of_not_isMinOn`: existence of a strict
  negative-curvature direction at every non-global critical point.
- `Papers.arxiv_2209_09211.strictSaddle_of_not_isLocalMin`,
  `Papers.arxiv_2209_09211.isMinOn_of_isLocalMin`,
  `Papers.arxiv_2209_09211.satisfiesNeuralCollapse_of_isLocalMin`,
  `Papers.arxiv_2209_09211.ceManifoldObjective_eq_optimal_of_isLocalMin`: strict-saddle property,
  no spurious local minima, and Neural Collapse characterization of local minimizers.
- `Papers.arxiv_2209_09211.nonGlobalCriticalPoint_witness`,
  `Papers.arxiv_2209_09211.globalMin_landscape_witness`,
  `Papers.arxiv_2209_09211.prop_negative_curva_case2_counterexample`: rotational-degeneracy
  witness, global-minimizer non-vacuity witness, and Case 2 singular-vector counterexample.

## Source correspondence

- `Sections_revised_main/appendix.tex`, lines 457–479 (`\label{lem:common a}`):
  `exists_unit_orthogonal_forall_temp`, `exists_unit_orthogonal_and_sum_inner_sq_lt`.
- `Sections_revised_main/appendix.tex`, lines 496–598 (`\label{prop:negative curva}`):
  `exists_hessian_lt_zero_of_not_isMinOn`, `prop_negative_curva_case2_counterexample`.
- `Sections_revised_main/results.tex`, lines 46–56 (`\label{thm:ce landscape}`):
  `strictSaddle_of_not_isLocalMin`, `isMinOn_of_isLocalMin`,
  `satisfiesNeuralCollapse_of_isLocalMin`, `ceManifoldObjective_eq_optimal_of_isLocalMin`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_09211

open Bundle Manifold
open scoped BigOperators InnerProductSpace Matrix TauCeti

private theorem inner_frameCol_real {d m n : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin n) ℝ) (j : Fin m) (k : Fin n) :
    ⟪Matrix.frameCol A j, Matrix.frameCol B k⟫_ℝ = (Aᵀ * B) j k := by
  simp [PiLp.inner_apply, Matrix.frameCol_apply, Matrix.mul_apply, mul_comm]

private theorem sum_inner_frameCol_sq_eq {d N : ℕ} (H : Matrix (Fin d) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ idx : Fin N, ⟪Matrix.frameCol H idx, x⟫_ℝ ^ 2 = ‖Hᵀ.toEuclideanLin x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hcoord : (Hᵀ.toEuclideanLin x).ofLp idx = ⟪Matrix.frameCol H idx, x⟫_ℝ := by
    change (Hᵀ *ᵥ x.ofLp) idx = _
    simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, Matrix.frameCol_apply, mul_comm]
  rw [Real.norm_eq_abs, sq_abs, hcoord]

private theorem inner_transpose_toEuclideanLin {d N : ℕ} (H : Matrix (Fin d) (Fin N) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪Hᵀ.toEuclideanLin x, Hᵀ.toEuclideanLin y⟫_ℝ = ⟪x, (H * Hᵀ).toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change ∑ idx : Fin N, (Hᵀ *ᵥ y.ofLp) idx * (Hᵀ *ᵥ x.ofLp) idx =
    ∑ r : Fin d, ((H * Hᵀ) *ᵥ y.ofLp) r * x.ofLp r
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private theorem altSign_sq (k : ℕ) : (if k % 2 = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by
  split_ifs <;> norm_num

private theorem sum_altSign (K : ℕ) :
    ∑ k : Fin K, (if k.1 % 2 = 0 then (1 : ℝ) else -1) = ((K % 2 : ℕ) : ℝ) := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm, Nat.add_mod]

/-! ### Spectral Orthogonal Vector (`\ref{lem:common a}`) -/

/-- Uniform-in-temperature existence of a unit vector `a ⊥ w` with small projection onto `Hᵀ`
simultaneously for all `0 < τ < landscapeTempBound d K`, whenever `2 ≤ d`, `1 ≤ K`, and `1 ≤ n`. -/
theorem exists_unit_orthogonal_forall_temp (d K n : ℕ) (hd : 2 ≤ d) (hK : 1 ≤ K) (hn : 1 ≤ n)
    (H : Matrix (Fin d) (Fin (K * n)) ℝ) (hH : Matrix.IsOblique H)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∃ a : EuclideanSpace ℝ (Fin d),
      ‖a‖ = 1 ∧ ⟪a, w⟫_ℝ = 0 ∧
        ∀ τ : ℝ, 0 < τ → τ < landscapeTempBound d K →
          ∑ idx : Fin (K * n), ⟪Matrix.frameCol H idx, a⟫_ℝ ^ 2 <
            2 * ((K * n : ℕ) : ℝ) / (τ * (1 + ((K % 2 : ℕ) : ℝ) / (K : ℝ)) + 2) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hc_pos : 0 < 1 + ((K % 2 : ℕ) : ℝ) / (K : ℝ) := by positivity
  rcases eq_or_lt_of_le hd with rfl | hd3
  · let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ ({w} : Set _)
    have hfin_U : Module.finrank ℝ U ≤ 1 :=
      (finrank_span_le_card ({w} : Set (EuclideanSpace ℝ (Fin 2)))).trans (by simp)
    have hfin_add := Submodule.finrank_add_finrank_orthogonal U
    rw [finrank_euclideanSpace_fin] at hfin_add
    have hfin_orth : 0 < Module.finrank ℝ Uᗮ := by omega
    have hU_ne_bot : Uᗮ ≠ ⊥ := fun h ↦ by rw [h] at hfin_orth; simp at hfin_orth
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne_bot
    let a : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
    have ha_norm : ‖a‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    have ha_orth : ⟪a, w⟫_ℝ = 0 := by
      have hw_orth : ⟪w, a⟫_ℝ = 0 :=
        (Uᗮ.smul_mem _ hv_mem) w (Submodule.subset_span (Set.mem_singleton w))
      exact (real_inner_comm _ _).trans hw_orth
    refine ⟨a, ha_norm, ha_orth, fun τ hτ0 hτ ↦ ?_⟩
    rw [landscapeTempBound_def] at hτ
    norm_num at hτ
    linarith
  · have hN_pos : (0 : ℝ) < ((K * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hK hn
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      linarith
    let c : ℝ := 1 + ((K % 2 : ℕ) : ℝ) / (K : ℝ)
    let Γ₀ : ℝ := ((K * n : ℕ) : ℝ) / ((d : ℝ) - 1)
    let S : Matrix (Fin d) (Fin d) ℝ := H * Hᵀ
    have hS : S.IsHermitian := by
      have hEq : S = H * Hᴴ := by dsimp [S]; rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [hEq]; exact Matrix.isHermitian_mul_conjTranspose_self H
    let b := hS.eigenvectorBasis
    let ev := hS.eigenvalues
    have hev_eq : ∀ i : Fin d, ev i = ‖Hᵀ.toEuclideanLin (b i)‖ ^ 2 := fun i ↦ by
      have h1 := hS.eigenvalues_eq i
      have h2 : RCLike.re (dotProduct (star ⇑(b i)) (S *ᵥ ⇑(b i))) =
          ⟪b i, S.toEuclideanLin (b i)⟫_ℝ := by
        simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
      dsimp only [ev]
      rw [h1, h2, ← inner_transpose_toEuclideanLin, real_inner_self_eq_norm_sq]
    have hev_nn : ∀ i : Fin d, 0 ≤ ev i := fun i ↦ by rw [hev_eq i]; exact sq_nonneg _
    have htr_ev : ∑ i : Fin d, ev i = ((K * n : ℕ) : ℝ) := by
      have h1 := hS.trace_eq_sum_eigenvalues
      have h2 : S.trace = (Hᵀ * H).trace := Matrix.trace_mul_comm H Hᵀ
      have h3 : (Hᵀ * H).trace = ((K * n : ℕ) : ℝ) := by
        have hdiag := Matrix.isOblique_iff_diag_transpose_mul_self.mp hH
        simp only [Matrix.trace, Matrix.diag_apply]
        simp_rw [show ∀ idx : Fin (K * n), (Hᵀ * H) idx idx = 1 from fun idx ↦ congrFun hdiag idx]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [← h3, ← h2]; exact h1.symm
    let large : Finset (Fin d) := Finset.univ.filter fun i ↦ Γ₀ < ev i
    let small : Finset (Fin d) := Finset.univ.filter fun i ↦ ev i ≤ Γ₀
    have hlarge_lt : large.card < d - 1 := by
      by_contra hge
      have hcard_ge : d - 1 ≤ large.card := Nat.le_of_not_lt hge
      have hlarge_ne : large.Nonempty := Finset.card_pos.mp (by omega)
      have hlt_sum : ∑ _i ∈ large, Γ₀ < ∑ i ∈ large, ev i :=
        Finset.sum_lt_sum_of_nonempty hlarge_ne fun i hi ↦ (Finset.mem_filter.mp hi).2
      have hsum_le : ∑ i ∈ large, ev i ≤ ((K * n : ℕ) : ℝ) := by
        rw [← htr_ev]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ hev_nn i
      have hN_le : ((K * n : ℕ) : ℝ) ≤ ∑ _i ∈ large, Γ₀ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hd_cast : ((d - 1 : ℕ) : ℝ) * Γ₀ = ((K * n : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          dsimp [Γ₀]
          exact mul_div_cancel₀ _ hd1_pos.ne'
        rw [← hd_cast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ge)
          (div_pos hN_pos hd1_pos).le
      linarith
    have hpart : large.card + small.card = d := by
      have hsdiff : small = Finset.univ \ large := by ext i; simp [small, large, not_lt]
      have hle_d : large.card ≤ d := (Finset.card_le_univ large).trans_eq (Fintype.card_fin d)
      rw [hsdiff, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
        Fintype.card_fin]
      exact Nat.add_sub_of_le hle_d
    obtain ⟨i₁, hi₁, i₂, hi₂, hi_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < small.card)
    have hev₁ : ev i₁ ≤ Γ₀ := (Finset.mem_filter.mp hi₁).2
    have hev₂ : ev i₂ ≤ Γ₀ := (Finset.mem_filter.mp hi₂).2
    let v₁ : EuclideanSpace ℝ (Fin d) := b i₁
    let v₂ : EuclideanSpace ℝ (Fin d) := b i₂
    let x₁ : ℝ := ⟪v₁, w⟫_ℝ
    let x₂ : ℝ := ⟪v₂, w⟫_ℝ
    have ⟨c₁, c₂, hc_sq, hc_orth⟩ :
        ∃ c₁ c₂ : ℝ, c₁ ^ 2 + c₂ ^ 2 = 1 ∧ c₁ * x₁ + c₂ * x₂ = 0 := by
      by_cases h0 : x₁ ^ 2 + x₂ ^ 2 = 0
      · exact ⟨1, 0, by norm_num, by simp [(by nlinarith : x₁ = 0), (by nlinarith : x₂ = 0)]⟩
      · have hpos : 0 < x₁ ^ 2 + x₂ ^ 2 :=
          lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h0)
        let r : ℝ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
        refine ⟨x₂ / r, -x₁ / r, ?_, by ring⟩
        rw [div_pow, div_pow, neg_sq, ← add_div, add_comm (x₂ ^ 2), Real.sq_sqrt hpos.le,
          div_self hpos.ne']
    let a : EuclideanSpace ℝ (Fin d) := c₁ • v₁ + c₂ • v₂
    have hv_self : ∀ i : Fin d, ⟪b i, b i⟫_ℝ = 1 := fun i ↦ by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    have ha_norm : ‖a‖ = 1 := by
      have hsq : ‖a‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [a, v₁, v₂]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hv_self, b.orthonormal.2 hi_ne, b.orthonormal.2 hi_ne.symm]
        nlinarith
      rw [← Real.sqrt_sq (norm_nonneg a), hsq, Real.sqrt_one]
    have ha_orth : ⟪a, w⟫_ℝ = 0 := by
      simp only [a, inner_add_left, inner_smul_left, RCLike.conj_to_real]; exact hc_orth
    have hHt_inner : ∀ i j : Fin d,
        ⟪Hᵀ.toEuclideanLin (b i), Hᵀ.toEuclideanLin (b j)⟫_ℝ = ev j * ⟪b i, b j⟫_ℝ := fun i j ↦ by
      have hS_eig : S.toEuclideanLin (b j) = ev j • b j := by
        ext r; change (S *ᵥ (b j).ofLp) r = ev j * (b j).ofLp r
        rw [hS.mulVec_eigenvectorBasis j]; rfl
      rw [inner_transpose_toEuclideanLin, hS_eig, inner_smul_right]
    have hHa_eq : ∑ idx : Fin (K * n), ⟪Matrix.frameCol H idx, a⟫_ℝ ^ 2 =
        c₁ ^ 2 * ev i₁ + c₂ ^ 2 * ev i₂ := by
      rw [sum_inner_frameCol_sq_eq, ← real_inner_self_eq_norm_sq]
      dsimp only [a, v₁, v₂]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, hHt_inner, hv_self, b.orthonormal.2 hi_ne,
        b.orthonormal.2 hi_ne.symm]
      ring
    have hHa_le : ∑ idx : Fin (K * n), ⟪Matrix.frameCol H idx, a⟫_ℝ ^ 2 ≤ Γ₀ := by
      rw [hHa_eq]
      calc c₁ ^ 2 * ev i₁ + c₂ ^ 2 * ev i₂
          ≤ c₁ ^ 2 * Γ₀ + c₂ ^ 2 * Γ₀ :=
            add_le_add (mul_le_mul_of_nonneg_left hev₁ (sq_nonneg _))
              (mul_le_mul_of_nonneg_left hev₂ (sq_nonneg _))
        _ = Γ₀ := by rw [← add_mul, hc_sq, one_mul]
    refine ⟨a, ha_norm, ha_orth, fun τ hτ0 hτ ↦ ?_⟩
    rw [landscapeTempBound_def] at hτ
    have hdenom_pos : 0 < τ * c + 2 := by positivity
    have hlt_denom : τ * c + 2 < 2 * ((d : ℝ) - 1) := by
      have hmul : τ * c < 2 * ((d : ℝ) - 2) := (lt_mul_inv_iff₀ hc_pos).mp hτ
      linarith
    have hΓ₀_eq : Γ₀ = 2 * ((K * n : ℕ) : ℝ) / (2 * ((d : ℝ) - 1)) := by
      dsimp [Γ₀]; field_simp [hd1_pos.ne']
    exact hHa_le.trans_lt (hΓ₀_eq ▸ div_lt_div_of_pos_left (by positivity) hdenom_pos hlt_denom)

/-- Existence of a unit vector `a ⊥ w` with small projection onto `Hᵀ` whenever
`0 < τ < landscapeTempBound d K`. -/
theorem exists_unit_orthogonal_and_sum_inner_sq_lt (d K n : ℕ) (hK : 1 ≤ K) (hn : 1 ≤ n)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < landscapeTempBound d K)
    (H : Matrix (Fin d) (Fin (K * n)) ℝ) (hH : Matrix.IsOblique H)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∃ a : EuclideanSpace ℝ (Fin d),
      ‖a‖ = 1 ∧ ⟪a, w⟫_ℝ = 0 ∧
        ∑ idx : Fin (K * n), ⟪Matrix.frameCol H idx, a⟫_ℝ ^ 2 <
          2 * ((K * n : ℕ) : ℝ) / (τ * (1 + ((K % 2 : ℕ) : ℝ) / (K : ℝ)) + 2) := by
  have hd3 : 3 ≤ d := by
    by_contra hd2
    have hd_le : (d : ℝ) ≤ 2 := by exact_mod_cast (by omega : d ≤ 2)
    have hc_pos : 0 < 1 + ((K % 2 : ℕ) : ℝ) / (K : ℝ) := by positivity
    rw [landscapeTempBound_def] at hτ
    have hbound_le : 2 * ((d : ℝ) - 2) * (1 + ((K % 2 : ℕ) : ℝ) / (K : ℝ))⁻¹ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith))
        (inv_nonneg.mpr hc_pos.le)
    linarith
  obtain ⟨a, ha_norm, ha_orth, ha_bound⟩ :=
    exists_unit_orthogonal_forall_temp d K n (by omega) hK hn H hH w
  exact ⟨a, ha_norm, ha_orth, ha_bound τ hτ0 hτ⟩

/-! ### Negative Curvature at Non-Global Critical Points (`\ref{prop:negative curva}`) -/

private theorem exists_hessian_lt_zero_of_betaVec_eq_zero {d K n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < landscapeTempBound d K) {p : UFMManifold d K n}
    (hp : p ∈ TauCeti.criticalPoints (ufmModel d K n) (ceManifoldObjective d K n τ))
    (hbeta : ∃ idx : Fin (K * n), betaVec τ (pointMatrix p.1) (pointMatrix p.2) idx = 0) :
    ∃ Δ : TangentSpace (ufmModel d K n) p,
      TauCeti.Manifold.hessian (ufmModel d K n) (ceManifoldObjective d K n τ) p Δ Δ < 0 := by
  set W := pointMatrix p.1
  set H := pointMatrix p.2
  set M := τ • (Wᵀ * H)
  set G := logitGradMatrix K n M
  obtain ⟨w, _, hW_col, hβ_zero⟩ := exists_frameCol_eq_of_betaVec_eq_zero hK hτ0.ne' hp hbeta
  obtain ⟨a, ha, haw, hHa_lt⟩ := exists_unit_orthogonal_and_sum_inner_sq_lt d K n (by omega) hn
    hτ0 hτ H (pointMatrix_isOblique p.2) w
  let u : Fin K → ℝ := fun k ↦ if k.1 % 2 = 0 then (1 : ℝ) else -1
  have hu_sq : ∀ k : Fin K, u k ^ 2 = 1 := fun k ↦ altSign_sq k.1
  have hu_sum : ∑ k : Fin K, u k = ((K % 2 : ℕ) : ℝ) := sum_altSign K
  let c : Fin (K * n) → ℝ := fun idx ↦ ⟪Matrix.frameCol H idx, a⟫_ℝ
  have hc_comm : ∀ idx : Fin (K * n), ⟪a, Matrix.frameCol H idx⟫_ℝ = c idx :=
    fun idx ↦ real_inner_comm _ _
  have hwa : ⟪w, a⟫_ℝ = 0 := (real_inner_comm _ _).trans haw
  let ΔW : Matrix (Fin d) (Fin K) ℝ := Matrix.of fun r k ↦ a r * u k
  let ΔH : Matrix (Fin d) (Fin (K * n)) ℝ :=
    Matrix.of fun r idx ↦ u (sampleClass idx) * (a r - c idx * H r idx)
  have hΔW_col : ∀ k : Fin K, Matrix.frameCol ΔW k = u k • a := fun k ↦ by
    ext r; simp [ΔW, Matrix.frameCol_apply, mul_comm]
  have hΔH_col : ∀ idx : Fin (K * n),
      Matrix.frameCol ΔH idx = u (sampleClass idx) • (a - c idx • Matrix.frameCol H idx) :=
    fun idx ↦ by ext r; simp [ΔH, Matrix.frameCol_apply, mul_comm]
  have hΔW_ob : IsObliqueTangentMatrix W ΔW := isObliqueTangentMatrix_iff.mpr fun k ↦ by
    rw [hW_col k, hΔW_col k, inner_smul_right, hwa, mul_zero]
  have hΔH_ob : IsObliqueTangentMatrix H ΔH := isObliqueTangentMatrix_iff.mpr fun idx ↦ by
    rw [hΔH_col idx, inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_frameCol_pointMatrix p.2 idx, one_pow, mul_one]
    dsimp only [c]; rw [sub_self, mul_zero]
  let Δ : TangentSpace (ufmModel d K n) p := mkUFMTangent p ΔW ΔH hΔW_ob hΔH_ob
  have hM_col : ∀ idx : Fin (K * n),
      Matrix.frameCol M idx = fun _ : Fin K ↦ τ * ⟪w, Matrix.frameCol H idx⟫_ℝ := fun idx ↦ by
    ext ℓ; dsimp only [M]
    rw [Matrix.frameCol_apply, Matrix.smul_apply, smul_eq_mul, ← inner_frameCol_real, hW_col ℓ]
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hN_pos : (0 : ℝ) < ((K * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hK1 hn
  have h1sub_pos : 0 < 1 - ((K % 2 : ℕ) : ℝ) / (K : ℝ) := by
    have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hrMod : ((K % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : K % 2 ≤ 1)
    linarith [(div_lt_one hK_pos).mpr (by linarith : ((K % 2 : ℕ) : ℝ) < K)]
  have hhess1 :
      logitHessianBilin K n M (τ • (Wᵀ * ΔH + ΔWᵀ * H)) (τ • (Wᵀ * ΔH + ΔWᵀ * H)) =
        ((K * n : ℕ) : ℝ)⁻¹ * τ ^ 2 *
          (1 - ((K % 2 : ℕ) : ℝ) / (K : ℝ)) * (1 + ((K % 2 : ℕ) : ℝ) / (K : ℝ)) *
          ∑ idx : Fin (K * n), c idx ^ 2 := by
    rw [logitHessianBilin_def]
    have hterm : ∀ idx : Fin (K * n),
        ceSampleHessianBilin (Matrix.frameCol M idx)
          (Matrix.frameCol (τ • (Wᵀ * ΔH + ΔWᵀ * H)) idx)
          (Matrix.frameCol (τ • (Wᵀ * ΔH + ΔWᵀ * H)) idx) =
          τ ^ 2 * (1 - ((K % 2 : ℕ) : ℝ) / (K : ℝ)) * (1 + ((K % 2 : ℕ) : ℝ) / (K : ℝ)) *
            c idx ^ 2 := fun idx ↦ by
      let s : ℝ := τ * ⟪w, Matrix.frameCol ΔH idx⟫_ℝ
      have hcol : Matrix.frameCol (τ • (Wᵀ * ΔH + ΔWᵀ * H)) idx =
          fun ℓ : Fin K ↦ s + (τ * c idx) * u ℓ := by
        ext ℓ
        rw [Matrix.frameCol_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
          ← inner_frameCol_real, ← inner_frameCol_real, hW_col ℓ, hΔW_col ℓ, inner_smul_left,
          RCLike.conj_to_real, hc_comm idx]
        dsimp [s]; ring
      rw [hM_col idx, hcol, ceSampleHessianBilin_const hK1]
      have hsum_v : ∑ ℓ : Fin K, (s + (τ * c idx) * u ℓ) =
          (K : ℝ) * s + (τ * c idx) * ((K % 2 : ℕ) : ℝ) := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, hu_sum]
      have hsum_vsq : ∑ ℓ : Fin K, (s + (τ * c idx) * u ℓ) * (s + (τ * c idx) * u ℓ) =
          (K : ℝ) * s ^ 2 + 2 * s * (τ * c idx) * ((K % 2 : ℕ) : ℝ) +
            (τ * c idx) ^ 2 * (K : ℝ) := by
        have hsq_term : ∀ ℓ : Fin K,
            (s + (τ * c idx) * u ℓ) * (s + (τ * c idx) * u ℓ) =
              s ^ 2 + 2 * s * (τ * c idx) * u ℓ + (τ * c idx) ^ 2 * 1 :=
          fun ℓ ↦ by nlinarith [hu_sq ℓ]
        simp_rw [hsq_term, Finset.sum_add_distrib, ← Finset.mul_sum, hu_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hsum_vsq, hsum_v]; field_simp [hK_pos.ne']; ring
    simp_rw [hterm, ← Finset.mul_sum]; ring
  have htr_eq : (Gᵀ * (ΔWᵀ * ΔH)).trace =
      ∑ idx : Fin (K * n), ((K * n : ℕ) : ℝ)⁻¹ * (1 - c idx ^ 2) *
        (u (sampleClass idx) * ((K % 2 : ℕ) : ℝ) / (K : ℝ) - 1) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
    have hΔ_entry : ∀ ℓ : Fin K,
        (ΔWᵀ * ΔH) ℓ idx = u ℓ * u (sampleClass idx) * (1 - c idx ^ 2) := fun ℓ ↦ by
      rw [← inner_frameCol_real, hΔW_col ℓ, hΔH_col idx, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ha,
        one_pow, hc_comm idx]
      ring
    have hG_entry : ∀ ℓ : Fin K, G ℓ idx =
        ((K * n : ℕ) : ℝ)⁻¹ * ((K : ℝ)⁻¹ - if ℓ = sampleClass idx then 1 else 0) := fun ℓ ↦ by
      dsimp [G]; rw [logitGradMatrix_apply, hM_col idx, Finset.softmax_const ⟨ℓ, Finset.mem_univ ℓ⟩]
      simp only [Finset.card_univ, Fintype.card_fin]
    simp_rw [hG_entry, hΔ_entry]
    have hsum_ℓ : ∑ ℓ : Fin K, ((K : ℝ)⁻¹ - if ℓ = sampleClass idx then (1 : ℝ) else 0) *
        u ℓ = (K : ℝ)⁻¹ * ((K % 2 : ℕ) : ℝ) - u (sampleClass idx) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_sum]; simp
    have hfact :
        ∑ ℓ : Fin K,
            ((K * n : ℕ) : ℝ)⁻¹ * ((K : ℝ)⁻¹ - if ℓ = sampleClass idx then 1 else 0) *
              (u ℓ * u (sampleClass idx) * (1 - c idx ^ 2)) =
          ((K * n : ℕ) : ℝ)⁻¹ * (1 - c idx ^ 2) * u (sampleClass idx) *
            ∑ ℓ : Fin K, ((K : ℝ)⁻¹ - if ℓ = sampleClass idx then (1 : ℝ) else 0) * u ℓ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
    have hu2 : u (sampleClass idx) * u (sampleClass idx) = 1 := by
      simpa [sq] using hu_sq (sampleClass idx)
    rw [hfact, hsum_ℓ, mul_sub, mul_assoc _ (u (sampleClass idx)) (u (sampleClass idx)), hu2]
    ring
  have hidx_le : ∀ idx : Fin (K * n),
      ((K * n : ℕ) : ℝ)⁻¹ * (1 - c idx ^ 2) *
          (u (sampleClass idx) * ((K % 2 : ℕ) : ℝ) / (K : ℝ) - 1) ≤
        -((K * n : ℕ) : ℝ)⁻¹ * (1 - ((K % 2 : ℕ) : ℝ) / (K : ℝ)) * (1 - c idx ^ 2) := by
    intro idx
    have hc_le : |c idx| ≤ 1 := (abs_real_inner_le_norm (Matrix.frameCol H idx) a).trans_eq (by
      rw [norm_frameCol_pointMatrix p.2 idx, ha, mul_one])
    have h1c_nn : 0 ≤ 1 - c idx ^ 2 := sub_nonneg.mpr (by
      rw [← sq_abs]; nlinarith [hc_le, abs_nonneg (c idx)])
    have hu_le : u (sampleClass idx) ≤ 1 := by dsimp [u]; split_ifs <;> norm_num
    have hfac_le : u (sampleClass idx) * ((K % 2 : ℕ) : ℝ) / (K : ℝ) - 1 ≤
        -(1 - ((K % 2 : ℕ) : ℝ) / (K : ℝ)) := by
      rw [mul_div_assoc]
      linarith [mul_le_mul_of_nonneg_right hu_le (div_nonneg (Nat.cast_nonneg (K % 2)) hK_pos.le)]
    exact (mul_le_mul_of_nonneg_left hfac_le
      (mul_nonneg (inv_nonneg.mpr hN_pos.le) h1c_nn)).trans_eq (by ring)
  have htr_le : (Gᵀ * (ΔWᵀ * ΔH)).trace ≤
      -((K * n : ℕ) : ℝ)⁻¹ * (1 - ((K % 2 : ℕ) : ℝ) / (K : ℝ)) *
        (((K * n : ℕ) : ℝ) - ∑ idx : Fin (K * n), c idx ^ 2) := by
    rw [htr_eq]
    refine (Finset.sum_le_sum fun idx _ ↦ hidx_le idx).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hhess2 :
      2 * τ * (Gᵀ * (ΔWᵀ * ΔH)).trace ≤
        -2 * τ * ((K * n : ℕ) : ℝ)⁻¹ * (1 - ((K % 2 : ℕ) : ℝ) / (K : ℝ)) *
          (((K * n : ℕ) : ℝ) - ∑ idx : Fin (K * n), c idx ^ 2) :=
    (mul_le_mul_of_nonneg_left htr_le (by positivity)).trans_eq (by ring)
  have hhess3 : ∑ k : Fin K, alphaVec τ W H k * ‖Matrix.frameCol ΔW k‖ ^ 2 = 0 := by
    have hnorm : ∀ k : Fin K, ‖Matrix.frameCol ΔW k‖ ^ 2 = 1 := fun k ↦ by
      rw [hΔW_col k, norm_smul, Real.norm_eq_abs, ha, mul_one, sq_abs, hu_sq k]
    dsimp only [W, H]
    simp_rw [hnorm, mul_one, sum_alphaVec_eq_sum_betaVec, hβ_zero, Finset.sum_const_zero]
  have hhess4 : ∑ idx : Fin (K * n), betaVec τ W H idx * ‖Matrix.frameCol ΔH idx‖ ^ 2 = 0 := by
    dsimp only [W, H]; simp [hβ_zero]
  have hhess_le :
      TauCeti.Manifold.hessian (ufmModel d K n) (ceManifoldObjective d K n τ) p Δ Δ ≤
        ((K * n : ℕ) : ℝ)⁻¹ * τ * (1 - ((K % 2 : ℕ) : ℝ) / (K : ℝ)) *
          ((τ * (1 + ((K % 2 : ℕ) : ℝ) / (K : ℝ)) + 2) * (∑ idx : Fin (K * n), c idx ^ 2) -
            2 * ((K * n : ℕ) : ℝ)) := by
    have hself := hessian_ceManifoldObjective_self τ p Δ
    simp only [Δ, ufmTangentW_mkUFMTangent, ufmTangentH_mkUFMTangent] at hself
    change TauCeti.Manifold.hessian (ufmModel d K n) (ceManifoldObjective d K n τ) p Δ Δ =
      logitHessianBilin K n M (τ • (Wᵀ * ΔH + ΔWᵀ * H)) (τ • (Wᵀ * ΔH + ΔWᵀ * H)) +
        2 * τ * (Gᵀ * (ΔWᵀ * ΔH)).trace -
        τ * ∑ k : Fin K, alphaVec τ W H k * ‖Matrix.frameCol ΔW k‖ ^ 2 -
        τ * ∑ idx : Fin (K * n), betaVec τ W H idx * ‖Matrix.frameCol ΔH idx‖ ^ 2 at hself
    rw [hself, hhess1, hhess3, hhess4, mul_zero, sub_zero, sub_zero]
    linarith
  have hneg :
      (τ * (1 + ((K % 2 : ℕ) : ℝ) / (K : ℝ)) + 2) * (∑ idx : Fin (K * n), c idx ^ 2) -
        2 * ((K * n : ℕ) : ℝ) < 0 := by
    have hdenom_pos : 0 < τ * (1 + ((K % 2 : ℕ) : ℝ) / (K : ℝ)) + 2 := by positivity
    linarith [(lt_div_iff₀' hdenom_pos).mp hHa_lt]
  have hpos_pref : 0 < ((K * n : ℕ) : ℝ)⁻¹ * τ * (1 - ((K % 2 : ℕ) : ℝ) / (K : ℝ)) :=
    mul_pos (mul_pos (inv_pos.mpr hN_pos) hτ0) h1sub_pos
  exact ⟨Δ, lt_of_le_of_lt hhess_le (mul_neg_of_pos_of_neg hpos_pref hneg)⟩

private theorem exists_hessian_lt_zero_of_betaVec_ne_zero {d K n : ℕ} (hd : K < d)
    {τ : ℝ} (hτ0 : 0 < τ) {p : UFMManifold d K n}
    (hp : p ∈ TauCeti.criticalPoints (ufmModel d K n) (ceManifoldObjective d K n τ))
    (hnotmin : ¬ IsMinOn (ceManifoldObjective d K n τ) Set.univ p)
    (hbeta : ∀ idx : Fin (K * n), betaVec τ (pointMatrix p.1) (pointMatrix p.2) idx ≠ 0) :
    ∃ Δ : TangentSpace (ufmModel d K n) p,
      TauCeti.Manifold.hessian (ufmModel d K n) (ceManifoldObjective d K n τ) p Δ Δ < 0 := by
  set W := pointMatrix p.1
  set H := pointMatrix p.2
  set M := τ • (Wᵀ * H)
  set G := logitGradMatrix K n M
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range (Matrix.frameCol W))
  have hfin_U : Module.finrank ℝ U ≤ K :=
    (finrank_span_le_card _).trans <|
      (Finset.card_le_card (s := (Set.range (Matrix.frameCol W)).toFinset)
        (t := Finset.image (Matrix.frameCol W) Finset.univ) fun v hv ↦ by
          rw [Set.mem_toFinset, Set.mem_range] at hv; obtain ⟨k, rfl⟩ := hv
          exact Finset.mem_image_of_mem _ (Finset.mem_univ k)).trans
        (Finset.card_image_le.trans_eq (Finset.card_fin K))
  have hfin_add := Submodule.finrank_add_finrank_orthogonal U
  rw [finrank_euclideanSpace_fin] at hfin_add
  have hfin_orth : 0 < Module.finrank ℝ Uᗮ := by omega
  have hU_ne_bot : Uᗮ ≠ ⊥ := fun h ↦ by rw [h] at hfin_orth; simp at hfin_orth
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne_bot
  let a : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  have ha_norm : ‖a‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  have ha_mem : a ∈ Uᗮ := Uᗮ.smul_mem _ hv_mem
  have haW : ∀ k : Fin K, ⟪Matrix.frameCol W k, a⟫_ℝ = 0 := fun k ↦
    ha_mem (Matrix.frameCol W k) (Submodule.subset_span (Set.mem_range_self k))
  have haH : ∀ idx : Fin (K * n), ⟪Matrix.frameCol H idx, a⟫_ℝ = 0 := fun idx ↦ by
    have hcol : Matrix.frameCol (W * G) idx = betaVec τ W H idx • Matrix.frameCol H idx :=
      (criticalPoints_eq_betaVec_smul_frameCol hp hτ0.ne').1 idx
    have hWG_orth : ⟪Matrix.frameCol (W * G) idx, a⟫_ℝ = 0 := by
      have hlin : Matrix.frameCol (W * G) idx = ∑ k : Fin K, G k idx • Matrix.frameCol W k := by
        ext r; simp [Matrix.frameCol_apply, Matrix.mul_apply, mul_comm]
      rw [hlin, sum_inner]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [inner_smul_left, RCLike.conj_to_real, haW k, mul_zero]
    rw [hcol, inner_smul_left, RCLike.conj_to_real] at hWG_orth
    exact (mul_eq_zero.mp hWG_orth).resolve_left (hbeta idx)
  rw [isMinOn_univ_iff] at hnotmin; push Not at hnotmin; obtain ⟨p', hp'⟩ := hnotmin
  set W' := pointMatrix p'.1
  set H' := pointMatrix p'.2
  let ΔW : Fin d → Matrix (Fin d) (Fin K) ℝ := fun r ↦ Matrix.of fun s k ↦ a s * W' r k
  let ΔH : Fin d → Matrix (Fin d) (Fin (K * n)) ℝ :=
    fun r ↦ Matrix.of fun s idx ↦ a s * H' r idx
  have hΔW_col : ∀ r k, Matrix.frameCol (ΔW r) k = W' r k • a := fun r k ↦ by
    ext s; simp [ΔW, Matrix.frameCol_apply, mul_comm]
  have hΔH_col : ∀ r idx, Matrix.frameCol (ΔH r) idx = H' r idx • a := fun r idx ↦ by
    ext s; simp [ΔH, Matrix.frameCol_apply, mul_comm]
  have hΔW_ob : ∀ r : Fin d, IsObliqueTangentMatrix W (ΔW r) := fun r ↦
    isObliqueTangentMatrix_iff.mpr fun k ↦ by
      rw [hΔW_col r k, inner_smul_right, haW k, mul_zero]
  have hΔH_ob : ∀ r : Fin d, IsObliqueTangentMatrix H (ΔH r) := fun r ↦
    isObliqueTangentMatrix_iff.mpr fun idx ↦ by
      rw [hΔH_col r idx, inner_smul_right, haH idx, mul_zero]
  let Δ : Fin d → TangentSpace (ufmModel d K n) p :=
    fun r ↦ mkUFMTangent p (ΔW r) (ΔH r) (hΔW_ob r) (hΔH_ob r)
  have hrow_hess : ∀ r : Fin d,
      TauCeti.Manifold.hessian (ufmModel d K n) (ceManifoldObjective d K n τ) p (Δ r) (Δ r) =
        2 * τ * (Gᵀ * ((ΔW r)ᵀ * ΔH r)).trace -
          τ * ∑ k : Fin K, alphaVec τ W H k * ‖Matrix.frameCol (ΔW r) k‖ ^ 2 -
          τ * ∑ idx : Fin (K * n), betaVec τ W H idx * ‖Matrix.frameCol (ΔH r) idx‖ ^ 2 := by
    intro r
    have hself := hessian_ceManifoldObjective_self τ p (Δ r)
    simp only [Δ, ufmTangentW_mkUFMTangent, ufmTangentH_mkUFMTangent] at hself
    change TauCeti.Manifold.hessian (ufmModel d K n) (ceManifoldObjective d K n τ) p
        (Δ r) (Δ r) =
      logitHessianBilin K n M (τ • (Wᵀ * ΔH r + (ΔW r)ᵀ * H))
        (τ • (Wᵀ * ΔH r + (ΔW r)ᵀ * H)) +
        2 * τ * (Gᵀ * ((ΔW r)ᵀ * ΔH r)).trace -
        τ * ∑ k : Fin K, alphaVec τ W H k * ‖Matrix.frameCol (ΔW r) k‖ ^ 2 -
        τ * ∑ idx : Fin (K * n), betaVec τ W H idx * ‖Matrix.frameCol (ΔH r) idx‖ ^ 2 at hself
    have hWΔH : Wᵀ * ΔH r = 0 := by
      ext k idx
      rw [← inner_frameCol_real, hΔH_col r idx, inner_smul_right, haW k, mul_zero]; rfl
    have hΔWH : (ΔW r)ᵀ * H = 0 := by
      ext k idx
      have haH' : ⟪a, Matrix.frameCol H idx⟫_ℝ = 0 := (real_inner_comm _ _).trans (haH idx)
      rw [← inner_frameCol_real, hΔW_col r k, inner_smul_left, RCLike.conj_to_real,
        haH', mul_zero]; rfl
    rw [hWΔH, hΔWH, zero_add, smul_zero, logitHessianBilin_zero_left, zero_add] at hself
    exact hself
  have ha_sq : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha_norm, one_pow]
  have hsum_cross : ∑ r : Fin d, (ΔW r)ᵀ * ΔH r = W'ᵀ * H' := by
    ext k idx
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have : (∑ s : Fin d, ΔW r s k * ΔH r s idx) = ⟪a, a⟫_ℝ * (W' r k * H' r idx) := by
      simp only [ΔW, ΔH, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [this, ha_sq, one_mul]
  have hsum_col_sq : ∀ {m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ),
      Matrix.IsOblique A → ∀ j : Fin m, ∑ r : Fin d, A r j ^ 2 = 1 := fun A hA j ↦ by
    have hsq : ‖Matrix.frameCol A j‖ ^ 2 = 1 := by
      rw [Matrix.isOblique_iff.mp hA j, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    exact (Finset.sum_congr rfl fun r _ ↦ by
      rw [Real.norm_eq_abs, sq_abs, Matrix.frameCol_apply]).trans hsq
  have hsum_Wnorm : ∀ k : Fin K, ∑ r : Fin d, ‖Matrix.frameCol (ΔW r) k‖ ^ 2 = 1 := fun k ↦ by
    have hterm : ∀ r : Fin d, ‖Matrix.frameCol (ΔW r) k‖ ^ 2 = W' r k ^ 2 := fun r ↦ by
      rw [hΔW_col r k, norm_smul, Real.norm_eq_abs, ha_norm, mul_one, sq_abs]
    simp_rw [hterm]
    exact hsum_col_sq W' (pointMatrix_isOblique p'.1) k
  have hsum_Hnorm : ∀ idx : Fin (K * n),
      ∑ r : Fin d, ‖Matrix.frameCol (ΔH r) idx‖ ^ 2 = 1 := fun idx ↦ by
    have hterm : ∀ r : Fin d, ‖Matrix.frameCol (ΔH r) idx‖ ^ 2 = H' r idx ^ 2 := fun r ↦ by
      rw [hΔH_col r idx, norm_smul, Real.norm_eq_abs, ha_norm, mul_one, sq_abs]
    simp_rw [hterm]
    exact hsum_col_sq H' (pointMatrix_isOblique p'.2) idx
  have hsum_hess :
      ∑ r : Fin d, TauCeti.Manifold.hessian (ufmModel d K n)
          (ceManifoldObjective d K n τ) p (Δ r) (Δ r) =
        2 * (Gᵀ * (τ • (W'ᵀ * H') - τ • (Wᵀ * H))).trace := by
    simp_rw [hrow_hess, Finset.sum_sub_distrib]
    have h1 : ∑ r : Fin d, 2 * τ * (Gᵀ * ((ΔW r)ᵀ * ΔH r)).trace =
        2 * τ * (Gᵀ * (W'ᵀ * H')).trace := by
      rw [← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hsum_cross]
    have h2 : ∑ r : Fin d, τ * ∑ k : Fin K, alphaVec τ W H k * ‖Matrix.frameCol (ΔW r) k‖ ^ 2 =
        τ * ∑ k : Fin K, alphaVec τ W H k := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, hsum_Wnorm k, mul_one]
    have h3 : ∑ r : Fin d,
          τ * ∑ idx : Fin (K * n), betaVec τ W H idx * ‖Matrix.frameCol (ΔH r) idx‖ ^ 2 =
        τ * ∑ idx : Fin (K * n), betaVec τ W H idx := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun idx _ ↦ by rw [← Finset.mul_sum, hsum_Hnorm idx, mul_one]
    have htr_alpha : ∑ k : Fin K, alphaVec τ W H k = (Gᵀ * (Wᵀ * H)).trace := by
      rw [sum_alphaVec_eq_trace, Matrix.trace_mul_comm]
    have htr_beta : ∑ idx : Fin (K * n), betaVec τ W H idx = (Gᵀ * (Wᵀ * H)).trace := by
      rw [← sum_alphaVec_eq_sum_betaVec, htr_alpha]
    rw [h1, h2, h3, htr_alpha, htr_beta, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hconv := logitObjective_sub_ge_trace_logitGradMatrix K n M (τ • (W'ᵀ * H'))
  have hobj_lt : logitObjective K n (τ • (W'ᵀ * H')) < logitObjective K n M := by
    simpa [ceManifoldObjective_def, ceAmbientObjective_def, W, H, M, W', H'] using hp'
  have hsum_lt : ∑ r : Fin d, TauCeti.Manifold.hessian (ufmModel d K n)
      (ceManifoldObjective d K n τ) p (Δ r) (Δ r) < 0 := by
    rw [hsum_hess]; dsimp [G, M] at hconv ⊢; linarith
  by_contra hnn; push Not at hnn
  linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin d))) fun r _ ↦ hnn (Δ r)]

/-- At any critical point `p` that is not a global minimizer, there exists a tangent direction `Δ`
with strictly negative Riemannian Hessian. -/
theorem exists_hessian_lt_zero_of_not_isMinOn {d K n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n)
    (hd : K < d) {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < landscapeTempBound d K)
    {p : UFMManifold d K n}
    (hp : p ∈ TauCeti.criticalPoints (ufmModel d K n) (ceManifoldObjective d K n τ))
    (hnotmin : ¬ IsMinOn (ceManifoldObjective d K n τ) Set.univ p) :
    ∃ Δ : TangentSpace (ufmModel d K n) p,
      TauCeti.Manifold.hessian (ufmModel d K n) (ceManifoldObjective d K n τ) p Δ Δ < 0 := by
  by_cases hbeta : ∃ idx : Fin (K * n), betaVec τ (pointMatrix p.1) (pointMatrix p.2) idx = 0
  · exact exists_hessian_lt_zero_of_betaVec_eq_zero hK hn hτ0 hτ hp hbeta
  · push Not at hbeta
    exact exists_hessian_lt_zero_of_betaVec_ne_zero hd hτ0 hp hnotmin hbeta

/-! ### Global Landscape Theorem (`\ref{thm:ce landscape}`) -/

/-- Any local minimizer of `ceManifoldObjective d K n τ` is a global minimizer when `2 ≤ K`,
`1 ≤ n`, `K < d`, and `0 < τ < landscapeTempBound d K`. -/
theorem isMinOn_of_isLocalMin {d K n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (hd : K < d)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < landscapeTempBound d K) {p : UFMManifold d K n}
    (hloc : IsLocalMin (ceManifoldObjective d K n τ) p) :
    IsMinOn (ceManifoldObjective d K n τ) Set.univ p := by
  by_contra hnotmin
  have hp : p ∈ TauCeti.criticalPoints (ufmModel d K n) (ceManifoldObjective d K n τ) :=
    hloc.mem_criticalPoints
  obtain ⟨Δ, hΔ⟩ := exists_hessian_lt_zero_of_not_isMinOn hK hn hd hτ0 hτ hp hnotmin
  have hnn := TauCeti.Manifold.hessian_self_nonneg_of_isLocalMin
    (contMDiff_ceManifoldObjective (τ := τ) (r := 2) p) hloc Δ
  linarith

/-- Any critical point of `ceManifoldObjective d K n τ` that is not a local minimizer has a
strictly negative Riemannian and critical Hessian direction. Note that rotational symmetry prevents
Hessian non-degeneracy; see `nonGlobalCriticalPoint_witness`. -/
theorem strictSaddle_of_not_isLocalMin {d K n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (hd : K < d)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < landscapeTempBound d K) {p : UFMManifold d K n}
    (hp : p ∈ TauCeti.criticalPoints (ufmModel d K n) (ceManifoldObjective d K n τ))
    (hnotloc : ¬ IsLocalMin (ceManifoldObjective d K n τ) p) :
    ∃ Δ : TangentSpace (ufmModel d K n) p,
      TauCeti.Manifold.hessian (ufmModel d K n) (ceManifoldObjective d K n τ) p Δ Δ < 0 ∧
      TauCeti.criticalHessian (ufmModel d K n) (ceManifoldObjective d K n τ) p Δ Δ < 0 := by
  have hnotmin : ¬ IsMinOn (ceManifoldObjective d K n τ) Set.univ p := fun hmin ↦
    hnotloc (Filter.Eventually.of_forall (isMinOn_univ_iff.mp hmin))
  obtain ⟨Δ, hΔ⟩ := exists_hessian_lt_zero_of_not_isMinOn hK hn hd hτ0 hτ hp hnotmin
  exact ⟨Δ, hΔ, (criticalHessian_ceManifoldObjective_eq_hessian hp Δ Δ).symm ▸ hΔ⟩

/-- Every local minimizer of `ceManifoldObjective d K n τ` satisfies Neural Collapse (`NC1`–`NC3`)
when `2 ≤ K`, `1 ≤ n`, `K < d`, and `0 < τ < landscapeTempBound d K`. -/
theorem satisfiesNeuralCollapse_of_isLocalMin {d K n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (hd : K < d)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < landscapeTempBound d K) {p : UFMManifold d K n}
    (hloc : IsLocalMin (ceManifoldObjective d K n τ) p) :
    SatisfiesNeuralCollapse (pointMatrix p.1) (pointMatrix p.2) :=
  (isMinOn_ceManifoldObjective_univ_iff hK hn hd.le hτ0 p).mp
    (isMinOn_of_isLocalMin hK hn hd hτ0 hτ hloc)

/-- Every local minimizer of `ceManifoldObjective d K n τ` attains the global minimum value
`ceOptimalValue K τ` when `2 ≤ K`, `1 ≤ n`, `K < d`, and `0 < τ < landscapeTempBound d K`. -/
theorem ceManifoldObjective_eq_optimal_of_isLocalMin {d K n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n)
    (hd : K < d) {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < landscapeTempBound d K) {p : UFMManifold d K n}
    (hloc : IsLocalMin (ceManifoldObjective d K n τ) p) :
    ceManifoldObjective d K n τ p = ceOptimalValue K τ :=
  (ceManifoldObjective_ge_and_eq_iff hK hn hd.le hτ0 p).2.mpr
    (satisfiesNeuralCollapse_of_isLocalMin hK hn hd hτ0 hτ hloc)

/-! ### Rotational-Degeneracy Counterexample and Joint Non-Vacuity Witnesses -/

/-- Counterexample refuting Hessian non-degeneracy at non-local-minimum critical points: on
`UFMManifold 3 2 1` with `τ = 1`, the rank-one critical point `W = e₀ 1_2ᵀ`, `H = e₀ 1_2ᵀ`
satisfies all landscape hypotheses, is a strict saddle with a negative-curvature direction, yet
has a nonzero rotational null vector `(e₁ 1_2ᵀ, e₁ 1_2ᵀ)` in `ker (TauCeti.criticalHessian)`. -/
theorem nonGlobalCriticalPoint_witness :
    ∃ p : UFMManifold 3 2 1,
      2 ≤ (2 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ (2 : ℕ) < 3 ∧ (0 : ℝ) < 1 ∧
      (1 : ℝ) < landscapeTempBound 3 2 ∧
      p ∈ TauCeti.criticalPoints (ufmModel 3 2 1) (ceManifoldObjective 3 2 1 1) ∧
      ¬ IsLocalMin (ceManifoldObjective 3 2 1 1) p ∧
      (∃ Δ : TangentSpace (ufmModel 3 2 1) p,
        TauCeti.Manifold.hessian (ufmModel 3 2 1) (ceManifoldObjective 3 2 1 1) p Δ Δ < 0) ∧
      ¬ TauCeti.IsManifoldNondegenerateCriticalPoint
        (ufmModel 3 2 1) (ceManifoldObjective 3 2 1 1) p := by
  let W : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun r _ ↦ if r = 0 then 1 else 0
  let H : Matrix (Fin 3) (Fin (2 * 1)) ℝ := W
  have hW_ob : Matrix.IsOblique W :=
    Matrix.isOblique_iff_diag_transpose_mul_self.mpr (by ext k; simp [W, Matrix.mul_apply])
  let p : UFMManifold 3 2 1 := (mkObliquePoint W hW_ob, mkObliquePoint H hW_ob)
  have hp1 : pointMatrix p.1 = W := pointMatrix_mkObliquePoint W hW_ob
  have htemp : (1 : ℝ) < landscapeTempBound 3 2 := by rw [landscapeTempBound_def]; norm_num
  let M : Matrix (Fin 2) (Fin (2 * 1)) ℝ := (1 : ℝ) • (Wᵀ * H)
  let G : Matrix (Fin 2) (Fin (2 * 1)) ℝ := logitGradMatrix 2 1 M
  have hM_col : ∀ idx : Fin (2 * 1), Matrix.frameCol M idx = fun _ : Fin 2 ↦ (1 : ℝ) :=
    fun idx ↦ by ext ℓ; simp [M, W, H, Matrix.frameCol_apply, Matrix.mul_apply]
  have hG_apply : ∀ (ℓ : Fin 2) (idx : Fin (2 * 1)),
      G ℓ idx = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ - if ℓ = sampleClass idx then 1 else 0) := fun ℓ idx ↦ by
    dsimp [G]; rw [logitGradMatrix_apply, hM_col idx, Finset.softmax_const ⟨ℓ, Finset.mem_univ ℓ⟩]
    norm_num
  have hG_row : ∀ ℓ : Fin 2, ∑ idx : Fin (2 * 1), G ℓ idx = 0 := fun ℓ ↦ by
    rw [sum_fin_mul_eq_sum_classes]
    simp only [hG_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Fin.sum_univ_two, sampleClass_sampleIdx]
    fin_cases ℓ <;> norm_num
  have hHG : H * Gᵀ = 0 := by
    ext r k; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
    rw [show ∑ idx : Fin (2 * 1), H r idx * G k idx =
        (if r = 0 then (1 : ℝ) else 0) * ∑ idx : Fin (2 * 1), G k idx from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun idx _ ↦ by simp [H, W],
      hG_row k, mul_zero]
  have hWG : W * G = 0 := by
    ext r idx; simp only [Matrix.mul_apply, Matrix.zero_apply]
    rw [show ∑ k : Fin 2, W r k * G k idx =
        (if r = 0 then (1 : ℝ) else 0) * ∑ k : Fin 2, G k idx from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [W],
      sum_col_logitGradMatrix_eq_zero (by omega) M idx, mul_zero]
  have hp_crit : p ∈ TauCeti.criticalPoints (ufmModel 3 2 1) (ceManifoldObjective 3 2 1 1) := by
    rw [mem_criticalPoints_ceManifoldObjective_iff_matrices,
      ufmTangentW_mgradient_ceManifoldObjective, ufmTangentH_mgradient_ceManifoldObjective, hp1]
    change (1 : ℝ) • (H * Gᵀ - W * Matrix.ddiag (Wᵀ * H * Gᵀ)) = 0 ∧
      (1 : ℝ) • (W * G - H * Matrix.ddiag (Hᵀ * W * G)) = 0
    rw [Matrix.mul_assoc Wᵀ H Gᵀ, hHG, Matrix.mul_assoc Hᵀ W G, hWG]
    simp [Matrix.ddiag_def]
  have hnotNC : ¬ SatisfiesNeuralCollapse W H := by
    intro hNC
    have hETF := ((satisfiesNeuralCollapse_iff_replicateColumns_and_etf (le_refl 1)).mp hNC).2
    have h01 := congrFun (congrFun (formsSphereSimplexETF_iff.mp hETF).1 0) 1
    rw [simplexETFGram_apply_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
    simp [W, Matrix.mul_apply, Function.swap] at h01; norm_num at h01
  have hnotloc : ¬ IsLocalMin (ceManifoldObjective 3 2 1 1) p := fun hloc ↦ hnotNC <| by
    have hNCp := satisfiesNeuralCollapse_of_isLocalMin (le_refl 2) (le_refl 1) (by omega)
      zero_lt_one htemp hloc
    rwa [hp1] at hNCp
  obtain ⟨Δ, hΔ⟩ := strictSaddle_of_not_isLocalMin (le_refl 2) (le_refl 1) (by omega)
    zero_lt_one htemp hp_crit hnotloc
  let Δ₁W : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun r _ ↦ if r = 1 then 1 else 0
  let Δ₁H : Matrix (Fin 3) (Fin (2 * 1)) ℝ := Δ₁W
  have hΔ₁W_ob : IsObliqueTangentMatrix (pointMatrix p.1) Δ₁W :=
    isObliqueTangentMatrix_iff.mpr fun k ↦ by
      rw [hp1]; simp [PiLp.inner_apply, Matrix.frameCol_apply, W, Δ₁W]
  let Δ₁ : TangentSpace (ufmModel 3 2 1) p := mkUFMTangent p Δ₁W Δ₁H hΔ₁W_ob hΔ₁W_ob
  have hΔ₁_ne : Δ₁ ≠ 0 := by
    rw [mkUFMTangent_ne_zero_iff]; left; intro h0
    have := congrFun (congrFun h0 1) 0; simp [Δ₁W] at this
  have hker : TauCeti.criticalHessian (ufmModel 3 2 1) (ceManifoldObjective 3 2 1 1) p Δ₁ = 0 := by
    ext Δ₂
    rw [zero_apply, criticalHessian_ceManifoldObjective_eq_hessian hp_crit Δ₁ Δ₂]
    have hhess := hessian_ceManifoldObjective (1 : ℝ) p Δ₁ Δ₂
    dsimp only at hhess
    rw [hp1, ufmTangentW_mkUFMTangent, ufmTangentH_mkUFMTangent] at hhess
    change _ = logitHessianBilin 2 1 M ((1 : ℝ) • (Wᵀ * Δ₁H + Δ₁Wᵀ * H))
        ((1 : ℝ) • (Wᵀ * ufmTangentH Δ₂ + (ufmTangentW Δ₂)ᵀ * H)) +
      1 * (Gᵀ * (Δ₁Wᵀ * ufmTangentH Δ₂ + (ufmTangentW Δ₂)ᵀ * Δ₁H)).trace -
      1 * ∑ k : Fin 2,
        alphaVec 1 W H k * ⟪Matrix.frameCol Δ₁W k, Matrix.frameCol (ufmTangentW Δ₂) k⟫_ℝ -
      1 * ∑ idx : Fin (2 * 1),
        betaVec 1 W H idx * ⟪Matrix.frameCol Δ₁H idx, Matrix.frameCol (ufmTangentH Δ₂) idx⟫_ℝ
      at hhess
    have hWΔ₁H : Wᵀ * Δ₁H = 0 := by ext k idx; simp [W, Δ₁H, Δ₁W, Matrix.mul_apply]
    have hΔ₁WH : Δ₁Wᵀ * H = 0 := by ext k idx; simp [H, W, Δ₁W, Matrix.mul_apply]
    have halpha0 : alphaVec 1 W H = 0 := by
      rw [alphaVec_def, Matrix.mul_assoc Wᵀ H Gᵀ]; change (Wᵀ * (H * Gᵀ)).diag = 0; rw [hHG]; simp
    have hbeta0 : betaVec 1 W H = 0 := by
      rw [betaVec_def, Matrix.mul_assoc Hᵀ W G]; change (Hᵀ * (W * G)).diag = 0; rw [hWG]; simp
    have htr1 : (Gᵀ * (Δ₁Wᵀ * ufmTangentH Δ₂)).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      simp_rw [show ∀ k : Fin 2,
          (∑ r : Fin 3, Δ₁W r k * ufmTangentH Δ₂ r idx) = ufmTangentH Δ₂ 1 idx from
        fun k ↦ by simp [Δ₁W], ← Finset.sum_mul]
      dsimp only [G]; rw [sum_col_logitGradMatrix_eq_zero (by omega) M idx, zero_mul]
    have htr2 : (Gᵀ * ((ufmTangentW Δ₂)ᵀ * Δ₁H)).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp_rw [show ∀ idx : Fin (2 * 1),
          (∑ r : Fin 3, ufmTangentW Δ₂ r k * Δ₁H r idx) = ufmTangentW Δ₂ 1 k from
        fun idx ↦ by simp [Δ₁H, Δ₁W], ← Finset.sum_mul, hG_row k, zero_mul]
    rw [hWΔ₁H, hΔ₁WH, zero_add, smul_zero, logitHessianBilin_zero_left, zero_add,
      Matrix.mul_add, Matrix.trace_add, htr1, htr2, add_zero, mul_zero, halpha0, hbeta0] at hhess
    simpa using hhess
  have hnot_nd : ¬ TauCeti.IsManifoldNondegenerateCriticalPoint
      (ufmModel 3 2 1) (ceManifoldObjective 3 2 1 1) p := by
    intro hnd; obtain ⟨A, hA⟩ := hnd.isInvertible_criticalHessian
    have hA0 : A Δ₁ = (0 : TangentSpace (ufmModel 3 2 1) p →L[ℝ] ℝ) := by
      change (A : TangentSpace (ufmModel 3 2 1) p →L[ℝ]
        TangentSpace (ufmModel 3 2 1) p →L[ℝ] ℝ) Δ₁ = 0
      rw [hA, hker]
    exact hΔ₁_ne (A.injective (by rw [hA0, map_zero]))
  exact ⟨p, by norm_num, by norm_num, by norm_num, by norm_num, htemp, hp_crit, hnotloc,
    ⟨Δ, hΔ.1⟩, hnot_nd⟩

/-- Joint non-vacuity witness for the global landscape characterization: an antipodal simplex ETF
configuration on `UFMManifold 3 2 1` (`τ = 1`) satisfying all landscape hypotheses, `IsLocalMin`,
`IsMinOn`, and `SatisfiesNeuralCollapse`. -/
theorem globalMin_landscape_witness :
    ∃ p : UFMManifold 3 2 1,
      2 ≤ (2 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ (2 : ℕ) < 3 ∧ (0 : ℝ) < 1 ∧
      (1 : ℝ) < landscapeTempBound 3 2 ∧
      IsLocalMin (ceManifoldObjective 3 2 1 1) p ∧
      IsMinOn (ceManifoldObjective 3 2 1 1) Set.univ p ∧
      SatisfiesNeuralCollapse (pointMatrix p.1) (pointMatrix p.2) := by
  let W : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun r k ↦ if r = 0 then (if k = 0 then 1 else -1) else 0
  have hGram : Wᵀ * W = simplexETFGram 2 := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [W, Matrix.mul_apply, simplexETFGram_apply_of_ne, Function.swap] <;> norm_num
  have hW_ob : Matrix.IsOblique W := Matrix.isOblique_iff_diag_transpose_mul_self.mpr (by
    ext k; rw [Matrix.diag_apply, hGram, simplexETFGram_apply_self (le_refl 2)])
  let H : Matrix (Fin 3) (Fin (2 * 1)) ℝ := replicateColumns 1 W
  let p : UFMManifold 3 2 1 :=
    (mkObliquePoint W hW_ob, mkObliquePoint H (replicateColumns_isOblique hW_ob))
  have hNC : SatisfiesNeuralCollapse (pointMatrix p.1) (pointMatrix p.2) := by
    rw [pointMatrix_mkObliquePoint, pointMatrix_mkObliquePoint,
      satisfiesNeuralCollapse_iff_replicateColumns_and_etf (le_refl 1), formsSphereSimplexETF_iff]
    exact ⟨rfl, hGram, hW_ob⟩
  have hmin : IsMinOn (ceManifoldObjective 3 2 1 1) Set.univ p :=
    (isMinOn_ceManifoldObjective_univ_iff (le_refl 2) (le_refl 1) (by omega) zero_lt_one p).mpr hNC
  exact ⟨p, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [landscapeTempBound_def]; norm_num,
    Filter.Eventually.of_forall (isMinOn_univ_iff.mp hmin), hmin, hNC⟩

private def case2Sign (k : ℕ) : ℝ := if k < 2 then 1 else -1

private lemma case2Sign_sq (k : ℕ) : case2Sign k * case2Sign k = 1 := by
  dsimp [case2Sign]; split_ifs <;> norm_num

private lemma case2Sign_lt {k : ℕ} (hk : k < 2) : case2Sign k = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hk h

private lemma case2Sign_ge {k : ℕ} (hk : ¬ k < 2) : case2Sign k = -1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hk

private def case2W : Matrix (Fin 6) (Fin 5) ℝ :=
  Matrix.of fun r k ↦ if r = 0 then case2Sign k.1 else 0

private lemma case2W_isOblique : Matrix.IsOblique case2W :=
  Matrix.isOblique_iff_diag_transpose_mul_self.mpr (by
    ext k; simp [case2W, Matrix.mul_apply, case2Sign_sq])

private theorem case2_G_entry (ℓ : Fin 5) (idx : Fin (5 * 1)) :
    let eP := Real.exp (1 / 10 : ℝ)
    let eM := Real.exp (-(1 / 10 : ℝ))
    let Dp := 2 * eP + 3 * eM
    let Dq := 2 * eM + 3 * eP
    logitGradMatrix 5 1
        ((1 / 10 : ℝ) • (case2Wᵀ * (case2W : Matrix (Fin 6) (Fin (5 * 1)) ℝ))) ℓ idx =
      (5 : ℝ)⁻¹ *
        ((if idx.1 < 2 then (if ℓ.1 < 2 then eP / Dp else eM / Dp)
          else (if ℓ.1 < 2 then eM / Dq else eP / Dq)) -
          if ℓ.1 = idx.1 then 1 else 0) := by
  dsimp only
  set τ : ℝ := 1 / 10
  set eP : ℝ := Real.exp τ
  set eM : ℝ := Real.exp (-τ)
  set Dp : ℝ := 2 * eP + 3 * eM
  set Dq : ℝ := 2 * eM + 3 * eP
  let H : Matrix (Fin 6) (Fin (5 * 1)) ℝ := case2W
  let M : Matrix (Fin 5) (Fin (5 * 1)) ℝ := τ • (case2Wᵀ * H)
  have hs0 : case2Sign 0 = 1 := by norm_num [case2Sign]
  have hs1 : case2Sign 1 = 1 := by norm_num [case2Sign]
  have hs2 : case2Sign 2 = -1 := by norm_num [case2Sign]
  have hs3 : case2Sign 3 = -1 := by norm_num [case2Sign]
  have hs4 : case2Sign 4 = -1 := by norm_num [case2Sign]
  have hM_entry : ∀ (j : Fin 5) (c : Fin (5 * 1)),
      M j c = τ * (case2Sign j.1 * case2Sign c.1) := fun j c ↦ by
    simp [M, H, case2W, Matrix.mul_apply]
  have hsc : (sampleClass idx).1 = idx.1 := by
    rw [sampleClass_def]; revert idx; decide
  have hite : (if ℓ = sampleClass idx then (1 : ℝ) else 0) = if ℓ.1 = idx.1 then 1 else 0 := by
    simp [Fin.ext_iff, hsc]
  have hsum_exp :
      (∑ j : Fin 5, Real.exp (Matrix.frameCol M idx j)) =
        if idx.1 < 2 then Dp else Dq := by
    simp_rw [Matrix.frameCol_apply, hM_entry]
    rw [Fin.sum_univ_five]
    change Real.exp (τ * (case2Sign 0 * case2Sign idx.1)) +
        Real.exp (τ * (case2Sign 1 * case2Sign idx.1)) +
        Real.exp (τ * (case2Sign 2 * case2Sign idx.1)) +
        Real.exp (τ * (case2Sign 3 * case2Sign idx.1)) +
        Real.exp (τ * (case2Sign 4 * case2Sign idx.1)) = if idx.1 < 2 then Dp else Dq
    rw [hs0, hs1, hs2, hs3, hs4]
    by_cases hidx : idx.1 < 2
    · rw [case2Sign_lt hidx]
      split_ifs
      dsimp only [Dp, eP, eM]
      simp only [mul_one, mul_neg]
      ring
    · rw [case2Sign_ge hidx]
      split_ifs
      dsimp only [Dq, eP, eM]
      simp only [mul_one, mul_neg, neg_neg]
      ring
  change logitGradMatrix 5 1 M ℓ idx = _
  rw [logitGradMatrix_apply, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one,
    Finset.softmax_apply, hsum_exp, hite]
  congr 2
  rw [Matrix.frameCol_apply, hM_entry]
  by_cases hidx : idx.1 < 2 <;> by_cases hℓ : ℓ.1 < 2
  · rw [case2Sign_lt hidx, case2Sign_lt hℓ]; split_ifs
    dsimp only [eP]; congr 2; ring
  · rw [case2Sign_lt hidx, case2Sign_ge hℓ]; split_ifs
    dsimp only [eM]; congr 2; ring
  · rw [case2Sign_ge hidx, case2Sign_lt hℓ]; split_ifs
    dsimp only [eM]; congr 2; ring
  · rw [case2Sign_ge hidx, case2Sign_ge hℓ]; split_ifs
    dsimp only [eP]; congr 2; ring

private theorem case2_G_spectralNorm :
    let G := logitGradMatrix 5 1
      ((1 / 10 : ℝ) • (case2Wᵀ * (case2W : Matrix (Fin 6) (Fin (5 * 1)) ℝ)))
    let r2 := Real.sqrt 2
    let u₁ : EuclideanSpace ℝ (Fin 5) :=
      WithLp.toLp 2 fun k ↦ if k = 0 then r2⁻¹ else if k = 1 then -r2⁻¹ else 0
    let v₁ : EuclideanSpace ℝ (Fin (5 * 1)) :=
      WithLp.toLp 2 fun idx ↦ if idx = 0 then -r2⁻¹ else if idx = 1 then r2⁻¹ else 0
    ⟪u₁, G.toEuclideanLin v₁⟫_ℝ = 1 / 5 ∧ Matrix.spectralNorm G = 1 / 5 := by
  dsimp only
  set τ : ℝ := 1 / 10
  set eP : ℝ := Real.exp τ
  set eM : ℝ := Real.exp (-τ)
  have heM_lt_eP : eM < eP := Real.exp_lt_exp.mpr (by dsimp [τ]; norm_num)
  set Dp : ℝ := 2 * eP + 3 * eM
  set Dq : ℝ := 2 * eM + 3 * eP
  have hDp_pos : 0 < Dp := by positivity
  have hDq_pos : 0 < Dq := by positivity
  set pP : ℝ := eP / Dp
  set pM : ℝ := eM / Dp
  set qM : ℝ := eM / Dq
  set qP : ℝ := eP / Dq
  have hp_sum : 2 * pP + 3 * pM = 1 := by dsimp [pP, pM]; field_simp [hDp_pos.ne']; rfl
  have hq_sum : 2 * qM + 3 * qP = 1 := by dsimp [qM, qP]; field_simp [hDq_pos.ne']; rfl
  have hpM_lt : pM < 1 / 5 := by
    dsimp [pM, Dp]; rw [div_lt_div_iff₀ hDp_pos (by norm_num)]; linarith only [heM_lt_eP]
  have hqM_lt : qM < 1 / 5 := by
    dsimp [qM, Dq]; rw [div_lt_div_iff₀ hDq_pos (by norm_num)]; linarith only [heM_lt_eP]
  set G := logitGradMatrix 5 1
    (τ • (case2Wᵀ * (case2W : Matrix (Fin 6) (Fin (5 * 1)) ℝ)))
  have hG_entry : ∀ (ℓ : Fin 5) (idx : Fin (5 * 1)),
      G ℓ idx = (5 : ℝ)⁻¹ *
        ((if idx.1 < 2 then (if ℓ.1 < 2 then pP else pM)
          else (if ℓ.1 < 2 then qM else qP)) -
          if ℓ.1 = idx.1 then 1 else 0) := fun ℓ idx ↦ by
    dsimp only [G, pP, pM, qM, qP, Dp, Dq, eP, eM, τ]
    exact case2_G_entry ℓ idx
  let r2 : ℝ := Real.sqrt 2
  have hr2_sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let u₁ : EuclideanSpace ℝ (Fin 5) :=
    WithLp.toLp 2 fun k ↦ if k = 0 then r2⁻¹ else if k = 1 then -r2⁻¹ else 0
  let v₁ : EuclideanSpace ℝ (Fin (5 * 1)) :=
    WithLp.toLp 2 fun idx ↦ if idx = 0 then -r2⁻¹ else if idx = 1 then r2⁻¹ else 0
  have hu₁_sq : ‖u₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
    simp only [u₁, Real.norm_eq_abs, sq_abs]
    norm_num
    rw [hr2_sq]; norm_num
  have hu₁_norm : ‖u₁‖ = 1 := by nlinarith only [hu₁_sq, norm_nonneg u₁]
  have hv₁_sq : ‖v₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
    simp only [v₁, Real.norm_eq_abs, sq_abs]
    norm_num
    rw [hr2_sq]; norm_num
  have hv₁_norm : ‖v₁‖ = 1 := by nlinarith only [hv₁_sq, norm_nonneg v₁]
  have hGv₁ : G.toEuclideanLin v₁ = (1 / 5 : ℝ) • u₁ := by
    ext ℓ
    change (G *ᵥ v₁.ofLp) ℓ = (1 / 5 : ℝ) * u₁.ofLp ℓ
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    fin_cases ℓ <;> simp only [hG_entry, v₁, u₁] <;> norm_num <;> ring
  have hinner_G : ⟪u₁, G.toEuclideanLin v₁⟫_ℝ = 1 / 5 := by
    rw [hGv₁, inner_smul_right, real_inner_self_eq_norm_sq, hu₁_norm, one_pow, mul_one]
  refine ⟨hinner_G, le_antisymm ?_ ?_⟩
  · rw [Matrix.spectralNorm_le_iff (by norm_num)]
    intro x
    have hx_sq : 25 * ‖G.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      let x₀ := x.ofLp 0; let x₁ := x.ofLp 1; let x₂ := x.ofLp 2
      let x₃ := x.ofLp 3; let x₄ := x.ofLp 4
      let S₁ := x₀ + x₁; let S₂ := x₂ + x₃ + x₄
      let c := pP * S₁ + qM * S₂; let dV := pM * S₁ + qP * S₂
      let U := 2 * qM * S₂ - 3 * pM * S₁
      have hy : ∀ ℓ : Fin 5, 5 * (G.toEuclideanLin x).ofLp ℓ =
          ![c - x₀, c - x₁, dV - x₂, dV - x₃, dV - x₄] ℓ := by
        intro ℓ
        change 5 * (G *ᵥ x.ofLp) ℓ = _
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
        fin_cases ℓ <;>
          simp only [hG_entry, x₀, x₁, x₂, x₃, x₄, S₁, S₂, c, dV] <;> norm_num <;> ring
      have hLHS : 25 * ‖G.toEuclideanLin x‖ ^ 2 =
          (c - x₀) ^ 2 + (c - x₁) ^ 2 + (dV - x₂) ^ 2 + (dV - x₃) ^ 2 + (dV - x₄) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Fin.sum_univ_five]
        simp only [Real.norm_eq_abs, sq_abs]
        have h25 : ∀ ℓ : Fin 5,
            25 * (G.toEuclideanLin x).ofLp ℓ ^ 2 = (5 * (G.toEuclideanLin x).ofLp ℓ) ^ 2 :=
          fun ℓ ↦ by ring
        rw [h25 0, h25 1, h25 2, h25 3, h25 4, hy 0, hy 1, hy 2, hy 3, hy 4]
        rfl
      have hRHS : ‖x‖ ^ 2 = x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
        simp [x₀, x₁, x₂, x₃, x₄]
      have hpP_eq : pP = 1 / 2 - (3 / 2 : ℝ) * pM := by linarith only [hp_sum]
      have hqP_eq : qP = 1 / 3 - (2 / 3 : ℝ) * qM := by linarith only [hq_sum]
      have hc_eq : c = S₁ / 2 + U / 2 := by dsimp [c, U]; rw [hpP_eq]; ring
      have hd_eq : dV = S₂ / 3 - U / 3 := by dsimp [dV, U]; rw [hqP_eq]; ring
      have hident_diff :
          (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) -
            ((c - x₀) ^ 2 + (c - x₁) ^ 2 + (dV - x₂) ^ 2 + (dV - x₃) ^ 2 + (dV - x₄) ^ 2) =
            (1 / 6 : ℝ) * (3 * S₁ ^ 2 + 2 * S₂ ^ 2 - 5 * U ^ 2) := by
        rw [hc_eq, hd_eq]; dsimp [S₁, S₂]; ring
      have hident_sq :
          (3 - 45 * pM ^ 2) * (3 * S₁ ^ 2 + 2 * S₂ ^ 2 - 5 * U ^ 2) =
            ((3 - 45 * pM ^ 2) * S₁ + 30 * pM * qM * S₂) ^ 2 +
              6 * (1 - 15 * pM ^ 2 - 10 * qM ^ 2) * S₂ ^ 2 := by
        dsimp [U]; ring
      have hpM_nn : 0 ≤ pM := by positivity
      have hqM_nn : 0 ≤ qM := by positivity
      have hpM_sq : pM ^ 2 < 1 / 25 := by nlinarith only [hpM_nn, hpM_lt]
      have hqM_sq : qM ^ 2 < 1 / 25 := by nlinarith only [hqM_nn, hqM_lt]
      have hcoeff1 : 0 < 3 - 45 * pM ^ 2 := by linarith only [hpM_sq]
      have hcoeff2 : 0 ≤ 1 - 15 * pM ^ 2 - 10 * qM ^ 2 := by linarith only [hpM_sq, hqM_sq]
      have hquad_nn : 0 ≤ 3 * S₁ ^ 2 + 2 * S₂ ^ 2 - 5 * U ^ 2 := by
        have hrhs_nn : 0 ≤ (3 - 45 * pM ^ 2) * (3 * S₁ ^ 2 + 2 * S₂ ^ 2 - 5 * U ^ 2) := by
          rw [hident_sq]
          exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hcoeff2)
            (sq_nonneg _))
        exact nonneg_of_mul_nonneg_right hrhs_nn hcoeff1
      linarith only [hLHS, hRHS, hident_diff, hquad_nn]
    have hsq : ‖G.toEuclideanLin x‖ ^ 2 ≤ ((1 / 5 : ℝ) * ‖x‖) ^ 2 := by linarith only [hx_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp hsq
  · calc (1 / 5 : ℝ) = ⟪u₁, G.toEuclideanLin v₁⟫_ℝ := hinner_G.symm
      _ ≤ ‖u₁‖ * ‖G.toEuclideanLin v₁‖ := real_inner_le_norm _ _
      _ ≤ ‖u₁‖ * (Matrix.spectralNorm G * ‖v₁‖) :=
          mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm G v₁)
            (norm_nonneg _)
      _ = Matrix.spectralNorm G := by rw [hu₁_norm, hv₁_norm, mul_one, one_mul]

/-- Counterexample refuting the leading-singular-vector curvature bound and negative-curvature
assertion in Case 2 of the negative-curvature proposition: on `UFMManifold 6 5 1` with
`τ = 1 / 10`, the rank-one critical point `W = H = e₀ sᵀ` (`s = (1, 1, -1, -1, -1)`) satisfies
all landscape hypotheses and `∀ idx, β_idx ≠ 0`, yet for `a = e₁`, `u₁ = (e₀ - e₁) / √2`,
`v₁ = -u₁` (unit leading singular vectors of `G` with `⟪u₁, G v₁⟫ = ‖G‖ = 1 / 5`), and
`Δ = (a (-u₁)ᵀ, a v₁ᵀ)`, the upper bound `2 ‖G‖` is strictly exceeded and the Riemannian Hessian
at `p` along `Δ` is strictly positive. -/
theorem prop_negative_curva_case2_counterexample :
    ∃ (p : UFMManifold 6 5 1) (a : EuclideanSpace ℝ (Fin 6))
      (u₁ : EuclideanSpace ℝ (Fin 5)) (v₁ : EuclideanSpace ℝ (Fin (5 * 1)))
      (Δ : TangentSpace (ufmModel 6 5 1) p),
      let W := pointMatrix p.1
      let H := pointMatrix p.2
      let τ : ℝ := 1 / 10
      let G := logitGradMatrix 5 1 (τ • (Wᵀ * H))
      2 ≤ (5 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ (5 : ℕ) < 6 ∧ 0 < τ ∧ τ < landscapeTempBound 6 5 ∧
      p ∈ TauCeti.criticalPoints (ufmModel 6 5 1) (ceManifoldObjective 6 5 1 τ) ∧
      ¬ IsMinOn (ceManifoldObjective 6 5 1 τ) Set.univ p ∧
      (∀ idx : Fin (5 * 1), betaVec τ W H idx ≠ 0) ∧
      ‖a‖ = 1 ∧ (∀ k : Fin 5, ⟪Matrix.frameCol W k, a⟫_ℝ = 0) ∧
        (∀ idx : Fin (5 * 1), ⟪Matrix.frameCol H idx, a⟫_ℝ = 0) ∧
      ‖u₁‖ = 1 ∧ ‖v₁‖ = 1 ∧ ⟪u₁, G.toEuclideanLin v₁⟫_ℝ = Matrix.spectralNorm G ∧
      ufmTangentW Δ = Matrix.of (fun r k ↦ a r * (-u₁ k / (1 : ℝ) ^ ((1 : ℝ) / 4))) ∧
      ufmTangentH Δ = Matrix.of (fun r idx ↦ a r * ((1 : ℝ) ^ ((1 : ℝ) / 4) * v₁ idx)) ∧
      2 * Matrix.spectralNorm G <
        -(∑ k : Fin 5, alphaVec τ W H k * (u₁ k) ^ 2 / Real.sqrt 1) -
          ∑ idx : Fin (5 * 1), Real.sqrt 1 * betaVec τ W H idx * (v₁ idx) ^ 2 ∧
      0 < TauCeti.Manifold.hessian (ufmModel 6 5 1) (ceManifoldObjective 6 5 1 τ) p Δ Δ := by
  let τ : ℝ := 1 / 10
  have hs0 : case2Sign 0 = 1 := by norm_num [case2Sign]
  have hs1 : case2Sign 1 = 1 := by norm_num [case2Sign]
  have hs2 : case2Sign 2 = -1 := by norm_num [case2Sign]
  have hs3 : case2Sign 3 = -1 := by norm_num [case2Sign]
  have hs4 : case2Sign 4 = -1 := by norm_num [case2Sign]
  let W : Matrix (Fin 6) (Fin 5) ℝ := case2W
  let H : Matrix (Fin 6) (Fin (5 * 1)) ℝ := case2W
  let p : UFMManifold 6 5 1 :=
    (mkObliquePoint W case2W_isOblique, mkObliquePoint H case2W_isOblique)
  have hp1 : pointMatrix p.1 = W := pointMatrix_mkObliquePoint W case2W_isOblique
  have hp2 : pointMatrix p.2 = H := pointMatrix_mkObliquePoint H case2W_isOblique
  have htemp : τ < landscapeTempBound 6 5 := by
    rw [landscapeTempBound_def]; dsimp [τ]; norm_num
  let M : Matrix (Fin 5) (Fin (5 * 1)) ℝ := τ • (Wᵀ * H)
  let G : Matrix (Fin 5) (Fin (5 * 1)) ℝ := logitGradMatrix 5 1 M
  set eP : ℝ := Real.exp τ
  set eM : ℝ := Real.exp (-τ)
  have heM_pos : 0 < eM := Real.exp_pos (-τ)
  set Dp : ℝ := 2 * eP + 3 * eM
  set Dq : ℝ := 2 * eM + 3 * eP
  have hDp_pos : 0 < Dp := by positivity
  have hDq_pos : 0 < Dq := by positivity
  set pP : ℝ := eP / Dp
  set pM : ℝ := eM / Dp
  set qM : ℝ := eM / Dq
  set qP : ℝ := eP / Dq
  have hp_sum : 2 * pP + 3 * pM = 1 := by dsimp [pP, pM]; field_simp [hDp_pos.ne']; rfl
  have hq_sum : 2 * qM + 3 * qP = 1 := by dsimp [qM, qP]; field_simp [hDq_pos.ne']; rfl
  have hG_entry : ∀ (ℓ : Fin 5) (idx : Fin (5 * 1)),
      G ℓ idx = (5 : ℝ)⁻¹ *
        ((if idx.1 < 2 then (if ℓ.1 < 2 then pP else pM)
          else (if ℓ.1 < 2 then qM else qP)) -
          if ℓ.1 = idx.1 then 1 else 0) := fun ℓ idx ↦ by
    dsimp only [G, M, W, H, pP, pM, qM, qP, Dp, Dq, eP, eM, τ]
    exact case2_G_entry ℓ idx
  have hGs_row : ∀ k : Fin 5,
      (∑ idx : Fin (5 * 1), case2Sign idx.1 * G k idx) =
        if k.1 < 2 then -(3 / 5 : ℝ) * (pM + qM) else (2 / 5 : ℝ) * (pM + qM) := by
    intro k
    rw [Fin.sum_univ_five]
    fin_cases k <;> simp only [hG_entry] <;> norm_num [hs0, hs1, hs2, hs3, hs4] <;>
      linarith only [hp_sum, hq_sum]
  have hsG_col : ∀ idx : Fin (5 * 1),
      (∑ k : Fin 5, case2Sign k.1 * G k idx) =
        if idx.1 < 2 then -(6 / 5 : ℝ) * pM else (4 / 5 : ℝ) * qM := by
    intro idx
    rw [Fin.sum_univ_five]
    fin_cases idx <;> simp only [hG_entry] <;> norm_num [hs0, hs1, hs2, hs3, hs4] <;>
      linarith only [hp_sum, hq_sum]
  have halpha_val : ∀ k : Fin 5,
      alphaVec τ W H k =
        if k.1 < 2 then -(3 / 5 : ℝ) * (pM + qM) else -(2 / 5 : ℝ) * (pM + qM) := by
    intro k
    have hsum :
        alphaVec τ W H k = case2Sign k.1 * ∑ idx : Fin (5 * 1), case2Sign idx.1 * G k idx := by
      rw [alphaVec_def, Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply,
        Finset.sum_eq_single 0]
      · rw [Matrix.transpose_apply, Matrix.mul_apply]
        have hW0 : W 0 k = case2Sign k.1 := by simp [W, case2W]
        rw [hW0]; congr 1
      · intro r _ hr; simp [W, case2W, hr]
      · simp
    rw [hsum, hGs_row k]
    by_cases hk : k.1 < 2
    · rw [case2Sign_lt hk]; split_ifs; ring
    · rw [case2Sign_ge hk]; split_ifs; ring
  have hbeta_val : ∀ idx : Fin (5 * 1),
      betaVec τ W H idx =
        if idx.1 < 2 then -(6 / 5 : ℝ) * pM else -(4 / 5 : ℝ) * qM := by
    intro idx
    have hsum : betaVec τ W H idx = case2Sign idx.1 * ∑ k : Fin 5, case2Sign k.1 * G k idx := by
      rw [betaVec_def, Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply,
        Finset.sum_eq_single 0]
      · rw [Matrix.transpose_apply, Matrix.mul_apply]
        have hH0 : H 0 idx = case2Sign idx.1 := by simp [H, case2W]
        rw [hH0]; congr 1
      · intro r _ hr; simp [H, case2W, hr]
      · simp
    rw [hsum, hsG_col idx]
    by_cases hidx : idx.1 < 2
    · rw [case2Sign_lt hidx]; split_ifs; ring
    · rw [case2Sign_ge hidx]; split_ifs; ring
  have hHG : H * Gᵀ = W * Matrix.diagonal (alphaVec τ W H) := by
    ext r k
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    by_cases hr : r = 0
    · subst hr
      have hW0k : W 0 k = case2Sign k.1 := by simp [W, case2W]
      rw [hW0k, halpha_val k]
      have hrow : (∑ idx : Fin (5 * 1), H 0 idx * Gᵀ idx k) =
          ∑ idx : Fin (5 * 1), case2Sign idx.1 * G k idx :=
        Finset.sum_congr rfl fun idx _ ↦ by simp [H, case2W, Matrix.transpose_apply]
      rw [hrow, hGs_row k]
      by_cases hk : k.1 < 2
      · rw [case2Sign_lt hk]; split_ifs; ring
      · rw [case2Sign_ge hk]; split_ifs; ring
    · have hW0 : W r k = 0 := by simp [W, case2W, hr]
      have hH0 : ∀ idx : Fin (5 * 1), H r idx = 0 := fun idx ↦ by simp [H, case2W, hr]
      simp [hW0, hH0]
  have hWG : W * G = H * Matrix.diagonal (betaVec τ W H) := by
    ext r idx
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    by_cases hr : r = 0
    · subst hr
      have hH0idx : H 0 idx = case2Sign idx.1 := by simp [H, case2W]
      rw [hH0idx, hbeta_val idx]
      have hcol : (∑ k : Fin 5, W 0 k * G k idx) = ∑ k : Fin 5, case2Sign k.1 * G k idx :=
        Finset.sum_congr rfl fun k _ ↦ by simp [W, case2W]
      rw [hcol, hsG_col idx]
      by_cases hidx : idx.1 < 2
      · rw [case2Sign_lt hidx]; split_ifs; ring
      · rw [case2Sign_ge hidx]; split_ifs; ring
    · have hH0 : H r idx = 0 := by simp [H, case2W, hr]
      have hW0 : ∀ k : Fin 5, W r k = 0 := fun k ↦ by simp [W, case2W, hr]
      simp [hH0, hW0]
  have hp_crit : p ∈ TauCeti.criticalPoints (ufmModel 6 5 1) (ceManifoldObjective 6 5 1 τ) := by
    rw [mem_criticalPoints_ceManifoldObjective_iff_matrices,
      ufmTangentW_mgradient_ceManifoldObjective, ufmTangentH_mgradient_ceManifoldObjective,
      hp1]
    change τ • (H * Gᵀ - W * Matrix.ddiag (Wᵀ * H * Gᵀ)) = 0 ∧
      τ • (W * G - H * Matrix.ddiag (Hᵀ * W * G)) = 0
    have hdiagW : Matrix.ddiag (Wᵀ * H * Gᵀ) = Matrix.diagonal (alphaVec τ W H) := by
      rw [Matrix.ddiag_def, ← alphaVec_def]
    have hdiagH : Matrix.ddiag (Hᵀ * W * G) = Matrix.diagonal (betaVec τ W H) := by
      rw [Matrix.ddiag_def, ← betaVec_def]
    rw [hdiagW, hdiagH, hHG, hWG, sub_self, sub_self, smul_zero]
    exact ⟨rfl, rfl⟩
  have hnotmin : ¬ IsMinOn (ceManifoldObjective 6 5 1 τ) Set.univ p := by
    intro hmin
    have hNC := (isMinOn_ceManifoldObjective_univ_iff (by omega) (le_refl 1) (by omega)
      (by norm_num : (0 : ℝ) < τ) p).mp hmin
    rw [hp1, satisfiesNeuralCollapse_iff_replicateColumns_and_etf (le_refl 1),
      formsSphereSimplexETF_iff] at hNC
    have h01 := congrFun (congrFun hNC.2.1 0) 1
    rw [simplexETFGram_apply_of_ne (by decide : (0 : Fin 5) ≠ 1)] at h01
    simp [W, case2W, Matrix.mul_apply, case2Sign, Function.swap] at h01
    norm_num at h01
  have hbeta_ne : ∀ idx : Fin (5 * 1), betaVec τ W H idx ≠ 0 := fun idx ↦ by
    rw [hbeta_val idx]
    by_cases hidx : idx.1 < 2
    · split_ifs; exact (mul_neg_of_neg_of_pos (by norm_num) (by positivity)).ne
    · split_ifs; exact (mul_neg_of_neg_of_pos (by norm_num) (by positivity)).ne
  let a : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 fun r ↦ if r = 1 then 1 else 0
  have ha_sq : ‖a‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_six]; norm_num [a]
  have ha_norm : ‖a‖ = 1 := by nlinarith only [ha_sq, norm_nonneg a]
  have haW : ∀ k : Fin 5, ⟪Matrix.frameCol W k, a⟫_ℝ = 0 := fun k ↦ by
    simp [PiLp.inner_apply, Matrix.frameCol_apply, W, case2W, a]
  have haH : ∀ idx : Fin (5 * 1), ⟪Matrix.frameCol H idx, a⟫_ℝ = 0 := fun idx ↦ by
    simp [PiLp.inner_apply, Matrix.frameCol_apply, H, case2W, a]
  let r2 : ℝ := Real.sqrt 2
  have hr2_sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let u₁ : EuclideanSpace ℝ (Fin 5) :=
    WithLp.toLp 2 fun k ↦ if k = 0 then r2⁻¹ else if k = 1 then -r2⁻¹ else 0
  let v₁ : EuclideanSpace ℝ (Fin (5 * 1)) :=
    WithLp.toLp 2 fun idx ↦ if idx = 0 then -r2⁻¹ else if idx = 1 then r2⁻¹ else 0
  have hu₁_sq : ‖u₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
    simp only [u₁, Real.norm_eq_abs, sq_abs]
    norm_num
    rw [hr2_sq]; norm_num
  have hu₁_norm : ‖u₁‖ = 1 := by nlinarith only [hu₁_sq, norm_nonneg u₁]
  have hv₁_sq : ‖v₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
    simp only [v₁, Real.norm_eq_abs, sq_abs]
    norm_num
    rw [hr2_sq]; norm_num
  have hv₁_norm : ‖v₁‖ = 1 := by nlinarith only [hv₁_sq, norm_nonneg v₁]
  have hinner_G : ⟪u₁, G.toEuclideanLin v₁⟫_ℝ = 1 / 5 := by
    dsimp only [u₁, v₁, r2, G, M, W, H, τ]; exact case2_G_spectralNorm.1
  have hspec_G : Matrix.spectralNorm G = 1 / 5 := by
    dsimp only [G, M, W, H, τ]; exact case2_G_spectralNorm.2
  let ΔW : Matrix (Fin 6) (Fin 5) ℝ := Matrix.of fun r k ↦ a r * (-u₁ k)
  let ΔH : Matrix (Fin 6) (Fin (5 * 1)) ℝ := Matrix.of fun r idx ↦ a r * v₁ idx
  have hΔW_ob : IsObliqueTangentMatrix (pointMatrix p.1) ΔW :=
    isObliqueTangentMatrix_iff.mpr fun k ↦ by
      rw [hp1]
      have hcol : Matrix.frameCol ΔW k = (-u₁ k) • a := by
        ext r; simp [ΔW, Matrix.frameCol_apply, mul_comm]
      rw [hcol, inner_smul_right, haW k, mul_zero]
  have hΔH_ob : IsObliqueTangentMatrix (pointMatrix p.2) ΔH :=
    isObliqueTangentMatrix_iff.mpr fun idx ↦ by
      rw [hp2]
      have hcol : Matrix.frameCol ΔH idx = v₁ idx • a := by
        ext r; simp [ΔH, Matrix.frameCol_apply, mul_comm]
      rw [hcol, inner_smul_right, haH idx, mul_zero]
  let Δ : TangentSpace (ufmModel 6 5 1) p := mkUFMTangent p ΔW ΔH hΔW_ob hΔH_ob
  have hexp_bound : eP / eM ≤ 5 / 4 := by
    have h45 : (4 / 5 : ℝ) ≤ Real.exp (-1 / 5) := by
      linarith only [Real.add_one_le_exp (-1 / 5 : ℝ)]
    have hrat : eP / eM = (Real.exp (-1 / 5))⁻¹ := by
      dsimp [eP, eM, τ]
      rw [div_eq_mul_inv, Real.exp_neg, inv_inv, ← Real.exp_add]
      rw [show (1 / 10 + 1 / 10 : ℝ) = -(-1 / 5) by norm_num, Real.exp_neg]
    rw [hrat]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith only [h45])
  have hpM_ge : (2 / 11 : ℝ) ≤ pM := by
    have hden_le : Dp / eM ≤ 11 / 2 := by
      have h1 : Dp / eM = 2 * (eP / eM) + 3 := by
        dsimp [Dp]; rw [add_div, mul_div_assoc, mul_div_assoc, div_self heM_pos.ne', mul_one]
      linarith only [h1, hexp_bound]
    have hrat : pM = (Dp / eM)⁻¹ := by
      dsimp [pM]; rw [inv_div]
    rw [hrat, inv_eq_one_div, le_div_iff₀ (div_pos hDp_pos heM_pos)]
    linarith only [hden_le]
  have hqM_ge : (4 / 23 : ℝ) ≤ qM := by
    have hden_le : Dq / eM ≤ 23 / 4 := by
      have h1 : Dq / eM = 2 + 3 * (eP / eM) := by
        dsimp [Dq]; rw [add_div, mul_div_assoc, mul_div_assoc, div_self heM_pos.ne', mul_one]
      linarith only [h1, hexp_bound]
    have hrat : qM = (Dq / eM)⁻¹ := by
      dsimp [qM]; rw [inv_div]
    rw [hrat, inv_eq_one_div, le_div_iff₀ (div_pos hDq_pos heM_pos)]
    linarith only [hden_le]
  have hcurv_sum :
      -(∑ k : Fin 5, alphaVec τ W H k * u₁ k ^ 2) -
          ∑ idx : Fin (5 * 1), betaVec τ W H idx * v₁ idx ^ 2 =
        (9 / 5 : ℝ) * pM + (3 / 5 : ℝ) * qM := by
    have ha_sum : ∑ k : Fin 5, alphaVec τ W H k * u₁ k ^ 2 = -(3 / 5 : ℝ) * (pM + qM) := by
      rw [Fin.sum_univ_five]
      simp only [halpha_val, u₁]
      norm_num
      rw [hr2_sq]
      ring
    have hb_sum : ∑ idx : Fin (5 * 1), betaVec τ W H idx * v₁ idx ^ 2 = -(6 / 5 : ℝ) * pM := by
      rw [Fin.sum_univ_five]
      simp only [hbeta_val, v₁]
      norm_num
      rw [hr2_sq]
      ring
    rw [ha_sum, hb_sum]
    ring
  have hcurv_gt : (2 / 5 : ℝ) < (9 / 5 : ℝ) * pM + (3 / 5 : ℝ) * qM := by
    linarith only [hpM_ge, hqM_ge]
  have hhess :
      TauCeti.Manifold.hessian (ufmModel 6 5 1) (ceManifoldObjective 6 5 1 τ) p Δ Δ =
        τ * (-(2 / 5 : ℝ) + ((9 / 5 : ℝ) * pM + (3 / 5 : ℝ) * qM)) := by
    have hself := hessian_ceManifoldObjective_self τ p Δ
    simp only [Δ, ufmTangentW_mkUFMTangent, ufmTangentH_mkUFMTangent, hp1, hp2] at hself
    change TauCeti.Manifold.hessian (ufmModel 6 5 1) (ceManifoldObjective 6 5 1 τ) p Δ Δ =
      logitHessianBilin 5 1 M (τ • (Wᵀ * ΔH + ΔWᵀ * H)) (τ • (Wᵀ * ΔH + ΔWᵀ * H)) +
        2 * τ * (Gᵀ * (ΔWᵀ * ΔH)).trace -
        τ * ∑ k : Fin 5, alphaVec τ W H k * ‖Matrix.frameCol ΔW k‖ ^ 2 -
        τ * ∑ idx : Fin (5 * 1), betaVec τ W H idx * ‖Matrix.frameCol ΔH idx‖ ^ 2 at hself
    have hWΔH : Wᵀ * ΔH = 0 := by
      ext k idx; simp [W, case2W, ΔH, a, Matrix.mul_apply]
    have hΔWH : ΔWᵀ * H = 0 := by
      ext k idx; simp [ΔW, H, case2W, a, Matrix.mul_apply]
    have hWH_zero : Wᵀ * ΔH + ΔWᵀ * H = 0 := by rw [hWΔH, hΔWH, zero_add]
    have hbilin : logitHessianBilin 5 1 M (τ • (Wᵀ * ΔH + ΔWᵀ * H))
        (τ • (Wᵀ * ΔH + ΔWᵀ * H)) = 0 := by
      rw [hWH_zero, smul_zero, logitHessianBilin_zero_left]
    have htr_cross : (Gᵀ * (ΔWᵀ * ΔH)).trace = -(1 / 5 : ℝ) := by
      have ha_sq : ∑ r : Fin 6, a r * a r = 1 := by simp [a]
      have hprod : ∀ (k : Fin 5) (idx : Fin (5 * 1)), (ΔWᵀ * ΔH) k idx = -u₁ k * v₁ idx := by
        intro k idx
        rw [Matrix.mul_apply]
        simp_rw [Matrix.transpose_apply, ΔW, ΔH, Matrix.of_apply,
          show ∀ r : Fin 6, a r * (-u₁ k) * (a r * v₁ idx) = (a r * a r) * (-u₁ k * v₁ idx)
            from fun r ↦ by ring, ← Finset.sum_mul, ha_sq, one_mul]
      change (∑ idx : Fin (5 * 1), (Gᵀ * (ΔWᵀ * ΔH)) idx idx) = -(1 / 5 : ℝ)
      have htr1 : ∀ idx : Fin (5 * 1),
          (Gᵀ * (ΔWᵀ * ΔH)) idx idx = ∑ k : Fin 5, G k idx * (-u₁ k * v₁ idx) := fun idx ↦ by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.transpose_apply, hprod k idx]
      simp_rw [htr1]
      have hdot : (∑ idx : Fin (5 * 1), ∑ k : Fin 5, G k idx * (-u₁ k * v₁ idx)) =
          -⟪u₁, G.toEuclideanLin v₁⟫_ℝ := by
        rw [Finset.sum_comm]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        change (∑ k : Fin 5, ∑ idx : Fin (5 * 1), G k idx * (-u₁ k * v₁ idx)) =
          -∑ k : Fin 5, (G *ᵥ v₁.ofLp) k * u₁.ofLp k
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun idx _ ↦ by ring
      rw [hdot, hinner_G]
    have hW_norm : ∀ k : Fin 5, ‖Matrix.frameCol ΔW k‖ ^ 2 = u₁ k ^ 2 := fun k ↦ by
      have hcol : Matrix.frameCol ΔW k = (-u₁ k) • a := by
        ext r; simp [ΔW, Matrix.frameCol_apply, mul_comm]
      rw [hcol, norm_smul, Real.norm_eq_abs, ha_norm, mul_one, sq_abs, neg_sq]
    have hH_norm : ∀ idx : Fin (5 * 1), ‖Matrix.frameCol ΔH idx‖ ^ 2 = v₁ idx ^ 2 := fun idx ↦ by
      have hcol : Matrix.frameCol ΔH idx = v₁ idx • a := by
        ext r; simp [ΔH, Matrix.frameCol_apply, mul_comm]
      rw [hcol, norm_smul, Real.norm_eq_abs, ha_norm, mul_one, sq_abs]
    rw [hself, hbilin, zero_add, htr_cross]
    simp_rw [hW_norm, hH_norm]
    linarith only [hcurv_sum]
  refine ⟨p, ?_⟩; refine ⟨a, ?_⟩; refine ⟨u₁, ?_⟩; refine ⟨v₁, ?_⟩; refine ⟨Δ, ?_⟩
  rw [hp1]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, htemp,
    hp_crit, hnotmin, hbeta_ne, ha_norm, haW, haH, hu₁_norm, hv₁_norm,
    hinner_G.trans hspec_G.symm, ?_, ?_, ?_, ?_⟩
  · simp [Δ, ΔW, Real.one_rpow]
  · simp [Δ, ΔH, Real.one_rpow]
  · change 2 * Matrix.spectralNorm G <
      -(∑ k : Fin 5, alphaVec τ W H k * u₁ k ^ 2 / Real.sqrt 1) -
        ∑ idx : Fin (5 * 1), Real.sqrt 1 * betaVec τ W H idx * v₁ idx ^ 2
    rw [hspec_G, Real.sqrt_one]
    simp only [div_one, one_mul]
    rw [hcurv_sum]
    linarith only [hcurv_gt]
  · rw [hhess]; exact mul_pos (by dsimp [τ]; norm_num) (by linarith only [hcurv_gt])

end Papers.arxiv_2209_09211

end
