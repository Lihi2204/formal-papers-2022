module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Sun, "U-duality and Courant Algebroid
   in Exceptional Field Theory", arXiv:2211.08286 (v1), https://arxiv.org/abs/2211.08286.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2211_08286.Defs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# `SL(5)` Little Metric, Courant Anchor Mapping, and Non-Geometric U-Dual Frames

Formalization of Section 4 of Rui Sun, *U-duality and Courant Algebroid in Exceptional Field
Theory* (`arXiv:2211.08286v1`), under standard Lean axioms: `sl5ExtendedMetric` on
`AntisymmPair 5`, 4D dualizations, `sl5ActionIntegrand` invariance, `5 × 5` `sl5LittleMetric`
(geometric/non-geometric), repaired `sl5Vielbein`/`sl5VielbeinInv`, determinant law,
`sl5TransformMatrix`, `sl5Anchor`, unique dual-frame reconstructions, and Frames I–III (including
`sl5BuscherMatrix`).

## Source correspondence

- `main-M.tex`, Section 4 (`\label{sec:sl5}`, lines 526–838).

## Formalization notes

- Generalized vielbein `E^α_a` (line 606): `(5, 5)` entry is repaired from `e^{-1/2}` to
  `e^{+1/2} = √(det e)` so `E * E_invᵀ = 1` and `Eᵀ * E = m` hold simultaneously.
- Frame I `U = 1` (lines 754–755): matching `sl5GeomLittleMetric` requires
  `g̃ = (1 + V^2)^{-1/3} ((1 + V^2) g - (g V)(g V)ᵀ)`, `W̃ = (1 + V^2)^{-1/6} g V`, and
  `φ̃ = φ - (1 / 3) log (1 + V^2)`.
- Frame II (`\label{VW}`, lines 790–791): `(i, j)` carries `|g|^{1/2}` on `W_i W_j (1 + V^2)`,
  and `(5, 5)` is `|g|^{-1/2} V^2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08286

open Matrix BigOperators Finset

/-! ### Internal Block, Positive-Definiteness, and Contraction Helpers -/

private lemma row1_mul_col1 (u v : Fin 4 → ℝ) :
    replicateRow (Fin 1) u * replicateCol (Fin 1) v =
      (u ⬝ᵥ v) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; rw [Subsingleton.elim i j, replicateRow_mul_replicateCol_apply, Matrix.smul_apply,
    one_apply_eq, smul_eq_mul, mul_one]
private lemma outer_mulVec (u v x : Fin 4 → ℝ) :
    (replicateCol (Fin 1) u * replicateRow (Fin 1) v) *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i; simp only [mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_unique, replicateCol_apply,
    replicateRow_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma outer_mul_mat_outer (u v w z : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (replicateCol (Fin 1) u * replicateRow (Fin 1) v) * M *
      (replicateCol (Fin 1) w * replicateRow (Fin 1) z) =
      (v ⬝ᵥ (M *ᵥ w)) • (replicateCol (Fin 1) u * replicateRow (Fin 1) z) := by
  have hm : replicateRow (Fin 1) v * (M * replicateCol (Fin 1) w) =
      (v ⬝ᵥ (M *ᵥ w)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [← replicateCol_mulVec, row1_mul_col1]
  rw [show (replicateCol (Fin 1) u * replicateRow (Fin 1) v) * M *
      (replicateCol (Fin 1) w * replicateRow (Fin 1) z) =
    replicateCol (Fin 1) u * (replicateRow (Fin 1) v * (M * replicateCol (Fin 1) w)) *
      replicateRow (Fin 1) z by simp only [Matrix.mul_assoc],
    hm, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
private lemma outer_idem_of_dot {u v : Fin 4 → ℝ} (huv : v ⬝ᵥ u = 1) :
    (replicateCol (Fin 1) u * replicateRow (Fin 1) v) *
        (replicateCol (Fin 1) u * replicateRow (Fin 1) v) =
      replicateCol (Fin 1) u * replicateRow (Fin 1) v ∧
    (replicateCol (Fin 1) u * replicateRow (Fin 1) v) * replicateCol (Fin 1) u =
      replicateCol (Fin 1) u ∧
    replicateRow (Fin 1) v * (replicateCol (Fin 1) u * replicateRow (Fin 1) v) =
      replicateRow (Fin 1) v :=
  ⟨by have h := outer_mul_mat_outer u v u v 1; rwa [Matrix.mul_one, one_mulVec, huv, one_smul] at h,
    by rw [Matrix.mul_assoc, row1_mul_col1, huv, one_smul, Matrix.mul_one],
    by rw [← Matrix.mul_assoc, row1_mul_col1, huv, one_smul, Matrix.one_mul]⟩
private lemma isSymm_of_posDef {n : Type*} {P : Matrix n n ℝ} (hP : P.PosDef) : P.IsSymm := by
  simpa only [Matrix.IsSymm, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
    hP.isHermitian
private lemma row_vec_mul_symm {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.IsSymm) (V : Fin 4 → ℝ) :
    replicateRow (Fin 1) V * g = replicateRow (Fin 1) (g *ᵥ V) := by
  ext i j; rw [Matrix.mul_apply, replicateRow_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [replicateRow_apply, hg.apply k j, mul_comm]
private lemma posDef_smul_fin4 {P : Matrix (Fin 4) (Fin 4) ℝ} (hP : P.PosDef) {c : ℝ}
    (hc : 0 < c) : (c • P).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by rw [Matrix.IsHermitian,
    conjTranspose_eq_transpose_of_trivial, transpose_smul, (isSymm_of_posDef hP).eq]) fun x hx ↦ ?_
  rw [star_trivial, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (by simpa only [star_trivial] using hP.dotProduct_mulVec_pos hx)
private lemma inv_sqrt_mul_self {d : ℝ} (hd : 0 ≤ d) : (Real.sqrt d)⁻¹ * d = Real.sqrt d := by
  rcases eq_or_lt_of_le hd with rfl | hpos; · simp
  nth_rw 2 [← Real.mul_self_sqrt hd]
  rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_mul]
private lemma inv_sqrt_eq_div {d : ℝ} (hd : 0 < d) : (Real.sqrt d)⁻¹ = Real.sqrt d / d := by
  rw [eq_div_iff hd.ne', inv_sqrt_mul_self hd.le]
private lemma rpow_six_eq_of_scale {α d s : ℝ} (hα : 0 < α) (hd : 0 < d) (hs : 0 < s)
    (hdet : s ^ 2 = (s ^ 2 / α) ^ 4 * d) : s = (α ^ 4 * d⁻¹) ^ (6⁻¹ : ℝ) := by
  have hpos : 0 < α ^ 4 * d⁻¹ := mul_pos (pow_pos hα 4) (inv_pos.mpr hd)
  have hr : 0 < (α ^ 4 * d⁻¹) ^ (6⁻¹ : ℝ) := Real.rpow_pos_of_pos hpos _
  have hr6 : ((α ^ 4 * d⁻¹) ^ (6⁻¹ : ℝ)) ^ 6 = α ^ 4 * d⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
  have hs6 : s ^ 6 = α ^ 4 * d⁻¹ := by
    have h0 : s ^ 2 * 1 = s ^ 2 * (s ^ 6 * (d / α ^ 4)) := by
      calc s ^ 2 * 1 = s ^ 2 := mul_one _
        _ = (s ^ 2 / α) ^ 4 * d := hdet
        _ = s ^ 2 * (s ^ 6 * (d / α ^ 4)) := by ring
    have h1 := mul_left_cancel₀ (pow_ne_zero 2 hs.ne') h0
    field_simp [hα.ne', hd.ne'] at h1 ⊢; linarith
  have hlog := congrArg Real.log (hs6.trans hr6.symm); rw [Real.log_pow, Real.log_pow] at hlog
  rw [← Real.exp_log hs, ← Real.exp_log hr]; congr 1; linarith
private lemma exists_posDef_sqrt {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.PosDef) :
    ∃ e : Matrix (Fin 4) (Fin 4) ℝ, 0 < e.det ∧ eᵀ * e = g := by
  classical
  let u := hg.isHermitian.eigenvectorUnitary; let U : Matrix (Fin 4) (Fin 4) ℝ := u.1
  let lam := hg.isHermitian.eigenvalues; have hlam : ∀ i, 0 < lam i := hg.eigenvalues_pos
  have hspec : U * diagonal lam * Uᵀ = g := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hg.isHermitian.spectral_theorem.symm
  have hUtU : Uᵀ * U = 1 := by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.mem_iff.mp u.2).1
  let D : Matrix (Fin 4) (Fin 4) ℝ := diagonal fun i ↦ Real.sqrt (lam i)
  refine ⟨U * D * Uᵀ, ?_, ?_⟩
  · have hUdet : U.det * U.det = 1 := by
      have := congrArg Matrix.det hUtU; rwa [det_mul, det_transpose, det_one] at this
    rw [det_mul, det_mul, det_transpose, det_diagonal,
      show U.det * (∏ i, Real.sqrt (lam i)) * U.det =
        (U.det * U.det) * ∏ i, Real.sqrt (lam i) by ring, hUdet, one_mul]
    exact Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (hlam i)
  · have hDD : D * D = diagonal lam := by
      rw [diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hlam i).le
    calc (U * D * Uᵀ)ᵀ * (U * D * Uᵀ) = U * D * (Uᵀ * U) * D * Uᵀ := by
          simp only [D, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
      _ = U * (D * D) * Uᵀ := by rw [hUtU, Matrix.mul_one, Matrix.mul_assoc U D D]
      _ = g := by rw [hDD, hspec]
private lemma symm_block_decomp {P : Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ}
    (hPsym : P.IsSymm) :
    P.toBlocks₁₂ = replicateCol (Fin 1) (fun i ↦ P.toBlocks₁₂ i 0) ∧
    P.toBlocks₂₁ = replicateRow (Fin 1) (fun i ↦ P.toBlocks₁₂ i 0) ∧
    P.toBlocks₂₂ = P.toBlocks₂₂ 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
    P.toBlocks₁₁.IsHermitian :=
  ⟨by ext i j; rw [Subsingleton.elim j 0]; rfl,
    by ext i j; rw [Subsingleton.elim i 0]; exact (hPsym.apply (Sum.inr 0) (Sum.inl j)).symm,
    by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp,
    by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
       ext i j; exact (hPsym.apply (Sum.inl j) (Sum.inl i)).symm⟩
private lemma posDef_block_quad {P : Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ}
    (hPsym : P.IsSymm) (u : Fin 4 → ℝ) (t : ℝ) :
    star (Sum.elim u (fun _ ↦ t)) ⬝ᵥ (P *ᵥ Sum.elim u (fun _ ↦ t)) =
      u ⬝ᵥ (P.toBlocks₁₁ *ᵥ u) + 2 * t * ((fun i ↦ P.toBlocks₁₂ i 0) ⬝ᵥ u) +
        P.toBlocks₂₂ 0 0 * t ^ 2 := by
  rw [star_trivial, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Sum.elim_inl, Sum.elim_inr, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
    mul_add, Finset.sum_add_distrib, toBlocks₁₁, toBlocks₁₂, toBlocks₂₂, of_apply]
  rw [show (∑ x : Fin 4, u x * (P (Sum.inl x) (Sum.inr 0) * t)) =
        t * ∑ x, P (Sum.inl x) (Sum.inr 0) * u x by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show (∑ x : Fin 4, P (Sum.inr 0) (Sum.inl x) * u x) =
        ∑ x, P (Sum.inl x) (Sum.inr 0) * u x from
      Finset.sum_congr rfl fun i _ ↦ by rw [← hPsym.apply]]; ring
private lemma inv_congruence_apply {m U : Matrix (Fin 5) (Fin 5) ℝ} (hU : IsUnit U.det) :
    (Uᵀ * m * U)⁻¹ = U⁻¹ * m⁻¹ * (U⁻¹)ᵀ := by
  have hUt : (Uᵀ)⁻¹ = (U⁻¹)ᵀ :=
    Matrix.inv_eq_right_inv (by rw [← transpose_mul, nonsing_inv_mul U hU, transpose_one])
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hUt, Matrix.mul_assoc]
private lemma sum_congr_mat {U : Matrix (Fin 5) (Fin 5) ℝ} (hU : IsUnit U.det)
    (X : Matrix (Fin 5) (Fin 5) ℝ) (p q : Fin 5) :
    (∑ a, ∑ b, U p a * U q b * (U⁻¹ * X * (U⁻¹)ᵀ) a b) = X p q := by
  let Y := U⁻¹ * X * (U⁻¹)ᵀ
  rw [show (∑ a, ∑ b, U p a * U q b * Y a b) = (U * Y * Uᵀ) p q by
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      ring]
  have hUtU : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv U hU, transpose_one]
  dsimp [Y]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv U hU, Matrix.one_mul,
    Matrix.mul_assoc, hUtU, Matrix.mul_one]
private lemma sum_cov2_contract {M H U : Matrix (Fin 5) (Fin 5) ℝ} (hU : IsUnit U.det) :
    (∑ a, ∑ b, (U⁻¹ * M * (U⁻¹)ᵀ) a b * (Uᵀ * H * U) a b) = ∑ a, ∑ b, M a b * H a b := by
  have hUtU : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv U hU, transpose_one]
  have htr : ∀ A B : Matrix (Fin 5) (Fin 5) ℝ, (∑ a, ∑ b, A a b * B a b) = (Aᵀ * B).trace :=
    fun A B ↦ by rw [trace, Finset.sum_comm]; rfl
  rw [htr, htr, show (U⁻¹ * M * (U⁻¹)ᵀ)ᵀ * (Uᵀ * H * U) = U⁻¹ * (Mᵀ * H) * U by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((U⁻¹)ᵀ), hUtU, Matrix.one_mul],
    trace_mul_cycle, mul_nonsing_inv U hU, Matrix.one_mul]
private lemma sum4_congr {α : Type*} [AddCommMonoid α] {f g : Fin 5 → Fin 5 → Fin 5 → Fin 5 → α}
    (h : ∀ p p' q q', f p p' q q' = g p p' q q') :
    (∑ p, ∑ p', ∑ q, ∑ q', f p p' q q') = ∑ p, ∑ p', ∑ q, ∑ q', g p p' q q' :=
  Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun p' _ ↦
    Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q' _ ↦ h p p' q q'
private lemma sum2_mul_sum2 {α : Type*} [NonUnitalNonAssocSemiring α] (f g : Fin 5 → Fin 5 → α) :
    (∑ p, ∑ p', f p p') * (∑ q, ∑ q', g q q') = ∑ p, ∑ p', ∑ q, ∑ q', f p p' * g q q' := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
private lemma mul_sum2_mul_sum2 {α : Type*} [NonUnitalNonAssocSemiring α] (c : α)
    (f g : Fin 5 → Fin 5 → α) :
    c * (∑ p, ∑ p', f p p') * (∑ q, ∑ q', g q q') =
      ∑ p, ∑ p', ∑ q, ∑ q', c * f p p' * g q q' := by
  rw [show c * (∑ p, ∑ p', f p p') = ∑ p, ∑ p', c * f p p' by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _,
    sum2_mul_sum2]
private lemma contract4_mat {U : Matrix (Fin 5) (Fin 5) ℝ} (hU : IsUnit U.det)
    (A B : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Matrix (Fin 5) (Fin 5) ℝ)
    (S : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) :
    (∑ a, ∑ b, ∑ a', ∑ b', ∑ p, ∑ p', ∑ q, ∑ q',
      (U p a * U q b * (U⁻¹ * A p p' q q' * (U⁻¹)ᵀ) a b) *
      (U p' a' * U q' b' * (U⁻¹ * B p p' q q' * (U⁻¹)ᵀ) a' b') * S p p' q q') =
    ∑ p, ∑ q, ∑ p', ∑ q', A p p' q q' p q * B p p' q q' p' q' * S p p' q q' := by
  have hsw : ∀ F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ,
      (∑ a, ∑ b, ∑ a', ∑ b', ∑ p, ∑ p', ∑ q, ∑ q', F a b a' b' p p' q q') =
        ∑ p, ∑ p', ∑ q, ∑ q', ∑ a, ∑ b, ∑ a', ∑ b', F a b a' b' p p' q q' := fun F ↦ by
    rw [show (∑ a, ∑ b, ∑ a', ∑ b', ∑ p, ∑ p', ∑ q, ∑ q', F a b a' b' p p' q q') =
        ∑ x : Fin 5 × Fin 5 × Fin 5 × Fin 5, ∑ y : Fin 5 × Fin 5 × Fin 5 × Fin 5,
          F x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 by simp [Fintype.sum_prod_type],
      Finset.sum_comm]; simp [Fintype.sum_prod_type]
  rw [hsw]; refine Eq.trans (sum4_congr fun p p' q q' ↦ ?_)
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_congr_mat hU (A p p' q q') p q, sum_congr_mat hU (B p p' q q') p' q']

private lemma contract_mixed2 {U X : Matrix (Fin 5) (Fin 5) ℝ} (hU : IsUnit U.det)
    (Z : Fin 5 → Matrix (Fin 5) (Fin 5) ℝ) (b : Fin 5) :
    (∑ c, ∑ d, ∑ r, U r c * (U⁻¹ * X * (U⁻¹)ᵀ) c d * (Uᵀ * Z r * U) b d) =
      ∑ q, U q b * ∑ c, ∑ d, X c d * Z c q d := by
  let Y := U⁻¹ * X * (U⁻¹)ᵀ; let W : Fin 5 → Matrix (Fin 5) (Fin 5) ℝ := fun r ↦ Uᵀ * Z r * U
  have hUtU : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv U hU, transpose_one]
  have hcd : ∀ r, (∑ c, ∑ d, U r c * Y c d * W r b d) = ∑ q, U q b * ∑ d, X r d * Z r q d :=
    fun r ↦ by
      rw [show (∑ c, ∑ d, U r c * Y c d * W r b d) = (U * Y * (W r)ᵀ) r b by
          rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm],
        show U * Y * (W r)ᵀ = X * (Z r)ᵀ * U by
          dsimp [Y, W]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U, mul_nonsing_inv U hU, Matrix.one_mul,
            ← Matrix.mul_assoc ((U⁻¹)ᵀ), hUtU, Matrix.one_mul]]
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by rw [transpose_apply]; ring
  change (∑ c, ∑ d, ∑ r, U r c * Y c d * W r b d) = _
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]; simp_rw [hcd]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm

private lemma scale_data {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    let r := (c ^ 4 * d⁻¹) ^ (6⁻¹ : ℝ)
    0 < r ∧ Real.exp (-(2 * Real.log (r / c)) / 2) = c / r ∧ r ^ 6 = c ^ 4 * d⁻¹ := by
  have hpos : 0 < c ^ 4 * d⁻¹ := mul_pos (pow_pos hc 4) (inv_pos.mpr hd)
  have hr : 0 < (c ^ 4 * d⁻¹) ^ (6⁻¹ : ℝ) := Real.rpow_pos_of_pos hpos _
  exact ⟨hr, by rw [show -(2 * Real.log ((c ^ 4 * d⁻¹) ^ (6⁻¹ : ℝ) / c)) / 2 =
      -Real.log ((c ^ 4 * d⁻¹) ^ (6⁻¹ : ℝ) / c) by ring, Real.exp_neg,
      Real.exp_log (div_pos hr hc), inv_div],
    by rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num⟩

private lemma scale_sqrt_det {c : ℝ} {M : Matrix (Fin 4) (Fin 4) ℝ} (hc : 0 < c)
    (hd : 0 < M.det) {r : ℝ} (hr : 0 < r) (hr6 : r ^ 6 = c ^ 4 * M.det⁻¹) :
    Real.sqrt ((r ^ 2 / c) • M).det = r := by
  rw [show ((r ^ 2 / c) • M).det = r ^ 2 by
      rw [det_smul, Fintype.card_fin]
      calc (r ^ 2 / c) ^ 4 * M.det = (r ^ 2 * r ^ 6) / c ^ 4 * M.det := by ring
        _ = r ^ 2 := by rw [hr6]; field_simp [hc.ne', hd.ne'], Real.sqrt_sq hr.le]

private lemma scale_unique {c : ℝ} {M g' : Matrix (Fin 4) (Fin 4) ℝ} {phi' r : ℝ}
    (hc : 0 < c) (hM : 0 < M.det) (hg' : g'.PosDef) (hr_def : r = (c ^ 4 * M.det⁻¹) ^ (6⁻¹ : ℝ))
    (hhexp : Real.exp (-(2 * Real.log (r / c)) / 2) = c / r)
    (hg_eq : g' = (Real.sqrt g'.det ^ 2 / c) • M)
    (hexp' : Real.exp (-phi' / 2) = c / Real.sqrt g'.det) :
    Real.sqrt g'.det = r ∧ g' = (r ^ 2 / c) • M ∧ phi' = 2 * Real.log (r / c) := by
  have hr_eq : Real.sqrt g'.det = r := by
    have hdet' := congrArg Matrix.det hg_eq; rw [det_smul, Fintype.card_fin] at hdet'
    rw [hr_def]; exact rpow_six_eq_of_scale hc hM (Real.sqrt_pos.mpr hg'.det_pos)
      (by simpa [← (Real.sq_sqrt hg'.det_pos.le).symm] using hdet')
  exact ⟨hr_eq, by rw [hg_eq, hr_eq], by
    linarith [Real.exp_injective (show Real.exp (-phi' / 2) =
      Real.exp (-(2 * Real.log (r / c)) / 2) by rw [hhexp, hexp', hr_eq])]⟩

private lemma posDef_schur_quad_aux {P : Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ} (hP : P.PosDef) :
    let A := P.toBlocks₁₁; let b : Fin 4 → ℝ := fun i ↦ P.toBlocks₁₂ i 0
    let α := P.toBlocks₂₂ 0 0
    0 < α ∧ A.PosDef ∧ (A - α⁻¹ • (replicateCol (Fin 1) b * replicateRow (Fin 1) b)).PosDef ∧
      0 < α - b ⬝ᵥ (A⁻¹ *ᵥ b) := by
  have hPsym := isSymm_of_posDef hP; obtain ⟨_, _, _, hAH⟩ := symm_block_decomp hPsym
  set A := P.toBlocks₁₁; set b : Fin 4 → ℝ := fun i ↦ P.toBlocks₁₂ i 0; set α := P.toBlocks₂₂ 0 0
  have hα : 0 < α := by
    have h0 := hP.dotProduct_mulVec_pos (show Sum.elim (0 : Fin 4 → ℝ) (fun _ ↦ 1) ≠ 0 from
      fun h ↦ one_ne_zero (congrFun h (Sum.inr 0)))
    rw [posDef_block_quad hPsym 0 1, mulVec_zero] at h0; simpa [α] using h0
  have hA : A.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hAH fun x hx ↦ by
    have h0 := hP.dotProduct_mulVec_pos (show Sum.elim x (fun _ : Fin 1 ↦ (0 : ℝ)) ≠ 0 from
      fun h ↦ hx (funext fun i ↦ congrFun h (Sum.inl i)))
    rw [posDef_block_quad hPsym x 0] at h0; simpa [A] using h0
  refine ⟨hα, hA, Matrix.PosDef.of_dotProduct_mulVec_pos (by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul,
        transpose_mul, transpose_replicateRow, transpose_replicateCol]
      exact sub_left_inj.mpr (by
        simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hAH))
      fun x hx ↦ ?_, ?_⟩
  · have hPy := hP.dotProduct_mulVec_pos (show Sum.elim x (fun _ ↦ -(α⁻¹ * (b ⬝ᵥ x))) ≠ 0 from
      fun h ↦ hx (funext fun i ↦ congrFun h (Sum.inl i)))
    rw [posDef_block_quad hPsym x (-(α⁻¹ * (b ⬝ᵥ x)))] at hPy
    rw [star_trivial, sub_mulVec, smul_mulVec, outer_mulVec, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm x b]
    convert hPy using 1; field_simp [hα.ne']; ring
  · have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
    have hPy := hP.dotProduct_mulVec_pos (show Sum.elim (-(A⁻¹ *ᵥ b)) (fun _ ↦ 1) ≠ 0 from
      fun h ↦ one_ne_zero (congrFun h (Sum.inr 0)))
    rw [posDef_block_quad hPsym (-(A⁻¹ *ᵥ b)) 1, mulVec_neg, dotProduct_neg, neg_dotProduct,
      neg_neg, mulVec_mulVec, mul_nonsing_inv A hAu, one_mulVec, dotProduct_comm, dotProduct_neg]
      at hPy
    convert hPy using 1; ring

/-! ### 1. `10 × 10` Extended Metric, 4D Dualizations, and `SL(5)` Action Density -/

/-- Canonical equivalence `(Fin 4 ⊕ Fin 1) ≃ Fin 5`. -/
def sl5Fin5Equiv : Fin 4 ⊕ Fin 1 ≃ Fin 5 := finSumFinEquiv

/-- Reindexing map transporting `4 + 1` block matrices to `5 × 5` matrices on `Fin 5`. -/
def sl5ToFin5 (M : Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.reindex sl5Fin5Equiv sl5Fin5Equiv M

/-- Reindexing via `sl5ToFin5` preserves determinants. -/
@[simp] theorem det_sl5ToFin5 (M : Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ) :
    (sl5ToFin5 M).det = M.det := Matrix.det_reindex_self sl5Fin5Equiv M

/-- Reindexing via `sl5ToFin5` preserves positive definiteness. -/
theorem posDef_sl5ToFin5 {M : Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ} (hM : M.PosDef) :
    (sl5ToFin5 M).PosDef := hM.submatrix sl5Fin5Equiv.symm.injective

/-- The `10 × 10` generalized metric `M_{aa', bb'} = m_{ab} m_{a'b'} - m_{ab'} m_{a'b}` on
`AntisymmPair 5`. -/
def sl5ExtendedMetric (m : Matrix (Fin 5) (Fin 5) ℝ) :
    Matrix (AntisymmPair 5) (AntisymmPair 5) ℝ := wedgeTwoMatrix m

/-- Unapplied definitional equality for `sl5ExtendedMetric`. -/
theorem sl5ExtendedMetric_def (m : Matrix (Fin 5) (Fin 5) ℝ) :
    sl5ExtendedMetric m = wedgeTwoMatrix m := by rfl

/-- Entrywise minor formula for `sl5ExtendedMetric`. -/
@[simp, grind =] theorem sl5ExtendedMetric_apply (m : Matrix (Fin 5) (Fin 5) ℝ)
    (p q : AntisymmPair 5) :
    sl5ExtendedMetric m p q = m p.1.1 q.1.1 * m p.1.2 q.1.2 - m p.1.1 q.1.2 * m p.1.2 q.1.1 := by
  rw [sl5ExtendedMetric_def, wedgeTwoMatrix_apply]

/-- Symmetry of `sl5ExtendedMetric m` for symmetric `m`. -/
theorem isSymm_sl5ExtendedMetric {m : Matrix (Fin 5) (Fin 5) ℝ} (hm : m.IsSymm) :
    (sl5ExtendedMetric m).IsSymm := isSymm_wedgeTwoMatrix hm

/-- Positive definiteness of `sl5ExtendedMetric m` whenever `m.PosDef`. -/
theorem posDef_sl5ExtendedMetric {m : Matrix (Fin 5) (Fin 5) ℝ} (hm : m.PosDef) :
    (sl5ExtendedMetric m).PosDef := posDef_wedgeTwoMatrix hm

/-- `SL(5)` congruence covariance of `sl5ExtendedMetric`. -/
theorem sl5ExtendedMetric_congruence (m U : Matrix (Fin 5) (Fin 5) ℝ) :
    sl5ExtendedMetric (Uᵀ * m * U) =
      (wedgeTwoMatrix U)ᵀ * sl5ExtendedMetric m * wedgeTwoMatrix U := by
  rw [sl5ExtendedMetric_def, sl5ExtendedMetric_def, wedgeTwoMatrix_mul, wedgeTwoMatrix_mul,
    wedgeTwoMatrix_transpose]

/-- 4D contravariant dualization `V^i = (1 / 6) (√|det g|)⁻¹ ∑_{j,k,l} ε^{ijkl} C_{jkl}`. -/
def sl5DualVector (g : Matrix (Fin 4) (Fin 4) ℝ) (C : Fin 4 → Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ (6⁻¹ : ℝ) * (Real.sqrt |g.det|)⁻¹ *
    ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, leviCivita ![i, j, k, l] * C j k l

/-- Component formula for `sl5DualVector`. -/
@[simp, grind =] theorem sl5DualVector_apply (g : Matrix (Fin 4) (Fin 4) ℝ)
    (C : Fin 4 → Fin 4 → Fin 4 → ℝ) (i : Fin 4) :
    sl5DualVector g C i = (6⁻¹ : ℝ) * (Real.sqrt |g.det|)⁻¹ *
      ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, leviCivita ![i, j, k, l] * C j k l := by rfl

/-- 4D covariant dualization `W_i = (1 / 6) √|det g| ∑_{j,k,l} ε_{ijkl} Ω^{jkl}`. -/
def sl5DualCovector (g : Matrix (Fin 4) (Fin 4) ℝ) (Ω : Fin 4 → Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ (6⁻¹ : ℝ) * Real.sqrt |g.det| *
    ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, leviCivita ![i, j, k, l] * Ω j k l

/-- Component formula for `sl5DualCovector`. -/
@[simp, grind =] theorem sl5DualCovector_apply (g : Matrix (Fin 4) (Fin 4) ℝ)
    (Ω : Fin 4 → Fin 4 → Fin 4 → ℝ) (i : Fin 4) :
    sl5DualCovector g Ω i = (6⁻¹ : ℝ) * Real.sqrt |g.det| *
      ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, leviCivita ![i, j, k, l] * Ω j k l := by rfl

/-- Algebraic integrand of the `SL(5)` action in terms of `m`, `∂_{aa'} m`, and
`∂_{aa'} ∂_{bb'} m`. -/
def sl5ActionIntegrand (m : Matrix (Fin 5) (Fin 5) ℝ)
    (dm : Fin 5 → Fin 5 → Matrix (Fin 5) (Fin 5) ℝ)
    (d2m : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  let mInv := m⁻¹; let dmInv := fun a a' ↦ -(mInv * dm a a' * mInv)
  let dLog := fun a a' ↦ (mInv * dm a a').trace
  let d2mInv := fun a a' b b' ↦ mInv * dm a a' * mInv * dm b b' * mInv +
    mInv * dm b b' * mInv * dm a a' * mInv - mInv * d2m a a' b b' * mInv
  let d2Log := fun a a' b b' ↦ (mInv * d2m a a' b b' - mInv * dm a a' * mInv * dm b b').trace
  |m.det|⁻¹ * (-(8⁻¹ : ℝ) * ∑ a, ∑ b, ∑ a', ∑ b', ∑ c, ∑ d,
      mInv a b * mInv a' b' * dmInv a a' c d * dm b b' c d + (2⁻¹ : ℝ) * ∑ a, ∑ b, ∑ a', ∑ b',
      ∑ c, ∑ d, mInv a b * mInv a' b' * dmInv a a' c d * dm c b' b d + (2⁻¹ : ℝ) * ∑ a, ∑ b, ∑ a',
      ∑ b', dmInv a a' a b * dmInv b b' a' b' + (3 / 8 : ℝ) * ∑ a, ∑ b, ∑ a', ∑ b', mInv a b *
      mInv a' b' * dLog a a' * dLog b b' - 2 * ∑ a, ∑ b, ∑ a', ∑ b', mInv a' b' * dmInv a a' a b *
      dLog b b' + ∑ a, ∑ b, ∑ a', ∑ b', mInv a' b' * d2mInv a a' b b' a b - ∑ a, ∑ b, ∑ a', ∑ b',
      mInv a b * mInv a' b' * d2Log a a' b b')

/-- Action of a constant matrix `U` on extended first derivatives `∂_{aa'} m_{cd}`. -/
def sl5TransformDeriv1 (U : Matrix (Fin 5) (Fin 5) ℝ)
    (dm : Fin 5 → Fin 5 → Matrix (Fin 5) (Fin 5) ℝ) (a a' : Fin 5) : Matrix (Fin 5) (Fin 5) ℝ :=
  ∑ c, ∑ c', (U c a * U c' a') • (Uᵀ * dm c c' * U)

/-- Action of a constant matrix `U` on extended second derivatives `∂_{aa'} ∂_{bb'} m_{cd}`. -/
def sl5TransformDeriv2 (U : Matrix (Fin 5) (Fin 5) ℝ)
    (d2m : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Matrix (Fin 5) (Fin 5) ℝ)
    (a a' b b' : Fin 5) : Matrix (Fin 5) (Fin 5) ℝ :=
  ∑ c, ∑ c', ∑ d, ∑ d', (U c a * U c' a' * U d b * U d' b') • (Uᵀ * d2m c c' d d' * U)

private lemma sl5Conj_mul1 {U : Matrix (Fin 5) (Fin 5) ℝ} (hU : IsUnit U.det)
    (X Y : Matrix (Fin 5) (Fin 5) ℝ) : (U⁻¹ * X * (U⁻¹)ᵀ) * (Uᵀ * Y * U) = U⁻¹ * (X * Y) * U := by
  have hUtU : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv U hU, transpose_one]
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc ((U⁻¹)ᵀ), hUtU, Matrix.one_mul]

private lemma sl5Conj_mul2 {U : Matrix (Fin 5) (Fin 5) ℝ} (hU : IsUnit U.det)
    (X Y Z : Matrix (Fin 5) (Fin 5) ℝ) :
    (U⁻¹ * X * (U⁻¹)ᵀ) * (Uᵀ * Y * U) * (U⁻¹ * Z * (U⁻¹)ᵀ) = U⁻¹ * (X * Y * Z) * (U⁻¹)ᵀ := by
  rw [sl5Conj_mul1 hU]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U, mul_nonsing_inv U hU, Matrix.one_mul]

private lemma sl5Deriv1_conj {m U : Matrix (Fin 5) (Fin 5) ℝ} (hU : IsUnit U.det)
    (dm : Fin 5 → Fin 5 → Matrix (Fin 5) (Fin 5) ℝ) (a a' : Fin 5) :
    (Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm a a' * (Uᵀ * m * U)⁻¹ =
      ∑ p, ∑ p', (U p a * U p' a') • (U⁻¹ * (m⁻¹ * dm p p' * m⁻¹) * (U⁻¹)ᵀ) := by
  rw [inv_congruence_apply hU, sl5TransformDeriv1]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, sl5Conj_mul2 hU]

private lemma sl5Deriv1_neg {m U : Matrix (Fin 5) (Fin 5) ℝ} (hU : IsUnit U.det)
    (dm : Fin 5 → Fin 5 → Matrix (Fin 5) (Fin 5) ℝ) (a a' : Fin 5) :
    -((Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm a a' * (Uᵀ * m * U)⁻¹) =
      ∑ p, ∑ p', (U p a * U p' a') • (U⁻¹ * (-(m⁻¹ * dm p p' * m⁻¹)) * (U⁻¹)ᵀ) := by
  rw [sl5Deriv1_conj hU, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← smul_neg]; simp only [Matrix.mul_neg, Matrix.neg_mul]

private lemma sl5Deriv1_log {m U : Matrix (Fin 5) (Fin 5) ℝ} (hU : IsUnit U.det)
    (dm : Fin 5 → Fin 5 → Matrix (Fin 5) (Fin 5) ℝ) (a a' : Fin 5) :
    ((Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm a a').trace =
      ∑ p, ∑ p', U p a * U p' a' * (m⁻¹ * dm p p').trace := by
  rw [inv_congruence_apply hU, sl5TransformDeriv1]
  simp_rw [Matrix.mul_sum, trace_sum, Matrix.mul_smul, sl5Conj_mul1 hU, trace_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [trace_mul_cycle, mul_nonsing_inv U hU, Matrix.one_mul]

private lemma sl5Deriv2_conj_log {m U : Matrix (Fin 5) (Fin 5) ℝ} (hU : IsUnit U.det)
    (dm : Fin 5 → Fin 5 → Matrix (Fin 5) (Fin 5) ℝ)
    (d2m : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Matrix (Fin 5) (Fin 5) ℝ) (a a' b b' : Fin 5) :
    ((Uᵀ * m * U)⁻¹ * sl5TransformDeriv2 U d2m a a' b b' -
      (Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm a a' *
        (Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm b b').trace =
      ∑ p, ∑ p', ∑ q, ∑ q', U p a * U p' a' * U q b * U q' b' *
        (m⁻¹ * d2m p p' q q' - m⁻¹ * dm p p' * m⁻¹ * dm q q').trace := by
  have htr : ∀ X : Matrix (Fin 5) (Fin 5) ℝ, (U⁻¹ * X * U).trace = X.trace := fun X ↦ by
    rw [trace_mul_cycle, mul_nonsing_inv U hU, Matrix.one_mul]
  rw [trace_sub, show ((Uᵀ * m * U)⁻¹ * sl5TransformDeriv2 U d2m a a' b b').trace =
        ∑ p, ∑ p', ∑ q, ∑ q', U p a * U p' a' * U q b * U q' b' * (m⁻¹ * d2m p p' q q').trace by
      rw [inv_congruence_apply hU, sl5TransformDeriv2]
      simp_rw [Matrix.mul_sum, trace_sum, Matrix.mul_smul, sl5Conj_mul1 hU, trace_smul, htr,
        smul_eq_mul],
    show ((Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm a a' *
        (Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm b b').trace =
        ∑ p, ∑ p', ∑ q, ∑ q', U p a * U p' a' * U q b * U q' b' *
          (m⁻¹ * dm p p' * m⁻¹ * dm q q').trace by
      rw [sl5Deriv1_conj hU, sl5TransformDeriv1]; simp_rw [Matrix.sum_mul, trace_sum,
        Matrix.smul_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [trace_sum, trace_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [Matrix.mul_smul, sl5Conj_mul1 hU, trace_smul, htr, smul_eq_mul]; ring]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub, ← trace_sub]

private lemma sl5Deriv2_conj_inv {m U : Matrix (Fin 5) (Fin 5) ℝ} (hU : IsUnit U.det)
    (dm : Fin 5 → Fin 5 → Matrix (Fin 5) (Fin 5) ℝ)
    (d2m : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Matrix (Fin 5) (Fin 5) ℝ) (a a' b b' : Fin 5) :
    (Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm a a' * (Uᵀ * m * U)⁻¹ *
        sl5TransformDeriv1 U dm b b' * (Uᵀ * m * U)⁻¹ +
      (Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm b b' * (Uᵀ * m * U)⁻¹ *
        sl5TransformDeriv1 U dm a a' * (Uᵀ * m * U)⁻¹ -
      (Uᵀ * m * U)⁻¹ * sl5TransformDeriv2 U d2m a a' b b' * (Uᵀ * m * U)⁻¹ =
      ∑ p, ∑ p', ∑ q, ∑ q', (U p a * U p' a' * U q b * U q' b') • (U⁻¹ *
        (m⁻¹ * dm p p' * m⁻¹ * dm q q' * m⁻¹ +
          m⁻¹ * dm q q' * m⁻¹ * dm p p' * m⁻¹ - m⁻¹ * d2m p p' q q' * m⁻¹) * (U⁻¹)ᵀ) := by
  have hprod : ∀ x x' y y',
      (Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm x x' * (Uᵀ * m * U)⁻¹ *
        sl5TransformDeriv1 U dm y y' * (Uᵀ * m * U)⁻¹ =
      ∑ p, ∑ p', ∑ q, ∑ q', (U p x * U p' x' * U q y * U q' y') •
        (U⁻¹ * (m⁻¹ * dm p p' * m⁻¹ * dm q q' * m⁻¹) * (U⁻¹)ᵀ) := fun x x' y y' ↦ by
    rw [sl5Deriv1_conj hU, sl5TransformDeriv1, inv_congruence_apply hU]
    simp_rw [Matrix.sum_mul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun p' _ ↦ ?_
    rw [show (U⁻¹ * (m⁻¹ * dm p p' * m⁻¹) * (U⁻¹)ᵀ) *
        (∑ c, ∑ c', (U c y * U c' y') • (Uᵀ * dm c c' * U)) * (U⁻¹ * m⁻¹ * (U⁻¹)ᵀ) =
        ∑ q, ∑ q', (U q y * U q' y') • (U⁻¹ * (m⁻¹ * dm p p' * m⁻¹ * dm q q' * m⁻¹) * (U⁻¹)ᵀ) by
      simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, sl5Conj_mul2 hU],
      Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [smul_smul]; exact congrArg₂ _ (by ring) rfl
  have hswap : (∑ p, ∑ p', ∑ q, ∑ q', (U p b * U p' b' * U q a * U q' a') •
        (U⁻¹ * (m⁻¹ * dm p p' * m⁻¹ * dm q q' * m⁻¹) * (U⁻¹)ᵀ)) =
      ∑ p, ∑ p', ∑ q, ∑ q', (U p a * U p' a' * U q b * U q' b') •
        (U⁻¹ * (m⁻¹ * dm q q' * m⁻¹ * dm p p' * m⁻¹) * (U⁻¹)ᵀ) := by
    rw [show ∀ F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Matrix (Fin 5) (Fin 5) ℝ,
        (∑ p, ∑ p', ∑ q, ∑ q', F p p' q q') = ∑ p, ∑ p', ∑ q, ∑ q', F q q' p p' from fun F ↦ by
      rw [show (∑ p, ∑ p', ∑ q, ∑ q', F p p' q q') =
          ∑ x : Fin 5 × Fin 5, ∑ y : Fin 5 × Fin 5, F x.1 x.2 y.1 y.2 by
        simp [Fintype.sum_prod_type], Finset.sum_comm]; simp [Fintype.sum_prod_type]]
    exact sum4_congr fun _ _ _ _ ↦ by congr 1; ring
  rw [hprod a a' b b', hprod b b' a a', hswap, show (Uᵀ * m * U)⁻¹ *
      sl5TransformDeriv2 U d2m a a' b b' * (Uᵀ * m * U)⁻¹ =
      ∑ p, ∑ p', ∑ q, ∑ q', (U p a * U p' a' * U q b * U q' b') •
        (U⁻¹ * (m⁻¹ * d2m p p' q q' * m⁻¹) * (U⁻¹)ᵀ) by
    rw [inv_congruence_apply hU, sl5TransformDeriv2]
    simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, sl5Conj_mul2 hU]]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← mul_add, ← mul_sub]
  exact sum4_congr fun _ _ _ _ ↦ by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.add_apply, Matrix.sub_apply]

/-- Global `SL(5)` invariance of `sl5ActionIntegrand` under any constant `U` with `U.det = 1`. -/
theorem sl5ActionIntegrand_invariant {m U : Matrix (Fin 5) (Fin 5) ℝ} (hU : U.det = 1)
    (dm : Fin 5 → Fin 5 → Matrix (Fin 5) (Fin 5) ℝ)
    (d2m : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Matrix (Fin 5) (Fin 5) ℝ) :
    sl5ActionIntegrand (Uᵀ * m * U) (sl5TransformDeriv1 U dm) (sl5TransformDeriv2 U d2m) =
      sl5ActionIntegrand m dm d2m := by
  have hUu : IsUnit U.det := by rw [hU]; exact isUnit_one
  have hdet : (Uᵀ * m * U).det = m.det := by rw [det_mul, det_mul, det_transpose, hU]; ring
  let dmInv := fun a a' ↦ -(m⁻¹ * dm a a' * m⁻¹); let dLog := fun a a' ↦ (m⁻¹ * dm a a').trace
  let d2mInv := fun a a' b b' ↦ m⁻¹ * dm a a' * m⁻¹ * dm b b' * m⁻¹ +
    m⁻¹ * dm b b' * m⁻¹ * dm a a' * m⁻¹ - m⁻¹ * d2m a a' b b' * m⁻¹
  let d2Log := fun a a' b b' ↦ (m⁻¹ * d2m a a' b b' - m⁻¹ * dm a a' * m⁻¹ * dm b b').trace
  let M' := U⁻¹ * m⁻¹ * (U⁻¹)ᵀ; have hM'_eq : (Uᵀ * m * U)⁻¹ = M' := inv_congruence_apply hUu
  have hsw24 : ∀ F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ,
      (∑ c, ∑ d, ∑ p, ∑ p', ∑ q, ∑ q', F c d p p' q q') =
        ∑ p, ∑ p', ∑ q, ∑ q', ∑ c, ∑ d, F c d p p' q q' := fun F ↦ by
    rw [show (∑ c, ∑ d, ∑ p, ∑ p', ∑ q, ∑ q', F c d p p' q q') = ∑ x : Fin 5 × Fin 5,
        ∑ y : Fin 5 × Fin 5 × Fin 5 × Fin 5, F x.1 x.2 y.1 y.2.1 y.2.2.1 y.2.2.2 by
      simp [Fintype.sum_prod_type], Finset.sum_comm]; simp [Fintype.sum_prod_type]
  have ht1 : (∑ a, ∑ b, ∑ a', ∑ b', ∑ c, ∑ d, M' a b * M' a' b' *
      (-((Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm a a' * (Uᵀ * m * U)⁻¹)) c d *
      sl5TransformDeriv1 U dm b b' c d) =
      ∑ a, ∑ b, ∑ a', ∑ b', ∑ c, ∑ d, m⁻¹ a b * m⁻¹ a' b' * dmInv a a' c d * dm b b' c d := by
    refine Eq.trans (Eq.trans (sum4_congr fun a b a' b' ↦ ?_)
      (contract4_mat hUu (fun _ _ _ _ ↦ m⁻¹) (fun _ _ _ _ ↦ m⁻¹)
        (fun p p' q q' ↦ ∑ c, ∑ d, dmInv p p' c d * dm q q' c d)))
      (sum4_congr fun _ _ _ _ ↦ by simp_rw [Finset.mul_sum, mul_assoc])
    rw [sl5Deriv1_neg hUu, sl5TransformDeriv1]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [mul_sum2_mul_sum2]; rw [hsw24]; refine sum4_congr fun p p' q q' ↦ ?_
    rw [show (∑ c, ∑ d, M' a b * M' a' b' *
          (U p a * U p' a' * (U⁻¹ * -(m⁻¹ * dm p p' * m⁻¹) * (U⁻¹)ᵀ) c d) *
          (U q b * U q' b' * (Uᵀ * dm q q' * U) c d)) =
        U p a * U q b * (U⁻¹ * m⁻¹ * (U⁻¹)ᵀ) a b *
          (U p' a' * U q' b' * (U⁻¹ * m⁻¹ * (U⁻¹)ᵀ) a' b') *
          ∑ c, ∑ d, (U⁻¹ * dmInv p p' * (U⁻¹)ᵀ) c d * (Uᵀ * dm q q' * U) c d from by
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by dsimp [M', dmInv]; ring, sum_cov2_contract hUu]
  have ht2 : (∑ a, ∑ b, ∑ a', ∑ b', ∑ c, ∑ d, M' a b * M' a' b' *
      (-((Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm a a' * (Uᵀ * m * U)⁻¹)) c d *
      sl5TransformDeriv1 U dm c b' b d) =
      ∑ a, ∑ b, ∑ a', ∑ b', ∑ c, ∑ d, m⁻¹ a b * m⁻¹ a' b' * dmInv a a' c d * dm c b' b d := by
    refine Eq.trans (Eq.trans (sum4_congr fun a b a' b' ↦ ?_)
      (contract4_mat hUu (fun _ _ _ _ ↦ m⁻¹) (fun _ _ _ _ ↦ m⁻¹)
        (fun p p' q q' ↦ ∑ c, ∑ d, dmInv p p' c d * dm c q' q d)))
      (sum4_congr fun _ _ _ _ ↦ by simp_rw [Finset.mul_sum, mul_assoc])
    rw [sl5Deriv1_neg hUu]; dsimp [sl5TransformDeriv1]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [mul_sum2_mul_sum2]; rw [hsw24]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun p' _ ↦ ?_
    rw [Finset.sum_comm]; refine Eq.trans (Finset.sum_congr rfl fun q' _ ↦ ?_) Finset.sum_comm
    have hstep : (∑ r, ∑ c, ∑ d, M' a b * M' a' b' *
          (U p a * U p' a' * (U⁻¹ * -(m⁻¹ * dm p p' * m⁻¹) * (U⁻¹)ᵀ) c d) *
          (U r c * U q' b' * (Uᵀ * dm r q' * U) b d)) =
        (U p a * U p' a' * U q' b' * M' a b * M' a' b') *
          ∑ c, ∑ d, ∑ r, U r c * (U⁻¹ * dmInv p p' * (U⁻¹)ᵀ) c d * (Uᵀ * dm r q' * U) b d := by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp [dmInv]; ring
    rw [hstep, contract_mixed2 hUu (fun r ↦ dm r q') b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by dsimp [M']; ring
  have ht3 : (∑ a, ∑ b, ∑ a', ∑ b',
      (-((Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm a a' * (Uᵀ * m * U)⁻¹)) a b *
        (-((Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm b b' * (Uᵀ * m * U)⁻¹)) a' b') =
      ∑ a, ∑ b, ∑ a', ∑ b', dmInv a a' a b * dmInv b b' a' b' := by
    refine Eq.trans (Eq.trans (sum4_congr fun a b a' b' ↦ ?_)
      (contract4_mat hUu (fun p p' _ _ ↦ dmInv p p') (fun _ _ q q' ↦ dmInv q q')
        (fun _ _ _ _ ↦ 1))) (sum4_congr fun _ _ _ _ ↦ mul_one _)
    rw [sl5Deriv1_neg hUu, sl5Deriv1_neg hUu]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; rw [sum2_mul_sum2]
    exact sum4_congr fun _ _ _ _ ↦ by dsimp [dmInv]; ring
  have ht4 : (∑ a, ∑ b, ∑ a', ∑ b',
      M' a b * M' a' b' * ((Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm a a').trace *
        ((Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm b b').trace) =
      ∑ a, ∑ b, ∑ a', ∑ b', m⁻¹ a b * m⁻¹ a' b' * dLog a a' * dLog b b' := by
    refine Eq.trans (Eq.trans (sum4_congr fun a b a' b' ↦ ?_)
      (contract4_mat hUu (fun _ _ _ _ ↦ m⁻¹) (fun _ _ _ _ ↦ m⁻¹)
        (fun p p' q q' ↦ dLog p p' * dLog q q')))
      (sum4_congr fun _ _ _ _ ↦ (mul_assoc _ _ _).symm)
    rw [sl5Deriv1_log hUu, sl5Deriv1_log hUu, mul_sum2_mul_sum2]
    exact sum4_congr fun _ _ _ _ ↦ by dsimp [M', dLog]; ring
  have ht5 : (∑ a, ∑ b, ∑ a', ∑ b',
      M' a' b' * (-((Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm a a' * (Uᵀ * m * U)⁻¹)) a b *
        ((Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm b b').trace) =
      ∑ a, ∑ b, ∑ a', ∑ b', m⁻¹ a' b' * dmInv a a' a b * dLog b b' := by
    refine Eq.trans (Eq.trans (sum4_congr fun a b a' b' ↦ ?_)
      (contract4_mat hUu (fun p p' _ _ ↦ dmInv p p') (fun _ _ _ _ ↦ m⁻¹)
        (fun _ _ q q' ↦ dLog q q'))) (sum4_congr fun _ _ _ _ ↦ by ring)
    rw [sl5Deriv1_neg hUu, sl5Deriv1_log hUu]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; rw [mul_sum2_mul_sum2]
    exact sum4_congr fun _ _ _ _ ↦ by dsimp [M', dmInv, dLog]; ring
  have ht6 : (∑ a, ∑ b, ∑ a', ∑ b', M' a' b' *
      ((Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm a a' * (Uᵀ * m * U)⁻¹ *
          sl5TransformDeriv1 U dm b b' * (Uᵀ * m * U)⁻¹ +
        (Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm b b' * (Uᵀ * m * U)⁻¹ *
          sl5TransformDeriv1 U dm a a' * (Uᵀ * m * U)⁻¹ -
        (Uᵀ * m * U)⁻¹ * sl5TransformDeriv2 U d2m a a' b b' * (Uᵀ * m * U)⁻¹) a b) =
      ∑ a, ∑ b, ∑ a', ∑ b', m⁻¹ a' b' * d2mInv a a' b b' a b := by
    refine Eq.trans (Eq.trans (sum4_congr fun a b a' b' ↦ ?_)
      (contract4_mat hUu d2mInv (fun _ _ _ _ ↦ m⁻¹) (fun _ _ _ _ ↦ 1)))
      (sum4_congr fun _ _ _ _ ↦ by rw [mul_one, mul_comm])
    rw [sl5Deriv2_conj_inv hUu]; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]; exact sum4_congr fun _ _ _ _ ↦ by dsimp [M', d2mInv]; ring
  have ht7 : (∑ a, ∑ b, ∑ a', ∑ b', M' a b * M' a' b' *
      ((Uᵀ * m * U)⁻¹ * sl5TransformDeriv2 U d2m a a' b b' -
        (Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm a a' *
          (Uᵀ * m * U)⁻¹ * sl5TransformDeriv1 U dm b b').trace) =
      ∑ a, ∑ b, ∑ a', ∑ b', m⁻¹ a b * m⁻¹ a' b' * d2Log a a' b b' := by
    refine Eq.trans (sum4_congr fun a b a' b' ↦ ?_)
      (contract4_mat hUu (fun _ _ _ _ ↦ m⁻¹) (fun _ _ _ _ ↦ m⁻¹) d2Log)
    rw [sl5Deriv2_conj_log hUu]; simp_rw [Finset.mul_sum]
    exact sum4_congr fun _ _ _ _ ↦ by dsimp [M', d2Log]; ring
  unfold sl5ActionIntegrand; dsimp only; rw [hdet]
  simp only [hM'_eq] at ht1 ht2 ht3 ht4 ht5 ht6 ht7 ⊢; rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7]

/-! ### 2. `5 × 5` Little Metric, Repaired Vielbein, and Determinant Law -/

/-- General `5 × 5` little metric `m_{ab}(g, V, W, φ)` on `Fin 4 ⊕ Fin 1`. -/
def sl5LittleMetric (g : Matrix (Fin 4) (Fin 4) ℝ) (V W : Fin 4 → ℝ) (phi : ℝ) :
    Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ :=
  let vCov := g *ᵥ V; let vSq := V ⬝ᵥ vCov
  Real.exp (-phi / 2) • fromBlocks ((Real.sqrt g.det)⁻¹ • (g + replicateCol (Fin 1) W *
      replicateRow (Fin 1) vCov + replicateCol (Fin 1) vCov * replicateRow (Fin 1) W +
      (1 + vSq) • (replicateCol (Fin 1) W * replicateRow (Fin 1) W)))
    (replicateCol (Fin 1) (vCov + (1 + vSq) • W)) (replicateRow (Fin 1) (vCov + (1 + vSq) • W))
    ((Real.sqrt g.det * (1 + vSq)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))

/-- Geometric-frame `5 × 5` little metric `m_{ab}(g, V, φ)` (`W = 0`) on `Fin 4 ⊕ Fin 1`. -/
def sl5GeomLittleMetric (g : Matrix (Fin 4) (Fin 4) ℝ) (V : Fin 4 → ℝ) (phi : ℝ) :
    Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ :=
  let vCov := g *ᵥ V; let vSq := V ⬝ᵥ vCov
  Real.exp (-phi / 2) • fromBlocks ((Real.sqrt g.det)⁻¹ • g) (replicateCol (Fin 1) vCov)
    (replicateRow (Fin 1) vCov) ((Real.sqrt g.det * (1 + vSq)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))

/-- Non-geometric-frame `5 × 5` little metric `m̃_{ab}(g̃, W, φ)` (`V = 0`) on `Fin 4 ⊕ Fin 1`. -/
def sl5NonGeomLittleMetric (g : Matrix (Fin 4) (Fin 4) ℝ) (W : Fin 4 → ℝ) (phi : ℝ) :
    Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ :=
  Real.exp (-phi / 2) • fromBlocks
    ((Real.sqrt g.det)⁻¹ • (g + replicateCol (Fin 1) W * replicateRow (Fin 1) W))
    (replicateCol (Fin 1) W) (replicateRow (Fin 1) W)
    (Real.sqrt g.det • (1 : Matrix (Fin 1) (Fin 1) ℝ))

/-- Definitional formula for `sl5LittleMetric`. -/
theorem sl5LittleMetric_def (g : Matrix (Fin 4) (Fin 4) ℝ) (V W : Fin 4 → ℝ) (phi : ℝ) :
    sl5LittleMetric g V W phi =
      let vCov := g *ᵥ V; let vSq := V ⬝ᵥ vCov
      Real.exp (-phi / 2) • fromBlocks ((Real.sqrt g.det)⁻¹ • (g + replicateCol (Fin 1) W *
          replicateRow (Fin 1) vCov + replicateCol (Fin 1) vCov * replicateRow (Fin 1) W +
          (1 + vSq) • (replicateCol (Fin 1) W * replicateRow (Fin 1) W)))
        (replicateCol (Fin 1) (vCov + (1 + vSq) • W))
        (replicateRow (Fin 1) (vCov + (1 + vSq) • W))
        ((Real.sqrt g.det * (1 + vSq)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by rfl
/-- Definitional formula for `sl5GeomLittleMetric`. -/
theorem sl5GeomLittleMetric_def (g : Matrix (Fin 4) (Fin 4) ℝ) (V : Fin 4 → ℝ) (phi : ℝ) :
    sl5GeomLittleMetric g V phi = Real.exp (-phi / 2) • fromBlocks ((Real.sqrt g.det)⁻¹ • g)
      (replicateCol (Fin 1) (g *ᵥ V)) (replicateRow (Fin 1) (g *ᵥ V))
      ((Real.sqrt g.det * (1 + V ⬝ᵥ (g *ᵥ V))) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by rfl
/-- Definitional formula for `sl5NonGeomLittleMetric`. -/
theorem sl5NonGeomLittleMetric_def (g : Matrix (Fin 4) (Fin 4) ℝ) (W : Fin 4 → ℝ) (phi : ℝ) :
    sl5NonGeomLittleMetric g W phi = Real.exp (-phi / 2) • fromBlocks
      ((Real.sqrt g.det)⁻¹ • (g + replicateCol (Fin 1) W * replicateRow (Fin 1) W))
      (replicateCol (Fin 1) W) (replicateRow (Fin 1) W)
      (Real.sqrt g.det • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by rfl
/-- Setting `W = 0` in `sl5LittleMetric` recovers `sl5GeomLittleMetric`. -/
@[simp] theorem sl5LittleMetric_zero_right (g : Matrix (Fin 4) (Fin 4) ℝ) (V : Fin 4 → ℝ)
    (phi : ℝ) : sl5LittleMetric g V 0 phi = sl5GeomLittleMetric g V phi := by
  simp [sl5LittleMetric, sl5GeomLittleMetric]
/-- Setting `V = 0` in `sl5LittleMetric` recovers `sl5NonGeomLittleMetric`. -/
@[simp] theorem sl5LittleMetric_zero_left (g : Matrix (Fin 4) (Fin 4) ℝ) (W : Fin 4 → ℝ)
    (phi : ℝ) : sl5LittleMetric g 0 W phi = sl5NonGeomLittleMetric g W phi := by
  simp [sl5LittleMetric, sl5NonGeomLittleMetric]
/-- Repaired `SL(5)` generalized vielbein `E^α_a` on `Fin 4 ⊕ Fin 1` (`(5, 5)` repaired to
`√(det e)`). -/
def sl5Vielbein (e : Matrix (Fin 4) (Fin 4) ℝ) (V W : Fin 4 → ℝ) (phi : ℝ) :
    Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ :=
  Real.exp (-phi / 4) • fromBlocks
    ((Real.sqrt e.det)⁻¹ • (e + replicateCol (Fin 1) (e *ᵥ V) * replicateRow (Fin 1) W))
    (Real.sqrt e.det • replicateCol (Fin 1) (e *ᵥ V))
    ((Real.sqrt e.det)⁻¹ • replicateRow (Fin 1) W)
    (Real.sqrt e.det • (1 : Matrix (Fin 1) (Fin 1) ℝ))
/-- Inverse `SL(5)` generalized vielbein `E_α^a` on `Fin 4 ⊕ Fin 1`. -/
def sl5VielbeinInv (e : Matrix (Fin 4) (Fin 4) ℝ) (V W : Fin 4 → ℝ) (phi : ℝ) :
    Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ :=
  Real.exp (phi / 4) • fromBlocks (Real.sqrt e.det • (e⁻¹)ᵀ)
    (-(Real.sqrt e.det)⁻¹ • replicateCol (Fin 1) ((e⁻¹)ᵀ *ᵥ W))
    (-Real.sqrt e.det • replicateRow (Fin 1) V)
    (((Real.sqrt e.det)⁻¹ * (1 + V ⬝ᵥ W)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
/-- Definitional formula for `sl5VielbeinInv`. -/
theorem sl5VielbeinInv_def (e : Matrix (Fin 4) (Fin 4) ℝ) (V W : Fin 4 → ℝ) (phi : ℝ) :
    sl5VielbeinInv e V W phi =
      Real.exp (phi / 4) • fromBlocks (Real.sqrt e.det • (e⁻¹)ᵀ)
        (-(Real.sqrt e.det)⁻¹ • replicateCol (Fin 1) ((e⁻¹)ᵀ *ᵥ W))
        (-Real.sqrt e.det • replicateRow (Fin 1) V)
        (((Real.sqrt e.det)⁻¹ * (1 + V ⬝ᵥ W)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by rfl
/-- Right-inverse identity `E * (E_inv)ᵀ = 1` for the repaired `SL(5)` vielbein (`0 < e.det`). -/
theorem sl5Vielbein_mul_inv_transpose {e : Matrix (Fin 4) (Fin 4) ℝ} (he : 0 < e.det)
    (V W : Fin 4 → ℝ) (phi : ℝ) :
    sl5Vielbein e V W phi * (sl5VielbeinInv e V W phi)ᵀ = 1 := by
  have heu : IsUnit e.det := isUnit_iff_ne_zero.mpr he.ne'
  have hs : Real.sqrt e.det ≠ 0 := (Real.sqrt_pos.mpr he).ne'
  have hWe : replicateRow (Fin 1) W * e⁻¹ = replicateRow (Fin 1) ((e⁻¹)ᵀ *ᵥ W) := by
    rw [← replicateRow_vecMul, mulVec_transpose]
  rw [sl5Vielbein, sl5VielbeinInv, transpose_smul, smul_mul_smul, show Real.exp (-phi / 4) *
      Real.exp (phi / 4) = 1 by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero, one_smul,
    fromBlocks_transpose, transpose_smul, transpose_transpose, transpose_smul,
    transpose_replicateRow, transpose_smul, transpose_replicateCol, transpose_smul, transpose_one,
    fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · rw [smul_mul_smul, inv_mul_cancel₀ hs, one_smul, Matrix.add_mul, mul_nonsing_inv e heu,
      Matrix.mul_assoc, hWe, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show Real.sqrt e.det * -(Real.sqrt e.det)⁻¹ = -1 by field_simp [hs], neg_one_smul,
      add_neg_cancel_right]
  · rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, show -Real.sqrt e.det * (Real.sqrt e.det)⁻¹
        = -1 by field_simp [hs], neg_one_smul, Matrix.add_mul, ← replicateCol_mulVec,
      Matrix.mul_assoc, row1_mul_col1, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, Matrix.mul_one]
    ext; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, replicateCol_apply,
      Matrix.zero_apply, smul_eq_mul, dotProduct_comm V W]; field_simp [hs]; ring
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul, hWe,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.one_mul,
      show -(Real.sqrt e.det)⁻¹ * Real.sqrt e.det = -1 by field_simp [hs], neg_one_smul,
      add_neg_cancel]
  · rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, show -Real.sqrt e.det * (Real.sqrt e.det)⁻¹
        = -1 by field_simp [hs], neg_one_smul, row1_mul_col1, smul_mul_smul, one_mul,
      dotProduct_comm W V]
    ext; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hs]; ring

/-- Left-inverse identity `(E_inv)ᵀ * E = 1` for the repaired `SL(5)` vielbein (`0 < e.det`). -/
theorem sl5Vielbein_inv_transpose_mul {e : Matrix (Fin 4) (Fin 4) ℝ} (he : 0 < e.det)
    (V W : Fin 4 → ℝ) (phi : ℝ) :
    (sl5VielbeinInv e V W phi)ᵀ * sl5Vielbein e V W phi = 1 := by
  have h := sl5Vielbein_mul_inv_transpose he V W phi
  exact (Matrix.inv_eq_right_inv h) ▸ Matrix.nonsing_inv_mul _
    (isUnit_iff_exists_inv.mpr ⟨_, by rw [← det_mul, h, det_one]⟩)

/-- Metric-vielbein factorization `Eᵀ * E = sl5LittleMetric (eᵀ * e) V W phi` (`0 < e.det`). -/
theorem sl5Vielbein_transpose_mul_self {e : Matrix (Fin 4) (Fin 4) ℝ} (he : 0 < e.det)
    (V W : Fin 4 → ℝ) (phi : ℝ) :
    (sl5Vielbein e V W phi)ᵀ * sl5Vielbein e V W phi = sl5LittleMetric (eᵀ * e) V W phi := by
  have hs : Real.sqrt e.det ≠ 0 := (Real.sqrt_pos.mpr he).ne'
  have hs2 : Real.sqrt e.det * Real.sqrt e.det = e.det := Real.mul_self_sqrt he.le
  have heV_tr : replicateRow (Fin 1) (e *ᵥ V) * e = replicateRow (Fin 1) ((eᵀ * e) *ᵥ V) := by
    rw [← replicateRow_vecMul, ← mulVec_transpose, mulVec_mulVec]
  have heV_norm : (e *ᵥ V) ⬝ᵥ (e *ᵥ V) = V ⬝ᵥ ((eᵀ * e) *ᵥ V) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]
  rw [sl5Vielbein, sl5LittleMetric, show Real.sqrt (eᵀ * e).det = e.det by
      rw [det_mul, det_transpose, Real.sqrt_mul_self he.le], transpose_smul, smul_mul_smul,
    show Real.exp (-phi / 4) * Real.exp (-phi / 4) = Real.exp (-phi / 2) by
      rw [← Real.exp_add]; ring_nf, fromBlocks_transpose, fromBlocks_multiply]
  congr 2
  · simp only [transpose_smul, transpose_add, transpose_mul, transpose_replicateRow,
      transpose_replicateCol, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul,
      Matrix.mul_add]
    have hmid := outer_mul_mat_outer W (e *ᵥ V) (e *ᵥ V) W 1
    rw [Matrix.mul_one, one_mulVec, heV_norm] at hmid
    rw [show eᵀ * (replicateCol (Fin 1) (e *ᵥ V) * replicateRow (Fin 1) W) =
        replicateCol (Fin 1) ((eᵀ * e) *ᵥ V) * replicateRow (Fin 1) W by
        rw [← Matrix.mul_assoc, ← replicateCol_mulVec, mulVec_mulVec],
      show replicateCol (Fin 1) W * replicateRow (Fin 1) (e *ᵥ V) * e =
        replicateCol (Fin 1) W * replicateRow (Fin 1) ((eᵀ * e) *ᵥ V) by
        rw [Matrix.mul_assoc, heV_tr], hmid]
    ext; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [inv_sqrt_eq_div he]; field_simp [he.ne']
    rw [show (Real.sqrt e.det) ^ 2 = e.det by rw [sq, hs2]]; ring
  · simp only [transpose_smul, transpose_add, transpose_mul, transpose_replicateRow,
      transpose_replicateCol, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Matrix.add_mul, ← replicateCol_mulVec, mulVec_mulVec, Matrix.mul_assoc, row1_mul_col1,
      heV_norm, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, mul_inv_cancel₀ hs, one_smul]
    ext; simp only [Matrix.add_apply, Matrix.smul_apply, replicateCol_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  · simp only [transpose_smul, transpose_replicateCol, transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.one_mul]
    rw [Matrix.mul_add, heV_tr, ← Matrix.mul_assoc, row1_mul_col1, heV_norm, Matrix.smul_mul,
      Matrix.one_mul, smul_add, smul_smul, inv_mul_cancel₀ hs, one_smul]
    ext; simp only [Matrix.add_apply, Matrix.smul_apply, replicateRow_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  · simp only [transpose_smul, transpose_replicateCol, transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, row1_mul_col1, heV_norm]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_one, smul_eq_mul]
    rw [show Real.sqrt e.det * (Real.sqrt e.det * V ⬝ᵥ ((eᵀ * e) *ᵥ V)) *
          (1 : Matrix (Fin 1) (Fin 1) ℝ) i j + Real.sqrt e.det * Real.sqrt e.det *
          (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = (Real.sqrt e.det * Real.sqrt e.det) *
          (1 + V ⬝ᵥ ((eᵀ * e) *ᵥ V)) * (1 : Matrix (Fin 1) (Fin 1) ℝ) i j by ring, hs2]

/-- Positive definiteness of `sl5LittleMetric g V W phi` whenever `g.PosDef`. -/
theorem posDef_sl5LittleMetric {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.PosDef) (V W : Fin 4 → ℝ)
    (phi : ℝ) : (sl5LittleMetric g V W phi).PosDef := by
  obtain ⟨e, he_det, rfl⟩ := exists_posDef_sqrt hg
  rw [← sl5Vielbein_transpose_mul_self he_det V W phi]
  exact posDef_transpose_mul_self (isUnit_iff_exists_inv.mpr
    ⟨_, by rw [← det_mul, sl5Vielbein_mul_inv_transpose he_det V W phi, det_one]⟩)

/-- Positive definiteness of `sl5GeomLittleMetric g V phi` whenever `g.PosDef`. -/
theorem posDef_sl5GeomLittleMetric {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.PosDef) (V : Fin 4 → ℝ)
    (phi : ℝ) : (sl5GeomLittleMetric g V phi).PosDef := by
  rw [← sl5LittleMetric_zero_right]; exact posDef_sl5LittleMetric hg V 0 phi

/-- Positive definiteness of `sl5NonGeomLittleMetric g W phi` whenever `g.PosDef`. -/
theorem posDef_sl5NonGeomLittleMetric {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.PosDef)
    (W : Fin 4 → ℝ) (phi : ℝ) : (sl5NonGeomLittleMetric g W phi).PosDef := by
  rw [← sl5LittleMetric_zero_left]; exact posDef_sl5LittleMetric hg 0 W phi

/-- Exact determinant law `(sl5LittleMetric g V W phi).det = exp (-5 φ / 2) (√(det g))⁻¹`,
independent of `V` and `W`. -/
theorem det_sl5LittleMetric {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.PosDef) (V W : Fin 4 → ℝ)
    (phi : ℝ) :
    (sl5LittleMetric g V W phi).det = Real.exp (-5 * phi / 2) * (Real.sqrt g.det)⁻¹ := by
  obtain ⟨e, he, rfl⟩ := exists_posDef_sqrt hg
  have hs : Real.sqrt e.det ≠ 0 := (Real.sqrt_pos.mpr he).ne'
  have hs2 : Real.sqrt e.det * Real.sqrt e.det = e.det := Real.mul_self_sqrt he.le
  have hinv_e' : e.det⁻¹ * Real.sqrt e.det = (Real.sqrt e.det)⁻¹ := by
    nth_rw 1 [← hs2]; rw [mul_inv, mul_assoc, inv_mul_cancel₀ hs, mul_one]
  have hdetE : (sl5Vielbein e V W phi).det = Real.exp (-5 * phi / 4) * (Real.sqrt e.det)⁻¹ := by
    rw [show sl5Vielbein e V W phi = Real.exp (-phi / 4) •
        (fromBlocks ((Real.sqrt e.det)⁻¹ • e) (Real.sqrt e.det • replicateCol (Fin 1) (e *ᵥ V)) 0
            (Real.sqrt e.det • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
          fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℝ) 0
            (e.det⁻¹ • replicateRow (Fin 1) W) (1 : Matrix (Fin 1) (Fin 1) ℝ)) by
        rw [sl5Vielbein, fromBlocks_multiply]
        simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, Matrix.one_mul, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul, hinv_e']; congr 2; rw [smul_add],
      det_smul, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, det_mul,
      det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, det_one, mul_one, mul_one,
      det_smul, Fintype.card_fin, det_smul, Fintype.card_fin, det_one, pow_one, mul_one,
      show Real.exp (-phi / 4) ^ (4 + 1) = Real.exp (-5 * phi / 4) by
        rw [← Real.exp_nat_mul]; ring_nf, mul_assoc,
      show (Real.sqrt e.det)⁻¹ ^ 4 * (e.det * Real.sqrt e.det) = (Real.sqrt e.det)⁻¹ by
        nth_rw 2 [← hs2]; field_simp [hs]]
  rw [← sl5Vielbein_transpose_mul_self he V W phi, det_mul, det_transpose, hdetE, det_mul,
    det_transpose, Real.sqrt_mul_self he.le, show (Real.exp (-5 * phi / 4) * (Real.sqrt e.det)⁻¹) *
        (Real.exp (-5 * phi / 4) * (Real.sqrt e.det)⁻¹) = (Real.exp (-5 * phi / 4) *
        Real.exp (-5 * phi / 4)) * ((Real.sqrt e.det)⁻¹ * (Real.sqrt e.det)⁻¹) by ring,
    ← Real.exp_add, show -5 * phi / 4 + -5 * phi / 4 = -5 * phi / 2 by ring, ← mul_inv, hs2]

/-! ### 3. `SL(5)` Field Transformation, Courant Anchor, and Unique Dual Frames -/

/-- General `4 + 1` block `SL(5)` transformation matrix `U = [[a, b], [cᵀ, d]]` on
`Fin 4 ⊕ Fin 1`. -/
def sl5TransformMatrix (a : Matrix (Fin 4) (Fin 4) ℝ) (b c : Fin 4 → ℝ) (d : ℝ) :
    Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ :=
  fromBlocks a (replicateCol (Fin 1) b) (replicateRow (Fin 1) c)
    (d • (1 : Matrix (Fin 1) (Fin 1) ℝ))

/-- Schur-complement determinant
`(sl5TransformMatrix a b c d).det = a.det * (d - c ⬝ᵥ a⁻¹ *ᵥ b)`. -/
theorem det_sl5TransformMatrix {a : Matrix (Fin 4) (Fin 4) ℝ} (ha : IsUnit a.det)
    (b c : Fin 4 → ℝ) (d : ℝ) :
    (sl5TransformMatrix a b c d).det = a.det * (d - c ⬝ᵥ (a⁻¹ *ᵥ b)) := by
  let ia : Invertible a := ⟨a⁻¹, nonsing_inv_mul a ha, mul_nonsing_inv a ha⟩
  rw [sl5TransformMatrix, det_fromBlocks₁₁]
  change a.det * (d • 1 - replicateRow (Fin 1) c * a⁻¹ * replicateCol (Fin 1) b).det = _
  rw [Matrix.mul_assoc, ← replicateCol_mulVec, row1_mul_col1, ← sub_smul]; simp

/-- Courant algebroid anchor `γ^i_j = a^i_j + √(det g) V^i c_j`. -/
def sl5Anchor (g : Matrix (Fin 4) (Fin 4) ℝ) (V : Fin 4 → ℝ) (a : Matrix (Fin 4) (Fin 4) ℝ)
    (c : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  a + Real.sqrt g.det • (replicateCol (Fin 1) V * replicateRow (Fin 1) c)

/-- Definitional formula for `sl5Anchor`. -/
theorem sl5Anchor_def (g : Matrix (Fin 4) (Fin 4) ℝ) (V : Fin 4 → ℝ)
    (a : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) :
    sl5Anchor g V a c =
      a + Real.sqrt g.det • (replicateCol (Fin 1) V * replicateRow (Fin 1) c) := by rfl

/-- Component formula `(sl5Anchor g V a c) i j = a i j + √(det g) * V i * c j`. -/
@[simp, grind =] theorem sl5Anchor_apply (g : Matrix (Fin 4) (Fin 4) ℝ) (V : Fin 4 → ℝ)
    (a : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (i j : Fin 4) :
    sl5Anchor g V a c i j = a i j + Real.sqrt g.det * V i * c j := by
  rw [sl5Anchor_def, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_unique,
    replicateCol_apply, replicateRow_apply, smul_eq_mul, mul_assoc]

/-- Auxiliary covector `σ = g *ᵥ (b + √(det g) d V) + det g d ((γᵀ)⁻¹ *ᵥ c)`. -/
def sl5TransformedSigma (g : Matrix (Fin 4) (Fin 4) ℝ) (V : Fin 4 → ℝ)
    (a : Matrix (Fin 4) (Fin 4) ℝ) (b c : Fin 4 → ℝ) (d : ℝ) : Fin 4 → ℝ :=
  g *ᵥ (b + (Real.sqrt g.det * d) • V) + (g.det * d) • (((sl5Anchor g V a c)ᵀ)⁻¹ *ᵥ c)

/-- Upper-left `4 × 4` block of `Uᵀ * sl5GeomLittleMetric g V phi * U` in terms of `sl5Anchor`. -/
theorem sl5Transform_geom_toBlocks₁₁ {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.PosDef)
    (V : Fin 4 → ℝ) (phi : ℝ) (a : Matrix (Fin 4) (Fin 4) ℝ) (b c : Fin 4 → ℝ) (d : ℝ) :
    ((sl5TransformMatrix a b c d)ᵀ * sl5GeomLittleMetric g V phi *
      sl5TransformMatrix a b c d).toBlocks₁₁ =
      Real.exp (-phi / 2) • (Real.sqrt g.det)⁻¹ •
        ((sl5Anchor g V a c)ᵀ * g * sl5Anchor g V a c +
          g.det • (replicateCol (Fin 1) c * replicateRow (Fin 1) c)) := by
  have hs : Real.sqrt g.det ≠ 0 := (Real.sqrt_pos.mpr hg.det_pos).ne'
  rw [sl5GeomLittleMetric, sl5TransformMatrix, Matrix.mul_smul, Matrix.smul_mul,
    fromBlocks_transpose, transpose_replicateCol, transpose_replicateRow, transpose_smul,
    transpose_one, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul,
    toBlocks_fromBlocks₁₁]
  congr 1; simp only [sl5Anchor_def, transpose_add, transpose_smul, transpose_mul,
    transpose_replicateRow, transpose_replicateCol, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_add, smul_smul]
  rw [show aᵀ * g * (replicateCol (Fin 1) V * replicateRow (Fin 1) c) =
      aᵀ * replicateCol (Fin 1) (g *ᵥ V) * replicateRow (Fin 1) c by
      rw [Matrix.mul_assoc aᵀ, ← Matrix.mul_assoc g, ← replicateCol_mulVec, Matrix.mul_assoc],
    show replicateCol (Fin 1) c * replicateRow (Fin 1) V * g * a =
      replicateCol (Fin 1) c * replicateRow (Fin 1) (g *ᵥ V) * a by
      rw [Matrix.mul_assoc (replicateCol (Fin 1) c), row_vec_mul_symm (isSymm_of_posDef hg) V],
    Matrix.mul_assoc (replicateCol (Fin 1) c) (replicateRow (Fin 1) (g *ᵥ V)) a,
    outer_mul_mat_outer c V V c g, Matrix.mul_one]
  ext; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hinv_s : (Real.sqrt g.det)⁻¹ * Real.sqrt g.det = 1 := inv_mul_cancel₀ hs
  set s := Real.sqrt g.det
  rw [hinv_s, show s⁻¹ * (s * s) = s by rw [← mul_assoc, hinv_s, one_mul],
    inv_sqrt_mul_self hg.det_pos.le]; ring

/-- Factored anchor form of the upper-left `4 × 4` block when `IsUnit γ.det`. -/
theorem sl5Transform_geom_toBlocks₁₁_factored {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.PosDef)
    (V : Fin 4 → ℝ) (phi : ℝ) (a : Matrix (Fin 4) (Fin 4) ℝ) (b c : Fin 4 → ℝ) (d : ℝ)
    (hγ : IsUnit (sl5Anchor g V a c).det) :
    ((sl5TransformMatrix a b c d)ᵀ * sl5GeomLittleMetric g V phi *
      sl5TransformMatrix a b c d).toBlocks₁₁ =
      Real.exp (-phi / 2) • (Real.sqrt g.det)⁻¹ •
        ((sl5Anchor g V a c)ᵀ * (g + g.det • ((replicateRow (Fin 1) c * (sl5Anchor g V a c)⁻¹)ᵀ *
            (replicateRow (Fin 1) c * (sl5Anchor g V a c)⁻¹))) * sl5Anchor g V a c) := by
  rw [sl5Transform_geom_toBlocks₁₁ hg]; set γ := sl5Anchor g V a c
  have hγt : γᵀ * (γ⁻¹)ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul γ hγ, transpose_one]
  congr 2; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]; congr 2
  calc replicateCol (Fin 1) c * replicateRow (Fin 1) c
      = (γᵀ * (γ⁻¹)ᵀ) * replicateCol (Fin 1) c * (replicateRow (Fin 1) c * (γ⁻¹ * γ)) := by
        rw [hγt, nonsing_inv_mul γ hγ, Matrix.one_mul, Matrix.mul_one]
    _ = γᵀ * ((replicateRow (Fin 1) c * γ⁻¹)ᵀ * (replicateRow (Fin 1) c * γ⁻¹)) * γ := by
        simp only [transpose_mul, transpose_replicateRow, Matrix.mul_assoc]

/-- Upper-right `4 × 1` block of `Uᵀ * sl5GeomLittleMetric g V phi * U` in terms of `sl5Anchor`. -/
theorem sl5Transform_geom_toBlocks₁₂ {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.PosDef)
    (V : Fin 4 → ℝ) (phi : ℝ) (a : Matrix (Fin 4) (Fin 4) ℝ) (b c : Fin 4 → ℝ) (d : ℝ) :
    ((sl5TransformMatrix a b c d)ᵀ * sl5GeomLittleMetric g V phi *
      sl5TransformMatrix a b c d).toBlocks₁₂ =
      Real.exp (-phi / 2) • (Real.sqrt g.det)⁻¹ • replicateCol (Fin 1)
        ((sl5Anchor g V a c)ᵀ *ᵥ (g *ᵥ (b + (Real.sqrt g.det * d) • V)) + (g.det * d) • c) := by
  rw [sl5GeomLittleMetric, sl5TransformMatrix, Matrix.mul_smul, Matrix.smul_mul,
    fromBlocks_transpose, transpose_replicateCol, transpose_replicateRow, transpose_smul,
    transpose_one, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul,
    toBlocks_fromBlocks₁₂]
  congr 1; rw [sl5Anchor_def, transpose_add, transpose_smul, transpose_mul, transpose_replicateRow,
    transpose_replicateCol, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, Matrix.add_mul,
    Matrix.add_mul, show aᵀ * ((Real.sqrt g.det)⁻¹ • g) * replicateCol (Fin 1) b =
      (Real.sqrt g.det)⁻¹ • replicateCol (Fin 1) (aᵀ *ᵥ (g *ᵥ b)) by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← replicateCol_mulVec,
        ← replicateCol_mulVec, ← replicateCol_smul],
    show replicateCol (Fin 1) c * replicateRow (Fin 1) (g *ᵥ V) * replicateCol (Fin 1) b =
      ((g *ᵥ V) ⬝ᵥ b) • replicateCol (Fin 1) c by
      rw [Matrix.mul_assoc, row1_mul_col1, Matrix.mul_smul, Matrix.mul_one],
    show aᵀ * replicateCol (Fin 1) (g *ᵥ V) * (d • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      d • replicateCol (Fin 1) (aᵀ *ᵥ (g *ᵥ V)) by
      rw [Matrix.mul_smul, Matrix.mul_one, ← replicateCol_mulVec, ← replicateCol_smul],
    show replicateCol (Fin 1) c * ((Real.sqrt g.det * (1 + V ⬝ᵥ (g *ᵥ V))) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (d • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (Real.sqrt g.det * (1 + V ⬝ᵥ (g *ᵥ V)) * d) • replicateCol (Fin 1) c by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, smul_smul]; ring_nf,
    outer_mulVec, show (g *ᵥ V) ⬝ᵥ b = V ⬝ᵥ (g *ᵥ b) by rw [dotProduct_comm, dotProduct_mulVec,
      ← mulVec_transpose, (isSymm_of_posDef hg).eq, dotProduct_comm],
    dotProduct_add, dotProduct_smul, smul_eq_mul, mulVec_add, mulVec_smul]
  ext; simp only [Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
    replicateCol_apply, smul_eq_mul]
  rw [inv_sqrt_eq_div hg.det_pos]; field_simp [hg.det_pos.ne']
  have hs2 := Real.mul_self_sqrt hg.det_pos.le
  generalize Real.sqrt g.det = s at hs2 ⊢; rw [← hs2]; ring

/-- Factored anchor form of the upper-right `4 × 1` block when `IsUnit γ.det`. -/
theorem sl5Transform_geom_toBlocks₁₂_factored {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.PosDef)
    (V : Fin 4 → ℝ) (phi : ℝ) (a : Matrix (Fin 4) (Fin 4) ℝ) (b c : Fin 4 → ℝ) (d : ℝ)
    (hγ : IsUnit (sl5Anchor g V a c).det) :
    ((sl5TransformMatrix a b c d)ᵀ * sl5GeomLittleMetric g V phi *
      sl5TransformMatrix a b c d).toBlocks₁₂ =
      Real.exp (-phi / 2) • (Real.sqrt g.det)⁻¹ •
        replicateCol (Fin 1) ((sl5Anchor g V a c)ᵀ *ᵥ sl5TransformedSigma g V a b c d) := by
  have hγt : IsUnit (sl5Anchor g V a c)ᵀ.det := by rwa [det_transpose]
  rw [sl5Transform_geom_toBlocks₁₂ hg]
  simp only [sl5TransformedSigma, mulVec_add, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hγt,
    one_mulVec]

/-- **Unique Non-Geometric U-Dual Frame Reconstruction**: every positive-definite `5 × 5` matrix
`P` on `Fin 4 ⊕ Fin 1` admits a unique `(g̃, W̃, φ̃)` with `g̃.PosDef` and
`P = sl5NonGeomLittleMetric g̃ W̃ φ̃`. -/
theorem existsUnique_sl5NonGeomLittleMetric {P : Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ}
    (hP : P.PosDef) :
    ∃! q : Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → ℝ) × ℝ,
      q.1.PosDef ∧ P = sl5NonGeomLittleMetric q.1 q.2.1 q.2.2 := by
  obtain ⟨hP12, hP21, hP22, _⟩ := symm_block_decomp (isSymm_of_posDef hP)
  obtain ⟨hα_pos, _, hS_pos, _⟩ := posDef_schur_quad_aux hP
  set A := P.toBlocks₁₁; set b : Fin 4 → ℝ := fun i ↦ P.toBlocks₁₂ i 0; set α := P.toBlocks₂₂ 0 0
  let S := A - α⁻¹ • (replicateCol (Fin 1) b * replicateRow (Fin 1) b)
  let r : ℝ := (α ^ 4 * S.det⁻¹) ^ (6⁻¹ : ℝ)
  obtain ⟨hr_pos, hexp_phi, hr6⟩ := scale_data hα_pos hS_pos.det_pos
  have hr_ne : r ≠ 0 := hr_pos.ne'
  let g_tilde := (r ^ 2 / α) • S; let W_tilde := (r / α) • b
  have hsqrt_g : Real.sqrt g_tilde.det = r := scale_sqrt_det hα_pos hS_pos.det_pos hr_pos hr6
  refine ⟨(g_tilde, W_tilde, 2 * Real.log (r / α)),
    ⟨posDef_smul_fin4 hS_pos (div_pos (sq_pos_of_pos hr_pos) hα_pos), ?_⟩, ?_⟩
  · conv_lhs => rw [← fromBlocks_toBlocks P]
    rw [sl5NonGeomLittleMetric]; dsimp only
    rw [hexp_phi, hsqrt_g, fromBlocks_smul, hP12, hP21, hP22]; congr 1
    · rw [show g_tilde + replicateCol (Fin 1) W_tilde * replicateRow (Fin 1) W_tilde =
          (r ^ 2 / α) • A by dsimp [g_tilde, W_tilde, S]; rw [replicateCol_smul, replicateRow_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, smul_smul,
          show r ^ 2 / α * α⁻¹ = r / α * (r / α) by field_simp [hα_pos.ne'], sub_add_cancel],
        smul_smul, smul_smul, show α / r * r⁻¹ * (r ^ 2 / α) = 1 by field_simp [hr_ne, hα_pos.ne'],
        one_smul]
    · dsimp [W_tilde]; rw [replicateCol_smul, smul_smul,
        show α / r * (r / α) = 1 by field_simp [hr_ne, hα_pos.ne'], one_smul]
    · dsimp [W_tilde]; rw [replicateRow_smul, smul_smul,
        show α / r * (r / α) = 1 by field_simp [hr_ne, hα_pos.ne'], one_smul]
    · rw [smul_smul, show α / r * r = α by field_simp [hr_ne]]
  · rintro ⟨g', W', phi'⟩ ⟨hg', hP'⟩
    have hP11' : A = Real.exp (-phi' / 2) • (Real.sqrt g'.det)⁻¹ •
        (g' + replicateCol (Fin 1) W' * replicateRow (Fin 1) W') := by
      have h := congrArg toBlocks₁₁ hP'
      rwa [sl5NonGeomLittleMetric, fromBlocks_smul, toBlocks_fromBlocks₁₁] at h
    have hP12' : P.toBlocks₁₂ = Real.exp (-phi' / 2) • replicateCol (Fin 1) W' := by
      have h := congrArg toBlocks₁₂ hP'; rwa [sl5NonGeomLittleMetric, fromBlocks_smul,
        toBlocks_fromBlocks₁₂] at h
    have hP22' : P.toBlocks₂₂ = (Real.exp (-phi' / 2) * Real.sqrt g'.det) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      have h := congrArg toBlocks₂₂ hP'
      rwa [sl5NonGeomLittleMetric, fromBlocks_smul, toBlocks_fromBlocks₂₂, smul_smul] at h
    have hs' : Real.sqrt g'.det ≠ 0 := (Real.sqrt_pos.mpr hg'.det_pos).ne'
    have hexp' : Real.exp (-phi' / 2) = α / Real.sqrt g'.det := by
      rw [eq_div_iff hs']; simpa [α] using (congrFun (congrFun hP22' 0) 0).symm
    have hW_eq : W' = (Real.sqrt g'.det / α) • b := by
      ext i; have hb' : b i = Real.exp (-phi' / 2) * W' i := by
        simpa [b] using congrFun (congrFun hP12' i) 0
      rw [Pi.smul_apply, smul_eq_mul, hb', hexp']; field_simp [hα_pos.ne', hs']
    have hg_eq : g' = (Real.sqrt g'.det ^ 2 / α) • S := by
      dsimp [S]; rw [hP11', hexp', hW_eq, replicateCol_smul, replicateRow_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]; ext; simp only [Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]; field_simp [hα_pos.ne', hs']; ring
    obtain ⟨hr_eq, hg_res, hphi_res⟩ := scale_unique hα_pos hS_pos.det_pos hg' rfl hexp_phi
      hg_eq hexp'
    exact Prod.ext hg_res (Prod.ext (by rw [hW_eq, hr_eq]) hphi_res)

/-- Footnote 2 determinant/density invariance under `SL(5)` field redefinitions with `U.det = 1`. -/
theorem sl5NonGeom_density_invariant {g g_tilde : Matrix (Fin 4) (Fin 4) ℝ}
    (hg : g.PosDef) (hg_tilde : g_tilde.PosDef) (V W_tilde : Fin 4 → ℝ) (phi phi_tilde : ℝ)
    {U : Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ} (hU : U.det = 1)
    (hmatch : sl5NonGeomLittleMetric g_tilde W_tilde phi_tilde =
      Uᵀ * sl5GeomLittleMetric g V phi * U) :
    Real.exp (-5 * phi_tilde / 2) * (Real.sqrt g_tilde.det)⁻¹ =
      Real.exp (-5 * phi / 2) * (Real.sqrt g.det)⁻¹ := by
  have h1 := det_sl5LittleMetric hg_tilde 0 W_tilde phi_tilde
  have h2 := det_sl5LittleMetric hg V 0 phi
  rw [sl5LittleMetric_zero_left] at h1; rw [sl5LittleMetric_zero_right] at h2
  rw [← h1, ← h2, hmatch, det_mul, det_mul, det_transpose, hU, one_mul, mul_one]

/-- **Unique Geometric Frame Reconstruction**: every positive-definite `5 × 5` matrix `P` on
`Fin 4 ⊕ Fin 1` admits a unique `(ĝ, V̂, φ̂)` with `ĝ.PosDef` and
`P = sl5GeomLittleMetric ĝ V̂ φ̂`. -/
theorem existsUnique_sl5GeomLittleMetric {P : Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ}
    (hP : P.PosDef) :
    ∃! q : Matrix (Fin 4) (Fin 4) ℝ × (Fin 4 → ℝ) × ℝ,
      q.1.PosDef ∧ P = sl5GeomLittleMetric q.1 q.2.1 q.2.2 := by
  obtain ⟨hP12, hP21, hP22, _⟩ := symm_block_decomp (isSymm_of_posDef hP)
  obtain ⟨_, hA_pos, _, hS₂_pos⟩ := posDef_schur_quad_aux hP
  set A := P.toBlocks₁₁; set b : Fin 4 → ℝ := fun i ↦ P.toBlocks₁₂ i 0; set α := P.toBlocks₂₂ 0 0
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA_pos.det_pos.ne'
  let S₂ : ℝ := α - b ⬝ᵥ (A⁻¹ *ᵥ b); have hS₂_ne : S₂ ≠ 0 := hS₂_pos.ne'
  let r : ℝ := (S₂ ^ 4 * A.det⁻¹) ^ (6⁻¹ : ℝ)
  obtain ⟨hr_pos, hexp_phi, hr6⟩ := scale_data hS₂_pos hA_pos.det_pos
  have hr_ne : r ≠ 0 := hr_pos.ne'
  let g_hat := (r ^ 2 / S₂) • A; let V_hat := r⁻¹ • (A⁻¹ *ᵥ b)
  have hsqrt_g : Real.sqrt g_hat.det = r := scale_sqrt_det hS₂_pos hA_pos.det_pos hr_pos hr6
  have hgV : g_hat *ᵥ V_hat = (r / S₂) • b := by
    dsimp [g_hat, V_hat]; rw [smul_mulVec, mulVec_smul, mulVec_mulVec, mul_nonsing_inv A hAu,
      one_mulVec, smul_smul]; congr 1; field_simp [hr_ne, hS₂_ne]
  have hVsq : V_hat ⬝ᵥ (g_hat *ᵥ V_hat) = S₂⁻¹ * (b ⬝ᵥ (A⁻¹ *ᵥ b)) := by
    rw [hgV]; dsimp [V_hat]; rw [dotProduct_smul, smul_dotProduct, dotProduct_comm (A⁻¹ *ᵥ b) b,
      smul_eq_mul, smul_eq_mul, ← mul_assoc]; congr 1; field_simp [hr_ne, hS₂_ne]
  refine ⟨(g_hat, V_hat, 2 * Real.log (r / S₂)),
    ⟨posDef_smul_fin4 hA_pos (div_pos (sq_pos_of_pos hr_pos) hS₂_pos), ?_⟩, ?_⟩
  · conv_lhs => rw [← fromBlocks_toBlocks P]
    rw [sl5GeomLittleMetric]; dsimp only
    rw [hVsq, hgV, hexp_phi, hsqrt_g, fromBlocks_smul, hP12, hP21, hP22]; congr 1
    · dsimp [g_hat]; rw [smul_smul, smul_smul,
        show S₂ / r * r⁻¹ * (r ^ 2 / S₂) = 1 by field_simp [hr_ne, hS₂_ne], one_smul]
    · rw [replicateCol_smul, smul_smul,
        show S₂ / r * (r / S₂) = 1 by field_simp [hr_ne, hS₂_ne], one_smul]
    · rw [replicateRow_smul, smul_smul,
        show S₂ / r * (r / S₂) = 1 by field_simp [hr_ne, hS₂_ne], one_smul]
    · have hS2_eq : S₂ = α - b ⬝ᵥ (A⁻¹ *ᵥ b) := rfl
      rw [smul_smul]; congr 1
      rw [show (α - b ⬝ᵥ (A⁻¹ *ᵥ b)) / ((α - b ⬝ᵥ (A⁻¹ *ᵥ b)) ^ 4 * A.det⁻¹) ^ (6⁻¹ : ℝ) *
          (r * (1 + S₂⁻¹ * (b ⬝ᵥ (A⁻¹ *ᵥ b)))) = α by
        rw [← hS2_eq]; calc S₂ / r * (r * (1 + S₂⁻¹ * (b ⬝ᵥ (A⁻¹ *ᵥ b))))
            = (r / r) * (S₂ + S₂ * S₂⁻¹ * (b ⬝ᵥ (A⁻¹ *ᵥ b))) := by ring
          _ = α := by rw [div_self hr_ne, mul_inv_cancel₀ hS₂_ne, one_mul, one_mul, hS2_eq]; ring]
  · rintro ⟨g', V', phi'⟩ ⟨hg', hP'⟩
    have hP11' : A = (Real.exp (-phi' / 2) * (Real.sqrt g'.det)⁻¹) • g' := by
      have h := congrArg toBlocks₁₁ hP'
      rwa [sl5GeomLittleMetric, fromBlocks_smul, toBlocks_fromBlocks₁₁, smul_smul] at h
    have hP12' : P.toBlocks₁₂ = Real.exp (-phi' / 2) • replicateCol (Fin 1) (g' *ᵥ V') := by
      have h := congrArg toBlocks₁₂ hP'; rwa [sl5GeomLittleMetric, fromBlocks_smul,
        toBlocks_fromBlocks₁₂] at h
    have hP22' : P.toBlocks₂₂ = (Real.exp (-phi' / 2) * (Real.sqrt g'.det *
        (1 + V' ⬝ᵥ (g' *ᵥ V')))) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      have h := congrArg toBlocks₂₂ hP'
      rwa [sl5GeomLittleMetric, fromBlocks_smul, toBlocks_fromBlocks₂₂, smul_smul] at h
    have hs_pos : 0 < Real.sqrt g'.det := Real.sqrt_pos.mpr hg'.det_pos
    have hs' : Real.sqrt g'.det ≠ 0 := hs_pos.ne'
    have hexp' : 0 < Real.exp (-phi' / 2) := Real.exp_pos _
    let k : ℝ := Real.exp (-phi' / 2) * (Real.sqrt g'.det)⁻¹
    have hgu' : IsUnit g'.det := isUnit_iff_ne_zero.mpr hg'.det_pos.ne'
    have hAinv : A⁻¹ = k⁻¹ • g'⁻¹ := Matrix.inv_eq_right_inv (by rw [hP11', Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (mul_pos hexp' (inv_pos.mpr hs_pos)).ne',
      one_smul, mul_nonsing_inv g' hgu'])
    have hb_eq : b = Real.exp (-phi' / 2) • (g' *ᵥ V') := by
      ext i; simpa [b] using congrFun (congrFun hP12' i) 0
    have hV_eq : V' = (Real.sqrt g'.det)⁻¹ • (A⁻¹ *ᵥ b) := by
      rw [hAinv, hb_eq, smul_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul g' hgu',
        one_mulVec, smul_smul, smul_smul, show (Real.sqrt g'.det)⁻¹ * k⁻¹ *
          Real.exp (-phi' / 2) = 1 by dsimp [k]; field_simp [hs', hexp'.ne'], one_smul]
    have hS2_eq : S₂ = Real.exp (-phi' / 2) * Real.sqrt g'.det := by
      have hα_eq : α = Real.exp (-phi' / 2) * (Real.sqrt g'.det * (1 + V' ⬝ᵥ (g' *ᵥ V'))) := by
        simpa [α] using congrFun (congrFun hP22' 0) 0
      have hquad : b ⬝ᵥ (A⁻¹ *ᵥ b) = Real.exp (-phi' / 2) * Real.sqrt g'.det *
          (V' ⬝ᵥ (g' *ᵥ V')) := by
        rw [show A⁻¹ *ᵥ b = Real.sqrt g'.det • V' by rw [hV_eq, smul_smul, mul_inv_cancel₀ hs',
          one_smul], hb_eq, smul_dotProduct, dotProduct_smul, dotProduct_comm (g' *ᵥ V') V',
          smul_eq_mul, smul_eq_mul]; ring
      dsimp [S₂]; rw [hα_eq, hquad]; ring
    have hg_eq : g' = (Real.sqrt g'.det ^ 2 / S₂) • A := by
      rw [hP11', smul_smul, show (Real.sqrt g'.det ^ 2 / S₂) * k = 1 by
        rw [hS2_eq]; dsimp [k]; field_simp [hs', hexp'.ne'], one_smul]
    have hexp_eq' : Real.exp (-phi' / 2) = S₂ / Real.sqrt g'.det := by rw [hS2_eq]; field_simp [hs']
    obtain ⟨hr_eq, hg_res, hphi_res⟩ := scale_unique hS₂_pos hA_pos.det_pos hg' rfl hexp_phi
      hg_eq hexp_eq'
    exact Prod.ext hg_res (Prod.ext (by rw [hV_eq, hr_eq]) hphi_res)

/-! ### 4. Non-Geometric U-Dual Frames I, II, and III -/

/-- Frame I weak-constraint transformation `U = [[a, 0], [0, d]]` (`b = 0, c = 0`), with
determinant `a.det * d`. -/
@[simp] theorem det_sl5FrameI (a : Matrix (Fin 4) (Fin 4) ℝ) (d : ℝ) :
    (sl5TransformMatrix a 0 0 d).det = a.det * d := by
  rw [sl5TransformMatrix, replicateCol_zero, det_fromBlocks_zero₁₂]; simp

/-- In Frame I (`c = 0`), the Courant anchor collapses to `a`. -/
@[simp] theorem sl5Anchor_frameI (g : Matrix (Fin 4) (Fin 4) ℝ) (V : Fin 4 → ℝ)
    (a : Matrix (Fin 4) (Fin 4) ℝ) : sl5Anchor g V a 0 = a := by ext i j; simp

/-- Transformed upper-left and upper-right blocks in Frame I (`b = 0, c = 0`). -/
theorem sl5FrameI_blocks {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.PosDef) (V : Fin 4 → ℝ)
    (phi : ℝ) (a : Matrix (Fin 4) (Fin 4) ℝ) (d : ℝ) :
    ((sl5TransformMatrix a 0 0 d)ᵀ * sl5GeomLittleMetric g V phi *
        sl5TransformMatrix a 0 0 d).toBlocks₁₁ =
      Real.exp (-phi / 2) • (Real.sqrt g.det)⁻¹ • (aᵀ * g * a) ∧
    ((sl5TransformMatrix a 0 0 d)ᵀ * sl5GeomLittleMetric g V phi *
        sl5TransformMatrix a 0 0 d).toBlocks₁₂ =
      Real.exp (-phi / 2) • replicateCol (Fin 1) (aᵀ *ᵥ (d • (g *ᵥ V))) := by
  refine ⟨by rw [sl5Transform_geom_toBlocks₁₁ hg, sl5Anchor_frameI, replicateCol_zero,
      Matrix.zero_mul, smul_zero, add_zero], ?_⟩
  rw [sl5Transform_geom_toBlocks₁₂ hg, sl5Anchor_frameI]
  ext; simp only [zero_add, smul_zero, add_zero, mulVec_smul, Matrix.smul_apply,
    replicateCol_apply, Pi.smul_apply, smul_eq_mul]; field_simp [(Real.sqrt_pos.mpr hg.det_pos).ne']

/-- **Frame I Identity Specialization (`U = 1`)**: the exact repaired non-geometric U-dual fields
`g̃ = (1 + V^2)^(-1/3) • ((1 + V^2) • g - col (g *ᵥ V) * row (g *ᵥ V))`,
`W̃ = (1 + V^2)^(-1/6) • (g *ᵥ V)`, and `φ̃ = φ - (1 / 3) * log (1 + V^2)` satisfy `g̃.PosDef`
and `sl5NonGeomLittleMetric g̃ W̃ φ̃ = sl5GeomLittleMetric g V phi`. -/
theorem sl5FrameI_identity_nonGeom {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.PosDef) (V : Fin 4 → ℝ)
    (phi : ℝ) :
    let q := 1 + V ⬝ᵥ (g *ᵥ V)
    let g_tilde := q ^ (-(1 / 3 : ℝ)) •
      (q • g - replicateCol (Fin 1) (g *ᵥ V) * replicateRow (Fin 1) (g *ᵥ V))
    let W_tilde := q ^ (-(1 / 6 : ℝ)) • (g *ᵥ V)
    let phi_tilde := phi - (1 / 3 : ℝ) * Real.log q
    g_tilde.PosDef ∧
      sl5NonGeomLittleMetric g_tilde W_tilde phi_tilde = sl5GeomLittleMetric g V phi := by
  set q := 1 + V ⬝ᵥ (g *ᵥ V)
  have hq : 0 < q :=
    add_pos_of_pos_of_nonneg one_pos (by simpa using hg.posSemidef.dotProduct_mulVec_nonneg V)
  have hq_ne : q ≠ 0 := hq.ne'
  set g₀ := g - q⁻¹ • (replicateCol (Fin 1) (g *ᵥ V) * replicateRow (Fin 1) (g *ᵥ V))
  have hg₀_pos : g₀.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (by rw [Matrix.IsHermitian,
      conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, transpose_mul,
      transpose_replicateRow, transpose_replicateCol, (isSymm_of_posDef hg).eq]) fun x hx ↦ ?_
    have hgx : 0 < x ⬝ᵥ (g *ᵥ x) := by simpa using hg.dotProduct_mulVec_pos hx
    have hcs : (x ⬝ᵥ (g *ᵥ V)) * (x ⬝ᵥ (g *ᵥ V)) ≤ (x ⬝ᵥ (g *ᵥ x)) * (V ⬝ᵥ (g *ᵥ V)) := by
      simpa using hg.star_dotProduct_mulVec_mul_le x V
    simp only [g₀, star_trivial, sub_mulVec, smul_mulVec, outer_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dotProduct_comm (g *ᵥ V) x]
    rw [show x ⬝ᵥ (g *ᵥ x) - q⁻¹ * (x ⬝ᵥ (g *ᵥ V) * (x ⬝ᵥ (g *ᵥ V))) =
      q⁻¹ * (q * (x ⬝ᵥ (g *ᵥ x)) - (x ⬝ᵥ (g *ᵥ V)) * (x ⬝ᵥ (g *ᵥ V))) by field_simp [hq_ne]]
    refine mul_pos (inv_pos.mpr hq) ?_; dsimp [q]; nlinarith
  have hg₀_det : g₀.det = g.det * q⁻¹ := by
    have hgu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
    rw [show g₀ = g + replicateCol (Fin 1) ((-q⁻¹) • (g *ᵥ V)) * replicateRow (Fin 1) (g *ᵥ V) by
      dsimp [g₀]; rw [replicateCol_smul, Matrix.smul_mul, neg_smul, sub_eq_add_neg],
      Matrix.det_add_mul _ _ hgu, show (1 : Matrix (Fin 1) (Fin 1) ℝ) +
        replicateRow (Fin 1) (g *ᵥ V) * g⁻¹ * replicateCol (Fin 1) ((-q⁻¹) • (g *ᵥ V)) =
        q⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
      rw [Matrix.mul_assoc, ← replicateCol_mulVec, mulVec_smul, mulVec_mulVec,
        nonsing_inv_mul g hgu, one_mulVec, replicateCol_smul, Matrix.mul_smul, row1_mul_col1,
        smul_smul, dotProduct_comm (g *ᵥ V) V]
      ext i j; simp only [Subsingleton.elim i j, Matrix.add_apply, Matrix.smul_apply, one_apply_eq,
        smul_eq_mul, mul_one]; field_simp [hq_ne]; dsimp [q]; ring]; simp
  have hq23 : q ^ (2 / 3 : ℝ) • g₀ = q ^ (-(1 / 3 : ℝ)) •
      (q • g - replicateCol (Fin 1) (g *ᵥ V) * replicateRow (Fin 1) (g *ᵥ V)) := by
    dsimp [g₀]; rw [smul_sub, smul_sub, smul_smul, smul_smul, show q ^ (2 / 3 : ℝ) * q⁻¹ =
      q ^ (-(1 / 3 : ℝ)) by rw [← Real.rpow_neg_one q, ← Real.rpow_add hq]; norm_num,
      show q ^ (-(1 / 3 : ℝ)) * q = q ^ (2 / 3 : ℝ) by
        rw [← Real.rpow_add_one hq_ne (-(1 / 3 : ℝ))]; norm_num]
  set g_tilde := q ^ (-(1 / 3 : ℝ)) •
    (q • g - replicateCol (Fin 1) (g *ᵥ V) * replicateRow (Fin 1) (g *ᵥ V))
  set W_tilde := q ^ (-(1 / 6 : ℝ)) • (g *ᵥ V); set phi_tilde := phi - (1 / 3 : ℝ) * Real.log q
  have hsqrt_g : Real.sqrt g_tilde.det = Real.sqrt g.det * q ^ (5 / 6 : ℝ) := by
    rw [show g_tilde.det = g.det * q ^ (5 / 3 : ℝ) by
        rw [← hq23, det_smul, Fintype.card_fin, hg₀_det, ← Real.rpow_natCast (q ^ (2 / 3 : ℝ)),
          ← Real.rpow_mul hq.le, show ((q ^ ((2 / 3 : ℝ) * (4 : ℕ))) * (g.det * q⁻¹)) =
            g.det * (q ^ ((2 / 3 : ℝ) * 4) * q⁻¹) by norm_num; ring,
          show q ^ ((2 / 3 : ℝ) * 4) * q⁻¹ = q ^ (5 / 3 : ℝ) by
            rw [← Real.rpow_neg_one q, ← Real.rpow_add hq]; norm_num],
      Real.sqrt_mul hg.det_pos.le, show Real.sqrt (q ^ (5 / 3 : ℝ)) = q ^ (5 / 6 : ℝ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le]; norm_num]
  have hexp_phi : Real.exp (-phi_tilde / 2) = Real.exp (-phi / 2) * q ^ (1 / 6 : ℝ) := by
    rw [show -phi_tilde / 2 = -phi / 2 + (1 / 6 : ℝ) * Real.log q by dsimp [phi_tilde]; ring,
      Real.exp_add, mul_comm (1 / 6 : ℝ) (Real.log q), Real.rpow_def_of_pos hq]
  refine ⟨by change g_tilde.PosDef; rw [← hq23]
             exact posDef_smul_fin4 hg₀_pos (Real.rpow_pos_of_pos hq _), ?_⟩
  rw [sl5NonGeomLittleMetric, sl5GeomLittleMetric]
  change Real.exp (-phi_tilde / 2) • fromBlocks ((Real.sqrt g_tilde.det)⁻¹ •
      (g_tilde + replicateCol (Fin 1) W_tilde * replicateRow (Fin 1) W_tilde))
      (replicateCol (Fin 1) W_tilde) (replicateRow (Fin 1) W_tilde)
      (Real.sqrt g_tilde.det • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
    Real.exp (-phi / 2) • fromBlocks ((Real.sqrt g.det)⁻¹ • g)
      (replicateCol (Fin 1) (g *ᵥ V)) (replicateRow (Fin 1) (g *ᵥ V))
      ((Real.sqrt g.det * q) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  rw [hexp_phi, hsqrt_g, mul_smul]; congr 1; rw [fromBlocks_smul]; congr 1
  · rw [smul_smul, ← hq23, show q ^ (1 / 6 : ℝ) * (Real.sqrt g.det * q ^ (5 / 6 : ℝ))⁻¹ =
        (Real.sqrt g.det)⁻¹ * q ^ (-(2 / 3 : ℝ)) by rw [mul_inv, mul_comm (Real.sqrt g.det)⁻¹,
        ← mul_assoc, ← Real.rpow_neg hq.le (5 / 6 : ℝ), ← Real.rpow_add hq]; norm_num; ring,
      smul_add, smul_smul, show ((Real.sqrt g.det)⁻¹ * q ^ (-(2 / 3 : ℝ)) * q ^ (2 / 3 : ℝ)) • g₀
        = (Real.sqrt g.det)⁻¹ • g₀ by rw [mul_assoc, ← Real.rpow_add hq]; norm_num]
    dsimp [g₀, W_tilde]
    rw [replicateCol_smul, replicateRow_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub,
      smul_smul, smul_smul, show (Real.sqrt g.det)⁻¹ * q ^ (-(2 / 3 : ℝ)) * q ^ (-(1 / 6 : ℝ)) *
        q ^ (-(1 / 6 : ℝ)) = (Real.sqrt g.det)⁻¹ * q⁻¹ by
        rw [mul_assoc _ (q ^ (-(1 / 6 : ℝ))), ← Real.rpow_add hq, mul_assoc, ← Real.rpow_add hq,
          ← Real.rpow_neg_one q]; norm_num, sub_add_cancel]
  · dsimp [W_tilde]; rw [replicateCol_smul, smul_smul, ← Real.rpow_add hq]; norm_num
  · dsimp [W_tilde]; rw [replicateRow_smul, smul_smul, ← Real.rpow_add hq]; norm_num
  · rw [smul_smul, show q ^ (1 / 6 : ℝ) * (Real.sqrt g.det * q ^ (5 / 6 : ℝ)) = Real.sqrt g.det * q
      by rw [mul_comm (Real.sqrt g.det), ← mul_assoc, ← Real.rpow_add hq]; norm_num; ring]

/-- 4-form field strength `F_{ijkl} = 4 ∂_{[i} C_{jkl]}`. -/
def sl5FieldStrength (dC : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k l : Fin 4) : ℝ :=
  (6⁻¹ : ℝ) * ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
    dC (![i, j, k, l] (σ 0)) (![i, j, k, l] (σ 1)) (![i, j, k, l] (σ 2)) (![i, j, k, l] (σ 3))

/-- Non-geometric winding derivative `∂̃^{ij} = ∂^{ij} + Ω^{ijk} ∂_k`. -/
def sl5WindingDeriv (dExt : Fin 4 → Fin 4 → ℝ) (Ω : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (dInt : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  dExt i j + ∑ k : Fin 4, Ω i j k * dInt k

/-- `sl5WindingDeriv` is antisymmetric when `dExt` and `Ω` are antisymmetric. -/
theorem sl5WindingDeriv_antisymm {dExt : Fin 4 → Fin 4 → ℝ} {Ω : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hd : ∀ i j, dExt j i = -dExt i j) (hΩ : ∀ i j k, Ω j i k = -Ω i j k)
    (dInt : Fin 4 → ℝ) (i j : Fin 4) :
    sl5WindingDeriv dExt Ω dInt j i = -sl5WindingDeriv dExt Ω dInt i j := by
  rw [sl5WindingDeriv, sl5WindingDeriv, hd i j,
    show (∑ k : Fin 4, Ω j i k * dInt k) = -(∑ k : Fin 4, Ω i j k * dInt k) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hΩ i j k, neg_mul]]
  ring

/-- Non-geometric `R`-flux `R^{i, jklm} = 4 ∂̃^{i[j} Ω^{klm]}`. -/
def sl5RFlux (dExt : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Ω : Fin 4 → Fin 4 → Fin 4 → ℝ) (dΩ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i j k l m : Fin 4) : ℝ :=
  (6⁻¹ : ℝ) * ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
    sl5WindingDeriv
      (fun a b ↦ dExt a b (![j, k, l, m] (σ 1)) (![j, k, l, m] (σ 2)) (![j, k, l, m] (σ 3))) Ω
      (fun c ↦ dΩ c (![j, k, l, m] (σ 1)) (![j, k, l, m] (σ 2)) (![j, k, l, m] (σ 3)))
      i (![j, k, l, m] (σ 0))

/-- Swapping `j` and `k` negates `sl5RFlux`. -/
theorem sl5RFlux_swap_jk (dExt : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Ω : Fin 4 → Fin 4 → Fin 4 → ℝ) (dΩ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i j k l m : Fin 4) :
    sl5RFlux dExt Ω dΩ i k j l m = -sl5RFlux dExt Ω dΩ i j k l m := by
  rw [sl5RFlux, sl5RFlux, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
  rw [show ![k, j, l, m] = ![j, k, l, m] ∘ (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) by
      ext r; fin_cases r <;> rfl,
    ← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap 0 1 : Equiv.Perm (Fin 4)))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hs : (Equiv.Perm.sign ((Equiv.swap (0 : Fin 4) 1) * σ) : ℝ) = -(Equiv.Perm.sign σ : ℝ) := by
    rw [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]; simp
  simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_self, hs]
  ring

/-- Frame II `V`–`W` transformation matrix `U_{V-W} = [[1, V], [-Wᵀ, 0]]`. -/
def sl5VWMatrix (V W : Fin 4 → ℝ) : Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ :=
  sl5TransformMatrix 1 V (-W) 0

/-- Determinant law `(sl5VWMatrix V W).det = W ⬝ᵥ V`, so `U_{V-W} ∈ SL(5)` iff `W ⬝ᵥ V = 1`. -/
@[simp] theorem det_sl5VWMatrix (V W : Fin 4 → ℝ) : (sl5VWMatrix V W).det = W ⬝ᵥ V := by
  rw [sl5VWMatrix, det_sl5TransformMatrix (by rw [det_one]; exact isUnit_one), inv_one,
    one_mulVec, zero_sub, neg_dotProduct, neg_neg, det_one, one_mul]

/-- In Frame II, the Courant anchor is `γ = 1 - √(det g) V Wᵀ`. -/
theorem sl5Anchor_vw (g : Matrix (Fin 4) (Fin 4) ℝ) (V W : Fin 4 → ℝ) :
    sl5Anchor g V 1 (-W) =
      1 - Real.sqrt g.det • (replicateCol (Fin 1) V * replicateRow (Fin 1) W) := by
  rw [sl5Anchor_def]; ext i j
  simp [Matrix.mul_apply, replicateCol_apply, replicateRow_apply, sub_eq_add_neg]

/-- Exact repaired transformed blocks of `(sl5VWMatrix V W)ᵀ * sl5GeomLittleMetric g V phi *
sl5VWMatrix V W` in Frame II. -/
theorem sl5VW_transform_blocks {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.PosDef) (V W : Fin 4 → ℝ)
    (phi : ℝ) :
    let M := (sl5VWMatrix V W)ᵀ * sl5GeomLittleMetric g V phi * sl5VWMatrix V W
    M.toBlocks₁₁ = Real.exp (-phi / 2) • ((Real.sqrt g.det)⁻¹ • g -
          replicateCol (Fin 1) W * replicateRow (Fin 1) (g *ᵥ V) -
          replicateCol (Fin 1) (g *ᵥ V) * replicateRow (Fin 1) W +
          (Real.sqrt g.det * (1 + V ⬝ᵥ (g *ᵥ V))) •
            (replicateCol (Fin 1) W * replicateRow (Fin 1) W)) ∧
      M.toBlocks₁₂ = Real.exp (-phi / 2) •
        replicateCol (Fin 1) ((Real.sqrt g.det)⁻¹ • (g *ᵥ V) - (V ⬝ᵥ (g *ᵥ V)) • W) ∧
      M.toBlocks₂₂ = (Real.exp (-phi / 2) * ((Real.sqrt g.det)⁻¹ * (V ⬝ᵥ (g *ᵥ V)))) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hs : Real.sqrt g.det ≠ 0 := (Real.sqrt_pos.mpr hg.det_pos).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [sl5VWMatrix, sl5Transform_geom_toBlocks₁₁ hg, sl5Anchor_vw, smul_smul,
      transpose_sub, transpose_one, transpose_smul, transpose_mul, transpose_replicateRow,
      transpose_replicateCol]
    have h1 : (replicateCol (Fin 1) W * replicateRow (Fin 1) V) * g =
        replicateCol (Fin 1) W * replicateRow (Fin 1) (g *ᵥ V) := by
      rw [Matrix.mul_assoc, row_vec_mul_symm (isSymm_of_posDef hg) V]
    have hL : (1 - Real.sqrt g.det • (replicateCol (Fin 1) W * replicateRow (Fin 1) V)) * g *
          (1 - Real.sqrt g.det • (replicateCol (Fin 1) V * replicateRow (Fin 1) W)) =
        g - Real.sqrt g.det • (replicateCol (Fin 1) W * replicateRow (Fin 1) (g *ᵥ V)) -
          Real.sqrt g.det • (replicateCol (Fin 1) (g *ᵥ V) * replicateRow (Fin 1) W) +
          (g.det * (V ⬝ᵥ (g *ᵥ V))) • (replicateCol (Fin 1) W * replicateRow (Fin 1) W) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, h1, Matrix.mul_sub, Matrix.mul_one,
        Matrix.sub_mul, Matrix.mul_smul, show g * (replicateCol (Fin 1) V * replicateRow (Fin 1) W)
          = replicateCol (Fin 1) (g *ᵥ V) * replicateRow (Fin 1) W by
          rw [← Matrix.mul_assoc, ← replicateCol_mulVec], Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, Real.mul_self_sqrt hg.det_pos.le, show replicateCol (Fin 1) W *
            replicateRow (Fin 1) (g *ᵥ V) * (replicateCol (Fin 1) V * replicateRow (Fin 1) W) =
          (V ⬝ᵥ (g *ᵥ V)) • (replicateCol (Fin 1) W * replicateRow (Fin 1) W) by
          simpa only [Matrix.mul_assoc, h1] using outer_mul_mat_outer W V V W g, smul_smul]
      ext i j; simp [Matrix.add_apply, Matrix.sub_apply]; ring
    rw [hL, show replicateCol (Fin 1) (-W) * replicateRow (Fin 1) (-W) =
        replicateCol (Fin 1) W * replicateRow (Fin 1) W by
        ext i j; simp [Matrix.mul_apply, replicateCol_apply, replicateRow_apply],
      ← smul_smul (Real.exp (-phi / 2)) (Real.sqrt g.det)⁻¹]
    congr 1; ext; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [inv_sqrt_eq_div hg.det_pos]; field_simp [hg.det_pos.ne']
    have hs2 := Real.mul_self_sqrt hg.det_pos.le
    generalize Real.sqrt g.det = s at hs2 ⊢; rw [← hs2]; ring
  · rw [sl5VWMatrix, sl5Transform_geom_toBlocks₁₂ hg, sl5Anchor_vw, smul_smul, mul_zero,
      zero_smul, add_zero, mul_zero, zero_smul, add_zero, transpose_sub, transpose_one,
      transpose_smul, transpose_mul, transpose_replicateRow, transpose_replicateCol,
      sub_mulVec, one_mulVec, smul_mulVec, outer_mulVec]
    ext; simp only [Matrix.smul_apply, replicateCol_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]; field_simp [hs]
  · rw [sl5VWMatrix, sl5TransformMatrix, sl5GeomLittleMetric, Matrix.mul_smul, Matrix.smul_mul,
      fromBlocks_transpose, transpose_replicateCol, transpose_replicateRow, transpose_smul,
      transpose_one, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul,
      toBlocks_fromBlocks₂₂]
    simp only [zero_smul, Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_smul,
      ← replicateCol_mulVec]
    ext i j; simp only [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.smul_apply,
      replicateCol_apply, Matrix.mul_apply, replicateRow_apply, mulVec, dotProduct, one_apply_eq,
      smul_eq_mul, mul_one]; congr 1; simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_comm _ (V x), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [(isSymm_of_posDef hg).apply y x]; ring

/-- Frame III Buscher U-duality matrix `U = [[1 - n n̄ᵀ, n], [-n̄ᵀ, 0]]` on `Fin 4 ⊕ Fin 1`. -/
def sl5BuscherMatrix (n nbar : Fin 4 → ℝ) : Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ :=
  sl5TransformMatrix (1 - replicateCol (Fin 1) n * replicateRow (Fin 1) nbar) n (-nbar) 0

/-- Determinant of `sl5BuscherMatrix n nbar` equals `1` whenever `nbar ⬝ᵥ n = 1`. -/
theorem det_sl5BuscherMatrix {n nbar : Fin 4 → ℝ} (hn : nbar ⬝ᵥ n = 1) :
    (sl5BuscherMatrix n nbar).det = 1 := by
  obtain ⟨_, hcol1, _⟩ := outer_idem_of_dot hn
  let S : Matrix (Fin 4 ⊕ Fin 1) (Fin 4 ⊕ Fin 1) ℝ := fromBlocks 1 (replicateCol (Fin 1) n) 0 1
  have hS : S.det = 1 := by dsimp [S]; rw [det_fromBlocks_zero₂₁, det_one, det_one, mul_one]
  have hprod : (sl5BuscherMatrix n nbar * S).det = 1 := by
    rw [show sl5BuscherMatrix n nbar * S =
        fromBlocks (1 - replicateCol (Fin 1) n * replicateRow (Fin 1) nbar)
          (replicateCol (Fin 1) n) (-replicateRow (Fin 1) nbar) (-1) by
      dsimp [S]; rw [sl5BuscherMatrix, sl5TransformMatrix, fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, Matrix.one_mul, zero_smul,
        Matrix.sub_mul, hcol1, sub_self, show replicateRow (Fin 1) (-nbar) =
          -replicateRow (Fin 1) nbar by ext; simp, Matrix.neg_mul, row1_mul_col1, hn, one_smul,
        add_zero]]
    let iNeg : Invertible (-1 : Matrix (Fin 1) (Fin 1) ℝ) := ⟨-1, by simp, by simp⟩
    rw [det_fromBlocks₂₂ (1 - replicateCol (Fin 1) n * replicateRow (Fin 1) nbar)
      (replicateCol (Fin 1) n) (-replicateRow (Fin 1) nbar) (-1), show (⅟(-1 : Matrix (Fin 1)
      (Fin 1) ℝ)) = -1 from rfl, show (-1 : Matrix (Fin 1) (Fin 1) ℝ).det = -1 by simp]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, sub_neg_eq_add]
    rw [sub_eq_add_neg, add_assoc, show -(replicateCol (Fin 1) n * replicateRow (Fin 1) nbar) +
          -(replicateCol (Fin 1) n * replicateRow (Fin 1) nbar) =
        replicateCol (Fin 1) ((-2 : ℝ) • n) * replicateRow (Fin 1) nbar by
        rw [replicateCol_smul, Matrix.smul_mul]
        ext; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring,
      Matrix.det_add_mul _ _ (by rw [det_one]; exact isUnit_one), det_one, one_mul, inv_one,
      Matrix.mul_one, replicateCol_smul, Matrix.mul_smul, row1_mul_col1, hn, one_smul,
      ← one_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ), smul_smul, mul_one, ← add_smul]
    simp [show (1 : ℝ) + -2 = -1 by norm_num]
  rwa [det_mul, hS, mul_one] at hprod

/-- Exact inverse law: when `nbar ⬝ᵥ n = 1`, `sl5BuscherMatrix (-n) (-nbar)` is the inverse of
`sl5BuscherMatrix n nbar`. -/
theorem sl5BuscherMatrix_mul_neg {n nbar : Fin 4 → ℝ} (hn : nbar ⬝ᵥ n = 1) :
    sl5BuscherMatrix n nbar * sl5BuscherMatrix (-n) (-nbar) = 1 := by
  obtain ⟨hproj, hcol1, hrow1⟩ := outer_idem_of_dot hn
  rw [sl5BuscherMatrix, sl5BuscherMatrix, sl5TransformMatrix, sl5TransformMatrix,
    fromBlocks_multiply, ← fromBlocks_one, show replicateCol (Fin 1) (-n) =
      -replicateCol (Fin 1) n by ext; simp, show replicateRow (Fin 1) (-nbar) =
      -replicateRow (Fin 1) nbar by ext; simp, neg_neg]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, zero_smul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub, hproj, hcol1, hrow1,
    row1_mul_col1, hn, one_smul]
  congr 1; · (ext; simp only [Matrix.sub_apply, Matrix.add_apply]; ring)
  · rw [sub_self, neg_zero]
  · rw [sub_self]

/-- Order-4 periodicity `(sl5BuscherMatrix n nbar) ^ 4 = 1` whenever `nbar ⬝ᵥ n = 1`. -/
theorem sl5BuscherMatrix_pow_four {n nbar : Fin 4 → ℝ} (hn : nbar ⬝ᵥ n = 1) :
    (sl5BuscherMatrix n nbar) ^ 4 = 1 := by
  obtain ⟨hproj, hcol1, hrow1⟩ := outer_idem_of_dot hn
  have hsq : sl5BuscherMatrix n nbar * sl5BuscherMatrix n nbar =
      fromBlocks (1 - (2 : ℝ) • (replicateCol (Fin 1) n * replicateRow (Fin 1) nbar))
        0 0 (-1) := by
    rw [sl5BuscherMatrix, sl5TransformMatrix, fromBlocks_multiply,
      show replicateRow (Fin 1) (-nbar) = -replicateRow (Fin 1) nbar by ext; simp]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, zero_smul,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_neg, hproj, hcol1,
      hrow1, sub_self, row1_mul_col1, hn, one_smul]
    congr 1; · (ext; simp; ring)
    · rw [add_neg_cancel]
  rw [show (sl5BuscherMatrix n nbar) ^ 4 =
      (sl5BuscherMatrix n nbar * sl5BuscherMatrix n nbar) *
        (sl5BuscherMatrix n nbar * sl5BuscherMatrix n nbar) by
      rw [pow_succ, pow_succ, pow_succ, pow_one, Matrix.mul_assoc],
    hsq, fromBlocks_multiply, ← fromBlocks_one]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, hproj, Matrix.mul_zero, Matrix.zero_mul, add_zero, neg_mul_neg]
  congr 1 <;> [ (ext; simp; ring); simp; simp ]

/-- In Frame III, the Buscher Courant anchor is `γ = 1 - n n̄ᵀ - √(det g) V n̄ᵀ`. -/
theorem sl5Anchor_buscher (g : Matrix (Fin 4) (Fin 4) ℝ) (V n nbar : Fin 4 → ℝ) :
    sl5Anchor g V (1 - replicateCol (Fin 1) n * replicateRow (Fin 1) nbar) (-nbar) =
      1 - replicateCol (Fin 1) n * replicateRow (Fin 1) nbar -
        Real.sqrt g.det • (replicateCol (Fin 1) V * replicateRow (Fin 1) nbar) := by
  rw [sl5Anchor_def]; ext i j
  simp [Matrix.mul_apply, replicateCol_apply, replicateRow_apply, sub_eq_add_neg]

end Papers.arxiv_2211_08286

end
