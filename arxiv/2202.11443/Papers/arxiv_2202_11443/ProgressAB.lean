module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansis Rosmanis, "Hybrid Quantum-Classical
   Search Algorithms", arXiv:2202.11443, https://arxiv.org/abs/2202.11443. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_11443.ConstantSuccess
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous Progress Measures `A` and `B`, and Theorem 1 (Finding Search)

Formalizes Sections 6.1, 6.2, and 6.3 (`main.tex:496-741`) and **Theorem 1** (`thm:mainTechA`,
`main.tex:302-305`) of Ansis Rosmanis, "Hybrid Quantum-Classical Search Algorithms"
(`arXiv:2202.11443`):

* Angles `α_k = arccos(|⟨ψ_0, ψ_k⟩| / ‖ψ_k‖)` (`alphaAngle`) and `θ_k = arcsin ‖Π_k ψ_0‖`
  (`thetaAngle`), and simultaneous progress measures `A_k`, `B_k`, `A`, `B` (`main.tex:502-564`).
* **Claim 6** (`clm:kFailure`, `main.tex:515-545`): `‖Π_k^⊥ ψ_k‖ ≥ max(0, ‖ψ_k‖ cos(α_k + θ_k))`.
* **Lemma 7** (`lem:avgFail`, `main.tex:569-592`): the average-case failure probability for Finding
  is at least `A^{(τ)} - 1/n - 2 √B^{(τ)} / √n`.
* **Theorem 1** (`thm:mainTechA`, `main.tex:302-305, 602-629`): any hybrid algorithm (with
  pseudo-classical or classical queries) that finds the unique marked element with probability at
  least `1 - ε` satisfies `τ_c + 4 √n · τ_q ≥ n (1 - 2 √ε - 4 / n^{1/4})`.
* **Claim 8** (`clm:ABbound`, `main.tex:637-741`): single-query evolution bounds for `(A, B)` under
  pseudo-classical and quantum oracle calls.
-/

public section

namespace Papers.arxiv_2202_11443

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder

/-! ### Angles `α_k`, `θ_k` and Claim 6 (`clm:kFailure`, `main.tex:502-545`) -/

/-- Angle `α_k = arccos(|⟨ψ_0, ψ_k⟩| / ‖ψ_k‖) ∈ [0, π/2]` between `ψ_k` and `ψ_0`
(`main.tex:502`). -/
noncomputable def alphaAngle {ι : Type*} [Fintype ι] (ψ₀ ψk : EuclideanSpace ℂ ι) : ℝ :=
  Real.arccos (‖inner ℂ ψ₀ ψk‖ / ‖ψk‖)

/-- Angle `θ_k = arcsin ‖P ψ_0‖ ∈ [0, π/2]` for a projector `P` and unit state `ψ_0`
(`main.tex:513`). -/
noncomputable def thetaAngle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) : ℝ :=
  Real.arcsin ‖P.toEuclideanLin ψ₀‖

/-- `‖ψ_k‖ cos α_k = |⟨ψ_0, ψ_k⟩|` for any unit vector `ψ_0` (including `ψ_k = 0`). -/
theorem norm_mul_cos_alphaAngle {ι : Type*} [Fintype ι]
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) (ψk : EuclideanSpace ℂ ι) :
    ‖ψk‖ * Real.cos (alphaAngle ψ₀ ψk) = ‖inner ℂ ψ₀ ψk‖ := by
  by_cases h0 : ‖ψk‖ = 0
  · have hψk : ψk = 0 := norm_eq_zero.mp h0
    subst hψk
    simp
  · have hpos : 0 < ‖ψk‖ := lt_of_le_of_ne (norm_nonneg ψk) (Ne.symm h0)
    have hcs : ‖inner ℂ ψ₀ ψk‖ ≤ ‖ψk‖ := by
      have h := norm_inner_le_norm (𝕜 := ℂ) ψ₀ ψk
      rwa [hψ₀, one_mul] at h
    have hle1 : ‖inner ℂ ψ₀ ψk‖ / ‖ψk‖ ≤ 1 := (div_le_one hpos).mpr hcs
    have hge_neg1 : -1 ≤ ‖inner ℂ ψ₀ ψk‖ / ‖ψk‖ := by
      have hnn : 0 ≤ ‖inner ℂ ψ₀ ψk‖ / ‖ψk‖ := div_nonneg (norm_nonneg _) hpos.le
      linarith
    rw [alphaAngle, Real.cos_arccos hge_neg1 hle1, mul_div_cancel₀ _ h0]

/-- `‖ψ_k‖ sin α_k = ‖ψ_k - ⟨ψ_0, ψ_k⟩ ψ_0‖` for any unit vector `ψ_0`. -/
theorem norm_mul_sin_alphaAngle {ι : Type*} [Fintype ι]
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) (ψk : EuclideanSpace ℂ ι) :
    ‖ψk‖ * Real.sin (alphaAngle ψ₀ ψk) = ‖ψk - (inner ℂ ψ₀ ψk) • ψ₀‖ := by
  have hcos := norm_mul_cos_alphaAngle hψ₀ ψk
  have horth : inner ℂ ((inner ℂ ψ₀ ψk) • ψ₀) (ψk - (inner ℂ ψ₀ ψk) • ψ₀) = 0 := by
    rw [inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right]
    have hinner0 : inner ℂ ψ₀ ψ₀ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hψ₀]; simp
    rw [hinner0, mul_one, sub_self]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    ((inner ℂ ψ₀ ψk) • ψ₀) (ψk - (inner ℂ ψ₀ ψk) • ψ₀) horth
  have hadd : (inner ℂ ψ₀ ψk) • ψ₀ + (ψk - (inner ℂ ψ₀ ψk) • ψ₀) = ψk := by abel
  rw [hadd, norm_smul, hψ₀, mul_one] at hpyth
  have hsin_nonneg : 0 ≤ Real.sin (alphaAngle ψ₀ ψk) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hsq : (‖ψk‖ * Real.sin (alphaAngle ψ₀ ψk)) ^ 2 = ‖ψk - (inner ℂ ψ₀ ψk) • ψ₀‖ ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (alphaAngle ψ₀ ψk)
    have hcos_sq : (‖ψk‖ * Real.cos (alphaAngle ψ₀ ψk)) ^ 2 = ‖inner ℂ ψ₀ ψk‖ ^ 2 := by
      rw [hcos]
    nlinarith [hcos_sq, hpyth, hsc]
  nlinarith [mul_nonneg (norm_nonneg ψk) hsin_nonneg,
    norm_nonneg (ψk - (inner ℂ ψ₀ ψk) • ψ₀)]

/-- `sin θ_k = ‖P ψ_0‖` for an orthogonal projector `P` and unit vector `ψ_0`. -/
theorem sin_thetaAngle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P)
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) :
    Real.sin (thetaAngle P ψ₀) = ‖P.toEuclideanLin ψ₀‖ := by
  have hle1 : ‖P.toEuclideanLin ψ₀‖ ≤ 1 := by
    simpa only [hψ₀] using norm_proj_le hH hP ψ₀
  have hge : -1 ≤ ‖P.toEuclideanLin ψ₀‖ := by linarith [norm_nonneg (P.toEuclideanLin ψ₀)]
  rw [thetaAngle, Real.sin_arcsin hge hle1]

/-- `cos θ_k = ‖(1 - P) ψ_0‖` for an orthogonal projector `P` and unit vector `ψ_0`. -/
theorem cos_thetaAngle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P)
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) :
    Real.cos (thetaAngle P ψ₀) = ‖((1 - P) : Matrix ι ι ℂ).toEuclideanLin ψ₀‖ := by
  have hcos_nonneg : 0 ≤ Real.cos (thetaAngle P ψ₀) := Real.cos_arcsin_nonneg _
  have hsin := sin_thetaAngle hH hP hψ₀
  have hpyth := norm_sq_proj_add_compl hH hP ψ₀
  rw [hψ₀, one_pow] at hpyth
  have hsc := Real.sin_sq_add_cos_sq (thetaAngle P ψ₀)
  rw [hsin] at hsc
  have hsq : Real.cos (thetaAngle P ψ₀) ^ 2 =
      ‖((1 - P) : Matrix ι ι ℂ).toEuclideanLin ψ₀‖ ^ 2 := by linarith
  nlinarith [hcos_nonneg, norm_nonneg (((1 - P) : Matrix ι ι ℂ).toEuclideanLin ψ₀)]

private theorem compl_proj_isHermitian {ι : Type*} [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) : ((1 - P) : Matrix ι ι ℂ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq]

private theorem compl_proj_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) :
    ((1 - P) : Matrix ι ι ℂ) * (1 - P) = 1 - P := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP]
  abel

private theorem inner_complProj_eq_neg_inner_proj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P)
    {ψ₀ w : EuclideanSpace ℂ ι} (horth : inner ℂ ψ₀ w = 0) :
    inner ℂ (((1 - P) : Matrix ι ι ℂ).toEuclideanLin ψ₀)
        (((1 - P) : Matrix ι ι ℂ).toEuclideanLin w) =
      -inner ℂ (P.toEuclideanLin ψ₀) (P.toEuclideanLin w) := by
  have hQ_inner :
      inner ℂ (((1 - P) : Matrix ι ι ℂ).toEuclideanLin ψ₀)
          (((1 - P) : Matrix ι ι ℂ).toEuclideanLin w) =
        inner ℂ ψ₀ (((1 - P) : Matrix ι ι ℂ).toEuclideanLin w) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    rw [dotProduct_comm, dotProduct_comm (((1 - P) : Matrix ι ι ℂ).toEuclideanLin w).ofLp]
    change star ((1 - P) *ᵥ ψ₀.ofLp) ⬝ᵥ ((1 - P) *ᵥ w.ofLp) =
      star ψ₀.ofLp ⬝ᵥ ((1 - P) *ᵥ w.ofLp)
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      (compl_proj_isHermitian hH).eq, compl_proj_mul_self hP, Matrix.dotProduct_mulVec]
  have hP_inner :
      inner ℂ (P.toEuclideanLin ψ₀) (P.toEuclideanLin w) =
        inner ℂ ψ₀ (P.toEuclideanLin w) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    rw [dotProduct_comm, dotProduct_comm (P.toEuclideanLin w).ofLp]
    change star (P *ᵥ ψ₀.ofLp) ⬝ᵥ (P *ᵥ w.ofLp) = star ψ₀.ofLp ⬝ᵥ (P *ᵥ w.ofLp)
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hH.eq, hP,
      Matrix.dotProduct_mulVec]
  have hadd : ((1 - P) : Matrix ι ι ℂ).toEuclideanLin w + P.toEuclideanLin w = w := by
    ext i
    change ((1 - P) *ᵥ w.ofLp) i + (P *ᵥ w.ofLp) i = w.ofLp i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp
  rw [hQ_inner, hP_inner]
  have hsum :
      inner ℂ ψ₀ (((1 - P) : Matrix ι ι ℂ).toEuclideanLin w) +
        inner ℂ ψ₀ (P.toEuclideanLin w) = 0 := by
    rw [← inner_add_right, hadd, horth]
  exact eq_neg_of_add_eq_zero_left hsum

private theorem inner_sub_inner_smul_eq_zero {ι : Type*} [Fintype ι]
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) (ψk : EuclideanSpace ℂ ι) :
    inner ℂ ψ₀ (ψk - (inner ℂ ψ₀ ψk) • ψ₀) = 0 := by
  rw [inner_sub_right, inner_smul_right]
  have hinner0 : inner ℂ ψ₀ ψ₀ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ₀]; simp
  rw [hinner0, mul_one, sub_self]

/-- **Claim 6 (`clm:kFailure`, `main.tex:515-545`)**: For any orthogonal projector `P`, unit state
`ψ_0`, and vector `ψ_k`, `‖P^⊥ ψ_k‖ ≥ max(0, ‖ψ_k‖ cos(α_k + θ_k))`. -/
theorem norm_complProj_ge_cos_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P)
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) (ψk : EuclideanSpace ℂ ι) :
    max 0 (‖ψk‖ * Real.cos (alphaAngle ψ₀ ψk + thetaAngle P ψ₀)) ≤
      ‖((1 - P) : Matrix ι ι ℂ).toEuclideanLin ψk‖ := by
  apply max_le (norm_nonneg _)
  set Q : Matrix ι ι ℂ := 1 - P
  set c : ℂ := inner ℂ ψ₀ ψk
  set w : EuclideanSpace ℂ ι := ψk - c • ψ₀
  have hψk_decomp : ψk = c • ψ₀ + w := by simp [w]
  have horth : inner ℂ ψ₀ w = 0 := inner_sub_inner_smul_eq_zero hψ₀ ψk
  have hcos_a := norm_mul_cos_alphaAngle hψ₀ ψk
  have hsin_a := norm_mul_sin_alphaAngle hψ₀ ψk
  have hsin_t := sin_thetaAngle hH hP hψ₀
  have hcos_t := cos_thetaAngle hH hP hψ₀
  rw [Real.cos_add]
  have hrhs :
      ‖ψk‖ * (Real.cos (alphaAngle ψ₀ ψk) * Real.cos (thetaAngle P ψ₀) -
          Real.sin (alphaAngle ψ₀ ψk) * Real.sin (thetaAngle P ψ₀)) =
        ‖c‖ * ‖Q.toEuclideanLin ψ₀‖ - ‖w‖ * ‖P.toEuclideanLin ψ₀‖ := by
    rw [hsin_t, hcos_t]
    linear_combination ‖Q.toEuclideanLin ψ₀‖ * hcos_a - ‖P.toEuclideanLin ψ₀‖ * hsin_a
  rw [hrhs]
  by_cases hQ0 : ‖Q.toEuclideanLin ψ₀‖ = 0
  · rw [hQ0, mul_zero, zero_sub]
    have hnn : 0 ≤ ‖w‖ * ‖P.toEuclideanLin ψ₀‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith [norm_nonneg (Q.toEuclideanLin ψk)]
  · have hQpos : 0 < ‖Q.toEuclideanLin ψ₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hQ0)
    -- Division-free cross bound: `|⟨Q ψ₀, Q w⟩| ≤ ‖P ψ₀‖ · ‖Q ψ₀‖ · ‖w‖`.
    have hcross : ‖inner ℂ (Q.toEuclideanLin ψ₀) (Q.toEuclideanLin w)‖ ≤
        ‖P.toEuclideanLin ψ₀‖ * ‖Q.toEuclideanLin ψ₀‖ * ‖w‖ := by
      set s := ‖inner ℂ (Q.toEuclideanLin ψ₀) (Q.toEuclideanLin w)‖
      have hs1 : s ^ 2 ≤ ‖Q.toEuclideanLin ψ₀‖ ^ 2 * ‖Q.toEuclideanLin w‖ ^ 2 := by
        have h := norm_inner_le_norm (𝕜 := ℂ) (Q.toEuclideanLin ψ₀) (Q.toEuclideanLin w)
        have h2 : s ^ 2 ≤ (‖Q.toEuclideanLin ψ₀‖ * ‖Q.toEuclideanLin w‖) ^ 2 := by
          simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) h
        rwa [mul_pow] at h2
      have hs2 : s ^ 2 ≤ ‖P.toEuclideanLin ψ₀‖ ^ 2 * ‖P.toEuclideanLin w‖ ^ 2 := by
        have hneg := inner_complProj_eq_neg_inner_proj hH hP horth
        have hs_eq : s = ‖inner ℂ (P.toEuclideanLin ψ₀) (P.toEuclideanLin w)‖ := by
          dsimp only [s]; rw [hneg, norm_neg]
        have h := norm_inner_le_norm (𝕜 := ℂ) (P.toEuclideanLin ψ₀) (P.toEuclideanLin w)
        rw [← hs_eq] at h
        have h2 : s ^ 2 ≤ (‖P.toEuclideanLin ψ₀‖ * ‖P.toEuclideanLin w‖) ^ 2 := by
          simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) h
        rwa [mul_pow] at h2
      have hpyth0 := norm_sq_proj_add_compl hH hP ψ₀
      rw [hψ₀, one_pow] at hpyth0
      have hpythw := norm_sq_proj_add_compl hH hP w
      have hsq : s ^ 2 ≤ (‖P.toEuclideanLin ψ₀‖ * ‖Q.toEuclideanLin ψ₀‖ * ‖w‖) ^ 2 := by
        have hcomb :
            s ^ 2 * (‖P.toEuclideanLin ψ₀‖ ^ 2 + ‖Q.toEuclideanLin ψ₀‖ ^ 2) ≤
            ‖P.toEuclideanLin ψ₀‖ ^ 2 * ‖Q.toEuclideanLin ψ₀‖ ^ 2 *
              (‖Q.toEuclideanLin w‖ ^ 2 + ‖P.toEuclideanLin w‖ ^ 2) := by
          nlinarith [sq_nonneg ‖P.toEuclideanLin ψ₀‖, sq_nonneg ‖Q.toEuclideanLin ψ₀‖]
        rw [hpyth0, mul_one] at hcomb
        have hpythw' : ‖Q.toEuclideanLin w‖ ^ 2 + ‖P.toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 := by
          linarith
        rw [hpythw'] at hcomb
        nlinarith
      nlinarith [norm_nonneg (inner ℂ (Q.toEuclideanLin ψ₀) (Q.toEuclideanLin w)),
        mul_nonneg (mul_nonneg (norm_nonneg (P.toEuclideanLin ψ₀))
          (norm_nonneg (Q.toEuclideanLin ψ₀))) (norm_nonneg w)]
    have hinner_val :
        inner ℂ (Q.toEuclideanLin ψ₀) (Q.toEuclideanLin ψk) =
          c * ((‖Q.toEuclideanLin ψ₀‖ ^ 2 : ℝ) : ℂ) +
            inner ℂ (Q.toEuclideanLin ψ₀) (Q.toEuclideanLin w) := by
      conv_lhs => rw [hψk_decomp]
      rw [map_add, map_smul, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp
    have hnorm_inner :
        ‖c‖ * ‖Q.toEuclideanLin ψ₀‖ ^ 2 - ‖inner ℂ (Q.toEuclideanLin ψ₀) (Q.toEuclideanLin w)‖ ≤
          ‖inner ℂ (Q.toEuclideanLin ψ₀) (Q.toEuclideanLin ψk)‖ := by
      rw [hinner_val]
      have h1 := norm_sub_norm_le (c * ((‖Q.toEuclideanLin ψ₀‖ ^ 2 : ℝ) : ℂ))
        (-inner ℂ (Q.toEuclideanLin ψ₀) (Q.toEuclideanLin w))
      rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)] at h1
      exact h1
    have hcs_main := norm_inner_le_norm (𝕜 := ℂ) (Q.toEuclideanLin ψ₀) (Q.toEuclideanLin ψk)
    have hmul :
        ‖Q.toEuclideanLin ψ₀‖ * (‖c‖ * ‖Q.toEuclideanLin ψ₀‖ - ‖w‖ * ‖P.toEuclideanLin ψ₀‖) ≤
          ‖Q.toEuclideanLin ψ₀‖ * ‖Q.toEuclideanLin ψk‖ := by
      nlinarith
    exact le_of_mul_le_mul_left hmul hQpos

/-! ### Progress measures `A` and `B` (`main.tex:555-564`) -/

variable {n : ℕ} {𝒜 : Type*} [Fintype 𝒜]

/-- Per-input progress measure `A_k^{(t)} = (‖ψ_k^t‖ cos α_k)^2` (`main.tex:555`). -/
noncomputable def progAk (alg : HybridAlgorithm n 𝒜) (k : Fin n) (t : ℕ)
    (ht : t ≤ alg.numQueries) : ℝ :=
  (‖alg.psiMarked k t ht‖ * Real.cos (alphaAngle (alg.psiZero t ht) (alg.psiMarked k t ht))) ^ 2

/-- Per-input progress measure `B_k^{(t)} = (‖ψ_k^t‖ sin α_k)^2` (`main.tex:558`). -/
noncomputable def progBk (alg : HybridAlgorithm n 𝒜) (k : Fin n) (t : ℕ)
    (ht : t ≤ alg.numQueries) : ℝ :=
  (‖alg.psiMarked k t ht‖ * Real.sin (alphaAngle (alg.psiZero t ht) (alg.psiMarked k t ht))) ^ 2

/-- Average progress measure `A^{(t)} = (1 / n) ∑_k A_k^{(t)}` (`main.tex:561`). -/
noncomputable def progA (alg : HybridAlgorithm n 𝒜) (t : ℕ) (ht : t ≤ alg.numQueries) : ℝ :=
  (∑ k : Fin n, progAk alg k t ht) / (n : ℝ)

/-- Average progress measure `B^{(t)} = (1 / n) ∑_k B_k^{(t)}` (`main.tex:563`). -/
noncomputable def progB (alg : HybridAlgorithm n 𝒜) (t : ℕ) (ht : t ≤ alg.numQueries) : ℝ :=
  (∑ k : Fin n, progBk alg k t ht) / (n : ℝ)

/-- `A_k^{(t)} = |⟨ψ_0^t, ψ_k^t⟩|^2`. -/
theorem progAk_eq_norm_inner_sq (alg : HybridAlgorithm n 𝒜) (k : Fin n) (t : ℕ)
    (ht : t ≤ alg.numQueries) :
    progAk alg k t ht = ‖inner ℂ (alg.psiZero t ht) (alg.psiMarked k t ht)‖ ^ 2 := by
  unfold progAk
  rw [norm_mul_cos_alphaAngle (alg.norm_psiZero t ht)]

/-- `B_k^{(t)} = ‖ψ_k^t - ⟨ψ_0^t, ψ_k^t⟩ ψ_0^t‖^2`. -/
theorem progBk_eq_norm_sub_sq (alg : HybridAlgorithm n 𝒜) (k : Fin n) (t : ℕ)
    (ht : t ≤ alg.numQueries) :
    progBk alg k t ht =
      ‖alg.psiMarked k t ht -
        (inner ℂ (alg.psiZero t ht) (alg.psiMarked k t ht)) • alg.psiZero t ht‖ ^ 2 := by
  unfold progBk
  rw [norm_mul_sin_alphaAngle (alg.norm_psiZero t ht)]

/-- `A_k^{(t)} + B_k^{(t)} = ‖ψ_k^t‖^2`. -/
theorem progAk_add_progBk (alg : HybridAlgorithm n 𝒜) (k : Fin n) (t : ℕ)
    (ht : t ≤ alg.numQueries) :
    progAk alg k t ht + progBk alg k t ht = ‖alg.psiMarked k t ht‖ ^ 2 := by
  unfold progAk progBk
  have hsc := Real.sin_sq_add_cos_sq (alphaAngle (alg.psiZero t ht) (alg.psiMarked k t ht))
  nlinarith

theorem progAk_nonneg (alg : HybridAlgorithm n 𝒜) (k : Fin n) (t : ℕ)
    (ht : t ≤ alg.numQueries) : 0 ≤ progAk alg k t ht :=
  sq_nonneg _

theorem progBk_nonneg (alg : HybridAlgorithm n 𝒜) (k : Fin n) (t : ℕ)
    (ht : t ≤ alg.numQueries) : 0 ≤ progBk alg k t ht :=
  sq_nonneg _

theorem progAk_le_one (alg : HybridAlgorithm n 𝒜) (k : Fin n) (t : ℕ)
    (ht : t ≤ alg.numQueries) : progAk alg k t ht ≤ 1 := by
  have hsum := progAk_add_progBk alg k t ht
  have hle := alg.norm_psiMarked_le_one k t ht
  nlinarith [progBk_nonneg alg k t ht, norm_nonneg (alg.psiMarked k t ht)]

theorem progBk_le_one (alg : HybridAlgorithm n 𝒜) (k : Fin n) (t : ℕ)
    (ht : t ≤ alg.numQueries) : progBk alg k t ht ≤ 1 := by
  have hsum := progAk_add_progBk alg k t ht
  have hle := alg.norm_psiMarked_le_one k t ht
  nlinarith [progAk_nonneg alg k t ht, norm_nonneg (alg.psiMarked k t ht)]

theorem progA_nonneg (alg : HybridAlgorithm n 𝒜) (t : ℕ) (ht : t ≤ alg.numQueries) :
    0 ≤ progA alg t ht :=
  div_nonneg (Finset.sum_nonneg fun k _ ↦ progAk_nonneg alg k t ht) (Nat.cast_nonneg n)

theorem progB_nonneg (alg : HybridAlgorithm n 𝒜) (t : ℕ) (ht : t ≤ alg.numQueries) :
    0 ≤ progB alg t ht :=
  div_nonneg (Finset.sum_nonneg fun k _ ↦ progBk_nonneg alg k t ht) (Nat.cast_nonneg n)

theorem progB_le_one (hn : 0 < n) (alg : HybridAlgorithm n 𝒜) (t : ℕ)
    (ht : t ≤ alg.numQueries) : progB alg t ht ≤ 1 := by
  unfold progB
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_one hn_pos]
  calc
    ∑ k : Fin n, progBk alg k t ht
        ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ progBk_le_one alg k t ht
    _ = (n : ℝ) := by simp

/-- Initially `A^{(0)} = 1` (`main.tex:594`). -/
theorem progA_zero (hn : 0 < n) (alg : HybridAlgorithm n 𝒜) :
    progA alg 0 (Nat.zero_le _) = 1 := by
  unfold progA
  have hterm : ∀ k : Fin n, progAk alg k 0 (Nat.zero_le _) = 1 := by
    intro k
    rw [progAk_eq_norm_inner_sq, alg.psiMarked_zero_eq_psiZero, inner_self_eq_norm_sq_to_K,
      alg.norm_psiZero]
    simp
  simp_rw [hterm]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp [hn_ne]

/-- Initially `B^{(0)} = 0` (`main.tex:594`). -/
theorem progB_zero (alg : HybridAlgorithm n 𝒜) :
    progB alg 0 (Nat.zero_le _) = 0 := by
  unfold progB
  have hterm : ∀ k : Fin n, progBk alg k 0 (Nat.zero_le _) = 0 := by
    intro k
    have hsum := progAk_add_progBk alg k 0 (Nat.zero_le _)
    rw [progAk_eq_norm_inner_sq, alg.psiMarked_zero_eq_psiZero, inner_self_eq_norm_sq_to_K,
      alg.norm_psiZero] at hsum
    simp at hsum
    linarith
  simp [hterm]

/-! ### Lemma 7 (`lem:avgFail`, `main.tex:569-592`) -/

/-- Average-case success probability of finding the unique marked element under pseudo-classical
oracles (`main.tex:567`). -/
noncomputable def avgSuccessProbPseudoClassical (alg : HybridAlgorithm n (Fin n)) : ℝ :=
  (∑ k : Fin n, alg.outputProbPseudoClassical (marked k) k) / (n : ℝ)

/-- Average-case failure probability of finding the unique marked element under pseudo-classical
oracles (`main.tex:567, 571`). -/
noncomputable def avgFailureProbPseudoClassical (alg : HybridAlgorithm n (Fin n)) : ℝ :=
  (∑ k : Fin n, (1 - alg.outputProbPseudoClassical (marked k) k)) / (n : ℝ)

/-- Average-case success probability of finding the unique marked element under classical
oracles. -/
noncomputable def avgSuccessProbClassical (alg : HybridAlgorithm n (Fin n)) : ℝ :=
  (∑ k : Fin n, alg.outputProbClassical (marked k) k) / (n : ℝ)

/-- Equation lemma for `avgSuccessProbPseudoClassical`. -/
theorem avgSuccessProbPseudoClassical_eq (alg : HybridAlgorithm n (Fin n)) :
    avgSuccessProbPseudoClassical alg =
      (∑ k : Fin n, alg.outputProbPseudoClassical (marked k) k) / (n : ℝ) := by
  rfl

/-- Equation lemma for `avgSuccessProbClassical`. -/
theorem avgSuccessProbClassical_eq (alg : HybridAlgorithm n (Fin n)) :
    avgSuccessProbClassical alg =
      (∑ k : Fin n, alg.outputProbClassical (marked k) k) / (n : ℝ) := by
  rfl

/-- `avgSuccess + avgFailure = 1`. -/
theorem avgSuccessProbPseudoClassical_add_avgFailureProbPseudoClassical (hn : 0 < n)
    (alg : HybridAlgorithm n (Fin n)) :
    avgSuccessProbPseudoClassical alg + avgFailureProbPseudoClassical alg = 1 := by
  unfold avgSuccessProbPseudoClassical avgFailureProbPseudoClassical
  rw [← add_div, ← Finset.sum_add_distrib]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp [hn_ne]

/-- The failure probability on input `x^(k)` is at least `‖Π_k^⊥ ψ_k^τ‖^2` (`main.tex:511`). -/
theorem norm_complProj_sq_le_failureProb (alg : HybridAlgorithm n (Fin n)) (k : Fin n) :
    ‖((1 - alg.finalMeas.effect k) : Matrix _ _ ℂ).toEuclideanLin
        (alg.psiMarked k alg.numQueries le_rfl)‖ ^ 2 ≤
      1 - alg.outputProbPseudoClassical (marked k) k := by
  set M := alg.finalMeas
  set ρk := alg.finalStatePseudoClassical (marked k)
  set ψk := alg.psiMarked k alg.numQueries le_rfl
  have hdm : IsDensityMatrix ρk := alg.isDensityMatrix_finalStatePseudoClassical (marked k)
  have hge : (ρk - pureState ψk).PosSemidef := by
    dsimp only [ρk, ψk]
    rw [alg.finalStatePseudoClassical_eq, alg.psiMarked_eq_domPure]
    exact alg.posSemidef_runState_pseudoClassical_sub_pureState (marked k) alg.numQueries le_rfl
  have hsum_ρ : ∑ a : Fin n, M.densityProb ρk a = 1 := by
    rw [M.sum_densityProb, hdm.trace_eq_one, Complex.one_re]
  have h1 : 1 - alg.outputProbPseudoClassical (marked k) k =
      ∑ a ∈ Finset.univ.erase k, M.densityProb ρk a := by
    rw [alg.outputProbPseudoClassical_eq]
    have hsplit := Finset.add_sum_erase Finset.univ (fun a ↦ M.densityProb ρk a) (Finset.mem_univ k)
    linarith
  have hle_a : ∀ a : Fin n, M.prob ψk a ≤ M.densityProb ρk a := by
    intro a
    rw [← M.densityProb_pureState ψk a]
    have hadd : ρk = pureState ψk + (ρk - pureState ψk) := by abel
    conv_rhs => rw [hadd]
    rw [M.densityProb_add]
    linarith [M.densityProb_nonneg hge a]
  have hsum_ψ : ∑ a : Fin n, M.prob ψk a = ‖ψk‖ ^ 2 := M.sum_prob ψk
  have h2 : ∑ a ∈ Finset.univ.erase k, M.prob ψk a = ‖ψk‖ ^ 2 - M.prob ψk k := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun a ↦ M.prob ψk a) (Finset.mem_univ k)
    linarith
  have hprob_k : M.prob ψk k = ‖(M.effect k).toEuclideanLin ψk‖ ^ 2 := by
    have hH : (M.effect k).IsHermitian := (M.posSemidef k).isHermitian
    have hP : M.effect k * M.effect k = M.effect k := alg.finalMeas_projective k
    have hof := M.ofReal_prob ψk k
    have hre := congrArg Complex.re hof
    rw [Complex.ofReal_re] at hre
    rw [hre]
    have hsq : ‖(M.effect k).toEuclideanLin ψk‖ ^ 2 =
        (inner ℂ ((M.effect k).toEuclideanLin ψk) ((M.effect k).toEuclideanLin ψk)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    rw [hsq, EuclideanSpace.inner_eq_star_dotProduct]
    congr 1
    rw [dotProduct_comm ((M.effect k).toEuclideanLin ψk).ofLp]
    change star ψk.ofLp ⬝ᵥ (M.effect k *ᵥ ψk.ofLp) =
      star (M.effect k *ᵥ ψk.ofLp) ⬝ᵥ (M.effect k *ᵥ ψk.ofLp)
    symm
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hH.eq, hP,
      Matrix.dotProduct_mulVec]
  have hpyth := norm_sq_proj_add_compl (M.posSemidef k).isHermitian (alg.finalMeas_projective k) ψk
  have hsum_le : ∑ a ∈ Finset.univ.erase k, M.prob ψk a ≤
      ∑ a ∈ Finset.univ.erase k, M.densityProb ρk a :=
    Finset.sum_le_sum fun a _ ↦ hle_a a
  linarith

/-- Elementary bound `(max 0 (u - v))^2 ≥ u^2 - 2 u v` for `u, v ≥ 0`. -/
private theorem sq_max_zero_sub_ge {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ 2 - 2 * u * v ≤ max 0 (u - v) ^ 2 := by
  by_cases h : u ≤ v
  · rw [max_eq_left (by linarith : u - v ≤ 0), zero_pow (by norm_num)]
    nlinarith
  · push Not at h
    rw [max_eq_right (by linarith : 0 ≤ u - v)]
    nlinarith [sq_nonneg v]

/-- **Lemma 7 (`lem:avgFail`, `main.tex:569-592`)**: The average-case failure probability of
finding the unique marked element is at least `A^{(τ)} - 1 / n - 2 √B^{(τ)} / √n`. -/
theorem avgFailureProbPseudoClassical_ge (hn : 0 < n) (alg : HybridAlgorithm n (Fin n)) :
    progA alg alg.numQueries le_rfl - 1 / (n : ℝ) -
      2 * Real.sqrt (progB alg alg.numQueries le_rfl) / Real.sqrt (n : ℝ) ≤
      avgFailureProbPseudoClassical alg := by
  set ψ₀ := alg.psiZero alg.numQueries le_rfl
  set M := alg.finalMeas
  have hψ₀ : ‖ψ₀‖ = 1 := alg.norm_psiZero alg.numQueries le_rfl
  let γ : Fin n → ℝ := fun k ↦ ‖(M.effect k).toEuclideanLin ψ₀‖ ^ 2
  have hγ_nonneg : ∀ k, 0 ≤ γ k := fun k ↦ sq_nonneg _
  have hγ_le_one : ∀ k, γ k ≤ 1 := fun k ↦ by
    have hle := norm_proj_le (M.posSemidef k).isHermitian (alg.finalMeas_projective k) ψ₀
    rw [hψ₀] at hle
    nlinarith [norm_nonneg ((M.effect k).toEuclideanLin ψ₀)]
  have hsum_γ : ∑ k : Fin n, γ k = 1 := by
    have hprob : ∀ k : Fin n, γ k = M.prob ψ₀ k := by
      intro k
      have hH := (M.posSemidef k).isHermitian
      have hP : M.effect k * M.effect k = M.effect k := alg.finalMeas_projective k
      have hof := congrArg Complex.re (M.ofReal_prob ψ₀ k)
      rw [Complex.ofReal_re] at hof
      rw [hof]
      have hsq : γ k = (inner ℂ ((M.effect k).toEuclideanLin ψ₀)
          ((M.effect k).toEuclideanLin ψ₀)).re :=
        norm_sq_eq_re_inner (𝕜 := ℂ) _
      rw [hsq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      congr 1
      change star (M.effect k *ᵥ ψ₀.ofLp) ⬝ᵥ (M.effect k *ᵥ ψ₀.ofLp) =
        star ψ₀.ofLp ⬝ᵥ (M.effect k *ᵥ ψ₀.ofLp)
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hH.eq, hP,
        Matrix.dotProduct_mulVec]
    simp_rw [hprob]
    rw [M.sum_prob, hψ₀, one_pow]
  have hk_bound : ∀ k : Fin n,
      progAk alg k alg.numQueries le_rfl - γ k -
        2 * Real.sqrt (γ k * progBk alg k alg.numQueries le_rfl) ≤
        1 - alg.outputProbPseudoClassical (marked k) k := by
    intro k
    set ψk := alg.psiMarked k alg.numQueries le_rfl
    set Ak := progAk alg k alg.numQueries le_rfl
    set Bk := progBk alg k alg.numQueries le_rfl
    have hH := (M.posSemidef k).isHermitian
    have hP := alg.finalMeas_projective k
    have hclm := norm_complProj_ge_cos_add hH hP hψ₀ ψk
    have hfail := norm_complProj_sq_le_failureProb alg k
    have hcos_eq :
        ‖ψk‖ * Real.cos (alphaAngle ψ₀ ψk + thetaAngle (M.effect k) ψ₀) =
          Real.sqrt ((1 - γ k) * Ak) - Real.sqrt (γ k * Bk) := by
      rw [Real.cos_add, sin_thetaAngle hH hP hψ₀, cos_thetaAngle hH hP hψ₀]
      have h1 : ‖ψk‖ * Real.cos (alphaAngle ψ₀ ψk) = Real.sqrt Ak := by
        have hnn : 0 ≤ ‖ψk‖ * Real.cos (alphaAngle ψ₀ ψk) := by
          rw [norm_mul_cos_alphaAngle hψ₀ ψk]; exact norm_nonneg _
        unfold Ak progAk
        exact (Real.sqrt_sq hnn).symm
      have h2 : ‖ψk‖ * Real.sin (alphaAngle ψ₀ ψk) = Real.sqrt Bk := by
        have hnn : 0 ≤ ‖ψk‖ * Real.sin (alphaAngle ψ₀ ψk) := by
          rw [norm_mul_sin_alphaAngle hψ₀ ψk]; exact norm_nonneg _
        unfold Bk progBk
        exact (Real.sqrt_sq hnn).symm
      have h3 : ‖(M.effect k).toEuclideanLin ψ₀‖ = Real.sqrt (γ k) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      have h4 : ‖((1 - M.effect k) : Matrix _ _ ℂ).toEuclideanLin ψ₀‖ = Real.sqrt (1 - γ k) := by
        have hpyth := norm_sq_proj_add_compl hH hP ψ₀
        rw [hψ₀, one_pow] at hpyth
        have heq : 1 - γ k = ‖((1 - M.effect k) : Matrix _ _ ℂ).toEuclideanLin ψ₀‖ ^ 2 := by
          dsimp only [γ]; linarith
        rw [heq, Real.sqrt_sq (norm_nonneg _)]
      rw [mul_sub, ← mul_assoc, h1, ← mul_assoc, h2, h3, h4,
        ← Real.sqrt_mul (progAk_nonneg alg k _ _), ← Real.sqrt_mul (progBk_nonneg alg k _ _),
        mul_comm Ak, mul_comm Bk]
    rw [hcos_eq] at hclm
    have hsq1 :
        max 0 (Real.sqrt ((1 - γ k) * Ak) - Real.sqrt (γ k * Bk)) ^ 2 ≤
          ‖((1 - M.effect k) : Matrix _ _ ℂ).toEuclideanLin ψk‖ ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (le_max_left _ _) hclm
    have hsq2 := sq_max_zero_sub_ge (Real.sqrt_nonneg ((1 - γ k) * Ak))
      (Real.sqrt_nonneg (γ k * Bk))
    have h1g_nn : 0 ≤ 1 - γ k := by linarith [hγ_le_one k]
    have hAk_nn : 0 ≤ Ak := progAk_nonneg alg k _ _
    have hAk_le1 : Ak ≤ 1 := progAk_le_one alg k _ _
    rw [Real.sq_sqrt (mul_nonneg h1g_nn hAk_nn)] at hsq2
    have hsqrt_le1 : Real.sqrt ((1 - γ k) * Ak) ≤ 1 := by
      have hprod : (1 - γ k) * Ak ≤ 1 := by nlinarith [hγ_nonneg k]
      calc Real.sqrt ((1 - γ k) * Ak) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hprod
        _ = 1 := Real.sqrt_one
    have hsq3 : Ak - γ k - 2 * Real.sqrt (γ k * Bk) ≤
        (1 - γ k) * Ak - 2 * Real.sqrt ((1 - γ k) * Ak) * Real.sqrt (γ k * Bk) := by
      nlinarith [hγ_nonneg k, Real.sqrt_nonneg (γ k * Bk)]
    linarith
  have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hk_bound k
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_γ, ← Finset.mul_sum] at hsum_le
  have hcs := sum_sqrt_mul_le (Finset.univ : Finset (Fin n))
    (fun k _ ↦ hγ_nonneg k) (fun k _ ↦ progBk_nonneg alg k alg.numQueries le_rfl)
  rw [hsum_γ, Real.sqrt_one, one_mul] at hcs
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB_eq : ∑ k : Fin n, progBk alg k alg.numQueries le_rfl =
      (n : ℝ) * progB alg alg.numQueries le_rfl := by
    unfold progB
    exact (mul_div_cancel₀ _ hn_pos.ne').symm
  rw [hB_eq, Real.sqrt_mul hn_pos.le] at hcs
  have hdiv :
      (∑ k : Fin n, progAk alg k alg.numQueries le_rfl - 1 -
          2 * (Real.sqrt (n : ℝ) * Real.sqrt (progB alg alg.numQueries le_rfl))) / (n : ℝ) ≤
        avgFailureProbPseudoClassical alg := by
    unfold avgFailureProbPseudoClassical
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hsimp :
      (∑ k : Fin n, progAk alg k alg.numQueries le_rfl - 1 -
          2 * (Real.sqrt (n : ℝ) * Real.sqrt (progB alg alg.numQueries le_rfl))) / (n : ℝ) =
        progA alg alg.numQueries le_rfl - 1 / (n : ℝ) -
          2 * Real.sqrt (progB alg alg.numQueries le_rfl) / Real.sqrt (n : ℝ) := by
    unfold progA
    have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt hn_pos.le
    have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    field_simp [hn_pos.ne', hrt_pos.ne']
    linear_combination -2 * Real.sqrt (progB alg alg.numQueries le_rfl) * hsq_n
  linarith

/-! ### Section 6.2 & Theorem 1 (`thm:mainTechA`, `main.tex:302-305, 602-629`) -/

/-- Relating final `H` to average failure probability `ε` in the finding version of Search
(`main.tex:606-628`). -/
theorem progH_final_ge_of_finding (hn : 0 < n) (alg : HybridAlgorithm n (Fin n)) {ε : ℝ}
    (hε : avgFailureProbPseudoClassical alg ≤ ε) :
    1 - 2 * Real.sqrt ε - 4 / (n : ℝ) ^ (1 / 4 : ℝ) ≤ progH alg alg.numQueries le_rfl := by
  have hε_nonneg : 0 ≤ ε := by
    have hnn : 0 ≤ avgFailureProbPseudoClassical alg := by
      unfold avgFailureProbPseudoClassical
      refine div_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) (Nat.cast_nonneg n)
      linarith [norm_complProj_sq_le_failureProb alg k,
        sq_nonneg ‖((1 - alg.finalMeas.effect k) : Matrix _ _ ℂ).toEuclideanLin
          (alg.psiMarked k alg.numQueries le_rfl)‖]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h4pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  set H := progH alg alg.numQueries le_rfl
  set A := progA alg alg.numQueries le_rfl
  set B := progB alg alg.numQueries le_rfl
  by_cases hH1 : 1 ≤ H
  · have h1 : 0 ≤ 2 * Real.sqrt ε := mul_nonneg (by norm_num) (Real.sqrt_nonneg ε)
    have h2 : 0 ≤ 4 / (n : ℝ) ^ (1 / 4 : ℝ) := div_nonneg (by norm_num) h4pos.le
    linarith
  · push Not at hH1
    -- Step 1: `1 - √H ≤ √A` via `1 - √H_k ≤ √A_k` and Cauchy–Schwarz.
    have hk_tri : ∀ k : Fin n,
        1 - Real.sqrt (progHk alg k alg.numQueries le_rfl) ≤
          Real.sqrt (progAk alg k alg.numQueries le_rfl) := by
      intro k
      set ψ₀ := alg.psiZero alg.numQueries le_rfl
      set ψk := alg.psiMarked k alg.numQueries le_rfl
      have hψ₀ : ‖ψ₀‖ = 1 := alg.norm_psiZero alg.numQueries le_rfl
      have hHk : Real.sqrt (progHk alg k alg.numQueries le_rfl) = ‖ψk - ψ₀‖ := by
        rw [progHk_eq, Real.sqrt_sq (norm_nonneg _)]
      have hAk : Real.sqrt (progAk alg k alg.numQueries le_rfl) = ‖inner ℂ ψ₀ ψk‖ := by
        rw [progAk_eq_norm_inner_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [hHk, hAk]
      have h1 : (1 : ℝ) = ‖inner ℂ ψ₀ ψ₀‖ := by
        rw [inner_self_eq_norm_sq_to_K, hψ₀]; simp
      have hsplit : inner ℂ ψ₀ ψ₀ = inner ℂ ψ₀ (ψ₀ - ψk) + inner ℂ ψ₀ ψk := by
        rw [inner_sub_right]; abel
      have htri : ‖inner ℂ ψ₀ ψ₀‖ ≤ ‖inner ℂ ψ₀ (ψ₀ - ψk)‖ + ‖inner ℂ ψ₀ ψk‖ := by
        rw [hsplit]; exact norm_add_le _ _
      have hcs : ‖inner ℂ ψ₀ (ψ₀ - ψk)‖ ≤ ‖ψk - ψ₀‖ := by
        have h := norm_inner_le_norm (𝕜 := ℂ) ψ₀ (ψ₀ - ψk)
        rw [hψ₀, one_mul, norm_sub_rev] at h
        exact h
      linarith
    have hsum_tri := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hk_tri k
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hsum_tri
    have hcsH := sum_sqrt_le_sqrt_card_mul_sqrt_sum (Finset.univ : Finset (Fin n))
      (fun k _ ↦ progHk_nonneg alg k alg.numQueries le_rfl)
    have hcsA := sum_sqrt_le_sqrt_card_mul_sqrt_sum (Finset.univ : Finset (Fin n))
      (fun k _ ↦ progAk_nonneg alg k alg.numQueries le_rfl)
    simp only [Finset.card_univ, Fintype.card_fin] at hcsH hcsA
    have hsumH_eq : ∑ k : Fin n, progHk alg k alg.numQueries le_rfl = (n : ℝ) * H := by
      dsimp only [H]; rw [progH_eq]; exact (mul_div_cancel₀ _ hn_pos.ne').symm
    have hsumA_eq : ∑ k : Fin n, progAk alg k alg.numQueries le_rfl = (n : ℝ) * A := by
      unfold A progA; exact (mul_div_cancel₀ _ hn_pos.ne').symm
    rw [hsumH_eq, Real.sqrt_mul hn_pos.le] at hcsH
    rw [hsumA_eq, Real.sqrt_mul hn_pos.le] at hcsA
    have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt hn_pos.le
    have h1_sub_H : 1 - Real.sqrt H ≤ Real.sqrt A := by
      have hmul : (n : ℝ) * (1 - Real.sqrt H) ≤ (n : ℝ) * Real.sqrt A := by nlinarith
      exact le_of_mul_le_mul_left hmul hn_pos
    -- Step 2: Since `H < 1`, `(1 - √H)^2 ≤ A`.
    have hsqrtH_le1 : Real.sqrt H ≤ 1 := by
      calc Real.sqrt H ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hH1.le
        _ = 1 := Real.sqrt_one
    have hsq_le_A : (1 - Real.sqrt H) ^ 2 ≤ A := by
      have h := mul_self_le_mul_self (by linarith) h1_sub_H
      rw [Real.mul_self_sqrt (progA_nonneg alg alg.numQueries le_rfl)] at h
      simpa only [sq] using h
    -- Step 3: Combine with Lemma 7 and `B ≤ 1`.
    have hfail : A - 1 / (n : ℝ) - 2 * Real.sqrt B / Real.sqrt (n : ℝ) ≤
        avgFailureProbPseudoClassical alg := avgFailureProbPseudoClassical_ge hn alg
    have hB1 : Real.sqrt B ≤ 1 := by
      calc Real.sqrt B ≤ Real.sqrt 1 :=
            Real.sqrt_le_sqrt (progB_le_one hn alg alg.numQueries le_rfl)
        _ = 1 := Real.sqrt_one
    have hrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn_ge1
    have hinv_le : 1 / (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by
      rw [div_le_div_iff₀ hn_pos (Real.sqrt_pos.mpr hn_pos)]
      nlinarith
    have hB_term : 2 * Real.sqrt B / Real.sqrt (n : ℝ) ≤ 2 / Real.sqrt (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have h12 : 1 / Real.sqrt (n : ℝ) + 2 / Real.sqrt (n : ℝ) = 3 / Real.sqrt (n : ℝ) := by ring
    have hsq_le_eps : (1 - Real.sqrt H) ^ 2 ≤ ε + 3 / Real.sqrt (n : ℝ) := by
      linarith
    -- Step 4: Take square root and use `√(ε + 3/√n) ≤ √ε + 2/n^{1/4}`.
    have hrpow_eq : Real.sqrt (Real.sqrt (n : ℝ)) = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hsqrt_le : 1 - Real.sqrt H ≤ Real.sqrt ε + 2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hrhs_nn : 0 ≤ Real.sqrt ε + 2 / (n : ℝ) ^ (1 / 4 : ℝ) :=
        add_nonneg (Real.sqrt_nonneg _) (div_nonneg (by norm_num) h4pos.le)
      have hsq_rhs : ε + 3 / Real.sqrt (n : ℝ) ≤ (Real.sqrt ε + 2 / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
        have h4sq : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (n : ℝ) := by
          rw [← hrpow_eq, Real.sq_sqrt (Real.sqrt_nonneg _)]
        have hdiv4 : (2 / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 4 / Real.sqrt (n : ℝ) := by
          rw [div_pow, h4sq]; norm_num
        have h34 : 3 / Real.sqrt (n : ℝ) ≤ 4 / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
        have hcross_nn : 0 ≤ 2 * Real.sqrt ε * (2 / (n : ℝ) ^ (1 / 4 : ℝ)) := by positivity
        nlinarith [Real.sq_sqrt hε_nonneg]
      have hsq_comb : (1 - Real.sqrt H) ^ 2 ≤ (Real.sqrt ε + 2 / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
        hsq_le_eps.trans hsq_rhs
      nlinarith
    -- Step 5: Deduce `H ≥ 1 - 2 √ε - 4 / n^{1/4}`.
    set δ := Real.sqrt ε + 2 / (n : ℝ) ^ (1 / 4 : ℝ)
    have h2δ : 1 - 2 * Real.sqrt ε - 4 / (n : ℝ) ^ (1 / 4 : ℝ) = 1 - 2 * δ := by
      dsimp only [δ]; ring
    have hδ_nn : 0 ≤ δ := add_nonneg (Real.sqrt_nonneg _) (div_nonneg (by norm_num) h4pos.le)
    rw [h2δ]
    by_cases hδ : 1 - δ ≤ 0
    · linarith [progH_nonneg alg alg.numQueries le_rfl]
    · push Not at hδ
      have hsqH : (1 - δ) ^ 2 ≤ H := by
        have h := mul_self_le_mul_self hδ.le (by linarith : 1 - δ ≤ Real.sqrt H)
        rw [Real.mul_self_sqrt (progH_nonneg alg alg.numQueries le_rfl)] at h
        simpa only [sq] using h
      nlinarith [sq_nonneg δ]

/-- **Theorem 1 (`thm:mainTechA`, pseudo-classical version, `main.tex:302-305`)**:
Suppose a hybrid algorithm runs on inputs of Hamming weight `1`, makes `τ_c` pseudo-classical
queries and `τ_q` quantum queries, and finds the unique marked element with probability at least
`1 - ε` (on every weight-1 input). Then `τ_c + 4 √n · τ_q ≥ n (1 - 2 √ε - 4 / n^{1/4})`. -/
theorem finding_query_lower_bound_pseudoClassical (hn : 0 < n) (alg : HybridAlgorithm n (Fin n))
    {ε : ℝ} (hsucc : ∀ k : Fin n, 1 - ε ≤ alg.outputProbPseudoClassical (marked k) k) :
    (n : ℝ) * (1 - 2 * Real.sqrt ε - 4 / (n : ℝ) ^ (1 / 4 : ℝ)) ≤
      (alg.numClassical : ℝ) + 4 * Real.sqrt (n : ℝ) * (alg.numQuantum : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have havg : avgFailureProbPseudoClassical alg ≤ ε := by
    unfold avgFailureProbPseudoClassical
    rw [div_le_iff₀ hn_pos]
    calc
      ∑ k : Fin n, (1 - alg.outputProbPseudoClassical (marked k) k)
          ≤ ∑ _k : Fin n, ε := Finset.sum_le_sum fun k _ ↦ by linarith [hsucc k]
      _ = ε * (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hlow := progH_final_ge_of_finding hn alg havg
  have hhigh := progH_final_le hn alg
  have hchain : 1 - 2 * Real.sqrt ε - 4 / (n : ℝ) ^ (1 / 4 : ℝ) ≤
      (alg.numClassical : ℝ) / (n : ℝ) + 4 * (alg.numQuantum : ℝ) / Real.sqrt (n : ℝ) :=
    hlow.trans hhigh
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hmul := mul_le_mul_of_nonneg_left hchain hn_pos.le
  have h1 : (n : ℝ) * ((alg.numClassical : ℝ) / (n : ℝ)) = (alg.numClassical : ℝ) :=
    mul_div_cancel₀ _ hn_pos.ne'
  have h2 : (n : ℝ) * (4 * (alg.numQuantum : ℝ) / Real.sqrt (n : ℝ)) =
      4 * Real.sqrt (n : ℝ) * (alg.numQuantum : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    field_simp [hsqrt_pos.ne']
    nlinarith
  rw [mul_add, h1, h2] at hmul
  exact hmul

/-- **Theorem 1 (`thm:mainTechA`, classical version, `main.tex:302-305`)**:
The same query lower bound for hybrid algorithms making `τ_c` classical queries and `τ_q`
quantum queries. -/
theorem finding_query_lower_bound_classical (hn : 0 < n) (alg : HybridAlgorithm n (Fin n))
    {ε : ℝ} (hsucc : ∀ k : Fin n, 1 - ε ≤ alg.outputProbClassical (marked k) k) :
    (n : ℝ) * (1 - 2 * Real.sqrt ε - 4 / (n : ℝ) ^ (1 / 4 : ℝ)) ≤
      (alg.numClassical : ℝ) + 4 * Real.sqrt (n : ℝ) * (alg.numQuantum : ℝ) := by
  obtain ⟨alg', _, hc, hq, hprob⟩ := exists_pseudoClassical_simulating_classical alg
  rw [← hc, ← hq]
  exact finding_query_lower_bound_pseudoClassical hn alg' (fun k ↦ by rw [hprob]; exact hsucc k)

/-! ### Claim 8 (`clm:ABbound`, `main.tex:637-741`) -/

/-- Per-input pseudo-classical step bound for `A_k, B_k` (`main.tex:678-712`). -/
private theorem progABk_step_pseudoClassical_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P)
    {ψ₀ ψk : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) (hψk : ‖ψk‖ ≤ 1) :
    let Q : Matrix ι ι ℂ := 1 - P
    let γ := ‖P.toEuclideanLin ψ₀‖ ^ 2
    let Ak := ‖inner ℂ ψ₀ ψk‖ ^ 2
    let Bk := ‖ψk - (inner ℂ ψ₀ ψk) • ψ₀‖ ^ 2
    let Ak' := ‖inner ℂ ψ₀ (Q.toEuclideanLin ψk)‖ ^ 2
    let Bk' := ‖Q.toEuclideanLin ψk‖ ^ 2 - Ak'
    ∃ zNormSq : ℝ, 0 ≤ zNormSq ∧ zNormSq ≤ Bk ∧
      Ak - 2 * γ - 2 * Real.sqrt (γ * (Bk - zNormSq)) ≤ Ak' ∧
      Bk' ≤ γ + zNormSq := by
  intro Q γ Ak Bk Ak' Bk'
  set c : ℂ := inner ℂ ψ₀ ψk
  set w : EuclideanSpace ℂ ι := ψk - c • ψ₀
  have hψk_decomp : ψk = c • ψ₀ + w := by simp [w]
  have horth : inner ℂ ψ₀ w = 0 := inner_sub_inner_smul_eq_zero hψ₀ ψk
  have hpyth0 := norm_sq_proj_add_compl hH hP ψ₀
  rw [hψ₀, one_pow] at hpyth0
  have hQ0_sq : ‖Q.toEuclideanLin ψ₀‖ ^ 2 = 1 - γ := by dsimp only [Q, γ]; linarith
  have hγ_nn : 0 ≤ γ := sq_nonneg _
  have hγ_le1 : γ ≤ 1 := by linarith [sq_nonneg ‖Q.toEuclideanLin ψ₀‖]
  have hAk_nn : 0 ≤ Ak := sq_nonneg _
  have hBk_nn : 0 ≤ Bk := sq_nonneg _
  have hpyth_k : Ak + Bk = ‖ψk‖ ^ 2 := by
    have ho : inner ℂ (c • ψ₀) w = 0 := by rw [inner_smul_left, horth, mul_zero]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • ψ₀) w ho
    rw [← hψk_decomp, norm_smul, hψ₀, mul_one] at h
    dsimp only [Ak, Bk]; linarith
  have hAk_le1 : Ak ≤ 1 := by nlinarith [norm_nonneg ψk]
  have hAk'_eq : Ak' = ‖inner ℂ (Q.toEuclideanLin ψ₀) (Q.toEuclideanLin ψk)‖ ^ 2 := by
    have hQ_inner : inner ℂ ψ₀ (Q.toEuclideanLin ψk) =
        inner ℂ (Q.toEuclideanLin ψ₀) (Q.toEuclideanLin ψk) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct]
      rw [dotProduct_comm, dotProduct_comm (Q.toEuclideanLin ψk).ofLp]
      change star ψ₀.ofLp ⬝ᵥ (Q *ᵥ ψk.ofLp) = star (Q *ᵥ ψ₀.ofLp) ⬝ᵥ (Q *ᵥ ψk.ofLp)
      symm
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        (compl_proj_isHermitian hH).eq, compl_proj_mul_self hP, Matrix.dotProduct_mulVec]
    dsimp only [Ak']; rw [hQ_inner]
  by_cases hγ1 : γ = 1
  · -- Degenerate case `γ = 1` (`Q ψ₀ = 0`): take `zNormSq = ‖Q w‖^2`.
    have hQ0 : Q.toEuclideanLin ψ₀ = 0 := by
      have h0 : ‖Q.toEuclideanLin ψ₀‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Q.toEuclideanLin ψ₀)])
    have hAk'0 : Ak' = 0 := by rw [hAk'_eq, hQ0, inner_zero_left, norm_zero, zero_pow (by norm_num)]
    have hQψk : Q.toEuclideanLin ψk = Q.toEuclideanLin w := by
      rw [hψk_decomp, map_add, map_smul, hQ0, smul_zero, zero_add]
    refine ⟨‖Q.toEuclideanLin w‖ ^ 2, sq_nonneg _, ?_, ?_, ?_⟩
    · have hle := norm_proj_le (compl_proj_isHermitian hH) (compl_proj_mul_self hP) w
      dsimp only [Bk]
      nlinarith [norm_nonneg (Q.toEuclideanLin w), norm_nonneg w]
    · rw [hAk'0, hγ1]
      nlinarith [Real.sqrt_nonneg (1 * (Bk - ‖Q.toEuclideanLin w‖ ^ 2))]
    · dsimp only [Bk']
      rw [hAk'0, sub_zero, hQψk, hγ1]
      linarith
  · -- Non-degenerate case `γ < 1` (`‖Q ψ₀‖ > 0`).
    have h1g_pos : 0 < 1 - γ := lt_of_le_of_ne (by linarith) (by intro h; exact hγ1 (by linarith))
    have hQ0_pos : 0 < ‖Q.toEuclideanLin ψ₀‖ := by
      have : 0 < ‖Q.toEuclideanLin ψ₀‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (Q.toEuclideanLin ψ₀)]
    let u : EuclideanSpace ℂ ι := (‖Q.toEuclideanLin ψ₀‖⁻¹ : ℝ) • Q.toEuclideanLin ψ₀
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hQ0_pos.le),
        inv_mul_cancel₀ hQ0_pos.ne']
    have hQ0_eq : Q.toEuclideanLin ψ₀ = (‖Q.toEuclideanLin ψ₀‖ : ℝ) • u := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hQ0_pos.ne', one_smul]
    set α : ℂ := inner ℂ u (Q.toEuclideanLin w)
    set ζ : EuclideanSpace ℂ ι := Q.toEuclideanLin w - α • u
    have hζ_orth : inner ℂ u ζ = 0 := by
      dsimp only [ζ]
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
      simp [α]
    have hQw_decomp : Q.toEuclideanLin w = α • u + ζ := by simp [ζ]
    have hQw_norm_sq : ‖Q.toEuclideanLin w‖ ^ 2 = ‖α‖ ^ 2 + ‖ζ‖ ^ 2 := by
      have ho : inner ℂ (α • u) ζ = 0 := by rw [inner_smul_left, hζ_orth, mul_zero]
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (α • u) ζ ho
      rw [← hQw_decomp, norm_smul, hu_norm, mul_one] at h
      simpa only [sq] using h
    have hζ_le_Bk : ‖ζ‖ ^ 2 ≤ Bk := by
      have hpythw := norm_sq_proj_add_compl hH hP w
      dsimp only [Bk]
      nlinarith [sq_nonneg ‖P.toEuclideanLin w‖, sq_nonneg ‖α‖]
    -- Key bound: `‖α‖^2 ≤ γ (Bk - ‖ζ‖^2)`.
    have hα_bound : ‖α‖ ^ 2 ≤ γ * (Bk - ‖ζ‖ ^ 2) := by
      have hinner_Qw : inner ℂ (Q.toEuclideanLin ψ₀) (Q.toEuclideanLin w) =
          (‖Q.toEuclideanLin ψ₀‖ : ℂ) * α := by
        conv_lhs => rw [hQ0_eq]
        rw [← Complex.coe_smul, inner_smul_left]
        simp [α]
      have hneg := inner_complProj_eq_neg_inner_proj hH hP horth
      have hnorm_eq : ‖Q.toEuclideanLin ψ₀‖ * ‖α‖ =
          ‖inner ℂ (P.toEuclideanLin ψ₀) (P.toEuclideanLin w)‖ := by
        calc
          ‖Q.toEuclideanLin ψ₀‖ * ‖α‖
              = ‖((‖Q.toEuclideanLin ψ₀‖ : ℂ) * α)‖ := by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hQ0_pos.le]
          _ = ‖inner ℂ (Q.toEuclideanLin ψ₀) (Q.toEuclideanLin w)‖ := by rw [hinner_Qw]
          _ = ‖-inner ℂ (P.toEuclideanLin ψ₀) (P.toEuclideanLin w)‖ := by rw [hneg]
          _ = ‖inner ℂ (P.toEuclideanLin ψ₀) (P.toEuclideanLin w)‖ := norm_neg _
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (P.toEuclideanLin ψ₀) (P.toEuclideanLin w)
      have hsq : (1 - γ) * ‖α‖ ^ 2 ≤ γ * ‖P.toEuclideanLin w‖ ^ 2 := by
        have h1 : (‖Q.toEuclideanLin ψ₀‖ * ‖α‖) ^ 2 ≤
            (‖P.toEuclideanLin ψ₀‖ * ‖P.toEuclideanLin w‖) ^ 2 := by
          rw [hnorm_eq]
          simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hcs
        rw [mul_pow, mul_pow, hQ0_sq] at h1
        exact h1
      have hpythw := norm_sq_proj_add_compl hH hP w
      have hPw : ‖P.toEuclideanLin w‖ ^ 2 = Bk - ‖α‖ ^ 2 - ‖ζ‖ ^ 2 := by
        dsimp only [Bk]; linarith
      rw [hPw] at hsq
      nlinarith
    -- Express `Q ψ_k = β • u + ζ`, where `β = c * ‖Q ψ₀‖ + α`.
    set β : ℂ := c * (‖Q.toEuclideanLin ψ₀‖ : ℂ) + α
    have hQψk_decomp : Q.toEuclideanLin ψk = β • u + ζ := by
      have h1 : c • Q.toEuclideanLin ψ₀ = (c * (‖Q.toEuclideanLin ψ₀‖ : ℂ)) • u := by
        conv_lhs => rw [hQ0_eq]
        rw [← Complex.coe_smul, smul_smul]
      rw [hψk_decomp, map_add, map_smul, h1, hQw_decomp, ← add_assoc, ← add_smul]
    have hQψk_norm_sq : ‖Q.toEuclideanLin ψk‖ ^ 2 = ‖β‖ ^ 2 + ‖ζ‖ ^ 2 := by
      have ho : inner ℂ (β • u) ζ = 0 := by rw [inner_smul_left, hζ_orth, mul_zero]
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (β • u) ζ ho
      rw [← hQψk_decomp, norm_smul, hu_norm, mul_one] at h
      simpa only [sq] using h
    have hAk'_val : Ak' = (1 - γ) * ‖β‖ ^ 2 := by
      rw [hAk'_eq, hQ0_eq, hQψk_decomp, ← Complex.coe_smul, inner_smul_left, inner_add_right,
        inner_smul_right, hζ_orth, add_zero, inner_self_eq_norm_sq_to_K, hu_norm]
      simp [mul_pow, hQ0_sq]
    have hBk'_val : Bk' = γ * ‖β‖ ^ 2 + ‖ζ‖ ^ 2 := by
      dsimp only [Bk']
      rw [hQψk_norm_sq, hAk'_val]
      ring
    have hβ_le1 : ‖β‖ ^ 2 ≤ 1 := by
      have hle : ‖Q.toEuclideanLin ψk‖ ≤ 1 :=
        (norm_proj_le (compl_proj_isHermitian hH) (compl_proj_mul_self hP) ψk).trans hψk
      have hle1 : ‖Q.toEuclideanLin ψk‖ ^ 2 ≤ 1 := by
        nlinarith only [hle, norm_nonneg (Q.toEuclideanLin ψk)]
      nlinarith only [hle1, hQψk_norm_sq, sq_nonneg ‖ζ‖]
    refine ⟨‖ζ‖ ^ 2, sq_nonneg _, hζ_le_Bk, ?_, ?_⟩
    · -- Lower bound on `Ak'`.
      set r : ℝ := ‖c‖ * ‖Q.toEuclideanLin ψ₀‖
      set s : ℝ := Real.sqrt (γ * (Bk - ‖ζ‖ ^ 2))
      have hr_nn : 0 ≤ r := mul_nonneg (norm_nonneg _) hQ0_pos.le
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hα_le_s : ‖α‖ ≤ s := by
        have hsq : ‖α‖ ^ 2 ≤ s ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg hγ_nn (by linarith only [hζ_le_Bk]))]; exact hα_bound
        nlinarith only [hsq, norm_nonneg α, hs_nn]
      have hβ_lower : r - s ≤ ‖β‖ := by
        have htri := norm_sub_norm_le (c * (‖Q.toEuclideanLin ψ₀‖ : ℂ)) (-α)
        rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hQ0_pos.le] at htri
        change r - ‖α‖ ≤ ‖β‖ at htri
        linarith only [htri, hα_le_s]
      have hβ_sq : max 0 (r - s) ^ 2 ≤ ‖β‖ ^ 2 := by
        simpa only [sq] using
          mul_self_le_mul_self (le_max_left _ _) (max_le (norm_nonneg β) hβ_lower)
      have hsq_rs := sq_max_zero_sub_ge hr_nn hs_nn
      have hr_sq : r ^ 2 = (1 - γ) * Ak := by
        dsimp only [r, Ak]; rw [mul_pow, hQ0_sq]; ring
      have hAk'_ge1 : (1 - γ) * ((1 - γ) * Ak - 2 * r * s) ≤ Ak' := by
        rw [hAk'_val]
        nlinarith only [h1g_pos, hβ_sq, hsq_rs, hr_sq]
      have h1g_r_le1 : (1 - γ) * r ≤ 1 := by
        have hQ0_le1 : ‖Q.toEuclideanLin ψ₀‖ ≤ 1 := by
          nlinarith only [hQ0_sq, hγ_nn, hQ0_pos]
        have hc_le1 : ‖c‖ ≤ 1 := by
          have hc_sq : ‖c‖ ^ 2 ≤ 1 := hAk_le1
          nlinarith only [hc_sq, norm_nonneg c]
        have hr_le1 : r ≤ 1 := by
          have hr_eq : r = ‖c‖ * ‖Q.toEuclideanLin ψ₀‖ := rfl
          nlinarith only [hr_eq, hQ0_le1, hc_le1, hQ0_pos, norm_nonneg c]
        nlinarith only [hr_le1, hr_nn, hγ_nn, h1g_pos]
      nlinarith only [hAk'_ge1, h1g_r_le1, hAk_le1, hAk_nn, hγ_nn, hγ_le1, hs_nn, sq_nonneg γ]
    · rw [hBk'_val]
      nlinarith only [hβ_le1, hγ_nn]

/-- Per-input quantum step bound for `A_k` (`main.tex:721-738`). -/
private theorem progAk_step_quantum_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P)
    {ψ₀ ψk : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) (hψk : ‖ψk‖ ≤ 1) :
    let γ := ‖P.toEuclideanLin ψ₀‖ ^ 2
    let Ak := ‖inner ℂ ψ₀ ψk‖ ^ 2
    let Bk := ‖ψk - (inner ℂ ψ₀ ψk) • ψ₀‖ ^ 2
    let Ak' := ‖inner ℂ ψ₀ (((1 - (2 : ℂ) • P) : Matrix ι ι ℂ).toEuclideanLin ψk)‖ ^ 2
    Ak - 4 * γ - 4 * Real.sqrt (γ * Bk) ≤ Ak' := by
  intro γ Ak Bk Ak'
  set c : ℂ := inner ℂ ψ₀ ψk
  set w : EuclideanSpace ℂ ι := ψk - c • ψ₀
  have hψk_decomp : ψk = c • ψ₀ + w := by simp [w]
  have horth : inner ℂ ψ₀ w = 0 := inner_sub_inner_smul_eq_zero hψ₀ ψk
  have hpyth_k : Ak + Bk = ‖ψk‖ ^ 2 := by
    have ho : inner ℂ (c • ψ₀) w = 0 := by rw [inner_smul_left, horth, mul_zero]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • ψ₀) w ho
    rw [← hψk_decomp, norm_smul, hψ₀, mul_one] at h
    dsimp only [Ak, Bk]; linarith
  have hAk_nn : 0 ≤ Ak := sq_nonneg _
  have hBk_nn : 0 ≤ Bk := sq_nonneg _
  have hAk_le1 : Ak ≤ 1 := by nlinarith [norm_nonneg ψk]
  have hγ_nn : 0 ≤ γ := sq_nonneg _
  by_cases hhalf : 1 / 2 < γ
  · nlinarith [sq_nonneg ‖inner ℂ ψ₀ (((1 - (2 : ℂ) • P) : Matrix ι ι ℂ).toEuclideanLin ψk)‖,
      Real.sqrt_nonneg (γ * Bk)]
  · push Not at hhalf
    have h12_nn : 0 ≤ 1 - 2 * γ := by linarith
    have hP_inner : ∀ v : EuclideanSpace ℂ ι,
        inner ℂ ψ₀ (P.toEuclideanLin v) = inner ℂ (P.toEuclideanLin ψ₀) (P.toEuclideanLin v) := by
      intro v
      simp only [EuclideanSpace.inner_eq_star_dotProduct]
      rw [dotProduct_comm, dotProduct_comm (P.toEuclideanLin v).ofLp]
      change star ψ₀.ofLp ⬝ᵥ (P *ᵥ v.ofLp) = star (P *ᵥ ψ₀.ofLp) ⬝ᵥ (P *ᵥ v.ofLp)
      symm
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hH.eq, hP,
        Matrix.dotProduct_mulVec]
    have hlin : ((1 - (2 : ℂ) • P) : Matrix ι ι ℂ).toEuclideanLin ψk =
        ψk - (2 : ℂ) • P.toEuclideanLin ψk := by
      ext i
      change ((1 - (2 : ℂ) • P) *ᵥ ψk.ofLp) i = ψk.ofLp i - 2 * (P *ᵥ ψk.ofLp) i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp
    have hinner_val :
        inner ℂ ψ₀ (((1 - (2 : ℂ) • P) : Matrix ι ι ℂ).toEuclideanLin ψk) =
          c * ((1 - 2 * γ : ℝ) : ℂ) -
            (2 : ℂ) * inner ℂ (P.toEuclideanLin ψ₀) (P.toEuclideanLin w) := by
      rw [hlin, inner_sub_right, inner_smul_right, hP_inner]
      have hPψk : inner ℂ (P.toEuclideanLin ψ₀) (P.toEuclideanLin ψk) =
          c * ((γ : ℝ) : ℂ) + inner ℂ (P.toEuclideanLin ψ₀) (P.toEuclideanLin w) := by
        conv_lhs => rw [hψk_decomp]
        rw [map_add, map_smul, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
        dsimp only [γ]
        rw [Complex.ofReal_pow]
        rfl
      rw [hPψk]
      change c - (2 : ℂ) * (c * ((γ : ℝ) : ℂ) +
        inner ℂ (P.toEuclideanLin ψ₀) (P.toEuclideanLin w)) = _
      push_cast; ring
    have hcross : ‖inner ℂ (P.toEuclideanLin ψ₀) (P.toEuclideanLin w)‖ ≤ Real.sqrt (γ * Bk) := by
      have h1 := norm_inner_le_norm (𝕜 := ℂ) (P.toEuclideanLin ψ₀) (P.toEuclideanLin w)
      have h2 := norm_proj_le hH hP w
      have h3 : ‖P.toEuclideanLin ψ₀‖ * ‖w‖ = Real.sqrt (γ * Bk) := by
        rw [Real.sqrt_mul hγ_nn, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      nlinarith [norm_nonneg (P.toEuclideanLin ψ₀)]
    set r : ℝ := (1 - 2 * γ) * ‖c‖
    set s : ℝ := 2 * Real.sqrt (γ * Bk)
    have hr_nn : 0 ≤ r := mul_nonneg h12_nn (norm_nonneg c)
    have hs_nn : 0 ≤ s := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hlower : r - s ≤ ‖inner ℂ ψ₀ (((1 - (2 : ℂ) • P) : Matrix ι ι ℂ).toEuclideanLin ψk)‖ := by
      rw [hinner_val]
      have htri := norm_sub_norm_le (c * ((1 - 2 * γ : ℝ) : ℂ))
        ((2 : ℂ) * inner ℂ (P.toEuclideanLin ψ₀) (P.toEuclideanLin w))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h12_nn, norm_mul,
        Complex.norm_ofNat] at htri
      dsimp only [r, s]
      linarith
    have hsq1 : max 0 (r - s) ^ 2 ≤ Ak' := by
      dsimp only [Ak']
      simpa only [sq] using mul_self_le_mul_self (le_max_left _ _) (max_le (norm_nonneg _) hlower)
    have hsq2 := sq_max_zero_sub_ge hr_nn hs_nn
    have hc_le1 : ‖c‖ ≤ 1 := by nlinarith [norm_nonneg c]
    have h12_le1 : 1 - 2 * γ ≤ 1 := by linarith
    have hr_le1 : r ≤ 1 := by nlinarith
    have hr_sq : r ^ 2 = (1 - 2 * γ) ^ 2 * Ak := by dsimp only [r, Ak]; ring
    nlinarith [sq_nonneg γ]

/-- **Claim 8 (`clm:ABbound`, pseudo-classical case, `main.tex:637-644, 678-717`)**:
If step `t ∈ T_c`, there exists `z ∈ [0, B^{(t)}]` such that
`A^{(t+1)} ≥ A^{(t)} - 2/n - 2 √(z/n)` and `B^{(t+1)} ≤ B^{(t)} - z + 1/n`. -/
theorem progAB_step_pseudoClassical (hn : 0 < n) (alg : HybridAlgorithm n 𝒜)
    (t : ℕ) (ht : t + 1 ≤ alg.numQueries)
    (hc : alg.isClassical ⟨t, Nat.lt_of_succ_le ht⟩ = true) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ progB alg t (Nat.le_of_succ_le ht) ∧
      progA alg t (Nat.le_of_succ_le ht) - 2 / (n : ℝ) - 2 * Real.sqrt (z / (n : ℝ)) ≤
        progA alg (t + 1) ht ∧
      progB alg (t + 1) ht ≤ progB alg t (Nat.le_of_succ_le ht) - z + 1 / (n : ℝ) := by
  have ht' : t < alg.numQueries := Nat.lt_of_succ_le ht
  have ht0 : t ≤ alg.numQueries := Nat.le_of_succ_le ht
  set ψ₀ := alg.psiZero t ht0
  have hψ₀ : ‖ψ₀‖ = 1 := alg.norm_psiZero t ht0
  have hstep_k : ∀ k : Fin n,
      ∃ zNormSq : ℝ, 0 ≤ zNormSq ∧ zNormSq ≤ progBk alg k t ht0 ∧
        progAk alg k t ht0 - 2 * ‖(indexProj k).toEuclideanLin ψ₀‖ ^ 2 -
          2 * Real.sqrt (‖(indexProj k).toEuclideanLin ψ₀‖ ^ 2 *
            (progBk alg k t ht0 - zNormSq)) ≤ progAk alg k (t + 1) ht ∧
        progBk alg k (t + 1) ht ≤ ‖(indexProj k).toEuclideanLin ψ₀‖ ^ 2 + zNormSq := by
    intro k
    set ψk := alg.psiMarked k t ht0
    have haux := progABk_step_pseudoClassical_aux (indexProj_isHermitian k) (indexProj_mul_self k)
      hψ₀ (alg.norm_psiMarked_le_one k t ht0)
    have hAk_eq : progAk alg k t ht0 = ‖inner ℂ ψ₀ ψk‖ ^ 2 := progAk_eq_norm_inner_sq alg k t ht0
    have hBk_eq : progBk alg k t ht0 = ‖ψk - (inner ℂ ψ₀ ψk) • ψ₀‖ ^ 2 :=
      progBk_eq_norm_sub_sq alg k t ht0
    have hinner' :
        inner ℂ (alg.psiZero (t + 1) ht) (alg.psiMarked k (t + 1) ht) =
          inner ℂ ψ₀ (((1 - indexProj k) : Matrix _ _ ℂ).toEuclideanLin ψk) := by
      rw [alg.psiZero_eq_domPure, alg.psiMarked_eq_domPure,
        alg.domPure_succ_classical (zeroInput n) t ht hc,
        alg.domPure_succ_classical (marked k) t ht hc,
        inner_unitary_toEuclideanLin (alg.unitary_mem ⟨t, ht'⟩),
        HybridAlgorithm.inner_castState, ← alg.psiZero_eq_domPure, ← alg.psiMarked_eq_domPure]
      have hfac :
          (liftedPseudoClassicalKraus (marked k) false).toEuclideanLin ψk =
          (liftedPseudoClassicalKraus (zeroInput n) false).toEuclideanLin
            (((1 - indexProj k) : Matrix _ _ ℂ).toEuclideanLin ψk) := by
        ext p
        change (liftedPseudoClassicalKraus (marked k) false *ᵥ ψk.ofLp) p =
          (liftedPseudoClassicalKraus (zeroInput n) false *ᵥ ((1 - indexProj k) *ᵥ ψk.ofLp)) p
        rw [Matrix.mulVec_mulVec, liftedPseudoClassicalKraus_marked_eq]
      rw [hfac, inner_liftedPseudoClassicalKraus_zero]
    have hnorm' :
        ‖alg.psiMarked k (t + 1) ht‖ =
          ‖((1 - indexProj k) : Matrix _ _ ℂ).toEuclideanLin ψk‖ := by
      rw [alg.psiMarked_eq_domPure, alg.domPure_succ_classical (marked k) t ht hc,
        norm_unitary_toEuclideanLin (alg.unitary_mem ⟨t, ht'⟩),
        HybridAlgorithm.norm_castState, ← alg.psiMarked_eq_domPure]
      have hfac :
          (liftedPseudoClassicalKraus (marked k) false).toEuclideanLin ψk =
          (liftedPseudoClassicalKraus (zeroInput n) false).toEuclideanLin
            (((1 - indexProj k) : Matrix _ _ ℂ).toEuclideanLin ψk) := by
        ext p
        change (liftedPseudoClassicalKraus (marked k) false *ᵥ ψk.ofLp) p =
          (liftedPseudoClassicalKraus (zeroInput n) false *ᵥ ((1 - indexProj k) *ᵥ ψk.ofLp)) p
        rw [Matrix.mulVec_mulVec, liftedPseudoClassicalKraus_marked_eq]
      rw [hfac, norm_liftedPseudoClassicalKraus_zero]
    have hAk'_eq : progAk alg k (t + 1) ht =
        ‖inner ℂ ψ₀ (((1 - indexProj k) : Matrix _ _ ℂ).toEuclideanLin ψk)‖ ^ 2 := by
      rw [progAk_eq_norm_inner_sq, hinner']
    have hBk'_eq : progBk alg k (t + 1) ht =
        ‖((1 - indexProj k) : Matrix _ _ ℂ).toEuclideanLin ψk‖ ^ 2 - progAk alg k (t + 1) ht := by
      have hsum := progAk_add_progBk alg k (t + 1) ht
      rw [hnorm'] at hsum
      linarith
    obtain ⟨zNormSq, hz0, hzB, hA, hB⟩ := haux
    refine ⟨zNormSq, hz0, ?_, ?_, ?_⟩
    · rwa [hBk_eq]
    · rw [hAk_eq, hBk_eq, hAk'_eq]; exact hA
    · rw [hBk'_eq, hAk'_eq]; exact hB
  choose ζSq hζ0 hζB hAk_step hBk_step using hstep_k
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let z : ℝ := progB alg t ht0 - (∑ k : Fin n, ζSq k) / (n : ℝ)
  have hz_eq : z = (∑ k : Fin n, (progBk alg k t ht0 - ζSq k)) / (n : ℝ) := by
    dsimp only [z]; unfold progB; rw [Finset.sum_sub_distrib, sub_div]
  have hz_nn : 0 ≤ z := by
    rw [hz_eq]
    exact div_nonneg (Finset.sum_nonneg fun k _ ↦ by linarith [hζB k]) hn_pos.le
  have hz_le_B : z ≤ progB alg t ht0 := by
    dsimp only [z]
    have hnn : 0 ≤ (∑ k : Fin n, ζSq k) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun k _ ↦ hζ0 k) hn_pos.le
    linarith
  have hsum_γ : ∑ k : Fin n, ‖(indexProj k).toEuclideanLin ψ₀‖ ^ 2 = 1 := by
    rw [sum_norm_sq_indexProj, hψ₀, one_pow]
  refine ⟨z, hz_nn, hz_le_B, ?_, ?_⟩
  · have hsum_A := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hAk_step k
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_γ, mul_one] at hsum_A
    have hcs := sum_sqrt_mul_le (Finset.univ : Finset (Fin n))
      (a := fun k ↦ ‖(indexProj k).toEuclideanLin ψ₀‖ ^ 2)
      (b := fun k ↦ progBk alg k t ht0 - ζSq k)
      (fun _ _ ↦ sq_nonneg _) (fun k _ ↦ by linarith [hζB k])
    rw [hsum_γ, Real.sqrt_one, one_mul] at hcs
    have hsum_z : ∑ k : Fin n, (progBk alg k t ht0 - ζSq k) = (n : ℝ) * z := by
      rw [hz_eq, mul_div_cancel₀ _ hn_pos.ne']
    rw [hsum_z] at hcs
    have hdiv :
        (∑ k : Fin n, progAk alg k t ht0 - 2 - 2 * Real.sqrt ((n : ℝ) * z)) / (n : ℝ) ≤
          progA alg (t + 1) ht := by
      unfold progA
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hrew : Real.sqrt ((n : ℝ) * z) / (n : ℝ) = Real.sqrt (z / (n : ℝ)) := by
      rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div hz_nn]
      have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      field_simp [hn_pos.ne', hrt_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]
      ring
    unfold progA at hdiv ⊢
    have hsplit :
        (∑ k : Fin n, progAk alg k t ht0 - 2 - 2 * Real.sqrt ((n : ℝ) * z)) / (n : ℝ) =
          (∑ k : Fin n, progAk alg k t ht0) / (n : ℝ) - 2 / (n : ℝ) -
            2 * Real.sqrt (z / (n : ℝ)) := by
      rw [sub_div, sub_div, mul_div_assoc, hrew]
    linarith
  · have hsum_B := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hBk_step k
    rw [Finset.sum_add_distrib, hsum_γ] at hsum_B
    have hdiv := div_le_div_of_nonneg_right hsum_B hn_pos.le
    rw [add_div] at hdiv
    dsimp only [z]
    unfold progB
    linarith

/-- **Claim 8 (`clm:ABbound`, quantum case, `main.tex:645-651, 721-740`)**:
If step `t ∈ T_q`, then `A^{(t+1)} ≥ A^{(t)} - 4/n - 4 √(B^{(t)}/n)` and
`B^{(t+1)} ≤ B^{(t)} + 4/n + 4 √(B^{(t)}/n)`. -/
theorem progAB_step_quantum (hn : 0 < n) (alg : HybridAlgorithm n 𝒜)
    (t : ℕ) (ht : t + 1 ≤ alg.numQueries)
    (hq : alg.isClassical ⟨t, Nat.lt_of_succ_le ht⟩ = false) :
    progA alg t (Nat.le_of_succ_le ht) - 4 / (n : ℝ) -
        4 * Real.sqrt (progB alg t (Nat.le_of_succ_le ht) / (n : ℝ)) ≤
      progA alg (t + 1) ht ∧
    progB alg (t + 1) ht ≤
      progB alg t (Nat.le_of_succ_le ht) + 4 / (n : ℝ) +
        4 * Real.sqrt (progB alg t (Nat.le_of_succ_le ht) / (n : ℝ)) := by
  have ht' : t < alg.numQueries := Nat.lt_of_succ_le ht
  have ht0 : t ≤ alg.numQueries := Nat.le_of_succ_le ht
  set ψ₀ := alg.psiZero t ht0
  set q := alg.targetQubit ⟨t, ht'⟩ hq
  have hψ₀ : ‖ψ₀‖ = 1 := alg.norm_psiZero t ht0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnorm_eq : ∀ k : Fin n,
      ‖alg.psiMarked k (t + 1) ht‖ = ‖alg.psiMarked k t ht0‖ := by
    intro k
    rw [alg.psiMarked_eq_domPure, alg.domPure_succ_quantum (marked k) t ht hq,
      norm_unitary_toEuclideanLin (alg.unitary_mem ⟨t, ht'⟩),
      HybridAlgorithm.norm_castState,
      norm_unitary_toEuclideanLin (liftedQuantumOracleMatrix_mem_unitaryGroup _ _),
      ← alg.psiMarked_eq_domPure]
  have hsum_conserved :
      progA alg (t + 1) ht + progB alg (t + 1) ht = progA alg t ht0 + progB alg t ht0 := by
    unfold progA progB
    rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [progAk_add_progBk, progAk_add_progBk, hnorm_eq k]
  have hA_step :
      progA alg t ht0 - 4 / (n : ℝ) - 4 * Real.sqrt (progB alg t ht0 / (n : ℝ)) ≤
        progA alg (t + 1) ht := by
    have hk_step : ∀ k : Fin n,
        progAk alg k t ht0 - 4 * ‖(liftedQuantumProj k q).toEuclideanLin ψ₀‖ ^ 2 -
          4 * Real.sqrt (‖(liftedQuantumProj k q).toEuclideanLin ψ₀‖ ^ 2 *
            progBk alg k t ht0) ≤ progAk alg k (t + 1) ht := by
      intro k
      set ψk := alg.psiMarked k t ht0
      have haux := progAk_step_quantum_aux (liftedQuantumProj_isHermitian k q)
        (liftedQuantumProj_mul_self k q) hψ₀ (alg.norm_psiMarked_le_one k t ht0)
      have hinner' :
          inner ℂ (alg.psiZero (t + 1) ht) (alg.psiMarked k (t + 1) ht) =
            inner ℂ ψ₀ (((1 - (2 : ℂ) • liftedQuantumProj k q) : Matrix _ _ ℂ).toEuclideanLin
              ψk) := by
        rw [alg.psiZero_eq_domPure, alg.psiMarked_eq_domPure,
          alg.domPure_succ_quantum (zeroInput n) t ht hq,
          alg.domPure_succ_quantum (marked k) t ht hq,
          inner_unitary_toEuclideanLin (alg.unitary_mem ⟨t, ht'⟩),
          HybridAlgorithm.inner_castState, liftedQuantumOracleMatrix_zero,
          liftedQuantumOracleMatrix_marked_eq, ← alg.psiZero_eq_domPure,
          ← alg.psiMarked_eq_domPure]
        congr 1
        ext p
        change (1 *ᵥ ψ₀.ofLp) p = ψ₀.ofLp p
        rw [Matrix.one_mulVec]
      rw [progAk_eq_norm_inner_sq, progAk_eq_norm_inner_sq, progBk_eq_norm_sub_sq, hinner']
      exact haux
    have hsum_A := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hk_step k
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      at hsum_A
    have hsum_γ : ∑ k : Fin n, ‖(liftedQuantumProj k q).toEuclideanLin ψ₀‖ ^ 2 ≤ 1 := by
      calc
        ∑ k : Fin n, ‖(liftedQuantumProj k q).toEuclideanLin ψ₀‖ ^ 2
            ≤ ‖ψ₀‖ ^ 2 := sum_norm_sq_liftedQuantumProj_le q ψ₀
        _ = 1 := by rw [hψ₀, one_pow]
    have hcs := sum_sqrt_mul_le (Finset.univ : Finset (Fin n))
      (a := fun k ↦ ‖(liftedQuantumProj k q).toEuclideanLin ψ₀‖ ^ 2)
      (b := fun k ↦ progBk alg k t ht0)
      (fun _ _ ↦ sq_nonneg _) (fun k _ ↦ progBk_nonneg alg k t ht0)
    have hsqrt_γ :
        Real.sqrt (∑ k : Fin n, ‖(liftedQuantumProj k q).toEuclideanLin ψ₀‖ ^ 2) ≤ 1 := by
      calc Real.sqrt _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsum_γ
        _ = 1 := Real.sqrt_one
    have hsum_B : ∑ k : Fin n, progBk alg k t ht0 = (n : ℝ) * progB alg t ht0 := by
      unfold progB; exact (mul_div_cancel₀ _ hn_pos.ne').symm
    rw [hsum_B] at hcs
    have hcs1 :
        ∑ k : Fin n, Real.sqrt (‖(liftedQuantumProj k q).toEuclideanLin ψ₀‖ ^ 2 *
          progBk alg k t ht0) ≤ Real.sqrt ((n : ℝ) * progB alg t ht0) := by
      nlinarith [Real.sqrt_nonneg ((n : ℝ) * progB alg t ht0)]
    have hdiv :
        (∑ k : Fin n, progAk alg k t ht0 - 4 -
            4 * Real.sqrt ((n : ℝ) * progB alg t ht0)) / (n : ℝ) ≤
          progA alg (t + 1) ht := by
      unfold progA
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hrew : Real.sqrt ((n : ℝ) * progB alg t ht0) / (n : ℝ) =
        Real.sqrt (progB alg t ht0 / (n : ℝ)) := by
      rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div (progB_nonneg alg t ht0)]
      have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      field_simp [hn_pos.ne', hrt_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]
      ring
    unfold progA at hdiv ⊢
    have hsplit :
        (∑ k : Fin n, progAk alg k t ht0 - 4 -
            4 * Real.sqrt ((n : ℝ) * progB alg t ht0)) / (n : ℝ) =
          (∑ k : Fin n, progAk alg k t ht0) / (n : ℝ) - 4 / (n : ℝ) -
            4 * Real.sqrt (progB alg t ht0 / (n : ℝ)) := by
      rw [sub_div, sub_div, mul_div_assoc, hrew]
    linarith
  exact ⟨hA_step, by linarith⟩

end Papers.arxiv_2202_11443
