module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iyanuoluwa Emiola, "Q-linear Convergence of
   Distributed Optimization with Barzilai-Borwein Step Sizes", arXiv:2206.09285v1,
   https://arxiv.org/abs/2206.09285. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.DistributedGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2206_09285.DistributedBB

import PaperLib.Optimization.FirstOrder.BarzilaiBorwein
import PaperLib.Optimization.FirstOrder.HeavyBall
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Papers.arxiv_2206_09285.CentralizedBB

/-!
# Quadratic Simulation Formulations & Witnesses (arXiv:2206.09285v1, Section 7)

Formalization under standard Lean axioms of the centralized least-squares objective and
separable distributed quadratic objective from Section 7 of Emiola (2022), `arXiv:2206.09285v1`,
together with exact Fréchet gradients, strong convexity and Lipschitz-gradient bounds, the
exact global minimizer formula, a concrete heterogeneous two-agent `EuclideanSpace ℝ (Fin 2)`
witness, and a non-degenerate exact-collapse witness with `G > 0` and non-zero initial error.

## Main declarations

- **Centralized least-squares**: `centralizedLeastSquaresObj`,
  `hasFDerivAt_centralizedLeastSquaresObj`, `hasGradientAt_centralizedLeastSquaresObj`,
  `strongConvexOn_centralizedLeastSquaresObj`, `hasLipschitzGrad_centralizedLeastSquaresObj`,
  `exists_strongConvexOn_hasLipschitzGrad_centralizedLeastSquaresObj`.
- **Separable distributed quadratic**: `distQuadraticLocalObj`, `distQuadraticObj`,
  `hasFDerivAt_distQuadraticLocalObj`, `hasGradientAt_distQuadraticLocalObj`,
  `hasFDerivAt_distQuadraticObj`, `hasGradientAt_distQuadraticObj`,
  `strongConvexOn_distQuadraticLocalObj`, `hasLipschitzGrad_distQuadraticLocalObj`,
  `isMinOn_distQuadraticObj_iff`.
- **Two-agent witnesses**: `distributed_bb_nonvacuity_witness`,
  `distributed_exact_collapse_nonvacuity_witness`.

## Source correspondence

- Equation `(24)`: `centralizedLeastSquaresObj`,
  `hasFDerivAt_centralizedLeastSquaresObj`, `hasGradientAt_centralizedLeastSquaresObj`,
  `strongConvexOn_centralizedLeastSquaresObj`, `hasLipschitzGrad_centralizedLeastSquaresObj`.
- Equations `(25)–(27)`: `distQuadraticLocalObj`, `distQuadraticObj`,
  `hasFDerivAt_distQuadraticLocalObj`, `hasGradientAt_distQuadraticLocalObj`,
  `hasFDerivAt_distQuadraticObj`, `hasGradientAt_distQuadraticObj`,
  `strongConvexOn_distQuadraticLocalObj`, `hasLipschitzGrad_distQuadraticLocalObj`,
  `isMinOn_distQuadraticObj_iff`, `distributed_bb_nonvacuity_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09285

open Filter Finset Matrix Optimization Set TauCeti
open scoped InnerProductSpace MatrixOrder RealInnerProductSpace

section QuadraticSimulation

/-- Centralized linear least-squares objective `f(x) = ‖A x - b‖₂^2` on
`EuclideanSpace ℝ (Fin p)`. -/
@[nolint defsWithUnderscore]
def centralizedLeastSquaresObj {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (b x : EuclideanSpace ℝ (Fin p)) : ℝ := ‖A.toEuclideanLin x - b‖ ^ 2

/-- Definitional unfolding of `centralizedLeastSquaresObj`. -/
theorem centralizedLeastSquaresObj_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (b x : EuclideanSpace ℝ (Fin p)) :
    centralizedLeastSquaresObj A b x = ‖A.toEuclideanLin x - b‖ ^ 2 := by rfl

private lemma inner_toEuclideanLin_eq_transpose {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪Aᵀ.toEuclideanLin u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma inner_toEuclideanLin_eq_dotProduct {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) :
    ⟪u, M.toEuclideanLin u⟫_ℝ = star u.ofLp ⬝ᵥ M *ᵥ u.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, star_trivial,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma toEuclideanLin_smul {p : ℕ} (c : ℝ) (M : Matrix (Fin p) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : (c • M).toEuclideanLin x = c • M.toEuclideanLin x :=
  LinearMap.congr_fun (map_smul (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin p) (n := Fin p)) c M) x

private lemma innerSL_eval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z w : E) : (innerSL ℝ z) w = ⟪z, w⟫_ℝ := by simp

private lemma hasGradientAt_of_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g x : E}
    (h : HasFDerivAt f (innerSL ℝ g) x) : HasGradientAt f g x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  rwa [show innerSL ℝ g = InnerProductSpace.toDual ℝ E g from by ext v; simp] at h

/-- Exact Fréchet derivative of `centralizedLeastSquaresObj A b`: `2 • Aᵀ (A x - b)`. -/
theorem hasFDerivAt_centralizedLeastSquaresObj {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (b x : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (centralizedLeastSquaresObj A b)
      (innerSL ℝ (2 • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b))) x := by
  let Aclm := A.toEuclideanLin.toContinuousLinearMap
  have h2 := (hasStrictFDerivAt_norm_sq (Aclm x - b)).hasFDerivAt.comp x
    (Aclm.hasFDerivAt.sub_const b)
  refine h2.congr_fderiv ?_; ext v
  have hL : ((2 • innerSL ℝ (Aclm x - b)) ∘SL Aclm) v =
      (2 : ℝ) * ⟪A.toEuclideanLin x - b, A.toEuclideanLin v⟫_ℝ := by
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_eval,
      ← Nat.cast_smul_eq_nsmul ℝ 2, smul_eq_mul, Nat.cast_ofNat]; rfl
  have hR : (innerSL ℝ (2 • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b))) v =
      (2 : ℝ) * ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin x - b), v⟫_ℝ := by
    simp only [innerSL_eval, ← Nat.cast_smul_eq_nsmul ℝ 2, real_inner_smul_left, Nat.cast_ofNat]
  rw [hL, hR, inner_toEuclideanLin_eq_transpose]

/-- Exact Fréchet gradient of `centralizedLeastSquaresObj A b`: `∇f(x) = 2 • Aᵀ (A x - b)`. -/
theorem hasGradientAt_centralizedLeastSquaresObj {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (b x : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (centralizedLeastSquaresObj A b)
      (2 • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b)) x :=
  hasGradientAt_of_innerSL (hasFDerivAt_centralizedLeastSquaresObj A b x)

/-- Strong convexity of `centralizedLeastSquaresObj A b` when `μ₀ • 1 ≤ A` (`0 ≤ μ₀`),
with parameter `2 * μ₀ ^ 2`. -/
theorem strongConvexOn_centralizedLeastSquaresObj {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀)
    (hμA : μ₀ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ A) (b : EuclideanSpace ℝ (Fin p)) :
    StrongConvexOn Set.univ (2 * μ₀ ^ 2) (centralizedLeastSquaresObj A b) := by
  have hnorm_lb : ∀ u : EuclideanSpace ℝ (Fin p), μ₀ ^ 2 * ‖u‖ ^ 2 ≤ ‖A.toEuclideanLin u‖ ^ 2 := by
    intro u; by_cases hu : u = 0
    · subst hu; simp
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
      have hnn : 0 ≤ ⟪u, (A - μ₀ • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin u⟫_ℝ := by
        rw [inner_toEuclideanLin_eq_dotProduct]
        exact (Matrix.le_iff.mp hμA).dotProduct_mulVec_nonneg u.ofLp
      have h1 : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin u = u := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1,
        inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hnn
      have hmul : ‖u‖ * (μ₀ * ‖u‖) ≤ ‖u‖ * ‖A.toEuclideanLin u‖ := by
        calc ‖u‖ * (μ₀ * ‖u‖) = μ₀ * ‖u‖ ^ 2 := by ring
          _ ≤ ⟪u, A.toEuclideanLin u⟫_ℝ := by linarith
          _ ≤ ‖u‖ * ‖A.toEuclideanLin u‖ := real_inner_le_norm u (A.toEuclideanLin u)
      simpa [mul_pow] using
        pow_le_pow_left₀ (mul_nonneg hμ₀ hu_pos.le) (le_of_mul_le_mul_left hmul hu_pos) 2
  rw [strongConvexOn_iff_convex]; refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  obtain rfl : c = 1 - a := by linarith
  have hsub : A.toEuclideanLin (a • x + (1 - a) • y) - b =
      a • (A.toEuclideanLin x - b) + (1 - a) • (A.toEuclideanLin y - b) := by
    simp only [map_add, map_smul]
    rw [show b = (a + (1 - a)) • b by rw [hac, one_smul]]; module
  have hdiff : (A.toEuclideanLin x - b) - (A.toEuclideanLin y - b) = A.toEuclideanLin (x - y) := by
    rw [map_sub]; abel
  have hexp : a * (‖A.toEuclideanLin x - b‖ ^ 2 - (2 * μ₀ ^ 2) / 2 * ‖x‖ ^ 2) +
        (1 - a) * (‖A.toEuclideanLin y - b‖ ^ 2 - (2 * μ₀ ^ 2) / 2 * ‖y‖ ^ 2) -
        (‖A.toEuclideanLin (a • x + (1 - a) • y) - b‖ ^ 2 -
          (2 * μ₀ ^ 2) / 2 * ‖a • x + (1 - a) • y‖ ^ 2) =
      a * (1 - a) * (‖A.toEuclideanLin (x - y)‖ ^ 2 - μ₀ ^ 2 * ‖x - y‖ ^ 2) := by
    rw [hsub, ← hdiff, norm_add_sq_real, norm_add_sq_real,
      norm_sub_sq_real (A.toEuclideanLin x - b), norm_sub_sq_real x y]
    simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
      abs_of_nonneg ha, abs_of_nonneg hc]; ring
  have hge : 0 ≤ a * (1 - a) * (‖A.toEuclideanLin (x - y)‖ ^ 2 - μ₀ ^ 2 * ‖x - y‖ ^ 2) :=
    mul_nonneg (mul_nonneg ha hc) (sub_nonneg.2 (hnorm_lb (x - y)))
  simp only [centralizedLeastSquaresObj_def, smul_eq_mul]; linarith

/-- Lipschitz-gradient smoothness of `centralizedLeastSquaresObj A b` when `A.PosDef` and
`A ≤ L₀ • 1` (`0 ≤ L₀`), with parameter `2 * L₀ ^ 2`. -/
theorem hasLipschitzGrad_centralizedLeastSquaresObj {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) {L₀ : ℝ} (hL₀ : 0 ≤ L₀)
    (hAL : A ≤ L₀ • (1 : Matrix (Fin p) (Fin p) ℝ)) (b : EuclideanSpace ℝ (Fin p)) :
    TauCeti.HasLipschitzGrad (2 * L₀ ^ 2) (centralizedLeastSquaresObj A b)
      (fun x ↦ 2 • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b)) := by
  refine ⟨by positivity, fun x ↦ hasFDerivAt_centralizedLeastSquaresObj A b x, fun x y ↦ ?_⟩
  have hnormA : ∀ u : EuclideanSpace ℝ (Fin p), ‖A.toEuclideanLin u‖ ≤ L₀ * ‖u‖ := fun u ↦ by
    simpa only [map_zero, sub_zero] using
      (Optimization.hasLipschitzGrad_quadObj hL₀ hA.posSemidef hAL 0).2.2 u 0
  have hsymm : Aᵀ = A := hA.isHermitian.isSymm.eq
  rw [show 2 • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b) -
      2 • Aᵀ.toEuclideanLin (A.toEuclideanLin y - b) =
      2 • A.toEuclideanLin (A.toEuclideanLin (x - y)) by
    rw [hsymm, ← smul_sub, ← map_sub, show (A.toEuclideanLin x - b) - (A.toEuclideanLin y - b) =
      A.toEuclideanLin (x - y) by rw [map_sub]; abel],
    ← Nat.cast_smul_eq_nsmul ℝ 2, norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc 2 * ‖A.toEuclideanLin (A.toEuclideanLin (x - y))‖
      ≤ 2 * (L₀ * ‖A.toEuclideanLin (x - y)‖) := mul_le_mul_of_nonneg_left (hnormA _) (by norm_num)
    _ ≤ 2 * (L₀ * (L₀ * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hnormA _) hL₀) (by norm_num)
    _ = 2 * L₀ ^ 2 * ‖x - y‖ := by ring

/-- Spectral existence of positive strong-convexity and Lipschitz-gradient constants for
`centralizedLeastSquaresObj A b` whenever `A.PosDef`. -/
theorem exists_strongConvexOn_hasLipschitzGrad_centralizedLeastSquaresObj {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin p)) :
    ∃ μ L : ℝ, 0 < μ ∧ μ ≤ L ∧
      StrongConvexOn Set.univ μ (centralizedLeastSquaresObj A b) ∧
      TauCeti.HasLipschitzGrad L (centralizedLeastSquaresObj A b)
        (fun x ↦ 2 • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b)) := by
  by_cases hp : p = 0
  · subst hp
    have h0 : ∀ M : Matrix (Fin 0) (Fin 0) ℝ, M.PosSemidef := fun M ↦
      ⟨by ext i; exact Fin.elim0 i, fun x ↦ by
        have hx : x = 0 := by ext i; exact Fin.elim0 i
        subst hx; simp⟩
    exact ⟨2, 2, by norm_num, le_rfl,
      by simpa [show (2 : ℝ) * 1 ^ 2 = 2 by norm_num] using
        strongConvexOn_centralizedLeastSquaresObj zero_le_one (Matrix.le_iff.2 (h0 _)) b,
      by simpa [show (2 : ℝ) * 1 ^ 2 = 2 by norm_num] using
        hasLipschitzGrad_centralizedLeastSquaresObj hA zero_le_one (Matrix.le_iff.2 (h0 _)) b⟩
  · have i₀ : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
    have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨i₀, mem_univ _⟩
    let eb := hA.isHermitian.eigenvectorBasis
    let ev := hA.isHermitian.eigenvalues
    let μ₀ := Finset.univ.inf' hne ev
    let L₀ := Finset.univ.sup' hne ev
    have hμ₀ : 0 < μ₀ := (Finset.lt_inf'_iff hne).2 fun i _ ↦ hA.eigenvalues_pos i
    have hμL : μ₀ ≤ L₀ := (Finset.inf'_le ev (mem_univ i₀)).trans (Finset.le_sup' ev (mem_univ i₀))
    have heb_eig : ∀ j : Fin p, A.toEuclideanLin (eb j) = ev j • eb j := fun j ↦ by
      ext r; simpa using congr_fun (hA.isHermitian.mulVec_eigenvectorBasis j) r
    have hquad_eq : ∀ u : EuclideanSpace ℝ (Fin p),
        ⟪u, A.toEuclideanLin u⟫_ℝ = ∑ i : Fin p, ev i * (eb.repr u i) ^ 2 := fun u ↦ by
      have hu : u = ∑ i : Fin p, eb.repr u i • eb i := (eb.sum_repr u).symm
      have hAu : A.toEuclideanLin u = ∑ i : Fin p, (eb.repr u i * ev i) • eb i := by
        conv_lhs => rw [hu]
        simp only [map_sum, map_smul, heb_eig, smul_smul]
      calc ⟪u, A.toEuclideanLin u⟫_ℝ
          = ⟪∑ i : Fin p, eb.repr u i • eb i, ∑ j : Fin p, (eb.repr u j * ev j) • eb j⟫_ℝ := by
            rw [← hu, ← hAu]
        _ = ∑ i : Fin p, ev i * (eb.repr u i) ^ 2 := by
            simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
              orthonormal_iff_ite.mp eb.orthonormal, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hnorm_sq : ∀ u : EuclideanSpace ℝ (Fin p),
        ⟪u, u⟫_ℝ = ∑ i : Fin p, (eb.repr u i) ^ 2 := fun u ↦ by
      rw [real_inner_self_eq_norm_sq, ← eb.repr.norm_map u, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have h1u : ∀ u : EuclideanSpace ℝ (Fin p),
        (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin u = u := fun u ↦ by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hsymm_sub : ∀ c : ℝ, (A - c • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian := fun c ↦ by
      ext r s
      simp only [conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        star_trivial]
      rw [show A s r = A r s from hA.isHermitian.apply r s,
        show (1 : Matrix (Fin p) (Fin p) ℝ) s r = (1 : Matrix (Fin p) (Fin p) ℝ) r s by
          simp only [Matrix.one_apply, eq_comm]]
    have hlo : μ₀ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ A := by
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hsymm_sub μ₀, fun x ↦ ?_⟩
      let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
      rw [← inner_toEuclideanLin_eq_dotProduct]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1u,
        inner_sub_right, real_inner_smul_right, hquad_eq, hnorm_sq, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg fun i _ ↦
        by nlinarith [Finset.inf'_le ev (Finset.mem_univ i), sq_nonneg (eb.repr u i)]
    have hhi : A ≤ L₀ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by simpa using (hsymm_sub L₀).neg, fun x ↦ ?_⟩
      let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
      rw [← inner_toEuclideanLin_eq_dotProduct]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1u,
        inner_sub_right, real_inner_smul_right, hquad_eq, hnorm_sq, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg fun i _ ↦
        by nlinarith [Finset.le_sup' ev (Finset.mem_univ i), sq_nonneg (eb.repr u i)]
    exact ⟨2 * μ₀ ^ 2, 2 * L₀ ^ 2, by positivity, by nlinarith,
      strongConvexOn_centralizedLeastSquaresObj hμ₀.le hlo b,
      hasLipschitzGrad_centralizedLeastSquaresObj hA (hμ₀.le.trans hμL) hhi b⟩

/-- Separable agent-local quadratic objective `f_i(x) = (1 / 2) * (⟪x, A_i x⟫_ℝ + ⟪b_i, x⟫_ℝ)`. -/
@[nolint defsWithUnderscore]
def distQuadraticLocalObj {n p : ℕ} (A : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * (⟪x, (A i).toEuclideanLin x⟫_ℝ + ⟪b i, x⟫_ℝ)

/-- Definitional unfolding of `distQuadraticLocalObj`. -/
theorem distQuadraticLocalObj_def {n p : ℕ} (A : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    distQuadraticLocalObj A b i x =
      (1 / 2 : ℝ) * (⟪x, (A i).toEuclideanLin x⟫_ℝ + ⟪b i, x⟫_ℝ) := by rfl

/-- Separable distributed quadratic objective `f(x) = ∑ i, distQuadraticLocalObj A b i x`. -/
@[nolint defsWithUnderscore]
def distQuadraticObj {n p : ℕ} (A : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : Fin n, distQuadraticLocalObj A b i x

/-- Definitional unfolding of `distQuadraticObj`. -/
theorem distQuadraticObj_def {n p : ℕ} (A : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin p)) :
    distQuadraticObj A b x = ∑ i : Fin n, distQuadraticLocalObj A b i x := by rfl

private lemma inner_transpose_self {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ⟪x, Mᵀ.toEuclideanLin x⟫_ℝ = ⟪x, M.toEuclideanLin x⟫_ℝ :=
  (real_inner_comm (Mᵀ.toEuclideanLin x) x).trans (inner_toEuclideanLin_eq_transpose M x x).symm

private lemma distQuadraticLocalObj_eq_quadObj {n p : ℕ} (A : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    distQuadraticLocalObj A b i x =
      Optimization.quadObj ((1 / 2 : ℝ) • (A i + (A i)ᵀ)) (-(1 / 2 : ℝ) • b i) x := by
  simp only [distQuadraticLocalObj_def, Optimization.quadObj_def, map_smul, map_add,
    LinearMap.smul_apply, LinearMap.add_apply, inner_add_right, real_inner_smul_right,
    real_inner_smul_left, inner_transpose_self]
  ring

private lemma distQuadraticObj_eq_quadObj {n p : ℕ} (A : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin p)) :
    distQuadraticObj A b x = Optimization.quadObj
      ((1 / 2 : ℝ) • ∑ i : Fin n, (A i + (A i)ᵀ)) (-(1 / 2 : ℝ) • ∑ i : Fin n, b i) x := by
  have hsum : (∑ i : Fin n, (A i + (A i)ᵀ)).toEuclideanLin =
      ∑ i : Fin n, ((A i).toEuclideanLin + (A i)ᵀ.toEuclideanLin) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_add _ _ _
  have htr : ⟪x, (∑ i : Fin n, (A i + (A i)ᵀ)).toEuclideanLin x⟫_ℝ =
      2 * ∑ i : Fin n, ⟪x, (A i).toEuclideanLin x⟫_ℝ := by
    rw [hsum, LinearMap.sum_apply, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [LinearMap.add_apply, inner_add_right, inner_transpose_self]; ring
  rw [Optimization.quadObj_def, toEuclideanLin_smul, real_inner_smul_right, htr]
  simp only [distQuadraticObj_def, distQuadraticLocalObj_def, real_inner_smul_left,
    Finset.sum_add_distrib, sum_inner, ← Finset.mul_sum]
  ring

private lemma isHermitian_symm_add {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    ((1 / 2 : ℝ) • (M + Mᵀ)).IsHermitian := by
  ext i j; simp; ring

/-- Exact Fréchet derivative of `distQuadraticLocalObj A b i`:
`∇f_i(x) = (1 / 2) • ((A_i + A_iᵀ) x + b_i)`. -/
theorem hasFDerivAt_distQuadraticLocalObj {n p : ℕ} (A : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (distQuadraticLocalObj A b i)
      (innerSL ℝ ((1 / 2 : ℝ) • ((A i + (A i)ᵀ).toEuclideanLin x + b i))) x := by
  have hg := (Optimization.hasGradientAt_quadObj
    (isHermitian_symm_add (A i)) (-(1 / 2 : ℝ) • b i) x).hasFDerivAt
  rw [show distQuadraticLocalObj A b i =
      Optimization.quadObj ((1 / 2 : ℝ) • (A i + (A i)ᵀ)) (-(1 / 2 : ℝ) • b i) from
      funext (distQuadraticLocalObj_eq_quadObj A b i),
    show (1 / 2 : ℝ) • ((A i + (A i)ᵀ).toEuclideanLin x + b i) =
      ((1 / 2 : ℝ) • (A i + (A i)ᵀ)).toEuclideanLin x - (-(1 / 2 : ℝ) • b i) by
      rw [toEuclideanLin_smul, smul_add, neg_smul, sub_neg_eq_add]]
  rwa [show InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
      (((1 / 2 : ℝ) • (A i + (A i)ᵀ)).toEuclideanLin x - (-(1 / 2 : ℝ) • b i)) =
    innerSL ℝ (((1 / 2 : ℝ) • (A i + (A i)ᵀ)).toEuclideanLin x - (-(1 / 2 : ℝ) • b i)) from by
    ext v; simp] at hg

/-- Exact Fréchet gradient of `distQuadraticLocalObj A b i`. -/
theorem hasGradientAt_distQuadraticLocalObj {n p : ℕ} (A : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (distQuadraticLocalObj A b i)
      ((1 / 2 : ℝ) • ((A i + (A i)ᵀ).toEuclideanLin x + b i)) x :=
  hasGradientAt_of_innerSL (hasFDerivAt_distQuadraticLocalObj A b i x)

/-- Exact Fréchet derivative of `distQuadraticObj A b`:
`∇f(x) = (1 / 2) • ∑ i, ((A_i + A_iᵀ) x + b_i)`. -/
theorem hasFDerivAt_distQuadraticObj {n p : ℕ} (A : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (distQuadraticObj A b)
      (innerSL ℝ ((1 / 2 : ℝ) • ∑ i : Fin n, ((A i + (A i)ᵀ).toEuclideanLin x + b i))) x := by
  have hderiv := HasFDerivAt.fun_sum (u := Finset.univ)
    fun i _ ↦ hasFDerivAt_distQuadraticLocalObj A b i x
  rw [show (fun y ↦ ∑ i : Fin n, distQuadraticLocalObj A b i y) = distQuadraticObj A b from
    funext fun y ↦ (distQuadraticObj_def A b y).symm] at hderiv
  refine hderiv.congr_fderiv ?_; ext v
  simp only [sum_apply, innerSL_eval, real_inner_smul_left, ← Finset.mul_sum, sum_inner]

/-- Exact Fréchet gradient of `distQuadraticObj A b`. -/
theorem hasGradientAt_distQuadraticObj {n p : ℕ} (A : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (distQuadraticObj A b)
      ((1 / 2 : ℝ) • ∑ i : Fin n, ((A i + (A i)ᵀ).toEuclideanLin x + b i)) x :=
  hasGradientAt_of_innerSL (hasFDerivAt_distQuadraticObj A b x)

/-- Strong convexity of `distQuadraticLocalObj A b i` when `μ • 1 ≤ (1 / 2) • (A_i + A_iᵀ)`. -/
theorem strongConvexOn_distQuadraticLocalObj {n p : ℕ} {μ : ℝ}
    (A : Fin n → Matrix (Fin p) (Fin p) ℝ) (b : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n)
    (hμA : μ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ (1 / 2 : ℝ) • (A i + (A i)ᵀ)) :
    StrongConvexOn Set.univ μ (distQuadraticLocalObj A b i) := by
  rw [show distQuadraticLocalObj A b i =
    Optimization.quadObj ((1 / 2 : ℝ) • (A i + (A i)ᵀ)) (-(1 / 2 : ℝ) • b i) from
    funext (distQuadraticLocalObj_eq_quadObj A b i)]
  exact Optimization.strongConvexOn_quadObj hμA (-(1 / 2 : ℝ) • b i)

/-- Lipschitz-gradient smoothness of `distQuadraticLocalObj A b i`. -/
theorem hasLipschitzGrad_distQuadraticLocalObj {n p : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (A : Fin n → Matrix (Fin p) (Fin p) ℝ) (b : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n)
    (hpsd : ((1 / 2 : ℝ) • (A i + (A i)ᵀ)).PosSemidef)
    (hAL : (1 / 2 : ℝ) • (A i + (A i)ᵀ) ≤ L • (1 : Matrix (Fin p) (Fin p) ℝ)) :
    TauCeti.HasLipschitzGrad L (distQuadraticLocalObj A b i)
      (fun x ↦ (1 / 2 : ℝ) • ((A i + (A i)ᵀ).toEuclideanLin x + b i)) := by
  rw [show distQuadraticLocalObj A b i =
      Optimization.quadObj ((1 / 2 : ℝ) • (A i + (A i)ᵀ)) (-(1 / 2 : ℝ) • b i) from
      funext (distQuadraticLocalObj_eq_quadObj A b i),
    show (fun x : EuclideanSpace ℝ (Fin p) ↦
      (1 / 2 : ℝ) • ((A i + (A i)ᵀ).toEuclideanLin x + b i)) =
      fun x ↦ ((1 / 2 : ℝ) • (A i + (A i)ᵀ)).toEuclideanLin x - (-(1 / 2 : ℝ) • b i) by
      ext x; rw [toEuclideanLin_smul, smul_add, neg_smul, sub_neg_eq_add]]
  exact Optimization.hasLipschitzGrad_quadObj hL hpsd hAL (-(1 / 2 : ℝ) • b i)

/-- Exact global minimizer characterization for `distQuadraticObj A b`: when
`S := ∑ i, (A_i + A_iᵀ)` is positive definite, `xStar` minimizes `distQuadraticObj A b`
on `Set.univ` if and only if `xStar = -S⁻¹ (∑ i, b_i)`. -/
theorem isMinOn_distQuadraticObj_iff {n p : ℕ} (A : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin p))
    (hpos : (∑ i : Fin n, (A i + (A i)ᵀ)).PosDef)
    (xStar : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (distQuadraticObj A b) Set.univ xStar ↔
      xStar = -(∑ i : Fin n, (A i + (A i)ᵀ))⁻¹.toEuclideanLin (∑ i : Fin n, b i) := by
  set S : Matrix (Fin p) (Fin p) ℝ := ∑ i : Fin n, (A i + (A i)ᵀ)
  have hunit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hpos.isUnit
  have hmul : ((1 / 2 : ℝ) • S) * ((2 : ℝ) • S⁻¹) = 1 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
      Matrix.mul_nonsing_inv S hunit]
  have hinv_half : ((1 / 2 : ℝ) • S)⁻¹ = (2 : ℝ) • S⁻¹ := Matrix.inv_eq_right_inv hmul
  rw [show distQuadraticObj A b =
      Optimization.quadObj ((1 / 2 : ℝ) • S) (-(1 / 2 : ℝ) • ∑ i : Fin n, b i) from
      funext (distQuadraticObj_eq_quadObj A b),
    Optimization.isMinOn_quadObj_iff_eq (hpos.smul (by norm_num)), hinv_half,
    show ((2 : ℝ) • S⁻¹).toEuclideanLin (-(1 / 2 : ℝ) • ∑ i : Fin n, b i) =
      -S⁻¹.toEuclideanLin (∑ i : Fin n, b i) by
      rw [toEuclideanLin_smul, map_smul, smul_smul,
        show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, neg_one_smul]]

private lemma dist_fin2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma dist_fin2_norm_sq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, dist_fin2_inner, sq, sq]

private lemma dist_fin2_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> assumption

private def witnessBB2Step (s₀ s₁ : ℝ) : ℝ :=
  (s₀ ^ 2 + (43 / 28 : ℝ) * s₁ ^ 2) / (s₀ ^ 2 + ((43 / 28 : ℝ) * s₁) ^ 2)

private lemma witness_bb2_step_bounds {u v u' v' : ℝ}
    (hP : (0 < u ∧ v ≤ -u) ∨ (u < 0 ∧ -u ≤ v))
    (hP' : (0 < u' ∧ v' ≤ -u') ∨ (u' < 0 ∧ -u' ≤ v')) (huu' : u * u' < 0) :
    (28 / 43 : ℝ) ≤ witnessBB2Step (u' - u) (v' - v) ∧
      witnessBB2Step (u' - u) (v' - v) ≤ 56 / 71 := by
  set s₀ := u' - u; set s₁ := v' - v
  have hs_sq : s₀ ^ 2 ≤ s₁ ^ 2 := by
    rcases hP with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hP' with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
    · nlinarith
    · have hlin : 0 < u - u' ∧ u - u' ≤ v' - v := ⟨by linarith, by linarith⟩; nlinarith
    · have hlin : 0 < u' - u ∧ u' - u ≤ v - v' := ⟨by linarith, by linarith⟩; nlinarith
    · nlinarith
  have hs0_pos : 0 < s₀ ^ 2 := sq_pos_of_ne_zero (fun h ↦ by
    have : u' = u := sub_eq_zero.1 h; subst this
    rcases hP with ⟨hu, _⟩ | ⟨hu, _⟩ <;> nlinarith)
  have hden : 0 < s₀ ^ 2 + ((43 / 28 : ℝ) * s₁) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [witnessBB2Step, le_div_iff₀ hden]; nlinarith
  · rw [witnessBB2Step, div_le_iff₀ hden]; nlinarith

private def witnessA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
  if i = 0 then Matrix.diagonal ![1, 43 / 28] else Matrix.diagonal ![43 / 28, 1]

private def witnessB : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
  if i = 0 then WithLp.toLp 2 ![-2, -43 / 14] else WithLp.toLp 2 ![-43 / 14, -2]

private def witnessF : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  distQuadraticLocalObj witnessA witnessB

private def witnessG : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i x ↦
  (1 / 2 : ℝ) • ((witnessA i + (witnessA i)ᵀ).toEuclideanLin x + witnessB i)

private def witnessW : Matrix (Fin 2) (Fin 2) ℝ :=
  Optimization.twoAgentMixMatrix (1 / 4 : ℝ)

private def witnessXStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

private def witnessX0 : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
  if i = 0 then WithLp.toLp 2 ![2, -1] else WithLp.toLp 2 ![-1, 2]

private def witnessAlpha0 : Fin 2 → ℝ := fun _ ↦ 7 / 10

private def witnessCone (u v : ℝ) : Prop := (0 < u ∧ v ≤ -u) ∨ (u < 0 ∧ -u ≤ v)

private def witnessL1 (u v : ℝ) : ℝ := if 0 < u then u - v else v - u

private lemma witness_diag_lo (c d₀ d₁ : ℝ) (h0 : c ≤ d₀) (h1 : c ≤ d₁) :
    c • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Matrix.diagonal ![d₀, d₁] := by
  rw [Matrix.le_iff, show Matrix.diagonal ![d₀, d₁] - c • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![d₀ - c, d₁ - c] by ext r s; fin_cases r <;> fin_cases s <;> simp]
  exact Matrix.PosSemidef.diagonal fun r ↦ by fin_cases r <;> simp <;> linarith

private lemma witness_diag_hi (c d₀ d₁ : ℝ) (h0 : d₀ ≤ c) (h1 : d₁ ≤ c) :
    Matrix.diagonal ![d₀, d₁] ≤ c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.le_iff, show c • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.diagonal ![d₀, d₁] =
      Matrix.diagonal ![c - d₀, c - d₁] by ext r s; fin_cases r <;> fin_cases s <;> simp]
  exact Matrix.PosSemidef.diagonal fun r ↦ by fin_cases r <;> simp <;> linarith

private lemma witness_hS_eq :
    ∑ i : Fin 2, (witnessA i + (witnessA i)ᵀ) = Matrix.diagonal ![71 / 14, 71 / 14] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessA, Fin.sum_univ_two] <;> norm_num

private lemma witness_hS_pos : (∑ i : Fin 2, (witnessA i + (witnessA i)ᵀ)).PosDef := by
  rw [witness_hS_eq]; exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma witness_hf_props (i : Fin 2) : ContDiff ℝ 2 (witnessF i) ∧
    StrongConvexOn Set.univ (1 : ℝ) (witnessF i) ∧
    TauCeti.HasLipschitzGrad (43 / 28 : ℝ) (witnessF i) (witnessG i) := by
  have hsymm0 : (1 / 2 : ℝ) • (witnessA 0 + (witnessA 0)ᵀ) = Matrix.diagonal ![1, 43 / 28] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [witnessA] <;> norm_num
  have hsymm1 : (1 / 2 : ℝ) • (witnessA 1 + (witnessA 1)ᵀ) = Matrix.diagonal ![43 / 28, 1] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [witnessA] <;> norm_num
  have hcd : ContDiff ℝ 2 (witnessF i) :=
    ((contDiff_id.inner ℝ (witnessA i).toEuclideanLin.toContinuousLinearMap.contDiff).add
      (contDiff_const.inner ℝ contDiff_id)).const_smul (1 / 2 : ℝ) |>.of_le le_top
  fin_cases i
  · exact ⟨hcd, strongConvexOn_distQuadraticLocalObj witnessA witnessB 0
      (by rw [hsymm0]; exact witness_diag_lo 1 1 (43 / 28) (by norm_num) (by norm_num)),
      hasLipschitzGrad_distQuadraticLocalObj (by norm_num) witnessA witnessB 0
        (by rw [hsymm0]; exact Matrix.PosSemidef.diagonal fun r ↦ by fin_cases r <;> norm_num)
        (by rw [hsymm0]; exact witness_diag_hi (43 / 28) 1 (43 / 28) (by norm_num) (by norm_num))⟩
  · exact ⟨hcd, strongConvexOn_distQuadraticLocalObj witnessA witnessB 1
      (by rw [hsymm1]; exact witness_diag_lo 1 (43 / 28) 1 (by norm_num) (by norm_num)),
      hasLipschitzGrad_distQuadraticLocalObj (by norm_num) witnessA witnessB 1
        (by rw [hsymm1]; exact Matrix.PosSemidef.diagonal fun r ↦ by fin_cases r <;> norm_num)
        (by rw [hsymm1]; exact witness_diag_hi (43 / 28) (43 / 28) 1 (by norm_num) (by norm_num))⟩

private lemma witness_havg_sc :
    StrongConvexOn Set.univ (1 : ℝ) (fun z ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, witnessF i z) := by
  rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, witnessF i z) =
      Optimization.quadObj (Matrix.diagonal ![71 / 56, 71 / 56])
        (WithLp.toLp 2 ![71 / 56, 71 / 56]) from by
    ext z; simp [witnessF, distQuadraticLocalObj_def, Optimization.quadObj_def, Fin.sum_univ_two,
      PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, witnessA, witnessB]; ring]
  exact Optimization.strongConvexOn_quadObj
    (witness_diag_lo 1 (71 / 56) (71 / 56) (by norm_num) (by norm_num)) _

private lemma witness_hxStar_formula : witnessXStar =
    -(∑ i : Fin 2, (witnessA i + (witnessA i)ᵀ))⁻¹.toEuclideanLin (∑ i : Fin 2, witnessB i) := by
  have hmul : Matrix.diagonal (![71 / 14, 71 / 14] : Fin 2 → ℝ) *
      Matrix.diagonal (![14 / 71, 14 / 71] : Fin 2 → ℝ) = 1 := by
    ext r s; fin_cases r <;> fin_cases s <;> simp
  rw [witness_hS_eq, Matrix.inv_eq_right_inv hmul]
  refine dist_fin2_ext ?_ ?_ <;>
    simp [witnessXStar, witnessB, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal] <;> norm_num

private lemma witness_hg_eval (i : Fin 2) (u v : ℝ) :
    witnessG i (witnessXStar + WithLp.toLp 2 ![u, v]) =
      if i = 0 then WithLp.toLp 2 ![u, (43 / 28 : ℝ) * v]
      else WithLp.toLp 2 ![(43 / 28 : ℝ) * u, v] := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> refine dist_fin2_ext ?_ ?_ <;>
    simp [witnessG, witnessA, witnessB, witnessXStar, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal] <;> ring

private lemma witness_hstep_symm (α u v : ℝ) :
    distConsensusStep witnessW witnessG (fun _ ↦ α)
      (fun i ↦ if i = 0 then witnessXStar + WithLp.toLp 2 ![u, v]
        else witnessXStar + WithLp.toLp 2 ![v, u]) = fun i ↦
      if i = 0 then witnessXStar + WithLp.toLp 2 ![(3 / 4 - α) * u + 1 / 4 * v,
        1 / 4 * u + (3 / 4 - 43 / 28 * α) * v]
      else witnessXStar + WithLp.toLp 2 ![1 / 4 * u + (3 / 4 - 43 / 28 * α) * v,
        (3 / 4 - α) * u + 1 / 4 * v] := by
  ext i j; rw [distConsensusStep_apply, Optimization.mixAgents_apply, Fin.sum_univ_two]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp only [↓reduceIte, Fin.reduceEq] <;> rw [witness_hg_eval] <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> (
      simp only [witnessW]
      rw [Optimization.twoAgentMixMatrix_apply]
      simp [witnessXStar]; ring)

private lemma witness_hbb1_pair (c : ℝ) (hc : c ≠ 0) (i : Fin 2) :
    Optimization.bbStepLong
      ((if i = 0 then witnessXStar + WithLp.toLp 2 ![(-9 / 20 : ℝ) * c, -2 * ((-9 / 20 : ℝ) * c)]
        else witnessXStar + WithLp.toLp 2 ![-2 * ((-9 / 20 : ℝ) * c), (-9 / 20 : ℝ) * c]) -
       (if i = 0 then witnessXStar + WithLp.toLp 2 ![c, -2 * c]
        else witnessXStar + WithLp.toLp 2 ![-2 * c, c]))
      (witnessG i (if i = 0 then witnessXStar + WithLp.toLp 2 ![(-9 / 20 : ℝ) * c,
          -2 * ((-9 / 20 : ℝ) * c)]
        else witnessXStar + WithLp.toLp 2 ![-2 * ((-9 / 20 : ℝ) * c), (-9 / 20 : ℝ) * c]) -
       witnessG i (if i = 0 then witnessXStar + WithLp.toLp 2 ![c, -2 * c]
        else witnessXStar + WithLp.toLp 2 ![-2 * c, c])) = 7 / 10 := by
  have hnum : ((-29 / 20 : ℝ) * c) ^ 2 + ((29 / 10 : ℝ) * c) ^ 2 = (841 / 80 : ℝ) * c ^ 2 := by
    ring
  have hden : ((-29 / 20 : ℝ) * c) * ((-29 / 20 : ℝ) * c) +
      ((29 / 10 : ℝ) * c) * ((1247 / 280 : ℝ) * c) = (841 / 56 : ℝ) * c ^ 2 := by ring
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · have hs : (witnessXStar + WithLp.toLp 2 ![(-9 / 20 : ℝ) * c, -2 * ((-9 / 20 : ℝ) * c)]) -
        (witnessXStar + WithLp.toLp 2 ![c, -2 * c]) =
        WithLp.toLp 2 ![(-29 / 20 : ℝ) * c, (29 / 10 : ℝ) * c] := by
      refine dist_fin2_ext ?_ ?_ <;> simp [witnessXStar] <;> ring
    have hy : witnessG 0 (witnessXStar + WithLp.toLp 2 ![(-9 / 20 : ℝ) * c,
          -2 * ((-9 / 20 : ℝ) * c)]) -
        witnessG 0 (witnessXStar + WithLp.toLp 2 ![c, -2 * c]) =
        WithLp.toLp 2 ![(-29 / 20 : ℝ) * c, (1247 / 280 : ℝ) * c] := by
      rw [witness_hg_eval, witness_hg_eval]; refine dist_fin2_ext ?_ ?_ <;> simp <;> ring
    simp only [↓reduceIte, hs, hy, Optimization.bbStepLong_def, dist_fin2_norm_sq, dist_fin2_inner,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hnum, hden, mul_div_mul_right _ _ (pow_ne_zero 2 hc)]; norm_num
  · have hs : (witnessXStar + WithLp.toLp 2 ![-2 * ((-9 / 20 : ℝ) * c), (-9 / 20 : ℝ) * c]) -
        (witnessXStar + WithLp.toLp 2 ![-2 * c, c]) =
        WithLp.toLp 2 ![(29 / 10 : ℝ) * c, (-29 / 20 : ℝ) * c] := by
      refine dist_fin2_ext ?_ ?_ <;> simp [witnessXStar] <;> ring
    have hy : witnessG 1 (witnessXStar + WithLp.toLp 2 ![-2 * ((-9 / 20 : ℝ) * c),
          (-9 / 20 : ℝ) * c]) -
        witnessG 1 (witnessXStar + WithLp.toLp 2 ![-2 * c, c]) =
        WithLp.toLp 2 ![(1247 / 280 : ℝ) * c, (-29 / 20 : ℝ) * c] := by
      rw [witness_hg_eval, witness_hg_eval]; refine dist_fin2_ext ?_ ?_ <;> simp <;> ring
    simp only [Fin.reduceEq, ↓reduceIte, hs, hy, Optimization.bbStepLong_def, dist_fin2_norm_sq,
      dist_fin2_inner, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show ((29 / 10 : ℝ) * c) ^ 2 + ((-29 / 20 : ℝ) * c) ^ 2 =
        ((-29 / 20 : ℝ) * c) ^ 2 + ((29 / 10 : ℝ) * c) ^ 2 by ring,
      show ((29 / 10 : ℝ) * c) * ((1247 / 280 : ℝ) * c) + ((-29 / 20 : ℝ) * c) *
        ((-29 / 20 : ℝ) * c) = ((-29 / 20 : ℝ) * c) * ((-29 / 20 : ℝ) * c) +
        ((29 / 10 : ℝ) * c) * ((1247 / 280 : ℝ) * c) by ring,
      hnum, hden, mul_div_mul_right _ _ (pow_ne_zero 2 hc)]; norm_num

private lemma witness_hbb1_state (k : ℕ) :
    distTwoPointState (fun _ ↦ Optimization.bbStepLong)
      witnessW witnessG witnessAlpha0 witnessX0 k =
      (fun i ↦ if i = 0 then witnessXStar + WithLp.toLp 2 ![(-9 / 20 : ℝ) ^ (k + 1),
          -2 * (-9 / 20 : ℝ) ^ (k + 1)]
        else witnessXStar + WithLp.toLp 2 ![-2 * (-9 / 20 : ℝ) ^ (k + 1), (-9 / 20 : ℝ) ^ (k + 1)],
       fun i ↦ if i = 0 then witnessXStar + WithLp.toLp 2 ![(-9 / 20 : ℝ) ^ k,
          -2 * (-9 / 20 : ℝ) ^ k]
        else witnessXStar + WithLp.toLp 2 ![-2 * (-9 / 20 : ℝ) ^ k, (-9 / 20 : ℝ) ^ k]) := by
  induction k with
  | zero =>
    have hx0_eq : witnessX0 = fun i : Fin 2 ↦
        if i = 0 then witnessXStar + WithLp.toLp 2 ![(-9 / 20 : ℝ) ^ 0, -2 * (-9 / 20 : ℝ) ^ 0]
        else witnessXStar + WithLp.toLp 2 ![-2 * (-9 / 20 : ℝ) ^ 0, (-9 / 20 : ℝ) ^ 0] := by
      funext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        refine dist_fin2_ext ?_ ?_ <;> simp [witnessX0, witnessXStar] <;> norm_num
    rw [distTwoPointState_zero, hx0_eq, show witnessAlpha0 = fun _ ↦ 7 / 10 from rfl]
    simp only [pow_zero, mul_one]; rw [witness_hstep_symm]
    ext1
    · funext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        refine dist_fin2_ext ?_ ?_ <;> simp [witnessXStar] <;> norm_num
    · rfl
  | succ k ih =>
    rw [distTwoPointState_succ]
    rw [ih]; dsimp only; set c : ℝ := (-9 / 20 : ℝ) ^ k
    rw [show (fun i : Fin 2 ↦ _) = fun _ ↦ (7 / 10 : ℝ) from funext fun i ↦ by
        simpa [pow_succ', c] using witness_hbb1_pair c (pow_ne_zero k (by norm_num)) i,
      witness_hstep_symm]
    ext1
    · funext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        refine dist_fin2_ext ?_ ?_ <;> simp [witnessXStar, pow_succ'] <;> ring
    · rfl

private lemma witness_hbb1_step_val (k : ℕ) (i : Fin 2) :
    (28 / 43 : ℝ) ≤ distBBStep1 witnessG witnessAlpha0
      (distBB1Iter witnessW witnessG witnessAlpha0 witnessX0) k i ∧
    distBBStep1 witnessG witnessAlpha0
      (distBB1Iter witnessW witnessG witnessAlpha0 witnessX0) k i ≤ 56 / 71 := by
  have h710 : distBBStep1 witnessG witnessAlpha0
      (distBB1Iter witnessW witnessG witnessAlpha0 witnessX0) k i = 7 / 10 := by
    cases k with
    | zero => rw [distBBStep1_zero]; rfl
    | succ k =>
      simp only [distBBStep1_succ, distStepDev_apply, distGradDev_apply,
        distBB1Iter_eq_distTwoPointIter, distTwoPointIter_apply, witness_hbb1_state]
      simpa [pow_succ'] using
        witness_hbb1_pair ((-9 / 20 : ℝ) ^ k) (pow_ne_zero k (by norm_num)) i
  rw [h710]; constructor <;> norm_num

private lemma witness_hbb2_pair (u v u' v' : ℝ)
    (hP : witnessCone u v) (hP' : witnessCone u' v') (huu' : u * u' < 0) :
    (28 / 43 : ℝ) ≤ witnessBB2Step (u' - u) (v' - v) ∧
      witnessBB2Step (u' - u) (v' - v) ≤ 56 / 71 ∧
      (∀ i : Fin 2, Optimization.bbStepShort
        ((if i = 0 then witnessXStar + WithLp.toLp 2 ![u', v']
          else witnessXStar + WithLp.toLp 2 ![v', u']) -
         (if i = 0 then witnessXStar + WithLp.toLp 2 ![u, v]
          else witnessXStar + WithLp.toLp 2 ![v, u]))
        (witnessG i (if i = 0 then witnessXStar + WithLp.toLp 2 ![u', v']
          else witnessXStar + WithLp.toLp 2 ![v', u']) -
         witnessG i (if i = 0 then witnessXStar + WithLp.toLp 2 ![u, v]
          else witnessXStar + WithLp.toLp 2 ![v, u])) =
        witnessBB2Step (u' - u) (v' - v)) := by
  obtain ⟨hlo, hhi⟩ := witness_bb2_step_bounds hP hP' huu'
  refine ⟨hlo, hhi, fun i ↦ ?_⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [↓reduceIte]; rw [witness_hg_eval, witness_hg_eval, Optimization.bbStepShort_def,
      dist_fin2_inner, dist_fin2_norm_sq, witnessBB2Step]
    simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte]
    congr 1 <;> ring
  · simp only [Fin.reduceEq, ↓reduceIte]; rw [witness_hg_eval, witness_hg_eval,
      Optimization.bbStepShort_def, dist_fin2_inner, dist_fin2_norm_sq, witnessBB2Step]
    simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.reduceEq, ↓reduceIte]
    congr 1 <;> ring

private lemma witness_hbb2_state (k : ℕ) : ∃ u v u' v' : ℝ,
    distTwoPointState (fun _ ↦ Optimization.bbStepShort)
      witnessW witnessG witnessAlpha0 witnessX0 k =
      (fun i ↦ if i = 0 then witnessXStar + WithLp.toLp 2 ![u', v']
        else witnessXStar + WithLp.toLp 2 ![v', u'],
       fun i ↦ if i = 0 then witnessXStar + WithLp.toLp 2 ![u, v]
        else witnessXStar + WithLp.toLp 2 ![v, u]) ∧
    witnessCone u v ∧ witnessCone u' v' ∧ u * u' < 0 ∧
    witnessL1 u v ≤ (3 / 4 : ℝ) ^ k * 3 ∧ witnessL1 u' v' ≤ (3 / 4 : ℝ) ^ (k + 1) * 3 := by
  induction k with
  | zero =>
    refine ⟨1, -2, -9 / 20, 9 / 10, ?_, Or.inl ⟨by norm_num, by norm_num⟩,
      Or.inr ⟨by norm_num, by norm_num⟩, by norm_num,
      by simp [witnessL1]; norm_num, by simp [witnessL1]; norm_num⟩
    have hx0_eq : witnessX0 = fun i : Fin 2 ↦
        if i = 0 then witnessXStar + WithLp.toLp 2 ![1, -2]
        else witnessXStar + WithLp.toLp 2 ![-2, 1] := by
      funext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        refine dist_fin2_ext ?_ ?_ <;> simp [witnessX0, witnessXStar] <;> norm_num
    rw [distTwoPointState_zero, hx0_eq, show witnessAlpha0 = fun _ ↦ 7 / 10 from rfl,
      witness_hstep_symm]
    ext1
    · funext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        refine dist_fin2_ext ?_ ?_ <;> simp [witnessXStar] <;> norm_num
    · rfl
  | succ k ih =>
    rcases ih with ⟨u, v, u', v', hk, hP, hP', huu', _, hL1'⟩
    obtain ⟨hα_lo, hα_hi, hα_eq⟩ := witness_hbb2_pair u v u' v' hP hP' huu'
    set α := witnessBB2Step (u' - u) (v' - v)
    set u'' := (3 / 4 - α) * u' + 1 / 4 * v'
    set v'' := 1 / 4 * u' + (3 / 4 - 43 / 28 * α) * v'
    have hstep_inv : witnessCone u'' v'' ∧ u' * u'' < 0 ∧
        witnessL1 u'' v'' ≤ (3 / 4 : ℝ) * witnessL1 u' v' := by
      rcases hP' with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
      · have hu''_eq : u'' = 1 / 4 * (v' + u') - (α - 1 / 2) * u' := by dsimp only [u'']; ring
        have huv_eq : u'' + v'' = (1 - 43 / 28 * α) * (v' + u') + (15 / 28 * α) * u' := by
          dsimp only [u'', v'']; ring
        have hred_eq : (3 / 4 : ℝ) * (u' - v') - (v'' - u'') =
            (5 / 4 - 43 / 28 * α) * (-u' - v') + (5 / 2 - 71 / 28 * α) * u' := by
          dsimp only [u'', v'']; ring
        have h1 : 0 < (α - 1 / 2) * u' := mul_pos (by linarith) hu'
        have h2 : 0 ≤ (1 - 43 / 28 * α) * (v' + u') :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        have h3 : 0 < (15 / 28 * α) * u' := mul_pos (by linarith) hu'
        have h4 : 0 ≤ (5 / 4 - 43 / 28 * α) * (-u' - v') := mul_nonneg (by linarith) (by linarith)
        have h5 : 0 < (5 / 2 - 71 / 28 * α) * u' := mul_pos (by linarith) hu'
        have hu''_neg : u'' < 0 := by linarith
        have hv''_ge : -u'' ≤ v'' := by linarith
        rw [show witnessL1 u' v' = u' - v' by simp [witnessL1, hu'],
          show witnessL1 u'' v'' = v'' - u'' by simp [witnessL1, not_lt.2 hu''_neg.le]]
        exact ⟨Or.inr ⟨hu''_neg, hv''_ge⟩, mul_neg_of_pos_of_neg hu' hu''_neg, by linarith⟩
      · have hu''_eq : u'' = 1 / 4 * (v' + u') - (α - 1 / 2) * u' := by dsimp only [u'']; ring
        have huv_eq : u'' + v'' = (1 - 43 / 28 * α) * (v' + u') + (15 / 28 * α) * u' := by
          dsimp only [u'', v'']; ring
        have hred_eq : (3 / 4 : ℝ) * (v' - u') - (u'' - v'') =
            (5 / 4 - 43 / 28 * α) * (v' + u') + (5 / 2 - 71 / 28 * α) * (-u') := by
          dsimp only [u'', v'']; ring
        have h1 : (α - 1 / 2) * u' < 0 := mul_neg_of_pos_of_neg (by linarith) hu'
        have h2 : (1 - 43 / 28 * α) * (v' + u') ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have h3 : (15 / 28 * α) * u' < 0 := mul_neg_of_pos_of_neg (by linarith) hu'
        have h4 : 0 ≤ (5 / 4 - 43 / 28 * α) * (v' + u') := mul_nonneg (by linarith) (by linarith)
        have h5 : 0 < (5 / 2 - 71 / 28 * α) * (-u') := mul_pos (by linarith) (by linarith)
        have hu''_pos : 0 < u'' := by linarith
        have hv''_le : v'' ≤ -u'' := by linarith
        rw [show witnessL1 u' v' = v' - u' by simp [witnessL1, not_lt.2 hu'.le],
          show witnessL1 u'' v'' = u'' - v'' by simp [witnessL1, hu''_pos]]
        exact ⟨Or.inl ⟨hu''_pos, hv''_le⟩, mul_neg_of_neg_of_pos hu' hu''_pos, by linarith⟩
    refine ⟨u', v', u'', v'', ?_, hP', hstep_inv.1, hstep_inv.2.1, hL1',
      hstep_inv.2.2.trans (by rw [pow_succ']; nlinarith)⟩
    rw [distTwoPointState_succ, hk]; dsimp only
    rw [show (fun i : Fin 2 ↦ _) = fun _ ↦ α from funext hα_eq, witness_hstep_symm]

private lemma witness_hbb2_step_val (k : ℕ) (i : Fin 2) :
    (28 / 43 : ℝ) ≤ distBBStep2 witnessG witnessAlpha0
      (distBB2Iter witnessW witnessG witnessAlpha0 witnessX0) k i ∧
    distBBStep2 witnessG witnessAlpha0
      (distBB2Iter witnessW witnessG witnessAlpha0 witnessX0) k i ≤ 56 / 71 := by
  cases k with
  | zero => simp only [distBBStep2_zero, witnessAlpha0]; constructor <;> norm_num
  | succ k =>
    obtain ⟨u, v, u', v', hk, hP, hP', huu', _⟩ := witness_hbb2_state k
    obtain ⟨hlo, hhi, hα_eq⟩ := witness_hbb2_pair u v u' v' hP hP' huu'
    have h2s := distBB2Iter_succ_eq_state_fst witnessW witnessG witnessAlpha0 witnessX0 k
    rw [distBBStep2_succ, distStepDev_apply, distGradDev_apply, h2s,
      distBB2Iter_eq_distTwoPointIter, distTwoPointIter_apply, hk]
    dsimp only; rw [hα_eq i]; exact ⟨hlo, hhi⟩

private lemma witness_L1_nn {u v : ℝ} (hP : witnessCone u v) : 0 ≤ witnessL1 u v := by
  rcases hP with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [witnessL1, hu, not_lt.2 hu.le] <;> linarith

private lemma witness_L1_bound {u v : ℝ} (hP : witnessCone u v) :
    u ^ 2 + v ^ 2 ≤ (witnessL1 u v) ^ 2 := by
  rcases hP with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [show witnessL1 u v = u - v by simp [witnessL1, hu]]; nlinarith
  · rw [show witnessL1 u v = v - u by simp [witnessL1, not_lt.2 hu.le]]; nlinarith

private lemma witness_hg_uv_bound (j : Fin 2) (u v : ℝ) (hP : witnessCone u v)
    (hL1 : witnessL1 u v ≤ 3) : ‖witnessG j (if j = 0 then witnessXStar + WithLp.toLp 2 ![u, v]
      else witnessXStar + WithLp.toLp 2 ![v, u])‖ ≤ (5 : ℝ) := by
  have huv2 : u ^ 2 + v ^ 2 ≤ 9 := (witness_L1_bound hP).trans (by nlinarith [witness_L1_nn hP])
  have hsq : ‖witnessG j (if j = 0 then witnessXStar + WithLp.toLp 2 ![u, v]
      else witnessXStar + WithLp.toLp 2 ![v, u])‖ ^ 2 ≤ (5 : ℝ) ^ 2 := by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp only [↓reduceIte]; rw [witness_hg_eval, dist_fin2_norm_sq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
      nlinarith [sq_nonneg u, sq_nonneg v]
    · simp only [Fin.reduceEq, ↓reduceIte]; rw [witness_hg_eval, dist_fin2_norm_sq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte]
      nlinarith [sq_nonneg u, sq_nonneg v]
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 hsq

private lemma witness_hg1_bound (k : ℕ) (j : Fin 2) :
    ‖witnessG j (distBB1Iter witnessW witnessG witnessAlpha0 witnessX0 k j)‖ ≤ (5 : ℝ) := by
  simp only [distBB1Iter_eq_distTwoPointIter, distTwoPointIter_apply, witness_hbb1_state]
  set c : ℝ := (-9 / 20 : ℝ) ^ k
  have hc_abs : |c| ≤ 1 := by
    rw [abs_pow, show |(-9 / 20 : ℝ)| = 9 / 20 by norm_num]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hsq : ‖witnessG j (if j = 0 then witnessXStar + WithLp.toLp 2 ![c, -2 * c]
      else witnessXStar + WithLp.toLp 2 ![-2 * c, c])‖ ^ 2 ≤ (5 : ℝ) ^ 2 := by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp only [↓reduceIte]; rw [witness_hg_eval, dist_fin2_norm_sq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
      nlinarith [sq_abs c, abs_nonneg c]
    · simp only [Fin.reduceEq, ↓reduceIte]; rw [witness_hg_eval, dist_fin2_norm_sq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte]
      nlinarith [sq_abs c, abs_nonneg c]
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 hsq

private lemma witness_hg2_bound (k : ℕ) (j : Fin 2) :
    ‖witnessG j (distBB2Iter witnessW witnessG witnessAlpha0 witnessX0 k j)‖ ≤ (5 : ℝ) := by
  obtain ⟨u, v, _, _, hk, hP, _, _, hL1, _⟩ := witness_hbb2_state k
  simp only [distBB2Iter_eq_distTwoPointIter, distTwoPointIter_apply, hk]
  have h3 : (3 / 4 : ℝ) ^ k * 3 ≤ 3 := by
    simpa using mul_le_mul_of_nonneg_right
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1))
      (by norm_num : (0 : ℝ) ≤ 3)
  exact witness_hg_uv_bound j u v hP (hL1.trans h3)

private lemma witness_htendsto (i : Fin 2) :
    Tendsto (fun k ↦ distBB1Iter witnessW witnessG witnessAlpha0 witnessX0 k i)
      atTop (nhds witnessXStar) ∧
    Tendsto (fun k ↦ distBB2Iter witnessW witnessG witnessAlpha0 witnessX0 k i)
      atTop (nhds witnessXStar) := by
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.2 ?_, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  · have hnorm1 : ∀ k : ℕ, ‖distBB1Iter witnessW witnessG witnessAlpha0 witnessX0 k i -
        witnessXStar‖ = (9 / 20 : ℝ) ^ k * √5 := fun k ↦ by
      simp only [distBB1Iter_eq_distTwoPointIter, distTwoPointIter_apply, witness_hbb1_state]
      set c : ℝ := (-9 / 20 : ℝ) ^ k
      have hc2 : c ^ 2 = (81 / 400 : ℝ) ^ k := by
        dsimp only [c]; rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      have hr2 : ((9 / 20 : ℝ) ^ k * √5) ^ 2 = (81 / 400 : ℝ) ^ k * 5 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      have hsq : ‖(if i = 0 then witnessXStar + WithLp.toLp 2 ![c, -2 * c]
          else witnessXStar + WithLp.toLp 2 ![-2 * c, c]) - witnessXStar‖ ^ 2 =
          ((9 / 20 : ℝ) ^ k * √5) ^ 2 := by
        rw [hr2]; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [↓reduceIte, add_sub_cancel_left]; rw [dist_fin2_norm_sq]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, hc2]; ring
        · simp only [Fin.reduceEq, ↓reduceIte, add_sub_cancel_left]; rw [dist_fin2_norm_sq]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, hc2]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    simp_rw [hnorm1]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 20)
      (by norm_num : (9 / 20 : ℝ) < 1)).mul_const √5
  · have hnorm2 : ∀ k : ℕ, ‖distBB2Iter witnessW witnessG witnessAlpha0 witnessX0 k i -
        witnessXStar‖ ≤ (3 / 4 : ℝ) ^ k * 3 := fun k ↦ by
      obtain ⟨u, v, _, _, hk, hP, _, _, hL1, _⟩ := witness_hbb2_state k
      simp only [distBB2Iter_eq_distTwoPointIter, distTwoPointIter_apply, hk]
      have hsq : ‖(if i = 0 then witnessXStar + WithLp.toLp 2 ![u, v]
          else witnessXStar + WithLp.toLp 2 ![v, u]) - witnessXStar‖ ^ 2 ≤
          ((3 / 4 : ℝ) ^ k * 3) ^ 2 := by
        have huv_sq : u ^ 2 + v ^ 2 ≤ ((3 / 4 : ℝ) ^ k * 3) ^ 2 :=
          (witness_L1_bound hP).trans (pow_le_pow_left₀ (witness_L1_nn hP) hL1 2)
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [↓reduceIte, add_sub_cancel_left]; rw [dist_fin2_norm_sq]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
        · simp only [Fin.reduceEq, ↓reduceIte, add_sub_cancel_left]; rw [dist_fin2_norm_sq]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1)).mul_const (3 : ℝ))
      (fun k ↦ norm_nonneg _) hnorm2

/-- Concrete two-agent `EuclideanSpace ℝ (Fin 2)` non-vacuity witness built from
`distQuadraticObj` with mixing matrix `W = Optimization.twoAgentMixMatrix (1 / 4)` (`lam = 1 / 2`)
and distinct local quadratics (`A 0 ≠ A 1`, `b 0 ≠ b 1`), verifying all hypotheses of
`theorem_main_result_repaired`, the exact global minimizer formula
`xStar = -(∑ i, (A i + (A i)ᵀ))⁻¹ (∑ i, b i)`, and explicit Q-linear convergence jointly. -/
theorem distributed_bb_nonvacuity_witness :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
      if i = 0 then Matrix.diagonal ![1, 43 / 28] else Matrix.diagonal ![43 / 28, 1]
    let b : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i = 0 then WithLp.toLp 2 ![-2, -43 / 14] else WithLp.toLp 2 ![-43 / 14, -2]
    let f := distQuadraticLocalObj A b
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i x ↦
      (1 / 2 : ℝ) • ((A i + (A i)ᵀ).toEuclideanLin x + b i)
    let W := Optimization.twoAgentMixMatrix (1 / 4 : ℝ)
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i = 0 then WithLp.toLp 2 ![2, -1] else WithLp.toLp 2 ![-1, 2]
    let α₀ : Fin 2 → ℝ := fun _ ↦ 7 / 10
    A 0 ≠ A 1 ∧ b 0 ≠ b 1 ∧ W ∈ doublyStochastic ℝ (Fin 2) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2),
      ‖(W - Optimization.centeringMatrix 2).toEuclideanLin u‖ ≤ (1 / 2 : ℝ) * ‖u‖) ∧
    (∀ i : Fin 2, ContDiff ℝ 2 (f i) ∧ StrongConvexOn Set.univ (1 : ℝ) (f i) ∧
      TauCeti.HasLipschitzGrad (43 / 28 : ℝ) (f i) (g i)) ∧
    StrongConvexOn Set.univ (1 : ℝ) (fun z ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) ∧
    (∑ i : Fin 2, (A i + (A i)ᵀ)).PosDef ∧
    IsMinOn (distQuadraticObj A b) Set.univ xStar ∧
    xStar = -(∑ i : Fin 2, (A i + (A i)ᵀ))⁻¹.toEuclideanLin (∑ i : Fin 2, b i) ∧
    IsMinOn (fun z ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) Set.univ xStar ∧
    (∀ k i, (28 / 43 : ℝ) ≤ distBBStep1 g α₀ (distBB1Iter W g α₀ x₀) k i ∧
      distBBStep1 g α₀ (distBB1Iter W g α₀ x₀) k i ≤ 56 / 71) ∧
    (∀ k i, (28 / 43 : ℝ) ≤ distBBStep2 g α₀ (distBB2Iter W g α₀ x₀) k i ∧
      distBBStep2 g α₀ (distBB2Iter W g α₀ x₀) k i ≤ 56 / 71) ∧
    (1 - (1 : ℝ) * (28 / 43) + (43 / 28 : ℝ) * (56 / 71 - 28 / 43) < 1) ∧
    (∀ k j, ‖g j (distBB1Iter W g α₀ x₀ k j)‖ ≤ (5 : ℝ)) ∧
    (∀ k j, ‖g j (distBB2Iter W g α₀ x₀ k j)‖ ≤ (5 : ℝ)) ∧
    (∀ i : Fin 2, Tendsto (fun k ↦ distBB1Iter W g α₀ x₀ k i) atTop (nhds xStar) ∧
      Tendsto (fun k ↦ distBB2Iter W g α₀ x₀ k i) atTop (nhds xStar)) := by
  intro A b f g W xStar x₀ α₀
  have hW : witnessW ∈ doublyStochastic ℝ (Fin 2) :=
    Optimization.twoAgentMixMatrix_mem_doublyStochastic (by norm_num) (by norm_num)
  have hop : ∀ u : EuclideanSpace ℝ (Fin 2),
      ‖(witnessW - Optimization.centeringMatrix 2).toEuclideanLin u‖ ≤ (1 / 2 : ℝ) * ‖u‖ :=
    fun u ↦ by
    have h := Optimization.opNorm_twoAgentMixMatrix_sub_centering (1 / 4 : ℝ) u
    rw [show |(1 : ℝ) - 2 * (1 / 4)| = 1 / 2 by norm_num] at h
    simpa only [witnessW, map_sub, LinearMap.sub_apply] using h
  have hmin_sum : IsMinOn (distQuadraticObj witnessA witnessB) Set.univ witnessXStar :=
    (isMinOn_distQuadraticObj_iff witnessA witnessB witness_hS_pos witnessXStar).2
      witness_hxStar_formula
  have hmin_avg :
      IsMinOn (fun z ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, witnessF i z) Set.univ witnessXStar := fun y _ ↦
    mul_le_mul_of_nonneg_left (hmin_sum (Set.mem_univ y)) (by norm_num)
  have hmain := theorem_main_result_repaired (n := 2) (by decide) hW hop (by norm_num)
    (by norm_num) (by norm_num) witness_havg_sc (fun i ↦ (witness_hf_props i).2.2) hmin_avg
    witnessAlpha0 (by norm_num) (by norm_num) (by rw [bbStepUpperBound_def]; norm_num) witnessX0
    witness_hbb1_step_val witness_hbb2_step_val (by norm_num) (by norm_num)
    witness_hg1_bound witness_hg2_bound
  have hA_ne : witnessA 0 ≠ witnessA 1 := fun h ↦ by
    have h0 := congr_fun (congr_fun h 0) 0; simp [witnessA] at h0; norm_num at h0
  have hb_ne : witnessB 0 ≠ witnessB 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [witnessB] at h0; norm_num at h0
  exact ⟨hA_ne, hb_ne, hW, hop, witness_hf_props, witness_havg_sc, witness_hS_pos,
    hmin_sum, witness_hxStar_formula, hmin_avg, witness_hbb1_step_val, witness_hbb2_step_val,
    lt_of_le_of_lt (le_max_left _ 0) hmain.1.2.1, witness_hg1_bound, witness_hg2_bound,
    witness_htendsto⟩

private noncomputable def witnessPhi (x : ℝ) : ℝ :=
  (7 / 8 : ℝ) * x ^ 2 - (1 / 4 : ℝ) * √(1 + x ^ 2)

private noncomputable def witnessDPhi (x : ℝ) : ℝ :=
  (7 / 4 : ℝ) * x - (1 / 4 : ℝ) * (x / √(1 + x ^ 2))

private noncomputable def witnessDDPhi (x : ℝ) : ℝ :=
  7 / 4 - 1 / (4 * (1 + x ^ 2) * √(1 + x ^ 2))

private lemma hasDerivAt_witnessPhi (x : ℝ) : HasDerivAt witnessPhi (witnessDPhi x) x := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h1 : HasDerivAt (fun t : ℝ ↦ (7 / 8 : ℝ) * t ^ 2) ((7 / 4 : ℝ) * x) x :=
    (hpow.const_mul (7 / 8 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ √(1 + t ^ 2)) (x / √(1 + x ^ 2)) x := by
    have hs : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (0 + 2 * x) x :=
      (hasDerivAt_const x (1 : ℝ)).add hpow
    refine (hs.sqrt (by positivity)).congr_deriv ?_
    field_simp; ring
  exact (h1.sub (h2.const_mul (1 / 4 : ℝ))).congr_deriv (by simp [witnessDPhi])

private lemma hasDerivAt_witnessDPhi (x : ℝ) : HasDerivAt witnessDPhi (witnessDDPhi x) x := by
  have hpos : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hs : HasDerivAt (fun t : ℝ ↦ √(1 + t ^ 2)) (x / √(1 + x ^ 2)) x := by
    have hs0 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (0 + 2 * x) x :=
      (hasDerivAt_const x (1 : ℝ)).add hpow
    refine (hs0.sqrt (by positivity)).congr_deriv ?_
    field_simp; ring
  have hq : HasDerivAt (fun t : ℝ ↦ t / √(1 + t ^ 2))
      ((1 * √(1 + x ^ 2) - x * (x / √(1 + x ^ 2))) / √(1 + x ^ 2) ^ 2) x :=
    (hasDerivAt_id x).div hs hpos.ne'
  have hq' : HasDerivAt (fun t : ℝ ↦ t / √(1 + t ^ 2))
      (1 / ((1 + x ^ 2) * √(1 + x ^ 2))) x := by
    refine hq.congr_deriv ?_
    have hsq : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    rw [hsq]
    field_simp [hpos.ne', (by positivity : (1 + x ^ 2) ≠ 0)]
    linarith [hsq]
  have hlin : HasDerivAt (fun t : ℝ ↦ (7 / 4 : ℝ) * t) (7 / 4 : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (7 / 4 : ℝ)
  exact (hlin.sub (hq'.const_mul (1 / 4 : ℝ))).congr_deriv (by simp [witnessDDPhi]; ring)

private lemma witnessDDPhi_bounds (x : ℝ) :
    (3 / 2 : ℝ) ≤ witnessDDPhi x ∧ witnessDDPhi x ≤ 7 / 4 := by
  have hge1 : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
  have hsqrt1 : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.2 hge1
  have hprod : 1 ≤ (1 + x ^ 2) * √(1 + x ^ 2) := one_le_mul_of_one_le_of_one_le hge1 hsqrt1
  have hfrac_le : 1 / (4 * (1 + x ^ 2) * √(1 + x ^ 2)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hfrac_pos : 0 < 1 / (4 * (1 + x ^ 2) * √(1 + x ^ 2)) := by positivity
  dsimp only [witnessDDPhi]; constructor <;> linarith

private lemma hasLipschitzGrad_witnessPhi :
    TauCeti.HasLipschitzGrad (2 : ℝ) witnessPhi witnessDPhi := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h := (hasDerivAt_witnessPhi x).hasFDerivAt
    convert h using 1
    ext; simp
  · simp only [Real.norm_eq_abs]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope witnessDPhi witnessDDPhi hxy
        (fun z _ ↦ (hasDerivAt_witnessDPhi z).continuousAt.continuousWithinAt)
        (fun z _ ↦ hasDerivAt_witnessDPhi z)
      have hc' : witnessDPhi y - witnessDPhi x = witnessDDPhi c * (y - x) := by
        rw [hc, div_mul_cancel₀ _ (sub_ne_zero.2 hxy.ne')]
      have hbd := witnessDDPhi_bounds c
      rw [abs_sub_comm (witnessDPhi x), hc', abs_mul, abs_of_pos (sub_pos.2 hxy),
        abs_of_pos (by linarith : 0 < witnessDDPhi c), abs_sub_comm x y,
        abs_of_pos (sub_pos.2 hxy)]
      nlinarith [sub_pos.2 hxy]
    · simp
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope witnessDPhi witnessDDPhi hyx
        (fun z _ ↦ (hasDerivAt_witnessDPhi z).continuousAt.continuousWithinAt)
        (fun z _ ↦ hasDerivAt_witnessDPhi z)
      have hc' : witnessDPhi x - witnessDPhi y = witnessDDPhi c * (x - y) := by
        rw [hc, div_mul_cancel₀ _ (sub_ne_zero.2 hyx.ne')]
      have hbd := witnessDDPhi_bounds c
      rw [hc', abs_mul, abs_of_pos (sub_pos.2 hyx), abs_of_pos (by linarith : 0 < witnessDDPhi c)]
      nlinarith [sub_pos.2 hyx]

private lemma strongConvexOn_witnessPhi : StrongConvexOn Set.univ (1 : ℝ) witnessPhi := by
  rw [strongConvexOn_iff_convex]
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t ↦ witnessDPhi t - t)
    (f'' := fun t ↦ witnessDDPhi t - 1) convex_univ ?_ ?_ ?_ ?_
  · have hcont : Continuous (fun t : ℝ ↦ witnessPhi t - 1 / 2 * ‖t‖ ^ 2) :=
      ((continuous_const.mul (continuous_pow 2)).sub
        (continuous_const.mul ((continuous_const.add (continuous_pow 2)).sqrt))).sub
        (continuous_const.mul (continuous_norm.pow 2))
    exact hcont.continuousOn
  · intro x _
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖t‖ ^ 2) x x := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      simpa [Real.norm_eq_abs, sq_abs] using (hp.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    exact ((hasDerivAt_witnessPhi x).sub hpow).hasDerivWithinAt
  · intro x _
    exact ((hasDerivAt_witnessDPhi x).sub (hasDerivAt_id x)).hasDerivWithinAt
  · intro x _
    linarith [(witnessDDPhi_bounds x).1]

private lemma isMinOn_witnessPhi : IsMinOn witnessPhi Set.univ (0 : ℝ) := by
  intro y _
  have hsqrt : √(1 + y ^ 2) ≤ 1 + (1 / 2 : ℝ) * y ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (y ^ 2)]
  have h0 : witnessPhi 0 = -1 / 4 := by simp [witnessPhi]; norm_num
  change witnessPhi 0 ≤ witnessPhi y
  rw [h0]; dsimp only [witnessPhi]
  linarith [sq_nonneg y]

private lemma witnessDPhi_pos_bounds {x : ℝ} (hx : 0 < x) :
    (3 / 2 : ℝ) * x < witnessDPhi x ∧ witnessDPhi x < (7 / 4 : ℝ) * x := by
  have h1 : 1 < √(1 + x ^ 2) := Real.lt_sqrt_of_sq_lt (by norm_num; nlinarith)
  have hfrac_pos : 0 < x / √(1 + x ^ 2) := div_pos hx (by positivity)
  have hfrac_lt : x / √(1 + x ^ 2) < x := div_lt_self hx h1
  dsimp only [witnessDPhi]
  constructor <;> linarith

private lemma witnessDPhi_div_lt_witnessDDPhi {x ξ : ℝ} (hx : 0 < x) (hxξ : x < ξ) :
    witnessDPhi x / x < witnessDDPhi ξ := by
  have hsq_lt : √(1 + x ^ 2) < √(1 + ξ ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hge1 : 1 ≤ 1 + ξ ^ 2 := by linarith [sq_nonneg ξ]
  have hprod : √(1 + x ^ 2) < (1 + ξ ^ 2) * √(1 + ξ ^ 2) :=
    lt_of_lt_of_le hsq_lt (le_mul_of_one_le_left (by positivity) hge1)
  have hinv : 1 / (4 * (1 + ξ ^ 2) * √(1 + ξ ^ 2)) < 1 / (4 * √(1 + x ^ 2)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [show witnessDPhi x / x = 7 / 4 - 1 / (4 * √(1 + x ^ 2)) by
    dsimp only [witnessDPhi]; field_simp [hx.ne']]
  dsimp only [witnessDDPhi]
  linarith

private lemma witnessPhi_traj_inv (step0 : ℝ → ℝ → ℝ)
    (hstep : ∀ s y : ℝ, s ≠ 0 → y ≠ 0 → step0 s y = s / y) (k : ℕ) :
    let W := Optimization.twoAgentMixMatrix (1 / 4 : ℝ)
    let g : Fin 2 → ℝ → ℝ := fun _ ↦ witnessDPhi
    let α₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x₀ : Fin 2 → ℝ := fun _ ↦ 1
    ∃ c c' : ℝ,
      distTwoPointState (fun _ ↦ step0) W g α₀ x₀ k = (fun _ ↦ c', fun _ ↦ c) ∧
      0 < c' ∧ c' < c ∧ c ≤ 1 ∧
      (∀ i : Fin 2, (1 / 2 : ℝ) ≤ (match k with
        | 0 => α₀ i
        | m + 1 => step0 (distStepDev (distTwoPointIter (fun _ ↦ step0) W g α₀ x₀) m i)
            (distGradDev g (distTwoPointIter (fun _ ↦ step0) W g α₀ x₀) m i)) ∧
        (match k with
        | 0 => α₀ i
        | m + 1 => step0 (distStepDev (distTwoPointIter (fun _ ↦ step0) W g α₀ x₀) m i)
            (distGradDev g (distTwoPointIter (fun _ ↦ step0) W g α₀ x₀) m i)) ≤ 2 / 3) := by
  intro W g α₀ x₀
  have hW : W ∈ doublyStochastic ℝ (Fin 2) :=
    Optimization.twoAgentMixMatrix_mem_doublyStochastic (by norm_num) (by norm_num)
  induction k with
  | zero =>
    have hbd1 := witnessDPhi_pos_bounds (x := 1) one_pos
    refine ⟨1, 1 - (1 / 2 : ℝ) * witnessDPhi 1, ?_, by linarith, by linarith, le_rfl,
      fun _ ↦ by norm_num⟩
    rw [distTwoPointState_zero]
    ext1
    · ext i; dsimp only; rw [distConsensusStep_apply, Optimization.mixAgents_const hW 1 i]; rfl
    · rfl
  | succ k ih =>
    rcases ih with ⟨c, c', hk, hc'0, hc'c, hc1, _⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope witnessDPhi witnessDDPhi hc'c
      (fun z _ ↦ (hasDerivAt_witnessDPhi z).continuousAt.continuousWithinAt)
      (fun z _ ↦ hasDerivAt_witnessDPhi z)
    have hdd := witnessDDPhi_bounds ξ
    have hdd_pos : 0 < witnessDDPhi ξ := by linarith
    have hc'0_lt_dd : witnessDPhi c' / c' < witnessDDPhi ξ :=
      witnessDPhi_div_lt_witnessDDPhi hc'0 hξ.1
    have hs_ne : c' - c ≠ 0 := sub_ne_zero.2 hc'c.ne
    have hy_eq : witnessDPhi c' - witnessDPhi c = witnessDDPhi ξ * (c' - c) := by
      have h1 : witnessDPhi c - witnessDPhi c' = witnessDDPhi ξ * (c - c') := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 hc'c.ne')]
      linarith
    have hy_ne : witnessDPhi c' - witnessDPhi c ≠ 0 := by
      rw [hy_eq]; exact mul_ne_zero hdd_pos.ne' hs_ne
    set a : ℝ := step0 (c' - c) (witnessDPhi c' - witnessDPhi c)
    have ha_eq : a = 1 / witnessDDPhi ξ := by
      rw [show a = step0 (c' - c) (witnessDPhi c' - witnessDPhi c) from rfl,
        hstep _ _ hs_ne hy_ne, hy_eq]
      field_simp [hs_ne, hdd_pos.ne']
    have ha_lo : (1 / 2 : ℝ) ≤ a := by
      rw [ha_eq, le_div_iff₀ hdd_pos]; linarith [hdd.2]
    have ha_hi : a ≤ 2 / 3 := by
      rw [ha_eq, div_le_iff₀ hdd_pos]; linarith [hdd.1]
    have hdc'_pos : 0 < witnessDPhi c' := by linarith [(witnessDPhi_pos_bounds hc'0).1]
    have hc''_pos : 0 < c' - a * witnessDPhi c' := by
      have hlt : a * (witnessDPhi c' / c') < 1 := by
        rw [ha_eq, one_div_mul_eq_div, div_lt_one hdd_pos]; exact hc'0_lt_dd
      have hmul := mul_lt_mul_of_pos_left hlt hc'0
      rw [mul_one, ← mul_assoc, mul_comm c' a, mul_assoc, mul_div_cancel₀ _ hc'0.ne'] at hmul
      linarith
    have hc''_lt : c' - a * witnessDPhi c' < c' := by
      have ha_pos : 0 < a := by linarith
      linarith [mul_pos ha_pos hdc'_pos]
    refine ⟨c', c' - a * witnessDPhi c', ?_, hc''_pos, hc''_lt, by linarith, fun i ↦ ?_⟩
    · rw [distTwoPointState_succ, hk]; dsimp only
      ext1
      · ext i; dsimp only; rw [distConsensusStep_apply, Optimization.mixAgents_const hW c' i]; rfl
      · rfl
    · dsimp only
      have hst : distStepDev (distTwoPointIter (fun _ ↦ step0) W g α₀ x₀) k i = c' - c := by
        rw [distStepDev_apply, distTwoPointIter_apply, distTwoPointIter_apply, hk]
        change (distTwoPointState (fun _ ↦ step0) W g α₀ x₀ (k + 1)).2 i - c = c' - c
        rw [distTwoPointState_succ, hk]
      have hgr : distGradDev g (distTwoPointIter (fun _ ↦ step0) W g α₀ x₀) k i =
          witnessDPhi c' - witnessDPhi c := by
        rw [distGradDev_apply, distTwoPointIter_apply, distTwoPointIter_apply, hk]
        change witnessDPhi ((distTwoPointState (fun _ ↦ step0) W g α₀ x₀ (k + 1)).2 i) -
            witnessDPhi c = witnessDPhi c' - witnessDPhi c
        rw [distTwoPointState_succ, hk]
      rw [hst, hgr]
      exact ⟨ha_lo, ha_hi⟩

/-- Non-degenerate exact-collapse witness for `lemma_bounds_neighborhood1_repaired`,
`lemma_bounds_neighborhood2_repaired`, `theorem_main_result_repaired`, and
`corollary_main_result_safeguarded_bb` on `ℝ` (`n = 2`, `μ = 1 < L = 2`, `αMin = 1 / 2`,
`αMax = 2 / 3`, `ρ = 5 / 6 < 1`, `G = 2 > 0`, `agentMean x₀ = 1 ≠ 0`). -/
theorem distributed_exact_collapse_nonvacuity_witness :
    let W := Optimization.twoAgentMixMatrix (1 / 4 : ℝ)
    let f : Fin 2 → ℝ → ℝ := fun _ x ↦ (7 / 8 : ℝ) * x ^ 2 - (1 / 4 : ℝ) * √(1 + x ^ 2)
    let g : Fin 2 → ℝ → ℝ := fun _ x ↦ (7 / 4 : ℝ) * x - (1 / 4 : ℝ) * (x / √(1 + x ^ 2))
    let α₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x₀ : Fin 2 → ℝ := fun _ ↦ 1
    let x₁ := distBB1Iter W g α₀ x₀
    let x₂ := distBB2Iter W g α₀ x₀
    let xs₁ := distSafeguardedBB1Iter W (fun _ ↦ 1 / 2) (fun _ ↦ 2 / 3) g α₀ x₀
    let xs₂ := distSafeguardedBB2Iter W (fun _ ↦ 1 / 2) (fun _ ↦ 2 / 3) g α₀ x₀
    StrongConvexOn Set.univ (1 : ℝ) (fun z ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) ∧
    (∀ i : Fin 2, TauCeti.HasLipschitzGrad (2 : ℝ) (f i) (g i)) ∧
    IsMinOn (fun z ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) Set.univ (0 : ℝ) ∧
    (0 : ℝ) < 2 ∧ Optimization.agentMean x₀ ≠ 0 ∧
    Optimization.consensusEnergy x₀ = 0 ∧ (∀ i j : Fin 2, α₀ i = α₀ j) ∧
    (∀ i j : Fin 2, g i = g j) ∧
    (∀ k : ℕ, Optimization.consensusEnergy (x₁ k) = 0 ∧
      Optimization.consensusEnergy (x₂ k) = 0 ∧
      Optimization.consensusEnergy (xs₁ k) = 0 ∧
      Optimization.consensusEnergy (xs₂ k) = 0) ∧
    (∀ k i, ‖x₁ k i - 0‖ ≤ (5 / 6 : ℝ) ^ k * ‖Optimization.agentMean x₀ - 0‖ ∧
      ‖x₂ k i - 0‖ ≤ (5 / 6 : ℝ) ^ k * ‖Optimization.agentMean x₀ - 0‖ ∧
      ‖xs₁ k i - 0‖ ≤ (5 / 6 : ℝ) ^ k * ‖Optimization.agentMean x₀ - 0‖ ∧
      ‖xs₂ k i - 0‖ ≤ (5 / 6 : ℝ) ^ k * ‖Optimization.agentMean x₀ - 0‖) := by
  intro W f g α₀ x₀ x₁ x₂ xs₁ xs₂
  have hf_eq : f = fun _ ↦ witnessPhi := rfl
  have hg_def : g = fun _ ↦ witnessDPhi := rfl
  have hW : W ∈ doublyStochastic ℝ (Fin 2) :=
    Optimization.twoAgentMixMatrix_mem_doublyStochastic (by norm_num) (by norm_num)
  have hop : ∀ u : EuclideanSpace ℝ (Fin 2),
      ‖(W - Optimization.centeringMatrix 2).toEuclideanLin u‖ ≤ (1 / 2 : ℝ) * ‖u‖ := fun u ↦ by
    have h := Optimization.opNorm_twoAgentMixMatrix_sub_centering (1 / 4 : ℝ) u
    rw [show |(1 : ℝ) - 2 * (1 / 4)| = 1 / 2 by norm_num] at h
    simpa only [W, map_sub, LinearMap.sub_apply] using h
  have hf_avg : StrongConvexOn Set.univ (1 : ℝ) (fun z ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) := by
    have heq : (fun z : ℝ ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) = witnessPhi := by
      ext z; simp only [hf_eq, Fin.sum_univ_two]; ring
    rw [heq]; exact strongConvexOn_witnessPhi
  have hmin_avg : IsMinOn (fun z ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) Set.univ (0 : ℝ) := by
    have heq : (fun z : ℝ ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) = witnessPhi := by
      ext z; simp only [hf_eq, Fin.sum_univ_two]; ring
    rw [heq]; exact isMinOn_witnessPhi
  have hgrad : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (2 : ℝ) (f i) (g i) := fun _ ↦ by
    change TauCeti.HasLipschitzGrad 2 witnessPhi witnessDPhi
    exact hasLipschitzGrad_witnessPhi
  have hstep1 : ∀ s y : ℝ, s ≠ 0 → y ≠ 0 → Optimization.bbStepLong s y = s / y :=
    fun s y hs hy ↦ by
      rw [Optimization.bbStepLong_def, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      field_simp [hs, hy]
  have hstep2 : ∀ s y : ℝ, s ≠ 0 → y ≠ 0 → Optimization.bbStepShort s y = s / y :=
    fun s y hs hy ↦ by
      rw [Optimization.bbStepShort_def, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      field_simp [hs, hy]
  have htr1 := fun k ↦ witnessPhi_traj_inv Optimization.bbStepLong hstep1 k
  have htr2 := fun k ↦ witnessPhi_traj_inv Optimization.bbStepShort hstep2 k
  have hα1 : ∀ k i, (1 / 2 : ℝ) ≤ distBBStep1 g α₀ x₁ k i ∧
      distBBStep1 g α₀ x₁ k i ≤ 2 / 3 := fun k i ↦ by
    obtain ⟨_, _, _, _, _, _, hbd⟩ := htr1 k
    rw [distBBStep1_def]
    cases k with | zero => exact hbd i | succ m => exact hbd i
  have hα2 : ∀ k i, (1 / 2 : ℝ) ≤ distBBStep2 g α₀ x₂ k i ∧
      distBBStep2 g α₀ x₂ k i ≤ 2 / 3 := fun k i ↦ by
    obtain ⟨_, _, _, _, _, _, hbd⟩ := htr2 k
    rw [distBBStep2_def]
    cases k with | zero => exact hbd i | succ m => exact hbd i
  have hg_step : ∀ (step0 : ℝ → ℝ → ℝ)
      (hstep : ∀ s y : ℝ, s ≠ 0 → y ≠ 0 → step0 s y = s / y) (k : ℕ) (j : Fin 2),
      ‖g j (distTwoPointIter (fun _ ↦ step0) W g α₀ x₀ k j)‖ ≤ (2 : ℝ) := fun step0 hstep k j ↦ by
    obtain ⟨c, c', hk, hc'0, hc'c, hc1, _⟩ := witnessPhi_traj_inv step0 hstep k
    have hc_pos : 0 < c := hc'0.trans hc'c
    have hval : distTwoPointIter (fun _ ↦ step0) W g α₀ x₀ k j = c := by
      rw [distTwoPointIter_apply, hg_def, hk]
    rw [hval, show g j c = witnessDPhi c from rfl, Real.norm_eq_abs]
    have hbd := witnessDPhi_pos_bounds hc_pos
    rw [abs_of_pos (by linarith)]
    linarith
  have hg1 : ∀ k j, ‖g j (x₁ k j)‖ ≤ (2 : ℝ) := hg_step Optimization.bbStepLong hstep1
  have hg2 : ∀ k j, ‖g j (x₂ k j)‖ ≤ (2 : ℝ) := hg_step Optimization.bbStepShort hstep2
  have hce0 : Optimization.consensusEnergy x₀ = 0 := Optimization.consensusEnergy_const 1
  have hα0_eq : ∀ i j : Fin 2, α₀ i = α₀ j := fun _ _ ↦ rfl
  have hg_eq : ∀ i j : Fin 2, g i = g j := fun _ _ ↦ rfl
  have hmain := theorem_main_result_repaired (n := 2) (by decide) hW hop (by norm_num)
    (by norm_num) (by norm_num) hf_avg hgrad hmin_avg α₀ (αMin := 1 / 2) (αMax := 2 / 3)
    (by norm_num) (by norm_num) (by rw [bbStepUpperBound_def]; norm_num) x₀ hα1 hα2
    (by norm_num) (G := 2) (by norm_num) hg1 hg2
  obtain ⟨hce12, hx1_le, hx2_le⟩ := hmain.2.2.2.2.2 hce0 hα0_eq hg_eq
  have hstate_xs1 : ∀ k : ℕ,
      distTwoPointState (fun _ ↦ Optimization.distBBStep (1 / 2) (2 / 3)) W g
        (fun i ↦ min (2 / 3) (max (1 / 2) (α₀ i))) x₀ k =
      distTwoPointState (fun _ ↦ Optimization.bbStepLong) W g α₀ x₀ k := by
    intro k
    induction k with
    | zero =>
      simp only [distTwoPointState_zero]
      congr 2; ext i; dsimp only [α₀]; norm_num
    | succ k ih =>
      rw [distTwoPointState_succ, ih, distTwoPointState_succ]
      obtain ⟨c, c', hk, _, hc'c, _, _⟩ := htr1 k
      rw [← hg_def] at hk
      change (let p := distTwoPointState (fun _ ↦ Optimization.bbStepLong) W g α₀ x₀ k
        (distConsensusStep W g (fun i ↦ Optimization.distBBStep (1 / 2) (2 / 3)
          (p.1 i - p.2 i) (g i (p.1 i) - g i (p.2 i))) p.1, p.1)) = _
      rw [hk]
      dsimp only
      have hα_mem := hα1 (k + 1)
      have hα_eq : (fun i : Fin 2 ↦ Optimization.distBBStep (1 / 2) (2 / 3) (c' - c)
          (g i c' - g i c)) =
          fun i : Fin 2 ↦ Optimization.bbStepLong (c' - c) (g i c' - g i c) := by
        ext i
        have hmem_i := hα_mem i
        have hst_eq : distStepDev x₁ k i = c' - c := by
          simp only [x₁, distStepDev_apply, distBB1Iter_eq_distTwoPointIter, distTwoPointIter_apply]
          rw [hk]
          change (distTwoPointState (fun _ ↦ Optimization.bbStepLong) W g α₀ x₀ (k + 1)).2 i - c =
            c' - c
          rw [distTwoPointState_succ, hk]
        have hgr_eq : distGradDev g x₁ k i = g i c' - g i c := by
          simp only [x₁, distGradDev_apply, distBB1Iter_eq_distTwoPointIter, distTwoPointIter_apply]
          rw [hk]
          change g i ((distTwoPointState (fun _ ↦ Optimization.bbStepLong) W g α₀ x₀ (k + 1)).2 i) -
            g i c = g i c' - g i c
          rw [distTwoPointState_succ, hk]
        rw [distBBStep1_succ, hst_eq, hgr_eq] at hmem_i
        obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope witnessDPhi witnessDDPhi hc'c
          (fun z _ ↦ (hasDerivAt_witnessDPhi z).continuousAt.continuousWithinAt)
          (fun z _ ↦ hasDerivAt_witnessDPhi z)
        have hdd_pos : 0 < witnessDDPhi ξ := by linarith [(witnessDDPhi_bounds ξ).1]
        have hy_eq : witnessDPhi c' - witnessDPhi c = witnessDDPhi ξ * (c' - c) := by
          have h1 : witnessDPhi c - witnessDPhi c' = witnessDDPhi ξ * (c - c') := by
            rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 hc'c.ne')]
          linarith
        have hinner_pos : 0 < ⟪c' - c, g i c' - g i c⟫_ℝ := by
          rw [RCLike.inner_apply, conj_trivial,
            show g i c' - g i c = witnessDDPhi ξ * (c' - c) from hy_eq,
            show (witnessDDPhi ξ * (c' - c)) * (c' - c) = witnessDDPhi ξ * (c' - c) ^ 2 by ring]
          exact mul_pos hdd_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hc'c.ne))
        simp only [Optimization.distBBStep_def, hinner_pos, ↓reduceIte,
          ← Optimization.bbStepLong_def, max_eq_right hmem_i.1, min_eq_right hmem_i.2]
      rw [hα_eq]
  have hxs1_eq : ∀ k, xs₁ k = x₁ k := fun k ↦ by
    change (distTwoPointState (fun _ ↦ Optimization.distBBStep (1 / 2) (2 / 3)) W g
      (fun i ↦ min (2 / 3) (max (1 / 2) (α₀ i))) x₀ k).2 =
      (distTwoPointState (fun _ ↦ Optimization.bbStepLong) W g α₀ x₀ k).2
    rw [hstate_xs1 k]
  have hstate_xs2 : ∀ k : ℕ,
      distTwoPointState
        (fun _ s y ↦ Optimization.distBBStep (1 / 2) (2 / 3) (Optimization.bbStepShort s y • y) y)
        W g (fun i ↦ min (2 / 3) (max (1 / 2) (α₀ i))) x₀ k =
      distTwoPointState (fun _ ↦ Optimization.bbStepShort) W g α₀ x₀ k := by
    intro k
    induction k with
    | zero =>
      simp only [distTwoPointState_zero]
      congr 2; ext i; dsimp only [α₀]; norm_num
    | succ k ih =>
      rw [distTwoPointState_succ, ih, distTwoPointState_succ]
      obtain ⟨c, c', hk, _, hc'c, _, _⟩ := htr2 k
      rw [← hg_def] at hk
      change (let p := distTwoPointState (fun _ ↦ Optimization.bbStepShort) W g α₀ x₀ k
        (distConsensusStep W g (fun i ↦ Optimization.distBBStep (1 / 2) (2 / 3)
          (Optimization.bbStepShort (p.1 i - p.2 i) (g i (p.1 i) - g i (p.2 i)) •
            (g i (p.1 i) - g i (p.2 i))) (g i (p.1 i) - g i (p.2 i))) p.1, p.1)) = _
      rw [hk]
      dsimp only
      have hα_mem := hα2 (k + 1)
      have hα_eq : (fun i : Fin 2 ↦ Optimization.distBBStep (1 / 2) (2 / 3)
          (Optimization.bbStepShort (c' - c) (g i c' - g i c) • (g i c' - g i c))
          (g i c' - g i c)) =
          fun i : Fin 2 ↦ Optimization.bbStepShort (c' - c) (g i c' - g i c) := by
        ext i
        have hmem_i := hα_mem i
        have hst_eq : distStepDev x₂ k i = c' - c := by
          simp only [x₂, distStepDev_apply, distBB2Iter_eq_distTwoPointIter, distTwoPointIter_apply]
          rw [hk]
          change (distTwoPointState (fun _ ↦ Optimization.bbStepShort) W g α₀ x₀ (k + 1)).2 i -
            c = c' - c
          rw [distTwoPointState_succ, hk]
        have hgr_eq : distGradDev g x₂ k i = g i c' - g i c := by
          simp only [x₂, distGradDev_apply, distBB2Iter_eq_distTwoPointIter, distTwoPointIter_apply]
          rw [hk]
          change g i ((distTwoPointState (fun _ ↦ Optimization.bbStepShort) W g α₀ x₀ (k + 1)).2 i)
            - g i c = g i c' - g i c
          rw [distTwoPointState_succ, hk]
        rw [distBBStep2_succ, hst_eq, hgr_eq] at hmem_i
        obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope witnessDPhi witnessDDPhi hc'c
          (fun z _ ↦ (hasDerivAt_witnessDPhi z).continuousAt.continuousWithinAt)
          (fun z _ ↦ hasDerivAt_witnessDPhi z)
        have hdd_pos : 0 < witnessDDPhi ξ := by linarith [(witnessDDPhi_bounds ξ).1]
        have hy_eq : witnessDPhi c' - witnessDPhi c = witnessDDPhi ξ * (c' - c) := by
          have h1 : witnessDPhi c - witnessDPhi c' = witnessDDPhi ξ * (c - c') := by
            rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 hc'c.ne')]
          linarith
        have hy_ne : g i c' - g i c ≠ 0 := by
          change witnessDPhi c' - witnessDPhi c ≠ 0
          rw [hy_eq]; exact mul_ne_zero hdd_pos.ne' (sub_ne_zero.2 hc'c.ne)
        have hshort_pos : 0 < Optimization.bbStepShort (c' - c) (g i c' - g i c) := by
          linarith [hmem_i.1]
        have hinner_pos : 0 < ⟪Optimization.bbStepShort (c' - c) (g i c' - g i c) •
            (g i c' - g i c), g i c' - g i c⟫_ℝ := by
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
          exact mul_pos hshort_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hy_ne))
        have hbb1_eq : Optimization.bbStepLong
            (Optimization.bbStepShort (c' - c) (g i c' - g i c) • (g i c' - g i c))
            (g i c' - g i c) =
            Optimization.bbStepShort (c' - c) (g i c' - g i c) := by
          rw [Optimization.bbStepLong_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            real_inner_smul_left, real_inner_self_eq_norm_sq]
          have hn0 : ‖g i c' - g i c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hy_ne)
          field_simp [hshort_pos.ne', hn0]
        simp only [Optimization.distBBStep_def, hinner_pos, ↓reduceIte,
          ← Optimization.bbStepLong_def, hbb1_eq, max_eq_right hmem_i.1, min_eq_right hmem_i.2]
      rw [hα_eq]
  have hxs2_eq : ∀ k, xs₂ k = x₂ k := fun k ↦ by
    change (distTwoPointState
      (fun _ s y ↦ Optimization.distBBStep (1 / 2) (2 / 3) (Optimization.bbStepShort s y • y) y)
      W g (fun i ↦ min (2 / 3) (max (1 / 2) (α₀ i))) x₀ k).2 =
      (distTwoPointState (fun _ ↦ Optimization.bbStepShort) W g α₀ x₀ k).2
    rw [hstate_xs2 k]
  have hsafe := corollary_main_result_safeguarded_bb (n := 2) (by decide) hW hop (by norm_num)
    (by norm_num) (by norm_num) hf_avg hgrad hmin_avg α₀ (αMin := 1 / 2) (αMax := 2 / 3)
    (by norm_num) (by norm_num) (by rw [bbStepUpperBound_def]; norm_num) x₀
    (by norm_num) (G := 2) (by norm_num)
    (fun k j ↦ by change ‖g j (xs₁ k j)‖ ≤ 2; rw [hxs1_eq k]; exact hg1 k j)
    (fun k j ↦ by change ‖g j (xs₂ k j)‖ ≤ 2; rw [hxs2_eq k]; exact hg2 k j)
  obtain ⟨hces, hxs1_le, hxs2_le⟩ := hsafe.2.2.2.2.2 hce0 hα0_eq hg_eq
  have hmean1 : Optimization.agentMean x₀ = 1 := Optimization.agentMean_const (by decide) 1
  have hρ_eq : max (1 - (1 : ℝ) * (1 / 2) + (2 : ℝ) * (2 / 3 - 1 / 2)) 0 = 5 / 6 := by norm_num
  simp only [hρ_eq] at hx1_le hx2_le hxs1_le hxs2_le
  exact ⟨hf_avg, hgrad, hmin_avg, by norm_num, by rw [hmean1]; norm_num, hce0, hα0_eq, hg_eq,
    fun k ↦ ⟨(hce12 k).1, (hce12 k).2, (hces k).1, (hces k).2⟩,
    fun k i ↦ ⟨hx1_le k i, hx2_le k i, hxs1_le k i, hxs2_le k i⟩⟩

end QuadraticSimulation

end Papers.arxiv_2206_09285

end
