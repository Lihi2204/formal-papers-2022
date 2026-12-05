module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iyanuoluwa Emiola, "Q-linear Convergence of
   Distributed Optimization with Barzilai-Borwein Step Sizes", arXiv:2206.09285,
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
public import Papers.arxiv_2206_09285.CentralizedBB
public import Papers.arxiv_2206_09285.DistributedBB

import PaperLib.Optimization.FirstOrder.BarzilaiBorwein
import PaperLib.Optimization.FirstOrder.HeavyBall
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity

/-!
# Quadratic Simulation Formulations & Witness (arXiv:2206.09285, Section 7)

Formalization under standard Lean axioms of the centralized least-squares objective and
separable distributed quadratic objective from Section 7 of Emiola (2022), `arXiv:2206.09285`,
together with exact Fréchet gradients, strong convexity and Lipschitz-gradient bounds, the
exact global minimizer formula, and a concrete two-agent `EuclideanSpace ℝ (Fin 2)` witness
verifying joint satisfiability and Q-linear convergence.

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
- **Two-agent witness**: `distributed_bb_nonvacuity_witness`.

## Source correspondence

- Equation `(25)`: `centralizedLeastSquaresObj`,
  `hasFDerivAt_centralizedLeastSquaresObj`, `hasGradientAt_centralizedLeastSquaresObj`,
  `strongConvexOn_centralizedLeastSquaresObj`, `hasLipschitzGrad_centralizedLeastSquaresObj`.
- Equations `(26)–(28)`: `distQuadraticLocalObj`, `distQuadraticObj`,
  `hasFDerivAt_distQuadraticLocalObj`, `hasGradientAt_distQuadraticLocalObj`,
  `hasFDerivAt_distQuadraticObj`, `hasGradientAt_distQuadraticObj`,
  `strongConvexOn_distQuadraticLocalObj`, `hasLipschitzGrad_distQuadraticLocalObj`,
  `isMinOn_distQuadraticObj_iff`, `distributed_bb_nonvacuity_witness`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_09285

open Filter Finset Matrix Optimization Set TauCeti
open scoped InnerProductSpace MatrixOrder RealInnerProductSpace

section QuadraticSimulation

/-- Centralized linear least-squares objective `f(x) = ‖A x - b‖₂^2` on
`EuclideanSpace ℝ (Fin p)`. -/
def centralizedLeastSquaresObj {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (b x : EuclideanSpace ℝ (Fin p)) : ℝ := ‖A.toEuclideanLin x - b‖ ^ 2

/-- Definitional unfolding of `centralizedLeastSquaresObj`. -/
theorem centralizedLeastSquaresObj_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (b x : EuclideanSpace ℝ (Fin p)) :
    centralizedLeastSquaresObj A b x = ‖A.toEuclideanLin x - b‖ ^ 2 := rfl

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
def distQuadraticLocalObj {n p : ℕ} (A : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * (⟪x, (A i).toEuclideanLin x⟫_ℝ + ⟪b i, x⟫_ℝ)

/-- Definitional unfolding of `distQuadraticLocalObj`. -/
theorem distQuadraticLocalObj_def {n p : ℕ} (A : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    distQuadraticLocalObj A b i x =
      (1 / 2 : ℝ) * (⟪x, (A i).toEuclideanLin x⟫_ℝ + ⟪b i, x⟫_ℝ) := rfl

/-- Separable distributed quadratic objective `f(x) = ∑ i, distQuadraticLocalObj A b i x`. -/
def distQuadraticObj {n p : ℕ} (A : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : Fin n, distQuadraticLocalObj A b i x

/-- Definitional unfolding of `distQuadraticObj`. -/
theorem distQuadraticObj_def {n p : ℕ} (A : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin p)) :
    distQuadraticObj A b x = ∑ i : Fin n, distQuadraticLocalObj A b i x := rfl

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
    | zero => rfl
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

end QuadraticSimulation

end Papers.arxiv_2206_09285

end
