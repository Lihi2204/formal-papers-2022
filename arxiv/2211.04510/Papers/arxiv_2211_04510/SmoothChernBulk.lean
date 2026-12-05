module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.SmoothChernSharp
public import Papers.arxiv_2211_04510.PolarStokes

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Bulk Jacobian Integral Limit for the Smooth Noncommutative Chern Number

Formalizes the bulk gradient integral limit (Appendix B, Eqs. B.2–B.3) of Fan, Zhang, and Gu
(`arXiv:2211.04510v1`).

## Main declarations

- `pow_P_diagMulOp_sub_matrixExpBound`: exponential off-diagonal $O(1 / L^2)$ bound for
  $(P f P)^m - P f^m P$ (Appendix B, `main.tex:916`).
- `comm_pow_P_diagMulOp_site_bound`: site-wise $O(1 / L^3)$ diagonal difference bound between
  $P f_0 P [(P f_1 P)^m, (P f_2 P)^n]$ and $P f_0 P [P f_1^m P, P f_2^n P]$.
- `bulk_gradient_integral_limit`: bulk Jacobian integral limit for compactly supported $f_0$
  (Appendix B, Eqs. B.2–B.3).

## Source correspondence

`main.tex`, Appendix B, Eqs. (B.2)–(B.3) (`main.tex:841, 852, 916`).
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace MeasureTheory
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

private def siteZ {σ : Type*} (r : ℝ) : ℝ :=
  ∑' l : LatticeSite σ, Real.exp (-r * latNorm l.1)

private lemma siteZ_nonneg {σ : Type*} (r : ℝ) : 0 ≤ siteZ (σ := σ) r :=
  tsum_nonneg fun _ ↦ Real.exp_nonneg _

private lemma partialX_rescale_sv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (L : ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ f (q.1 / L, q.2 / L)) p = L⁻¹ * partialX f (p.1 / L, p.2 / L) := by
  rw [partialX_def, partialX_eq_fderiv hf]
  have hx : HasDerivAt (fun x : ℝ ↦ x / L) L⁻¹ p.1 := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id p.1).mul_const L⁻¹
  have h2 := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt p.1
    (hx.prodMk (hasDerivAt_const p.1 (p.2 / L)))
  rw [show (fun x : ℝ ↦ f ((x, p.2).1 / L, (x, p.2).2 / L)) =
      f ∘ fun x ↦ (x / L, p.2 / L) from rfl,
    h2.deriv, show ((L⁻¹ : ℝ), (0 : ℝ)) = L⁻¹ • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, smul_eq_mul]

private lemma partialY_rescale_sv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (L : ℝ) (p : ℝ × ℝ) :
    partialY (fun q ↦ f (q.1 / L, q.2 / L)) p = L⁻¹ * partialY f (p.1 / L, p.2 / L) := by
  rw [partialY_def, partialY_eq_fderiv hf]
  have hy : HasDerivAt (fun y : ℝ ↦ y / L) L⁻¹ p.2 := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id p.2).mul_const L⁻¹
  have h2 := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 (p.1 / L)).prodMk hy)
  rw [show (fun y : ℝ ↦ f ((p.1, y).1 / L, (p.1, y).2 / L)) =
      f ∘ fun y ↦ (p.1 / L, y / L) from rfl,
    h2.deriv, show ((0 : ℝ), (L⁻¹ : ℝ)) = L⁻¹ • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, smul_eq_mul]

private lemma partialX_const_mul_rescale {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g)
    (c L : ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ c * g (q.1 / L, q.2 / L)) p = c * L⁻¹ * partialX g (p.1 / L, p.2 / L) := by
  have hc : partialX (fun q ↦ c * g (q.1 / L, q.2 / L)) p =
      c * partialX (fun q ↦ g (q.1 / L, q.2 / L)) p := by
    rw [partialX_def, partialX_def, deriv_const_mul]
    exact hg.differentiableAt.comp p.1
      ((differentiableAt_id.div_const L).prodMk (differentiableAt_const (p.2 / L)))
  rw [hc, partialX_rescale_sv hg L p, mul_assoc]

private lemma partialY_const_mul_rescale {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g)
    (c L : ℝ) (p : ℝ × ℝ) :
    partialY (fun q ↦ c * g (q.1 / L, q.2 / L)) p = c * L⁻¹ * partialY g (p.1 / L, p.2 / L) := by
  have hc : partialY (fun q ↦ c * g (q.1 / L, q.2 / L)) p =
      c * partialY (fun q ↦ g (q.1 / L, q.2 / L)) p := by
    rw [partialY_def, partialY_def, deriv_const_mul]
    exact hg.differentiableAt.comp p.2
      ((differentiableAt_const (p.1 / L)).prodMk (differentiableAt_id.div_const L))
  rw [hc, partialY_rescale_sv hg L p, mul_assoc]

private def rescaleSV (f : SlowVaryingFn 1) {L : ℝ} (hL : 0 < L) : SlowVaryingFn L where
  toFun p := f.toFun (p.1 / L, p.2 / L)
  scale_pos := hL
  contDiff := f.contDiff.comp ((contDiff_fst.div_const L).prodMk (contDiff_snd.div_const L))
  bound₀ := f.bound₀; bound₁ := f.bound₁; bound₂ := f.bound₂
  bound₀_nonneg := f.bound₀_nonneg; bound₁_nonneg := f.bound₁_nonneg
  bound₂_nonneg := f.bound₂_nonneg
  norm_le p := f.norm_le (p.1 / L, p.2 / L)
  partialX_le p := by
    rw [partialX_rescale_sv (f.contDiff.differentiable (by decide)) L p, abs_mul,
      abs_of_pos (inv_pos.mpr hL), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by simpa using f.partialX_le (p.1 / L, p.2 / L)) hL.le
  partialY_le p := by
    rw [partialY_rescale_sv (f.contDiff.differentiable (by decide)) L p, abs_mul,
      abs_of_pos (inv_pos.mpr hL), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by simpa using f.partialY_le (p.1 / L, p.2 / L)) hL.le
  partialXX_le p := by
    have hf1 := f.contDiff.differentiable (by decide)
    have hpx := (contDiff_partialX f.contDiff).differentiable one_ne_zero
    rw [show partialX (fun q ↦ f.toFun (q.1 / L, q.2 / L)) =
        fun q ↦ L⁻¹ * partialX f.toFun (q.1 / L, q.2 / L) from funext (partialX_rescale_sv hf1 L),
      partialX_const_mul_rescale hpx L⁻¹ L p, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hL),
      show L⁻¹ * L⁻¹ * |partialX (partialX f.toFun) (p.1 / L, p.2 / L)| =
        |partialX (partialX f.toFun) (p.1 / L, p.2 / L)| / L ^ 2 by ring]
    exact div_le_div_of_nonneg_right
      (by simpa using f.partialXX_le (p.1 / L, p.2 / L)) (sq_nonneg L)
  partialXY_le p := by
    have hf1 := f.contDiff.differentiable (by decide)
    have hpy := (contDiff_partialY f.contDiff).differentiable one_ne_zero
    rw [show partialY (fun q ↦ f.toFun (q.1 / L, q.2 / L)) =
        fun q ↦ L⁻¹ * partialY f.toFun (q.1 / L, q.2 / L) from funext (partialY_rescale_sv hf1 L),
      partialX_const_mul_rescale hpy L⁻¹ L p, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hL),
      show L⁻¹ * L⁻¹ * |partialX (partialY f.toFun) (p.1 / L, p.2 / L)| =
        |partialX (partialY f.toFun) (p.1 / L, p.2 / L)| / L ^ 2 by ring]
    exact div_le_div_of_nonneg_right
      (by simpa using f.partialXY_le (p.1 / L, p.2 / L)) (sq_nonneg L)
  partialYY_le p := by
    have hf1 := f.contDiff.differentiable (by decide)
    have hpy := (contDiff_partialY f.contDiff).differentiable one_ne_zero
    rw [show partialY (fun q ↦ f.toFun (q.1 / L, q.2 / L)) =
        fun q ↦ L⁻¹ * partialY f.toFun (q.1 / L, q.2 / L) from funext (partialY_rescale_sv hf1 L),
      partialY_const_mul_rescale hpy L⁻¹ L p, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hL),
      show L⁻¹ * L⁻¹ * |partialY (partialY f.toFun) (p.1 / L, p.2 / L)| =
        |partialY (partialY f.toFun) (p.1 / L, p.2 / L)| / L ^ 2 by ring]
    exact div_le_div_of_nonneg_right
      (by simpa using f.partialYY_le (p.1 / L, p.2 / L)) (sq_nonneg L)

private lemma rescaleSV_eq_rescale (f : SlowVaryingFn 1) {L : ℝ} (hL : 0 < L) :
    (f.rescale hL).toFun = (rescaleSV f hL).toFun :=
  funext (f.rescale_apply hL)

/-! ### Section 1: Higher-order power linearization (Appendix B, `main.tex:916`) -/

section PowerLinearization

private lemma pow_sub_pow_le {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (k : ℕ) :
    |a ^ (k + 1) - b ^ (k + 1)| ≤ ((k + 1 : ℕ) : ℝ) * M ^ k * |a - b| := by
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a ^ (k + 2) - b ^ (k + 2) =
        (a - b) * a ^ (k + 1) + b * (a ^ (k + 1) - b ^ (k + 1)) by ring]
    have h1 : |(a - b) * a ^ (k + 1)| ≤ M ^ (k + 1) * |a - b| := by
      rw [abs_mul, abs_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha _) (abs_nonneg _)
    have h2 : |b * (a ^ (k + 1) - b ^ (k + 1))| ≤ ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * |a - b| := by
      rw [abs_mul]; exact (mul_le_mul hb ih (abs_nonneg _) hM).trans_eq (by rw [pow_succ]; ring)
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by push_cast; ring))

private lemma P_sand_diagMulOp_matrixExpBound {σ : Type*} [Fintype σ] (P : GappedProjector σ) :
    ∃ K ≥ 0, ∃ r > 0, ∀ {L : ℝ} (f : SlowVaryingFn L),
      MatrixExpBound (P.op * diagMulOp (σ := σ) f.toFun * P.op) (K * f.bound₀) r := by
  let r₀ : ℝ := 1 / P.corrLength; have hr₀ : 0 < r₀ := div_pos zero_lt_one P.corrLength_pos
  let r₁ : ℝ := min r₀ r₀ / 2; have hr₁ : 0 < r₁ := half_pos (lt_min hr₀ hr₀)
  let r₂ : ℝ := min r₁ r₀ / 2; have hr₂ : 0 < r₂ := half_pos (lt_min hr₁ hr₀)
  have hz1 := siteZ_nonneg (σ := σ) r₁; have hz2 := siteZ_nonneg (σ := σ) r₂
  refine ⟨P.decayConst ^ 2 * siteZ (σ := σ) r₁ * siteZ (σ := σ) r₂, by positivity, r₂, hr₂,
    fun {L} f ↦ ?_⟩
  have hP := MatrixExpBound.of_gappedProjector P
  exact ((hP.mul (MatrixExpBound.of_diagMulOp (σ := σ) f.bound₀_nonneg f.norm_le hr₀)).mul
    hP).mono_const (le_of_eq (by dsimp [siteZ, r₂, r₁, r₀]; ring))

private lemma P_comm_comm_P_of_lipschitz {σ : Type*} [Fintype σ] (P : GappedProjector σ) :
    ∃ K ≥ 0, ∃ r > 0, ∀ {g₁ g₂ : ℝ × ℝ → ℝ} {K₁ K₂ : ℝ}, 0 ≤ K₁ → 0 ≤ K₂ →
      (∃ B : ℝ, ∀ p : ℝ × ℝ, |g₁ p| ≤ B) → (∃ B : ℝ, ∀ p : ℝ × ℝ, |g₂ p| ≤ B) →
      (∀ a b : ℤ × ℤ, |g₁ (a.1, a.2) - g₁ (b.1, b.2)| ≤ K₁ * latDist a b) →
      (∀ a b : ℤ × ℤ, |g₂ (a.1, a.2) - g₂ (b.1, b.2)| ≤ K₂ * latDist a b) →
      MatrixExpBound
        (P.op * ((P.op * diagMulOp (σ := σ) g₁ - diagMulOp g₁ * P.op) *
          (P.op * diagMulOp g₂ - diagMulOp g₂ * P.op)) * P.op)
        (K * K₁ * K₂) r := by
  let r₀ : ℝ := 1 / P.corrLength; have hr₀ : 0 < r₀ := div_pos zero_lt_one P.corrLength_pos
  let r_cc : ℝ := min (r₀ / 2) (r₀ / 2) / 2
  have hrcc : 0 < r_cc := half_pos (lt_min (half_pos hr₀) (half_pos hr₀))
  let r_p1 : ℝ := min r₀ r_cc / 2; have hrp1 : 0 < r_p1 := half_pos (lt_min hr₀ hrcc)
  let r_p2 : ℝ := min r_p1 r₀ / 2; have hrp2 : 0 < r_p2 := half_pos (lt_min hrp1 hr₀)
  have hzcc := siteZ_nonneg (σ := σ) r_cc; have hzp1 := siteZ_nonneg (σ := σ) r_p1
  have hzp2 := siteZ_nonneg (σ := σ) r_p2
  refine ⟨P.decayConst ^ 4 * (2 / r₀) ^ 2 *
      siteZ (σ := σ) r_cc * siteZ (σ := σ) r_p1 * siteZ (σ := σ) r_p2,
    by positivity, r_p2, hrp2, fun {g₁ g₂ K₁ K₂} hK1 hK2 hg1 hg2 hlip1 hlip2 ↦ ?_⟩
  have hP := MatrixExpBound.of_gappedProjector P
  exact ((hP.mul ((hP.comm_diagMulOp_of_lipschitz hK1 hg1 hlip1).mul
    (hP.comm_diagMulOp_of_lipschitz hK2 hg2 hlip2))).mul hP).mono_const
    (le_of_eq (by dsimp [siteZ, r_p2, r_p1, r_cc, r₀]; ring))

private lemma P_sand_pow_left {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (X : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) {m : ℕ} (hm : 1 ≤ m) :
    P.op * (P.op * X * P.op) ^ m = (P.op * X * P.op) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc P.op P.op, P.isIdempotent]

private lemma P_sand_pow_right {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (X : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) {m : ℕ} (hm : 1 ≤ m) :
    (P.op * X * P.op) ^ m * P.op = (P.op * X * P.op) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [pow_succ, mul_assoc ((P.op * X * P.op) ^ k), mul_assoc (P.op * X), P.isIdempotent]

/-- Higher-order power linearization bound (Appendix B, `main.tex:916`): for any $m \ge 1$ and
$f \in \mathrm{SlowVaryingFn}(L)$, the difference $(P f P)^m - P f^m P$ satisfies an exponential
off-diagonal matrix bound of magnitude $O(1 / L^2)$. -/
theorem pow_P_diagMulOp_sub_matrixExpBound {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C ≥ 0, ∃ r > 0, ∀ {L : ℝ} (f : SlowVaryingFn L),
      MatrixExpBound
        ((P.op * diagMulOp (σ := σ) f.toFun * P.op) ^ m -
          P.op * diagMulOp (fun p ↦ (f.toFun p) ^ m) * P.op)
        (C * (1 + f.bound₀) ^ (m - 1) * f.bound₁ ^ 2 / L ^ 2) r := by
  obtain ⟨K_A, hKA, r_A, hrA, hA_bd⟩ := P_sand_diagMulOp_matrixExpBound P
  obtain ⟨K_step, hKstep, r_step, hrstep, hstep_bd⟩ := P_comm_comm_P_of_lipschitz P
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨0, le_rfl, r_step, hrstep, fun {L} f ↦ ?_⟩
    simp only [pow_one, zero_mul, zero_div, sub_self]; exact MatrixExpBound.zero hrstep
  | succ k hk ih =>
    obtain ⟨C_k, hCk, r_k, hrk, hk_bd⟩ := ih
    let r_ind : ℝ := min r_k r_A / 2; have hrind : 0 < r_ind := half_pos (lt_min hrk hrA)
    have hzind := siteZ_nonneg (σ := σ) r_ind
    let r_next : ℝ := min r_ind r_step; have hrnext : 0 < r_next := lt_min hrind hrstep
    refine ⟨C_k * K_A * siteZ (σ := σ) r_ind + K_step * (k : ℝ), by positivity, r_next, hrnext,
      fun {L} f ↦ ?_⟩
    have hL := f.scale_pos; have hb0 := f.bound₀_nonneg; have hb1 := f.bound₁_nonneg
    let D₁ := diagMulOp (σ := σ) f.toFun; let φ_k : ℝ × ℝ → ℝ := fun p ↦ (f.toFun p) ^ k
    have hφk_bd : ∃ M : ℝ, ∀ p : ℝ × ℝ, |φ_k p| ≤ M := ⟨f.bound₀ ^ k, fun p ↦ by
      change |(f.toFun p) ^ k| ≤ f.bound₀ ^ k
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (f.norm_le p) k⟩
    let D_k := diagMulOp (σ := σ) φ_k
    have hmul_D : D_k * D₁ = diagMulOp (fun p ↦ (f.toFun p) ^ (k + 1)) := by
      rw [← diagMulOp_mul hφk_bd f.bdd]
      exact congrArg diagMulOp (funext fun p ↦ by change (f.toFun p) ^ k * f.toFun p = _; ring)
    have hp : ∀ X : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ,
        P.op * (P.op * X) = P.op * X := fun X ↦ by rw [← mul_assoc, P.isIdempotent]
    have hdecomp :
        (P.op * D₁ * P.op) ^ (k + 1) - P.op * diagMulOp (fun p ↦ (f.toFun p) ^ (k + 1)) * P.op =
        ((P.op * D₁ * P.op) ^ k - P.op * D_k * P.op) * (P.op * D₁ * P.op) +
          P.op * ((P.op * D_k - D_k * P.op) * (P.op * D₁ - D₁ * P.op)) * P.op := by
      rw [pow_succ, ← hmul_D]; simp only [mul_sub, sub_mul, mul_assoc, hp, P.isIdempotent]; abel
    have hterm1 : MatrixExpBound
        (((P.op * D₁ * P.op) ^ k - P.op * D_k * P.op) * (P.op * D₁ * P.op))
        (C_k * K_A * siteZ (σ := σ) r_ind * (1 + f.bound₀) ^ k * f.bound₁ ^ 2 / L ^ 2) r_next := by
      refine (((hk_bd f).mul (hA_bd f)).mono_rate hrnext (min_le_left _ _)).mono_const ?_
      have hpow : (1 + f.bound₀) ^ (k - 1) * f.bound₀ ≤ (1 + f.bound₀) ^ k :=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)).trans_eq
          (by rw [← pow_succ, Nat.sub_add_cancel hk])
      calc (C_k * (1 + f.bound₀) ^ (k - 1) * f.bound₁ ^ 2 / L ^ 2) * (K_A * f.bound₀) *
            ∑' l : LatticeSite σ, Real.exp (-(min r_k r_A / 2) * latNorm l.1)
          = C_k * K_A * siteZ (σ := σ) r_ind *
              ((1 + f.bound₀) ^ (k - 1) * f.bound₀) * f.bound₁ ^ 2 / L ^ 2 := by
            dsimp [siteZ, r_ind]; ring
        _ ≤ C_k * K_A * siteZ (σ := σ) r_ind * (1 + f.bound₀) ^ k * f.bound₁ ^ 2 / L ^ 2 := by
              gcongr
    have hlip_k : ∀ a b : ℤ × ℤ, |φ_k (a.1, a.2) - φ_k (b.1, b.2)| ≤
        ((k : ℝ) * f.bound₀ ^ (k - 1) * (f.bound₁ / L)) * latDist a b := fun a b ↦ by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      change |(f.toFun (a.1, a.2)) ^ (k' + 1) - (f.toFun (b.1, b.2)) ^ (k' + 1)| ≤ _
      rw [Nat.succ_sub_one]
      have hp2 := (f.abs_sub_le (a.1, a.2) (b.1, b.2)).trans_eq (by rw [← latDist_def a b])
      exact (pow_sub_pow_le (f.norm_le _) (f.norm_le _) k').trans
        ((mul_le_mul_of_nonneg_left hp2 (by positivity)).trans_eq (by ring))
    have hlip_1 : ∀ a b : ℤ × ℤ, |f.toFun (a.1, a.2) - f.toFun (b.1, b.2)| ≤
        (f.bound₁ / L) * latDist a b := fun a b ↦
      (f.abs_sub_le (a.1, a.2) (b.1, b.2)).trans_eq (by rw [← latDist_def a b])
    have hterm2 : MatrixExpBound
        (P.op * ((P.op * D_k - D_k * P.op) * (P.op * D₁ - D₁ * P.op)) * P.op)
        (K_step * (k : ℝ) * (1 + f.bound₀) ^ k * f.bound₁ ^ 2 / L ^ 2) r_next := by
      refine ((hstep_bd (by positivity) (div_nonneg hb1 hL.le) hφk_bd f.bdd hlip_k hlip_1).mono_rate
        hrnext (min_le_right _ _)).mono_const ?_
      have hpow : f.bound₀ ^ (k - 1) ≤ (1 + f.bound₀) ^ k :=
        (pow_le_pow_left₀ hb0 (le_add_of_nonneg_left zero_le_one) _).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_right hb0) (Nat.sub_le k 1))
      calc K_step * ((k : ℝ) * f.bound₀ ^ (k - 1) * (f.bound₁ / L)) * (f.bound₁ / L)
          = K_step * (k : ℝ) * f.bound₀ ^ (k - 1) * f.bound₁ ^ 2 / L ^ 2 := by ring
        _ ≤ K_step * (k : ℝ) * (1 + f.bound₀) ^ k * f.bound₁ ^ 2 / L ^ 2 := by gcongr
    rw [hdecomp, Nat.add_sub_cancel]
    exact (hterm1.add hterm2).mono_const (le_of_eq (by ring))

private lemma comm_P_diagMulOp_of_matrixExpBound {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (r_E : ℝ) (hrE : 0 < r_E) :
    ∃ C ≥ 0, ∃ r > 0, ∀ {E : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ}
      (_hPE : P.op * E = E) (_hEP : E * P.op = E)
      {M_E K_g : ℝ} (_hE : MatrixExpBound E M_E r_E) (_hKg : 0 ≤ K_g)
      {g : ℝ × ℝ → ℝ} (_hg : ∃ B : ℝ, ∀ p : ℝ × ℝ, |g p| ≤ B)
      (_hlip : ∀ a b : ℤ × ℤ, |g (a.1, a.2) - g (b.1, b.2)| ≤ K_g * latDist a b),
      MatrixExpBound
        (E * (P.op * diagMulOp (σ := σ) g * P.op) - (P.op * diagMulOp g * P.op) * E)
        (C * M_E * K_g) r := by
  let r₀ : ℝ := 1 / P.corrLength; have hr₀ : 0 < r₀ := div_pos zero_lt_one P.corrLength_pos
  let r₁ : ℝ := min (r_E / 2) r₀ / 2; have hr₁ : 0 < r₁ := half_pos (lt_min (half_pos hrE) hr₀)
  let r₂ : ℝ := min (r₀ / 2) r_E / 2; have hr₂ : 0 < r₂ := half_pos (lt_min (half_pos hr₀) hrE)
  let r_out : ℝ := min r₁ r₂; have hrout : 0 < r_out := lt_min hr₁ hr₂
  have hz1 := siteZ_nonneg (σ := σ) r₁; have hz2 := siteZ_nonneg (σ := σ) r₂
  have hC_pos := P.decayConst_pos
  refine ⟨P.decayConst * (2 / r_E) * siteZ (σ := σ) r₁ +
      P.decayConst * (2 / r₀) * siteZ (σ := σ) r₂,
    by positivity, r_out, hrout, fun {E} hPE hEP {M_E K_g} hE hKg {g} hg hlip ↦ ?_⟩
  have hident : E * (P.op * diagMulOp (σ := σ) g * P.op) - (P.op * diagMulOp g * P.op) * E =
      (E * diagMulOp g - diagMulOp g * E) * P.op +
        (-(P.op * diagMulOp g - diagMulOp g * P.op)) * E := by
    have h1 : E * (P.op * diagMulOp (σ := σ) g * P.op) = E * diagMulOp g * P.op := by
      rw [show E * (P.op * diagMulOp g * P.op) = (E * P.op) * diagMulOp g * P.op by
        simp only [mul_assoc], hEP]
    have h2 : (P.op * diagMulOp (σ := σ) g * P.op) * E = P.op * diagMulOp g * E := by
      rw [show (P.op * diagMulOp g * P.op) * E = P.op * diagMulOp g * (P.op * E) by
        simp only [mul_assoc], hPE]
    rw [h1, h2]; simp only [sub_mul, neg_mul, mul_assoc, hEP, hPE]; abel
  have hP := MatrixExpBound.of_gappedProjector P
  rw [hident]
  exact (((((hE.comm_diagMulOp_of_lipschitz hKg hg hlip).mul hP).mono_rate hrout
    (min_le_left _ _)).add (((hP.comm_diagMulOp_of_lipschitz hKg hg hlip).neg.mul hE).mono_rate
    hrout (min_le_right _ _)))).mono_const (le_of_eq (by dsimp [siteZ, r₁, r₂, r₀]; ring))

private lemma pow_diagMulOp_lipschitz {L : ℝ} (_hL : 0 < L) (f : SlowVaryingFn L)
    {m : ℕ} (hm : 1 ≤ m) (a b : ℤ × ℤ) :
    |(f.toFun (a.1, a.2)) ^ m - (f.toFun (b.1, b.2)) ^ m| ≤
      ((m : ℝ) * f.bound₀ ^ (m - 1) * (f.bound₁ / L)) * latDist a b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one]; have hb0 := f.bound₀_nonneg
  have hp2 := (f.abs_sub_le (a.1, a.2) (b.1, b.2)).trans_eq (by rw [← latDist_def a b])
  exact (pow_sub_pow_le (f.norm_le _) (f.norm_le _) k).trans
    ((mul_le_mul_of_nonneg_left hp2 (by positivity)).trans_eq (by ring))

private lemma comm_pow_inner_sub_matrixExpBound {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ C ≥ 0, ∃ r > 0, ∀ {L : ℝ}, 1 ≤ L → ∀ (f₁ f₂ : SlowVaryingFn L),
      MatrixExpBound
        ((P.op * diagMulOp (σ := σ) f₁.toFun * P.op) ^ m *
            (P.op * diagMulOp f₂.toFun * P.op) ^ n -
           (P.op * diagMulOp f₂.toFun * P.op) ^ n *
            (P.op * diagMulOp f₁.toFun * P.op) ^ m -
          ((P.op * diagMulOp (fun p ↦ (f₁.toFun p) ^ m) * P.op) *
            (P.op * diagMulOp (fun p ↦ (f₂.toFun p) ^ n) * P.op) -
           (P.op * diagMulOp (fun p ↦ (f₂.toFun p) ^ n) * P.op) *
            (P.op * diagMulOp (fun p ↦ (f₁.toFun p) ^ m) * P.op)))
        (C * (1 + f₁.bound₀) ^ m * (1 + f₂.bound₀) ^ n *
          f₁.bound₁ * f₂.bound₁ * (1 + f₁.bound₁) * (1 + f₂.bound₁) / L ^ 3) r := by
  obtain ⟨C_m, hCm, r_m, hrm, hm_bd⟩ := pow_P_diagMulOp_sub_matrixExpBound P hm
  obtain ⟨C_n, hCn, r_n, hrn, hn_bd⟩ := pow_P_diagMulOp_sub_matrixExpBound P hn
  obtain ⟨C_1, hC1, r_1, hr1, hcomm1⟩ := comm_P_diagMulOp_of_matrixExpBound P r_m hrm
  obtain ⟨C_2, hC2, r_2, hr2, hcomm2⟩ := comm_P_diagMulOp_of_matrixExpBound P r_n hrn
  let r_3 : ℝ := min r_m r_n / 2; have hr3 : 0 < r_3 := half_pos (lt_min hrm hrn)
  have hz3 := siteZ_nonneg (σ := σ) r_3
  let r_c : ℝ := min (min r_1 r_2) r_3; have hrc : 0 < r_c := lt_min (lt_min hr1 hr2) hr3
  refine ⟨C_1 * C_m * (n : ℝ) + C_2 * C_n * (m : ℝ) + 2 * C_m * C_n * siteZ (σ := σ) r_3,
    by positivity, r_c, hrc, fun {L} hL1 f₁ f₂ ↦ ?_⟩
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hb10 := f₁.bound₀_nonneg; have hb20 := f₂.bound₀_nonneg
  have hb11 := f₁.bound₁_nonneg; have hb21 := f₂.bound₁_nonneg
  let φ₁ : ℝ × ℝ → ℝ := fun p ↦ (f₁.toFun p) ^ m; let φ₂ : ℝ × ℝ → ℝ := fun p ↦ (f₂.toFun p) ^ n
  have hφ₁_bd : ∃ M : ℝ, ∀ p : ℝ × ℝ, |φ₁ p| ≤ M := ⟨f₁.bound₀ ^ m, fun p ↦ by
    change |(f₁.toFun p) ^ m| ≤ f₁.bound₀ ^ m
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (f₁.norm_le p) m⟩
  have hφ₂_bd : ∃ M : ℝ, ∀ p : ℝ × ℝ, |φ₂ p| ≤ M := ⟨f₂.bound₀ ^ n, fun p ↦ by
    change |(f₂.toFun p) ^ n| ≤ f₂.bound₀ ^ n
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (f₂.norm_le p) n⟩
  let A₁ := (P.op * diagMulOp (σ := σ) f₁.toFun * P.op) ^ m
  let B₁ := P.op * diagMulOp (σ := σ) φ₁ * P.op; let E₁ := A₁ - B₁
  let A₂ := (P.op * diagMulOp (σ := σ) f₂.toFun * P.op) ^ n
  let B₂ := P.op * diagMulOp (σ := σ) φ₂ * P.op; let E₂ := A₂ - B₂
  have hPE1 : P.op * E₁ = E₁ := by
    dsimp [E₁, A₁, B₁]; rw [mul_sub, P_sand_pow_left P _ hm]
    simp only [← mul_assoc, P.isIdempotent]
  have hEP1 : E₁ * P.op = E₁ := by
    dsimp [E₁, A₁, B₁]; rw [sub_mul, P_sand_pow_right P _ hm]
    simp only [mul_assoc, P.isIdempotent]
  have hPE2 : P.op * E₂ = E₂ := by
    dsimp [E₂, A₂, B₂]; rw [mul_sub, P_sand_pow_left P _ hn]
    simp only [← mul_assoc, P.isIdempotent]
  have hEP2 : E₂ * P.op = E₂ := by
    dsimp [E₂, A₂, B₂]; rw [sub_mul, P_sand_pow_right P _ hn]
    simp only [mul_assoc, P.isIdempotent]
  have hE1 := hm_bd f₁; have hE2 := hn_bd f₂
  have ht1 := hcomm1 hPE1 hEP1 hE1 (by positivity) hφ₂_bd (pow_diagMulOp_lipschitz hL f₂ hn)
  have ht2 := (hcomm2 hPE2 hEP2 hE2 (by positivity) hφ₁_bd (pow_diagMulOp_lipschitz hL f₁ hm)).neg
  have ht3 := (hE1.mul hE2).sub ((hE2.mul hE1).mono_rate hr3 (le_of_eq (by rw [min_comm])))
  rw [show (A₁ * A₂ - A₂ * A₁) - (B₁ * B₂ - B₂ * B₁) =
      (E₁ * B₂ - B₂ * E₁) + (-(E₂ * B₁ - B₁ * E₂)) + (E₁ * E₂ - E₂ * E₁) by
    rw [show A₁ = B₁ + E₁ from (add_sub_cancel B₁ A₁).symm,
      show A₂ = B₂ + E₂ from (add_sub_cancel B₂ A₂).symm]; noncomm_ring]
  let P_bd := (1 + f₁.bound₀) ^ m * (1 + f₂.bound₀) ^ n
  let F_bd := f₁.bound₁ * f₂.bound₁ * (1 + f₁.bound₁) * (1 + f₂.bound₁)
  let S_scale : ℝ := P_bd * F_bd / L ^ 3
  have h1b : 1 ≤ 1 + f₁.bound₀ := le_add_of_nonneg_right hb10
  have h2b : 1 ≤ 1 + f₂.bound₀ := le_add_of_nonneg_right hb20
  have hp1_le : (1 + f₁.bound₀) ^ (m - 1) * f₂.bound₀ ^ (n - 1) ≤ P_bd :=
    mul_le_mul (pow_le_pow_right₀ h1b (Nat.sub_le m 1))
      ((pow_le_pow_left₀ hb20 (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ h2b (Nat.sub_le n 1))) (by positivity) (by positivity)
  have hp2_le : (1 + f₂.bound₀) ^ (n - 1) * f₁.bound₀ ^ (m - 1) ≤ P_bd :=
    (mul_le_mul (pow_le_pow_right₀ h2b (Nat.sub_le n 1))
      ((pow_le_pow_left₀ hb10 (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ h1b (Nat.sub_le m 1))) (by positivity) (by positivity)).trans_eq
      (mul_comm _ _)
  have hp3_le : (1 + f₁.bound₀) ^ (m - 1) * (1 + f₂.bound₀) ^ (n - 1) ≤ P_bd :=
    mul_le_mul (pow_le_pow_right₀ h1b (Nat.sub_le m 1))
      (pow_le_pow_right₀ h2b (Nat.sub_le n 1)) (by positivity) (by positivity)
  have hf12_le : f₁.bound₁ ^ 2 * f₂.bound₁ ≤ F_bd := by
    have h1 := le_add_of_nonneg_left (a := f₁.bound₁) zero_le_one
    have h2 := le_add_of_nonneg_right (a := (1 : ℝ)) hb21; nlinarith [mul_nonneg hb11 hb21]
  have hf21_le : f₂.bound₁ ^ 2 * f₁.bound₁ ≤ F_bd := by
    have h1 := le_add_of_nonneg_right (a := (1 : ℝ)) hb11
    have h2 := le_add_of_nonneg_left (a := f₂.bound₁) zero_le_one; nlinarith [mul_nonneg hb11 hb21]
  have hf12sq_le : f₁.bound₁ ^ 2 * f₂.bound₁ ^ 2 ≤ F_bd := by
    have h1 := le_add_of_nonneg_left (a := f₁.bound₁) zero_le_one
    have h2 := le_add_of_nonneg_left (a := f₂.bound₁) zero_le_one; nlinarith [mul_nonneg hb11 hb21]
  have hL34 : (1 : ℝ) / L ^ 4 ≤ 1 / L ^ 3 := one_div_le_one_div_of_le (pow_pos hL 3)
    ((le_mul_of_one_le_right (pow_pos hL 3).le hL1).trans_eq' (by ring))
  have h1' : MatrixExpBound (E₁ * B₂ - B₂ * E₁) (C_1 * C_m * (n : ℝ) * S_scale) r_c :=
    (ht1.mono_rate hrc ((min_le_left _ _).trans (min_le_left _ _))).mono_const
      ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul hp1_le hf12_le (by positivity) (by positivity)) (by positivity))
        (by positivity)).trans_eq' (by ring))
  have h2' : MatrixExpBound (-(E₂ * B₁ - B₁ * E₂)) (C_2 * C_n * (m : ℝ) * S_scale) r_c :=
    (ht2.mono_rate hrc ((min_le_left _ _).trans (min_le_right _ _))).mono_const
      ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul hp2_le hf21_le (by positivity) (by positivity)) (by positivity))
        (by positivity)).trans_eq' (by ring))
  have h3' : MatrixExpBound (E₁ * E₂ - E₂ * E₁)
      (2 * C_m * C_n * siteZ (σ := σ) r_3 * S_scale) r_c := by
    refine (ht3.mono_rate hrc (min_le_right _ _)).mono_const ?_
    have h4_le : ((1 + f₁.bound₀) ^ (m - 1) * (1 + f₂.bound₀) ^ (n - 1)) *
        (f₁.bound₁ ^ 2 * f₂.bound₁ ^ 2) * (1 / L ^ 4) ≤ S_scale :=
      (mul_le_mul (mul_le_mul hp3_le hf12sq_le (by positivity) (by positivity)) hL34
        (by positivity) (by positivity)).trans_eq (by dsimp [S_scale]; ring)
    refine (mul_le_mul_of_nonneg_left h4_le (by positivity)).trans_eq' ?_
    dsimp [siteZ, r_3]; rw [min_comm r_n r_m]; ring
  exact ((h1'.add h2').add h3').mono_const
    (le_of_eq (by dsimp [S_scale, P_bd, F_bd]; ring))

/-- Site-wise diagonal error bound for higher-order power linearization (Appendix B,
`main.tex:916`): for $L \ge 1$ and $m, n \ge 1$, the diagonal matrix elements of
$P f_0 P [(P f_1 P)^m, (P f_2 P)^n]$ and $P f_0 P [P f_1^m P, P f_2^n P]$ differ by at most
$O(1 / L^3)$ uniformly across all lattice sites. -/
theorem comm_pow_P_diagMulOp_site_bound {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ C ≥ 0, ∀ {L : ℝ}, 1 ≤ L → ∀ (f₀ f₁ f₂ : SlowVaryingFn L) (j : LatticeSite σ),
      ‖⟪siteBasis j, ((P.op * diagMulOp (σ := σ) f₀.toFun * P.op *
          ((P.op * diagMulOp f₁.toFun * P.op) ^ m *
            (P.op * diagMulOp f₂.toFun * P.op) ^ n -
           (P.op * diagMulOp f₂.toFun * P.op) ^ n *
            (P.op * diagMulOp f₁.toFun * P.op) ^ m) -
        P.op * diagMulOp (σ := σ) f₀.toFun * P.op *
          ((P.op * diagMulOp (fun p ↦ (f₁.toFun p) ^ m) * P.op) *
            (P.op * diagMulOp (fun p ↦ (f₂.toFun p) ^ n) * P.op) -
           (P.op * diagMulOp (fun p ↦ (f₂.toFun p) ^ n) * P.op) *
            (P.op * diagMulOp (fun p ↦ (f₁.toFun p) ^ m) * P.op)) :
          SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis j))⟫_ℂ‖ ≤
        C * f₀.bound₀ * (1 + f₁.bound₀) ^ m * (1 + f₂.bound₀) ^ n *
          f₁.bound₁ * f₂.bound₁ * (1 + f₁.bound₁) * (1 + f₂.bound₁) / L ^ 3 := by
  obtain ⟨K_A, hKA, r_A, hrA, hA_bd⟩ := P_sand_diagMulOp_matrixExpBound P
  obtain ⟨C_comm, hCcomm, r_c, hrc, hcomm_bd⟩ := comm_pow_inner_sub_matrixExpBound P hm hn
  let r_out : ℝ := min r_A r_c / 2; have hrout : 0 < r_out := half_pos (lt_min hrA hrc)
  have hzout := siteZ_nonneg (σ := σ) r_out
  refine ⟨K_A * siteZ (σ := σ) r_out * C_comm, by positivity, fun {L} hL1 f₀ f₁ f₂ j ↦ ?_⟩
  rw [← mul_sub]
  have h := (matrixExpBound_iff _ _ _).mp ((hA_bd f₀).mul (hcomm_bd hL1 f₁ f₂)) |>.2.2 j j
  simp only [latDist_self, mul_zero, Real.exp_zero, mul_one] at h
  exact h.trans_eq (by dsimp [siteZ, r_out]; ring)

end PowerLinearization

/-! ### Section 2: Bulk Jacobian integral limit (Appendix B, Eqs. B.2–B.3) -/

section BulkJacobianLimit

private lemma isTraceClassOp_diagMulOp_of_compactSupport {σ : Type*} [Finite σ]
    {f : ℝ × ℝ → ℝ} (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M) {R : ℝ}
    (hsupp : ∀ p : ℝ × ℝ, p ∉ Metric.closedBall (0 : ℝ × ℝ) R → f p = 0) :
    IsTraceClassOp (diagMulOp (σ := σ) f) := by
  let N : ℤ := Nat.ceil (max R 0) + 1
  let D : Set (ℤ × ℤ) := {q : ℤ × ℤ | ((q.1 : ℝ), (q.2 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) R}
  have hD : D.Finite := ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset fun q hq ↦ by
    change ((q.1 : ℝ), (q.2 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) R at hq
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      max_le_iff] at hq
    have hRN : R ≤ (N : ℝ) := (le_max_left R 0).trans ((Nat.le_ceil _).trans
      (by dsimp [N]; push_cast; linarith only))
    obtain ⟨hx1, hx2⟩ := abs_le.mp (hq.1.trans hRN); obtain ⟨hy1, hy2⟩ := abs_le.mp (hq.2.trans hRN)
    exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
      ⟨by exact_mod_cast hy1, by exact_mod_cast hy2⟩⟩
  rw [show (diagMulOp (σ := σ) f : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      diagMulOp (σ := σ) f * spatialProj D by
    ext ψ j; rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      diagMulOp_apply hf, diagMulOp_apply hf, spatialProj_apply]
    by_cases hj : j.1 ∈ D
    · simp [hj]
    · simp [hj, hsupp _ hj]]
  exact (isTraceClassOp_spatialProj_of_finite hD).mul_left _

private lemma rescale_closedBall_support {f : ℝ × ℝ → ℝ} {R₀ L : ℝ} (hL : 0 < L)
    (hsupp : ∀ p : ℝ × ℝ, p ∉ Metric.closedBall (0 : ℝ × ℝ) R₀ → f p = 0) :
    ∀ p : ℝ × ℝ, p ∉ Metric.closedBall (0 : ℝ × ℝ) (L * R₀) → f (p.1 / L, p.2 / L) = 0 := by
  intro p hp; refine hsupp (p.1 / L, p.2 / L) fun hmem ↦ hp ?_
  simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
    max_le_iff] at hmem ⊢
  rw [abs_div, abs_div, abs_of_pos hL, div_le_iff₀ hL, div_le_iff₀ hL] at hmem
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma partialX_pow_sv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (m : ℕ) (p : ℝ × ℝ) :
    partialX (fun q ↦ (f q) ^ m) p = (m : ℝ) * (f p) ^ (m - 1) * partialX f p := by
  rw [partialX_def, partialX_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ f (x, p.2)) (deriv (fun x ↦ f (x, p.2)) p.1) p.1 :=
    (hf.comp (differentiable_id.prodMk (differentiable_const p.2))).differentiableAt.hasDerivAt
  change deriv ((fun x : ℝ ↦ f (x, p.2)) ^ m) p.1 = _; simpa [mul_assoc] using (h1.pow m).deriv

private lemma partialY_pow_sv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (m : ℕ) (p : ℝ × ℝ) :
    partialY (fun q ↦ (f q) ^ m) p = (m : ℝ) * (f p) ^ (m - 1) * partialY f p := by
  rw [partialY_def, partialY_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ f (p.1, y)) (deriv (fun y ↦ f (p.1, y)) p.2) p.2 :=
    (hf.comp ((differentiable_const p.1).prodMk differentiable_id)).differentiableAt.hasDerivAt
  change deriv ((fun y : ℝ ↦ f (p.1, y)) ^ m) p.2 = _; simpa [mul_assoc] using (h1.pow m).deriv

private lemma jacobianForm_pow_eq (f₀ f₁ f₂ : SlowVaryingFn 1) (m n : ℕ) (p : ℝ × ℝ) :
    jacobianForm f₀.toFun (f₁.pow m).toFun (f₂.pow n).toFun 1 1 p =
      jacobianForm f₀.toFun f₁.toFun f₂.toFun m n p := by
  have hf1 := f₁.contDiff.differentiable (by decide)
  have hf2 := f₂.contDiff.differentiable (by decide)
  rw [jacobianForm_def, jacobianForm_def,
    show (f₁.pow m).toFun = fun q ↦ (f₁.toFun q) ^ m from funext (SlowVaryingFn.pow_apply f₁ m),
    show (f₂.pow n).toFun = fun q ↦ (f₂.toFun q) ^ n from funext (SlowVaryingFn.pow_apply f₂ n),
    partialX_pow_sv hf1 m p, partialY_pow_sv hf1 m p,
    partialX_pow_sv hf2 n p, partialY_pow_sv hf2 n p]
  simp only [Nat.cast_one, mul_one]; ring

private lemma jacobianForm_rescale_eq (g₀ g₁ g₂ : SlowVaryingFn 1) {L : ℝ} (hL : 0 < L)
    (Δ : ℕ) (k : ℤ × ℤ) :
    (Δ : ℝ) ^ 2 *
        jacobianForm (rescaleSV g₀ hL).toFun (rescaleSV g₁ hL).toFun (rescaleSV g₂ hL).toFun 1 1
          (patchCorner Δ k) =
      ((Δ : ℝ) / L) ^ 2 *
        jacobianForm g₀.toFun g₁.toFun g₂.toFun 1 1
          ((k.1 : ℝ) * ((Δ : ℝ) / L), (k.2 : ℝ) * ((Δ : ℝ) / L)) := by
  have hg1 := g₁.contDiff.differentiable (by decide)
  have hg2 := g₂.contDiff.differentiable (by decide)
  rw [jacobianForm_def, jacobianForm_def]
  change (Δ : ℝ) ^ 2 * (g₀.toFun ((patchCorner Δ k).1 / L, (patchCorner Δ k).2 / L) *
      (1 : ℕ) * g₁.toFun ((patchCorner Δ k).1 / L, (patchCorner Δ k).2 / L) ^ (1 - 1) *
      (1 : ℕ) * g₂.toFun ((patchCorner Δ k).1 / L, (patchCorner Δ k).2 / L) ^ (1 - 1) *
      (partialX (fun q ↦ g₁.toFun (q.1 / L, q.2 / L)) (patchCorner Δ k) *
        partialY (fun q ↦ g₂.toFun (q.1 / L, q.2 / L)) (patchCorner Δ k) -
       partialY (fun q ↦ g₁.toFun (q.1 / L, q.2 / L)) (patchCorner Δ k) *
        partialX (fun q ↦ g₂.toFun (q.1 / L, q.2 / L)) (patchCorner Δ k))) = _
  rw [partialX_rescale_sv hg1 L, partialY_rescale_sv hg1 L,
    partialX_rescale_sv hg2 L, partialY_rescale_sv hg2 L, patchCorner_def]
  simp only [Nat.cast_one, mul_one]
  rw [show ((k.1 * Δ : ℤ) : ℝ) / L = (k.1 : ℝ) * ((Δ : ℝ) / L) by push_cast; ring,
    show ((k.2 * Δ : ℤ) : ℝ) / L = (k.2 : ℝ) * ((Δ : ℝ) / L) by push_cast; ring]; ring

private lemma continuous_jacobianForm_one (g₀ g₁ g₂ : SlowVaryingFn 1) :
    Continuous (jacobianForm g₀.toFun g₁.toFun g₂.toFun 1 1) := by
  rw [show jacobianForm g₀.toFun g₁.toFun g₂.toFun 1 1 = fun p ↦
      g₀.toFun p * (partialX g₁.toFun p * partialY g₂.toFun p -
        partialY g₁.toFun p * partialX g₂.toFun p) by
    ext p; rw [jacobianForm_def]; simp only [Nat.cast_one, mul_one]; ring]
  exact g₀.contDiff.continuous.mul
    (((contDiff_partialX g₁.contDiff).continuous.mul (contDiff_partialY g₂.contDiff).continuous).sub
      ((contDiff_partialY g₁.contDiff).continuous.mul (contDiff_partialX g₂.contDiff).continuous))

private lemma siteBox_symm_not_mem {K : ℤ} (hK : 0 ≤ K) {j : ℤ × ℤ}
    (hj : j ∉ Finset.Ico (-K) K ×ˢ Finset.Ico (-K) K) :
    (K : ℝ) ≤ latNorm j := by
  simp only [Finset.mem_product, Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hmax : (K : ℝ) ≤ max |(j.1 : ℝ)| |(j.2 : ℝ)| := by
    rcases hj with (h1 | h1) | (h2 | h2)
    · have h1' : (j.1 : ℝ) < -(K : ℝ) := by exact_mod_cast h1
      exact le_max_of_le_left
        (by rw [abs_of_neg (by linarith only [h1', hK0])]; linarith only [h1'])
    · exact le_max_of_le_left ((by exact_mod_cast h1 : (K : ℝ) ≤ j.1).trans (le_abs_self _))
    · have h2' : (j.2 : ℝ) < -(K : ℝ) := by exact_mod_cast h2
      exact le_max_of_le_right
        (by rw [abs_of_neg (by linarith only [h2', hK0])]; linarith only [h2'])
    · exact le_max_of_le_right ((by exact_mod_cast h2 : (K : ℝ) ≤ j.2).trans (le_abs_self _))
  rw [latNorm_def]
  exact hmax.trans (max_le
    (le_add_of_nonneg_right (abs_nonneg (j.2 : ℝ)))
    (le_add_of_nonneg_left (abs_nonneg (j.1 : ℝ))))

private lemma siteBox_symm_card {K : ℤ} (hK : 0 ≤ K) :
    ((Finset.Ico (-K) K ×ˢ Finset.Ico (-K) K).card : ℝ) = (2 * (K : ℝ)) ^ 2 := by
  have ha : (K.natAbs : ℤ) = K := Int.natAbs_of_nonneg hK
  have hlen : (K - -K).toNat = 2 * K.natAbs := by omega
  rw [Finset.card_product, Int.card_Ico, hlen, sq, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← ha]
  simp

private lemma siteBox_eq_biUnion_patchFinset {Δ : ℕ} (hΔ : 1 ≤ Δ) {M : ℤ} (_hM : 0 ≤ M) :
    Finset.Ico (-M * (Δ : ℤ)) (M * (Δ : ℤ)) ×ˢ Finset.Ico (-M * (Δ : ℤ)) (M * (Δ : ℤ)) =
      (Finset.Ico (-M) M ×ˢ Finset.Ico (-M) M).biUnion (patchFinset Δ) := by
  have hΔp : (0 : ℤ) < (Δ : ℤ) := by exact_mod_cast hΔ
  ext ⟨x, y⟩
  simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_biUnion, mem_patchFinset_iff]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    refine ⟨(x / (Δ : ℤ), y / (Δ : ℤ)),
      ⟨⟨Int.le_ediv_of_mul_le hΔp (by linarith), Int.ediv_lt_of_lt_mul hΔp (by linarith)⟩,
       ⟨Int.le_ediv_of_mul_le hΔp (by linarith), Int.ediv_lt_of_lt_mul hΔp (by linarith)⟩⟩,
      Int.ediv_mul_le x hΔp.ne',
      by rw [add_mul, one_mul, mul_comm]; exact Int.lt_mul_ediv_self_add hΔp,
      Int.ediv_mul_le y hΔp.ne',
      by rw [add_mul, one_mul, mul_comm]; exact Int.lt_mul_ediv_self_add hΔp⟩
  · rintro ⟨⟨kx, ky⟩, ⟨⟨hkx1, hkx2⟩, ⟨hky1, hky2⟩⟩, hx1, hx2, hy1, hy2⟩
    dsimp only at hx1 hx2 hy1 hy2
    have hkx1' : -M * (Δ : ℤ) ≤ kx * (Δ : ℤ) := by nlinarith
    have hkx2' : (kx + 1) * (Δ : ℤ) ≤ M * (Δ : ℤ) := by nlinarith
    have hky1' : -M * (Δ : ℤ) ≤ ky * (Δ : ℤ) := by nlinarith
    have hky2' : (ky + 1) * (Δ : ℤ) ≤ M * (Δ : ℤ) := by nlinarith
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma patchFinset_disjoint_of_ne (Δ : ℕ) {k₁ k₂ : ℤ × ℤ} (hne : k₁ ≠ k₂) :
    Disjoint (patchFinset Δ k₁) (patchFinset Δ k₂) := by
  rw [Finset.disjoint_left]; intro j hj1 hj2
  exact Set.disjoint_left.mp (patchGrid_disjoint hne)
    ((mem_patchGrid_iff Δ k₁ j).mpr ((mem_patchFinset_iff Δ k₁ j).mp hj1))
    ((mem_patchGrid_iff Δ k₂ j).mpr ((mem_patchFinset_iff Δ k₂ j).mp hj2))

private lemma tsum_site_split_finset {σ : Type*} [Fintype σ]
    (S : Finset (ℤ × ℤ)) {g : LatticeSite σ → ℂ} (hg : Summable g) :
    (∑' j : LatticeSite σ, g j) =
      (∑ j ∈ S, ∑ a : σ, g (j, a)) +
        (∑' j : LatticeSite σ, if j.1 ∈ S then (0 : ℂ) else g j) := by
  let g_in : LatticeSite σ → ℂ := fun j ↦ if j.1 ∈ S then g j else 0
  let g_out : LatticeSite σ → ℂ := fun j ↦ if j.1 ∈ S then 0 else g j
  have hg_in : Summable g_in := summable_of_ne_finset_zero (s := S ×ˢ Finset.univ) fun j hj ↦ by
    have hjS : j.1 ∉ S := fun h ↦ hj (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
    simp [g_in, hjS]
  have hg_out : Summable g_out :=
    (hg.sub hg_in).congr fun j ↦ by dsimp [g_out, g_in]; split_ifs <;> ring
  have hsplit : (∑' j : LatticeSite σ, g j) =
      (∑' j : LatticeSite σ, g_in j) + (∑' j : LatticeSite σ, g_out j) := by
    rw [show g = fun j ↦ g_in j + g_out j from
      funext fun j ↦ by dsimp [g_in, g_out]; split_ifs <;> ring]
    exact hg_in.tsum_add hg_out
  have hsum_in : (∑' j : LatticeSite σ, g_in j) = ∑ j ∈ S, ∑ a : σ, g (j, a) := by
    rw [tsum_eq_sum (s := S ×ˢ Finset.univ) fun j hj ↦ by
      have hjS : j.1 ∉ S := fun h ↦ hj (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
      simp [g_in, hjS], Finset.sum_product]
    exact Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun a _ ↦ by simp [g_in, hj]
  rw [hsplit, hsum_in]

private lemma compactSupport_outside_box_trace_le {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (r_Q : ℝ) (hrQ : 0 < r_Q) :
    ∃ C ≥ 0, ∀ {f₀ : ℝ × ℝ → ℝ} {M₀ R_supp : ℝ}, 0 ≤ M₀ →
      (∀ p : ℝ × ℝ, |f₀ p| ≤ M₀) →
      (∀ p : ℝ × ℝ, p ∉ Metric.closedBall (0 : ℝ × ℝ) R_supp → f₀ p = 0) →
      ∀ (S_site : Finset (ℤ × ℤ)), (∀ j : ℤ × ℤ, j ∉ S_site → 4 * R_supp ≤ latNorm j) →
      ∀ {Q : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ} {M_Q : ℝ},
      MatrixExpBound Q M_Q r_Q →
      (Summable fun j : LatticeSite σ ↦
        ⟪siteBasis j, (P.op * diagMulOp (σ := σ) f₀ * P.op * Q) (siteBasis j)⟫_ℂ) ∧
      ‖∑' j : LatticeSite σ,
        if j.1 ∈ S_site then (0 : ℂ) else
          ⟪siteBasis j, (P.op * diagMulOp (σ := σ) f₀ * P.op * Q) (siteBasis j)⟫_ℂ‖ ≤
        C * M₀ * M_Q := by
  classical
  have hCP := P.decayConst_pos
  let r₀ : ℝ := 1 / P.corrLength; have hr₀ : 0 < r₀ := div_pos zero_lt_one P.corrLength_pos
  let r₁ : ℝ := min r₀ r_Q / 2; have hr₁ : 0 < r₁ := half_pos (lt_min hr₀ hrQ)
  let r_w : ℝ := min r₀ r₁ / 2; have hrw : 0 < r_w := half_pos (lt_min hr₀ hr₁)
  have hz1 := siteZ_nonneg (σ := σ) r₁; have hzw := siteZ_nonneg (σ := σ) r_w
  have hzext := siteZ_nonneg (σ := σ) (r_w / 2)
  let C_out := P.decayConst ^ 2 * siteZ (σ := σ) r₁ * siteZ (σ := σ) r_w
  refine ⟨C_out * siteZ (σ := σ) (r_w / 2), by positivity,
    fun {f₀ M₀ R_supp} hM₀ hf₀_bd hf₀_supp S_site hS {Q M_Q} hQ ↦ ?_⟩
  obtain ⟨hMQ, _, _⟩ := (matrixExpBound_iff _ _ _).mp hQ
  let R_op := P.op * Q
  obtain ⟨_, _, hR_bd⟩ :=
    (matrixExpBound_iff _ _ _).mp ((MatrixExpBound.of_gappedProjector P).mul hQ)
  have hinner_eq : ∀ j : LatticeSite σ,
      ⟪siteBasis j, (P.op * diagMulOp (σ := σ) f₀ * P.op * Q) (siteBasis j)⟫_ℂ =
        ∑' a : LatticeSite σ, ⟪siteBasis j, P.op (siteBasis a)⟫_ℂ *
          ((f₀ (a.1.1, a.1.2) : ℂ) * ⟪siteBasis a, R_op (siteBasis j)⟫_ℂ) := fun j ↦ by
    rw [show P.op * diagMulOp (σ := σ) f₀ * P.op * Q = P.op * (diagMulOp (σ := σ) f₀ * R_op) by
      dsimp [R_op]; simp only [mul_assoc], inner_mul_siteBasis_eq]
    refine tsum_congr fun a ↦ congrArg _ ?_
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left (diagMulOp f₀),
      (diagMulOp_isSelfAdjoint f₀).adjoint_eq, diagMulOp_siteBasis ⟨M₀, hf₀_bd⟩ a,
      inner_smul_left, Complex.conj_ofReal]
  have hterm_gen : ∀ j a : LatticeSite σ,
      ‖⟪siteBasis j, P.op (siteBasis a)⟫_ℂ *
          ((f₀ (a.1.1, a.1.2) : ℂ) * ⟪siteBasis a, R_op (siteBasis j)⟫_ℂ)‖ ≤
        (P.decayConst ^ 2 * M₀ * siteZ (σ := σ) r₁ * M_Q) *
          Real.exp (-(2 * r_w) * latDist j.1 a.1) := fun j a ↦ by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hR_aj := hR_bd a j; rw [latDist_comm a.1 j.1] at hR_aj
    have hexp : Real.exp (-latDist j.1 a.1 / P.corrLength) * Real.exp (-r₁ * latDist j.1 a.1) ≤
        Real.exp (-(2 * r_w) * latDist j.1 a.1) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hd := latDist_nonneg j.1 a.1
      have hrw1 : 2 * r_w ≤ r₀ := by dsimp [r_w]; linarith [min_le_left r₀ r₁]
      have hrw2 : 2 * r_w ≤ r₁ := by dsimp [r_w]; linarith [min_le_right r₀ r₁]
      rw [show -latDist j.1 a.1 / P.corrLength = -r₀ * latDist j.1 a.1 by dsimp [r₀]; ring]
      nlinarith
    exact (mul_le_mul (P.decay j a) (mul_le_mul (hf₀_bd _) hR_aj (norm_nonneg _) hM₀)
      (by positivity) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq'
        (by dsimp [siteZ, r₁, r₀]; ring))
  have hdiag_ext : ∀ j : LatticeSite σ, 4 * R_supp ≤ latNorm j.1 →
      ‖⟪siteBasis j, (P.op * diagMulOp (σ := σ) f₀ * P.op * Q) (siteBasis j)⟫_ℂ‖ ≤
        C_out * M₀ * M_Q * Real.exp (-(r_w / 2) * latNorm j.1) := fun j hj ↦ by
    rw [hinner_eq j]
    have hts := tsum_exp_site_bound hrw j
      (C := (P.decayConst ^ 2 * M₀ * siteZ (σ := σ) r₁ * M_Q) *
        Real.exp (-(r_w / 2) * latNorm j.1))
      (by positivity)
      (g := fun a : LatticeSite σ ↦ ⟪siteBasis j, P.op (siteBasis a)⟫_ℂ *
        ((f₀ (a.1.1, a.1.2) : ℂ) * ⟪siteBasis a, R_op (siteBasis j)⟫_ℂ))
      fun a ↦ by
        rw [latDist_comm a.1 j.1]
        by_cases ha0 : f₀ (a.1.1, a.1.2) = 0
        · simp only [ha0, Complex.ofReal_zero, zero_mul, mul_zero, norm_zero]; positivity
        · have ha_mem : ((a.1.1 : ℝ), (a.1.2 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) R_supp := by
            by_contra hnot; exact ha0 (hf₀_supp _ hnot)
          simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
            max_le_iff] at ha_mem
          have ha_norm : latNorm a.1 ≤ 2 * R_supp := by
            rw [latNorm_def]; linarith [ha_mem.1, ha_mem.2]
          have hj_norm : latNorm j.1 ≤ latNorm a.1 + latDist j.1 a.1 := by
            rw [latNorm_def, latNorm_def, latDist_comm j.1 a.1]
            simpa [latDist_def] using latDist_triangle (0, 0) a.1 j.1
          have hdist_ge : latNorm j.1 / 2 ≤ latDist j.1 a.1 := by linarith
          have hexp2 : Real.exp (-(2 * r_w) * latDist j.1 a.1) ≤
              Real.exp (-(r_w / 2) * latNorm j.1) * Real.exp (-r_w * latDist j.1 a.1) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
          exact (hterm_gen j a).trans
            ((mul_le_mul_of_nonneg_left hexp2 (by positivity)).trans_eq (by ring))
    exact hts.2.trans_eq (by dsimp [C_out, siteZ]; ring)
  have hsum_norm : Summable fun j : LatticeSite σ ↦
      ‖⟪siteBasis j, (P.op * diagMulOp (σ := σ) f₀ * P.op * Q) (siteBasis j)⟫_ℂ‖ := by
    let N : ℤ := Nat.ceil (max (4 * R_supp) 0) + 1
    let F_box : Finset (LatticeSite σ) := (Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N) ×ˢ Finset.univ
    have h1 : Summable fun j : LatticeSite σ ↦
        if j ∈ F_box then
          ‖⟪siteBasis j, (P.op * diagMulOp (σ := σ) f₀ * P.op * Q) (siteBasis j)⟫_ℂ‖ -
            C_out * M₀ * M_Q * Real.exp (-(r_w / 2) * latNorm j.1)
        else 0 := summable_of_ne_finset_zero (s := F_box) fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hj
    have h2 := (summable_exp_neg_latNorm_site (σ := σ) (half_pos hrw)).mul_left (C_out * M₀ * M_Q)
    have hsum_dom : Summable fun j : LatticeSite σ ↦
        if j ∈ F_box then ‖⟪siteBasis j, (P.op * diagMulOp (σ := σ) f₀ * P.op * Q) (siteBasis j)⟫_ℂ‖
        else C_out * M₀ * M_Q * Real.exp (-(r_w / 2) * latNorm j.1) :=
      (h1.add h2).congr fun j ↦ by by_cases hj : j ∈ F_box <;> simp [hj]
    refine hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    by_cases hj : j ∈ F_box
    · simp [hj]
    · simp only [hj, ↓reduceIte]; refine hdiag_ext j ?_
      by_contra hlt; push Not at hlt; apply hj
      have hRN : 4 * R_supp ≤ (N : ℝ) := (le_max_left (4 * R_supp) 0).trans ((Nat.le_ceil _).trans
        (by dsimp [N]; push_cast; linarith only))
      rw [latNorm_def] at hlt
      obtain ⟨hx1, hx2⟩ :=
        abs_le.mp (show |(j.1.1 : ℝ)| ≤ (N : ℝ) by linarith [abs_nonneg (j.1.2 : ℝ)])
      obtain ⟨hy1, hy2⟩ :=
        abs_le.mp (show |(j.1.2 : ℝ)| ≤ (N : ℝ) by linarith [abs_nonneg (j.1.1 : ℝ)])
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
         Finset.mem_Icc.mpr ⟨by exact_mod_cast hy1, by exact_mod_cast hy2⟩⟩, Finset.mem_univ _⟩
  refine ⟨Summable.of_norm hsum_norm, ?_⟩
  let dom : LatticeSite σ → ℝ := fun j ↦ (C_out * M₀ * M_Q) * Real.exp (-(r_w / 2) * latNorm j.1)
  have hdom_sum := (summable_exp_neg_latNorm_site (σ :=
    σ) (half_pos hrw)).mul_left (C_out * M₀ * M_Q)
  have hterm_dom : ∀ j : LatticeSite σ,
      ‖if j.1 ∈ S_site then (0 : ℂ) else
        ⟪siteBasis j, (P.op * diagMulOp (σ := σ) f₀ * P.op * Q) (siteBasis j)⟫_ℂ‖ ≤ dom j :=
          fun j ↦ by
    by_cases hj : j.1 ∈ S_site
    · simp only [hj, ↓reduceIte, norm_zero]; dsimp [dom]; positivity
    · simp only [hj, ↓reduceIte]; exact hdiag_ext j (hS j.1 hj)
  have hsum_out : Summable fun j : LatticeSite σ ↦
      if j.1 ∈ S_site then (0 : ℂ) else
        ⟪siteBasis j, (P.op * diagMulOp (σ := σ) f₀ * P.op * Q) (siteBasis j)⟫_ℂ :=
    Summable.of_norm (hdom_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_dom)
  exact (norm_tsum_le_tsum_norm hsum_out.norm).trans
    ((hsum_out.norm.tsum_le_tsum hterm_dom hdom_sum).trans_eq
      (by dsimp [dom, siteZ]; rw [tsum_mul_left]; ring))

private lemma patch_grid_geom {R₀ L : ℝ} (hR₀ : 0 < R₀) (hL4 : 4 ≤ L) :
    let Δ : ℕ := max 1 (Nat.floor (Real.sqrt L))
    let M : ℤ := Nat.ceil (((4 * R₀ + 1) * L) / Δ) + 1
    1 ≤ Δ ∧ (Δ : ℝ) ≤ Real.sqrt L ∧ Real.sqrt L ≤ 2 * (Δ : ℝ) ∧ 0 ≤ M ∧
      4 * (L * R₀) ≤ (M : ℝ) * (Δ : ℝ) ∧ (M : ℝ) * (Δ : ℝ) ≤ (4 * R₀ + 3) * L ∧
      4 * R₀ + 1 ≤ (M : ℝ) * ((Δ : ℝ) / L) ∧
      ((Finset.Ico (-M) M ×ˢ Finset.Ico (-M) M).card : ℝ) ≤ 16 * (4 * R₀ + 3) ^ 2 * L := by
  have hL : 0 < L := by linarith only [hL4]
  have hL1 : 1 ≤ L := by linarith only [hL4]
  have hsqrt2 : 2 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hL4])
  have h1sqrt : ((1 : ℕ) : ℝ) ≤ Real.sqrt L := by
    exact_mod_cast (by linarith only [hsqrt2] : (1 : ℝ) ≤ Real.sqrt L)
  let Δ : ℕ := max 1 (Nat.floor (Real.sqrt L))
  have hΔ_eq : Δ = Nat.floor (Real.sqrt L) := max_eq_right (Nat.le_floor h1sqrt)
  have hΔ1 : 1 ≤ Δ := by rw [hΔ_eq]; exact Nat.le_floor h1sqrt
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ_le_sqrt : (Δ : ℝ) ≤ Real.sqrt L := by rw [hΔ_eq]; exact Nat.floor_le (Real.sqrt_nonneg L)
  have hsqrt_le_2Δ : Real.sqrt L ≤ 2 * (Δ : ℝ) := by
    have hlt : Real.sqrt L < (Δ : ℝ) + 1 := by rw [hΔ_eq]; exact Nat.lt_floor_add_one (Real.sqrt L)
    have h1Δ : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
    linarith only [hlt, h1Δ]
  let M : ℤ := Nat.ceil (((4 * R₀ + 1) * L) / Δ) + 1
  have hM_nn : 0 ≤ M := by positivity
  have hc : ((4 * R₀ + 1) * L) / (Δ : ℝ) ≤ (M : ℝ) := (Nat.le_ceil _).trans
    (by dsimp [M]; push_cast; linarith only)
  have hMΔ_ge : 4 * (L * R₀) ≤ (M : ℝ) * (Δ : ℝ) := by
    calc 4 * (L * R₀) ≤ (4 * R₀ + 1) * L := by rw [add_mul, one_mul]; linarith only [hL]
      _ = (((4 * R₀ + 1) * L) / (Δ : ℝ)) * (Δ : ℝ) := by field_simp [hΔ_pos.ne']
      _ ≤ (M : ℝ) * (Δ : ℝ) := mul_le_mul_of_nonneg_right hc hΔ_pos.le
  have hMΔ_le : (M : ℝ) * (Δ : ℝ) ≤ (4 * R₀ + 3) * L := by
    have hceil_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ ((4 * R₀ + 1) * L) / (Δ : ℝ))
    have hM_lt : (M : ℝ) < ((4 * R₀ + 1) * L) / (Δ : ℝ) + 2 := by
      dsimp [M]; push_cast; linarith only [hceil_lt]
    have hΔ_le_L : (Δ : ℝ) ≤ L := hΔ_le_sqrt.trans
      ((Real.sqrt_le_left hL.le).mpr (le_self_pow₀ hL1 (by decide)))
    calc (M : ℝ) * (Δ : ℝ)
        ≤ (((4 * R₀ + 1) * L) / (Δ : ℝ) + 2) * (Δ : ℝ) :=
          mul_le_mul_of_nonneg_right hM_lt.le hΔ_pos.le
      _ = (4 * R₀ + 1) * L + 2 * (Δ : ℝ) := by field_simp [hΔ_pos.ne']
      _ ≤ (4 * R₀ + 1) * L + 2 * L := by linarith only [hΔ_le_L]
      _ = (4 * R₀ + 3) * L := by ring
  have hMh_ge : 4 * R₀ + 1 ≤ (M : ℝ) * ((Δ : ℝ) / L) := by
    calc 4 * R₀ + 1 = (((4 * R₀ + 1) * L) / (Δ : ℝ)) * ((Δ : ℝ) / L) := by
          field_simp [hΔ_pos.ne', hL.ne']
      _ ≤ (M : ℝ) * ((Δ : ℝ) / L) := mul_le_mul_of_nonneg_right hc (div_nonneg hΔ_pos.le hL.le)
  have hcard_le : ((Finset.Ico (-M) M ×ˢ Finset.Ico (-M) M).card : ℝ) ≤
      16 * (4 * R₀ + 3) ^ 2 * L := by
    rw [siteBox_symm_card hM_nn]
    have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
    have h2M : 2 * (M : ℝ) ≤ 4 * (4 * R₀ + 3) * Real.sqrt L := by
      rw [← mul_le_mul_iff_left₀ hsqrt_pos]
      calc 2 * (M : ℝ) * Real.sqrt L
          ≤ 2 * (M : ℝ) * (2 * (Δ : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_le_2Δ (by positivity)
        _ = 4 * ((M : ℝ) * (Δ : ℝ)) := by ring
        _ ≤ 4 * ((4 * R₀ + 3) * L) := mul_le_mul_of_nonneg_left hMΔ_le (by norm_num)
        _ = (4 * (4 * R₀ + 3) * Real.sqrt L) * Real.sqrt L := by
            rw [mul_assoc _ (Real.sqrt L), Real.mul_self_sqrt hL.le]; ring
    calc (2 * (M : ℝ)) ^ 2 = (2 * (M : ℝ)) * (2 * (M : ℝ)) := sq _
      _ ≤ (4 * (4 * R₀ + 3) * Real.sqrt L) * (4 * (4 * R₀ + 3) * Real.sqrt L) :=
          mul_le_mul h2M h2M (by positivity) (by positivity)
      _ = 16 * (4 * R₀ + 3) ^ 2 * (Real.sqrt L * Real.sqrt L) := by ring
      _ = 16 * (4 * R₀ + 3) ^ 2 * L := by rw [Real.mul_self_sqrt hL.le]
  exact ⟨hΔ1, hΔ_le_sqrt, hsqrt_le_2Δ, hM_nn, hMΔ_ge, hMΔ_le, hMh_ge, hcard_le⟩

private lemma patch_riemann_sum_tendsto
    {J : ℝ × ℝ → ℝ} (hJ_cont : Continuous J) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hJ_supp : ∀ p : ℝ × ℝ, p ∉ Metric.closedBall (0 : ℝ × ℝ) R₀ → J p = 0) :
    Tendsto (fun L : ℝ ↦
      let Δ : ℕ := max 1 (Nat.floor (Real.sqrt L))
      let M : ℤ := Nat.ceil (((4 * R₀ + 1) * L) / Δ) + 1
      let h : ℝ := (Δ : ℝ) / L
      ∑ k ∈ Finset.Ico (-M) M ×ˢ Finset.Ico (-M) M,
        h ^ 2 * J ((k.1 : ℝ) * h, (k.2 : ℝ) * h))
      atTop (𝓝 (∫ p : ℝ × ℝ, J p)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K_box : Set (ℝ × ℝ) := Set.Icc (-R₀ - 2) (R₀ + 2) ×ˢ Set.Icc (-R₀ - 2) (R₀ + 2)
  have hK_comp : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  let A_box : ℝ := (2 * R₀ + 4) ^ 2
  have hA_pos : 0 < A_box := by positivity
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hJ_cont.continuousOn)
    (ε / (2 * A_box)) (div_pos hε (by positivity))
  let η : ℝ := min (δ / 2) 1
  have hη : 0 < η := lt_min (half_pos hδ) zero_lt_one
  refine ⟨max 4 ((1 / η) ^ 2 + 1), fun L hL_ge ↦ ?_⟩
  have hL4 : 4 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < L := by linarith
  obtain ⟨hΔ1, hΔ_le_sqrt, _, _, _, _, hMh_ge, _⟩ := patch_grid_geom hR₀ hL4
  let Δ : ℕ := max 1 (Nat.floor (Real.sqrt L))
  let M : ℤ := Nat.ceil (((4 * R₀ + 1) * L) / Δ) + 1
  let h : ℝ := (Δ : ℝ) / L
  have hh_pos : 0 < h := div_pos (Nat.cast_pos.mpr (by omega)) hL_pos
  have hh_lt_eta : h < η := by
    have h1 : h ≤ 1 / Real.sqrt L := by
      dsimp only [h]; rw [div_le_div_iff₀ hL_pos (Real.sqrt_pos.mpr hL_pos), one_mul]
      exact (mul_le_mul_of_nonneg_right hΔ_le_sqrt (Real.sqrt_nonneg L)).trans_eq
        (Real.mul_self_sqrt hL_pos.le)
    have h2 : (1 / η) ^ 2 < L := by
      have := (le_max_right (4 : ℝ) ((1 / η) ^ 2 + 1)).trans hL_ge; linarith
    exact h1.trans_lt ((div_lt_comm₀ (Real.sqrt_pos.mpr hL_pos) hη).mpr (Real.lt_sqrt_of_sq_lt h2))
  have hh_le_one : h ≤ 1 := hh_lt_eta.le.trans (min_le_right _ _)
  have hh_lt_delta : h < δ := hh_lt_eta.trans_le ((min_le_left _ _).trans (by linarith))
  let P_all : Finset (ℤ × ℤ) := Finset.Ico (-M) M ×ˢ Finset.Ico (-M) M
  let Q : ℤ × ℤ → Set (ℝ × ℝ) := fun k ↦
    Set.Ico ((k.1 : ℝ) * h) (((k.1 : ℝ) + 1) * h) ×ˢ
      Set.Ico ((k.2 : ℝ) * h) (((k.2 : ℝ) + 1) * h)
  have hQ_meas : ∀ k : ℤ × ℤ, MeasurableSet (Q k) :=
    fun _ ↦ measurableSet_Ico.prod measurableSet_Ico
  have hQ_disj : (P_all : Set (ℤ × ℤ)).PairwiseDisjoint Q := fun k₁ _ k₂ _ hne ↦ by
    dsimp [Function.onFun]; rw [Set.disjoint_left]
    intro ⟨x, y⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
    simp only [Set.mem_Ico] at hx1 hy1 hx2 hy2
    by_cases h1 : k₁.1 = k₂.1
    · rcases lt_or_gt_of_ne (fun h2 ↦ hne (Prod.ext h1 h2)) with hlt | hgt
      · have : (k₁.2 : ℝ) + 1 ≤ (k₂.2 : ℝ) := by exact_mod_cast hlt
        nlinarith [hy1.2, hy2.1]
      · have : (k₂.2 : ℝ) + 1 ≤ (k₁.2 : ℝ) := by exact_mod_cast hgt
        nlinarith [hy2.2, hy1.1]
    · rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast hlt
        nlinarith [hx1.2, hx2.1]
      · have : (k₂.1 : ℝ) + 1 ≤ (k₁.1 : ℝ) := by exact_mod_cast hgt
        nlinarith [hx2.2, hx1.1]
  have hQ_vol : ∀ k : ℤ × ℤ, volume.real (Q k) = h ^ 2 := fun k ↦ by
    dsimp only [Q, MeasureTheory.Measure.real]
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Ico, Real.volume_Ico, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  have hQ_vol_lt_top : ∀ k : ℤ × ℤ, volume (Q k) < ∞ := fun k ↦ by
    dsimp only [Q]
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Ico, Real.volume_Ico]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hQ_int : ∀ k : ℤ × ℤ, IntegrableOn J (Q k) := fun k ↦
    (hJ_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
  have h_int_eq : (∫ p : ℝ × ℝ, J p) = ∑ k ∈ P_all, ∫ p in Q k, J p := by
    have hcomp_zero : ∀ p : ℝ × ℝ, p ∉ (⋃ k ∈ P_all, Q k) → J p = 0 := fun p hp ↦ by
      refine hJ_supp p fun hmem ↦ hp ?_
      simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        max_le_iff] at hmem
      obtain ⟨hx1, hx2⟩ := abs_le.mp hmem.1; obtain ⟨hy1, hy2⟩ := abs_le.mp hmem.2
      refine Set.mem_iUnion₂.mpr ⟨(Int.floor (p.1 / h), Int.floor (p.2 / h)), ?_, ?_⟩
      · simp only [P_all, Finset.mem_product, Finset.mem_Ico]
        exact ⟨⟨Int.le_floor.mpr ((le_div_iff₀ hh_pos).mpr (by rw [Int.cast_neg]; linarith)),
            Int.floor_lt.mpr ((div_lt_iff₀ hh_pos).mpr (by linarith))⟩,
          ⟨Int.le_floor.mpr ((le_div_iff₀ hh_pos).mpr (by rw [Int.cast_neg]; linarith)),
            Int.floor_lt.mpr ((div_lt_iff₀ hh_pos).mpr (by linarith))⟩⟩
      · exact ⟨⟨(le_div_iff₀ hh_pos).mp (Int.floor_le _),
            (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one _)⟩,
          ⟨(le_div_iff₀ hh_pos).mp (Int.floor_le _),
            (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one _)⟩⟩
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcomp_zero]
    exact MeasureTheory.integral_biUnion_finset P_all (fun k _ ↦ hQ_meas k) hQ_disj
      (fun k _ ↦ hQ_int k)
  let P_in := P_all.filter fun k : ℤ × ℤ ↦
    |(k.1 : ℝ) * h| ≤ R₀ + 1 ∧ |(k.2 : ℝ) * h| ≤ R₀ + 1
  let P_out := P_all.filter fun k : ℤ × ℤ ↦
    ¬(|(k.1 : ℝ) * h| ≤ R₀ + 1 ∧ |(k.2 : ℝ) * h| ≤ R₀ + 1)
  have h_diff_eq :
      (∑ k ∈ P_all, h ^ 2 * J ((k.1 : ℝ) * h, (k.2 : ℝ) * h)) - (∫ p : ℝ × ℝ, J p) =
        ∑ k ∈ P_all, ∫ p in Q k, (J ((k.1 : ℝ) * h, (k.2 : ℝ) * h) - J p) := by
    rw [h_int_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : h ^ 2 * J ((k.1 : ℝ) * h, (k.2 : ℝ) * h) =
        ∫ _ in Q k, J ((k.1 : ℝ) * h, (k.2 : ℝ) * h) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, hQ_vol k]
    rw [hconst, ← MeasureTheory.integral_sub (integrableOn_const (hQ_vol_lt_top k).ne) (hQ_int k)]
  have h1D_out : ∀ (i : ℤ) (z : ℝ), R₀ + 1 < |(i : ℝ) * h| →
      z ∈ Set.Ico ((i : ℝ) * h) (((i : ℝ) + 1) * h) → R₀ < |z| := fun i z hi hz ↦ by
    rw [Set.mem_Ico] at hz
    rcases le_or_gt 0 ((i : ℝ) * h) with hs | hs
    · rw [abs_of_nonneg hs] at hi
      exact (by linarith : R₀ < (i : ℝ) * h).trans_le (hz.1.trans (le_abs_self z))
    · rw [abs_of_neg hs] at hi
      have hzh : z < (i : ℝ) * h + 1 :=
        hz.2.trans_le (by rw [add_mul, one_mul]; linarith)
      exact (by linarith : R₀ < -z).trans_le (neg_le_abs z)
  have h_out_zero :
      (∑ k ∈ P_out, ∫ p in Q k, (J ((k.1 : ℝ) * h, (k.2 : ℝ) * h) - J p)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    have hnot : R₀ + 1 < |(k.1 : ℝ) * h| ∨ R₀ + 1 < |(k.2 : ℝ) * h| := by
      simpa only [not_and_or, not_le] using hk.2
    have hJk : J ((k.1 : ℝ) * h, (k.2 : ℝ) * h) = 0 := by
      refine hJ_supp _ fun hmem ↦ ?_
      simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        max_le_iff] at hmem
      rcases hnot with h1 | h2 <;> linarith
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun p ⟨hx, hy⟩ ↦ ?_
    have hp_out : p ∉ Metric.closedBall (0 : ℝ × ℝ) R₀ := by
      simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        max_le_iff]
      rcases hnot with h1 | h2
      · exact fun hmem ↦ absurd hmem.1 (not_le_of_gt (h1D_out k.1 p.1 h1 hx))
      · exact fun hmem ↦ absurd hmem.2 (not_le_of_gt (h1D_out k.2 p.2 h2 hy))
    rw [hJk, hJ_supp p hp_out, sub_self]
  have h_in_le :
      ‖∑ k ∈ P_in, ∫ p in Q k, (J ((k.1 : ℝ) * h, (k.2 : ℝ) * h) - J p)‖ ≤ ε / 2 := by
    have hterm_le : ∀ k ∈ P_in,
        ‖∫ p in Q k, (J ((k.1 : ℝ) * h, (k.2 : ℝ) * h) - J p)‖ ≤
          (ε / (2 * A_box)) * volume.real (Q k) := fun k hk ↦ by
      rw [Finset.mem_filter] at hk
      obtain ⟨hx1, hx2⟩ := abs_le.mp hk.2.1; obtain ⟨hy1, hy2⟩ := abs_le.mp hk.2.2
      have hk_mem : ((k.1 : ℝ) * h, (k.2 : ℝ) * h) ∈ K_box :=
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      refine MeasureTheory.norm_setIntegral_le_of_norm_le_const (hQ_vol_lt_top k)
        fun p ⟨hx, hy⟩ ↦ ?_
      rw [Set.mem_Ico] at hx hy
      have hp_mem : p ∈ K_box := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hdist : dist ((k.1 : ℝ) * h, (k.2 : ℝ) * h) p < δ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
          abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
        exact ⟨by linarith, by linarith⟩
      exact (hδ_spec ((k.1 : ℝ) * h, (k.2 : ℝ) * h) hk_mem p hp_mem hdist).le
    have hsub_K : (⋃ k ∈ P_in, Q k) ⊆ K_box := fun p hp ↦ by
      simp only [Set.mem_iUnion, exists_prop] at hp
      obtain ⟨k, hk, hx, hy⟩ := hp
      rw [Finset.mem_filter] at hk
      obtain ⟨hx1, hx2⟩ := abs_le.mp hk.2.1; obtain ⟨hy1, hy2⟩ := abs_le.mp hk.2.2
      rw [Set.mem_Ico] at hx hy
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hK_vol : volume.real K_box = A_box := by
      dsimp only [K_box, MeasureTheory.Measure.real]
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
        Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
      dsimp only [A_box]; ring
    have hK_lt_top : volume K_box ≠ ∞ := by
      dsimp only [K_box]
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
    calc ‖∑ k ∈ P_in, ∫ p in Q k, (J ((k.1 : ℝ) * h, (k.2 : ℝ) * h) - J p)‖
        ≤ ∑ k ∈ P_in, ‖∫ p in Q k, (J ((k.1 : ℝ) * h, (k.2 : ℝ) * h) - J p)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ P_in, (ε / (2 * A_box)) * volume.real (Q k) := Finset.sum_le_sum hterm_le
      _ = (ε / (2 * A_box)) * ∑ k ∈ P_in, volume.real (Q k) := (Finset.mul_sum _ _ _).symm
      _ = (ε / (2 * A_box)) * volume.real (⋃ k ∈ P_in, Q k) := by
          rw [MeasureTheory.measureReal_biUnion_finset (hQ_disj.subset (Finset.filter_subset _ _))
            (fun k _ ↦ hQ_meas k) (fun k _ ↦ (hQ_vol_lt_top k).ne)]
      _ ≤ (ε / (2 * A_box)) * volume.real K_box :=
          mul_le_mul_of_nonneg_left (MeasureTheory.measureReal_mono hsub_K hK_lt_top)
            (by positivity)
      _ = ε / 2 := by rw [hK_vol]; field_simp [hA_pos.ne']
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  dsimp only
  rw [h_diff_eq, ← Finset.sum_filter_add_sum_filter_not P_all
    (fun k : ℤ × ℤ ↦ |(k.1 : ℝ) * h| ≤ R₀ + 1 ∧ |(k.2 : ℝ) * h| ≤ R₀ + 1)]
  change ‖(∑ k ∈ P_in, _) + (∑ k ∈ P_out, _)‖ < ε
  rw [h_out_zero, add_zero]
  exact h_in_le.trans_lt (half_lt_self hε)

private lemma bulk_pow_trace_sub_le {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {R₀ : ℝ} (hR₀ : 0 < R₀) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ C ≥ 0, ∀ (f₀ f₁ f₂ : SlowVaryingFn 1),
      (∀ p : ℝ × ℝ, p ∉ Metric.closedBall (0 : ℝ × ℝ) R₀ → f₀.toFun p = 0) →
      ∀ {L : ℝ} (hL : 0 < L), 1 ≤ L →
      let f₀L := rescaleSV f₀ hL; let f₁L := rescaleSV f₁ hL; let f₂L := rescaleSV f₂ hL
      let Q_pow := (P.op * diagMulOp f₁L.toFun * P.op) ^ m *
          (P.op * diagMulOp f₂L.toFun * P.op) ^ n -
        (P.op * diagMulOp f₂L.toFun * P.op) ^ n * (P.op * diagMulOp f₁L.toFun * P.op) ^ m
      let Q_mid := (P.op * diagMulOp (fun p ↦ f₁L.toFun p ^ m) * P.op) *
          (P.op * diagMulOp (fun p ↦ f₂L.toFun p ^ n) * P.op) -
        (P.op * diagMulOp (fun p ↦ f₂L.toFun p ^ n) * P.op) *
          (P.op * diagMulOp (fun p ↦ f₁L.toFun p ^ m) * P.op)
      ‖(2 * Real.pi * Complex.I) *
          ((P.op * diagMulOp f₀L.toFun * P.op * Q_pow).operatorTrace -
           (P.op * diagMulOp f₀L.toFun * P.op * Q_mid).operatorTrace)‖ ≤
        C * f₀.bound₀ * (1 + f₁.bound₀) ^ m * (1 + f₂.bound₀) ^ n *
          f₁.bound₁ * f₂.bound₁ * (1 + f₁.bound₁) * (1 + f₂.bound₁) / L := by
  obtain ⟨C_pow, hCpow, hpow_bd⟩ := comm_pow_P_diagMulOp_site_bound P hm hn
  obtain ⟨C_in, hCin, r_in, hrin, hin_bd⟩ := comm_pow_inner_sub_matrixExpBound P hm hn
  obtain ⟨C_ext, hCext, hext⟩ := compactSupport_outside_box_trace_le P r_in hrin
  let B_box : ℝ := 2 * (4 * R₀ + 3); have hBbox : 0 ≤ B_box := by positivity [hR₀]
  let cardσ : ℝ := Fintype.card σ
  refine ⟨(2 * Real.pi) * (C_pow * cardσ * B_box ^ 2 + C_ext * C_in),
    by positivity [Real.pi_pos], fun f₀ f₁ f₂ hsupp {L} hL hL1 ↦ ?_⟩
  dsimp only
  let f₀L := rescaleSV f₀ hL; let f₁L := rescaleSV f₁ hL; let f₂L := rescaleSV f₂ hL
  let Q_pow := (P.op * diagMulOp f₁L.toFun * P.op) ^ m * (P.op * diagMulOp f₂L.toFun * P.op) ^ n -
    (P.op * diagMulOp f₂L.toFun * P.op) ^ n * (P.op * diagMulOp f₁L.toFun * P.op) ^ m
  let Q_mid := (P.op * diagMulOp (fun p ↦ f₁L.toFun p ^ m) * P.op) *
      (P.op * diagMulOp (fun p ↦ f₂L.toFun p ^ n) * P.op) -
    (P.op * diagMulOp (fun p ↦ f₂L.toFun p ^ n) * P.op) *
      (P.op * diagMulOp (fun p ↦ f₁L.toFun p ^ m) * P.op)
  let W_pow := P.op * diagMulOp (σ := σ) f₀L.toFun * P.op * Q_pow
  let W_mid := P.op * diagMulOp (σ := σ) f₀L.toFun * P.op * Q_mid
  have hf₀L_supp : ∀ p : ℝ × ℝ, p ∉ Metric.closedBall (0 : ℝ × ℝ) (L * R₀) → f₀L.toFun p = 0 :=
    rescale_closedBall_support hL hsupp
  have hD₀_tc : IsTraceClassOp (diagMulOp (σ := σ) f₀L.toFun) :=
    isTraceClassOp_diagMulOp_of_compactSupport f₀L.bdd hf₀L_supp
  have hWpow_tc : IsTraceClassOp W_pow := ((hD₀_tc.mul_left P.op).mul_right P.op).mul_right Q_pow
  have hWmid_tc : IsTraceClassOp W_mid := ((hD₀_tc.mul_left P.op).mul_right P.op).mul_right Q_mid
  have hb0 := f₀.bound₀_nonneg; have hb10 := f₁.bound₀_nonneg; have hb20 := f₂.bound₀_nonneg
  have hb11 := f₁.bound₁_nonneg; have hb21 := f₂.bound₁_nonneg
  let K_in_scale : ℝ := (1 + f₁.bound₀) ^ m * (1 + f₂.bound₀) ^ n *
    f₁.bound₁ * f₂.bound₁ * (1 + f₁.bound₁) * (1 + f₂.bound₁)
  have hK_in_nn : 0 ≤ K_in_scale := by positivity
  let N_b : ℤ := Nat.ceil (4 * L * R₀) + 1; have hNb_nn : 0 ≤ N_b := by positivity
  have hNb_ge : 4 * (L * R₀) ≤ (N_b : ℝ) :=
    (by simpa [mul_assoc] using Nat.le_ceil (4 * L * R₀) :
      4 * (L * R₀) ≤ (Nat.ceil (4 * L * R₀) : ℝ)).trans
      (by dsimp [N_b]; push_cast; linarith only)
  have hNb_le : (N_b : ℝ) ≤ (4 * R₀ + 2) * L := by
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * L * R₀)
    have h1 : (N_b : ℝ) < 4 * L * R₀ + 2 := by dsimp [N_b]; push_cast; linarith only [hc]
    linarith only [h1, hL1]
  let S_site : Finset (ℤ × ℤ) := Finset.Ico (-N_b) N_b ×ˢ Finset.Ico (-N_b) N_b
  have hS_not_mem : ∀ j : ℤ × ℤ, j ∉ S_site → 4 * (L * R₀) ≤ latNorm j := fun j hj ↦
    hNb_ge.trans (siteBox_symm_not_mem hNb_nn hj)
  have hS_site_card : (S_site.card : ℝ) ≤ B_box ^ 2 * L ^ 2 := by
    rw [siteBox_symm_card hNb_nn]
    have h2N : 2 * (N_b : ℝ) ≤ B_box * L := by dsimp only [B_box]; linarith only [hNb_le, hL]
    exact (sq_le_sq' (by nlinarith [hNb_nn, hBbox, hL]) h2N).trans_eq (by ring)
  obtain ⟨hsub_sum, hout_raw⟩ := hext f₀L.bound₀_nonneg f₀L.norm_le hf₀L_supp S_site hS_not_mem
    (hin_bd hL1 f₁L f₂L)
  have hW_sub_sum : Summable fun j : LatticeSite σ ↦
      ⟪siteBasis j, (W_pow - W_mid) (siteBasis j)⟫_ℂ :=
    hsub_sum.congr fun j ↦ by dsimp only [W_pow, W_mid]; rw [← mul_sub]
  have hpi2 : ‖2 * Real.pi * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hL_le_L3 : L ≤ L ^ 3 := le_self_pow₀ hL1 (by decide)
  rw [norm_mul, hpi2, ← operatorTrace_sub hWpow_tc hWmid_tc,
    operatorTrace_eq_tsum_siteBasis (hWpow_tc.sub hWmid_tc),
      tsum_site_split_finset S_site hW_sub_sum]
  let B_site : ℝ := C_pow * (f₀.bound₀ * K_in_scale) / L ^ 3
  have hB_site : 0 ≤ B_site := by positivity
  have hin_le : ‖∑ j ∈ S_site, ∑ a : σ,
      ⟪siteBasis (j, a), (W_pow - W_mid) (siteBasis (j, a))⟫_ℂ‖ ≤
      C_pow * (f₀.bound₀ * K_in_scale) * cardσ * B_box ^ 2 / L := by
    have hterm : ∀ j : ℤ × ℤ, ∀ a : σ,
        ‖⟪siteBasis (j, a), (W_pow - W_mid) (siteBasis (j, a))⟫_ℂ‖ ≤ B_site := fun j a ↦
      (hpow_bd hL1 f₀L f₁L f₂L (j, a)).trans_eq
        (by dsimp [B_site, K_in_scale, f₀L, f₁L, f₂L, rescaleSV]; ring)
    calc ‖∑ j ∈ S_site, ∑ a : σ, ⟪siteBasis (j, a), (W_pow - W_mid) (siteBasis (j, a))⟫_ℂ‖
        ≤ ∑ j ∈ S_site, ∑ a : σ, ‖⟪siteBasis (j, a), (W_pow - W_mid) (siteBasis (j, a))⟫_ℂ‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _)
      _ ≤ ∑ _j ∈ S_site, ∑ _a : σ, B_site :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun a _ ↦ hterm j a
      _ = (S_site.card : ℝ) * cardσ * B_site := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardσ]; ring
      _ ≤ (B_box ^ 2 * L ^ 2) * cardσ * B_site :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hS_site_card (Nat.cast_nonneg _)) hB_site
      _ = C_pow * (f₀.bound₀ * K_in_scale) * cardσ * B_box ^ 2 / L := by
          dsimp only [B_site]; field_simp [hL.ne']
  have hout_le : ‖∑' j : LatticeSite σ,
      if j.1 ∈ S_site then (0 : ℂ) else ⟪siteBasis j, (W_pow - W_mid) (siteBasis j)⟫_ℂ‖ ≤
      C_ext * f₀.bound₀ * (C_in * K_in_scale) / L := by
    have heq : (∑' j : LatticeSite σ,
        if j.1 ∈ S_site then (0 : ℂ) else ⟪siteBasis j, (W_pow - W_mid) (siteBasis j)⟫_ℂ) =
        ∑' j : LatticeSite σ, if j.1 ∈ S_site then (0 : ℂ) else
          ⟪siteBasis j, (P.op * diagMulOp (σ := σ) f₀L.toFun * P.op * (Q_pow - Q_mid))
            (siteBasis j)⟫_ℂ :=
      tsum_congr fun j ↦ by by_cases hj : j.1 ∈ S_site <;> simp [hj, W_pow, W_mid, mul_sub]
    rw [heq]
    refine hout_raw.trans ?_
    rw [show C_ext * f₀L.bound₀ * (C_in * (1 + f₁L.bound₀) ^ m * (1 + f₂L.bound₀) ^ n *
          f₁L.bound₁ * f₂L.bound₁ * (1 + f₁L.bound₁) * (1 + f₂L.bound₁) / L ^ 3) =
        C_ext * f₀.bound₀ * (C_in * K_in_scale) / L ^ 3 by
      dsimp [K_in_scale, f₀L, f₁L, f₂L, rescaleSV]; ring]
    exact div_le_div_of_nonneg_left (by positivity) hL hL_le_L3
  calc (2 * Real.pi) *
        ‖(∑ j ∈ S_site, ∑ a : σ, ⟪siteBasis (j, a), (W_pow - W_mid) (siteBasis (j, a))⟫_ℂ) +
          (∑' j : LatticeSite σ,
            if j.1 ∈ S_site then (0 : ℂ) else ⟪siteBasis j, (W_pow - W_mid) (siteBasis j)⟫_ℂ)‖
      ≤ (2 * Real.pi) * (C_pow * (f₀.bound₀ * K_in_scale) * cardσ * B_box ^ 2 / L +
          C_ext * f₀.bound₀ * (C_in * K_in_scale) / L) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hin_le hout_le))
          (by positivity [Real.pi_pos])
    _ = (2 * Real.pi) * (C_pow * cardσ * B_box ^ 2 + C_ext * C_in) *
          f₀.bound₀ * (1 + f₁.bound₀) ^ m * (1 + f₂.bound₀) ^ n *
          f₁.bound₁ * f₂.bound₁ * (1 + f₁.bound₁) * (1 + f₂.bound₁) / L := by
        dsimp only [K_in_scale]; ring

private lemma bulk_main_trace_sub_riemann_le {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ C_ext C_p : ℝ, 0 ≤ C_ext ∧ 0 ≤ C_p ∧ ∀ (f₀ g₁ g₂ : SlowVaryingFn 1),
      (∀ p : ℝ × ℝ, p ∉ Metric.closedBall (0 : ℝ × ℝ) R₀ → f₀.toFun p = 0) →
      ∀ {L : ℝ} (hL : 0 < L), 4 ≤ L →
      let f₀L := rescaleSV f₀ hL; let g₁L := rescaleSV g₁ hL; let g₂L := rescaleSV g₂ hL
      let W_main := P.op * diagMulOp (σ := σ) f₀L.toFun * P.op *
        (P.op * diagMulOp g₁L.toFun * P.op * diagMulOp g₂L.toFun * P.op -
         P.op * diagMulOp g₂L.toFun * P.op * diagMulOp g₁L.toFun * P.op)
      let Δ : ℕ := max 1 (Nat.floor (Real.sqrt L))
      let M : ℤ := Nat.ceil (((4 * R₀ + 1) * L) / Δ) + 1
      let h : ℝ := (Δ : ℝ) / L
      let riem := ∑ k ∈ Finset.Ico (-M) M ×ˢ Finset.Ico (-M) M,
        h ^ 2 * jacobianForm f₀.toFun g₁.toFun g₂.toFun 1 1 ((k.1 : ℝ) * h, (k.2 : ℝ) * h)
      ‖(2 * Real.pi * Complex.I) * W_main.operatorTrace -
          realSpaceChern P standardKitaevPartition * ((riem : ℝ) : ℂ)‖ ≤
        C_ext * (f₀.bound₀ * g₁.bound₁ * g₂.bound₁) / L +
        C_p * (f₀.bound₁ * g₁.bound₁ * g₂.bound₁ +
          f₀.bound₀ * (g₁.bound₂ * g₂.bound₁ + g₁.bound₁ * g₂.bound₂) +
          f₀.bound₀ * g₁.bound₁ * g₂.bound₁) * L ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨K_M, hKM, r_M, hrM, hM_bd⟩ := P_comm_comm_P_of_lipschitz P
  obtain ⟨C_ext, hCext, hext⟩ := compactSupport_outside_box_trace_le P r_M hrM
  obtain ⟨C_patch, hCpatch, hpatch⟩ := patch_linearization_approx P
  refine ⟨(2 * Real.pi) * (C_ext * (2 * K_M)), 16 * (4 * R₀ + 3) ^ 2 * C_patch,
    by positivity [Real.pi_pos], by positivity [hR₀], fun f₀ g₁ g₂ hsupp {L} hL hL4 ↦ ?_⟩
  dsimp only
  have hL1 : 1 ≤ L := by linarith only [hL4]
  let f₀L := rescaleSV f₀ hL; let g₁L := rescaleSV g₁ hL; let g₂L := rescaleSV g₂ hL
  let Q_main := P.op * diagMulOp (σ := σ) g₁L.toFun * P.op * diagMulOp g₂L.toFun * P.op -
    P.op * diagMulOp g₂L.toFun * P.op * diagMulOp g₁L.toFun * P.op
  let W_main := P.op * diagMulOp (σ := σ) f₀L.toFun * P.op * Q_main
  have hf₀L_supp : ∀ p : ℝ × ℝ, p ∉ Metric.closedBall (0 : ℝ × ℝ) (L * R₀) → f₀L.toFun p = 0 :=
    rescale_closedBall_support hL hsupp
  have hWmain_tc : IsTraceClassOp W_main :=
    (((isTraceClassOp_diagMulOp_of_compactSupport f₀L.bdd hf₀L_supp).mul_left P.op).mul_right
      P.op).mul_right Q_main
  have hQ_main : MatrixExpBound Q_main (2 * K_M * g₁.bound₁ * g₂.bound₁ / L ^ 2) r_M := by
    have hlip1 : ∀ a b : ℤ × ℤ, |g₁L.toFun (a.1, a.2) - g₁L.toFun (b.1, b.2)| ≤
        (g₁L.bound₁ / L) * latDist a b := fun a b ↦
      (g₁L.abs_sub_le (a.1, a.2) (b.1, b.2)).trans_eq (by rw [← latDist_def a b])
    have hlip2 : ∀ a b : ℤ × ℤ, |g₂L.toFun (a.1, a.2) - g₂L.toFun (b.1, b.2)| ≤
        (g₂L.bound₁ / L) * latDist a b := fun a b ↦
      (g₂L.abs_sub_le (a.1, a.2) (b.1, b.2)).trans_eq (by rw [← latDist_def a b])
    have hb1 := div_nonneg g₁L.bound₁_nonneg hL.le
    have hb2 := div_nonneg g₂L.bound₁_nonneg hL.le
    dsimp only [Q_main]
    rw [comm_P_diagMul_eq P g₁L.toFun g₂L.toFun g₁L.bdd g₂L.bdd, mul_sub, sub_mul]
    exact ((hM_bd hb1 hb2 g₁L.bdd g₂L.bdd hlip1 hlip2).sub
      (hM_bd hb2 hb1 g₂L.bdd g₁L.bdd hlip2 hlip1)).mono_const
      (le_of_eq (by dsimp [g₁L, g₂L, rescaleSV]; ring))
  obtain ⟨hΔ1, hΔ_le_sqrt, _, hM_nn, hMΔ_ge, _, _, hP_all_card⟩ := patch_grid_geom hR₀ hL4
  let Δ : ℕ := max 1 (Nat.floor (Real.sqrt L))
  let M : ℤ := Nat.ceil (((4 * R₀ + 1) * L) / Δ) + 1
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  let P_all : Finset (ℤ × ℤ) := Finset.Ico (-M) M ×ˢ Finset.Ico (-M) M
  let S_site : Finset (ℤ × ℤ) :=
    Finset.Ico (-M * (Δ : ℤ)) (M * (Δ : ℤ)) ×ˢ Finset.Ico (-M * (Δ : ℤ)) (M * (Δ : ℤ))
  have hS_not_mem : ∀ j : ℤ × ℤ, j ∉ S_site → 4 * (L * R₀) ≤ latNorm j := fun j hj ↦ by
    have hMΔ_nn : (0 : ℤ) ≤ M * (Δ : ℤ) := mul_nonneg hM_nn (Int.natCast_nonneg Δ)
    have h1 := siteBox_symm_not_mem hMΔ_nn (by simpa [S_site, neg_mul] using hj)
    push_cast at h1; exact hMΔ_ge.trans h1
  obtain ⟨hW_main_sum, hout_raw⟩ := hext f₀L.bound₀_nonneg f₀L.norm_le hf₀L_supp S_site
    hS_not_mem hQ_main
  have hpi2 : ‖2 * Real.pi * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hL_le_L2 : L ≤ L ^ 2 := le_self_pow₀ hL1 (by decide)
  have hb00 := f₀.bound₀_nonneg; have hb01 := f₀.bound₁_nonneg
  have hb11 := g₁.bound₁_nonneg; have hb12 := g₁.bound₂_nonneg
  have hb21 := g₂.bound₁_nonneg; have hb22 := g₂.bound₂_nonneg
  have herr_out :
      ‖(2 * Real.pi * Complex.I) * ∑' j : LatticeSite σ,
          if j.1 ∈ S_site then (0 : ℂ) else ⟪siteBasis j, W_main (siteBasis j)⟫_ℂ‖ ≤
      (2 * Real.pi) * (C_ext * (2 * K_M)) * (f₀.bound₀ * g₁.bound₁ * g₂.bound₁) / L := by
    rw [norm_mul, hpi2]
    have hout_le : ‖∑' j : LatticeSite σ,
        if j.1 ∈ S_site then (0 : ℂ) else ⟪siteBasis j, W_main (siteBasis j)⟫_ℂ‖ ≤
        C_ext * (2 * K_M) * (f₀.bound₀ * g₁.bound₁ * g₂.bound₁) / L := by
      refine hout_raw.trans ?_
      rw [show C_ext * f₀L.bound₀ * (2 * K_M * g₁.bound₁ * g₂.bound₁ / L ^ 2) =
          C_ext * (2 * K_M) * (f₀.bound₀ * g₁.bound₁ * g₂.bound₁) / L ^ 2 by
        dsimp [f₀L, rescaleSV]; ring]
      exact div_le_div_of_nonneg_left (by positivity) hL hL_le_L2
    exact (mul_le_mul_of_nonneg_left hout_le (by positivity [Real.pi_pos])).trans_eq (by ring)
  let h : ℝ := (Δ : ℝ) / L
  let riem := ∑ k ∈ P_all,
    h ^ 2 * jacobianForm f₀.toFun g₁.toFun g₂.toFun 1 1 ((k.1 : ℝ) * h, (k.2 : ℝ) * h)
  let K_patch_scale : ℝ := f₀.bound₁ * g₁.bound₁ * g₂.bound₁ +
    f₀.bound₀ * (g₁.bound₂ * g₂.bound₁ + g₁.bound₁ * g₂.bound₂) + f₀.bound₀ * g₁.bound₁ * g₂.bound₁
  have herr_in :
      ‖(2 * Real.pi * Complex.I) *
          (∑ j ∈ S_site, ∑ a : σ, ⟪siteBasis (j, a), W_main (siteBasis (j, a))⟫_ℂ) -
        realSpaceChern P standardKitaevPartition * ((riem : ℝ) : ℂ)‖ ≤
      (16 * (4 * R₀ + 3) ^ 2 * C_patch) * K_patch_scale * L ^ (-(1 / 2 : ℝ)) := by
    have hbi : (∑ j ∈ S_site, ∑ a : σ, ⟪siteBasis (j, a), W_main (siteBasis (j, a))⟫_ℂ) =
        ∑ k ∈ P_all, ∑ j ∈ patchFinset Δ k, ∑ a : σ,
          ⟪siteBasis (j, a), W_main (siteBasis (j, a))⟫_ℂ := by
      dsimp only [S_site, P_all]
      rw [siteBox_eq_biUnion_patchFinset hΔ1 hM_nn]
      exact Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ patchFinset_disjoint_of_ne Δ hne
    have hriem_eq : ((riem : ℝ) : ℂ) =
        ∑ k ∈ P_all, (((Δ : ℝ) ^ 2 *
          jacobianForm f₀L.toFun g₁L.toFun g₂L.toFun 1 1 (patchCorner Δ k) : ℝ) : ℂ) := by
      dsimp only [riem]; rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ ↦ congrArg Complex.ofReal
        (jacobianForm_rescale_eq f₀ g₁ g₂ hL Δ k).symm
    rw [hbi, hriem_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hΔ3 : (Δ : ℝ) ^ 3 / L ^ 3 ≤ L ^ (-(3 / 2 : ℝ)) := by
      have h2 : (Real.sqrt L) ^ 3 / L ^ 3 = L ^ (-(3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L ^ (1 / 2 : ℝ)) 3,
          ← Real.rpow_mul hL.le, ← Real.rpow_natCast L 3, ← Real.rpow_sub hL]; norm_num
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hΔ_pos.le hΔ_le_sqrt 3)
        (by positivity)).trans_eq h2
    have hΔ1_le : (Δ : ℝ) / L ^ 2 ≤ L ^ (-(3 / 2 : ℝ)) := by
      have h2 : Real.sqrt L / L ^ 2 = L ^ (-(3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast L 2, ← Real.rpow_sub hL]; norm_num
      exact (div_le_div_of_nonneg_right hΔ_le_sqrt (by positivity)).trans_eq h2
    have hW_eq : P.op * diagMulOp (σ := σ) f₀L.toFun * P.op *
          (P.op * diagMulOp g₁L.toFun * P.op * (P.op * diagMulOp g₂L.toFun * P.op) -
           P.op * diagMulOp g₂L.toFun * P.op * (P.op * diagMulOp g₁L.toFun * P.op)) =
        W_main := by
      dsimp only [W_main, Q_main]
      simp only [mul_assoc]
      rw [← mul_assoc P.op P.op, P.isIdempotent, ← mul_assoc P.op P.op, P.isIdempotent]
    have hpatch_k : ∀ k ∈ P_all,
        ‖(2 * Real.pi * Complex.I) *
            (∑ j ∈ patchFinset Δ k, ∑ a : σ, ⟪siteBasis (j, a), W_main (siteBasis (j, a))⟫_ℂ) -
          realSpaceChern P standardKitaevPartition *
            (((Δ : ℝ) ^ 2 *
              jacobianForm f₀L.toFun g₁L.toFun g₂L.toFun 1 1 (patchCorner Δ k) : ℝ) : ℂ)‖ ≤
        C_patch * K_patch_scale * L ^ (-(3 / 2 : ℝ)) := fun k _ ↦ by
      have hp := hpatch f₀L g₁L g₂L Δ hΔ1 k
      rw [hW_eq] at hp
      have hle1 : (f₀L.bound₁ * g₁L.bound₁ * g₂L.bound₁ +
            f₀L.bound₀ * (g₁L.bound₂ * g₂L.bound₁ + g₁L.bound₁ * g₂L.bound₂)) *
            (Δ : ℝ) ^ 3 / L ^ 3 +
          f₀L.bound₀ * g₁L.bound₁ * g₂L.bound₁ * (Δ : ℝ) / L ^ 2 ≤
          K_patch_scale * L ^ (-(3 / 2 : ℝ)) := by
        rw [show (f₀L.bound₁ * g₁L.bound₁ * g₂L.bound₁ +
              f₀L.bound₀ * (g₁L.bound₂ * g₂L.bound₁ + g₁L.bound₁ * g₂L.bound₂)) *
              (Δ : ℝ) ^ 3 / L ^ 3 +
            f₀L.bound₀ * g₁L.bound₁ * g₂L.bound₁ * (Δ : ℝ) / L ^ 2 =
          (f₀.bound₁ * g₁.bound₁ * g₂.bound₁ +
              f₀.bound₀ * (g₁.bound₂ * g₂.bound₁ + g₁.bound₁ * g₂.bound₂)) *
              ((Δ : ℝ) ^ 3 / L ^ 3) +
            (f₀.bound₀ * g₁.bound₁ * g₂.bound₁) * ((Δ : ℝ) / L ^ 2) by
          dsimp [f₀L, g₁L, g₂L, rescaleSV]; ring]
        calc _ ≤ (f₀.bound₁ * g₁.bound₁ * g₂.bound₁ +
                f₀.bound₀ * (g₁.bound₂ * g₂.bound₁ + g₁.bound₁ * g₂.bound₂)) *
                L ^ (-(3 / 2 : ℝ)) +
              (f₀.bound₀ * g₁.bound₁ * g₂.bound₁) * L ^ (-(3 / 2 : ℝ)) := by gcongr
          _ = K_patch_scale * L ^ (-(3 / 2 : ℝ)) := by dsimp only [K_patch_scale]; ring
      exact hp.trans ((mul_le_mul_of_nonneg_left hle1 hCpatch).trans_eq (by ring))
    calc ‖∑ k ∈ P_all, _‖
        ≤ ∑ k ∈ P_all, _ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ P_all, (C_patch * K_patch_scale * L ^ (-(3 / 2 : ℝ))) := Finset.sum_le_sum hpatch_k
      _ = (P_all.card : ℝ) * (C_patch * K_patch_scale * L ^ (-(3 / 2 : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (16 * (4 * R₀ + 3) ^ 2 * L) * (C_patch * K_patch_scale * L ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hP_all_card (by positivity)
      _ = (16 * (4 * R₀ + 3) ^ 2 * C_patch) * K_patch_scale * (L * L ^ (-(3 / 2 : ℝ))) := by ring
      _ = (16 * (4 * R₀ + 3) ^ 2 * C_patch) * K_patch_scale * L ^ (-(1 / 2 : ℝ)) := by
          congr 1; conv_lhs => lhs; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL]; norm_num
  have hmain_tr : W_main.operatorTrace =
      (∑ j ∈ S_site, ∑ a : σ, ⟪siteBasis (j, a), W_main (siteBasis (j, a))⟫_ℂ) +
        (∑' j : LatticeSite σ,
          if j.1 ∈ S_site then (0 : ℂ) else ⟪siteBasis j, W_main (siteBasis j)⟫_ℂ) := by
    rw [operatorTrace_eq_tsum_siteBasis hWmain_tc, tsum_site_split_finset S_site hW_main_sum]
  rw [show (2 * Real.pi * Complex.I) * W_main.operatorTrace -
        realSpaceChern P standardKitaevPartition * ((riem : ℝ) : ℂ) =
      ((2 * Real.pi * Complex.I) *
        (∑' j : LatticeSite σ,
          if j.1 ∈ S_site then (0 : ℂ) else ⟪siteBasis j, W_main (siteBasis j)⟫_ℂ)) +
      ((2 * Real.pi * Complex.I) *
          (∑ j ∈ S_site, ∑ a : σ, ⟪siteBasis (j, a), W_main (siteBasis (j, a))⟫_ℂ) -
        realSpaceChern P standardKitaevPartition * ((riem : ℝ) : ℂ)) by rw [hmain_tr]; ring]
  exact (norm_add_le _ _).trans (add_le_add herr_out herr_in)

/-- **Bulk Jacobian integral limit for compactly supported $f_0$**
(Appendix B, Eqs. B.2–B.3, `main.tex:841, 852`):
For $f_0, f_1, f_2 \in \mathrm{SlowVaryingFn}(1)$ with $\mathrm{supp}(f_0) \subseteq
\overline{B}(0, R_0)$ and $m, n \ge 1$,
$\lim_{L \to \infty} 2\pi i \, \mathrm{Tr}\!\left(P f_0^{(L)} P [(P f_1^{(L)} P)^m,
(P f_2^{(L)} P)^n]\right) = \nu(P) \int_{\mathbb{R}^2} f_0 \, df_1^m \wedge df_2^n$. -/
theorem bulk_gradient_integral_limit {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (f₀ f₁ f₂ : SlowVaryingFn 1) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hsupp : ∀ p : ℝ × ℝ, p ∉ Metric.closedBall (0 : ℝ × ℝ) R₀ → f₀.toFun p = 0)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Tendsto (fun L : ℝ ↦
      if hL : 0 < L then
        (2 * Real.pi * Complex.I) *
          (P.op * diagMulOp (σ := σ) (f₀.rescale hL).toFun * P.op *
            ((P.op * diagMulOp (f₁.rescale hL).toFun * P.op) ^ m *
              (P.op * diagMulOp (f₂.rescale hL).toFun * P.op) ^ n -
             (P.op * diagMulOp (f₂.rescale hL).toFun * P.op) ^ n *
              (P.op * diagMulOp (f₁.rescale hL).toFun * P.op) ^ m)).operatorTrace
      else 0)
      atTop (𝓝 (realSpaceChern P standardKitaevPartition *
        ((∫ p : ℝ × ℝ, jacobianForm f₀.toFun f₁.toFun f₂.toFun m n p : ℝ) : ℂ))) := by
  let g₁ : SlowVaryingFn 1 := f₁.pow m
  let g₂ : SlowVaryingFn 1 := f₂.pow n
  let J : ℝ × ℝ → ℝ := jacobianForm f₀.toFun g₁.toFun g₂.toFun 1 1
  rw [integral_congr_ae (Filter.Eventually.of_forall fun p ↦
    (jacobianForm_pow_eq f₀ f₁ f₂ m n p).symm)]
  have hJ_supp : ∀ p : ℝ × ℝ, p ∉ Metric.closedBall (0 : ℝ × ℝ) R₀ → J p = 0 := fun p hp ↦ by
    dsimp [J]; rw [jacobianForm_def, hsupp p hp]; ring
  have hriem := patch_riemann_sum_tendsto (continuous_jacobianForm_one f₀ g₁ g₂) hR₀ hJ_supp
  obtain ⟨C₁, hC₁, hpow_sub⟩ := bulk_pow_trace_sub_le P hR₀ hm hn
  obtain ⟨C₂, C₃, hC₂, hC₃, hmain_sub⟩ := bulk_main_trace_sub_riemann_le P hR₀
  have hb0 := f₀.bound₀_nonneg; have hb01 := f₀.bound₁_nonneg
  have hb10 := f₁.bound₀_nonneg; have hb20 := f₂.bound₀_nonneg
  have hb11 := f₁.bound₁_nonneg; have hb21 := f₂.bound₁_nonneg
  have hg11 := g₁.bound₁_nonneg; have hg12 := g₁.bound₂_nonneg
  have hg21 := g₂.bound₁_nonneg; have hg22 := g₂.bound₂_nonneg
  let K₁ := C₁ * f₀.bound₀ * (1 + f₁.bound₀) ^ m * (1 + f₂.bound₀) ^ n *
    f₁.bound₁ * f₂.bound₁ * (1 + f₁.bound₁) * (1 + f₂.bound₁)
  let K₂ := C₂ * (f₀.bound₀ * g₁.bound₁ * g₂.bound₁)
  let K₃ := C₃ * (f₀.bound₁ * g₁.bound₁ * g₂.bound₁ +
    f₀.bound₀ * (g₁.bound₂ * g₂.bound₁ + g₁.bound₁ * g₂.bound₂) + f₀.bound₀ * g₁.bound₁ * g₂.bound₁)
  let riemFn : ℝ → ℝ := fun L ↦
    let Δ : ℕ := max 1 (Nat.floor (Real.sqrt L))
    let M : ℤ := Nat.ceil (((4 * R₀ + 1) * L) / Δ) + 1
    let h : ℝ := (Δ : ℝ) / L
    ∑ k ∈ Finset.Ico (-M) M ×ˢ Finset.Ico (-M) M, h ^ 2 * J ((k.1 : ℝ) * h, (k.2 : ℝ) * h)
  have h_tot_err : ∀ L : ℝ, 4 ≤ L →
      ‖(if hL : 0 < L then
          (2 * Real.pi * Complex.I) *
            (P.op * diagMulOp (σ := σ) (f₀.rescale hL).toFun * P.op *
              ((P.op * diagMulOp (f₁.rescale hL).toFun * P.op) ^ m *
                (P.op * diagMulOp (f₂.rescale hL).toFun * P.op) ^ n -
               (P.op * diagMulOp (f₂.rescale hL).toFun * P.op) ^ n *
                (P.op * diagMulOp (f₁.rescale hL).toFun * P.op) ^ m)).operatorTrace
        else 0) -
        realSpaceChern P standardKitaevPartition * ((∫ p : ℝ × ℝ, J p : ℝ) : ℂ)‖ ≤
      K₁ / L + K₂ / L + K₃ * L ^ (-(1 / 2 : ℝ)) +
        ‖realSpaceChern P standardKitaevPartition‖ * |riemFn L - ∫ p : ℝ × ℝ, J p| := by
    intro L hL4
    have hL : 0 < L := by linarith only [hL4]
    have hL1 : 1 ≤ L := by linarith only [hL4]
    rw [dite_eq_left hL, rescaleSV_eq_rescale f₀ hL, rescaleSV_eq_rescale f₁ hL,
      rescaleSV_eq_rescale f₂ hL]
    have h1 := hpow_sub f₀ f₁ f₂ hsupp hL hL1
    have h2 := hmain_sub f₀ g₁ g₂ hsupp hL hL4
    have hg1 : (fun p ↦ (rescaleSV f₁ hL).toFun p ^ m) = (rescaleSV g₁ hL).toFun :=
      funext fun p ↦ (SlowVaryingFn.pow_apply f₁ m (p.1 / L, p.2 / L)).symm
    have hg2 : (fun p ↦ (rescaleSV f₂ hL).toFun p ^ n) = (rescaleSV g₂ hL).toFun :=
      funext fun p ↦ (SlowVaryingFn.pow_apply f₂ n (p.1 / L, p.2 / L)).symm
    have hQ_eq : (P.op * diagMulOp (fun p ↦ (rescaleSV f₁ hL).toFun p ^ m) * P.op) *
          (P.op * diagMulOp (fun p ↦ (rescaleSV f₂ hL).toFun p ^ n) * P.op) -
        (P.op * diagMulOp (fun p ↦ (rescaleSV f₂ hL).toFun p ^ n) * P.op) *
          (P.op * diagMulOp (fun p ↦ (rescaleSV f₁ hL).toFun p ^ m) * P.op) =
        P.op * diagMulOp (rescaleSV g₁ hL).toFun * P.op *
          diagMulOp (rescaleSV g₂ hL).toFun * P.op -
        P.op * diagMulOp (rescaleSV g₂ hL).toFun * P.op *
          diagMulOp (rescaleSV g₁ hL).toFun * P.op := by
      rw [hg1, hg2]; simp only [mul_assoc]
      rw [← mul_assoc P.op P.op, P.isIdempotent, ← mul_assoc P.op P.op, P.isIdempotent]
    have h1' : ‖(2 * Real.pi * Complex.I) *
          ((P.op * diagMulOp (σ := σ) (rescaleSV f₀ hL).toFun * P.op *
              ((P.op * diagMulOp (rescaleSV f₁ hL).toFun * P.op) ^ m *
                (P.op * diagMulOp (rescaleSV f₂ hL).toFun * P.op) ^ n -
               (P.op * diagMulOp (rescaleSV f₂ hL).toFun * P.op) ^ n *
                (P.op * diagMulOp (rescaleSV f₁ hL).toFun * P.op) ^ m)).operatorTrace -
            (P.op * diagMulOp (σ := σ) (rescaleSV f₀ hL).toFun * P.op *
              (P.op * diagMulOp (rescaleSV g₁ hL).toFun * P.op *
                  diagMulOp (rescaleSV g₂ hL).toFun * P.op -
                P.op * diagMulOp (rescaleSV g₂ hL).toFun * P.op *
                  diagMulOp (rescaleSV g₁ hL).toFun * P.op)).operatorTrace)‖ ≤ K₁ / L := by
      dsimp only [K₁]
      convert h1 using 4
      exact congrArg (fun x ↦
        (P.op * diagMulOp (σ := σ) (rescaleSV f₀ hL).toFun * P.op * x).operatorTrace) hQ_eq.symm
    have h4 : ‖realSpaceChern P standardKitaevPartition * ((riemFn L : ℝ) : ℂ) -
        realSpaceChern P standardKitaevPartition * ((∫ p : ℝ × ℝ, J p : ℝ) : ℂ)‖ =
        ‖realSpaceChern P standardKitaevPartition‖ * |riemFn L - ∫ p : ℝ × ℝ, J p| := by
      rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1'' : ‖(2 * Real.pi * Complex.I) *
          (P.op * diagMulOp (σ := σ) (rescaleSV f₀ hL).toFun * P.op *
            ((P.op * diagMulOp (rescaleSV f₁ hL).toFun * P.op) ^ m *
              (P.op * diagMulOp (rescaleSV f₂ hL).toFun * P.op) ^ n -
             (P.op * diagMulOp (rescaleSV f₂ hL).toFun * P.op) ^ n *
              (P.op * diagMulOp (rescaleSV f₁ hL).toFun * P.op) ^ m)).operatorTrace -
        (2 * Real.pi * Complex.I) *
          (P.op * diagMulOp (σ := σ) (rescaleSV f₀ hL).toFun * P.op *
            (P.op * diagMulOp (rescaleSV g₁ hL).toFun * P.op *
                diagMulOp (rescaleSV g₂ hL).toFun * P.op -
              P.op * diagMulOp (rescaleSV g₂ hL).toFun * P.op *
                diagMulOp (rescaleSV g₁ hL).toFun * P.op)).operatorTrace‖ ≤ K₁ / L := by
      rw [← mul_sub]; exact h1'
    have htri : ∀ a b c : ℂ, ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := fun a b c ↦ by
      rw [show a - c = (a - b) + (b - c) by ring]; exact norm_add_le _ _
    have hstep := (htri _ (realSpaceChern P standardKitaevPartition * ((riemFn L : ℝ) : ℂ)) _).trans
      (add_le_add ((htri _ _ _).trans (add_le_add h1'' h2)) h4.le)
    exact hstep.trans_eq (by dsimp only [J, K₂, K₃]; ring)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht1 : Tendsto (fun L : ℝ ↦ K₁ / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have ht2 : Tendsto (fun L : ℝ ↦ K₂ / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have ht3 : Tendsto (fun L : ℝ ↦ K₃ * L ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K₃
  have ht4 : Tendsto (fun L : ℝ ↦
      ‖realSpaceChern P standardKitaevPartition‖ * |riemFn L - ∫ p : ℝ × ℝ, J p|) atTop (𝓝 0) := by
    simpa only [Real.dist_eq, mul_zero] using
      (tendsto_iff_dist_tendsto_zero.mp hriem).const_mul ‖realSpaceChern P standardKitaevPartition‖
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨4, h_tot_err⟩) (by simpa using ((ht1.add ht2).add ht3).add ht4)

end BulkJacobianLimit

end Papers.arxiv_2211_04510
