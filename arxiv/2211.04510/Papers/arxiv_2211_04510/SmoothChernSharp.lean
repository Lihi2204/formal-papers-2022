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

public import Papers.arxiv_2211_04510.SmoothChernLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Patch-wise Taylor Linearization for the Smooth Noncommutative Chern Number

Formalizes the patch-wise Taylor linearization stage of Appendix B of Fan, Zhang, and Gu
(`arXiv:2211.04510v1`):

- `patch_linearization_approx`: patch-wise Taylor linearization of
  $2\pi i \, \mathrm{Tr}_{\mathrm{patch}}(P g_0 P [P g_1 P, P g_2 P])$ against
  $\nu(P) \, \Delta^2 \, \mathrm{jacobianForm}(g_0, g_1, g_2, 1, 1)(\mathrm{corner}_k)$ with
  explicit $O(\Delta^3 / L^3 + \Delta / L^2)$ error (Appendix B, Eq. B.6, including the corrected
  topological factor $\nu(P) / (2\pi i)$).

The bulk Jacobian integral limit (Eqs. B.2–B.3), smooth boundary Stokes formula (Eqs. 2.10, B.1,
B.7–B.8), and blurred-edge Beta reduction (Eqs. 2.11–2.12, B.9–B.10) build on this module in
`SmoothChernBulk.lean` and `SmoothChernBlurred.lean`.

## Source correspondence

`main.tex`, Appendix B (, Eq. B.6).
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace MeasureTheory
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

/-! ### Section 1: Patch-wise Taylor linearization (Appendix B, Eq. B.6) -/

section PatchLinearization

private abbrev expW (r : ℝ) (j a c b : ℤ × ℤ) : ℝ :=
  Real.exp (-r * latDist j a) * Real.exp (-r * latDist a c) * Real.exp (-r * latDist c b)

private lemma norm_sq_eq_tsum_siteBasis {σ : Type*} (φ : SingleParticleHilbert σ) :
    (Summable fun k : LatticeSite σ ↦ ‖⟪siteBasis k, φ⟫_ℂ‖ ^ 2) ∧
      ‖φ‖ ^ 2 = ∑' k : LatticeSite σ, ‖⟪siteBasis k, φ⟫_ℂ‖ ^ 2 := by
  have hs : Summable fun k : LatticeSite σ ↦ ‖⟪siteBasis k, φ⟫_ℂ‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, (siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply]
      using ((siteHilbertBasis σ).repr φ).2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine ⟨hs, ?_⟩
  rw [← (siteHilbertBasis σ).repr.norm_map φ, lp.norm_eq_tsum_rpow (by norm_num),
    ENNReal.toReal_ofNat, one_div, ← Real.rpow_natCast,
    ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity),
    show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  exact tsum_congr fun k ↦ by
    simp only [Real.rpow_two, (siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply]

private lemma diagMulOp_opNorm_le {σ : Type*} {φ : ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ p : ℝ × ℝ, |φ p| ≤ B) :
    ‖(diagMulOp (σ := σ) φ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun ψ ↦ ?_
  have h1 := norm_sq_eq_tsum_siteBasis ψ; have h2 := norm_sq_eq_tsum_siteBasis (diagMulOp φ ψ)
  have hle : ∑' k, ‖⟪siteBasis k, diagMulOp (σ := σ) φ ψ⟫_ℂ‖ ^ 2 ≤
      B ^ 2 * ∑' k, ‖⟪siteBasis k, ψ⟫_ℂ‖ ^ 2 := by
    rw [← tsum_mul_left]; refine h2.1.tsum_le_tsum (fun k ↦ ?_) (h1.1.mul_left _)
    rw [← ContinuousLinearMap.adjoint_inner_left (diagMulOp φ),
      (diagMulOp_isSelfAdjoint φ).adjoint_eq, diagMulOp_siteBasis ⟨B, hφ⟩ k, inner_smul_left,
      Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hφ _) 2) (sq_nonneg _)
  rw [← h1.2, ← h2.2] at hle
  exact le_of_sq_le_sq (hle.trans_eq (by ring)) (mul_nonneg hB (norm_nonneg ψ))

private lemma opNorm_le_of_matrix_exp_bound {σ : Type*} [Finite σ]
    {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ} {M r : ℝ}
    (hM : 0 ≤ M) (hr : 0 < r) (hdec : ∀ j k : LatticeSite σ,
      ‖⟪siteBasis j, T (siteBasis k)⟫_ℂ‖ ≤ M * Real.exp (-r * latDist j.1 k.1)) :
    ‖T‖ ≤ M * ∑' l : LatticeSite σ, Real.exp (-r * latNorm l.1) := by
  set Z : ℝ := ∑' l : LatticeSite σ, Real.exp (-r * latNorm l.1)
  have hZ : 0 ≤ Z := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound T (mul_nonneg hM hZ) fun ψ ↦ ?_
  let w : LatticeSite σ → LatticeSite σ → ℝ := fun j k ↦ Real.exp (-r * latDist j.1 k.1)
  let c : LatticeSite σ → ℝ := fun k ↦ ‖⟪siteBasis k, ψ⟫_ℂ‖
  have hw1 : ∀ j k, w j k ≤ 1 := fun j k ↦ Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (latDist_nonneg _ _))
  have hp2 := norm_sq_eq_tsum_siteBasis ψ; have hTp2 := norm_sq_eq_tsum_siteBasis (T ψ)
  have hrow : ∀ j, Summable fun k ↦ w j k * c k ^ 2 := fun j ↦ hp2.1.of_nonneg_of_le
    (fun _ ↦ by positivity) fun k ↦ mul_le_of_le_one_left (sq_nonneg _) (hw1 j k)
  have hcs : ∀ j, ‖⟪siteBasis j, T ψ⟫_ℂ‖ ^ 2 ≤ M ^ 2 * Z * ∑' k, w j k * c k ^ 2 := fun j ↦ by
    have hk1 : Summable (w j) :=
      (summable_exp_neg_latDist_site (σ := σ) hr j).congr fun k ↦ by simp [w, latDist_comm]
    have hps : Summable fun k ↦ w j k * c k :=
      (hp2.1.add hk1).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
        have hsq : w j k ^ 2 ≤ w j k :=
          (sq (w j k)).symm ▸ mul_le_of_le_one_right (Real.exp_nonneg _) (hw1 j k)
        linarith [two_mul_le_add_sq (w j k) (c k), show 0 ≤ w j k * c k by positivity]
    have hnj : ‖⟪siteBasis j, T ψ⟫_ℂ‖ ≤ M * ∑' k, w j k * c k := by
      have hm := (((siteHilbertBasis σ).hasSum_repr ψ).mapL T).mapL (innerSL ℂ (siteBasis j))
      change ‖(innerSL ℂ (siteBasis j)) (T ψ)‖ ≤ _
      rw [← hm.tsum_eq, show (∑' k, (innerSL ℂ (siteBasis j)) (T (((siteHilbertBasis σ).repr ψ)
            k • siteHilbertBasis σ k))) = ∑' k, ⟪siteBasis k, ψ⟫_ℂ *
          ⟪siteBasis j, T (siteBasis k)⟫_ℂ from tsum_congr fun k ↦ by
            rw [map_smul, map_smul, innerSL_apply_apply, smul_eq_mul,
              (siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply], ← tsum_mul_left]
      have hle : ∀ k, ‖⟪siteBasis k, ψ⟫_ℂ * ⟪siteBasis j, T (siteBasis k)⟫_ℂ‖ ≤
          M * (w j k * c k) := fun k ↦ by rw [norm_mul, mul_comm]; exact
        (mul_le_mul_of_nonneg_right (hdec j k) (norm_nonneg _)).trans_eq (by ring)
      have hs := (hps.mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
      exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle (hps.mul_left M))
    have hts : (∑' k, w j k * c k) ^ 2 ≤ Z * ∑' k, w j k * c k ^ 2 := by
      refine (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ by positivity) (hps.tsum_le_of_sum_le
        fun s ↦ Real.le_sqrt_of_sq_le ?_) 2).trans_eq (Real.sq_sqrt (by positivity))
      let a := fun k ↦ Real.sqrt (w j k); let b := fun k ↦ a k * c k
      simp_rw [show ∀ k, w j k * c k = a k * b k from fun k ↦ by
        dsimp [a, b]; rw [← mul_assoc, Real.mul_self_sqrt (Real.exp_nonneg _)]]
      exact (Finset.sum_mul_sq_le_sq_mul_sq s a b).trans (mul_le_mul
        ((Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (Real.exp_nonneg _)).trans_le
          ((hk1.sum_le_tsum s fun _ _ ↦ Real.exp_nonneg _).trans_eq
            ((tsum_congr fun k ↦ by simp [latDist_comm]).trans (tsum_exp_neg_latDist_eq r j))))
        ((Finset.sum_congr rfl fun k _ ↦ by dsimp [b, a]; rw [mul_pow, Real.sq_sqrt
          (Real.exp_nonneg _)]).trans_le ((hrow j).sum_le_tsum s fun _ _ ↦ by positivity))
        (by positivity) hZ)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnj 2).trans
      (by rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hts (sq_nonneg M)).trans_eq (by ring))
  have hT : (∑' j : LatticeSite σ, ‖⟪siteBasis j, T ψ⟫_ℂ‖ ^ 2) ≤ (M * Z * ‖ψ‖) ^ 2 := by
    refine hTp2.1.tsum_le_of_sum_le fun s ↦ ?_
    have hs : Summable fun k ↦ ∑ j ∈ s, w j k * c k ^ 2 :=
      (hp2.1.mul_left (s.card : ℝ)).of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        positivity) fun k ↦ (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (hw1 j k) (sq_nonneg _)).trans_eq (by dsimp [c]; simp [nsmul_eq_mul])
    calc ∑ j ∈ s, ‖⟪siteBasis j, T ψ⟫_ℂ‖ ^ 2
        ≤ ∑ j ∈ s, M ^ 2 * Z * ∑' k, w j k * c k ^ 2 := Finset.sum_le_sum fun j _ ↦ hcs j
      _ = M ^ 2 * Z * ∑' k, ∑ j ∈ s, w j k * c k ^ 2 := by
          rw [← Finset.mul_sum, (Summable.tsum_finsetSum (s := s) fun j _ ↦ hrow j).symm]
      _ ≤ M ^ 2 * Z * ∑' k, Z * c k ^ 2 := mul_le_mul_of_nonneg_left (hs.tsum_le_tsum (fun k ↦ by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right
            (((summable_exp_neg_latDist_site (σ := σ) hr k).sum_le_tsum s fun _ _ ↦
              Real.exp_nonneg _).trans_eq (tsum_exp_neg_latDist_eq r k)) (sq_nonneg _))
          (hp2.1.mul_left Z)) (by positivity)
      _ = (M * Z * ‖ψ‖) ^ 2 := by rw [tsum_mul_left, ← hp2.2]; ring
  rw [← hTp2.2] at hT; exact le_of_sq_le_sq hT (by positivity)

private lemma gappedProjector_opNorm_le {σ : Type*} [Fintype σ] (P : GappedProjector σ) :
    ‖P.op‖ ≤ P.decayConst *
      ∑' l : LatticeSite σ, Real.exp (-(1 / P.corrLength) * latNorm l.1) :=
  opNorm_le_of_matrix_exp_bound P.decayConst_pos.le (div_pos zero_lt_one P.corrLength_pos)
    fun j k ↦ (P.decay j k).trans_eq (by ring_nf)

private lemma comm_diagMulOp_opNorm_le {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {K : ℝ} (hK : 0 ≤ K) {φ : ℝ × ℝ → ℝ} (hφ : ∃ B : ℝ, ∀ p : ℝ × ℝ, |φ p| ≤ B)
    (hlip : ∀ j k : ℤ × ℤ, |φ (j.1, j.2) - φ (k.1, k.2)| ≤ K * latDist j k) :
    ‖P.op * diagMulOp (σ := σ) φ - diagMulOp φ * P.op‖ ≤ K * P.decayConst * (2 * P.corrLength) *
      ∑' l : LatticeSite σ, Real.exp (-(1 / (2 * P.corrLength)) * latNorm l.1) := by
  have hξ := P.corrLength_pos
  obtain ⟨hm1, hm21, hm22⟩ := (matrixExpBound_iff _ _ _).mp
    ((MatrixExpBound.of_gappedProjector P).comm_diagMulOp_of_lipschitz hK hφ hlip)
  refine (opNorm_le_of_matrix_exp_bound hm1 hm21 hm22).trans_eq ?_
  rw [show (1 / P.corrLength) / 2 = 1 / (2 * P.corrLength) by field_simp [hξ.ne'],
    show 2 / (1 / P.corrLength) = 2 * P.corrLength by field_simp [hξ.ne']]

private lemma comm_sv_opNorm_le {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {L : ℝ} (g : SlowVaryingFn L) :
    ‖P.op * diagMulOp (σ := σ) g.toFun - diagMulOp g.toFun * P.op‖ ≤
      P.decayConst * (2 * P.corrLength) *
        (∑' l : LatticeSite σ, Real.exp (-(1 / (2 * P.corrLength)) * latNorm l.1)) *
        (g.bound₁ / L) :=
  (comm_diagMulOp_opNorm_le P (div_nonneg g.bound₁_nonneg g.scale_pos.le) g.bdd fun a b ↦
    (g.abs_sub_le (a.1, a.2) (b.1, b.2)).trans_eq (by simp [latDist_def])).trans_eq (by ring)

private lemma P_sand_mul {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (X Y : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) :
    (P.op * X * P.op) * (P.op * Y * P.op) = P.op * X * P.op * Y * P.op := by
  rw [show (P.op * X * P.op) * (P.op * Y * P.op) = P.op * X * (P.op * P.op) * Y * P.op from by
    simp only [mul_assoc], P.isIdempotent]

private lemma comm_P_sv_opNorm_le {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {L : ℝ} (g₁ g₂ : SlowVaryingFn L) :
    ‖P.op * diagMulOp (σ := σ) g₁.toFun * P.op * diagMulOp g₂.toFun * P.op -
      P.op * diagMulOp g₂.toFun * P.op * diagMulOp g₁.toFun * P.op‖ ≤
      2 * (P.decayConst *
          ∑' l : LatticeSite σ, Real.exp (-(1 / P.corrLength) * latNorm l.1)) ^ 2 *
        (P.decayConst * (2 * P.corrLength) *
          ∑' l : LatticeSite σ, Real.exp (-(1 / (2 * P.corrLength)) * latNorm l.1)) ^ 2 *
        (g₁.bound₁ * g₂.bound₁ / L ^ 2) := by
  rw [comm_P_diagMul_eq P g₁.toFun g₂.toFun g₁.bdd g₂.bdd]
  have hP := gappedProjector_opNorm_le P; have h1 := comm_sv_opNorm_le P g₁
  have h2 := comm_sv_opNorm_le P g₂; have hC := P.decayConst_pos.le
  have hξ := P.corrLength_pos.le; have hb1 := g₁.bound₁_nonneg; have hb2 := g₂.bound₁_nonneg
  have hL := g₁.scale_pos.le
  exact ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hP
    ((norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans (mul_le_mul h1 h2
      (norm_nonneg _) (by positivity))) ((norm_mul_le _ _).trans (mul_le_mul h2 h1
      (norm_nonneg _) (by positivity))))) (norm_nonneg _) (by positivity))) hP (norm_nonneg _)
    (by positivity))).trans_eq (by ring)

private lemma expW_nonneg (r : ℝ) (j a c b : ℤ × ℤ) : 0 ≤ expW r j a c b := by positivity

private lemma det_coord_le {σ : Type*} (a c b : LatticeSite σ) :
    |((c.1.1 : ℝ) - a.1.1) * ((b.1.2 : ℝ) - c.1.2) -
        ((c.1.2 : ℝ) - a.1.2) * ((b.1.1 : ℝ) - c.1.1)| ≤
      2 * latDist a.1 c.1 * latDist c.1 b.1 := by
  have hl : ∀ p q : ℤ × ℤ, |(q.1 : ℝ) - p.1| ≤ latDist p q ∧ |(q.2 : ℝ) - p.2| ≤ latDist p q :=
    fun p q ↦ ⟨by rw [latDist_def, abs_sub_comm (q.1 : ℝ)]; linarith [abs_nonneg ((p.2 : ℝ) - q.2)],
      by rw [latDist_def, abs_sub_comm (q.2 : ℝ)]; linarith [abs_nonneg ((p.1 : ℝ) - q.1)]⟩
  refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
  linarith [mul_le_mul (hl a.1 c.1).1 (hl c.1 b.1).2 (abs_nonneg _) (latDist_nonneg _ _),
    mul_le_mul (hl a.1 c.1).2 (hl c.1 b.1).1 (abs_nonneg _) (latDist_nonneg _ _)]

private lemma expW_mul_le {k r : ℝ} (hk : 1 ≤ k) (hr : 0 < r) {j a c b : ℤ × ℤ} :
    latDist a c * latDist c b * expW (k * r) j a c b ≤ (1 / r) ^ 2 := by
  have h0 : Real.exp (-(k * r) * latDist j a) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (latDist_nonneg _ _))
  have hkr : ∀ d : ℝ, 0 ≤ d → d * Real.exp (-(k * r) * d) ≤ 1 / r := fun d hd ↦
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.le hk) hd])) hd).trans
      (exp_neg_absorb hr)
  calc latDist a c * latDist c b * expW (k * r) j a c b
      = Real.exp (-(k * r) * latDist j a) * (latDist a c * Real.exp (-(k * r) * latDist a c)) *
          (latDist c b * Real.exp (-(k * r) * latDist c b)) := by dsimp [expW]; ring
    _ ≤ 1 * (1 / r) * (1 / r) :=
        mul_le_mul
          (mul_le_mul h0 (hkr _ (latDist_nonneg _ _))
            (mul_nonneg (latDist_nonneg _ _) (Real.exp_nonneg _)) zero_le_one)
          (hkr _ (latDist_nonneg _ _))
          (mul_nonneg (latDist_nonneg _ _) (Real.exp_nonneg _))
          (mul_nonneg zero_le_one (div_nonneg zero_le_one hr.le))
    _ = (1 / r) ^ 2 := by ring

private def P4_ker {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (j a c b l : LatticeSite σ) : ℂ :=
  ⟪siteBasis j, P.op (siteBasis a)⟫_ℂ * ⟪siteBasis a, P.op (siteBasis c)⟫_ℂ *
    ⟪siteBasis c, P.op (siteBasis b)⟫_ℂ * ⟪siteBasis b, P.op (siteBasis l)⟫_ℂ

private lemma P4_ker_bound {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (j a c b l : LatticeSite σ) :
    let r : ℝ := 1 / (12 * P.corrLength)
    ‖P4_ker P j a c b l‖ ≤
      P.decayConst ^ 4 * expW r j.1 a.1 c.1 b.1 * expW (10 * r) j.1 a.1 c.1 b.1 := by
  set r : ℝ := 1 / (12 * P.corrLength); have hC := P.decayConst_pos.le
  have hr : 0 < r := by positivity [P.corrLength_pos]
  dsimp only [P4_ker]; rw [norm_mul, norm_mul, norm_mul]
  have he1 : ∀ d, 0 ≤ d →
      Real.exp (-d / P.corrLength) ≤ Real.exp (-r * d) * Real.exp (-(10 * r) * d) := fun d hd ↦ by
    rw [← Real.exp_add, show -d / P.corrLength = -(12 * r) * d from by
      dsimp [r]; field_simp [P.corrLength_pos.ne']]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hbl := (P.decay b l).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (latDist_nonneg _ _)) P.corrLength_pos.le)))
  calc ‖⟪siteBasis j, P.op (siteBasis a)⟫_ℂ‖ * ‖⟪siteBasis a, P.op (siteBasis c)⟫_ℂ‖ *
        ‖⟪siteBasis c, P.op (siteBasis b)⟫_ℂ‖ * ‖⟪siteBasis b, P.op (siteBasis l)⟫_ℂ‖
      ≤ (P.decayConst * Real.exp (-latDist j.1 a.1 / P.corrLength)) *
          (P.decayConst * Real.exp (-latDist a.1 c.1 / P.corrLength)) *
          (P.decayConst * Real.exp (-latDist c.1 b.1 / P.corrLength)) * P.decayConst := by
        gcongr; exacts [P.decay j a, P.decay a c, P.decay c b]
    _ ≤ P.decayConst ^ 4 *
          ((Real.exp (-r * latDist j.1 a.1) * Real.exp (-(10 * r) * latDist j.1 a.1)) *
            (Real.exp (-r * latDist a.1 c.1) * Real.exp (-(10 * r) * latDist a.1 c.1)) *
            (Real.exp (-r * latDist c.1 b.1) * Real.exp (-(10 * r) * latDist c.1 b.1))) := by
        rw [show (P.decayConst * Real.exp (-latDist j.1 a.1 / P.corrLength)) *
            (P.decayConst * Real.exp (-latDist a.1 c.1 / P.corrLength)) *
            (P.decayConst * Real.exp (-latDist c.1 b.1 / P.corrLength)) * P.decayConst =
            P.decayConst ^ 4 * (Real.exp (-latDist j.1 a.1 / P.corrLength) *
              Real.exp (-latDist a.1 c.1 / P.corrLength) *
              Real.exp (-latDist c.1 b.1 / P.corrLength)) by ring]
        gcongr <;> exact he1 _ (latDist_nonneg _ _)
    _ = _ := by dsimp [expW]; ring

private lemma P4_tsum_bound {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (j0 l0 : LatticeSite σ) (w : LatticeSite σ → LatticeSite σ → LatticeSite σ → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hw : ∀ a c b, |w a c b| * expW (10 * (1 / (12 * P.corrLength))) j0.1 a.1 c.1 b.1 ≤ A) :
    let r : ℝ := 1 / (12 * P.corrLength)
    (∀ a c, Summable fun b ↦ P4_ker P j0 a c b l0 * (w a c b : ℂ)) ∧
      (∀ a, Summable fun c ↦ ∑' b, P4_ker P j0 a c b l0 * (w a c b : ℂ)) ∧
      (Summable fun a ↦ ∑' c, ∑' b, P4_ker P j0 a c b l0 * (w a c b : ℂ)) ∧
      ‖∑' a, ∑' c, ∑' b, P4_ker P j0 a c b l0 * (w a c b : ℂ)‖ ≤
        (P.decayConst ^ 4 * A) * (∑' l : LatticeSite σ, Real.exp (-r * latNorm l.1)) ^ 3 := by
  set r : ℝ := 1 / (12 * P.corrLength); have hC := P.decayConst_pos.le
  have hr : 0 < r := by positivity [P.corrLength_pos]
  refine tsum_three_exp_bound hr j0 (C := P.decayConst ^ 4 * A) (by positivity) fun a c b ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖P4_ker P j0 a c b l0‖ * |w a c b|
      ≤ (P.decayConst ^ 4 * expW r j0.1 a.1 c.1 b.1 * expW (10 * r) j0.1 a.1 c.1 b.1) *
          |w a c b| := mul_le_mul_of_nonneg_right (P4_ker_bound P j0 a c b l0) (abs_nonneg _)
    _ = P.decayConst ^ 4 * expW r j0.1 a.1 c.1 b.1 *
          (|w a c b| * expW (10 * r) j0.1 a.1 c.1 b.1) := by ring
    _ ≤ P.decayConst ^ 4 * expW r j0.1 a.1 c.1 b.1 * A :=
          mul_le_mul_of_nonneg_left (hw a c b) (by positivity [expW_nonneg])
    _ = (P.decayConst ^ 4 * A) * Real.exp (-r * latDist j0.1 a.1) *
          Real.exp (-r * latDist a.1 c.1) * Real.exp (-r * latDist c.1 b.1) := by
        dsimp [expW]; ring

private lemma P4_tsum_sub_bound {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (j0 l0 : LatticeSite σ) (w₁ w₂ : LatticeSite σ → LatticeSite σ → LatticeSite σ → ℝ)
    (A₁ A₂ Ad : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hAd : 0 ≤ Ad)
    (hw₁ : ∀ a c b, |w₁ a c b| * expW (10 * (1 / (12 * P.corrLength))) j0.1 a.1 c.1 b.1 ≤ A₁)
    (hw₂ : ∀ a c b, |w₂ a c b| * expW (10 * (1 / (12 * P.corrLength))) j0.1 a.1 c.1 b.1 ≤ A₂)
    (hwd : ∀ a c b,
      |w₁ a c b - w₂ a c b| * expW (10 * (1 / (12 * P.corrLength))) j0.1 a.1 c.1 b.1 ≤ Ad) :
    let r : ℝ := 1 / (12 * P.corrLength)
    ‖(∑' a, ∑' c, ∑' b, P4_ker P j0 a c b l0 * (w₁ a c b : ℂ)) -
      (∑' a, ∑' c, ∑' b, P4_ker P j0 a c b l0 * (w₂ a c b : ℂ))‖ ≤
      (P.decayConst ^ 4 * Ad) * (∑' l : LatticeSite σ, Real.exp (-r * latNorm l.1)) ^ 3 := by
  have h1 := P4_tsum_bound P j0 l0 w₁ A₁ hA₁ hw₁; have h2 := P4_tsum_bound P j0 l0 w₂ A₂ hA₂ hw₂
  rw [tsum_three_sub_eq h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1]
  simpa [sub_eq_add_neg, mul_add, Complex.ofReal_sub] using
    (P4_tsum_bound P j0 l0 (fun a c b ↦ w₁ a c b - w₂ a c b) Ad hAd hwd).2.2.2

private lemma inner_comm_P_diagMul_term_eq {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {φ₁ φ₂ : ℝ × ℝ → ℝ} (h₁ : ∃ M : ℝ, ∀ p : ℝ × ℝ, |φ₁ p| ≤ M)
    (h₂ : ∃ M : ℝ, ∀ p : ℝ × ℝ, |φ₂ p| ≤ M) (j l : LatticeSite σ) :
    ⟪siteBasis j, ((P.op * diagMulOp (σ := σ) φ₁ * P.op * diagMulOp φ₂ * P.op -
        P.op * diagMulOp φ₂ * P.op * diagMulOp φ₁ * P.op :
        SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis l))⟫_ℂ =
      ∑' a : LatticeSite σ, ∑' c : LatticeSite σ, ∑' b : LatticeSite σ, P4_ker P j a c b l *
        (((φ₁ (c.1.1, c.1.2) - φ₁ (a.1.1, a.1.2)) * (φ₂ (b.1.1, b.1.2) - φ₂ (c.1.1, c.1.2)) -
          (φ₂ (c.1.1, c.1.2) - φ₂ (a.1.1, a.1.2)) *
            (φ₁ (b.1.1, b.1.2) - φ₁ (c.1.1, c.1.2)) : ℝ) : ℂ) := by
  have he1 : ∀ d, 0 ≤ d → Real.exp (-(10 * (1 / (12 * P.corrLength))) * d) ≤ 1 := fun d hd ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity [P.corrLength_pos])) hd)
  have hsingle : ∀ (ψ₁ ψ₂ : ℝ × ℝ → ℝ) (N₁ N₂ : ℝ) (hN₁ : ∀ p, |ψ₁ p| ≤ N₁)
      (hN₂ : ∀ p, |ψ₂ p| ≤ N₂),
      let w : LatticeSite σ → LatticeSite σ → LatticeSite σ → ℝ := fun a c b ↦
        (ψ₁ (c.1.1, c.1.2) - ψ₁ (a.1.1, a.1.2)) * (ψ₂ (b.1.1, b.1.2) - ψ₂ (c.1.1, c.1.2))
      (∀ a c, Summable fun b ↦ P4_ker P j a c b l * (w a c b : ℂ)) ∧
        (∀ a, Summable fun c ↦ ∑' b, P4_ker P j a c b l * (w a c b : ℂ)) ∧
        (Summable fun a ↦ ∑' c, ∑' b, P4_ker P j a c b l * (w a c b : ℂ)) ∧
        ⟪siteBasis j, ((P.op * (P.op * diagMulOp (σ := σ) ψ₁ - diagMulOp ψ₁ * P.op) *
          (P.op * diagMulOp ψ₂ - diagMulOp ψ₂ * P.op) * P.op :
          SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis l))⟫_ℂ =
          ∑' a, ∑' c, ∑' b, P4_ker P j a c b l * (w a c b : ℂ) := fun ψ₁ ψ₂ N₁ N₂ hN₁ hN₂ ↦ by
    have hts := P4_tsum_bound P j l (fun a c b ↦
        (ψ₁ (c.1.1, c.1.2) - ψ₁ (a.1.1, a.1.2)) * (ψ₂ (b.1.1, b.1.2) - ψ₂ (c.1.1, c.1.2)))
      ((2 * max N₁ 0) * (2 * max N₂ 0)) (by positivity) fun a c b ↦ by
        have hd1 : |ψ₁ (c.1.1, c.1.2) - ψ₁ (a.1.1, a.1.2)| ≤ 2 * max N₁ 0 := (abs_sub _ _).trans
          (by linarith [hN₁ (c.1.1, c.1.2), hN₁ (a.1.1, a.1.2), le_max_left N₁ 0])
        have hd2 : |ψ₂ (b.1.1, b.1.2) - ψ₂ (c.1.1, c.1.2)| ≤ 2 * max N₂ 0 := (abs_sub _ _).trans
          (by linarith [hN₂ (b.1.1, b.1.2), hN₂ (c.1.1, c.1.2), le_max_left N₂ 0])
        rw [abs_mul]; dsimp [expW]
        exact (mul_le_mul (mul_le_mul hd1 hd2 (abs_nonneg _) (by positivity))
          (mul_le_mul (mul_le_mul (he1 _ (latDist_nonneg _ _)) (he1 _ (latDist_nonneg _ _))
            (Real.exp_nonneg _) zero_le_one) (he1 _ (latDist_nonneg _ _))
            (Real.exp_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)
    refine ⟨hts.1, hts.2.1, hts.2.2.1, ?_⟩
    rw [show P.op * (P.op * diagMulOp (σ := σ) ψ₁ - diagMulOp ψ₁ * P.op) *
        (P.op * diagMulOp ψ₂ - diagMulOp ψ₂ * P.op) * P.op = P.op *
        ((P.op * diagMulOp ψ₁ - diagMulOp ψ₁ * P.op) *
          ((P.op * diagMulOp ψ₂ - diagMulOp ψ₂ * P.op) * P.op)) from by simp only [mul_assoc],
      inner_mul_siteBasis_eq]
    refine tsum_congr fun a ↦ ?_; rw [inner_mul_siteBasis_eq, ← tsum_mul_left]
    refine tsum_congr fun c ↦ ?_; rw [inner_mul_siteBasis_eq, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun b ↦ ?_; dsimp only [P4_ker]
    rw [inner_comm_diagMulOp_gen P.op ⟨N₁, hN₁⟩ a c, inner_comm_diagMulOp_gen P.op ⟨N₂, hN₂⟩ c b]
    push_cast; ring
  obtain ⟨M₁, hM₁⟩ := h₁; obtain ⟨M₂, hM₂⟩ := h₂
  have hs1 := hsingle φ₁ φ₂ M₁ M₂ hM₁ hM₂; have hs2 := hsingle φ₂ φ₁ M₂ M₁ hM₂ hM₁
  rw [comm_P_diagMul_eq P φ₁ φ₂ ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩, mul_sub, sub_mul, sub_apply,
    inner_sub_right, ← mul_assoc P.op, ← mul_assoc P.op, hs1.2.2.2, hs2.2.2.2,
    tsum_three_sub_eq hs1.1 hs1.2.1 hs1.2.2.1 hs2.1 hs2.2.1 hs2.2.2.1]
  exact tsum_congr fun a ↦ tsum_congr fun c ↦ tsum_congr fun b ↦ by push_cast; ring

private lemma smoothRampX_sub_le_div' {Δ a b : ℝ} (hΔ : 0 < Δ) :
    |smoothRampX Δ a - smoothRampX Δ b| ≤ |a - b| / Δ := by
  have hc : ∀ x : ℝ, smoothRampX Δ x = max 0 (min x Δ) / Δ := fun x ↦ by
    rw [smoothRampX_def]; split_ifs with h1 h2
    · rw [min_eq_left (h1.le.trans hΔ.le), max_eq_left h1.le, zero_div]
    · rw [min_eq_left h2, max_eq_right (not_lt.mp h1)]
    · rw [min_eq_right (not_le.mp h2).le, max_eq_right hΔ.le, div_self hΔ.ne']
  rw [hc a, hc b, ← sub_div, abs_div, abs_of_pos hΔ, div_le_div_iff_of_pos_right hΔ,
    max_comm 0 (min a Δ), max_comm 0 (min b Δ)]
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  rcases le_total a Δ with ha | ha <;> rcases le_total b Δ with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_le]; exact ⟨by linarith [neg_le_abs (a - b)],
      by linarith [abs_nonneg (a - b)]⟩
  · rw [min_eq_right ha, min_eq_left hb, abs_le]; exact ⟨by linarith [abs_nonneg (a - b)],
      by linarith [le_abs_self (a - b)]⟩
  · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _

private lemma poly_exp_absorb {r Δ d0 d1 d2 : ℝ} (hr : 0 < r) (hΔ : 1 ≤ Δ)
    (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) :
    (2 * Δ + d0 + d1 + d2) * (d1 * d2) *
        (Real.exp (-(10 * r) * d0) * Real.exp (-(10 * r) * d1) * Real.exp (-(10 * r) * d2)) ≤
      (2 + 1 / r) * (1 / r + (1 / r) ^ 2) ^ 2 * Δ := by
  have hd0e : (2 + d0) * Real.exp (-r * d0) ≤ 2 + 1 / r := by
    have := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hd0)
    linarith [exp_neg_absorb (t := d0) hr]
  have h1sq : ∀ d : ℝ, 0 ≤ d → (1 + d) * d * Real.exp (-(2 * r) * d) ≤ 1 / r + (1 / r) ^ 2 :=
    fun d hd ↦ by
      have h1 : d * Real.exp (-(2 * r) * d) ≤ 1 / r := (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith)) hd).trans (exp_neg_absorb (t := d) hr)
      have h2 : d ^ 2 * Real.exp (-(2 * r) * d) ≤ (1 / r) ^ 2 :=
        ((by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring :
          d ^ 2 * Real.exp (-(2 * r) * d) = (d * Real.exp (-r * d)) ^ 2).le).trans
          (pow_le_pow_left₀ (by positivity) (exp_neg_absorb (t := d) hr) 2)
      linarith
  have hpoly : 2 * Δ + d0 + d1 + d2 ≤ Δ * ((2 + d0) * (1 + d1) * (1 + d2)) := by
    nlinarith [mul_nonneg hd0 hd1, mul_nonneg hd0 hd2, mul_nonneg hd1 hd2,
      mul_nonneg (mul_nonneg hd0 hd1) hd2]
  have hmul : (Δ * ((2 + d0) * (1 + d1) * (1 + d2))) * (d1 * d2) *
      (Real.exp (-r * d0) * Real.exp (-(2 * r) * d1) * Real.exp (-(2 * r) * d2)) ≤
      Δ * (2 + 1 / r) * (1 / r + (1 / r) ^ 2) * (1 / r + (1 / r) ^ 2) :=
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hd0e (by linarith)) (h1sq d1 hd1)
      (by positivity) (by positivity)) (h1sq d2 hd2) (by positivity) (by positivity)).trans_eq'
      (by ring)
  have heall : Real.exp (-(10 * r) * d0) * Real.exp (-(10 * r) * d1) * Real.exp (-(10 * r) * d2) ≤
      Real.exp (-r * d0) * Real.exp (-(2 * r) * d1) * Real.exp (-(2 * r) * d2) :=
    mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _) (Real.exp_nonneg _))
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _) (by positivity)
  exact ((mul_le_mul (mul_le_mul_of_nonneg_right hpoly (by positivity)) heall (by positivity)
    (by positivity)).trans hmul).trans_eq (by ring)

private lemma patch_taylor_pair_bound {σ : Type*} {L r : ℝ} (hr : 0 < r) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    {v : ℝ × ℝ} {j0 : LatticeSite σ} (hv_j : |(j0.1.1 : ℝ) - v.1| + |(j0.1.2 : ℝ) - v.2| ≤ 2 * Δ)
    (f₁ f₂ : SlowVaryingFn L) (a c b : LatticeSite σ) :
    |(f₁.toFun (c.1.1, c.1.2) - f₁.toFun (a.1.1, a.1.2)) *
        (f₂.toFun (b.1.1, b.1.2) - f₂.toFun (c.1.1, c.1.2)) -
      (partialX f₁.toFun v * ((c.1.1 : ℝ) - a.1.1) +
        partialY f₁.toFun v * ((c.1.2 : ℝ) - a.1.2)) *
      (partialX f₂.toFun v * ((b.1.1 : ℝ) - c.1.1) +
        partialY f₂.toFun v * ((b.1.2 : ℝ) - c.1.2))| * expW (10 * r) j0.1 a.1 c.1 b.1 ≤
    (2 + 1 / r) * (1 / r + (1 / r) ^ 2) ^ 2 *
      (f₁.bound₂ * f₂.bound₁ + f₁.bound₁ * f₂.bound₂) * (Δ : ℝ) / L ^ 3 := by
  have hL := f₁.scale_pos; have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  let L₁ := partialX f₁.toFun v * ((c.1.1 : ℝ) - a.1.1) +
    partialY f₁.toFun v * ((c.1.2 : ℝ) - a.1.2)
  let L₂ := partialX f₂.toFun v * ((b.1.1 : ℝ) - c.1.1) +
    partialY f₂.toFun v * ((b.1.2 : ℝ) - c.1.2)
  let R₁ := f₁.toFun (c.1.1, c.1.2) - f₁.toFun (a.1.1, a.1.2) - L₁
  let R₂ := f₂.toFun (b.1.1, b.1.2) - f₂.toFun (c.1.1, c.1.2) - L₂
  have hL1 : |L₁| ≤ (f₁.bound₁ / L) * latDist a.1 c.1 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_sub_comm (c.1.1 : ℝ), abs_sub_comm (c.1.2 : ℝ), latDist_def]
    exact (add_le_add (mul_le_mul_of_nonneg_right (f₁.partialX_le v) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (f₁.partialY_le v) (abs_nonneg _))).trans_eq (by ring)
  have hF2 : |f₂.toFun (b.1.1, b.1.2) - f₂.toFun (c.1.1, c.1.2)| ≤
      (f₂.bound₁ / L) * latDist c.1 b.1 := (f₂.abs_sub_le _ _).trans_eq
    (by rw [latDist_def, abs_sub_comm (b.1.1 : ℝ), abs_sub_comm (b.1.2 : ℝ)])
  have htri : ∀ p q : ℤ × ℤ, |(q.1 : ℝ) - v.1| + |(q.2 : ℝ) - v.2| ≤
      |(p.1 : ℝ) - v.1| + |(p.2 : ℝ) - v.2| + latDist p q := fun p q ↦ by
    have hx := abs_add_le ((q.1 : ℝ) - p.1) (p.1 - v.1)
    have hy := abs_add_le ((q.2 : ℝ) - p.2) (p.2 - v.2)
    simp only [sub_add_sub_cancel] at hx hy
    rw [abs_sub_comm (q.1 : ℝ) p.1] at hx; rw [abs_sub_comm (q.2 : ℝ) p.2] at hy
    rw [latDist_def]; linarith
  have hrem : ∀ (f : SlowVaryingFn L) (p q : ℤ × ℤ) (D : ℝ),
      |(q.1 : ℝ) - v.1| + |(q.2 : ℝ) - v.2| + latDist q p ≤ D →
      |f.toFun (p.1, p.2) - f.toFun (q.1, q.2) -
        (partialX f.toFun v * ((p.1 : ℝ) - q.1) + partialY f.toFun v * ((p.2 : ℝ) - q.2))| ≤
        (f.bound₂ / L ^ 2) * D * latDist q p := fun f p q D hD ↦ by
    have hr' := f.taylor_remainder_le v (p.1, p.2) (q.1, q.2); dsimp only at hr'
    rw [add_assoc _ |(p.1 : ℝ) - q.1|, show |(p.1 : ℝ) - q.1| + |(p.2 : ℝ) - q.2| =
      latDist q p from by rw [latDist_def, abs_sub_comm (p.1 : ℝ), abs_sub_comm (p.2 : ℝ)]] at hr'
    exact hr'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD
      (div_nonneg f.bound₂_nonneg (sq_nonneg L))) (latDist_nonneg _ _))
  have hd0 := latDist_nonneg j0.1 a.1; have hd1 := latDist_nonneg a.1 c.1
  have hd2 := latDist_nonneg c.1 b.1
  let Dtot := 2 * (Δ : ℝ) + latDist j0.1 a.1 + latDist a.1 c.1 + latDist c.1 b.1
  have hR1 : |R₁| ≤ (f₁.bound₂ / L ^ 2) * Dtot * latDist a.1 c.1 := (hrem f₁ c.1 a.1
    (2 * Δ + latDist j0.1 a.1 + latDist a.1 c.1) (by linarith [htri j0.1 a.1])).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
      (div_nonneg f₁.bound₂_nonneg (sq_nonneg L))) hd1)
  have hR2 : |R₂| ≤ (f₂.bound₂ / L ^ 2) * Dtot * latDist c.1 b.1 :=
    hrem f₂ b.1 c.1 Dtot (by linarith [htri j0.1 a.1, htri a.1 c.1])
  have hb11 := f₁.bound₁_nonneg; have hb12 := f₁.bound₂_nonneg
  have hb21 := f₂.bound₁_nonneg; have hb22 := f₂.bound₂_nonneg
  have hcb : |R₁ * (f₂.toFun (b.1.1, b.1.2) - f₂.toFun (c.1.1, c.1.2)) + L₁ * R₂| ≤
      ((f₁.bound₂ * f₂.bound₁ + f₁.bound₁ * f₂.bound₂) / L ^ 3) *
        (Dtot * (latDist a.1 c.1 * latDist c.1 b.1)) := ((abs_add_le _ _).trans (add_le_add
    ((abs_mul _ _).trans_le (mul_le_mul hR1 hF2 (abs_nonneg _) (by positivity)))
    ((abs_mul _ _).trans_le (mul_le_mul hL1 hR2 (abs_nonneg _) (by positivity))))).trans_eq
    (by ring)
  rw [show (f₁.toFun (c.1.1, c.1.2) - f₁.toFun (a.1.1, a.1.2)) *
      (f₂.toFun (b.1.1, b.1.2) - f₂.toFun (c.1.1, c.1.2)) - L₁ * L₂ =
      R₁ * (f₂.toFun (b.1.1, b.1.2) - f₂.toFun (c.1.1, c.1.2)) + L₁ * R₂ from by
    dsimp only [R₁, R₂]; ring]
  refine (mul_le_mul_of_nonneg_right hcb (expW_nonneg _ _ _ _ _)).trans ?_; rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (poly_exp_absorb hr hΔ1 hd0 hd1 hd2) (by positivity)).trans_eq
    (by ring)

private lemma patch_box_corner_dist {Δ : ℕ} {k j : ℤ × ℤ} (hj : j ∈ patchFinset Δ k) :
    |(j.1 : ℝ) - (patchCorner Δ k).1| ≤ Δ ∧ |(j.2 : ℝ) - (patchCorner Δ k).2| ≤ Δ := by
  rw [mem_patchFinset_iff] at hj; rw [patchCorner_def]
  have h1 : (k.1 : ℝ) * Δ ≤ j.1 := by exact_mod_cast hj.1
  have h2 : (j.1 : ℝ) < (((k.1 + 1) * Δ : ℤ) : ℝ) := by exact_mod_cast hj.2.1
  have h3 : (k.2 : ℝ) * Δ ≤ j.2 := by exact_mod_cast hj.2.2.1
  have h4 : (j.2 : ℝ) < (((k.2 + 1) * Δ : ℤ) : ℝ) := by exact_mod_cast hj.2.2.2
  push_cast at h2 h4 ⊢
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma det_grad_le {L : ℝ} (g₁ g₂ : SlowVaryingFn L) (v : ℝ × ℝ) :
    |partialX g₁.toFun v * partialY g₂.toFun v - partialY g₁.toFun v * partialX g₂.toFun v| ≤
      2 * g₁.bound₁ * g₂.bound₁ / L ^ 2 := by
  have hL := g₁.scale_pos; have hb1 := g₁.bound₁_nonneg; have hb2 := g₂.bound₁_nonneg
  refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul (g₁.partialX_le v) (g₂.partialY_le v) (abs_nonneg _)
    (by positivity)) (mul_le_mul (g₁.partialY_le v) (g₂.partialX_le v) (abs_nonneg _)
    (by positivity))).trans_eq (by ring)

private lemma patch_taylor_site_bound {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {L : ℝ} (g₁ g₂ : SlowVaryingFn L) {Δ : ℕ} (hΔ : 1 ≤ Δ) {k j : ℤ × ℤ}
    (hj : j ∈ patchFinset Δ k) (s₀ : σ) :
    let r : ℝ := 1 / (12 * P.corrLength)
    let Z : ℝ := ∑' l : LatticeSite σ, Real.exp (-r * latNorm l.1)
    let detG : ℝ := partialX g₁.toFun (patchCorner Δ k) * partialY g₂.toFun (patchCorner Δ k) -
      partialY g₁.toFun (patchCorner Δ k) * partialX g₂.toFun (patchCorner Δ k)
    let M₁₂ := P.op * diagMulOp (σ := σ) g₁.toFun * P.op * diagMulOp g₂.toFun * P.op -
      P.op * diagMulOp g₂.toFun * P.op * diagMulOp g₁.toFun * P.op
    ‖⟪siteBasis (j, s₀), M₁₂ (siteBasis (j, s₀))⟫_ℂ -
      (detG : ℂ) * ∑' a : LatticeSite σ, ∑' c : LatticeSite σ, ∑' b : LatticeSite σ,
        P4_ker P (j, s₀) a c b (j, s₀) * ((((c.1.1 : ℝ) - a.1.1) * ((b.1.2 : ℝ) - c.1.2) -
          ((c.1.2 : ℝ) - a.1.2) * ((b.1.1 : ℝ) - c.1.1) : ℝ) : ℂ)‖ ≤
      2 * (P.decayConst ^ 4 * Z ^ 3 * (2 + 1 / r) * (1 / r + (1 / r) ^ 2) ^ 2) *
        (g₁.bound₂ * g₂.bound₁ + g₁.bound₁ * g₂.bound₂) * (Δ : ℝ) / L ^ 3 := by
  dsimp only; set r : ℝ := 1 / (12 * P.corrLength)
  have hr : 0 < r := by positivity [P.corrLength_pos]
  have hL := g₁.scale_pos; have hb1 := g₁.bound₁_nonneg; have hb2 := g₂.bound₁_nonneg
  have hb1' := g₁.bound₂_nonneg; have hb2' := g₂.bound₂_nonneg; let v := patchCorner Δ k
  let detG := partialX g₁.toFun v * partialY g₂.toFun v - partialY g₁.toFun v * partialX g₂.toFun v
  let j0 : LatticeSite σ := (j, s₀); have hpb := patch_box_corner_dist hj
  have hv_j : |(j0.1.1 : ℝ) - v.1| + |(j0.1.2 : ℝ) - v.2| ≤ 2 * Δ := by linarith [hpb.1, hpb.2]
  let W_ex : LatticeSite σ → LatticeSite σ → LatticeSite σ → ℝ := fun a c b ↦
    (g₁.toFun (c.1.1, c.1.2) - g₁.toFun (a.1.1, a.1.2)) *
      (g₂.toFun (b.1.1, b.1.2) - g₂.toFun (c.1.1, c.1.2)) -
    (g₂.toFun (c.1.1, c.1.2) - g₂.toFun (a.1.1, a.1.2)) *
      (g₁.toFun (b.1.1, b.1.2) - g₁.toFun (c.1.1, c.1.2))
  let W_det : LatticeSite σ → LatticeSite σ → LatticeSite σ → ℝ := fun a c b ↦
    ((c.1.1 : ℝ) - a.1.1) * ((b.1.2 : ℝ) - c.1.2) - ((c.1.2 : ℝ) - a.1.2) * ((b.1.1 : ℝ) - c.1.1)
  let W_lin : LatticeSite σ → LatticeSite σ → LatticeSite σ → ℝ := fun a c b ↦ detG * W_det a c b
  let Bsub := 2 * (2 + 1 / r) * (1 / r + (1 / r) ^ 2) ^ 2 *
    (g₁.bound₂ * g₂.bound₁ + g₁.bound₁ * g₂.bound₂) * (Δ : ℝ) / L ^ 3
  let Blin := 4 * (g₁.bound₁ * g₂.bound₁ / L ^ 2) * (1 / r) ^ 2
  have hW_sub : ∀ a c b, |W_ex a c b - W_lin a c b| * expW (10 * r) j0.1 a.1 c.1 b.1 ≤ Bsub :=
    fun a c b ↦ by
      rw [show W_ex a c b - W_lin a c b =
          ((g₁.toFun (c.1.1, c.1.2) - g₁.toFun (a.1.1, a.1.2)) *
            (g₂.toFun (b.1.1, b.1.2) - g₂.toFun (c.1.1, c.1.2)) -
            (partialX g₁.toFun v * ((c.1.1 : ℝ) - a.1.1) +
              partialY g₁.toFun v * ((c.1.2 : ℝ) - a.1.2)) *
            (partialX g₂.toFun v * ((b.1.1 : ℝ) - c.1.1) +
              partialY g₂.toFun v * ((b.1.2 : ℝ) - c.1.2))) -
          ((g₂.toFun (c.1.1, c.1.2) - g₂.toFun (a.1.1, a.1.2)) *
            (g₁.toFun (b.1.1, b.1.2) - g₁.toFun (c.1.1, c.1.2)) -
            (partialX g₂.toFun v * ((c.1.1 : ℝ) - a.1.1) +
              partialY g₂.toFun v * ((c.1.2 : ℝ) - a.1.2)) *
            (partialX g₁.toFun v * ((b.1.1 : ℝ) - c.1.1) +
              partialY g₁.toFun v * ((b.1.2 : ℝ) - c.1.2))) from by
        dsimp only [W_ex, W_lin, W_det, detG]; ring]
      exact ((mul_le_mul_of_nonneg_right (abs_sub _ _) (expW_nonneg _ _ _ _ _)).trans_eq
        (add_mul _ _ _)).trans ((add_le_add (patch_taylor_pair_bound hr hΔ hv_j g₁ g₂ a c b)
          (patch_taylor_pair_bound hr hΔ hv_j g₂ g₁ a c b)).trans_eq (by dsimp [Bsub]; ring))
  have hW_lin_bd : ∀ a c b, |W_lin a c b| * expW (10 * r) j0.1 a.1 c.1 b.1 ≤ Blin := fun a c b ↦ by
    dsimp only [W_lin]; rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul (det_grad_le g₁ g₂ v) (det_coord_le a c b)
      (abs_nonneg _) (by positivity)) (expW_nonneg _ _ _ _ _)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left (expW_mul_le (k := 10) (by norm_num) hr)
        (show 0 ≤ 4 * (g₁.bound₁ * g₂.bound₁ / L ^ 2) by positivity)).trans_eq (by dsimp [Blin]))
  have hl_eq : (detG : ℂ) * ∑' a, ∑' c, ∑' b, P4_ker P j0 a c b j0 * (W_det a c b : ℂ) =
      ∑' a, ∑' c, ∑' b, P4_ker P j0 a c b j0 * (W_lin a c b : ℂ) := by
    simp only [← tsum_mul_left]; exact tsum_congr fun a ↦ tsum_congr fun c ↦ tsum_congr fun b ↦
      by dsimp only [W_lin]; push_cast; ring
  rw [inner_comm_P_diagMul_term_eq P g₁.bdd g₂.bdd j0 j0, hl_eq]
  refine (P4_tsum_sub_bound P j0 j0 W_ex W_lin (Blin + Bsub) Blin Bsub (by positivity)
    (by positivity) (by positivity) (fun a c b ↦ by
      have htri := abs_add_le (W_lin a c b) (W_ex a c b - W_lin a c b); rw [add_sub_cancel] at htri
      linarith [mul_le_mul_of_nonneg_right htri (expW_nonneg (10 * r) j0.1 a.1 c.1 b.1),
        hW_lin_bd a c b, hW_sub a c b]) hW_lin_bd hW_sub).trans_eq (by dsimp [Bsub, r]; ring)

private lemma dist_to_box_le_of_not_mem {v₀ Δ j q : ℝ} (hq : ¬(v₀ ≤ q ∧ q ≤ v₀ + Δ)) :
    min (j - v₀) (v₀ + Δ - j) ≤ |j - q| := by
  rw [not_and_or, not_le, not_le] at hq
  rcases hq with hlt | hgt
  · exact (min_le_left _ _).trans (le_trans (by linarith) (le_abs_self _))
  · exact (min_le_right _ _).trans (le_trans (by linarith) (neg_le_abs _))

private lemma patch_ramp_site_bound {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {k j : ℤ × ℤ} (_hj : j ∈ patchFinset Δ k) (s₀ : σ) :
    let r : ℝ := 1 / (12 * P.corrLength)
    let Z : ℝ := ∑' l : LatticeSite σ, Real.exp (-r * latNorm l.1)
    let dBx : ℝ := min ((j.1 : ℝ) - (k.1 * Δ : ℤ)) (((k.1 * Δ : ℤ) : ℝ) + Δ - j.1)
    let dBy : ℝ := min ((j.2 : ℝ) - (k.2 * Δ : ℤ)) (((k.2 * Δ : ℤ) : ℝ) + Δ - j.2)
    ‖(∑' a, ∑' c, ∑' b, P4_ker P (j, s₀) a c b (j, s₀) *
        ((((c.1.1 : ℝ) - a.1.1) * ((b.1.2 : ℝ) - c.1.2) -
          ((c.1.2 : ℝ) - a.1.2) * ((b.1.1 : ℝ) - c.1.1) : ℝ) : ℂ)) -
      (Δ : ℝ) ^ 2 * ⟪siteBasis (j, s₀), patchRampComm P Δ k (siteBasis (j, s₀))⟫_ℂ‖ ≤
      8 * P.decayConst ^ 4 * Z ^ 3 * (1 / r) ^ 2 *
        (Real.exp (-r * dBx) + Real.exp (-r * dBy)) := by
  dsimp only; set r : ℝ := 1 / (12 * P.corrLength)
  have hr : 0 < r := by positivity [P.corrLength_pos]
  have hΔp : (0 : ℝ) < Δ := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hΔ)
  let j0 : LatticeSite σ := (j, s₀)
  let dBx := min ((j.1 : ℝ) - (k.1 * Δ : ℤ)) (((k.1 * Δ : ℤ) : ℝ) + Δ - j.1)
  let dBy := min ((j.2 : ℝ) - (k.2 * Δ : ℤ)) (((k.2 * Δ : ℤ) : ℝ) + Δ - j.2)
  let rx : ℝ × ℝ → ℝ := fun p ↦ smoothRampX Δ (p.1 - (k.1 * Δ : ℤ))
  let ry : ℝ × ℝ → ℝ := fun p ↦ smoothRampY Δ (p.2 - (k.2 * Δ : ℤ))
  have hrx_b : ∃ M : ℝ, ∀ p, |rx p| ≤ M := ⟨1, fun p ↦
    abs_le.mpr ⟨by linarith [smoothRampX_nonneg (x := p.1 - (k.1 * Δ : ℤ)) hΔp],
      smoothRampX_le_one hΔp⟩⟩
  have hry_b : ∃ M : ℝ, ∀ p, |ry p| ≤ M := ⟨1, fun p ↦ by
    dsimp [ry]; rw [smoothRampY_def]
    exact abs_le.mpr ⟨by linarith [smoothRampX_nonneg (x := p.2 - (k.2 * Δ : ℤ)) hΔp],
      smoothRampX_le_one hΔp⟩⟩
  have hrl : ∀ a b : LatticeSite σ, |rx (a.1.1, a.1.2) - rx (b.1.1, b.1.2)| ≤ latDist a.1 b.1 / Δ ∧
      |ry (a.1.1, a.1.2) - ry (b.1.1, b.1.2)| ≤ latDist a.1 b.1 / Δ := fun a b ↦ by
    dsimp [rx, ry]; rw [smoothRampY_def, smoothRampY_def]
    refine ⟨(smoothRampX_sub_le_div' hΔp).trans (div_le_div_of_nonneg_right ?_ hΔp.le),
      (smoothRampX_sub_le_div' hΔp).trans (div_le_div_of_nonneg_right ?_ hΔp.le)⟩
    · rw [show (a.1.1 : ℝ) - (k.1 * Δ : ℤ) - ((b.1.1 : ℝ) - (k.1 * Δ : ℤ)) = a.1.1 - b.1.1 by
        ring, latDist_def]; linarith [abs_nonneg ((a.1.2 : ℝ) - b.1.2)]
    · rw [show (a.1.2 : ℝ) - (k.2 * Δ : ℤ) - ((b.1.2 : ℝ) - (k.2 * Δ : ℤ)) = a.1.2 - b.1.2 by
        ring, latDist_def]; linarith [abs_nonneg ((a.1.1 : ℝ) - b.1.1)]
  let W₁ : LatticeSite σ → LatticeSite σ → LatticeSite σ → ℝ := fun a c b ↦
    ((c.1.1 : ℝ) - a.1.1) * ((b.1.2 : ℝ) - c.1.2) - ((c.1.2 : ℝ) - a.1.2) * ((b.1.1 : ℝ) - c.1.1)
  let W₂ : LatticeSite σ → LatticeSite σ → LatticeSite σ → ℝ := fun a c b ↦ (Δ : ℝ) ^ 2 *
    ((rx (c.1.1, c.1.2) - rx (a.1.1, a.1.2)) * (ry (b.1.1, b.1.2) - ry (c.1.1, c.1.2)) -
      (ry (c.1.1, c.1.2) - ry (a.1.1, a.1.2)) * (rx (b.1.1, b.1.2) - rx (c.1.1, c.1.2)))
  have hW2 : ∀ a c b, |W₂ a c b| ≤ 2 * latDist a.1 c.1 * latDist c.1 b.1 := fun a c b ↦ by
    dsimp only [W₂]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 := (hrl c a).1; have h2 := (hrl b c).2; have h3 := (hrl c a).2; have h4 := (hrl b c).1
    rw [latDist_comm c.1 a.1] at h1 h3; rw [latDist_comm b.1 c.1] at h2 h4
    have hm : |(rx (c.1.1, c.1.2) - rx (a.1.1, a.1.2)) *
        (ry (b.1.1, b.1.2) - ry (c.1.1, c.1.2)) -
        (ry (c.1.1, c.1.2) - ry (a.1.1, a.1.2)) *
        (rx (b.1.1, b.1.2) - rx (c.1.1, c.1.2))| ≤
        2 * ((latDist a.1 c.1 / Δ) * (latDist c.1 b.1 / Δ)) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hd := div_nonneg (latDist_nonneg a.1 c.1) hΔp.le
      linarith [mul_le_mul h1 h2 (abs_nonneg _) hd, mul_le_mul h3 h4 (abs_nonneg _) hd]
    exact (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans_eq (by field_simp [hΔp.ne'])
  have hdiff : ∀ a c b, |W₁ a c b - W₂ a c b| * expW (10 * r) j0.1 a.1 c.1 b.1 ≤
      8 * (1 / r) ^ 2 * (Real.exp (-r * dBx) + Real.exp (-r * dBy)) := fun a c b ↦ by
    let inX : LatticeSite σ → Prop := fun q ↦
      ((k.1 * Δ : ℤ) : ℝ) ≤ q.1.1 ∧ (q.1.1 : ℝ) ≤ ((k.1 * Δ : ℤ) : ℝ) + Δ
    let inY : LatticeSite σ → Prop := fun q ↦
      ((k.2 * Δ : ℤ) : ℝ) ≤ q.1.2 ∧ (q.1.2 : ℝ) ≤ ((k.2 * Δ : ℤ) : ℝ) + Δ
    by_cases hall : inX a ∧ inX c ∧ inX b ∧ inY a ∧ inY c ∧ inY b
    · have hx : ∀ q, inX q → rx (q.1.1, q.1.2) = ((q.1.1 : ℝ) - (k.1 * Δ : ℤ)) / Δ := fun q h ↦
        smoothRampX_of_mem_Icc (by linarith [h.1]) (by linarith [h.2])
      have hy : ∀ q, inY q → ry (q.1.1, q.1.2) = ((q.1.2 : ℝ) - (k.2 * Δ : ℤ)) / Δ := fun q h ↦ by
        dsimp only [ry]; rw [smoothRampY_def]
        exact smoothRampX_of_mem_Icc (by linarith [h.1]) (by linarith [h.2])
      have hW12eq : W₁ a c b = W₂ a c b := by
        dsimp [W₁, W₂]
        rw [hx a hall.1, hx c hall.2.1, hx b hall.2.2.1,
          hy a hall.2.2.2.1, hy c hall.2.2.2.2.1, hy b hall.2.2.2.2.2]
        field_simp [hΔp.ne']; ring
      rw [hW12eq, sub_self, abs_zero, zero_mul]; positivity
    · have hq : ∀ q : LatticeSite σ,
          latDist j0.1 q.1 ≤ latDist j0.1 a.1 + latDist a.1 c.1 + latDist c.1 b.1 →
          ¬ inX q ∨ ¬ inY q → min dBx dBy ≤ latDist j0.1 a.1 + latDist a.1 c.1 + latDist c.1 b.1 :=
        fun q hd hn ↦ hn.elim
          (fun hx ↦ (min_le_left _ _).trans ((dist_to_box_le_of_not_mem hx).trans
            ((by rw [latDist_def]; linarith [abs_nonneg ((j0.1.2 : ℝ) - q.1.2)] :
              |(j0.1.1 : ℝ) - q.1.1| ≤ latDist j0.1 q.1).trans hd)))
          (fun hy ↦ (min_le_right _ _).trans ((dist_to_box_le_of_not_mem hy).trans
            ((by rw [latDist_def]; linarith [abs_nonneg ((j0.1.1 : ℝ) - q.1.1)] :
              |(j0.1.2 : ℝ) - q.1.2| ≤ latDist j0.1 q.1).trans hd)))
      have hmin : min dBx dBy ≤ latDist j0.1 a.1 + latDist a.1 c.1 + latDist c.1 b.1 := by
        by_cases ha : ¬ inX a ∨ ¬ inY a
        · exact hq a (by linarith [latDist_nonneg a.1 c.1, latDist_nonneg c.1 b.1]) ha
        · by_cases hc : ¬ inX c ∨ ¬ inY c
          · exact hq c (by linarith [latDist_triangle j0.1 a.1 c.1, latDist_nonneg c.1 b.1]) hc
          · exact hq b (by linarith [latDist_triangle j0.1 a.1 c.1,
              latDist_triangle j0.1 c.1 b.1]) (by tauto)
      have hexp : Real.exp (-r * (latDist j0.1 a.1 + latDist a.1 c.1 + latDist c.1 b.1)) ≤
          Real.exp (-r * dBx) + Real.exp (-r * dBy) := by
        have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hmin (neg_nonpos.mpr hr.le))
        rcases le_total dBx dBy with hxy | hxy
        · rw [min_eq_left hxy] at hle; linarith [Real.exp_pos (-r * dBy)]
        · rw [min_eq_right hxy] at hle; linarith [Real.exp_pos (-r * dBx)]
      rw [show expW (10 * r) j0.1 a.1 c.1 b.1 =
          Real.exp (-r * (latDist j0.1 a.1 + latDist a.1 c.1 + latDist c.1 b.1)) *
            expW (9 * r) j0.1 a.1 c.1 b.1 from by
        dsimp [expW]; simp only [← Real.exp_add]; congr 1; ring]
      have hW12 : |W₁ a c b - W₂ a c b| ≤ 4 * latDist a.1 c.1 * latDist c.1 b.1 :=
        (abs_sub _ _).trans (by linarith [det_coord_le a c b, hW2 a c b])
      have h1 : |W₁ a c b - W₂ a c b| *
          (Real.exp (-r * (latDist j0.1 a.1 + latDist a.1 c.1 + latDist c.1 b.1)) *
            expW (9 * r) j0.1 a.1 c.1 b.1) ≤
          4 * (Real.exp (-r * dBx) + Real.exp (-r * dBy)) * (1 / r) ^ 2 := by
        refine (mul_le_mul hW12 (mul_le_mul_of_nonneg_right hexp (expW_nonneg _ _ _ _ _))
          (by positivity) (by positivity [latDist_nonneg a.1 c.1, latDist_nonneg c.1 b.1])).trans ?_
        rw [show 4 * latDist a.1 c.1 * latDist c.1 b.1 *
            ((Real.exp (-r * dBx) + Real.exp (-r * dBy)) * expW (9 * r) j0.1 a.1 c.1 b.1) =
            4 * (Real.exp (-r * dBx) + Real.exp (-r * dBy)) *
              (latDist a.1 c.1 * latDist c.1 b.1 * expW (9 * r) j0.1 a.1 c.1 b.1) by ring]
        exact mul_le_mul_of_nonneg_left
          (expW_mul_le (k := 9) (j := j0.1) (a := a.1) (c := c.1) (b := b.1) (by norm_num) hr)
          (by positivity)
      have hpos : 0 ≤ (1 / r) ^ 2 * (Real.exp (-r * dBx) + Real.exp (-r * dBy)) := by positivity
      linarith
  have hramp_eq : (Δ : ℝ) ^ 2 * ⟪siteBasis j0, patchRampComm P Δ k (siteBasis j0)⟫_ℂ =
      ∑' a, ∑' c, ∑' b, P4_ker P j0 a c b j0 * (W₂ a c b : ℂ) := by
    have h1 := inner_comm_P_diagMul_term_eq P hrx_b hry_b j0 j0
    rw [← patchRampComm_def P Δ k] at h1; simp only [h1, ← tsum_mul_left]
    exact tsum_congr fun a ↦ tsum_congr fun c ↦ tsum_congr fun b ↦ by dsimp [W₂]; push_cast; ring
  have h10 : ∀ a c b : LatticeSite σ,
      2 * latDist a.1 c.1 * latDist c.1 b.1 * expW (10 * r) j0.1 a.1 c.1 b.1 ≤ 2 * (1 / r) ^ 2 :=
    fun a c b ↦ (mul_le_mul_of_nonneg_left (expW_mul_le (k := 10) (j := j0.1) (a := a.1)
      (c := c.1) (b := b.1) (by norm_num) hr) zero_le_two).trans_eq' (by ring)
  rw [hramp_eq]
  refine (P4_tsum_sub_bound P j0 j0 W₁ W₂ (2 * (1 / r) ^ 2) (2 * (1 / r) ^ 2)
    (8 * (1 / r) ^ 2 * (Real.exp (-r * dBx) + Real.exp (-r * dBy))) (by positivity) (by positivity)
    (by positivity) (fun a c b ↦ (mul_le_mul_of_nonneg_right (det_coord_le a c b)
      (expW_nonneg _ _ _ _ _)).trans (h10 a c b)) (fun a c b ↦ (mul_le_mul_of_nonneg_right
      (hW2 a c b) (expW_nonneg _ _ _ _ _)).trans (h10 a c b)) hdiff).trans_eq
    (by dsimp [r, dBx, dBy]; ring)

private lemma patch_sum_dBx_dBy (σ : Type*) [Fintype σ] {r : ℝ} (hr : 0 < r) (Δ : ℕ)
    (k : ℤ × ℤ) :
    (∑ j ∈ patchFinset Δ k, ∑ _ : σ,
      (Real.exp (-r * min ((j.1 : ℝ) - (k.1 * Δ : ℤ)) (((k.1 * Δ : ℤ) : ℝ) + Δ - j.1)) +
        Real.exp (-r * min ((j.2 : ℝ) - (k.2 * Δ : ℤ)) (((k.2 * Δ : ℤ) : ℝ) + Δ - j.2)))) ≤
      4 * (Fintype.card σ : ℝ) * (∑' n : ℤ, Real.exp (-r * |(n : ℝ)|)) * (Δ : ℝ) := by
  set SZ : ℝ := ∑' n : ℤ, Real.exp (-r * |(n : ℝ)|)
  have hsh : ∀ (a : ℤ) (s : Finset ℤ), (∑ x ∈ s, Real.exp (-r * |(x : ℝ) - a|)) ≤ SZ := fun a s ↦
    let e : ℤ ≃ ℤ := Equiv.addRight a
    ((e.summable_iff.mp ((summable_exp_neg_abs_int hr).congr fun x ↦ by
      simp [e])).sum_le_tsum s fun _ _ ↦ Real.exp_nonneg _).trans_eq
      (by rw [← e.tsum_eq]; exact tsum_congr fun x ↦ by simp [e])
  have h1d : ∀ v0 : ℤ, (∑ x ∈ Finset.Ico v0 (v0 + Δ),
      Real.exp (-r * min ((x : ℝ) - v0) ((v0 : ℝ) + Δ - x))) ≤ 2 * SZ := fun v0 ↦ by
    have hpt : ∀ x ∈ Finset.Ico v0 (v0 + Δ), Real.exp (-r * min ((x : ℝ) - v0)
        ((v0 : ℝ) + Δ - x)) ≤ Real.exp (-r * |(x : ℝ) - v0|) +
        Real.exp (-r * |(x : ℝ) - (v0 + Δ : ℤ)|) := fun x hx ↦ by
      rw [Finset.mem_Ico] at hx
      have hx0 : (v0 : ℝ) ≤ x := by exact_mod_cast hx.1
      have hx1 : (x : ℝ) < ((v0 + Δ : ℤ) : ℝ) := by exact_mod_cast hx.2
      push_cast at hx1
      rcases le_total ((x : ℝ) - v0) ((v0 : ℝ) + Δ - x) with h | h
      · rw [min_eq_left h, abs_of_nonneg (by linarith)]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · have hnp : (x : ℝ) - ((v0 + Δ : ℤ) : ℝ) ≤ 0 := by push_cast; linarith
        rw [min_eq_right h, abs_of_nonpos hnp,
          show (v0 : ℝ) + Δ - x = -((x : ℝ) - ((v0 + Δ : ℤ) : ℝ)) by push_cast; ring]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    exact ((Finset.sum_le_sum hpt).trans_eq Finset.sum_add_distrib).trans
      (by linarith [hsh v0 (Finset.Ico v0 (v0 + Δ)), hsh (v0 + Δ) (Finset.Ico v0 (v0 + Δ))])
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show patchFinset Δ k = Finset.Ico (k.1 * Δ) (k.1 * Δ + Δ) ×ˢ
      Finset.Ico (k.2 * Δ) (k.2 * Δ + Δ) by
    rw [patchFinset_def, add_mul k.1 1 Δ, one_mul, add_mul k.2 1 Δ, one_mul],
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product_right]
  have hdir : ∀ a b : ℤ, (∑ x ∈ Finset.Ico (a * Δ) (a * Δ + Δ),
      ∑ _ ∈ Finset.Ico (b * Δ) (b * Δ + Δ),
        Real.exp (-r * min ((x : ℝ) - (a * Δ : ℤ)) (((a * Δ : ℤ) : ℝ) + Δ - x))) ≤
      (Δ : ℝ) * (2 * SZ) := fun a b ↦ by
    simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul,
      show b * (Δ : ℤ) + Δ - b * Δ = Δ by ring, Int.toNat_natCast, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h1d (a * Δ)) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left (add_le_add (hdir k.1 k.2) (hdir k.2 k.1))
    (Nat.cast_nonneg _)).trans_eq (by ring)

/-- **Patch-wise Taylor linearization (Appendix B, Eq. B.6)**:
On each lattice patch `patchFinset Δ k` of side length `Δ ≥ 1`, the restricted commutator trace
$2\pi i \, \mathrm{Tr}_{\mathrm{patch}}(P g_0 P [P g_1 P, P g_2 P])$ agrees with
$\nu(P) \, \Delta^2 \, \mathrm{jacobianForm}(g_0, g_1, g_2, 1, 1)(\mathrm{corner}_k)$
up to explicit $O(\Delta^3 / L^3 + \Delta / L^2)$ error. -/
theorem patch_linearization_approx {σ : Type*} [Fintype σ] (P : GappedProjector σ) :
    ∃ C ≥ 0, ∀ {L : ℝ} (g₀ g₁ g₂ : SlowVaryingFn L) (Δ : ℕ), 1 ≤ Δ → ∀ k : ℤ × ℤ,
      ‖(2 * Real.pi * Complex.I) * (∑ j ∈ patchFinset Δ k, ∑ a : σ, ⟪siteBasis (j, a),
          ((P.op * diagMulOp (σ := σ) g₀.toFun * P.op *
            ((P.op * diagMulOp g₁.toFun * P.op) * (P.op * diagMulOp g₂.toFun * P.op) -
              (P.op * diagMulOp g₂.toFun * P.op) * (P.op * diagMulOp g₁.toFun * P.op)) :
            SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis (j, a)))⟫_ℂ) -
        realSpaceChern P standardKitaevPartition * (((Δ : ℝ) ^ 2 *
          jacobianForm g₀.toFun g₁.toFun g₂.toFun 1 1 (patchCorner Δ k) : ℝ) : ℂ)‖ ≤
        C * ((g₀.bound₁ * g₁.bound₁ * g₂.bound₁ +
            g₀.bound₀ * (g₁.bound₂ * g₂.bound₁ + g₁.bound₁ * g₂.bound₂)) * (Δ : ℝ) ^ 3 / L ^ 3 +
          g₀.bound₀ * g₁.bound₁ * g₂.bound₁ * (Δ : ℝ) / L ^ 2) := by
  obtain ⟨C_ramp, hCramp, hramp⟩ := patchSmoothRamp_trace_approx P
  set r : ℝ := 1 / (12 * P.corrLength); have hr : 0 < r := by positivity [P.corrLength_pos]
  set Z := ∑' l : LatticeSite σ, Real.exp (-r * latNorm l.1)
  set Z1 := ∑' l : LatticeSite σ, Real.exp (-(1 / P.corrLength) * latNorm l.1)
  set Z2 := ∑' l : LatticeSite σ, Real.exp (-(1 / (2 * P.corrLength)) * latNorm l.1)
  set SZ := ∑' n : ℤ, Real.exp (-r * |(n : ℝ)|)
  have hZ_nn : 0 ≤ Z := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  have hZ1_nn : 0 ≤ Z1 := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  have hZ2_nn : 0 ≤ Z2 := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  have hSZ_nn : 0 ≤ SZ := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  set cardσ : ℝ := (Fintype.card σ : ℝ)
  set K_P := P.decayConst * Z1; set K_C := P.decayConst * (2 * P.corrLength) * Z2
  set K_err1 := 2 * cardσ * K_P ^ 2 * K_C ^ 3; set K_err2 := 4 * cardσ * K_P ^ 2 * K_C ^ 2
  set K_tay0 := P.decayConst ^ 4 * Z ^ 3 * (2 + 1 / r) * (1 / r + (1 / r) ^ 2) ^ 2
  set K_tay := cardσ * K_tay0; set K_lin := 64 * cardσ * SZ * P.decayConst ^ 4 * Z ^ 3 * (1 / r) ^ 2
  have hCP := P.decayConst_pos.le; have hξP := P.corrLength_pos.le
  set C := 2 * Real.pi * (K_err1 + K_err2 + 2 * K_tay + K_lin) + 2 * C_ramp
  refine ⟨C, by positivity [Real.pi_pos], fun {L} g₀ g₁ g₂ Δ hΔ k ↦ ?_⟩
  have hL := g₀.scale_pos; have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hΔp : (0 : ℝ) < Δ := by linarith
  let v := patchCorner Δ k; let D₀ := diagMulOp (σ := σ) g₀.toFun
  let M₁₂ := P.op * diagMulOp (σ := σ) g₁.toFun * P.op * diagMulOp g₂.toFun * P.op -
    P.op * diagMulOp g₂.toFun * P.op * diagMulOp g₁.toFun * P.op
  have hPM : P.op * M₁₂ = M₁₂ := by dsimp [M₁₂]; simp only [mul_sub, ← mul_assoc, P.isIdempotent]
  have hsplit : P.op * D₀ * P.op * ((P.op * diagMulOp g₁.toFun * P.op) *
      (P.op * diagMulOp g₂.toFun * P.op) - (P.op * diagMulOp g₂.toFun * P.op) *
      (P.op * diagMulOp g₁.toFun * P.op)) = D₀ * M₁₂ + (P.op * D₀ - D₀ * P.op) * M₁₂ := by
    rw [P_sand_mul P _ _, P_sand_mul P _ _]
    calc P.op * D₀ * P.op * M₁₂ = P.op * D₀ * (P.op * M₁₂) := by simp only [mul_assoc]
      _ = (D₀ * P.op + (P.op * D₀ - D₀ * P.op)) * M₁₂ := by rw [hPM, add_sub_cancel]
      _ = D₀ * M₁₂ + (P.op * D₀ - D₀ * P.op) * M₁₂ := by simp only [add_mul, mul_assoc, hPM]
  have hM₁₂ : ‖M₁₂‖ ≤ 2 * K_P ^ 2 * K_C ^ 2 * (g₁.bound₁ * g₂.bound₁ / L ^ 2) :=
    comm_P_sv_opNorm_le P g₁ g₂
  have hD0 : ∀ s : LatticeSite σ, ⟪siteBasis s, (D₀ * M₁₂) (siteBasis s)⟫_ℂ =
      (g₀.toFun (s.1.1, s.1.2) : ℂ) * ⟪siteBasis s, M₁₂ (siteBasis s)⟫_ℂ := fun s ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left D₀, (diagMulOp_isSelfAdjoint g₀.toFun).adjoint_eq,
      diagMulOp_siteBasis g₀.bdd s, inner_smul_left, Complex.conj_ofReal]
  have hmat : ∀ (T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (s : LatticeSite σ),
      ‖⟪siteBasis s, T (siteBasis s)⟫_ℂ‖ ≤ ‖T‖ := fun T s ↦ (norm_inner_le_norm _ _).trans
    (by rw [siteBasis_norm, one_mul]
        exact (T.le_opNorm _).trans_eq (by rw [siteBasis_norm, mul_one]))
  have hc := patchFinset_card Δ k; have hb0 := g₀.bound₀_nonneg; have hb01 := g₀.bound₁_nonneg
  have hb1 := g₁.bound₁_nonneg; have hb2 := g₂.bound₁_nonneg; have hb12 := g₁.bound₂_nonneg
  have hb22 := g₂.bound₂_nonneg
  let detG := partialX g₁.toFun v * partialY g₂.toFun v - partialY g₁.toFun v * partialX g₂.toFun v
  let wDet : LatticeSite σ → LatticeSite σ → LatticeSite σ → ℝ := fun a c b ↦
    ((c.1.1 : ℝ) - a.1.1) * ((b.1.2 : ℝ) - c.1.2) - ((c.1.2 : ℝ) - a.1.2) * ((b.1.1 : ℝ) - c.1.1)
  let tLin : ℤ × ℤ → σ → ℂ := fun j s₀ ↦
    ∑' a, ∑' c, ∑' b, P4_ker P (j, s₀) a c b (j, s₀) * (wDet a c b : ℂ)
  let tRamp : ℤ × ℤ → σ → ℂ := fun j s₀ ↦
    ⟪siteBasis (j, s₀), patchRampComm P Δ k (siteBasis (j, s₀))⟫_ℂ
  let tM₁₂ : ℤ × ℤ → σ → ℂ := fun j s₀ ↦ ⟪siteBasis (j, s₀), M₁₂ (siteBasis (j, s₀))⟫_ℂ
  let S_lin := ∑ j ∈ patchFinset Δ k, ∑ s₀ : σ, tLin j s₀
  let S_ramp := ∑ j ∈ patchFinset Δ k, ∑ s₀ : σ, tRamp j s₀
  let S_M₁₂ := ∑ j ∈ patchFinset Δ k, ∑ s₀ : σ, tM₁₂ j s₀
  let S_err1 := ∑ j ∈ patchFinset Δ k, ∑ s₀ : σ,
    ⟪siteBasis (j, s₀), ((P.op * D₀ - D₀ * P.op) * M₁₂) (siteBasis (j, s₀))⟫_ℂ
  let S_err2 := ∑ j ∈ patchFinset Δ k, ∑ s₀ : σ,
    ((g₀.toFun (j.1, j.2) - g₀.toFun v : ℝ) : ℂ) * tM₁₂ j s₀
  have hbox : ∀ (f : ℤ × ℤ → σ → ℂ) (B : ℝ), (∀ j ∈ patchFinset Δ k, ∀ s₀ : σ, ‖f j s₀‖ ≤ B) →
      ‖∑ j ∈ patchFinset Δ k, ∑ s₀ : σ, f j s₀‖ ≤ (Δ : ℝ) ^ 2 * cardσ * B := fun f B hf ↦
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun s₀ _ ↦ hf j hj s₀))).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, Nat.cast_pow]; ring)
  have herr1 : ‖S_err1‖ ≤ K_err1 * (g₀.bound₁ * g₁.bound₁ * g₂.bound₁) * (Δ : ℝ) ^ 3 / L ^ 3 := by
    have h23 : (Δ : ℝ) ^ 2 ≤ (Δ : ℝ) ^ 3 := by nlinarith [sq_nonneg (Δ : ℝ)]
    have hC0 := comm_sv_opNorm_le P g₀
    calc ‖S_err1‖ ≤ (Δ : ℝ) ^ 2 * cardσ * (‖P.op * D₀ - D₀ * P.op‖ * ‖M₁₂‖) :=
          hbox _ _ fun _ _ _ ↦ (hmat _ _).trans (norm_mul_le _ _)
      _ ≤ (Δ : ℝ) ^ 2 * cardσ * ((K_C * (g₀.bound₁ / L)) *
            (2 * K_P ^ 2 * K_C ^ 2 * (g₁.bound₁ * g₂.bound₁ / L ^ 2))) := by gcongr
      _ ≤ K_err1 * (g₀.bound₁ * g₁.bound₁ * g₂.bound₁) * (Δ : ℝ) ^ 3 / L ^ 3 := by
          rw [show (Δ : ℝ) ^ 2 * cardσ * ((K_C * (g₀.bound₁ / L)) *
              (2 * K_P ^ 2 * K_C ^ 2 * (g₁.bound₁ * g₂.bound₁ / L ^ 2))) =
              K_err1 * (g₀.bound₁ * g₁.bound₁ * g₂.bound₁) * (Δ : ℝ) ^ 2 / L ^ 3 by
            dsimp [K_err1]; ring]; gcongr
  have herr2 : ‖S_err2‖ ≤ K_err2 * (g₀.bound₁ * g₁.bound₁ * g₂.bound₁) * (Δ : ℝ) ^ 3 / L ^ 3 := by
    refine (hbox _ (g₀.bound₁ / L * (2 * Δ) * ‖M₁₂‖) fun j hj s₀ ↦ ?_).trans ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; have hpb := patch_box_corner_dist hj
      exact mul_le_mul ((g₀.abs_sub_le (j.1, j.2) v).trans (mul_le_mul_of_nonneg_left
        (by linarith [hpb.1, hpb.2]) (by positivity))) (hmat M₁₂ _) (norm_nonneg _) (by positivity)
    · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM₁₂ (by positivity))
        (by positivity)).trans_eq (by dsimp [K_err2]; ring)
  have herr3 : ‖S_M₁₂ - (detG : ℂ) * S_lin‖ ≤
      2 * K_tay * (g₁.bound₂ * g₂.bound₁ + g₁.bound₁ * g₂.bound₂) * (Δ : ℝ) ^ 3 / L ^ 3 := by
    simp only [S_M₁₂, S_lin, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (hbox _ (2 * K_tay0 * (g₁.bound₂ * g₂.bound₁ + g₁.bound₁ * g₂.bound₂) * (Δ : ℝ) / L ^ 3)
      fun j hj s₀ ↦ (patch_taylor_site_bound P g₁ g₂ hΔ hj s₀).trans_eq
        (by dsimp [K_tay0, Z, r])).trans_eq (by dsimp [K_tay]; ring)
  have herr4 : ‖S_lin - (Δ : ℝ) ^ 2 * S_ramp‖ ≤
      32 * cardσ * SZ * P.decayConst ^ 4 * Z ^ 3 * (1 / r) ^ 2 * (Δ : ℝ) := by
    simp only [S_lin, S_ramp, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun s₀ _ ↦ patch_ramp_site_bound P hΔ hj s₀))).trans ?_
    simp_rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (patch_sum_dBx_dBy σ hr Δ k) (by positivity)).trans_eq
      (by dsimp [cardσ]; ring)
  have hsum_split : (∑ j ∈ patchFinset Δ k, ∑ a : σ, ⟪siteBasis (j, a), ((P.op * D₀ * P.op *
      ((P.op * diagMulOp g₁.toFun * P.op) * (P.op * diagMulOp g₂.toFun * P.op) -
        (P.op * diagMulOp g₂.toFun * P.op) * (P.op * diagMulOp g₁.toFun * P.op)) :
      SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis (j, a)))⟫_ℂ) =
      (g₀.toFun v : ℂ) * S_M₁₂ + S_err2 + S_err1 := by
    simp only [hsplit, add_apply, inner_add_right, hD0, Finset.sum_add_distrib]
    congr 1; simp only [S_M₁₂, S_err2, tM₁₂, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by push_cast; ring
  rw [hsum_split, show (2 * Real.pi * Complex.I) * ((g₀.toFun v : ℂ) * S_M₁₂ + S_err2 + S_err1) -
      realSpaceChern P standardKitaevPartition *
        (((Δ : ℝ) ^ 2 * jacobianForm g₀.toFun g₁.toFun g₂.toFun 1 1 v : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I) * S_err1 + (2 * Real.pi * Complex.I) * S_err2 +
        (2 * Real.pi * Complex.I) * (g₀.toFun v : ℂ) * (S_M₁₂ - (detG : ℂ) * S_lin) +
        (2 * Real.pi * Complex.I) * (g₀.toFun v : ℂ) * (detG : ℂ) * (S_lin - (Δ : ℝ) ^ 2 * S_ramp) +
        ((g₀.toFun v : ℂ) * (detG : ℂ) * ((Δ : ℝ) ^ 2 : ℂ)) *
          ((2 * Real.pi * Complex.I) * S_ramp - realSpaceChern P standardKitaevPartition) by
    rw [show jacobianForm g₀.toFun g₁.toFun g₂.toFun 1 1 v = g₀.toFun v * detG by
      simp [jacobianForm_def, detG]]; push_cast; ring]
  have hpi2 : ‖2 * Real.pi * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hg₀ : ‖(g₀.toFun v : ℂ)‖ ≤ g₀.bound₀ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact g₀.norm_le v
  have hdet : ‖(detG : ℂ)‖ ≤ 2 * g₁.bound₁ * g₂.bound₁ / L ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact det_grad_le g₁ g₂ v
  have hpi_nn : 0 ≤ 2 * Real.pi := by positivity [Real.pi_pos]
  let a₁ := g₀.bound₁ * g₁.bound₁ * g₂.bound₁ * (Δ : ℝ) ^ 3 / L ^ 3
  let a₂ := g₀.bound₀ * (g₁.bound₂ * g₂.bound₁ + g₁.bound₁ * g₂.bound₂) * (Δ : ℝ) ^ 3 / L ^ 3
  let a₃ := g₀.bound₀ * g₁.bound₁ * g₂.bound₁ * (Δ : ℝ) / L ^ 2
  let Et := a₁ + a₂ + a₃
  have hE1 : a₁ ≤ Et := by dsimp [Et]; linarith [show 0 ≤ a₂ + a₃ by positivity]
  have hE2 : a₂ ≤ Et := by dsimp [Et]; linarith [show 0 ≤ a₁ + a₃ by positivity]
  have hE3 : a₃ ≤ Et := by dsimp [Et]; linarith [show 0 ≤ a₁ + a₂ by positivity]
  have hb1' : ‖(2 * Real.pi * Complex.I) * S_err1‖ ≤ 2 * Real.pi * K_err1 * Et := by
    rw [norm_mul, hpi2]; exact (mul_le_mul_of_nonneg_left herr1 hpi_nn).trans
      ((mul_le_mul_of_nonneg_left hE1 (by positivity)).trans_eq' (by dsimp [a₁]; ring))
  have hb2' : ‖(2 * Real.pi * Complex.I) * S_err2‖ ≤ 2 * Real.pi * K_err2 * Et := by
    rw [norm_mul, hpi2]; exact (mul_le_mul_of_nonneg_left herr2 hpi_nn).trans
      ((mul_le_mul_of_nonneg_left hE1 (by positivity)).trans_eq' (by dsimp [a₁]; ring))
  have hb3' : ‖(2 * Real.pi * Complex.I) * (g₀.toFun v : ℂ) * (S_M₁₂ - (detG : ℂ) * S_lin)‖ ≤
      2 * Real.pi * (2 * K_tay) * Et := by
    rw [norm_mul, norm_mul, hpi2]; exact (mul_le_mul (mul_le_mul_of_nonneg_left hg₀ hpi_nn) herr3
      (norm_nonneg _) (by positivity)).trans ((mul_le_mul_of_nonneg_left hE2
        (by positivity)).trans_eq' (by dsimp [a₂]; ring))
  have hb4' : ‖(2 * Real.pi * Complex.I) * (g₀.toFun v : ℂ) * (detG : ℂ) *
      (S_lin - (Δ : ℝ) ^ 2 * S_ramp)‖ ≤ 2 * Real.pi * K_lin * Et := by
    rw [norm_mul, norm_mul, norm_mul, hpi2]; exact (mul_le_mul (mul_le_mul
      (mul_le_mul_of_nonneg_left hg₀ hpi_nn) hdet (norm_nonneg _) (by positivity)) herr4
        (norm_nonneg _) (by positivity)).trans ((mul_le_mul_of_nonneg_left hE3
          (by positivity)).trans_eq' (by dsimp [K_lin, a₃]; ring))
  have hb5' : ‖((g₀.toFun v : ℂ) * (detG : ℂ) * ((Δ : ℝ) ^ 2 : ℂ)) *
      ((2 * Real.pi * Complex.I) * S_ramp - realSpaceChern P standardKitaevPartition)‖ ≤
      2 * C_ramp * Et := by
    rw [norm_mul, norm_mul, norm_mul, show ‖((Δ : ℝ) ^ 2 : ℂ)‖ = (Δ : ℝ) ^ 2 by simp]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hg₀ hdet (norm_nonneg _) hb0)
      (sq_nonneg _)) (hramp Δ hΔ k) (norm_nonneg _) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left hE3 (by positivity)).trans_eq'
        (by dsimp [a₃]; field_simp [hΔp.ne']))
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hb1' hb2')) hb3'))
    hb4')) hb5')).trans_eq (by dsimp [C, Et, a₁, a₂, a₃]; ring)

end PatchLinearization

end Papers.arxiv_2211_04510
