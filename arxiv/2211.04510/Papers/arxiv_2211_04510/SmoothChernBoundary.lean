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

public import Papers.arxiv_2211_04510.SmoothChernBulk
public import Papers.arxiv_2211_04510.SmoothChernBlurred
public import Papers.arxiv_2211_04510.ChernInsulatorWitness
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Papers.arxiv_2211_04510.SmoothChernBoundaryAux
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Boundary Contour Limit, Blurred-Edge Beta Formula, and Modular Flow Generator

Completes the noncommutative Chern number generalization of Fan, Zhang, and Gu
(`arXiv:2211.04510v1`, Section 2.2 Eqs. 2.10–2.12 and Appendix B Eqs. B.1, B.7–B.10) together
with the infinitesimal generator identity for the Heisenberg modular flow (Section 4, Eq. 4.1).

## Main declarations

- `isTraceClassOp_comm_pow_of_stableAngularAsymptotics`: trace-class property of
  $[(P f^{(L)} P)^m, (P g^{(L)} P)^n]$ for $C^2$ slow-varying functions with stable angular
  asymptotics.
- `smooth_boundary_contour_limit`: boundary contour integral limit
  $\lim_{L \to \infty} 2\pi i \, \mathrm{Tr}[(P f^{(L)} P)^m, (P g^{(L)} P)^n] =
  \nu(P) \oint_\Sigma f_{\mathrm{ang}}^m \, dg_{\mathrm{ang}}^n$ (Section 2.2 Eq. 2.10,
  Appendix B Eqs. B.1, B.7–B.8).
- `blurred_edge_beta_integral`: exact evaluation
  $2\pi i \, \mathrm{Tr}[(P A P)^m, (P B P)^n] = \nu(P) \frac{m! \, n!}{(m + n)!}$ for the
  standard three-sector Kitaev partition (Section 2.2 Eqs. 2.11–2.12, Appendix B Eqs. B.9–B.10).
- `qwz_blurred_edge_beta_nonvacuity`: non-degenerate witness on the two-band QWZ Chern insulator.
- `modularFlow`, `hasDerivAt_modularFlow_zero`: Heisenberg modular flow
  $O(s) = e^{isK} O e^{-isK}$ and its generator derivative $O'(0) = i[K, O]$ (Section 4, Eq. 4.1).

## Source correspondence

`main.tex`, Section 2.2 (Eqs. 2.10–2.12), Section 4 (Eq. 4.1),
and Appendix B (Eqs. B.1, B.7–B.10).
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace MeasureTheory
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

/-! ### Section 1: Trace-class property and uniform exterior diagonal bound -/

section TraceClassAndExterior

private lemma summable_inv_one_add_abs_rpow :
    Summable fun x : ℤ ↦ (1 + |(x : ℝ)|) ^ (-(3 / 2 : ℝ)) := by
  have hp : Summable fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hshift : Summable fun n : ℕ ↦ (1 + (n : ℝ)) ^ (-(3 / 2 : ℝ)) := by
    have h1 : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) 1).mpr hp
    refine h1.congr fun n ↦ ?_
    rw [Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one, add_comm]
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · exact hshift.congr fun n ↦ by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · have h2 : Summable fun n : ℕ ↦ (1 + ((n + 1 : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ (1 + (n : ℝ)) ^ (-(3 / 2 : ℝ))) 1).mpr hshift
    refine h2.congr fun n ↦ ?_
    have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have habs : |((-(↑n + 1) : ℤ) : ℝ)| = (n : ℝ) + 1 := by
      push_cast; rw [abs_neg, abs_of_nonneg hnn]
    rw [habs, Nat.cast_add, Nat.cast_one]

private lemma summable_inv_one_add_latNorm_cube {σ : Type*} [Finite σ] :
    Summable fun u : LatticeSite σ ↦ (1 + latNorm u.1)⁻¹ ^ 3 := by
  have hprod : Summable fun p : ℤ × ℤ ↦ (1 + latNorm p)⁻¹ ^ 3 := by
    have h2 : Summable fun p : ℤ × ℤ ↦
        (1 + |(p.1 : ℝ)|) ^ (-(3 / 2 : ℝ)) * (1 + |(p.2 : ℝ)|) ^ (-(3 / 2 : ℝ)) :=
      summable_inv_one_add_abs_rpow.mul_of_nonneg summable_inv_one_add_abs_rpow
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine h2.of_nonneg_of_le (fun p ↦ by have := latNorm_nonneg p; positivity) fun p ↦ ?_
    have hx : 0 ≤ |(p.1 : ℝ)| := abs_nonneg _
    have hy : 0 ≤ |(p.2 : ℝ)| := abs_nonneg _
    have hsq : (1 + |(p.1 : ℝ)|) * (1 + |(p.2 : ℝ)|) ≤ (1 + latNorm p) ^ 2 := by
      rw [latNorm_def]; nlinarith
    have hpow := Real.rpow_le_rpow_of_nonpos
      (by positivity : 0 < (1 + |(p.1 : ℝ)|) * (1 + |(p.2 : ℝ)|))
      hsq (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
    have hpos1 : 0 ≤ 1 + latNorm p := by linarith [latNorm_nonneg p]
    have hlhs : ((1 + latNorm p) ^ 2) ^ (-(3 / 2 : ℝ)) = (1 + latNorm p)⁻¹ ^ 3 := by
      rw [← Real.rpow_natCast (1 + latNorm p) 2, ← Real.rpow_mul hpos1,
        show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos1,
        Real.rpow_natCast, inv_pow]
    rwa [hlhs] at hpow
  cases nonempty_fintype σ
  rw [summable_prod_of_nonneg (fun u ↦ by have := latNorm_nonneg u.1; positivity)]
  refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact hprod.mul_left _

private lemma norm_le_tsum_inner_siteBasis {σ : Type*} (φ : SingleParticleHilbert σ)
    (hsum : Summable fun j : LatticeSite σ ↦ ‖⟪siteBasis j, φ⟫_ℂ‖) :
    ‖φ‖ ≤ ∑' j : LatticeSite σ, ‖⟪siteBasis j, φ⟫_ℂ‖ := by
  have heq : (fun j : LatticeSite σ ↦
      ‖((siteHilbertBasis σ).repr φ) j • siteHilbertBasis σ j‖) =
      fun j ↦ ‖⟪siteBasis j, φ⟫_ℂ‖ := funext fun j ↦ by
    rw [(siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply, norm_smul, siteBasis_norm,
      mul_one]
  have h1 := norm_tsum_le_tsum_norm (heq ▸ hsum)
  rw [((siteHilbertBasis σ).hasSum_repr φ).tsum_eq, heq] at h1
  exact h1

private lemma norm_inner_comm_symm {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (f g : ℝ × ℝ → ℝ) (u v : LatticeSite σ) :
    let X := P.op * diagMulOp (σ := σ) f * P.op
    let Y := P.op * diagMulOp (σ := σ) g * P.op
    ‖⟪siteBasis v, (X * Y - Y * X) (siteBasis u)⟫_ℂ‖ =
      ‖⟪siteBasis u, (X * Y - Y * X) (siteBasis v)⟫_ℂ‖ := by
  intro X Y
  have hP : ∀ a b : SingleParticleHilbert σ, ⟪P.op a, b⟫_ℂ = ⟪a, P.op b⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp P.isSelfAdjoint
  have hf : ∀ a b : SingleParticleHilbert σ, ⟪diagMulOp f a, b⟫_ℂ = ⟪a, diagMulOp f b⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (diagMulOp_isSelfAdjoint f)
  have hg : ∀ a b : SingleParticleHilbert σ, ⟪diagMulOp g a, b⟫_ℂ = ⟪a, diagMulOp g b⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (diagMulOp_isSelfAdjoint g)
  have hX : ∀ a b : SingleParticleHilbert σ, ⟪X a, b⟫_ℂ = ⟪a, X b⟫_ℂ := fun a b ↦ by
    dsimp only [X]; simp only [mul_apply_eq_comp]; rw [hP, hf, hP]
  have hY : ∀ a b : SingleParticleHilbert σ, ⟪Y a, b⟫_ℂ = ⟪a, Y b⟫_ℂ := fun a b ↦ by
    dsimp only [Y]; simp only [mul_apply_eq_comp]; rw [hP, hg, hP]
  have heq : ⟪siteBasis v, (X * Y - Y * X) (siteBasis u)⟫_ℂ =
      -starRingEnd ℂ ⟪siteBasis u, (X * Y - Y * X) (siteBasis v)⟫_ℂ := by
    simp only [sub_apply, mul_apply_eq_comp, inner_sub_right]
    rw [← hX, ← hY, ← hY, ← hX, ← inner_sub_left, ← inner_conj_symm,
      ← neg_sub, inner_neg_right, inner_sub_right, map_neg]
  rw [heq, norm_neg, Complex.norm_conj]

/-- **Trace-class property of power commutators for functions with stable angular asymptotics**:
for any gapped projector $P$, unit-scale slow-varying functions $f, g$ with stable angular
asymptotics outside radius $R_0 > 0$, scale $L > 0$, and $m, n \in \mathbb{N}$, the commutator
$[(P f^{(L)} P)^m, (P g^{(L)} P)^n]$ is trace-class. -/
theorem isTraceClassOp_comm_pow_of_stableAngularAsymptotics {σ : Type*} [Fintype σ]
    (P : GappedProjector σ) (f g : SlowVaryingFn 1) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {f_ang g_ang : ℝ → ℝ}
    (hf_asymp : HasStableAngularAsymptotics f.toFun R₀ f_ang)
    (hg_asymp : HasStableAngularAsymptotics g.toFun R₀ g_ang)
    {L : ℝ} (hL : 0 < L) (m n : ℕ) :
    IsTraceClassOp
      ((P.op * diagMulOp (σ := σ) (f.rescale hL).toFun * P.op) ^ m *
        (P.op * diagMulOp (σ := σ) (g.rescale hL).toFun * P.op) ^ n -
       (P.op * diagMulOp (σ := σ) (g.rescale hL).toFun * P.op) ^ n *
        (P.op * diagMulOp (σ := σ) (f.rescale hL).toFun * P.op) ^ m) := by
  let X := P.op * diagMulOp (σ := σ) (f.rescale hL).toFun * P.op
  let Y := P.op * diagMulOp (σ := σ) (g.rescale hL).toFun * P.op
  suffices hC : IsTraceClassOp (X * Y - Y * X) from hC.comm_pow m n
  obtain ⟨C, hC_nn, r, hr, hdec⟩ := comm_exterior_decay_bound P f g hR₀ hf_asymp hg_asymp
  set Z : ℝ := ∑' l : LatticeSite σ, Real.exp (-r * latNorm l.1)
  have hZ_nn : 0 ≤ Z := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  set Rcut : ℝ := max ((3 / 2 : ℝ) * R₀ * L) 4
  let N : ℤ := Nat.ceil Rcut + 1
  let Fbox : Finset (LatticeSite σ) :=
    (Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N) ×ˢ (Finset.univ : Finset σ)
  have hfin_set : {u : LatticeSite σ | euclidRad ((u.1.1 : ℝ), (u.1.2 : ℝ)) < Rcut}.Finite := by
    refine (Finset.finite_toSet Fbox).subset fun u hu ↦ ?_
    simp only [Fbox, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
    have hNR : Rcut < (N : ℝ) := by dsimp only [N]; push_cast; linarith [Nat.le_ceil Rcut]
    have hx := abs_lt.mp ((abs_fst_le_euclidRad ((u.1.1 : ℝ), (u.1.2 : ℝ))).trans_lt (hu.trans hNR))
    have hy := abs_lt.mp ((abs_snd_le_euclidRad ((u.1.1 : ℝ), (u.1.2 : ℝ))).trans_lt (hu.trans hNR))
    dsimp only at hx hy
    exact ⟨⟨by exact_mod_cast hx.1.le, by exact_mod_cast hx.2.le⟩,
           ⟨by exact_mod_cast hy.1.le, by exact_mod_cast hy.2.le⟩⟩
  refine isTraceClassOp_of_summable_siteBasis ?_
  have hdom : Summable fun u : LatticeSite σ ↦
      (C * Z) * (1 + latNorm u.1)⁻¹ ^ 3 +
      if euclidRad ((u.1.1 : ℝ), (u.1.2 : ℝ)) < Rcut then ‖X * Y - Y * X‖ else 0 :=
    ((summable_inv_one_add_latNorm_cube (σ := σ)).mul_left (C * Z)).add
      (summable_of_ne_finset_zero (s := hfin_set.toFinset) fun u hu ↦ by
        rw [Set.Finite.mem_toFinset] at hu; exact ite_eq_right_iff.mpr fun h ↦ absurd h hu)
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun u ↦ ?_
  by_cases hlt : euclidRad ((u.1.1 : ℝ), (u.1.2 : ℝ)) < Rcut
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    have hnorm : ‖(X * Y - Y * X) (siteBasis u)‖ ≤ ‖X * Y - Y * X‖ := by
      simpa [siteBasis_norm] using (X * Y - Y * X).le_opNorm (siteBasis u)
    have hlat := latNorm_nonneg u.1
    linarith [show 0 ≤ (C * Z) * (1 + latNorm u.1)⁻¹ ^ 3 by positivity]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, add_zero]
    have hge : Rcut ≤ euclidRad ((u.1.1 : ℝ), (u.1.2 : ℝ)) := not_lt.mp hlt
    have hv_bd : ∀ v : LatticeSite σ,
        ‖⟪siteBasis v, (X * Y - Y * X) (siteBasis u)⟫_ℂ‖ ≤
          (C / (1 + latNorm u.1) ^ 3) * Real.exp (-r * latDist v.1 u.1) := fun v ↦ by
      rw [norm_inner_comm_symm P _ _ u v, latDist_comm]
      exact hdec hL u v hge
    have hv_dom := (summable_exp_neg_latDist_site (σ := σ) hr u).mul_left
      (C / (1 + latNorm u.1) ^ 3)
    have hv_sum := hv_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hv_bd
    refine (norm_le_tsum_inner_siteBasis _ hv_sum).trans
      ((hv_sum.tsum_le_tsum hv_bd hv_dom).trans_eq ?_)
    rw [tsum_mul_left, tsum_exp_neg_latDist_eq, inv_pow, div_eq_mul_inv]
    dsimp only [Z]; ring

private lemma ring_comm_pow_left {R : Type*} [Ring R] (X Y : R) (m : ℕ) :
    X ^ m * Y - Y * X ^ m =
      ∑ a ∈ Finset.range m, X ^ a * (X * Y - Y * X) * X ^ (m - 1 - a) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsum : ∑ a ∈ Finset.range k, X ^ a * (X * Y - Y * X) * X ^ (k + 1 - 1 - a) =
        (∑ a ∈ Finset.range k, X ^ a * (X * Y - Y * X) * X ^ (k - 1 - a)) * X := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hak : a < k := Finset.mem_range.mp ha
      rw [show k + 1 - 1 - a = (k - 1 - a) + 1 by omega, pow_succ]
      simp only [mul_assoc]
    rw [hsum, ← ih, show k + 1 - 1 - k = 0 by omega, pow_zero, mul_one]
    simp only [pow_succ, mul_sub, sub_mul, mul_assoc]
    abel

private lemma ring_comm_pow_eq_sum {R : Type*} [Ring R] (X Y : R) (m n : ℕ) :
    X ^ m * Y ^ n - Y ^ n * X ^ m =
      ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range m,
        Y ^ b * X ^ a * (X * Y - Y * X) * X ^ (m - 1 - a) * Y ^ (n - 1 - b) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsum : ∑ b ∈ Finset.range k, ∑ a ∈ Finset.range m,
          Y ^ b * X ^ a * (X * Y - Y * X) * X ^ (m - 1 - a) * Y ^ (k + 1 - 1 - b) =
        (∑ b ∈ Finset.range k, ∑ a ∈ Finset.range m,
          Y ^ b * X ^ a * (X * Y - Y * X) * X ^ (m - 1 - a) * Y ^ (k - 1 - b)) * Y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hbk : b < k := Finset.mem_range.mp hb
      rw [show k + 1 - 1 - b = (k - 1 - b) + 1 by omega, pow_succ]
      simp only [mul_assoc]
    have hlast : ∑ a ∈ Finset.range m,
          Y ^ k * X ^ a * (X * Y - Y * X) * X ^ (m - 1 - a) * Y ^ (k + 1 - 1 - k) =
        Y ^ k * (X ^ m * Y - Y * X ^ m) := by
      rw [ring_comm_pow_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [show k + 1 - 1 - k = 0 by omega, pow_zero, mul_one]; simp only [mul_assoc]
    rw [hsum, ← ih, hlast]
    simp only [pow_succ, mul_sub, sub_mul, mul_assoc]
    abel

private lemma matrixExpBound_one {σ : Type*} {r : ℝ} (hr : 0 < r) :
    MatrixExpBound (1 : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) 1 r := by
  classical
  rw [matrixExpBound_iff]
  refine ⟨zero_le_one, hr, fun j k ↦ ?_⟩
  rw [one_apply_eq_self, inner_siteBasis]
  split_ifs with hjk
  · subst hjk; simp [latDist_self]
  · simp [Real.exp_nonneg]

private lemma matrixExpBound_pow_uniform {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (f g : SlowVaryingFn 1) (a b : ℕ) :
    ∃ M ≥ 0, ∃ r > 0, ∀ {L : ℝ} (hL : 0 < L),
      let X := P.op * diagMulOp (σ := σ) (f.rescale hL).toFun * P.op
      let Y := P.op * diagMulOp (σ := σ) (g.rescale hL).toFun * P.op
      MatrixExpBound (Y ^ b * X ^ a) M r ∧ MatrixExpBound (X ^ a * Y ^ b) M r := by
  have hP := MatrixExpBound.of_gappedProjector P
  set rP := 1 / P.corrLength
  have hrP : 0 < rP := div_pos zero_lt_one P.corrLength_pos
  have hX_const : ∃ Mx ≥ 0, ∃ rx > 0, ∀ {L : ℝ} (hL : 0 < L),
      MatrixExpBound (P.op * diagMulOp (σ := σ) (f.rescale hL).toFun * P.op) Mx rx := by
    let h2 := (hP.mul (MatrixExpBound.of_diagMulOp (σ := σ) f.bound₀_nonneg f.norm_le hrP)).mul hP
    have h2' := (matrixExpBound_iff _ _ _).mp h2
    refine ⟨_, h2'.1, _, h2'.2.1, fun {L} hL ↦ ?_⟩
    have hbd : ∀ p : ℝ × ℝ, |(f.rescale hL).toFun p| ≤ f.bound₀ := fun p ↦ by
      rw [SlowVaryingFn.rescale_apply]; exact f.norm_le _
    exact (hP.mul (MatrixExpBound.of_diagMulOp (σ := σ) f.bound₀_nonneg hbd hrP)).mul hP
  have hY_const : ∃ My ≥ 0, ∃ ry > 0, ∀ {L : ℝ} (hL : 0 < L),
      MatrixExpBound (P.op * diagMulOp (σ := σ) (g.rescale hL).toFun * P.op) My ry := by
    let h2 := (hP.mul (MatrixExpBound.of_diagMulOp (σ := σ) g.bound₀_nonneg g.norm_le hrP)).mul hP
    have h2' := (matrixExpBound_iff _ _ _).mp h2
    refine ⟨_, h2'.1, _, h2'.2.1, fun {L} hL ↦ ?_⟩
    have hbd : ∀ p : ℝ × ℝ, |(g.rescale hL).toFun p| ≤ g.bound₀ := fun p ↦ by
      rw [SlowVaryingFn.rescale_apply]; exact g.norm_le _
    exact (hP.mul (MatrixExpBound.of_diagMulOp (σ := σ) g.bound₀_nonneg hbd hrP)).mul hP
  obtain ⟨Mx, hMx, rx, hrx, hX⟩ := hX_const
  obtain ⟨My, hMy, ry, hry, hY⟩ := hY_const
  have hpow_unif : ∀ (k : ℕ) {M r : ℝ}, 0 ≤ M → 0 < r →
      ∃ Mk ≥ 0, ∃ rk > 0, ∀ T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ,
        MatrixExpBound T M r → MatrixExpBound (T ^ k) Mk rk := by
    intro k M r hM hr
    induction k with
    | zero => exact ⟨1, zero_le_one, r, hr, fun _ _ ↦ by simpa using matrixExpBound_one hr⟩
    | succ k ih =>
      obtain ⟨Mk, hMk, rk, hrk, hrec⟩ := ih
      set r' := min rk r / 2
      have hr' : 0 < r' := half_pos (lt_min hrk hr)
      set Z' := ∑' l : LatticeSite σ, Real.exp (-r' * latNorm l.1)
      refine ⟨Mk * M * Z', mul_nonneg (mul_nonneg hMk hM) (tsum_nonneg fun _ ↦ Real.exp_nonneg _),
        r', hr', fun T hT ↦ ?_⟩
      rw [pow_succ]
      exact (hrec T hT).mul hT
  obtain ⟨Ma, hMa, ra, hra, hXa⟩ := hpow_unif a hMx hrx
  obtain ⟨Mb, hMb, rb, hrb, hYb⟩ := hpow_unif b hMy hry
  set r' := min ra rb / 2
  have hr' : 0 < r' := half_pos (lt_min hra hrb)
  set Z' := ∑' l : LatticeSite σ, Real.exp (-r' * latNorm l.1)
  refine ⟨Ma * Mb * Z', mul_nonneg (mul_nonneg hMa hMb) (tsum_nonneg fun _ ↦ Real.exp_nonneg _),
    r', hr', fun {L} hL ↦ ⟨?_, ?_⟩⟩
  · have h := (hYb _ (hY hL)).mul (hXa _ (hX hL))
    rw [min_comm rb ra, mul_comm Mb Ma] at h; exact h
  · exact (hXa _ (hX hL)).mul (hYb _ (hY hL))

private lemma diag_ACB_exterior_bound {σ : Type*} [Finite σ]
    {R₀ MA rA MB rB MC rC Cstar rstar : ℝ}
    (hR₀ : 0 < R₀) (hMA : 0 ≤ MA) (hrA : 0 < rA) (hMB : 0 ≤ MB) (hrB : 0 < rB)
    (hMC : 0 ≤ MC) (hrC : 0 < rC) (hCstar : 0 ≤ Cstar) (hrstar : 0 < rstar) :
    ∃ K ≥ 0, ∀ {L : ℝ}, max 1 (4 / R₀) ≤ L →
      ∀ (A B C : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ),
        MatrixExpBound A MA rA → MatrixExpBound B MB rB → MatrixExpBound C MC rC →
        (∀ u v : LatticeSite σ,
          max ((3 / 2 : ℝ) * R₀ * L) 4 ≤ euclidRad ((u.1.1 : ℝ), (u.1.2 : ℝ)) →
          ‖⟪siteBasis u, C (siteBasis v)⟫_ℂ‖ ≤
            Cstar / (1 + latNorm u.1) ^ 3 * Real.exp (-rstar * latDist u.1 v.1)) →
        ∀ j : LatticeSite σ, 2 * R₀ * L ≤ euclidRad ((j.1.1 : ℝ), (j.1.2 : ℝ)) →
          ‖⟪siteBasis j, (A * C * B) (siteBasis j)⟫_ℂ‖ ≤ K / (1 + latNorm j.1) ^ 3 := by
  set rm : ℝ := min (rA / 2) (min rstar rC)
  have hrm : 0 < rm := lt_min (half_pos hrA) (lt_min hrstar hrC)
  set Zm : ℝ := ∑' l : LatticeSite σ, Real.exp (-rm * latNorm l.1)
  have hZm_nn : 0 ≤ Zm := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  set K1 : ℝ := 64 * MA * Cstar * MB
  set K2 : ℝ := 1728 * (3 / (rA / 2)) ^ 3 * MA * MC * MB
  set K0 : ℝ := max K1 K2
  have hK0_nn : 0 ≤ K0 := le_trans (by positivity) (le_max_left _ _)
  refine ⟨K0 * Zm ^ 2, by positivity, fun {L} hL A B C hA hB hC hCext j hj ↦ ?_⟩
  have hA' := (matrixExpBound_iff _ _ _).mp hA
  have hB' := (matrixExpBound_iff _ _ _).mp hB
  have hC' := (matrixExpBound_iff _ _ _).mp hC
  let jPt : ℝ × ℝ := ((j.1.1 : ℝ), (j.1.2 : ℝ))
  have hL4 : 4 / R₀ ≤ L := le_trans (le_max_right _ _) hL
  have hradj_ge8 : 8 ≤ euclidRad jPt := by
    have : 4 ≤ R₀ * L := ((div_le_iff₀ hR₀).mp hL4).trans_eq (mul_comm L R₀)
    linarith
  have hl1j_le : 1 + latNorm j.1 ≤ 3 * euclidRad jPt := by
    rw [latNorm_def]; linarith [l1_le_two_euclidRad jPt]
  have hl1j_pos : 0 < 1 + latNorm j.1 := by linarith [latNorm_nonneg j.1]
  have hrm_rA2 : rm ≤ rA / 2 := min_le_left _ _
  have hrm_rstar : rm ≤ rstar := (min_le_right _ _).trans (min_le_left _ _)
  have hrm_rC : rm ≤ rC := (min_le_right _ _).trans (min_le_right _ _)
  have hterm : ∀ u v : LatticeSite σ,
      ‖⟪siteBasis j, A (siteBasis u)⟫_ℂ * ⟪siteBasis u, C (siteBasis v)⟫_ℂ *
        ⟪siteBasis v, B (siteBasis j)⟫_ℂ‖ ≤
      (K0 / (1 + latNorm j.1) ^ 3) *
        Real.exp (-rm * latDist u.1 j.1) * Real.exp (-rm * latDist v.1 u.1) := fun u v ↦ by
    simp only [norm_mul]
    have hA_ju := hA'.2.2 j u
    have hB_vj : ‖⟪siteBasis v, B (siteBasis j)⟫_ℂ‖ ≤ MB :=
      (hB'.2.2 v j).trans (mul_le_of_le_one_right hMB
        (Real.exp_le_one_iff.mpr (by nlinarith [latDist_nonneg v.1 j.1])))
    by_cases hnear : latDist j.1 u.1 ≤ euclidRad jPt / 4
    · let uPt : ℝ × ℝ := ((u.1.1 : ℝ), (u.1.2 : ℝ))
      have hdist_eq : |uPt.1 - jPt.1| + |uPt.2 - jPt.2| = latDist j.1 u.1 := by
        dsimp only [uPt, jPt]; rw [latDist_def, abs_sub_comm (j.1.1 : ℝ), abs_sub_comm (j.1.2 : ℝ)]
      have hradu_34 : (3 / 4 : ℝ) * euclidRad jPt ≤ euclidRad uPt := by
        linarith [euclidRad_sub_l1_le jPt uPt]
      have hC_uv := hCext u v (max_le (by linarith) (by linarith))
      have hl1u_pos : 0 < 1 + latNorm u.1 := by linarith [latNorm_nonneg u.1]
      have hinv_u : 1 / (1 + latNorm u.1) ^ 3 ≤ 64 / (1 + latNorm j.1) ^ 3 := by
        have hl1_ratio : 1 + latNorm j.1 ≤ 4 * (1 + latNorm u.1) := by
          have : euclidRad uPt ≤ latNorm u.1 := by rw [latNorm_def]; exact euclidRad_le_l1 uPt
          linarith
        rw [div_le_div_iff₀ (pow_pos hl1u_pos 3) (pow_pos hl1j_pos 3)]
        linarith [pow_le_pow_left₀ hl1j_pos.le hl1_ratio 3,
          show (4 * (1 + latNorm u.1)) ^ 3 = 64 * (1 + latNorm u.1) ^ 3 by ring]
      have heA : Real.exp (-rA * latDist j.1 u.1) ≤ Real.exp (-rm * latDist u.1 j.1) := by
        rw [latDist_comm j.1 u.1]; exact Real.exp_le_exp.mpr (by nlinarith [latDist_nonneg u.1 j.1])
      have heC : Real.exp (-rstar * latDist u.1 v.1) ≤ Real.exp (-rm * latDist v.1 u.1) := by
        rw [latDist_comm u.1 v.1]; exact Real.exp_le_exp.mpr (by nlinarith [latDist_nonneg v.1 u.1])
      have hK1_le : K1 ≤ K0 := le_max_left _ _
      calc ‖⟪siteBasis j, A (siteBasis u)⟫_ℂ‖ * ‖⟪siteBasis u, C (siteBasis v)⟫_ℂ‖ *
            ‖⟪siteBasis v, B (siteBasis j)⟫_ℂ‖
          ≤ (MA * Real.exp (-rA * latDist j.1 u.1)) *
            (Cstar / (1 + latNorm u.1) ^ 3 * Real.exp (-rstar * latDist u.1 v.1)) * MB := by gcongr
        _ = (MA * Cstar * MB) * (1 / (1 + latNorm u.1) ^ 3) *
            Real.exp (-rA * latDist j.1 u.1) * Real.exp (-rstar * latDist u.1 v.1) := by ring
        _ ≤ (MA * Cstar * MB) * (64 / (1 + latNorm j.1) ^ 3) *
            Real.exp (-rm * latDist u.1 j.1) * Real.exp (-rm * latDist v.1 u.1) := by gcongr
        _ = (K1 / (1 + latNorm j.1) ^ 3) *
            Real.exp (-rm * latDist u.1 j.1) * Real.exp (-rm * latDist v.1 u.1) := by
            dsimp only [K1]; ring
        _ ≤ (K0 / (1 + latNorm j.1) ^ 3) *
            Real.exp (-rm * latDist u.1 j.1) * Real.exp (-rm * latDist v.1 u.1) := by gcongr
    · have hfar : euclidRad jPt / 4 < latDist j.1 u.1 := not_le.mp hnear
      have hratio : 1 ≤ (12 * latDist j.1 u.1 / (1 + latNorm j.1)) ^ 3 :=
        one_le_pow₀ ((le_div_iff₀ hl1j_pos).mpr (by linarith))
      have habs := cube_mul_exp_neg_le (latDist_nonneg j.1 u.1) (half_pos hrA)
      have heA_split : Real.exp (-rA * latDist j.1 u.1) =
          Real.exp (-(rA / 2) * latDist j.1 u.1) * Real.exp (-(rA / 2) * latDist j.1 u.1) := by
        rw [← Real.exp_add]; congr 1; ring
      have heA2 : Real.exp (-(rA / 2) * latDist j.1 u.1) ≤ Real.exp (-rm * latDist u.1 j.1) := by
        rw [latDist_comm j.1 u.1]; exact Real.exp_le_exp.mpr (by nlinarith [latDist_nonneg u.1 j.1])
      have heC : Real.exp (-rC * latDist u.1 v.1) ≤ Real.exp (-rm * latDist v.1 u.1) := by
        rw [latDist_comm u.1 v.1]; exact Real.exp_le_exp.mpr (by nlinarith [latDist_nonneg v.1 u.1])
      have hC_uv := hC'.2.2 u v
      have hK2_le : K2 ≤ K0 := le_max_right _ _
      calc ‖⟪siteBasis j, A (siteBasis u)⟫_ℂ‖ * ‖⟪siteBasis u, C (siteBasis v)⟫_ℂ‖ *
            ‖⟪siteBasis v, B (siteBasis j)⟫_ℂ‖
          ≤ (MA * Real.exp (-rA * latDist j.1 u.1)) *
            (MC * Real.exp (-rC * latDist u.1 v.1)) * MB * 1 := by rw [mul_one]; gcongr
        _ ≤ (MA * Real.exp (-rA * latDist j.1 u.1)) *
            (MC * Real.exp (-rC * latDist u.1 v.1)) * MB *
            (12 * latDist j.1 u.1 / (1 + latNorm j.1)) ^ 3 := by gcongr
        _ = (1728 * MA * MC * MB / (1 + latNorm j.1) ^ 3) *
            (latDist j.1 u.1 ^ 3 * Real.exp (-(rA / 2) * latDist j.1 u.1)) *
            Real.exp (-(rA / 2) * latDist j.1 u.1) * Real.exp (-rC * latDist u.1 v.1) := by
            rw [heA_split, div_pow]; ring
        _ ≤ (1728 * MA * MC * MB / (1 + latNorm j.1) ^ 3) *
            (3 / (rA / 2)) ^ 3 *
            Real.exp (-rm * latDist u.1 j.1) * Real.exp (-rm * latDist v.1 u.1) := by gcongr
        _ = (K2 / (1 + latNorm j.1) ^ 3) *
            Real.exp (-rm * latDist u.1 j.1) * Real.exp (-rm * latDist v.1 u.1) := by
            dsimp only [K2]; ring
        _ ≤ (K0 / (1 + latNorm j.1) ^ 3) *
            Real.exp (-rm * latDist u.1 j.1) * Real.exp (-rm * latDist v.1 u.1) := by gcongr
  have hinner_exp : ⟪siteBasis j, (A * C * B) (siteBasis j)⟫_ℂ =
      ∑' u : LatticeSite σ, ∑' v : LatticeSite σ,
        ⟪siteBasis j, A (siteBasis u)⟫_ℂ * ⟪siteBasis u, C (siteBasis v)⟫_ℂ *
        ⟪siteBasis v, B (siteBasis j)⟫_ℂ := by
    rw [mul_assoc, inner_mul_siteBasis_eq]
    refine tsum_congr fun u ↦ ?_
    rw [inner_mul_siteBasis_eq, ← tsum_mul_left]
    refine tsum_congr fun v ↦ by ring
  rw [hinner_exp]
  have hinner_bd : ∀ u : LatticeSite σ,
      ‖∑' v : LatticeSite σ,
        ⟪siteBasis j, A (siteBasis u)⟫_ℂ * ⟪siteBasis u, C (siteBasis v)⟫_ℂ *
        ⟪siteBasis v, B (siteBasis j)⟫_ℂ‖ ≤
      (K0 / (1 + latNorm j.1) ^ 3 * Zm) * Real.exp (-rm * latDist u.1 j.1) := fun u ↦ by
    have hdom := (summable_exp_neg_latDist_site (σ := σ) hrm u).mul_left
      ((K0 / (1 + latNorm j.1) ^ 3) * Real.exp (-rm * latDist u.1 j.1))
    have hsum_v := hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm u)
    refine (norm_tsum_le_tsum_norm hsum_v).trans
      ((hsum_v.tsum_le_tsum (hterm u) hdom).trans_eq ?_)
    rw [tsum_mul_left, tsum_exp_neg_latDist_eq]; dsimp only [Zm]; ring
  have hdom_u := (summable_exp_neg_latDist_site (σ := σ) hrm j).mul_left
    (K0 / (1 + latNorm j.1) ^ 3 * Zm)
  have hsum_u := hdom_u.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hinner_bd
  refine (norm_tsum_le_tsum_norm hsum_u).trans
    ((hsum_u.tsum_le_tsum hinner_bd hdom_u).trans_eq ?_)
  rw [tsum_mul_left, tsum_exp_neg_latDist_eq]; dsimp only [Zm]; ring

private lemma comm_pow_exterior_diag_bound {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (f g : SlowVaryingFn 1) {R₀ : ℝ} (hR₀ : 0 < R₀) {f_ang g_ang : ℝ → ℝ}
    (hf_asymp : HasStableAngularAsymptotics f.toFun R₀ f_ang)
    (hg_asymp : HasStableAngularAsymptotics g.toFun R₀ g_ang) (m n : ℕ) :
    ∃ C_tot ≥ 0, ∀ {L : ℝ} (hL : 0 < L), max 1 (4 / R₀) ≤ L →
      ∀ j : LatticeSite σ, 2 * R₀ * L ≤ euclidRad ((j.1.1 : ℝ), (j.1.2 : ℝ)) →
        let X := P.op * diagMulOp (σ := σ) (f.rescale hL).toFun * P.op
        let Y := P.op * diagMulOp (σ := σ) (g.rescale hL).toFun * P.op
        ‖⟪siteBasis j, (X ^ m * Y ^ n - Y ^ n * X ^ m) (siteBasis j)⟫_ℂ‖ ≤
          C_tot / (1 + latNorm j.1) ^ 3 := by
  obtain ⟨Cstar, hCstar, rstar, hrstar, hCext⟩ :=
    comm_exterior_decay_bound P f g hR₀ hf_asymp hg_asymp
  obtain ⟨MXY, hMXY, rXY, hrXY, hXY_unif⟩ := matrixExpBound_pow_uniform P f g 1 1
  have hC_unif : ∀ {L : ℝ} (hL : 0 < L),
      let X := P.op * diagMulOp (σ := σ) (f.rescale hL).toFun * P.op
      let Y := P.op * diagMulOp (σ := σ) (g.rescale hL).toFun * P.op
      MatrixExpBound (X * Y - Y * X) (MXY + MXY) rXY := fun {L} hL ↦ by
    have ⟨hYX, hXY⟩ := hXY_unif hL
    simpa only [pow_one] using hXY.sub hYX
  have hterm_exists : ∀ p : ℕ × ℕ,
      ∃ K ≥ 0, ∀ {L : ℝ} (hL : 0 < L), max 1 (4 / R₀) ≤ L →
        ∀ j : LatticeSite σ, 2 * R₀ * L ≤ euclidRad ((j.1.1 : ℝ), (j.1.2 : ℝ)) →
          let X := P.op * diagMulOp (σ := σ) (f.rescale hL).toFun * P.op
          let Y := P.op * diagMulOp (σ := σ) (g.rescale hL).toFun * P.op
          ‖⟪siteBasis j, (Y ^ p.1 * X ^ p.2 * (X * Y - Y * X) *
            (X ^ (m - 1 - p.2) * Y ^ (n - 1 - p.1))) (siteBasis j)⟫_ℂ‖ ≤
            K / (1 + latNorm j.1) ^ 3 := by
    intro p
    obtain ⟨MA, hMA, rA, hrA, hA_unif⟩ := matrixExpBound_pow_uniform P f g p.2 p.1
    obtain ⟨MB, hMB, rB, hrB, hB_unif⟩ :=
      matrixExpBound_pow_uniform P f g (m - 1 - p.2) (n - 1 - p.1)
    obtain ⟨K, hK, hbd⟩ := diag_ACB_exterior_bound (σ := σ) hR₀ hMA hrA hMB hrB
      (add_nonneg hMXY hMXY) hrXY hCstar hrstar
    exact ⟨K, hK, fun {L} hL hLge j hj ↦ hbd hLge _ _ _ (hA_unif hL).1 (hB_unif hL).2
      (hC_unif hL) (fun u v hu ↦ hCext hL u v hu) j hj⟩
  choose K hK_nn hK_bd using hterm_exists
  refine ⟨∑ p ∈ Finset.range n ×ˢ Finset.range m, K p,
    Finset.sum_nonneg fun p _ ↦ hK_nn p, fun {L} hL hLge j hj ↦ ?_⟩
  intro X Y
  rw [ring_comm_pow_eq_sum X Y m n]
  simp only [sum_apply, inner_sum]
  rw [Finset.sum_div]
  have hsum_eq : ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range m,
      ⟪siteBasis j, (Y ^ b * X ^ a * (X * Y - Y * X) * X ^ (m - 1 - a) *
        Y ^ (n - 1 - b)) (siteBasis j)⟫_ℂ =
      ∑ p ∈ Finset.range n ×ˢ Finset.range m,
      ⟪siteBasis j, (Y ^ p.1 * X ^ p.2 * (X * Y - Y * X) *
        (X ^ (m - 1 - p.2) * Y ^ (n - 1 - p.1))) (siteBasis j)⟫_ℂ := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [mul_assoc]
  rw [hsum_eq]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ hK_bd p hL hLge j hj)

end TraceClassAndExterior

/-! ### Section 2: Boundary contour limit and blurred-edge Beta integral -/

section BoundaryContourLimit

private lemma proj_comm_pow_mul {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (f g : ℝ × ℝ → ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let X := P.op * diagMulOp (σ := σ) f * P.op
    let Y := P.op * diagMulOp (σ := σ) g * P.op
    let T := X ^ m * Y ^ n - Y ^ n * X ^ m
    P.op * T = T ∧ T * P.op = T := by
  intro X Y T
  have hPX : P.op * X = X := by dsimp only [X]; rw [← mul_assoc, ← mul_assoc, P.isIdempotent]
  have hXP : X * P.op = X := by dsimp only [X]; rw [mul_assoc, P.isIdempotent]
  have hPY : P.op * Y = Y := by dsimp only [Y]; rw [← mul_assoc, ← mul_assoc, P.isIdempotent]
  have hYP : Y * P.op = Y := by dsimp only [Y]; rw [mul_assoc, P.isIdempotent]
  have hPXm : P.op * X ^ m = X ^ m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; rw [pow_succ', ← mul_assoc, hPX]
  have hXmP : X ^ m * P.op = X ^ m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; rw [pow_succ, mul_assoc, hXP]
  have hPYn : P.op * Y ^ n = Y ^ n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [pow_succ', ← mul_assoc, hPY]
  have hYnP : Y ^ n * P.op = Y ^ n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [pow_succ, mul_assoc, hYP]
  exact ⟨by dsimp only [T]; rw [mul_sub, ← mul_assoc, hPXm, ← mul_assoc, hPYn],
         by dsimp only [T]; rw [sub_mul, mul_assoc, hYnP, mul_assoc, hXmP]⟩

private lemma exterior_tail_tendsto_zero {σ : Type*} [Finite σ] {R₀ C : ℝ}
    (hR₀ : 0 < R₀) (hC : 0 ≤ C) :
    Tendsto (fun L : ℝ ↦
      ∑' j : LatticeSite σ,
        if 2 * R₀ * L ≤ euclidRad ((j.1.1 : ℝ), (j.1.2 : ℝ)) then
          C / (1 + latNorm j.1) ^ 3 else 0)
      atTop (𝓝 0) := by
  classical
  let a : LatticeSite σ → ℝ := fun j ↦ C / (1 + latNorm j.1) ^ 3
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦
    div_nonneg hC (pow_nonneg (by linarith [latNorm_nonneg j.1]) 3)
  have ha_sum : Summable a :=
    ((summable_inv_one_add_latNorm_cube (σ := σ)).mul_left C).congr fun j ↦ by
      dsimp only [a]; rw [inv_pow, div_eq_mul_inv]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp (ha_sum.hasSum (Metric.ball_mem_nhds _ hε))
  set L₀ : ℝ := ((∑ j ∈ F, euclidRad ((j.1.1 : ℝ), (j.1.2 : ℝ))) + 1) / (2 * R₀)
  refine ⟨L₀, fun L hL ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun j ↦ by
    split_ifs
    · exact ha_nn j
    · rfl)]
  have hle_compl : ∀ j : LatticeSite σ,
      (if 2 * R₀ * L ≤ euclidRad ((j.1.1 : ℝ), (j.1.2 : ℝ)) then a j else 0) ≤
      (if j ∈ F then 0 else a j) := fun j ↦ by
    by_cases hjF : j ∈ F
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjF h]
      have hle_sum : euclidRad ((j.1.1 : ℝ), (j.1.2 : ℝ)) ≤
          ∑ k ∈ F, euclidRad ((k.1.1 : ℝ), (k.1.2 : ℝ)) :=
        Finset.single_le_sum (f := fun k : LatticeSite σ ↦ euclidRad ((k.1.1 : ℝ), (k.1.2 : ℝ)))
          (fun k _ ↦ euclidRad_nonneg _) hjF
      have hL' : (∑ k ∈ F, euclidRad ((k.1.1 : ℝ), (k.1.2 : ℝ))) + 1 ≤ 2 * R₀ * L := by
        have := (div_le_iff₀ (by positivity : 0 < 2 * R₀)).mp hL; linarith
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith))]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjF]
      split_ifs
      · exact le_rfl
      · exact ha_nn j
  have hsum_compl : Summable fun j : LatticeSite σ ↦ if j ∈ F then (0 : ℝ) else a j :=
    ha_sum.of_nonneg_of_le
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact ha_nn j])
      (fun j ↦ by split_ifs <;> [exact ha_nn j; exact le_rfl])
  have hsum_lhs : Summable fun j : LatticeSite σ ↦
      if 2 * R₀ * L ≤ euclidRad ((j.1.1 : ℝ), (j.1.2 : ℝ)) then a j else 0 :=
    hsum_compl.of_nonneg_of_le
      (fun j ↦ by split_ifs <;> [exact ha_nn j; exact le_rfl]) hle_compl
  have hcompl_eq : (∑' j : LatticeSite σ, if j ∈ F then (0 : ℝ) else a j) =
      (∑' j : LatticeSite σ, a j) - ∑ j ∈ F, a j := by
    have hsum_in : Summable fun j : LatticeSite σ ↦ if j ∈ F then a j else 0 :=
      summable_of_ne_finset_zero (s := F) fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj
    have hin : (∑' j : LatticeSite σ, if j ∈ F then a j else 0) = ∑ j ∈ F, a j := by
      rw [tsum_eq_sum (s := F) fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h
    have htot : (∑' j : LatticeSite σ, a j) =
        (∑ j ∈ F, a j) + ∑' j : LatticeSite σ, if j ∈ F then (0 : ℝ) else a j := by
      rw [← hin, ← hsum_in.tsum_add hsum_compl]; exact tsum_congr fun j ↦ by split_ifs <;> ring
    linarith
  have hdist : dist (∑ j ∈ F, a j) (∑' j : LatticeSite σ, a j) < ε :=
    Metric.mem_ball.mp (hF F le_rfl)
  rw [Real.dist_eq, abs_sub_comm] at hdist
  exact (hsum_lhs.tsum_le_tsum hle_compl hsum_compl).trans_lt
    (hcompl_eq ▸ lt_of_le_of_lt (le_abs_self _) hdist)

/-- **Smooth boundary contour integral limit (Section 2.2 Eq. 2.10, Appendix B Eqs. B.1, B.7–B.8)**:
for any gapped projector $P$, unit-scale $C^2$ slow-varying functions $f, g$ with stable angular
asymptotics $f_{\mathrm{ang}}, g_{\mathrm{ang}}$ outside radius $R_0 > 0$, and $m, n \ge 1$,
$$\lim_{L \to \infty} 2\pi i \, \mathrm{Tr}\!\left[(P f^{(L)} P)^m, (P g^{(L)} P)^n\right]
  = \nu(P) \oint_\Sigma f_{\mathrm{ang}}(\theta)^m \,
    d\!\left(g_{\mathrm{ang}}(\theta)^n\right).$$ -/
theorem smooth_boundary_contour_limit {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (f g : SlowVaryingFn 1) {R₀ : ℝ} (hR₀ : 0 < R₀) {f_ang g_ang : ℝ → ℝ}
    (hf_asymp : HasStableAngularAsymptotics f.toFun R₀ f_ang)
    (hg_asymp : HasStableAngularAsymptotics g.toFun R₀ g_ang)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Tendsto (fun L : ℝ ↦
      if hL : 0 < L then
        (2 * Real.pi * Complex.I) *
          ((P.op * diagMulOp (σ := σ) (f.rescale hL).toFun * P.op) ^ m *
            (P.op * diagMulOp (σ := σ) (g.rescale hL).toFun * P.op) ^ n -
           (P.op * diagMulOp (σ := σ) (g.rescale hL).toFun * P.op) ^ n *
            (P.op * diagMulOp (σ := σ) (f.rescale hL).toFun * P.op) ^ m).operatorTrace
      else 0)
      atTop (𝓝 (realSpaceChern P standardKitaevPartition *
        ((angularContourIntegral f_ang g_ang m n : ℝ) : ℂ))) := by
  let χ : SlowVaryingFn 1 := radialCutoffSV R₀ hR₀
  have hχ_supp : ∀ p : ℝ × ℝ, p ∉ Metric.closedBall (0 : ℝ × ℝ) (3 * R₀) → χ.toFun p = 0 :=
    fun p hp ↦ by
      dsimp only [χ]; rw [radialCutoffSV_apply]; exact radialCutoffFun_eq_zero_of_notMem hR₀ hp
  have hbulk := bulk_gradient_integral_limit P χ f g (by positivity : 0 < 3 * R₀) hχ_supp hm hn
  have hgang_c1 : ContDiff ℝ 1 g_ang := by
    have heq : g_ang = fun θ ↦ g.toFun ((R₀ + 1) * Real.cos θ, (R₀ + 1) * Real.sin θ) :=
      funext fun θ ↦ (hg_asymp.apply (by linarith : R₀ < R₀ + 1)).symm
    rw [heq]
    exact (g.contDiff.of_le (by decide)).comp
      ((contDiff_const.mul (Real.contDiff_cos.of_le le_top)).prodMk
        (contDiff_const.mul (Real.contDiff_sin.of_le le_top)))
  have hint_eq : (∫ p : ℝ × ℝ, jacobianForm χ.toFun f.toFun g.toFun m n p) =
      angularContourIntegral f_ang g_ang m n := by
    have hcongr : ∀ p : ℝ × ℝ,
        jacobianForm χ.toFun f.toFun g.toFun m n p =
          jacobianForm (fun _ ↦ 1) f.toFun g.toFun m n p := fun p ↦ by
      by_cases hp : euclidRad p ≤ 2 * R₀
      · have hsq : p.1 ^ 2 + p.2 ^ 2 ≤ (2 * R₀) ^ 2 := by
          rw [← euclidRad_sq]; exact pow_le_pow_left₀ (euclidRad_nonneg p) hp 2
        rw [jacobianForm_def, jacobianForm_def, radialCutoffSV_apply,
          radialCutoffFun_eq_one hR₀ hsq]
      · have hdet := stable_det_zero (f.contDiff.differentiable (by decide))
          (g.contDiff.differentiable (by decide)) hR₀ hf_asymp hg_asymp (by linarith [not_le.mp hp])
        rw [jacobianForm_def, jacobianForm_def, hdet]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hcongr)]
    have hball : (∫ p : ℝ × ℝ, jacobianForm (fun _ ↦ 1) f.toFun g.toFun m n p) =
        ∫ p in Metric.closedBall (0 : ℝ × ℝ) R₀,
          jacobianForm (fun _ ↦ 1) f.toFun g.toFun m n p := by
      refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_).symm
      have hgt : R₀ < euclidRad p := by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
          Real.norm_eq_abs, max_le_iff, not_and_or] at hp
        rcases hp with h1 | h2
        · exact (not_le.mp h1).trans_le (abs_fst_le_euclidRad p)
        · exact (not_le.mp h2).trans_le (abs_snd_le_euclidRad p)
      rw [jacobianForm_def, stable_det_zero (f.contDiff.differentiable (by decide))
        (g.contDiff.differentiable (by decide)) hR₀ hf_asymp hg_asymp hgt]; ring
    rw [hball]
    exact stokes_disk_jacobian_eq_angularContour f.contDiff g.contDiff hgang_c1
      hf_asymp hg_asymp m n
  rw [hint_eq] at hbulk
  obtain ⟨C_tot, hC_tot, hext_diag⟩ :=
    comm_pow_exterior_diag_bound P f g hR₀ hf_asymp hg_asymp m n
  let extTerm : ℝ → ℂ := fun L ↦
    if hL : 0 < L then
      let fL := (f.rescale hL).toFun
      let gL := (g.rescale hL).toFun
      let ψL : ℝ × ℝ → ℝ := fun p ↦ 1 - (χ.rescale hL).toFun p
      let T := (P.op * diagMulOp (σ := σ) fL * P.op) ^ m *
          (P.op * diagMulOp (σ := σ) gL * P.op) ^ n -
        (P.op * diagMulOp (σ := σ) gL * P.op) ^ n *
          (P.op * diagMulOp (σ := σ) fL * P.op) ^ m
      (2 * Real.pi * Complex.I) * (P.op * diagMulOp (σ := σ) ψL * P.op * T).operatorTrace
    else 0
  have hext_tendsto : Tendsto extTerm atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have htail : Tendsto (fun L : ℝ ↦ ‖(2 * Real.pi * Complex.I : ℂ)‖ *
        ∑' j : LatticeSite σ,
          if 2 * R₀ * L ≤ euclidRad ((j.1.1 : ℝ), (j.1.2 : ℝ)) then
            C_tot / (1 + latNorm j.1) ^ 3 else 0) atTop (𝓝 0) := by
      simpa [mul_zero] using (exterior_tail_tendsto_zero (σ := σ) hR₀ hC_tot).const_mul
        ‖(2 * Real.pi * Complex.I : ℂ)‖
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htail
    filter_upwards [eventually_ge_atTop (max 1 (4 / R₀))] with L hLge
    have hL : 0 < L := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hLge)
    dsimp only [extTerm]
    rw [dite_eq_left hL]
    let X := P.op * diagMulOp (σ := σ) (f.rescale hL).toFun * P.op
    let Y := P.op * diagMulOp (σ := σ) (g.rescale hL).toFun * P.op
    let T := X ^ m * Y ^ n - Y ^ n * X ^ m
    let ψL : ℝ × ℝ → ℝ := fun p ↦ 1 - (χ.rescale hL).toFun p
    have hψ_le1 : ∀ p, |ψL p| ≤ 1 := fun p ↦ by
      dsimp only [ψL]; rw [SlowVaryingFn.rescale_apply, radialCutoffSV_apply]
      exact abs_le.mpr ⟨by linarith [radialCutoffFun_le_one R₀ hR₀ (p.1 / L, p.2 / L)],
        by linarith [radialCutoffFun_nonneg R₀ hR₀ (p.1 / L, p.2 / L)]⟩
    have hT_tc : IsTraceClassOp T :=
      isTraceClassOp_comm_pow_of_stableAngularAsymptotics P f g hR₀ hf_asymp hg_asymp hL m n
    obtain ⟨hPT, hTP⟩ := proj_comm_pow_mul P (f.rescale hL).toFun (g.rescale hL).toFun hm hn
    have hcyc : (P.op * diagMulOp (σ := σ) ψL * P.op * T).operatorTrace =
        (diagMulOp (σ := σ) ψL * T).operatorTrace := by
      rw [show P.op * diagMulOp (σ := σ) ψL * P.op * T = P.op * (diagMulOp ψL * T) by
        rw [mul_assoc, mul_assoc, hPT, ← mul_assoc]]
      rw [operatorTrace_mul_comm (hT_tc.mul_left _) P.op, mul_assoc, hTP]
    rw [hcyc, operatorTrace_eq_tsum_siteBasis (hT_tc.mul_left _), norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hsym : ∀ a b, ⟪diagMulOp (σ := σ) ψL a, b⟫_ℂ = ⟪a, diagMulOp (σ := σ) ψL b⟫_ℂ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (diagMulOp_isSelfAdjoint ψL)
    have hterm_le : ∀ j : LatticeSite σ,
        ‖⟪siteBasis j, (diagMulOp (σ := σ) ψL * T) (siteBasis j)⟫_ℂ‖ ≤
        if 2 * R₀ * L ≤ euclidRad ((j.1.1 : ℝ), (j.1.2 : ℝ)) then
          C_tot / (1 + latNorm j.1) ^ 3 else 0 := fun j ↦ by
      rw [mul_apply_eq_comp, ← hsym, diagMulOp_siteBasis ⟨1, hψ_le1⟩ j, inner_smul_left,
        Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hge : 2 * R₀ * L ≤ euclidRad ((j.1.1 : ℝ), (j.1.2 : ℝ))
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hge h]
        exact (mul_le_mul (hψ_le1 _) (hext_diag hL hLge j hge) (norm_nonneg _)
          zero_le_one).trans_eq (one_mul _)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge]
        have hlt : euclidRad ((j.1.1 : ℝ), (j.1.2 : ℝ)) < 2 * R₀ * L := not_le.mp hge
        have hsq : ((j.1.1 : ℝ) / L) ^ 2 + ((j.1.2 : ℝ) / L) ^ 2 ≤ (2 * R₀) ^ 2 := by
          rw [← euclidRad_sq ((j.1.1 : ℝ) / L, (j.1.2 : ℝ) / L),
            euclidRad_div hL ((j.1.1 : ℝ), (j.1.2 : ℝ))]
          exact pow_le_pow_left₀ (div_nonneg (euclidRad_nonneg _) hL.le)
            ((div_le_iff₀ hL).mpr hlt.le) 2
        have hψ0 : ψL ((j.1.1 : ℝ), (j.1.2 : ℝ)) = 0 := by
          dsimp only [ψL]; rw [SlowVaryingFn.rescale_apply, radialCutoffSV_apply,
            radialCutoffFun_eq_one hR₀ hsq, sub_self]
        rw [hψ0, abs_zero, zero_mul]
    have hdom_all : Summable fun j : LatticeSite σ ↦ C_tot / (1 + latNorm j.1) ^ 3 :=
      ((summable_inv_one_add_latNorm_cube (σ := σ)).mul_left C_tot).congr fun j ↦ by
        rw [inv_pow, div_eq_mul_inv]
    have hnn_c : ∀ j : LatticeSite σ, 0 ≤ C_tot / (1 + latNorm j.1) ^ 3 := fun j ↦
      div_nonneg hC_tot (pow_nonneg (by linarith [latNorm_nonneg j.1]) 3)
    have hdom_rhs : Summable fun j : LatticeSite σ ↦
        if 2 * R₀ * L ≤ euclidRad ((j.1.1 : ℝ), (j.1.2 : ℝ)) then
          C_tot / (1 + latNorm j.1) ^ 3 else 0 :=
      hdom_all.of_nonneg_of_le
        (fun j ↦ by split_ifs <;> [exact hnn_c j; exact le_rfl])
        (fun j ↦ by split_ifs <;> [exact le_rfl; exact hnn_c j])
    have hsum_lhs := hdom_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    exact (norm_tsum_le_tsum_norm hsum_lhs).trans (hsum_lhs.tsum_le_tsum hterm_le hdom_rhs)
  have hsum_lim : Tendsto (fun L : ℝ ↦
      (if hL : 0 < L then
        (2 * Real.pi * Complex.I) *
          (P.op * diagMulOp (σ := σ) (χ.rescale hL).toFun * P.op *
            ((P.op * diagMulOp (f.rescale hL).toFun * P.op) ^ m *
              (P.op * diagMulOp (g.rescale hL).toFun * P.op) ^ n -
             (P.op * diagMulOp (g.rescale hL).toFun * P.op) ^ n *
              (P.op * diagMulOp (f.rescale hL).toFun * P.op) ^ m)).operatorTrace
      else 0) + extTerm L)
      atTop (𝓝 (realSpaceChern P standardKitaevPartition *
        ((angularContourIntegral f_ang g_ang m n : ℝ) : ℂ))) := by
    simpa using hbulk.add hext_tendsto
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  dsimp only [extTerm]
  rw [dite_eq_left hL, dite_eq_left hL, dite_eq_left hL]
  let X := P.op * diagMulOp (σ := σ) (f.rescale hL).toFun * P.op
  let Y := P.op * diagMulOp (σ := σ) (g.rescale hL).toFun * P.op
  let T := X ^ m * Y ^ n - Y ^ n * X ^ m
  let χL := (χ.rescale hL).toFun
  let ψL : ℝ × ℝ → ℝ := fun p ↦ 1 - χL p
  have hψ_bdd : ∃ M, ∀ p, |ψL p| ≤ M := ⟨1, fun p ↦ by
    dsimp only [ψL, χL]; rw [SlowVaryingFn.rescale_apply, radialCutoffSV_apply]
    exact abs_le.mpr ⟨by linarith [radialCutoffFun_le_one R₀ hR₀ (p.1 / L, p.2 / L)],
      by linarith [radialCutoffFun_nonneg R₀ hR₀ (p.1 / L, p.2 / L)]⟩⟩
  have hT_tc : IsTraceClassOp T :=
    isTraceClassOp_comm_pow_of_stableAngularAsymptotics P f g hR₀ hf_asymp hg_asymp hL m n
  obtain ⟨hPT, _⟩ := proj_comm_pow_mul P (f.rescale hL).toFun (g.rescale hL).toFun hm hn
  have hdiag_add : (diagMulOp (σ := σ) χL : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) +
      diagMulOp ψL = 1 := by
    rw [← diagMulOp_add (χ.rescale hL).bdd hψ_bdd,
      show (fun p ↦ χL p + ψL p) = fun _ ↦ (1 : ℝ) from funext fun p ↦ by dsimp only [ψL]; ring,
      diagMulOp_const, Complex.ofReal_one, one_smul]
  have hT_split : P.op * diagMulOp (σ := σ) χL * P.op * T +
      P.op * diagMulOp (σ := σ) ψL * P.op * T = T := by
    rw [← add_mul, ← add_mul, ← mul_add, hdiag_add, mul_one, P.isIdempotent, hPT]
  rw [← mul_add, ← operatorTrace_add (hT_tc.mul_left _) (hT_tc.mul_left _), hT_split]

/-- **Blurred-edge Euler Beta integral formula (Section 2.2 Eqs. 2.11–2.12,
Appendix B Eqs. B.9–B.10)**: for any gapped projector $P$ and $m, n \ge 1$, the sharp
three-sector Kitaev partition satisfies
$$2\pi i \, \mathrm{Tr}\!\left[(P A P)^m, (P B P)^n\right]
  = \nu(P) \, \frac{m! \, n!}{(m + n)!}.$$ -/
theorem blurred_edge_beta_integral {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let A := spatialProj (σ := σ) standardKitaevPartition.A
    let B := spatialProj (σ := σ) standardKitaevPartition.B
    (2 * Real.pi * Complex.I) *
      ((P.op * A * P.op) ^ m * (P.op * B * P.op) ^ n -
       (P.op * B * P.op) ^ n * (P.op * A * P.op) ^ m).operatorTrace =
    realSpaceChern P standardKitaevPartition *
      (((m.factorial * n.factorial : ℝ) / ((m + n).factorial : ℝ)) : ℂ) := by
  intro A B
  have hlim := smooth_boundary_contour_limit P blurredIndicatorF blurredIndicatorG
    (by norm_num : (0 : ℝ) < 2)
    blurredIndicatorF_hasStableAngularAsymptotics
    blurredIndicatorG_hasStableAngularAsymptotics hm hn
  rw [blurredAng_contour_eq_beta hm hn] at hlim
  have hconst : Tendsto (fun _ : ℝ ↦
      (2 * Real.pi * Complex.I) *
        ((P.op * A * P.op) ^ m * (P.op * B * P.op) ^ n -
         (P.op * B * P.op) ^ n * (P.op * A * P.op) ^ m).operatorTrace)
      atTop (𝓝 (realSpaceChern P standardKitaevPartition *
        (((m.factorial * n.factorial : ℝ) / ((m + n).factorial : ℝ)) : ℂ))) := by
    have hcast :
        (((m.factorial : ℝ) * (n.factorial : ℝ) / ((m + n).factorial : ℝ) : ℝ) : ℂ) =
        (((m.factorial * n.factorial : ℝ) / ((m + n).factorial : ℝ)) : ℂ) := by push_cast; rfl
    rw [← hcast]
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [dite_eq_left hL]
    exact (sharp_to_blurred_commutator_eq P hL hm hn).symm
  exact tendsto_nhds_unique tendsto_const_nhds hconst

/-- Non-degenerate witness for `blurred_edge_beta_integral`: on the two-band QWZ Chern insulator
with $m = n = 1$, $2\pi i \, \mathrm{Tr}[P A P, P B P] = \frac{1}{2} \ne 0$. -/
theorem qwz_blurred_edge_beta_nonvacuity :
    let A := spatialProj (σ := Fin 2) standardKitaevPartition.A
    let B := spatialProj (σ := Fin 2) standardKitaevPartition.B
    (2 * Real.pi * Complex.I) *
      ((qwzProjector.op * A * qwzProjector.op) ^ 1 *
        (qwzProjector.op * B * qwzProjector.op) ^ 1 -
       (qwzProjector.op * B * qwzProjector.op) ^ 1 *
        (qwzProjector.op * A * qwzProjector.op) ^ 1).operatorTrace = (1 / 2 : ℂ) ∧
    ((1 / 2 : ℂ) ≠ 0) := by
  have h := blurred_edge_beta_integral qwzProjector (m := 1) (n := 1) le_rfl le_rfl
  rw [qwzProjector_chern_eq_one] at h
  refine ⟨?_, by norm_num⟩
  simpa [Nat.factorial] using h

end BoundaryContourLimit

/-! ### Section 3: Heisenberg modular flow derivative (Section 4, Eq. 4.1) -/

section ModularFlow

/-- Heisenberg modular flow $O(s) := e^{i s K} O e^{-i s K}$ generated by an operator $K$ in a
normed $\mathbb{C}$-algebra (Section 4, Eq. 4.1). -/
def modularFlow {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] (K O : 𝒜) (s : ℝ) : 𝒜 :=
  NormedSpace.exp (((s : ℂ) * Complex.I) • K) * O *
    NormedSpace.exp (-(((s : ℂ) * Complex.I) • K))

theorem modularFlow_def {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] (K O : 𝒜) (s : ℝ) :
    modularFlow K O s =
      NormedSpace.exp (((s : ℂ) * Complex.I) • K) * O *
        NormedSpace.exp (-(((s : ℂ) * Complex.I) • K)) := by
  rw [modularFlow]

private lemma hasDerivAt_exp_real_smul {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜]
    [CompleteSpace 𝒜] (A : 𝒜) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A)) A 0 := by
  have hC : HasFDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • A))
      (ContinuousLinearMap.toSpanSingleton ℂ A) (Complex.ofRealCLM (0 : ℝ)) := by
    simpa [NormedSpace.exp_zero] using (hasDerivAt_exp_smul_const (𝕂 := ℂ) A (0 : ℂ)).hasFDerivAt
  have hR := (hC.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) (Complex.ofRealCLM.hasDerivAt)
  refine hR.congr_deriv ?_
  simp

/-- **Infinitesimal generator of the Heisenberg modular flow (Section 4, Eq. 4.1)**:
for any bounded operators $K, O$ in a complete normed $\mathbb{C}$-algebra,
$\left.\frac{d}{ds} \left(e^{i s K} O e^{-i s K}\right)\right|_{s = 0} = i [K, O]$. -/
theorem hasDerivAt_modularFlow_zero {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜]
    [CompleteSpace 𝒜] (K O : 𝒜) :
    HasDerivAt (modularFlow K O) (Complex.I • (K * O - O * K)) 0 := by
  have hpos : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (((s : ℂ) * Complex.I) • K))
      (Complex.I • K) 0 :=
    (hasDerivAt_exp_real_smul (Complex.I • K)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only; rw [smul_smul])
  have hneg : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-(((s : ℂ) * Complex.I) • K)))
      (-(Complex.I • K)) 0 :=
    (hasDerivAt_exp_real_smul (-(Complex.I • K))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only; rw [smul_neg, smul_smul])
  have hprod : HasDerivAt (modularFlow K O)
      ((Complex.I • K) * O * NormedSpace.exp (-((((0 : ℝ) : ℂ) * Complex.I) • K)) +
        (NormedSpace.exp ((((0 : ℝ) : ℂ) * Complex.I) • K) * O) * (-(Complex.I • K))) 0 :=
    ((hpos.mul_const O).mul hneg).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (modularFlow_def K O s).symm)
  refine hprod.congr_deriv ?_
  simp only [Complex.ofReal_zero, zero_mul, zero_smul, neg_zero, NormedSpace.exp_zero,
    one_mul, mul_one, mul_neg, smul_mul_assoc, mul_smul_comm]
  rw [← sub_eq_add_neg, ← smul_sub]

end ModularFlow

end Papers.arxiv_2211_04510
