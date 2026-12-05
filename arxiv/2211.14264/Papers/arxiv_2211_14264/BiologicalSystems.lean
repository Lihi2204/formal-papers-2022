module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José F. Cariñena, José Fernández-Núñez,
   "Some Applications of Affine in Velocities Lagrangians in Two-dimensional Systems",
   arXiv:2211.14264 (v1), https://arxiv.org/abs/2211.14264. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14264.JacobiMultiplier
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Biological Systems: Generalized Lotka–Volterra and Host–Parasite Models

Formalization of Subsection 5.2 ("Biological systems", `main.tex:648–761`) of Cariñena and
Fernández-Núñez (`arXiv:2211.14264v1`), covering Jacobi multipliers, affine-in-velocities
Lagrangians, and canonical Hamiltonian formulations on the positive quadrant $x > 0,\, y > 0$.

## Main declarations

* `posQuad2D`: open positive quadrant $\{(t, x, y) : x > 0,\, y > 0\}$.
* `genLVVectorField`, `genLVExponents`, `genLVExponents_existsUnique_of_det_ne_zero`,
  `genLVMultiplier`, `genLVMultiplier_jacobiPDE`, `genLVMultiplier_isJacobiMultiplier`,
  `genLVLagrangian`, `genLVLagrangian_isRegular`, `genLVLagrangian_eulerLagrange_iff`,
  `genLV_nonvacuous_witness`: generalized 2-species Lotka–Volterra model
  (`(\ref{LV})`–`(\ref{LLV})`).
* `classicalLVExponents`, `classicalLVMultiplier_isJacobiMultiplier`, `classicalLVLagrangian`,
  `classicalLVLagrangian_isRegular`, `classicalLVLagrangian_eulerLagrange_iff`,
  `classicalLV_energy_conserved`, `classicalLV_hamiltonian_recovery`: classical limit $B = N = 0$
  (`main.tex:706–723`).
* `hostParasiteVectorField`, `hostParasiteMultiplier`, `hostParasiteMultiplier_isJacobiMultiplier`,
  `hostParasiteLagrangian`, `hostParasiteLagrangian_isRegular`,
  `hostParasiteLagrangian_eulerLagrange_iff`, `hostParasite_hamiltonian_recovery`:
  host–parasite model (`(\ref{logLV})`, `main.tex:726–761`).
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold Topology ContDiff

namespace Papers.arxiv_2211_14264

/-- Open positive quadrant $\{(t, x, y) \in \mathbb{R} \times \mathbb{R}^2 : x > 0,\, y > 0\}$
on which the biological population models are defined (Subsection 5.2). -/
def posQuad2D : Opens SpaceTime2D where
  carrier := {p : SpaceTime2D | 0 < p.2.1 ∧ 0 < p.2.2}
  is_open' := (isOpen_lt continuous_const continuous_snd.fst).inter
    (isOpen_lt continuous_const continuous_snd.snd)

@[simp]
lemma mem_posQuad2D (p : SpaceTime2D) : p ∈ posQuad2D ↔ 0 < p.2.1 ∧ 0 < p.2.2 := Iff.rfl

lemma posQuad2D_x_pos (u : posQuad2D) : 0 < u.1.2.1 := u.2.1
lemma posQuad2D_y_pos (u : posQuad2D) : 0 < u.1.2.2 := u.2.2
lemma posQuad2D_x_ne_zero (u : posQuad2D) : u.1.2.1 ≠ 0 := u.2.1.ne'
lemma posQuad2D_y_ne_zero (u : posQuad2D) : u.1.2.2 ≠ 0 := u.2.2.ne'

/-! ### Private Coordinate Calculus Helpers -/

private def tProj : SpaceTime2D →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def xProj : SpaceTime2D →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def yProj : SpaceTime2D →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp] private lemma tProj_eT : tProj eT = 1 := by rw [eT_eq]; rfl
@[simp] private lemma tProj_eX : tProj eX = 0 := by rw [eX_eq]; rfl
@[simp] private lemma tProj_eY : tProj eY = 0 := by rw [eY_eq]; rfl
@[simp] private lemma xProj_eT : xProj eT = 0 := by rw [eT_eq]; rfl
@[simp] private lemma xProj_eX : xProj eX = 1 := by rw [eX_eq]; rfl
@[simp] private lemma xProj_eY : xProj eY = 0 := by rw [eY_eq]; rfl
@[simp] private lemma yProj_eT : yProj eT = 0 := by rw [eT_eq]; rfl
@[simp] private lemma yProj_eX : yProj eX = 0 := by rw [eX_eq]; rfl
@[simp] private lemma yProj_eY : yProj eY = 1 := by rw [eY_eq]; rfl

private lemma xProj_u (u : posQuad2D) : xProj u.1 = u.1.2.1 := rfl
private lemma yProj_u (u : posQuad2D) : yProj u.1 = u.1.2.2 := rfl

private lemma eulerLagrangeEqAt_iff_coords {U : Opens SpaceTime2D} (L : AffineLagrangian2D U)
    (u : U) (vx vy : ℝ) :
    L.EulerLagrangeEqAt u vx vy ↔
      (dxPartOn L.my u - dyPartOn L.mx u) * vy = dtPartOn L.mx u - dxPartOn L.H u ∧
      -(dxPartOn L.my u - dyPartOn L.mx u) * vx = dtPartOn L.my u - dyPartOn L.H u := by
  rw [L.eulerLagrangeEqAt_iff, L.mu_def, L.wx_def, L.wy_def]

private lemma isRegular_of_coord_mu_ne_zero {U : Opens SpaceTime2D} (L : AffineLagrangian2D U)
    (hmu : ∀ u : U, dxPartOn L.my u - dyPartOn L.mx u ≠ 0) : L.IsRegular := by
  rw [L.isRegular_def]
  intro u
  rw [L.mu_def]
  exact hmu u

private lemma md_t : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : posQuad2D ↦ u.1.1) :=
  contDiff_fst.contMDiff.comp (contMDiff_subtype_val (U := posQuad2D))

private lemma md_x : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : posQuad2D ↦ u.1.2.1) :=
  contDiff_snd.fst.contMDiff.comp (contMDiff_subtype_val (U := posQuad2D))

private lemma md_y : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : posQuad2D ↦ u.1.2.2) :=
  contDiff_snd.snd.contMDiff.comp (contMDiff_subtype_val (U := posQuad2D))

private lemma md_log_x :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : posQuad2D ↦ Real.log u.1.2.1) :=
  fun u ↦ (Real.contDiffAt_log.mpr (posQuad2D_x_ne_zero u)).contMDiffAt.comp u (md_x u)

private lemma md_log_y :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : posQuad2D ↦ Real.log u.1.2.2) :=
  fun u ↦ (Real.contDiffAt_log.mpr (posQuad2D_y_ne_zero u)).contMDiffAt.comp u (md_y u)

private lemma md_rpow_x (p : ℝ) :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : posQuad2D ↦ u.1.2.1 ^ p) := by
  have heq : (fun u : posQuad2D ↦ u.1.2.1 ^ p) =
      fun u : posQuad2D ↦ Real.exp (Real.log u.1.2.1 * p) := by
    funext u; exact Real.rpow_def_of_pos (posQuad2D_x_pos u) p
  rw [heq]; exact Real.contDiff_exp.contMDiff.comp (md_log_x.mul contMDiff_const)

private lemma md_rpow_y (q : ℝ) :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : posQuad2D ↦ u.1.2.2 ^ q) := by
  have heq : (fun u : posQuad2D ↦ u.1.2.2 ^ q) =
      fun u : posQuad2D ↦ Real.exp (Real.log u.1.2.2 * q) := by
    funext u; exact Real.rpow_def_of_pos (posQuad2D_y_pos u) q
  rw [heq]; exact Real.contDiff_exp.contMDiff.comp (md_log_y.mul contMDiff_const)

private lemma fd_exp_t (u : posQuad2D) (r : ℝ) :
    HasFDerivAt (fun w : SpaceTime2D ↦ Real.exp (r * w.1))
      ((r * Real.exp (r * u.1.1)) • tProj) u.1 := by
  refine ((tProj.hasFDerivAt (x := u.1)).const_mul r).exp.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [tProj, smul_apply, smul_eq_mul]
  change Real.exp (r * u.1.1) * (r * v.1) = r * Real.exp (r * u.1.1) * v.1
  ring

private lemma fd_rpow_x (u : posQuad2D) (p : ℝ) :
    HasFDerivAt (fun w : SpaceTime2D ↦ w.2.1 ^ p)
      ((p * u.1.2.1 ^ p / u.1.2.1) • xProj) u.1 := by
  have hx := posQuad2D_x_pos u
  have hd := (((xProj.hasFDerivAt (x := u.1)).log hx.ne').mul_const p).exp
  have heq : (fun w : SpaceTime2D ↦ w.2.1 ^ p) =ᶠ[𝓝 u.1]
      (fun w : SpaceTime2D ↦ Real.exp (Real.log w.2.1 * p)) := by
    filter_upwards [xProj.continuous.continuousAt.eventually (Ioi_mem_nhds hx)] with w hw
    exact Real.rpow_def_of_pos hw p
  refine (hd.congr_of_eventuallyEq heq).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [xProj, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  change Real.exp (Real.log u.1.2.1 * p) * (p * (u.1.2.1⁻¹ * v.2.1)) =
    p * u.1.2.1 ^ p / u.1.2.1 * v.2.1
  rw [← Real.rpow_def_of_pos hx]; ring

private lemma fd_rpow_y (u : posQuad2D) (q : ℝ) :
    HasFDerivAt (fun w : SpaceTime2D ↦ w.2.2 ^ q)
      ((q * u.1.2.2 ^ q / u.1.2.2) • yProj) u.1 := by
  have hy := posQuad2D_y_pos u
  have hd := (((yProj.hasFDerivAt (x := u.1)).log hy.ne').mul_const q).exp
  have heq : (fun w : SpaceTime2D ↦ w.2.2 ^ q) =ᶠ[𝓝 u.1]
      (fun w : SpaceTime2D ↦ Real.exp (Real.log w.2.2 * q)) := by
    filter_upwards [yProj.continuous.continuousAt.eventually (Ioi_mem_nhds hy)] with w hw
    exact Real.rpow_def_of_pos hw q
  refine (hd.congr_of_eventuallyEq heq).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [yProj, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  change Real.exp (Real.log u.1.2.2 * q) * (q * (u.1.2.2⁻¹ * v.2.2)) =
    q * u.1.2.2 ^ q / u.1.2.2 * v.2.2
  rw [← Real.rpow_def_of_pos hy]; ring

private lemma fd_log_x (u : posQuad2D) :
    HasFDerivAt (fun w : SpaceTime2D ↦ Real.log w.2.1) ((u.1.2.1)⁻¹ • xProj) u.1 :=
  (xProj.hasFDerivAt (x := u.1)).log (posQuad2D_x_ne_zero u)

private lemma fd_log_y (u : posQuad2D) :
    HasFDerivAt (fun w : SpaceTime2D ↦ Real.log w.2.2) ((u.1.2.2)⁻¹ • yProj) u.1 :=
  (yProj.hasFDerivAt (x := u.1)).log (posQuad2D_y_ne_zero u)

private lemma fd_inv_x (u : posQuad2D) :
    HasFDerivAt (fun w : SpaceTime2D ↦ w.2.1⁻¹) (-(u.1.2.1 ^ 2)⁻¹ • xProj) u.1 :=
  (hasDerivAt_inv (posQuad2D_x_ne_zero u)).comp_hasFDerivAt u.1 (xProj.hasFDerivAt (x := u.1))

private lemma fd_inv_y (u : posQuad2D) :
    HasFDerivAt (fun w : SpaceTime2D ↦ w.2.2⁻¹) (-(u.1.2.2 ^ 2)⁻¹ • yProj) u.1 :=
  (hasDerivAt_inv (posQuad2D_y_ne_zero u)).comp_hasFDerivAt u.1 (yProj.hasFDerivAt (x := u.1))

/-! ### 1. Generalized Two-Species Lotka–Volterra Model (`(\ref{LV})`–`(\ref{LLV})`) -/

/-- Generalized 2-species Lotka–Volterra vector field
$\Gamma = \partial_t + x(A + Bx + Cy)\partial_x + y(K + Mx + Ny)\partial_y$ on $x > 0,\, y > 0$
(`(\ref{LV})`, `main.tex:671`). -/
def genLVVectorField (A B C K M N : ℝ) : VectorField3D posQuad2D where
  vt _ := 1
  vx u := u.1.2.1 * (A + B * u.1.2.1 + C * u.1.2.2)
  vy u := u.1.2.2 * (K + M * u.1.2.1 + N * u.1.2.2)
  vt_smooth := contMDiff_const
  vx_smooth := md_x.mul ((contMDiff_const.add (contMDiff_const.mul md_x)).add
    (contMDiff_const.mul md_y))
  vy_smooth := md_y.mul ((contMDiff_const.add (contMDiff_const.mul md_x)).add
    (contMDiff_const.mul md_y))

/-- Linear exponent system `(\ref{expon})` relating `(A, B, C, K, M, N)` to `(r, p, q)`. -/
def genLVExponents (A B C K M N r p q : ℝ) : Prop :=
  B * p + M * q + 2 * B + M = 0 ∧
  C * p + N * q + 2 * N + C = 0 ∧
  r + A * (p + 1) + K * (q + 1) = 0

/-- Existence and uniqueness of exponents $(r, p, q)$ solving `(\ref{expon})` when
$\Delta = BN - CM \neq 0$ (`main.tex:691`). -/
theorem genLVExponents_existsUnique_of_det_ne_zero {A B C K M N : ℝ}
    (hΔ : B * N - C * M ≠ 0) :
    ∃! s : ℝ × ℝ × ℝ, genLVExponents A B C K M N s.1 s.2.1 s.2.2 := by
  let p₀ : ℝ := (C * M - 2 * B * N + M * N) / (B * N - C * M)
  let q₀ : ℝ := (C * M - 2 * B * N + B * C) / (B * N - C * M)
  let r₀ : ℝ := -(A * (p₀ + 1) + K * (q₀ + 1))
  refine ⟨(r₀, p₀, q₀), ⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only [p₀, q₀]
    field_simp [hΔ]
    ring
  · dsimp only [p₀, q₀]
    field_simp [hΔ]
    ring
  · dsimp only [r₀]
    ring
  · rintro ⟨r, p, q⟩ ⟨h1, h2, h3⟩
    have hp : p = p₀ := by
      rw [eq_div_iff hΔ]
      linear_combination N * h1 - M * h2
    have hq : q = q₀ := by
      rw [eq_div_iff hΔ]
      linear_combination B * h2 - C * h1
    have hr : r = r₀ := by
      dsimp only [r₀]
      rw [hp, hq] at h3
      linarith
    exact Prod.ext hr (Prod.ext hp hq)

/-- Candidate Jacobi multiplier $\mu(t, x, y) = e^{rt} x^p y^q$ on $x > 0,\, y > 0$
(`(\ref{mLV})`). -/
def genLVMultiplier (r p q : ℝ) (u : posQuad2D) : ℝ :=
  Real.exp (r * u.1.1) * (u.1.2.1 ^ p) * (u.1.2.2 ^ q)

lemma genLVMultiplier_pos (r p q : ℝ) (u : posQuad2D) : 0 < genLVMultiplier r p q u :=
  mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (posQuad2D_x_pos u) p))
    (Real.rpow_pos_of_pos (posQuad2D_y_pos u) q)

lemma genLVMultiplier_ne_zero (r p q : ℝ) (u : posQuad2D) : genLVMultiplier r p q u ≠ 0 :=
  (genLVMultiplier_pos r p q u).ne'

private lemma genLVMultiplier_smooth (r p q : ℝ) :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (genLVMultiplier r p q) :=
  ((Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul md_t)).mul
    (md_rpow_x p)).mul (md_rpow_y q)

/-- When `genLVExponents` holds, $\mu(t, x, y) = e^{rt} x^p y^q \neq 0$ solves the Jacobi
multiplier PDE $\partial_t \mu + \partial_x(\mu X) + \partial_y(\mu Y) = 0$
(`(\ref{mun})`, `(\ref{mLV})`). -/
theorem genLVMultiplier_jacobiPDE {A B C K M N r p q : ℝ}
    (hexp : genLVExponents A B C K M N r p q) (u : posQuad2D) :
    let V := genLVVectorField A B C K M N
    dtPartOn (genLVMultiplier r p q) u +
      dxPartOn (fun w ↦ genLVMultiplier r p q w * V.vx w) u +
      dyPartOn (fun w ↦ genLVMultiplier r p q w * V.vy w) u = 0 := by
  dsimp only
  have hx0 := posQuad2D_x_ne_zero u
  have hy0 := posQuad2D_y_ne_zero u
  have hd_mu := ((fd_exp_t u r).mul (fd_rpow_x u p)).mul (fd_rpow_y u q)
  have hdt : dtPartOn (genLVMultiplier r p q) u = r * genLVMultiplier r p q u := by
    rw [dtPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hd_mu]
    simp only [add_apply, smul_apply, smul_eq_mul, tProj_eT, xProj_eT, yProj_eT,
      mul_one, mul_zero, zero_add, genLVMultiplier]
    ring
  have hd_X := (xProj.hasFDerivAt (x := u.1)).mul
    (((hasFDerivAt_const A u.1).add ((xProj.hasFDerivAt (x := u.1)).const_mul B)).add
      ((yProj.hasFDerivAt (x := u.1)).const_mul C))
  have hdx : dxPartOn (fun w ↦ genLVMultiplier r p q w *
      (genLVVectorField A B C K M N).vx w) u =
      genLVMultiplier r p q u *
        (A * (p + 1) + B * (p + 2) * u.1.2.1 + C * (p + 1) * u.1.2.2) := by
    rw [dxPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) (hd_mu.mul hd_X)]
    simp only [Pi.mul_apply, Pi.add_apply, add_apply, smul_apply, smul_eq_mul,
      tProj_eX, xProj_eX, yProj_eX, xProj_u, yProj_u, mul_zero, add_zero, zero_add,
      genLVMultiplier]
    field_simp [hx0]; ring
  have hd_Y := (yProj.hasFDerivAt (x := u.1)).mul
    (((hasFDerivAt_const K u.1).add ((xProj.hasFDerivAt (x := u.1)).const_mul M)).add
      ((yProj.hasFDerivAt (x := u.1)).const_mul N))
  have hdy : dyPartOn (fun w ↦ genLVMultiplier r p q w *
      (genLVVectorField A B C K M N).vy w) u =
      genLVMultiplier r p q u *
        (K * (q + 1) + M * (q + 1) * u.1.2.1 + N * (q + 2) * u.1.2.2) := by
    rw [dyPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) (hd_mu.mul hd_Y)]
    simp only [Pi.mul_apply, Pi.add_apply, add_apply, smul_apply, smul_eq_mul,
      tProj_eY, xProj_eY, yProj_eY, xProj_u, yProj_u, mul_zero, add_zero, zero_add,
      genLVMultiplier]
    field_simp [hy0]; ring
  obtain ⟨h1, h2, h3⟩ := hexp
  rw [hdt, hdx, hdy]
  calc
    r * genLVMultiplier r p q u +
        genLVMultiplier r p q u *
          (A * (p + 1) + B * (p + 2) * u.1.2.1 + C * (p + 1) * u.1.2.2) +
        genLVMultiplier r p q u *
          (K * (q + 1) + M * (q + 1) * u.1.2.1 + N * (q + 2) * u.1.2.2)
      = genLVMultiplier r p q u * ((r + A * (p + 1) + K * (q + 1)) +
          (B * p + M * q + 2 * B + M) * u.1.2.1 +
          (C * p + N * q + 2 * N + C) * u.1.2.2) := by ring
    _ = 0 := by rw [h1, h2, h3]; ring

/-- When `genLVExponents` holds, $\mu(t, x, y) = e^{rt} x^p y^q$ is a Jacobi multiplier for
`genLVVectorField A B C K M N` (`(\ref{mLV})`, `main.tex:678–681`). -/
theorem genLVMultiplier_isJacobiMultiplier {A B C K M N r p q : ℝ}
    (hexp : genLVExponents A B C K M N r p q) :
    IsJacobiMultiplier (genLVVectorField A B C K M N) (genLVMultiplier r p q) :=
  (isJacobiMultiplier_iff_dtPartOn_add_div_eq_zero (genLVVectorField A B C K M N)
    (fun _ ↦ rfl) (genLVMultiplier r p q) (genLVMultiplier_smooth r p q)
    (genLVMultiplier_ne_zero r p q)).mpr (genLVMultiplier_jacobiPDE hexp)

/-- Affine Lagrangian (`(\ref{1fglv})`–`(\ref{LLV})`) for the generalized Lotka–Volterra system
when $(q + 1)(q + 2) \neq 0$:
$m_x = -\frac{e^{rt} x^p y^{q+1}}{q+1}$, $m_y = 0$,
$H = \frac{e^{rt} x^{p+1} y^{q+1}}{q+1}\left(A + Bx + C\frac{q+1}{q+2}y\right)$. -/
def genLVLagrangian (A B C r p q : ℝ) : AffineLagrangian2D posQuad2D where
  mx u := -(Real.exp (r * u.1.1) * (u.1.2.1 ^ p) * (u.1.2.2 ^ (q + 1))) / (q + 1)
  my _ := 0
  H u := (Real.exp (r * u.1.1) * (u.1.2.1 ^ (p + 1)) * (u.1.2.2 ^ (q + 1))) / (q + 1) *
    (A + B * u.1.2.1 + C * ((q + 1) / (q + 2)) * u.1.2.2)
  mx_smooth := (((Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul md_t)).mul
    (md_rpow_x p)).mul (md_rpow_y (q + 1))).neg.div_const (q + 1)
  my_smooth := contMDiff_const
  H_smooth := ((((Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul md_t)).mul
    (md_rpow_x (p + 1))).mul (md_rpow_y (q + 1))).div_const (q + 1)).mul
    ((contMDiff_const.add (contMDiff_const.mul md_x)).add (contMDiff_const.mul md_y))

private lemma genLVLagrangian_coord_mu (A B C r p q : ℝ) (hcond : (q + 1) * (q + 2) ≠ 0)
    (u : posQuad2D) :
    dxPartOn (genLVLagrangian A B C r p q).my u -
      dyPartOn (genLVLagrangian A B C r p q).mx u = genLVMultiplier r p q u := by
  have hq1 : q + 1 ≠ 0 := left_ne_zero_of_mul hcond
  have hy0 := posQuad2D_y_ne_zero u
  have hmy : dxPartOn (genLVLagrangian A B C r p q).my u = 0 := by
    rw [dxPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) (hasFDerivAt_const (0 : ℝ) u.1)]; simp
  have hd_mx :=
    ((((fd_exp_t u r).mul (fd_rpow_x u p)).mul (fd_rpow_y u (q + 1))).neg).mul_const (q + 1)⁻¹
  have hmx : dyPartOn (genLVLagrangian A B C r p q).mx u = -genLVMultiplier r p q u := by
    rw [dyPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hd_mx]
    simp only [Pi.mul_apply, neg_apply, add_apply, smul_apply, smul_eq_mul,
      tProj_eY, xProj_eY, yProj_eY, mul_zero, mul_one, add_zero]
    have hyp1 : u.1.2.2 ^ (q + 1) = u.1.2.2 ^ q * u.1.2.2 := by
      rw [Real.rpow_add (posQuad2D_y_pos u), Real.rpow_one]
    simp only [genLVMultiplier, hyp1]; field_simp [hq1, hy0]
  rw [hmy, hmx]; ring

/-- When $(q + 1)(q + 2) \neq 0$, `genLVLagrangian` is regular ($\mu \neq 0$) on `posQuad2D`
(`main.tex:693–697`). -/
theorem genLVLagrangian_isRegular (A B C r p q : ℝ) (hcond : (q + 1) * (q + 2) ≠ 0) :
    (genLVLagrangian A B C r p q).IsRegular :=
  isRegular_of_coord_mu_ne_zero _ fun u ↦ by
    rw [genLVLagrangian_coord_mu A B C r p q hcond u]
    exact genLVMultiplier_ne_zero r p q u

/-- Equivalence between the Euler–Lagrange equations of `genLVLagrangian` and the generalized
Lotka–Volterra system `(\ref{LV})` when `genLVExponents` holds and $(q + 1)(q + 2) \neq 0$
(`main.tex:693–704`). -/
theorem genLVLagrangian_eulerLagrange_iff {A B C K M N r p q : ℝ}
    (hexp : genLVExponents A B C K M N r p q) (hcond : (q + 1) * (q + 2) ≠ 0)
    (u : posQuad2D) (vx vy : ℝ) :
    (genLVLagrangian A B C r p q).EulerLagrangeEqAt u vx vy ↔
      vx = u.1.2.1 * (A + B * u.1.2.1 + C * u.1.2.2) ∧
        vy = u.1.2.2 * (K + M * u.1.2.1 + N * u.1.2.2) := by
  have hq1 : q + 1 ≠ 0 := left_ne_zero_of_mul hcond
  have hq2 : q + 2 ≠ 0 := right_ne_zero_of_mul hcond
  have hx := posQuad2D_x_pos u
  have hy := posQuad2D_y_pos u
  have hx0 := hx.ne'
  have hy0 := hy.ne'
  have hxp1 : u.1.2.1 ^ (p + 1) = u.1.2.1 ^ p * u.1.2.1 := by rw [Real.rpow_add hx, Real.rpow_one]
  have hyp1 : u.1.2.2 ^ (q + 1) = u.1.2.2 ^ q * u.1.2.2 := by rw [Real.rpow_add hy, Real.rpow_one]
  have hd_mx :=
    ((((fd_exp_t u r).mul (fd_rpow_x u p)).mul (fd_rpow_y u (q + 1))).neg).mul_const (q + 1)⁻¹
  have hdt_mx : dtPartOn (genLVLagrangian A B C r p q).mx u =
      -(r * Real.exp (r * u.1.1) * u.1.2.1 ^ p * u.1.2.2 ^ (q + 1)) / (q + 1) := by
    rw [dtPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hd_mx]
    simp only [Pi.mul_apply, neg_apply, add_apply, smul_apply, smul_eq_mul,
      tProj_eT, xProj_eT, yProj_eT, mul_one, mul_zero, zero_add]
    ring
  have hd_H :=
    ((((fd_exp_t u r).mul (fd_rpow_x u (p + 1))).mul (fd_rpow_y u (q + 1))).mul_const (q + 1)⁻¹).mul
      (((hasFDerivAt_const A u.1).add ((xProj.hasFDerivAt (x := u.1)).const_mul B)).add
        ((yProj.hasFDerivAt (x := u.1)).const_mul (C * ((q + 1) / (q + 2)))))
  have hdx_H : dxPartOn (genLVLagrangian A B C r p q).H u =
      ((p + 1) * Real.exp (r * u.1.1) * u.1.2.1 ^ p * u.1.2.2 ^ (q + 1)) / (q + 1) *
        (A + B * u.1.2.1 + C * ((q + 1) / (q + 2)) * u.1.2.2) +
      (Real.exp (r * u.1.1) * u.1.2.1 ^ (p + 1) * u.1.2.2 ^ (q + 1)) / (q + 1) * B := by
    rw [dxPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hd_H]
    simp only [Pi.mul_apply, Pi.add_apply, add_apply, smul_apply, smul_eq_mul,
      tProj_eX, xProj_eX, yProj_eX, xProj_u, yProj_u, mul_zero, add_zero, zero_add]
    rw [hxp1]; field_simp [hq1, hx0]; ring
  obtain ⟨hexp1, hexp2, hexp3⟩ := hexp
  have hwx : dtPartOn (genLVLagrangian A B C r p q).mx u -
      dxPartOn (genLVLagrangian A B C r p q).H u =
      genLVMultiplier r p q u * (u.1.2.2 * (K + M * u.1.2.1 + N * u.1.2.2)) := by
    rw [hdt_mx, hdx_H]
    simp only [genLVMultiplier, hxp1, hyp1]
    field_simp [hq1, hq2]
    calc
      -(r * (q + 2)) -
          ((p + 1) * ((A + B * u.1.2.1) * (q + 2) + u.1.2.2 * (q + 1) * C) +
            B * u.1.2.1 * (q + 2))
        = (q + 1) * (q + 2) * (K + u.1.2.1 * M + u.1.2.2 * N) -
            ((q + 2) * ((r + A * (p + 1) + K * (q + 1)) +
              (B * p + M * q + 2 * B + M) * u.1.2.1) +
              (q + 1) * (C * p + N * q + 2 * N + C) * u.1.2.2) := by ring
      _ = (q + 1) * (q + 2) * (K + u.1.2.1 * M + u.1.2.2 * N) := by
        rw [hexp1, hexp2, hexp3]; ring
  have hdt_my : dtPartOn (genLVLagrangian A B C r p q).my u = 0 := by
    rw [dtPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) (hasFDerivAt_const (0 : ℝ) u.1)]; simp
  have hdy_H : dyPartOn (genLVLagrangian A B C r p q).H u =
      genLVMultiplier r p q u * (u.1.2.1 * (A + B * u.1.2.1 + C * u.1.2.2)) := by
    rw [dyPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hd_H]
    simp only [Pi.mul_apply, Pi.add_apply, add_apply, smul_apply, smul_eq_mul,
      tProj_eY, xProj_eY, yProj_eY, xProj_u, yProj_u, mul_zero, add_zero, zero_add,
      genLVMultiplier, hxp1, hyp1]
    field_simp [hq1, hq2, hy0]; ring
  rw [eulerLagrangeEqAt_iff_coords,
    genLVLagrangian_coord_mu A B C r p q hcond u, hwx, hdt_my, hdy_H]
  have hmu0 := genLVMultiplier_ne_zero r p q u
  constructor
  · rintro ⟨he1, he2⟩
    exact ⟨mul_left_cancel₀ (neg_ne_zero.mpr hmu0) (by simpa [neg_mul] using he2),
      mul_left_cancel₀ hmu0 he1⟩
  · rintro ⟨hvx, hvy⟩; rw [hvx, hvy]; exact ⟨rfl, by ring⟩

/-- Unconditional non-vacuity witness for the generalized Lotka–Volterra predator–prey model with
logistic prey growth (`main.tex:669`): $A = 1, B = -1, C = -1, K = -1, M = 1, N = 0$ yields
$\Delta = 1 \neq 0$, unique exponents $(r, p, q) = (1, -1, 0)$, and $(q + 1)(q + 2) = 2 \neq 0$. -/
theorem genLV_nonvacuous_witness :
    ∃ (A B C K M N r p q : ℝ),
      B * N - C * M ≠ 0 ∧ genLVExponents A B C K M N r p q ∧ (q + 1) * (q + 2) ≠ 0 := by
  refine ⟨1, -1, -1, -1, 1, 0, 1, -1, 0, ?_, ⟨?_, ?_, ?_⟩, ?_⟩ <;> norm_num

/-! ### 2. Classical Lotka–Volterra System ($B = N = 0$, `main.tex:706–723`) -/

/-- Exponent specialization $r = 0, p = -1, q = -1$ for the classical Lotka–Volterra system
($B = N = 0$, `main.tex:706`). -/
lemma classicalLVExponents (A C K M : ℝ) :
    genLVExponents A 0 C K M 0 0 (-1) (-1) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

private lemma genLVMultiplier_classical_eq :
    genLVMultiplier 0 (-1) (-1) = fun u : posQuad2D ↦ 1 / (u.1.2.1 * u.1.2.2) := by
  funext u
  simp only [genLVMultiplier, zero_mul, Real.exp_zero, one_mul, Real.rpow_neg_one]
  ring

/-- The classical Lotka–Volterra multiplier $\mu(t, x, y) = \frac{1}{xy}$ is a Jacobi multiplier
for `genLVVectorField A 0 C K M 0` (`main.tex:706–709`). -/
theorem classicalLVMultiplier_isJacobiMultiplier (A C K M : ℝ) :
    IsJacobiMultiplier (genLVVectorField A 0 C K M 0) (fun u ↦ 1 / (u.1.2.1 * u.1.2.2)) := by
  rw [← genLVMultiplier_classical_eq]
  exact genLVMultiplier_isJacobiMultiplier (classicalLVExponents A C K M)

/-- Affine Lagrangian for the classical Lotka–Volterra predator–prey system ($B = N = 0$) on
$x > 0,\, y > 0$ (`main.tex:712–716`):
$m_x = -\frac{\log y}{x}$, $m_y = 0$, $H = -K\log x - Mx + A\log y + Cy$. -/
def classicalLVLagrangian (A C K M : ℝ) : AffineLagrangian2D posQuad2D where
  mx u := -Real.log u.1.2.2 / u.1.2.1
  my _ := 0
  H u := -K * Real.log u.1.2.1 - M * u.1.2.1 + A * Real.log u.1.2.2 + C * u.1.2.2
  mx_smooth := fun u ↦ (md_log_y.neg u).div₀ (md_x u) (posQuad2D_x_ne_zero u)
  my_smooth := contMDiff_const
  H_smooth := (((contMDiff_const.mul md_log_x).sub (contMDiff_const.mul md_x)).add
    (contMDiff_const.mul md_log_y)).add (contMDiff_const.mul md_y)

private lemma classicalLVLagrangian_coord_mu (A C K M : ℝ) (u : posQuad2D) :
    dxPartOn (classicalLVLagrangian A C K M).my u -
      dyPartOn (classicalLVLagrangian A C K M).mx u = 1 / (u.1.2.1 * u.1.2.2) := by
  have hx0 := posQuad2D_x_ne_zero u
  have hy0 := posQuad2D_y_ne_zero u
  have hmy : dxPartOn (classicalLVLagrangian A C K M).my u = 0 := by
    rw [dxPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) (hasFDerivAt_const (0 : ℝ) u.1)]; simp
  have hd_mx := (fd_log_y u).neg.mul (fd_inv_x u)
  have hmx : dyPartOn (classicalLVLagrangian A C K M).mx u = -1 / (u.1.2.1 * u.1.2.2) := by
    rw [dyPartOn_eq_of_hasFDerivAt (fun w _ ↦ div_eq_mul_inv _ _) hd_mx]
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, yProj_eY, xProj_eY,
      mul_one, mul_zero]
    field_simp [hx0, hy0]; ring
  rw [hmy, hmx]; ring

theorem classicalLVLagrangian_isRegular (A C K M : ℝ) :
    (classicalLVLagrangian A C K M).IsRegular :=
  isRegular_of_coord_mu_ne_zero _ fun u ↦ by
    rw [classicalLVLagrangian_coord_mu]
    exact one_div_ne_zero (mul_ne_zero (posQuad2D_x_ne_zero u) (posQuad2D_y_ne_zero u))

/-- Equivalence between the Euler–Lagrange equations of `classicalLVLagrangian` and the classical
Lotka–Volterra equations $\dot{x} = x(A + Cy)$, $\dot{y} = y(K + Mx)$ (`main.tex:706–716`). -/
theorem classicalLVLagrangian_eulerLagrange_iff (A C K M : ℝ) (u : posQuad2D) (vx vy : ℝ) :
    (classicalLVLagrangian A C K M).EulerLagrangeEqAt u vx vy ↔
      vx = u.1.2.1 * (A + C * u.1.2.2) ∧ vy = u.1.2.2 * (K + M * u.1.2.1) := by
  have hx0 := posQuad2D_x_ne_zero u
  have hy0 := posQuad2D_y_ne_zero u
  have hd_mx := (fd_log_y u).neg.mul (fd_inv_x u)
  have hd_H := ((((fd_log_x u).const_mul (-K)).sub
    ((xProj.hasFDerivAt (x := u.1)).const_mul M)).add
    ((fd_log_y u).const_mul A)).add ((yProj.hasFDerivAt (x := u.1)).const_mul C)
  have hwx : dtPartOn (classicalLVLagrangian A C K M).mx u -
      dxPartOn (classicalLVLagrangian A C K M).H u =
      (1 / (u.1.2.1 * u.1.2.2)) * (u.1.2.2 * (K + M * u.1.2.1)) := by
    have hdt : dtPartOn (classicalLVLagrangian A C K M).mx u = 0 := by
      rw [dtPartOn_eq_of_hasFDerivAt (fun w _ ↦ div_eq_mul_inv _ _) hd_mx]; simp
    have hdx : dxPartOn (classicalLVLagrangian A C K M).H u = -K / u.1.2.1 - M := by
      rw [dxPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hd_H]
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, xProj_eX, yProj_eX,
        mul_one, mul_zero, add_zero]
      ring
    rw [hdt, hdx]; field_simp [hx0, hy0]; ring
  have hwy : dtPartOn (classicalLVLagrangian A C K M).my u -
      dyPartOn (classicalLVLagrangian A C K M).H u =
      -(1 / (u.1.2.1 * u.1.2.2)) * (u.1.2.1 * (A + C * u.1.2.2)) := by
    have hdt : dtPartOn (classicalLVLagrangian A C K M).my u = 0 := by
      rw [dtPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) (hasFDerivAt_const (0 : ℝ) u.1)]; simp
    have hdy : dyPartOn (classicalLVLagrangian A C K M).H u = A / u.1.2.2 + C := by
      rw [dyPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hd_H]
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, xProj_eY, yProj_eY,
        mul_one, mul_zero, sub_zero, zero_add]
      ring
    rw [hdt, hdy]; field_simp [hx0, hy0]; ring
  rw [eulerLagrangeEqAt_iff_coords, classicalLVLagrangian_coord_mu, hwx, hwy]
  have hmu0 : (1 : ℝ) / (u.1.2.1 * u.1.2.2) ≠ 0 := one_div_ne_zero (mul_ne_zero hx0 hy0)
  constructor
  · rintro ⟨he1, he2⟩
    exact ⟨mul_left_cancel₀ (neg_ne_zero.mpr hmu0) (by simpa [neg_mul] using he2),
      mul_left_cancel₀ hmu0 he1⟩
  · rintro ⟨hvx, hvy⟩; rw [hvx, hvy]; exact ⟨rfl, by ring⟩

/-- Lagrangian energy $E_L = -H = K\log x + Mx - A\log y - Cy$ for the classical Lotka–Volterra
system (`main.tex:718`). -/
def classicalLVEnergy (A C K M : ℝ) (u : posQuad2D) : ℝ :=
  K * Real.log u.1.2.1 + M * u.1.2.1 - A * Real.log u.1.2.2 - C * u.1.2.2

lemma classicalLVEnergy_eq_neg_H (A C K M : ℝ) (u : posQuad2D) :
    classicalLVEnergy A C K M u = -(classicalLVLagrangian A C K M).H u := by
  simp only [classicalLVEnergy, classicalLVLagrangian]; ring

/-- Conservation of the Lagrangian energy $\Gamma(E_L) = 0$ along the classical Lotka–Volterra
vector field (`main.tex:718`). -/
theorem classicalLV_energy_conserved (A C K M : ℝ) (u : posQuad2D) :
    (genLVVectorField A 0 C K M 0).applyFn (classicalLVEnergy A C K M) u = 0 := by
  have hx0 := posQuad2D_x_ne_zero u
  have hy0 := posQuad2D_y_ne_zero u
  have hd_E := ((((fd_log_x u).const_mul K).add
    ((xProj.hasFDerivAt (x := u.1)).const_mul M)).sub
    ((fd_log_y u).const_mul A)).sub ((yProj.hasFDerivAt (x := u.1)).const_mul C)
  have hdt : dtPartOn (classicalLVEnergy A C K M) u = 0 := by
    rw [dtPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hd_E]; simp
  have hdx : dxPartOn (classicalLVEnergy A C K M) u = K / u.1.2.1 + M := by
    rw [dxPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hd_E]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, xProj_eX, yProj_eX,
      mul_one, mul_zero, sub_zero]
    ring
  have hdy : dyPartOn (classicalLVEnergy A C K M) u = -A / u.1.2.2 - C := by
    rw [dyPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hd_E]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, xProj_eY, yProj_eY,
      mul_one, mul_zero, zero_add, zero_sub]
    ring
  rw [VectorField3D.applyFn_apply]
  simp only [genLVVectorField, hdt, hdx, hdy]
  field_simp [hx0, hy0]; ring

/-- Canonical conjugate momentum $\tilde{p} = -m_x = (\log y)/x$ for the classical
Lotka–Volterra system (`main.tex:721`). -/
def classicalLVP (u : posQuad2D) : ℝ :=
  Real.log u.1.2.2 / u.1.2.1

/-- Canonical Hamiltonian $\tilde{H}(\tilde{q}, \tilde{p}) =
-K\log\tilde{q} - M\tilde{q} + A\tilde{p}\tilde{q} + C e^{\tilde{p}\tilde{q}}$
for the classical Lotka–Volterra system (`main.tex:722`). -/
def classicalLVHamiltonian (A C K M q p : ℝ) : ℝ :=
  -K * Real.log q - M * q + A * p * q + C * Real.exp (p * q)

/-- Hamiltonian recovery for the classical Lotka–Volterra system with $\tilde{q} = x$,
$\tilde{p} = (\log y)/x$: $\tilde{H}(x, (\log y)/x) = H(t, x, y)$,
$\partial_{\tilde{p}}\tilde{H} = x(A + Cy)$,
and $-\partial_{\tilde{q}}\tilde{H} = \Gamma(\tilde{p})$ (`main.tex:721–722`). -/
theorem classicalLV_hamiltonian_recovery (A C K M : ℝ) (u : posQuad2D) :
    classicalLVHamiltonian A C K M u.1.2.1 (classicalLVP u) =
        (classicalLVLagrangian A C K M).H u ∧
      deriv (fun p ↦ classicalLVHamiltonian A C K M u.1.2.1 p) (classicalLVP u) =
        (genLVVectorField A 0 C K M 0).vx u ∧
      -deriv (fun q ↦ classicalLVHamiltonian A C K M q (classicalLVP u)) u.1.2.1 =
        (genLVVectorField A 0 C K M 0).applyFn classicalLVP u := by
  have hx0 := posQuad2D_x_ne_zero u
  have hy := posQuad2D_y_pos u
  have hy0 := hy.ne'
  have hpq : classicalLVP u * u.1.2.1 = Real.log u.1.2.2 := div_mul_cancel₀ _ hx0
  have hexp_pq : Real.exp (classicalLVP u * u.1.2.1) = u.1.2.2 := by rw [hpq, Real.exp_log hy]
  refine ⟨?_, ?_, ?_⟩
  · simp only [classicalLVHamiltonian, classicalLVLagrangian, mul_assoc, hpq, Real.exp_log hy]
  · have hd_p : HasDerivAt (fun p ↦ classicalLVHamiltonian A C K M u.1.2.1 p)
        (0 - 0 + A * 1 * u.1.2.1 + C * (Real.exp (classicalLVP u * u.1.2.1) * (1 * u.1.2.1)))
        (classicalLVP u) := by
      unfold classicalLVHamiltonian
      exact (((hasDerivAt_const _ _).sub (hasDerivAt_const _ _)).add
        (((hasDerivAt_id (classicalLVP u)).const_mul A).mul_const u.1.2.1)).add
        ((((hasDerivAt_id (classicalLVP u)).mul_const u.1.2.1).exp).const_mul C)
    rw [hd_p.deriv, hexp_pq]; simp only [genLVVectorField]; ring
  · have hd_q : HasDerivAt (fun q ↦ classicalLVHamiltonian A C K M q (classicalLVP u))
        (-K * u.1.2.1⁻¹ - M * 1 + A * classicalLVP u * 1 +
          C * (Real.exp (classicalLVP u * u.1.2.1) * (classicalLVP u * 1)))
        u.1.2.1 := by
      unfold classicalLVHamiltonian
      exact ((((Real.hasDerivAt_log hx0).const_mul (-K)).sub
        ((hasDerivAt_id u.1.2.1).const_mul M)).add
        ((hasDerivAt_id u.1.2.1).const_mul (A * classicalLVP u))).add
        ((((hasDerivAt_id u.1.2.1).const_mul (classicalLVP u)).exp).const_mul C)
    have hd_P := (fd_log_y u).mul (fd_inv_x u)
    have hdt_P : dtPartOn classicalLVP u = 0 := by
      rw [dtPartOn_eq_of_hasFDerivAt (fun w _ ↦ div_eq_mul_inv _ _) hd_P]; simp
    have hdx_P : dxPartOn classicalLVP u = -Real.log u.1.2.2 / u.1.2.1 ^ 2 := by
      rw [dxPartOn_eq_of_hasFDerivAt (fun w _ ↦ div_eq_mul_inv _ _) hd_P]
      simp only [add_apply, smul_apply, smul_eq_mul, xProj_eX, yProj_eX, mul_one]
      ring
    have hdy_P : dyPartOn classicalLVP u = 1 / (u.1.2.2 * u.1.2.1) := by
      rw [dyPartOn_eq_of_hasFDerivAt (fun w _ ↦ div_eq_mul_inv _ _) hd_P]
      simp only [add_apply, smul_apply, smul_eq_mul, xProj_eY, yProj_eY, mul_one]
      ring
    rw [hd_q.deriv, hexp_pq, VectorField3D.applyFn_apply]
    simp only [genLVVectorField, classicalLVP, hdt_P, hdx_P, hdy_P]
    field_simp [hx0, hy0]; ring

/-! ### 3. Host–Parasite Model (`(\ref{logLV})`, `main.tex:726–761`) -/

/-- Host–parasite vector field
$\Gamma = \partial_t + x(A - By)\partial_x + y\left(C - D\frac{y}{x}\right)\partial_y$
on $x > 0,\, y > 0$ (`main.tex:729–736`). -/
def hostParasiteVectorField (A B C D : ℝ) : VectorField3D posQuad2D where
  vt _ := 1
  vx u := u.1.2.1 * (A - B * u.1.2.2)
  vy u := u.1.2.2 * (C - D * (u.1.2.2 / u.1.2.1))
  vt_smooth := contMDiff_const
  vx_smooth := md_x.mul (contMDiff_const.sub (contMDiff_const.mul md_y))
  vy_smooth := fun u ↦ (md_y u).mul ((contMDiff_const u).sub
    ((contMDiff_const u).mul ((md_y u).div₀ (md_x u) (posQuad2D_x_ne_zero u))))

/-- Jacobi multiplier $\mu(t, x, y) = \frac{e^{Ct}}{x y^2}$ for the host–parasite system
(`main.tex:745`). -/
def hostParasiteMultiplier (C : ℝ) (u : posQuad2D) : ℝ :=
  Real.exp (C * u.1.1) / (u.1.2.1 * u.1.2.2 ^ 2)

lemma hostParasiteMultiplier_ne_zero (C : ℝ) (u : posQuad2D) :
    hostParasiteMultiplier C u ≠ 0 :=
  div_ne_zero (Real.exp_ne_zero _)
    (mul_ne_zero (posQuad2D_x_ne_zero u) (pow_ne_zero 2 (posQuad2D_y_ne_zero u)))

private lemma hostParasiteMultiplier_smooth (C : ℝ) :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (hostParasiteMultiplier C) := fun u ↦
  ((Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul md_t)) u).div₀
    ((md_x.mul (md_y.pow 2)) u)
    (mul_ne_zero (posQuad2D_x_ne_zero u) (pow_ne_zero 2 (posQuad2D_y_ne_zero u)))

/-- $\mu = \frac{e^{Ct}}{xy^2}$ solves the Jacobi multiplier PDE
$\partial_t\mu + \partial_x(\mu X) + \partial_y(\mu Y) = 0$ for `hostParasiteVectorField`
(`main.tex:740–745`). -/
theorem hostParasiteMultiplier_jacobiPDE (A B C D : ℝ) (u : posQuad2D) :
    let V := hostParasiteVectorField A B C D
    dtPartOn (hostParasiteMultiplier C) u +
      dxPartOn (fun w ↦ hostParasiteMultiplier C w * V.vx w) u +
      dyPartOn (fun w ↦ hostParasiteMultiplier C w * V.vy w) u = 0 := by
  dsimp only
  have hx0 := posQuad2D_x_ne_zero u
  have hy0 := posQuad2D_y_ne_zero u
  have hd_mu := ((fd_exp_t u C).mul (fd_inv_x u)).mul ((fd_inv_y u).mul (fd_inv_y u))
  have hmul : ∀ w : SpaceTime2D,
      Real.exp (C * w.1) / (w.2.1 * w.2.2 ^ 2) =
        Real.exp (C * w.1) * w.2.1⁻¹ * (w.2.2⁻¹ * w.2.2⁻¹) := fun w ↦ by ring
  have hdt : dtPartOn (hostParasiteMultiplier C) u =
      C * Real.exp (C * u.1.1) / (u.1.2.1 * u.1.2.2 ^ 2) := by
    rw [dtPartOn_eq_of_hasFDerivAt (fun w _ ↦ hmul w) hd_mu]
    simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul,
      tProj_eT, xProj_eT, yProj_eT, mul_one, mul_zero]
    ring
  have hd_X := (xProj.hasFDerivAt (x := u.1)).mul
    ((hasFDerivAt_const A u.1).sub ((yProj.hasFDerivAt (x := u.1)).const_mul B))
  have hdx : dxPartOn (fun w ↦ hostParasiteMultiplier C w *
      (hostParasiteVectorField A B C D).vx w) u = 0 := by
    rw [dxPartOn_eq_of_hasFDerivAt
      (fun w _ ↦ by
        simp only [hostParasiteMultiplier, hostParasiteVectorField, Pi.mul_apply, hmul]; rfl)
      (hd_mu.mul hd_X)]
    simp only [Pi.mul_apply, Pi.sub_apply, add_apply, sub_apply, smul_apply, zero_apply,
      smul_eq_mul, tProj_eX, xProj_eX, yProj_eX, xProj_u, yProj_u, mul_zero, add_zero]
    field_simp [hx0, hy0]; ring
  have hd_Y := (yProj.hasFDerivAt (x := u.1)).mul ((hasFDerivAt_const C u.1).sub
    (((yProj.hasFDerivAt (x := u.1)).mul (fd_inv_x u)).const_mul D))
  have hdy : dyPartOn (fun w ↦ hostParasiteMultiplier C w *
      (hostParasiteVectorField A B C D).vy w) u =
      -(C * Real.exp (C * u.1.1) / (u.1.2.1 * u.1.2.2 ^ 2)) := by
    rw [dyPartOn_eq_of_hasFDerivAt
      (fun w _ ↦ by
        simp only [hostParasiteMultiplier, hostParasiteVectorField, Pi.mul_apply, hmul,
          div_eq_mul_inv]; rfl)
      (hd_mu.mul hd_Y)]
    simp only [Pi.mul_apply, Pi.sub_apply, add_apply, sub_apply, smul_apply, zero_apply,
      smul_eq_mul, tProj_eY, xProj_eY, yProj_eY, yProj_u, mul_zero, add_zero]
    field_simp [hx0, hy0]; ring
  rw [hdt, hdx, hdy]; ring

/-- The host–parasite multiplier $\mu(t, x, y) = \frac{e^{Ct}}{xy^2}$ is a Jacobi multiplier
for `hostParasiteVectorField A B C D` (`main.tex:740–745`). -/
theorem hostParasiteMultiplier_isJacobiMultiplier (A B C D : ℝ) :
    IsJacobiMultiplier (hostParasiteVectorField A B C D) (hostParasiteMultiplier C) :=
  (isJacobiMultiplier_iff_dtPartOn_add_div_eq_zero (hostParasiteVectorField A B C D)
    (fun _ ↦ rfl) (hostParasiteMultiplier C) (hostParasiteMultiplier_smooth C)
    (hostParasiteMultiplier_ne_zero C)).mpr (hostParasiteMultiplier_jacobiPDE A B C D)

/-- Affine Lagrangian for the host–parasite model on $x > 0,\, y > 0$ (`main.tex:749–753`):
$m_x = \frac{e^{Ct}}{xy}$, $m_y = 0$,
$H = -e^{Ct}\left(\frac{D}{x} + \frac{A}{y} + B\log y\right)$. -/
def hostParasiteLagrangian (A B C D : ℝ) : AffineLagrangian2D posQuad2D where
  mx u := Real.exp (C * u.1.1) / (u.1.2.1 * u.1.2.2)
  my _ := 0
  H u := -Real.exp (C * u.1.1) *
    (D / u.1.2.1 + A / u.1.2.2 + B * Real.log u.1.2.2)
  mx_smooth := fun u ↦
    ((Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul md_t)) u).div₀
      ((md_x.mul md_y) u) (mul_ne_zero (posQuad2D_x_ne_zero u) (posQuad2D_y_ne_zero u))
  my_smooth := contMDiff_const
  H_smooth := fun u ↦
    ((Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul md_t)).neg u).mul
      ((((contMDiff_const u).div₀ (md_x u) (posQuad2D_x_ne_zero u)).add
        ((contMDiff_const u).div₀ (md_y u) (posQuad2D_y_ne_zero u))).add
        ((contMDiff_const.mul md_log_y) u))

private lemma hostParasiteLagrangian_coord_mu (A B C D : ℝ) (u : posQuad2D) :
    dxPartOn (hostParasiteLagrangian A B C D).my u -
      dyPartOn (hostParasiteLagrangian A B C D).mx u = hostParasiteMultiplier C u := by
  have hx0 := posQuad2D_x_ne_zero u
  have hy0 := posQuad2D_y_ne_zero u
  have hmy : dxPartOn (hostParasiteLagrangian A B C D).my u = 0 := by
    rw [dxPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) (hasFDerivAt_const (0 : ℝ) u.1)]; simp
  have hd_mx := ((fd_exp_t u C).mul (fd_inv_x u)).mul (fd_inv_y u)
  have hmx : dyPartOn (hostParasiteLagrangian A B C D).mx u = -hostParasiteMultiplier C u := by
    rw [dyPartOn_eq_of_hasFDerivAt
      (fun w _ ↦ by simp only [hostParasiteLagrangian, Pi.mul_apply, div_eq_mul_inv,
        mul_inv, mul_assoc]) hd_mx]
    simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul, tProj_eY, xProj_eY, yProj_eY,
      mul_one, mul_zero, add_zero, hostParasiteMultiplier]
    field_simp [hx0, hy0]
  rw [hmy, hmx]; ring

theorem hostParasiteLagrangian_isRegular (A B C D : ℝ) :
    (hostParasiteLagrangian A B C D).IsRegular :=
  isRegular_of_coord_mu_ne_zero _ fun u ↦ by
    rw [hostParasiteLagrangian_coord_mu]
    exact hostParasiteMultiplier_ne_zero C u

/-- Equivalence between the Euler–Lagrange equations of `hostParasiteLagrangian` and the
host–parasite equations $\dot{x} = x(A - By)$, $\dot{y} = y(C - D y/x)$ (`main.tex:729–753`). -/
theorem hostParasiteLagrangian_eulerLagrange_iff (A B C D : ℝ) (u : posQuad2D) (vx vy : ℝ) :
    (hostParasiteLagrangian A B C D).EulerLagrangeEqAt u vx vy ↔
      vx = u.1.2.1 * (A - B * u.1.2.2) ∧ vy = u.1.2.2 * (C - D * (u.1.2.2 / u.1.2.1)) := by
  have hx0 := posQuad2D_x_ne_zero u
  have hy0 := posQuad2D_y_ne_zero u
  have hd_mx := ((fd_exp_t u C).mul (fd_inv_x u)).mul (fd_inv_y u)
  have hd_H := (fd_exp_t u C).neg.mul
    ((((fd_inv_x u).const_mul D).add ((fd_inv_y u).const_mul A)).add
      ((fd_log_y u).const_mul B))
  have hwx : dtPartOn (hostParasiteLagrangian A B C D).mx u -
      dxPartOn (hostParasiteLagrangian A B C D).H u =
      hostParasiteMultiplier C u * (u.1.2.2 * (C - D * (u.1.2.2 / u.1.2.1))) := by
    have hdt : dtPartOn (hostParasiteLagrangian A B C D).mx u =
        C * Real.exp (C * u.1.1) / (u.1.2.1 * u.1.2.2) := by
      rw [dtPartOn_eq_of_hasFDerivAt
        (fun w _ ↦ by simp only [hostParasiteLagrangian, Pi.mul_apply, div_eq_mul_inv,
          mul_inv, mul_assoc]) hd_mx]
      simp only [add_apply, smul_apply, smul_eq_mul, tProj_eT, xProj_eT, yProj_eT,
        mul_one, mul_zero]
      ring
    have hdx : dxPartOn (hostParasiteLagrangian A B C D).H u =
        D * Real.exp (C * u.1.1) / u.1.2.1 ^ 2 := by
      rw [dxPartOn_eq_of_hasFDerivAt
        (fun w _ ↦ by simp only [hostParasiteLagrangian, Pi.mul_apply, Pi.add_apply,
          Pi.neg_apply, div_eq_mul_inv]) hd_H]
      simp only [Pi.add_apply, Pi.neg_apply, add_apply, neg_apply, smul_apply, smul_eq_mul,
        tProj_eX, xProj_eX, yProj_eX, mul_one, mul_zero, add_zero]
      field_simp [hx0]; ring
    rw [hdt, hdx]
    simp only [hostParasiteMultiplier]; field_simp [hx0, hy0]
  have hwy : dtPartOn (hostParasiteLagrangian A B C D).my u -
      dyPartOn (hostParasiteLagrangian A B C D).H u =
      -hostParasiteMultiplier C u * (u.1.2.1 * (A - B * u.1.2.2)) := by
    have hdt : dtPartOn (hostParasiteLagrangian A B C D).my u = 0 := by
      rw [dtPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) (hasFDerivAt_const (0 : ℝ) u.1)]; simp
    have hdy : dyPartOn (hostParasiteLagrangian A B C D).H u =
        Real.exp (C * u.1.1) * (A / u.1.2.2 ^ 2 - B / u.1.2.2) := by
      rw [dyPartOn_eq_of_hasFDerivAt
        (fun w _ ↦ by simp only [hostParasiteLagrangian, Pi.mul_apply, Pi.add_apply,
          Pi.neg_apply, div_eq_mul_inv]) hd_H]
      simp only [Pi.add_apply, Pi.neg_apply, add_apply, neg_apply, smul_apply, smul_eq_mul,
        tProj_eY, xProj_eY, yProj_eY, mul_one, mul_zero, zero_add]
      field_simp [hy0]; ring
    rw [hdt, hdy]
    simp only [hostParasiteMultiplier]; field_simp [hx0, hy0]; ring
  rw [eulerLagrangeEqAt_iff_coords, hostParasiteLagrangian_coord_mu, hwx, hwy]
  have hmu0 := hostParasiteMultiplier_ne_zero C u
  constructor
  · rintro ⟨he1, he2⟩
    exact ⟨mul_left_cancel₀ (neg_ne_zero.mpr hmu0) (by simpa [neg_mul] using he2),
      mul_left_cancel₀ hmu0 he1⟩
  · rintro ⟨hvx, hvy⟩; rw [hvx, hvy]; exact ⟨rfl, by ring⟩

/-- Canonical conjugate momentum $p = -m_x = -\frac{e^{Ct}}{xy}$ for the host–parasite model
(`main.tex:757`). -/
def hostParasiteP (C : ℝ) (u : posQuad2D) : ℝ :=
  -(Real.exp (C * u.1.1) / (u.1.2.1 * u.1.2.2))

/-- Time-dependent Hamiltonian $\tilde{H}(t, q, p) =
e^{Ct}\left(-\frac{D}{q} + A e^{-Ct} pq - BCt + B\log|pq|\right)$ for the host–parasite model
(`main.tex:759`). -/
def hostParasiteHamiltonian (A B C D t q p : ℝ) : ℝ :=
  Real.exp (C * t) *
    (-D / q + A * Real.exp (-C * t) * p * q - B * C * t + B * Real.log |p * q|)

private lemma hasDerivAt_log_abs_mul_right (c x₀ : ℝ) (hxc : x₀ * c < 0) :
    HasDerivAt (fun x ↦ Real.log |x * c|) ((x₀ * c)⁻¹ * (1 * c)) x₀ := by
  have h1 : HasDerivAt (fun x ↦ Real.log (-(x * c))) (-(1 * c) / -(x₀ * c)) x₀ := by
    simpa [id] using (((hasDerivAt_id x₀).mul_const c).neg).log (neg_ne_zero.mpr hxc.ne)
  have heq : (fun x ↦ Real.log |x * c|) =ᶠ[𝓝 x₀] (fun x ↦ Real.log (-(x * c))) := by
    have hcont : Continuous (fun x : ℝ ↦ x * c) := continuous_id.mul continuous_const
    filter_upwards [hcont.continuousAt.eventually (Iio_mem_nhds hxc)] with x hx
    rw [abs_of_neg hx]
  refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
  have hx0 : x₀ ≠ 0 := left_ne_zero_of_mul (ne_of_lt hxc)
  have hc0 : c ≠ 0 := right_ne_zero_of_mul (ne_of_lt hxc)
  field_simp [hx0, hc0]

private lemma hasDerivAt_log_abs_mul_left (c x₀ : ℝ) (hcx : c * x₀ < 0) :
    HasDerivAt (fun x ↦ Real.log |c * x|) ((c * x₀)⁻¹ * (c * 1)) x₀ := by
  have h1 : HasDerivAt (fun x ↦ Real.log (-(c * x))) (-(c * 1) / -(c * x₀)) x₀ := by
    simpa [id] using (((hasDerivAt_id x₀).const_mul c).neg).log (neg_ne_zero.mpr hcx.ne)
  have heq : (fun x ↦ Real.log |c * x|) =ᶠ[𝓝 x₀] (fun x ↦ Real.log (-(c * x))) := by
    have hcont : Continuous (fun x : ℝ ↦ c * x) := continuous_const.mul continuous_id
    filter_upwards [hcont.continuousAt.eventually (Iio_mem_nhds hcx)] with x hx
    rw [abs_of_neg hx]
  refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
  have hc0 : c ≠ 0 := left_ne_zero_of_mul (ne_of_lt hcx)
  have hx0 : x₀ ≠ 0 := right_ne_zero_of_mul (ne_of_lt hcx)
  field_simp [hc0, hx0]

/-- Hamiltonian recovery for the host–parasite model with $q = x$, $p = -m_x = -e^{Ct}/(xy)$
(where $pq = -e^{Ct}/y < 0$): $\tilde{H}(t, x, -e^{Ct}/(xy)) = H(t, x, y)$,
$\partial_p\tilde{H} = x(A - By)$, and $-\partial_q\tilde{H} = \Gamma(p)$ (`main.tex:757–761`). -/
theorem hostParasite_hamiltonian_recovery (A B C D : ℝ) (u : posQuad2D) :
    hostParasiteHamiltonian A B C D u.1.1 u.1.2.1 (hostParasiteP C u) =
        (hostParasiteLagrangian A B C D).H u ∧
      deriv (fun p ↦ hostParasiteHamiltonian A B C D u.1.1 u.1.2.1 p) (hostParasiteP C u) =
        (hostParasiteVectorField A B C D).vx u ∧
      -deriv (fun q ↦ hostParasiteHamiltonian A B C D u.1.1 q (hostParasiteP C u)) u.1.2.1 =
        (hostParasiteVectorField A B C D).applyFn (hostParasiteP C) u := by
  have hy := posQuad2D_y_pos u
  have hx0 := posQuad2D_x_ne_zero u
  have hy0 := hy.ne'
  have hpq : hostParasiteP C u * u.1.2.1 = -(Real.exp (C * u.1.1) / u.1.2.2) := by
    simp only [hostParasiteP]; field_simp [hx0, hy0]
  have hpq_neg : hostParasiteP C u * u.1.2.1 < 0 := by
    rw [hpq]; exact neg_lt_zero.mpr (div_pos (Real.exp_pos _) hy)
  have hexp_cancel : Real.exp (-C * u.1.1) * Real.exp (C * u.1.1) = 1 := by
    rw [← Real.exp_add]; simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [hostParasiteHamiltonian, hostParasiteLagrangian, mul_assoc, hpq]
    rw [abs_of_neg (neg_lt_zero.mpr (div_pos (Real.exp_pos _) hy)), neg_neg,
      Real.log_div (Real.exp_ne_zero _) hy0, Real.log_exp]
    have hterm : A * (Real.exp (-C * u.1.1) * -(Real.exp (C * u.1.1) / u.1.2.2)) =
        -A / u.1.2.2 := by
      calc
        A * (Real.exp (-C * u.1.1) * -(Real.exp (C * u.1.1) / u.1.2.2))
          = -(A * (Real.exp (-C * u.1.1) * Real.exp (C * u.1.1)) / u.1.2.2) := by ring
        _ = -A / u.1.2.2 := by rw [hexp_cancel]; ring
    rw [hterm]; ring
  · have hd_p : HasDerivAt
        (fun p ↦ hostParasiteHamiltonian A B C D u.1.1 u.1.2.1 p)
        (Real.exp (C * u.1.1) * (0 + A * Real.exp (-C * u.1.1) * 1 * u.1.2.1 - 0 +
          B * ((hostParasiteP C u * u.1.2.1)⁻¹ * (1 * u.1.2.1))))
        (hostParasiteP C u) := by
      unfold hostParasiteHamiltonian
      exact (((((hasDerivAt_const _ _).add
        (((hasDerivAt_id (hostParasiteP C u)).const_mul
          (A * Real.exp (-C * u.1.1))).mul_const u.1.2.1)).sub
        (hasDerivAt_const _ _)).add
        ((hasDerivAt_log_abs_mul_right u.1.2.1 (hostParasiteP C u) hpq_neg).const_mul B)).const_mul
          (Real.exp (C * u.1.1)))
    rw [hd_p.deriv]; simp only [hostParasiteVectorField, hostParasiteP]
    calc
      Real.exp (C * u.1.1) *
          (0 + A * Real.exp (-C * u.1.1) * 1 * u.1.2.1 - 0 +
            B * ((-(Real.exp (C * u.1.1) / (u.1.2.1 * u.1.2.2)) * u.1.2.1)⁻¹ *
              (1 * u.1.2.1)))
        = A * (Real.exp (-C * u.1.1) * Real.exp (C * u.1.1)) * u.1.2.1 -
            B * u.1.2.1 * u.1.2.2 := by field_simp [hx0, hy0, Real.exp_ne_zero _]; ring
      _ = u.1.2.1 * (A - B * u.1.2.2) := by rw [hexp_cancel]; ring
  · have hd_q : HasDerivAt
        (fun q ↦ hostParasiteHamiltonian A B C D u.1.1 q (hostParasiteP C u))
        (Real.exp (C * u.1.1) * (-D * (-1 / u.1.2.1 ^ 2) +
          A * Real.exp (-C * u.1.1) * hostParasiteP C u * 1 - 0 +
          B * ((hostParasiteP C u * u.1.2.1)⁻¹ * (hostParasiteP C u * 1))))
        u.1.2.1 := by
      convert ((((((hasDerivAt_inv hx0).const_mul (-D)).add
        ((hasDerivAt_id u.1.2.1).const_mul
          (A * Real.exp (-C * u.1.1) * hostParasiteP C u))).sub
        (hasDerivAt_const u.1.2.1 (B * C * u.1.1))).add
        ((hasDerivAt_log_abs_mul_left (hostParasiteP C u) u.1.2.1 hpq_neg).const_mul
          B)).const_mul (Real.exp (C * u.1.1))) using 1
      · funext q; simp [hostParasiteHamiltonian, div_eq_mul_inv]
      · ring
    have hd_P := (((fd_exp_t u C).mul (fd_inv_x u)).mul (fd_inv_y u)).neg
    have hdt_P : dtPartOn (hostParasiteP C) u =
        -(C * Real.exp (C * u.1.1) / (u.1.2.1 * u.1.2.2)) := by
      rw [dtPartOn_eq_of_hasFDerivAt
        (fun w _ ↦ by simp only [hostParasiteP, Pi.neg_apply, Pi.mul_apply, div_eq_mul_inv,
          mul_inv, mul_assoc]) hd_P]
      simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, tProj_eT, xProj_eT, yProj_eT,
        mul_one, mul_zero]
      ring
    have hdx_P : dxPartOn (hostParasiteP C) u =
        Real.exp (C * u.1.1) / (u.1.2.1 ^ 2 * u.1.2.2) := by
      rw [dxPartOn_eq_of_hasFDerivAt
        (fun w _ ↦ by simp only [hostParasiteP, Pi.neg_apply, Pi.mul_apply, div_eq_mul_inv,
          mul_inv, mul_assoc]) hd_P]
      simp only [Pi.mul_apply, neg_apply, add_apply, smul_apply, smul_eq_mul,
        tProj_eX, xProj_eX, yProj_eX, mul_one, mul_zero, add_zero]
      field_simp [hx0, hy0]; ring
    have hdy_P : dyPartOn (hostParasiteP C) u =
        Real.exp (C * u.1.1) / (u.1.2.1 * u.1.2.2 ^ 2) := by
      rw [dyPartOn_eq_of_hasFDerivAt
        (fun w _ ↦ by simp only [hostParasiteP, Pi.neg_apply, Pi.mul_apply, div_eq_mul_inv,
          mul_inv, mul_assoc]) hd_P]
      simp only [Pi.mul_apply, neg_apply, add_apply, smul_apply, smul_eq_mul,
        tProj_eY, xProj_eY, yProj_eY, mul_one, mul_zero, zero_add]
      field_simp [hx0, hy0]; ring
    rw [hd_q.deriv, VectorField3D.applyFn_apply]
    simp only [hostParasiteVectorField, hostParasiteP, hdt_P, hdx_P, hdy_P]
    have h1 : -(Real.exp (C * u.1.1) * (-D * (-1 / u.1.2.1 ^ 2) +
        A * Real.exp (-C * u.1.1) * -(Real.exp (C * u.1.1) / (u.1.2.1 * u.1.2.2)) * 1 - 0 +
        B * ((-(Real.exp (C * u.1.1) / (u.1.2.1 * u.1.2.2)) * u.1.2.1)⁻¹ *
          (-(Real.exp (C * u.1.1) / (u.1.2.1 * u.1.2.2)) * 1)))) =
        -D * Real.exp (C * u.1.1) / u.1.2.1 ^ 2 +
          A * (Real.exp (-C * u.1.1) * Real.exp (C * u.1.1)) * Real.exp (C * u.1.1) /
            (u.1.2.1 * u.1.2.2) -
          B * Real.exp (C * u.1.1) / u.1.2.1 := by
      field_simp [hx0, hy0, Real.exp_ne_zero _]; ring
    rw [h1, hexp_cancel]; field_simp [hx0, hy0]; ring

end Papers.arxiv_2211_14264
