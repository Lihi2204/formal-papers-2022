module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Zougheib, Toufic El Arwadi, Mohammad
   El-Hindi, "Energy decay analysis for Porous elastic system with microtemperature : A second
   spectrum approach", arXiv:2205.04337, https://arxiv.org/abs/2205.04337. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_04337.DAE
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Finite-Dimensional Faedo–Galerkin Approximation `(W2.2)–(W2.8)`

This module formalizes the finite-dimensional Faedo–Galerkin approximation of `(1.1)–(1.5)` on the
Dirichlet sine-mode span `galerkinSubspace P m` (`arXiv:2205.04337v1`, Section 2, `(W2.2)–(W2.8)`)
under standard Lean axioms: discrete porosity and thermal-inertia solvers (`galerkinPhiL`,
`galerkinAccelL`, `galerkinTempRateL`), the linear ODE trajectory `galerkinState`, exact
discrete variational equations `galerkin_eq1`–`galerkin_eq3`, and the a priori energy identity
`galerkin_energy_identity`.

## Main declarations
- `GalerkinVec`, `GalerkinTriple`, `galerkinSubspace`, `galerkinEvalL`, `galerkinProjL`,
  `galerkinNegLapL`: finite-dimensional Dirichlet sine approximation spaces and projections.
- `galerkinPhiL`, `galerkinAccelL`, `galerkinTempRateL`, `galerkinGeneratorL`,
  `galerkinState`, `galerkinPhaseTrajectory`: Faedo–Galerkin ODE system `(W2.3)–(W2.6)`.
- `galerkin_eq1`, `galerkin_eq2`, `galerkin_eq3`, `hasDerivAt_galerkin_energy`,
  `galerkin_energy_identity`: discrete equations and energy dissipation `(W2.7)–(W2.8)`.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Interval

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private def innerCompL {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : E →L[ℝ] H) (T : F →L[ℝ] H) : E →L[ℝ] F →L[ℝ] ℝ :=
  ((((innerSL ℝ).comp S).flip).comp T).flip

@[simp] private theorem innerCompL_apply {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : E →L[ℝ] H) (T : F →L[ℝ] H) (e : E) (f : F) :
    innerCompL S T e f = ⟪S e, T f⟫_ℝ := by simp [innerCompL]

private theorem hasDerivAt_energy_of_hasDerivAt (P : PorousCoefficients)
    {V : ℝ → PhaseSpaceH P.l} {V' : PhaseSpaceH P.l} {t : ℝ} (hdV : HasDerivAt V V' t) :
    HasDerivAt (fun s ↦ energy P (V s)) (phaseEnergyInner P V' (V t)) t := by
  have heq : (fun s ↦ energy P (V s)) = fun s ↦ (1 / 2 : ℝ) * (
      ((P.ρ * ⟪h10ValL P.l (V s).2.1, h10ValL P.l (V s).2.1⟫_ℝ +
        P.μ * ⟪h10GradL P.l (V s).1, h10GradL P.l (V s).1⟫_ℝ) +
       (P.δ * ⟪h10GradL P.l (V s).2.2.2.1, h10GradL P.l (V s).2.2.2.1⟫_ℝ +
        P.ξ * ⟪h10ValL P.l (V s).2.2.2.1, h10ValL P.l (V s).2.2.2.1⟫_ℝ)) +
      (((P.J * P.ρ / P.b) * ⟪(V s).2.2.1, (V s).2.2.1⟫_ℝ +
        (P.J * P.μ / P.b) * ⟪h10GradL P.l (V s).2.1, h10GradL P.l (V s).2.1⟫_ℝ) +
       (P.α * ⟪(V s).2.2.2.2, (V s).2.2.2.2⟫_ℝ +
        2 * P.b * ⟪h10GradL P.l (V s).1, h10ValL P.l (V s).2.2.2.1⟫_ℝ))) := by
    ext s; rw [← energyQuadratic_eq_energy, energyQuadratic_def]
    simp only [real_inner_self_eq_norm_sq]; ring
  rw [heq]
  have hd_u := (h10GradL P.l).hasFDerivAt.comp_hasDerivAt t hdV.fst
  have hd_v0 := (h10ValL P.l).hasFDerivAt.comp_hasDerivAt t hdV.snd.fst
  have hd_v1 := (h10GradL P.l).hasFDerivAt.comp_hasDerivAt t hdV.snd.fst
  have hd_φ1 := (h10GradL P.l).hasFDerivAt.comp_hasDerivAt t hdV.snd.snd.snd.fst
  have hd_φ0 := (h10ValL P.l).hasFDerivAt.comp_hasDerivAt t hdV.snd.snd.snd.fst
  have hsq {f : ℝ → BeamL2 P.l} {f' : BeamL2 P.l} (hf : HasDerivAt f f' t) :
      HasDerivAt (fun s ↦ ⟪f s, f s⟫_ℝ) (2 * ⟪f', f t⟫_ℝ) t :=
    (HasDerivAt.inner ℝ hf hf).congr_deriv (by rw [real_inner_comm (f t) f', two_mul])
  refine ((((((hsq hd_v0).const_mul P.ρ).fun_add ((hsq hd_u).const_mul P.μ)).fun_add
      (((hsq hd_φ1).const_mul P.δ).fun_add ((hsq hd_φ0).const_mul P.ξ))).fun_add
    ((((hsq hdV.snd.snd.fst).const_mul (P.J * P.ρ / P.b)).fun_add
      ((hsq hd_v1).const_mul (P.J * P.μ / P.b))).fun_add
      (((hsq hdV.snd.snd.snd.snd).const_mul P.α).fun_add
        ((HasDerivAt.inner ℝ hd_u hd_φ0).const_mul (2 * P.b))))).const_mul
    (1 / 2 : ℝ)).congr_deriv ?_
  rw [phaseEnergyInner_def]; dsimp only [Function.comp_def]; ring

private theorem phaseEnergyInner_dissipation_eq (P : PorousCoefficients)
    {u v φ w z' φ_t : BeamH10 P.l} {z z_t w_t : BeamL2 P.l} (hz' : h10ValL P.l z' = z)
    (e1 : P.ρ * ⟪z, h10ValL P.l v⟫_ℝ + P.μ * ⟪h10GradL P.l u, h10GradL P.l v⟫_ℝ +
      P.b * ⟪h10ValL P.l φ, h10GradL P.l v⟫_ℝ = 0)
    (e2 : P.J * ⟪z, h10GradL P.l φ_t⟫_ℝ + P.δ * ⟪h10GradL P.l φ, h10GradL P.l φ_t⟫_ℝ +
      P.b * ⟪h10GradL P.l u, h10ValL P.l φ_t⟫_ℝ + P.ξ * ⟪h10ValL P.l φ, h10ValL P.l φ_t⟫_ℝ +
      P.d * ⟪h10GradL P.l w, h10ValL P.l φ_t⟫_ℝ = 0)
    (e3 : P.α * ⟪w_t, h10ValL P.l w⟫_ℝ + P.κ * ⟪h10GradL P.l w, h10GradL P.l w⟫_ℝ +
      P.d * ⟪h10GradL P.l φ_t, h10ValL P.l w⟫_ℝ + P.k * ⟪h10ValL P.l w, h10ValL P.l w⟫_ℝ = 0)
    (hJz : P.J * ⟪z, h10GradL P.l φ_t⟫_ℝ =
      (P.J * P.ρ / P.b) * ⟪z_t, z⟫_ℝ +
        (P.J * P.μ / P.b) * ⟪h10GradL P.l z', h10GradL P.l v⟫_ℝ) :
    phaseEnergyInner P (v, z', z_t, φ_t, w_t) (u, v, z, φ, h10ValL P.l w) =
      -P.κ * ‖h10GradL P.l w‖ ^ 2 - P.k * ‖h10ValL P.l w‖ ^ 2 := by
  rw [phaseEnergyInner_def]; dsimp only
  have hibp : ⟪h10GradL P.l w, h10ValL P.l φ_t⟫_ℝ = -⟪h10GradL P.l φ_t, h10ValL P.l w⟫_ℝ := by
    rw [real_inner_comm, inner_h10Val_h10Grad_eq_neg P.l_pos φ_t w, real_inner_comm]
  rw [← hz', real_inner_comm (h10GradL P.l v) (h10GradL P.l u),
    real_inner_comm (h10GradL P.l v) (h10ValL P.l φ)] at e1
  rw [hJz, hibp, real_inner_comm (h10GradL P.l φ_t) (h10GradL P.l φ),
    real_inner_comm (h10ValL P.l φ_t) (h10ValL P.l φ)] at e2
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e3
  linear_combination e1 + e2 + e3

/-! ### Finite-dimensional sine subspaces, projections, and solvers -/

/-- Coordinate space `ℝ^{m+1}` for `(m + 1)`-mode Faedo–Galerkin sine expansions. -/
abbrev GalerkinVec (m : ℕ) : Type := EuclideanSpace ℝ (Fin (m + 1))

/-- State tuple `(a, a_t, c)` in `(GalerkinVec m)³` for displacement, velocity, microtemperature. -/
abbrev GalerkinTriple (m : ℕ) : Type := GalerkinVec m × GalerkinVec m × GalerkinVec m

/-- Finite-dimensional Faedo–Galerkin subspace spanned by the first `m + 1` sine modes. -/
@[expose] def galerkinSubspace (P : PorousCoefficients) (m : ℕ) : Submodule ℝ (BeamH10 P.l) :=
  Submodule.span ℝ ((sineModeH10 P) '' Iic m)

/-- Continuous linear synthesis map `a ↦ ∑_{i=0}^m a_i η_i` into `H₀¹(0, l)`. -/
@[expose] def galerkinEvalL (P : PorousCoefficients) (m : ℕ) : GalerkinVec m →L[ℝ] BeamH10 P.l :=
  ∑ i : Fin (m + 1), (EuclideanSpace.proj i).smulRight (sineModeH10 P i.val)

theorem galerkinEvalL_apply (P : PorousCoefficients) (m : ℕ) (a : GalerkinVec m) :
    galerkinEvalL P m a = ∑ i : Fin (m + 1), a i • sineModeH10 P i.val := by simp [galerkinEvalL]

theorem galerkinEvalL_mem_subspace (P : PorousCoefficients) (m : ℕ) (a : GalerkinVec m) :
    galerkinEvalL P m a ∈ galerkinSubspace P m := by
  rw [galerkinEvalL_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i.val, Nat.le_of_lt_succ i.2, rfl⟩)

theorem range_galerkinEvalL (P : PorousCoefficients) (m : ℕ) :
    LinearMap.range (galerkinEvalL P m).toLinearMap = galerkinSubspace P m := by
  refine le_antisymm (by rintro _ ⟨a, rfl⟩; exact galerkinEvalL_mem_subspace P m a) ?_
  rw [galerkinSubspace, Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
  let i : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  refine ⟨EuclideanSpace.single i (1 : ℝ), ?_⟩
  change galerkinEvalL P m (EuclideanSpace.single i 1) = sineModeH10 P j
  rw [galerkinEvalL_apply, Finset.sum_eq_single i]
  · simp [i]
  · intro k _ hki; simp [hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem mem_galerkinSubspace_iff (P : PorousCoefficients) (m : ℕ) (u : BeamH10 P.l) :
    u ∈ galerkinSubspace P m ↔ ∃ a : GalerkinVec m, galerkinEvalL P m a = u := by
  rw [← range_galerkinEvalL P m]; rfl

theorem galerkinEvalL_val_injective (P : PorousCoefficients) (m : ℕ) :
    Function.Injective ((h10ValL P.l).comp (galerkinEvalL P m)) := by
  rw [injective_iff_map_eq_zero]; intro a ha; ext i
  have hin : ⟪h10ValL P.l (galerkinEvalL P m a), h20ValL P.l (sineModeH20 P i.val)⟫_ℝ = 0 := by
    rw [show h10ValL P.l (galerkinEvalL P m a) = 0 from ha, inner_zero_left]
  rw [galerkinEvalL_apply, map_sum, sum_inner, Finset.sum_eq_single i] at hin
  · rw [map_smul, sineModeH10_apply, ← h20ValL_apply, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq] at hin
    have hne : h20ValL P.l (sineModeH20 P i.val) ≠ 0 := fun h ↦
      sineModeH20_ne_zero P i.val (h20ValL_injective P.l (h.trans (map_zero _).symm))
    exact (mul_eq_zero.mp hin).resolve_right (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne'
  · intro k _ hki
    rw [map_smul, sineModeH10_apply, ← h20ValL_apply, inner_smul_left, RCLike.conj_to_real,
      inner_sineModeH20_eq_zero_of_ne P (Fin.val_ne_of_ne hki), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private def finDimRieszMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp B

private theorem finDimRieszMap_inj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) (hpos : ∀ x : E, x ≠ 0 → 0 < B x x) :
    Function.Injective (finDimRieszMap B).toLinearMap := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; by_contra hne
  have h0 : B x x = 0 := by
    rw [← InnerProductSpace.toDual_symm_apply]; change ⟪finDimRieszMap B x, x⟫_ℝ = 0
    rw [show finDimRieszMap B x = 0 from hx, inner_zero_left]
  exact (hpos x hne).ne' h0

private def finDimSolve {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) (hpos : ∀ x : E, x ≠ 0 → 0 < B x x) :
    StrongDual ℝ E →L[ℝ] E :=
  ((LinearEquiv.ofBijective (finDimRieszMap B).toLinearMap ⟨finDimRieszMap_inj B hpos,
    LinearMap.injective_iff_surjective.mp (finDimRieszMap_inj B hpos)⟩).toContinuousLinearEquiv)
      |>.symm.toContinuousLinearMap.comp (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap

private theorem finDimSolve_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) (hpos : ∀ x : E, x ≠ 0 → 0 < B x x)
    (f : StrongDual ℝ E) (y : E) : B (finDimSolve B hpos f) y = f y := by
  let e := (LinearEquiv.ofBijective (finDimRieszMap B).toLinearMap ⟨finDimRieszMap_inj B hpos,
    LinearMap.injective_iff_surjective.mp (finDimRieszMap_inj B hpos)⟩).toContinuousLinearEquiv
  have he : finDimRieszMap B (finDimSolve B hpos f) = (InnerProductSpace.toDual ℝ E).symm f :=
    e.apply_symm_apply _
  rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := y) (y := B (finDimSolve B hpos f))]
  change ⟪finDimRieszMap B (finDimSolve B hpos f), y⟫_ℝ = f y
  rw [he, InnerProductSpace.toDual_symm_apply]

/-- Continuous linear `L²(0, l)` evaluation map on Faedo–Galerkin coordinates `GalerkinVec m`. -/
abbrev galValL (P : PorousCoefficients) (m : ℕ) :
    GalerkinVec m →L[ℝ] BeamL2 P.l := (h10ValL P.l).comp (galerkinEvalL P m)

/-- Continuous linear `L²(0, l)` spatial derivative map on Faedo–Galerkin coordinates. -/
abbrev galGradL (P : PorousCoefficients) (m : ℕ) :
    GalerkinVec m →L[ℝ] BeamL2 P.l := (h10GradL P.l).comp (galerkinEvalL P m)

private theorem galValL_apply (P : PorousCoefficients) (m : ℕ) (a : GalerkinVec m) :
    galValL P m a = h10ValL P.l (galerkinEvalL P m a) := rfl

private theorem galGradL_apply (P : PorousCoefficients) (m : ℕ) (a : GalerkinVec m) :
    galGradL P m a = h10GradL P.l (galerkinEvalL P m a) := rfl

private theorem galerkinMass_pos (P : PorousCoefficients) (m : ℕ) (a : GalerkinVec m)
    (ha : a ≠ 0) : 0 < innerCompL (galValL P m) (galValL P m) a a := by
  rw [innerCompL_apply, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr fun h ↦
    ha (galerkinEvalL_val_injective P m (h.trans (map_zero _).symm)))

/-- `L²`-orthogonal projection from `L²(0, l)` into sine-mode coordinates `GalerkinVec m`. -/
def galerkinProjL (P : PorousCoefficients) (m : ℕ) : BeamL2 P.l →L[ℝ] GalerkinVec m :=
  (finDimSolve (innerCompL (galValL P m) (galValL P m)) (galerkinMass_pos P m)).comp
    (innerCompL (ContinuousLinearMap.id ℝ (BeamL2 P.l)) (galValL P m))

theorem inner_galerkinProjL (P : PorousCoefficients) (m : ℕ) (f : BeamL2 P.l) (v : GalerkinVec m) :
    ⟪h10ValL P.l (galerkinEvalL P m (galerkinProjL P m f)),
      h10ValL P.l (galerkinEvalL P m v)⟫_ℝ = ⟪f, h10ValL P.l (galerkinEvalL P m v)⟫_ℝ :=
  finDimSolve_spec (innerCompL (galValL P m) (galValL P m)) (galerkinMass_pos P m)
    (innerCompL (ContinuousLinearMap.id ℝ (BeamL2 P.l)) (galValL P m) f) v

/-- Discrete Dirichlet Laplacian `-Δ_m` on `GalerkinVec m`. -/
def galerkinNegLapL (P : PorousCoefficients) (m : ℕ) :
    GalerkinVec m →L[ℝ] GalerkinVec m :=
  (finDimSolve (innerCompL (galValL P m) (galValL P m)) (galerkinMass_pos P m)).comp
    (innerCompL (galGradL P m) (galGradL P m))

theorem inner_galerkinNegLapL (P : PorousCoefficients) (m : ℕ) (u v : GalerkinVec m) :
    ⟪h10ValL P.l (galerkinEvalL P m (galerkinNegLapL P m u)),
      h10ValL P.l (galerkinEvalL P m v)⟫_ℝ =
      ⟪h10GradL P.l (galerkinEvalL P m u), h10GradL P.l (galerkinEvalL P m v)⟫_ℝ :=
  finDimSolve_spec (innerCompL (galValL P m) (galValL P m)) (galerkinMass_pos P m)
    (innerCompL (galGradL P m) (galGradL P m) u) v

private def galerkinPhiBilin (P : PorousCoefficients) (m : ℕ) :
    GalerkinVec m →L[ℝ] GalerkinVec m →L[ℝ] ℝ :=
  let pGradV := (galValL P m).comp ((galerkinProjL P m).comp (galGradL P m))
  (P.J * P.b / P.ρ) • innerCompL pGradV pGradV + P.δ • innerCompL (galGradL P m) (galGradL P m) +
    P.ξ • innerCompL (galValL P m) (galValL P m)

private theorem galerkinPhiBilin_apply (P : PorousCoefficients) (m : ℕ) (φ a : GalerkinVec m) :
    galerkinPhiBilin P m φ a =
      (P.J * P.b / P.ρ) * ⟪galValL P m (galerkinProjL P m (galGradL P m φ)),
        galValL P m (galerkinProjL P m (galGradL P m a))⟫_ℝ +
      P.δ * ⟪galGradL P m φ, galGradL P m a⟫_ℝ + P.ξ * ⟪galValL P m φ, galValL P m a⟫_ℝ := by
  simp [galerkinPhiBilin]

private theorem galerkinPhiBilin_pos (P : PorousCoefficients) (m : ℕ) (φ : GalerkinVec m)
    (hφ : φ ≠ 0) : 0 < galerkinPhiBilin P m φ φ := by
  rw [galerkinPhiBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  have h1 := mul_nonneg (div_pos (mul_pos P.J_pos P.b_pos) P.ρ_pos).le
    (sq_nonneg ‖galValL P m (galerkinProjL P m (galGradL P m φ))‖)
  have h2 := mul_nonneg P.δ_pos.le (sq_nonneg ‖galGradL P m φ‖)
  have h3 : 0 < P.ξ * ‖galValL P m φ‖ ^ 2 := mul_pos P.ξ_pos (sq_pos_of_pos (norm_pos_iff.mpr
    fun h ↦ hφ (galerkinEvalL_val_injective P m (h.trans (map_zero _).symm))))
  linarith

/-- Discrete porosity solver `(u^m, w^m) ↦ φ^m` in `GalerkinVec m`. -/
def galerkinPhiL (P : PorousCoefficients) (m : ℕ) :
    (GalerkinVec m × GalerkinVec m) →L[ℝ] GalerkinVec m :=
  let p1 := ContinuousLinearMap.fst ℝ (GalerkinVec m) (GalerkinVec m)
  let p2 := ContinuousLinearMap.snd ℝ (GalerkinVec m) (GalerkinVec m)
  (finDimSolve (galerkinPhiBilin P m) (galerkinPhiBilin_pos P m)).comp
    ((P.J * P.μ / P.ρ) • innerCompL ((galValL P m).comp ((galerkinNegLapL P m).comp p1))
        (galGradL P m) -
      P.b • innerCompL ((galGradL P m).comp p1) (galValL P m) -
      P.d • innerCompL ((galGradL P m).comp p2) (galValL P m))

private theorem galerkinPhiL_spec (P : PorousCoefficients) (m : ℕ) (u w a : GalerkinVec m) :
    galerkinPhiBilin P m (galerkinPhiL P m (u, w)) a =
      (P.J * P.μ / P.ρ) * ⟪galValL P m (galerkinNegLapL P m u), galGradL P m a⟫_ℝ -
        P.b * ⟪galGradL P m u, galValL P m a⟫_ℝ - P.d * ⟪galGradL P m w, galValL P m a⟫_ℝ := by
  have h := finDimSolve_spec (galerkinPhiBilin P m) (galerkinPhiBilin_pos P m)
    (((P.J * P.μ / P.ρ) • innerCompL
        ((galValL P m).comp ((galerkinNegLapL P m).comp
          (ContinuousLinearMap.fst ℝ (GalerkinVec m) (GalerkinVec m)))) (galGradL P m) -
      P.b • innerCompL ((galGradL P m).comp
        (ContinuousLinearMap.fst ℝ (GalerkinVec m) (GalerkinVec m))) (galValL P m) -
      P.d • innerCompL ((galGradL P m).comp
        (ContinuousLinearMap.snd ℝ (GalerkinVec m) (GalerkinVec m))) (galValL P m)) (u, w)) a
  change galerkinPhiBilin P m (galerkinPhiL P m (u, w)) a = _ at h
  rw [h]; simp

/-- Displacement component `u^m ↦ galerkinPhiL P m (u^m, 0)`. -/
def galerkinPhiDispL (P : PorousCoefficients) (m : ℕ) :
    GalerkinVec m →L[ℝ] GalerkinVec m :=
  (galerkinPhiL P m).comp (ContinuousLinearMap.inl ℝ _ _)

theorem galerkinPhiDispL_apply (P : PorousCoefficients) (m : ℕ) (u : GalerkinVec m) :
    galerkinPhiDispL P m u = galerkinPhiL P m (u, 0) := by
  rw [galerkinPhiDispL]; rfl

/-- Microtemperature component `w^m ↦ galerkinPhiL P m (0, w^m)`. -/
def galerkinPhiTempL (P : PorousCoefficients) (m : ℕ) :
    GalerkinVec m →L[ℝ] GalerkinVec m :=
  (galerkinPhiL P m).comp (ContinuousLinearMap.inr ℝ _ _)

theorem galerkinPhiTempL_apply (P : PorousCoefficients) (m : ℕ) (w : GalerkinVec m) :
    galerkinPhiTempL P m w = galerkinPhiL P m (0, w) := by
  rw [galerkinPhiTempL]; rfl

theorem galerkinPhiL_eq_add (P : PorousCoefficients) (m : ℕ) (u w : GalerkinVec m) :
    galerkinPhiL P m (u, w) = galerkinPhiDispL P m u + galerkinPhiTempL P m w := by
  rw [galerkinPhiDispL_apply, galerkinPhiTempL_apply, ← map_add]; congr 1; simp

/-- Discrete acceleration solver `(u^m, w^m) ↦ u_{tt}^m` in `GalerkinVec m`. -/
@[expose] def galerkinAccelL (P : PorousCoefficients) (m : ℕ) :
    (GalerkinVec m × GalerkinVec m) →L[ℝ] GalerkinVec m :=
  -(P.μ / P.ρ) • (galerkinNegLapL P m).comp (ContinuousLinearMap.fst ℝ _ _) +
    (P.b / P.ρ) • (galerkinProjL P m).comp ((galGradL P m).comp (galerkinPhiL P m))

theorem galerkinAccelL_apply (P : PorousCoefficients) (m : ℕ) (u w : GalerkinVec m) :
    galerkinAccelL P m (u, w) = -(P.μ / P.ρ) • galerkinNegLapL P m u +
      (P.b / P.ρ) • galerkinProjL P m (galGradL P m (galerkinPhiL P m (u, w))) := by
  simp [galerkinAccelL]

private def galerkinThermalBilin (P : PorousCoefficients) (m : ℕ) :
    GalerkinVec m →L[ℝ] GalerkinVec m →L[ℝ] ℝ :=
  P.α • innerCompL (galValL P m) (galValL P m) +
    P.d • innerCompL ((galGradL P m).comp (galerkinPhiTempL P m)) (galValL P m)

private theorem galerkinThermalBilin_apply (P : PorousCoefficients) (m : ℕ) (w a : GalerkinVec m) :
    galerkinThermalBilin P m w a = P.α * ⟪galValL P m w, galValL P m a⟫_ℝ +
      P.d * ⟪galGradL P m (galerkinPhiTempL P m w), galValL P m a⟫_ℝ := by
  simp [galerkinThermalBilin]

private theorem galerkinThermalBilin_pos (P : PorousCoefficients) (m : ℕ) (w : GalerkinVec m)
    (hw : w ≠ 0) : 0 < galerkinThermalBilin P m w w := by
  let φw := galerkinPhiTempL P m w
  have hspec := galerkinPhiL_spec P m 0 w φw
  rw [← galerkinPhiTempL_apply] at hspec
  simp only [map_zero, inner_zero_left, mul_zero, sub_zero, zero_sub] at hspec
  have hnn : 0 ≤ galerkinPhiBilin P m φw φw := by
    by_cases h0 : φw = 0
    · simp [h0]
    · exact (galerkinPhiBilin_pos P m _ h0).le
  have hcomm : ⟪galGradL P m w, galValL P m φw⟫_ℝ = ⟪galValL P m φw, galGradL P m w⟫_ℝ :=
    real_inner_comm _ _
  have hibp : ⟪galValL P m φw, galGradL P m w⟫_ℝ = -⟪galGradL P m φw, galValL P m w⟫_ℝ := by
    simpa only [← galValL_apply, ← galGradL_apply] using
      inner_h10Val_h10Grad_eq_neg P.l_pos (galerkinEvalL P m φw) (galerkinEvalL P m w)
  have hflip : P.d * ⟪galGradL P m w, galValL P m φw⟫_ℝ =
      -(P.d * ⟪galGradL P m φw, galValL P m w⟫_ℝ) := by
    rw [hcomm, hibp]; ring
  have hd : 0 ≤ P.d * ⟪galGradL P m φw, galValL P m w⟫_ℝ := by
    change galerkinPhiBilin P m φw φw = -(P.d * ⟪galGradL P m w, galValL P m φw⟫_ℝ) at hspec
    linarith [hnn, hspec, hflip]
  have hα : 0 < P.α * ‖galValL P m w‖ ^ 2 := mul_pos P.α_pos (sq_pos_of_pos (norm_pos_iff.mpr
    fun h ↦ hw (galerkinEvalL_val_injective P m (h.trans (map_zero _).symm))))
  rw [galerkinThermalBilin_apply, real_inner_self_eq_norm_sq]
  exact add_pos_of_pos_of_nonneg hα hd

/-- Discrete microtemperature rate solver `(v^m, w^m) ↦ w_t^m` in `GalerkinVec m`. -/
def galerkinTempRateL (P : PorousCoefficients) (m : ℕ) :
    (GalerkinVec m × GalerkinVec m) →L[ℝ] GalerkinVec m :=
  let p1 := ContinuousLinearMap.fst ℝ (GalerkinVec m) (GalerkinVec m)
  let p2 := ContinuousLinearMap.snd ℝ (GalerkinVec m) (GalerkinVec m)
  (finDimSolve (galerkinThermalBilin P m) (galerkinThermalBilin_pos P m)).comp
    (-P.κ • innerCompL ((galGradL P m).comp p2) (galGradL P m) -
      P.k • innerCompL ((galValL P m).comp p2) (galValL P m) -
      P.d • innerCompL ((galGradL P m).comp ((galerkinPhiDispL P m).comp p1)) (galValL P m))

private theorem galerkinTempRateL_spec (P : PorousCoefficients) (m : ℕ) (v w a : GalerkinVec m) :
    galerkinThermalBilin P m (galerkinTempRateL P m (v, w)) a =
      -P.κ * ⟪galGradL P m w, galGradL P m a⟫_ℝ - P.k * ⟪galValL P m w, galValL P m a⟫_ℝ -
        P.d * ⟪galGradL P m (galerkinPhiDispL P m v), galValL P m a⟫_ℝ := by
  have h := finDimSolve_spec (galerkinThermalBilin P m) (galerkinThermalBilin_pos P m)
    ((-P.κ • innerCompL ((galGradL P m).comp
        (ContinuousLinearMap.snd ℝ (GalerkinVec m) (GalerkinVec m))) (galGradL P m) -
      P.k • innerCompL ((galValL P m).comp
        (ContinuousLinearMap.snd ℝ (GalerkinVec m) (GalerkinVec m))) (galValL P m) -
      P.d • innerCompL ((galGradL P m).comp ((galerkinPhiDispL P m).comp
        (ContinuousLinearMap.fst ℝ (GalerkinVec m) (GalerkinVec m)))) (galValL P m)) (v, w)) a
  have hlhs : finDimSolve (galerkinThermalBilin P m) (galerkinThermalBilin_pos P m)
      ((-P.κ • innerCompL ((galGradL P m).comp
          (ContinuousLinearMap.snd ℝ (GalerkinVec m) (GalerkinVec m))) (galGradL P m) -
        P.k • innerCompL ((galValL P m).comp
          (ContinuousLinearMap.snd ℝ (GalerkinVec m) (GalerkinVec m))) (galValL P m) -
        P.d • innerCompL ((galGradL P m).comp ((galerkinPhiDispL P m).comp
          (ContinuousLinearMap.fst ℝ (GalerkinVec m) (GalerkinVec m)))) (galValL P m)) (v, w)) =
      galerkinTempRateL P m (v, w) := by
    simp only [galerkinTempRateL, ContinuousLinearMap.comp_apply]
  rw [hlhs] at h; rw [h]; simp

/-- Bounded linear ODE generator on `GalerkinTriple m` for the Faedo–Galerkin system. -/
@[expose] def galerkinGeneratorL (P : PorousCoefficients) (m : ℕ) :
    GalerkinTriple m →L[ℝ] GalerkinTriple m :=
  let uL := ContinuousLinearMap.fst ℝ (GalerkinVec m) _
  let vwL := ContinuousLinearMap.snd ℝ (GalerkinVec m) _
  ((ContinuousLinearMap.fst ℝ _ _).comp vwL).prod
    (((galerkinAccelL P m).comp (uL.prod ((ContinuousLinearMap.snd ℝ _ _).comp vwL))).prod
      ((galerkinTempRateL P m).comp vwL))

theorem galerkinGeneratorL_fst (P : PorousCoefficients) (m : ℕ) (Y : GalerkinTriple m) :
    (galerkinGeneratorL P m Y).1 = Y.2.1 := by simp [galerkinGeneratorL]

theorem galerkinGeneratorL_snd_fst (P : PorousCoefficients) (m : ℕ) (Y : GalerkinTriple m) :
    (galerkinGeneratorL P m Y).2.1 = galerkinAccelL P m (Y.1, Y.2.2) := by
  simp [galerkinGeneratorL]

theorem galerkinGeneratorL_snd_snd (P : PorousCoefficients) (m : ℕ) (Y : GalerkinTriple m) :
    (galerkinGeneratorL P m Y).2.2 = galerkinTempRateL P m (Y.2.1, Y.2.2) := by
  simp [galerkinGeneratorL]

/-! ### Global Faedo–Galerkin ODE solution, equations `(W2.3)–(W2.7)`, and energy `(W2.8)` -/

/-- Global `C^∞` Faedo–Galerkin coordinate trajectory `t ↦ exp(t A_m) Y₀`. -/
@[expose] def galerkinState (P : PorousCoefficients) (m : ℕ) (Y₀ : GalerkinTriple m) (t : ℝ) :
    GalerkinTriple m := NormedSpace.exp (t • galerkinGeneratorL P m) Y₀

theorem galerkinState_def (P : PorousCoefficients) (m : ℕ) (Y₀ : GalerkinTriple m) (t : ℝ) :
    galerkinState P m Y₀ t = NormedSpace.exp (t • galerkinGeneratorL P m) Y₀ := rfl

/-- Ambient `PhaseSpaceH P.l` trajectory synthesized from `galerkinState P m Y₀ t`. -/
@[expose] def galerkinPhaseTrajectory (P : PorousCoefficients) (m : ℕ) (Y₀ : GalerkinTriple m)
    (t : ℝ) : PhaseSpaceH P.l :=
  let Y := galerkinState P m Y₀ t
  (galerkinEvalL P m Y.1, galerkinEvalL P m Y.2.1,
    h10ValL P.l (galerkinEvalL P m (galerkinAccelL P m (Y.1, Y.2.2))),
    galerkinEvalL P m (galerkinPhiL P m (Y.1, Y.2.2)),
    h10ValL P.l (galerkinEvalL P m Y.2.2))

theorem galerkinPhaseTrajectory_apply (P : PorousCoefficients) (m : ℕ) (Y₀ : GalerkinTriple m)
    (t : ℝ) :
    galerkinPhaseTrajectory P m Y₀ t =
      (galerkinEvalL P m (galerkinState P m Y₀ t).1,
       galerkinEvalL P m (galerkinState P m Y₀ t).2.1,
       h10ValL P.l (galerkinEvalL P m (galerkinAccelL P m
         ((galerkinState P m Y₀ t).1, (galerkinState P m Y₀ t).2.2))),
       galerkinEvalL P m (galerkinPhiL P m
         ((galerkinState P m Y₀ t).1, (galerkinState P m Y₀ t).2.2)),
       h10ValL P.l (galerkinEvalL P m (galerkinState P m Y₀ t).2.2)) := rfl

theorem hasDerivAt_galerkinState (P : PorousCoefficients) (m : ℕ) (Y₀ : GalerkinTriple m)
    (t : ℝ) :
    HasDerivAt (galerkinState P m Y₀) (galerkinGeneratorL P m (galerkinState P m Y₀ t)) t := by
  have hd := (hasDerivAt_exp_smul_const' (galerkinGeneratorL P m) t).clm_apply
    (hasDerivAt_const t Y₀)
  rwa [ContinuousLinearMap.map_zero, add_zero] at hd

/-- First discrete Faedo–Galerkin equation tested against every `u_bar ∈ galerkinSubspace P m`. -/
theorem galerkin_eq1 (P : PorousCoefficients) (m : ℕ) (Y₀ : GalerkinTriple m) (t : ℝ)
    {u_bar : BeamH10 P.l} (hu_bar : u_bar ∈ galerkinSubspace P m) :
    let V := galerkinPhaseTrajectory P m Y₀ t
    P.ρ * ⟪V.2.2.1, h10ValL P.l u_bar⟫_ℝ + P.μ * ⟪h10GradL P.l V.1, h10GradL P.l u_bar⟫_ℝ +
      P.b * ⟪h10ValL P.l V.2.2.2.1, h10GradL P.l u_bar⟫_ℝ = 0 := by
  intro V; rw [mem_galerkinSubspace_iff] at hu_bar; rcases hu_bar with ⟨a, rfl⟩
  let Y := galerkinState P m Y₀ t; let φ := galerkinPhiL P m (Y.1, Y.2.2)
  change P.ρ * ⟪galValL P m (galerkinAccelL P m (Y.1, Y.2.2)), galValL P m a⟫_ℝ +
    P.μ * ⟪galGradL P m Y.1, galGradL P m a⟫_ℝ + P.b * ⟪galValL P m φ, galGradL P m a⟫_ℝ = 0
  rw [galerkinAccelL_apply, map_add, map_smul, map_smul, inner_add_left,
    inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  simp only [galValL_apply, galGradL_apply]
  rw [inner_galerkinNegLapL, inner_galerkinProjL]
  have hibp := inner_h10Val_h10Grad_eq_neg P.l_pos (galerkinEvalL P m φ) (galerkinEvalL P m a)
  have h1 : P.ρ * -(P.μ / P.ρ) = -P.μ := by field_simp [P.ρ_pos.ne']
  have h2 : P.ρ * (P.b / P.ρ) = P.b := by field_simp [P.ρ_pos.ne']
  rw [hibp, mul_add, ← mul_assoc, ← mul_assoc, h1, h2]; ring

/-- Second discrete Faedo–Galerkin equation tested against every `φ_bar ∈ galerkinSubspace P m`. -/
theorem galerkin_eq2 (P : PorousCoefficients) (m : ℕ) (Y₀ : GalerkinTriple m) (t : ℝ)
    {φ_bar : BeamH10 P.l} (hφ_bar : φ_bar ∈ galerkinSubspace P m) :
    let V := galerkinPhaseTrajectory P m Y₀ t
    P.J * ⟪V.2.2.1, h10GradL P.l φ_bar⟫_ℝ + P.δ * ⟪h10GradL P.l V.2.2.2.1, h10GradL P.l φ_bar⟫_ℝ +
      P.b * ⟪h10GradL P.l V.1, h10ValL P.l φ_bar⟫_ℝ +
      P.ξ * ⟪h10ValL P.l V.2.2.2.1, h10ValL P.l φ_bar⟫_ℝ +
      P.d * ⟪h10GradL P.l (galerkinEvalL P m (galerkinState P m Y₀ t).2.2), h10ValL P.l φ_bar⟫_ℝ =
        0 := by
  intro V; rw [mem_galerkinSubspace_iff] at hφ_bar; rcases hφ_bar with ⟨a, rfl⟩
  let Y := galerkinState P m Y₀ t; let φ := galerkinPhiL P m (Y.1, Y.2.2)
  have hspec := galerkinPhiL_spec P m Y.1 Y.2.2 a
  rw [galerkinPhiBilin_apply] at hspec
  have hP : ⟪galValL P m (galerkinProjL P m (galGradL P m φ)), galGradL P m a⟫_ℝ =
      ⟪galValL P m (galerkinProjL P m (galGradL P m φ)),
        galValL P m (galerkinProjL P m (galGradL P m a))⟫_ℝ := by
    have h1 := (inner_galerkinProjL P m (galGradL P m a)
      (galerkinProjL P m (galGradL P m φ))).symm
    simp only [← galValL_apply] at h1
    calc ⟪galValL P m (galerkinProjL P m (galGradL P m φ)), galGradL P m a⟫_ℝ
        = ⟪galGradL P m a, galValL P m (galerkinProjL P m (galGradL P m φ))⟫_ℝ :=
          real_inner_comm _ _
      _ = ⟪galValL P m (galerkinProjL P m (galGradL P m a)),
            galValL P m (galerkinProjL P m (galGradL P m φ))⟫_ℝ := h1
      _ = _ := real_inner_comm _ _
  dsimp only [V]; rw [galerkinPhaseTrajectory_apply]; dsimp only
  simp only [← galValL_apply, ← galGradL_apply]
  rw [galerkinAccelL_apply, map_add, map_smul, map_smul, inner_add_left,
    inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, hP]
  have h1 : P.J * -(P.μ / P.ρ) = -(P.J * P.μ / P.ρ) := by field_simp [P.ρ_pos.ne']
  have h2 : P.J * (P.b / P.ρ) = P.J * P.b / P.ρ := by field_simp [P.ρ_pos.ne']
  rw [mul_add, ← mul_assoc, ← mul_assoc, h1, h2]
  linarith [hspec]

/-- Third discrete Faedo–Galerkin equation tested against every `w_bar ∈ galerkinSubspace P m`. -/
theorem galerkin_eq3 (P : PorousCoefficients) (m : ℕ) (Y₀ : GalerkinTriple m) (t : ℝ)
    {w_bar : BeamH10 P.l} (hw_bar : w_bar ∈ galerkinSubspace P m) :
    let Y := galerkinState P m Y₀ t
    let Y' := galerkinGeneratorL P m Y
    P.α * ⟪h10ValL P.l (galerkinEvalL P m Y'.2.2), h10ValL P.l w_bar⟫_ℝ +
      P.κ * ⟪h10GradL P.l (galerkinEvalL P m Y.2.2), h10GradL P.l w_bar⟫_ℝ +
      P.d * ⟪h10GradL P.l (galerkinEvalL P m (galerkinPhiL P m (Y'.1, Y'.2.2))),
        h10ValL P.l w_bar⟫_ℝ +
      P.k * ⟪h10ValL P.l (galerkinEvalL P m Y.2.2), h10ValL P.l w_bar⟫_ℝ = 0 := by
  intro Y Y'; rw [mem_galerkinSubspace_iff] at hw_bar; rcases hw_bar with ⟨a, rfl⟩
  have hspec := galerkinTempRateL_spec P m Y.2.1 Y.2.2 a
  rw [galerkinThermalBilin_apply] at hspec
  rw [show Y'.1 = Y.2.1 from galerkinGeneratorL_fst P m Y,
    show Y'.2.2 = galerkinTempRateL P m (Y.2.1, Y.2.2) from galerkinGeneratorL_snd_snd P m Y,
    galerkinPhiL_eq_add, map_add, map_add, inner_add_left]
  simp only [← galValL_apply, ← galGradL_apply]
  linarith [hspec]

private def galerkinPhaseL (P : PorousCoefficients) (m : ℕ) :
    GalerkinTriple m →L[ℝ] PhaseSpaceH P.l :=
  let uL := ContinuousLinearMap.fst ℝ (GalerkinVec m) (GalerkinVec m × GalerkinVec m)
  let vwL := ContinuousLinearMap.snd ℝ (GalerkinVec m) (GalerkinVec m × GalerkinVec m)
  let vL := (ContinuousLinearMap.fst ℝ (GalerkinVec m) (GalerkinVec m)).comp vwL
  let wL := (ContinuousLinearMap.snd ℝ (GalerkinVec m) (GalerkinVec m)).comp vwL
  let uwL := uL.prod wL
  ((galerkinEvalL P m).comp uL).prod
    (((galerkinEvalL P m).comp vL).prod
      (((galValL P m).comp ((galerkinAccelL P m).comp uwL)).prod
        (((galerkinEvalL P m).comp ((galerkinPhiL P m).comp uwL)).prod
          ((galValL P m).comp wL))))

private theorem galerkinPhaseL_apply (P : PorousCoefficients) (m : ℕ) (Y : GalerkinTriple m) :
    galerkinPhaseL P m Y =
      (galerkinEvalL P m Y.1, galerkinEvalL P m Y.2.1,
        h10ValL P.l (galerkinEvalL P m (galerkinAccelL P m (Y.1, Y.2.2))),
        galerkinEvalL P m (galerkinPhiL P m (Y.1, Y.2.2)),
        h10ValL P.l (galerkinEvalL P m Y.2.2)) := by
  simp [galerkinPhaseL]

private theorem galerkin_deriv_energy_eq (P : PorousCoefficients) (m : ℕ) (Y : GalerkinTriple m) :
    let Y' := galerkinGeneratorL P m Y
    phaseEnergyInner P (galerkinPhaseL P m Y') (galerkinPhaseL P m Y) =
      -P.κ * ‖h10GradL P.l (galerkinEvalL P m Y.2.2)‖ ^ 2 -
        P.k * ‖h10ValL P.l (galerkinEvalL P m Y.2.2)‖ ^ 2 := by
  intro Y'
  let z_m := galerkinAccelL P m (Y.1, Y.2.2); let z_m' := galerkinAccelL P m (Y'.1, Y'.2.2)
  let φ_m := galerkinPhiL P m (Y.1, Y.2.2); let φ_m' := galerkinPhiL P m (Y'.1, Y'.2.2)
  have hJz : P.J * ⟪h10ValL P.l (galerkinEvalL P m z_m),
      h10GradL P.l (galerkinEvalL P m φ_m')⟫_ℝ =
      (P.J * P.ρ / P.b) * ⟪h10ValL P.l (galerkinEvalL P m z_m'),
        h10ValL P.l (galerkinEvalL P m z_m)⟫_ℝ +
        (P.J * P.μ / P.b) * ⟪h10GradL P.l (galerkinEvalL P m z_m),
          h10GradL P.l (galerkinEvalL P m Y.2.1)⟫_ℝ := by
    have hz' : z_m' = -(P.μ / P.ρ) • galerkinNegLapL P m Y.2.1 +
        (P.b / P.ρ) • galerkinProjL P m (galGradL P m φ_m') := by
      dsimp only [z_m', φ_m']; rw [galerkinAccelL_apply, galerkinGeneratorL_fst]
    have hin := congrArg (fun q ↦ ⟪galValL P m q, galValL P m z_m⟫_ℝ) hz'
    rw [map_add, map_smul, map_smul, inner_add_left, inner_smul_left,
      inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real] at hin
    simp only [galValL_apply, galGradL_apply] at hin
    rw [inner_galerkinNegLapL, inner_galerkinProjL] at hin
    have hc1 : ⟪h10GradL P.l (galerkinEvalL P m φ_m'), h10ValL P.l (galerkinEvalL P m z_m)⟫_ℝ =
        ⟪h10ValL P.l (galerkinEvalL P m z_m), h10GradL P.l (galerkinEvalL P m φ_m')⟫_ℝ :=
      real_inner_comm _ _
    have hc2 : ⟪h10GradL P.l (galerkinEvalL P m Y.2.1), h10GradL P.l (galerkinEvalL P m z_m)⟫_ℝ =
        ⟪h10GradL P.l (galerkinEvalL P m z_m), h10GradL P.l (galerkinEvalL P m Y.2.1)⟫_ℝ :=
      real_inner_comm _ _
    rw [hc1, hc2] at hin
    have hρ := P.ρ_pos.ne'; have hb := P.b_pos.ne'
    have hmul := congrArg ((P.J * P.ρ / P.b) * ·) hin
    rw [mul_add, ← mul_assoc, ← mul_assoc] at hmul
    have h1 : (P.J * P.ρ / P.b) * (P.b / P.ρ) = P.J := by field_simp [hρ, hb]
    have h2 : (P.J * P.ρ / P.b) * -(P.μ / P.ρ) = -(P.J * P.μ / P.b) := by
      field_simp [hρ, hb]
    rw [h1, h2] at hmul
    linarith [hmul]
  have h1 : P.ρ * ⟪h10ValL P.l (galerkinEvalL P m z_m),
      h10ValL P.l (galerkinEvalL P m Y.2.1)⟫_ℝ +
      P.μ * ⟪h10GradL P.l (galerkinEvalL P m Y.1), h10GradL P.l (galerkinEvalL P m Y.2.1)⟫_ℝ +
      P.b * ⟪h10ValL P.l (galerkinEvalL P m φ_m),
        h10GradL P.l (galerkinEvalL P m Y.2.1)⟫_ℝ = 0 := by
    have ha := galerkin_eq1 P m Y 0 (galerkinEvalL_mem_subspace P m Y.2.1)
    have h0 : galerkinState P m Y 0 = Y := by
      rw [galerkinState_def, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
    simpa only [galerkinPhaseTrajectory_apply, h0] using ha
  have h2 : P.J * ⟪h10ValL P.l (galerkinEvalL P m z_m), h10GradL P.l (galerkinEvalL P m φ_m')⟫_ℝ +
      P.δ * ⟪h10GradL P.l (galerkinEvalL P m φ_m), h10GradL P.l (galerkinEvalL P m φ_m')⟫_ℝ +
      P.b * ⟪h10GradL P.l (galerkinEvalL P m Y.1), h10ValL P.l (galerkinEvalL P m φ_m')⟫_ℝ +
      P.ξ * ⟪h10ValL P.l (galerkinEvalL P m φ_m), h10ValL P.l (galerkinEvalL P m φ_m')⟫_ℝ +
      P.d * ⟪h10GradL P.l (galerkinEvalL P m Y.2.2),
        h10ValL P.l (galerkinEvalL P m φ_m')⟫_ℝ = 0 := by
    have ha := galerkin_eq2 P m Y 0 (galerkinEvalL_mem_subspace P m φ_m')
    have h0 : galerkinState P m Y 0 = Y := by
      rw [galerkinState_def, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
    simpa only [galerkinPhaseTrajectory_apply, h0] using ha
  have h3 : P.α * ⟪h10ValL P.l (galerkinEvalL P m Y'.2.2),
      h10ValL P.l (galerkinEvalL P m Y.2.2)⟫_ℝ +
      P.κ * ⟪h10GradL P.l (galerkinEvalL P m Y.2.2), h10GradL P.l (galerkinEvalL P m Y.2.2)⟫_ℝ +
      P.d * ⟪h10GradL P.l (galerkinEvalL P m φ_m'), h10ValL P.l (galerkinEvalL P m Y.2.2)⟫_ℝ +
      P.k * ⟪h10ValL P.l (galerkinEvalL P m Y.2.2),
        h10ValL P.l (galerkinEvalL P m Y.2.2)⟫_ℝ = 0 := by
    have ha := galerkin_eq3 P m Y 0 (galerkinEvalL_mem_subspace P m Y.2.2)
    have h0 : galerkinState P m Y 0 = Y := by
      rw [galerkinState_def, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
    simpa only [h0] using ha
  have hdisp := phaseEnergyInner_dissipation_eq P rfl h1 h2 h3 hJz
  rw [galerkinPhaseL_apply, galerkinPhaseL_apply, galerkinGeneratorL_fst P m Y]
  exact hdisp

/-- Exact differential Faedo–Galerkin energy dissipation identity. -/
theorem hasDerivAt_galerkin_energy (P : PorousCoefficients) (m : ℕ) (Y₀ : GalerkinTriple m)
    (t : ℝ) :
    HasDerivAt (fun s ↦ energy P (galerkinPhaseTrajectory P m Y₀ s))
      (-P.κ * ‖h10GradL P.l (galerkinEvalL P m (galerkinState P m Y₀ t).2.2)‖ ^ 2 -
        P.k * ‖h10ValL P.l (galerkinEvalL P m (galerkinState P m Y₀ t).2.2)‖ ^ 2) t := by
  have hd : HasDerivAt (galerkinState P m Y₀)
      (galerkinGeneratorL P m (galerkinState P m Y₀ t)) t := hasDerivAt_galerkinState P m Y₀ t
  have hfun : galerkinPhaseTrajectory P m Y₀ =
      fun s ↦ galerkinPhaseL P m (galerkinState P m Y₀ s) := by
    ext1 s; rw [galerkinPhaseTrajectory_apply, galerkinPhaseL_apply]
  have hdV : HasDerivAt (galerkinPhaseTrajectory P m Y₀)
      (galerkinPhaseL P m (galerkinGeneratorL P m (galerkinState P m Y₀ t))) t := by
    rw [hfun]; exact (galerkinPhaseL P m).hasFDerivAt.comp_hasDerivAt t hd
  have heq := galerkin_deriv_energy_eq P m (galerkinState P m Y₀ t)
  dsimp only at heq
  rw [← congrFun hfun t] at heq
  exact (hasDerivAt_energy_of_hasDerivAt P hdV).congr_deriv heq

/-- Integrated Faedo–Galerkin a priori energy identity. -/
theorem galerkin_energy_identity (P : PorousCoefficients) (m : ℕ) (Y₀ : GalerkinTriple m)
    (t : ℝ) :
    energy P (galerkinPhaseTrajectory P m Y₀ t) +
      P.κ * (∫ s in (0 : ℝ)..t,
        ‖h10GradL P.l (galerkinEvalL P m (galerkinState P m Y₀ s).2.2)‖ ^ 2) +
      P.k * (∫ s in (0 : ℝ)..t,
        ‖h10ValL P.l (galerkinEvalL P m (galerkinState P m Y₀ s).2.2)‖ ^ 2) =
      energy P (galerkinPhaseTrajectory P m Y₀ 0) := by
  have hcont : Continuous (galerkinState P m Y₀) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_galerkinState P m Y₀ s).continuousAt
  have h1 : IntervalIntegrable
      (fun s ↦ ‖h10GradL P.l (galerkinEvalL P m (galerkinState P m Y₀ s).2.2)‖ ^ 2) volume 0 t :=
    (((galGradL P m).continuous.comp
      (continuous_snd.comp (continuous_snd.comp hcont))).norm.pow 2).intervalIntegrable 0 t
  have h2 : IntervalIntegrable
      (fun s ↦ ‖h10ValL P.l (galerkinEvalL P m (galerkinState P m Y₀ s).2.2)‖ ^ 2) volume 0 t :=
    (((galValL P m).continuous.comp
      (continuous_snd.comp (continuous_snd.comp hcont))).norm.pow 2).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_galerkin_energy P m Y₀ s) ((h1.const_mul (-P.κ)).sub (h2.const_mul P.k))
  rw [intervalIntegral.integral_sub (h1.const_mul (-P.κ)) (h2.const_mul P.k),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  linarith

end Papers.arxiv_2205_04337
