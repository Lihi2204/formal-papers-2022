module

/- Source paper attribution (adapted work):
   Adapted from: Lucian Nita, Eduardo M. G. Vila, Marta A. Zagorowska, Eric C. Kerrigan,
   Yuanbo Nie, Ian McInerney, and Paola Falugi, "Fast and accurate method for computing
   non-smooth solutions to constrained control problems", arXiv:2205.08613 (v1),
   https://arxiv.org/abs/2205.08613 (DOI: 10.23919/ECC55457.2022.9838569).
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source paper; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2205_08613.IntegratedResidualMethod

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Strict Discontinuity-Capture Separation and Simultaneous NLP Feasibility

This module establishes the explicit smooth constrained control benchmark and strict separation
theorem `Papers.arxiv_2205_08613.strict_flexibleMesh_discontinuity_capture_separation`
demonstrating simultaneous feasibility of the fixed-mesh and flexible-mesh nonlinear programs and
proving strict objective separation `0 = flexibleMeshOptimalObj < fixedMeshOptimalObj` when a
bang-bang control discontinuity lies inside a fixed-mesh interval (`t = 3 / 8 ∈ (0, 1 / 2)`),
supporting Section III-B (`QuasiFlexibleMesh/errorAnalysis.tex`, `QuasiFlexibleMesh/perf.tex`) and
Section IV-A (`Results/solution1.tex`) of Nita et al., `arXiv:2205.08613v1`.

## Main declarations

* `Papers.arxiv_2205_08613.sepF`, `Papers.arxiv_2205_08613.sepG`,
  `Papers.arxiv_2205_08613.sepPsiE`, `Papers.arxiv_2205_08613.sepPsiI`: explicit smooth
  constrained optimal control problem on `[0, 1]`.
* `Papers.arxiv_2205_08613.strict_flexibleMesh_discontinuity_capture_separation`: simultaneous
  feasibility of the fixed-mesh and flexible-mesh nonlinear programs, exact zero discrete and
  integrated residual at `t* = ![0, 3 / 8, 1]`, uniform positive lower bound `1 / 8192` on every
  fixed uniform-mesh feasible `(s, c)`, and strict separation
  `0 = flexibleMeshOptimalObj < fixedMeshOptimalObj`.
* `Papers.arxiv_2205_08613.isFixedMeshNLPFeasible_interior_supports_witness`: non-degenerate
  joint feasibility witness for interior state supports `ξState j = (j + 1) / 4 ∈ (0, 1)` and
  interior control support `ξCtrl 0 = 1 / 2`, bridging `IsFixedMeshNLPFeasible` and
  `IsSemiInfiniteIRMFeasible` via `IsFixedMeshNLPFeasible.toSemiInfiniteIRMFeasible`.

## Source correspondence

* `QuasiFlexibleMesh/errorAnalysis.tex`, `QuasiFlexibleMesh/perf.tex`, and `Results/solution1.tex`:
  simultaneous feasibility of the fixed-mesh and flexible-mesh nonlinear programs and
  discontinuity-capture separation (`sepF`, `sepG`, `sepPsiE`, `sepPsiI`,
  `strict_flexibleMesh_discontinuity_capture_separation`,
  `isFixedMeshNLPFeasible_interior_supports_witness`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_08613

open scoped Polynomial

section DiscontinuitySeparation

/-- Explicit smooth differential-algebraic residual
`F(x', x, u, r) = (x'_0 - u_0, x'_1 - (r - 3/8) u_0)` for the separation benchmark. -/
noncomputable def sepF :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin 2) :=
  fun xdot _ u r ↦ WithLp.toLp 2 ![xdot 0 - u 0, xdot 1 - (r - 3 / 8) * u 0]

theorem sepF_def :
    sepF = fun xdot _ u r ↦ WithLp.toLp 2 ![xdot 0 - u 0, xdot 1 - (r - 3 / 8) * u 0] := rfl

@[simp, grind =]
theorem sepF_apply (xdot x : EuclideanSpace ℝ (Fin 2)) (u : Fin 1 → ℝ) (r : ℝ) :
    sepF xdot x u r = WithLp.toLp 2 ![xdot 0 - u 0, xdot 1 - (r - 3 / 8) * u 0] := rfl

/-- Explicit smooth path inequality constraint `G(x', x, u, r)_i = u_0^2 - 1` for the separation
benchmark. -/
def sepG :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) :=
  fun _ _ u _ _ ↦ (u 0) ^ 2 - 1

theorem sepG_def : sepG = fun _ _ u _ _ ↦ (u 0) ^ 2 - 1 := rfl

@[simp, grind =]
theorem sepG_apply (xdot x : EuclideanSpace ℝ (Fin 2)) (u : Fin 1 → ℝ) (r : ℝ) (i : Fin 1) :
    sepG xdot x u r i = (u 0) ^ 2 - 1 := rfl

/-- Explicit smooth boundary equality constraint
`Ψ_E(x₀, x_f, t₀, t_f) = (x_{0,0}, x_{0,1}, x_{f,1} - 17/64)` for the separation benchmark. -/
noncomputable def sepPsiE :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → (Fin 3 → ℝ) :=
  fun x₀ xf _ _ ↦ ![x₀ 0, x₀ 1, xf 1 - 17 / 64]

theorem sepPsiE_def : sepPsiE = fun x₀ xf _ _ ↦ ![x₀ 0, x₀ 1, xf 1 - 17 / 64] := rfl

@[simp, grind =]
theorem sepPsiE_apply (x₀ xf : EuclideanSpace ℝ (Fin 2)) (t₀ tf : ℝ) :
    sepPsiE x₀ xf t₀ tf = ![x₀ 0, x₀ 1, xf 1 - 17 / 64] := rfl

/-- Explicit trivial boundary inequality constraint `Ψ_I(x₀, x_f, t₀, t_f) = 0` for the
separation benchmark. -/
def sepPsiI :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → (Fin 1 → ℝ) :=
  fun _ _ _ _ ↦ 0

theorem sepPsiI_def : sepPsiI = fun _ _ _ _ ↦ 0 := rfl

@[simp, grind =]
theorem sepPsiI_apply (x₀ xf : EuclideanSpace ℝ (Fin 2)) (t₀ tf : ℝ) :
    sepPsiI x₀ xf t₀ tf = 0 := rfl

private lemma contDiff_sepF : ContDiff ℝ ⊤ (fun p :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) × ℝ ↦
    sepF p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hp_u : ContDiff ℝ ⊤ (fun p :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) × ℝ ↦ p.2.2.1 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have hp_x0 : ContDiff ℝ ⊤ (fun p :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) × ℝ ↦
      (EuclideanSpace.proj (ι := Fin 2) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p.1) :=
    (EuclideanSpace.proj (ι := Fin 2) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
      contDiff_fst
  have hp_x1 : ContDiff ℝ ⊤ (fun p :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) × ℝ ↦
      (EuclideanSpace.proj (ι := Fin 2) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p.1) :=
    (EuclideanSpace.proj (ι := Fin 2) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
      contDiff_fst
  have hp0 : ContDiff ℝ ⊤ (fun p :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) × ℝ ↦
      p.1 0 - p.2.2.1 0) := hp_x0.sub hp_u
  have hp1 : ContDiff ℝ ⊤ (fun p :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) × ℝ ↦
      p.1 1 - (p.2.2.2 - 3 / 8) * p.2.2.1 0) :=
    hp_x1.sub
      (((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).sub contDiff_const).mul hp_u)
  have hpi : ContDiff ℝ ⊤ (fun p :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) × ℝ ↦
      ![p.1 0 - p.2.2.1 0, p.1 1 - (p.2.2.2 - 3 / 8) * p.2.2.1 0]) := by
    refine contDiff_pi' fun j ↦ ?_
    fin_cases j
    · exact hp0
    · exact hp1
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

private lemma norm_sq_sepF (xdot x : EuclideanSpace ℝ (Fin 2)) (u : Fin 1 → ℝ) (r : ℝ) :
    ‖sepF xdot x u r‖ ^ 2 = (xdot 0 - u 0) ^ 2 + (xdot 1 - (r - 3 / 8) * u 0) ^ 2 := by
  rw [sepF_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma localLagrangePoly_eval_deg2
    {N : ℕ} {τ : Fin N → Fin 3 → ℝ} (hτ : ∀ i, Function.Injective (τ i))
    (i : Fin N) {p q : ℝ[X]} (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2) (r : ℝ) :
    localLagrangePoly τ (fun k j ↦ WithLp.toLp 2 ![p.eval (τ k j), q.eval (τ k j)]) i r =
      WithLp.toLp 2 ![p.eval r, q.eval r] := by
  ext m
  have hproj : (EuclideanSpace.proj (ι := Fin 2) m : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (localLagrangePoly τ (fun k j ↦ WithLp.toLp 2 ![p.eval (τ k j), q.eval (τ k j)]) i r) =
      localLagrangePoly τ (fun k j ↦ ![p.eval (τ k j), q.eval (τ k j)] m) i r := by
    simp only [localLagrangePoly_apply, map_sum, map_smul, smul_eq_mul, EuclideanSpace.coe_proj]
  fin_cases m
  · simpa [EuclideanSpace.coe_proj, localLagrangePoly_eq_nodalReconstruct] using
      hproj.trans (Lagrange.nodalReconstruct_eval_poly (hτ i) hp r)
  · simpa [EuclideanSpace.coe_proj, localLagrangePoly_eq_nodalReconstruct] using
      hproj.trans (Lagrange.nodalReconstruct_eval_poly (hτ i) hq r)

private lemma localLagrangeDeriv_eval_deg2
    {N : ℕ} {τ : Fin N → Fin 3 → ℝ} (hτ : ∀ i, Function.Injective (τ i))
    (i : Fin N) {p q : ℝ[X]} (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2) (r : ℝ) :
    localLagrangeDeriv τ (fun k j ↦ WithLp.toLp 2 ![p.eval (τ k j), q.eval (τ k j)]) i r =
      WithLp.toLp 2 ![p.derivative.eval r, q.derivative.eval r] := by
  let s : Fin N → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun k j ↦ WithLp.toLp 2 ![p.eval (τ k j), q.eval (τ k j)]
  have hpoly_d : HasDerivAt (fun x ↦ WithLp.toLp 2 ![p.eval x, q.eval x])
      (WithLp.toLp 2 ![p.derivative.eval r, q.derivative.eval r]) r := by
    have hpi : HasDerivAt (fun x ↦ ![p.eval x, q.eval x])
        ![p.derivative.eval r, q.derivative.eval r] r := by
      rw [hasDerivAt_pi]; intro m; fin_cases m <;> [exact p.hasDerivAt r; exact q.hasDerivAt r]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt r hpi
  have hd := (hasDerivAt_localLagrangePoly τ s i r).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (localLagrangePoly_eval_deg2 hτ i hp hq x).symm)
  exact hd.unique hpoly_d

private lemma integral_sq_ge_sq_integral_div {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Continuous f) : (∫ t in a..b, f t) ^ 2 / (b - a) ≤ ∫ t in a..b, (f t) ^ 2 := by
  have hnonneg : 0 ≤ ∫ t in a..b, (f t - (∫ s in a..b, f s) / (b - a)) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  set μ : ℝ := (∫ s in a..b, f s) / (b - a)
  have h_id : ∀ t : ℝ, (f t - μ) ^ 2 = (f t) ^ 2 - 2 * μ * f t + μ ^ 2 := fun t ↦ by ring
  simp_rw [h_id] at hnonneg
  have hf1 : IntervalIntegrable (fun t ↦ f t ^ 2) MeasureTheory.volume a b :=
    (hf.pow 2).intervalIntegrable a b
  have hf2 : IntervalIntegrable (fun t ↦ 2 * μ * f t) MeasureTheory.volume a b :=
    (continuous_const.mul hf).intervalIntegrable a b
  have hf3 : IntervalIntegrable (fun _ : ℝ ↦ μ ^ 2) MeasureTheory.volume a b :=
    continuous_const.intervalIntegrable a b
  rw [intervalIntegral.integral_add (hf1.sub hf2) hf3, intervalIntegral.integral_sub hf1 hf2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnonneg
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hμ_int : ∫ s in a..b, f s = μ * (b - a) := by simp only [μ, div_mul_cancel₀ _ hba]
  rw [hμ_int] at hnonneg
  have hsq : μ ^ 2 * (b - a) ≤ ∫ t in a..b, f t ^ 2 := by linarith
  have hdiv_eq : (∫ t in a..b, f t) ^ 2 / (b - a) = μ ^ 2 * (b - a) := by
    rw [hμ_int]; field_simp [hba]
  linarith

private lemma panelResidualSq_sepF_poly {t : Fin 3 → ℝ} (ht : StrictMono t)
    (s : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2))
    (c : Fin 2 → Fin 1 → Fin 1 → ℝ) (i : Fin 2) :
    ∃ p : ℝ[X], p.natDegree ≤ 2 ∧ ∀ r : ℝ,
      panelResidualSq sepF (fun k j ↦ affinePanelMap t k (Quadrature.equidistantUnitNodes 2 j))
        s (fun k j ↦ affinePanelMap t k (Quadrature.equidistantUnitNodes 0 j))
        c i r = p.eval r := by
  let τ : Fin 2 → Fin 3 → ℝ := fun k j ↦ affinePanelMap t k (Quadrature.equidistantUnitNodes 2 j)
  let c₀ : ℝ := c i 0 0
  have hderiv_poly : ∀ m : Fin 2, ∃ d : ℝ[X], d.natDegree ≤ 1 ∧
      ∀ r : ℝ, (localLagrangeDeriv τ s i r) m = d.eval r := by
    intro m
    let d : ℝ[X] := ∑ j : Fin 3,
      Polynomial.C (s i j m) * (Lagrange.basis Finset.univ (τ i) j).derivative
    refine ⟨d, ?_, fun r ↦ ?_⟩
    · refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun j _ ↦ ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      have hb_deg : (Lagrange.basis Finset.univ (τ i) j).natDegree ≤ 2 := by
        have hτ_inj : Function.Injective (τ i) :=
          injective_affinePanelMap_comp (ht Fin.castSucc_lt_succ).ne
            (Quadrature.injective_equidistantUnitNodes 2)
        have hd := Lagrange.natDegree_basis hτ_inj.injOn (Finset.mem_univ j)
        simp only [Finset.card_univ, Fintype.card_fin] at hd; omega
      exact (Polynomial.natDegree_derivative_le _).trans (by omega)
    · simp only [d, localLagrangeDeriv_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C]
      change (∑ j : Fin 3, (Lagrange.basis Finset.univ (τ i) j).derivative.eval r *
          (s i j).ofLp m) =
        ∑ j : Fin 3, (s i j).ofLp m * (Lagrange.basis Finset.univ (τ i) j).derivative.eval r
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  obtain ⟨d₀, hd₀_deg, hd₀_eq⟩ := hderiv_poly 0
  obtain ⟨d₁, hd₁_deg, hd₁_eq⟩ := hderiv_poly 1
  let r₀ : ℝ[X] := d₀ - Polynomial.C c₀
  let r₁ : ℝ[X] := d₁ - (Polynomial.X - Polynomial.C (3 / 8 : ℝ)) * Polynomial.C c₀
  have hr₀_deg : r₀.natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hd₀_deg (by simp))
  have hr₁_deg : r₁.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le hd₁_deg ?_)
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hx_deg : (Polynomial.X - Polynomial.C (3 / 8 : ℝ)).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    simp [Polynomial.natDegree_C]
  refine ⟨r₀ ^ 2 + r₁ ^ 2, ?_, fun r ↦ ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_pow_le.trans (by omega)
    · exact Polynomial.natDegree_pow_le.trans (by omega)
  · have hτu : ∀ k, Function.Injective (fun j : Fin 1 ↦
        affinePanelMap t k (Quadrature.equidistantUnitNodes 0 j)) := fun k a b _ ↦ by
      fin_cases a; fin_cases b; rfl
    have hu_eq : localLagrangePoly
        (fun k j ↦ affinePanelMap t k (Quadrature.equidistantUnitNodes 0 j)) c i r 0 = c₀ := by
      have hconst : c i = fun _ ↦ c i 0 := funext fun j ↦ by fin_cases j; rfl
      rw [localLagrangePoly_eq_nodalReconstruct, hconst, Lagrange.nodalReconstruct_const (hτu i)]
    rw [panelResidualSq_apply, norm_sq_sepF, hu_eq, hd₀_eq r, hd₁_eq r]; simp [r₀, r₁]

private lemma localLagrangeDeriv_fin2_eval1_continuous {N : ℕ}
    (τ : Fin N → Fin 3 → ℝ) (s : Fin N → Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    Continuous (fun r ↦ localLagrangeDeriv τ s i r 1) :=
  (EuclideanSpace.proj (ι := Fin 2) 1).continuous.comp (continuous_localLagrangeDeriv τ s i)

private lemma intervalIntegral_linear_shift (a b : ℝ) :
    ∫ r in a..b, (r - 3 / 8 : ℝ) = (b ^ 2 / 2 - 3 / 8 * b) - (a ^ 2 / 2 - 3 / 8 * a) := by
  have hd : ∀ r ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - 3 / 8 * x) (r - 3 / 8) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (2 * r ^ (2 - 1) / 2) r :=
      (hasDerivAt_pow 2 r).div_const 2
    have h2 : HasDerivAt (fun x : ℝ ↦ (3 / 8 : ℝ) * x) (3 / 8 * 1) r :=
      (hasDerivAt_id r).const_mul (3 / 8)
    convert h1.sub h2 using 1; ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.sub continuous_const).intervalIntegrable _ _)

private lemma fixedMesh_sepF_lower_bound :
    let hN : (0 : ℕ) < 2 := Nat.zero_lt_two
    let ξState : Fin 3 → ℝ := Quadrature.equidistantUnitNodes 2
    let ξCtrl : Fin 1 → ℝ := Quadrature.equidistantUnitNodes 0
    ∀ s c, IsFixedMeshNLPFeasible hN 0 1 sepG sepPsiE sepPsiI ξState ξCtrl
        (uniformMesh 0 1 2) s c →
      (1 : ℝ) / 8192 ≤ discreteResidualObj sepF
        (fun i j ↦ affinePanelMap (uniformMesh 0 1 2) i (ξState j)) s
        (fun i j ↦ affinePanelMap (uniformMesh 0 1 2) i (ξCtrl j)) c
        (gaussPanelWeights 0 1 2 (uniformMesh 0 1 2) 1)
        (gaussPanelNodes (uniformMesh 0 1 2) 1) := by
  intro hN ξState ξCtrl s c hfeas
  let tUnif : Fin 3 → ℝ := uniformMesh 0 1 2
  have htUnif_mono : StrictMono tUnif := strictMono_uniformMesh hN zero_lt_one
  have hContF := contDiff_sepF.continuous
  let τU : Fin 2 → Fin 3 → ℝ := fun i j ↦ affinePanelMap tUnif i (ξState j)
  let τuU : Fin 2 → Fin 1 → ℝ := fun i j ↦ affinePanelMap tUnif i (ξCtrl j)
  have htU0 : tUnif 0 = 0 := uniformMesh_zero 0 1 2
  have htUlast : tUnif (Fin.last 2) = 1 := uniformMesh_last hN
  have htU1 : tUnif 1 = 1 / 2 := by simp [tUnif, uniformMesh_apply]
  rw [isFixedMeshNLPFeasible_iff] at hfeas; rcases hfeas with ⟨hcontU, hG_U, hE_U, _⟩
  have hquad_zero : quadratureError hN 0 1 tUnif sepF τU s τuU c
      (gaussPanelWeights 0 1 2 tUnif 1) (gaussPanelNodes tUnif 1) = 0 := by
    refine quadratureError_gaussLegendre_eq_zero htUnif_mono htU0 htUlast hContF τU s τuU c
      fun i ↦ ?_
    obtain ⟨p, hp_deg, hp_eq⟩ := panelResidualSq_sepF_poly htUnif_mono s c i
    exact ⟨p, hp_deg.trans (by decide), fun r _ ↦ hp_eq r⟩
  have hdisc_eq : discreteResidualObj sepF τU s τuU c
      (gaussPanelWeights 0 1 2 tUnif 1) (gaussPanelNodes tUnif 1) =
      integratedResidual 0 1 sepF (piecewiseLagrange hN tUnif τU s)
        (piecewiseLagrange hN tUnif τuU c) := by
    rw [quadratureError_apply] at hquad_zero
    exact (sub_eq_zero.mp (abs_eq_zero.mp hquad_zero)).symm
  rw [hdisc_eq, integratedResidual_piecewiseLagrange_eq_sum htUnif_mono htU0 htUlast hContF
    τU s τuU c]
  have hcu_bound : ∀ i : Fin 2, ∃ ui : ℝ, |ui| ≤ 1 ∧
      ∀ r : ℝ, localLagrangePoly τuU c i r 0 = ui := fun i ↦ by
    have hτu_inj : Function.Injective (τuU i) := fun a b _ ↦ by fin_cases a; fin_cases b; rfl
    have hc_const : c i = fun _ ↦ c i 0 := funext fun j ↦ by fin_cases j; rfl
    have heval : ∀ r : ℝ, localLagrangePoly τuU c i r 0 = c i 0 0 := fun r ↦ by
      rw [localLagrangePoly_eq_nodalReconstruct, hc_const, Lagrange.nodalReconstruct_const hτu_inj]
    have hGi := hG_U i 0 0; simp only [sepG_apply, Pi.zero_apply] at hGi
    have hsq : (c i 0 0) ^ 2 ≤ 1 := by have h1 := hGi; rw [heval (τU i 0)] at h1; linarith
    exact ⟨c i 0 0, (sq_le_one_iff_abs_le_one _).mp hsq, heval⟩
  obtain ⟨u0, hu0_abs, hu0_eq⟩ := hcu_bound 0; obtain ⟨u1, hu1_abs, hu1_eq⟩ := hcu_bound 1
  let g₁ : Fin 2 → ℝ → ℝ := fun i r ↦
    (localLagrangeDeriv τU s i r) 1 - (r - 3 / 8) * localLagrangePoly τuU c i r 0
  have hg₁_cont : ∀ i : Fin 2, Continuous (g₁ i) := fun i ↦
    (localLagrangeDeriv_fin2_eval1_continuous τU s i).sub
      ((continuous_id.sub continuous_const).mul
        ((continuous_apply 0).comp (contDiff_localLagrangePoly τuU c i 0).continuous))
  have hftc : ∀ (i : Fin 2) (a b : ℝ), ∫ r in a..b, (localLagrangeDeriv τU s i r) 1 =
      localLagrangePoly τU s i b 1 - localLagrangePoly τU s i a 1 := fun i a b ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ (EuclideanSpace.proj (ι := Fin 2) 1).hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_localLagrangePoly τU s i r))
      ((localLagrangeDeriv_fin2_eval1_continuous τU s i).intervalIntegrable _ _)
  have hcont_node : localLagrangePoly τU s 0 (1 / 2) 1 = localLagrangePoly τU s 1 (1 / 2) 1 := by
    have h01 := hcontU 0 1 rfl
    change localLagrangePoly τU s 0 (tUnif (Fin.succ 0)) =
      localLagrangePoly τU s 1 (tUnif (Fin.castSucc 1)) at h01
    rw [show tUnif (Fin.succ 0) = 1 / 2 from htU1,
      show tUnif (Fin.castSucc 1) = 1 / 2 from htU1] at h01
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h01
  have hx0_1 : localLagrangePoly τU s 0 0 1 = 0 := by
    have hE1 := congrFun hE_U 1
    change (localLagrangePoly τU s ⟨0, hN⟩ 0) 1 = 0 at hE1; simpa using hE1
  have hxf_1 : localLagrangePoly τU s 1 1 1 = 17 / 64 := by
    have hE2 := congrFun hE_U 2
    change (localLagrangePoly τU s ⟨1, by decide⟩ 1) 1 - 17 / 64 = 0 at hE2
    exact sub_eq_zero.mp (by simpa using hE2)
  have hi0_val : ∫ r in (0 : ℝ)..(1 / 2), g₁ 0 r =
      localLagrangePoly τU s 0 (1 / 2) 1 + u0 / 16 := by
    have hu_int : ∫ r in (0 : ℝ)..(1 / 2), (r - 3 / 8) * u0 = -u0 / 16 := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral_linear_shift]; ring
    have hsplit : ∫ r in (0 : ℝ)..(1 / 2), g₁ 0 r =
        (∫ r in (0 : ℝ)..(1 / 2), (localLagrangeDeriv τU s 0 r) 1) -
          ∫ r in (0 : ℝ)..(1 / 2), (r - 3 / 8) * u0 := by
      simp_rw [g₁, hu0_eq]
      exact intervalIntegral.integral_sub
        ((localLagrangeDeriv_fin2_eval1_continuous τU s 0).intervalIntegrable _ _)
        (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _)
    rw [hsplit, hftc 0 0 (1 / 2), hx0_1, hu_int]; ring
  have hi1_val : ∫ r in (1 / 2 : ℝ)..1, g₁ 1 r =
      17 / 64 - localLagrangePoly τU s 1 (1 / 2) 1 - 3 * u1 / 16 := by
    have hu_int : ∫ r in (1 / 2 : ℝ)..1, (r - 3 / 8) * u1 = 3 * u1 / 16 := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral_linear_shift]; ring
    have hsplit : ∫ r in (1 / 2 : ℝ)..1, g₁ 1 r =
        (∫ r in (1 / 2 : ℝ)..1, (localLagrangeDeriv τU s 1 r) 1) -
          ∫ r in (1 / 2 : ℝ)..1, (r - 3 / 8) * u1 := by
      simp_rw [g₁, hu1_eq]
      exact intervalIntegral.integral_sub
        ((localLagrangeDeriv_fin2_eval1_continuous τU s 1).intervalIntegrable _ _)
        (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _)
    rw [hsplit, hftc 1 (1 / 2) 1, hxf_1, hu_int]
  have hsum_ge : 1 / 64 ≤ (∫ r in (0 : ℝ)..(1 / 2), g₁ 0 r) +
      (∫ r in (1 / 2 : ℝ)..1, g₁ 1 r) := by
    rw [hi0_val, hi1_val, hcont_node]
    obtain ⟨hu0_lo, hu0_hi⟩ := abs_le.mp hu0_abs; obtain ⟨hu1_lo, hu1_hi⟩ := abs_le.mp hu1_abs
    linarith
  have hcs0 := integral_sq_ge_sq_integral_div (by norm_num : (0 : ℝ) < 1 / 2) (hg₁_cont 0)
  have hcs1 := integral_sq_ge_sq_integral_div (by norm_num : (1 / 2 : ℝ) < 1) (hg₁_cont 1)
  have h_panel0 : ∫ r in (0 : ℝ)..(1 / 2), g₁ 0 r ^ 2 ≤
      ∫ r in tUnif (Fin.castSucc 0)..tUnif (Fin.succ 0), panelResidualSq sepF τU s τuU c 0 r := by
    rw [show tUnif (Fin.castSucc 0) = 0 from htU0, show tUnif (Fin.succ 0) = 1 / 2 from htU1]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (((hg₁_cont 0).pow 2).intervalIntegrable _ _)
      ((continuous_panelResidualSq hContF τU s τuU c 0).intervalIntegrable _ _) fun r _ ↦ ?_
    rw [panelResidualSq_apply, norm_sq_sepF]; exact le_add_of_nonneg_left (sq_nonneg _)
  have h_panel1 : ∫ r in (1 / 2 : ℝ)..1, g₁ 1 r ^ 2 ≤
      ∫ r in tUnif (Fin.castSucc 1)..tUnif (Fin.succ 1), panelResidualSq sepF τU s τuU c 1 r := by
    rw [show tUnif (Fin.castSucc 1) = 1 / 2 from htU1, show tUnif (Fin.succ 1) = 1 from htUlast]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (((hg₁_cont 1).pow 2).intervalIntegrable _ _)
      ((continuous_panelResidualSq hContF τU s τuU c 1).intervalIntegrable _ _) fun r _ ↦ ?_
    rw [panelResidualSq_apply, norm_sq_sepF]; exact le_add_of_nonneg_left (sq_nonneg _)
  set I₀ := ∫ r in (0 : ℝ)..(1 / 2), g₁ 0 r; set I₁ := ∫ r in (1 / 2 : ℝ)..1, g₁ 1 r
  have hsq_sum : (I₀ + I₁) ^ 2 ≤ 2 * (I₀ ^ 2 + I₁ ^ 2) := by
    have hdiff_sq : 0 ≤ (I₀ - I₁) ^ 2 := sq_nonneg _; linarith
  have hI_sq : (1 / 64 : ℝ) ^ 2 ≤ (I₀ + I₁) ^ 2 := pow_le_pow_left₀ (by norm_num) hsum_ge 2
  have hI_lower : (1 / 8192 : ℝ) ≤ I₀ ^ 2 + I₁ ^ 2 := by linarith
  have h0' : 2 * I₀ ^ 2 ≤ ∫ r in (0 : ℝ)..(1 / 2), g₁ 0 r ^ 2 := by
    rw [show (1 / 2 : ℝ) - 0 = 1 / 2 by norm_num] at hcs0; linarith
  have h1' : 2 * I₁ ^ 2 ≤ ∫ r in (1 / 2 : ℝ)..1, g₁ 1 r ^ 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcs1; linarith
  have hsum_panels : (1 / 4096 : ℝ) ≤
      (∫ r in tUnif (Fin.castSucc 0)..tUnif (Fin.succ 0), panelResidualSq sepF τU s τuU c 0 r) +
      (∫ r in tUnif (Fin.castSucc 1)..tUnif (Fin.succ 1), panelResidualSq sepF τU s τuU c 1 r) := by
    linarith
  rw [Fin.sum_univ_two]; norm_num at hsum_panels ⊢; linarith

private lemma flexible_sepF_zero_witness :
    let hN : (0 : ℕ) < 2 := Nat.zero_lt_two
    let ξState : Fin 3 → ℝ := Quadrature.equidistantUnitNodes 2
    let ξCtrl : Fin 1 → ℝ := Quadrature.equidistantUnitNodes 0
    ∃ sStar cStar tStar,
      IsFlexibleMeshNLPFeasible hN 0 1 (1 / 2) sepG sepPsiE sepPsiI
        ξState ξCtrl sStar cStar tStar ∧
      discreteResidualObj sepF (fun i j ↦ affinePanelMap tStar i (ξState j)) sStar
        (fun i j ↦ affinePanelMap tStar i (ξCtrl j)) cStar
        (gaussPanelWeights 0 1 2 tStar 1) (gaussPanelNodes tStar 1) = 0 ∧
      integratedResidual 0 1 sepF
        (piecewiseLagrange hN tStar (fun i j ↦ affinePanelMap tStar i (ξState j)) sStar)
        (piecewiseLagrange hN tStar (fun i j ↦ affinePanelMap tStar i (ξCtrl j)) cStar) = 0 := by
  intro hN ξState ξCtrl
  have hContF := contDiff_sepF.continuous
  have hξ_eq : ∀ (t : Fin 3 → ℝ), StrictMono t → ∀ i : Fin 2,
      Function.Injective (fun j : Fin 3 ↦ affinePanelMap t i (ξState j)) := fun t ht i ↦
    injective_affinePanelMap_comp (ht Fin.castSucc_lt_succ).ne
      (Quadrature.injective_equidistantUnitNodes 2)
  let tStar : Fin 3 → ℝ := ![0, 3 / 8, 1]
  have htStar_flex : IsFlexibleMesh 0 1 (1 / 2) 2 tStar := by
    rw [isFlexibleMesh_iff]; refine ⟨by simp [tStar], by simp [tStar], fun i ↦ ?_⟩
    fin_cases i <;> simp [tStar] <;> norm_num
  have htStar_mono : StrictMono tStar :=
    strictMono_of_isFlexibleMesh hN zero_lt_one (by norm_num) htStar_flex
  have htStar_0 : tStar 0 = 0 := by simp [tStar]
  have htStar_last : tStar (Fin.last 2) = 1 := by simp [tStar]
  let p0x : ℝ[X] := -Polynomial.X
  let p0y : ℝ[X] :=
    -Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (3 / 8 : ℝ) * Polynomial.X
  let p1x : ℝ[X] := Polynomial.X - Polynomial.C (3 / 4 : ℝ)
  let p1y : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 -
    Polynomial.C (3 / 8 : ℝ) * Polynomial.X + Polynomial.C (9 / 64 : ℝ)
  have hp0x_deg : p0x.natDegree ≤ 2 := by simp [p0x]
  have hp0y_deg : p0y.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [← Polynomial.C_neg]
      exact (Polynomial.natDegree_C_mul_le _ (Polynomial.X ^ 2)).trans
        (by rw [Polynomial.natDegree_X_pow (R := ℝ)])
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hp1x_deg : p1x.natDegree ≤ 2 := (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hp1y_deg : p1y.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  let τStar : Fin 2 → Fin 3 → ℝ := fun i j ↦ affinePanelMap tStar i (ξState j)
  let τuStar : Fin 2 → Fin 1 → ℝ := fun i j ↦ affinePanelMap tStar i (ξCtrl j)
  let sStar : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i j ↦
    if i = 0 then WithLp.toLp 2 ![p0x.eval (τStar i j), p0y.eval (τStar i j)]
    else WithLp.toLp 2 ![p1x.eval (τStar i j), p1y.eval (τStar i j)]
  let cStar : Fin 2 → Fin 1 → Fin 1 → ℝ := fun i _ _ ↦ if i = 0 then -1 else 1
  have hs0_eq : sStar 0 = fun j ↦ WithLp.toLp 2 ![p0x.eval (τStar 0 j), p0y.eval (τStar 0 j)] := by
    ext j m; simp [sStar]
  have hs1_eq : sStar 1 = fun j ↦ WithLp.toLp 2 ![p1x.eval (τStar 1 j), p1y.eval (τStar 1 j)] := by
    ext j m; simp [sStar]
  have hsStar_eval0 : ∀ r, localLagrangePoly τStar sStar 0 r =
      WithLp.toLp 2 ![p0x.eval r, p0y.eval r] := fun r ↦ by
    have h0 := localLagrangePoly_eval_deg2 (hξ_eq tStar htStar_mono) 0 hp0x_deg hp0y_deg r
    have hcongr : localLagrangePoly τStar sStar 0 r = localLagrangePoly τStar
        (fun k j ↦ WithLp.toLp 2 ![p0x.eval (τStar k j), p0y.eval (τStar k j)]) 0 r := by
      simp only [localLagrangePoly_apply, hs0_eq]
    exact hcongr.trans h0
  have hsStar_eval1 : ∀ r, localLagrangePoly τStar sStar 1 r =
      WithLp.toLp 2 ![p1x.eval r, p1y.eval r] := fun r ↦ by
    have h1 := localLagrangePoly_eval_deg2 (hξ_eq tStar htStar_mono) 1 hp1x_deg hp1y_deg r
    have hcongr : localLagrangePoly τStar sStar 1 r = localLagrangePoly τStar
        (fun k j ↦ WithLp.toLp 2 ![p1x.eval (τStar k j), p1y.eval (τStar k j)]) 1 r := by
      simp only [localLagrangePoly_apply, hs1_eq]
    exact hcongr.trans h1
  have hsStar_deriv0 : ∀ r, localLagrangeDeriv τStar sStar 0 r =
      WithLp.toLp 2 ![p0x.derivative.eval r, p0y.derivative.eval r] := fun r ↦ by
    have h0 := localLagrangeDeriv_eval_deg2 (hξ_eq tStar htStar_mono) 0 hp0x_deg hp0y_deg r
    have hcongr : localLagrangeDeriv τStar sStar 0 r = localLagrangeDeriv τStar
        (fun k j ↦ WithLp.toLp 2 ![p0x.eval (τStar k j), p0y.eval (τStar k j)]) 0 r := by
      simp only [localLagrangeDeriv_apply, hs0_eq]
    exact hcongr.trans h0
  have hsStar_deriv1 : ∀ r, localLagrangeDeriv τStar sStar 1 r =
      WithLp.toLp 2 ![p1x.derivative.eval r, p1y.derivative.eval r] := fun r ↦ by
    have h1 := localLagrangeDeriv_eval_deg2 (hξ_eq tStar htStar_mono) 1 hp1x_deg hp1y_deg r
    have hcongr : localLagrangeDeriv τStar sStar 1 r = localLagrangeDeriv τStar
        (fun k j ↦ WithLp.toLp 2 ![p1x.eval (τStar k j), p1y.eval (τStar k j)]) 1 r := by
      simp only [localLagrangeDeriv_apply, hs1_eq]
    exact hcongr.trans h1
  have hcStar_eval : ∀ (i : Fin 2) (r : ℝ), localLagrangePoly τuStar cStar i r 0 =
      if i = 0 then -1 else 1 := fun i r ↦ by
    have hτu_inj : Function.Injective (τuStar i) := fun a b _ ↦ by fin_cases a; fin_cases b; rfl
    have hc_const : cStar i = fun _ ↦ (fun _ : Fin 1 ↦ if i = 0 then (-1 : ℝ) else 1) := by
      ext j m; rfl
    rw [localLagrangePoly_eq_nodalReconstruct, hc_const, Lagrange.nodalReconstruct_const hτu_inj]
  have hpanel_zero : ∀ (i : Fin 2) (r : ℝ),
      panelResidualSq sepF τStar sStar τuStar cStar i r = 0 := by
    intro i r; rw [panelResidualSq_apply, norm_sq_sepF]; fin_cases i
    · have hc0 := hcStar_eval 0 r; simp only [↓reduceIte] at hc0
      change ((localLagrangeDeriv τStar sStar 0 r).ofLp 0 -
          localLagrangePoly τuStar cStar 0 r 0) ^ 2 +
        ((localLagrangeDeriv τStar sStar 0 r).ofLp 1 -
          (r - 3 / 8) * localLagrangePoly τuStar cStar 0 r 0) ^ 2 = 0
      rw [hsStar_deriv0 r, hc0]
      have hd0 : p0x.derivative.eval r = -1 := by simp [p0x]
      have hd1 : p0y.derivative.eval r = -r + 3 / 8 := by
        simp [p0y]; ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hd0, hd1]; ring
    · have hc1 := hcStar_eval 1 r; simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hc1
      change ((localLagrangeDeriv τStar sStar 1 r).ofLp 0 -
          localLagrangePoly τuStar cStar 1 r 0) ^ 2 +
        ((localLagrangeDeriv τStar sStar 1 r).ofLp 1 -
          (r - 3 / 8) * localLagrangePoly τuStar cStar 1 r 0) ^ 2 = 0
      rw [hsStar_deriv1 r, hc1]
      have hd0 : p1x.derivative.eval r = 1 := by simp [p1x]
      have hd1 : p1y.derivative.eval r = r - 3 / 8 := by
        simp [p1y]; ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hd0, hd1]; ring
  have hsStar_cont : IsContinuousAtNodes tStar τStar sStar := by
    rw [isContinuousAtNodes_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    change localLagrangePoly τStar sStar 0 (tStar (Fin.succ 0)) =
      localLagrangePoly τStar sStar 1 (tStar (Fin.castSucc 1))
    rw [show tStar (Fin.succ 0) = 3 / 8 by simp [tStar],
      show tStar (Fin.castSucc 1) = 3 / 8 by simp [tStar],
      hsStar_eval0 (3 / 8), hsStar_eval1 (3 / 8)]
    ext m; fin_cases m
    · simp [p0x, p1x]; norm_num
    · simp [p0y, p1y]; norm_num
  have hsStar_feas : IsFlexibleMeshNLPFeasible hN 0 1 (1 / 2) sepG sepPsiE sepPsiI
      ξState ξCtrl sStar cStar tStar := by
    rw [isFlexibleMeshNLPFeasible_iff, isFixedMeshNLPFeasible_iff]
    refine ⟨htStar_flex, hsStar_cont, fun i j _ ↦ ?_, ?_, by rw [sepPsiI_apply]⟩
    · simp only [sepG_apply, Pi.zero_apply]; have hcu := hcStar_eval i (τStar i j)
      change (localLagrangePoly τuStar cStar i (τStar i j) 0) ^ 2 - 1 ≤ 0
      rw [hcu]; split_ifs <;> norm_num
    · change sepPsiE (localLagrangePoly τStar sStar 0 0)
        (localLagrangePoly τStar sStar 1 1) 0 1 = 0
      rw [hsStar_eval0 0, hsStar_eval1 1, sepPsiE_apply]
      ext m; fin_cases m
      · simp [p0x]
      · simp [p0y]
      · simp [p1y]; norm_num
  refine ⟨sStar, cStar, tStar, hsStar_feas, ?_, ?_⟩
  · rw [discreteResidualObj_apply]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    change gaussPanelWeights 0 1 2 tStar 1 i k *
        panelResidualSq sepF τStar sStar τuStar cStar i (gaussPanelNodes tStar 1 i k) = 0
    rw [hpanel_zero, mul_zero]
  · rw [integratedResidual_piecewiseLagrange_eq_sum htStar_mono htStar_0 htStar_last hContF
      τStar sStar τuStar cStar]
    have hzero_int : ∀ i : Fin 2, ∫ r in tStar i.castSucc..tStar i.succ,
        panelResidualSq sepF τStar sStar τuStar cStar i r = 0 := fun i ↦ by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r _ ↦ hpanel_zero i r]
        exact intervalIntegral.integral_zero
    simp_rw [hzero_int, Finset.sum_const_zero, mul_zero]

/-- **Strict discontinuity-capture separation and simultaneous feasibility of the fixed-mesh and
flexible-mesh nonlinear programs**:
for the explicit smooth constrained problem `(sepF, sepG, sepPsiE, sepPsiI)` on `[0, 1]` with
`N = 2`, quadratic state (`a = 2`), piecewise-constant control (`b = 0`), flexibility `φ = 1 / 2`,
and `2`-point Gauss–Legendre quadrature (`M = 1`, exact of degree `3`):
1. Both the fixed uniform-mesh nonlinear program (`uniformMesh 0 1 2`) and the flexible-mesh
   nonlinear program admit feasible solutions.
2. There exists a flexible-mesh feasible triple `(s*, c*, t*)` achieving exact zero discrete
   objective and exact zero integrated residual, hence `flexibleMeshOptimalObj = 0`.
3. Every fixed uniform-mesh feasible pair `(s, c)` has discrete residual objective at least
   `1 / 8192`, yielding strict separation `0 = flexibleMeshOptimalObj < fixedMeshOptimalObj`. -/
theorem strict_flexibleMesh_discontinuity_capture_separation :
    let hN : (0 : ℕ) < 2 := Nat.zero_lt_two
    let ξState : Fin 3 → ℝ := Quadrature.equidistantUnitNodes 2
    let ξCtrl : Fin 1 → ℝ := Quadrature.equidistantUnitNodes 0
    let w : (Fin 3 → ℝ) → Fin 2 → Fin 2 → ℝ := fun t ↦ gaussPanelWeights (0 : ℝ) 1 2 t 1
    let ρ : (Fin 3 → ℝ) → Fin 2 → Fin 2 → ℝ := fun t ↦ gaussPanelNodes t 1
    (∃ s₀ c₀, IsFixedMeshNLPFeasible hN 0 1 sepG sepPsiE sepPsiI ξState ξCtrl
        (uniformMesh 0 1 2) s₀ c₀) ∧
      (∃ sStar cStar tStar,
        IsFlexibleMeshNLPFeasible hN 0 1 (1 / 2) sepG sepPsiE sepPsiI
          ξState ξCtrl sStar cStar tStar ∧
        discreteResidualObj sepF (fun i j ↦ affinePanelMap tStar i (ξState j)) sStar
          (fun i j ↦ affinePanelMap tStar i (ξCtrl j)) cStar (w tStar) (ρ tStar) = 0 ∧
        integratedResidual 0 1 sepF
          (piecewiseLagrange hN tStar (fun i j ↦ affinePanelMap tStar i (ξState j)) sStar)
          (piecewiseLagrange hN tStar (fun i j ↦ affinePanelMap tStar i (ξCtrl j)) cStar) = 0) ∧
      (∀ s c, IsFixedMeshNLPFeasible hN 0 1 sepG sepPsiE sepPsiI ξState ξCtrl
          (uniformMesh 0 1 2) s c →
        (1 : ℝ) / 8192 ≤
          discreteResidualObj sepF (fun i j ↦ affinePanelMap (uniformMesh 0 1 2) i (ξState j)) s
            (fun i j ↦ affinePanelMap (uniformMesh 0 1 2) i (ξCtrl j)) c
            (w (uniformMesh 0 1 2)) (ρ (uniformMesh 0 1 2))) ∧
      flexibleMeshOptimalObj hN 0 1 (1 / 2) sepF sepG sepPsiE sepPsiI ξState ξCtrl w ρ = 0 ∧
      flexibleMeshOptimalObj hN 0 1 (1 / 2) sepF sepG sepPsiE sepPsiI ξState ξCtrl w ρ <
        fixedMeshOptimalObj hN 0 1 sepF sepG sepPsiE sepPsiI ξState ξCtrl w ρ := by
  intro hN ξState ξCtrl w ρ
  have hξ_eq : ∀ (t : Fin 3 → ℝ), StrictMono t → ∀ i : Fin 2,
      Function.Injective (fun j : Fin 3 ↦ affinePanelMap t i (ξState j)) := fun t ht i ↦
    injective_affinePanelMap_comp (ht Fin.castSucc_lt_succ).ne
      (Quadrature.injective_equidistantUnitNodes 2)
  have hξ_hb : ∀ (t : Fin 3 → ℝ), HasBoundarySupports t
      (fun i j ↦ affinePanelMap t i (ξState j)) := fun t i ↦ by
    constructor
    · simp only [affinePanelMap_apply, ξState, Quadrature.equidistantUnitNodes_zero]; ring
    · simp only [affinePanelMap_apply, ξState,
        Quadrature.equidistantUnitNodes_last (by decide : 1 ≤ 2)]; ring
  let tUnif : Fin 3 → ℝ := uniformMesh 0 1 2
  have htUnif_mono : StrictMono tUnif := strictMono_uniformMesh hN zero_lt_one
  let qUnif : ℝ[X] := Polynomial.C (17 / 64 : ℝ) * Polynomial.X
  have hqUnif_deg : qUnif.natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by decide))
  let s₀ : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i j ↦
    WithLp.toLp 2 ![0, qUnif.eval (affinePanelMap tUnif i (ξState j))]
  let c₀ : Fin 2 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 0
  have hs₀_feas : IsFixedMeshNLPFeasible hN 0 1 sepG sepPsiE sepPsiI ξState ξCtrl tUnif s₀ c₀ := by
    rw [isFixedMeshNLPFeasible_iff]
    refine ⟨?_, fun i j _ ↦ ?_, ?_, by rw [sepPsiI_apply]⟩
    · rw [isContinuousAtNodes_iff_sharesBoundaryNodes s₀ (hξ_eq tUnif htUnif_mono) (hξ_hb tUnif),
        sharesBoundaryNodes_iff]
      intro i j hij
      have hpt : affinePanelMap tUnif i (ξState (Fin.last 2)) =
          affinePanelMap tUnif j (ξState 0) := by
        have hi2 : affinePanelMap tUnif i (ξState (Fin.last 2)) = tUnif i.succ := (hξ_hb tUnif i).2
        have hj0 : affinePanelMap tUnif j (ξState 0) = tUnif j.castSucc := (hξ_hb tUnif j).1
        rw [hi2, hj0]; congr 1; ext; simp [hij]
      simp only [s₀, hpt]
    · simp only [sepG_apply, Pi.zero_apply]
      have htau_inj : Function.Injective (fun j : Fin 1 ↦ affinePanelMap tUnif i (ξCtrl j)) := by
        intro a b _; fin_cases a; fin_cases b; rfl
      have hconst : c₀ i = fun _ ↦ (0 : Fin 1 → ℝ) := rfl
      have hzero : localLagrangePoly (fun k j ↦ affinePanelMap tUnif k (ξCtrl j)) c₀ i
          (affinePanelMap tUnif i (ξState j)) 0 = 0 := by
        rw [localLagrangePoly_eq_nodalReconstruct, hconst, Lagrange.nodalReconstruct_const htau_inj]
        rfl
      rw [hzero]; norm_num
    · have hp0 : (0 : ℝ[X]).natDegree ≤ 2 := by simp
      have h0_eq : localLagrangePoly (fun i j ↦ affinePanelMap tUnif i (ξState j)) s₀ ⟨0, hN⟩ 0 =
          WithLp.toLp 2 ![0, 0] := by
        have he := localLagrangePoly_eval_deg2 (hξ_eq tUnif htUnif_mono) ⟨0, hN⟩ hp0 hqUnif_deg 0
        have hs0_eq : (fun k j ↦ WithLp.toLp 2
            ![(0 : ℝ[X]).eval (affinePanelMap tUnif k (ξState j)),
              qUnif.eval (affinePanelMap tUnif k (ξState j))]) = s₀ := by
          ext k j m; fin_cases m <;> simp [s₀]
        rw [hs0_eq] at he; simpa [qUnif] using he
      have h1_eq : localLagrangePoly (fun i j ↦ affinePanelMap tUnif i (ξState j))
          s₀ ⟨1, by decide⟩ 1 = WithLp.toLp 2 ![0, 17 / 64] := by
        have he :=
          localLagrangePoly_eval_deg2 (hξ_eq tUnif htUnif_mono) ⟨1, by decide⟩ hp0 hqUnif_deg 1
        have hs0_eq : (fun k j ↦ WithLp.toLp 2
            ![(0 : ℝ[X]).eval (affinePanelMap tUnif k (ξState j)),
              qUnif.eval (affinePanelMap tUnif k (ξState j))]) = s₀ := by
          ext k j m; fin_cases m <;> simp [s₀]
        rw [hs0_eq] at he; simpa [qUnif] using he
      change sepPsiE (localLagrangePoly (fun i j ↦ affinePanelMap tUnif i (ξState j)) s₀ ⟨0, hN⟩ 0)
        (localLagrangePoly (fun i j ↦ affinePanelMap tUnif i (ξState j))
          s₀ ⟨1, by decide⟩ 1) 0 1 = 0
      rw [h0_eq, h1_eq, sepPsiE_apply]; ext m; fin_cases m <;> simp
  obtain ⟨sStar, cStar, tStar, hsStar_feas, hsStar_disc, hsStar_int⟩ := flexible_sepF_zero_witness
  have hfixed_lb := fixedMesh_sepF_lower_bound
  have hflex_zero : flexibleMeshOptimalObj hN 0 1 (1 / 2) sepF sepG sepPsiE sepPsiI
      ξState ξCtrl w ρ = 0 := by
    rw [flexibleMeshOptimalObj_def]
    refine le_antisymm ?_ ?_
    · refine csInf_le (bddBelow_flexibleMeshObjSet sepF sepG sepPsiE sepPsiI ξState ξCtrl
          (fun _ ht i k ↦ gaussPanelWeights_nonneg zero_lt_one (by decide)
            (monotone_of_isFlexibleMesh zero_le_one (by norm_num) ht) i k) ρ) ?_
      exact (mem_flexibleMeshObjSet_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
        ⟨sStar, cStar, tStar, hsStar_feas, hsStar_disc.symm⟩
    · refine le_csInf ?_ fun y hy ↦ ?_
      · exact ⟨0, (mem_flexibleMeshObjSet_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
          ⟨sStar, cStar, tStar, hsStar_feas, hsStar_disc.symm⟩⟩
      · obtain ⟨s, c, t, hflex, rfl⟩ :=
          (mem_flexibleMeshObjSet_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hy
        exact discreteResidualObj_nonneg sepF _ s _ c
          (fun i k ↦ gaussPanelWeights_nonneg zero_lt_one (by decide)
            (monotone_of_isFlexibleMesh zero_le_one (by norm_num) hflex.1) i k) (ρ t)
  have hfixed_ge : (1 : ℝ) / 8192 ≤
      fixedMeshOptimalObj hN 0 1 sepF sepG sepPsiE sepPsiI ξState ξCtrl w ρ := by
    rw [fixedMeshOptimalObj_def]
    refine le_csInf ⟨_, (mem_fixedMeshObjSet_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
        ⟨s₀, c₀, hs₀_feas, rfl⟩⟩ fun y hy ↦ ?_
    obtain ⟨s, c, hfeas, rfl⟩ := (mem_fixedMeshObjSet_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hy
    exact hfixed_lb s c hfeas
  refine ⟨⟨s₀, c₀, hs₀_feas⟩, ⟨sStar, cStar, tStar, hsStar_feas, hsStar_disc, hsStar_int⟩,
    hfixed_lb, hflex_zero, ?_⟩
  linarith

/-- Non-degenerate joint feasibility witness for interior reference state supports
`ξState j = (j + 1) / 4 ∈ (0, 1)` and interior reference control support `ξCtrl 0 = 1 / 2`
on `uniformMesh 0 1 2`: exhibits `(s₀, c₀)` satisfying both `IsFixedMeshNLPFeasible` and
`IsSemiInfiniteIRMFeasible` (via `IsFixedMeshNLPFeasible.toSemiInfiniteIRMFeasible`). -/
theorem isFixedMeshNLPFeasible_interior_supports_witness :
    let ξState : Fin 3 → ℝ := fun j ↦ ((j : ℝ) + 1) / 4
    let ξCtrl : Fin 1 → ℝ := fun _ ↦ 1 / 2
    (∀ j, ξState j ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∃ s₀ c₀,
        IsFixedMeshNLPFeasible Nat.zero_lt_two 0 1 sepG sepPsiE sepPsiI ξState ξCtrl
          (uniformMesh 0 1 2) s₀ c₀ ∧
        IsSemiInfiniteIRMFeasible 0 1 sepG sepPsiE sepPsiI
          (fun i j ↦ affinePanelMap (uniformMesh 0 1 2) i (ξState j))
          (piecewiseLagrange Nat.zero_lt_two (uniformMesh 0 1 2)
            (fun i j ↦ affinePanelMap (uniformMesh 0 1 2) i (ξState j)) s₀)
          (piecewiseLagrange Nat.zero_lt_two (uniformMesh 0 1 2)
            (fun i j ↦ affinePanelMap (uniformMesh 0 1 2) i (ξCtrl j)) c₀) := by
  intro ξState ξCtrl
  have hξ_int : ∀ j : Fin 3, ξState j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j; fin_cases j <;> simp [ξState, Set.mem_Ioo] <;> norm_num
  have hξ_state_inj : Function.Injective ξState := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [ξState] at hab ⊢ <;> norm_num at hab
  let tUnif : Fin 3 → ℝ := uniformMesh 0 1 2
  have htUnif_mono : StrictMono tUnif := strictMono_uniformMesh Nat.zero_lt_two zero_lt_one
  have hξ_inj : ∀ i : Fin 2,
      Function.Injective (fun j : Fin 3 ↦ affinePanelMap tUnif i (ξState j)) := fun i ↦
    injective_affinePanelMap_comp (htUnif_mono Fin.castSucc_lt_succ).ne hξ_state_inj
  let qUnif : ℝ[X] := Polynomial.C (17 / 64 : ℝ) * Polynomial.X
  have hqUnif_deg : qUnif.natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by decide))
  let s₀ : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i j ↦
    WithLp.toLp 2 ![0, qUnif.eval (affinePanelMap tUnif i (ξState j))]
  let c₀ : Fin 2 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 0
  have hp0 : (0 : ℝ[X]).natDegree ≤ 2 := by simp
  have hs₀_poly : (fun k j ↦ WithLp.toLp 2
      ![(0 : ℝ[X]).eval (affinePanelMap tUnif k (ξState j)),
        qUnif.eval (affinePanelMap tUnif k (ξState j))]) = s₀ := by
    ext k j m; fin_cases m <;> simp [s₀]
  have hs₀_eval : ∀ (i : Fin 2) (r : ℝ),
      localLagrangePoly (fun k j ↦ affinePanelMap tUnif k (ξState j)) s₀ i r =
        WithLp.toLp 2 ![0, qUnif.eval r] := by
    intro i r
    have he := localLagrangePoly_eval_deg2 hξ_inj i hp0 hqUnif_deg r
    rw [hs₀_poly] at he
    simpa using he
  have hs₀_feas : IsFixedMeshNLPFeasible Nat.zero_lt_two 0 1 sepG sepPsiE sepPsiI
      ξState ξCtrl tUnif s₀ c₀ := by
    rw [isFixedMeshNLPFeasible_iff]
    refine ⟨?_, fun i j _ ↦ ?_, ?_, by rw [sepPsiI_apply]⟩
    · rw [isContinuousAtNodes_iff]
      intro i j hij
      have hpt : tUnif i.succ = tUnif j.castSucc := by congr 1; ext; simp [hij]
      change localLagrangePoly (fun k l ↦ affinePanelMap tUnif k (ξState l)) s₀ i
          (tUnif i.succ) =
        localLagrangePoly (fun k l ↦ affinePanelMap tUnif k (ξState l)) s₀ j
          (tUnif j.castSucc)
      rw [hs₀_eval i (tUnif i.succ), hs₀_eval j (tUnif j.castSucc), hpt]
    · simp only [sepG_apply, Pi.zero_apply]
      have htau_inj : Function.Injective (fun j : Fin 1 ↦ affinePanelMap tUnif i (ξCtrl j)) := by
        intro a b _; fin_cases a; fin_cases b; rfl
      have hconst : c₀ i = fun _ ↦ (0 : Fin 1 → ℝ) := rfl
      have hzero : localLagrangePoly (fun k j ↦ affinePanelMap tUnif k (ξCtrl j)) c₀ i
          (affinePanelMap tUnif i (ξState j)) 0 = 0 := by
        rw [localLagrangePoly_eq_nodalReconstruct, hconst, Lagrange.nodalReconstruct_const htau_inj]
        rfl
      rw [hzero]; norm_num
    · have h0_eq : localLagrangePoly (fun k j ↦ affinePanelMap tUnif k (ξState j)) s₀
          ⟨0, Nat.zero_lt_two⟩ 0 = WithLp.toLp 2 ![0, 0] := by
        simpa [qUnif] using hs₀_eval ⟨0, Nat.zero_lt_two⟩ 0
      have h1_eq : localLagrangePoly (fun k j ↦ affinePanelMap tUnif k (ξState j)) s₀
          ⟨1, by decide⟩ 1 = WithLp.toLp 2 ![0, 17 / 64] := by
        simpa [qUnif] using hs₀_eval ⟨1, by decide⟩ 1
      change sepPsiE (localLagrangePoly (fun k j ↦ affinePanelMap tUnif k (ξState j)) s₀
          ⟨0, Nat.zero_lt_two⟩ 0)
        (localLagrangePoly (fun k j ↦ affinePanelMap tUnif k (ξState j)) s₀
          ⟨1, by decide⟩ 1) 0 1 = 0
      rw [h0_eq, h1_eq, sepPsiE_apply]; ext m; fin_cases m <;> simp
  exact ⟨hξ_int, s₀, c₀, hs₀_feas,
    hs₀_feas.toSemiInfiniteIRMFeasible htUnif_mono (uniformMesh_zero 0 1 2)
      (uniformMesh_last Nat.zero_lt_two) hξ_int⟩

end DiscontinuitySeparation

end Papers.arxiv_2205_08613
