module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Kanzow, Alexandra Schwartz, Felix Weiß, "The Sparse(st) Optimization Problem:
Reformulations, Optimality, Stationarity, and Numerical Results", arXiv:2210.09589 (v1,
preprint dated October 6, 2022; arXiv submission 2022-10-18), https://arxiv.org/abs/2210.09589.
Original paper copyright (c) 2022 Christian Kanzow, Alexandra Schwartz, Felix Weiß, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Complementarity.FischerBurmeister
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import Papers.arxiv_2210_09589.SecondOrder

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# NCP-Functions, Bouligand Subdifferentials, and BD-Regularity

Nonlinear complementarity problem (NCP) functions, Bouligand subdifferential structure, and
BD-regularity foundations from `arXiv:2210.09589v1` (Section 6, lines 1226–1266, 1305–1315,
1456–1464):

1. **NCP-functions (`IsNCPFunction`, `minNCP`, `Complementarity.fischerBurmeister`, `ncpMap`)**:
   definition $\phi(a, b) = 0 \iff a \ge 0 \land b \ge 0 \land ab = 0$, verification for the
   minimum function $\phi_m(a, b) = \min\{a, b\}$ and the canonical Fischer–Burmeister function
   $\phi_{FB}(a, b) = \sqrt{a^2 + b^2} - a - b$, and componentwise vector lift `ncpMap`.
2. **Smoothness and directional gradients away from `(0, 0)`**:
   local $C^1$ regularity and exact partial derivatives of $\phi_m$ and $\phi_{FB}$ on
   $\mathbb{R}^2 \setminus \{(0, 0)\}$, including the coordinate-axis gradients $(0, 1)$, $(1, 0)$,
   $(0, -1)$, and $(-1, 0)$.
3. **Bouligand subdifferential structure of $\Phi_g(x, \lambda) = \phi(-g(x), \lambda)$**:
   every element of `VariationalAnalysis.bouligandJacobian` of
   $(x, \lambda) \mapsto \Phi_g(x, \lambda)$ has signed nonnegative row weights
   $(\alpha_j, \beta_j)$ with $\alpha_j + \beta_j > 0$, vanishing $\alpha_j$ on inactive
   constraints, and vanishing $\beta_j$ on strictly active constraints.
4. **BD-regularity (`IsBDRegular`) and NLP KKT nonsingularity**:
   definition of BD-regularity via `VariationalAnalysis.bouligandJacobian` and proof that every
   Bouligand KKT Jacobian of a smooth nonlinear program under LICQ and strong SOSC is bijective.

## Main declarations

- `IsNCPFunction`, `minNCP`, `isNCPFunction_minNCP`, `isNCPFunction_fischerBurmeister`,
  `IsStandardNCPFunction`, `ncpMap`, `ncpMap_eq_zero_iff`.
- `hasFDerivAt_minNCP_of_lt`, `hasFDerivAt_minNCP_of_gt`,
  `hasFDerivAt_fischerBurmeister_of_ne_zero`,
  `hasFDerivAt_minNCP_pos_zero`, `hasFDerivAt_minNCP_zero_pos`,
  `hasFDerivAt_fischerBurmeister_pos_zero`, `hasFDerivAt_fischerBurmeister_zero_pos`.
- `bouligandJacobian_ncpMap_neg_row_structure`.
- `IsBDRegular`, `isBDRegular_iff_injective`, `nlp_kkt_bouligand_bijective`.

## Source correspondence

Corresponds to `PaperUmformulierung.tex` Section 6:
- Lines 1226–1238: `IsNCPFunction`, `minNCP`, `isNCPFunction_minNCP`,
  `isNCPFunction_fischerBurmeister`.
- Lines 1240–1251: `IsBDRegular` (on `VariationalAnalysis.bouligandJacobian`).
- Lines 1305–1315: `nlp_kkt_bouligand_bijective`.
- Lines 1456–1464: `hasFDerivAt_minNCP_pos_zero`, `hasFDerivAt_minNCP_zero_pos`,
  `hasFDerivAt_fischerBurmeister_pos_zero`, `hasFDerivAt_fischerBurmeister_zero_pos`.
-/

public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2210_09589

/-! ### 1. NCP-Functions and Componentwise Vector Lift -/

section NCPFunctions

/-- A function `φ : ℝ → ℝ → ℝ` is an **NCP-function** if
`φ a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0` for all `a, b : ℝ`. -/
def IsNCPFunction (φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, φ a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0

/-- Expanded characterization of `IsNCPFunction`. -/
@[grind =] theorem isNCPFunction_iff (φ : ℝ → ℝ → ℝ) :
    IsNCPFunction φ ↔ ∀ a b : ℝ, φ a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 := by rfl

/-- The minimum NCP-function `φ_m(a, b) = min a b`. -/
def minNCP (a b : ℝ) : ℝ := min a b

/-- Evaluation formula for `minNCP`. -/
@[grind =] theorem minNCP_apply (a b : ℝ) : minNCP a b = min a b := by rfl

/-- The minimum function `minNCP` is an NCP-function. -/
theorem isNCPFunction_minNCP : IsNCPFunction minNCP := by
  intro a b
  simp only [minNCP_apply, min_eq_iff]
  constructor
  · rintro (⟨rfl, hab⟩ | ⟨rfl, hab⟩)
    · exact ⟨le_rfl, hab, zero_mul b⟩
    · exact ⟨hab, le_rfl, mul_zero a⟩
  · rintro ⟨ha, hb, hab⟩
    rcases mul_eq_zero.1 hab with rfl | rfl
    · exact Or.inl ⟨rfl, hb⟩
    · exact Or.inr ⟨rfl, ha⟩

/-- The canonical Fischer–Burmeister function `Complementarity.fischerBurmeister` is an
NCP-function. -/
theorem isNCPFunction_fischerBurmeister : IsNCPFunction Complementarity.fischerBurmeister := by
  intro _ _
  exact Complementarity.fischerBurmeister_eq_zero_iff

/-- Standard NCP-functions analyzed in Section 6: `minNCP` or
`Complementarity.fischerBurmeister`. -/
def IsStandardNCPFunction (φ : ℝ → ℝ → ℝ) : Prop :=
  φ = minNCP ∨ φ = Complementarity.fischerBurmeister

/-- Every standard NCP-function is an NCP-function. -/
theorem IsStandardNCPFunction.isNCPFunction {φ : ℝ → ℝ → ℝ} (hφ : IsStandardNCPFunction φ) :
    IsNCPFunction φ := by
  rcases hφ with rfl | rfl
  · exact isNCPFunction_minNCP
  · exact isNCPFunction_fischerBurmeister

/-- Componentwise NCP operator `Φ(u, v)_i = φ(u_i, v_i)` on `EuclideanSpace ℝ (Fin k)`. -/
def ncpMap (φ : ℝ → ℝ → ℝ) {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i ↦ φ (u i) (v i)

/-- Coordinate evaluation of `ncpMap`. -/
@[simp, grind =] theorem ncpMap_apply (φ : ℝ → ℝ → ℝ) {k : ℕ}
    (u v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    ncpMap φ u v i = φ (u i) (v i) := by rfl

/-- When `φ` is an NCP-function, `ncpMap φ u v = 0` iff `u ≥ 0`, `v ≥ 0`, and `u ∘ v = 0`. -/
theorem ncpMap_eq_zero_iff {φ : ℝ → ℝ → ℝ} (hφ : IsNCPFunction φ) {k : ℕ}
    {u v : EuclideanSpace ℝ (Fin k)} :
    ncpMap φ u v = 0 ↔ (∀ i : Fin k, 0 ≤ u i) ∧ (∀ i : Fin k, 0 ≤ v i) ∧ hadamard u v = 0 := by
  rw [PiLp.ext_iff, hadamard_eq_zero_iff]
  simp only [ncpMap_apply, PiLp.zero_apply]
  exact ⟨fun h ↦ ⟨fun i ↦ ((hφ _ _).1 (h i)).1, fun i ↦ ((hφ _ _).1 (h i)).2.1,
      fun i ↦ ((hφ _ _).1 (h i)).2.2⟩,
    fun ⟨hu, hv, huv⟩ i ↦ (hφ _ _).2 ⟨hu i, hv i, huv i⟩⟩

end NCPFunctions

/-! ### 2. Smoothness and Gradients of `minNCP` and `fischerBurmeister` Away from `(0, 0)` -/

section NCPDerivatives

/-- Where `a < b`, `minNCP` agrees locally with `p ↦ p.1` and has Fréchet derivative `fst`. -/
theorem hasFDerivAt_minNCP_of_lt {a b : ℝ} (h : a < b) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ minNCP p.1 p.2) (ContinuousLinearMap.fst ℝ ℝ ℝ) (a, b) := by
  have hev : (fun p : ℝ × ℝ ↦ minNCP p.1 p.2) =ᶠ[𝓝 (a, b)] fun p : ℝ × ℝ ↦ p.1 := by
    have hlt : ∀ᶠ p : ℝ × ℝ in 𝓝 (a, b), p.1 < p.2 :=
      continuousAt_fst.eventually_lt continuousAt_snd h
    exact hlt.mono fun p hp ↦ min_eq_left hp.le
  exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq hev

/-- Where `b < a`, `minNCP` agrees locally with `p ↦ p.2` and has Fréchet derivative `snd`. -/
theorem hasFDerivAt_minNCP_of_gt {a b : ℝ} (h : b < a) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ minNCP p.1 p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
  have hev : (fun p : ℝ × ℝ ↦ minNCP p.1 p.2) =ᶠ[𝓝 (a, b)] fun p : ℝ × ℝ ↦ p.2 := by
    have hgt : ∀ᶠ p : ℝ × ℝ in 𝓝 (a, b), p.2 < p.1 :=
      continuousAt_snd.eventually_lt continuousAt_fst h
    exact hgt.mono fun p hp ↦ min_eq_right hp.le
  exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq hev

/-- For `a > 0`, `∇ φ_m(a, 0) = (0, 1)^T`. -/
theorem hasFDerivAt_minNCP_pos_zero {a : ℝ} (ha : 0 < a) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ minNCP p.1 p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (a, 0) :=
  hasFDerivAt_minNCP_of_gt ha

/-- For `b > 0`, `∇ φ_m(0, b) = (1, 0)^T`. -/
theorem hasFDerivAt_minNCP_zero_pos {b : ℝ} (hb : 0 < b) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ minNCP p.1 p.2) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, b) :=
  hasFDerivAt_minNCP_of_lt hb

/-- Away from `(0, 0)`, `Complementarity.fischerBurmeister` is Fréchet differentiable with
gradient `(a / √(a² + b²) - 1, b / √(a² + b²) - 1)`. -/
theorem hasFDerivAt_fischerBurmeister_of_ne_zero {a b : ℝ} (hne : (a, b) ≠ (0, 0)) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ Complementarity.fischerBurmeister p.1 p.2)
      (((a / Real.sqrt (a ^ 2 + b ^ 2) - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
       ((b / Real.sqrt (a ^ 2 + b ^ 2) - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (a, b) := by
  have hsum_ne : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h0
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hne (Prod.ext ha0 hb0)
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hq : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
      ((2 * a) • fstL + (2 * b) • sndL) (a, b) := by
    have hq0 := ((fstL.hasFDerivAt (x := (a, b))).pow 2).fun_add
      ((sndL.hasFDerivAt (x := (a, b))).pow 2)
    refine hq0.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp [fstL, sndL]
  have hsqrt := (hq.sqrt hsum_ne).fun_sub (fstL.hasFDerivAt.fun_add sndL.hasFDerivAt)
  have hfn : (fun p : ℝ × ℝ ↦ Complementarity.fischerBurmeister p.1 p.2) =
      fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - (p.1 + p.2) :=
    funext fun p ↦ Complementarity.fischerBurmeister_def p.1 p.2
  rw [hfn]
  refine hsqrt.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  simp [fstL, sndL]
  field_simp
  ring

/-- For `a > 0`, `∇ φ_{FB}(a, 0) = (0, -1)^T`. -/
theorem hasFDerivAt_fischerBurmeister_pos_zero {a : ℝ} (ha : 0 < a) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ Complementarity.fischerBurmeister p.1 p.2)
      (-ContinuousLinearMap.snd ℝ ℝ ℝ) (a, 0) := by
  have hne : (a, (0 : ℝ)) ≠ (0, 0) := fun h ↦ ha.ne' (congr_arg Prod.fst h)
  have h0 := hasFDerivAt_fischerBurmeister_of_ne_zero hne
  have hsq : Real.sqrt (a ^ 2 + (0 : ℝ) ^ 2) = a := by
    simp [Real.sqrt_sq ha.le]
  have hderiv : ((a / Real.sqrt (a ^ 2 + (0 : ℝ) ^ 2) - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (((0 : ℝ) / Real.sqrt (a ^ 2 + (0 : ℝ) ^ 2) - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      -ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    rw [hsq]
    simp [ha.ne']
  rwa [hderiv] at h0

/-- For `b > 0`, `∇ φ_{FB}(0, b) = (-1, 0)^T`. -/
theorem hasFDerivAt_fischerBurmeister_zero_pos {b : ℝ} (hb : 0 < b) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ Complementarity.fischerBurmeister p.1 p.2)
      (-ContinuousLinearMap.fst ℝ ℝ ℝ) (0, b) := by
  have hne : ((0 : ℝ), b) ≠ (0, 0) := fun h ↦ hb.ne' (congr_arg Prod.snd h)
  have h0 := hasFDerivAt_fischerBurmeister_of_ne_zero hne
  have hsq : Real.sqrt ((0 : ℝ) ^ 2 + b ^ 2) = b := by
    simp [Real.sqrt_sq hb.le]
  have hderiv : (((0 : ℝ) / Real.sqrt ((0 : ℝ) ^ 2 + b ^ 2) - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      ((b / Real.sqrt ((0 : ℝ) ^ 2 + b ^ 2) - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      -ContinuousLinearMap.fst ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    rw [hsq]
    simp [hb.ne']
  rwa [hderiv] at h0

end NCPDerivatives

/-! ### 3. Bouligand Subdifferential Row Structure of `ncpMap φ (-g x) lam` -/

section BouligandNCP

private noncomputable def coordPertCLM {m : ℕ} (j : Fin m) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j (1 : ℝ))

private lemma fderiv_minNCP_coord_weights {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hg : DifferentiableAt ℝ g x)
    (hdiff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap minNCP (-g p.1) p.2)
      (x, lam)) (j : Fin m) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      (∀ dx dy, fderiv ℝ
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap minNCP (-g p.1) p.2)
        (x, lam) (dx, dy) j =
        -a * ⟪∇ (fun u ↦ g u j) x, dx⟫_ℝ + b * dy j) ∧
      (lam j < -g x j → a = 0 ∧ b = 1) ∧ (-g x j < lam j → a = 1 ∧ b = 0) := by
  have hcoord : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ minNCP (-g p.1 j) (p.2 j))
      (x, lam) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp (x, lam) hdiff
  have hline_diff : DifferentiableAt ℝ (fun t : ℝ ↦ minNCP (-g x j) (lam j + t)) 0 := by
    have hcurve : DifferentiableAt ℝ (fun t : ℝ ↦ (x, lam + coordPertCLM j t)) 0 :=
      (differentiableAt_const x).prodMk
        ((differentiableAt_const lam).add (coordPertCLM j).differentiableAt)
    have hpt0 : (x, lam + coordPertCLM j (0 : ℝ)) = (x, lam) := by
      ext <;> simp [coordPertCLM]
    have hcoord0 : DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ minNCP (-g p.1 j) (p.2 j))
        (x, lam + coordPertCLM j (0 : ℝ)) := hpt0.symm ▸ hcoord
    refine (hcoord0.comp (0 : ℝ) hcurve).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    simp [coordPertCLM]
  have hne : -g x j ≠ lam j := by
    intro heq
    have hleft : HasDerivWithinAt (fun t : ℝ ↦ minNCP (-g x j) (lam j + t)) 1 (Iic 0) 0 := by
      have hev : (fun t : ℝ ↦ minNCP (-g x j) (lam j + t)) =ᶠ[𝓝[≤] (0 : ℝ)]
          fun t : ℝ ↦ lam j + t := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≤ 0)
        exact min_eq_right (by linarith)
      exact ((hasDerivAt_id (0 : ℝ)).const_add (lam j)).hasDerivWithinAt.congr_of_eventuallyEq
        hev (by simp [minNCP, heq])
    have hright : HasDerivWithinAt (fun t : ℝ ↦ minNCP (-g x j) (lam j + t)) 0 (Ici 0) 0 := by
      have hev : (fun t : ℝ ↦ minNCP (-g x j) (lam j + t)) =ᶠ[𝓝[≥] (0 : ℝ)]
          fun _ : ℝ ↦ -g x j := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
        exact min_eq_left (by linarith)
      exact (hasDerivAt_const (0 : ℝ) (-g x j)).hasDerivWithinAt.congr_of_eventuallyEq
        hev (by simp [minNCP, heq])
    have h1 : deriv (fun t : ℝ ↦ minNCP (-g x j) (lam j + t)) 0 = 1 :=
      (hline_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
        (hleft.derivWithin (uniqueDiffWithinAt_Iic 0))
    have h0 : deriv (fun t : ℝ ↦ minNCP (-g x j) (lam j + t)) 0 = 0 :=
      (hline_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hright.derivWithin (uniqueDiffWithinAt_Ici 0))
    linarith
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
  have harg : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ (-g p.1 j, p.2 j))
      ((-(fderiv ℝ (fun u ↦ g u j) x).comp fstL).prod
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp sndL)) (x, lam) := by
    have hfst : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ -g p.1 j)
        (-(fderiv ℝ (fun u ↦ g u j) x).comp fstL) (x, lam) :=
      ((differentiableAt_euclidean_iff.1 hg j).hasFDerivAt.comp (x, lam)
        fstL.hasFDerivAt).fun_neg
    exact hfst.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp (x, lam) sndL.hasFDerivAt)
  have hgrad_inner (dx : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (fun u ↦ g u j) x dx = ⟪∇ (fun u ↦ g u j) x, dx⟫_ℝ := by
    change _ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (∇ (fun u ↦ g u j) x)) dx
    simp [gradient]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have htot := (hasFDerivAt_minNCP_of_lt hlt).comp (x, lam) harg
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp (x, lam) hdiff.hasFDerivAt
    have heq_fderiv := hproj.unique htot
    refine ⟨1, 0, zero_le_one, le_rfl, add_zero 1, fun dx dy ↦ ?_,
      fun h ↦ absurd hlt h.asymm, fun _ ↦ ⟨rfl, rfl⟩⟩
    have hv := congr_arg (fun L ↦ L (dx, dy)) heq_fderiv
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, ContinuousLinearMap.prod_apply,
      neg_apply, fstL, sndL, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd'] at hv
    rw [hv, hgrad_inner dx]
    ring
  · have htot := (hasFDerivAt_minNCP_of_gt hgt).comp (x, lam) harg
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp (x, lam) hdiff.hasFDerivAt
    have heq_fderiv := hproj.unique htot
    refine ⟨0, 1, le_rfl, zero_le_one, zero_add 1, fun dx dy ↦ ?_,
      fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ absurd hgt h.asymm⟩
    have hv := congr_arg (fun L ↦ L (dx, dy)) heq_fderiv
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, ContinuousLinearMap.prod_apply,
      fstL, sndL, ContinuousLinearMap.coe_snd'] at hv
    rw [hv]
    ring

private lemma fderiv_fbNCP_coord_weights {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hg : DifferentiableAt ℝ g x)
    (hdiff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        ncpMap Complementarity.fischerBurmeister (-g p.1) p.2)
      (x, lam)) (j : Fin m) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (1 / 2 : ℝ) ≤ a + b ∧ a + b ≤ 4 ∧
      (∀ dx dy, fderiv ℝ
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          ncpMap Complementarity.fischerBurmeister (-g p.1) p.2)
        (x, lam) (dx, dy) j =
        (-1) * (-a * ⟪∇ (fun u ↦ g u j) x, dx⟫_ℝ + b * dy j)) ∧
      a = 1 - (-g x j) / Real.sqrt ((-g x j) ^ 2 + (lam j) ^ 2) ∧
      b = 1 - (lam j) / Real.sqrt ((-g x j) ^ 2 + (lam j) ^ 2) := by
  have hcoord : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        Complementarity.fischerBurmeister (-g p.1 j) (p.2 j))
      (x, lam) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp (x, lam) hdiff
  have hline_diff : DifferentiableAt ℝ
      (fun t : ℝ ↦ Complementarity.fischerBurmeister (-g x j) (lam j + t)) 0 := by
    have hcurve : DifferentiableAt ℝ (fun t : ℝ ↦ (x, lam + coordPertCLM j t)) 0 :=
      (differentiableAt_const x).prodMk
        ((differentiableAt_const lam).add (coordPertCLM j).differentiableAt)
    have hpt0 : (x, lam + coordPertCLM j (0 : ℝ)) = (x, lam) := by
      ext <;> simp [coordPertCLM]
    have hcoord0 : DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          Complementarity.fischerBurmeister (-g p.1 j) (p.2 j))
        (x, lam + coordPertCLM j (0 : ℝ)) := hpt0.symm ▸ hcoord
    refine (hcoord0.comp (0 : ℝ) hcurve).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    simp [coordPertCLM]
  have hne : (-g x j, lam j) ≠ (0, 0) := by
    intro heq
    rcases Prod.mk.inj heq with ⟨hu0, hv0⟩
    have hright : HasDerivWithinAt
        (fun t : ℝ ↦ Complementarity.fischerBurmeister (-g x j) (lam j + t)) 0 (Ici 0) 0 := by
      have hev : (fun t : ℝ ↦ Complementarity.fischerBurmeister (-g x j) (lam j + t))
          =ᶠ[𝓝[≥] (0 : ℝ)] fun _ : ℝ ↦ 0 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
        simp [Complementarity.fischerBurmeister_def, hu0, hv0, Real.sqrt_sq ht]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev
        (by simp [Complementarity.fischerBurmeister_def, hu0, hv0])
    have hleft : HasDerivWithinAt
        (fun t : ℝ ↦ Complementarity.fischerBurmeister (-g x j) (lam j + t)) (-2) (Iic 0) 0 := by
      have hev : (fun t : ℝ ↦ Complementarity.fischerBurmeister (-g x j) (lam j + t))
          =ᶠ[𝓝[≤] (0 : ℝ)] fun t : ℝ ↦ -2 * t := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≤ 0)
        have hsq : Real.sqrt ((0 : ℝ) ^ 2 + t ^ 2) = -t := by
          simp [Real.sqrt_sq_eq_abs, abs_of_nonpos ht]
        simp only [Complementarity.fischerBurmeister_def, hu0, hv0, zero_add, hsq]; ring
      have hd : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
      exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev
        (by simp [Complementarity.fischerBurmeister_def, hu0, hv0])
    have h0 : deriv (fun t : ℝ ↦ Complementarity.fischerBurmeister (-g x j) (lam j + t)) 0 = 0 :=
      (hline_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hright.derivWithin (uniqueDiffWithinAt_Ici 0))
    have h2 : deriv (fun t : ℝ ↦ Complementarity.fischerBurmeister (-g x j) (lam j + t)) 0 = -2 :=
      (hline_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
        (hleft.derivWithin (uniqueDiffWithinAt_Iic 0))
    linarith
  let u : ℝ := -g x j
  let v : ℝ := lam j
  let r : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
  have hr_pos : 0 < r := by
    refine Real.sqrt_pos.2 ?_
    by_contra hle
    have hu0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv0 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    exact hne (Prod.ext hu0 hv0)
  have hu_le : |u| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg v))
  have hv_le : |v| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg u))
  have hdiv_u1 : u / r ≤ 1 := (div_le_one hr_pos).2 ((le_abs_self u).trans hu_le)
  have hdiv_v1 : v / r ≤ 1 := (div_le_one hr_pos).2 ((le_abs_self v).trans hv_le)
  have hdiv_u2 : -1 ≤ u / r := by
    rw [le_div_iff₀ hr_pos, neg_one_mul]; linarith [neg_abs_le u]
  have hdiv_v2 : -1 ≤ v / r := by
    rw [le_div_iff₀ hr_pos, neg_one_mul]; linarith [neg_abs_le v]
  have huv_sum : u + v ≤ Real.sqrt 2 * r := by
    have hsq : (u + v) ^ 2 ≤ (Real.sqrt 2 * r) ^ 2 := by
      have hr2 : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
        _ = (Real.sqrt 2 * r) ^ 2 := by rw [mul_pow, hs2, hr2]
    nlinarith [mul_nonneg (Real.sqrt_nonneg 2) hr_pos.le]
  have hsqrt2_lt : Real.sqrt 2 ≤ 3 / 2 := by
    have hsq : (Real.sqrt 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
  have harg : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ (-g p.1 j, p.2 j))
      ((-(fderiv ℝ (fun u ↦ g u j) x).comp fstL).prod
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp sndL)) (x, lam) := by
    have hfst : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ -g p.1 j)
        (-(fderiv ℝ (fun u ↦ g u j) x).comp fstL) (x, lam) :=
      ((differentiableAt_euclidean_iff.1 hg j).hasFDerivAt.comp (x, lam)
        fstL.hasFDerivAt).fun_neg
    exact hfst.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp (x, lam) sndL.hasFDerivAt)
  have htot := (hasFDerivAt_fischerBurmeister_of_ne_zero hne).comp (x, lam) harg
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp (x, lam) hdiff.hasFDerivAt
  have heq_fderiv := hproj.unique htot
  have hgrad_inner (dx : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (fun u ↦ g u j) x dx = ⟪∇ (fun u ↦ g u j) x, dx⟫_ℝ := by
    change _ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (∇ (fun u ↦ g u j) x)) dx
    simp [gradient]
  refine ⟨1 - u / r, 1 - v / r, by linarith, by linarith, ?_, by linarith,
    fun dx dy ↦ ?_, rfl, rfl⟩
  · have hdiv_sum : (u + v) / r ≤ Real.sqrt 2 :=
      (div_le_iff₀ hr_pos).2 (by linarith [mul_comm (Real.sqrt 2) r])
    have hadd_div : u / r + v / r = (u + v) / r := (add_div u v r).symm
    linarith
  · have hv := congr_arg (fun L ↦ L (dx, dy)) heq_fderiv
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, ContinuousLinearMap.prod_apply,
      neg_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, fstL, sndL] at hv
    rw [hv, hgrad_inner dx]
    ring

/-- Row structure of every element in the Bouligand subdifferential `∂_B Φ_g(x, λ)` for any
standard NCP-function `φ ∈ {minNCP, Complementarity.fischerBurmeister}` when `g` is $C^1$ at
`x`. -/
theorem bouligandJacobian_ncpMap_neg_row_structure {φ : ℝ → ℝ → ℝ}
    (hφ : IsStandardNCPFunction φ) {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hg : ContDiffAt ℝ 1 g x)
    {M : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hM : M ∈ VariationalAnalysis.bouligandJacobian
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap φ (-g p.1) p.2)
      (x, lam)) :
    ∃ (s : ℝ) (α β : Fin m → ℝ),
      (s = 1 ∨ s = -1) ∧
      (∀ j : Fin m, 0 ≤ α j ∧ 0 ≤ β j ∧ (1 / 2 : ℝ) ≤ α j + β j) ∧
      (∀ dx dy (j : Fin m),
        M (dx, dy) j = s * (-α j * ⟪∇ (fun u ↦ g u j) x, dx⟫_ℝ + β j * dy j)) ∧
      (∀ j : Fin m, g x j < 0 → lam j = 0 → α j = 0 ∧ β j = 1) ∧
      (∀ j : Fin m, g x j = 0 → 0 < lam j → α j = 1 ∧ β j = 0) := by
  obtain ⟨u, hu_tend, hu_diff, hf_tend⟩ := hM
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((continuous_fst.tendsto (x, lam) |>.comp hu_tend).eventually (hg.eventually (by norm_num)))
  have hg_cont_fderiv : ContinuousAt (fderiv ℝ g) x := hg.continuousAt_fderiv (by norm_num)
  have hgrad_tend (j : Fin m) :
      Tendsto (fun k ↦ ∇ (fun z ↦ g z j) (u k).1) atTop (𝓝 (∇ (fun z ↦ g z j) x)) := by
    have hcomp : ContinuousAt (fun z ↦ fderiv ℝ (fun w ↦ g w j) z) x := by
      have hcomp' : (fun z ↦ fderiv ℝ (fun w ↦ g w j) z) =ᶠ[𝓝 x]
          fun z ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ g z) := by
        filter_upwards [hg.eventually (by norm_num)] with z hz
        exact ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp z
          (hz.differentiableAt (by norm_num)).hasFDerivAt).fderiv
      refine ContinuousAt.congr ?_ hcomp'.symm
      exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ℝ
        (EuclideanSpace.proj (𝕜 := ℝ) j)).continuous.continuousAt).comp hg_cont_fderiv
    have hriesz := ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.tendsto
      (fderiv ℝ (fun w ↦ g w j) x)).comp
      (hcomp.tendsto.comp (continuous_fst.tendsto (x, lam) |>.comp hu_tend))
    exact hriesz.congr fun _ ↦ rfl
  rcases hφ with rfl | rfl
  · choose a_seq b_seq ha0 hb0 hab1 hrow hinact hact using fun k : ℕ ↦
      fderiv_minNCP_coord_weights ((hN₀ (k + N₀) (Nat.le_add_left N₀ k)).differentiableAt
        (by norm_num)) (hu_diff (k + N₀))
    let box := Metric.closedBall (0 : (Fin m → ℝ) × (Fin m → ℝ)) 2
    have hmem_box (k : ℕ) : (a_seq k, b_seq k) ∈ box := by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      refine max_le (pi_norm_le_iff_of_nonneg (by norm_num) |>.2 fun j ↦ ?_)
        (pi_norm_le_iff_of_nonneg (by norm_num) |>.2 fun j ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (ha0 k j)]; linarith [hb0 k j, hab1 k j]
      · rw [Real.norm_eq_abs, abs_of_nonneg (hb0 k j)]; linarith [ha0 k j, hab1 k j]
    obtain ⟨⟨α, β⟩, _, ψ, hψ_mono, hψ_tend⟩ := isCompact_closedBall _ 2 |>.tendsto_subseq hmem_box
    have hα_tend (j : Fin m) : Tendsto (fun k ↦ a_seq (ψ k) j) atTop (𝓝 (α j)) :=
      ((continuous_apply j).comp continuous_fst).tendsto (α, β) |>.comp hψ_tend
    have hβ_tend (j : Fin m) : Tendsto (fun k ↦ b_seq (ψ k) j) atTop (𝓝 (β j)) :=
      ((continuous_apply j).comp continuous_snd).tendsto (α, β) |>.comp hψ_tend
    have hshift : Tendsto (fun k ↦ u (ψ k + N₀)) atTop (𝓝 (x, lam)) :=
      hu_tend.comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)
    refine ⟨1, α, β, Or.inl rfl, fun j ↦ ?_, fun dx dy j ↦ ?_, fun j hgx hlam0 ↦ ?_,
      fun j hgx0 hlam ↦ ?_⟩
    · refine ⟨ge_of_tendsto' (hα_tend j) fun k ↦ ha0 (ψ k) j,
        ge_of_tendsto' (hβ_tend j) fun k ↦ hb0 (ψ k) j, ?_⟩
      have hsum_eq : α j + β j = 1 :=
        tendsto_nhds_unique ((hα_tend j).add (hβ_tend j))
          (tendsto_const_nhds.congr fun k ↦ (hab1 (ψ k) j).symm)
      linarith
    · have hlhs : Tendsto
          (fun k ↦ fderiv ℝ (fun p ↦ ncpMap minNCP (-g p.1) p.2) (u (ψ k + N₀)) (dx, dy) j)
          atTop (𝓝 (M (dx, dy) j)) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
          (ContinuousLinearMap.apply ℝ _ (dx, dy)).continuous).tendsto M).comp
          (hf_tend.comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop))
      have hrhs : Tendsto
          (fun k ↦ -a_seq (ψ k) j *
            ⟪∇ (fun z ↦ g z j) (u (ψ k + N₀)).1, dx⟫_ℝ + b_seq (ψ k) j * dy j)
          atTop (𝓝 (1 * (-α j * ⟪∇ (fun z ↦ g z j) x, dx⟫_ℝ + β j * dy j))) := by
        have hg_j : Tendsto (fun k ↦ ⟪∇ (fun z ↦ g z j) (u (ψ k + N₀)).1, dx⟫_ℝ) atTop
            (𝓝 ⟪∇ (fun z ↦ g z j) x, dx⟫_ℝ) :=
          Filter.Tendsto.inner (𝕜 := ℝ)
            ((hgrad_tend j).comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop))
            (tendsto_const_nhds (x := dx))
        simpa using (((hα_tend j).neg.mul hg_j).add
          ((hβ_tend j).mul (tendsto_const_nhds (x := dy j))))
      exact tendsto_nhds_unique hlhs (hrhs.congr fun k ↦ (hrow (ψ k) j dx dy).symm)
    · have hgap : Tendsto (fun k ↦ -g (u (ψ k + N₀)).1 j - (u (ψ k + N₀)).2 j) atTop
          (𝓝 (-g x j - lam j)) := by
        have hg_ev := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto (g x)).comp
          (hg.continuousAt.tendsto.comp (continuous_fst.tendsto (x, lam) |>.comp hshift))
        have hl_ev := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto lam).comp
          (continuous_snd.tendsto (x, lam) |>.comp hshift)
        exact hg_ev.neg.sub hl_ev
      have hpos : 0 < -g x j - lam j := by linarith
      obtain ⟨K, hK⟩ := eventually_atTop.1 (hgap.eventually (Ioi_mem_nhds hpos))
      have ha_ev : (fun k ↦ a_seq (ψ k) j) =ᶠ[atTop] fun _ ↦ (0 : ℝ) :=
        eventually_atTop.2 ⟨K, fun k hk ↦ (hinact (ψ k) j (by
          have hk' := hK k hk; dsimp only [Function.comp_apply] at hk' ⊢; linarith)).1⟩
      have hb_ev : (fun k ↦ b_seq (ψ k) j) =ᶠ[atTop] fun _ ↦ (1 : ℝ) :=
        eventually_atTop.2 ⟨K, fun k hk ↦ (hinact (ψ k) j (by
          have hk' := hK k hk; dsimp only [Function.comp_apply] at hk' ⊢; linarith)).2⟩
      exact ⟨tendsto_nhds_unique ((hα_tend j).congr' ha_ev) tendsto_const_nhds,
        tendsto_nhds_unique ((hβ_tend j).congr' hb_ev) tendsto_const_nhds⟩
    · have hgap : Tendsto (fun k ↦ (u (ψ k + N₀)).2 j - (-g (u (ψ k + N₀)).1 j)) atTop
          (𝓝 (lam j - (-g x j))) := by
        have hg_ev := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto (g x)).comp
          (hg.continuousAt.tendsto.comp (continuous_fst.tendsto (x, lam) |>.comp hshift))
        have hl_ev := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto lam).comp
          (continuous_snd.tendsto (x, lam) |>.comp hshift)
        exact hl_ev.sub hg_ev.neg
      have hpos : 0 < lam j - (-g x j) := by linarith
      obtain ⟨K, hK⟩ := eventually_atTop.1 (hgap.eventually (Ioi_mem_nhds hpos))
      have ha_ev : (fun k ↦ a_seq (ψ k) j) =ᶠ[atTop] fun _ ↦ (1 : ℝ) :=
        eventually_atTop.2 ⟨K, fun k hk ↦ (hact (ψ k) j (by
          have hk' := hK k hk; dsimp only [Function.comp_apply] at hk' ⊢; linarith)).1⟩
      have hb_ev : (fun k ↦ b_seq (ψ k) j) =ᶠ[atTop] fun _ ↦ (0 : ℝ) :=
        eventually_atTop.2 ⟨K, fun k hk ↦ (hact (ψ k) j (by
          have hk' := hK k hk; dsimp only [Function.comp_apply] at hk' ⊢; linarith)).2⟩
      exact ⟨tendsto_nhds_unique ((hα_tend j).congr' ha_ev) tendsto_const_nhds,
        tendsto_nhds_unique ((hβ_tend j).congr' hb_ev) tendsto_const_nhds⟩
  · choose a_seq b_seq ha0 hb0 hab_lo hab_hi hrow ha_eq hb_eq using fun k : ℕ ↦
      fderiv_fbNCP_coord_weights ((hN₀ (k + N₀) (Nat.le_add_left N₀ k)).differentiableAt
        (by norm_num)) (hu_diff (k + N₀))
    let box := Metric.closedBall (0 : (Fin m → ℝ) × (Fin m → ℝ)) 4
    have hmem_box (k : ℕ) : (a_seq k, b_seq k) ∈ box := by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      refine max_le (pi_norm_le_iff_of_nonneg (by norm_num) |>.2 fun j ↦ ?_)
        (pi_norm_le_iff_of_nonneg (by norm_num) |>.2 fun j ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (ha0 k j)]; linarith [hb0 k j, hab_hi k j]
      · rw [Real.norm_eq_abs, abs_of_nonneg (hb0 k j)]; linarith [ha0 k j, hab_hi k j]
    obtain ⟨⟨α, β⟩, _, ψ, hψ_mono, hψ_tend⟩ := isCompact_closedBall _ 4 |>.tendsto_subseq hmem_box
    have hα_tend (j : Fin m) : Tendsto (fun k ↦ a_seq (ψ k) j) atTop (𝓝 (α j)) :=
      ((continuous_apply j).comp continuous_fst).tendsto (α, β) |>.comp hψ_tend
    have hβ_tend (j : Fin m) : Tendsto (fun k ↦ b_seq (ψ k) j) atTop (𝓝 (β j)) :=
      ((continuous_apply j).comp continuous_snd).tendsto (α, β) |>.comp hψ_tend
    have hshift : Tendsto (fun k ↦ u (ψ k + N₀)) atTop (𝓝 (x, lam)) :=
      hu_tend.comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)
    refine ⟨-1, α, β, Or.inr rfl, fun j ↦ ?_, fun dx dy j ↦ ?_, fun j hgx hlam0 ↦ ?_,
      fun j hgx0 hlam ↦ ?_⟩
    · exact ⟨ge_of_tendsto' (hα_tend j) fun k ↦ ha0 (ψ k) j,
        ge_of_tendsto' (hβ_tend j) fun k ↦ hb0 (ψ k) j,
        ge_of_tendsto' ((hα_tend j).add (hβ_tend j)) fun k ↦ hab_lo (ψ k) j⟩
    · have hlhs : Tendsto
          (fun k ↦ fderiv ℝ (fun p ↦ ncpMap Complementarity.fischerBurmeister (-g p.1) p.2)
            (u (ψ k + N₀)) (dx, dy) j)
          atTop (𝓝 (M (dx, dy) j)) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
          (ContinuousLinearMap.apply ℝ _ (dx, dy)).continuous).tendsto M).comp
          (hf_tend.comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop))
      have hrhs : Tendsto
          (fun k ↦ (-1) * (-a_seq (ψ k) j *
            ⟪∇ (fun z ↦ g z j) (u (ψ k + N₀)).1, dx⟫_ℝ + b_seq (ψ k) j * dy j))
          atTop (𝓝 ((-1) * (-α j * ⟪∇ (fun z ↦ g z j) x, dx⟫_ℝ + β j * dy j))) := by
        have hg_j : Tendsto (fun k ↦ ⟪∇ (fun z ↦ g z j) (u (ψ k + N₀)).1, dx⟫_ℝ) atTop
            (𝓝 ⟪∇ (fun z ↦ g z j) x, dx⟫_ℝ) :=
          Filter.Tendsto.inner (𝕜 := ℝ)
            ((hgrad_tend j).comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop))
            (tendsto_const_nhds (x := dx))
        simpa using (tendsto_const_nhds (x := (-1 : ℝ))).mul
          (((hα_tend j).neg.mul hg_j).add ((hβ_tend j).mul (tendsto_const_nhds (x := dy j))))
      exact tendsto_nhds_unique hlhs (hrhs.congr fun k ↦ (hrow (ψ k) j dx dy).symm)
    · have hg_ev := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto (g x)).comp
        (hg.continuousAt.tendsto.comp (continuous_fst.tendsto (x, lam) |>.comp hshift))
      have hl_ev := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto lam).comp
        (continuous_snd.tendsto (x, lam) |>.comp hshift)
      let uk := fun k ↦ -g (u (ψ k + N₀)).1 j
      let vk := fun k ↦ (u (ψ k + N₀)).2 j
      let rk := fun k ↦ Real.sqrt ((uk k) ^ 2 + (vk k) ^ 2)
      have huk_tend : Tendsto uk atTop (𝓝 (-g x j)) := hg_ev.neg
      have hvk_tend : Tendsto vk atTop (𝓝 0) := hlam0 ▸ hl_ev
      have hrk_tend : Tendsto rk atTop (𝓝 (-g x j)) := by
        have hsq : Real.sqrt ((-g x j) ^ 2 + (0 : ℝ) ^ 2) = -g x j := by
          simp [Real.sqrt_sq_eq_abs, abs_of_neg hgx]
        exact hsq ▸ ((huk_tend.pow 2).add (hvk_tend.pow 2)).sqrt
      have hne0 : -g x j ≠ 0 := by linarith
      have ha_lim : Tendsto (fun k ↦ a_seq (ψ k) j) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ 1 - uk k / rk k) atTop (𝓝 0) := by
          simpa [div_self hne0] using
            (tendsto_const_nhds (x := (1 : ℝ))).sub (huk_tend.div hrk_tend hne0)
        exact h1.congr fun k ↦ (ha_eq (ψ k) j).symm
      have hb_lim : Tendsto (fun k ↦ b_seq (ψ k) j) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k ↦ 1 - vk k / rk k) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hvk_tend.div hrk_tend hne0)
        exact h1.congr fun k ↦ (hb_eq (ψ k) j).symm
      exact ⟨tendsto_nhds_unique (hα_tend j) ha_lim, tendsto_nhds_unique (hβ_tend j) hb_lim⟩
    · have hg_ev := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto (g x)).comp
        (hg.continuousAt.tendsto.comp (continuous_fst.tendsto (x, lam) |>.comp hshift))
      have hl_ev := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto lam).comp
        (continuous_snd.tendsto (x, lam) |>.comp hshift)
      let uk := fun k ↦ -g (u (ψ k + N₀)).1 j
      let vk := fun k ↦ (u (ψ k + N₀)).2 j
      let rk := fun k ↦ Real.sqrt ((uk k) ^ 2 + (vk k) ^ 2)
      have huk_tend : Tendsto uk atTop (𝓝 0) := by simpa [hgx0] using hg_ev.neg
      have hvk_tend : Tendsto vk atTop (𝓝 (lam j)) := hl_ev
      have hrk_tend : Tendsto rk atTop (𝓝 (lam j)) := by
        have hsq : Real.sqrt ((0 : ℝ) ^ 2 + (lam j) ^ 2) = lam j := by
          simp [Real.sqrt_sq hlam.le]
        exact hsq ▸ ((huk_tend.pow 2).add (hvk_tend.pow 2)).sqrt
      have ha_lim : Tendsto (fun k ↦ a_seq (ψ k) j) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k ↦ 1 - uk k / rk k) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (huk_tend.div hrk_tend hlam.ne')
        exact h1.congr fun k ↦ (ha_eq (ψ k) j).symm
      have hb_lim : Tendsto (fun k ↦ b_seq (ψ k) j) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ 1 - vk k / rk k) atTop (𝓝 0) := by
          simpa [div_self hlam.ne'] using
            (tendsto_const_nhds (x := (1 : ℝ))).sub (hvk_tend.div hrk_tend hlam.ne')
        exact h1.congr fun k ↦ (hb_eq (ψ k) j).symm
      exact ⟨tendsto_nhds_unique (hα_tend j) ha_lim, tendsto_nhds_unique (hβ_tend j) hb_lim⟩

end BouligandNCP

/-! ### 4. BD-Regularity and Smooth-NLP KKT Nonsingularity -/

section BDRegularity

/-- A mapping `T : E → E` is **BD-regular** at `x : E` if every element `H` of its Bouligand
subdifferential `VariationalAnalysis.bouligandJacobian T x` is bijective (nonsingular). -/
def IsBDRegular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) (x : E) : Prop :=
  ∀ H ∈ VariationalAnalysis.bouligandJacobian T x, Function.Bijective H

/-- Expanded characterization of `IsBDRegular`. -/
@[grind =] theorem isBDRegular_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) (x : E) :
    IsBDRegular T x ↔
      ∀ H ∈ VariationalAnalysis.bouligandJacobian T x, Function.Bijective H := by rfl

/-- In finite dimensions, BD-regularity holds iff every `H ∈ ∂_B T(x)` has trivial kernel. -/
theorem isBDRegular_iff_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E → E) (x : E) :
    IsBDRegular T x ↔
      ∀ H ∈ VariationalAnalysis.bouligandJacobian T x, ∀ d : E, H d = 0 → d = 0 := by
  refine ⟨fun h H hH d hd ↦ (h H hH).1 (hd.trans (map_zero H).symm), fun h H hH ↦ ?_⟩
  have hinj : Function.Injective H.toLinearMap :=
    (injective_iff_map_eq_zero H.toLinearMap).2 (h H hH)
  exact ⟨hinj, show Function.Surjective H.toLinearMap from
    (LinearMap.injective_iff_surjective (f := H.toLinearMap)).1 hinj⟩

/-- General smooth-NLP KKT Bouligand Jacobian nonsingularity theorem:
at a KKT point `(z, μ, λ)` of `P` satisfying LICQ and strong SOSC, any Bouligand-type KKT
Jacobian built from signed nonnegative row weights `(α_j, β_j)` with `α_j + β_j > 0` is
bijective. -/
theorem nlp_kkt_bouligand_bijective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι_eq ι_ineq : Type*} [Fintype ι_eq] [Fintype ι_ineq]
    (P : Optimization.NonlinearProgram E ι_eq ι_ineq)
    {z : E} {mu : ι_eq → ℝ} {lam : ι_ineq → ℝ}
    (hlicq : P.HasLICQ z) (hkkt : P.IsKKTPoint z mu lam)
    (hssosc : HasStrongSOSC P z mu lam)
    {s : ℝ} (hs : s ≠ 0) {α β : ι_ineq → ℝ}
    (hαβ : ∀ j : ι_ineq, 0 ≤ α j ∧ 0 ≤ β j ∧ 0 < α j + β j)
    (hinact : ∀ j : ι_ineq, j ∉ P.activeSet z → lam j = 0 → α j = 0 ∧ β j ≠ 0)
    (hact : ∀ j : ι_ineq, j ∈ P.activeSet z → 0 < lam j → α j ≠ 0 ∧ β j = 0)
    (H : (E × (ι_eq → ℝ) × (ι_ineq → ℝ)) →L[ℝ]
      StrongDual ℝ E × (ι_eq → ℝ) × (ι_ineq → ℝ))
    (hH1 : ∀ dz dmu dlam, (H (dz, dmu, dlam)).1 =
      P.lagrangianSecondDeriv z mu lam dz -
        (∑ i : ι_eq, dmu i • fderiv ℝ (P.eqCon i) z) -
        (∑ j : ι_ineq, dlam j • fderiv ℝ (P.ineqCon j) z))
    (hH2 : ∀ dz dmu dlam i, (H (dz, dmu, dlam)).2.1 i = fderiv ℝ (P.eqCon i) z dz)
    (hH3 : ∀ dz dmu dlam j, (H (dz, dmu, dlam)).2.2 j =
      s * (α j * fderiv ℝ (P.ineqCon j) z dz + β j * dlam j)) :
    Function.Bijective H := by
  classical
  have hkkt_parts := (P.isKKTPoint_iff z mu lam).1 hkkt
  have hinj : Function.Injective H.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨dz, dmu, dlam⟩ hzero
    have h1 : P.lagrangianSecondDeriv z mu lam dz -
        (∑ i : ι_eq, dmu i • fderiv ℝ (P.eqCon i) z) -
        (∑ j : ι_ineq, dlam j • fderiv ℝ (P.ineqCon j) z) = 0 := by
      rw [← hH1]; exact congr_arg Prod.fst hzero
    have h2 (i : ι_eq) : fderiv ℝ (P.eqCon i) z dz = 0 := by
      rw [← hH2]; exact congr_fun (congr_arg (fun w ↦ w.2.1) hzero) i
    have h3 (j : ι_ineq) : α j * fderiv ℝ (P.ineqCon j) z dz + β j * dlam j = 0 := by
      have h3' : s * (α j * fderiv ℝ (P.ineqCon j) z dz + β j * dlam j) = 0 := by
        rw [← hH3]; exact congr_fun (congr_arg (fun w ↦ w.2.2) hzero) j
      exact (mul_eq_zero.1 h3').resolve_left hs
    have h_inact_dlam (j : ι_ineq) (hj : j ∉ P.activeSet z) : dlam j = 0 := by
      have hlam0 : lam j = 0 := hkkt.lam_eq_zero_of_not_mem_activeSet hj
      obtain ⟨hα0, hβne⟩ := hinact j hj hlam0
      have hj3 := h3 j
      rw [hα0, zero_mul, zero_add] at hj3
      exact (mul_eq_zero.1 hj3).resolve_left hβne
    have h_act_pos (j : ι_ineq) (hj : j ∈ P.activeSet z) (hpos : 0 < lam j) :
        fderiv ℝ (P.ineqCon j) z dz = 0 := by
      obtain ⟨hαne, hβ0⟩ := hact j hj hpos
      have hj3 := h3 j
      rw [hβ0, zero_mul, add_zero] at hj3
      exact (mul_eq_zero.1 hj3).resolve_left hαne
    have h_deg_nonpos (j : ι_ineq) : dlam j * fderiv ℝ (P.ineqCon j) z dz ≤ 0 := by
      by_cases hj : j ∈ P.activeSet z
      · rcases (hkkt_parts.2.1 j).eq_or_lt with _h0 | hpos
        · obtain ⟨hα0, hβ0, hsum⟩ := hαβ j
          have hj3 := h3 j
          rcases hα0.eq_or_lt with hαeq | hαpos
          · have hβpos : 0 < β j := by linarith
            rw [← hαeq, zero_mul, zero_add] at hj3
            have hd0 : dlam j = 0 := (mul_eq_zero.1 hj3).resolve_left hβpos.ne'
            simp [hd0]
          · rcases hβ0.eq_or_lt with hβeq | hβpos
            · rw [← hβeq, zero_mul, add_zero] at hj3
              have hf0 : fderiv ℝ (P.ineqCon j) z dz = 0 :=
                (mul_eq_zero.1 hj3).resolve_left hαpos.ne'
              simp [hf0]
            · have hrel : fderiv ℝ (P.ineqCon j) z dz = -(β j / α j) * dlam j := by
                field_simp [hαpos.ne']
                linarith
              rw [hrel]
              nlinarith [div_pos hβpos hαpos, sq_nonneg (dlam j)]
        · rw [h_act_pos j hj hpos, mul_zero]
      · rw [h_inact_dlam j hj, zero_mul]
    have hdz_sub : dz ∈ strongCriticalSubspace P z lam :=
      (mem_strongCriticalSubspace_iff P).2 ⟨h2, h_act_pos⟩
    have hquad : P.lagrangianSecondDeriv z mu lam dz dz ≤ 0 := by
      have hev := congr_arg (fun L : StrongDual ℝ E ↦ L dz) h1
      simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply, h2,
        mul_zero, Finset.sum_const_zero, sub_zero] at hev
      have hsum_nonpos : ∑ j : ι_ineq, dlam j * fderiv ℝ (P.ineqCon j) z dz ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ h_deg_nonpos j
      linarith
    have hdz0 : dz = 0 := by
      by_contra hne
      linarith [(hasStrongSOSC_iff P z mu lam).1 hssosc dz hdz_sub hne]
    subst hdz0
    rw [map_zero, zero_sub] at h1
    have hlicq_eq : (∑ i : ι_eq, dmu i • fderiv ℝ (P.eqCon i) z) +
        (∑ j : ι_ineq, dlam j • fderiv ℝ (P.ineqCon j) z) = 0 := by
      ext v
      have hv := congr_arg (fun L : StrongDual ℝ E ↦ L v) h1
      simp only [neg_apply, sub_apply, add_apply, zero_apply] at hv ⊢
      linarith
    obtain ⟨hdmu0, hdlam0⟩ :=
      (P.hasLICQ_iff_forall_sum_eq_zero z).1 hlicq dmu dlam h_inact_dlam hlicq_eq
    exact Prod.ext rfl (Prod.ext hdmu0 hdlam0)
  have hfinrank : Module.finrank ℝ (E × (ι_eq → ℝ) × (ι_ineq → ℝ)) =
      Module.finrank ℝ (StrongDual ℝ E × (ι_eq → ℝ) × (ι_ineq → ℝ)) := by
    have hdual : Module.finrank ℝ E = Module.finrank ℝ (StrongDual ℝ E) :=
      (Module.Free.chooseBasis ℝ E).toDualEquiv.finrank_eq.trans
        ({ toFun := LinearMap.toContinuousLinearMap
           invFun := ContinuousLinearMap.toLinearMap
           left_inv := fun _ ↦ rfl
           right_inv := fun _ ↦ rfl
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E).finrank_eq
    simp [Module.finrank_prod, hdual]
  exact ⟨hinj, show Function.Surjective H.toLinearMap from
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).1 hinj⟩

end BDRegularity

end Papers.arxiv_2210_09589
