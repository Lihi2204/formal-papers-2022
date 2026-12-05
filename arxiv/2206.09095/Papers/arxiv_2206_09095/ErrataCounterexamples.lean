module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Limei Dai, Jiguang Bao, Bo Wang, "Necessary
   and sufficient conditions on existence of radial solutions for exterior Dirichlet problem of
   fully nonlinear elliptic equations", arXiv:2206.09095, https://arxiv.org/abs/2206.09095.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09095.Defs
public import Papers.arxiv_2206_09095.RadialHessian
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Linear Trace-Cone Counterexamples for Exterior Radial Equations

Constructs the linear trace cone `Γ₁ = {λ ∈ ℝⁿ | ∑ᵢ λᵢ > 0}` and linear trace operator
`f₁(λ) = ∑ᵢ λᵢ` (`k = 1`, corresponding to the Laplacian `Δu = 1`) and proves that for `3 ≤ n`
they satisfy all standing assumptions `\eqref{Gamma}`, `\eqref{f}`, and `\eqref{c*}` of
`arXiv:2206.09095` with `c_* = n⁻¹`, while falsifying Lemma 2.1, Lemma 2.2, and Theorem 1.3
whenever `(1, 0, …, 0) ∉ Γ` is omitted.

## Main declarations

- `Papers.arxiv_2206_09095.traceCone`: the linear trace cone `{λ ∈ ℝⁿ | 0 < ∑ᵢ λᵢ}`.
- `Papers.arxiv_2206_09095.traceOp`: the linear trace operator `f₁(λ) = ∑ᵢ λᵢ`.
- `Papers.arxiv_2206_09095.openConvexSymmetricCone_traceCone`: `traceCone n` satisfies
  `\eqref{Gamma}` for `1 ≤ n`.
- `Papers.arxiv_2206_09095.isEllipticHessianOperator_traceOp`: `traceOp n` satisfies
  `\eqref{f}` on `traceCone n` for `1 ≤ n`.
- `Papers.arxiv_2206_09095.hasUnitDiagonalValue_traceOp`: `traceOp n` satisfies `\eqref{c*}` with
  `c_* = n⁻¹` for `1 ≤ n`.
- `Papers.arxiv_2206_09095.oneAndConst_one_zero_mem_traceCone` and
  `Papers.arxiv_2206_09095.not_nonDegenerateCone_traceCone`: `(1, 0, …, 0) ∈ traceCone n`,
  disproving Lemma 2.1 for `2 ≤ n`.
- `Papers.arxiv_2206_09095.traceOp_slice_unbounded_below`: the slice `f₁(β, γ, …, γ) = 1`
  admits every `γ ∈ ℝ` (including `γ ≤ 0`), disproving Lemma 2.2 for `2 ≤ n`.
- `Papers.arxiv_2206_09095.traceOp_exteriorRadialSolution_all_c`: for `3 ≤ n` and every
  `b, c ∈ ℝ`, `u(x) = (2n)⁻¹ ‖x‖² + c + (b - (2n)⁻¹ - c) ‖x‖^(2 - n)` is an exterior radial
  solution with asymptotic constant `c`, disproving Theorem 1.3.

## Source correspondence

- `main.tex`: standing assumptions `\eqref{Gamma}`, `\eqref{f}`,
  `\eqref{c*}` (lines 90–92 and 123), Lemma 2.1, Lemma 2.2,
  and Theorem 1.3.
-/

public section

namespace Papers.arxiv_2206_09095

open Filter InnerProductSpace MeasureTheory Topology
open scoped ContDiff

/-- The linear trace cone `Γ₁ = {λ ∈ ℝⁿ | 0 < ∑ᵢ λᵢ}` corresponding to `k = 1` (`Δu = 1`). -/
@[expose] def traceCone (n : ℕ) : Set (Fin n → ℝ) :=
  {lam : Fin n → ℝ | 0 < ∑ j, lam j}

/-- Definitional unfolding of `traceCone`. -/
theorem traceCone_def (n : ℕ) :
    traceCone n = {lam : Fin n → ℝ | 0 < ∑ j, lam j} := rfl

/-- Membership characterization for `traceCone`. -/
@[simp, grind =]
theorem mem_traceCone_iff {n : ℕ} {lam : Fin n → ℝ} :
    lam ∈ traceCone n ↔ 0 < ∑ j, lam j :=
  Iff.rfl

/-- The linear trace operator `f₁(λ) = ∑ᵢ λᵢ` (`k = 1`, i.e., the Laplacian `Δu`). -/
@[expose] def traceOp (n : ℕ) (lam : Fin n → ℝ) : ℝ :=
  ∑ j, lam j

/-- Definitional unfolding of `traceOp`. -/
theorem traceOp_def (n : ℕ) :
    traceOp n = fun lam : Fin n → ℝ ↦ ∑ j, lam j := rfl

/-- Evaluation of `traceOp`. -/
@[simp, grind =]
theorem traceOp_apply (n : ℕ) (lam : Fin n → ℝ) :
    traceOp n lam = ∑ j, lam j := rfl

private noncomputable def traceCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin n, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j

private theorem traceCLM_apply (n : ℕ) (lam : Fin n → ℝ) :
    traceCLM n lam = traceOp n lam := by
  simp [traceCLM]

/-- For `1 ≤ n`, the linear trace cone `Γ₁` satisfies all standing cone assumptions
`\eqref{Gamma}`. -/
theorem openConvexSymmetricCone_traceCone {n : ℕ} (hn : 1 ≤ n) :
    OpenConvexSymmetricCone n (traceCone n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h ↦ h⟩
  · have hpre : traceCone n = (traceCLM n) ⁻¹' Set.Ioi (0 : ℝ) := by
      ext lam
      simp [traceCLM_apply]
    rw [hpre]
    exact isOpen_Ioi.preimage (traceCLM n).continuous
  · intro x hx y hy a b ha hb hab
    simp only [mem_traceCone_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hx hy ⊢
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : 0 < a * ∑ j, x j := mul_pos ha_pos hx
      have h2 : 0 ≤ b * ∑ j, y j := mul_nonneg hb (le_of_lt hy)
      linarith
  · intro σ lam hlam
    simpa [mem_traceCone_iff, Equiv.sum_comp σ lam] using hlam
  · intro t ht lam hlam
    simp only [mem_traceCone_iff, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hlam ⊢
    exact mul_pos ht hlam
  · intro lam hlam
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun j _ ↦ hlam j) hne

/-- For `1 ≤ n`, the linear trace operator `f₁(λ) = ∑ᵢ λᵢ` on `Γ₁` satisfies all standing
operator assumptions `\eqref{f}`. -/
theorem isEllipticHessianOperator_traceOp {n : ℕ} (hn : 1 ≤ n) :
    IsEllipticHessianOperator n (traceCone n) (traceOp n) := by
  have hcone := openConvexSymmetricCone_traceCone hn
  have heq : traceOp n = fun lam ↦ traceCLM n lam := funext fun lam ↦ (traceCLM_apply n lam).symm
  refine ⟨hcone, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq]
    exact (traceCLM n).contDiff.contDiffOn
  · rw [heq]
    exact (traceCLM n).continuous.continuousOn
  · rw [heq]
    exact (traceCLM n).toLinearMap.concaveOn hcone.2.1
  · intro σ lam _
    simp [Equiv.sum_comp σ lam]
  · intro lam hlam
    exact hlam
  · intro lam hlam
    have hnot : lam ∉ traceCone n := by
      rw [← hcone.1.interior_eq]
      exact hlam.2
    have hle : traceOp n lam ≤ 0 := by
      simpa [mem_traceCone_iff] using hnot
    have himg : traceOp n '' closure (traceCone n) ⊆ closure (traceOp n '' traceCone n) :=
      image_closure_subset_closure_image (by rw [heq]; exact (traceCLM n).continuous)
    have hsub : traceOp n '' traceCone n ⊆ Set.Ici (0 : ℝ) := by
      rintro _ ⟨y, hy, rfl⟩
      exact le_of_lt hy
    have hge : 0 ≤ traceOp n lam :=
      isClosed_Ici.closure_subset_iff.mpr hsub (himg ⟨lam, hlam.1, rfl⟩)
    linarith
  · intro j lam _
    rw [heq, (traceCLM n).fderiv]
    simp [traceCLM_apply]

/-- For `1 ≤ n`, the linear trace operator satisfies `\eqref{c*}` with `c_* = n⁻¹`. -/
theorem hasUnitDiagonalValue_traceOp {n : ℕ} (hn : 1 ≤ n) :
    HasUnitDiagonalValue n (traceCone n) (traceOp n) (n : ℝ)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ _ : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp [mul_inv_cancel₀ hn0]
  exact ⟨by simp [mem_traceCone_iff, hsum], by simp [hsum]⟩

/-- For every nonzero `n` (in particular `2 ≤ n`), the degenerate ray `(1, 0, …, 0)` belongs to
`traceCone n`, falsifying the claim in Lemma 2.1 that `(β, γ, …, γ) ∈ Γ`
forces `γ > 0`. -/
theorem oneAndConst_one_zero_mem_traceCone {n : ℕ} [NeZero n] :
    oneAndConst (1 : ℝ) (0 : ℝ) ∈ traceCone n := by
  have hsum : ∑ j : Fin n, oneAndConst (1 : ℝ) (0 : ℝ) j = 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
    have herase : ∑ j ∈ Finset.univ.erase (0 : Fin n), oneAndConst (1 : ℝ) (0 : ℝ) j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ oneAndConst_of_ne (Finset.ne_of_mem_erase hj) 1 0
    simp [herase]
  simp [mem_traceCone_iff, hsum]

/-- For every nonzero `n` (in particular `2 ≤ n`), `traceCone n` violates `NonDegenerateCone n`
(`(1, 0, …, 0) ∉ Γ`). -/
theorem not_nonDegenerateCone_traceCone {n : ℕ} [NeZero n] :
    ¬ NonDegenerateCone n (traceCone n) := by
  rw [nonDegenerateCone_def, not_not]
  have hsingle : Pi.single (0 : Fin n) (1 : ℝ) = oneAndConst (1 : ℝ) (0 : ℝ) := by
    ext j
    simp [Pi.single_apply, oneAndConst_def]
  rw [hsingle]
  exact oneAndConst_one_zero_mem_traceCone

/-- For every nonzero `n` (in particular `2 ≤ n`) and every `γ : ℝ` (including `γ ≤ 0`), the slice
point `(β, γ, …, γ)` with `β = 1 - (n - 1) γ` lies in `traceCone n` and satisfies
`traceOp n (β, γ, …, γ) = 1`, disproving Lemma 2.2, which asserts
`γ > γ₀ ≥ 0`. -/
theorem traceOp_slice_unbounded_below {n : ℕ} [NeZero n] (γ : ℝ) :
    let β : ℝ := 1 - ((n - 1 : ℕ) : ℝ) * γ
    oneAndConst β γ ∈ traceCone n ∧ traceOp n (oneAndConst β γ) = 1 := by
  dsimp only
  set β : ℝ := 1 - ((n - 1 : ℕ) : ℝ) * γ
  have hsum : ∑ j : Fin n, oneAndConst β γ j = 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)), oneAndConst_zero]
    have herase : ∑ j ∈ Finset.univ.erase (0 : Fin n), oneAndConst β γ j =
        ((n - 1 : ℕ) : ℝ) * γ := by
      have hcongr : ∑ j ∈ Finset.univ.erase (0 : Fin n), oneAndConst β γ j =
          ∑ _ ∈ Finset.univ.erase (0 : Fin n), γ :=
        Finset.sum_congr rfl fun j hj ↦ oneAndConst_of_ne (Finset.ne_of_mem_erase hj) β γ
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [herase]
    simp [β]
  exact ⟨by simp [mem_traceCone_iff, hsum], by simp [hsum]⟩

private theorem radialHarmonicProfile_derivs {n : ℕ} (hn : 3 ≤ n) (b c r : ℝ) (hr : 0 < r) :
    let d : ℝ := b - (2 * (n : ℝ))⁻¹ - c
    let v : ℝ → ℝ := fun t ↦ (2 * (n : ℝ))⁻¹ * t ^ 2 + c + d * t ^ ((2 : ℝ) - (n : ℝ))
    ContDiffAt ℝ 2 v r ∧
      deriv (deriv v) r + ((n - 1 : ℕ) : ℝ) * (deriv v r / r) = 1 := by
  dsimp only
  set d : ℝ := b - (2 * (n : ℝ))⁻¹ - c
  set p : ℝ := (2 : ℝ) - (n : ℝ)
  let v : ℝ → ℝ := fun t ↦ (2 * (n : ℝ))⁻¹ * t ^ 2 + c + d * t ^ p
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hv_c2 : ContDiffAt ℝ 2 v r := by
    have hpoly : ContDiffAt ℝ 2 (fun t : ℝ ↦ (2 * (n : ℝ))⁻¹ * t ^ 2 + c) r :=
      ((contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const).contDiffAt
    have hrpow : ContDiffAt ℝ 2 (fun t : ℝ ↦ d * t ^ p) r :=
      contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hr0)
    exact hpoly.add hrpow
  have hd1_at : ∀ t : ℝ, 0 < t →
      HasDerivAt v ((n : ℝ)⁻¹ * t + d * p * t ^ (p - 1)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa [sq, two_mul] using (hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)
    have h1 : HasDerivAt (fun s : ℝ ↦ (2 * (n : ℝ))⁻¹ * s ^ 2 + c)
        ((2 * (n : ℝ))⁻¹ * (2 * t)) t :=
      (hsq.const_mul ((2 * (n : ℝ))⁻¹)).add_const c
    have h2 : HasDerivAt (fun s : ℝ ↦ d * s ^ p) (d * (p * t ^ (p - 1))) t :=
      by simpa using (((hasDerivAt_id t).rpow_const (p := p) (Or.inl ht0)).const_mul d)
    have hsum := h1.add h2
    have hcoeff : (2 * (n : ℝ))⁻¹ * (2 * t) + d * (p * t ^ (p - 1)) =
        (n : ℝ)⁻¹ * t + d * p * t ^ (p - 1) := by
      field_simp [hn0]
    rwa [hcoeff] at hsum
  have hd1_eq : deriv v r = (n : ℝ)⁻¹ * r + d * p * r ^ (p - 1) := (hd1_at r hr).deriv
  have hd2_at : HasDerivAt (deriv v)
      ((n : ℝ)⁻¹ + d * p * ((p - 1) * r ^ (p - 2))) r := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (n : ℝ)⁻¹ * t) ((n : ℝ)⁻¹ * 1) r :=
      (hasDerivAt_id r).const_mul ((n : ℝ)⁻¹)
    have h2 : HasDerivAt (fun t : ℝ ↦ d * p * t ^ (p - 1))
        (d * p * ((p - 1) * r ^ (p - 1 - 1))) r := by
      simpa using (((hasDerivAt_id r).rpow_const (p := p - 1) (Or.inl hr0)).const_mul (d * p))
    have hsum := h1.add h2
    have hcoeff : (n : ℝ)⁻¹ * 1 + d * p * ((p - 1) * r ^ (p - 1 - 1)) =
        (n : ℝ)⁻¹ + d * p * ((p - 1) * r ^ (p - 2)) := by
      have hexp : p - 1 - 1 = p - 2 := by ring
      rw [hexp]
      ring
    rw [hcoeff] at hsum
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    exact (hd1_at t ht).deriv
  have hd2_eq : deriv (deriv v) r = (n : ℝ)⁻¹ + d * p * ((p - 1) * r ^ (p - 2)) := hd2_at.deriv
  have hrpow_rel : r ^ (p - 1) = r ^ (p - 2) * r := by
    have hexp : p - 1 = (p - 2) + 1 := by ring
    rw [hexp, Real.rpow_add hr, Real.rpow_one]
  refine ⟨hv_c2, ?_⟩
  rw [hd2_eq, hd1_eq, hn1, hrpow_rel]
  have hp1 : p - 1 = -((n : ℝ) - 1) := by simp [p]; ring
  rw [hp1]
  field_simp [hr0, hn0]
  ring

/-- For `3 ≤ n` and every `b c : ℝ` (including arbitrarily negative `c`), the explicit radial
harmonic-plus-quadratic function
`u(x) = (2n)⁻¹ ‖x‖² + c + (b - (2n)⁻¹ - c) ‖x‖^(2 - n)`
is an admissible exterior radial solution for `(traceCone n, traceOp n)` with boundary value `b`
and asymptotic constant `c`, disproving Theorem 1.3. -/
theorem traceOp_exteriorRadialSolution_all_c {n : ℕ} (hn : 3 ≤ n) (b c : ℝ) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      (2 * (n : ℝ))⁻¹ * ‖x‖ ^ 2 + c +
        (b - (2 * (n : ℝ))⁻¹ - c) * ‖x‖ ^ ((2 : ℝ) - (n : ℝ))
    IsExteriorRadialSolution n (traceCone n) (traceOp n) b u ∧
      HasQuadraticAsymptotics n (n : ℝ)⁻¹ c u := by
  have : NeZero n := ⟨by omega⟩
  dsimp only
  set d : ℝ := b - (2 * (n : ℝ))⁻¹ - c
  let v : ℝ → ℝ := fun r ↦ (2 * (n : ℝ))⁻¹ * r ^ 2 + c + d * r ^ ((2 : ℝ) - (n : ℝ))
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ v ‖x‖
  have hu_c1 : ContDiffOn ℝ 1 u (Set.univ \ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro x hx
    have hx1 : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hv_at : ContDiffAt ℝ 2 v ‖x‖ :=
      (radialHarmonicProfile_derivs hn b c ‖x‖ (by linarith)).1
    exact ((contDiffAt_radial hx0 hv_at).of_le (by norm_num)).contDiffWithinAt
  have hu_c2 : ContDiffOn ℝ 2 u
      (Set.univ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro x hx
    have hx1 : 1 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hv_at : ContDiffAt ℝ 2 v ‖x‖ :=
      (radialHarmonicProfile_derivs hn b c ‖x‖ (by linarith)).1
    exact (contDiffAt_radial hx0 hv_at).contDiffWithinAt
  have hu_pde : ∀ x ∈ Set.univ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ (hu : ContDiffAt ℝ 2 u x),
        hessianEigenvalues u x hu ∈ traceCone n ∧ traceOp n (hessianEigenvalues u x hu) = 1 := by
    intro x hx hu_at
    have hx1 : 1 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    obtain ⟨hv_at, hlap⟩ := radialHarmonicProfile_derivs hn b c ‖x‖ (by linarith)
    obtain ⟨σ, hσ⟩ := hessianEigenvalues_radial_perm hx0 hv_at hu_at
    have htr : traceOp n (hessianEigenvalues u x hu_at) = 1 := by
      rw [traceOp_apply, hσ]
      simp only [Function.comp_apply]
      rw [Equiv.sum_comp σ]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)), oneAndConst_zero]
      have herase : ∑ j ∈ Finset.univ.erase (0 : Fin n),
          oneAndConst (deriv (deriv v) ‖x‖) (deriv v ‖x‖ / ‖x‖) j =
          ((n - 1 : ℕ) : ℝ) * (deriv v ‖x‖ / ‖x‖) := by
        have hcongr : ∑ j ∈ Finset.univ.erase (0 : Fin n),
            oneAndConst (deriv (deriv v) ‖x‖) (deriv v ‖x‖ / ‖x‖) j =
            ∑ _ ∈ Finset.univ.erase (0 : Fin n), (deriv v ‖x‖ / ‖x‖) :=
          Finset.sum_congr rfl fun j hj ↦
            oneAndConst_of_ne (Finset.ne_of_mem_erase hj) _ _
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [herase]
      exact hlap
    have hsum_pos : 0 < ∑ j, hessianEigenvalues u x hu_at j := by
      rw [← traceOp_apply, htr]
      exact zero_lt_one
    exact ⟨hsum_pos, htr⟩
  have hu_sol : IsExteriorRadialSolution n (traceCone n) (traceOp n) b u := by
    refine ⟨⟨hu_c1, ⟨hu_c2, fun x hx hu_at ↦ (hu_pde x hx hu_at).1⟩, ⟨v, fun x _ ↦ rfl⟩⟩,
      fun x hx hu_at ↦ (hu_pde x hx hu_at).2, fun x hx ↦ ?_⟩
    have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    simp only [u, v, hx1, one_pow, mul_one, Real.one_rpow, d]
    ring
  have hu_asymp : HasQuadraticAsymptotics n (n : ℝ)⁻¹ c u := by
    rw [hasQuadraticAsymptotics_def]
    have hdiff : (fun x : EuclideanSpace ℝ (Fin n) ↦ u x - (((n : ℝ)⁻¹ / 2) * ‖x‖ ^ 2 + c)) =
        fun x : EuclideanSpace ℝ (Fin n) ↦ d * ‖x‖ ^ ((2 : ℝ) - (n : ℝ)) := by
      ext x
      simp only [u, v, d]
      ring
    rw [hdiff]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left d
  exact ⟨hu_sol, hu_asymp⟩

end Papers.arxiv_2206_09095
