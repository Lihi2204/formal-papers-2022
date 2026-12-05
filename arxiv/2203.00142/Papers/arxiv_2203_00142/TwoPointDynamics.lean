module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Hansol Park, "Mean field
   Kuramoto models on graphs", arXiv:2203.00142v1, https://arxiv.org/abs/2203.00142. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00142.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Two-Point Kuramoto Second-Order Dynamics and Convergence Regimes

Formalization of Section 3.3 (two-point reduction from `Fin 2`, literal `\eqref{F-15-1}`
erratum counterexample, and repaired Proposition 3.3 convergence regimes across `α = 2`,
`α > 2`, and `0 < α < 2`) of `arXiv:2203.00142v1` (*Mean field Kuramoto models on graphs* by
Wuchen Li and Hansol Park) under standard Lean axioms. Section 4 and Example 4.1 are formalized in
`Papers/arxiv_2203_00142/TwoPointAction.lean`.

## Main declarations

* `Papers.arxiv_2203_00142.twoPointHamiltonian`,
  `Papers.arxiv_2203_00142.SolvesTwoPointSecondOrder`,
  `Papers.arxiv_2203_00142.SolvesTwoPointSecondOrderOn`,
  `Papers.arxiv_2203_00142.SolvesTwoPointLiteralF151`: two-point Hamiltonian, repaired
  scalar second-order Kuramoto ODE, and literal `\eqref{F-15-1}`.
* `Papers.arxiv_2203_00142.solvesCompleteSecondOrder_finTwo_to_twoPoint`,
  `Papers.arxiv_2203_00142.discreteHamiltonian_top_finTwo`: two-vertex reduction from `Fin 2`.
* `Papers.arxiv_2203_00142.literalF151_hamiltonian_deriv_and_invariant`: `\eqref{F-15-1}`
  erratum invariant analysis (concrete `κ`-general counterexamples live in
  `Papers.arxiv_2203_00142.TwoPointWitnesses`).
* `Papers.arxiv_2203_00142.twoPointSecondOrder_pos_strictMono_tendsto_one`,
  `Papers.arxiv_2203_00142.twoPointSecondOrder_pow_two_exp_decay`,
  `Papers.arxiv_2203_00142.twoPointSecondOrder_pow_gt_two_alg_decay`,
  `Papers.arxiv_2203_00142.twoPointSecondOrder_pow_lt_two_finite_time`: repaired Proposition 3.3
  convergence regimes (ODE non-vacuity witnesses live in
  `Papers.arxiv_2203_00142.TwoPointWitnesses`).

## Source correspondence

- Source file: `perturbation_220301_.tex` (`arXiv:2203.00142v1`).
- Section 3.3 (, `\eqref{F-15-1}`–`\eqref{F-15-3}`, Proposition 3.3).

## Formalization Notes

See `README.md#formalization-notes` for the verified counterexample and repair for literal
`\eqref{F-15-1}` (missing `1/2` in Section 3.3).
-/

public section

namespace Papers.arxiv_2203_00142

open Set Filter Topology ProbabilityTheory
open scoped BigOperators

section TwoPointReduction

/-- Two-point Hamiltonian `\eqref{F-15-2}`:
`\mathcal{H}(r, S) = (\theta(r)/2)(S^2 - \kappa^2(2r-1)^2)`. -/
noncomputable def twoPointHamiltonian (κ : ℝ) (θ : ℝ → ℝ) (r S : ℝ) : ℝ :=
  (θ r / 2) * (S ^ 2 - κ ^ 2 * (2 * r - 1) ^ 2)

lemma twoPointHamiltonian_def (κ : ℝ) (θ : ℝ → ℝ) (r S : ℝ) :
    twoPointHamiltonian κ θ r S = (θ r / 2) * (S ^ 2 - κ ^ 2 * (2 * r - 1) ^ 2) := by rfl

/-- Repaired scalar two-point second-order Kuramoto ODE system on `[0, ∞)` (matching Section 4
L949 specialized to `ℱ(r) = -(κ/2)(r^2 + (1-r)^2)`). -/
structure SolvesTwoPointSecondOrder (κ : ℝ) (θ : ℝ → ℝ) (r S : ℝ → ℝ) : Prop where
  deriv_r : ∀ t ≥ 0, HasDerivAt r (S t * θ (r t)) t
  deriv_S : ∀ t ≥ 0, HasDerivAt S
    (2 * κ ^ 2 * (2 * r t - 1) * θ (r t) -
      (1 / 2 : ℝ) * (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * deriv θ (r t)) t

/-- Interval-restricted repaired scalar two-point second-order Kuramoto ODE on `Icc 0 T`. -/
structure SolvesTwoPointSecondOrderOn (T κ : ℝ) (θ : ℝ → ℝ) (r S : ℝ → ℝ) : Prop where
  deriv_r : ∀ t ∈ Icc 0 T, HasDerivAt r (S t * θ (r t)) t
  deriv_S : ∀ t ∈ Icc 0 T, HasDerivAt S
    (2 * κ ^ 2 * (2 * r t - 1) * θ (r t) -
      (1 / 2 : ℝ) * (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * deriv θ (r t)) t

lemma SolvesTwoPointSecondOrder.on {T κ : ℝ} {θ : ℝ → ℝ} {r S : ℝ → ℝ}
    (hsol : SolvesTwoPointSecondOrder κ θ r S) : SolvesTwoPointSecondOrderOn T κ θ r S :=
  ⟨fun t ht ↦ hsol.deriv_r t ht.1, fun t ht ↦ hsol.deriv_S t ht.1⟩

/-- Literal printed equation `\eqref{F-15-1}` (L704–707), missing the `1/2` factor on
`(S^2 - κ^2(2r-1)^2) θ'(r)`. -/
structure SolvesTwoPointLiteralF151 (κ : ℝ) (θ : ℝ → ℝ) (r S : ℝ → ℝ) : Prop where
  deriv_r : ∀ t ≥ 0, HasDerivAt r (S t * θ (r t)) t
  deriv_S : ∀ t ≥ 0, HasDerivAt S
    (2 * κ ^ 2 * (2 * r t - 1) * θ (r t) -
      (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * deriv θ (r t)) t

private lemma const_of_hasDerivAt_zero_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt g 0 t) : g b = g a := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) hlt
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
    rcases div_eq_zero_iff.mp hc.symm with hsub | h0
    · exact sub_eq_zero.mp hsub
    · exact absurd h0 (sub_ne_zero.mpr hlt.ne')

private lemma mvt_le_of_hasDerivAt_le {g g' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Ico a b, HasDerivAt g (g' t) t) (hcont_b : ContinuousWithinAt g (Iic b) b)
    (hub : ∀ t ∈ Ioo a b, g' t ≤ M) : g b - g a ≤ M * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hcont : ContinuousOn g (Icc a b) := fun t ht ↦ (eq_or_lt_of_le ht.2).elim
      (fun h ↦ by subst h; exact hcont_b.mono Icc_subset_Iic_self)
      (fun h ↦ (hd t ⟨ht.1, h⟩).continuousAt.continuousWithinAt)
    obtain ⟨c, hc, hceq⟩ :=
      exists_hasDerivAt_eq_slope g g' hlt hcont fun t ht ↦ hd t ⟨ht.1.le, ht.2⟩
    have h1 := mul_le_mul_of_nonneg_right (hceq.symm ▸ hub c hc) (sub_pos.mpr hlt).le
    rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at h1

private lemma mvt_ge_of_le_hasDerivAt {g g' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Ico a b, HasDerivAt g (g' t) t) (hcont_b : ContinuousWithinAt g (Iic b) b)
    (hlb : ∀ t ∈ Ioo a b, m ≤ g' t) : m * (b - a) ≤ g b - g a := by
  have h := mvt_le_of_hasDerivAt_le (g := fun t ↦ -g t) (g' := fun t ↦ -g' t) (M := -m) hab
    (fun t ht ↦ (hd t ht).neg) hcont_b.neg (fun t ht ↦ neg_le_neg (hlb t ht))
  linarith

private lemma deriv_theta_diag {θ : ℝ → ℝ → ℝ} {x : ℝ}
    (hθ : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2) (x, 1 - x)) :
    deriv (fun u ↦ θ u (1 - u)) x = partialTheta1 θ x (1 - x) - partialTheta2 θ x (1 - x) := by
  have hd := hasDerivAt_theta_comp hθ (hasDerivAt_id x) ((hasDerivAt_id x).const_sub 1)
  change HasDerivAt (fun u ↦ θ u (1 - u)) _ x at hd
  rw [hd.deriv]; simp only [id_eq]; ring

private lemma partialDeriv_finTwo_kuramoto {κ : ℝ} {θ : ℝ → ℝ → ℝ} {η : Fin 2 → ℝ}
    (hθsym : ∀ x y, θ x y = θ y x)
    (hθ : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2) (η 0, η 1)) :
    partialDeriv (fun ζ : Fin 2 → ℝ ↦
        (κ ^ 2 / 4) * ∑ k : Fin 2, ∑ l : Fin 2, (ζ k - ζ l) ^ 2 * θ (ζ k) (ζ l)) η 0 =
      κ ^ 2 * (η 0 - η 1) * θ (η 0) (η 1) +
        (1 / 2 : ℝ) * κ ^ 2 * (η 0 - η 1) ^ 2 * partialTheta1 θ (η 0) (η 1) ∧
    partialDeriv (fun ζ : Fin 2 → ℝ ↦
        (κ ^ 2 / 4) * ∑ k : Fin 2, ∑ l : Fin 2, (ζ k - ζ l) ^ 2 * θ (ζ k) (ζ l)) η 1 =
      -κ ^ 2 * (η 0 - η 1) * θ (η 0) (η 1) +
        (1 / 2 : ℝ) * κ ^ 2 * (η 0 - η 1) ^ 2 * partialTheta2 θ (η 0) (η 1) := by
  have hfun : (fun ζ : Fin 2 → ℝ ↦
      (κ ^ 2 / 4) * ∑ k : Fin 2, ∑ l : Fin 2, (ζ k - ζ l) ^ 2 * θ (ζ k) (ζ l)) =
      fun ζ : Fin 2 → ℝ ↦ (κ ^ 2 / 2) * (ζ 0 - ζ 1) ^ 2 * θ (ζ 0) (ζ 1) := by
    ext ζ; simp [Fin.sum_univ_two, hθsym (ζ 1) (ζ 0)]; ring
  rw [hfun]
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hsq := (((p0.hasFDerivAt (x := η)).fun_sub (p1.hasFDerivAt (x := η))).pow 2).const_mul
    (κ ^ 2 / 2)
  have hθF := hθ.hasFDerivAt
  have hθf := hθF.comp η ((p0.hasFDerivAt (x := η)).prodMk (p1.hasFDerivAt (x := η)))
  change HasFDerivAt (fun ζ : Fin 2 → ℝ ↦ θ (ζ 0) (ζ 1))
    (fderiv ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2) (η 0, η 1) ∘L (p0.prod p1)) η at hθf
  have h1 : fderiv ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2) (η 0, η 1) (1, 0) =
      partialTheta1 θ (η 0) (η 1) := by
    have hdx := hθF.comp_hasDerivAt (η 0)
      (((hasDerivAt_id (η 0)).prodMk (hasDerivAt_const (η 0) (η 1))) :
        HasDerivAt (fun u ↦ (u, η 1)) (1, 0) (η 0))
    change HasDerivAt (fun u ↦ θ u (η 1)) _ (η 0) at hdx; rw [partialTheta1_def, hdx.deriv]
  have h2 : fderiv ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2) (η 0, η 1) (0, 1) =
      partialTheta2 θ (η 0) (η 1) := by
    have hdy := hθF.comp_hasDerivAt (η 1)
      (((hasDerivAt_const (η 1) (η 0)).prodMk (hasDerivAt_id (η 1))) :
        HasDerivAt (fun v ↦ (η 0, v)) (0, 1) (η 1))
    change HasDerivAt (fun v ↦ θ (η 0) v) _ (η 1) at hdy; rw [partialTheta2_def, hdy.deriv]
  have he0 : (p0.prod p1) (Pi.single (0 : Fin 2) (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp [p0, p1]
  have he1 : (p0.prod p1) (Pi.single (1 : Fin 2) (1 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [p0, p1]
  have hprod : HasFDerivAt
      (fun ζ : Fin 2 → ℝ ↦ (κ ^ 2 / 2) * (ζ 0 - ζ 1) ^ 2 * θ (ζ 0) (ζ 1)) _ η :=
    hsq.fun_mul hθf
  rw [partialDeriv_def, partialDeriv_def, hprod.fderiv]
  constructor
  · simp [he0, h1, p0, p1]; ring
  · simp [he1, h2, p0, p1]; ring

/-- **Section 3.3 two-vertex reduction**: a solution `(ρ, S)` of `SolvesCompleteSecondOrder` on
`Fin 2` with `ρ 0 0 + ρ 0 1 = 1` and symmetric `C¹` weight `θ` preserves `ρ t 0 + ρ t 1 = 1` and
reduces `(r, S_diff) = (ρ · 0, S · 0 - S · 1)` to `SolvesTwoPointSecondOrder` (Section 4 L949). -/
theorem solvesCompleteSecondOrder_finTwo_to_twoPoint {κ : ℝ} {θ : ℝ → ℝ → ℝ}
    {ρ S : ℝ → Fin 2 → ℝ} (hθsym : ∀ x y, θ x y = θ y x) (hsum0 : ρ 0 0 + ρ 0 1 = 1)
    (hθdiff : ∀ t ≥ 0, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ θ p.1 p.2) (ρ t 0, ρ t 1))
    (hsol : SolvesCompleteSecondOrder κ θ ρ S) :
    (∀ t ≥ 0, ρ t 0 + ρ t 1 = 1) ∧
      SolvesTwoPointSecondOrder κ (fun u ↦ θ u (1 - u))
        (fun t ↦ ρ t 0) (fun t ↦ S t 0 - S t 1) := by
  have hsum : ∀ t ≥ 0, ρ t 0 + ρ t 1 = 1 := fun t ht ↦ by
    rw [← hsum0]
    refine const_of_hasDerivAt_zero_Icc (g := fun u ↦ ρ u 0 + ρ u 1) ht fun s hs ↦
      ((hsol.deriv_rho s hs.1 0).add (hsol.deriv_rho s hs.1 1)).congr_deriv ?_
    simp [Fin.sum_univ_two, hθsym (ρ s 1) (ρ s 0)]; ring
  refine ⟨hsum, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hr1 : ρ t 1 = 1 - ρ t 0 := by linarith [hsum t ht]
    exact (hsol.deriv_rho t ht 0).congr_deriv (by simp [Fin.sum_univ_two, hr1])
  · have hr1 : ρ t 1 = 1 - ρ t 0 := by linarith [hsum t ht]
    have hpd := partialDeriv_finTwo_kuramoto (κ := κ) hθsym (hθdiff t ht)
    have hderiv_th := deriv_theta_diag (by simpa [hr1] using hθdiff t ht)
    have hswap := (partialTheta2_eq_partialTheta1_swap hθsym (ρ t 0) (ρ t 1)).symm
    refine ((hsol.deriv_S t ht 0).sub (hsol.deriv_S t ht 1)).congr_deriv ?_
    rw [hpd.1, hpd.2]; simp only [Fin.sum_univ_two]; rw [hswap, hderiv_th, hr1]; ring

/-- The complete-graph `Fin 2` discrete Hamiltonian equals `twoPointHamiltonian` under
`ρ 0 + ρ 1 = 1`. -/
theorem discreteHamiltonian_top_finTwo {κ : ℝ} {θ : ℝ → ℝ → ℝ} {ρ S : Fin 2 → ℝ}
    (hθsym : ∀ x y, θ x y = θ y x) (hsum : ρ 0 + ρ 1 = 1) :
    discreteHamiltonian (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1) θ
        (kuramotoGraphPotential κ 1) ρ S =
      twoPointHamiltonian κ (fun u ↦ θ u (1 - u)) (ρ 0) (S 0 - S 1) := by
  classical
  have hn0 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by ext j; fin_cases j <;> simp
  have hn1 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by ext j; fin_cases j <;> simp
  have hr1 : ρ 1 = 1 - ρ 0 := by linarith
  rw [discreteHamiltonian_def, twoPointHamiltonian_def, Fin.sum_univ_two, hn0, hn1]
  simp [partialDeriv_kuramotoGraphPotential, hθsym (1 - ρ 0) (ρ 0), hr1]; ring

private lemma hasDerivAt_twoPoint_quad {κ : ℝ} {r S : ℝ → ℝ} {t r' S' : ℝ}
    (hr : HasDerivAt r r' t) (hS : HasDerivAt S S' t) :
    HasDerivAt (fun s ↦ S s ^ 2 - κ ^ 2 * (2 * r s - 1) ^ 2)
      (2 * S t * S' - 4 * κ ^ 2 * (2 * r t - 1) * r') t :=
  (((hS.fun_pow 2).congr_deriv (by ring) : HasDerivAt (fun s ↦ S s ^ 2) (2 * S t * S') t).fun_sub
    ((((hr.const_mul 2).sub_const 1).fun_pow 2).const_mul (κ ^ 2))).congr_deriv (by ring)

/-- Along any solution of literal `\eqref{F-15-1}`, the Hamiltonian satisfies
`d/dt H = -(1/2) θ(r) θ'(r) S (S^2 - κ^2 (2r-1)^2)` and is not conserved in general; instead,
`θ(r)^2 (S^2 - κ^2 (2r-1)^2)` is conserved. -/
theorem literalF151_hamiltonian_deriv_and_invariant {κ : ℝ} {θ r S : ℝ → ℝ}
    (hsol : SolvesTwoPointLiteralF151 κ θ r S) (hθdiff : ∀ t ≥ 0, DifferentiableAt ℝ θ (r t)) :
    (∀ t ≥ 0, HasDerivAt (fun s ↦ twoPointHamiltonian κ θ (r s) (S s))
      (-(1 / 2 : ℝ) * θ (r t) * deriv θ (r t) * S t *
        (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2)) t) ∧
    (∀ t ≥ 0, θ (r t) ^ 2 * (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) =
      θ (r 0) ^ 2 * (S 0 ^ 2 - κ ^ 2 * (2 * r 0 - 1) ^ 2)) := by
  have hθc : ∀ t ≥ 0, HasDerivAt (fun s ↦ θ (r s)) (deriv θ (r t) * (S t * θ (r t))) t :=
    fun t ht ↦ (hθdiff t ht).hasDerivAt.comp t (hsol.deriv_r t ht)
  have hq : ∀ t ≥ 0, HasDerivAt (fun s ↦ S s ^ 2 - κ ^ 2 * (2 * r s - 1) ^ 2)
      (2 * S t * (2 * κ ^ 2 * (2 * r t - 1) * θ (r t) -
          (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * deriv θ (r t)) -
        4 * κ ^ 2 * (2 * r t - 1) * (S t * θ (r t))) t :=
    fun t ht ↦ hasDerivAt_twoPoint_quad (hsol.deriv_r t ht) (hsol.deriv_S t ht)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ const_of_hasDerivAt_zero_Icc
      (g := fun u ↦ θ (r u) ^ 2 * (S u ^ 2 - κ ^ 2 * (2 * r u - 1) ^ 2)) ht fun s hs ↦
      ((hθc s hs.1).fun_pow 2 |>.fun_mul (hq s hs.1)).congr_deriv (by ring)⟩
  have heq : (fun s ↦ twoPointHamiltonian κ θ (r s) (S s)) =
      fun s ↦ (θ (r s) / 2) * (S s ^ 2 - κ ^ 2 * (2 * r s - 1) ^ 2) :=
    funext fun s ↦ twoPointHamiltonian_def κ θ (r s) (S s)
  rw [heq]; exact (((hθc t ht).div_const 2).fun_mul (hq t ht)).congr_deriv (by ring)
/-- Conservation of `twoPointHamiltonian` along `SolvesTwoPointSecondOrderOn T κ θ r S`. -/
theorem twoPointSecondOrderOn_hamiltonian_const {T κ : ℝ} {θ r S : ℝ → ℝ}
    (hsol : SolvesTwoPointSecondOrderOn T κ θ r S)
    (hθdiff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ θ (r t)) :
    ∀ t ∈ Icc 0 T, twoPointHamiltonian κ θ (r t) (S t) = twoPointHamiltonian κ θ (r 0) (S 0) :=
  fun t ht ↦ const_of_hasDerivAt_zero_Icc (g := fun u ↦ twoPointHamiltonian κ θ (r u) (S u))
    ht.1 fun s hs ↦ by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hθs := (hθdiff s hsT).hasDerivAt.comp s (hsol.deriv_r s hsT)
    change HasDerivAt (fun u ↦ θ (r u)) _ s at hθs
    have hq := hasDerivAt_twoPoint_quad (κ := κ) (hsol.deriv_r s hsT) (hsol.deriv_S s hsT)
    have heq : (fun u ↦ twoPointHamiltonian κ θ (r u) (S u)) =
        fun u ↦ (θ (r u) / 2) * (S u ^ 2 - κ ^ 2 * (2 * r u - 1) ^ 2) :=
      funext fun u ↦ twoPointHamiltonian_def κ θ (r u) (S u)
    rw [heq]; exact ((hθs.div_const 2).fun_mul hq).congr_deriv (by ring)

/-- Conservation of `twoPointHamiltonian` along `SolvesTwoPointSecondOrder κ θ r S`. -/
theorem twoPointSecondOrder_hamiltonian_const {κ : ℝ} {θ r S : ℝ → ℝ}
    (hsol : SolvesTwoPointSecondOrder κ θ r S) (hθdiff : ∀ t ≥ 0, DifferentiableAt ℝ θ (r t)) :
    ∀ t ≥ 0, twoPointHamiltonian κ θ (r t) (S t) = twoPointHamiltonian κ θ (r 0) (S 0) :=
  fun t ht ↦ twoPointSecondOrderOn_hamiltonian_const hsol.on
    (fun s hs ↦ hθdiff s hs.1) t ⟨ht, le_rfl⟩

private lemma tendsto_atTop_of_Ici {f : ℝ → ℝ} {L : ℝ}
    (h : Tendsto (fun t : Ici (0 : ℝ) ↦ f t.1) atTop (𝓝 L)) : Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at h ⊢; intro ε hε; obtain ⟨⟨M, _⟩, hM⟩ := h ε hε
  exact ⟨max M 0, fun t ht ↦ hM ⟨t, (le_max_right M 0).trans ht⟩ ((le_max_left M 0).trans ht)⟩

private lemma twoPoint_bootstrap_Ico {T κ : ℝ} {θ r S : ℝ → ℝ} (hT : 0 < T)
    (hsol : SolvesTwoPointSecondOrderOn T κ θ r S) (hr0 : r 0 ∈ Ioo 0 1) (hS0 : 0 < S 0)
    (hH0 : 0 < twoPointHamiltonian κ θ (r 0) (S 0)) (hθ_pos : ∀ u ∈ Ioo 0 1, 0 < θ u)
    (hθ_diff : ∀ u ∈ Ioo 0 1, DifferentiableAt ℝ θ u) (hlt : ∀ t ∈ Ico 0 T, r t < 1) :
    ∀ t ∈ Ico 0 T, r 0 ≤ r t ∧ r t ∈ Ioo 0 1 ∧ 0 < θ (r t) ∧ 0 < S t ∧
      twoPointHamiltonian κ θ (r t) (S t) = twoPointHamiltonian κ θ (r 0) (S 0) ∧
      0 < S t * θ (r t) := by
  have hcheck : ∀ {t : ℝ}, 0 < t → t ≤ T → (∀ s ∈ Ico 0 t, r s ∈ Ioo 0 1) →
      ∀ s ∈ Ico 0 t, twoPointHamiltonian κ θ (r s) (S s) =
          twoPointHamiltonian κ θ (r 0) (S 0) ∧ 0 < S s ∧ 0 < S s * θ (r s) := by
    intro t _ ht_T hbox
    have hHc : ∀ s ∈ Ico 0 t,
        twoPointHamiltonian κ θ (r s) (S s) = twoPointHamiltonian κ θ (r 0) (S 0) := fun s hs ↦
      twoPointSecondOrderOn_hamiltonian_const
        ⟨fun u hu ↦ hsol.deriv_r u ⟨hu.1, hu.2.trans (hs.2.le.trans ht_T)⟩,
         fun u hu ↦ hsol.deriv_S u ⟨hu.1, hu.2.trans (hs.2.le.trans ht_T)⟩⟩
        (fun u hu ↦ hθ_diff (r u) (hbox u ⟨hu.1, hu.2.trans_lt hs.2⟩)) s ⟨hs.1, le_rfl⟩
    have hSpos : ∀ s ∈ Ico 0 t, 0 < S s := fun s hs ↦ by
      by_contra hle
      have hSc : ContinuousOn S (Icc 0 s) := fun u hu ↦
        (hsol.deriv_S u ⟨hu.1, hu.2.trans (hs.2.le.trans ht_T)⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hs.1 hSc ⟨not_lt.mp hle, hS0.le⟩
      have hH := hHc c ⟨hc.1, hc.2.trans_lt hs.2⟩
      rw [twoPointHamiltonian_def, hc0, zero_pow two_ne_zero, zero_sub] at hH
      have hθs := hθ_pos (r c) (hbox c ⟨hc.1, hc.2.trans_lt hs.2⟩)
      have hneg : -(κ ^ 2 * (2 * r c - 1) ^ 2) ≤ 0 := neg_nonpos.mpr (by positivity)
      linarith [mul_nonpos_of_nonneg_of_nonpos (half_pos hθs).le hneg]
    exact fun s hs ↦ ⟨hHc s hs, hSpos s hs, mul_pos (hSpos s hs) (hθ_pos (r s) (hbox s hs))⟩
  have hr_pos : ∀ t ∈ Ico 0 T, 0 < r t := fun t ht ↦ by
    by_contra hle0
    have hr_c : ContinuousOn r (Icc 0 t) := fun s hs ↦
      (hsol.deriv_r s ⟨hs.1, hs.2.trans ht.2.le⟩).continuousAt.continuousWithinAt
    let Sbad : Set ℝ := {s ∈ Icc 0 t | r s ≤ 0}
    have hbdd : BddBelow Sbad := ⟨0, fun _ hx ↦ hx.1.1⟩
    let t₀ : ℝ := sInf Sbad
    have ht₀ := (hr_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, not_lt.mp hle0⟩ hbdd
    have ht₀_le : r t₀ ≤ 0 := ht₀.2
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1.1
      (fun h0 ↦ by rw [← h0] at ht₀_le; linarith [hr0.1, ht₀_le])
    have hc := hcheck ht₀_pos (ht₀.1.2.trans ht.2.le) fun s hs ↦
      ⟨by
          by_contra hle
          exact (not_le_of_gt hs.2)
            (csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans ht₀.1.2⟩, not_lt.mp hle⟩),
        hlt s ⟨hs.1, hs.2.trans (ht₀.1.2.trans_lt ht.2)⟩⟩
    have hge := mvt_ge_of_le_hasDerivAt (g := r) (g' := fun s ↦ S s * θ (r s)) (m := 0)
      ht₀_pos.le (fun s hs ↦ hsol.deriv_r s ⟨hs.1, hs.2.le.trans (ht₀.1.2.trans ht.2.le)⟩)
      (hsol.deriv_r t₀ ⟨ht₀_pos.le, ht₀.1.2.trans ht.2.le⟩).continuousAt.continuousWithinAt
      fun c hcm ↦ (hc c ⟨hcm.1.le, hcm.2⟩).2.2.le
    linarith [hr0.1, ht₀_le]
  have hc := hcheck hT le_rfl (fun t ht ↦ ⟨hr_pos t ht, hlt t ht⟩)
  intro t ht
  have hge := mvt_ge_of_le_hasDerivAt (g := r) (g' := fun s ↦ S s * θ (r s)) (m := 0) ht.1
    (fun s hs ↦ hsol.deriv_r s ⟨hs.1, hs.2.le.trans ht.2.le⟩)
    (hsol.deriv_r t ⟨ht.1, ht.2.le⟩).continuousAt.continuousWithinAt
    fun c hcm ↦ (hc c ⟨hcm.1.le, hcm.2.trans ht.2⟩).2.2.le
  exact ⟨by linarith, ⟨hr_pos t ht, hlt t ht⟩, hθ_pos (r t) ⟨hr_pos t ht, hlt t ht⟩,
    (hc t ht).2.1, (hc t ht).1, (hc t ht).2.2⟩

/-- **Repaired Proposition 3.3 (Part 1: positivity, strict monotonicity, and convergence to `1`)**:
for a global solution `(r, S)` of `SolvesTwoPointSecondOrder κ θ r S` with `r 0 ∈ Ioo 0 1`,
`0 < S 0`, `0 < H₀`, `θ > 0` and differentiable on `Ioo 0 1`, and `lim_{u → 1⁻} θ(u) = 0`:
for all `t ≥ 0`, `r t ∈ [r 0, 1)`, `0 < S t`, `r` is strictly increasing on `[0, ∞)`, and
`lim_{t → ∞} r(t) = 1`. -/
theorem twoPointSecondOrder_pos_strictMono_tendsto_one {κ : ℝ} {θ r S : ℝ → ℝ}
    (hsol : SolvesTwoPointSecondOrder κ θ r S) (hr0 : r 0 ∈ Ioo 0 1) (hS0 : 0 < S 0)
    (hH0 : 0 < twoPointHamiltonian κ θ (r 0) (S 0)) (hθ_pos : ∀ u ∈ Ioo 0 1, 0 < θ u)
    (hθ_diff : ∀ u ∈ Ioo 0 1, DifferentiableAt ℝ θ u) (hθ_lim : Tendsto θ (𝓝[<] 1) (𝓝 0)) :
    (∀ t ≥ 0, r 0 ≤ r t ∧ r t < 1 ∧ 0 < S t ∧ 0 < θ (r t) ∧
      twoPointHamiltonian κ θ (r t) (S t) = twoPointHamiltonian κ θ (r 0) (S 0)) ∧
    StrictMonoOn r (Ici 0) ∧ Tendsto r atTop (𝓝 1) := by
  have hr_lt : ∀ t ≥ 0, r t < 1 := fun T hT ↦ by
    by_contra hnot
    let Sbad : Set ℝ := {t ∈ Icc 0 T | 1 ≤ r t}
    have hbdd : BddBelow Sbad := ⟨0, fun _ hx ↦ hx.1.1⟩
    let t₀ : ℝ := sInf Sbad
    have hr_c : ContinuousOn r (Icc 0 T) := fun s hs ↦
      (hsol.deriv_r s hs.1).continuousAt.continuousWithinAt
    have ht₀ := (hr_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨T, ⟨hT, le_rfl⟩, not_lt.mp hnot⟩ hbdd
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1.1
      (fun h0 ↦ by have : 1 ≤ r 0 := h0 ▸ ht₀.2; linarith [hr0.2])
    have hbefore : ∀ s ∈ Ico 0 t₀, r s < 1 := fun s hs ↦ by
      by_contra hge; exact (not_le_of_gt hs.2)
        (csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans ht₀.1.2⟩, not_lt.mp hge⟩)
    have hboot := twoPoint_bootstrap_Ico ht₀_pos hsol.on hr0 hS0 hH0 hθ_pos hθ_diff hbefore
    have hr_ct₀ := (hsol.deriv_r t₀ ht₀.1.1).continuousAt.continuousWithinAt (s := Iio t₀)
    have hr_eq_1 : r t₀ = 1 := le_antisymm (le_of_tendsto hr_ct₀.tendsto (by
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs; exact (hbefore s ⟨hs.1.le, hs.2⟩).le))
      ht₀.2
    have hmap : Tendsto r (𝓝[<] t₀) (𝓝[<] 1) := tendsto_nhdsWithin_iff.mpr
      ⟨hr_eq_1 ▸ hr_ct₀.tendsto, by
        filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs; exact hbefore s ⟨hs.1.le, hs.2⟩⟩
    have hS_t : Tendsto (fun s ↦ S s ^ 2 - κ ^ 2 * (2 * r s - 1) ^ 2) (𝓝[<] t₀)
        (𝓝 (S t₀ ^ 2 - κ ^ 2 * (2 * r t₀ - 1) ^ 2)) :=
      (((hsol.deriv_S t₀ ht₀.1.1).continuousAt.fun_pow 2).fun_sub
        (continuousAt_const.fun_mul (((continuousAt_const.fun_mul
          (hsol.deriv_r t₀ ht₀.1.1).continuousAt).fun_sub
          continuousAt_const).fun_pow 2))).tendsto.mono_left nhdsWithin_le_nhds
    have hH_t : Tendsto (fun s ↦ twoPointHamiltonian κ θ (r s) (S s)) (𝓝[<] t₀) (𝓝 0) := by
      have heq : (fun s ↦ twoPointHamiltonian κ θ (r s) (S s)) =
          fun s ↦ (θ (r s) / 2) * (S s ^ 2 - κ ^ 2 * (2 * r s - 1) ^ 2) :=
        funext fun s ↦ twoPointHamiltonian_def κ θ (r s) (S s)
      rw [heq]; simpa using ((hθ_lim.comp hmap).div_const 2).mul hS_t
    have hH_c : Tendsto (fun s ↦ twoPointHamiltonian κ θ (r s) (S s)) (𝓝[<] t₀)
        (𝓝 (twoPointHamiltonian κ θ (r 0) (S 0))) := tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs
      exact (hboot s ⟨hs.1.le, hs.2⟩).2.2.2.2.1.symm)
    linarith [tendsto_nhds_unique hH_c hH_t]
  have hboot_all : ∀ t ≥ 0, r 0 ≤ r t ∧ r t < 1 ∧ 0 < S t ∧ 0 < θ (r t) ∧
      twoPointHamiltonian κ θ (r t) (S t) = twoPointHamiltonian κ θ (r 0) (S 0) ∧
      0 < S t * θ (r t) := fun t ht ↦
    let hb := twoPoint_bootstrap_Ico (by linarith : 0 < t + 1) hsol.on hr0 hS0 hH0
      hθ_pos hθ_diff (fun s hs ↦ hr_lt s hs.1) t ⟨ht, by linarith⟩
    ⟨hb.1, hr_lt t ht, hb.2.2.2.1, hb.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2⟩
  have hmono : StrictMonoOn r (Ici 0) := fun a ha b hb hab ↦ by
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope r (fun u ↦ S u * θ (r u)) hab
      (fun s hs ↦ (hsol.deriv_r s (ha.trans hs.1)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hsol.deriv_r s (ha.trans hs.1.le))
    have h1 := mul_pos (hc_eq.symm ▸ (hboot_all c (ha.trans hc.1.le)).2.2.2.2.2) (sub_pos.mpr hab)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')] at h1; linarith
  refine ⟨fun t ht ↦ let hb := hboot_all t ht; ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩,
    hmono, ?_⟩
  let L : ℝ := ⨆ t : Ici (0 : ℝ), r t.1
  have hbdd : BddAbove (Set.range fun t : Ici (0 : ℝ) ↦ r t.1) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (hr_lt t.1 t.2).le⟩
  have htend_L := tendsto_atTop_of_Ici
    (tendsto_atTop_ciSup (fun (a b : Ici (0 : ℝ)) hab ↦ hmono.monotoneOn a.2 b.2 hab) hbdd)
  rcases (ciSup_le fun t : Ici (0 : ℝ) ↦ (hr_lt t.1 t.2).le).eq_or_lt with hL1 | hL_lt
  · exact (hL1 : L = 1) ▸ htend_L
  · exfalso
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨r 0, left_mem_Icc.mpr (le_ciSup hbdd ⟨0, le_rfl⟩)⟩
      (fun u hu ↦ (hθ_diff u
        ⟨hr0.1.trans_le hu.1, hu.2.trans_lt hL_lt⟩).continuousAt.continuousWithinAt)
    let c₀ : ℝ := Real.sqrt (2 * twoPointHamiltonian κ θ (r 0) (S 0) * θ u₀)
    have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hH0)
      (hθ_pos u₀ ⟨hr0.1.trans_le hu₀_mem.1, hu₀_mem.2.trans_lt hL_lt⟩))
    have hderiv_lb : ∀ t ≥ 0, c₀ ≤ S t * θ (r t) := fun t ht ↦ by
      have hb := hboot_all t ht
      have hθ_ge : θ u₀ ≤ θ (r t) := hu₀_min ⟨hb.1, le_ciSup hbdd ⟨t, ht⟩⟩
      have hH_eq : (θ (r t) / 2) * (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) =
          twoPointHamiltonian κ θ (r 0) (S 0) := by rw [← twoPointHamiltonian_def, hb.2.2.2.2.1]
      have hnn : 0 ≤ κ ^ 2 * (2 * r t - 1) ^ 2 := by positivity
      have hS2 : 2 * twoPointHamiltonian κ θ (r 0) (S 0) ≤ S t ^ 2 * θ (r t) := by nlinarith
      have hsq : 2 * twoPointHamiltonian κ θ (r 0) (S 0) * θ u₀ ≤ (S t * θ (r t)) ^ 2 :=
        calc 2 * twoPointHamiltonian κ θ (r 0) (S 0) * θ u₀
            ≤ 2 * twoPointHamiltonian κ θ (r 0) (S 0) * θ (r t) :=
              mul_le_mul_of_nonneg_left hθ_ge (by linarith)
          _ ≤ (S t ^ 2 * θ (r t)) * θ (r t) := mul_le_mul_of_nonneg_right hS2 hb.2.2.2.1.le
          _ = (S t * θ (r t)) ^ 2 := by ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hb.2.2.2.2.2.le)
    let T₁ : ℝ := (1 - r 0) / c₀ + 1
    have hT₁_pos : 0 < T₁ := add_pos_of_nonneg_of_pos
      (div_nonneg (sub_pos.mpr hr0.2).le hc₀_pos.le) zero_lt_one
    have hge := mvt_ge_of_le_hasDerivAt (g := r) (g' := fun u ↦ S u * θ (r u)) hT₁_pos.le
      (fun s hs ↦ hsol.deriv_r s hs.1) (hsol.deriv_r T₁ hT₁_pos.le).continuousAt.continuousWithinAt
      (fun s hs ↦ hderiv_lb s hs.1.le)
    have hcalc : c₀ * T₁ = (1 - r 0) + c₀ := by dsimp [T₁]; field_simp [hc₀_pos.ne']
    linarith [hr_lt T₁ hT₁_pos.le]

private lemma hasDerivAt_one_sub_rpow {α u : ℝ} (hu : u < 1) :
    HasDerivAt (fun x ↦ (1 - x) ^ α) (-α * (1 - u) ^ (α - 1)) u :=
  (((hasDerivAt_id u).const_sub 1).rpow_const (Or.inl (sub_pos.mpr hu).ne')).congr_deriv (by simp)

private lemma tendsto_one_sub_rpow_one {α : ℝ} (hα : 0 < α) :
    Tendsto (fun u : ℝ ↦ (1 - u) ^ α) (𝓝[<] 1) (𝓝 0) := by
  have hsub : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝 0) := by
    simpa using ((continuousAt_const (y := (1 : ℝ))).fun_sub
      continuousAt_id).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  simpa [Function.comp_def, Real.zero_rpow hα.ne'] using
    (Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp hsub

private lemma twoPoint_pow_deriv_eq {κ α r S H₀ : ℝ} (hr1 : r < 1) (hS : 0 < S)
    (hH : ((1 - r) ^ α / 2) * (S ^ 2 - κ ^ 2 * (2 * r - 1) ^ 2) = H₀) (hH0 : 0 ≤ H₀) :
    S * (1 - r) ^ α =
      Real.sqrt (2 * H₀ + κ ^ 2 * (2 * r - 1) ^ 2 * (1 - r) ^ α) * (1 - r) ^ (α / 2) := by
  have hu := sub_pos.mpr hr1
  have hrpow_half : Real.sqrt ((1 - r) ^ α) = (1 - r) ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]; ring_nf
  have hsq : (S * (1 - r) ^ α) ^ 2 =
      (2 * H₀ + κ ^ 2 * (2 * r - 1) ^ 2 * (1 - r) ^ α) * (1 - r) ^ α := by rw [← hH]; ring
  rw [← Real.sqrt_sq (mul_pos hS (Real.rpow_pos_of_pos hu α)).le, hsq,
    Real.sqrt_mul (by positivity), hrpow_half]

private lemma hasDerivAt_one_sub_r_sub_half {α : ℝ} {r S : ℝ → ℝ} {t : ℝ}
    (hr1 : r t < 1) (hd : HasDerivAt r (S t * (1 - r t) ^ α) t) :
    HasDerivAt (fun s ↦ (1 - r s) ^ (1 - α / 2))
      ((α / 2 - 1) * (S t * (1 - r t) ^ α) / (1 - r t) ^ (α / 2)) t := by
  have hu := sub_pos.mpr hr1
  refine ((hd.const_sub 1).rpow_const (Or.inl hu.ne')).congr_deriv ?_
  have hexp : (1 - r t) ^ (1 - α / 2 - 1) = ((1 - r t) ^ (α / 2))⁻¹ := by
    rw [← Real.rpow_neg hu.le]; congr 1; ring
  rw [hexp]; ring

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (c * x)) (c * Real.exp (c * t)) t :=
  (((hasDerivAt_const t c).fun_mul (hasDerivAt_id t)).exp).congr_deriv (by simp; ring)

private lemma two_r_sub_one_sq_le_one {r₀ r : ℝ} (h0 : 0 < r₀) (hle : r₀ ≤ r) (h1 : r < 1) :
    (2 * r - 1) ^ 2 ≤ 1 := by nlinarith

/-- **Repaired Proposition 3.3 (`α = 2` exponential convergence)**:
for `θ(u) = (1 - u)^2`, `r 0 ∈ Ioo 0 1`, `0 < S 0`, and `H₀ > 0`, any global solution `(r, S)`
satisfies exact exponential upper and lower bounds with rate `√(2 H₀)` and
`lim_{t → ∞} (1 - r(t)) exp(√(2 H₀) t) = C > 0`. -/
theorem twoPointSecondOrder_pow_two_exp_decay {κ : ℝ} {r S : ℝ → ℝ}
    (hsol : SolvesTwoPointSecondOrder κ (fun u ↦ (1 - u) ^ 2) r S)
    (hr0 : r 0 ∈ Ioo 0 1) (hS0 : 0 < S 0)
    (hH0 : 0 < twoPointHamiltonian κ (fun u ↦ (1 - u) ^ 2) (r 0) (S 0)) :
    let H₀ : ℝ := twoPointHamiltonian κ (fun u ↦ (1 - u) ^ 2) (r 0) (S 0)
    (∀ t ≥ 0,
      (1 - r 0) * Real.exp (-κ ^ 2 * (1 - r 0) ^ 2 / (8 * H₀)) *
          Real.exp (-Real.sqrt (2 * H₀) * t) ≤ 1 - r t ∧
        1 - r t ≤ (1 - r 0) * Real.exp (-Real.sqrt (2 * H₀) * t)) ∧
    ∃ C > 0, Tendsto (fun t ↦ (1 - r t) * Real.exp (Real.sqrt (2 * H₀) * t)) atTop (𝓝 C) := by
  intro H₀; let θ : ℝ → ℝ := fun u ↦ (1 - u) ^ 2
  have hθ_lim : Tendsto θ (𝓝[<] 1) (𝓝 0) := by
    simpa [θ] using (((continuousAt_const (y := (1 : ℝ))).fun_sub continuousAt_id).fun_pow
      2).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  obtain ⟨hpos_all, _, _⟩ := twoPointSecondOrder_pos_strictMono_tendsto_one hsol hr0 hS0 hH0
    (fun _ hu ↦ pow_pos (sub_pos.mpr hu.2) 2) (fun _ _ ↦ (differentiableAt_id.const_sub 1).pow 2)
    hθ_lim
  let ω : ℝ := Real.sqrt (2 * H₀)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (mul_pos two_pos hH0)
  have hω_sq : ω ^ 2 = 2 * H₀ := Real.sq_sqrt (mul_pos two_pos hH0).le
  have hr_eq : ∀ t ≥ 0, ω * (1 - r t) ≤ S t * θ (r t) ∧
      S t * θ (r t) = Real.sqrt (ω ^ 2 + κ ^ 2 * (2 * r t - 1) ^ 2 * (1 - r t) ^ 2) *
        (1 - r t) := by
    intro t ht; obtain ⟨_, hlt, hSt, _, hH⟩ := hpos_all t ht
    have hH_eq : ((1 - r t) ^ (2 : ℝ) / 2) * (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) = H₀ := by
      rw [Real.rpow_two]; simpa [twoPointHamiltonian_def, θ, H₀] using hH
    have heq := twoPoint_pow_deriv_eq hlt hSt hH_eq hH0.le
    simp only [Real.rpow_two, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] at heq
    have hrt : S t * θ (r t) =
        Real.sqrt (ω ^ 2 + κ ^ 2 * (2 * r t - 1) ^ 2 * (1 - r t) ^ 2) * (1 - r t) := by
      dsimp [θ]; rw [hω_sq]; exact heq
    have hnn : 0 ≤ κ ^ 2 * (2 * r t - 1) ^ 2 * (1 - r t) ^ 2 := by positivity
    refine ⟨?_, hrt⟩; rw [hrt]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_sq hω_pos.le).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith))) (sub_pos.mpr hlt).le
  have hupper : ∀ t ≥ 0, 1 - r t ≤ (1 - r 0) * Real.exp (-ω * t) := fun t ht ↦ by
    let g₁ : ℝ → ℝ := fun s ↦ Real.log (1 - r s) + ω * s
    have hg₁_d : ∀ s ≥ 0, HasDerivAt g₁ (ω - S s * θ (r s) / (1 - r s)) s := fun s hs ↦
      ((((hsol.deriv_r s hs).const_sub 1).log (sub_pos.mpr (hpos_all s hs).2.1).ne').fun_add
        ((hasDerivAt_id s).const_mul ω)).congr_deriv (by ring)
    have hle := mvt_le_of_hasDerivAt_le (g := g₁) (M := 0) ht (fun s hs ↦ hg₁_d s hs.1)
      (hg₁_d t ht).continuousAt.continuousWithinAt fun c hc ↦ by
      rw [sub_nonpos, le_div_iff₀ (sub_pos.mpr (hpos_all c hc.1.le).2.1)]
      exact (hr_eq c hc.1.le).1
    have hr0' := sub_pos.mpr hr0.2
    refine (Real.log_le_log_iff (sub_pos.mpr (hpos_all t ht).2.1)
      (mul_pos hr0' (Real.exp_pos _))).mp ?_
    rw [Real.log_mul hr0'.ne' (Real.exp_ne_zero _), Real.log_exp]; dsimp [g₁] at hle; linarith
  have hlower : ∀ t ≥ 0,
      (1 - r 0) * Real.exp (-κ ^ 2 * (1 - r 0) ^ 2 / (8 * H₀)) * Real.exp (-ω * t) ≤
        1 - r t := fun t ht ↦ by
    let K : ℝ := κ ^ 2 * (1 - r 0) ^ 2 / (8 * H₀)
    let g₂ : ℝ → ℝ := fun s ↦ Real.log (1 - r s) + ω * s + K * (1 - Real.exp (-2 * ω * s))
    have hg₂_d : ∀ s ≥ 0, HasDerivAt g₂
        ((ω - S s * θ (r s) / (1 - r s)) + K * (2 * ω * Real.exp (-2 * ω * s))) s := fun s hs ↦ by
      have h1 : HasDerivAt (fun x ↦ Real.log (1 - r x) + ω * x)
          (ω - S s * θ (r s) / (1 - r s)) s :=
        ((((hsol.deriv_r s hs).const_sub 1).log
          (sub_pos.mpr (hpos_all s hs).2.1).ne').fun_add
          ((hasDerivAt_id s).const_mul ω)).congr_deriv (by ring)
      exact (h1.fun_add (((hasDerivAt_exp_mul (-2 * ω) s).const_sub 1).const_mul K)).congr_deriv
        (by ring)
    have hge := mvt_ge_of_le_hasDerivAt (g := g₂) (m := 0) ht (fun s hs ↦ hg₂_d s hs.1)
      (hg₂_d t ht).continuousAt.continuousWithinAt fun c hc ↦ by
      have hrc := hpos_all c hc.1.le; have hu := sub_pos.mpr hrc.2.1
      have h2r := two_r_sub_one_sq_le_one hr0.1 hrc.1 hrc.2.1
      have hu_sq : (1 - r c) ^ 2 ≤ (1 - r 0) ^ 2 * Real.exp (-2 * ω * c) :=
        (pow_le_pow_left₀ hu.le (hupper c hc.1.le) 2).trans_eq (by
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring)
      let A : ℝ := κ ^ 2 * (2 * r c - 1) ^ 2 * (1 - r c) ^ 2
      have hA_nn : 0 ≤ A := by dsimp [A]; positivity
      have hA_le : A ≤ κ ^ 2 * (1 - r 0) ^ 2 * Real.exp (-2 * ω * c) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left h2r (sq_nonneg κ)) hu_sq (sq_nonneg _)
          (by positivity)).trans_eq (by ring)
      have hid : (Real.sqrt (ω ^ 2 + A) - ω) * (Real.sqrt (ω ^ 2 + A) + ω) = A := by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ ω ^ 2 + A)]
      have hsqrt_le : ω ≤ Real.sqrt (ω ^ 2 + A) :=
        (Real.sqrt_sq hω_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
      have hsqrt_diff : Real.sqrt (ω ^ 2 + A) - ω ≤ A / (2 * ω) := by
        rw [le_div_iff₀ (mul_pos two_pos hω_pos)]; nlinarith
      have hdiv_eq : S c * θ (r c) / (1 - r c) = Real.sqrt (ω ^ 2 + A) := by
        dsimp [A]; rw [(hr_eq c hc.1.le).2]; field_simp [hu.ne']
      have hK_eq : K * (2 * ω * Real.exp (-2 * ω * c)) =
          (κ ^ 2 * (1 - r 0) ^ 2 * Real.exp (-2 * ω * c)) / (2 * ω) := by
        dsimp [K]; rw [show 8 * H₀ = 4 * (2 * H₀) by ring, ← hω_sq]; field_simp [hω_pos.ne']; ring
      have hcomb := hsqrt_diff.trans (div_le_div_of_nonneg_right hA_le (by positivity : 0 ≤ 2 * ω))
      rw [hdiv_eq, hK_eq]; linarith
    have hK_exp : K * (1 - Real.exp (-2 * ω * t)) ≤ K := by
      have : 0 ≤ K := by dsimp [K]; positivity
      nlinarith [Real.exp_pos (-2 * ω * t)]
    have hr0' := sub_pos.mpr hr0.2
    refine (Real.log_le_log_iff (mul_pos (mul_pos hr0' (Real.exp_pos _)) (Real.exp_pos _))
      (sub_pos.mpr (hpos_all t ht).2.1)).mp ?_
    rw [Real.log_mul (mul_pos hr0' (Real.exp_pos _)).ne' (Real.exp_ne_zero _),
      Real.log_mul hr0'.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp,
      show -κ ^ 2 * (1 - r 0) ^ 2 / (8 * H₀) = -K by dsimp [K]; ring,
      show -ω * t = -(ω * t) by ring]
    dsimp [g₂, K] at hge hK_exp ⊢; simp only [mul_zero, Real.exp_zero, sub_self] at hge
    linarith [hge, hK_exp]
  refine ⟨fun t ht ↦ ⟨hlower t ht, hupper t ht⟩, ?_⟩
  let f : ℝ → ℝ := fun t ↦ (1 - r t) * Real.exp (ω * t)
  have hf_anti : AntitoneOn f (Ici 0) := fun a ha b hb hab ↦ by
    have hfc : ContinuousAt f b :=
      ((continuousAt_const (y := (1 : ℝ))).fun_sub (hsol.deriv_r b hb).continuousAt).fun_mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
    have hle := mvt_le_of_hasDerivAt_le (g := f)
      (g' := fun s ↦ (ω * (1 - r s) - S s * θ (r s)) * Real.exp (ω * s)) (M := 0) hab
      (fun s hs ↦ (((hsol.deriv_r s (ha.trans hs.1)).const_sub 1).fun_mul
        (hasDerivAt_exp_mul ω s)).congr_deriv (by ring))
      hfc.continuousWithinAt fun c hc ↦
      mul_nonpos_of_nonpos_of_nonneg (by linarith [(hr_eq c (ha.trans hc.1.le)).1])
        (Real.exp_pos _).le
    linarith
  let c_lb : ℝ := (1 - r 0) * Real.exp (-κ ^ 2 * (1 - r 0) ^ 2 / (8 * H₀))
  have hf_ge : ∀ t ≥ 0, c_lb ≤ f t := fun t ht ↦ by
    have h1 : c_lb = (c_lb * Real.exp (-ω * t)) * Real.exp (ω * t) := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    rw [h1]; exact mul_le_mul_of_nonneg_right (hlower t ht) (Real.exp_pos _).le
  exact ⟨⨅ t : Ici (0 : ℝ), f t.1, lt_of_lt_of_le (mul_pos (sub_pos.mpr hr0.2) (Real.exp_pos _))
      (le_ciInf fun t ↦ hf_ge t.1 t.2),
    tendsto_atTop_of_Ici (tendsto_atTop_ciInf (fun a b hab ↦ hf_anti a.2 b.2 hab)
      ⟨c_lb, by rintro _ ⟨⟨t, ht⟩, rfl⟩; exact hf_ge t ht⟩)⟩

/-- **Repaired Proposition 3.3 (`α > 2` algebraic convergence)**:
for `θ(u) = (1 - u)^α` (`α > 2`), `r 0 ∈ Ioo 0 1`, `0 < S 0`, and `H₀ > 0`, any global solution
satisfies explicit two-sided algebraic bounds of order `t^((1 - α/2)⁻¹)` and the sharp limit
`lim_{t → ∞} (1 - r(t)) / t^((1 - α/2)⁻¹) = ((α/2 - 1) √(2 H₀))^((1 - α/2)⁻¹)`. -/
theorem twoPointSecondOrder_pow_gt_two_alg_decay {κ α : ℝ} (hα : 2 < α) {r S : ℝ → ℝ}
    (hsol : SolvesTwoPointSecondOrder κ (fun u ↦ (1 - u) ^ α) r S)
    (hr0 : r 0 ∈ Ioo 0 1) (hS0 : 0 < S 0)
    (hH0 : 0 < twoPointHamiltonian κ (fun u ↦ (1 - u) ^ α) (r 0) (S 0)) :
    let H₀ : ℝ := twoPointHamiltonian κ (fun u ↦ (1 - u) ^ α) (r 0) (S 0)
    (∀ t ≥ 0,
      ((1 - r 0) ^ (1 - α / 2) + (α / 2 - 1) * Real.sqrt (2 * H₀ + κ ^ 2) * t) ^
          (1 - α / 2)⁻¹ ≤ 1 - r t ∧
        1 - r t ≤ ((1 - r 0) ^ (1 - α / 2) + (α / 2 - 1) * Real.sqrt (2 * H₀) * t) ^
          (1 - α / 2)⁻¹) ∧
    Tendsto (fun t ↦ (1 - r t) / t ^ (1 - α / 2)⁻¹) atTop
      (𝓝 (((α / 2 - 1) * Real.sqrt (2 * H₀)) ^ (1 - α / 2)⁻¹)) := by
  intro H₀; let θ : ℝ → ℝ := fun u ↦ (1 - u) ^ α
  have hα_pos : 0 < α := by linarith
  have hp_pos : 0 < α / 2 - 1 := by linarith
  have hexp_neg : 1 - α / 2 < 0 := by linarith
  have hexp_mul : (1 - α / 2) * (1 - α / 2)⁻¹ = 1 := mul_inv_cancel₀ hexp_neg.ne
  obtain ⟨hpos_all, _, hr_lim1⟩ := twoPointSecondOrder_pos_strictMono_tendsto_one hsol hr0 hS0
    hH0 (fun _ hu ↦ Real.rpow_pos_of_pos (sub_pos.mpr hu.2) α)
    (fun _ hu ↦ (hasDerivAt_one_sub_rpow hu.2).differentiableAt) (tendsto_one_sub_rpow_one hα_pos)
  let ω : ℝ := Real.sqrt (2 * H₀)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (mul_pos two_pos hH0)
  have hderiv_eq : ∀ t ≥ 0, S t * θ (r t) =
      Real.sqrt (2 * H₀ + κ ^ 2 * (2 * r t - 1) ^ 2 * (1 - r t) ^ α) * (1 - r t) ^ (α / 2) :=
    fun t ht ↦ let ⟨_, hlt, hSt, _, hH⟩ := hpos_all t ht
      twoPoint_pow_deriv_eq hlt hSt (by simpa [twoPointHamiltonian_def, θ, H₀] using hH) hH0.le
  let g : ℝ → ℝ := fun t ↦ (1 - r t) ^ (1 - α / 2)
  have hg_d : ∀ t ≥ 0, HasDerivAt g
      ((α / 2 - 1) * Real.sqrt (2 * H₀ + κ ^ 2 * (2 * r t - 1) ^ 2 * (1 - r t) ^ α)) t :=
    fun t ht ↦ by
      have hp' := Real.rpow_pos_of_pos (sub_pos.mpr (hpos_all t ht).2.1) (α / 2)
      refine (hasDerivAt_one_sub_r_sub_half (hpos_all t ht).2.1 (hsol.deriv_r t ht)).congr_deriv ?_
      rw [show S t * (1 - r t) ^ α = S t * θ (r t) from rfl, hderiv_eq t ht]; field_simp [hp'.ne']
  have hg_bounds : ∀ t ≥ 0, (α / 2 - 1) * ω ≤
      (α / 2 - 1) * Real.sqrt (2 * H₀ + κ ^ 2 * (2 * r t - 1) ^ 2 * (1 - r t) ^ α) ∧
      (α / 2 - 1) * Real.sqrt (2 * H₀ + κ ^ 2 * (2 * r t - 1) ^ 2 * (1 - r t) ^ α) ≤
        (α / 2 - 1) * Real.sqrt (2 * H₀ + κ ^ 2) := fun t ht ↦ by
    have hrc := hpos_all t ht
    have h2r := two_r_sub_one_sq_le_one hr0.1 hrc.1 hrc.2.1
    have hu_nn : 0 ≤ (1 - r t) ^ α := Real.rpow_nonneg (sub_pos.mpr hrc.2.1).le α
    have hu_le : (1 - r t) ^ α ≤ 1 := Real.rpow_le_one (sub_pos.mpr hrc.2.1).le
      (by linarith [hr0.1.trans_le hrc.1]) hα_pos.le
    refine ⟨mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (le_add_of_nonneg_right (by positivity))) hp_pos.le,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hp_pos.le⟩
    have h1 : κ ^ 2 * (2 * r t - 1) ^ 2 * (1 - r t) ^ α ≤ κ ^ 2 * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2r (sq_nonneg κ)) hu_le hu_nn (by positivity)
    linarith
  have hg_lb : ∀ t ≥ 0, g 0 + (α / 2 - 1) * ω * t ≤ g t := fun t ht ↦ by
    have h := mvt_ge_of_le_hasDerivAt (g := g) ht (fun s hs ↦ hg_d s hs.1)
      (hg_d t ht).continuousAt.continuousWithinAt (fun c hc ↦ (hg_bounds c hc.1.le).1)
    linarith
  have hbounds : ∀ t ≥ 0,
      ((1 - r 0) ^ (1 - α / 2) + (α / 2 - 1) * Real.sqrt (2 * H₀ + κ ^ 2) * t) ^
          (1 - α / 2)⁻¹ ≤ 1 - r t ∧
        1 - r t ≤ ((1 - r 0) ^ (1 - α / 2) + (α / 2 - 1) * ω * t) ^ (1 - α / 2)⁻¹ := fun t ht ↦ by
    have hlb := hg_lb t ht
    have hub := mvt_le_of_hasDerivAt_le (g := g) ht (fun s hs ↦ hg_d s hs.1)
      (hg_d t ht).continuousAt.continuousWithinAt (fun c hc ↦ (hg_bounds c hc.1.le).2)
    have hu := sub_pos.mpr (hpos_all t ht).2.1
    have hlb_pos : 0 < g 0 + (α / 2 - 1) * ω * t := by
      have : 0 ≤ (α / 2 - 1) * ω * t := by positivity
      linarith [Real.rpow_pos_of_pos (sub_pos.mpr hr0.2) (1 - α / 2)]
    rw [show 1 - r t = (g t) ^ (1 - α / 2)⁻¹ from by
      dsimp [g]; rw [← Real.rpow_mul hu.le, hexp_mul, Real.rpow_one]]
    have hinv_neg : (1 - α / 2)⁻¹ ≤ 0 := (inv_neg''.mpr hexp_neg).le
    exact ⟨Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hu _) (by linarith) hinv_neg,
      Real.rpow_le_rpow_of_nonpos hlb_pos (by linarith) hinv_neg⟩
  refine ⟨hbounds, ?_⟩
  have hgt_tend : Tendsto (fun t ↦ g t / t) atTop (𝓝 ((α / 2 - 1) * ω)) := by
    rw [Metric.tendsto_atTop]; intro ε hε; let δ : ℝ := ε / (α / 2 - 1)
    have hsqrt_cont : ContinuousAt (fun u : ℝ ↦ Real.sqrt (2 * H₀ + κ ^ 2 * (1 - u) ^ α)) 1 :=
      (continuous_const.add (continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
        fun _ ↦ Or.inr hα_pos.le))).continuousAt.sqrt
    have hsqrt_tend :
        Tendsto (fun t ↦ Real.sqrt (2 * H₀ + κ ^ 2 * (1 - r t) ^ α)) atTop (𝓝 ω) := by
      simpa [Function.comp_def, Real.zero_rpow hα_pos.ne', ω] using hsqrt_cont.tendsto.comp hr_lim1
    obtain ⟨T₀, hT₀⟩ :=
      (Metric.tendsto_atTop.mp hsqrt_tend) (δ / 2) (half_pos (div_pos hε hp_pos))
    let T₁ : ℝ := max T₀ 1
    have hT₁_pos : 0 < T₁ := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
    obtain ⟨T₃, hT₃⟩ := (Metric.tendsto_atTop.mp
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t ↦ g T₁ / t) atTop (𝓝 0)))
      (ε / 2) (half_pos hε)
    refine ⟨max T₁ T₃ + 1, fun t ht ↦ ?_⟩
    have ht_T₁ : T₁ < t := by linarith [le_max_left T₁ T₃]
    have ht_pos : 0 < t := hT₁_pos.trans ht_T₁
    have hg0_pos : 0 < g 0 := Real.rpow_pos_of_pos (sub_pos.mpr hr0.2) _
    have hdiv_lb : (α / 2 - 1) * ω < g t / t := by
      rw [lt_div_iff₀ ht_pos]; linarith [hg_lb t ht_pos.le]
    have hub := mvt_le_of_hasDerivAt_le (g := g) (M := (α / 2 - 1) * (ω + δ / 2)) ht_T₁.le
      (fun s hs ↦ hg_d s (hT₁_pos.le.trans hs.1))
      (hg_d t ht_pos.le).continuousAt.continuousWithinAt fun c hc ↦ by
      have hrc := hpos_all c (hT₁_pos.le.trans hc.1.le)
      have h2r := two_r_sub_one_sq_le_one hr0.1 hrc.1 hrc.2.1
      have hle1 : κ ^ 2 * (2 * r c - 1) ^ 2 * (1 - r c) ^ α ≤ κ ^ 2 * (1 - r c) ^ α :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h2r (sq_nonneg κ)).trans_eq
          (mul_one _)) (Real.rpow_nonneg (sub_pos.mpr hrc.2.1).le α)
      have h1 := Real.sqrt_le_sqrt (by linarith : 2 * H₀ + κ ^ 2 * (2 * r c - 1) ^ 2 *
        (1 - r c) ^ α ≤ 2 * H₀ + κ ^ 2 * (1 - r c) ^ α)
      have h2 := hT₀ c ((le_max_left T₀ 1).trans hc.1.le); rw [Real.dist_eq, abs_lt] at h2
      exact mul_le_mul_of_nonneg_left (by linarith) hp_pos.le
    have hpos_m : 0 ≤ (α / 2 - 1) * (ω + δ / 2) * T₁ := by
      have : 0 < δ := div_pos hε hp_pos; positivity
    have hdiv_ub : g t / t ≤ (α / 2 - 1) * (ω + δ / 2) + g T₁ / t := by
      rw [div_le_iff₀ ht_pos, add_mul, div_mul_cancel₀ _ ht_pos.ne']; nlinarith
    have hT₃' := hT₃ t (by linarith [le_max_right T₁ T₃])
    rw [Real.dist_eq, sub_zero, abs_lt] at hT₃'
    have hprod_δ : (α / 2 - 1) * (δ / 2) = ε / 2 := by dsimp [δ]; field_simp [hp_pos.ne']
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  refine ((continuousAt_id.rpow continuousAt_const
    (Or.inl (mul_pos hp_pos hω_pos).ne')).tendsto.comp hgt_tend).congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
  have hu := sub_pos.mpr (hpos_all t ht.le).2.1
  have hid : ((1 - r t) ^ (1 - α / 2)) ^ (1 - α / 2)⁻¹ = 1 - r t := by
    rw [← Real.rpow_mul hu.le, hexp_mul, Real.rpow_one]
  simpa [g, Real.div_rpow (Real.rpow_pos_of_pos hu _).le ht.le] using
    congrArg (· / t ^ (1 - α / 2)⁻¹) hid

/-- **Repaired Proposition 3.3 (`0 < α < 2` finite-time hitting of `r = 1`)**:
for `θ(u) = (1 - u)^α` (`0 < α < 2`), `r 0 ∈ Ioo 0 1`, `0 < S 0`, and `H₀ > 0`, any solution
remaining `< 1` on `Icc 0 T` satisfies `T < (1 - r 0)^(1 - α/2) / ((1 - α/2) √(2 H₀))`.
Consequently, no global solution `SolvesTwoPointSecondOrder κ (fun u ↦ (1 - u)^α) r S` exists. -/
theorem twoPointSecondOrder_pow_lt_two_finite_time {κ α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {r S : ℝ → ℝ} (hr0 : r 0 ∈ Ioo 0 1) (hS0 : 0 < S 0)
    (hH0 : 0 < twoPointHamiltonian κ (fun u ↦ (1 - u) ^ α) (r 0) (S 0)) :
    let H₀ : ℝ := twoPointHamiltonian κ (fun u ↦ (1 - u) ^ α) (r 0) (S 0)
    let θ : ℝ → ℝ := fun u ↦ (1 - u) ^ α
    (∀ T ≥ 0, SolvesTwoPointSecondOrderOn T κ θ r S → (∀ t ∈ Icc 0 T, r t < 1) →
      T < (1 - r 0) ^ (1 - α / 2) / ((1 - α / 2) * Real.sqrt (2 * H₀))) ∧
    ¬ SolvesTwoPointSecondOrder κ θ r S := by
  intro H₀ θ; have hq_pos : 0 < 1 - α / 2 := by linarith
  have hθ_pos : ∀ u ∈ Ioo 0 1, 0 < θ u := fun _ hu ↦ Real.rpow_pos_of_pos (sub_pos.mpr hu.2) α
  have hθ_diff : ∀ u ∈ Ioo 0 1, DifferentiableAt ℝ θ u := fun _ hu ↦
    (hasDerivAt_one_sub_rpow hu.2).differentiableAt
  have hT_bound : ∀ T ≥ 0, SolvesTwoPointSecondOrderOn T κ θ r S → (∀ t ∈ Icc 0 T, r t < 1) →
      T < (1 - r 0) ^ (1 - α / 2) / ((1 - α / 2) * Real.sqrt (2 * H₀)) := fun T hT hsolT hltT ↦ by
    rcases hT.eq_or_lt with rfl | hT_pos
    · exact div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hr0.2) _)
        (mul_pos hq_pos (Real.sqrt_pos.mpr (mul_pos two_pos hH0)))
    · have hboot := twoPoint_bootstrap_Ico hT_pos hsolT hr0 hS0 hH0 hθ_pos hθ_diff
        (fun t ht ↦ hltT t ⟨ht.1, ht.2.le⟩)
      have hθ_diff_on : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ θ (r t) := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.2 with ht_eq | hlt_T
        · have hge_T : r 0 ≤ r T := ge_of_tendsto
            ((hsolT.deriv_r T ⟨hT_pos.le, le_rfl⟩).continuousAt.continuousWithinAt).tendsto (by
              filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs
              exact (hboot s ⟨hs.1.le, hs.2⟩).1)
          rw [ht_eq]; exact hθ_diff (r T) ⟨hr0.1.trans_le hge_T, hltT T ⟨hT_pos.le, le_rfl⟩⟩
        · exact hθ_diff (r t) (hboot t ⟨ht.1, hlt_T⟩).2.1
      have hH_all := twoPointSecondOrderOn_hamiltonian_const hsolT hθ_diff_on
      let g : ℝ → ℝ := fun t ↦ (1 - r t) ^ (1 - α / 2)
      have hg_d : ∀ t ∈ Ico 0 T,
          HasDerivAt g ((α / 2 - 1) * (S t * θ (r t)) / (1 - r t) ^ (α / 2)) t := fun t ht ↦
        (hasDerivAt_one_sub_r_sub_half (hltT t ⟨ht.1, ht.2.le⟩)
          (hsolT.deriv_r t ⟨ht.1, ht.2.le⟩)).congr_deriv (by ring)
      have hg_cT : ContinuousWithinAt g (Iic T) T :=
        (((continuousAt_const (y := (1 : ℝ))).fun_sub
          (hsolT.deriv_r T ⟨hT_pos.le, le_rfl⟩).continuousAt).rpow continuousAt_const
          (Or.inl (sub_pos.mpr (hltT T ⟨hT_pos.le, le_rfl⟩)).ne')).continuousWithinAt
      have hle := mvt_le_of_hasDerivAt_le (g := g) (M := -(1 - α / 2) * Real.sqrt (2 * H₀))
        hT_pos.le hg_d hg_cT fun c hc ↦ by
        have hb := hboot c ⟨hc.1.le, hc.2⟩; have hu := sub_pos.mpr (hltT c ⟨hc.1.le, hc.2.le⟩)
        have hH_eq : ((1 - r c) ^ α / 2) * (S c ^ 2 - κ ^ 2 * (2 * r c - 1) ^ 2) = H₀ := by
          simpa [twoPointHamiltonian_def, θ, H₀] using hH_all c ⟨hc.1.le, hc.2.le⟩
        have heq := twoPoint_pow_deriv_eq (hltT c ⟨hc.1.le, hc.2.le⟩) hb.2.2.2.1 hH_eq hH0.le
        have hlb : Real.sqrt (2 * H₀) * (1 - r c) ^ (α / 2) ≤ S c * θ (r c) := by
          change Real.sqrt (2 * H₀) * (1 - r c) ^ (α / 2) ≤ S c * (1 - r c) ^ α
          rw [heq]; exact mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))) (Real.rpow_nonneg hu.le _)
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hu _)]; nlinarith
      have hgT_pos : 0 < g T := Real.rpow_pos_of_pos (sub_pos.mpr (hltT T ⟨hT_pos.le, le_rfl⟩)) _
      have hmul_pos : 0 < (1 - α / 2) * Real.sqrt (2 * H₀) :=
        mul_pos hq_pos (Real.sqrt_pos.mpr (mul_pos two_pos hH0))
      rw [lt_div_iff₀ hmul_pos]; dsimp [g] at hgT_pos hle; linarith
  refine ⟨hT_bound, fun hglob ↦ ?_⟩
  obtain ⟨hpos_all, _, _⟩ := twoPointSecondOrder_pos_strictMono_tendsto_one hglob hr0 hS0 hH0
    hθ_pos hθ_diff (tendsto_one_sub_rpow_one hα0)
  let Tmax : ℝ := (1 - r 0) ^ (1 - α / 2) / ((1 - α / 2) * Real.sqrt (2 * H₀))
  exact lt_irrefl Tmax (hT_bound Tmax (div_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hr0.2) _).le
    (mul_nonneg hq_pos.le (Real.sqrt_nonneg _))) hglob.on (fun t ht ↦ (hpos_all t ht.1).2.1))

end TwoPointReduction


end Papers.arxiv_2203_00142
