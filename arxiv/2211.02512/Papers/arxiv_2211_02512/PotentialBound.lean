module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Tsygvintsev, "On some collinear
   configurations in the planar three-body problem", arXiv:2211.02512 (v7),
   https://arxiv.org/abs/2211.02512v7, DOI: https://doi.org/10.1088/1361-6544/ad073d. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02512.Basic

/-!
# Sharp Potential–Trace Inequality and Lower Trace Bound

Mass constant $\Sigma$ from `\eqref{FO}`, the sharp potential–trace inequality
$U(z)^3 \le -\mathrm{Tr}(A(z))\,\Sigma^2$ proved via Hölder's inequality with conjugate exponents
$3$ and $3/2$, the exact Lagrange-multiplier extremizer evaluation for `Lem \ref{lemmm1}`, and
Tsygvintsev's trace upper bound $\mathrm{Tr}(A) \le -\alpha^3 / \Sigma^2$ along negative-energy
planar three-body configurations and trajectories (`Lem \ref{lemmm1}`).

## Main declarations

- `sigmaMass`, `sigmaMass_def`, `sigmaMass_zero`, `sigmaMass_nonneg`, `sigmaMass_pos`,
  `sigmaMass_ne_zero`, `sigmaMass_const`, `sigmaMass_one`: mass constant $\Sigma$ from `\eqref{FO}`
  and its positivity and equal-mass evaluations.
- `newtonianPotential_fin_three_eq`: explicit three-term sum for `Dynamics.newtonianPotential`
  when $N = 3$.
- `newtonianPotential_cube_le_neg_trace_mul_sigmaMass_sq`: sharp Hölder inequality
  $U(z)^3 \le -\mathrm{Tr}(A(z))\,\Sigma^2$ for positive masses.
- `sigmaMass_minimizer_eval`: exact evaluation of the Lagrange-multiplier minimizer $r^*$ from
  the proof of `Lem \ref{lemmm1}`.
- `trace_wintnerForceMat_le_of_newtonianEnergy_le`: configuration-level trace upper bound
  $\mathrm{Tr}(A(z)) \le -\alpha^3 / \Sigma^2$ whenever $H(z, v) \le -\alpha$ with $\alpha \ge 0$.
- `trace_wintnerForceMat_le_of_isNewtonianSolutionOn`: trajectory-level trace upper bound along
  any `Dynamics.IsNewtonianSolutionOn` on an order-connected interval (`Lem \ref{lemmm1}`).
- Equality, strict-inequality, and hypothesis-sharpness witnesses in `section Witnesses`:
  `equilateral_equality_witness`, `collinear_strict_lt_witness`,
  `energy_hypothesis_sharpness_witness`.

## Source correspondence

From `arxiv29sep.tex`:
- `\eqref{FO}`: `sigmaMass`.
- `Lem \ref{lemmm1}`: `sigmaMass_minimizer_eval`,
  `trace_wintnerForceMat_le_of_newtonianEnergy_le`,
  `trace_wintnerForceMat_le_of_isNewtonianSolutionOn` (via Hölder's inequality for
  `newtonianPotential_cube_le_neg_trace_mul_sigmaMass_sq`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_02512

open Dynamics PaperLib.Dynamics

/-! ### Mass constant Sigma -/

section SigmaMass

/-- Mass constant
$\Sigma = (m_2 m_1)^{3/2} / (m_2 + m_1)^{1/2} + (m_0 m_2)^{3/2} / (m_0 + m_2)^{1/2} +
(m_1 m_0)^{3/2} / (m_1 + m_0)^{1/2}$
for a planar three-body mass vector $m : \mathrm{Fin}\, 3 \to \mathbb{R}$. -/
noncomputable def sigmaMass (m : Fin 3 → ℝ) : ℝ :=
  (m 2 * m 1) ^ (3 / 2 : ℝ) / (m 2 + m 1) ^ (1 / 2 : ℝ) +
    (m 0 * m 2) ^ (3 / 2 : ℝ) / (m 0 + m 2) ^ (1 / 2 : ℝ) +
    (m 1 * m 0) ^ (3 / 2 : ℝ) / (m 1 + m 0) ^ (1 / 2 : ℝ)

lemma sigmaMass_def (m : Fin 3 → ℝ) :
    sigmaMass m =
      (m 2 * m 1) ^ (3 / 2 : ℝ) / (m 2 + m 1) ^ (1 / 2 : ℝ) +
        (m 0 * m 2) ^ (3 / 2 : ℝ) / (m 0 + m 2) ^ (1 / 2 : ℝ) +
        (m 1 * m 0) ^ (3 / 2 : ℝ) / (m 1 + m 0) ^ (1 / 2 : ℝ) := by rfl

@[simp, grind =]
lemma sigmaMass_zero : sigmaMass 0 = 0 := by
  simp [sigmaMass_def]

lemma sigmaMass_nonneg {m : Fin 3 → ℝ} (hm : ∀ k, 0 ≤ m k) : 0 ≤ sigmaMass m := by
  rw [sigmaMass_def]
  have hterm : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      0 ≤ (a * b) ^ (3 / 2 : ℝ) / (a + b) ^ (1 / 2 : ℝ) :=
    fun a b ha hb ↦ div_nonneg (Real.rpow_nonneg (mul_nonneg ha hb) _)
      (Real.rpow_nonneg (add_nonneg ha hb) _)
  exact add_nonneg (add_nonneg (hterm _ _ (hm 2) (hm 1)) (hterm _ _ (hm 0) (hm 2)))
    (hterm _ _ (hm 1) (hm 0))

/-- Strict positivity of `sigmaMass` when all three masses are strictly positive. -/
theorem sigmaMass_pos {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k) : 0 < sigmaMass m := by
  rw [sigmaMass_def]
  have hterm : ∀ a b : ℝ, 0 < a → 0 < b →
      0 < (a * b) ^ (3 / 2 : ℝ) / (a + b) ^ (1 / 2 : ℝ) :=
    fun a b ha hb ↦ div_pos (Real.rpow_pos_of_pos (mul_pos ha hb) _)
      (Real.rpow_pos_of_pos (add_pos ha hb) _)
  exact add_pos (add_pos (hterm _ _ (hm 2) (hm 1)) (hterm _ _ (hm 0) (hm 2)))
    (hterm _ _ (hm 1) (hm 0))

lemma sigmaMass_ne_zero {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k) : sigmaMass m ≠ 0 :=
  (sigmaMass_pos hm).ne'

/-- Evaluation of `sigmaMass` on equal nonnegative masses $m = (c, c, c)$ with $c \ge 0$. -/
theorem sigmaMass_const {c : ℝ} (hc : 0 ≤ c) :
    sigmaMass (fun _ ↦ c) = 3 * c ^ (5 / 2 : ℝ) / Real.sqrt 2 := by
  rw [sigmaMass_def]
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  have hterm : (c * c) ^ (3 / 2 : ℝ) / (c + c) ^ (1 / 2 : ℝ) =
      c ^ (5 / 2 : ℝ) / Real.sqrt 2 := by
    have hnum : (c * c) ^ (3 / 2 : ℝ) = c ^ (3 : ℝ) := by
      rw [← sq, ← Real.rpow_natCast c 2, ← Real.rpow_mul hc]
      norm_num
    have hden : (c + c) ^ (1 / 2 : ℝ) = Real.sqrt 2 * c ^ (1 / 2 : ℝ) := by
      rw [← two_mul, Real.mul_rpow zero_le_two hc, Real.sqrt_eq_rpow]
    have hdiv : c ^ (3 : ℝ) / c ^ (1 / 2 : ℝ) = c ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_sub hc_pos]
      norm_num
    rw [hnum, hden, ← div_div, div_right_comm, hdiv]
  rw [hterm]
  ring

@[simp, grind =]
lemma sigmaMass_one : sigmaMass (fun _ ↦ (1 : ℝ)) = 3 / Real.sqrt 2 := by
  simpa using sigmaMass_const zero_le_one

end SigmaMass

/-! ### Explicit three-body potential and sharp Hölder inequality -/

section PotentialBound

/-- Explicit three-term formula for `Dynamics.newtonianPotential` on planar three-body
configurations. -/
theorem newtonianPotential_fin_three_eq (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    newtonianPotential m z =
      m 2 * m 1 / ‖z 2 - z 1‖ + m 0 * m 2 / ‖z 0 - z 2‖ + m 1 * m 0 / ‖z 1 - z 0‖ := by
  rw [newtonianPotential_def,
    show Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2) = {(0, 1), (0, 2), (1, 2)} by
      decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    norm_sub_rev (z 0) (z 1), norm_sub_rev (z 1) (z 2), mul_comm (m 0) (m 1),
    mul_comm (m 1) (m 2)]
  ring

/-- Sharp potential–trace inequality $U(z)^3 \le -\mathrm{Tr}(A(z))\,\Sigma^2$ for positive
masses on any planar three-body configuration $z : \mathrm{Fin}\, 3 \to \mathbb{C}$. -/
theorem newtonianPotential_cube_le_neg_trace_mul_sigmaMass_sq {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) (z : Fin 3 → ℂ) :
    newtonianPotential m z ^ 3 ≤ -(wintnerForceMat m z).trace * sigmaMass m ^ 2 := by
  let w : Fin 3 → ℝ := ![m 2 + m 1, m 0 + m 2, m 1 + m 0]
  let a : Fin 3 → ℝ := ![m 2 * m 1, m 0 * m 2, m 1 * m 0]
  let r : Fin 3 → ℝ := ![1 / ‖z 2 - z 1‖, 1 / ‖z 0 - z 2‖, 1 / ‖z 1 - z 0‖]
  let f : Fin 3 → ℝ := fun k ↦ w k ^ (1 / 3 : ℝ) * r k
  let g : Fin 3 → ℝ := fun k ↦ a k / w k ^ (1 / 3 : ℝ)
  have hw_pos : ∀ k, 0 < w k := fun k ↦ by fin_cases k <;> exact add_pos (hm _) (hm _)
  have ha_pos : ∀ k, 0 < a k := fun k ↦ by fin_cases k <;> exact mul_pos (hm _) (hm _)
  have hr_nonneg : ∀ k, 0 ≤ r k := fun k ↦ by
    fin_cases k <;> exact div_nonneg zero_le_one (norm_nonneg _)
  have hw13_pos : ∀ k, 0 < w k ^ (1 / 3 : ℝ) := fun k ↦ Real.rpow_pos_of_pos (hw_pos k) _
  have hf_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ f k :=
    fun k _ ↦ mul_nonneg (hw13_pos k).le (hr_nonneg k)
  have hg_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ g k :=
    fun k _ ↦ div_nonneg (ha_pos k).le (hw13_pos k).le
  have hsum_fg : ∑ k : Fin 3, f k * g k = newtonianPotential m z := by
    have hterm : ∀ k : Fin 3, f k * g k = a k * r k := fun k ↦ by
      dsimp only [f, g]
      rw [mul_assoc, mul_comm (r k), ← mul_assoc, mul_div_assoc',
        mul_div_cancel_left₀ _ (hw13_pos k).ne']
    simp_rw [hterm, Fin.sum_univ_three, newtonianPotential_fin_three_eq]
    simp [a, r, div_eq_mul_inv]
  have hsum_f : ∑ k : Fin 3, f k ^ (3 : ℝ) = -(wintnerForceMat m z).trace := by
    have hterm : ∀ k : Fin 3, f k ^ (3 : ℝ) = w k * invCubeDist z k := fun k ↦ by
      dsimp only [f]
      rw [Real.mul_rpow (hw13_pos k).le (hr_nonneg k), ← Real.rpow_mul (hw_pos k).le]
      norm_num [Real.rpow_ofNat]
      fin_cases k <;> simp [r]
    simp_rw [hterm, Fin.sum_univ_three, trace_wintnerForceMat]
    simp [w]
  have hsum_g : ∑ k : Fin 3, g k ^ (3 / 2 : ℝ) = sigmaMass m := by
    have hterm : ∀ k : Fin 3, g k ^ (3 / 2 : ℝ) = a k ^ (3 / 2 : ℝ) / w k ^ (1 / 2 : ℝ) :=
      fun k ↦ by
        dsimp only [g]
        rw [Real.div_rpow (ha_pos k).le (hw13_pos k).le, ← Real.rpow_mul (hw_pos k).le]
        norm_num
    simp_rw [hterm, Fin.sum_univ_three, sigmaMass_def]
    rfl
  have hpq : Real.HolderConjugate (3 : ℝ) (3 / 2 : ℝ) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq hf_nonneg hg_nonneg
  rw [hsum_fg, hsum_f, hsum_g, show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num] at hholder
  have hpow := pow_le_pow_left₀ (newtonianPotential_nonneg (fun k ↦ (hm k).le) z) hholder 3
  have htr_nonneg : 0 ≤ -(wintnerForceMat m z).trace := by
    rw [← hsum_f]
    exact Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hf_nonneg k (Finset.mem_univ k)) _
  have hsig_nonneg : 0 ≤ sigmaMass m := sigmaMass_nonneg (fun k ↦ (hm k).le)
  have h1 : ((-(wintnerForceMat m z).trace) ^ (1 / 3 : ℝ)) ^ 3 = -(wintnerForceMat m z).trace := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul htr_nonneg]
    norm_num
  have h2 : (sigmaMass m ^ (2 / 3 : ℝ)) ^ 3 = sigmaMass m ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsig_nonneg]
    norm_num
  rw [mul_pow, h1, h2] at hpow
  exact hpow

/-- Exact extremum evaluation for the Lagrange-multiplier minimizer $r^*$ from the proof of
`Lem \ref{lemmm1}`: for positive masses $m$ and any $s \in \mathbb{R}$,
$r^* = \frac{s}{\Sigma}(\sqrt{m_2 m_1 / m_{21}}, \sqrt{m_0 m_2 / m_{02}}, \sqrt{m_1 m_0 / m_{10}})$
satisfies $U(r^*) = s$ and $F(r^*) = s^3 / \Sigma^2$. -/
theorem sigmaMass_minimizer_eval {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k) (s : ℝ) :
    let r₀ := (s / sigmaMass m) * Real.sqrt (m 2 * m 1 / (m 2 + m 1))
    let r₁ := (s / sigmaMass m) * Real.sqrt (m 0 * m 2 / (m 0 + m 2))
    let r₂ := (s / sigmaMass m) * Real.sqrt (m 1 * m 0 / (m 1 + m 0))
    (m 2 * m 1 * r₀ + m 0 * m 2 * r₁ + m 1 * m 0 * r₂ = s) ∧
      ((m 2 + m 1) * r₀ ^ 3 + (m 0 + m 2) * r₁ ^ 3 + (m 1 + m 0) * r₂ ^ 3 =
        s ^ 3 / sigmaMass m ^ 2) := by
  dsimp only
  have hne : sigmaMass m ≠ 0 := sigmaMass_ne_zero hm
  have hterm₁ : ∀ a b : ℝ, 0 < a → 0 < b →
      a * b * Real.sqrt (a * b / (a + b)) =
        (a * b) ^ (3 / 2 : ℝ) / (a + b) ^ (1 / 2 : ℝ) := by
    intro a b ha hb
    have hab : 0 < a * b := mul_pos ha hb
    have hab' : 0 < a + b := add_pos ha hb
    rw [Real.sqrt_eq_rpow, Real.div_rpow hab.le hab'.le, ← mul_div_assoc,
      ← Real.rpow_one_add' hab.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
    norm_num
  have hterm₂ : ∀ a b : ℝ, 0 < a → 0 < b →
      (a + b) * Real.sqrt (a * b / (a + b)) ^ 3 =
        (a * b) ^ (3 / 2 : ℝ) / (a + b) ^ (1 / 2 : ℝ) := by
    intro a b ha hb
    have hab : 0 < a * b := mul_pos ha hb
    have hab' : 0 < a + b := add_pos ha hb
    calc
      (a + b) * Real.sqrt (a * b / (a + b)) ^ 3
        = (a + b) * (Real.sqrt (a * b / (a + b)) ^ 2 * Real.sqrt (a * b / (a + b))) := by ring
      _ = (a + b) * ((a * b / (a + b)) * Real.sqrt (a * b / (a + b))) := by
          rw [Real.sq_sqrt (div_nonneg hab.le hab'.le)]
      _ = a * b * Real.sqrt (a * b / (a + b)) := by
          rw [← mul_assoc, mul_div_cancel₀ _ hab'.ne']
      _ = (a * b) ^ (3 / 2 : ℝ) / (a + b) ^ (1 / 2 : ℝ) := hterm₁ a b ha hb
  refine ⟨?_, ?_⟩
  · have hsum :
        m 2 * m 1 * ((s / sigmaMass m) * Real.sqrt (m 2 * m 1 / (m 2 + m 1))) +
          m 0 * m 2 * ((s / sigmaMass m) * Real.sqrt (m 0 * m 2 / (m 0 + m 2))) +
          m 1 * m 0 * ((s / sigmaMass m) * Real.sqrt (m 1 * m 0 / (m 1 + m 0))) =
        (s / sigmaMass m) * sigmaMass m := by
      rw [← mul_assoc, mul_comm (m 2 * m 1), mul_assoc, hterm₁ _ _ (hm 2) (hm 1),
        ← mul_assoc, mul_comm (m 0 * m 2), mul_assoc, hterm₁ _ _ (hm 0) (hm 2),
        ← mul_assoc, mul_comm (m 1 * m 0), mul_assoc, hterm₁ _ _ (hm 1) (hm 0),
        sigmaMass_def]
      ring
    rw [hsum, div_mul_cancel₀ _ hne]
  · have hsum :
        (m 2 + m 1) * ((s / sigmaMass m) * Real.sqrt (m 2 * m 1 / (m 2 + m 1))) ^ 3 +
          (m 0 + m 2) * ((s / sigmaMass m) * Real.sqrt (m 0 * m 2 / (m 0 + m 2))) ^ 3 +
          (m 1 + m 0) * ((s / sigmaMass m) * Real.sqrt (m 1 * m 0 / (m 1 + m 0))) ^ 3 =
        (s / sigmaMass m) ^ 3 * sigmaMass m := by
      simp only [mul_pow]
      rw [← mul_assoc, mul_comm (m 2 + m 1), mul_assoc, hterm₂ _ _ (hm 2) (hm 1),
        ← mul_assoc, mul_comm (m 0 + m 2), mul_assoc, hterm₂ _ _ (hm 0) (hm 2),
        ← mul_assoc, mul_comm (m 1 + m 0), mul_assoc, hterm₂ _ _ (hm 1) (hm 0),
        sigmaMass_def]
      ring
    rw [hsum]
    field_simp [hne]

/-- Configuration-level potential–trace bound: if all masses are strictly positive and
`newtonianEnergy m z v ≤ -α` with `0 ≤ α`, then
`(wintnerForceMat m z).trace ≤ -(α ^ 3 / sigmaMass m ^ 2)`. -/
theorem trace_wintnerForceMat_le_of_newtonianEnergy_le {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {z v : Fin 3 → ℂ} {α : ℝ} (hα : 0 ≤ α) (hH : newtonianEnergy m z v ≤ -α) :
    (wintnerForceMat m z).trace ≤ -(α ^ 3 / sigmaMass m ^ 2) := by
  have hpot : α ≤ newtonianPotential m z := by
    have hkin : 0 ≤ (1 / 2 : ℝ) * massNormSq m v :=
      mul_nonneg (by norm_num) (massNormSq_nonneg (fun k ↦ (hm k).le) v)
    rw [newtonianEnergy_def] at hH
    linarith
  have hcube : α ^ 3 ≤ -(wintnerForceMat m z).trace * sigmaMass m ^ 2 :=
    (pow_le_pow_left₀ hα hpot 3).trans (newtonianPotential_cube_le_neg_trace_mul_sigmaMass_sq hm z)
  have hdiv : α ^ 3 / sigmaMass m ^ 2 ≤ -(wintnerForceMat m z).trace :=
    (div_le_iff₀ (sq_pos_of_pos (sigmaMass_pos hm))).mpr hcube
  linarith

/-- Trajectory-level potential–trace bound along any Newtonian planar three-body solution on an
order-connected interval `I`: if all masses are strictly positive and the Newtonian energy at some
`t₀ ∈ I` is at most `-α` with `0 ≤ α`, then
`(wintnerForceMat m (z t)).trace ≤ -(α ^ 3 / sigmaMass m ^ 2)` for every `t ∈ I`. -/
theorem trace_wintnerForceMat_le_of_isNewtonianSolutionOn {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ}
    {I : Set ℝ} (hI : I.OrdConnected) (hm : ∀ k, 0 < m k) (hsol : IsNewtonianSolutionOn m z I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {α : ℝ} (hα : 0 ≤ α)
    (hH : newtonianEnergy m (z t₀) (fun k ↦ deriv (fun u ↦ z u k) t₀) ≤ -α)
    {t : ℝ} (ht : t ∈ I) :
    (wintnerForceMat m (z t)).trace ≤ -(α ^ 3 / sigmaMass m ^ 2) := by
  have hHt : newtonianEnergy m (z t) (fun k ↦ deriv (fun u ↦ z u k) t) ≤ -α := by
    rwa [newtonianEnergy_eq_of_isNewtonianSolutionOn hI hsol ht ht₀]
  exact trace_wintnerForceMat_le_of_newtonianEnergy_le hm hα hHt

end PotentialBound

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

private lemma norm_ofReal_add_mul_I {a b r : ℝ} (hr : 0 ≤ r) (hsq : a ^ 2 + b ^ 2 = r ^ 2) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ = r := by
  have h : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
      mul_one, zero_add]
    rw [← sq, ← sq, hsq]
  exact (sq_eq_sq₀ (norm_nonneg _) hr).mp h

/-- Equality witness: on the equal-mass equilateral configuration with zero velocity,
`newtonianPotential m z = 3`, `newtonianEnergy m z 0 = -3`, and
`(wintnerForceMat m z).trace = -(3 ^ 3 / sigmaMass m ^ 2)` holds with equality. -/
theorem equilateral_equality_witness :
    let m : Fin 3 → ℝ := fun _ ↦ 1
    let z : Fin 3 → ℂ := ![0, (1 : ℂ), (1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I]
    IsCollisionFree z ∧ newtonianPotential m z = 3 ∧ newtonianEnergy m z 0 = -3 ∧
      (wintnerForceMat m z).trace = -(3 ^ 3 / sigmaMass m ^ 2) := by
  intro m z
  have h10 : ‖z 1 - z 0‖ = 1 := by simp [z]
  have h02 : ‖z 0 - z 2‖ = 1 := by
    rw [show z 0 - z 2 = -(((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) by
      simp [z]]
    rw [norm_neg]
    refine norm_ofReal_add_mul_I zero_le_one ?_
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have h21 : ‖z 2 - z 1‖ = 1 := by
    rw [show z 2 - z 1 = (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) by
      rw [show z 2 = (1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I from rfl,
        show z 1 = (1 : ℂ) from rfl]
      push_cast; ring]
    refine norm_ofReal_add_mul_I zero_le_one ?_
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨isCollisionFree_fin_three_of_norm_pos (by linarith) (by linarith) (by linarith), ?_,
    ?_, ?_⟩
  · rw [newtonianPotential_fin_three_eq, h21, h02, h10]
    norm_num [m]
  · rw [newtonianEnergy_zero_vel, newtonianPotential_fin_three_eq, h21, h02, h10]
    norm_num [m]
  · rw [trace_wintnerForceMat, invCubeDist_apply_zero, invCubeDist_apply_one,
      invCubeDist_apply_two, h21, h02, h10, sigmaMass_one]
    simp only [m, div_pow, Real.sq_sqrt zero_le_two]
    norm_num

/-- Strict-inequality witness: on the equal-mass collinear configuration `![-1, 0, 1]` with zero
velocity, `newtonianEnergy m z 0 = -5 / 2` and strict inequality
`(wintnerForceMat m z).trace < -((5 / 2) ^ 3 / sigmaMass m ^ 2)` holds. -/
theorem collinear_strict_lt_witness :
    let m : Fin 3 → ℝ := fun _ ↦ 1
    let z : Fin 3 → ℂ := ![(-1 : ℂ), 0, 1]
    IsCollisionFree z ∧ newtonianEnergy m z 0 = -5 / 2 ∧
      (wintnerForceMat m z).trace < -((5 / 2 : ℝ) ^ 3 / sigmaMass m ^ 2) := by
  intro m z
  have h10 : ‖z 1 - z 0‖ = 1 := by simp [z]
  have h21 : ‖z 2 - z 1‖ = 1 := by simp [z]
  have h02 : ‖z 0 - z 2‖ = 2 := by
    have h : z 0 - z 2 = ((-2 : ℝ) : ℂ) := by
      rw [show z 0 = (-1 : ℂ) from rfl, show z 2 = (1 : ℂ) from rfl]
      norm_num
    rw [h, Complex.norm_real]
    norm_num
  refine ⟨isCollisionFree_fin_three_of_norm_pos (by linarith) (by linarith) (by linarith), ?_, ?_⟩
  · rw [newtonianEnergy_zero_vel, newtonianPotential_fin_three_eq, h21, h02, h10]
    norm_num [m]
  · rw [trace_wintnerForceMat, invCubeDist_apply_zero, invCubeDist_apply_one,
      invCubeDist_apply_two, h21, h02, h10, sigmaMass_one]
    simp only [m, div_pow, Real.sq_sqrt zero_le_two]
    norm_num

/-- Hypothesis-sharpness witness: on the equal-mass dilated equilateral configuration of side
length `2` with zero velocity, `newtonianEnergy m z 0 = -3 / 2 > -3`, and the trace bound for
`α = 3` fails strictly: `-(3 ^ 3 / sigmaMass m ^ 2) < (wintnerForceMat m z).trace`. -/
theorem energy_hypothesis_sharpness_witness :
    let m : Fin 3 → ℝ := fun _ ↦ 1
    let z : Fin 3 → ℂ := ![0, (2 : ℂ), 1 + Real.sqrt 3 * Complex.I]
    IsCollisionFree z ∧ (-3 : ℝ) < newtonianEnergy m z 0 ∧
      newtonianEnergy m z 0 = -3 / 2 ∧
      -(3 ^ 3 / sigmaMass m ^ 2) < (wintnerForceMat m z).trace := by
  intro m z
  have h10 : ‖z 1 - z 0‖ = 2 := by simp [z]
  have h02 : ‖z 0 - z 2‖ = 2 := by
    rw [show z 0 - z 2 = -(((1 : ℝ) : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) by simp [z]]
    rw [norm_neg]
    refine norm_ofReal_add_mul_I zero_le_two ?_
    rw [one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h21 : ‖z 2 - z 1‖ = 2 := by
    rw [show z 2 - z 1 = (((-1 : ℝ) : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) by
      rw [show z 2 = 1 + Real.sqrt 3 * Complex.I from rfl, show z 1 = (2 : ℂ) from rfl]
      push_cast; ring]
    refine norm_ofReal_add_mul_I zero_le_two ?_
    rw [neg_one_sq, Real.sq_sqrt (by norm_num)]
    norm_num
  have hH : newtonianEnergy m z 0 = -3 / 2 := by
    rw [newtonianEnergy_zero_vel, newtonianPotential_fin_three_eq, h21, h02, h10]
    norm_num [m]
  refine ⟨isCollisionFree_fin_three_of_norm_pos (by linarith) (by linarith) (by linarith),
    by linarith, hH, ?_⟩
  rw [trace_wintnerForceMat, invCubeDist_apply_zero, invCubeDist_apply_one,
    invCubeDist_apply_two, h21, h02, h10, sigmaMass_one]
  simp only [m, div_pow, Real.sq_sqrt zero_le_two]
  norm_num

end Witnesses

end Papers.arxiv_2211_02512
