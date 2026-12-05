module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Elias, Klemens Fellner, Peter Hofer,
   Monika Oberer, Renate Schreiber, Rudolf Zechner, "The potential roles of transacylation in
   intracellular lipolysis and related QSSA approximations", arXiv:2209.06667 (v1),
   https://arxiv.org/abs/2209.06667. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06667.QssaApproximation

import PaperLib.Analysis.ODE.GlobalRay
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Large-`V` Asymptotic QSSA Expansions and Conservation-Law Drift

This module formalizes under standard Lean axioms the rescaled large-`V` ODE system (`ε = 1 / V`),
first- and third-order slow-manifold expansions, global well-posedness and conservation-law defect
analysis of the truncated first-order large-`V` system, algebraic QSSA root asymptotics up to
`O(1 / V⁴)`, and the `p'` statement discrepancy in Section 5.2 of Elias, Fellner, Hofer, Oberer,
Schreiber, and Zechner (`arXiv:2209.06667v1`, lines 1395–1530).

## Main declarations

- `Papers.arxiv_2209_06667.m1Deriv`, `Papers.arxiv_2209_06667.m1Deriv2`,
  `Papers.arxiv_2209_06667.rescaledM2LargeV`,
  `Papers.arxiv_2209_06667.IsRescaledLargeVSolution`,
  `Papers.arxiv_2209_06667.isLipolysisSolution_iff_rescaledLargeV`,
  `Papers.arxiv_2209_06667.errata_rescaled_largeV_p_eq`: large-`V` rescaling, bidirectional ODE
  equivalence, and real-trajectory counterexample for the printed `p'` equation.
- `Papers.arxiv_2209_06667.largeVQ0`, `Papers.arxiv_2209_06667.largeVQ1`,
  `Papers.arxiv_2209_06667.IsFirstOrderLargeVQSSASolution`,
  `Papers.arxiv_2209_06667.exists_firstOrderLargeVQSSASolution`,
  `Papers.arxiv_2209_06667.largeV_firstOrder_taylor_residuals`,
  `Papers.arxiv_2209_06667.firstOrderLargeV_conservation_defect`,
  `Papers.arxiv_2209_06667.firstOrderLargeV_conservation_strictly_broken`,
  `Papers.arxiv_2209_06667.exists_firstOrderLargeVQSSASolution_conservation_broken`,
  `Papers.arxiv_2209_06667.firstOrderLargeV_restored_conservation_residual`: first-order
  large-`V` QSSA system, global `[0, ∞)` solution existence for `ε * κ ≤ K + 1`, `O(ε²)` Taylor
  residuals, and strict `O(ε)` conservation-law drift.
- `Papers.arxiv_2209_06667.largeVQTerm1`, `Papers.arxiv_2209_06667.largeVQTerm2`,
  `Papers.arxiv_2209_06667.largeVQTerm3`, `Papers.arxiv_2209_06667.largeVQApprox3`,
  `Papers.arxiv_2209_06667.largeV_thirdOrder_slowManifold_residual`,
  `Papers.arxiv_2209_06667.qssaRoot_largeV_thirdOrder_approx`,
  `Papers.arxiv_2209_06667.tendsto_qssaRoot_largeV`,
  `Papers.arxiv_2209_06667.trajectory_q_largeV_bound`: third-order large-`V` slow-manifold
  expansion (`O(1 / V³)` residual), `O(1 / V⁴)` QSSA root expansion, and `O(1 / V)` bounds.

## Source correspondence

- `ArXiv.tex`, Section 5.2 (`\eqref{eq:fullV}`,
  `\eqref{eq:Qzeroone}`, `\eqref{eq:approxV}`, `\eqref{eq:10}`, Remark 5.2, lines 1395–1530).

## Formalization Notes

In `arXiv:2209.06667v1`, Section 5.2, display `\eqref{eq:fullV}` (line 1403), the third equation
prints `\dot{p} = m_2(Q) + \varepsilon \kappa Q^2` (`Q / (1 + Q) + ε * κ * Q ^ 2`) instead of
`\dot{p} = M_2(Q) + \varepsilon \kappa Q^2` (`Q / (1 + ε * Q) + ε * κ * Q ^ 2`), which is used when
deriving `\eqref{eq:approxV}` on line 1480. Along the canonical pure-TG trajectory at
`K = 1, L = 1, V = 2, κ = 1, t = 1`, `deriv p 1` equals `M_2(Q(1)) + (1 / 2) * Q(1) ^ 2` and
strictly exceeds `m_2(Q(1)) + (1 / 2) * Q(1) ^ 2` (`errata_rescaled_largeV_p_eq`; repaired in
`IsRescaledLargeVSolution`).
-/

@[expose] public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2209_06667

/-! ## 1. Derivatives of `m1`, Rescaled Large-`V` System, and `p'` Discrepancy -/

/-- First derivative `K / (K + s) ^ 2` of the nondimensional Michaelis–Menten rate `m1 K`. -/
def m1Deriv (K s : ℝ) : ℝ := K / (K + s) ^ 2

/-- Defining equality for `m1Deriv`. -/
theorem m1Deriv_def (K s : ℝ) : m1Deriv K s = K / (K + s) ^ 2 := rfl

/-- Second derivative `-2 * K / (K + s) ^ 3` of the nondimensional rate `m1 K`. -/
def m1Deriv2 (K s : ℝ) : ℝ := -2 * K / (K + s) ^ 3

/-- Defining equality for `m1Deriv2`. -/
theorem m1Deriv2_def (K s : ℝ) : m1Deriv2 K s = -2 * K / (K + s) ^ 3 := rfl

private def m1Deriv3 (K s : ℝ) : ℝ := 6 * K / (K + s) ^ 4

/-- Strict positivity of `m1Deriv K s` whenever `0 < K` and `K + s ≠ 0`. -/
theorem m1Deriv_pos {K s : ℝ} (hK : 0 < K) (hKs : K + s ≠ 0) : 0 < m1Deriv K s := by
  rw [m1Deriv_def]; exact div_pos hK (sq_pos_of_ne_zero hKs)

/-- Uniform upper bound `m1Deriv K s ≤ 1 / K` for `0 < K` and `0 ≤ s`. -/
theorem m1Deriv_le_inv_K {K s : ℝ} (hK : 0 < K) (hs : 0 ≤ s) : m1Deriv K s ≤ 1 / K := by
  rw [m1Deriv_def, show (1 : ℝ) / K = K / K ^ 2 by field_simp [hK.ne']]
  exact div_le_div_of_nonneg_left hK.le (sq_pos_of_pos hK) (by nlinarith)

/-- Uniform bound `|m1Deriv2 K s| ≤ 2 / K ^ 2` for `0 < K` and `0 ≤ s`. -/
theorem abs_m1Deriv2_le {K s : ℝ} (hK : 0 < K) (hs : 0 ≤ s) : |m1Deriv2 K s| ≤ 2 / K ^ 2 := by
  rw [m1Deriv2_def, show -2 * K / (K + s) ^ 3 = -(2 * K / (K + s) ^ 3) by ring, abs_neg,
    abs_of_pos (div_pos (by positivity) (pow_pos (by linarith) 3)),
    show (2 : ℝ) / K ^ 2 = 2 * K / K ^ 3 by field_simp [hK.ne']]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hK 3)
    (pow_le_pow_left₀ hK.le (by linarith) 3)

private lemma abs_m1Deriv3_le {K s : ℝ} (hK : 0 < K) (hs : 0 ≤ s) :
    |m1Deriv3 K s| ≤ 6 / K ^ 3 := by
  rw [m1Deriv3, abs_of_pos (div_pos (by positivity) (pow_pos (by linarith) 4)),
    show (6 : ℝ) / K ^ 3 = 6 * K / K ^ 4 by field_simp [hK.ne']]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hK 4)
    (pow_le_pow_left₀ hK.le (by linarith) 4)

/-- First derivative of `m1 K` expressed via `m1Deriv K s` for `K + s ≠ 0`. -/
theorem hasDerivAt_m1_eq_m1Deriv {K s : ℝ} (hKs : K + s ≠ 0) :
    HasDerivAt (m1 K) (m1Deriv K s) s := by rw [m1Deriv_def]; exact hasDerivAt_m1 hKs

/-- First derivative of `m1Deriv K` expressed via `m1Deriv2 K s` for `K + s ≠ 0`. -/
theorem hasDerivAt_m1Deriv {K s : ℝ} (hKs : K + s ≠ 0) :
    HasDerivAt (m1Deriv K) (m1Deriv2 K s) s := by
  rw [funext (m1Deriv_def K), m1Deriv2_def]; exact hasDerivAt_deriv_m1 hKs

private lemma hasDerivAt_sq_fun {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun x ↦ (f x) ^ 2) (2 * f s * f') s :=
  ((hf.mul hf).congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [sq])

private lemma hasDerivAt_m1Deriv2 {K s : ℝ} (hKs : K + s ≠ 0) :
    HasDerivAt (m1Deriv2 K) (m1Deriv3 K s) s := by
  rw [funext (m1Deriv2_def K)]
  have hlin : HasDerivAt (fun x : ℝ ↦ K + x) 1 s := (hasDerivAt_id s).const_add K
  have hcube : HasDerivAt (fun x : ℝ ↦ (K + x) ^ 3) (3 * (K + s) ^ 2) s :=
    ((hlin.mul (hasDerivAt_sq_fun hlin)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
  refine ((hasDerivAt_const s (-2 * K)).div hcube (pow_ne_zero 3 hKs)).congr_deriv ?_
  dsimp only [m1Deriv3]; field_simp [hKs]; ring

/-- Rescaled DG hydrolysis rate `M₂(Q) = Q / (1 + ε * Q)` under `q = ε * Q` (`ε = 1 / V`). -/
def rescaledM2LargeV (ε Q : ℝ) : ℝ := Q / (1 + ε * Q)

/-- Defining equality for `rescaledM2LargeV`. -/
theorem rescaledM2LargeV_def (ε Q : ℝ) : rescaledM2LargeV ε Q = Q / (1 + ε * Q) := rfl

@[simp, grind =]
theorem rescaledM2LargeV_zero_right (ε : ℝ) : rescaledM2LargeV ε 0 = 0 := by
  rw [rescaledM2LargeV_def, zero_div]

@[simp, grind =]
theorem rescaledM2LargeV_zero_left (Q : ℝ) : rescaledM2LargeV 0 Q = Q := by
  rw [rescaledM2LargeV_def, zero_mul, add_zero, div_one]

/-- Exact scaling relation `(1 / ε) * m2 (ε * Q) = rescaledM2LargeV ε Q` for any `ε ≠ 0`. -/
theorem inv_eps_mul_m2_eq_rescaledM2LargeV {ε : ℝ} (hε : ε ≠ 0) (Q : ℝ) :
    (1 / ε) * m2 (ε * Q) = rescaledM2LargeV ε Q := by
  rw [m2_def, rescaledM2LargeV_def]
  by_cases hden : 1 + ε * Q = 0
  · rw [hden, div_zero, div_zero, mul_zero]
  · field_simp [hε, hden]

/-- Second-order Taylor decomposition
`rescaledM2LargeV ε Q = Q - ε * Q ^ 2 + ε ^ 2 * Q ^ 3 / (1 + ε * Q)` for `1 + ε * Q ≠ 0`. -/
theorem rescaledM2LargeV_taylor_two {ε Q : ℝ} (hden : 1 + ε * Q ≠ 0) :
    rescaledM2LargeV ε Q = Q - ε * Q ^ 2 + ε ^ 2 * Q ^ 3 / (1 + ε * Q) := by
  rw [rescaledM2LargeV_def]; apply mul_right_cancel₀ hden
  rw [add_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]; ring

/-- Quadratic remainder bound `|rescaledM2LargeV ε Q - (Q - ε * Q ^ 2)| ≤ ε ^ 2 * |Q| ^ 3`
whenever `1 ≤ 1 + ε * Q`. -/
theorem rescaledM2LargeV_taylor_two_bound {ε Q : ℝ} (hden : 1 ≤ 1 + ε * Q) :
    |rescaledM2LargeV ε Q - (Q - ε * Q ^ 2)| ≤ ε ^ 2 * |Q| ^ 3 := by
  have hpos : 0 < 1 + ε * Q := by linarith
  rw [show rescaledM2LargeV ε Q - (Q - ε * Q ^ 2) = ε ^ 2 * Q ^ 3 / (1 + ε * Q) by
    rw [rescaledM2LargeV_taylor_two hpos.ne']; ring,
    abs_div, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_pow, abs_of_pos hpos]
  exact div_le_self (mul_nonneg (sq_nonneg ε) (pow_nonneg (abs_nonneg Q) 3)) hden

/-- Third-order Taylor decomposition
`rescaledM2LargeV ε Q = Q - ε * Q ^ 2 + ε ^ 2 * Q ^ 3 - ε ^ 3 * Q ^ 4 / (1 + ε * Q)` for
`1 + ε * Q ≠ 0`. -/
theorem rescaledM2LargeV_taylor_three {ε Q : ℝ} (hden : 1 + ε * Q ≠ 0) :
    rescaledM2LargeV ε Q = Q - ε * Q ^ 2 + ε ^ 2 * Q ^ 3 - ε ^ 3 * Q ^ 4 / (1 + ε * Q) := by
  rw [rescaledM2LargeV_def]; apply mul_right_cancel₀ hden
  rw [sub_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]; ring

/-- Solution predicate on `[0, ∞)` for the rescaled large-`V` four-species lipolysis ODE system
with `q = ε * Q` and `ε = 1 / V` (using `rescaledM2LargeV ε (Q t)` in the `p'` equation). -/
def IsRescaledLargeVSolution (K L κ ε : ℝ) (s Q p f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt s (-m1 K (s t) + ε * κ * Q t ^ 2) (Ici 0) t ∧
    HasDerivWithinAt (fun τ ↦ ε * Q τ)
      (L * (m1 K (s t) - (rescaledM2LargeV ε (Q t) + 2 * ε * κ * Q t ^ 2))) (Ici 0) t ∧
    HasDerivWithinAt p (rescaledM2LargeV ε (Q t) + ε * κ * Q t ^ 2) (Ici 0) t ∧
    HasDerivWithinAt f (m1 K (s t) + rescaledM2LargeV ε (Q t)) (Ici 0) t

@[simp, grind =]
theorem isRescaledLargeVSolution_iff {K L κ ε : ℝ} {s Q p f : ℝ → ℝ} :
    IsRescaledLargeVSolution K L κ ε s Q p f ↔
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt s (-m1 K (s t) + ε * κ * Q t ^ 2) (Ici 0) t ∧
        HasDerivWithinAt (fun τ ↦ ε * Q τ)
          (L * (m1 K (s t) - (rescaledM2LargeV ε (Q t) + 2 * ε * κ * Q t ^ 2))) (Ici 0) t ∧
        HasDerivWithinAt p (rescaledM2LargeV ε (Q t) + ε * κ * Q t ^ 2) (Ici 0) t ∧
        HasDerivWithinAt f (m1 K (s t) + rescaledM2LargeV ε (Q t)) (Ici 0) t := Iff.rfl

/-- Exact glycerol and fatty-acid conservation laws for the rescaled large-`V` system. -/
theorem rescaledLargeV_conservation {K L κ ε : ℝ} {s Q p f : ℝ → ℝ}
    (hL : 0 < L) (hsol : IsRescaledLargeVSolution K L κ ε s Q p f) {t : ℝ} (ht : 0 ≤ t) :
    s t + ε * Q t / L + p t = s 0 + ε * Q 0 / L + p 0 ∧
    3 * s t + 2 * (ε * Q t) / L + p t + f t = 3 * s 0 + 2 * (ε * Q 0) / L + p 0 + f 0 := by
  refine ⟨eq_zero_on_Ici_of_hasDerivWithinAt_zero (g := fun τ ↦ s τ + ε * Q τ / L + p τ)
      (fun τ hτ ↦ ?_) ht,
    eq_zero_on_Ici_of_hasDerivWithinAt_zero (g := fun τ ↦ 3 * s τ + 2 * (ε * Q τ) / L + p τ + f τ)
      (fun τ hτ ↦ ?_) ht⟩
  · obtain ⟨hs, hQ, hp, _⟩ := hsol τ hτ
    exact ((hs.add (hQ.div_const L)).add hp).congr_deriv (by field_simp [hL.ne']; ring)
  · obtain ⟨hs, hQ, hp, hf⟩ := hsol τ hτ
    exact ((((hs.const_mul 3).add ((hQ.const_mul 2).div_const L)).add hp).add hf).congr_deriv
      (by field_simp [hL.ne']; ring)

/-- Exact bidirectional equivalence between `IsLipolysisSolution K L V κ s q p f` and
`IsRescaledLargeVSolution K L κ (1 / V) s (fun t ↦ V * q t) p f` for `0 < V`. -/
theorem isLipolysisSolution_iff_rescaledLargeV {K L V κ : ℝ} {s q p f : ℝ → ℝ} (hV : 0 < V) :
    IsLipolysisSolution K L V κ s q p f ↔
      IsRescaledLargeVSolution K L κ (1 / V) s (fun t ↦ V * q t) p f := by
  have hV_ne : V ≠ 0 := hV.ne'
  have hq_fn : (fun τ ↦ (1 / V) * (V * q τ)) = q := by ext τ; field_simp [hV_ne]
  have hm2_id : ∀ t, V * m2 (q t) = rescaledM2LargeV (1 / V) (V * q t) := fun t ↦ by
    have h := inv_eps_mul_m2_eq_rescaledM2LargeV (one_div_ne_zero hV_ne) (V * q t)
    rwa [one_div_one_div, show (1 / V) * (V * q t) = q t by field_simp [hV_ne]] at h
  rw [isLipolysisSolution_iff, isRescaledLargeVSolution_iff]
  constructor <;> intro h t ht <;> obtain ⟨hs, hq, hp, hf⟩ := h t ht
  · refine ⟨hs.congr_deriv (by field_simp [hV_ne]), ?_,
      hp.congr_deriv (by rw [mul_add, hm2_id t]; field_simp [hV_ne]),
      hf.congr_deriv (by rw [hm2_id t])⟩
    rw [hq_fn]; exact hq.congr_deriv (by rw [dgLoss_def, mul_add, hm2_id t]; field_simp [hV_ne])
  · rw [hq_fn] at hq
    exact ⟨hs.congr_deriv (by field_simp [hV_ne]),
      hq.congr_deriv (by rw [dgLoss_def, mul_add, hm2_id t]; field_simp [hV_ne]),
      hp.congr_deriv (by rw [mul_add, hm2_id t]; field_simp [hV_ne]),
      hf.congr_deriv (by rw [hm2_id t])⟩

/-- Real-trajectory counterexample showing that under `Q = V * q` (`ε = 1 / V`), the canonical
pure-TG solution `(s, q, p, f)` at `K = 1, L = 1, V = 2, κ = 1` satisfies
`deriv p 1 = rescaledM2LargeV (1 / 2) (Q 1) + (1 / 2) * Q 1 ^ 2` and strictly exceeds the
unrescaled formula `m2 (Q 1) + (1 / 2) * Q 1 ^ 2`. -/
theorem errata_rescaled_largeV_p_eq :
    let s := lipolysisSolS 1 1 2 1 0; let q := lipolysisSolQ 1 1 2 1 0
    let p := lipolysisSolP 1 1 2 1 0; let f := lipolysisSolF 1 1 2 1 0
    let ε : ℝ := 1 / 2; let Q : ℝ → ℝ := fun t ↦ 2 * q t
    IsLipolysisSolution 1 1 2 1 s q p f ∧ IsRescaledLargeVSolution 1 1 1 ε s Q p f ∧ 0 < Q 1 ∧
    deriv p 1 = rescaledM2LargeV ε (Q 1) + ε * 1 * (Q 1) ^ 2 ∧
    m2 (Q 1) + ε * 1 * (Q 1) ^ 2 < deriv p 1 ∧
    deriv p 1 ≠ m2 (Q 1) + ε * 1 * (Q 1) ^ 2 := by
  intro s q p f ε Q
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol
    zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 2) zero_le_one le_rfl
  have hres := (isLipolysisSolution_iff_rescaledLargeV (by norm_num : (0 : ℝ) < 2)).mp hsol
  have hq1_pos := hsol.toSQSubsystem.q_pos zero_lt_one zero_lt_one (by norm_num) zero_le_one hs0
    hq0.symm.le zero_lt_one
  have hQ1_pos : 0 < Q 1 := by dsimp only [Q]; linarith
  have hp_deriv : deriv p 1 = rescaledM2LargeV ε (Q 1) + ε * 1 * (Q 1) ^ 2 :=
    ((hres 1 zero_le_one).2.2.1.hasDerivAt (Ici_mem_nhds zero_lt_one)).deriv
  have hm2_lt : m2 (Q 1) < rescaledM2LargeV ε (Q 1) := by
    rw [m2_def, rescaledM2LargeV_def]
    exact div_lt_div_of_pos_left hQ1_pos
      (by dsimp only [ε]; linarith) (by dsimp only [ε]; linarith)
  exact ⟨hsol, hres, hQ1_pos, hp_deriv, by linarith, by linarith⟩

/-! ## 2. First-Order Large-`V` QSSA System and Conservation-Law Defect -/

/-- Zero-order coefficient `Q₀(s) = m1 K s` of `Q` in the large-`V` expansion. -/
def largeVQ0 (K s : ℝ) : ℝ := m1 K s

/-- Defining equality for `largeVQ0`. -/
theorem largeVQ0_def (K s : ℝ) : largeVQ0 K s = m1 K s := rfl

/-- First-order coefficient `Q₁(s) = m1Deriv K s * m1 K s / L + (1 - 2 * κ) * (m1 K s) ^ 2` of
`Q` in the large-`V` expansion. -/
def largeVQ1 (K L κ s : ℝ) : ℝ := m1Deriv K s * m1 K s / L + (1 - 2 * κ) * (m1 K s) ^ 2

/-- Defining equality for `largeVQ1`. -/
theorem largeVQ1_def (K L κ s : ℝ) :
    largeVQ1 K L κ s = m1Deriv K s * m1 K s / L + (1 - 2 * κ) * (m1 K s) ^ 2 := rfl

/-- Difference between `-(m1Deriv K s / L) * sVel + (1 - 2 * κ) * (m1 K s) ^ 2` and
`largeVQ1 K L κ s` for `sVel = -m1 K s + ε * κ * Q ^ 2`. -/
theorem largeVQ1_eq_of_s_deriv (K L κ ε s Q : ℝ) :
    -(m1Deriv K s / L) * (-m1 K s + ε * κ * Q ^ 2) + (1 - 2 * κ) * (m1 K s) ^ 2 =
      largeVQ1 K L κ s - ε * (κ * m1Deriv K s * Q ^ 2 / L) := by
  rw [largeVQ1_def]; ring

/-- Solution predicate on `[0, ∞)` for the first-order large-`V` reduced `(s, p, f)` QSSA ODE
system with `ε = 1 / V`. -/
def IsFirstOrderLargeVQSSASolution (K L κ ε : ℝ) (s p f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt s (-m1 K (s t) + ε * κ * (m1 K (s t)) ^ 2) (Ici 0) t ∧
    HasDerivWithinAt p
      (m1 K (s t) + ε * (m1Deriv K (s t) * m1 K (s t) / L) - ε * κ * (m1 K (s t)) ^ 2)
      (Ici 0) t ∧
    HasDerivWithinAt f
      (2 * m1 K (s t) + ε * (m1Deriv K (s t) * m1 K (s t) / L) - 2 * ε * κ * (m1 K (s t)) ^ 2)
      (Ici 0) t

@[simp, grind =]
theorem isFirstOrderLargeVQSSASolution_iff {K L κ ε : ℝ} {s p f : ℝ → ℝ} :
    IsFirstOrderLargeVQSSASolution K L κ ε s p f ↔
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt s (-m1 K (s t) + ε * κ * (m1 K (s t)) ^ 2) (Ici 0) t ∧
        HasDerivWithinAt p
          (m1 K (s t) + ε * (m1Deriv K (s t) * m1 K (s t) / L) - ε * κ * (m1 K (s t)) ^ 2)
          (Ici 0) t ∧
        HasDerivWithinAt f
          (2 * m1 K (s t) + ε * (m1Deriv K (s t) * m1 K (s t) / L) -
            2 * ε * κ * (m1 K (s t)) ^ 2)
          (Ici 0) t := Iff.rfl

private lemma hasDerivWithinAt_integral_Ici_zero {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, g u) (g t) (Ici 0) t := by
  let T : ℝ := t + 1
  have ht_mem : t ∈ Icc 0 T := ⟨ht, by linarith⟩
  have : Fact (t ∈ Icc 0 T) := ⟨ht_mem⟩
  have hprim : HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, g u) (g t) (Icc 0 T) t :=
    integral_hasDerivWithinAt_right
      ((hg.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
      ((hg.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      ((hg.mono Icc_subset_Ici_self) t ht_mem)
  exact hprim.mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (show t < T by linarith)))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩)

private def clampedLargeVField (K κ ε : ℝ) (_ : ℝ) (u : ℝ) : ℝ :=
  let s : ℝ := Set.projIcc 0 1 zero_le_one u;
  -m1 K s + ε * κ * (m1 K s) ^ 2

private lemma clampedLargeVField_lipschitz {K κ ε : ℝ}
    (hK : 0 < K) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) :
    ∀ t u v, |clampedLargeVField K κ ε t u - clampedLargeVField K κ ε t v| ≤
      ((1 + 2 * ε * κ) / K) * |u - v| := by
  intro _ u v
  let su : ℝ := Set.projIcc 0 1 zero_le_one u
  let sv : ℝ := Set.projIcc 0 1 zero_le_one v
  have hsu : su ∈ Icc 0 1 := (Set.projIcc 0 1 zero_le_one u).2
  have hsv : sv ∈ Icc 0 1 := (Set.projIcc 0 1 zero_le_one v).2
  have hproj : |su - sv| ≤ |u - v| := by
    simpa [Subtype.dist_eq, Real.dist_eq] using (LipschitzWith.projIcc zero_le_one).dist_le_mul u v
  have hm1_diff : |m1 K su - m1 K sv| ≤ (1 / K) * |u - v| := by
    have h1 : 0 < K + su := by linarith [hsu.1]
    have h2 : 0 < K + sv := by linarith [hsv.1]
    have hid : m1 K su - m1 K sv = K * (su - sv) / ((K + su) * (K + sv)) := by
      rw [m1_def, m1_def]; field_simp [h1.ne', h2.ne']; ring
    have hden : K ^ 2 ≤ (K + su) * (K + sv) := by rw [sq]; nlinarith [hsu.1, hsv.1]
    calc |m1 K su - m1 K sv|
      _ = K * |su - sv| / ((K + su) * (K + sv)) := by
          rw [hid, abs_div, abs_mul, abs_of_pos hK, abs_of_pos (mul_pos h1 h2)]
      _ ≤ K * |su - sv| / K ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hK) hden
      _ = (1 / K) * |su - sv| := by field_simp [hK.ne']
      _ ≤ (1 / K) * |u - v| := mul_le_mul_of_nonneg_left hproj (by positivity)
  have hm_sum : m1 K su + m1 K sv ≤ 2 :=
    by linarith [(m1_lt_one hK hsu.1).le, (m1_lt_one hK hsv.1).le]
  have hm2_diff : |(m1 K su) ^ 2 - (m1 K sv) ^ 2| ≤ (2 / K) * |u - v| := by
    rw [show (m1 K su) ^ 2 - (m1 K sv) ^ 2 = (m1 K su + m1 K sv) * (m1 K su - m1 K sv) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (m1_nonneg hK hsu.1) (m1_nonneg hK hsv.1))]
    exact (mul_le_mul hm_sum hm1_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
  dsimp only [clampedLargeVField]
  rw [show (-m1 K su + ε * κ * (m1 K su) ^ 2) - (-m1 K sv + ε * κ * (m1 K sv) ^ 2) =
    -(m1 K su - m1 K sv) + ε * κ * ((m1 K su) ^ 2 - (m1 K sv) ^ 2) by ring]
  calc |-(m1 K su - m1 K sv) + ε * κ * ((m1 K su) ^ 2 - (m1 K sv) ^ 2)|
    _ ≤ |m1 K su - m1 K sv| + ε * κ * |(m1 K su) ^ 2 - (m1 K sv) ^ 2| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hε hκ)]
    _ ≤ (1 / K) * |u - v| + ε * κ * ((2 / K) * |u - v|) := by gcongr
    _ = ((1 + 2 * ε * κ) / K) * |u - v| := by ring

/-- Global existence on `[0, ∞)` of a positive pure-TG solution `(s, p, f)` to
`IsFirstOrderLargeVQSSASolution K L κ ε` (`s 0 = 1, p 0 = 0, f 0 = 0`) for any `L : ℝ` whenever
`0 < K`, `0 ≤ κ`, `0 ≤ ε`, and `ε * κ ≤ K + 1` (i.e., `V ≥ κ / (K + 1)` for `ε = 1 / V`). -/
theorem exists_firstOrderLargeVQSSASolution {K L κ ε : ℝ}
    (hK : 0 < K) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hsmall : ε * κ ≤ K + 1) :
    ∃ s p f : ℝ → ℝ,
      IsFirstOrderLargeVQSSASolution K L κ ε s p f ∧
      s 0 = 1 ∧ p 0 = 0 ∧ f 0 = 0 ∧
      ∀ t ∈ Ici (0 : ℝ), Real.exp (-t / K) ≤ s t ∧ 0 < s t ∧ s t ≤ 1 := by
  let Lip : ℝ := (1 + 2 * ε * κ) / K
  have hLip_nn : 0 ≤ Lip := by positivity
  let F := clampedLargeVField K κ ε
  have hLip_norm : ∀ t ∈ Ici (0 : ℝ), ∀ u v : ℝ, ‖F t u - F t v‖ ≤ Lip * ‖u - v‖ :=
    fun t _ u v ↦ by simpa [Real.norm_eq_abs] using clampedLargeVField_lipschitz hK hκ hε t u v
  obtain ⟨s, hs_ode⟩ := ODE.exists_isGlobalODESolutionIci (f := F) (L := fun _ ↦ Lip)
    continuousOn_const (fun _ ↦ continuousOn_const) hLip_norm 1
  have hs0 : s 0 = 1 := hs_ode.apply_zero
  have hs_le_one : ∀ t ∈ Ici (0 : ℝ), s t ≤ 1 := by
    have hanti : AntitoneOn s (Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hs_ode.continuousOn
        (fun τ hτ ↦ (hs_ode.hasDerivWithinAt (interior_subset hτ)).mono interior_subset)
        fun τ _ ↦ by
          let sc : ℝ := Set.projIcc 0 1 zero_le_one (s τ)
          have hsc : sc ∈ Icc 0 1 := (Set.projIcc 0 1 zero_le_one (s τ)).2
          have hm1_le : m1 K sc ≤ 1 / (K + 1) := by
            rw [m1_def, div_le_div_iff₀ (by linarith [hsc.1]) (by linarith)]; nlinarith [hsc.2]
          have hprod : ε * κ * m1 K sc ≤ 1 :=
            calc ε * κ * m1 K sc ≤ (K + 1) * (1 / (K + 1)) :=
                  mul_le_mul hsmall hm1_le (m1_nonneg hK hsc.1) (by linarith)
              _ = 1 := mul_one_div_cancel (by linarith)
          dsimp only [F, clampedLargeVField]
          have hfac : -m1 K sc + ε * κ * (m1 K sc) ^ 2 = -m1 K sc * (1 - ε * κ * m1 K sc) := by ring
          rw [hfac]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (m1_nonneg hK hsc.1)) (by linarith)
    exact fun t ht ↦ hs0 ▸ hanti (le_refl 0) ht ht
  have hs_exp : ∀ t ∈ Ici (0 : ℝ), Real.exp (-t / K) ≤ s t := fun t ht ↦
    ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := Lip) (F := F)
      (φ₁ := fun τ ↦ Real.exp (-τ / K)) (φ₂ := s)
      (φ₁' := fun τ ↦ -(Real.exp (-τ / K) / K)) (φ₂' := fun τ ↦ F τ (s τ))
      hLip_nn (by fun_prop) (hs_ode.continuousOn_Icc t)
      (fun τ _ ↦ (((hasDerivAt_id' τ).neg.div_const K).exp).congr_deriv
        (by simp only [Pi.neg_apply]; ring))
      (fun τ hτ ↦ hs_ode.hasDerivAt hτ.1)
      (fun τ _ y₁ y₂ hy ↦ (le_abs_self _).trans <| by
        simpa [abs_of_nonneg (sub_nonneg.mpr hy)] using
          clampedLargeVField_lipschitz hK hκ hε τ y₁ y₂)
      (fun τ hτ ↦ by
        let x := Real.exp (-τ / K)
        have hx_pos : 0 < x := Real.exp_pos _
        have hx_le : x ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (by linarith [hτ.1]) hK.le)
        have hsc : (Set.projIcc 0 1 zero_le_one x : ℝ) = x :=
          congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx_pos.le, hx_le⟩)
        have hm1_le : m1 K x ≤ x / K := by
          rw [m1_def]; exact div_le_div_of_nonneg_left hx_pos.le hK (by linarith)
        have hsq_nn : 0 ≤ ε * κ * (m1 K x) ^ 2 := by positivity
        dsimp only [F, clampedLargeVField]; rw [hsc]; linarith)
      (fun _ _ ↦ le_rfl) (by simp [hs0]) t ⟨ht, le_rfl⟩
  have hs_sol : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt s (-m1 K (s t) + ε * κ * (m1 K (s t)) ^ 2) (Ici 0) t := fun t ht ↦ by
    have hsc : (Set.projIcc 0 1 zero_le_one (s t) : ℝ) = s t := congrArg Subtype.val
      (Set.projIcc_of_mem zero_le_one ⟨(Real.exp_pos _).le.trans (hs_exp t ht), hs_le_one t ht⟩)
    exact (hs_ode.hasDerivWithinAt ht).congr_deriv (by dsimp only [F, clampedLargeVField]; rw [hsc])
  have hm1_c : ContinuousOn (fun τ ↦ m1 K (s τ)) (Ici 0) := fun τ hτ ↦
    (hasDerivAt_m1 (by linarith [Real.exp_pos (-τ / K), hs_exp τ hτ])).continuousAt
      |>.comp_continuousWithinAt (hs_ode.continuousOn τ hτ)
  have hm1d_c : ContinuousOn (fun τ ↦ m1Deriv K (s τ)) (Ici 0) := fun τ hτ ↦
    (hasDerivAt_m1Deriv (by linarith [Real.exp_pos (-τ / K), hs_exp τ hτ])).continuousAt
      |>.comp_continuousWithinAt (hs_ode.continuousOn τ hτ)
  let pVel : ℝ → ℝ :=
    fun τ ↦ m1 K (s τ) + ε * (m1Deriv K (s τ) * m1 K (s τ) / L) - ε * κ * (m1 K (s τ)) ^ 2
  let fVel : ℝ → ℝ :=
    fun τ ↦ 2 * m1 K (s τ) + ε * (m1Deriv K (s τ) * m1 K (s τ) / L) - 2 * ε * κ * (m1 K (s τ)) ^ 2
  have hp_c : ContinuousOn pVel (Ici 0) :=
    (hm1_c.add (continuousOn_const.mul ((hm1d_c.mul hm1_c).div_const L))).sub
      (continuousOn_const.mul (hm1_c.pow 2))
  have hf_c : ContinuousOn fVel (Ici 0) :=
    ((continuousOn_const.mul hm1_c).add (continuousOn_const.mul ((hm1d_c.mul hm1_c).div_const L)))
      |>.sub (continuousOn_const.mul (hm1_c.pow 2))
  refine ⟨s, fun t ↦ ∫ τ in (0 : ℝ)..t, pVel τ, fun t ↦ ∫ τ in (0 : ℝ)..t, fVel τ,
    fun t ht ↦ ⟨hs_sol t ht, hasDerivWithinAt_integral_Ici_zero hp_c ht,
      hasDerivWithinAt_integral_Ici_zero hf_c ht⟩,
    hs0, intervalIntegral.integral_same, intervalIntegral.integral_same,
    fun t ht ↦ ⟨hs_exp t ht, (Real.exp_pos _).trans_le (hs_exp t ht), hs_le_one t ht⟩⟩

private def largeVQ1Deriv (K L κ s : ℝ) : ℝ :=
  (m1Deriv2 K s * m1 K s + (m1Deriv K s) ^ 2) / L + 2 * (1 - 2 * κ) * m1 K s * m1Deriv K s

private lemma hasDerivAt_largeVQ1 {K L κ s : ℝ} (hKs : K + s ≠ 0) :
    HasDerivAt (largeVQ1 K L κ) (largeVQ1Deriv K L κ s) s := by
  rw [funext (largeVQ1_def K L κ)]
  have hm1 := hasDerivAt_m1_eq_m1Deriv hKs
  exact ((((hasDerivAt_m1Deriv hKs).mul hm1).div_const L).add
    ((hasDerivAt_sq_fun hm1).const_mul (1 - 2 * κ))).congr_deriv
      (by dsimp only [largeVQ1Deriv]; ring)

/-- Exact `O(ε²)` Taylor residuals obtained upon substituting the first-order ansatz
`Q_approx(s) = largeVQ0 K s + ε * largeVQ1 K L κ s` into `IsRescaledLargeVSolution` (for `L ≠ 0`,
`K + s ≠ 0`, and `1 + ε * Q_approx ≠ 0`). -/
theorem largeV_firstOrder_taylor_residuals {K L κ ε s : ℝ}
    (hL : L ≠ 0) (hKs : K + s ≠ 0)
    (hden : 1 + ε * (largeVQ0 K s + ε * largeVQ1 K L κ s) ≠ 0) :
    let Q₀ := largeVQ0 K s; let Q₁ := largeVQ1 K L κ s; let Q_approx := Q₀ + ε * Q₁
    let sVel := -m1 K s + ε * κ * Q_approx ^ 2
    ((-m1 K s + ε * κ * Q_approx ^ 2) - (-m1 K s + ε * κ * (m1 K s) ^ 2) =
      ε ^ 2 * (κ * Q₁ * (2 * Q₀ + ε * Q₁))) ∧
    ((rescaledM2LargeV ε Q_approx + ε * κ * Q_approx ^ 2) -
        (m1 K s + ε * (m1Deriv K s * m1 K s / L) - ε * κ * (m1 K s) ^ 2) =
      ε ^ 2 * (Q_approx ^ 3 / (1 + ε * Q_approx) + (κ - 1) * Q₁ * (2 * Q₀ + ε * Q₁))) ∧
    ((m1 K s + rescaledM2LargeV ε Q_approx) -
        (2 * m1 K s + ε * (m1Deriv K s * m1 K s / L) - 2 * ε * κ * (m1 K s) ^ 2) =
      ε ^ 2 * (Q_approx ^ 3 / (1 + ε * Q_approx) - Q₁ * (2 * Q₀ + ε * Q₁))) ∧
    (ε * (deriv (fun x ↦ largeVQ0 K x + ε * largeVQ1 K L κ x) s * sVel) -
        L * (m1 K s - (rescaledM2LargeV ε Q_approx + 2 * ε * κ * Q_approx ^ 2)) =
      ε ^ 2 * (m1Deriv K s * κ * Q_approx ^ 2 + deriv (largeVQ1 K L κ) s * sVel +
        L * ((2 * κ - 1) * Q₁ * (2 * Q₀ + ε * Q₁) + Q_approx ^ 3 / (1 + ε * Q_approx)))) := by
  intro Q₀ Q₁ Q_approx sVel
  have htaylor := rescaledM2LargeV_taylor_two hden
  have hdQ : deriv (fun x ↦ largeVQ0 K x + ε * largeVQ1 K L κ x) s =
      m1Deriv K s + ε * deriv (largeVQ1 K L κ) s := by
    have hd0 : HasDerivAt (largeVQ0 K) (m1Deriv K s) s := by
      rw [funext (largeVQ0_def K)]; exact hasDerivAt_m1_eq_m1Deriv hKs
    exact (hd0.add (((hasDerivAt_largeVQ1 hKs).differentiableAt.hasDerivAt).const_mul ε)).deriv
  refine ⟨by dsimp only [Q_approx, Q₀]; rw [largeVQ0_def]; ring,
    by rw [htaylor]; dsimp only [Q_approx, Q₀, Q₁]; rw [largeVQ0_def, largeVQ1_def]; ring,
    by rw [htaylor]; dsimp only [Q_approx, Q₀, Q₁]; rw [largeVQ0_def, largeVQ1_def]; ring, ?_⟩
  rw [hdQ, htaylor]; dsimp only [sVel, Q_approx, Q₀, Q₁]
  rw [largeVQ0_def, largeVQ1_def]; field_simp [hL]; ring

/-- Conservation-law defect of the first-order large-`V` reduced QSSA system: along any solution
`(s, p, f)` of `IsFirstOrderLargeVQSSASolution`, `(s + p)'` equals
`ε * (m1Deriv K (s t) * m1 K (s t) / L)` and `(3 * s + p + f)'` equals twice that drift. -/
theorem firstOrderLargeV_conservation_defect {K L κ ε : ℝ} {s p f : ℝ → ℝ}
    (hsol : IsFirstOrderLargeVQSSASolution K L κ ε s p f) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun τ ↦ s τ + p τ)
      (ε * (m1Deriv K (s t) * m1 K (s t) / L)) (Ici 0) t ∧
    HasDerivWithinAt (fun τ ↦ 3 * s τ + p τ + f τ)
      (2 * ε * (m1Deriv K (s t) * m1 K (s t) / L)) (Ici 0) t := by
  obtain ⟨hs, hp, hf⟩ := hsol t ht
  exact ⟨(hs.add hp).congr_deriv (by ring),
    (((hs.const_mul 3).add hp).add hf).congr_deriv (by ring)⟩

/-- At zero order (`ε = 0`), `IsFirstOrderLargeVQSSASolution` conserves total glycerol `s + p` and
total fatty acids `3 * s + p + f` identically on `[0, ∞)`. -/
theorem firstOrderLargeV_conservation_at_eps_zero {K L κ : ℝ} {s p f : ℝ → ℝ}
    (hsol : IsFirstOrderLargeVQSSASolution K L κ 0 s p f) {t : ℝ} (ht : 0 ≤ t) :
    s t + p t = s 0 + p 0 ∧ 3 * s t + p t + f t = 3 * s 0 + p 0 + f 0 :=
  ⟨eq_zero_on_Ici_of_hasDerivWithinAt_zero (g := fun τ ↦ s τ + p τ)
      (fun τ hτ ↦ by simpa using (firstOrderLargeV_conservation_defect hsol hτ).1) ht,
   eq_zero_on_Ici_of_hasDerivWithinAt_zero (g := fun τ ↦ 3 * s τ + p τ + f τ)
      (fun τ hτ ↦ by simpa using (firstOrderLargeV_conservation_defect hsol hτ).2) ht⟩

/-- For `0 < ε`, `0 < K`, and `0 < L`, the conservation-law drift
`ε * (m1Deriv K (s t) * m1 K (s t) / L)` is strictly positive whenever `0 < s t`, so `s + p` and
`3 * s + p + f` strictly increase above their initial values whenever `s` stays positive on
`(0, t)` (and automatically on `(0, T]` for some `T > 0` whenever `0 < s 0`). -/
theorem firstOrderLargeV_conservation_strictly_broken {K L κ ε : ℝ} {s p f : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hε : 0 < ε)
    (hsol : IsFirstOrderLargeVQSSASolution K L κ ε s p f) :
    (∀ t ∈ Ici (0 : ℝ), 0 < s t → 0 < ε * (m1Deriv K (s t) * m1 K (s t) / L)) ∧
    (∀ {t : ℝ}, 0 < t → (∀ τ ∈ Ioo 0 t, 0 < s τ) →
      s 0 + p 0 < s t + p t ∧ 3 * s 0 + p 0 + f 0 < 3 * s t + p t + f t) ∧
    (0 < s 0 → ∃ T > 0, ∀ t ∈ Ioc 0 T,
      s 0 + p 0 < s t + p t ∧ 3 * s 0 + p 0 + f 0 < 3 * s t + p t + f t) := by
  have hpos : ∀ x : ℝ, 0 < x → 0 < ε * (m1Deriv K x * m1 K x / L) := fun x hx ↦
    mul_pos hε (div_pos (mul_pos (m1Deriv_pos hK (by linarith)) (m1_pos hK hx)) hL)
  have hstrict_on : ∀ {t : ℝ}, 0 < t → (∀ τ ∈ Ioo 0 t, 0 < s τ) →
      s 0 + p 0 < s t + p t ∧ 3 * s 0 + p 0 + f 0 < 3 * s t + p t + f t := fun {t} ht hs_pos ↦ by
    have hgl : ∀ τ ∈ Ioo 0 t, 0 < deriv (fun r ↦ s r + p r) τ := fun τ hτ ↦ by
      rw [((firstOrderLargeV_conservation_defect hsol hτ.1.le).1.hasDerivAt
        (Ici_mem_nhds hτ.1)).deriv]
      exact hpos (s τ) (hs_pos τ hτ)
    have hfa : ∀ τ ∈ Ioo 0 t, 0 < deriv (fun r ↦ 3 * s r + p r + f r) τ := fun τ hτ ↦ by
      rw [((firstOrderLargeV_conservation_defect hsol hτ.1.le).2.hasDerivAt
        (Ici_mem_nhds hτ.1)).deriv]
      linarith [hpos (s τ) (hs_pos τ hτ)]
    refine ⟨strictMonoOn_of_deriv_pos (convex_Icc 0 t)
        (fun τ hτ ↦ (((firstOrderLargeV_conservation_defect hsol hτ.1).1).continuousWithinAt).mono
          Icc_subset_Ici_self)
        (fun τ hτ ↦ by rw [interior_Icc] at hτ; exact hgl τ hτ)
        ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht,
      strictMonoOn_of_deriv_pos (convex_Icc 0 t)
        (fun τ hτ ↦ (((firstOrderLargeV_conservation_defect hsol hτ.1).2).continuousWithinAt).mono
          Icc_subset_Ici_self)
        (fun τ hτ ↦ by rw [interior_Icc] at hτ; exact hfa τ hτ)
        ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht⟩
  refine ⟨fun t _ hst ↦ hpos (s t) hst, hstrict_on, fun hs0 ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousWithinAt_iff.mp
    (hsol 0 le_rfl).1.continuousWithinAt (s 0 / 2) (half_pos hs0)
  refine ⟨δ / 2, half_pos hδ, fun t ht ↦ hstrict_on ht.1 fun τ hτ ↦ ?_⟩
  have hsτ := hδ_spec hτ.1.le
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]; linarith [hτ.2, ht.2])
  rw [Real.dist_eq] at hsτ; linarith [(abs_lt.mp hsτ).1]

/-- For every `0 < K`, `0 < L`, `0 < κ`, and `0 < ε` with `ε * κ ≤ K + 1`, there exists a global
pure-TG solution `(s, p, f)` of `IsFirstOrderLargeVQSSASolution K L κ ε` (`s 0 = 1, p 0 = 0,
f 0 = 0`) along which glycerol and fatty-acid conservation strictly fail at every `t > 0`:
`1 < s t + p t` and `3 < 3 * s t + p t + f t`. -/
theorem exists_firstOrderLargeVQSSASolution_conservation_broken {K L κ ε : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hκ : 0 < κ) (hε : 0 < ε) (hsmall : ε * κ ≤ K + 1) :
    ∃ s p f : ℝ → ℝ,
      IsFirstOrderLargeVQSSASolution K L κ ε s p f ∧
      s 0 = 1 ∧ p 0 = 0 ∧ f 0 = 0 ∧
      ∀ t > 0, 1 < s t + p t ∧ 3 < 3 * s t + p t + f t := by
  obtain ⟨s, p, f, hsol, hs0, hp0, hf0, hbds⟩ :=
    exists_firstOrderLargeVQSSASolution (L := L) hK hκ.le hε.le hsmall
  refine ⟨s, p, f, hsol, hs0, hp0, hf0, fun t ht ↦ ?_⟩
  have hbr := (firstOrderLargeV_conservation_strictly_broken hK hL hε hsol).2.1 ht
    fun τ hτ ↦ (hbds τ hτ.1.le).2.1
  rw [hs0, hp0, hf0] at hbr
  exact ⟨by linarith [hbr.1], by linarith [hbr.2]⟩

/-- Including the leading-order intermediate mass `ε * m1 K (s t) / L` in total glycerol and
`2 * ε * m1 K (s t) / L` in total fatty acids cancels the `O(ε)` drift of
`IsFirstOrderLargeVQSSASolution`, leaving pure `O(ε²)` derivatives. -/
theorem firstOrderLargeV_restored_conservation_residual {K L κ ε : ℝ} {s p f : ℝ → ℝ}
    (hsol : IsFirstOrderLargeVQSSASolution K L κ ε s p f) {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hKs : K + s t ≠ 0) :
    HasDerivWithinAt (fun τ ↦ s τ + ε * m1 K (s τ) / L + p τ)
      (ε ^ 2 * (κ * m1Deriv K (s t) * (m1 K (s t)) ^ 2 / L)) (Ici 0) t ∧
    HasDerivWithinAt (fun τ ↦ 3 * s τ + 2 * ε * m1 K (s τ) / L + p τ + f τ)
      (2 * ε ^ 2 * (κ * m1Deriv K (s t) * (m1 K (s t)) ^ 2 / L)) (Ici 0) t := by
  obtain ⟨hs, hp, hf⟩ := hsol t ht
  have hm1_d := (hasDerivAt_m1_eq_m1Deriv hKs).comp_hasDerivWithinAt t hs
  exact ⟨((hs.add ((hm1_d.const_mul ε).div_const L)).add hp).congr_deriv (by ring),
    ((((hs.const_mul 3).add ((hm1_d.const_mul (2 * ε)).div_const L)).add hp).add hf).congr_deriv
      (by ring)⟩

/-! ## 3. Third-Order Large-`V` Slow-Manifold Expansion and QSSA Root Asymptotics -/

/-- First-order term `q₁(s) = m1 K s / V` in the large-`V` asymptotic expansion of `q`. -/
def largeVQTerm1 (K V s : ℝ) : ℝ := m1 K s / V

/-- Defining equality for `largeVQTerm1`. -/
theorem largeVQTerm1_def (K V s : ℝ) : largeVQTerm1 K V s = m1 K s / V := rfl

/-- Second-order term `q₂(s) = (m1 K s / V ^ 2) * (-(2 * κ - 1) * m1 K s + m1Deriv K s / L)`. -/
def largeVQTerm2 (K L V κ s : ℝ) : ℝ :=
  (m1 K s / V ^ 2) * (-(2 * κ - 1) * m1 K s + m1Deriv K s / L)

/-- Defining equality for `largeVQTerm2`. -/
theorem largeVQTerm2_def (K L V κ s : ℝ) :
    largeVQTerm2 K L V κ s = (m1 K s / V ^ 2) * (-(2 * κ - 1) * m1 K s + m1Deriv K s / L) := rfl

/-- Third-order term `q₃(s)` in the large-`V` asymptotic expansion of `q`:
`(m1 K s / V ^ 3) * (((4 - 9 * κ) / L) * m1Deriv K s * m1 K s +
(2 * (2 * κ - 1) ^ 2 - 1) * (m1 K s) ^ 2 +
(m1Deriv2 K s * m1 K s + (m1Deriv K s) ^ 2) / L ^ 2)`. -/
def largeVQTerm3 (K L V κ s : ℝ) : ℝ :=
  (m1 K s / V ^ 3) *
    (((4 - 9 * κ) / L) * m1Deriv K s * m1 K s + (2 * (2 * κ - 1) ^ 2 - 1) * (m1 K s) ^ 2 +
      (m1Deriv2 K s * m1 K s + (m1Deriv K s) ^ 2) / L ^ 2)

/-- Defining equality for `largeVQTerm3`. -/
theorem largeVQTerm3_def (K L V κ s : ℝ) :
    largeVQTerm3 K L V κ s =
      (m1 K s / V ^ 3) *
        (((4 - 9 * κ) / L) * m1Deriv K s * m1 K s + (2 * (2 * κ - 1) ^ 2 - 1) * (m1 K s) ^ 2 +
          (m1Deriv2 K s * m1 K s + (m1Deriv K s) ^ 2) / L ^ 2) := rfl

/-- Third-order large-`V` slow-manifold approximation `q₁(s) + q₂(s) + q₃(s)`. -/
def largeVQApprox3 (K L V κ s : ℝ) : ℝ :=
  largeVQTerm1 K V s + largeVQTerm2 K L V κ s + largeVQTerm3 K L V κ s

/-- Defining equality for `largeVQApprox3`. -/
theorem largeVQApprox3_def (K L V κ s : ℝ) :
    largeVQApprox3 K L V κ s =
      largeVQTerm1 K V s + largeVQTerm2 K L V κ s + largeVQTerm3 K L V κ s := rfl

private def largeVQ2 (K L κ s : ℝ) : ℝ :=
  m1 K s * (((4 - 9 * κ) / L) * m1Deriv K s * m1 K s + (2 * (2 * κ - 1) ^ 2 - 1) * (m1 K s) ^ 2 +
    (m1Deriv2 K s * m1 K s + (m1Deriv K s) ^ 2) / L ^ 2)

private def largeVQ2Deriv (K L κ s : ℝ) : ℝ :=
  let m := m1 K s; let d1 := m1Deriv K s; let d2 := m1Deriv2 K s
  d1 * (((4 - 9 * κ) / L) * d1 * m + (2 * (2 * κ - 1) ^ 2 - 1) * m ^ 2 +
      (d2 * m + d1 ^ 2) / L ^ 2) +
    m * (((4 - 9 * κ) / L) * (d2 * m + d1 ^ 2) + 2 * (2 * (2 * κ - 1) ^ 2 - 1) * m * d1 +
      (m1Deriv3 K s * m + 3 * d2 * d1) / L ^ 2)

private lemma hasDerivAt_largeVQ2 {K L κ s : ℝ} (hKs : K + s ≠ 0) :
    HasDerivAt (largeVQ2 K L κ) (largeVQ2Deriv K L κ s) s := by
  dsimp only [largeVQ2, largeVQ2Deriv]
  have hm := hasDerivAt_m1_eq_m1Deriv hKs
  have hd1 := hasDerivAt_m1Deriv hKs
  have hd2 := hasDerivAt_m1Deriv2 hKs
  have ht1 : HasDerivAt (fun x ↦ ((4 - 9 * κ) / L) * m1Deriv K x * m1 K x)
      (((4 - 9 * κ) / L) * (m1Deriv2 K s * m1 K s + (m1Deriv K s) ^ 2)) s :=
    (((hd1.mul hm).const_mul ((4 - 9 * κ) / L)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)).congr_deriv
      (by ring)
  have ht2 : HasDerivAt (fun x ↦ (2 * (2 * κ - 1) ^ 2 - 1) * (m1 K x) ^ 2)
      (2 * (2 * (2 * κ - 1) ^ 2 - 1) * m1 K s * m1Deriv K s) s :=
    ((hasDerivAt_sq_fun hm).const_mul (2 * (2 * κ - 1) ^ 2 - 1)).congr_deriv (by ring)
  have ht3 : HasDerivAt (fun x ↦ (m1Deriv2 K x * m1 K x + (m1Deriv K x) ^ 2) / L ^ 2)
      ((m1Deriv3 K s * m1 K s + 3 * m1Deriv2 K s * m1Deriv K s) / L ^ 2) s :=
    (((hd2.mul hm).add (hasDerivAt_sq_fun hd1)).div_const (L ^ 2)).congr_deriv (by ring)
  exact (hm.mul ((ht1.add ht2).add ht3)).congr_deriv (by dsimp only [Pi.add_apply])

private lemma largeV_slowManifold_cubic_id {K L V κ s : ℝ}
    (hL : L ≠ 0) (hV : V ≠ 0) (hKs : K + s ≠ 0) (hden : 1 + largeVQApprox3 K L V κ s ≠ 0) :
    let v := 1 / V; let m := m1 K s
    let S_Q := largeVQ1 K L κ s + v * largeVQ2 K L κ s; let Qp := m + v * S_Q
    let S_Qd := largeVQ1Deriv K L κ s + v * largeVQ2Deriv K L κ s
    let q₃ := largeVQApprox3 K L V κ s
    (1 / L) * (deriv (largeVQApprox3 K L V κ) s * (-m + V * κ * q₃ ^ 2)) -
        (m - V * dgLoss κ q₃) =
      (1 / V ^ 3) *
        ((2 * κ - 1) * (2 * m * largeVQ2 K L κ s + S_Q ^ 2) +
          S_Q * (3 * m ^ 2 + 3 * v * m * S_Q + v ^ 2 * S_Q ^ 2) +
          (1 / L) * (-m * largeVQ2Deriv K L κ s +
            κ * m1Deriv K s * S_Q * (2 * m + v * S_Q) + κ * S_Qd * Qp ^ 2) -
          Qp ^ 4 / (1 + q₃)) := by
  intro v m S_Q Qp S_Qd q₃
  have hfn : largeVQApprox3 K L V κ =
      fun x ↦ m1 K x / V + largeVQ1 K L κ x / V ^ 2 + largeVQ2 K L κ x / V ^ 3 := by
    ext x
    rw [largeVQApprox3_def, largeVQTerm1_def, largeVQTerm2_def, largeVQTerm3_def, largeVQ1_def]
    dsimp only [largeVQ2]; ring
  have hderiv : deriv (largeVQApprox3 K L V κ) s = v * (m1Deriv K s + v * S_Qd) := by
    have hd : HasDerivAt (largeVQApprox3 K L V κ)
        (m1Deriv K s / V + largeVQ1Deriv K L κ s / V ^ 2 + largeVQ2Deriv K L κ s / V ^ 3) s := by
      rw [hfn]
      exact (((hasDerivAt_m1_eq_m1Deriv hKs).div_const V).add
        ((hasDerivAt_largeVQ1 hKs).div_const (V ^ 2))).add
        ((hasDerivAt_largeVQ2 hKs).div_const (V ^ 3))
    rw [hd.deriv]; dsimp only [v, S_Qd]; ring
  have hq3_eq : q₃ = v * Qp := by
    dsimp only [q₃, v, Qp, S_Q, m]
    rw [largeVQApprox3_def, largeVQTerm1_def, largeVQTerm2_def, largeVQTerm3_def, largeVQ1_def]
    dsimp only [largeVQ2]; ring
  have hdg : V * dgLoss κ q₃ =
      Qp + (2 * κ - 1) * v * Qp ^ 2 + v ^ 2 * Qp ^ 3 - v ^ 3 * (Qp ^ 4 / (1 + q₃)) := by
    rw [dgLoss_def]
    have hm2 : V * m2 q₃ = rescaledM2LargeV v Qp := by
      rw [hq3_eq]
      have h := inv_eps_mul_m2_eq_rescaledM2LargeV (one_div_ne_zero hV) Qp
      rwa [show (1 : ℝ) / v = V from one_div_one_div V] at h
    rw [mul_add, hm2, rescaledM2LargeV_taylor_three (hq3_eq ▸ hden), hq3_eq]
    have hvV : V * v = 1 := mul_one_div_cancel hV
    calc Qp - v * Qp ^ 2 + v ^ 2 * Qp ^ 3 - v ^ 3 * Qp ^ 4 / (1 + v * Qp) +
          V * (2 * κ * (v * Qp) ^ 2)
      _ = Qp - v * Qp ^ 2 + 2 * κ * (V * v) * v * Qp ^ 2 +
          v ^ 2 * Qp ^ 3 - v ^ 3 * (Qp ^ 4 / (1 + v * Qp)) := by ring
      _ = _ := by rw [hvV]; ring
  rw [hderiv, hdg, hq3_eq]
  dsimp only [v, Qp, S_Q, S_Qd, m, largeVQ1Deriv, largeVQ2]
  rw [largeVQ1_def]; field_simp [hV, hL]; ring

private lemma b_add {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x + y| ≤ A + B :=
  (abs_add_le x y).trans (add_le_add hx hy)

private lemma b_sub {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x - y| ≤ A + B :=
  (abs_sub x y).trans (add_le_add hx hy)

private lemma b_neg {x A : ℝ} (hx : |x| ≤ A) : |-x| ≤ A := (abs_neg x).trans_le hx

private lemma b_mul {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

private lemma b_sq {x A : ℝ} (hx : |x| ≤ A) : |x ^ 2| ≤ A ^ 2 := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2

private lemma b_div {x y A B : ℝ} (hx : |x| ≤ A) (hy : |1 / y| ≤ B) : |x / y| ≤ A * B := by
  rw [div_eq_mul_one_div]; exact b_mul hx hy

private lemma abs_largeVQ_uniform_bound {K L κ : ℝ} (hK : 0 < K) (hL : 0 < L) (hκ : 0 ≤ κ) :
    let M : ℝ := max 1 (max (1 / K) (max (1 / L) (1 + 2 * κ)))
    let B : ℝ := 44 * M ^ 5
    1 ≤ B ∧ 1 / K ≤ B ∧ 1 / L ≤ B ∧ 1 + 2 * κ ≤ B ∧
    ∀ s ≥ 0, |largeVQ1 K L κ s| ≤ B ∧ |largeVQ2 K L κ s| ≤ B ∧
      |largeVQ1Deriv K L κ s| ≤ B ∧ |largeVQ2Deriv K L κ s| ≤ B := by
  intro M B
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMK : 1 / K ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hML : 1 / L ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMκ : 1 + 2 * κ ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hM3 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have hM4 : M ^ 3 ≤ M ^ 4 := by nlinarith
  have hM5 : M ^ 4 ≤ M ^ 5 := by nlinarith
  refine ⟨by dsimp only [B]; linarith, by dsimp only [B]; linarith,
    by dsimp only [B]; linarith, by dsimp only [B]; linarith, fun s hs ↦ ?_⟩
  have hc2 : |(2 : ℝ)| ≤ 2 := by norm_num
  have hc3 : |(3 : ℝ)| ≤ 3 := by norm_num
  have hm : |m1 K s| ≤ 1 := by rw [abs_of_nonneg (m1_nonneg hK hs)]; exact (m1_lt_one hK hs).le
  have hd1 : |m1Deriv K s| ≤ M := by
    rw [abs_of_nonneg (m1Deriv_pos hK (by linarith)).le]; exact (m1Deriv_le_inv_K hK hs).trans hMK
  have hd2 : |m1Deriv2 K s| ≤ 2 * M ^ 2 := (abs_m1Deriv2_le hK hs).trans (by
    rw [show (2 : ℝ) / K ^ 2 = 2 * (1 / K) ^ 2 by ring]; nlinarith [div_nonneg zero_le_one hK.le])
  have hd3 : |m1Deriv3 K s| ≤ 6 * M ^ 3 := (abs_m1Deriv3_le hK hs).trans (by
    rw [show (6 : ℝ) / K ^ 3 = 6 * (1 / K) ^ 3 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMK 3) (by norm_num))
  have hL1 : |1 / L| ≤ M := by rw [abs_of_pos (one_div_pos.mpr hL)]; exact hML
  have hL2 : |1 / L ^ 2| ≤ M ^ 2 := by
    rw [abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hL)),
      show (1 : ℝ) / L ^ 2 = (1 / L) ^ 2 by ring]
    nlinarith [div_nonneg zero_le_one hL.le]
  have hκ1 : |1 - 2 * κ| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
  have hκ49 : |(4 - 9 * κ) / L| ≤ 5 * M ^ 2 :=
    (b_div (show |4 - 9 * κ| ≤ 5 * M from abs_le.mpr ⟨by linarith, by linarith⟩)
      hL1).trans_eq (by ring)
  have hκsq : |2 * (2 * κ - 1) ^ 2 - 1| ≤ 3 * M ^ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (2 * κ - 1)], by nlinarith⟩
  have hd2m : |m1Deriv2 K s * m1 K s + (m1Deriv K s) ^ 2| ≤ 3 * M ^ 2 :=
    (b_add (b_mul hd2 hm) (b_sq hd1)).trans (by ring_nf; linarith)
  have hd3m : |m1Deriv3 K s * m1 K s + 3 * m1Deriv2 K s * m1Deriv K s| ≤ 12 * M ^ 3 :=
    (b_add (b_mul hd3 hm) (b_mul (b_mul hc3 hd2) hd1)).trans (by ring_nf; linarith)
  have hQ1 : |largeVQ1 K L κ s| ≤ 2 * M ^ 2 := by
    rw [largeVQ1_def]
    exact (b_add (b_div (b_mul hd1 hm) hL1) (b_mul hκ1 (b_sq hm))).trans (by ring_nf; linarith)
  have hinner : |((4 - 9 * κ) / L) * m1Deriv K s * m1 K s +
      (2 * (2 * κ - 1) ^ 2 - 1) * (m1 K s) ^ 2 +
      (m1Deriv2 K s * m1 K s + (m1Deriv K s) ^ 2) / L ^ 2| ≤ 11 * M ^ 4 :=
    (b_add (b_add (b_mul (b_mul hκ49 hd1) hm) (b_mul hκsq (b_sq hm)))
      (b_div hd2m hL2)).trans (by ring_nf; linarith)
  have hQ2 : |largeVQ2 K L κ s| ≤ 11 * M ^ 4 := (b_mul hm hinner).trans_eq (one_mul _)
  have hQd1 : |largeVQ1Deriv K L κ s| ≤ 5 * M ^ 3 :=
    (b_add (b_div hd2m hL1)
      (b_mul (b_mul (b_mul hc2 hκ1) hm) hd1)).trans (by ring_nf; linarith)
  have hinD : |((4 - 9 * κ) / L) * (m1Deriv2 K s * m1 K s + (m1Deriv K s) ^ 2) +
      2 * (2 * (2 * κ - 1) ^ 2 - 1) * m1 K s * m1Deriv K s +
      (m1Deriv3 K s * m1 K s + 3 * m1Deriv2 K s * m1Deriv K s) / L ^ 2| ≤ 33 * M ^ 5 :=
    (b_add (b_add (b_mul hκ49 hd2m) (b_mul (b_mul (b_mul hc2 hκsq) hm) hd1))
      (b_div hd3m hL2)).trans (by ring_nf; linarith)
  have hQd2 : |largeVQ2Deriv K L κ s| ≤ 44 * M ^ 5 :=
    (b_add (b_mul hd1 hinner) (b_mul hm hinD)).trans (by ring_nf; linarith)
  exact ⟨by dsimp only [B]; linarith, by dsimp only [B]; linarith,
    by dsimp only [B]; linarith, hQd2⟩

private lemma largeV_cubic_rem_bound
    {B L κ v m d1 Q₂ S_Q Qp q₃ Qd₂ S_Qd : ℝ}
    (hB1 : 1 ≤ B) (hL : 0 < L) (hκ : 0 ≤ κ) (h1L : 1 / L ≤ B) (h12κ : 1 + 2 * κ ≤ B)
    (hv0 : 0 < v) (hv1 : v ≤ 1) (hm : |m| ≤ 1) (hd1 : |d1| ≤ B) (hQ₂ : |Q₂| ≤ B)
    (hSQ : |S_Q| ≤ 2 * B) (hQp : |Qp| ≤ 3 * B) (hQd₂ : |Qd₂| ≤ B) (hSQd : |S_Qd| ≤ 2 * B)
    (h1q₃ : 1 / 2 ≤ 1 + q₃) :
    |(2 * κ - 1) * (2 * m * Q₂ + S_Q ^ 2) +
        S_Q * (3 * m ^ 2 + 3 * v * m * S_Q + v ^ 2 * S_Q ^ 2) +
        (1 / L) * (-m * Qd₂ + κ * d1 * S_Q * (2 * m + v * S_Q) + κ * S_Qd * Qp ^ 2) -
        Qp ^ 4 / (1 + q₃)| ≤ 221 * B ^ 5 := by
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have hB3 : B ^ 2 ≤ B ^ 3 := by nlinarith
  have hB4 : B ^ 3 ≤ B ^ 4 := by nlinarith
  have hB5 : B ^ 4 ≤ B ^ 5 := by nlinarith
  have hc2 : |(2 : ℝ)| ≤ 2 := by norm_num
  have hc3 : |(3 : ℝ)| ≤ 3 := by norm_num
  have hv : |v| ≤ 1 := by rw [abs_of_pos hv0]; exact hv1
  have hκB : |κ| ≤ B := by rw [abs_of_nonneg hκ]; linarith
  have h2κ1 : |2 * κ - 1| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1Lb : |1 / L| ≤ B := by rw [abs_of_pos (one_div_pos.mpr hL)]; exact h1L
  have hp4 : |Qp ^ 4 / (1 + q₃)| ≤ 162 * B ^ 4 := by
    rw [abs_div, abs_pow, abs_of_pos (by linarith : 0 < 1 + q₃)]
    exact (div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hQp 4)
      (by norm_num) h1q₃).trans_eq (by ring)
  exact (b_sub (b_add (b_add
      (b_mul h2κ1 (b_add (b_mul (b_mul hc2 hm) hQ₂) (b_sq hSQ)))
      (b_mul hSQ (b_add (b_add (b_mul hc3 (b_sq hm))
        (b_mul (b_mul (b_mul hc3 hv) hm) hSQ)) (b_mul (b_sq hv) (b_sq hSQ)))))
      (b_mul h1Lb (b_add (b_add (b_mul (b_neg hm) hQd₂)
        (b_mul (b_mul (b_mul hκB hd1) hSQ) (b_add (b_mul hc2 hm) (b_mul hv hSQ))))
        (b_mul (b_mul hκB hSQd) (b_sq hQp))))) hp4).trans (by ring_nf; linarith)

/-- **Third-Order Large-`V` Slow-Manifold Invariance (`O(1 / V³)` Residual)**: for `0 < K`,
`0 < L`, and `0 ≤ κ`, there exist `V₀ > 0` and `C > 0` such that uniformly for all `V ≥ V₀` and
all `s ≥ 0`, `1 / 2 ≤ 1 + largeVQApprox3 K L V κ s` and the slow-manifold ODE residual of
`q₃(s) := largeVQApprox3 K L V κ s` satisfies
`|(1 / L) * (deriv (largeVQApprox3 K L V κ) s * (-m1 K s + V * κ * q₃(s) ^ 2)) -
(m1 K s - V * dgLoss κ (q₃(s)))| ≤ C / V ^ 3`. -/
theorem largeV_thirdOrder_slowManifold_residual {K L κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hκ : 0 ≤ κ) :
    ∃ V₀ > 0, ∃ C > 0, ∀ {V s : ℝ}, V₀ ≤ V → 0 ≤ s →
      1 / 2 ≤ 1 + largeVQApprox3 K L V κ s ∧
      |(1 / L) *
          (deriv (largeVQApprox3 K L V κ) s *
            (-m1 K s + V * κ * (largeVQApprox3 K L V κ s) ^ 2)) -
        (m1 K s - V * dgLoss κ (largeVQApprox3 K L V κ s))| ≤ C / V ^ 3 := by
  let M : ℝ := max 1 (max (1 / K) (max (1 / L) (1 + 2 * κ)))
  let B : ℝ := 44 * M ^ 5
  obtain ⟨hB1, h1K, h1L, h12κ, hcoeff⟩ := abs_largeVQ_uniform_bound hK hL hκ
  refine ⟨6 * B, by linarith, 221 * B ^ 5, by positivity, fun {V s} hV hs ↦ ?_⟩
  have hV_pos : 0 < V := by linarith
  set v := 1 / V
  have hv0 : 0 < v := one_div_pos.mpr hV_pos
  have hv1 : v ≤ 1 := div_le_one_of_le₀ (by linarith) hV_pos.le
  have hv_abs : |v| ≤ 1 := by rw [abs_of_pos hv0]; exact hv1
  obtain ⟨hQ1, hQ2, hQd1, hQd2⟩ := hcoeff s hs
  have hm : |m1 K s| ≤ 1 := by rw [abs_of_nonneg (m1_nonneg hK hs)]; exact (m1_lt_one hK hs).le
  have hd1 : |m1Deriv K s| ≤ B := by
    rw [abs_of_nonneg (m1Deriv_pos hK (by linarith)).le]; exact (m1Deriv_le_inv_K hK hs).trans h1K
  set S_Q := largeVQ1 K L κ s + v * largeVQ2 K L κ s
  set Qp := m1 K s + v * S_Q
  set S_Qd := largeVQ1Deriv K L κ s + v * largeVQ2Deriv K L κ s
  have hSQ : |S_Q| ≤ 2 * B := (b_add hQ1 (b_mul hv_abs hQ2)).trans (by linarith)
  have hQp : |Qp| ≤ 3 * B := (b_add hm (b_mul hv_abs hSQ)).trans (by linarith)
  have hSQd : |S_Qd| ≤ 2 * B := (b_add hQd1 (b_mul hv_abs hQd2)).trans (by linarith)
  have hq3_eq : largeVQApprox3 K L V κ s = v * Qp := by
    dsimp only [v, Qp, S_Q]
    rw [largeVQApprox3_def, largeVQTerm1_def, largeVQTerm2_def, largeVQTerm3_def, largeVQ1_def]
    dsimp only [largeVQ2]; ring
  have hq3_abs : |largeVQApprox3 K L V κ s| ≤ 1 / 2 := by
    rw [hq3_eq, abs_mul, abs_of_pos hv0]
    calc v * |Qp| ≤ (3 * B) / V := by
          dsimp only [v]; rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hQp hV_pos.le
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hV_pos (by norm_num)]; linarith
  have h1q3 : 1 / 2 ≤ 1 + largeVQApprox3 K L V κ s := by linarith [(abs_le.mp hq3_abs).1]
  refine ⟨h1q3, ?_⟩
  rw [largeV_slowManifold_cubic_id hL.ne' hV_pos.ne' (by linarith) (by linarith),
    abs_mul, abs_of_pos (div_pos zero_lt_one (pow_pos hV_pos 3)), one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right
    (largeV_cubic_rem_bound hB1 hL hκ h1L h12κ hv0 hv1 hm hd1 hQ2 hSQ hQp hQd2 hSQd h1q3)
    (pow_nonneg hV_pos.le 3)

private lemma qssaRoot_largeV_res_id {V κ m : ℝ} (hV : V ≠ 0)
    (h1qA : 1 + (m / V - (2 * κ - 1) * m ^ 2 / V ^ 2 +
      (2 * (2 * κ - 1) ^ 2 - 1) * m ^ 3 / V ^ 3) ≠ 0) :
    let α := 2 * κ - 1; let u := m / V; let S := -α + (2 * α ^ 2 - 1) * u; let P := 1 + u * S
    let qA := m / V - α * m ^ 2 / V ^ 2 + (2 * α ^ 2 - 1) * m ^ 3 / V ^ 3
    m - V * dgLoss κ qA =
      -(m ^ 4 / V ^ 3) *
        (α * (2 * (2 * α ^ 2 - 1) + S ^ 2) + S * (3 + 3 * (u * S) + (u * S) ^ 2) -
          P ^ 4 / (1 + qA)) := by
  intro α u S P qA
  rw [dgLoss_def, m2_def]
  have hqA_uP : qA = u * P := by dsimp only [qA, u, P, S]; ring
  have hm2 : V * (qA / (1 + qA)) =
      m * (P - u * P ^ 2 + u ^ 2 * P ^ 3) - (m ^ 4 / V ^ 3) * (P ^ 4 / (1 + qA)) := by
    have ht := rescaledM2LargeV_taylor_three (ε := 1) (Q := qA) (by simpa using h1qA)
    rw [rescaledM2LargeV_def] at ht; simp only [one_mul, one_pow] at ht
    rw [ht, hqA_uP]; dsimp only [u]; field_simp [hV, h1qA]
  have hpoly : m - (m * (P - u * P ^ 2 + u ^ 2 * P ^ 3) + V * (2 * κ * (u * P) ^ 2)) =
      -(m ^ 4 / V ^ 3) *
        (α * (2 * (2 * α ^ 2 - 1) + S ^ 2) + S * (3 + 3 * (u * S) + (u * S) ^ 2)) := by
    dsimp only [P, S, u, α]; field_simp [hV]; ring
  rw [mul_add, hm2, hqA_uP]; linarith

private lemma qssaRoot_largeV_rem_bound {α u S P qA X : ℝ}
    (hX1 : 1 ≤ X) (hα : |α| ≤ X) (hS : |S| ≤ (7 / 4) * X) (huS : |u * S| ≤ 7 / 16)
    (hP : |P| ≤ 23 / 16) (hqA : 0 ≤ qA) :
    |α * (2 * (2 * α ^ 2 - 1) + S ^ 2) + S * (3 + 3 * (u * S) + (u * S) ^ 2) -
      P ^ 4 / (1 + qA)| ≤ 23 * X ^ 3 := by
  have hX_pos : 0 < X := by linarith
  have hX3 : 1 ≤ X ^ 3 := by nlinarith [sq_nonneg X]
  have hXle : X ≤ X ^ 3 := by nlinarith [sq_nonneg X]
  have hc2 : |(2 : ℝ)| ≤ 2 := by norm_num
  have h2a_abs : |2 * α ^ 2 - 1| ≤ 3 * X ^ 2 := by
    have hsq : α ^ 2 ≤ X ^ 2 := by have := abs_le.mp hα; nlinarith
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg α], by nlinarith⟩
  have hpoly : |3 + 3 * (u * S) + (u * S) ^ 2| ≤ 5 := by
    have h1 := abs_le.mp huS; have h2 : (u * S) ^ 2 ≤ 49 / 256 := by nlinarith
    exact abs_le.mpr ⟨by linarith [sq_nonneg (u * S)], by linarith⟩
  have ht3 : |P ^ 4 / (1 + qA)| ≤ 5 * X ^ 3 := by
    rw [abs_div, abs_pow, abs_of_pos (by linarith : 0 < 1 + qA)]
    have hP4 : |P| ^ 4 ≤ (5 : ℝ) := (pow_le_pow_left₀ (abs_nonneg _) hP 4).trans (by norm_num)
    exact (div_le_self (by positivity) (by linarith)).trans (hP4.trans (by linarith))
  exact (b_sub (b_add (b_mul hα (b_add (b_mul hc2 h2a_abs) (b_sq hS))) (b_mul hS hpoly))
    ht3).trans (by ring_nf; linarith [pow_pos hX_pos 3])

private lemma qssaRoot_largeV_aux_bounds {V κ m : ℝ}
    (hκ : 0 ≤ κ) (hm_nn : 0 ≤ m) (hm_le : m ≤ 1) (hV : 4 * (1 + 2 * κ) ≤ V) :
    let X := 1 + 2 * κ; let α := 2 * κ - 1
    let qA := m / V - α * m ^ 2 / V ^ 2 + (2 * α ^ 2 - 1) * m ^ 3 / V ^ 3
    0 ≤ qA ∧ qA ≤ 1 / 2 ∧ |m - V * dgLoss κ qA| ≤ (23 * X ^ 3 * m ^ 4) / V ^ 3 := by
  intro X α qA
  have hX1 : 1 ≤ X := by dsimp only [X]; linarith
  have hX_pos : 0 < X := by linarith
  have hV_pos : 0 < V := by linarith
  set u := m / V
  have hu_nn : 0 ≤ u := div_nonneg hm_nn hV_pos.le
  have hu_bound : u ≤ 1 / (4 * X) := by
    dsimp only [u]; rw [div_le_div_iff₀ hV_pos (by positivity)]; nlinarith
  have hu_abs : |u| ≤ 1 / (4 * X) := by rw [abs_of_nonneg hu_nn]; exact hu_bound
  have hu_le : u ≤ 1 / 4 := hu_bound.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hα_abs : |α| ≤ X :=
    abs_le.mpr ⟨by dsimp only [α, X]; linarith, by dsimp only [α, X]; linarith⟩
  have hαu_abs : |α * u| ≤ 1 / 4 := (b_mul hα_abs hu_abs).trans_eq (by field_simp [hX_pos.ne'])
  have hqA_eq : qA = u * (1 - α * u + 2 * (α * u) ^ 2 - u ^ 2) := by dsimp only [qA, u]; ring
  have hqA_nn : 0 ≤ qA := by
    rw [hqA_eq]
    have h1 := abs_le.mp hαu_abs; have h2 : u ^ 2 ≤ 1 / 16 := by nlinarith
    exact mul_nonneg hu_nn (by nlinarith [sq_nonneg (α * u)])
  have hqA_half : qA ≤ 1 / 2 := by
    rw [hqA_eq]
    have h1 := abs_le.mp hαu_abs; have h2 : (α * u) ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith [sq_nonneg u]
  set S := -α + (2 * α ^ 2 - 1) * u; set P := 1 + u * S
  have h2a : |2 * α ^ 2 - 1| ≤ 3 * X ^ 2 := by
    have hsq : α ^ 2 ≤ X ^ 2 := by have := abs_le.mp hα_abs; nlinarith
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg α], by nlinarith⟩
  have ht2 : |(2 * α ^ 2 - 1) * u| ≤ (3 / 4) * X :=
    (b_mul h2a hu_abs).trans_eq (by field_simp [hX_pos.ne'])
  have hS_abs : |S| ≤ (7 / 4) * X := (b_add (b_neg hα_abs) ht2).trans (by linarith)
  have huS_abs : |u * S| ≤ 7 / 16 :=
    (b_mul hu_abs hS_abs).trans_eq (by field_simp [hX_pos.ne']; ring)
  have hP_abs : |P| ≤ 23 / 16 := (b_add (by norm_num : |(1 : ℝ)| ≤ 1) huS_abs).trans (by norm_num)
  refine ⟨hqA_nn, hqA_half, ?_⟩
  rw [qssaRoot_largeV_res_id hV_pos.ne' (m := m) (κ := κ) (by linarith),
    abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ m ^ 4 / V ^ 3)]
  exact (mul_le_mul_of_nonneg_left
    (qssaRoot_largeV_rem_bound hX1 hα_abs hS_abs huS_abs hP_abs hqA_nn)
    (by positivity)).trans_eq (by ring)

/-- **Third-Order Large-`V` Expansion of `qssaRoot` (`O(1 / V⁴)` Error)**: for `0 < K`, `0 ≤ κ`,
`0 ≤ s`, and `4 * (1 + 2 * κ) ≤ V`, the `L → ∞` limit of `largeVQApprox3` approximates
`qssaRoot K V κ s` within `(52 * (1 + 2 * κ) ^ 3 * (m1 K s) ^ 4) / V ^ 4`. -/
theorem qssaRoot_largeV_thirdOrder_approx {K V κ s : ℝ}
    (hK : 0 < K) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hV : 4 * (1 + 2 * κ) ≤ V) :
    |qssaRoot K V κ s -
      (m1 K s / V - (2 * κ - 1) * (m1 K s) ^ 2 / V ^ 2 +
        (2 * (2 * κ - 1) ^ 2 - 1) * (m1 K s) ^ 3 / V ^ 3)| ≤
      (52 * (1 + 2 * κ) ^ 3 * (m1 K s) ^ 4) / V ^ 4 ∧
    |qssaRoot K V κ s -
      (m1 K s / V - (2 * κ - 1) * (m1 K s) ^ 2 / V ^ 2 +
        (2 * (2 * κ - 1) ^ 2 - 1) * (m1 K s) ^ 3 / V ^ 3)| ≤
      (52 * (1 + 2 * κ) ^ 3) / V ^ 4 := by
  have hX1 : 1 ≤ 1 + 2 * κ := by linarith
  have hX_pos : 0 < 1 + 2 * κ := by linarith
  have hV_pos : 0 < V := by linarith
  have hvκ : 4 / (1 + 2 * κ) ≤ V := (div_le_self (by norm_num) hX1).trans (by linarith)
  have hadm := admissible_of_two_thirds hK hV_pos hκ hs
    (by linarith [(vKappaCond_iff hV_pos hκ).mp hvκ])
  have hm_nn : 0 ≤ m1 K s := m1_nonneg hK hs
  have hm_le : m1 K s ≤ 1 := (m1_lt_one hK hs).le
  have hqT_nn : 0 ≤ qssaRoot K V κ s := qssaRoot_nonneg K V κ s
  have hqT_half : qssaRoot K V κ s ≤ 1 / 2 := qssaRoot_le_half hK hV_pos hκ hs hvκ
  obtain ⟨hqA_nn, hqA_half, hres_le⟩ := qssaRoot_largeV_aux_bounds hκ hm_nn hm_le hV
  generalize hqA_eq :
    m1 K s / V - (2 * κ - 1) * (m1 K s) ^ 2 / V ^ 2 +
      (2 * (2 * κ - 1) ^ 2 - 1) * (m1 K s) ^ 3 / V ^ 3 = qA at hqA_nn hqA_half hres_le ⊢
  generalize hqT_eq : qssaRoot K V κ s = qT at hqT_nn hqT_half ⊢
  have hspec : V * dgLoss κ qT = m1 K s := hqT_eq ▸ qssaRoot_spec hK hV_pos hκ hs hadm
  have hfac := m1_sub_V_dgLoss_eq_qpi hqT_nn (show 0 ≤ qT + (qA - qT) by linarith) hspec
  rw [show qT + (qA - qT) = qA by ring] at hfac
  have hbrack_ge : 4 / 9 ≤ qpiBracket κ qT (qA - qT) := by
    rw [qpiBracket_def]
    have hκp : 0 ≤ 2 * κ * (2 * qT + (qA - qT)) := mul_nonneg (by positivity) (by linarith)
    have hinv : 4 / 9 ≤ 1 / ((1 + qT) * (1 + qT + (qA - qT))) := by
      rw [div_le_div_iff₀ (by norm_num) (mul_pos (by linarith) (by linarith))]; nlinarith
    linarith
  have hprod_eq : |qT - qA| * (V * qpiBracket κ qT (qA - qT)) = |m1 K s - V * dgLoss κ qA| := by
    rw [show m1 K s - V * dgLoss κ qA = (qT - qA) * (V * qpiBracket κ qT (qA - qT)) by
      rw [hfac]; ring, abs_mul, abs_of_pos (mul_pos hV_pos (by linarith))]
  have hmul : |qT - qA| * ((4 / 9) * V) ≤ (23 * (1 + 2 * κ) ^ 3 * (m1 K s) ^ 4) / V ^ 3 :=
    (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)).trans (hprod_eq ▸ hres_le)
  have hmain : |qT - qA| ≤ (52 * (1 + 2 * κ) ^ 3 * (m1 K s) ^ 4) / V ^ 4 :=
    calc |qT - qA| ≤ ((23 * (1 + 2 * κ) ^ 3 * (m1 K s) ^ 4) / V ^ 3) / ((4 / 9) * V) :=
          (le_div_iff₀ (show 0 < (4 / 9) * V by positivity)).mpr hmul
      _ = ((207 / 4) * (1 + 2 * κ) ^ 3 * (m1 K s) ^ 4) / V ^ 4 := by field_simp [hV_pos.ne']; ring
      _ ≤ (52 * (1 + 2 * κ) ^ 3 * (m1 K s) ^ 4) / V ^ 4 :=
          div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hX_pos.le 3, pow_nonneg hm_nn 4])
            (pow_nonneg hV_pos.le 4)
  refine ⟨hmain, hmain.trans (div_le_div_of_nonneg_right ?_ (pow_nonneg hV_pos.le 4))⟩
  have hm4 : (m1 K s) ^ 4 ≤ 1 := (pow_le_pow_left₀ hm_nn hm_le 4).trans_eq (one_pow 4)
  nlinarith [pow_nonneg hX_pos.le 3]

private lemma tendsto_of_abs_sub_le {f g : ℝ → ℝ} {a : ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (hle : ∀ᶠ x in atTop, |f x - a| ≤ g x) :
    Tendsto f atTop (𝓝 a) := by
  have hneg : Tendsto (fun x ↦ -g x) atTop (𝓝 0) := by simpa using hg.neg
  have h0 := tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hg
    (hle.mono fun _ h ↦ (abs_le.mp h).1) (hle.mono fun _ h ↦ (abs_le.mp h).2)
  simpa using h0.add_const a

private lemma tendsto_const_div_atTop (c : ℝ) : Tendsto (fun x : ℝ ↦ c / x) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul c

/-- Zero-order large-`V` limit: for fixed `0 < K`, `0 ≤ κ`, and `0 ≤ s`, `qssaRoot K V κ s → 0`
and `V * qssaRoot K V κ s → m1 K s` as `V → ∞`. -/
theorem tendsto_qssaRoot_largeV {K κ s : ℝ} (hK : 0 < K) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Tendsto (fun V ↦ qssaRoot K V κ s) atTop (𝓝 0) ∧
    Tendsto (fun V ↦ V * qssaRoot K V κ s) atTop (𝓝 (m1 K s)) := by
  have hbd : ∀ᶠ V in atTop, 0 < V ∧ qssaRoot K V κ s ≤ 3 / (2 * V) ∧
      |V * qssaRoot K V κ s - m1 K s| ≤ ((9 / 4) * (2 * κ + 1)) / V := by
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with V hV
    have hV_pos : 0 < V := by linarith
    have hvκ : 4 / (1 + 2 * κ) ≤ V := (div_le_self (by norm_num) (by linarith)).trans hV
    have hadm := admissible_of_two_thirds hK hV_pos hκ hs
      (by linarith [(vKappaCond_iff hV_pos hκ).mp hvκ])
    have hb := (qssaRoot_le_m1_div_V hK hV_pos hκ hs hadm).2.1 hvκ
    have hq_nn := qssaRoot_nonneg K V κ s
    have hq_le : qssaRoot K V κ s ≤ 3 / (2 * V) := hb.1.trans hb.2
    have hdiff : V * qssaRoot K V κ s - m1 K s =
        V * (qssaRoot K V κ s) ^ 2 * (1 / (1 + qssaRoot K V κ s) - 2 * κ) := by
      rw [← qssaRoot_spec hK hV_pos hκ hs hadm, dgLoss_def, m2_def]
      field_simp [(by linarith : 1 + qssaRoot K V κ s ≠ 0)]; ring
    have h1 : 0 < 1 / (1 + qssaRoot K V κ s) ∧ 1 / (1 + qssaRoot K V κ s) ≤ 1 :=
      ⟨div_pos zero_lt_one (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
    refine ⟨hV_pos, hq_le, ?_⟩
    rw [hdiff, abs_mul, abs_mul, abs_of_pos hV_pos, abs_of_nonneg (sq_nonneg _)]
    calc V * (qssaRoot K V κ s) ^ 2 * |1 / (1 + qssaRoot K V κ s) - 2 * κ|
      _ ≤ V * (3 / (2 * V)) ^ 2 * (2 * κ + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) hV_pos.le)
            (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
      _ = ((9 / 4) * (2 * κ + 1)) / V := by field_simp [hV_pos.ne']; ring
  have hub : Tendsto (fun V : ℝ ↦ 3 / (2 * V)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop (3 / 2)).congr fun V ↦ by ring
  exact ⟨tendsto_of_abs_sub_le hub
      (hbd.mono fun V h ↦ by rw [sub_zero, abs_of_nonneg (qssaRoot_nonneg K V κ s)]; exact h.2.1),
    tendsto_of_abs_sub_le (tendsto_const_div_atTop _) (hbd.mono fun _ h ↦ h.2.2)⟩

/-- Trajectory-level `O(1 / V)` upper bound on `q(t)` along pure-TG solutions: for `0 < K`,
`0 < L`, `0 < V`, `0 ≤ κ`, and `s 0 = 1, q 0 = 0`, we have `q t ≤ qssaRoot K V κ 1 ≤ 3 / (2 * V)`
whenever `4 / (1 + 2 * κ) ≤ V`, and `q t ≤ qssaRoot K V κ 1 ≤ 1 / V` whenever `1 / 2 ≤ κ`. -/
theorem trajectory_q_largeV_bound {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ)
    (hsq : IsSQSubsystemSolution K L V κ s q) (hs0 : s 0 = 1) (hq0 : q 0 = 0) :
    (4 / (1 + 2 * κ) ≤ V →
      ∀ t ≥ 0, q t ≤ qssaRoot K V κ 1 ∧ qssaRoot K V κ 1 ≤ 3 / (2 * V)) ∧
    (1 / 2 ≤ κ →
      ∀ t ≥ 0, q t ≤ qssaRoot K V κ 1 ∧ qssaRoot K V κ 1 ≤ 1 / V) :=
  ⟨fun hvκ t ht ↦ by
    have hadm := admissible_of_two_thirds hK hV hκ zero_le_one
      (by linarith [(vKappaCond_iff hV hκ).mp hvκ])
    have hb := (qssaRoot_le_m1_div_V hK hV hκ zero_le_one hadm).2.1 hvκ
    exact ⟨q_le_qssaRoot_indep_of_L hK hL hV hκ hadm hsq hs0 hq0.symm.le
      (hq0.symm ▸ qssaRoot_nonneg K V κ 1) t ht, hb.1.trans hb.2⟩,
   fun hκ_half t ht ↦ by
    have hadm : 0 < κ ∨ m1 K 1 < V := Or.inl (by linarith)
    have hb := (qssaRoot_le_m1_div_V hK hV hκ zero_le_one hadm).2.2 hκ_half
    exact ⟨q_le_qssaRoot_indep_of_L hK hL hV hκ hadm hsq hs0 hq0.symm.le
      (hq0.symm ▸ qssaRoot_nonneg K V κ 1) t ht, hb.1.trans hb.2⟩⟩

end Papers.arxiv_2209_06667
end
