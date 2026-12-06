module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kein Yukiyoshi, Naoki Ishikawa, "Quantum
   Search Algorithm for Binary Constant Weight Codes", arXiv:2211.04637 (v1),
   https://arxiv.org/abs/2211.04637. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2211_04637.ConstantWeightCodes

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grover Search Success Probability and Rotation-Bound Upper Limits

Formalization of Sections II-A, II-B, III-C-2 (Theorem 5), and Appendix B of
Kein Yukiyoshi and Naoki Ishikawa, *Quantum Search Algorithm for Binary Constant Weight Codes*
(`arXiv:2211.04637v1`):

1. **Grover search success probability and optimal rotation count (Section II-A)**:
   - `Papers.arxiv_2211_04637.groverAngle`, `Papers.arxiv_2211_04637.groverSuccessProb`,
     and `Papers.arxiv_2211_04637.groverOptSteps`: amplitude-amplification angle
     $\theta = \arcsin\sqrt{t/N}$, $L$-step success probability
     $P_{\mathrm{success}}(L) = \sin^2((2L + 1)\theta)$, bounds $0 \le P_{\mathrm{success}}(L)
     \le 1$, continuous maximizer $x = \pi / (4\theta) - 1/2$, and
     $L_{\mathrm{opt}} = \lfloor \frac{\pi}{4}\sqrt{N/t} \rfloor$.
2. **BBHT expected success probability, cost envelope, and quadratic bound (Section III-C-2 &
   Appendix B)**:
   - `Papers.arxiv_2211_04637.bbhtSuccessProb`: closed-form average success probability
     $P_k(t) = \frac{1}{2} - \frac{\sin(4k\theta)}{4k\sin(2\theta)}$ over $L \in \{0, \dots,
     k - 1\}$ (`avg_groverSuccessProb_eq_bbhtSuccessProb`).
   - `Papers.arxiv_2211_04637.bbhtExpectedCost`: expected rotation-cost ratio
     $h(k) = \frac{4k^2 \sin(2\theta)}{2k\sin(2\theta) - \sin(4k\theta)} = \frac{k}{P_k(t)}$,
     envelope bounds (`bbhtExpectedCost_envelope`), quadratic comparison bound
     `Papers.arxiv_2211_04637.bbhtLowerBoundK2` (`bbhtExpectedCost_le_of_k2_ge`), and
     minimization of $\underline{k}_2$ at $k_1 = 1 / \sin(2\theta)$ (`bbhtLowerBoundK2_min`).
3. **Positivity, continuity, and Theorem 5**:
   - `Papers.arxiv_2211_04637.bbhtExpectedCost_pos_denom` and
     `Papers.arxiv_2211_04637.continuousOn_bbhtExpectedCost`: positivity of the denominator
     and continuity of $h(k)$ on $[1, \infty)$ whenever $0 < \tau$ and $2\tau \le N$ (together
     with `not_exists_isMinOn_bbhtExpectedCost_at_63_64` showing why $2\tau \le N$ is sharp).
   - `Papers.arxiv_2211_04637.bbhtUpperBoundCeil`,
     `Papers.arxiv_2211_04637.exists_isMinOn_bbhtExpectedCost_exact`,
     `Papers.arxiv_2211_04637.isMinOn_bbhtExpectedCost_le_ceil`,
     `Papers.arxiv_2211_04637.exists_isMinOn_bbhtExpectedCost_ceil`, and
     `Papers.arxiv_2211_04637.exists_isMinOn_bbhtExpectedCost_qubo`: existence and universal
     localization of minimizers $k_{\mathrm{opt}}$ and $\overline{k}_{\mathrm{opt}}$ within
     $\left[1, \left\lceil \frac{1 + \sqrt{2}}{2} \sqrt{\frac{2^{q_1}}{\underline{t}}}
     \right\rceil\right]$.
4. **BBHT and Proposed GAS rotation-bound sequences (Algorithms 1–3)**:
   - `Papers.arxiv_2211_04637.bbhtStepBound` and
     `Papers.arxiv_2211_04637.proposedGasStepBound`: monotonicity, upper bounds $\le \sqrt{N}$
     and $\le \overline{k}_{\mathrm{opt}}$, and domination under $\underline{t} \ge 2$.

## Source correspondence

- `main.tex` (`arXiv:2211.04637v1`):
  - Section II-A (eqs. `(1)`–`(2)`, Algorithm 1): `groverAngle`,
    `groverSuccessProb`, `groverOptSteps`, `groverSuccessProb_nonneg`, `groverSuccessProb_le_one`,
    `groverSuccessProb_opt_real`, `bbhtStepBound`.
  - Section III-C-2 (eqs. `(51)`–`(55)`, Theorem 5, Algorithm 3): `bbhtSuccessProb`,
    `bbhtExpectedCost`, `bbhtUpperBoundCeil`, `avg_groverSuccessProb_eq_bbhtSuccessProb`,
    `bbhtExpectedCost_eq_div`, `exists_isMinOn_bbhtExpectedCost_ceil`,
    `isMinOn_bbhtExpectedCost_le_ceil`, `exists_isMinOn_bbhtExpectedCost_qubo`,
    `proposedGasStepBound`.
  - Appendix B (eqs. `(65)`–`(70)`): `sin_two_mul_groverAngle_eq`,
    `bbhtExpectedCost_envelope`, `bbhtLowerBoundK2`, `bbhtExpectedCost_le_of_k2_ge`,
    `bbhtLowerBoundK2_min`, `exists_isMinOn_bbhtExpectedCost_exact`.

## Formalization notes

- `not_exists_isMinOn_bbhtExpectedCost_at_63_64` formalizes the sharpness of $2t \le 2^{q_1}$
  for the qualitative "sufficiently small ratio $t / 2^{q_1}$" hypothesis in Theorem 5.)
-/

public section

namespace Papers.arxiv_2211_04637

/-! ### Grover Search Angle, Success Probability, and Optimal Rotation Count -/

section GroverSearch

/-- Amplitude-amplification angle $\theta = \arcsin(\sqrt{t / N})$ for $t$ target solutions in a
search space of size $N$. -/
noncomputable def groverAngle (t N : ℝ) : ℝ :=
  Real.arcsin (Real.sqrt (t / N))

lemma groverAngle_def (t N : ℝ) :
    groverAngle t N = Real.arcsin (Real.sqrt (t / N)) := by rfl

@[simp, grind =]
lemma groverAngle_apply (t N : ℝ) :
    groverAngle t N = Real.arcsin (Real.sqrt (t / N)) := by rfl

/-- Grover success probability after $L$ Grover iterations:
$P_{\mathrm{success}}(L) = \sin^2((2L + 1)\theta)$. -/
noncomputable def groverSuccessProb (L : ℕ) (t N : ℝ) : ℝ :=
  Real.sin ((2 * (L : ℝ) + 1) * groverAngle t N) ^ 2

lemma groverSuccessProb_def (L : ℕ) (t N : ℝ) :
    groverSuccessProb L t N = Real.sin ((2 * (L : ℝ) + 1) * groverAngle t N) ^ 2 := by rfl

@[simp, grind =]
lemma groverSuccessProb_apply (L : ℕ) (t N : ℝ) :
    groverSuccessProb L t N = Real.sin ((2 * (L : ℝ) + 1) * groverAngle t N) ^ 2 := by rfl

/-- Optimal integer number of Grover operators
$L_{\mathrm{opt}} = \lfloor \frac{\pi}{4}\sqrt{N / t} \rfloor$. -/
noncomputable def groverOptSteps (t N : ℝ) : ℕ :=
  Nat.floor ((Real.pi / 4) * Real.sqrt (N / t))

lemma groverOptSteps_def (t N : ℝ) :
    groverOptSteps t N = Nat.floor ((Real.pi / 4) * Real.sqrt (N / t)) := by rfl

@[simp, grind =]
lemma groverOptSteps_apply (t N : ℝ) :
    groverOptSteps t N = Nat.floor ((Real.pi / 4) * Real.sqrt (N / t)) := by rfl

/-- Nonnegativity of `groverAngle`. -/
lemma groverAngle_nonneg (t N : ℝ) : 0 ≤ groverAngle t N :=
  Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)

/-- Positivity of `groverAngle t N` when `0 < t` and `0 < N`. -/
lemma groverAngle_pos {t N : ℝ} (ht : 0 < t) (hN : 0 < N) : 0 < groverAngle t N :=
  Real.arcsin_pos.mpr (Real.sqrt_pos.mpr (div_pos ht hN))

/-- Strict upper bound `groverAngle t N < π / 2` when `0 < N` and `t < N`. -/
lemma groverAngle_lt_pi_div_two {t N : ℝ} (hN : 0 < N) (htN : t < N) :
    groverAngle t N < Real.pi / 2 := by
  rw [groverAngle_apply, Real.arcsin_lt_pi_div_two, Real.sqrt_lt' (by norm_num)]
  simpa using (div_lt_one hN).mpr htN

/-- Upper bound `groverAngle t N ≤ π / 4` when `0 < N` and `2 * t ≤ N`. -/
lemma groverAngle_le_pi_div_four {t N : ℝ} (hN : 0 < N) (h2tN : 2 * t ≤ N) :
    groverAngle t N ≤ Real.pi / 4 := by
  rw [groverAngle_apply]
  have hy : Real.pi / 4 ∈ Set.Ico (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Real.arcsin_le_iff_le_sin' hy, Real.sin_pi_div_four]
  have hdiv : t / N ≤ (Real.sqrt 2 / 2) ^ 2 := by
    have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsq]
    exact (div_le_div_iff₀ hN zero_lt_two).mpr (by linarith)
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by positivity))

/-- Sine of `groverAngle t N` when `0 ≤ t ≤ N`. -/
lemma sin_groverAngle_eq {t N : ℝ} (ht : 0 ≤ t) (htN : t ≤ N) :
    Real.sin (groverAngle t N) = Real.sqrt (t / N) := by
  rw [groverAngle_apply]
  refine Real.sin_arcsin (by linarith [Real.sqrt_nonneg (t / N)]) ?_
  rw [Real.sqrt_le_one]
  rcases le_or_gt N 0 with hN | hN
  · have ht0 : t = 0 := le_antisymm (htN.trans hN) ht
    simp [ht0]
  · exact (div_le_one hN).mpr htN

/-- Cosine of `groverAngle t N` when `0 ≤ t ≤ N`. -/
lemma cos_groverAngle_eq {t N : ℝ} (ht : 0 ≤ t) (htN : t ≤ N) :
    Real.cos (groverAngle t N) = Real.sqrt (1 - t / N) := by
  rw [groverAngle_apply, Real.cos_arcsin, Real.sq_sqrt (div_nonneg ht (ht.trans htN))]

/-- Double-angle sine identity: $\sin(2\theta) = 2\sqrt{\tau / N - (\tau / N)^2}$ for
$0 \le \tau \le N$. -/
theorem sin_two_mul_groverAngle_eq {τ N : ℝ} (hτ : 0 ≤ τ) (hτN : τ ≤ N) :
    Real.sin (2 * groverAngle τ N) = 2 * Real.sqrt (τ / N - (τ / N) ^ 2) := by
  rw [Real.sin_two_mul, sin_groverAngle_eq hτ hτN, cos_groverAngle_eq hτ hτN, mul_assoc,
    ← Real.sqrt_mul (div_nonneg hτ (hτ.trans hτN))]
  congr 2
  ring

/-- Positivity of $\sin(2\theta)$ when $0 < \tau < N$. -/
lemma sin_two_mul_groverAngle_pos {τ N : ℝ} (hτ : 0 < τ) (hτN : τ < N) :
    0 < Real.sin (2 * groverAngle τ N) := by
  rw [sin_two_mul_groverAngle_eq hτ.le hτN.le]
  have hN : 0 < N := hτ.trans hτN
  have hdiv_pos : 0 < τ / N := div_pos hτ hN
  have hdiv_lt : τ / N < 1 := (div_lt_one hN).mpr hτN
  have hsub : 0 < τ / N - (τ / N) ^ 2 := by
    have heq : τ / N - (τ / N) ^ 2 = (τ / N) * (1 - τ / N) := by ring
    rw [heq]
    exact mul_pos hdiv_pos (sub_pos.mpr hdiv_lt)
  exact mul_pos zero_lt_two (Real.sqrt_pos.mpr hsub)

/-- Nonnegativity of `groverSuccessProb`. -/
theorem groverSuccessProb_nonneg (L : ℕ) (t N : ℝ) : 0 ≤ groverSuccessProb L t N := by
  rw [groverSuccessProb_apply]
  exact sq_nonneg _

/-- Upper bound `groverSuccessProb L t N ≤ 1`. -/
theorem groverSuccessProb_le_one (L : ℕ) (t N : ℝ) : groverSuccessProb L t N ≤ 1 := by
  rw [groverSuccessProb_apply]
  exact Real.sin_sq_le_one _

/-- Continuous maximizer of the Grover success probability: at
$x = \frac{\pi}{4\theta} - \frac{1}{2}$, $\sin^2((2x + 1)\theta) = 1$. -/
theorem groverSuccessProb_opt_real {t N : ℝ} (ht : 0 < t) (htN : t < N) :
    Real.sin ((2 * (Real.pi / (4 * groverAngle t N) - 1 / 2) + 1) * groverAngle t N) ^ 2 = 1 := by
  have hθ : 0 < groverAngle t N := groverAngle_pos ht (ht.trans htN)
  have harg : (2 * (Real.pi / (4 * groverAngle t N) - 1 / 2) + 1) * groverAngle t N =
      Real.pi / 2 := by
    field_simp [hθ.ne']
    ring
  rw [harg, Real.sin_pi_div_two, one_pow]

private lemma sqrt_two_bounds : (1.4 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.5 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
   by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- At least one optimal Grover step is needed when `0 < t` and `2 * t ≤ N`. -/
theorem one_le_groverOptSteps {t N : ℝ} (ht : 0 < t) (h2tN : 2 * t ≤ N) :
    1 ≤ groverOptSteps t N := by
  rw [groverOptSteps_apply]
  refine Nat.le_floor ?_
  have h2_le : (2 : ℝ) ≤ N / t := (le_div_iff₀ ht).mpr (by linarith)
  have hsqrt_ge : (1.4 : ℝ) ≤ Real.sqrt (N / t) :=
    sqrt_two_bounds.1.le.trans (Real.sqrt_le_sqrt h2_le)
  have hpi_gt : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  nlinarith

end GroverSearch

/-! ### BBHT Average Success Probability, Expected Cost, and Envelope Bounds -/

section BbhtCostAndEnvelope

/-- BBHT average success probability over rotation counts $L \in \{0, \dots, k - 1\}$:
$P_k(t) = \frac{1}{2} - \frac{\sin(4k\theta)}{4k\sin(2\theta)}$. -/
noncomputable def bbhtSuccessProb (k t N : ℝ) : ℝ :=
  1 / 2 - Real.sin (4 * k * groverAngle t N) / (4 * k * Real.sin (2 * groverAngle t N))

lemma bbhtSuccessProb_def (k t N : ℝ) :
    bbhtSuccessProb k t N =
      1 / 2 - Real.sin (4 * k * groverAngle t N) / (4 * k * Real.sin (2 * groverAngle t N)) :=
  by rfl

@[simp, grind =]
lemma bbhtSuccessProb_apply (k t N : ℝ) :
    bbhtSuccessProb k t N =
      1 / 2 - Real.sin (4 * k * groverAngle t N) / (4 * k * Real.sin (2 * groverAngle t N)) :=
  by rfl

/-- BBHT expected rotation cost ratio
$h(k) = \frac{k}{P_k(t)} = \frac{4k^2\sin(2\theta)}{2k\sin(2\theta) - \sin(4k\theta)}$. -/
noncomputable def bbhtExpectedCost (t N k : ℝ) : ℝ :=
  (4 * k ^ 2 * Real.sin (2 * groverAngle t N)) /
    (2 * k * Real.sin (2 * groverAngle t N) - Real.sin (4 * k * groverAngle t N))

lemma bbhtExpectedCost_def (t N k : ℝ) :
    bbhtExpectedCost t N k =
      (4 * k ^ 2 * Real.sin (2 * groverAngle t N)) /
        (2 * k * Real.sin (2 * groverAngle t N) - Real.sin (4 * k * groverAngle t N)) := by rfl

@[simp, grind =]
lemma bbhtExpectedCost_apply (t N k : ℝ) :
    bbhtExpectedCost t N k =
      (4 * k ^ 2 * Real.sin (2 * groverAngle t N)) /
        (2 * k * Real.sin (2 * groverAngle t N) - Real.sin (4 * k * groverAngle t N)) := by rfl

private lemma sum_groverSuccessProb_mul (k : ℕ) (θ : ℝ) :
    4 * Real.sin (2 * θ) * ∑ L ∈ Finset.range k, Real.sin ((2 * (L : ℝ) + 1) * θ) ^ 2 =
      2 * (k : ℝ) * Real.sin (2 * θ) - Real.sin (4 * (k : ℝ) * θ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    have hsq : 2 * Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2 =
        1 - Real.cos ((4 * (m : ℝ) + 2) * θ) := by
      rw [Real.sin_sq_eq_half_sub]
      have heq : 2 * ((2 * (m : ℝ) + 1) * θ) = (4 * (m : ℝ) + 2) * θ := by ring
      rw [heq]
      ring
    have hdiff : Real.sin (4 * ((m : ℝ) + 1) * θ) - Real.sin (4 * (m : ℝ) * θ) =
        2 * Real.cos ((4 * (m : ℝ) + 2) * θ) * Real.sin (2 * θ) := by
      have h1 : 4 * ((m : ℝ) + 1) * θ = (4 * (m : ℝ) + 2) * θ + 2 * θ := by ring
      have h2 : 4 * (m : ℝ) * θ = (4 * (m : ℝ) + 2) * θ - 2 * θ := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    calc 2 * (m : ℝ) * Real.sin (2 * θ) - Real.sin (4 * (m : ℝ) * θ) +
          4 * Real.sin (2 * θ) * Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2
        = 2 * (m : ℝ) * Real.sin (2 * θ) - Real.sin (4 * (m : ℝ) * θ) +
            2 * Real.sin (2 * θ) * (2 * Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2) := by ring
      _ = 2 * (m : ℝ) * Real.sin (2 * θ) - Real.sin (4 * (m : ℝ) * θ) +
            2 * Real.sin (2 * θ) * (1 - Real.cos ((4 * (m : ℝ) + 2) * θ)) := by rw [hsq]
      _ = 2 * ((m : ℝ) + 1) * Real.sin (2 * θ) -
            (Real.sin (4 * (m : ℝ) * θ) +
              2 * Real.cos ((4 * (m : ℝ) + 2) * θ) * Real.sin (2 * θ)) := by ring
      _ = 2 * ((m : ℝ) + 1) * Real.sin (2 * θ) - Real.sin (4 * ((m : ℝ) + 1) * θ) := by
          linarith [hdiff]

/-- Closed-form average of Grover success probabilities:
$\frac{1}{k} \sum_{L=0}^{k-1} P_{\mathrm{success}}(L) = P_k(t)$ for $k \ge 1$ and $0 < t < N$. -/
theorem avg_groverSuccessProb_eq_bbhtSuccessProb {k : ℕ} (hk : 1 ≤ k) {t N : ℝ}
    (ht : 0 < t) (htN : t < N) :
    (∑ L ∈ Finset.range k, groverSuccessProb L t N) / (k : ℝ) = bbhtSuccessProb k t N := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin_ne : Real.sin (2 * groverAngle t N) ≠ 0 :=
    (sin_two_mul_groverAngle_pos ht htN).ne'
  rw [bbhtSuccessProb_apply]
  simp only [groverSuccessProb_apply]
  have hsum := sum_groverSuccessProb_mul k (groverAngle t N)
  have hmul : groverAngle t N * (k : ℝ) * 4 = 4 * (k : ℝ) * groverAngle t N := by ring
  field_simp [hk_ne, hsin_ne]
  rw [hmul]
  linarith [hsum]

/-- Equivalence between `bbhtExpectedCost t N k` and `k / bbhtSuccessProb k t N` for nonzero
`k`, $\sin(2\theta)$, and `bbhtSuccessProb k t N`. -/
theorem bbhtExpectedCost_eq_div {t N k : ℝ} (hk : k ≠ 0)
    (hsin : Real.sin (2 * groverAngle t N) ≠ 0) (hprob : bbhtSuccessProb k t N ≠ 0) :
    bbhtExpectedCost t N k = k / bbhtSuccessProb k t N := by
  have hprob_eq : bbhtSuccessProb k t N =
      (2 * k * Real.sin (2 * groverAngle t N) - Real.sin (4 * k * groverAngle t N)) /
        (4 * k * Real.sin (2 * groverAngle t N)) := by
    rw [bbhtSuccessProb_apply]
    field_simp [hk, hsin]
    ring
  have hden : 2 * k * Real.sin (2 * groverAngle t N) - Real.sin (4 * k * groverAngle t N) ≠ 0 :=
    fun hz ↦ hprob (by rw [hprob_eq, hz, zero_div])
  rw [bbhtExpectedCost_apply, hprob_eq, div_div_eq_mul_div]
  exact (div_eq_div_iff hden hden).mpr (by ring)

/-- Envelope bounds on `bbhtExpectedCost`: for $0 < \tau < N$, $\alpha = \sin(2\theta)$, and
$k > 1 / (2\alpha)$,
$\frac{4k^2\alpha}{2k\alpha + 1} \le h(k) \le \frac{4k^2\alpha}{2k\alpha - 1}$. -/
theorem bbhtExpectedCost_envelope {τ N k : ℝ} (hτ : 0 < τ) (hτN : τ < N)
    (hk : 1 / (2 * Real.sin (2 * groverAngle τ N)) < k) :
    4 * k ^ 2 * Real.sin (2 * groverAngle τ N) /
        (2 * k * Real.sin (2 * groverAngle τ N) + 1) ≤
      bbhtExpectedCost τ N k ∧
    bbhtExpectedCost τ N k ≤
      4 * k ^ 2 * Real.sin (2 * groverAngle τ N) /
        (2 * k * Real.sin (2 * groverAngle τ N) - 1) := by
  set α : ℝ := Real.sin (2 * groverAngle τ N)
  have hα : 0 < α := sin_two_mul_groverAngle_pos hτ hτN
  have hk_mul : 1 < 2 * k * α := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * α)).mp hk
    linarith
  have hnum : 0 ≤ 4 * k ^ 2 * α := by positivity
  have hden_sub : 0 < 2 * k * α - 1 := by linarith
  have hsin_le : Real.sin (4 * k * groverAngle τ N) ≤ 1 := Real.sin_le_one _
  have hsin_ge : -1 ≤ Real.sin (4 * k * groverAngle τ N) := Real.neg_one_le_sin _
  have hden_mid : 0 < 2 * k * α - Real.sin (4 * k * groverAngle τ N) := by linarith
  rw [bbhtExpectedCost_apply]
  refine ⟨div_le_div_of_nonneg_left hnum hden_mid (by linarith),
    div_le_div_of_nonneg_left hnum hden_sub (by linarith)⟩

end BbhtCostAndEnvelope

/-! ### Quadratic Comparison Bound $\underline{k}_2$ and Its Minimum (Appendix B) -/

section LowerBoundK2

/-- Quadratic comparison threshold $\underline{k}_2(\alpha, k_1) =
\frac{k_1^2 \alpha + k_1 \sqrt{k_1^2 \alpha^2 + 2 k_1 \alpha - 1}}{2 k_1 \alpha - 1}$. -/
noncomputable def bbhtLowerBoundK2 (α k₁ : ℝ) : ℝ :=
  (k₁ ^ 2 * α + k₁ * Real.sqrt (k₁ ^ 2 * α ^ 2 + 2 * k₁ * α - 1)) / (2 * k₁ * α - 1)

lemma bbhtLowerBoundK2_def (α k₁ : ℝ) :
    bbhtLowerBoundK2 α k₁ =
      (k₁ ^ 2 * α + k₁ * Real.sqrt (k₁ ^ 2 * α ^ 2 + 2 * k₁ * α - 1)) / (2 * k₁ * α - 1) := by rfl

@[simp, grind =]
lemma bbhtLowerBoundK2_apply (α k₁ : ℝ) :
    bbhtLowerBoundK2 α k₁ =
      (k₁ ^ 2 * α + k₁ * Real.sqrt (k₁ ^ 2 * α ^ 2 + 2 * k₁ * α - 1)) / (2 * k₁ * α - 1) := by rfl

private lemma lt_bbhtLowerBoundK2 {α k₁ : ℝ} (hα : 0 < α) (hk₁ : 1 / (2 * α) < k₁) :
    k₁ < bbhtLowerBoundK2 α k₁ := by
  have hk₁_pos : 0 < k₁ := lt_trans (by positivity) hk₁
  have hk₁_mul : 1 < 2 * k₁ * α := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * α)).mp hk₁
    linarith
  have hden : 0 < 2 * k₁ * α - 1 := by linarith
  have hsqrt : k₁ * α < Real.sqrt (k₁ ^ 2 * α ^ 2 + 2 * k₁ * α - 1) := by
    have h1 : Real.sqrt (k₁ ^ 2 * α ^ 2) < Real.sqrt (k₁ ^ 2 * α ^ 2 + 2 * k₁ * α - 1) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have h2 : Real.sqrt (k₁ ^ 2 * α ^ 2) = k₁ * α := by
      rw [show k₁ ^ 2 * α ^ 2 = (k₁ * α) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    linarith
  rw [bbhtLowerBoundK2_apply, lt_div_iff₀ hden]
  nlinarith

/-- Envelope comparison above $\underline{k}_2$: for $0 < \tau < N$, $1 / (2\alpha) < k_1$, and
$\underline{k}_2(\alpha, k_1) \le k_2$, we have $h(k_1) \le h(k_2)$. -/
theorem bbhtExpectedCost_le_of_k2_ge {τ N k₁ k₂ : ℝ} (hτ : 0 < τ) (hτN : τ < N)
    (hk₁ : 1 / (2 * Real.sin (2 * groverAngle τ N)) < k₁)
    (hk₂ : bbhtLowerBoundK2 (Real.sin (2 * groverAngle τ N)) k₁ ≤ k₂) :
    bbhtExpectedCost τ N k₁ ≤ bbhtExpectedCost τ N k₂ := by
  set α : ℝ := Real.sin (2 * groverAngle τ N)
  have hα : 0 < α := sin_two_mul_groverAngle_pos hτ hτN
  have hk₁_pos : 0 < k₁ := lt_trans (by positivity) hk₁
  have hk₂_env : 1 / (2 * α) < k₂ := lt_trans hk₁ (lt_of_lt_of_le (lt_bbhtLowerBoundK2 hα hk₁) hk₂)
  have henv₁ := (bbhtExpectedCost_envelope hτ hτN hk₁).2
  have henv₂ := (bbhtExpectedCost_envelope hτ hτN hk₂_env).1
  have hk₁_mul : 1 < 2 * k₁ * α := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * α)).mp hk₁
    linarith
  have hk₂_mul : 1 < 2 * k₂ * α := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * α)).mp hk₂_env
    linarith
  have hden₁ : 0 < 2 * k₁ * α - 1 := by linarith
  have hden₂ : 0 < 2 * k₂ * α + 1 := by linarith
  set D : ℝ := k₁ ^ 2 * α ^ 2 + 2 * k₁ * α - 1
  have hD_nonneg : 0 ≤ D := by
    have hsq : (0 : ℝ) ≤ k₁ ^ 2 * α ^ 2 := by positivity
    linarith
  have hlin : k₁ * Real.sqrt D ≤ (2 * k₁ * α - 1) * k₂ - k₁ ^ 2 * α := by
    rw [bbhtLowerBoundK2_apply] at hk₂
    linarith [(div_le_iff₀ hden₁).mp hk₂]
  have hsq_ineq : k₁ ^ 2 * D ≤ ((2 * k₁ * α - 1) * k₂ - k₁ ^ 2 * α) ^ 2 := by
    have h1 : (k₁ * Real.sqrt D) ^ 2 ≤ ((2 * k₁ * α - 1) * k₂ - k₁ ^ 2 * α) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlin 2
    rw [mul_pow, Real.sq_sqrt hD_nonneg] at h1
    exact h1
  have hquad_mul : 0 ≤ (2 * k₁ * α - 1) *
      ((2 * k₁ * α - 1) * k₂ ^ 2 - 2 * k₁ ^ 2 * α * k₂ - k₁ ^ 2) := by
    have hid : (2 * k₁ * α - 1) * ((2 * k₁ * α - 1) * k₂ ^ 2 - 2 * k₁ ^ 2 * α * k₂ - k₁ ^ 2) =
        ((2 * k₁ * α - 1) * k₂ - k₁ ^ 2 * α) ^ 2 - k₁ ^ 2 * D := by dsimp only [D]; ring
    linarith
  have hquad : 0 ≤ (2 * k₁ * α - 1) * k₂ ^ 2 - 2 * k₁ ^ 2 * α * k₂ - k₁ ^ 2 := by
    by_contra hneg
    push Not at hneg
    linarith [mul_neg_of_pos_of_neg hden₁ hneg]
  have hcross : 4 * k₁ ^ 2 * α * (2 * k₂ * α + 1) ≤ 4 * k₂ ^ 2 * α * (2 * k₁ * α - 1) := by
    have hdiff : 4 * k₂ ^ 2 * α * (2 * k₁ * α - 1) - 4 * k₁ ^ 2 * α * (2 * k₂ * α + 1) =
        4 * α * ((2 * k₁ * α - 1) * k₂ ^ 2 - 2 * k₁ ^ 2 * α * k₂ - k₁ ^ 2) := by ring
    linarith [mul_nonneg (by positivity : 0 ≤ 4 * α) hquad]
  exact henv₁.trans (((div_le_div_iff₀ hden₁ hden₂).mpr hcross).trans henv₂)

/-- Evaluation of $\underline{k}_2(\alpha, k_1)$ at $k_1 = 1 / \alpha$ for $\alpha > 0$. -/
theorem bbhtLowerBoundK2_inv {α : ℝ} (hα : 0 < α) :
    bbhtLowerBoundK2 α (1 / α) = (1 + Real.sqrt 2) / α := by
  rw [bbhtLowerBoundK2_apply,
    show (1 / α) ^ 2 * α ^ 2 + 2 * (1 / α) * α - 1 = 2 by field_simp [hα.ne']; ring]
  field_simp [hα.ne']
  ring

/-- Global lower bound on $\underline{k}_2(\alpha, k_1)$ for $\alpha > 0$ and
$k_1 > 1 / (2\alpha)$: $(1 + \sqrt{2}) / \alpha \le \underline{k}_2(\alpha, k_1)$. -/
theorem one_add_sqrt_two_div_le_bbhtLowerBoundK2 {α k₁ : ℝ} (hα : 0 < α)
    (hk₁ : 1 / (2 * α) < k₁) :
    (1 + Real.sqrt 2) / α ≤ bbhtLowerBoundK2 α k₁ := by
  set x : ℝ := k₁ * α
  have hx_gt : 1 / 2 < x := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * α)).mp hk₁
    linarith
  have hx_pos : 0 < x := by linarith
  have hden : 0 < 2 * x - 1 := by linarith
  have hdisc : 0 ≤ x ^ 2 + 2 * x - 1 := by nlinarith
  set R : ℝ := Real.sqrt (x ^ 2 + 2 * x - 1)
  have hdiff_sq : (x * R) ^ 2 - ((2 * x - 1) * Real.sqrt 2 - (x - 1) ^ 2) ^ 2 =
      (3 + 2 * Real.sqrt 2) * (2 * x - 1) * (x - 1) ^ 2 := by
    calc (x * R) ^ 2 - ((2 * x - 1) * Real.sqrt 2 - (x - 1) ^ 2) ^ 2
        = x ^ 2 * R ^ 2 - ((2 * x - 1) ^ 2 * Real.sqrt 2 ^ 2 -
            2 * Real.sqrt 2 * (2 * x - 1) * (x - 1) ^ 2 + (x - 1) ^ 4) := by ring
      _ = x ^ 2 * (x ^ 2 + 2 * x - 1) - ((2 * x - 1) ^ 2 * 2 -
            2 * Real.sqrt 2 * (2 * x - 1) * (x - 1) ^ 2 + (x - 1) ^ 4) := by
          rw [Real.sq_sqrt hdisc, Real.sq_sqrt (by norm_num)]
      _ = (3 + 2 * Real.sqrt 2) * (2 * x - 1) * (x - 1) ^ 2 := by ring
  have hsq_le : ((2 * x - 1) * Real.sqrt 2 - (x - 1) ^ 2) ^ 2 ≤ (x * R) ^ 2 := by
    have hnonneg : 0 ≤ (3 + 2 * Real.sqrt 2) * (2 * x - 1) * (x - 1) ^ 2 := by positivity
    linarith
  have hmain : (2 * x - 1) * (1 + Real.sqrt 2) ≤ x ^ 2 + x * R := by
    have h1 : (2 * x - 1) * Real.sqrt 2 - (x - 1) ^ 2 ≤ x * R := by
      rcases le_or_gt ((2 * x - 1) * Real.sqrt 2 - (x - 1) ^ 2) 0 with hle | hpos
      · exact hle.trans (by positivity)
      · exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
    linarith
  have hden' : 0 < 2 * k₁ * α - 1 := by linarith
  rw [bbhtLowerBoundK2_apply, div_le_div_iff₀ hα hden']
  have hid1 : (1 + Real.sqrt 2) * (2 * k₁ * α - 1) = (2 * x - 1) * (1 + Real.sqrt 2) := by
    dsimp only [x]; ring
  have hid2 : (k₁ ^ 2 * α + k₁ * Real.sqrt (k₁ ^ 2 * α ^ 2 + 2 * k₁ * α - 1)) * α =
      x ^ 2 + x * R := by
    rw [show k₁ ^ 2 * α ^ 2 + 2 * k₁ * α - 1 = x ^ 2 + 2 * x - 1 by dsimp only [x]; ring]
    change (k₁ ^ 2 * α + k₁ * R) * α = x ^ 2 + x * R
    dsimp only [x]; ring
  linarith

/-- Exact minimization of $\underline{k}_2(\alpha, k_1)$ for $0 < \tau < N$: at
$k_1 = 1 / \alpha$, $\underline{k}_2$ attains its global minimum
$(1 + \sqrt{2}) / \alpha = \frac{1 + \sqrt{2}}{2\sqrt{\tau / N - (\tau / N)^2}}$ over all
$k_1 > 1 / (2\alpha)$. -/
theorem bbhtLowerBoundK2_min {τ N : ℝ} (hτ : 0 < τ) (hτN : τ < N) :
    bbhtLowerBoundK2 (Real.sin (2 * groverAngle τ N))
        (1 / Real.sin (2 * groverAngle τ N)) =
      (1 + Real.sqrt 2) / Real.sin (2 * groverAngle τ N) ∧
    (1 + Real.sqrt 2) / Real.sin (2 * groverAngle τ N) =
      (1 + Real.sqrt 2) / (2 * Real.sqrt (τ / N - (τ / N) ^ 2)) ∧
    ∀ k₁ : ℝ, 1 / (2 * Real.sin (2 * groverAngle τ N)) < k₁ →
      (1 + Real.sqrt 2) / Real.sin (2 * groverAngle τ N) ≤
        bbhtLowerBoundK2 (Real.sin (2 * groverAngle τ N)) k₁ := by
  have hα : 0 < Real.sin (2 * groverAngle τ N) := sin_two_mul_groverAngle_pos hτ hτN
  refine ⟨bbhtLowerBoundK2_inv hα, ?_, fun k₁ hk₁ ↦
    one_add_sqrt_two_div_le_bbhtLowerBoundK2 hα hk₁⟩
  rw [sin_two_mul_groverAngle_eq hτ.le hτN.le]

end LowerBoundK2

/-! ### Positivity, Continuity, and Theorem 5 -/

section Theorem5UpperBound

/-- Upper bound ceiling $\left\lceil \frac{1 + \sqrt{2}}{2} \sqrt{\frac{N}{\underline{t}}}
\right\rceil$ on the optimal rotation parameter $\overline{k}_{\mathrm{opt}}$. -/
noncomputable def bbhtUpperBoundCeil (t_lower N : ℝ) : ℕ :=
  Nat.ceil (((1 + Real.sqrt 2) / 2) * Real.sqrt (N / t_lower))

lemma bbhtUpperBoundCeil_def (t_lower N : ℝ) :
    bbhtUpperBoundCeil t_lower N =
      Nat.ceil (((1 + Real.sqrt 2) / 2) * Real.sqrt (N / t_lower)) := by rfl

@[simp, grind =]
lemma bbhtUpperBoundCeil_apply (t_lower N : ℝ) :
    bbhtUpperBoundCeil t_lower N =
      Nat.ceil (((1 + Real.sqrt 2) / 2) * Real.sqrt (N / t_lower)) := by rfl

/-- When `0 < t_lower ≤ N`, `1 ≤ bbhtUpperBoundCeil t_lower N`. -/
lemma one_le_bbhtUpperBoundCeil {t_lower N : ℝ} (ht : 0 < t_lower) (htN : t_lower ≤ N) :
    1 ≤ bbhtUpperBoundCeil t_lower N := by
  rw [bbhtUpperBoundCeil_apply, Nat.one_le_ceil_iff]
  have h1 : (1 : ℝ) ≤ Real.sqrt (N / t_lower) := Real.one_le_sqrt.mpr ((one_le_div ht).mpr htN)
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : (1 : ℝ) < (1 + Real.sqrt 2) / 2 := by linarith
  nlinarith

/-- Antitonicity of `bbhtUpperBoundCeil` in the solution-count lower bound `t_lower`. -/
theorem bbhtUpperBoundCeil_antitone_left {t₁ t₂ N : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂)
    (hN : 0 ≤ N) :
    bbhtUpperBoundCeil t₂ N ≤ bbhtUpperBoundCeil t₁ N := by
  rw [bbhtUpperBoundCeil_apply, bbhtUpperBoundCeil_apply]
  refine Nat.ceil_mono ?_
  have hdiv : N / t₂ ≤ N / t₁ := div_le_div_of_nonneg_left hN ht₁ hle
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) (by positivity)

/-- Comparison between `groverOptSteps` and `bbhtUpperBoundCeil`:
$\lfloor \frac{\pi}{4}\sqrt{N/t} \rfloor \le \lceil \frac{1 + \sqrt{2}}{2}\sqrt{N/t} \rceil$. -/
theorem groverOptSteps_le_bbhtUpperBoundCeil (t N : ℝ) :
    groverOptSteps t N ≤ bbhtUpperBoundCeil t N := by
  rw [groverOptSteps_apply, bbhtUpperBoundCeil_apply]
  have hpi : Real.pi / 4 ≤ (1 + Real.sqrt 2) / 2 := by
    have h1 : Real.pi < 3.15 := Real.pi_lt_d2
    have h2 : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hreal : (Real.pi / 4) * Real.sqrt (N / t) ≤
      ((1 + Real.sqrt 2) / 2) * Real.sqrt (N / t) :=
    mul_le_mul_of_nonneg_right hpi (Real.sqrt_nonneg _)
  rcases le_total ((Real.pi / 4) * Real.sqrt (N / t)) 0 with hle0 | hge0
  · rw [Nat.floor_of_nonpos hle0]
    exact Nat.zero_le _
  · have hle : (Nat.floor ((Real.pi / 4) * Real.sqrt (N / t)) : ℝ) ≤
        (Nat.ceil (((1 + Real.sqrt 2) / 2) * Real.sqrt (N / t)) : ℝ) :=
      (Nat.floor_le hge0).trans (hreal.trans (Nat.le_ceil _))
    exact_mod_cast hle

private lemma strictAntiOn_sinc_Icc :
    StrictAntiOn Real.sinc (Set.Icc 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2))
    Real.continuous_sinc.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rcases hx with ⟨hx0, hxpi⟩
  have hx_ne : x ≠ 0 := hx0.ne'
  have hd : HasDerivAt (fun y : ℝ ↦ Real.sin y / y)
      ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx_ne
  have heq : (fun y : ℝ ↦ Real.sin y / y) =ᶠ[nhds x] Real.sinc := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hxpi⟩] with y hy
    exact (Real.sinc_of_ne_zero hy.1.ne').symm
  have hd_sinc : HasDerivAt Real.sinc ((Real.cos x * x - Real.sin x) / x ^ 2) x := by
    simpa only [mul_one] using hd.congr_of_eventuallyEq heq.symm
  rw [hd_sinc.deriv]
  have hcos_le : Real.cos x ≤ Real.sin x / x := by
    have h1 := Real.cos_le_sinc (abs_lt.mpr ⟨by linarith, hxpi⟩)
    rwa [Real.sinc_of_ne_zero hx_ne] at h1
  have hmul_le : Real.cos x * x ≤ Real.sin x := (le_div_iff₀ hx0).mp hcos_le
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hxpi⟩
  have hlt_tan : x < Real.tan x := Real.lt_tan hx0 hxpi
  have hne : Real.cos x * x ≠ Real.sin x := by
    intro heq_mul
    rw [Real.tan_eq_sin_div_cos, ← heq_mul, mul_div_cancel_left₀ x hcos_pos.ne'] at hlt_tan
    exact lt_irrefl x hlt_tan
  have hnum_neg : Real.cos x * x - Real.sin x < 0 := sub_lt_zero.mpr (lt_of_le_of_ne hmul_le hne)
  exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_ne_zero hx_ne)

private lemma groverAngle_facts {τ N : ℝ} (hτ : 0 < τ) (h2τN : 2 * τ ≤ N) :
    0 < N ∧ τ < N ∧ 0 < groverAngle τ N ∧ groverAngle τ N ≤ Real.pi / 4 ∧
      0 < Real.sin (2 * groverAngle τ N) := by
  have hN : 0 < N := by linarith
  have hτN : τ < N := by linarith
  exact ⟨hN, hτN, groverAngle_pos hτ hN, groverAngle_le_pi_div_four hN h2τN,
    sin_two_mul_groverAngle_pos hτ hτN⟩

/-- Strict positivity of the denominator of `bbhtExpectedCost τ N k` for all $k \ge 1$ whenever
$0 < \tau$ and $2\tau \le N$. -/
theorem bbhtExpectedCost_pos_denom {τ N k : ℝ} (hτ : 0 < τ) (h2τN : 2 * τ ≤ N) (hk : 1 ≤ k) :
    0 < 2 * k * Real.sin (2 * groverAngle τ N) - Real.sin (4 * k * groverAngle τ N) := by
  set θ : ℝ := groverAngle τ N
  set α : ℝ := Real.sin (2 * θ)
  obtain ⟨hN, hτN, hθ_pos, hθ_le, hα_pos⟩ := groverAngle_facts hτ h2τN
  by_cases hbig : 1 < 2 * k * α
  · linarith [Real.sin_le_one (4 * k * θ)]
  · push Not at hbig
    have hjordan : 2 / Real.pi * (2 * θ) ≤ α :=
      Real.mul_le_sin (by linarith) (by linarith)
    have hk_pos : 0 < k := by linarith
    have h4kθ_le : 4 * k * θ ≤ Real.pi / 2 := by
      have hmul : 2 * k * (2 / Real.pi * (2 * θ)) ≤ 2 * k * α :=
        mul_le_mul_of_nonneg_left hjordan (by positivity)
      have hdiv : (8 * k * θ) / Real.pi ≤ 1 := by
        have heq : 2 * k * (2 / Real.pi * (2 * θ)) = (8 * k * θ) / Real.pi := by ring
        linarith
      have h8 : 8 * k * θ ≤ Real.pi := (div_le_one Real.pi_pos).mp hdiv
      linarith
    have h2θ_mem : 2 * θ ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
    have h4kθ_mem : 4 * k * θ ∈ Set.Icc 0 (Real.pi / 2) := ⟨by positivity, h4kθ_le⟩
    have hlt_arg : 2 * θ < 4 * k * θ := by nlinarith
    have hsinc := strictAntiOn_sinc_Icc h2θ_mem h4kθ_mem hlt_arg
    rw [Real.sinc_of_ne_zero (by positivity), Real.sinc_of_ne_zero (by positivity)] at hsinc
    have hcross : Real.sin (4 * k * θ) * (2 * θ) < α * (4 * k * θ) :=
      (div_lt_div_iff₀ (by positivity) (by positivity)).mp hsinc
    have hrewrite : α * (4 * k * θ) = (2 * k * α) * (2 * θ) := by ring
    rw [hrewrite] at hcross
    have hsin_lt : Real.sin (4 * k * θ) < 2 * k * α :=
      lt_of_mul_lt_mul_right hcross (by positivity)
    linarith

/-- Continuity of `bbhtExpectedCost τ N` on `[1, ∞)` whenever $0 < \tau$ and $2\tau \le N$. -/
theorem continuousOn_bbhtExpectedCost {τ N : ℝ} (hτ : 0 < τ) (h2τN : 2 * τ ≤ N) :
    ContinuousOn (bbhtExpectedCost τ N) (Set.Ici 1) := by
  have hnum : ContinuousOn (fun k : ℝ ↦ 4 * k ^ 2 * Real.sin (2 * groverAngle τ N)) (Set.Ici 1) :=
    Continuous.continuousOn (by fun_prop)
  have hden : ContinuousOn
      (fun k : ℝ ↦ 2 * k * Real.sin (2 * groverAngle τ N) - Real.sin (4 * k * groverAngle τ N))
      (Set.Ici 1) :=
    Continuous.continuousOn (by fun_prop)
  refine ContinuousOn.div hnum hden fun k hk ↦ ?_
  exact (bbhtExpectedCost_pos_denom hτ h2τN hk).ne'

/-- Exact envelope-interval minimizer existence: for $0 < \tau$ and $2\tau \le N$,
`bbhtExpectedCost τ N` attains its minimum on `[1, ∞)` at some
$k_{\mathrm{opt}} \in \left[1, \frac{1 + \sqrt{2}}{2\sqrt{\tau / N -
(\tau / N)^2}}\right]$. -/
theorem exists_isMinOn_bbhtExpectedCost_exact {τ N : ℝ} (hτ : 0 < τ) (h2τN : 2 * τ ≤ N) :
    ∃ k_opt ∈ Set.Icc (1 : ℝ) ((1 + Real.sqrt 2) / (2 * Real.sqrt (τ / N - (τ / N) ^ 2))),
      IsMinOn (bbhtExpectedCost τ N) (Set.Ici 1) k_opt := by
  have hτN : τ < N := by linarith
  set α : ℝ := Real.sin (2 * groverAngle τ N)
  have hα_pos : 0 < α := sin_two_mul_groverAngle_pos hτ hτN
  have hα_le : α ≤ 1 := Real.sin_le_one _
  set U : ℝ := (1 + Real.sqrt 2) / α
  have hU_eq : U = (1 + Real.sqrt 2) / (2 * Real.sqrt (τ / N - (τ / N) ^ 2)) := by
    dsimp only [U, α]
    rw [sin_two_mul_groverAngle_eq hτ.le hτN.le]
  have h1_le_inv : 1 ≤ 1 / α := (one_le_div hα_pos).mpr hα_le
  have hinv_le_U : 1 / α ≤ U :=
    div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg 2]) hα_pos.le
  have h1_le_U : 1 ≤ U := h1_le_inv.trans hinv_le_U
  have hcont : ContinuousOn (bbhtExpectedCost τ N) (Set.Icc 1 U) :=
    (continuousOn_bbhtExpectedCost hτ h2τN).mono Set.Icc_subset_Ici_self
  obtain ⟨k_opt, hk_mem, hk_min_Icc⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, Set.left_mem_Icc.mpr h1_le_U⟩ hcont
  refine ⟨k_opt, hU_eq ▸ hk_mem, fun k hk ↦ ?_⟩
  rcases le_or_gt k U with hk_le | hk_gt
  · exact hk_min_Icc ⟨hk, hk_le⟩
  · have hinv_mem : 1 / α ∈ Set.Icc 1 U := ⟨h1_le_inv, hinv_le_U⟩
    have h1 : bbhtExpectedCost τ N k_opt ≤ bbhtExpectedCost τ N (1 / α) := hk_min_Icc hinv_mem
    have hk₁ : 1 / (2 * α) < 1 / α := by
      rw [div_lt_div_iff₀ (by positivity) hα_pos]
      linarith
    have hk₂ : bbhtLowerBoundK2 α (1 / α) ≤ k := by
      rw [bbhtLowerBoundK2_inv hα_pos]
      exact hk_gt.le
    exact h1.trans (bbhtExpectedCost_le_of_k2_ge hτ hτN hk₁ hk₂)

/-- Sharp real upper bound for every minimizer of `bbhtExpectedCost τ N` on `[1, ∞)` when
$0 < \tau$ and $2\tau \le N$. -/
theorem isMinOn_bbhtExpectedCost_le_real {τ N k_opt : ℝ} (hτ : 0 < τ) (h2τN : 2 * τ ≤ N)
    (hk₁ : 1 ≤ k_opt) (hk_min : IsMinOn (bbhtExpectedCost τ N) (Set.Ici 1) k_opt) :
    1 ≤ k_opt ∧ k_opt ≤ ((1 + Real.sqrt 2) / 2) * Real.sqrt (N / τ) := by
  refine ⟨hk₁, ?_⟩
  by_contra hnot
  push Not at hnot
  set θ : ℝ := groverAngle τ N
  set α : ℝ := Real.sin (2 * θ)
  have hN : 0 < N := by linarith
  have hτN : τ < N := by linarith
  have hθ_pos : 0 < θ := groverAngle_pos hτ hN
  have hθ_le : θ ≤ Real.pi / 4 := groverAngle_le_pi_div_four hN h2τN
  have hα_pos : 0 < α := sin_two_mul_groverAngle_pos hτ hτN
  set k₁ : ℝ := Real.pi / (4 * θ)
  have hk₁_ge : 1 ≤ k₁ := (one_le_div (by positivity)).mpr (by linarith)
  have hk₁_pos : 0 < k₁ := by linarith
  have hcost₁ : bbhtExpectedCost τ N k₁ = 2 * k₁ := by
    rw [bbhtExpectedCost_apply]
    have h4kθ : 4 * k₁ * θ = Real.pi := by dsimp only [k₁]; field_simp [hθ_pos.ne']
    change (4 * k₁ ^ 2 * α) / (2 * k₁ * α - Real.sin (4 * k₁ * θ)) = 2 * k₁
    rw [h4kθ, Real.sin_pi, sub_zero]
    field_simp [hk₁_pos.ne', hα_pos.ne']
    ring
  have hsin_eq : Real.sin θ = Real.sqrt (τ / N) := sin_groverAngle_eq hτ.le hτN.le
  have hsin_pos : 0 < Real.sin θ := hsin_eq ▸ Real.sqrt_pos.mpr (div_pos hτ hN)
  have hsqrt_inv : Real.sqrt (N / τ) = 1 / Real.sin θ := by
    rw [hsin_eq, one_div, ← Real.sqrt_inv, inv_div]
  have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos θ := by
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi hθ_pos.le
      (by linarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi) hθ_le
    rwa [Real.cos_pi_div_four] at hle
  have hcos_pos : 0 < Real.cos θ := lt_of_lt_of_le (by positivity) hcos_ge
  have h2k_sin : 1 + Real.sqrt 2 < 2 * k_opt * Real.sin θ := by
    rw [hsqrt_inv] at hnot
    have h1 : (1 + Real.sqrt 2) / (2 * Real.sin θ) < k_opt := by
      have heq : (1 + Real.sqrt 2) / (2 * Real.sin θ) =
          ((1 + Real.sqrt 2) / 2) * (1 / Real.sin θ) := by ring
      linarith
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.sin θ)).mp h1]
  have h2kα_gt : 2 * (1 + Real.sqrt 2) * Real.cos θ < 2 * k_opt * α := by
    have h1 := mul_lt_mul_of_pos_right h2k_sin (by positivity : 0 < 2 * Real.cos θ)
    rw [show α = 2 * Real.sin θ * Real.cos θ from Real.sin_two_mul θ]
    linarith
  have h2kα_gt_one : 1 < 2 * k_opt * α := by
    have hmul := mul_le_mul_of_nonneg_left hcos_ge (by positivity : 0 ≤ 2 * (1 + Real.sqrt 2))
    have heq : 2 * (1 + Real.sqrt 2) * (Real.sqrt 2 / 2) = 2 + Real.sqrt 2 := by
      calc 2 * (1 + Real.sqrt 2) * (Real.sqrt 2 / 2) = Real.sqrt 2 + Real.sqrt 2 ^ 2 := by ring
        _ = 2 + Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
    linarith [Real.sqrt_nonneg 2]
  have hk_env : 1 / (2 * α) < k_opt := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hnum_lt : Real.pi / 2 + Real.sqrt ((Real.pi / 2) ^ 2 + Real.pi * Real.sqrt 2) <
      2 * (1 + Real.sqrt 2) := by
    obtain ⟨hsqrt2_gt, hsqrt2_lt⟩ := sqrt_two_bounds
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
    have hsq1 : (Real.pi / 2) ^ 2 < (3.15 / 2) ^ 2 := by nlinarith
    have hsq2 : Real.pi * Real.sqrt 2 < 3.15 * 1.5 :=
      mul_lt_mul'' hpi_lt hsqrt2_lt hpi_nn (Real.sqrt_nonneg 2)
    have hsq_lt : (Real.pi / 2) ^ 2 + Real.pi * Real.sqrt 2 < (2.7 : ℝ) ^ 2 := by
      norm_num at hsq1 hsq2 ⊢; linarith
    have hsqrt_lt : Real.sqrt ((Real.pi / 2) ^ 2 + Real.pi * Real.sqrt 2) < 2.7 :=
      (Real.sqrt_lt' (by norm_num)).mpr hsq_lt
    linarith
  have hsin_div_le : Real.sin θ / θ ≤ 1 := (div_le_one hθ_pos).mpr (Real.sin_le hθ_pos.le)
  have hk1α_le : k₁ * α ≤ (Real.pi / 2) * Real.cos θ := by
    have heq : k₁ * α = (Real.pi / 2) * (Real.sin θ / θ) * Real.cos θ := by
      dsimp only [k₁, α]; rw [Real.sin_two_mul θ]; field_simp [hθ_pos.ne']; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hsin_div_le)
      hcos_pos.le
  have h2k1α_le : 2 * k₁ * α ≤ (Real.pi * Real.sqrt 2) * Real.cos θ ^ 2 := by
    have hcos_sq : 1 ≤ Real.cos θ * Real.sqrt 2 := by
      have hmul := mul_le_mul_of_nonneg_right hcos_ge (Real.sqrt_nonneg 2)
      have heq : (Real.sqrt 2 / 2) * Real.sqrt 2 = 1 := by
        calc (Real.sqrt 2 / 2) * Real.sqrt 2 = Real.sqrt 2 ^ 2 / 2 := by ring
          _ = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have h2 : Real.pi * Real.cos θ ≤ (Real.pi * Real.cos θ) * (Real.cos θ * Real.sqrt 2) :=
      le_mul_of_one_le_right (by positivity) hcos_sq
    linarith [show (Real.pi * Real.cos θ) * (Real.cos θ * Real.sqrt 2) =
      (Real.pi * Real.sqrt 2) * Real.cos θ ^ 2 by ring]
  have hrad_le : Real.sqrt ((k₁ * α) ^ 2 + 2 * k₁ * α) ≤
      Real.sqrt ((Real.pi / 2) ^ 2 + Real.pi * Real.sqrt 2) * Real.cos θ := by
    have h1 : (k₁ * α) ^ 2 ≤ ((Real.pi / 2) * Real.cos θ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hk1α_le 2
    have hsq_le : (k₁ * α) ^ 2 + 2 * k₁ * α ≤
        ((Real.pi / 2) ^ 2 + Real.pi * Real.sqrt 2) * Real.cos θ ^ 2 := by
      have h2 : ((Real.pi / 2) * Real.cos θ) ^ 2 + (Real.pi * Real.sqrt 2) * Real.cos θ ^ 2 =
          ((Real.pi / 2) ^ 2 + Real.pi * Real.sqrt 2) * Real.cos θ ^ 2 := by ring
      linarith
    calc Real.sqrt ((k₁ * α) ^ 2 + 2 * k₁ * α)
        ≤ Real.sqrt (((Real.pi / 2) ^ 2 + Real.pi * Real.sqrt 2) * Real.cos θ ^ 2) :=
          Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt ((Real.pi / 2) ^ 2 + Real.pi * Real.sqrt 2) * Real.cos θ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hcos_pos.le]
  have hsqrt_lt_sub : Real.sqrt ((k₁ * α) ^ 2 + 2 * k₁ * α) < 2 * k_opt * α - k₁ * α := by
    have h2 := mul_lt_mul_of_pos_right hnum_lt hcos_pos
    linarith
  have hsq_strict : (k₁ * α) ^ 2 + 2 * k₁ * α < (2 * k_opt * α - k₁ * α) ^ 2 := by
    have hsqrt_nn : 0 ≤ Real.sqrt ((k₁ * α) ^ 2 + 2 * k₁ * α) := Real.sqrt_nonneg _
    have hsub_pos : 0 < 2 * k_opt * α - k₁ * α := lt_of_le_of_lt hsqrt_nn hsqrt_lt_sub
    have h1 : Real.sqrt ((k₁ * α) ^ 2 + 2 * k₁ * α) ^ 2 < (2 * k_opt * α - k₁ * α) ^ 2 := by
      nlinarith
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hpoly_pos : 0 < 4 * k_opt ^ 2 * α - 4 * k₁ * α * k_opt - 2 * k₁ := by
    have hid : α * (4 * k_opt ^ 2 * α - 4 * k₁ * α * k_opt - 2 * k₁) =
        (2 * k_opt * α - k₁ * α) ^ 2 - ((k₁ * α) ^ 2 + 2 * k₁ * α) := by ring
    by_contra hle
    push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos hα_pos.le hle]
  have hlt_env : 2 * k₁ < 4 * k_opt ^ 2 * α / (2 * k_opt * α + 1) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2 * k_opt * α + 1)]
    linarith
  have hcost_lt : bbhtExpectedCost τ N k₁ < bbhtExpectedCost τ N k_opt :=
    lt_of_lt_of_le (hcost₁ ▸ hlt_env) (bbhtExpectedCost_envelope hτ hτN hk_env).1
  exact absurd hcost_lt (not_lt_of_ge (hk_min hk₁_ge))

/-- Universal minimizer localization: for every $k_{\mathrm{opt}} \ge 1$ minimizing
`bbhtExpectedCost τ N` on `[1, ∞)` under $0 < \tau$ and $2\tau \le N$,
$k_{\mathrm{opt}} \in \left[1, \left\lceil \frac{1 + \sqrt{2}}{2}
\sqrt{\frac{N}{\tau}} \right\rceil\right]$. -/
theorem isMinOn_bbhtExpectedCost_le_ceil {τ N k_opt : ℝ} (hτ : 0 < τ) (h2τN : 2 * τ ≤ N)
    (hk₁ : 1 ≤ k_opt) (hk_min : IsMinOn (bbhtExpectedCost τ N) (Set.Ici 1) k_opt) :
    1 ≤ k_opt ∧ k_opt ≤ (bbhtUpperBoundCeil τ N : ℝ) := by
  obtain ⟨h1, hreal⟩ := isMinOn_bbhtExpectedCost_le_real hτ h2τN hk₁ hk_min
  exact ⟨h1, hreal.trans (Nat.le_ceil _)⟩

/-- Existence and ceiling localization of optimal BBHT rotation parameter: for all $0 < \tau$
and $2\tau \le N$, there exists a global minimizer $k_{\mathrm{opt}}$ of
`bbhtExpectedCost τ N` on `[1, ∞)` lying in
$\left[1, \left\lceil \frac{1 + \sqrt{2}}{2} \sqrt{\frac{N}{\tau}} \right\rceil\right]$. -/
theorem exists_isMinOn_bbhtExpectedCost_ceil {τ N : ℝ} (hτ : 0 < τ) (h2τN : 2 * τ ≤ N) :
    ∃ k_opt ∈ Set.Icc (1 : ℝ) (bbhtUpperBoundCeil τ N : ℝ),
      IsMinOn (bbhtExpectedCost τ N) (Set.Ici 1) k_opt := by
  obtain ⟨k_opt, hk_mem, hk_min⟩ := exists_isMinOn_bbhtExpectedCost_exact hτ h2τN
  obtain ⟨h1, hceil⟩ := isMinOn_bbhtExpectedCost_le_ceil hτ h2τN hk_mem.1 hk_min
  exact ⟨k_opt, ⟨h1, hceil⟩, hk_min⟩

private noncomputable def bbhtCostPhi (θ k : ℝ) : ℝ :=
  2 * k * Real.sin (2 * θ) - 2 * Real.sin (4 * k * θ) + 4 * k * θ * Real.cos (4 * k * θ)

private lemma bbhtExpectedCost_hasDerivAt {τ N k : ℝ} (hτ : 0 < τ) (h2τN : 2 * τ ≤ N)
    (hk : 1 ≤ k) :
    HasDerivAt (bbhtExpectedCost τ N)
      (4 * Real.sin (2 * groverAngle τ N) * k * bbhtCostPhi (groverAngle τ N) k /
        (2 * k * Real.sin (2 * groverAngle τ N) - Real.sin (4 * k * groverAngle τ N)) ^ 2)
      k := by
  set θ : ℝ := groverAngle τ N
  set α : ℝ := Real.sin (2 * θ)
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (1 * k + k * 1) k := by
    have hmul : HasDerivAt (fun x : ℝ ↦ x * x) (1 * k + k * 1) k :=
      (hasDerivAt_id' k).mul (hasDerivAt_id' k)
    simpa only [sq] using hmul
  have hnum : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2 * α) (4 * (1 * k + k * 1) * α) k :=
    (hsq.const_mul 4).mul_const α
  have harg : HasDerivAt (fun x : ℝ ↦ 4 * x * θ) (4 * 1 * θ) k :=
    ((hasDerivAt_id' k).const_mul 4).mul_const θ
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * x * α - Real.sin (4 * x * θ))
      (2 * 1 * α - Real.cos (4 * k * θ) * (4 * 1 * θ)) k :=
    (((hasDerivAt_id' k).const_mul 2).mul_const α).sub harg.sin
  have hden_ne : 2 * k * α - Real.sin (4 * k * θ) ≠ 0 :=
    (bbhtExpectedCost_pos_denom hτ h2τN hk).ne'
  refine (hnum.div hden hden_ne).congr_deriv ?_
  dsimp only [bbhtCostPhi]; ring

private lemma bbhtCostPhi_neg_of_le_pi {θ k : ℝ} (hθ : 0 < θ) (hθ_le : θ ≤ Real.pi / 4)
    (hk : 0 < k) (h4kθ : 4 * k * θ ≤ Real.pi) : bbhtCostPhi θ k < 0 := by
  have hsin_lt : Real.sin (2 * θ) < 2 * θ := Real.sin_lt (by linarith)
  have h1 : 2 * k * Real.sin (2 * θ) < 4 * k * θ := by
    have := mul_lt_mul_of_pos_left hsin_lt hk; linarith
  set x : ℝ := 4 * k * θ
  set u : ℝ := x / 2
  have hu_pos : 0 < u := by dsimp [u, x]; positivity
  have hu_le : u ≤ Real.pi / 2 := by dsimp [u, x]; linarith
  have hcos_nn : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hu_le⟩
  have hucos_le : u * Real.cos u ≤ Real.sin u := by
    rcases eq_or_lt_of_le hu_le with heq | hu_lt
    · rw [heq, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero]; norm_num
    · exact (le_div_iff₀ (Real.cos_pos_of_mem_Ioo ⟨by linarith, hu_lt⟩)).mp
        ((Real.tan_eq_sin_div_cos u) ▸ (Real.lt_tan hu_pos hu_lt).le)
  have hphi_id : x - 2 * Real.sin x + x * Real.cos x =
      4 * Real.cos u * (u * Real.cos u - Real.sin u) := by
    rw [show x = 2 * u by dsimp [u]; ring, Real.sin_two_mul, Real.cos_two_mul]; ring
  have hphi_le : x - 2 * Real.sin x + x * Real.cos x ≤ 0 :=
    hphi_id ▸ mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hucos_le)
  dsimp only [bbhtCostPhi]; linarith

private lemma bbhtExpectedCost_pi_lt_of_ge {τ N k : ℝ} (hτ : 0 < τ) (h2τN : 2 * τ ≤ N)
    (hk : 3 * Real.pi / (8 * groverAngle τ N) ≤ k) :
    bbhtExpectedCost τ N (Real.pi / (4 * groverAngle τ N)) < bbhtExpectedCost τ N k := by
  set θ : ℝ := groverAngle τ N
  set α : ℝ := Real.sin (2 * θ)
  obtain ⟨_, hτN, hθ_pos, hθ_le, hα_pos⟩ := groverAngle_facts hτ h2τN
  change 0 < θ at hθ_pos
  change θ ≤ Real.pi / 4 at hθ_le
  change 0 < α at hα_pos
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk
  set k₁ : ℝ := Real.pi / (4 * θ)
  have hcost₁ : bbhtExpectedCost τ N k₁ = Real.pi / (2 * θ) := by
    rw [bbhtExpectedCost_apply]
    have h4kθ : 4 * k₁ * θ = Real.pi := by dsimp only [k₁]; field_simp [hθ_pos.ne']
    change (4 * k₁ ^ 2 * α) / (2 * k₁ * α - Real.sin (4 * k₁ * θ)) = Real.pi / (2 * θ)
    rw [h4kθ, Real.sin_pi, sub_zero]; dsimp only [k₁]; field_simp [hθ_pos.ne', hα_pos.ne']
  have h4kθ_ge : 3 * Real.pi / 2 ≤ 4 * k * θ := by
    have h1 := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 4 * θ)
    have heq : 3 * Real.pi / (8 * θ) * (4 * θ) = 3 * Real.pi / 2 := by
      field_simp [hθ_pos.ne']; ring
    linarith
  have hjordan : 4 * θ / Real.pi ≤ α := by
    have h := Real.mul_le_sin (by linarith : 0 ≤ 2 * θ) (by linarith : 2 * θ ≤ Real.pi / 2)
    have heq : 4 * θ / Real.pi = 2 / Real.pi * (2 * θ) := by ring
    exact heq ▸ h
  have h2kα_ge : 3 ≤ 2 * k * α := by
    have h1 : 2 * k * (4 * θ / Real.pi) ≤ 2 * k * α :=
      mul_le_mul_of_nonneg_left hjordan (by positivity)
    have h2 : 2 * k * (4 * θ / Real.pi) = 2 / Real.pi * (4 * k * θ) := by ring
    have h3 : 2 / Real.pi * (3 * Real.pi / 2) = 3 := by field_simp [Real.pi_ne_zero]
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos]
  have hk_env : 1 / (2 * α) < k := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have henv := (bbhtExpectedCost_envelope hτ hτN hk_env).1
  have hnum_lt : Real.pi / (2 * θ) < 4 * k ^ 2 * α / (2 * k * α + 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by linarith)]
    have hprod : 3 * (Real.pi / 2) ≤ 2 * k * α * (4 * k * θ - Real.pi) :=
      mul_le_mul h2kα_ge (by linarith) (by positivity) (by positivity)
    have hid : 4 * k ^ 2 * α * (2 * θ) - Real.pi * (2 * k * α + 1) =
        2 * k * α * (4 * k * θ - Real.pi) - Real.pi := by ring
    linarith [Real.pi_pos]
  linarith

private lemma isMinOn_bbhtExpectedCost_mem_Ioo {τ N k_opt : ℝ} (hτ : 0 < τ) (h2τN : 2 * τ ≤ N)
    (hk₁ : 1 ≤ k_opt) (hk_min : IsMinOn (bbhtExpectedCost τ N) (Set.Ici 1) k_opt) :
    Real.pi / (4 * groverAngle τ N) < k_opt ∧ k_opt < 3 * Real.pi / (8 * groverAngle τ N) := by
  set θ : ℝ := groverAngle τ N
  set α : ℝ := Real.sin (2 * θ)
  have hN : 0 < N := by linarith
  have hθ_pos : 0 < θ := groverAngle_pos hτ hN
  have hθ_le : θ ≤ Real.pi / 4 := groverAngle_le_pi_div_four hN h2τN
  have hα_pos : 0 < α := sin_two_mul_groverAngle_pos hτ (by linarith)
  set k_pi : ℝ := Real.pi / (4 * θ)
  have hk_pi_ge : 1 ≤ k_pi := (one_le_div (by positivity)).mpr (by linarith)
  have hlt_ub : k_opt < 3 * Real.pi / (8 * θ) := by
    by_contra hnot; push Not at hnot
    exact absurd (bbhtExpectedCost_pi_lt_of_ge hτ h2τN hnot) (not_lt_of_ge (hk_min hk_pi_ge))
  have hlt_lb : k_pi < k_opt := by
    rcases lt_trichotomy k_opt k_pi with hlt | heq | hgt
    · have hanti : StrictAntiOn (bbhtExpectedCost τ N) (Set.Icc k_opt k_pi) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc k_opt k_pi)
          ((continuousOn_bbhtExpectedCost hτ h2τN).mono fun x hx ↦ hk₁.trans hx.1)
          fun x hx ↦ ?_
        rw [interior_Icc] at hx
        have hx1 : 1 ≤ x := hk₁.trans hx.1.le
        have hx_le : 4 * x * θ ≤ Real.pi := by
          have h2 := mul_le_mul_of_nonneg_right hx.2.le (by positivity : 0 ≤ 4 * θ)
          have h3 : k_pi * (4 * θ) = Real.pi := by dsimp [k_pi]; field_simp [hθ_pos.ne']
          linarith
        rw [(bbhtExpectedCost_hasDerivAt hτ h2τN hx1).deriv]
        have hphi := bbhtCostPhi_neg_of_le_pi hθ_pos hθ_le (by linarith) hx_le
        have hden : 0 < (2 * x * α - Real.sin (4 * x * θ)) ^ 2 :=
          sq_pos_of_ne_zero (bbhtExpectedCost_pos_denom hτ h2τN hx1).ne'
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hphi) hden
      exact absurd (hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt) (not_lt_of_ge (hk_min hk_pi_ge))
    · subst heq
      have hderiv := bbhtExpectedCost_hasDerivAt hτ h2τN hk_pi_ge
      have h4kθ : 4 * k_pi * θ ≤ Real.pi := by
        dsimp [k_pi]; field_simp [hθ_pos.ne']; exact le_rfl
      have hphi := bbhtCostPhi_neg_of_le_pi hθ_pos hθ_le (by linarith) h4kθ
      have hden : 0 < (2 * k_pi * α - Real.sin (4 * k_pi * θ)) ^ 2 :=
        sq_pos_of_ne_zero (bbhtExpectedCost_pos_denom hτ h2τN hk_pi_ge).ne'
      have hf'_neg : 4 * α * k_pi * bbhtCostPhi θ k_pi /
          (2 * k_pi * α - Real.sin (4 * k_pi * θ)) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hphi) hden
      have htend := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono k_pi
          (Set.subset_compl_singleton_iff.mpr (show k_pi ∉ Set.Ioi k_pi from lt_irrefl k_pi)))
      have hev : ∀ᶠ x in nhdsWithin k_pi (Set.Ioi k_pi),
          x ∈ Set.Ioi k_pi ∧ slope (bbhtExpectedCost τ N) k_pi x < 0 :=
        Filter.Eventually.and self_mem_nhdsWithin (htend.eventually (gt_mem_nhds hf'_neg))
      obtain ⟨k, hk_gt, hslope_neg⟩ := hev.exists
      rw [slope_def_field, div_neg_iff] at hslope_neg
      rcases hslope_neg with ⟨_, hden_neg⟩ | ⟨hnum_neg, _⟩
      · exact absurd hden_neg (not_lt_of_gt (sub_pos.mpr hk_gt))
      · have hle_k : bbhtExpectedCost τ N k_pi ≤ bbhtExpectedCost τ N k :=
          hk_min (hk_pi_ge.trans (le_of_lt hk_gt))
        linarith
    · exact hgt
  exact ⟨hlt_lb, hlt_ub⟩

private lemma isMinOn_bbhtExpectedCost_phi_eq_zero {τ N k_opt : ℝ} (hτ : 0 < τ) (h2τN : 2 * τ ≤ N)
    (hk₁ : 1 ≤ k_opt) (hk_min : IsMinOn (bbhtExpectedCost τ N) (Set.Ici 1) k_opt) :
    bbhtCostPhi (groverAngle τ N) k_opt = 0 := by
  set θ : ℝ := groverAngle τ N
  set α : ℝ := Real.sin (2 * θ)
  have hN : 0 < N := by linarith
  have hθ_pos : 0 < θ := groverAngle_pos hτ hN
  have hθ_le : θ ≤ Real.pi / 4 := groverAngle_le_pi_div_four hN h2τN
  have hα_pos : 0 < α := sin_two_mul_groverAngle_pos hτ (by linarith)
  obtain ⟨hlt_lb, _⟩ := isMinOn_bbhtExpectedCost_mem_Ioo hτ h2τN hk₁ hk_min
  have hk_pi_ge : 1 ≤ Real.pi / (4 * θ) := (one_le_div (by positivity)).mpr (by linarith)
  have hloc : IsLocalMin (bbhtExpectedCost τ N) k_opt := hk_min.isLocalMin
    (mem_nhds_iff.mpr ⟨Set.Ioi 1, Set.Ioi_subset_Ici_self, isOpen_Ioi, hk_pi_ge.trans_lt hlt_lb⟩)
  have hderiv_zero := hloc.hasDerivAt_eq_zero (bbhtExpectedCost_hasDerivAt hτ h2τN hk₁)
  have hden_ne : (2 * k_opt * α - Real.sin (4 * k_opt * θ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (bbhtExpectedCost_pos_denom hτ h2τN hk₁).ne'
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hderiv_zero).resolve_right hden_ne)).resolve_left
    (by positivity)

private lemma bbhtCostPhi_strictMonoOn_k {θ : ℝ} (hθ : 0 < θ) (hθ_le : θ ≤ Real.pi / 4) :
    StrictMonoOn (bbhtCostPhi θ) (Set.Icc (Real.pi / (4 * θ)) (3 * Real.pi / (8 * θ))) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (Continuous.continuousOn (by unfold bbhtCostPhi; fun_prop)) fun k hk ↦ ?_
  rw [interior_Icc] at hk
  have hk_lb : Real.pi ≤ 4 * k * θ := by
    have h1 := mul_le_mul_of_nonneg_right hk.1.le (by positivity : 0 ≤ 4 * θ)
    have h2 : Real.pi / (4 * θ) * (4 * θ) = Real.pi := by field_simp [hθ.ne']
    linarith
  have hk_ub : 4 * k * θ ≤ 3 * Real.pi / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hk.2.le (by positivity : 0 ≤ 4 * θ)
    have h2 : 3 * Real.pi / (8 * θ) * (4 * θ) = 3 * Real.pi / 2 := by
      field_simp [hθ.ne']; ring
    linarith
  have harg : HasDerivAt (fun x : ℝ ↦ 4 * x * θ) (4 * 1 * θ) k :=
    ((hasDerivAt_id' k).const_mul 4).mul_const θ
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x * Real.sin (2 * θ)) (2 * 1 * Real.sin (2 * θ)) k :=
    ((hasDerivAt_id' k).const_mul 2).mul_const _
  have htot : HasDerivAt (bbhtCostPhi θ)
      (2 * 1 * Real.sin (2 * θ) - 2 * (Real.cos (4 * k * θ) * (4 * 1 * θ)) +
        (4 * 1 * θ * Real.cos (4 * k * θ) + 4 * k * θ * (-Real.sin (4 * k * θ) * (4 * 1 * θ))))
      k := (hlin.sub (harg.sin.const_mul 2)).add (harg.mul harg.cos)
  rw [htot.deriv]
  have hsin2_pos : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos_nonpos : Real.cos (4 * k * θ) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hsin_nonpos : Real.sin (4 * k * θ) ≤ 0 := by
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := 4 * k * θ - Real.pi)
      (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h; linarith
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk.1.le
  rw [show 2 * 1 * Real.sin (2 * θ) - 2 * (Real.cos (4 * k * θ) * (4 * 1 * θ)) +
      (4 * 1 * θ * Real.cos (4 * k * θ) + 4 * k * θ * (-Real.sin (4 * k * θ) * (4 * 1 * θ))) =
      2 * Real.sin (2 * θ) + 4 * θ * (-Real.cos (4 * k * θ)) +
        16 * k * θ ^ 2 * (-Real.sin (4 * k * θ)) by ring]
  linarith [mul_nonneg (by positivity : 0 ≤ 4 * θ) (neg_nonneg.mpr hcos_nonpos),
    mul_nonneg (by positivity : 0 ≤ 16 * k * θ ^ 2) (neg_nonneg.mpr hsin_nonpos)]

private lemma bbhtCostPhi_strictMonoOn_theta {k : ℝ} (hk : 0 < k) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : θ₂ ≤ Real.pi / 4)
    (hlo : Real.pi ≤ 4 * k * θ₁) (hhi : 4 * k * θ₂ ≤ 3 * Real.pi / 2) (h12 : θ₁ < θ₂) :
    bbhtCostPhi θ₁ k < bbhtCostPhi θ₂ k := by
  have hmono : StrictMonoOn (fun θ : ℝ ↦ bbhtCostPhi θ k) (Set.Icc θ₁ θ₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc θ₁ θ₂)
      (Continuous.continuousOn (by unfold bbhtCostPhi; fun_prop)) fun θ hθ ↦ ?_
    rw [interior_Icc] at hθ
    have hθ_pos : 0 < θ := hθ₁.trans hθ.1
    have hcos2_pos : 0 < Real.cos (2 * θ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hθ.2]⟩
    have h4kθ_lb : Real.pi ≤ 4 * k * θ := by nlinarith [hθ.1]
    have h4kθ_ub : 4 * k * θ ≤ 3 * Real.pi / 2 := by nlinarith [hθ.2]
    have hcos4_nonpos : Real.cos (4 * k * θ) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    have hsin4_nonpos : Real.sin (4 * k * θ) ≤ 0 := by
      have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := 4 * k * θ - Real.pi)
        (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h; linarith
    have ha : HasDerivAt (fun x : ℝ ↦ 2 * x) (2 * 1) θ := (hasDerivAt_id' θ).const_mul 2
    have hb : HasDerivAt (fun x : ℝ ↦ 4 * k * x) (4 * k * 1) θ :=
      (hasDerivAt_id' θ).const_mul (4 * k)
    have htot : HasDerivAt (fun x : ℝ ↦ bbhtCostPhi x k)
        (2 * k * (Real.cos (2 * θ) * (2 * 1)) - 2 * (Real.cos (4 * k * θ) * (4 * k * 1)) +
          (4 * k * 1 * Real.cos (4 * k * θ) +
            4 * k * θ * (-Real.sin (4 * k * θ) * (4 * k * 1)))) θ :=
      ((ha.sin.const_mul (2 * k)).sub (hb.sin.const_mul 2)).add (hb.mul hb.cos)
    rw [htot.deriv]
    rw [show 2 * k * (Real.cos (2 * θ) * (2 * 1)) - 2 * (Real.cos (4 * k * θ) * (4 * k * 1)) +
        (4 * k * 1 * Real.cos (4 * k * θ) + 4 * k * θ * (-Real.sin (4 * k * θ) * (4 * k * 1))) =
        4 * k * (Real.cos (2 * θ) + (-Real.cos (4 * k * θ)) +
          4 * k * θ * (-Real.sin (4 * k * θ))) by ring]
    exact mul_pos (by positivity)
      (by linarith [neg_nonneg.mpr hcos4_nonpos,
        mul_nonneg (by positivity : 0 ≤ 4 * k * θ) (neg_nonneg.mpr hsin4_nonpos)])
  exact hmono ⟨le_rfl, h12.le⟩ ⟨h12.le, le_rfl⟩ h12

/-- Uniqueness of the global minimizer of `bbhtExpectedCost τ N` on `[1, ∞)` when $0 < \tau$ and
$2\tau \le N$. -/
theorem isMinOn_bbhtExpectedCost_unique {τ N k₁ k₂ : ℝ} (hτ : 0 < τ) (h2τN : 2 * τ ≤ N)
    (hk₁ : 1 ≤ k₁) (hmin₁ : IsMinOn (bbhtExpectedCost τ N) (Set.Ici 1) k₁)
    (hk₂ : 1 ≤ k₂) (hmin₂ : IsMinOn (bbhtExpectedCost τ N) (Set.Ici 1) k₂) :
    k₁ = k₂ := by
  set θ : ℝ := groverAngle τ N
  have hN : 0 < N := by linarith
  obtain ⟨h1_lo, h1_hi⟩ := isMinOn_bbhtExpectedCost_mem_Ioo hτ h2τN hk₁ hmin₁
  obtain ⟨h2_lo, h2_hi⟩ := isMinOn_bbhtExpectedCost_mem_Ioo hτ h2τN hk₂ hmin₂
  have hphi1 := isMinOn_bbhtExpectedCost_phi_eq_zero hτ h2τN hk₁ hmin₁
  have hphi2 := isMinOn_bbhtExpectedCost_phi_eq_zero hτ h2τN hk₂ hmin₂
  have hmono := bbhtCostPhi_strictMonoOn_k (groverAngle_pos hτ hN)
    (groverAngle_le_pi_div_four hN h2τN)
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · linarith [hmono ⟨h1_lo.le, h1_hi.le⟩ ⟨h2_lo.le, h2_hi.le⟩ hlt]
  · rfl
  · linarith [hmono ⟨h2_lo.le, h2_hi.le⟩ ⟨h1_lo.le, h1_hi.le⟩ hgt]

/-- Strict antitonicity of the optimal BBHT rotation parameter (eq. `(54)`): for
$0 < \underline{t} < t$ and $2t \le N$, any minimizer $k_{\mathrm{opt}} \ge 1$ at $t$ is strictly
smaller than any minimizer $\overline{k}_{\mathrm{opt}} \ge 1$ at $\underline{t}$. -/
theorem isMinOn_bbhtExpectedCost_strictAnti {t_lower t N k_opt_upper k_opt : ℝ}
    (ht_lower : 0 < t_lower) (hlt : t_lower < t) (h2tN : 2 * t ≤ N)
    (hku1 : 1 ≤ k_opt_upper)
    (hku_min : IsMinOn (bbhtExpectedCost t_lower N) (Set.Ici 1) k_opt_upper)
    (hk1 : 1 ≤ k_opt)
    (hk_min : IsMinOn (bbhtExpectedCost t N) (Set.Ici 1) k_opt) :
    k_opt < k_opt_upper := by
  have hN : 0 < N := by linarith
  have h2tlN : 2 * t_lower ≤ N := by linarith
  set θ₁ : ℝ := groverAngle t_lower N
  set θ₂ : ℝ := groverAngle t N
  have hθ₁_pos : 0 < θ₁ := groverAngle_pos ht_lower hN
  have hθ₂_le : θ₂ ≤ Real.pi / 4 := groverAngle_le_pi_div_four hN h2tN
  have hθ₁_le : θ₁ ≤ Real.pi / 4 := groverAngle_le_pi_div_four hN h2tlN
  have hθ_lt : θ₁ < θ₂ := by
    refine Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg (t_lower / N)])
      (Real.sqrt_lt_sqrt (div_nonneg ht_lower.le hN.le) (div_lt_div_of_pos_right hlt hN)) ?_
    rw [Real.sqrt_le_one]; linarith [div_le_one_of_le₀ (by linarith : t ≤ N) hN.le]
  obtain ⟨hku_lo, hku_hi⟩ := isMinOn_bbhtExpectedCost_mem_Ioo ht_lower h2tlN hku1 hku_min
  obtain ⟨hk_lo, hk_hi⟩ := isMinOn_bbhtExpectedCost_mem_Ioo (ht_lower.trans hlt) h2tN hk1 hk_min
  have hphi_u := isMinOn_bbhtExpectedCost_phi_eq_zero ht_lower h2tlN hku1 hku_min
  have hphi_k := isMinOn_bbhtExpectedCost_phi_eq_zero (ht_lower.trans hlt) h2tN hk1 hk_min
  by_contra hnot; push Not at hnot
  have h4ku_lb : Real.pi < 4 * k_opt_upper * θ₁ := by
    have h := mul_lt_mul_of_pos_right hku_lo (by positivity : 0 < 4 * θ₁)
    have heq : Real.pi / (4 * θ₁) * (4 * θ₁) = Real.pi := by field_simp [hθ₁_pos.ne']
    linarith
  have h4k_lo : Real.pi ≤ 4 * k_opt * θ₁ := by nlinarith
  have hθ₂_pos : 0 < θ₂ := hθ₁_pos.trans hθ_lt
  have h4k_hi : 4 * k_opt * θ₂ ≤ 3 * Real.pi / 2 := by
    have h := mul_lt_mul_of_pos_right hk_hi (by positivity : 0 < 4 * θ₂)
    have heq : 3 * Real.pi / (8 * θ₂) * (4 * θ₂) = 3 * Real.pi / 2 := by
      field_simp [hθ₂_pos.ne']; ring
    linarith
  have htheta_lt := bbhtCostPhi_strictMonoOn_theta (by positivity) hθ₁_pos hθ₂_le
    h4k_lo h4k_hi hθ_lt
  have hk_ub_u : k_opt < 3 * Real.pi / (8 * θ₁) := by
    by_contra hk_ge; push Not at hk_ge
    have h4k_12 : 4 * k_opt * θ₁ < 4 * k_opt * θ₂ := mul_lt_mul_of_pos_left hθ_lt (by positivity)
    have h4kθ₁_ge : 3 * Real.pi / 2 ≤ 4 * k_opt * θ₁ := by
      have h := mul_le_mul_of_nonneg_right hk_ge (by positivity : 0 ≤ 4 * θ₁)
      have heq : 3 * Real.pi / (8 * θ₁) * (4 * θ₁) = 3 * Real.pi / 2 := by
        field_simp [hθ₁_pos.ne']; ring
      linarith
    linarith
  have hmono := bbhtCostPhi_strictMonoOn_k hθ₁_pos hθ₁_le
  have hk_le_theta1 : bbhtCostPhi θ₁ k_opt_upper ≤ bbhtCostPhi θ₁ k_opt := by
    rcases eq_or_lt_of_le hnot with heq | hlt_k
    · rw [heq]
    · exact (hmono ⟨hku_lo.le, hku_hi.le⟩ ⟨hku_lo.le.trans hnot, hk_ub_u.le⟩ hlt_k).le
  linarith

/-- Antitonicity of the optimal BBHT rotation parameter (eq. `(54)`): for $0 < \underline{t} \le t$
and $2t \le N$, every minimizer $k_{\mathrm{opt}} \ge 1$ at $t$ satisfies
$k_{\mathrm{opt}} \le \overline{k}_{\mathrm{opt}}$ for every minimizer
$\overline{k}_{\mathrm{opt}} \ge 1$ at $\underline{t}$. -/
theorem isMinOn_bbhtExpectedCost_antitone {t_lower t N k_opt_upper k_opt : ℝ}
    (ht_lower : 0 < t_lower) (hle : t_lower ≤ t) (h2tN : 2 * t ≤ N)
    (hku1 : 1 ≤ k_opt_upper)
    (hku_min : IsMinOn (bbhtExpectedCost t_lower N) (Set.Ici 1) k_opt_upper)
    (hk1 : 1 ≤ k_opt)
    (hk_min : IsMinOn (bbhtExpectedCost t N) (Set.Ici 1) k_opt) :
    k_opt ≤ k_opt_upper := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact (isMinOn_bbhtExpectedCost_unique ht_lower h2tN hk1 hk_min hku1 hku_min).le
  · exact (isMinOn_bbhtExpectedCost_strictAnti ht_lower hlt h2tN hku1 hku_min hk1 hk_min).le

/-- QUBO search-space localization and monotonicity of optimal BBHT rotation parameters
(eq. `(54)` & Theorem 5, eq. `(55)`): for search space $N = 2^{q_1}$ with $0 < \underline{t} \le t$
and $2t \le 2^{q_1}$, there exist minimizers $\overline{k}_{\mathrm{opt}}$ (at $\underline{t}$)
and $k_{\mathrm{opt}}$ (at $t$) satisfying $k_{\mathrm{opt}} \le \overline{k}_{\mathrm{opt}}$ and
both lying in $\left[1, \left\lceil \frac{1 + \sqrt{2}}{2}
\sqrt{\frac{2^{q_1}}{\underline{t}}} \right\rceil\right]$. -/
theorem exists_isMinOn_bbhtExpectedCost_qubo (q₁ : ℕ) {t_lower t : ℝ}
    (ht_lower : 0 < t_lower) (hle : t_lower ≤ t) (htN : 2 * t ≤ (2 : ℝ) ^ q₁) :
    ∃ k_opt_upper ∈ Set.Icc (1 : ℝ) (bbhtUpperBoundCeil t_lower ((2 : ℝ) ^ q₁) : ℝ),
      ∃ k_opt ∈ Set.Icc (1 : ℝ) (bbhtUpperBoundCeil t_lower ((2 : ℝ) ^ q₁) : ℝ),
        IsMinOn (bbhtExpectedCost t_lower ((2 : ℝ) ^ q₁)) (Set.Ici 1) k_opt_upper ∧
        IsMinOn (bbhtExpectedCost t ((2 : ℝ) ^ q₁)) (Set.Ici 1) k_opt ∧
        k_opt ≤ k_opt_upper := by
  have ht_pos : 0 < t := lt_of_lt_of_le ht_lower hle
  obtain ⟨k_opt_upper, hku_mem, hku_min⟩ :=
    exists_isMinOn_bbhtExpectedCost_ceil ht_lower (by linarith : 2 * t_lower ≤ (2 : ℝ) ^ q₁)
  obtain ⟨k_opt, hk_mem, hk_min⟩ := exists_isMinOn_bbhtExpectedCost_ceil ht_pos htN
  have hceil_le : (bbhtUpperBoundCeil t ((2 : ℝ) ^ q₁) : ℝ) ≤
      (bbhtUpperBoundCeil t_lower ((2 : ℝ) ^ q₁) : ℝ) :=
    Nat.cast_le.mpr (bbhtUpperBoundCeil_antitone_left ht_lower hle (by positivity))
  exact ⟨k_opt_upper, hku_mem, k_opt, ⟨hk_mem.1, hk_mem.2.trans hceil_le⟩, hku_min, hk_min,
    isMinOn_bbhtExpectedCost_antitone ht_lower hle htN hku_mem.1 hku_min hk_mem.1 hk_min⟩

/-- Universal QUBO monotonicity and localization of BBHT rotation-parameter minimizers
(eq. `(54)` & Theorem 5): every minimizer $k_{\mathrm{opt,upper}} \ge 1$ at $\underline{t}$
and every minimizer $k_{\mathrm{opt}} \ge 1$ at $t$ satisfy $k_{\mathrm{opt}} \le
k_{\mathrm{opt,upper}}$ and lie in $\left[1, \left\lceil \frac{1 + \sqrt{2}}{2}
\sqrt{\frac{2^{q_1}}{\underline{t}}} \right\rceil\right]$. -/
theorem isMinOn_bbhtExpectedCost_qubo_le (q₁ : ℕ) {t_lower t k_opt_upper k_opt : ℝ}
    (ht_lower : 0 < t_lower) (hle : t_lower ≤ t) (htN : 2 * t ≤ (2 : ℝ) ^ q₁)
    (hku1 : 1 ≤ k_opt_upper)
    (hku_min : IsMinOn (bbhtExpectedCost t_lower ((2 : ℝ) ^ q₁)) (Set.Ici 1) k_opt_upper)
    (hk1 : 1 ≤ k_opt)
    (hk_min : IsMinOn (bbhtExpectedCost t ((2 : ℝ) ^ q₁)) (Set.Ici 1) k_opt) :
    k_opt ≤ k_opt_upper ∧
    k_opt_upper ∈ Set.Icc (1 : ℝ) (bbhtUpperBoundCeil t_lower ((2 : ℝ) ^ q₁) : ℝ) ∧
    k_opt ∈ Set.Icc (1 : ℝ) (bbhtUpperBoundCeil t_lower ((2 : ℝ) ^ q₁) : ℝ) := by
  have ht_pos : 0 < t := lt_of_lt_of_le ht_lower hle
  obtain ⟨hku_lo, hku_hi⟩ :=
    isMinOn_bbhtExpectedCost_le_ceil ht_lower (by linarith : 2 * t_lower ≤ (2 : ℝ) ^ q₁)
      hku1 hku_min
  obtain ⟨hk_lo, hk_hi⟩ := isMinOn_bbhtExpectedCost_le_ceil ht_pos htN hk1 hk_min
  have hceil_le : (bbhtUpperBoundCeil t ((2 : ℝ) ^ q₁) : ℝ) ≤
      (bbhtUpperBoundCeil t_lower ((2 : ℝ) ^ q₁) : ℝ) :=
    Nat.cast_le.mpr (bbhtUpperBoundCeil_antitone_left ht_lower hle (by positivity))
  exact ⟨isMinOn_bbhtExpectedCost_antitone ht_lower hle htN hku1 hku_min hk1 hk_min,
    ⟨hku_lo, hku_hi⟩, ⟨hk_lo, hk_hi.trans hceil_le⟩⟩

/-- Finite set of all binary constant-weight codes with parameters `(n, w, M, d)`. -/
def constWeightCodeSet (n w M d : ℕ)
    [DecidablePred fun C : Finset (Fin n → ZMod 2) ↦ IsConstantWeightCode n w M d C] :
    Finset (Finset (Fin n → ZMod 2)) :=
  Finset.univ.filter fun C : Finset (Fin n → ZMod 2) ↦ IsConstantWeightCode n w M d C

lemma constWeightCodeSet_def (n w M d : ℕ)
    [DecidablePred fun C : Finset (Fin n → ZMod 2) ↦ IsConstantWeightCode n w M d C] :
    constWeightCodeSet n w M d =
      Finset.univ.filter fun C : Finset (Fin n → ZMod 2) ↦ IsConstantWeightCode n w M d C := by rfl

@[simp, grind =]
lemma mem_constWeightCodeSet {n w M d : ℕ}
    [DecidablePred fun C : Finset (Fin n → ZMod 2) ↦ IsConstantWeightCode n w M d C]
    {C : Finset (Fin n → ZMod 2)} :
    C ∈ constWeightCodeSet n w M d ↔ IsConstantWeightCode n w M d C := by
  rw [constWeightCodeSet_def, Finset.mem_filter]
  simp

/-- Localization of optimal BBHT rotation parameters for the finite family
`constWeightCodeSet n w M d` of binary constant-weight codes in the $q_1$-qubit search
space. -/
theorem exists_isMinOn_bbhtExpectedCost_of_exists_code {n w M d : ℕ} (q₁ : ℕ)
    [DecidablePred fun C : Finset (Fin n → ZMod 2) ↦ IsConstantWeightCode n w M d C]
    (hex : ∃ C₀ : Finset (Fin n → ZMod 2), IsConstantWeightCode n w M d C₀)
    (hle : 2 * (constWeightCodeSet n w M d).card ≤ 2 ^ q₁) :
    ∃ k_opt ∈ Set.Icc (1 : ℝ)
        (bbhtUpperBoundCeil ((constWeightCodeSet n w M d).card : ℝ) ((2 : ℝ) ^ q₁) : ℝ),
      IsMinOn (bbhtExpectedCost ((constWeightCodeSet n w M d).card : ℝ) ((2 : ℝ) ^ q₁))
        (Set.Ici 1) k_opt := by
  obtain ⟨C₀, hC₀⟩ := hex
  have hcard_pos : 0 < ((constWeightCodeSet n w M d).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨C₀, mem_constWeightCodeSet.mpr hC₀⟩
  have h2tN : 2 * ((constWeightCodeSet n w M d).card : ℝ) ≤ (2 : ℝ) ^ q₁ := by
    exact_mod_cast hle
  exact exists_isMinOn_bbhtExpectedCost_ceil hcard_pos h2tN

/-- Counterexample showing why $2\tau \le N$ is sharp for global minimization on `[1, ∞)`:
at $(\tau, N) = (63, 64)$, we have $0 < \tau < N$, yet `bbhtExpectedCost 63 64` is unbounded
below on `[1, ∞)` and hence admits no minimizer on `[1, ∞)`. -/
theorem not_exists_isMinOn_bbhtExpectedCost_at_63_64 :
    (0 : ℝ) < 63 ∧ (63 : ℝ) < 64 ∧
      ¬ ∃ k_opt : ℝ, IsMinOn (bbhtExpectedCost 63 64) (Set.Ici 1) k_opt := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨k_opt, hk_min⟩
  set θ : ℝ := groverAngle 63 64
  set α : ℝ := Real.sin (2 * θ)
  have hθ_pos : 0 < θ := groverAngle_pos (by norm_num) (by norm_num)
  have hθ_lt : θ < Real.pi / 2 := groverAngle_lt_pi_div_two (by norm_num) (by norm_num)
  have hα_eq : α = Real.sqrt 63 / 32 := by
    dsimp only [α, θ]
    rw [sin_two_mul_groverAngle_eq (by norm_num) (by norm_num),
      show (63 : ℝ) / 64 - ((63 : ℝ) / 64) ^ 2 = 63 / 64 ^ 2 by ring,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hα_pos : 0 < α := sin_two_mul_groverAngle_pos (by norm_num) (by norm_num)
  have hα_lt : α < 1 / 4 := by
    have h1 : Real.sqrt 63 < 8 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hα_gt : 7 / 32 < α := by
    have h1 : (7 : ℝ) < Real.sqrt 63 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  let f : ℝ → ℝ := fun k ↦ 2 * k * α - Real.sin (4 * k * θ)
  have hf_right : 0 < f (5 / 2) := by
    dsimp only [f]; linarith [Real.sin_le_one (4 * (5 / 2 : ℝ) * θ)]
  have hf_left : f (7 / 5) ≤ -(1 / 5) := by
    dsimp only [f]
    set φ : ℝ := Real.pi / 2 - θ
    have hφ_pos : 0 < φ := by dsimp only [φ]; linarith
    have hφ_lt : φ < Real.pi / 2 := by dsimp only [φ]; linarith
    have hsin_φ : Real.sin φ = 1 / 8 := by
      dsimp only [φ]
      rw [Real.sin_pi_div_two_sub, cos_groverAngle_eq (by norm_num) (by norm_num),
        show 1 - (63 : ℝ) / 64 = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hφ_gt : 1 / 8 < φ := hsin_φ ▸ Real.sin_lt hφ_pos
    have hφ_le : φ ≤ Real.pi / 16 := by
      have h1 := Real.mul_le_sin hφ_pos.le hφ_lt.le
      rw [hsin_φ] at h1
      have hdiv : φ / Real.pi ≤ 1 / 16 := by
        have heq : φ / Real.pi = (1 / 2) * (2 / Real.pi * φ) := by field_simp [Real.pi_pos.ne']
        linarith
      linarith [(div_le_iff₀ Real.pi_pos).mp hdiv]
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    set u : ℝ := 4 * (7 / 5 : ℝ) * θ - 2 * Real.pi
    have hsin_u : Real.sin (4 * (7 / 5 : ℝ) * θ) = Real.sin u := by
      rw [show 4 * (7 / 5 : ℝ) * θ = u + 2 * Real.pi by ring, Real.sin_add_two_pi]
    have hu_lb : (9 / 20) * Real.pi ≤ u := by
      have hθ_lb : (7 / 16) * Real.pi ≤ θ := by dsimp only [φ] at hφ_le; linarith
      dsimp only [u]; linarith
    have hu_ub : u ≤ (3 / 5) * Real.pi := by
      have hθ_ub : θ < Real.pi / 2 - 1 / 8 := by dsimp only [φ] at hφ_gt; linarith
      dsimp only [u]; linarith
    have hsin_ge : (9 / 10 : ℝ) ≤ Real.sin u := by
      rcases le_or_gt u (Real.pi / 2) with hu1 | hu1
      · have hcos1 := Real.cos_pi_div_two_sub u
        have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 2 - u)
        have hsub_nn : 0 ≤ Real.pi / 2 - u := by linarith
        have hsub_lt : Real.pi / 2 - u < 1 / 5 := by linarith
        have hsq : (Real.pi / 2 - u) ^ 2 < (1 / 5 : ℝ) ^ 2 := by nlinarith
        norm_num at hsq; linarith
      · have hsin1 := Real.sin_pi_sub u
        have hcos1 : Real.cos (u - Real.pi / 2) = Real.sin (Real.pi - u) := by
          rw [← Real.sin_pi_div_two_sub]; congr 1; ring
        have h1 := Real.one_sub_sq_div_two_le_cos (x := u - Real.pi / 2)
        have hsub_nn : 0 ≤ u - Real.pi / 2 := by linarith
        have hsub_lt : u - Real.pi / 2 < 1 / 3 := by linarith
        have hsq : (u - Real.pi / 2) ^ 2 < (1 / 3 : ℝ) ^ 2 := by nlinarith
        norm_num at hsq; linarith
    linarith
  set M : ℝ := bbhtExpectedCost 63 64 k_opt
  set C : ℝ := 4 * (7 / 5 : ℝ) ^ 2 * α
  have hC_pos : 0 < C := by positivity
  set ε : ℝ := min (1 / 5) (C / (|M| + 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hC_pos (by positivity))
  have hε_le1 : ε ≤ 1 / 5 := min_le_left _ _
  have hε_le2 : ε ≤ C / (|M| + 1) := min_le_right _ _
  have hmem_ivt : -ε ∈ Set.Icc (f (7 / 5)) (f (5 / 2)) := ⟨by linarith, by linarith⟩
  obtain ⟨k, hk_icc, hk_eq⟩ := intermediate_value_Icc (by norm_num : (7 / 5 : ℝ) ≤ 5 / 2)
    (Continuous.continuousOn (by fun_prop) : ContinuousOn f (Set.Icc (7 / 5) (5 / 2)))
    hmem_ivt
  have hmin_le : M ≤ bbhtExpectedCost 63 64 k := hk_min (le_trans (by norm_num) hk_icc.1)
  have hcost_lt : bbhtExpectedCost 63 64 k < M := by
    rw [bbhtExpectedCost_apply]
    change (4 * k ^ 2 * α) / (2 * k * α - Real.sin (4 * k * θ)) < M
    have hden_eq : 2 * k * α - Real.sin (4 * k * θ) = -ε := hk_eq
    rw [hden_eq, div_neg]
    have hC_le_num : C ≤ 4 * k ^ 2 * α := by
      have hk_sq : (7 / 5 : ℝ) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by norm_num) hk_icc.1 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_sq (by norm_num)) hα_pos.le
    have hdiv_ge : |M| + 1 ≤ 4 * k ^ 2 * α / ε := by
      have hmul_le : (|M| + 1) * ε ≤ C := by
        have h1 := (le_div_iff₀ (by positivity : 0 < |M| + 1)).mp hε_le2
        linarith
      exact ((le_div_iff₀ hε_pos).mpr hmul_le).trans
        (div_le_div_of_nonneg_right hC_le_num hε_pos.le)
    linarith [neg_abs_le M]
  linarith

end Theorem5UpperBound

/-! ### BBHT and Proposed GAS Rotation-Bound Sequences (Algorithms 1–3) -/

section StepBoundSequences

/-- Rotation-bound sequence $k_i$ in the BBHT and conventional GAS algorithms: $k_0 = 1$ and
$k_{i+1} = \min\{\lambda k_i, \sqrt{N}\}$. -/
noncomputable def bbhtStepBound (lam N : ℝ) (i : ℕ) : ℝ :=
  Nat.rec 1 (fun _j prev ↦ min (lam * prev) (Real.sqrt N)) i

lemma bbhtStepBound_def (lam N : ℝ) (i : ℕ) :
    bbhtStepBound lam N i =
      Nat.rec 1 (fun _j prev ↦ min (lam * prev) (Real.sqrt N)) i := by rfl

@[simp, grind =]
lemma bbhtStepBound_zero (lam N : ℝ) : bbhtStepBound lam N 0 = 1 := by rfl

@[simp, grind =]
lemma bbhtStepBound_succ (lam N : ℝ) (i : ℕ) :
    bbhtStepBound lam N (i + 1) = min (lam * bbhtStepBound lam N i) (Real.sqrt N) := by rfl

/-- Rotation-bound sequence $k_i$ in the bounded GAS algorithm: $k_0 = 1$ and
$k_{i+1} = \min\{\lambda k_i, \overline{k}_{\mathrm{opt}}\}$. -/
noncomputable def proposedGasStepBound (lam k_opt_upper : ℝ) (i : ℕ) : ℝ :=
  Nat.rec 1 (fun _j prev ↦ min (lam * prev) k_opt_upper) i

lemma proposedGasStepBound_def (lam k_opt_upper : ℝ) (i : ℕ) :
    proposedGasStepBound lam k_opt_upper i =
      Nat.rec 1 (fun _j prev ↦ min (lam * prev) k_opt_upper) i := by rfl

@[simp, grind =]
lemma proposedGasStepBound_zero (lam k_opt_upper : ℝ) :
    proposedGasStepBound lam k_opt_upper 0 = 1 := by rfl

@[simp, grind =]
lemma proposedGasStepBound_succ (lam k_opt_upper : ℝ) (i : ℕ) :
    proposedGasStepBound lam k_opt_upper (i + 1) =
      min (lam * proposedGasStepBound lam k_opt_upper i) k_opt_upper := by rfl

/-- Upper bound `bbhtStepBound lam N i ≤ √N` whenever `1 ≤ N`. -/
theorem bbhtStepBound_le_sqrt {lam N : ℝ} (hN : 1 ≤ N) (i : ℕ) :
    bbhtStepBound lam N i ≤ Real.sqrt N := by
  cases i with
  | zero => simpa using Real.one_le_sqrt.mpr hN
  | succ j => exact min_le_right _ _

/-- Lower bound `1 ≤ bbhtStepBound lam N i` whenever `1 ≤ lam` and `1 ≤ N`. -/
theorem one_le_bbhtStepBound {lam N : ℝ} (hlam : 1 ≤ lam) (hN : 1 ≤ N) (i : ℕ) :
    1 ≤ bbhtStepBound lam N i := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [bbhtStepBound_succ]
    exact le_min (by nlinarith) (Real.one_le_sqrt.mpr hN)

/-- Monotonicity of `bbhtStepBound lam N` when `1 ≤ lam` and `1 ≤ N`. -/
theorem bbhtStepBound_monotone {lam N : ℝ} (hlam : 1 ≤ lam) (hN : 1 ≤ N) :
    Monotone (bbhtStepBound lam N) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [bbhtStepBound_succ]
  have hi : 0 ≤ bbhtStepBound lam N i := by linarith [one_le_bbhtStepBound hlam hN i]
  exact le_min (by nlinarith) (bbhtStepBound_le_sqrt hN i)

/-- Upper bound `proposedGasStepBound lam k_opt_upper i ≤ k_opt_upper` whenever
`1 ≤ k_opt_upper`. -/
theorem proposedGasStepBound_le {lam k_opt_upper : ℝ} (hk : 1 ≤ k_opt_upper) (i : ℕ) :
    proposedGasStepBound lam k_opt_upper i ≤ k_opt_upper := by
  cases i with
  | zero => simpa using hk
  | succ j => exact min_le_right _ _

/-- Lower bound `1 ≤ proposedGasStepBound lam k_opt_upper i` whenever `1 ≤ lam` and
`1 ≤ k_opt_upper`. -/
theorem one_le_proposedGasStepBound {lam k_opt_upper : ℝ} (hlam : 1 ≤ lam)
    (hk : 1 ≤ k_opt_upper) (i : ℕ) :
    1 ≤ proposedGasStepBound lam k_opt_upper i := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [proposedGasStepBound_succ]
    exact le_min (by nlinarith) hk

/-- Monotonicity of `proposedGasStepBound lam k_opt_upper` when `1 ≤ lam` and
`1 ≤ k_opt_upper`. -/
theorem proposedGasStepBound_monotone {lam k_opt_upper : ℝ} (hlam : 1 ≤ lam)
    (hk : 1 ≤ k_opt_upper) :
    Monotone (proposedGasStepBound lam k_opt_upper) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [proposedGasStepBound_succ]
  have hi : 0 ≤ proposedGasStepBound lam k_opt_upper i := by
    linarith [one_le_proposedGasStepBound hlam hk i]
  exact le_min (by nlinarith) (proposedGasStepBound_le hk i)

/-- Pointwise domination `proposedGasStepBound lam k_opt_upper i ≤ bbhtStepBound lam N i`
whenever `0 ≤ lam` and `k_opt_upper ≤ √N`. -/
theorem proposedGasStepBound_le_bbhtStepBound {lam k_opt_upper N : ℝ} (hlam : 0 ≤ lam)
    (hle : k_opt_upper ≤ Real.sqrt N) (i : ℕ) :
    proposedGasStepBound lam k_opt_upper i ≤ bbhtStepBound lam N i := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [proposedGasStepBound_succ, bbhtStepBound_succ]
    exact min_le_min (mul_le_mul_of_nonneg_left ih hlam) hle

/-- Whenever $\underline{t} \ge 2$ and $N \ge 0$, the upper bound satisfies
$\frac{1 + \sqrt{2}}{2} \sqrt{N / \underline{t}} \le \sqrt{N}$. -/
theorem upperBound_le_sqrt_of_two_le {t_lower N : ℝ} (ht : 2 ≤ t_lower) (hN : 0 ≤ N) :
    ((1 + Real.sqrt 2) / 2) * Real.sqrt (N / t_lower) ≤ Real.sqrt N := by
  have ht_pos : 0 < t_lower := by linarith
  have hsqrt2_lt : Real.sqrt 2 < 1.5 := sqrt_two_bounds.2
  have hsq : ((1 + Real.sqrt 2) / 2) ^ 2 ≤ t_lower := by
    have h0 : 0 ≤ (1 + Real.sqrt 2) / 2 := by positivity
    have h1 : (1 + Real.sqrt 2) / 2 < 1.25 := by linarith
    have h2 : ((1 + Real.sqrt 2) / 2) ^ 2 < (1.25 : ℝ) ^ 2 := by nlinarith
    norm_num at h2
    linarith
  have hcoeff_le : (1 + Real.sqrt 2) / 2 ≤ Real.sqrt t_lower :=
    (Real.sqrt_le_sqrt hsq).trans_eq' (Real.sqrt_sq (by positivity))
  have hdiv : Real.sqrt (N / t_lower) = Real.sqrt N / Real.sqrt t_lower :=
    Real.sqrt_div hN t_lower
  rw [hdiv]
  have hmul : ((1 + Real.sqrt 2) / 2) * (Real.sqrt N / Real.sqrt t_lower) ≤
      Real.sqrt t_lower * (Real.sqrt N / Real.sqrt t_lower) :=
    mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
  have hcancel : Real.sqrt t_lower * (Real.sqrt N / Real.sqrt t_lower) = Real.sqrt N := by
    field_simp [(Real.sqrt_pos.mpr ht_pos).ne']
  linarith

/-- For any minimizer $k_{\mathrm{opt}} \ge 1$ of `bbhtExpectedCost t_lower N` on `[1, ∞)` with
$2 \le t_{\mathrm{lower}}$ and $2 t_{\mathrm{lower}} \le N$, every step of
`proposedGasStepBound lam k_opt` is bounded above by `bbhtStepBound lam N`. -/
theorem proposedGasStepBound_le_bbhtStepBound_of_isMinOn {lam t_lower N k_opt_upper : ℝ}
    (hlam : 0 ≤ lam) (ht : 2 ≤ t_lower) (h2tN : 2 * t_lower ≤ N) (hk₁ : 1 ≤ k_opt_upper)
    (hk_min : IsMinOn (bbhtExpectedCost t_lower N) (Set.Ici 1) k_opt_upper) (i : ℕ) :
    proposedGasStepBound lam k_opt_upper i ≤ bbhtStepBound lam N i := by
  have ht_pos : 0 < t_lower := by linarith
  have hN_nonneg : 0 ≤ N := by linarith
  have hreal := (isMinOn_bbhtExpectedCost_le_real ht_pos h2tN hk₁ hk_min).2
  exact proposedGasStepBound_le_bbhtStepBound hlam
    (hreal.trans (upperBound_le_sqrt_of_two_le ht hN_nonneg)) i

end StepBoundSequences

end Papers.arxiv_2211_04637
