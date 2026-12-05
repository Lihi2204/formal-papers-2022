module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On the structure of weak
   solutions to the Riemann problem for degenerate nonlinear diffusion equation",
   arXiv:2210.16546v1, https://arxiv.org/abs/2210.16546. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16546.EntropyCompactness
public import Mathlib.Analysis.Convex.Deriv

/-!
# Strict Convexity of the Phase Entropy and Uniqueness of Phase Transitions

This module formalizes Lemma 2, positive definiteness of the scaled Hessian
matrix $Q = (F(x) - F(y))^2 D^2 P(x, y)$ via Cauchy's Mean Value Theorem, strict convexity of
$P(x, y) = -\ln(F(x) - F(y))$ on the half-plane $x > y$, strict convexity of the discrete phase
entropy $E(\bar\xi)$ on $\Omega$, and the uniqueness of the global entropy minimizer and solution
to the nonlinear flux-balance system from Evgeny Yu. Panov, *On the structure of
weak solutions to the Riemann problem for degenerate nonlinear diffusion equation*
(`arXiv:2210.16546v1`).

## Main declarations

* `Papers.arxiv_2210_16546.upperHalfPlane` and `Papers.arxiv_2210_16546.logErfDiff`: the
  half-plane $\{(x, y) \in \mathbb{R}^2 \mid x > y\}$ and the function
  $P(x, y) = -\ln(F(x) - F(y))$.
* `Papers.arxiv_2210_16546.hessianScaledQ11`, `Papers.arxiv_2210_16546.hessianScaledQ22`,
  `Papers.arxiv_2210_16546.hessianScaledQ12`,
  `Papers.arxiv_2210_16546.exists_cauchy_mean_value_heatError`, and
  `Papers.arxiv_2210_16546.hessianScaledQuadraticForm_pos`: components and positive definiteness
  of the scaled Hessian matrix $Q = (F(x) - F(y))^2 D^2 P(x, y)$.
* `Papers.arxiv_2210_16546.strictConvexOn_logErfDiff`: Lemma 2, proving that
  $P(x, y) = -\ln(F(x) - F(y))$ is strictly convex in the half-plane $x > y$.
* `Papers.arxiv_2210_16546.strictConvexOn_phaseEntropy`: strict convexity of the phase entropy
  $E(\bar\xi)$ on $\Omega$.
* `Papers.arxiv_2210_16546.existsUnique_isMinOn_phaseEntropy` and
  `Papers.arxiv_2210_16546.existsUnique_nondegenerateFluxBalance`: existence and uniqueness of
  the global minimum of $E(\bar\xi)$ on $\Omega$ and of the solution to system `\label{4}`.

## Source correspondence

* `\label{lem2}` (`main.tex`, lines 100–132): strict convexity of
  $P(x, y) = -\ln(F(x) - F(y))$ on $\{x > y\}$, strict convexity of $E(\bar\xi)$, and uniqueness
  of the solution to `\label{4}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_16546

open MeasureTheory Filter Set Real TauCeti.Real
open scoped Topology BigOperators

/-! ### Lemma 2: Strict convexity of $P(x, y) = -\ln(F(x) - F(y))$ and uniqueness of minimum -/

/-- The open half-plane $\{(x, y) \in \mathbb{R}^2 \mid x > y\}$ on which $P(x, y)$ is defined in
Lemma 2 (`main.tex`, line 103). -/
def upperHalfPlane : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 < p.1}

theorem upperHalfPlane_def : upperHalfPlane = {p : ℝ × ℝ | p.2 < p.1} := by rfl

@[simp]
theorem mem_upperHalfPlane_iff {p : ℝ × ℝ} :
    p ∈ upperHalfPlane ↔ p.2 < p.1 := Iff.rfl

theorem convex_upperHalfPlane : Convex ℝ upperHalfPlane := by
  intro p hp q hq a b ha hb hab
  rw [mem_upperHalfPlane_iff] at hp hq ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb' : b = 1 := by linarith
    subst hb'
    linarith
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · have ha'' : a = 1 := by linarith
      subst ha''
      linarith
    · nlinarith

/-- The logarithmic increment function $P(x, y) = -\ln(F(x) - F(y))$ from Lemma 2 (`\label{lem2}`,
`main.tex`, line 103). -/
def logErfDiff (p : ℝ × ℝ) : ℝ :=
  -Real.log (heatError p.1 - heatError p.2)

theorem logErfDiff_def (p : ℝ × ℝ) :
    logErfDiff p = -Real.log (heatError p.1 - heatError p.2) := by rfl

/-- The $(1, 1)$-component $Q_{11} = (F'(x))^2 - F''(x)(F(x) - F(y))$ of the scaled Hessian matrix
$Q = (F(x) - F(y))^2 D^2 P(x, y)$ (`main.tex`, line 115). -/
def hessianScaledQ11 (x y : ℝ) : ℝ :=
  (deriv heatError x) ^ 2 - deriv (deriv heatError) x * (heatError x - heatError y)

/-- The $(2, 2)$-component $Q_{22} = (F'(y))^2 - F''(y)(F(y) - F(x))$ of the scaled Hessian matrix
$Q = (F(x) - F(y))^2 D^2 P(x, y)$ (`main.tex`, line 115). -/
def hessianScaledQ22 (x y : ℝ) : ℝ :=
  (deriv heatError y) ^ 2 - deriv (deriv heatError) y * (heatError y - heatError x)

/-- The off-diagonal component $Q_{12} = Q_{21} = -F'(x) F'(y)$ of the scaled Hessian matrix
$Q = (F(x) - F(y))^2 D^2 P(x, y)$ (`main.tex`, line 115). -/
def hessianScaledQ12 (x y : ℝ) : ℝ :=
  -(deriv heatError x * deriv heatError y)

/-- Rewritten form of $Q_{11}$ using $F''(x) = -(x / 2) F'(x)$ (`main.tex`, line 119). -/
theorem hessianScaledQ11_eq (x y : ℝ) :
    hessianScaledQ11 x y =
      deriv heatError x *
        (x / 2 * (heatError x - heatError y) + (deriv heatError x - deriv heatError y)) +
        deriv heatError x * deriv heatError y := by
  rw [hessianScaledQ11, deriv2_heatError]
  ring

/-- Rewritten form of $Q_{22}$ using $F''(y) = -(y / 2) F'(y)$ (`main.tex`, line 120). -/
theorem hessianScaledQ22_eq (x y : ℝ) :
    hessianScaledQ22 x y =
      deriv heatError y *
        (y / 2 * (heatError y - heatError x) + (deriv heatError y - deriv heatError x)) +
        deriv heatError x * deriv heatError y := by
  rw [hessianScaledQ22, deriv2_heatError]
  ring

/-- Cauchy's Mean Value Theorem applied to $F'$ and $F$ on $[y, x]$ (`main.tex`, lines 122–125):
for $y < x$, there exists $z \in (y, x)$ such that
$$\frac{F'(x) - F'(y)}{F(x) - F(y)} = \frac{F''(z)}{F'(z)} = -\frac{z}{2}.$$ -/
theorem exists_cauchy_mean_value_heatError {x y : ℝ} (hyx : y < x) :
    ∃ z ∈ Ioo y x,
      deriv heatError x - deriv heatError y = -(z / 2) * (heatError x - heatError y) := by
  have hf_cont : ContinuousOn heatError (Icc y x) :=
    continuous_heatError.continuousOn
  have hg_diff : Differentiable ℝ (deriv heatError) :=
    fun z => (hasDerivAt_deriv_heatError z).differentiableAt
  have hg_cont : ContinuousOn (deriv heatError) (Icc y x) :=
    hg_diff.continuous.continuousOn
  have hf_deriv : ∀ z ∈ Ioo y x, HasDerivAt heatError (deriv heatError z) z :=
    fun z _ => (hasDerivAt_heatError z).congr_deriv (deriv_heatError z).symm
  have hg_deriv : ∀ z ∈ Ioo y x,
      HasDerivAt (deriv heatError) (-(z / 2) * deriv heatError z) z :=
    fun z _ => hasDerivAt_deriv_heatError z
  obtain ⟨z, hz, hratio⟩ :=
    exists_ratio_hasDerivAt_eq_ratio_slope heatError (deriv heatError) hyx
      hf_cont hf_deriv (deriv heatError) (fun z => -(z / 2) * deriv heatError z)
      hg_cont hg_deriv
  refine ⟨z, hz, ?_⟩
  have hpos : deriv heatError z ≠ 0 := deriv_heatError_ne_zero z
  apply mul_right_cancel₀ hpos
  linarith

/-- Positive definiteness of the scaled Hessian matrix $Q = R_1 + F'(x) F'(y) R_2$ for $x > y$
(`main.tex`, lines 127–131). -/
theorem hessianScaledQuadraticForm_pos {x y : ℝ} (hyx : y < x)
    {v : ℝ × ℝ} (hv : v ≠ 0) :
    0 < hessianScaledQ11 x y * v.1 ^ 2 +
      2 * hessianScaledQ12 x y * v.1 * v.2 +
      hessianScaledQ22 x y * v.2 ^ 2 := by
  obtain ⟨z, ⟨hyz, hzx⟩, hcmv⟩ := exists_cauchy_mean_value_heatError hyx
  have hQ11 : hessianScaledQ11 x y =
      deriv heatError x * (heatError x - heatError y) * ((x - z) / 2) +
        deriv heatError x * deriv heatError y := by
    rw [hessianScaledQ11_eq, hcmv]
    ring
  have hQ22 : hessianScaledQ22 x y =
      deriv heatError y * (heatError x - heatError y) * ((z - y) / 2) +
        deriv heatError x * deriv heatError y := by
    have hcmv' : deriv heatError y - deriv heatError x = (z / 2) * (heatError x - heatError y) := by
      linarith
    rw [hessianScaledQ22_eq, hcmv']
    ring
  have hdecomp :
      hessianScaledQ11 x y * v.1 ^ 2 +
        2 * hessianScaledQ12 x y * v.1 * v.2 +
        hessianScaledQ22 x y * v.2 ^ 2 =
      deriv heatError x * (heatError x - heatError y) * ((x - z) / 2) * v.1 ^ 2 +
        deriv heatError y * (heatError x - heatError y) * ((z - y) / 2) * v.2 ^ 2 +
        deriv heatError x * deriv heatError y * (v.1 - v.2) ^ 2 := by
    rw [hQ11, hQ22, hessianScaledQ12]
    ring
  rw [hdecomp]
  have hd1 : 0 < deriv heatError x * (heatError x - heatError y) * ((x - z) / 2) :=
    mul_pos (mul_pos (deriv_heatError_pos x) (heatError_sub_pos hyx))
      (div_pos (sub_pos.2 hzx) two_pos)
  have hd2 : 0 < deriv heatError y * (heatError x - heatError y) * ((z - y) / 2) :=
    mul_pos (mul_pos (deriv_heatError_pos y) (heatError_sub_pos hyx))
      (div_pos (sub_pos.2 hyz) two_pos)
  have hd3 : 0 ≤ deriv heatError x * deriv heatError y * (v.1 - v.2) ^ 2 :=
    mul_nonneg (mul_pos (deriv_heatError_pos x) (deriv_heatError_pos y)).le (sq_nonneg _)
  by_cases hv1 : v.1 = 0
  · have hv2 : v.2 ≠ 0 := fun h => hv (Prod.ext hv1 h)
    have hpos2 : 0 < deriv heatError y * (heatError x - heatError y) * ((z - y) / 2) * v.2 ^ 2 :=
      mul_pos hd2 (sq_pos_of_ne_zero hv2)
    have hnonneg1 : 0 ≤ deriv heatError x * (heatError x - heatError y) * ((x - z) / 2) * v.1 ^ 2 :=
      mul_nonneg hd1.le (sq_nonneg _)
    linarith
  · have hpos1 : 0 < deriv heatError x * (heatError x - heatError y) * ((x - z) / 2) * v.1 ^ 2 :=
      mul_pos hd1 (sq_pos_of_ne_zero hv1)
    have hnonneg2 : 0 ≤ deriv heatError y * (heatError x - heatError y) * ((z - y) / 2) * v.2 ^ 2 :=
      mul_nonneg hd2.le (sq_nonneg _)
    linarith

/-- Second derivative along an affine line $t \mapsto p + t v$ of $P(x, y) = -\ln(F(x) - F(y))$. -/
private theorem hasDerivAt2_logErfDiff_line (p v : ℝ × ℝ) {t : ℝ}
    (ht : p.2 + t * v.2 < p.1 + t * v.1) :
    let φ : ℝ → ℝ := fun s => logErfDiff (p.1 + s * v.1, p.2 + s * v.2)
    let x := p.1 + t * v.1
    let y := p.2 + t * v.2
    deriv (deriv φ) t =
      (hessianScaledQ11 x y * v.1 ^ 2 +
        2 * hessianScaledQ12 x y * v.1 * v.2 +
        hessianScaledQ22 x y * v.2 ^ 2) /
        (heatError x - heatError y) ^ 2 := by
  intro φ x y
  let g : ℝ → ℝ := fun s => heatError (p.1 + s * v.1) - heatError (p.2 + s * v.2)
  let g' : ℝ → ℝ := fun s =>
    deriv heatError (p.1 + s * v.1) * v.1 - deriv heatError (p.2 + s * v.2) * v.2
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have hlin1 : HasDerivAt (fun r : ℝ => p.1 + r * v.1) v.1 s := by
      simpa using ((hasDerivAt_id s).mul_const v.1).const_add p.1
    have hlin2 : HasDerivAt (fun r : ℝ => p.2 + r * v.2) v.2 s := by
      simpa using ((hasDerivAt_id s).mul_const v.2).const_add p.2
    have h1 := ((hasDerivAt_heatError (p.1 + s * v.1)).congr_deriv
      (deriv_heatError _).symm).comp s hlin1
    have h2 := ((hasDerivAt_heatError (p.2 + s * v.2)).congr_deriv
      (deriv_heatError _).symm).comp s hlin2
    exact h1.sub h2
  have hg'_deriv : HasDerivAt g'
      (deriv (deriv heatError) x * v.1 ^ 2 - deriv (deriv heatError) y * v.2 ^ 2) t := by
    have hlin1 : HasDerivAt (fun r : ℝ => p.1 + r * v.1) v.1 t := by
      simpa using ((hasDerivAt_id t).mul_const v.1).const_add p.1
    have hlin2 : HasDerivAt (fun r : ℝ => p.2 + r * v.2) v.2 t := by
      simpa using ((hasDerivAt_id t).mul_const v.2).const_add p.2
    have h1 := ((hasDerivAt_deriv_heatError x).comp t hlin1).mul_const v.1
    have h2 := ((hasDerivAt_deriv_heatError y).comp t hlin2).mul_const v.2
    have hsub : HasDerivAt g'
        ((-(x / 2) * deriv heatError x) * v.1 * v.1 -
          (-(y / 2) * deriv heatError y) * v.2 * v.2) t := h1.sub h2
    refine hsub.congr_deriv ?_
    rw [deriv2_heatError x, deriv2_heatError y]
    ring
  have hopen : IsOpen {s : ℝ | p.2 + s * v.2 < p.1 + s * v.1} :=
    isOpen_lt (continuous_const.add (continuous_id.mul continuous_const))
      (continuous_const.add (continuous_id.mul continuous_const))
  have hφ_deriv_on : ∀ s ∈ {s : ℝ | p.2 + s * v.2 < p.1 + s * v.1},
      HasDerivAt φ (-g' s / g s) s := by
    intro s hs
    have hlog := (hg_deriv s).log (heatError_sub_pos hs).ne'
    exact hlog.neg.congr_deriv (neg_div _ _).symm
  have hderiv_eq : deriv φ =ᶠ[𝓝 t] fun s => -g' s / g s := by
    filter_upwards [hopen.mem_nhds ht] with s hs
    exact (hφ_deriv_on s hs).deriv
  have hφ'' : HasDerivAt (fun s => -g' s / g s)
      ((-((deriv (deriv heatError) x * v.1 ^ 2 - deriv (deriv heatError) y * v.2 ^ 2)) * g t -
        (-g' t) * g' t) / (g t) ^ 2) t :=
    (hg'_deriv.neg).div (hg_deriv t) (heatError_sub_pos ht).ne'
  rw [(hφ''.congr_of_eventuallyEq hderiv_eq).deriv]
  dsimp [g, g', x, y]
  rw [hessianScaledQ11, hessianScaledQ12, hessianScaledQ22]
  ring

/-- **Lemma 2** (`\label{lem2}`, `main.tex`, lines 102–132): the function
$P(x, y) = -\ln(F(x) - F(y))$ is strictly convex in the half-plane $x > y$. -/
theorem strictConvexOn_logErfDiff : StrictConvexOn ℝ upperHalfPlane logErfDiff := by
  refine ⟨convex_upperHalfPlane, fun p hp q hq hpq a b ha hb hab => ?_⟩
  let v : ℝ × ℝ := (q.1 - p.1, q.2 - p.2)
  have hv : v ≠ 0 := by
    intro h
    apply hpq
    have h1 : q.1 - p.1 = 0 := congrArg Prod.fst h
    have h2 : q.2 - p.2 = 0 := congrArg Prod.snd h
    ext <;> linarith
  let φ : ℝ → ℝ := fun s => logErfDiff (p.1 + s * v.1, p.2 + s * v.2)
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, p.2 + s * v.2 < p.1 + s * v.1 := by
    intro s hs
    have hp' : p.2 < p.1 := mem_upperHalfPlane_iff.1 hp
    have hq' : q.2 < q.1 := mem_upperHalfPlane_iff.1 hq
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    dsimp [v]
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · linarith
    · have h1 : (1 - s) * p.2 ≤ (1 - s) * p.1 :=
        mul_le_mul_of_nonneg_left hp'.le (sub_nonneg.2 hs1)
      have h2 : s * q.2 < s * q.1 := mul_lt_mul_of_pos_left hq' hs_pos
      linarith
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
    intro s hs
    have hdiff : ContinuousAt (fun r : ℝ =>
        heatError (p.1 + r * v.1) - heatError (p.2 + r * v.2)) s := by fun_prop
    exact (hdiff.log (heatError_sub_pos (hseg s hs)).ne').neg.continuousWithinAt
  have hφ_strict : StrictConvexOn ℝ (Icc (0 : ℝ) 1) φ := by
    refine strictConvexOn_of_deriv2_pos' (convex_Icc 0 1) hφ_cont fun s hs => ?_
    change 0 < deriv (deriv φ) s
    rw [hasDerivAt2_logErfDiff_line p v (hseg s hs)]
    exact div_pos (hessianScaledQuadraticForm_pos (hseg s hs) hv)
      (sq_pos_of_pos (heatError_sub_pos (hseg s hs)))
  have h01 : (0 : ℝ) ≠ 1 := zero_ne_one
  have h_strict_ineq := hφ_strict.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    h01 ha hb hab
  have ha_eq : a = 1 - b := by linarith
  have hcomb : (p.1 + (a • (0 : ℝ) + b • (1 : ℝ)) * v.1,
      p.2 + (a • (0 : ℝ) + b • (1 : ℝ)) * v.2) = a • p + b • q := by
    ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, v, ha_eq] <;>
      ring
  have h0 : (p.1 + (0 : ℝ) * v.1, p.2 + (0 : ℝ) * v.2) = p := by ext <;> simp
  have h1 : (p.1 + (1 : ℝ) * v.1, p.2 + (1 : ℝ) * v.2) = q := by ext <;> simp [v]
  dsimp only [φ] at h_strict_ineq
  rw [hcomb, h0, h1] at h_strict_ineq
  exact h_strict_ineq

/-- Convexity of $P(x, y) = -\ln(F(x) - F(y))$ on the half-plane $x > y$. -/
theorem convexOn_logErfDiff : ConvexOn ℝ upperHalfPlane logErfDiff :=
  strictConvexOn_logErfDiff.convexOn

/-- Positivity of $F'(x) + (x / 2) F(x) > 0$ for all $x \in \mathbb{R}$, ensuring strict convexity
of the boundary terms $-\ln F(x)$ and $-\ln(1 - F(y))$. -/
theorem deriv_heatError_add_half_mul_heatError_pos (x : ℝ) :
    0 < deriv heatError x + x / 2 * heatError x := by
  let y := min (x - 1) (-1)
  have hyx : y < x := (min_le_left _ _).trans_lt (sub_lt_self x zero_lt_one)
  obtain ⟨z, ⟨_, hzx⟩, hcmv⟩ := exists_cauchy_mean_value_heatError hyx
  let W : ℝ → ℝ := fun s => deriv heatError s + y / 2 * heatError s
  have hW_deriv : ∀ s : ℝ, HasDerivAt W (((y - s) / 2) * deriv heatError s) s := by
    intro s
    have h1 := hasDerivAt_deriv_heatError s
    have h2 := ((hasDerivAt_heatError s).congr_deriv (deriv_heatError s).symm).const_mul (y / 2)
    refine (h1.add h2).congr_deriv ?_
    ring
  have hW_lim : Tendsto W atBot (𝓝 0) := by
    have hquad : Tendsto (fun s : ℝ => -s ^ 2 / 4) atBot atBot := by
      have hsq : Tendsto (fun s : ℝ => s ^ 2) atBot atTop := by
        have hpow := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp
          tendsto_neg_atBot_atTop
        exact hpow.congr fun s => by simp
      exact Tendsto.atBot_div_const (by norm_num : (0 : ℝ) < 4)
        (tendsto_neg_atTop_atBot.comp hsq)
    have hderiv_lim : Tendsto (deriv heatError) atBot (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp hquad).const_mul (1 / (2 * √π))
      rw [mul_zero] at h
      exact h.congr fun s => (deriv_heatError s).symm
    have h := hderiv_lim.add (tendsto_heatError_atBot.const_mul (y / 2))
    have hzero : (0 : ℝ) + y / 2 * 0 = 0 := by ring
    rw [hzero] at h
    exact h
  have hW_mono : MonotoneOn W (Iic y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic y)
      (fun s _ => (hW_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hW_deriv s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Iic] at hs
    rw [(hW_deriv s).deriv]
    exact mul_nonneg (div_nonneg (sub_nonneg.2 (le_of_lt hs)) two_pos.le)
      (deriv_heatError_pos s).le
  have hWy_nonneg : 0 ≤ W y := by
    refine le_of_tendsto hW_lim ?_
    filter_upwards [eventually_le_atBot y] with s hs
    exact hW_mono hs self_mem_Iic hs
  have hdecomp :
      deriv heatError x + x / 2 * heatError x =
        ((x - z) / 2) * (heatError x - heatError y) +
          ((x - y) / 2) * heatError y + W y := by
    dsimp [W]
    linarith [hcmv]
  rw [hdecomp]
  have h1 : 0 < ((x - z) / 2) * (heatError x - heatError y) :=
    mul_pos (div_pos (sub_pos.2 hzx) two_pos) (heatError_sub_pos hyx)
  have h2 : 0 < ((x - y) / 2) * heatError y :=
    mul_pos (div_pos (sub_pos.2 hyx) two_pos) (heatError_pos y)
  linarith

/-- Strict convexity of the left-boundary function $x \mapsto -\ln F(x)$ on $\mathbb{R}$. -/
theorem strictConvexOn_neg_log_heatError :
    StrictConvexOn ℝ univ (fun x : ℝ => -Real.log (heatError x)) := by
  have hderiv1 : ∀ x : ℝ,
      HasDerivAt (fun s => -Real.log (heatError s)) (-deriv heatError x / heatError x) x := by
    intro x
    have h := ((hasDerivAt_heatError x).congr_deriv (deriv_heatError x).symm).log
      (heatError_pos x).ne'
    exact h.neg.congr_deriv (neg_div _ _).symm
  have hderiv2 : ∀ x : ℝ,
      HasDerivAt (deriv (fun s => -Real.log (heatError s)))
        ((deriv heatError x * (deriv heatError x + x / 2 * heatError x)) /
          (heatError x) ^ 2) x := by
    intro x
    have hcongr : deriv (fun s => -Real.log (heatError s)) =
        fun s => -(deriv heatError s / heatError s) := by
      ext s
      rw [(hderiv1 s).deriv, neg_div]
    rw [hcongr]
    have hq := ((hasDerivAt_deriv_heatError x).div
      ((hasDerivAt_heatError x).congr_deriv (deriv_heatError x).symm)
      (heatError_pos x).ne').neg
    refine hq.congr_deriv ?_
    ring
  refine strictConvexOn_of_deriv2_pos' convex_univ
    (fun x _ => (hderiv1 x).continuousAt.continuousWithinAt) fun x _ => ?_
  change 0 < deriv (deriv (fun s => -Real.log (heatError s))) x
  rw [(hderiv2 x).deriv]
  exact div_pos (mul_pos (deriv_heatError_pos x)
    (deriv_heatError_add_half_mul_heatError_pos x))
    (sq_pos_of_pos (heatError_pos x))

/-- Strict convexity of the right-boundary function $y \mapsto -\ln(1 - F(y))$ on $\mathbb{R}$. -/
theorem strictConvexOn_neg_log_one_sub_heatError :
    StrictConvexOn ℝ univ (fun y : ℝ => -Real.log (1 - heatError y)) := by
  have hEq : (fun y : ℝ => -Real.log (1 - heatError y)) =
      fun y : ℝ => -Real.log (heatError (-y)) := by
    ext y
    rw [heatError_neg]
  rw [hEq]
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hneg : -x ≠ -y := neg_inj.not.2 hxy
  have h := strictConvexOn_neg_log_heatError.2 trivial trivial hneg ha hb hab
  have hlin : -(a • x + b • y) = a • (-x) + b • (-y) := by
    simp only [smul_eq_mul]
    ring
  dsimp only at h ⊢
  rw [hlin]
  exact h

/-- Each summand `phaseEntropyTerm u a · k` of the entropy is convex on $\Omega$. -/
theorem convexOn_phaseEntropyTerm {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : StrictMono u)
    {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k) (k : Fin (n + 1)) :
    ConvexOn ℝ (orderedPhaseDomain n) (fun ξ => phaseEntropyTerm u a ξ k) := by
  have hw : 0 ≤ (a k) ^ 2 * (u k.succ - u k.castSucc) :=
    mul_nonneg (sq_nonneg _) (sub_pos.2 (hu Fin.castSucc_lt_succ)).le
  have hform : (fun ξ : Fin n → ℝ => phaseEntropyTerm u a ξ k) =
      fun ξ => ((a k) ^ 2 * (u k.succ - u k.castSucc)) *
        (-Real.log (rightPhaseErf a ξ k - leftPhaseErf a ξ k)) := by
    ext ξ
    rw [phaseEntropyTerm_def]
    ring
  rw [hform]
  refine ConvexOn.smul hw ⟨convex_orderedPhaseDomain n, fun ξ hξ η hη t₁ t₂ ht₁ ht₂ ht => ?_⟩
  have hξ_mono : StrictMono ξ := mem_orderedPhaseDomain_iff.1 hξ
  have hη_mono : StrictMono η := mem_orderedPhaseDomain_iff.1 hη
  dsimp only
  rcases n with _ | m
  · have hk0 : k = 0 := Fin.ext (Nat.lt_one_iff.1 k.2)
    subst hk0
    have hlast0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [leftPhaseErf_zero, leftPhaseErf_zero, leftPhaseErf_zero,
      hlast0, rightPhaseErf_last, rightPhaseErf_last, rightPhaseErf_last]
    simp
  · induction k using Fin.cases with
    | zero =>
      rw [leftPhaseErf_zero, leftPhaseErf_zero, leftPhaseErf_zero,
        sub_zero, sub_zero, sub_zero]
      have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      rw [h0, rightPhaseErf_castSucc, rightPhaseErf_castSucc, rightPhaseErf_castSucc]
      have h := strictConvexOn_neg_log_heatError.convexOn.2 trivial trivial ht₁ ht₂ ht
        (x := ξ 0 / a (0 : Fin (m + 1)).castSucc)
        (y := η 0 / a (0 : Fin (m + 1)).castSucc)
      have hlin : (t₁ • ξ + t₂ • η) 0 / a (0 : Fin (m + 1)).castSucc =
          t₁ • (ξ 0 / a (0 : Fin (m + 1)).castSucc) +
            t₂ • (η 0 / a (0 : Fin (m + 1)).castSucc) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      dsimp only at h
      rw [hlin]
      exact h
    | succ i =>
      rw [leftPhaseErf_succ, leftPhaseErf_succ, leftPhaseErf_succ]
      induction i using Fin.lastCases with
      | last =>
        have hlast : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
        rw [hlast, rightPhaseErf_last, rightPhaseErf_last, rightPhaseErf_last]
        have h := strictConvexOn_neg_log_one_sub_heatError.convexOn.2 trivial trivial ht₁ ht₂ ht
          (x := ξ (Fin.last m) / a (Fin.last (m + 1)))
          (y := η (Fin.last m) / a (Fin.last (m + 1)))
        have hlin : (t₁ • ξ + t₂ • η) (Fin.last m) / a (Fin.last (m + 1)) =
            t₁ • (ξ (Fin.last m) / a (Fin.last (m + 1))) +
              t₂ • (η (Fin.last m) / a (Fin.last (m + 1))) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        dsimp only at h
        rw [hlin]
        exact h
      | cast j =>
        let k' : Fin (m + 2) := j.castSucc.succ
        have hcast : j.castSucc.succ = j.succ.castSucc := by ext; simp
        rw [hcast, rightPhaseErf_castSucc, rightPhaseErf_castSucc, rightPhaseErf_castSucc,
          ← hcast]
        have hp : (ξ j.succ / a k', ξ j.castSucc / a k') ∈ upperHalfPlane :=
          div_lt_div_of_pos_right (hξ_mono Fin.castSucc_lt_succ) (ha k')
        have hq : (η j.succ / a k', η j.castSucc / a k') ∈ upperHalfPlane :=
          div_lt_div_of_pos_right (hη_mono Fin.castSucc_lt_succ) (ha k')
        have h := convexOn_logErfDiff.2 hp hq ht₁ ht₂ ht
        have hlin1 : (t₁ • ξ + t₂ • η) j.succ / a k' =
            t₁ * (ξ j.succ / a k') + t₂ * (η j.succ / a k') := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hlin2 : (t₁ • ξ + t₂ • η) j.castSucc / a k' =
            t₁ * (ξ j.castSucc / a k') + t₂ * (η j.castSucc / a k') := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        dsimp only [logErfDiff] at h
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at h
        rw [hlin1, hlin2]
        exact h

/-- When $\xi_i \neq \eta_i$, the $i.\mathrm{castSucc}$-th entropy summand is strictly convex along
the segment between $\bar\xi$ and $\bar\eta$. -/
private theorem phaseEntropyTerm_castSucc_strict_ineq {n : ℕ} {u : Fin (n + 2) → ℝ}
    (hu : StrictMono u) {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k)
    {ξ η : Fin n → ℝ} (hξ : ξ ∈ orderedPhaseDomain n) (hη : η ∈ orderedPhaseDomain n)
    (i : Fin n) (hi : ξ i ≠ η i) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (ht : t₁ + t₂ = 1) :
    phaseEntropyTerm u a (t₁ • ξ + t₂ • η) i.castSucc <
      t₁ * phaseEntropyTerm u a ξ i.castSucc + t₂ * phaseEntropyTerm u a η i.castSucc := by
  have hξ_mono : StrictMono ξ := mem_orderedPhaseDomain_iff.1 hξ
  have hη_mono : StrictMono η := mem_orderedPhaseDomain_iff.1 hη
  let k : Fin (n + 1) := i.castSucc
  have hw : 0 < (a k) ^ 2 * (u k.succ - u k.castSucc) :=
    mul_pos (sq_pos_of_pos (ha k)) (sub_pos.2 (hu Fin.castSucc_lt_succ))
  have hne_div : ξ i / a k ≠ η i / a k :=
    fun h => hi ((div_left_inj₀ (ha k).ne').1 h)
  have hlog_lt :
      -Real.log (rightPhaseErf a (t₁ • ξ + t₂ • η) k - leftPhaseErf a (t₁ • ξ + t₂ • η) k) <
        t₁ * (-Real.log (rightPhaseErf a ξ k - leftPhaseErf a ξ k)) +
          t₂ * (-Real.log (rightPhaseErf a η k - leftPhaseErf a η k)) := by
    dsimp only [k]
    rw [rightPhaseErf_castSucc, rightPhaseErf_castSucc, rightPhaseErf_castSucc]
    rcases n with _ | m
    · exact i.elim0
    · induction i using Fin.cases with
      | zero =>
        have hk0 : (0 : Fin (m + 1)).castSucc = 0 := rfl
        rw [hk0, leftPhaseErf_zero, leftPhaseErf_zero, leftPhaseErf_zero,
          sub_zero, sub_zero, sub_zero]
        have hne0 : ξ 0 / a 0 ≠ η 0 / a 0 := hne_div
        have hlin : (t₁ • ξ + t₂ • η) 0 / a 0 = t₁ • (ξ 0 / a 0) + t₂ • (η 0 / a 0) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hlin]
        have h := strictConvexOn_neg_log_heatError.2 trivial trivial hne0 ht₁ ht₂ ht
        dsimp only at h
        simpa only [smul_eq_mul] using h
      | succ j =>
        have hk_eq : j.succ.castSucc = j.castSucc.succ := by
          ext
          simp
        rw [hk_eq, leftPhaseErf_succ, leftPhaseErf_succ, leftPhaseErf_succ, ← hk_eq]
        have hp : (ξ j.succ / a j.succ.castSucc, ξ j.castSucc / a j.succ.castSucc) ∈
            upperHalfPlane :=
          div_lt_div_of_pos_right (hξ_mono Fin.castSucc_lt_succ) (ha _)
        have hq : (η j.succ / a j.succ.castSucc, η j.castSucc / a j.succ.castSucc) ∈
            upperHalfPlane :=
          div_lt_div_of_pos_right (hη_mono Fin.castSucc_lt_succ) (ha _)
        have hpq : (ξ j.succ / a j.succ.castSucc, ξ j.castSucc / a j.succ.castSucc) ≠
            (η j.succ / a j.succ.castSucc, η j.castSucc / a j.succ.castSucc) :=
          fun h => hne_div (congrArg Prod.fst h)
        have h := strictConvexOn_logErfDiff.2 hp hq hpq ht₁ ht₂ ht
        have hlin1 : (t₁ • ξ + t₂ • η) j.succ / a j.succ.castSucc =
            t₁ * (ξ j.succ / a j.succ.castSucc) + t₂ * (η j.succ / a j.succ.castSucc) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hlin2 : (t₁ • ξ + t₂ • η) j.castSucc / a j.succ.castSucc =
            t₁ * (ξ j.castSucc / a j.succ.castSucc) + t₂ * (η j.castSucc / a j.succ.castSucc) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        dsimp only [logErfDiff] at h
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at h
        rw [hlin1, hlin2]
        exact h
  have hmul := mul_lt_mul_of_pos_left hlog_lt hw
  simp only [phaseEntropyTerm_def, k] at hmul ⊢
  linarith

/-- Strict convexity of the discrete phase entropy $E(\bar\xi)$ on the open convex domain $\Omega$
(`main.tex`, lines 100–101). -/
theorem strictConvexOn_phaseEntropy {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : StrictMono u)
    {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k) :
    StrictConvexOn ℝ (orderedPhaseDomain n) (phaseEntropy u a) := by
  refine ⟨convex_orderedPhaseDomain n, fun ξ hξ η hη hξη t₁ t₂ ht₁ ht₂ ht => ?_⟩
  have hex : ∃ i : Fin n, ξ i ≠ η i := by
    by_contra h
    push Not at h
    exact hξη (funext h)
  rcases hex with ⟨i, hi⟩
  simp only [smul_eq_mul]
  rw [phaseEntropy_def, phaseEntropy_def, phaseEntropy_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i.castSucc, Finset.mem_univ _, ?_⟩
  · simpa only [smul_eq_mul] using
      (convexOn_phaseEntropyTerm hu ha k).2 hξ hη ht₁.le ht₂.le ht
  · exact phaseEntropyTerm_castSucc_strict_ineq hu ha hξ hη i hi ht₁ ht₂ ht

/-- Every critical point $\bar\xi \in \Omega$ of $E$ (equivalently, every solution of `\label{4}`)
is a global minimizer of $E$ on $\Omega$. -/
theorem isMinOn_phaseEntropy_of_nondegenerateFluxBalance {n : ℕ} {u : Fin (n + 2) → ℝ}
    (hu : StrictMono u) {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k)
    {ξ₀ : Fin n → ℝ} (hξ₀ : ξ₀ ∈ orderedPhaseDomain n)
    (hflux : nondegenerateFluxBalance u a ξ₀) :
    IsMinOn (phaseEntropy u a) (orderedPhaseDomain n) ξ₀ := by
  intro ξ hξ
  change phaseEntropy u a ξ₀ ≤ phaseEntropy u a ξ
  by_cases hEq : ξ = ξ₀
  · subst hEq
    exact le_rfl
  · have hconv := (strictConvexOn_phaseEntropy hu ha).convexOn
    have hfderiv0 : fderiv ℝ (phaseEntropy u a) ξ₀ = 0 :=
      (fderiv_phaseEntropy_eq_zero_iff u ha hξ₀).2 hflux
    have hdir : HasDerivAt (fun t : ℝ => phaseEntropy u a (ξ₀ + t • (ξ - ξ₀))) 0 0 := by
      have hline : HasDerivAt (fun t : ℝ => ξ₀ + t • (ξ - ξ₀)) (ξ - ξ₀) (0 : ℝ) := by
        have h1 : HasDerivAt (fun t : ℝ => t • (ξ - ξ₀)) ((1 : ℝ) • (ξ - ξ₀)) (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).smul_const (ξ - ξ₀)
        rw [one_smul] at h1
        exact h1.const_add ξ₀
      have hpt : ξ₀ + (0 : ℝ) • (ξ - ξ₀) = ξ₀ := by simp
      have hE : HasFDerivAt (phaseEntropy u a)
          (0 : (Fin n → ℝ) →L[ℝ] ℝ) (ξ₀ + (0 : ℝ) • (ξ - ξ₀)) := by
        rw [hpt, ← hfderiv0]
        exact (hasFDerivAt_phaseEntropy u ha hξ₀).congr_fderiv
          (hasFDerivAt_phaseEntropy u ha hξ₀).fderiv.symm
      have hcomp := hE.comp_hasDerivAt (0 : ℝ) hline
      exact hcomp.congr_deriv (zero_apply _)
    have hslope : ∀ t ∈ Ioo (0 : ℝ) 1,
        (phaseEntropy u a (ξ₀ + t • (ξ - ξ₀)) - phaseEntropy u a ξ₀) / t ≤
          phaseEntropy u a ξ - phaseEntropy u a ξ₀ := by
      intro t ht
      have hcomb : (1 - t) • ξ₀ + t • ξ = ξ₀ + t • (ξ - ξ₀) := by
        ext j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hineq := hconv.2 hξ₀ hξ (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      rw [hcomb] at hineq
      simp only [smul_eq_mul] at hineq
      rw [div_le_iff₀ ht.1]
      linarith
    have hlim : Tendsto
        (fun t : ℝ => (phaseEntropy u a (ξ₀ + t • (ξ - ξ₀)) - phaseEntropy u a ξ₀) / t)
        (𝓝[>] 0) (𝓝 0) := by
      have h := hdir.tendsto_slope_zero_right
      simpa [smul_eq_mul, div_eq_inv_mul] using h
    have hle : 0 ≤ phaseEntropy u a ξ - phaseEntropy u a ξ₀ := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact hslope t ht
    linarith

/-- Uniqueness of the global minimizer of $E(\bar\xi)$ on $\Omega$: there exists a unique
$\bar\xi_0 \in \Omega$ minimizing $E(\bar\xi)$ on $\Omega$ (`main.tex`, lines 98–101). -/
theorem existsUnique_isMinOn_phaseEntropy {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : StrictMono u)
    {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k) :
    ∃! ξ₀, ξ₀ ∈ orderedPhaseDomain n ∧
      IsMinOn (phaseEntropy u a) (orderedPhaseDomain n) ξ₀ := by
  obtain ⟨ξ₀, hξ₀, hmin₀⟩ := exists_isMinOn_phaseEntropy hu ha
  refine ⟨ξ₀, ⟨hξ₀, hmin₀⟩, fun ξ ⟨hξ, hmin⟩ => ?_⟩
  by_contra hne
  have h1 : phaseEntropy u a ξ ≤ phaseEntropy u a ξ₀ := hmin hξ₀
  have h2 : phaseEntropy u a ξ₀ ≤ phaseEntropy u a ξ := hmin₀ hξ
  have hEq : phaseEntropy u a ξ = phaseEntropy u a ξ₀ := le_antisymm h1 h2
  have hmid_mem : (1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • ξ₀ ∈ orderedPhaseDomain n :=
    (convex_orderedPhaseDomain n) hξ hξ₀ (by positivity) (by positivity) (by ring)
  have hlt := (strictConvexOn_phaseEntropy hu ha).2 hξ hξ₀ hne
    (by positivity : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < 1 / 2) (by ring)
  have hge : phaseEntropy u a ξ₀ ≤ phaseEntropy u a ((1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • ξ₀) :=
    hmin₀ hmid_mem
  simp only [smul_eq_mul, hEq] at hlt
  linarith

/-- Existence and uniqueness of the solution $\bar\xi_0 \in \Omega$ to the nonlinear flux-balance
system `\label{4}` (`main.tex`, lines 98–101). -/
theorem existsUnique_nondegenerateFluxBalance {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : StrictMono u)
    {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k) :
    ∃! ξ₀, ξ₀ ∈ orderedPhaseDomain n ∧ nondegenerateFluxBalance u a ξ₀ := by
  obtain ⟨ξ₀, ⟨hξ₀, hmin₀⟩, hunique⟩ := existsUnique_isMinOn_phaseEntropy hu ha
  refine ⟨ξ₀, ⟨hξ₀, nondegenerateFluxBalance_of_isMinOn_phaseEntropy u ha hξ₀ hmin₀⟩,
    fun ξ ⟨hξ, hflux⟩ =>
      hunique ξ ⟨hξ, isMinOn_phaseEntropy_of_nondegenerateFluxBalance hu ha hξ hflux⟩⟩

end Papers.arxiv_2210_16546

end
