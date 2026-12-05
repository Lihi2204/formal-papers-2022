module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.BoundaryRegularity
public import Papers.arxiv_2210_17413.HomogeneousAsymptotics
public import Papers.arxiv_2210_17413.ParticularAsymptotics
public import Papers.arxiv_2210_17413.ParticularSolutionPDE

/-!
# Full Timelike Asymptotics and Inverse-Scattering Reconstruction

Combines the particular and homogeneous ultrahyperbolic solutions into the main timelike asymptotic
theorem, antipodal amplitude identities,
asymptotic coefficient and solution uniqueness, and the inverse-scattering existence and uniqueness
theorem of M. N. Demchenko, *Asymptotic properties of solutions to a certain
ultrahyperbolic equation* (`arXiv:2210.17413`, lines 218–266 and 970–988), under standard Lean
axioms.

## Main declarations

- `timelikeShellPointPlus_mem_massShell`, `timelikeShellPointMinus_mem_massShell`,
  `norm_snd_eq_sqrt_of_mem_massShell`, `timelikeShellPointPlus_inv_of_mem_massShell`,
  `timelikeShellPointMinus_inv_of_mem_massShell`: diffeomorphism between $B^d \times S^{n-1}$ and
  the mass shell $\Sigma_m$.
- `contDiff_ultrahyperbolicSolution`, `ultrahyperbolicOp_ultrahyperbolicSolution`,
  `ultrahyperbolicSolution_timelike_asymp`, `theorem_one_timelike_asymp`: Theorem 1.
- `asymptoticCoeffPlus_antipodal_homog`, `asymptoticCoeffMinus_antipodal_homog`,
  `asymptoticCoeffPlus_antipodal_part`, `asymptoticCoeffMinus_antipodal_part`: antipodal relations.
- `hasTimelikeAsymptotics_unique_coeffs`, `eqOn_massShell_of_asymptoticCoeffPlus_eq`,
  `eqOn_massShell_of_asymptoticCoeffMinus_eq`,
  `ultrahyperbolicSolution_unique_of_asymptoticCoeffPlus`,
  `ultrahyperbolicSolution_unique_of_asymptoticCoeffMinus`: amplitude and solution uniqueness.
- `asymptoticCoeffPlus_densityFromAsympPlus`, `asymptoticCoeffMinus_densityFromAsympMinus`,
  `theorem_two_exist_unique_of_plus`, `theorem_two_exist_unique_of_minus`: Theorem 2.
- `exists_nonvacuous_timelike_asymptotics_and_scattering`: joint intended-domain non-vacuity
  witnesses for Theorems 1 and 2 (both inhomogeneous and purely homogeneous nonzero solutions).

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 218–266 and 970–988.

## Formalization notes

None in the results below; see `Papers/arxiv_2210_17413/README.md` under
`## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2210_17413

open Asymptotics Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace SchwartzMap

section MassShellParameterization

/-- For $(\theta, w) \in B^d \times S^{n-1}$, the forward timelike asymptotic evaluation point
$(-\frac{m}{\sqrt{1-\|\theta\|^2}}\theta, -\frac{m}{\sqrt{1-\|\theta\|^2}}w)$ lies on $\Sigma_m$. -/
lemma timelikeShellPointPlus_mem_massShell {d n : ℕ} (m : ℝ) {θ : SpaceVec d}
    (hθ : ‖θ‖ < 1) (w : sphere (0 : TimeVec n) 1) :
    ((-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ,
      (-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n)) ∈ massShell d n m := by
  rw [mem_massShell_iff]
  have h1 : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, mul_pow, sq_abs,
    div_pow, Real.sq_sqrt h1.le]
  field_simp [h1.ne']; ring

/-- For $(\theta, w) \in B^d \times S^{n-1}$, the backward timelike asymptotic evaluation point
$(\frac{m}{\sqrt{1-\|\theta\|^2}}\theta, \frac{m}{\sqrt{1-\|\theta\|^2}}w)$ lies on $\Sigma_m$. -/
lemma timelikeShellPointMinus_mem_massShell {d n : ℕ} (m : ℝ) {θ : SpaceVec d}
    (hθ : ‖θ‖ < 1) (w : sphere (0 : TimeVec n) 1) :
    ((m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ,
      (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n)) ∈ massShell d n m := by
  rw [mem_massShell_iff]
  have h1 : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, mul_pow, sq_abs,
    div_pow, Real.sq_sqrt h1.le]
  field_simp [h1.ne']; ring

/-- On the mass shell $\Sigma_m$, $\|\tau\| = \sqrt{\|\xi\|^2 + m^2}$. -/
lemma norm_snd_eq_sqrt_of_mem_massShell {d n : ℕ} {m : ℝ} {q : SpacetimeVec d n}
    (hq : q ∈ massShell d n m) : ‖q.2‖ = Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) := by
  rw [mem_massShell_iff] at hq
  rw [show ‖q.1‖ ^ 2 + m ^ 2 = ‖q.2‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]

/-- For $m > 0$ and $(\xi, \tau) \in \Sigma_m$, the temporal norm $\|\tau\|$ is strictly
positive. -/
lemma norm_snd_pos_of_mem_massShell {d n : ℕ} {m : ℝ} (hm : 0 < m) {q : SpacetimeVec d n}
    (hq : q ∈ massShell d n m) : 0 < ‖q.2‖ := by
  rw [norm_snd_eq_sqrt_of_mem_massShell hq]; exact Real.sqrt_pos.mpr (by positivity)

/-- For $m > 0$ and $(\xi, \tau) \in \Sigma_m$, $-\xi / \|\tau\|$ lies in the unit ball $B^d$. -/
lemma norm_neg_inv_smul_lt_one_of_mem_massShell {d n : ℕ} {m : ℝ} (hm : 0 < m)
    {q : SpacetimeVec d n} (hq : q ∈ massShell d n m) : ‖(-‖q.2‖⁻¹) • q.1‖ < 1 := by
  have h2 := norm_snd_eq_sqrt_of_mem_massShell hq
  have h2pos := norm_snd_pos_of_mem_massShell hm hq
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr h2pos), inv_mul_eq_div,
    div_lt_one h2pos, h2]
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_pos_of_pos hm])

/-- For $m > 0$ and $(\xi, \tau) \in \Sigma_m$, $\xi / \|\tau\|$ lies in the unit ball $B^d$. -/
lemma norm_inv_smul_lt_one_of_mem_massShell {d n : ℕ} {m : ℝ} (hm : 0 < m)
    {q : SpacetimeVec d n} (hq : q ∈ massShell d n m) : ‖‖q.2‖⁻¹ • q.1‖ < 1 := by
  simpa [neg_smul, norm_neg] using norm_neg_inv_smul_lt_one_of_mem_massShell hm hq

private lemma sqrt_one_sub_inv_smul_sq {d n : ℕ} {m : ℝ} (hm : 0 < m)
    {q : SpacetimeVec d n} (hq : q ∈ massShell d n m) (s : ℝ) (hs : |s| = 1) :
    Real.sqrt (1 - ‖(s * ‖q.2‖⁻¹) • q.1‖ ^ 2) = m / ‖q.2‖ := by
  have h2pos := norm_snd_pos_of_mem_massShell hm hq
  have h2sq : ‖q.2‖ ^ 2 = ‖q.1‖ ^ 2 + m ^ 2 := by
    rw [norm_snd_eq_sqrt_of_mem_massShell hq, Real.sq_sqrt (by positivity)]
  have h1sub : 1 - ‖(s * ‖q.2‖⁻¹) • q.1‖ ^ 2 = m ^ 2 / ‖q.2‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_pos (inv_pos.mpr h2pos),
      mul_pow, inv_pow]
    field_simp [h2pos.ne']; linarith
  rw [h1sub, Real.sqrt_div (sq_nonneg m), Real.sqrt_sq hm.le, Real.sqrt_sq h2pos.le]

/-- Round-trip inversion on $\Sigma_m$ for the forward timelike parameterization (`thm-exist`). -/
lemma timelikeShellPointPlus_inv_of_mem_massShell {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    {q : SpacetimeVec d n} (hq : q ∈ massShell d n m) :
    ((-m / Real.sqrt (1 - ‖(-‖q.2‖⁻¹) • q.1‖ ^ 2)) • ((-‖q.2‖⁻¹) • q.1),
      (-m / Real.sqrt (1 - ‖(-‖q.2‖⁻¹) • q.1‖ ^ 2)) • (negUnitTime hn q.2 : TimeVec n)) = q := by
  have h2pos := norm_snd_pos_of_mem_massShell hm hq
  have hsq : Real.sqrt (1 - ‖(-‖q.2‖⁻¹) • q.1‖ ^ 2) = m / ‖q.2‖ := by
    simpa using sqrt_one_sub_inv_smul_sq hm hq (-1) (by norm_num)
  have hcoeff : -m / Real.sqrt (1 - ‖(-‖q.2‖⁻¹) • q.1‖ ^ 2) = -‖q.2‖ := by
    rw [hsq]; field_simp [hm.ne', h2pos.ne']
  rw [hcoeff, coe_negUnitTime_of_ne_zero hn (norm_ne_zero_iff.mp h2pos.ne')]
  ext <;> simp [smul_smul, h2pos.ne']

/-- Round-trip inversion on $\Sigma_m$ for the backward timelike parameterization (`thm-exist`). -/
lemma timelikeShellPointMinus_inv_of_mem_massShell {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    {q : SpacetimeVec d n} (hq : q ∈ massShell d n m) :
    ((m / Real.sqrt (1 - ‖‖q.2‖⁻¹ • q.1‖ ^ 2)) • (‖q.2‖⁻¹ • q.1),
      (m / Real.sqrt (1 - ‖‖q.2‖⁻¹ • q.1‖ ^ 2)) • (posUnitTime hn q.2 : TimeVec n)) = q := by
  have h2pos := norm_snd_pos_of_mem_massShell hm hq
  have hsq : Real.sqrt (1 - ‖‖q.2‖⁻¹ • q.1‖ ^ 2) = m / ‖q.2‖ := by
    simpa using sqrt_one_sub_inv_smul_sq hm hq 1 (by norm_num)
  have hcoeff : m / Real.sqrt (1 - ‖‖q.2‖⁻¹ • q.1‖ ^ 2) = ‖q.2‖ := by
    rw [hsq]; field_simp [hm.ne', h2pos.ne']
  rw [hcoeff, coe_posUnitTime_of_ne_zero hn (norm_ne_zero_iff.mp h2pos.ne')]
  ext <;> simp [smul_smul, h2pos.ne']

private lemma paperFourierTransform_zero_schwartz {d n : ℕ} (q : SpacetimeVec d n) :
    paperFourierTransform ((0 : 𝓢(SpacetimeVec d n, ℂ)) : SpacetimeVec d n → ℂ) q = 0 := by
  simp [paperFourierTransform_def]

/-- Linearity split $U_+(f, a) = U_+(f, 0) + U_+(0, a)$ for the forward asymptotic amplitude. -/
lemma asymptoticCoeffPlus_add {d n : ℕ} (m : ℝ) (f : 𝓢(SpacetimeVec d n, ℂ))
    (a : SpacetimeVec d n → ℂ) (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1) :
    asymptoticCoeffPlus m f a θ w =
      asymptoticCoeffPlus m f 0 θ w + asymptoticCoeffPlus m 0 a θ w := by
  rw [asymptoticCoeffPlus_def, asymptoticCoeffPlus_def, asymptoticCoeffPlus_def,
    paperFourierTransform_zero_schwartz]
  simp only [Pi.zero_apply, zero_sub, mul_zero, sub_zero]; ring

/-- Linearity split $U_-(f, a) = U_-(f, 0) + U_-(0, a)$ for the backward asymptotic amplitude. -/
lemma asymptoticCoeffMinus_add {d n : ℕ} (m : ℝ) (f : 𝓢(SpacetimeVec d n, ℂ))
    (a : SpacetimeVec d n → ℂ) (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1) :
    asymptoticCoeffMinus m f a θ w =
      asymptoticCoeffMinus m f 0 θ w + asymptoticCoeffMinus m 0 a θ w := by
  rw [asymptoticCoeffMinus_def, asymptoticCoeffMinus_def, asymptoticCoeffMinus_def,
    paperFourierTransform_zero_schwartz]
  simp only [Pi.zero_apply, zero_add, mul_zero, add_zero]; ring

end MassShellParameterization

section TheoremOne

/-- Smoothness (`ContDiff ℝ ∞`) of the total ultrahyperbolic solution $u = u^f + u^a$. -/
theorem contDiff_ultrahyperbolicSolution {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {m : ℝ}
    (hm : 0 < m) (f : 𝓢(SpacetimeVec d n, ℂ)) {a : SpacetimeVec d n → ℂ}
    (ha : IsSchwartzOnMassShell m a) : ContDiff ℝ ∞ (ultrahyperbolicSolution m f a) := by
  rw [show ultrahyperbolicSolution m f a = particularSolution m f + homogeneousSolution m a from
    funext (ultrahyperbolicSolution_def m f a)]
  exact (contDiff_particularSolution hn hm f).add (contDiff_homogeneousSolution hd hn hm ha)

/-- PDE solvability $(\Delta_t - \Delta_x + m^2)(u^f + u^a) = f$. -/
theorem ultrahyperbolicOp_ultrahyperbolicSolution {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {m : ℝ}
    (hm : 0 < m) (f : 𝓢(SpacetimeVec d n, ℂ)) {a : SpacetimeVec d n → ℂ}
    (ha : IsSchwartzOnMassShell m a) (p : SpacetimeVec d n) :
    ultrahyperbolicOp m (ultrahyperbolicSolution m f a) p = f p := by
  rw [show ultrahyperbolicSolution m f a = particularSolution m f + homogeneousSolution m a from
      funext (ultrahyperbolicSolution_def m f a),
    ultrahyperbolicOp_add m ((contDiff_particularSolution hn hm f).of_le (by simp))
      ((contDiff_homogeneousSolution hd hn hm ha).of_le (by simp)),
    ultrahyperbolicOp_particularSolution hn hm f p,
    ultrahyperbolicOp_homogeneousSolution hd hn hm ha p, add_zero]

/-- Timelike asymptotic expansion of $u = u^f + u^a$ along $(s\theta, s w)$ as $s \to +\infty$
with amplitudes `asymptoticCoeffPlus m f a` and `asymptoticCoeffMinus m f a`. -/
theorem ultrahyperbolicSolution_timelike_asymp {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {a : SpacetimeVec d n → ℂ} (ha : IsSchwartzOnMassShell m a) :
    HasTimelikeAsymptotics m (ultrahyperbolicSolution m f a)
      (fun q ↦ asymptoticCoeffPlus m f a q.1 q.2)
      (fun q ↦ asymptoticCoeffMinus m f a q.1 q.2) := by
  have hp := particularSolution_timelike_asymp hn hm f
  have hh := homogeneousSolution_timelike_asymp hn hm ha
  rw [hasTimelikeAsymptotics_iff] at hp hh ⊢
  intro θ w
  refine ((hp θ w).add (hh θ w)).congr' (Eventually.of_forall fun s ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [ultrahyperbolicSolution_def, asymptoticCoeffPlus_add m f a θ.1 w,
    asymptoticCoeffMinus_add m f a θ.1 w]
  ring

/-- Theorem 1 (`\label{thm-asymp}`, `main.tex:218-230`): for $f \in \mathcal{S}(\mathbb{R}^{d+n})$
and $a \in \mathcal{S}(\Sigma_m)$, the function $u = u^f + u^a$ is smooth, solves
$(\Delta_t - \Delta_x + m^2) u = f$, and satisfies `HasTimelikeAsymptotics` with amplitudes
`asymptoticCoeffPlus m f a` and `asymptoticCoeffMinus m f a`. -/
theorem theorem_one_timelike_asymp {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {a : SpacetimeVec d n → ℂ} (ha : IsSchwartzOnMassShell m a) :
    ContDiff ℝ ∞ (ultrahyperbolicSolution m f a) ∧
      (∀ p : SpacetimeVec d n, ultrahyperbolicOp m (ultrahyperbolicSolution m f a) p = f p) ∧
      HasTimelikeAsymptotics m (ultrahyperbolicSolution m f a)
        (fun q ↦ asymptoticCoeffPlus m f a q.1 q.2)
        (fun q ↦ asymptoticCoeffMinus m f a q.1 q.2) :=
  ⟨contDiff_ultrahyperbolicSolution hd hn hm f ha,
    ultrahyperbolicOp_ultrahyperbolicSolution hd hn hm f ha,
    ultrahyperbolicSolution_timelike_asymp hn hm f ha⟩

end TheoremOne

section AntipodalRelations

private lemma exp_quarter_pi_eq_zpow_mul (d n : ℕ) :
    Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) =
      (Complex.I ^ ((d : ℤ) - (n : ℤ) + 1)) *
        Complex.exp (-Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) := by
  let k : ℤ := (d : ℤ) - (n : ℤ) + 1
  have hk : ((k : ℤ) : ℝ) = (d : ℝ) - (n : ℝ) + 1 := by dsimp [k]; push_cast; ring
  have hI : Complex.I ^ k = Complex.exp ((k : ℂ) * (↑Real.pi / 2 * Complex.I)) := by
    rw [Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]
  rw [hI, ← Complex.exp_add, ← hk]; congr 1; push_cast; ring

private lemma exp_neg_quarter_pi_eq_zpow_mul (d n : ℕ) :
    Complex.exp (-Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) =
      ((-Complex.I) ^ ((d : ℤ) - (n : ℤ) + 1)) *
        Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) := by
  let k : ℤ := (d : ℤ) - (n : ℤ) + 1
  have hk : ((k : ℤ) : ℝ) = (d : ℝ) - (n : ℝ) + 1 := by dsimp [k]; push_cast; ring
  have hI : (-Complex.I) ^ k = Complex.exp ((k : ℂ) * (-↑Real.pi / 2 * Complex.I)) := by
    rw [Complex.exp_int_mul, Complex.exp_neg_pi_div_two_mul_I]
  rw [hI, ← Complex.exp_add, ← hk]; congr 1; push_cast; ring

/-- Homogeneous antipodal relation (`\label{apm}`, $f = 0$):
$U_+(-\theta, -\omega) = i^{d - n + 1} U_-(\theta, \omega)$. -/
theorem asymptoticCoeffPlus_antipodal_homog {d n : ℕ} (m : ℝ) (a : SpacetimeVec d n → ℂ)
    (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1) :
    asymptoticCoeffPlus m 0 a (-θ) (-w) =
      (Complex.I ^ ((d : ℤ) - (n : ℤ) + 1)) * asymptoticCoeffMinus m 0 a θ w := by
  rw [asymptoticCoeffPlus_def, asymptoticCoeffMinus_def,
    paperFourierTransform_zero_schwartz, paperFourierTransform_zero_schwartz]
  have harg1 : (-m / Real.sqrt (1 - ‖-θ‖ ^ 2)) • (-θ) = (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ := by
    simp [norm_neg, smul_neg, neg_smul, neg_div]
  have harg2 : (-m / Real.sqrt (1 - ‖-θ‖ ^ 2)) • ((-w : sphere (0 : TimeVec n) 1) : TimeVec n) =
      (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n) := by
    change (-m / Real.sqrt (1 - ‖-θ‖ ^ 2)) • -(w : TimeVec n) = _
    simp [norm_neg, smul_neg, neg_smul, neg_div]
  rw [harg1, harg2, norm_neg, exp_quarter_pi_eq_zpow_mul d n]
  simp only [mul_zero, sub_zero, add_zero]; ring

/-- Homogeneous antipodal relation (`\label{apm}`, $f = 0$):
$U_-(-\theta, -\omega) = (-i)^{d - n + 1} U_+(\theta, \omega)$. -/
theorem asymptoticCoeffMinus_antipodal_homog {d n : ℕ} (m : ℝ) (a : SpacetimeVec d n → ℂ)
    (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1) :
    asymptoticCoeffMinus m 0 a (-θ) (-w) =
      ((-Complex.I) ^ ((d : ℤ) - (n : ℤ) + 1)) * asymptoticCoeffPlus m 0 a θ w := by
  rw [asymptoticCoeffMinus_def, asymptoticCoeffPlus_def,
    paperFourierTransform_zero_schwartz, paperFourierTransform_zero_schwartz]
  have harg1 : (m / Real.sqrt (1 - ‖-θ‖ ^ 2)) • (-θ) = (-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ := by
    simp [norm_neg, smul_neg, neg_smul, neg_div]
  have harg2 : (m / Real.sqrt (1 - ‖-θ‖ ^ 2)) • ((-w : sphere (0 : TimeVec n) 1) : TimeVec n) =
      (-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n) := by
    change (m / Real.sqrt (1 - ‖-θ‖ ^ 2)) • -(w : TimeVec n) = _
    simp [norm_neg, smul_neg, neg_smul, neg_div]
  rw [harg1, harg2, norm_neg, exp_neg_quarter_pi_eq_zpow_mul d n]
  simp only [mul_zero, sub_zero, add_zero]; ring

/-- Inhomogeneous antipodal relation (`\label{apm-f}`, $a = 0$):
$U_+(-\theta, -\omega) = i^{d - n - 1} U_-(\theta, \omega)$. -/
theorem asymptoticCoeffPlus_antipodal_part {d n : ℕ} (m : ℝ) (f : 𝓢(SpacetimeVec d n, ℂ))
    (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1) :
    asymptoticCoeffPlus m f 0 (-θ) (-w) =
      (Complex.I ^ ((d : ℤ) - (n : ℤ) - 1)) * asymptoticCoeffMinus m f 0 θ w := by
  rw [asymptoticCoeffPlus_def, asymptoticCoeffMinus_def]
  have harg1 : (-m / Real.sqrt (1 - ‖-θ‖ ^ 2)) • (-θ) = (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ := by
    simp [norm_neg, smul_neg, neg_smul, neg_div]
  have harg2 : (-m / Real.sqrt (1 - ‖-θ‖ ^ 2)) • ((-w : sphere (0 : TimeVec n) 1) : TimeVec n) =
      (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n) := by
    change (-m / Real.sqrt (1 - ‖-θ‖ ^ 2)) • -(w : TimeVec n) = _
    simp [norm_neg, smul_neg, neg_smul, neg_div]
  have hI : Complex.I ^ ((d : ℤ) - (n : ℤ) - 1) = -(Complex.I ^ ((d : ℤ) - (n : ℤ) + 1)) := by
    rw [show (d : ℤ) - (n : ℤ) + 1 = ((d : ℤ) - (n : ℤ) - 1) + 2 by ring,
      zpow_add₀ Complex.I_ne_zero, show (Complex.I : ℂ) ^ (2 : ℤ) = -1 by simp]
    ring
  rw [harg1, harg2, norm_neg, exp_quarter_pi_eq_zpow_mul d n, hI]
  simp only [Pi.zero_apply, zero_sub, zero_add]; ring

/-- Inhomogeneous antipodal relation (`\label{apm-f}`, $a = 0$):
$U_-(-\theta, -\omega) = (-i)^{d - n - 1} U_+(\theta, \omega)$. -/
theorem asymptoticCoeffMinus_antipodal_part {d n : ℕ} (m : ℝ) (f : 𝓢(SpacetimeVec d n, ℂ))
    (θ : SpaceVec d) (w : sphere (0 : TimeVec n) 1) :
    asymptoticCoeffMinus m f 0 (-θ) (-w) =
      ((-Complex.I) ^ ((d : ℤ) - (n : ℤ) - 1)) * asymptoticCoeffPlus m f 0 θ w := by
  rw [asymptoticCoeffMinus_def, asymptoticCoeffPlus_def]
  have harg1 : (m / Real.sqrt (1 - ‖-θ‖ ^ 2)) • (-θ) = (-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ := by
    simp [norm_neg, smul_neg, neg_smul, neg_div]
  have harg2 : (m / Real.sqrt (1 - ‖-θ‖ ^ 2)) • ((-w : sphere (0 : TimeVec n) 1) : TimeVec n) =
      (-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n) := by
    change (m / Real.sqrt (1 - ‖-θ‖ ^ 2)) • -(w : TimeVec n) = _
    simp [norm_neg, smul_neg, neg_smul, neg_div]
  have hI : (-Complex.I) ^ ((d : ℤ) - (n : ℤ) - 1) =
      -((-Complex.I) ^ ((d : ℤ) - (n : ℤ) + 1)) := by
    rw [show (d : ℤ) - (n : ℤ) + 1 = ((d : ℤ) - (n : ℤ) - 1) + 2 by ring,
      zpow_add₀ (neg_ne_zero.mpr Complex.I_ne_zero),
      show (-Complex.I : ℂ) ^ (2 : ℤ) = -1 by simp]
    ring
  rw [harg1, harg2, norm_neg, exp_neg_quarter_pi_eq_zpow_mul d n, hI]
  simp only [Pi.zero_apply, zero_sub, zero_add]; ring

end AntipodalRelations

section Uniqueness

/-- Uniqueness of asymptotic amplitudes: if a function $u$ admits two
`HasTimelikeAsymptotics` expansions with amplitudes $(U_+, U_-)$ and $(V_+, V_-)$, then
$U_+ = V_+$ and $U_- = V_-$ on $B^d \times S^{n-1}$. -/
theorem hasTimelikeAsymptotics_unique_coeffs {d n : ℕ} {m : ℝ} (hm : 0 < m)
    {u : SpacetimeVec d n → ℂ}
    {U_plus U_minus V_plus V_minus : SpaceVec d × sphere (0 : TimeVec n) 1 → ℂ}
    (hU : HasTimelikeAsymptotics m u U_plus U_minus)
    (hV : HasTimelikeAsymptotics m u V_plus V_minus)
    (θ : ball (0 : SpaceVec d) 1) (w : sphere (0 : TimeVec n) 1) :
    U_plus (θ.1, w) = V_plus (θ.1, w) ∧ U_minus (θ.1, w) = V_minus (θ.1, w) := by
  rw [hasTimelikeAsymptotics_iff] at hU hV
  let Δp : ℂ := U_plus (θ.1, w) - V_plus (θ.1, w)
  let Δm : ℂ := U_minus (θ.1, w) - V_minus (θ.1, w)
  let α : ℝ := m * Real.sqrt (1 - ‖θ.1‖ ^ 2)
  have hθ : ‖θ.1‖ < 1 := mem_ball_zero_iff.mp θ.2
  have h1θ : 0 < 1 - ‖θ.1‖ ^ 2 := by nlinarith [norm_nonneg θ.1]
  have hα : 0 < α := mul_pos hm (Real.sqrt_pos.mpr h1θ)
  let r₁ : ℝ := ((d : ℝ) + (n : ℝ) - 1) / 2
  let r₂ : ℝ := ((d : ℝ) + (n : ℝ) + 1) / 2
  have hr1 : (((d : ℂ) + (n : ℂ) - 1) / 2) = (r₁ : ℂ) := by dsimp [r₁]; push_cast; ring
  have hdiff : (fun s : ℝ ↦ ((s : ℂ) ^ (-(r₁ : ℂ))) *
      (Δp * Complex.exp (Complex.I * ((s * α : ℝ) : ℂ)) +
        Δm * Complex.exp (-Complex.I * ((s * α : ℝ) : ℂ)))) =O[atTop]
      (fun s : ℝ ↦ s ^ (-r₂)) := by
    refine ((hV θ w).sub (hU θ w)).congr' (Eventually.of_forall fun s ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [Δp, Δm, α]; rw [← hr1]; ring
  obtain ⟨C, hC⟩ := hdiff.bound
  have hcomb_tend : Tendsto (fun s : ℝ ↦
      Δp * Complex.exp (Complex.I * ((s * α : ℝ) : ℂ)) +
        Δm * Complex.exp (-Complex.I * ((s * α : ℝ) : ℂ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_inv_atTop_zero.const_mul C))
    filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with s hs hs1
    have hs_pos : 0 < s := by linarith
    have hs_norm : ‖(s : ℂ) ^ (-(r₁ : ℂ))‖ = s ^ (-r₁) := by
      rw [show -(r₁ : ℂ) = ((-r₁ : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hs_pos.le,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
    have hsr2_norm : ‖s ^ (-r₂)‖ = s ^ (-r₂) := Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _)
    rw [norm_mul, hs_norm, hsr2_norm] at hs
    have hr1_pos : 0 < s ^ (-r₁) := Real.rpow_pos_of_pos hs_pos _
    refine (le_div_iff₀' hr1_pos).mpr hs |>.trans_eq ?_
    rw [mul_div_assoc, ← Real.rpow_sub hs_pos,
      show -r₂ - -r₁ = -1 by dsimp [r₁, r₂]; ring, Real.rpow_neg_one]
  have htend1 : Tendsto (fun _ : ℕ ↦ Δp + Δm) atTop (𝓝 0) := by
    let s₁ : ℕ → ℝ := fun k ↦ (2 * Real.pi / α) * (k : ℝ)
    have hs₁_top : Tendsto s₁ atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    refine (hcomb_tend.comp hs₁_top).congr fun k ↦ ?_
    have hmul : s₁ k * α = (k : ℕ) * (2 * Real.pi) := by dsimp [s₁]; field_simp [hα.ne']
    have hexp : Complex.exp (Complex.I * ((s₁ k * α : ℝ) : ℂ)) = 1 := by
      rw [hmul, Complex.ofReal_mul, Complex.ofReal_natCast,
        show Complex.I * ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
          (k : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hexp_neg : Complex.exp (-Complex.I * ((s₁ k * α : ℝ) : ℂ)) = 1 := by
      rw [show -Complex.I * ((s₁ k * α : ℝ) : ℂ) = -(Complex.I * ((s₁ k * α : ℝ) : ℂ)) by ring,
        Complex.exp_neg, hexp, inv_one]
    dsimp only [Function.comp_apply]; rw [hexp, hexp_neg, mul_one, mul_one]
  have htend2 : Tendsto (fun _ : ℕ ↦ Δp * Complex.I + Δm * (-Complex.I)) atTop (𝓝 0) := by
    let s₂ : ℕ → ℝ := fun k ↦ (2 * Real.pi * (k : ℝ) + Real.pi / 2) / α
    have hs₂_top : Tendsto s₂ atTop atTop := tendsto_atTop_mono
      (fun k : ℕ ↦ show (2 * Real.pi / α) * (k : ℝ) ≤ s₂ k by
        dsimp [s₂]; rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hα]
        linarith [Real.pi_pos])
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
    refine (hcomb_tend.comp hs₂_top).congr fun k ↦ ?_
    have hmul : s₂ k * α = (k : ℕ) * (2 * Real.pi) + Real.pi / 2 := by
      dsimp [s₂]; field_simp [hα.ne']
    have hexp : Complex.exp (Complex.I * ((s₂ k * α : ℝ) : ℂ)) = Complex.I := by
      rw [hmul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, mul_add,
        Complex.exp_add, show Complex.I * ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
          (k : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
        show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ↑Real.pi / 2 * Complex.I by push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
    have hexp_neg : Complex.exp (-Complex.I * ((s₂ k * α : ℝ) : ℂ)) = -Complex.I := by
      rw [show -Complex.I * ((s₂ k * α : ℝ) : ℂ) = -(Complex.I * ((s₂ k * α : ℝ) : ℂ)) by ring,
        Complex.exp_neg, hexp, Complex.inv_I]
    dsimp only [Function.comp_apply]; rw [hexp, hexp_neg]
  have hsum0 : Δp + Δm = 0 := tendsto_nhds_unique tendsto_const_nhds htend1
  have hdiffI0 : Δp * Complex.I + Δm * (-Complex.I) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds htend2
  have hdiff0 : Δp - Δm = 0 := by
    have h := congrArg (Complex.I * ·) hdiffI0
    rw [mul_zero, mul_add] at h
    linear_combination -h + Δp * Complex.I_mul_I - Δm * Complex.I_mul_I
  exact ⟨sub_eq_zero.mp (by linear_combination (1 / 2 : ℂ) * hsum0 + (1 / 2 : ℂ) * hdiff0),
    sub_eq_zero.mp (by linear_combination (1 / 2 : ℂ) * hsum0 - (1 / 2 : ℂ) * hdiff0)⟩

private lemma prefactor_ne_zero (d n : ℕ) {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (c : ℂ) :
    (Complex.exp c / ((4 * Real.pi * m : ℝ) : ℂ)) *
      (((m / (2 * Real.pi * r) : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2)) ≠ 0 := by
  refine mul_ne_zero (div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr
    (by positivity))) ?_
  rw [show (((d : ℂ) + (n : ℂ) - 1) / 2) = ((((d : ℝ) + (n : ℝ) - 1) / 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_cpow (by positivity)]
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- Equal forward asymptotic coefficients `asymptoticCoeffPlus m f a` on $B^d \times S^{n-1}$
force equality of the mass-shell densities $a' = a$ on $\Sigma_m$. -/
theorem eqOn_massShell_of_asymptoticCoeffPlus_eq {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {a a' : SpacetimeVec d n → ℂ}
    (h_eq : ∀ (θ : ball (0 : SpaceVec d) 1) (w : sphere (0 : TimeVec n) 1),
      asymptoticCoeffPlus m f a' θ.1 w = asymptoticCoeffPlus m f a θ.1 w) :
    ∀ q ∈ massShell d n m, a' q = a q := by
  intro q hq
  let θ : ball (0 : SpaceVec d) 1 :=
    ⟨(-‖q.2‖⁻¹) • q.1, mem_ball_zero_iff.mpr (norm_neg_inv_smul_lt_one_of_mem_massShell hm hq)⟩
  let w : sphere (0 : TimeVec n) 1 := negUnitTime hn q.2
  have h := h_eq θ w
  have hinv := timelikeShellPointPlus_inv_of_mem_massShell hn hm hq
  have hq' : ((-m / Real.sqrt (1 - ‖θ.1‖ ^ 2)) • θ.1,
      (-m / Real.sqrt (1 - ‖θ.1‖ ^ 2)) • (w : TimeVec n)) = q := hinv
  rw [asymptoticCoeffPlus_def, asymptoticCoeffPlus_def, hq'] at h
  have hr : 0 < Real.sqrt (1 - ‖θ.1‖ ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [mem_ball_zero_iff.mp θ.2, norm_nonneg θ.1])
  have hsub := mul_left_cancel₀ (prefactor_ne_zero d n hm hr _) h
  linear_combination hsub

/-- Equal backward asymptotic coefficients `asymptoticCoeffMinus m f a` on $B^d \times S^{n-1}$
force equality of the mass-shell densities $a' = a$ on $\Sigma_m$. -/
theorem eqOn_massShell_of_asymptoticCoeffMinus_eq {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {a a' : SpacetimeVec d n → ℂ}
    (h_eq : ∀ (θ : ball (0 : SpaceVec d) 1) (w : sphere (0 : TimeVec n) 1),
      asymptoticCoeffMinus m f a' θ.1 w = asymptoticCoeffMinus m f a θ.1 w) :
    ∀ q ∈ massShell d n m, a' q = a q := by
  intro q hq
  let θ : ball (0 : SpaceVec d) 1 :=
    ⟨‖q.2‖⁻¹ • q.1, mem_ball_zero_iff.mpr (norm_inv_smul_lt_one_of_mem_massShell hm hq)⟩
  let w : sphere (0 : TimeVec n) 1 := posUnitTime hn q.2
  have h := h_eq θ w
  have hinv := timelikeShellPointMinus_inv_of_mem_massShell hn hm hq
  have hq' : ((m / Real.sqrt (1 - ‖θ.1‖ ^ 2)) • θ.1,
      (m / Real.sqrt (1 - ‖θ.1‖ ^ 2)) • (w : TimeVec n)) = q := hinv
  rw [asymptoticCoeffMinus_def, asymptoticCoeffMinus_def, hq'] at h
  have hr : 0 < Real.sqrt (1 - ‖θ.1‖ ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [mem_ball_zero_iff.mp θ.2, norm_nonneg θ.1])
  have hsub := mul_left_cancel₀ (prefactor_ne_zero d n hm hr _) h
  linear_combination hsub

private lemma ultrahyperbolicSolution_eq_of_eqOn_massShell {d n : ℕ} (m : ℝ)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {a a' : SpacetimeVec d n → ℂ}
    (h_on : ∀ q ∈ massShell d n m, a' q = a q) :
    ultrahyperbolicSolution m f a' = ultrahyperbolicSolution m f a := by
  ext p
  simp only [ultrahyperbolicSolution_def, homogeneousSolution_def]
  congr 2; refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only; rw [sphericalDensity_def, sphericalDensity_def,
    h_on (shellPoint m q.1 q.2) (shellPoint_mem_massShell m q.1 q.2)]

/-- Solutions $u^f + u^a$ with matching forward asymptotic coefficients `asymptoticCoeffPlus` on
$B^d \times S^{n-1}$ are equal everywhere. -/
theorem ultrahyperbolicSolution_unique_of_asymptoticCoeffPlus {d n : ℕ} (hn : 1 ≤ n) {m : ℝ}
    (hm : 0 < m) (f : 𝓢(SpacetimeVec d n, ℂ)) {a a' : SpacetimeVec d n → ℂ}
    (h_eq : ∀ (θ : ball (0 : SpaceVec d) 1) (w : sphere (0 : TimeVec n) 1),
      asymptoticCoeffPlus m f a' θ.1 w = asymptoticCoeffPlus m f a θ.1 w) :
    ultrahyperbolicSolution m f a' = ultrahyperbolicSolution m f a :=
  ultrahyperbolicSolution_eq_of_eqOn_massShell m f
    (eqOn_massShell_of_asymptoticCoeffPlus_eq hn hm f h_eq)

/-- Solutions $u^f + u^a$ with matching backward asymptotic coefficients `asymptoticCoeffMinus` on
$B^d \times S^{n-1}$ are equal everywhere. -/
theorem ultrahyperbolicSolution_unique_of_asymptoticCoeffMinus {d n : ℕ} (hn : 1 ≤ n) {m : ℝ}
    (hm : 0 < m) (f : 𝓢(SpacetimeVec d n, ℂ)) {a a' : SpacetimeVec d n → ℂ}
    (h_eq : ∀ (θ : ball (0 : SpaceVec d) 1) (w : sphere (0 : TimeVec n) 1),
      asymptoticCoeffMinus m f a' θ.1 w = asymptoticCoeffMinus m f a θ.1 w) :
    ultrahyperbolicSolution m f a' = ultrahyperbolicSolution m f a :=
  ultrahyperbolicSolution_eq_of_eqOn_massShell m f
    (eqOn_massShell_of_asymptoticCoeffMinus_eq hn hm f h_eq)

end Uniqueness

section TheoremTwo

private lemma cpow_r_cancel (d n : ℕ) {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    (((m / (2 * Real.pi * r) : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2)) *
      (((2 * Real.pi / (m / r) : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2)) = 1 := by
  let p : ℝ := ((d : ℝ) + (n : ℝ) - 1) / 2
  rw [show (((d : ℂ) + (n : ℂ) - 1) / 2) = (p : ℂ) by dsimp [p]; push_cast; ring,
    ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity),
    ← Complex.ofReal_mul, ← Real.mul_rpow (by positivity) (by positivity),
    show (m / (2 * Real.pi * r)) * (2 * Real.pi / (m / r)) = 1 by field_simp [hm.ne', hr.ne'],
    Real.one_rpow, Complex.ofReal_one]

private lemma inv_cancel_mul {c e₁ e₂ p₁ p₂ u : ℂ} (hc : c ≠ 0) (he : e₁ * e₂ = 1)
    (hp : p₁ * p₂ = 1) : (e₁ / c) * p₁ * (c * e₂ * p₂ * u) = u := by
  calc
    (e₁ / c) * p₁ * (c * e₂ * p₂ * u) = (c / c) * (e₁ * e₂) * (p₁ * p₂) * u := by ring
    _ = u := by rw [div_self hc, he, hp, one_mul, one_mul, one_mul]

/-- Forward inversion identity: evaluating `asymptoticCoeffPlus` on the reconstructed density
`densityFromAsympPlus hn m f U_plus` recovers `U_plus` on $B^d \times S^{n-1}$ (`thm-exist`). -/
theorem asymptoticCoeffPlus_densityFromAsympPlus {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (U_plus : SpaceVec d × sphere (0 : TimeVec n) 1 → ℂ)
    (θ : ball (0 : SpaceVec d) 1) (w : sphere (0 : TimeVec n) 1) :
    asymptoticCoeffPlus m f (densityFromAsympPlus hn m f U_plus) θ.1 w = U_plus (θ.1, w) := by
  have hθ : ‖θ.1‖ < 1 := mem_ball_zero_iff.mp θ.2
  set r := Real.sqrt (1 - ‖θ.1‖ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg θ.1])
  let q : SpacetimeVec d n := ((-m / r) • θ.1, (-m / r) • (w : TimeVec n))
  have hq2_norm : ‖q.2‖ = m / r := by
    dsimp [q]
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos hm, abs_of_pos hr]
  have hq2_ne : q.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hq2_norm]; positivity)
  have harg1 : (-‖q.2‖⁻¹) • q.1 = θ.1 := by
    dsimp [q]; rw [hq2_norm, smul_smul]; field_simp [hm.ne', hr.ne']; simp
  have harg2 : negUnitTime hn q.2 = w := by
    refine Subtype.ext ?_
    rw [coe_negUnitTime_of_ne_zero hn hq2_ne, hq2_norm]
    dsimp [q]; rw [smul_smul]; field_simp [hm.ne', hr.ne']; simp
  rw [asymptoticCoeffPlus_def]
  change (Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) /
      ((4 * Real.pi * m : ℝ) : ℂ)) *
      (((m / (2 * Real.pi * r) : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2)) *
      (densityFromAsympPlus hn m f U_plus q -
        Complex.I * (Real.pi : ℂ) * paperFourierTransform f q) = U_plus (θ.1, w)
  rw [densityFromAsympPlus_def, add_sub_cancel_right, harg1, harg2, hq2_norm]
  have hexp : Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, show Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ) +
      -Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ) = 0 by ring, Complex.exp_zero]
  have hm4 : ((4 * Real.pi * m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact inv_cancel_mul hm4 hexp (cpow_r_cancel d n hm hr)

/-- Backward inversion identity: evaluating `asymptoticCoeffMinus` on the reconstructed density
`densityFromAsympMinus hn m f U_minus` recovers `U_minus` on $B^d \times S^{n-1}$ (`thm-exist`). -/
theorem asymptoticCoeffMinus_densityFromAsympMinus {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) (U_minus : SpaceVec d × sphere (0 : TimeVec n) 1 → ℂ)
    (θ : ball (0 : SpaceVec d) 1) (w : sphere (0 : TimeVec n) 1) :
    asymptoticCoeffMinus m f (densityFromAsympMinus hn m f U_minus) θ.1 w = U_minus (θ.1, w) := by
  have hθ : ‖θ.1‖ < 1 := mem_ball_zero_iff.mp θ.2
  set r := Real.sqrt (1 - ‖θ.1‖ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg θ.1])
  let q : SpacetimeVec d n := ((m / r) • θ.1, (m / r) • (w : TimeVec n))
  have hq2_norm : ‖q.2‖ = m / r := by
    dsimp [q]; rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_pos (div_pos hm hr)]
  have hq2_ne : q.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hq2_norm]; positivity)
  have harg1 : ‖q.2‖⁻¹ • q.1 = θ.1 := by
    dsimp [q]; rw [hq2_norm, smul_smul]; field_simp [hm.ne', hr.ne']; simp
  have harg2 : posUnitTime hn q.2 = w := by
    refine Subtype.ext ?_
    rw [coe_posUnitTime_of_ne_zero hn hq2_ne, hq2_norm]
    dsimp [q]; rw [smul_smul]; field_simp [hm.ne', hr.ne']; simp
  rw [asymptoticCoeffMinus_def]
  change (Complex.exp (-Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) /
      ((4 * Real.pi * m : ℝ) : ℂ)) *
      (((m / (2 * Real.pi * r) : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2)) *
      (densityFromAsympMinus hn m f U_minus q +
        Complex.I * (Real.pi : ℂ) * paperFourierTransform f q) = U_minus (θ.1, w)
  rw [densityFromAsympMinus_def, sub_add_cancel, harg1, harg2, hq2_norm]
  have hexp : Complex.exp (-Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ) +
      Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ) = 0 by ring, Complex.exp_zero]
  have hm4 : ((4 * Real.pi * m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact inv_cancel_mul hm4 hexp (cpow_r_cancel d n hm hr)

/-- Theorem 2 (`\label{thm-exist}`, forward prescription `main.tex:245-257`): given
$f \in \mathcal{S}(\mathbb{R}^{d+n})$ and $U_+ \in \mathcal{S}(B^d \times S^{n-1})$, the
reconstructed density `a := densityFromAsympPlus hn m f U_plus` lies in $\mathcal{S}(\Sigma_m)$,
$u^f + u^a$ is a smooth solution of $(\Delta_t - \Delta_x + m^2) u = f$ with timelike asymptotic
amplitudes $(U_+, U_-)$ where $U_- \in \mathcal{S}(B^d \times S^{n-1})$, and $(a|_{\Sigma_m}, u)$
is unique among all densities $a' \in \mathcal{S}(\Sigma_m)$ producing forward amplitude $U_+$. -/
theorem theorem_two_exist_unique_of_plus {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {U_plus : SpaceVec d × sphere (0 : TimeVec n) 1 → ℂ}
    (hU : IsZeroInfiniteOrderOnBall d n U_plus) :
    let a := densityFromAsympPlus hn m f U_plus
    let U_minus : SpaceVec d × sphere (0 : TimeVec n) 1 → ℂ :=
      fun q ↦ asymptoticCoeffMinus m f a q.1 q.2
    IsSchwartzOnMassShell m a ∧
      ContDiff ℝ ∞ (ultrahyperbolicSolution m f a) ∧
      (∀ p : SpacetimeVec d n, ultrahyperbolicOp m (ultrahyperbolicSolution m f a) p = f p) ∧
      HasTimelikeAsymptotics m (ultrahyperbolicSolution m f a) U_plus U_minus ∧
      IsZeroInfiniteOrderOnBall d n U_minus ∧
      (∀ (a' : SpacetimeVec d n → ℂ), IsSchwartzOnMassShell m a' →
        ∀ (U_minus' : SpaceVec d × sphere (0 : TimeVec n) 1 → ℂ),
          HasTimelikeAsymptotics m (ultrahyperbolicSolution m f a') U_plus U_minus' →
          (∀ q ∈ massShell d n m, a' q = a q) ∧
            ultrahyperbolicSolution m f a' = ultrahyperbolicSolution m f a) := by
  intro a U_minus
  have ha : IsSchwartzOnMassShell m a := isSchwartzOnMassShell_densityFromAsympPlus hn hm f hU
  have hasymp : HasTimelikeAsymptotics m (ultrahyperbolicSolution m f a) U_plus U_minus := by
    have h0 := ultrahyperbolicSolution_timelike_asymp hn hm f ha
    rw [hasTimelikeAsymptotics_iff] at h0 ⊢
    intro θ w
    dsimp only [U_minus]
    rw [← asymptoticCoeffPlus_densityFromAsympPlus hn hm f U_plus θ w]
    exact h0 θ w
  refine ⟨ha, contDiff_ultrahyperbolicSolution hd hn hm f ha,
    ultrahyperbolicOp_ultrahyperbolicSolution hd hn hm f ha, hasymp,
    isZeroInfiniteOrderOnBall_asymptoticCoeffMinus hm f ha, fun a' ha' U_minus' hasymp' ↦ ?_⟩
  have h_eq : ∀ (θ : ball (0 : SpaceVec d) 1) (w : sphere (0 : TimeVec n) 1),
      asymptoticCoeffPlus m f a' θ.1 w = asymptoticCoeffPlus m f a θ.1 w := fun θ w ↦ by
    have h1 := (hasTimelikeAsymptotics_unique_coeffs hm
      (ultrahyperbolicSolution_timelike_asymp hn hm f ha') hasymp' θ w).1
    exact h1.trans (asymptoticCoeffPlus_densityFromAsympPlus hn hm f U_plus θ w).symm
  exact ⟨eqOn_massShell_of_asymptoticCoeffPlus_eq hn hm f h_eq,
    ultrahyperbolicSolution_unique_of_asymptoticCoeffPlus hn hm f h_eq⟩

/-- Theorem 2 (`\label{thm-exist}`, backward prescription `main.tex:258-265`): symmetric inverse
scattering existence and uniqueness from a prescribed backward amplitude
$U_- \in \mathcal{S}(B^d \times S^{n-1})$. -/
theorem theorem_two_exist_unique_of_minus {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {U_minus : SpaceVec d × sphere (0 : TimeVec n) 1 → ℂ}
    (hU : IsZeroInfiniteOrderOnBall d n U_minus) :
    let a := densityFromAsympMinus hn m f U_minus
    let U_plus : SpaceVec d × sphere (0 : TimeVec n) 1 → ℂ :=
      fun q ↦ asymptoticCoeffPlus m f a q.1 q.2
    IsSchwartzOnMassShell m a ∧
      ContDiff ℝ ∞ (ultrahyperbolicSolution m f a) ∧
      (∀ p : SpacetimeVec d n, ultrahyperbolicOp m (ultrahyperbolicSolution m f a) p = f p) ∧
      HasTimelikeAsymptotics m (ultrahyperbolicSolution m f a) U_plus U_minus ∧
      IsZeroInfiniteOrderOnBall d n U_plus ∧
      (∀ (a' : SpacetimeVec d n → ℂ), IsSchwartzOnMassShell m a' →
        ∀ (U_plus' : SpaceVec d × sphere (0 : TimeVec n) 1 → ℂ),
          HasTimelikeAsymptotics m (ultrahyperbolicSolution m f a') U_plus' U_minus →
          (∀ q ∈ massShell d n m, a' q = a q) ∧
            ultrahyperbolicSolution m f a' = ultrahyperbolicSolution m f a) := by
  intro a U_plus
  have ha : IsSchwartzOnMassShell m a := isSchwartzOnMassShell_densityFromAsympMinus hn hm f hU
  have hasymp : HasTimelikeAsymptotics m (ultrahyperbolicSolution m f a) U_plus U_minus := by
    have h0 := ultrahyperbolicSolution_timelike_asymp hn hm f ha
    rw [hasTimelikeAsymptotics_iff] at h0 ⊢
    intro θ w
    dsimp only [U_plus]
    rw [← asymptoticCoeffMinus_densityFromAsympMinus hn hm f U_minus θ w]
    exact h0 θ w
  refine ⟨ha, contDiff_ultrahyperbolicSolution hd hn hm f ha,
    ultrahyperbolicOp_ultrahyperbolicSolution hd hn hm f ha, hasymp,
    isZeroInfiniteOrderOnBall_asymptoticCoeffPlus hm f ha, fun a' ha' U_plus' hasymp' ↦ ?_⟩
  have h_eq : ∀ (θ : ball (0 : SpaceVec d) 1) (w : sphere (0 : TimeVec n) 1),
      asymptoticCoeffMinus m f a' θ.1 w = asymptoticCoeffMinus m f a θ.1 w := fun θ w ↦ by
    have h2 := (hasTimelikeAsymptotics_unique_coeffs hm
      (ultrahyperbolicSolution_timelike_asymp hn hm f ha') hasymp' θ w).2
    exact h2.trans (asymptoticCoeffMinus_densityFromAsympMinus hn hm f U_minus θ w).symm
  exact ⟨eqOn_massShell_of_asymptoticCoeffMinus_eq hn hm f h_eq,
    ultrahyperbolicSolution_unique_of_asymptoticCoeffMinus hn hm f h_eq⟩

end TheoremTwo

section NonVacuity

/-- Joint intended-domain non-vacuity witness for Theorems 1 and 2 on $\mathbb{R}^1 \times
\mathbb{R}^1$ ($m = 1$): constructs nonzero Schwartz source $f \ne 0$, nonzero boundary datum
$U_+ \ne 0$ in $\mathcal{S}(B^1 \times S^0)$, a nontrivial inhomogeneous solution $u \ne 0$
satisfying PDE solvability and timelike asymptotics, and a nontrivial purely homogeneous solution
$u^{a_0} \ne 0$ with $a_0 \in \mathcal{S}(\Sigma_1)$, $a_0 \ne 0$. -/
theorem exists_nonvacuous_timelike_asymptotics_and_scattering :
    (∃ (f : 𝓢(SpacetimeVec 1 1, ℂ))
        (U_plus U_minus : SpaceVec 1 × sphere (0 : TimeVec 1) 1 → ℂ)
        (a : SpacetimeVec 1 1 → ℂ),
      f ≠ 0 ∧ U_plus ≠ 0 ∧ IsZeroInfiniteOrderOnBall 1 1 U_plus ∧
      IsZeroInfiniteOrderOnBall 1 1 U_minus ∧ IsSchwartzOnMassShell 1 a ∧
      ContDiff ℝ ∞ (ultrahyperbolicSolution 1 f a) ∧
      ultrahyperbolicSolution 1 f a ≠ 0 ∧
      (∀ p, ultrahyperbolicOp 1 (ultrahyperbolicSolution 1 f a) p = f p) ∧
      HasTimelikeAsymptotics 1 (ultrahyperbolicSolution 1 f a) U_plus U_minus) ∧
    (∃ a₀ : SpacetimeVec 1 1 → ℂ,
      IsSchwartzOnMassShell 1 a₀ ∧ a₀ ≠ 0 ∧
      ContDiff ℝ ∞ (homogeneousSolution 1 a₀) ∧
      homogeneousSolution 1 a₀ ≠ 0 ∧
      (∀ p, ultrahyperbolicOp 1 (homogeneousSolution 1 a₀) p = 0)) := by
  let ψ_x : ContDiffBump (0 : SpaceVec 1) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ψ_tf : ContDiffBump (0 : TimeVec 1) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ψ_f : SpacetimeVec 1 1 → ℂ := fun p ↦ ((ψ_x p.1 : ℝ) : ℂ) * ((ψ_tf p.2 : ℝ) : ℂ)
  have hψf_cd : ContDiff ℝ ∞ ψ_f :=
    (Complex.ofRealCLM.contDiff.comp (ψ_x.contDiff.comp contDiff_fst)).mul
      (Complex.ofRealCLM.contDiff.comp (ψ_tf.contDiff.comp contDiff_snd))
  have hψf_supp : HasCompactSupport ψ_f := HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : SpaceVec 1) 1).prod (isCompact_closedBall (0 : TimeVec 1) 1))
    fun p hp ↦ ⟨mem_closedBall_zero_iff.mpr (not_lt.mp fun hlt ↦ hp (by
      simp [ψ_f, ψ_x.zero_of_le_dist (by simpa [dist_zero_right] using hlt.le)])),
      mem_closedBall_zero_iff.mpr (not_lt.mp fun hlt ↦ hp (by
        simp [ψ_f, ψ_tf.zero_of_le_dist (by simpa [dist_zero_right] using hlt.le)]))⟩
  let f : 𝓢(SpacetimeVec 1 1, ℂ) := hψf_supp.toSchwartzMap hψf_cd
  have hf0 : f 0 = 1 := by
    change ((ψ_x 0 : ℝ) : ℂ) * ((ψ_tf 0 : ℝ) : ℂ) = 1
    rw [ψ_x.one_of_mem_closedBall (mem_closedBall_self (by norm_num)), Complex.ofReal_one, mul_one]
  have hf_ne : f ≠ 0 := fun h ↦ by
    have h0 : f 0 = 0 := by rw [h]; rfl
    rw [hf0] at h0; norm_num at h0
  let χ : ContDiffBump (0 : SpaceVec 1) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let ψ_t : ContDiffBump (0 : TimeVec 1) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  let U_plus : SpaceVec 1 × sphere (0 : TimeVec 1) 1 → ℂ := fun q ↦ ((χ q.1 : ℝ) : ℂ)
  let Utilde : SpacetimeVec 1 1 → ℂ := fun p ↦ ((χ p.1 : ℝ) : ℂ) * ((ψ_t p.2 : ℝ) : ℂ)
  have hU_ball : IsZeroInfiniteOrderOnBall 1 1 U_plus := by
    rw [isZeroInfiniteOrderOnBall_iff]
    refine ⟨Utilde, (Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp contDiff_fst)).mul
      (Complex.ofRealCLM.contDiff.comp (ψ_t.contDiff.comp contDiff_snd)), fun p hp ↦ ?_,
      fun θ w ↦ ?_⟩
    · refine ⟨mem_closedBall_zero_iff.mpr (not_lt.mp fun hlt ↦ hp ?_), trivial⟩
      have hχ0 : χ p.1 = 0 := χ.zero_of_le_dist (by
        rw [dist_zero_right]; exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans hlt.le)
      simp [Utilde, hχ0]
    · have hψ1 : ψ_t (w : TimeVec 1) = 1 := ψ_t.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, norm_eq_of_mem_sphere]; norm_num [ψ_t])
      dsimp only [Utilde, U_plus]; rw [hψ1, Complex.ofReal_one, mul_one]
  let w₀ : sphere (0 : TimeVec 1) 1 := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).norm_eq_one 0)⟩
  have hU0 : U_plus (0, w₀) = 1 := by
    dsimp [U_plus]
    rw [χ.one_of_mem_closedBall (mem_closedBall_self (by norm_num)), Complex.ofReal_one]
  have hU_ne : U_plus ≠ 0 := fun h ↦ by
    have : U_plus (0, w₀) = 0 := congrFun h (0, w₀)
    rw [hU0] at this; norm_num at this
  have hT2 := theorem_two_exist_unique_of_plus (by norm_num : 1 ≤ 1) (by norm_num : 1 ≤ 1)
    zero_lt_one f hU_ball
  obtain ⟨ha_sch, hu_cd, hu_pde, hu_asymp, hUm_ball, -⟩ := hT2
  let a := densityFromAsympPlus (by norm_num : 1 ≤ 1) 1 f U_plus
  let U_minus : SpaceVec 1 × sphere (0 : TimeVec 1) 1 → ℂ :=
    fun q ↦ asymptoticCoeffMinus 1 f a q.1 q.2
  have hu_ne : ultrahyperbolicSolution 1 f a ≠ 0 := fun hu0 ↦ by
    have hop := hu_pde 0
    rw [hu0, ultrahyperbolicOp_zero, hf0] at hop
    norm_num at hop
  let a₀ := densityFromAsympPlus (by norm_num : 1 ≤ 1) 1 (0 : 𝓢(SpacetimeVec 1 1, ℂ)) U_plus
  have ha₀_sch : IsSchwartzOnMassShell 1 a₀ :=
    isSchwartzOnMassShell_densityFromAsympPlus (by norm_num) zero_lt_one 0 hU_ball
  let θ₀ : ball (0 : SpaceVec 1) 1 := ⟨0, mem_ball_zero_iff.mpr (by norm_num)⟩
  have hplus_a₀ : asymptoticCoeffPlus 1 (0 : 𝓢(SpacetimeVec 1 1, ℂ)) a₀ θ₀.1 w₀ = 1 := by
    rw [asymptoticCoeffPlus_densityFromAsympPlus (by norm_num) zero_lt_one 0 U_plus θ₀ w₀]
    exact hU0
  have ha₀_ne : a₀ ≠ 0 := fun ha0 ↦ by
    have h0 : asymptoticCoeffPlus 1 (0 : 𝓢(SpacetimeVec 1 1, ℂ)) 0 θ₀.1 w₀ = 0 := by
      simp [asymptoticCoeffPlus_def, paperFourierTransform_def]
    rw [ha0, h0] at hplus_a₀; norm_num at hplus_a₀
  have hu₀_ne : homogeneousSolution 1 a₀ ≠ 0 := fun hu0 ↦ by
    have h_zero_asymp : HasTimelikeAsymptotics 1 (0 : SpacetimeVec 1 1 → ℂ) 0 0 := by
      rw [hasTimelikeAsymptotics_iff]; intro _ _
      simpa using (isBigO_zero (fun s : ℝ ↦ s ^ (-(((1 : ℝ) + 1 + 1) / 2))) atTop)
    have h_hom_asymp :=
      homogeneousSolution_timelike_asymp (by norm_num : 1 ≤ 1) zero_lt_one ha₀_sch
    rw [hu0] at h_hom_asymp
    have hc := (hasTimelikeAsymptotics_unique_coeffs zero_lt_one h_hom_asymp h_zero_asymp θ₀ w₀).1
    dsimp only at hc
    rw [hplus_a₀, Pi.zero_apply] at hc
    norm_num at hc
  exact ⟨⟨f, U_plus, U_minus, a, hf_ne, hU_ne, hU_ball, hUm_ball, ha_sch, hu_cd, hu_ne,
      hu_pde, hu_asymp⟩,
    ⟨a₀, ha₀_sch, ha₀_ne,
      contDiff_homogeneousSolution (by norm_num) (by norm_num) zero_lt_one ha₀_sch, hu₀_ne,
      ultrahyperbolicOp_homogeneousSolution (by norm_num) (by norm_num) zero_lt_one ha₀_sch⟩⟩

end NonVacuity

end Papers.arxiv_2210_17413
