module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Chakraborty, "A simple proof of the
   Fundamental Theorem of Algebra", arXiv:2208.04141 (v1), https://arxiv.org/abs/2208.04141v1,
   DOI: https://doi.org/10.4171/EM/484. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Topology.Algebra.Polynomial

/-!
# A Simple Proof of the Fundamental Theorem of Algebra

This module formalizes the proof of the Fundamental Theorem of Algebra given by Bikash Chakraborty
in `arXiv:2208.04141v1` (*Elemente der Mathematik*, 2022).

Given a monic polynomial $p(z) = z^n + a_1 z^{n-1} + \dots + a_n \in \mathbb{C}[z]$ of positive
degree $n \ge 1$, the author defines the sequence of rescaled polynomials
$$p_k(z) := \frac{z \cdot p(k z)}{k^n}
  = z^{n+1} + \frac{a_1}{k} z^n + \dots + \frac{a_n}{k^n} z$$
for $k \ge 1$. Assuming for contradiction that $p$ has no root in $\mathbb{C}$, each $p_k$ has only
a simple zero at $0$. On any circle $|z| = r$ with $r > 0$, $p_k(z)$ converges uniformly to
$z^{n+1}$, which is bounded away from $0$ by $\delta = r^{n+1} > 0$, so $1 / p_k(z)$ converges
uniformly to $1 / z^{n+1}$ on $|z| = r$. Passing to the limit under the circle integral and
evaluating $\oint_{|z|=r} \frac{dz}{p_k(z)} = \frac{2 \pi i \cdot k^n}{p(0)}$ by Cauchy's integral
formula yields $\lim_{k \to \infty} k^n = 0$, a contradiction for $n \ge 1$.

## Main declarations

- `Papers.arxiv_2208_04141.scaledPoly`: the rescaled polynomial
  $p_k(z) = k^{-n} z p(k z) \in \mathbb{C}[z]$.
- `Papers.arxiv_2208_04141.scaledPoly_eval_eq_monomial_add_sum`: the explicit coefficient
  expansion $p_k(z) = z^{n+1} + \sum_{j=0}^{n-1} \frac{a_{n-j}}{k^{n-j}} z^{j+1}$ for monic $p$ of
  degree $n$, accompanied by `scaledPoly_coeff_zero`, `scaledPoly_coeff_succ`,
  `scaledPoly_natDegree`, and `scaledPoly_monic`.
- `Papers.arxiv_2208_04141.scaledPoly_eval_eq_zero_iff`,
  `Papers.arxiv_2208_04141.scaledPoly_rootMultiplicity_zero`, and
  `Papers.arxiv_2208_04141.scaledPoly_rootMultiplicity_of_ne_zero`: if $p$ has no roots in
  $\mathbb{C}$ and $k \neq 0$, then $p_k$ has only a simple zero at $0$ (root multiplicity $1$ at
  $0$ and $0$ everywhere else).
- `Papers.arxiv_2208_04141.tendstoUniformlyOn_scaledPoly_eval`: uniform convergence of
  $p_k(z)$ to $z^{n+1}$ on the circle $|z| = r$.
- `Papers.arxiv_2208_04141.tendstoUniformlyOn_inv_scaledPoly_eval`: uniform convergence of
  $1 / p_k(z)$ to $1 / z^{n+1}$ on the circle $|z| = r$.
- `Papers.arxiv_2208_04141.circleIntegral_inv_scaledPoly_eq`: Cauchy's integral formula evaluation
  $\oint_{|z|=r} \frac{1}{p_k(z)}\,dz = \frac{2\pi i \cdot k^n}{p(0)}$ (equation (1)-(2)).
- `Papers.arxiv_2208_04141.circleIntegral_one_div_pow_succ_eq_intervalIntegral` and
  `Papers.arxiv_2208_04141.circleIntegral_one_div_pow_succ_eq_zero`: the Note showing
  $\oint_{|z|=r} \frac{1}{z^{n+1}}\,dz = \frac{i}{r^n} \int_0^{2\pi} e^{-i n \theta}\,d\theta = 0$
  for $n \ge 1$.
- `Papers.arxiv_2208_04141.exists_root_of_monic_pos_natDegree`: the main theorem proving that
  every monic polynomial $p \in \mathbb{C}[z]$ of positive degree has a root in $\mathbb{C}$.
- `Papers.arxiv_2208_04141.exists_root_of_pos_natDegree`: corollary for any polynomial
  $p \in \mathbb{C}[z]$ of positive degree.

## Source correspondence

- Theorem (unnumbered, `main.tex:34-36`, proof `main.tex:37-45`, equation labels `\label{2}`):
  `exists_root_of_monic_pos_natDegree` (and non-monic corollary `exists_root_of_pos_natDegree`),
  supported by `scaledPoly`, `scaledPoly_eval_eq_monomial_add_sum`, `scaledPoly_coeff_zero`,
  `scaledPoly_coeff_succ`, `scaledPoly_natDegree`, `scaledPoly_monic`,
  `scaledPoly_eval_eq_zero_iff`, `scaledPoly_derivative_eval_zero`,
  `scaledPoly_simple_zero_at_zero`, `scaledPoly_rootMultiplicity_zero`,
  `scaledPoly_rootMultiplicity_of_ne_zero`, `exists_delta_lt_norm_pow_on_sphere`,
  `tendstoUniformlyOn_scaledPoly_eval`, `eventually_half_delta_lt_norm_scaledPoly_on_sphere`,
  `tendstoUniformlyOn_inv_scaledPoly_eval`, `tendsto_circleIntegral_inv_scaledPoly`,
  `circleIntegral_inv_scaledPoly_eq`, and `tendsto_pow_atTop_nhds_zero_of_no_root`.
- Note (`main.tex:46-48`, label `\label{3}`):
  `circleIntegral_one_div_pow_succ_eq_intervalIntegral`,
  `intervalIntegral_exp_neg_I_mul_nat_eq_zero`,
  `circleIntegral_one_div_pow_succ_eq_zero`, and
  `circleIntegral_inv_pow_succ_eq_zero`.

## Formalization Notes

None. (In `main.tex:35` and `main.tex:47`, the author uses the convention
$\mathbb{N} = \{1, 2, \dots\}$ for the degree $n$ of a non-constant monic polynomial
$p(z) = z^n + a_1 z^{n-1} + \dots + a_n$, so in Lean's $0$-indexed `ℕ` the hypothesis is stated
explicitly as `0 < p.natDegree` / `0 < n`.)
-/

public section

namespace Papers.arxiv_2208_04141

open Complex Filter MeasureTheory Metric Polynomial Real Set
open scoped Polynomial Real Topology

/-- The rescaled polynomial $p_k(z) := \frac{z \cdot p(k z)}{k^n} \in \mathbb{C}[z]$ associated to
a polynomial $p \in \mathbb{C}[z]$ of degree $n = \mathrm{natDegree}(p)$ and a complex scale
parameter $k \in \mathbb{C}$ (`main.tex:40`). -/
noncomputable def scaledPoly (p : ℂ[X]) (k : ℂ) : ℂ[X] :=
  C ((k ^ p.natDegree)⁻¹) * (X * p.comp (C k * X))

theorem scaledPoly_def (p : ℂ[X]) (k : ℂ) :
    scaledPoly p k = C ((k ^ p.natDegree)⁻¹) * (X * p.comp (C k * X)) := by
  rfl

/-- Evaluating `scaledPoly p k` at $z \in \mathbb{C}$ gives $\frac{z \cdot p(k z)}{k^n}$
(`main.tex:40`). -/
@[simp]
theorem scaledPoly_eval (p : ℂ[X]) (k z : ℂ) :
    (scaledPoly p k).eval z = z * p.eval (k * z) / k ^ p.natDegree := by
  simp only [scaledPoly, eval_mul, eval_C, eval_X, eval_comp]
  ring

/-- Expansion of $p_k(z) = \frac{z \cdot p(k z)}{k^n}$ into its leading term $z^{n+1}$ and lower
degree terms $\sum_{j=0}^{n-1} \frac{a_{n-j}}{k^{n-j}} z^{j+1}$ for a monic polynomial $p$ of
degree $n$ (`main.tex:40`). -/
theorem scaledPoly_eval_eq_monomial_add_sum {p : ℂ[X]} (hp : p.Monic) {k : ℂ} (hk : k ≠ 0)
    (z : ℂ) :
    (scaledPoly p k).eval z =
      z ^ (p.natDegree + 1) +
        ∑ j ∈ Finset.range p.natDegree, p.coeff j / k ^ (p.natDegree - j) * z ^ (j + 1) := by
  rw [scaledPoly_eval, p.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
  have hlead : p.coeff p.natDegree = 1 := hp.coeff_natDegree
  rw [hlead, one_mul, mul_add, add_div]
  congr 1
  · rw [mul_pow, mul_comm z (k ^ p.natDegree * z ^ p.natDegree), mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hk), pow_succ]
  · rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ p.natDegree := Nat.le_of_lt (Finset.mem_range.mp hj)
    have hpow : k ^ p.natDegree = k ^ (p.natDegree - j) * k ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [mul_pow, hpow]
    have hkj : k ^ j ≠ 0 := pow_ne_zero j hk
    calc
      z * (p.coeff j * (k ^ j * z ^ j)) / (k ^ (p.natDegree - j) * k ^ j)
        = (p.coeff j * (z ^ j * z)) * k ^ j / (k ^ (p.natDegree - j) * k ^ j) := by ring
      _ = (p.coeff j * (z ^ j * z)) / k ^ (p.natDegree - j) := by
        rw [mul_div_mul_right _ _ hkj]
      _ = p.coeff j / k ^ (p.natDegree - j) * z ^ (j + 1) := by
        rw [pow_succ, mul_div_right_comm]

/-- If $p$ has no roots in $\mathbb{C}$ and $k \neq 0$, then $p_k(z) = 0$ if and only if $z = 0$
(`main.tex:40-41`). -/
theorem scaledPoly_eval_eq_zero_iff {p : ℂ[X]} (hno : ∀ w : ℂ, p.eval w ≠ 0) {k : ℂ}
    (hk : k ≠ 0) (z : ℂ) :
    (scaledPoly p k).eval z = 0 ↔ z = 0 := by
  rw [scaledPoly_eval, div_eq_zero_iff, mul_eq_zero]
  have hkn : k ^ p.natDegree ≠ 0 := pow_ne_zero _ hk
  have hpz : p.eval (k * z) ≠ 0 := hno (k * z)
  tauto

/-- The formal derivative of $p_k$ evaluated at $0$ is $\frac{p(0)}{k^n}$, which is non-zero when
$p(0) \neq 0$ and $k \neq 0$, confirming that $0$ is a simple zero of $p_k$ (`main.tex:41`). -/
theorem scaledPoly_derivative_eval_zero (p : ℂ[X]) (k : ℂ) :
    (derivative (scaledPoly p k)).eval 0 = p.eval 0 / k ^ p.natDegree := by
  simp [scaledPoly, derivative_mul, div_eq_inv_mul]

/-- The constant term of $p_k(z)$ is $0$ (`main.tex:40`). -/
@[simp]
theorem scaledPoly_coeff_zero (p : ℂ[X]) (k : ℂ) :
    (scaledPoly p k).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, scaledPoly_eval, zero_mul, zero_div]

/-- For every $j \in \mathbb{N}$, the coefficient of $z^{j+1}$ in $p_k(z)$ is
$\frac{p_j \cdot k^j}{k^n}$, where $p_j = \mathrm{coeff}(p, j)$ (`main.tex:40`). -/
theorem scaledPoly_coeff_succ (p : ℂ[X]) (k : ℂ) (j : ℕ) :
    (scaledPoly p k).coeff (j + 1) = p.coeff j * k ^ j / k ^ p.natDegree := by
  simp only [scaledPoly, coeff_C_mul, coeff_X_mul, comp_C_mul_X_coeff]
  ring

/-- If $p$ is monic and $k \neq 0$, then $p_k$ has degree $\mathrm{natDegree}(p) + 1$
(`main.tex:40`). -/
theorem scaledPoly_natDegree {p : ℂ[X]} (hp : p.Monic) {k : ℂ} (hk : k ≠ 0) :
    (scaledPoly p k).natDegree = p.natDegree + 1 := by
  have hlead : (scaledPoly p k).coeff (p.natDegree + 1) = 1 := by
    rw [scaledPoly_coeff_succ, hp.coeff_natDegree, one_mul, div_self (pow_ne_zero _ hk)]
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
    (le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero))
  cases m with
  | zero => omega
  | succ j =>
    rw [scaledPoly_coeff_succ, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, zero_div]

/-- If $p$ is monic and $k \neq 0$, then $p_k$ is monic (`main.tex:40`). -/
theorem scaledPoly_monic {p : ℂ[X]} (hp : p.Monic) {k : ℂ} (hk : k ≠ 0) :
    (scaledPoly p k).Monic := by
  rw [Monic.def, leadingCoeff, scaledPoly_natDegree hp hk, scaledPoly_coeff_succ,
    hp.coeff_natDegree, one_mul, div_self (pow_ne_zero _ hk)]

/-- If $p$ has no roots in $\mathbb{C}$ and $k \neq 0$, then $0$ is a simple root of $p_k$:
$p_k(0) = 0$ and $p_k'(0) \neq 0$ (`main.tex:40-41`). -/
theorem scaledPoly_simple_zero_at_zero {p : ℂ[X]} (hno : ∀ w : ℂ, p.eval w ≠ 0) {k : ℂ}
    (hk : k ≠ 0) :
    (scaledPoly p k).eval 0 = 0 ∧ (derivative (scaledPoly p k)).eval 0 ≠ 0 := by
  refine ⟨by simp, ?_⟩
  rw [scaledPoly_derivative_eval_zero]
  exact div_ne_zero (hno 0) (pow_ne_zero _ hk)

/-- If $p$ has no roots in $\mathbb{C}$ and $k \neq 0$, then $p_k \neq 0$ (`main.tex:40-41`). -/
theorem scaledPoly_ne_zero {p : ℂ[X]} (hno : ∀ w : ℂ, p.eval w ≠ 0) {k : ℂ} (hk : k ≠ 0) :
    scaledPoly p k ≠ 0 := by
  intro h0
  have hev : (scaledPoly p k).eval 1 = 0 := by simp [h0]
  rw [scaledPoly_eval_eq_zero_iff hno hk] at hev
  exact one_ne_zero hev

/-- If $p$ has no roots in $\mathbb{C}$ and $k \neq 0$, then the root multiplicity of $p_k$ at $0$
equals $1$ (`main.tex:41`: "$p_k$ have only simple zero at $0$"). -/
theorem scaledPoly_rootMultiplicity_zero {p : ℂ[X]} (hno : ∀ w : ℂ, p.eval w ≠ 0) {k : ℂ}
    (hk : k ≠ 0) :
    (scaledPoly p k).rootMultiplicity 0 = 1 := by
  have hne : scaledPoly p k ≠ 0 := scaledPoly_ne_zero hno hk
  obtain ⟨h0, hderiv0⟩ := scaledPoly_simple_zero_at_zero hno hk
  have hpos : 0 < (scaledPoly p k).rootMultiplicity 0 :=
    (rootMultiplicity_pos hne).mpr h0
  have hnot_gt : ¬ 1 < (scaledPoly p k).rootMultiplicity 0 := by
    rw [one_lt_rootMultiplicity_iff_isRoot hne]
    exact fun ⟨_, hd⟩ ↦ hderiv0 hd
  omega

/-- If $p$ has no roots in $\mathbb{C}$ and $k \neq 0$, then the root multiplicity of $p_k$ at any
$z \neq 0$ is $0$ (`main.tex:41`: "$p_k$ have only simple zero at $0$"). -/
theorem scaledPoly_rootMultiplicity_of_ne_zero {p : ℂ[X]} (hno : ∀ w : ℂ, p.eval w ≠ 0) {k : ℂ}
    (hk : k ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    (scaledPoly p k).rootMultiplicity z = 0 :=
  rootMultiplicity_eq_zero fun hroot ↦ hz ((scaledPoly_eval_eq_zero_iff hno hk z).mp hroot)

/-- On the circle $|z| = r$, $|z^m| = r^m$ (`main.tex:41`). -/
theorem norm_pow_eq_on_sphere {r : ℝ} (m : ℕ) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) r) :
    ‖z ^ m‖ = r ^ m := by
  rw [mem_sphere_zero_iff_norm] at hz
  rw [norm_pow, hz]

/-- Explicit witness for the paper's separation statement (`main.tex:41`): on $|z| = r$ ($r > 0$),
there exists $\delta > 0$ such that $|z^{n+1}| > \delta$ for all $|z| = r$. -/
theorem exists_delta_lt_norm_pow_on_sphere {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∃ δ > 0, ∀ z ∈ sphere (0 : ℂ) r, δ < ‖z ^ (n + 1)‖ := by
  refine ⟨r ^ (n + 1) / 2, half_pos (pow_pos hr (n + 1)), fun z hz ↦ ?_⟩
  rw [norm_pow_eq_on_sphere (n + 1) hz]
  exact half_lt_self (pow_pos hr (n + 1))

/-- Quantitative uniform bound for the difference $|p_k(z) - z^{n+1}|$ on the circle $|z| = r$
(`main.tex:40-41`): for every $k \ge 1$ and $|z| = r$ ($r \ge 0$),
$$|p_k(z) - z^{n+1}| \le \frac{1}{k} \sum_{j=0}^{n-1} |a_{n-j}| r^{j+1}.$$ -/
theorem norm_scaledPoly_sub_pow_le_on_sphere {p : ℂ[X]} (hp : p.Monic) {r : ℝ} (hr : 0 ≤ r)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) r) :
    ‖(scaledPoly p (k : ℂ)).eval z - z ^ (p.natDegree + 1)‖ ≤
      (∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖ * r ^ (j + 1)) / (k : ℝ) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_real_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  rw [scaledPoly_eval_eq_monomial_add_sum hp hk0 z, add_sub_cancel_left]
  rw [mem_sphere_zero_iff_norm] at hz
  rw [Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj_lt : j < p.natDegree := Finset.mem_range.mp hj
  have hsub_pos : 1 ≤ p.natDegree - j := Nat.le_sub_of_add_le (by omega)
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_pow, hz]
  rw [div_mul_eq_mul_div]
  gcongr
  simpa using pow_le_pow_right₀ hk_real_ge_one hsub_pos

/-- As $k \to \infty$ in $\mathbb{N}$, the sequence of polynomials $p_k(z)$ converges uniformly to
$z^{n+1}$ on the circle $|z| = r$ (`main.tex:41`). -/
theorem tendstoUniformlyOn_scaledPoly_eval {p : ℂ[X]} (hp : p.Monic) {r : ℝ} (hr : 0 ≤ r) :
    TendstoUniformlyOn (fun k : ℕ ↦ fun z : ℂ ↦ (scaledPoly p (k : ℂ)).eval z)
      (fun z : ℂ ↦ z ^ (p.natDegree + 1)) atTop (sphere (0 : ℂ) r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set C : ℝ := ∑ j ∈ Finset.range p.natDegree, ‖p.coeff j‖ * r ^ (j + 1)
  have hlim : Tendsto (fun k : ℕ ↦ C / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hlim).2 ε hε] with k hk1 hkε z hz
  rw [dist_comm, dist_eq_norm]
  exact (norm_scaledPoly_sub_pow_le_on_sphere hp hr hk1 hz).trans_lt hkε

/-- Because $p_k(z) \to z^{n+1}$ uniformly on $|z| = r$ and $|z^{n+1}| > \delta$ on $|z| = r$,
there exists $N \in \mathbb{N}$ such that $|p_k(z)| > \delta / 2$ for all $k \ge N$ and all
$|z| = r$ (`main.tex:41`). -/
theorem eventually_half_delta_lt_norm_scaledPoly_on_sphere {p : ℂ[X]} (hp : p.Monic) {r : ℝ}
    (hr : 0 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ z ∈ sphere (0 : ℂ) r, δ < ‖z ^ (p.natDegree + 1)‖) :
    ∀ᶠ k : ℕ in atTop, ∀ z ∈ sphere (0 : ℂ) r, δ / 2 < ‖(scaledPoly p (k : ℂ)).eval z‖ := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_scaledPoly_eval hp hr)
    (δ / 2) (half_pos hδ)
  filter_upwards [hunif] with k hk z hz
  have hdist : ‖z ^ (p.natDegree + 1) - (scaledPoly p (k : ℂ)).eval z‖ < δ / 2 := by
    simpa [dist_eq_norm] using hk z hz
  have htri :
      ‖z ^ (p.natDegree + 1)‖ - ‖(scaledPoly p (k : ℂ)).eval z‖ ≤
        ‖z ^ (p.natDegree + 1) - (scaledPoly p (k : ℂ)).eval z‖ :=
    norm_sub_norm_le _ _
  have hz_gt : δ < ‖z ^ (p.natDegree + 1)‖ := hbound z hz
  linarith

/-- Consequently, $\left\{\frac{1}{p_k(z)}\right\}_{k=1}^\infty$ converges uniformly to
$\frac{1}{z^{n+1}}$ on the circle $|z| = r$ (`main.tex:41`). -/
theorem tendstoUniformlyOn_inv_scaledPoly_eval {p : ℂ[X]} (hp : p.Monic) {r : ℝ} (hr : 0 < r) :
    TendstoUniformlyOn (fun k : ℕ ↦ fun z : ℂ ↦ ((scaledPoly p (k : ℂ)).eval z)⁻¹)
      (fun z : ℂ ↦ (z ^ (p.natDegree + 1))⁻¹) atTop (sphere (0 : ℂ) r) := by
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := exists_delta_lt_norm_pow_on_sphere hr p.natDegree
  have hhalf := eventually_half_delta_lt_norm_scaledPoly_on_sphere hp hr.le hδ_pos hδ_bound
  have hunif := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_scaledPoly_eval hp hr.le)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hη : 0 < ε * (δ * (δ / 2)) := mul_pos hε (mul_pos hδ_pos (half_pos hδ_pos))
  filter_upwards [hhalf, hunif (ε * (δ * (δ / 2))) hη] with k hk_norm hk_dist z hz
  have hznorm : δ < ‖z ^ (p.natDegree + 1)‖ := hδ_bound z hz
  have hpknorm : δ / 2 < ‖(scaledPoly p (k : ℂ)).eval z‖ := hk_norm z hz
  have hzne : z ^ (p.natDegree + 1) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hznorm
    linarith
  have hpkne : (scaledPoly p (k : ℂ)).eval z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hpknorm
    linarith
  rw [dist_eq_norm, inv_sub_inv' hzne hpkne, norm_mul, norm_mul, norm_inv, norm_inv]
  have hdiff : ‖(scaledPoly p (k : ℂ)).eval z - z ^ (p.natDegree + 1)‖ < ε * (δ * (δ / 2)) := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact hk_dist z hz
  have hinv1 : ‖z ^ (p.natDegree + 1)‖⁻¹ ≤ δ⁻¹ :=
    inv_anti₀ hδ_pos hznorm.le
  have hinv2 : ‖(scaledPoly p (k : ℂ)).eval z‖⁻¹ ≤ (δ / 2)⁻¹ :=
    inv_anti₀ (half_pos hδ_pos) hpknorm.le
  calc
    ‖z ^ (p.natDegree + 1)‖⁻¹ * ‖(scaledPoly p (k : ℂ)).eval z - z ^ (p.natDegree + 1)‖ *
        ‖(scaledPoly p (k : ℂ)).eval z‖⁻¹
      ≤ δ⁻¹ * ‖(scaledPoly p (k : ℂ)).eval z - z ^ (p.natDegree + 1)‖ * (δ / 2)⁻¹ := by
        gcongr
    _ < δ⁻¹ * (ε * (δ * (δ / 2))) * (δ / 2)⁻¹ := by
        have hδinv : 0 < δ⁻¹ := inv_pos.mpr hδ_pos
        have hδ2inv : 0 < (δ / 2)⁻¹ := inv_pos.mpr (half_pos hδ_pos)
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdiff hδinv) hδ2inv
    _ = ε := by
        have h1 : δ ≠ 0 := hδ_pos.ne'
        have h2 : δ / 2 ≠ 0 := (half_pos hδ_pos).ne'
        field_simp [h1, h2]

/-- Equation (1) (`main.tex:41`, first `\label{2}`):
$$\lim_{k \to \infty} \oint_{|z|=r} \frac{1}{p_k(z)}\,dz
  = \oint_{|z|=r} \frac{1}{z^{n+1}}\,dz.$$ -/
theorem tendsto_circleIntegral_inv_scaledPoly {p : ℂ[X]} (hp : p.Monic) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ ↦ ∮ z in C(0, r), ((scaledPoly p (k : ℂ)).eval z)⁻¹) atTop
      (𝓝 (∮ z in C(0, r), (z ^ (p.natDegree + 1))⁻¹)) := by
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := exists_delta_lt_norm_pow_on_sphere hr p.natDegree
  have hhalf := eventually_half_delta_lt_norm_scaledPoly_on_sphere hp hr.le hδ_pos hδ_bound
  refine (tendstoUniformlyOn_inv_scaledPoly_eval hp hr).tendsto_circleIntegral_of_continuousOn
    hr.le ?_
  filter_upwards [hhalf] with k hk
  refine (scaledPoly p (k : ℂ)).continuousOn.inv₀ fun z hz ↦ ?_
  have hpos := hk z hz
  intro h0
  rw [h0, norm_zero] at hpos
  linarith

/-- Note (`main.tex:46-48`), first equality:
$$\oint_{|z|=r} \frac{1}{z^{n+1}}\,dz
  = \frac{i}{r^n} \int_0^{2\pi} e^{-i n \theta}\,d\theta.$$ -/
theorem circleIntegral_one_div_pow_succ_eq_intervalIntegral {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    (∮ z in C(0, r), (1 / z ^ (n + 1) : ℂ)) =
      (I / (r : ℂ) ^ n) * ∫ θ : ℝ in 0..2 * π, exp (-I * (n : ℂ) * (θ : ℂ)) := by
  rw [circleIntegral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  have hexp : exp ((θ : ℂ) * I) ≠ 0 := exp_ne_zero _
  rw [deriv_circleMap, circleMap_zero]
  simp only [smul_eq_mul, one_div]
  rw [mul_pow, ← Complex.exp_nat_mul]
  have htheta : (↑(n + 1) : ℂ) * ((θ : ℂ) * I) = (θ : ℂ) * I + (n : ℂ) * ((θ : ℂ) * I) := by
    push_cast
    ring
  have hneg : -I * (n : ℂ) * (θ : ℂ) = -((n : ℂ) * ((θ : ℂ) * I)) := by ring
  rw [htheta, Complex.exp_add, hneg, Complex.exp_neg, pow_succ]
  field_simp [hrC, hexp]

/-- For every positive natural number $n \ge 1$, the parametric integral
$\int_0^{2\pi} e^{-i n \theta}\,d\theta$ vanishes (`main.tex:47`). -/
theorem intervalIntegral_exp_neg_I_mul_nat_eq_zero {n : ℕ} (hn : 0 < n) :
    (∫ θ : ℝ in 0..2 * π, exp (-I * (n : ℂ) * (θ : ℂ))) = 0 := by
  have hnC : -I * (n : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Nat.cast_ne_zero.mpr hn.ne')
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun t : ℝ ↦ exp (-I * (n : ℂ) * (t : ℂ)) / (-I * (n : ℂ)))
        (exp (-I * (n : ℂ) * (θ : ℂ))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ -I * (n : ℂ) * (t : ℂ)) (-I * (n : ℂ)) θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (-I * (n : ℂ))
    have h2 := (h1.cexp).div_const (-I * (n : ℂ))
    exact h2.congr_deriv (mul_div_cancel_right₀ _ hnC)
  have hint : IntervalIntegrable (fun θ : ℝ ↦ exp (-I * (n : ℂ) * (θ : ℂ))) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ exp (-I * (n : ℂ) * (θ : ℂ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hrew : -I * (n : ℂ) * ((2 * π : ℝ) : ℂ) = ((-(n : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  have hperiod : exp (-I * (n : ℂ) * ((2 * π : ℝ) : ℂ)) = 1 := by
    rw [hrew, exp_int_mul_two_pi_mul_I]
  rw [hperiod, ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

/-- Note (`main.tex:46-48`): for any $r \neq 0$ and $n \ge 1$,
$$\oint_{|z|=r} \frac{1}{z^{n+1}}\,dz
  = \frac{i}{r^n} \int_0^{2\pi} e^{-i n \theta}\,d\theta = 0.$$ -/
theorem circleIntegral_one_div_pow_succ_eq_zero {r : ℝ} (hr : r ≠ 0) {n : ℕ} (hn : 0 < n) :
    (∮ z in C(0, r), (1 / z ^ (n + 1) : ℂ)) = 0 := by
  rw [circleIntegral_one_div_pow_succ_eq_intervalIntegral hr n,
    intervalIntegral_exp_neg_I_mul_nat_eq_zero hn, mul_zero]

/-- Rewriting $\oint_{|z|=r} (z^{n+1})^{-1}\,dz = 0$ for $n \ge 1$ (`main.tex:47`). -/
theorem circleIntegral_inv_pow_succ_eq_zero (r : ℝ) {n : ℕ} (hn : 0 < n) :
    (∮ z in C(0, r), (z ^ (n + 1))⁻¹) = 0 := by
  by_cases hr : r = 0
  · subst hr
    exact circleIntegral.integral_radius_zero _ _
  · simpa only [one_div] using circleIntegral_one_div_pow_succ_eq_zero hr hn

/-- Cauchy's integral formula evaluation (`main.tex:42`, second `\label{2}`): assuming $p$ has no
roots in $\mathbb{C}$, for every $k \in \mathbb{C}$ and $r > 0$,
$$\oint_{|z|=r} \frac{1}{p_k(z)}\,dz = \frac{2\pi i \cdot k^n}{p(0)}.$$ -/
theorem circleIntegral_inv_scaledPoly_eq {p : ℂ[X]} (hno : ∀ w : ℂ, p.eval w ≠ 0) (k : ℂ)
    {r : ℝ} (hr : 0 < r) :
    (∮ z in C(0, r), ((scaledPoly p k).eval z)⁻¹) =
      2 * π * I * k ^ p.natDegree / p.eval 0 := by
  set f : ℂ → ℂ := fun z ↦ k ^ p.natDegree / p.eval (k * z)
  have hf_diff : Differentiable ℂ f := by
    refine Differentiable.div (differentiable_const _) ?_ fun z ↦ hno (k * z)
    exact p.differentiable.comp (differentiable_id.const_mul k)
  have hcongr : EqOn (fun z : ℂ ↦ ((scaledPoly p k).eval z)⁻¹)
      (fun z : ℂ ↦ (z - 0)⁻¹ • f z) (sphere (0 : ℂ) r) := by
    intro z _
    simp only [scaledPoly_eval, f, sub_zero, smul_eq_mul, inv_div]
    ring
  rw [circleIntegral.integral_congr hr.le hcongr,
    hf_diff.differentiableOn.circleIntegral_sub_inv_smul (mem_ball_self hr)]
  simp only [f, smul_eq_mul, mul_zero]
  ring

/-- Equation (2)-(3) (`main.tex:42-43`): under the hypothesis that a monic polynomial $p$ of
positive degree $n$ has no roots in $\mathbb{C}$, combining the uniform convergence of
$\oint_{|z|=r} \frac{dz}{p_k(z)}$ with Cauchy's integral formula yields
$$\lim_{k \to \infty} \frac{2\pi i \cdot k^n}{p(0)} = 0
  \quad\text{and hence}\quad \lim_{k \to \infty} k^n = 0.$$ -/
theorem tendsto_pow_atTop_nhds_zero_of_no_root {p : ℂ[X]} (hp : p.Monic) (hn : 0 < p.natDegree)
    (hno : ∀ w : ℂ, p.eval w ≠ 0) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ p.natDegree) atTop (𝓝 0) := by
  have hlim_int := tendsto_circleIntegral_inv_scaledPoly hp zero_lt_one
  rw [circleIntegral_inv_pow_succ_eq_zero 1 hn] at hlim_int
  have hlim_cauchy :
      Tendsto (fun k : ℕ ↦ 2 * (π : ℂ) * I * (k : ℂ) ^ p.natDegree / p.eval 0) atTop (𝓝 0) := by
    refine hlim_int.congr fun k ↦ ?_
    exact circleIntegral_inv_scaledPoly_eq hno (k : ℂ) zero_lt_one
  have hlim_powC : Tendsto (fun k : ℕ ↦ (k : ℂ) ^ p.natDegree) atTop (𝓝 0) := by
    have hmul := hlim_cauchy.const_mul (p.eval 0 / (2 * (π : ℂ) * I))
    rw [mul_zero] at hmul
    refine hmul.congr fun k ↦ ?_
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hp0 : p.eval 0 ≠ 0 := hno 0
    field_simp [hpi, hp0, I_ne_zero]
  simpa [Complex.norm_natCast] using hlim_powC.norm

/-- **Fundamental Theorem of Algebra** (`main.tex:34-36`, Theorem):
Every monic polynomial $p(z) = z^n + a_1 z^{n-1} + \dots + a_n \in \mathbb{C}[z]$ of positive
degree $n \ge 1$ has a zero in $\mathbb{C}$, proved via Chakraborty's rescaled Cauchy integral
argument (`main.tex:37-45`). -/
theorem exists_root_of_monic_pos_natDegree {p : ℂ[X]} (hp : p.Monic) (hn : 0 < p.natDegree) :
    ∃ z : ℂ, p.IsRoot z := by
  by_contra hno_ex
  push Not at hno_ex
  have htendsto_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ p.natDegree) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_no_root hp hn hno_ex
  have htendsto_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ p.natDegree) atTop atTop :=
    (tendsto_pow_atTop hn.ne').comp tendsto_natCast_atTop_atTop
  exact not_tendsto_nhds_of_tendsto_atTop htendsto_atTop 0 htendsto_zero

/-- Corollary of `exists_root_of_monic_pos_natDegree` for arbitrary polynomials
$p \in \mathbb{C}[z]$ of positive degree: dividing by the non-zero leading coefficient reduces to a
monic polynomial of the same degree. -/
theorem exists_root_of_pos_natDegree {p : ℂ[X]} (hn : 0 < p.natDegree) :
    ∃ z : ℂ, p.IsRoot z := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hn
  set q : ℂ[X] := C p.leadingCoeff⁻¹ * p
  have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hq_monic : q.Monic := by
    rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlead]
  have hq_deg : 0 < q.natDegree := by
    rw [natDegree_mul (C_ne_zero.mpr (inv_ne_zero hlead)) hp0, natDegree_C, zero_add]
    exact hn
  obtain ⟨z, hz⟩ := exists_root_of_monic_pos_natDegree hq_monic hq_deg
  refine ⟨z, ?_⟩
  rw [IsRoot.def, eval_mul, eval_C, mul_eq_zero] at hz
  exact hz.resolve_left (inv_ne_zero hlead)

end Papers.arxiv_2208_04141

end
