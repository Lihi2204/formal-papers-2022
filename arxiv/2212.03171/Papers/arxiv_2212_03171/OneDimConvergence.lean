module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André Pedroso Kowacs, "Exponential Taylor Series", arXiv:2212.03171 (v5),
https://arxiv.org/abs/2212.03171. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2212_03171.OneDimTaylor

/-!
# One-Dimensional Exponential Taylor Convergence and Sharpness at $T / 6$ (`arXiv:2212.03171v5`)

This module establishes the general remainder-vanishing convergence criterion for $C^\infty$
functions, Corollary 1 on uniform and pointwise convergence of the $\lambda = 2\pi i / T$
exponential Taylor expansion on $[x_0 - r, x_0 + r]$ for $0 \le r < T / 6$, the boundary
sharpness counterexample $a(x) = \cos(2\pi x)$ at $x = x_0 + T / 6$, and a positive non-vacuity
witness for Corollary 1 from `arXiv:2212.03171v5`.

## Main declarations

- `tendsto_expTaylorPoly_of_tendsto_sSup_openSegment_on`,
  `tendsto_expTaylorPoly_of_tendsto_sSup_openSegment`: convergence of `expTaylorPoly` to $a(x)$
  when the open-segment remainder supremum bound tends to $0$ (on an open interval $I$ or globally).
- `tendstoUniformlyOn_expTaylorPoly_Icc_of_lt_div_six`,
  `hasSum_expTaylorTerm_of_abs_sub_lt_div_six`, `expTaylorSeriesSum_eq_of_abs_sub_lt_div_six`
  (Corollary 1): uniform convergence on $[x_0 - r, x_0 + r]$ for $0 \le r < T / 6$,
  summability, and series identity
  $a(x) = \sum_{j=0}^\infty \frac{1}{j!} D^{2\pi i / T,(j)} a(x_0) (e^{(2\pi i / T)(x - x_0)} -
  1)^j$
  for $|x - x_0| < T / 6$.
- `not_tendstoUniformlyOn_expTaylorPoly_Icc_div_six`: failure of summability, pointwise convergence,
  and uniform convergence at the endpoint $x = x_0 + T / 6$ for $a(x) = \cos(2\pi x)$, $T = 1$,
  $C_0 = 1$, $k = 1$.
- `exists_oneDim_corollary_witness`: non-vacuity witness showing $a(x) = \cos(2\pi x)$ with
  $T = 1$, $C_0 = 1$, $k = 1$, $x_0 = 0$, $r = 1 / 8 < 1 / 6$ satisfies all hypotheses of
  Corollary 1 with $a(1 / 8) \neq a(0)$.

## Source correspondence

- `main.tex` (`arXiv:2212.03171v5`):
  - Corollary 1 (first claim, lines 86–90):
    `tendsto_expTaylorPoly_of_tendsto_sSup_openSegment_on`,
    `tendsto_expTaylorPoly_of_tendsto_sSup_openSegment`.
  - Corollary 1 (periodic claim, lines 91–94):
    `tendstoUniformlyOn_expTaylorPoly_Icc_of_lt_div_six`,
    `hasSum_expTaylorTerm_of_abs_sub_lt_div_six`,
    `expTaylorSeriesSum_eq_of_abs_sub_lt_div_six`,
    `exists_oneDim_corollary_witness`,
    `not_tendstoUniformlyOn_expTaylorPoly_Icc_div_six`.
-/

namespace Papers.arxiv_2212_03171

public section

open Filter Finset Function Set
open scoped ContDiff Topology

section ConvergenceAndCounterexample

private lemma real_div_factorial_eq (N : ℕ) (hN1 : 1 ≤ N) :
    (N : ℝ) / (N.factorial : ℝ) = 1 / ((N - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN1
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [Nat.add_sub_cancel, hfac]
  field_simp [hm_ne, hm1_ne]

private lemma two_pi_I_div_ne_zero {T : ℝ} (hT : T ≠ 0) :
    (2 * Real.pi * Complex.I / (T : ℂ)) ≠ 0 := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact div_ne_zero (mul_ne_zero h2pi Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hT)

/-- Open-interval version of the remainder-vanishing convergence criterion: if $I \subseteq
\mathbb{R}$ is an open interval containing $x_0, x$, $\lambda \neq 0$, $a \in C^\infty(I)$, and
$\frac{1}{(N - 1)!} \sup_{\xi \in [[x_0, x]]} |D^{\lambda,(N)} a(\xi)\,
(e^{\lambda(x - \xi)} - 1)^{N - 1}| \to 0$ as $N \to \infty$, then the exponential Taylor
polynomials converge to $a(x)$. -/
theorem tendsto_expTaylorPoly_of_tendsto_sSup_openSegment_on {I : Set ℝ} (hIo : IsOpen I)
    (hIc : OrdConnected I) {lam : ℂ} (hlam : lam ≠ 0) {x₀ x : ℝ} (hx₀ : x₀ ∈ I) (hx : x ∈ I)
    {a : ℝ → ℂ} (ha : ContDiffOn ℝ ∞ a I)
    (htendsto : Tendsto (fun N : ℕ ↦ (1 / ((N - 1).factorial : ℝ)) *
      sSup ((fun ξ : ℝ ↦
        ‖iterExpDeriv lam N a ξ * (Complex.exp (lam * (x - ξ)) - 1) ^ (N - 1)‖) ''
          openSegment ℝ x₀ x)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ expTaylorPoly lam N a x₀ x) atTop (𝓝 (a x)) := by
  let B : ℕ → ℝ := fun N ↦ (1 / ((N - 1).factorial : ℝ)) *
    sSup ((fun ξ : ℝ ↦
      ‖iterExpDeriv lam N a ξ * (Complex.exp (lam * (x - ξ)) - 1) ^ (N - 1)‖) ''
        openSegment ℝ x₀ x)
  have hB0 : Tendsto (fun N ↦ (‖lam‖ * |x - x₀|) * B N) atTop (𝓝 0) := by
    rw [← mul_zero (‖lam‖ * |x - x₀|)]
    exact htendsto.const_mul (‖lam‖ * |x - x₀|)
  have hsub0 : Tendsto (fun N ↦ expTaylorPoly lam N a x₀ x - a x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hB0
    filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ hN⟩] with N hN1
    have haN : ContDiffOn ℝ N a I := ha.of_le (by simp)
    have heq := eq_expTaylorPoly_add_expTaylorRemainder hIo hIc haN hlam hN1 le_rfl hx₀ hx
    have hrem := norm_expTaylorRemainder_le_sSup_openSegment hIo hIc haN lam hN1 le_rfl hx₀ hx
    have hdiff : expTaylorPoly lam N a x₀ x - a x = -expTaylorRemainder lam N a x x₀ := by
      rw [heq]; ring
    rw [hdiff, norm_neg]
    refine hrem.trans_eq ?_
    dsimp [B]
    rw [real_div_factorial_eq N hN1]
    ring
  simpa using hsub0.add_const (a x)

/-- If $\lambda \neq 0$, $a \in C^\infty(\mathbb{R})$, and
$\frac{1}{(N - 1)!} \sup_{\xi \in [[x_0, x]]} |D^{\lambda,(N)} a(\xi)\,
(e^{\lambda(x - \xi)} - 1)^{N - 1}| \to 0$ as $N \to \infty$, then the exponential Taylor
polynomials converge to $a(x)$. -/
theorem tendsto_expTaylorPoly_of_tendsto_sSup_openSegment {lam : ℂ} (hlam : lam ≠ 0)
    (x₀ x : ℝ) {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    (htendsto : Tendsto (fun N : ℕ ↦ (1 / ((N - 1).factorial : ℝ)) *
      sSup ((fun ξ : ℝ ↦
        ‖iterExpDeriv lam N a ξ * (Complex.exp (lam * (x - ξ)) - 1) ^ (N - 1)‖) ''
          openSegment ℝ x₀ x)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ expTaylorPoly lam N a x₀ x) atTop (𝓝 (a x)) :=
  tendsto_expTaylorPoly_of_tendsto_sSup_openSegment_on isOpen_univ ordConnected_univ hlam
    (Set.mem_univ x₀) (Set.mem_univ x) (contDiffOn_univ.mpr ha) htendsto

private lemma factorial_add_le_mul_pow (m : ℕ) :
    ∀ d : ℕ, (m + d).factorial ≤ m.factorial * (m + d) ^ d
  | 0 => by simp
  | d + 1 => by
    calc
      (m + (d + 1)).factorial
          = (m + d + 1) * (m + d).factorial := by rw [← Nat.add_assoc, Nat.factorial_succ]
      _ ≤ (m + d + 1) * (m.factorial * (m + d) ^ d) :=
          Nat.mul_le_mul_left _ (factorial_add_le_mul_pow m d)
      _ ≤ (m + d + 1) * (m.factorial * (m + d + 1) ^ d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))
      _ = m.factorial * (m + (d + 1)) ^ (d + 1) := by rw [← Nat.add_assoc, pow_succ]; ring

private lemma factorial_add_div_le_two_pow_mul_pow {m d : ℕ} (hmd : d ≤ m) :
    ((m + d).factorial : ℝ) / (m.factorial : ℝ) ≤ (2 : ℝ) ^ d * (m : ℝ) ^ d := by
  have hfac : ((m + d).factorial : ℝ) ≤ (m.factorial : ℝ) * ((m + d : ℕ) : ℝ) ^ d := by
    exact_mod_cast factorial_add_le_mul_pow m d
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
  have hdiv : ((m + d).factorial : ℝ) / (m.factorial : ℝ) ≤ ((m + d : ℕ) : ℝ) ^ d :=
    (div_le_iff₀ hm_pos).mpr (by linarith)
  have h2m : ((m + d : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : m + d ≤ 2 * m)
  exact hdiv.trans ((pow_le_pow_left₀ (by positivity) h2m d).trans_eq (mul_pow 2 (m : ℝ) d))

private lemma periodic_int_mul_add {f : ℝ → ℂ} {T : ℝ} (hf : Function.Periodic f T) :
    ∀ (z : ℤ) (y : ℝ), f (y + (z : ℝ) * T) = f y := by
  intro z
  induction z using Int.induction_on with
  | zero => intro y; simp
  | succ n ih =>
    intro y
    rw [show y + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (y + ((n : ℤ) : ℝ) * T) + T by
      rw [Int.cast_add, Int.cast_one]; ring, hf, ih]
  | pred n ih =>
    intro y
    rw [← hf (y + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T),
      show (y + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T) + T = y + ((-(n : ℤ) : ℤ) : ℝ) * T by
        rw [Int.cast_sub, Int.cast_one]; ring, ih]

private lemma norm_iterExpDeriv_le_of_periodic_Icc_bound {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic a T) {C₀ : ℝ} {k : ℕ}
    (hbound : ∀ N : ℕ,
      sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv (2 * Real.pi * Complex.I / T) N a ξ‖) '' Set.Icc 0 T) ≤
        C₀ * ((N + k).factorial : ℝ)) :
    0 ≤ C₀ ∧ ∀ (N : ℕ) (ξ : ℝ),
      ‖iterExpDeriv (2 * Real.pi * Complex.I / T) N a ξ‖ ≤ C₀ * ((N + k).factorial : ℝ) := by
  let lam : ℂ := 2 * Real.pi * Complex.I / T
  have hall : ∀ (N : ℕ) (ξ : ℝ), ‖iterExpDeriv lam N a ξ‖ ≤ C₀ * ((N + k).factorial : ℝ) := by
    intro N ξ
    let m : ℤ := ⌊ξ / T⌋
    let ξ' : ℝ := ξ - (m : ℝ) * T
    have hlo : (m : ℝ) * T ≤ ξ := (le_div_iff₀ hT).mp (Int.floor_le (ξ / T))
    have hhi : ξ < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (ξ / T))
    have hξ'_mem : ξ' ∈ Set.Icc 0 T := ⟨by dsimp [ξ']; linarith, by dsimp [ξ']; linarith⟩
    have hbdd : BddAbove ((fun ζ : ℝ ↦ ‖iterExpDeriv lam N a ζ‖) '' Set.Icc 0 T) :=
      (isCompact_Icc.image (continuous_iterExpDeriv_infty ha lam N).norm).bddAbove
    rw [show ξ = ξ' + (m : ℝ) * T by dsimp [ξ']; ring,
      periodic_int_mul_add (periodic_iterExpDeriv hper lam N) m ξ']
    exact (le_csSup hbdd ⟨ξ', hξ'_mem, rfl⟩).trans (hbound N)
  have h0 := hall 0 0; rw [zero_add] at h0
  exact ⟨nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h0) (Nat.cast_pos.mpr k.factorial_pos),
    hall⟩

/-- If $a \in C^\infty(\mathbb{R})$ is $T$-periodic ($T > 0$) and satisfies
$\sup_{\xi \in [0, T]} |D^{2\pi i / T,(N)} a(\xi)| \le C_0 (N + k)!$ for all $N \in \mathbb{N}$,
then for every $0 \le r < T / 6$, the exponential Taylor polynomials with $\lambda = 2\pi i / T$
converge uniformly to $a$ on $[x_0 - r, x_0 + r]$. -/
theorem tendstoUniformlyOn_expTaylorPoly_Icc_of_lt_div_six {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic a T) {C₀ : ℝ} (k : ℕ) (x₀ : ℝ)
    (hbound : ∀ N : ℕ,
      sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv (2 * Real.pi * Complex.I / T) N a ξ‖) '' Set.Icc 0 T) ≤
        C₀ * ((N + k).factorial : ℝ))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < T / 6) :
    TendstoUniformlyOn (fun N x ↦ expTaylorPoly (2 * Real.pi * Complex.I / T) N a x₀ x) a atTop
      (Set.Icc (x₀ - r) (x₀ + r)) := by
  let lam : ℂ := 2 * Real.pi * Complex.I / T
  have hlam : lam ≠ 0 := two_pi_I_div_ne_zero hT.ne'
  obtain ⟨hC₀, hall_bound⟩ := norm_iterExpDeriv_le_of_periodic_Icc_bound ha hT hper hbound
  let q : ℝ := expModulusSup lam r
  have hq0 : 0 ≤ q := expModulusSup_nonneg lam hr0
  have hq1 : q < 1 := expModulusSup_two_pi_I_div_lt_one hT hr0 hr
  let K : ℝ := ‖lam‖ * C₀ * r * (2 : ℝ) ^ (k + 1)
  have hpow_lim : Tendsto (fun m : ℕ ↦ K * ((m : ℝ) ^ (k + 1) * q ^ m)) atTop (𝓝 0) := by
    rw [← mul_zero K]; exact (tendsto_pow_const_mul_const_pow_of_lt_one (k + 1) hq0 hq1).const_mul K
  have hshift_lim : Tendsto (fun N : ℕ ↦ K * (((N - 1 : ℕ) : ℝ) ^ (k + 1) * q ^ (N - 1)))
      atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]; simpa only [Nat.add_sub_cancel] using hpow_lim
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [Filter.eventually_atTop.mpr ⟨k + 2, fun N hN ↦ hN⟩,
    (tendsto_order.mp hshift_lim).2 ε hε] with N hNk hN_lt x hx
  have hN1 : 1 ≤ N := by omega
  have haN : ContDiffOn ℝ N a Set.univ := contDiffOn_univ.mpr (ha.of_le (by simp))
  have heq := eq_expTaylorPoly_add_expTaylorRemainder isOpen_univ ordConnected_univ haN hlam hN1
    le_rfl (Set.mem_univ x₀) (Set.mem_univ x)
  have hrem := norm_expTaylorRemainder_le_expModulusSup isOpen_univ ordConnected_univ haN lam hN1
    le_rfl (Set.mem_univ x₀) (Set.mem_univ x)
  have habs_x : |x - x₀| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hq_le : expModulusSup lam |x - x₀| ≤ q :=
    expModulusSup_mono lam (abs_nonneg (x - x₀)) habs_x
  have hsup_d : sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv lam N a ξ‖) '' openSegment ℝ x₀ x) ≤
      C₀ * ((N + k).factorial : ℝ) :=
    csSup_le ((openSegment_nonempty x₀ x).image _) fun _ ⟨ξ, _, hξ⟩ ↦ hξ ▸ hall_bound N ξ
  let m : ℕ := N - 1
  have hmk : k + 1 ≤ m := by omega
  have hratio : ((N + k).factorial : ℝ) / ((N - 1).factorial : ℝ) * q ^ (N - 1) ≤
      (2 : ℝ) ^ (k + 1) * ((m : ℝ) ^ (k + 1) * q ^ m) := by
    rw [show N + k = m + (k + 1) by omega, (rfl : N - 1 = m)]
    exact (mul_le_mul_of_nonneg_right (factorial_add_div_le_two_pow_mul_pow hmk)
      (pow_nonneg hq0 m)).trans_eq (by ring)
  have hdist_eq : dist (a x) (expTaylorPoly lam N a x₀ x) = ‖expTaylorRemainder lam N a x x₀‖ := by
    rw [dist_eq_norm, show a x - expTaylorPoly lam N a x₀ x = expTaylorRemainder lam N a x x₀ by
      rw [heq]; ring]
  obtain ⟨ξ₀, hξ₀⟩ := openSegment_nonempty x₀ x
  have hsup_nonneg : 0 ≤ sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv lam N a ξ‖) '' openSegment ℝ x₀ x) :=
    (norm_nonneg _).trans (le_csSup
      (bddAbove_norm_iterExpDeriv_openSegment isOpen_univ haN lam le_rfl (Set.subset_univ _))
      ⟨ξ₀, hξ₀, rfl⟩)
  have hmod_pow_nonneg : 0 ≤ expModulusSup lam |x - x₀| ^ (N - 1) :=
    pow_nonneg (expModulusSup_nonneg lam (abs_nonneg _)) (N - 1)
  have hq_pow_le : expModulusSup lam |x - x₀| ^ (N - 1) ≤ q ^ (N - 1) :=
    pow_le_pow_left₀ (expModulusSup_nonneg lam (abs_nonneg _)) hq_le (N - 1)
  have hrem_bound : ‖expTaylorRemainder lam N a x x₀‖ ≤
      K * (((N - 1 : ℕ) : ℝ) ^ (k + 1) * q ^ (N - 1)) := by
    calc
      ‖expTaylorRemainder lam N a x x₀‖
          ≤ (‖lam‖ / ((N - 1).factorial : ℝ)) *
              sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv lam N a ξ‖) '' openSegment ℝ x₀ x) *
              expModulusSup lam |x - x₀| ^ (N - 1) * |x - x₀| := hrem
      _ ≤ (‖lam‖ / ((N - 1).factorial : ℝ)) * (C₀ * ((N + k).factorial : ℝ)) *
            q ^ (N - 1) * r := by gcongr
      _ = (‖lam‖ * C₀ * r) *
            (((N + k).factorial : ℝ) / ((N - 1).factorial : ℝ) * q ^ (N - 1)) := by ring
      _ ≤ (‖lam‖ * C₀ * r) * ((2 : ℝ) ^ (k + 1) * ((m : ℝ) ^ (k + 1) * q ^ m)) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = K * (((N - 1 : ℕ) : ℝ) ^ (k + 1) * q ^ (N - 1)) := by dsimp [K, m]; ring
  exact (hdist_eq.trans_le hrem_bound).trans_lt hN_lt

/-- Under the hypotheses of `tendstoUniformlyOn_expTaylorPoly_Icc_of_lt_div_six`, for every
$x \in \mathbb{R}$ with $|x - x_0| < T / 6$, the exponential Taylor series with
$\lambda = 2\pi i / T$ has sum $a(x)$. -/
theorem hasSum_expTaylorTerm_of_abs_sub_lt_div_six {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic a T) {C₀ : ℝ} (k : ℕ) (x₀ : ℝ)
    (hbound : ∀ N : ℕ,
      sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv (2 * Real.pi * Complex.I / T) N a ξ‖) '' Set.Icc 0 T) ≤
        C₀ * ((N + k).factorial : ℝ))
    {x : ℝ} (hx : |x - x₀| < T / 6) :
    HasSum (expTaylorTerm (2 * Real.pi * Complex.I / T) a x₀ x) (a x) := by
  let lam : ℂ := 2 * Real.pi * Complex.I / T
  obtain ⟨hC₀, hall_bound⟩ := norm_iterExpDeriv_le_of_periodic_Icc_bound ha hT hper hbound
  have hunif := tendstoUniformlyOn_expTaylorPoly_Icc_of_lt_div_six ha hT hper k x₀ hbound
    (abs_nonneg (x - x₀)) hx
  have hx_mem : x ∈ Set.Icc (x₀ - |x - x₀|) (x₀ + |x - x₀|) := by
    have h := abs_le.mp (le_rfl : |x - x₀| ≤ |x - x₀|)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have htendsto : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, expTaylorTerm lam a x₀ x j) atTop
      (𝓝 (a x)) := by
    simpa only [expTaylorPoly_def] using hunif.tendsto_at hx_mem
  let q : ℝ := ‖Complex.exp (lam * (x - x₀)) - 1‖
  have hq0 : 0 ≤ q := norm_nonneg _
  have hq1 : q < 1 := by
    have hx' : |x - x₀| < |T| / 6 := by rwa [abs_of_pos hT]
    simpa only [lam, Complex.ofReal_sub] using
      norm_exp_two_pi_I_div_mul_sub_one_lt_one hT.ne' hx'
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hsum_dom : Summable (fun j : ℕ ↦ C₀ * (2 : ℝ) ^ k * ((j : ℝ) ^ k * q ^ j)) :=
    (summable_pow_mul_geometric_of_norm_lt_one k hq_norm).mul_left (C₀ * (2 : ℝ) ^ k)
  have hsummable : Summable (expTaylorTerm lam a x₀ x) := by
    refine Summable.of_norm_bounded_eventually_nat hsum_dom ?_
    filter_upwards [Filter.eventually_atTop.mpr ⟨k, fun j hj ↦ hj⟩] with j hjk
    have hdiv_le : (1 / (j.factorial : ℝ)) * ((j + k).factorial : ℝ) ≤
        (2 : ℝ) ^ k * (j : ℝ) ^ k := by
      rw [one_div_mul_eq_div]
      exact factorial_add_div_le_two_pow_mul_pow hjk
    rw [expTaylorTerm_def, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast, norm_pow]
    calc
      (1 / (j.factorial : ℝ)) * ‖iterExpDeriv lam j a x₀‖ * q ^ j
          ≤ (1 / (j.factorial : ℝ)) * (C₀ * ((j + k).factorial : ℝ)) * q ^ j := by
        gcongr; exact hall_bound j x₀
      _ = C₀ * ((1 / (j.factorial : ℝ)) * ((j + k).factorial : ℝ)) * q ^ j := by ring
      _ ≤ C₀ * ((2 : ℝ) ^ k * (j : ℝ) ^ k) * q ^ j := by gcongr
      _ = C₀ * (2 : ℝ) ^ k * ((j : ℝ) ^ k * q ^ j) := by ring
  exact hsummable.hasSum_iff_tendsto_nat.mpr htendsto

/-- Under the hypotheses of `hasSum_expTaylorTerm_of_abs_sub_lt_div_six`, for every
$x \in \mathbb{R}$ with $|x - x_0| < T / 6$, the infinite series sum `expTaylorSeriesSum` equals
$a(x)$. -/
theorem expTaylorSeriesSum_eq_of_abs_sub_lt_div_six {a : ℝ → ℂ} (ha : ContDiff ℝ ∞ a)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic a T) {C₀ : ℝ} (k : ℕ) (x₀ : ℝ)
    (hbound : ∀ N : ℕ,
      sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv (2 * Real.pi * Complex.I / T) N a ξ‖) '' Set.Icc 0 T) ≤
        C₀ * ((N + k).factorial : ℝ))
    {x : ℝ} (hx : |x - x₀| < T / 6) :
    expTaylorSeriesSum (2 * Real.pi * Complex.I / T) a x₀ x = a x := by
  rw [expTaylorSeriesSum_def]
  exact (hasSum_expTaylorTerm_of_abs_sub_lt_div_six ha hT hper k x₀ hbound hx).tsum_eq

private lemma prod_range_neg_one_sub_natCast (N : ℕ) :
    ∏ m ∈ Finset.range N, (-1 - (m : ℂ)) = (-1 : ℂ) ^ N * (N.factorial : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]; push_cast; ring

private lemma prod_range_one_sub_natCast_of_two_le {N : ℕ} (hN : 2 ≤ N) :
    ∏ m ∈ Finset.range N, (1 - (m : ℂ)) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < N)) (by norm_num)

private lemma norm_prod_range_one_sub_natCast_le_one (N : ℕ) :
    ‖∏ m ∈ Finset.range N, (1 - (m : ℂ))‖ ≤ 1 := by
  rcases N with _ | _ | m <;> [simp; simp; skip]
  rw [prod_range_one_sub_natCast_of_two_le (by omega : 2 ≤ m + 2), norm_zero]; norm_num

private noncomputable def cosTwoPi : ℝ → ℂ := fun x ↦ Complex.cos (2 * Real.pi * x)

private noncomputable def lamUnit : ℂ := 2 * Real.pi * Complex.I / (1 : ℝ)

private lemma lamUnit_eq : lamUnit = 2 * Real.pi * Complex.I := by
  dsimp [lamUnit]; norm_num

private lemma cosTwoPi_eq_exp_add :
    cosTwoPi = (fun t : ℝ ↦ (1 / 2 : ℂ) * Complex.exp (1 * lamUnit * t)) +
      (fun t : ℝ ↦ (1 / 2 : ℂ) * Complex.exp ((-1 : ℂ) * lamUnit * t)) := by
  ext t; dsimp [cosTwoPi]; rw [lamUnit_eq, Complex.cos]
  rw [show (1 : ℂ) * (2 * Real.pi * Complex.I) * (t : ℂ) =
      (2 * Real.pi * (t : ℂ)) * Complex.I by ring,
    show (-1 : ℂ) * (2 * Real.pi * Complex.I) * (t : ℂ) =
      -(2 * Real.pi * (t : ℂ)) * Complex.I by ring]
  ring

private lemma contDiff_cosTwoPi : ContDiff ℝ ∞ cosTwoPi := by
  have hePos : ContDiff ℝ ∞ (fun t : ℝ ↦ (1 / 2 : ℂ) * Complex.exp (1 * lamUnit * t)) :=
    contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have heNeg : ContDiff ℝ ∞ (fun t : ℝ ↦ (1 / 2 : ℂ) * Complex.exp ((-1 : ℂ) * lamUnit * t)) :=
    contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  exact cosTwoPi_eq_exp_add ▸ hePos.add heNeg

private lemma periodic_cosTwoPi : Function.Periodic cosTwoPi 1 := fun x ↦ by
  dsimp [cosTwoPi]
  rw [show (2 : ℂ) * Real.pi * ((x + 1 : ℝ) : ℂ) = 2 * Real.pi * (x : ℂ) + 2 * Real.pi by
    push_cast; ring, Complex.cos_add_two_pi]

private lemma iterExpDeriv_cosTwoPi (N : ℕ) (ξ : ℝ) :
    iterExpDeriv lamUnit N cosTwoPi ξ =
      (1 / 2 : ℂ) * (∏ m ∈ Finset.range N, (1 - (m : ℂ))) * Complex.exp (1 * lamUnit * ξ) +
        (1 / 2 : ℂ) * ((-1 : ℂ) ^ N * (N.factorial : ℂ)) * Complex.exp ((-1 : ℂ) * lamUnit * ξ)
          := by
  have hlam_ne : lamUnit ≠ 0 := two_pi_I_div_ne_zero one_ne_zero
  have hePos : ContDiff ℝ ∞ (fun t : ℝ ↦ (1 / 2 : ℂ) * Complex.exp (1 * lamUnit * t)) :=
    contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have heNeg : ContDiff ℝ ∞ (fun t : ℝ ↦ (1 / 2 : ℂ) * Complex.exp ((-1 : ℂ) * lamUnit * t)) :=
    contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  rw [cosTwoPi_eq_exp_add, iterExpDeriv_add_of_contDiff_infty lamUnit N hePos heNeg ξ,
    iterExpDeriv_const_mul, iterExpDeriv_const_mul, iterExpDeriv_exp_mul hlam_ne 1 N ξ,
    iterExpDeriv_exp_mul hlam_ne (-1) N ξ, prod_range_neg_one_sub_natCast]
  ring

private lemma sSup_norm_iterExpDeriv_cosTwoPi_le (N : ℕ) :
    sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv lamUnit N cosTwoPi ξ‖) '' Set.Icc 0 1) ≤
      1 * ((N + 1).factorial : ℝ) := by
  refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨ξ, _, rfl⟩
  have hn_pos : ‖Complex.exp (1 * lamUnit * ξ)‖ = 1 := by
    rw [show (1 : ℂ) * lamUnit * (ξ : ℂ) = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I by
      rw [lamUnit_eq]; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hn_neg : ‖Complex.exp ((-1 : ℂ) * lamUnit * ξ)‖ = 1 := by
    rw [show (-1 : ℂ) * lamUnit * (ξ : ℂ) = ((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I by
      rw [lamUnit_eq]; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  dsimp only; rw [iterExpDeriv_cosTwoPi N ξ]
  have hp := norm_prod_range_one_sub_natCast_le_one N
  have hf1 : (1 : ℝ) ≤ ((N + 1).factorial : ℝ) := by exact_mod_cast (N + 1).factorial_pos
  have hf2 : (N.factorial : ℝ) ≤ ((N + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ N)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hn_pos, mul_one, norm_mul, norm_mul, hn_neg, mul_one, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
    show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  linarith

/-- Sharpness counterexample at the closed-interval endpoint $x = x_0 + T / 6$: for the smooth
$1$-periodic function $a(x) = \cos(2\pi x)$ with $T = 1$, $\lambda = 2\pi i / 1$, $x_0 = 0$,
$C_0 = 1$, and $k = 1$, the derivative bound
$\sup_{\xi \in [0, 1]} |D^{\lambda,(N)} a(\xi)| \le 1 \cdot (N + 1)!$ holds for every
$N \in \mathbb{N}$, yet at $x = 1 / 6$ the exponential Taylor series is not summable, its partial
sums do not converge, and `expTaylorPoly` does not converge uniformly to $a$ on
$[0 - 1 / 6, 0 + 1 / 6]$. -/
theorem not_tendstoUniformlyOn_expTaylorPoly_Icc_div_six :
    let a : ℝ → ℂ := fun x ↦ Complex.cos (2 * Real.pi * x)
    let lam : ℂ := 2 * Real.pi * Complex.I / (1 : ℝ)
    ContDiff ℝ ∞ a ∧
      Function.Periodic a 1 ∧
      (∀ N : ℕ, sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv lam N a ξ‖) '' Set.Icc 0 1) ≤
        1 * ((N + 1).factorial : ℝ)) ∧
      ¬ Summable (expTaylorTerm lam a 0 (1 / 6)) ∧
      (¬ ∃ L : ℂ, Tendsto (fun N ↦ expTaylorPoly lam N a 0 (1 / 6)) atTop (𝓝 L)) ∧
      ¬ TendstoUniformlyOn (fun N x ↦ expTaylorPoly lam N a 0 x) a atTop
          (Set.Icc (0 - (1 : ℝ) / 6) (0 + (1 : ℝ) / 6)) := by
  intro a lam
  have hterm_norm : ∀ j : ℕ, 2 ≤ j → ‖expTaylorTerm lam a 0 (1 / 6) j‖ = 1 / 2 := fun j hj ↦ by
    have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hiter0 : (1 / (j.factorial : ℂ)) * iterExpDeriv lam j a 0 =
        (1 / 2 : ℂ) * (-1 : ℂ) ^ j := by
      change (1 / (j.factorial : ℂ)) * iterExpDeriv lamUnit j cosTwoPi 0 = _
      rw [iterExpDeriv_cosTwoPi j 0, prod_range_one_sub_natCast_of_two_le hj]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_add]
      field_simp [hj_ne]
    have hexp_norm : ‖Complex.exp (lam * ((1 / 6 : ℝ) - (0 : ℝ))) - 1‖ = 1 := by
      rw [show ((1 / 6 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) = ((1 / 6 : ℝ) : ℂ) by norm_num]
      change ‖Complex.exp ((2 * Real.pi * Complex.I / ((1 : ℝ) : ℂ)) * ((1 / 6 : ℝ) : ℂ)) - 1‖ = 1
      rw [norm_exp_two_pi_I_div_mul_sub_one_eq one_ne_zero (1 / 6),
        show Real.pi * (1 / 6) / 1 = Real.pi / 6 by ring, Real.sin_pi_div_six]; norm_num
    rw [expTaylorTerm_def, hiter0, norm_mul, norm_pow, hexp_norm, one_pow, mul_one, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, mul_one]; norm_num
  have hnot_tendsto : ¬ ∃ L : ℂ, Tendsto (fun N ↦ expTaylorPoly lam N a 0 (1 / 6)) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hdiff0 : Tendsto (fun N ↦ expTaylorTerm lam a 0 (1 / 6) N) atTop (𝓝 0) := by
      have h := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
      rw [sub_self] at h
      exact h.congr fun N ↦ by rw [Function.comp_apply, expTaylorPoly_succ]; ring
    have hnorm0 : Tendsto (fun N ↦ ‖expTaylorTerm lam a 0 (1 / 6) N‖) atTop (𝓝 0) := by
      simpa using hdiff0.norm
    have hnorm_half : Tendsto (fun N ↦ ‖expTaylorTerm lam a 0 (1 / 6) N‖) atTop (𝓝 (1 / 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ hN⟩] with N hN
      exact (hterm_norm N hN).symm
    have heq : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique hnorm0 hnorm_half
    norm_num at heq
  have hnot_summable : ¬ Summable (expTaylorTerm lam a 0 (1 / 6)) := fun hs ↦
    hnot_tendsto ⟨∑' j, expTaylorTerm lam a 0 (1 / 6) j,
      by simpa only [expTaylorPoly_def] using hs.hasSum.tendsto_sum_nat⟩
  have hnot_unif : ¬ TendstoUniformlyOn (fun N x ↦ expTaylorPoly lam N a 0 x) a atTop
      (Set.Icc (0 - (1 : ℝ) / 6) (0 + (1 : ℝ) / 6)) := fun hunif ↦
    hnot_tendsto ⟨a (1 / 6), hunif.tendsto_at (by norm_num)⟩
  exact ⟨contDiff_cosTwoPi, periodic_cosTwoPi, sSup_norm_iterExpDeriv_cosTwoPi_le,
    hnot_summable, hnot_tendsto, hnot_unif⟩

/-- Non-vacuity witness for Corollary 1 (`tendstoUniformlyOn_expTaylorPoly_Icc_of_lt_div_six` and
`hasSum_expTaylorTerm_of_abs_sub_lt_div_six`): the non-constant smooth $1$-periodic function
$a(x) = \cos(2\pi x)$ with $T = 1$, $C_0 = 1$, $k = 1$, $x_0 = 0$, and $r = 1 / 8 < 1 / 6$
satisfies all hypotheses of Corollary 1, $a(1 / 8) \neq a(0)$, the exponential Taylor
polynomials converge uniformly to $a$ on $[-1 / 8, 1 / 8]$, and the exponential Taylor series
converges to $a(1 / 8)$ at $x = 1 / 8$. -/
theorem exists_oneDim_corollary_witness :
    let a : ℝ → ℂ := fun x ↦ Complex.cos (2 * Real.pi * x)
    let T : ℝ := 1
    let C₀ : ℝ := 1
    let k : ℕ := 1
    let x₀ : ℝ := 0
    let r : ℝ := 1 / 8
    0 < T ∧
      ContDiff ℝ ∞ a ∧
      Function.Periodic a T ∧
      (∀ N : ℕ,
        sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv (2 * Real.pi * Complex.I / T) N a ξ‖) '' Set.Icc 0 T) ≤
          C₀ * ((N + k).factorial : ℝ)) ∧
      0 ≤ r ∧
      r < T / 6 ∧
      |(1 / 8 : ℝ) - x₀| < T / 6 ∧
      a (1 / 8) ≠ a 0 ∧
      TendstoUniformlyOn (fun N x ↦ expTaylorPoly (2 * Real.pi * Complex.I / T) N a x₀ x) a atTop
        (Set.Icc (x₀ - r) (x₀ + r)) ∧
      HasSum (expTaylorTerm (2 * Real.pi * Complex.I / T) a x₀ (1 / 8)) (a (1 / 8)) := by
  intro a T C₀ k x₀ r
  have hx_lt : |(1 / 8 : ℝ) - x₀| < T / 6 := by dsimp [x₀, T]; norm_num
  have hne : a (1 / 8) ≠ a 0 := by
    dsimp [a]
    rw [show (2 : ℂ) * Real.pi * ((1 / 8 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, Real.cos_pi_div_four]
    simp only [mul_zero, Complex.cos_zero]
    intro heq
    have hre : Real.sqrt 2 / 2 = 1 := by simpa using congrArg Complex.re heq
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  exact ⟨zero_lt_one, contDiff_cosTwoPi, periodic_cosTwoPi, sSup_norm_iterExpDeriv_cosTwoPi_le,
    by norm_num, by norm_num, hx_lt, hne,
    tendstoUniformlyOn_expTaylorPoly_Icc_of_lt_div_six contDiff_cosTwoPi zero_lt_one
      periodic_cosTwoPi 1 0 sSup_norm_iterExpDeriv_cosTwoPi_le (by norm_num) (by norm_num),
    hasSum_expTaylorTerm_of_abs_sub_lt_div_six contDiff_cosTwoPi zero_lt_one periodic_cosTwoPi 1 0
      sSup_norm_iterExpDeriv_cosTwoPi_le hx_lt⟩

end ConvergenceAndCounterexample

end

end Papers.arxiv_2212_03171
