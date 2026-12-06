module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Zoltán Kiss, Péter L. Simon, "On
   parameter identifiability in network-based epidemic models", arXiv:2208.07543,
   https://arxiv.org/abs/2208.07543. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2208_07543.Defs
public import Papers.arxiv_2208_07543.PairwiseSIR
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Monotonicity, Range, and Weak Unidentifiability in the Pairwise SIR Model

Formalizes Proposition 1 of Section 4 in Kiss and Simon (`arXiv:2208.07543`) and its weak
unidentifiability corollary: there exists $0 < \overline{a} < 1$ such that whenever
$s_\infty \in (\overline{a}, 1)$, the reduced curve $f(n)$ is strictly increasing on $(2, \infty)$
with image $(f_2, f_\infty)$, and consequently the approximate solution sets
$\{n > 2 \mid |f(n) - f_\infty| < \varepsilon\}$ (for every $\varepsilon > 0$),
$\{n > 2 \mid |f(n) - f(n^*)| < \varepsilon\}$ (for $\varepsilon \ge f_\infty - f(n^*)$), and
the entire half-line $(2, \infty)$ (for $\varepsilon \ge f_\infty - f_2$) have infinite
one-dimensional Lebesgue measure.

## Main declarations

- `Papers.arxiv_2208_07543.pairwiseG`: transformed function $g(x) = f(1/x)$ on $(0, 1/2)$.
- `Papers.arxiv_2208_07543.pairwiseH`: auxiliary function
  $h_n(b) = n(1 - b)(1 - b^{n-2}) + (n - 2)(1 + b^{n-2} - 2 b^{n-1}) \ln b$.
- `Papers.arxiv_2208_07543.pairwiseH_rpow_pos`: uniform positivity $h_n(a^{1/n}) > 0$ for all
  $n > 2$ when $a \in (\exp(-1/32), 1)$.
- `Papers.arxiv_2208_07543.pairwiseF_strictMonoOn`,
  `Papers.arxiv_2208_07543.pairwiseF_mem_Ioo`,
  `Papers.arxiv_2208_07543.pairwiseF_range_eq_Ioo`,
  `Papers.arxiv_2208_07543.pairwise_prop1`: Proposition 1 of Section 4.
- `Papers.arxiv_2208_07543.pairwise_weaklyUnidentifiable_asymptotic`,
  `Papers.arxiv_2208_07543.pairwise_weaklyUnidentifiable_at`,
  `Papers.arxiv_2208_07543.pairwise_weaklyUnidentifiable_global`: infinite-measure weak
  unidentifiability in the pairwise SIR model.

## Source correspondence

- `param_unindent_cikk_arxiv.tex`, Section 4, Proposition 1.

## Formalization Notes

- In the proof of Proposition 1, the source chooses a single $\overline{b} < 1$ independent of $n$
  such that $h_n(b) > 0$ for all $b \in (\overline{b}, 1)$ and $n > 2$; for any fixed
  $b \in (0, 1)$, $h_n(b) \to -\infty$ as $n \to \infty$, whereas Proposition 1 itself holds
  unconditionally because $b = a^{1/n}$ approaches $1$ at rate $O(1/n)$. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_07543

open Filter MeasureTheory Set Topology

section AuxiliaryFunctions

/-- Transformed function `g(x) = ((a ^ (2 * x) - a ^ x) / (a - a ^ (2 * x))) * (1 / x - 2)`
satisfying `pairwiseF a n = pairwiseG a (1 / n)`. -/
@[expose] noncomputable def pairwiseG (a x : ℝ) : ℝ :=
  (a ^ (2 * x) - a ^ x) / (a - a ^ (2 * x)) * (1 / x - 2)

theorem pairwiseG_def (a x : ℝ) :
    pairwiseG a x = (a ^ (2 * x) - a ^ x) / (a - a ^ (2 * x)) * (1 / x - 2) := rfl

/-- Auxiliary function `h_n(b) = n * (1 - b) * (1 - b ^ (n - 2)) +
(n - 2) * (1 + b ^ (n - 2) - 2 * b ^ (n - 1)) * log b` controlling the sign of `f'(n)`. -/
@[expose] noncomputable def pairwiseH (n b : ℝ) : ℝ :=
  n * (1 - b) * (1 - b ^ (n - 2)) +
    (n - 2) * (1 + b ^ (n - 2) - 2 * b ^ (n - 1)) * Real.log b

theorem pairwiseH_def (n b : ℝ) :
    pairwiseH n b =
      n * (1 - b) * (1 - b ^ (n - 2)) +
        (n - 2) * (1 + b ^ (n - 2) - 2 * b ^ (n - 1)) * Real.log b := rfl

/-- Relation `pairwiseF a n = pairwiseG a (1 / n)` for all `a, n : ℝ`. -/
theorem pairwiseF_eq_pairwiseG (a n : ℝ) :
    pairwiseF a n = pairwiseG a (1 / n) := by
  rw [pairwiseF_def, pairwiseG_def]
  have h2n : 2 * (1 / n) = 2 / n := by ring
  have h1n : 1 / (1 / n) = n := one_div_one_div n
  rw [h2n, h1n, show a ^ (1 / n) - a ^ (2 / n) = -(a ^ (2 / n) - a ^ (1 / n)) by ring,
    show a ^ (2 / n) - a = -(a - a ^ (2 / n)) by ring, neg_div_neg_eq]

private noncomputable def pairwiseGDerivNum (a x : ℝ) : ℝ :=
  (1 / x - 2) * ((2 * a ^ (2 * x) - a ^ x) * (a - a ^ (2 * x)) +
      2 * a ^ (2 * x) * (a ^ (2 * x) - a ^ x)) * Real.log a -
    (1 / x ^ 2) * (a ^ (2 * x) - a ^ x) * (a - a ^ (2 * x))

private theorem hasDerivAt_pairwiseG {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    HasDerivAt (pairwiseG a) (pairwiseGDerivNum a x / (a - a ^ (2 * x)) ^ 2) x := by
  have hx_ne : x ≠ 0 := ne_of_gt hx0
  have h2x1 : 2 * x < 1 := by linarith
  have hden_ne : a - a ^ (2 * x) ≠ 0 := by
    have hlt : a ^ (1 : ℝ) < a ^ (2 * x) := Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 h2x1
    rw [Real.rpow_one] at hlt
    linarith
  have hd1 : HasDerivAt (fun t : ℝ ↦ a ^ t) (a ^ x * Real.log a) x :=
    ((hasDerivAt_id x).const_rpow ha0).congr_deriv (by simp [mul_comm])
  have hd2 : HasDerivAt (fun t : ℝ ↦ a ^ (2 * t)) ((a ^ (2 * x) * Real.log a) * 2) x :=
    (((hasDerivAt_id x).const_mul 2).const_rpow ha0).congr_deriv (by dsimp; ring)
  have hnum : HasDerivAt (fun t : ℝ ↦ a ^ (2 * t) - a ^ t)
      ((2 * a ^ (2 * x) - a ^ x) * Real.log a) x :=
    (hd2.sub hd1).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ a - a ^ (2 * t)) (-2 * a ^ (2 * x) * Real.log a) x :=
    ((hasDerivAt_const x a).sub hd2).congr_deriv (by ring)
  have hquot : HasDerivAt (fun t : ℝ ↦ (a ^ (2 * t) - a ^ t) / (a - a ^ (2 * t)))
      (((2 * a ^ (2 * x) - a ^ x) * Real.log a * (a - a ^ (2 * x)) -
        (a ^ (2 * x) - a ^ x) * (-2 * a ^ (2 * x) * Real.log a)) / (a - a ^ (2 * x)) ^ 2) x :=
    hnum.div hden hden_ne
  have hfac : HasDerivAt (fun t : ℝ ↦ 1 / t - 2) (-1 / x ^ 2) x := by
    have hinv := (hasDerivAt_inv hx_ne).sub_const (2 : ℝ)
    have hfun : (fun t : ℝ ↦ 1 / t - 2) = fun t ↦ t⁻¹ - 2 := by
      ext t
      rw [one_div]
    rw [hfun]
    exact hinv.congr_deriv (by ring)
  have hpg : pairwiseG a =
      fun t ↦ ((a ^ (2 * t) - a ^ t) / (a - a ^ (2 * t))) * (1 / t - 2) :=
    funext (pairwiseG_def a)
  rw [hpg]
  refine (hquot.mul hfac).congr_deriv ?_
  rw [pairwiseGDerivNum]
  field_simp [hden_ne, hx_ne]
  ring

private theorem pairwiseGDerivNum_neg_iff {a n : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hn : 2 < n) :
    pairwiseGDerivNum a (1 / n) < 0 ↔ 0 < pairwiseH n (a ^ (1 / n)) := by
  have hn0 : 0 < n := by linarith
  have hn_ne : n ≠ 0 := ne_of_gt hn0
  set b := a ^ (1 / n)
  have hb0 : 0 < b := Real.rpow_pos_of_pos ha0 _
  have hb_ne : b ≠ 0 := ne_of_gt hb0
  have hb1 : a ^ (1 / n) = b := rfl
  have hb2 : a ^ (2 * (1 / n)) = b ^ 2 := by
    dsimp [b]
    rw [← Real.rpow_natCast (a ^ (1 / n)) 2, ← Real.rpow_mul ha0.le]
    congr 1
    push_cast
    ring
  have hbn : a = b ^ n := by
    dsimp [b]
    rw [← Real.rpow_mul ha0.le, one_div_mul_cancel hn_ne, Real.rpow_one]
  have hbn1 : b ^ (n - 1) * b = b ^ n := by
    rw [← Real.rpow_add_one hb_ne, sub_add_cancel]
  have hbn2 : b ^ (n - 2) * b ^ 2 = b ^ n := by
    have : b ^ (n - 2) * b ^ (2 : ℝ) = b ^ n := by
      rw [← Real.rpow_add hb0, sub_add_cancel]
    simpa using this
  have hlogb : Real.log a * (1 / n) = Real.log b := by
    dsimp [b]
    rw [Real.log_rpow ha0]
    ring
  have hrel : pairwiseGDerivNum a (1 / n) = -n * b ^ 3 * pairwiseH n b := by
    rw [pairwiseGDerivNum, pairwiseH_def, hb2, hb1, hbn]
    have h1 : 1 / (1 / n) = n := one_div_one_div n
    have h2 : 1 / (1 / n) ^ 2 = n ^ 2 := by rw [div_pow, one_pow, one_div_one_div]
    rw [h1, h2]
    have hlog_eq : Real.log (b ^ n) = n * Real.log b := by
      rw [← hbn, ← hlogb]
      field_simp [hn_ne]
    rw [hlog_eq]
    linear_combination
      (-2 * n * (n - 2) * b ^ 2 * Real.log b) * hbn1 +
      (b * (n * (n - 2) * Real.log b - n ^ 2 * (1 - b))) * hbn2
  have hnb3 : 0 < n * b ^ 3 := mul_pos hn0 (pow_pos hb0 3)
  rw [hrel]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

private theorem exp_neg_bounds_deg2 {u : ℝ} (hu : 0 ≤ u) :
    1 - u ≤ Real.exp (-u) ∧ Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hdeg1 : ∀ t : ℝ, 1 - t ≤ Real.exp (-t) := fun t ↦ by
    linarith [Real.add_one_le_exp (-t)]
  refine ⟨hdeg1 u, ?_⟩
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt f (-1 + t + Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t := by
      have hfun : (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) = fun s ↦ 1 - s + (s * s) / 2 := by
        ext s
        ring
      rw [hfun]
      have hp := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        (((hasDerivAt_id t).fun_mul (hasDerivAt_id t)).div_const 2)
      exact hp.congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((hasDerivAt_id t).neg.exp).congr_deriv (by simp)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hderiv t).deriv]
      linarith [hdeg1 t]
  have hf0 : f 0 ≤ f u := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  dsimp [f] at hf0
  norm_num at hf0
  linarith

/-- Uniform positivity `0 < pairwiseH n (a ^ (1 / n))` for all `n > 2` whenever
`a ∈ (exp (-1 / 32), 1)`. -/
theorem pairwiseH_rpow_pos {a n : ℝ} (ha0 : Real.exp (-1 / 32) < a) (ha1 : a < 1) (hn : 2 < n) :
    0 < pairwiseH n (a ^ (1 / n)) := by
  have ha_pos : 0 < a := lt_trans (Real.exp_pos _) ha0
  set m := n - 2
  have hm : 0 < m := sub_pos.mpr hn
  set L := -Real.log a
  have hL0 : 0 < L := neg_pos.mpr (Real.log_neg ha_pos ha1)
  have hL1 : L < 1 / 32 := by
    have hlog := Real.log_lt_log (Real.exp_pos _) ha0
    rw [Real.log_exp] at hlog
    linarith
  set t := L / (m + 2)
  have ht0 : 0 < t := div_pos hL0 (by linarith)
  have hmt_L : (m + 2) * t = L := mul_div_cancel₀ _ (by linarith)
  have ht_lt : t < 1 / 64 := by nlinarith
  set s := m * t
  have hs0 : 0 < s := mul_pos hm ht0
  have hs_lt : s < 1 / 32 := by
    dsimp [s]
    nlinarith
  have hb_eq : a ^ (1 / n) = Real.exp (-t) := by
    rw [Real.rpow_def_of_pos ha_pos]
    congr 1
    have hnm : n = m + 2 := by dsimp [m]; ring
    dsimp [t, L]
    rw [hnm]
    field_simp [show m + 2 ≠ 0 by linarith]
  have hbm2_eq : (a ^ (1 / n)) ^ (n - 2) = Real.exp (-s) := by
    rw [hb_eq, ← Real.exp_mul]
    congr 1
    dsimp [s, m]
    ring
  have hbm1_eq : (a ^ (1 / n)) ^ (n - 1) = Real.exp (-(s + t)) := by
    rw [hb_eq, ← Real.exp_mul]
    congr 1
    dsimp [s, m]
    ring
  have hlogb_eq : Real.log (a ^ (1 / n)) = -t := by
    rw [hb_eq, Real.log_exp]
  let u : ℝ := 1 - Real.exp (-t)
  let v : ℝ := 1 - Real.exp (-s)
  have hh_eq : pairwiseH n (a ^ (1 / n)) = s * v * (u / t + 2 * u - 1) - 2 * u * (s - v) := by
    rw [pairwiseH_def, hbm2_eq, hbm1_eq, hlogb_eq, hb_eq]
    have hnm : n = m + 2 := by dsimp [m]; ring
    have hexp_st : Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by
      rw [neg_add, Real.exp_add]
    have hms : m = s / t := by
      dsimp [s]
      field_simp [ne_of_gt ht0]
    rw [hnm, hexp_st, hms]
    dsimp [u, v]
    field_simp [ne_of_gt ht0]
    ring
  rw [hh_eq]
  obtain ⟨ht_lo2, ht_hi2⟩ := exp_neg_bounds_deg2 ht0.le
  obtain ⟨hs_lo2, hs_hi2⟩ := exp_neg_bounds_deg2 hs0.le
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hu_hi : u ≤ t := by dsimp [u]; linarith
  have hu_lo : t - t ^ 2 / 2 ≤ u := by dsimp [u]; linarith
  have hu_div : 1 - t / 2 ≤ u / t := by
    have hdiv := div_le_div_of_nonneg_right hu_lo ht0.le
    rw [show (t - t ^ 2 / 2) / t = 1 - t / 2 by field_simp [ne_of_gt ht0]] at hdiv
    exact hdiv
  have hfac_lo : t * (3 / 2 - t) ≤ u / t + 2 * u - 1 := by linarith
  have hv_lo : s * (1 - s / 2) ≤ v := by dsimp [v]; linarith
  have hterm1 : s ^ 2 * t * (1 - s / 2) * (3 / 2 - t) ≤ s * v * (u / t + 2 * u - 1) := by
    have h1 : s * (s * (1 - s / 2)) ≤ s * v := mul_le_mul_of_nonneg_left hv_lo hs0.le
    have h2 : s * (s * (1 - s / 2)) * (t * (3 / 2 - t)) ≤ s * v * (u / t + 2 * u - 1) :=
      mul_le_mul h1 hfac_lo (by nlinarith) (by nlinarith)
    linarith
  have hs_sub_hi : s - v ≤ s ^ 2 / 2 := by dsimp [v]; linarith
  have hterm2 : 2 * u * (s - v) ≤ s ^ 2 * t := by
    have h1 : 2 * u * (s - v) ≤ 2 * u * (s ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hs_sub_hi (by linarith)
    have h2 : 2 * u * (s ^ 2 / 2) ≤ 2 * t * (s ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hdiff : 0 < s ^ 2 * t * (1 - s / 2) * (3 / 2 - t) - s ^ 2 * t := by
    have hpoly : s ^ 2 * t * (1 - s / 2) * (3 / 2 - t) - s ^ 2 * t =
        s ^ 2 * t * (1 / 2 - 3 * s / 4 - t + s * t / 2) := by ring
    rw [hpoly]
    exact mul_pos (mul_pos (sq_pos_of_pos hs0) ht0) (by nlinarith)
  linarith

end AuxiliaryFunctions

section PairwisePropositionAndWeakUnidentifiability

/-- For `s_inf ∈ (exp (-1 / 32), 1)`, `pairwiseF s_inf` is strictly increasing on `(2, ∞)`. -/
theorem pairwiseF_strictMonoOn {s_inf : ℝ} (hs0 : Real.exp (-1 / 32) < s_inf) (hs1 : s_inf < 1) :
    StrictMonoOn (pairwiseF s_inf) (Ioi 2) := by
  have hs_pos : 0 < s_inf := lt_trans (Real.exp_pos _) hs0
  have hanti_g : StrictAntiOn (pairwiseG s_inf) (Ioo 0 (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (1 / 2)) ?_ ?_
    · intro x hx
      rcases mem_Ioo.mp hx with ⟨hx0, hx1⟩
      exact (hasDerivAt_pairwiseG hs_pos hs1 hx0 hx1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rcases mem_Ioo.mp hx with ⟨hx0, hx1⟩
      have hd := hasDerivAt_pairwiseG hs_pos hs1 hx0 hx1
      rw [hd.deriv]
      apply div_neg_of_neg_of_pos
      · set n := 1 / x
        have hn : 2 < n := (lt_div_iff₀ hx0).mpr (by linarith)
        have hx_eq : x = 1 / n := (one_div_one_div x).symm
        rw [hx_eq, pairwiseGDerivNum_neg_iff hs_pos hs1 hn]
        exact pairwiseH_rpow_pos hs0 hs1 hn
      · apply sq_pos_of_neg
        have hlt : s_inf ^ (1 : ℝ) < s_inf ^ (2 * x) :=
          Real.rpow_lt_rpow_of_exponent_gt hs_pos hs1 (by linarith)
        rw [Real.rpow_one] at hlt
        linarith
  intro n₁ hn₁ n₂ hn₂ hlt
  have hn₁_gt : 2 < n₁ := mem_Ioi.mp hn₁
  have hn₂_gt : 2 < n₂ := mem_Ioi.mp hn₂
  rw [pairwiseF_eq_pairwiseG, pairwiseF_eq_pairwiseG]
  refine hanti_g ⟨div_pos zero_lt_one (by linarith), ?_⟩
    ⟨div_pos zero_lt_one (by linarith), ?_⟩ ?_
  · exact (div_lt_div_iff₀ (by linarith) zero_lt_two).mpr (by linarith)
  · exact (div_lt_div_iff₀ (by linarith) zero_lt_two).mpr (by linarith)
  · exact one_div_lt_one_div_of_lt (by linarith) hlt

/-- For `s_inf ∈ (exp (-1 / 32), 1)` and `n > 2`, `pairwiseF2 s_inf < pairwiseF s_inf n` and
`pairwiseF s_inf n < pairwiseFInf s_inf`. -/
theorem pairwiseF_mem_Ioo {s_inf n : ℝ} (hs0 : Real.exp (-1 / 32) < s_inf) (hs1 : s_inf < 1)
    (hn : 2 < n) :
    pairwiseF s_inf n ∈ Ioo (pairwiseF2 s_inf) (pairwiseFInf s_inf) := by
  have hs_pos : 0 < s_inf := lt_trans (Real.exp_pos _) hs0
  have hmono := pairwiseF_strictMonoOn hs0 hs1
  refine ⟨?_, ?_⟩
  · have hlim2 := tendsto_pairwiseF_two hs_pos hs1
    by_contra hle
    push Not at hle
    have hmid : (2 + n) / 2 ∈ Ioi (2 : ℝ) := by
      simp only [mem_Ioi]
      linarith
    have hlt_mid : pairwiseF s_inf ((2 + n) / 2) < pairwiseF s_inf n :=
      hmono hmid hn (by linarith)
    have hev : ∀ᶠ m in nhdsWithin 2 (Ioi 2), m < (2 + n) / 2 :=
      eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (by linarith : (2 : ℝ) < (2 + n) / 2))
    have hlim_le : pairwiseF2 s_inf ≤ pairwiseF s_inf ((2 + n) / 2) := by
      refine le_of_tendsto hlim2 ?_
      filter_upwards [hev, self_mem_nhdsWithin] with m hm_lt hm_gt
      exact (hmono hm_gt hmid hm_lt).le
    linarith
  · have hn1 : n + 1 ∈ Ioi (2 : ℝ) := by
      simp only [mem_Ioi] at hn ⊢
      linarith
    have hlt_next : pairwiseF s_inf n < pairwiseF s_inf (n + 1) :=
      hmono hn hn1 (by linarith)
    have hle_lim : pairwiseF s_inf (n + 1) ≤ pairwiseFInf s_inf := by
      refine ge_of_tendsto (tendsto_pairwiseF_atTop hs_pos hs1) ?_
      filter_upwards [eventually_ge_atTop (n + 1)] with m hm
      rcases eq_or_lt_of_le hm with rfl | hmlt
      · exact le_rfl
      · exact (hmono hn1 (lt_trans hn1 hmlt) hmlt).le
    exact lt_of_lt_of_le hlt_next hle_lim

/-- For `s_inf ∈ (exp (-1 / 32), 1)`, the image of `(2, ∞)` under `pairwiseF s_inf` is the open
interval `(pairwiseF2 s_inf, pairwiseFInf s_inf)`. -/
theorem pairwiseF_range_eq_Ioo {s_inf : ℝ} (hs0 : Real.exp (-1 / 32) < s_inf) (hs1 : s_inf < 1) :
    Set.range (fun n : Ioi (2 : ℝ) ↦ pairwiseF s_inf n) =
      Ioo (pairwiseF2 s_inf) (pairwiseFInf s_inf) := by
  have hs_pos : 0 < s_inf := lt_trans (Real.exp_pos _) hs0
  have hcont : ContinuousOn (pairwiseF s_inf) (Ioi 2) := by
    intro n hn
    have hn_gt : 2 < n := mem_Ioi.mp hn
    have hn_ne : n ≠ 0 := by linarith
    have hden : s_inf ^ (2 / n) - s_inf ≠ 0 :=
      ne_of_gt (pairwiseF_denom_pos hs_pos hs1 hn_gt)
    have hfun : pairwiseF s_inf = fun m ↦
        (s_inf ^ (1 / m) - s_inf ^ (2 / m)) / (s_inf ^ (2 / m) - s_inf) * (m - 2) :=
      funext (pairwiseF_def s_inf)
    rw [hfun]
    have hid : ContinuousAt (fun m : ℝ ↦ m) n := continuousAt_id
    refine ((((Real.continuousAt_const_rpow (ne_of_gt hs_pos)).comp
      (continuousAt_const.div hid hn_ne)).sub
      ((Real.continuousAt_const_rpow (ne_of_gt hs_pos)).comp
      (continuousAt_const.div hid hn_ne))).div
      (((Real.continuousAt_const_rpow (ne_of_gt hs_pos)).comp
      (continuousAt_const.div hid hn_ne)).sub continuousAt_const) hden |>.mul
      (hid.sub continuousAt_const)).continuousWithinAt
  apply Subset.antisymm
  · rintro _ ⟨⟨n, hn⟩, rfl⟩
    exact pairwiseF_mem_Ioo hs0 hs1 hn
  · intro y hy
    rcases mem_Ioo.mp hy with ⟨hy1, hy2⟩
    have hlim2 := tendsto_pairwiseF_two hs_pos hs1
    have hlimTop := tendsto_pairwiseF_atTop hs_pos hs1
    have hev1 : ∀ᶠ n in nhdsWithin 2 (Ioi 2), pairwiseF s_inf n < y :=
      hlim2.eventually (eventually_lt_nhds hy1)
    have hev2 : ∀ᶠ n in atTop, y < pairwiseF s_inf n :=
      hlimTop.eventually (eventually_gt_nhds hy2)
    obtain ⟨a₁, ha₁_lt, ha₁_gt⟩ := (hev1.and self_mem_nhdsWithin).exists
    obtain ⟨a₂, ha₂_gt, ha₂_n1⟩ := (hev2.and (eventually_gt_atTop a₁)).exists
    have hsub : Icc a₁ a₂ ⊆ Ioi 2 := fun x hx ↦ lt_of_lt_of_le (mem_Ioi.mp ha₁_gt) hx.1
    have hy_mem : y ∈ Icc (pairwiseF s_inf a₁) (pairwiseF s_inf a₂) := ⟨ha₁_lt.le, ha₂_gt.le⟩
    obtain ⟨n, hn_mem, hfn_eq⟩ := intermediate_value_Icc ha₂_n1.le (hcont.mono hsub) hy_mem
    exact ⟨⟨n, hsub hn_mem⟩, hfn_eq⟩

/-- Existence of a threshold `a_bar ∈ (0, 1)` such that for every `s_inf ∈ (a_bar, 1)`,
`pairwiseF s_inf` is strictly increasing on `(2, ∞)`, lies in
`(pairwiseF2 s_inf, pairwiseFInf s_inf)` for all `n > 2`, and has range
`(pairwiseF2 s_inf, pairwiseFInf s_inf)`. -/
theorem pairwise_prop1 :
    ∃ a_bar : ℝ, 0 < a_bar ∧ a_bar < 1 ∧
      ∀ s_inf : ℝ, a_bar < s_inf → s_inf < 1 →
        StrictMonoOn (pairwiseF s_inf) (Ioi 2) ∧
        (∀ n : ℝ, 2 < n → pairwiseF2 s_inf < pairwiseF s_inf n ∧
          pairwiseF s_inf n < pairwiseFInf s_inf) ∧
        Set.range (fun n : Ioi (2 : ℝ) ↦ pairwiseF s_inf n) =
          Ioo (pairwiseF2 s_inf) (pairwiseFInf s_inf) := by
  refine ⟨Real.exp (-1 / 32), Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num), ?_⟩
  intro s_inf hs0 hs1
  exact ⟨pairwiseF_strictMonoOn hs0 hs1,
    fun n hn ↦ mem_Ioo.mp (pairwiseF_mem_Ioo hs0 hs1 hn),
    pairwiseF_range_eq_Ioo hs0 hs1⟩

/-- Asymptotic weak unidentifiability in the pairwise SIR model: for every `s_inf ∈ (0, 1)` and
every `ε > 0`, `{n > 2 | |pairwiseF s_inf n - pairwiseFInf s_inf| < ε}` has infinite Lebesgue
measure (`⊤`). -/
theorem pairwise_weaklyUnidentifiable_asymptotic {s_inf ε : ℝ}
    (hs0 : 0 < s_inf) (hs1 : s_inf < 1) (hε : 0 < ε) :
    volume {n ∈ Ioi (2 : ℝ) | |pairwiseF s_inf n - pairwiseFInf s_inf| < ε} = ⊤ :=
  volume_sublevel_tendsto_eq_top (tendsto_pairwiseF_atTop hs0 hs1) 2 hε

/-- Formulation of asymptotic weak unidentifiability in the pairwise SIR model via
`WeaklyUnidentifiableOn`. -/
theorem pairwise_weaklyUnidentifiableOn_asymptotic {s_inf : ℝ}
    (hs0 : 0 < s_inf) (hs1 : s_inf < 1) :
    WeaklyUnidentifiableOn volume (Ioi (2 : ℝ))
      (fun n ↦ pairwiseF s_inf n - pairwiseFInf s_inf) := by
  rw [weaklyUnidentifiableOn_def]
  intro _ hε
  simpa [Real.norm_eq_abs] using pairwise_weaklyUnidentifiable_asymptotic hs0 hs1 hε

/-- Weak unidentifiability around a realized degree `nStar > 2` in the pairwise SIR model: for
`s_inf ∈ (exp (-1 / 32), 1)` and every `ε ≥ pairwiseFInf s_inf - pairwiseF s_inf nStar`,
`{n > 2 | |pairwiseF s_inf n - pairwiseF s_inf nStar| < ε}` contains `(nStar, ∞)` and has
infinite Lebesgue measure (`⊤`). -/
theorem pairwise_weaklyUnidentifiable_at {s_inf nStar ε : ℝ}
    (hs0 : Real.exp (-1 / 32) < s_inf) (hs1 : s_inf < 1) (hnStar : 2 < nStar)
    (hε : pairwiseFInf s_inf - pairwiseF s_inf nStar ≤ ε) :
    volume {n ∈ Ioi (2 : ℝ) | |pairwiseF s_inf n - pairwiseF s_inf nStar| < ε} = ⊤ :=
  volume_sublevel_strictMono_eq_top (pairwiseF_strictMonoOn hs0 hs1)
    (tendsto_pairwiseF_atTop (lt_trans (Real.exp_pos _) hs0) hs1) hnStar hε

/-- Formulation of pairwise weak unidentifiability around `nStar` via `WeaklyUnidentifiableAt`. -/
theorem pairwise_weaklyUnidentifiableAt {s_inf nStar ε : ℝ}
    (hs0 : Real.exp (-1 / 32) < s_inf) (hs1 : s_inf < 1) (hnStar : 2 < nStar)
    (hε : pairwiseFInf s_inf - pairwiseF s_inf nStar ≤ ε) :
    WeaklyUnidentifiableAt volume (Ioi (2 : ℝ)) (pairwiseF s_inf) nStar ε := by
  simpa [weaklyUnidentifiableAt_def, Real.norm_eq_abs] using
    pairwise_weaklyUnidentifiable_at hs0 hs1 hnStar hε

/-- Global range-width weak unidentifiability in the pairwise SIR model: for
`s_inf ∈ (exp (-1 / 32), 1)`, `nStar > 2`, and `ε ≥ pairwiseFInf s_inf - pairwiseF2 s_inf`, every
`n > 2` satisfies `|pairwiseF s_inf n - pairwiseF s_inf nStar| < ε`. -/
theorem pairwise_weaklyUnidentifiable_global {s_inf nStar ε n : ℝ}
    (hs0 : Real.exp (-1 / 32) < s_inf) (hs1 : s_inf < 1)
    (hnStar : 2 < nStar) (hn : 2 < n)
    (hε : pairwiseFInf s_inf - pairwiseF2 s_inf ≤ ε) :
    |pairwiseF s_inf n - pairwiseF s_inf nStar| < ε := by
  rcases mem_Ioo.mp (pairwiseF_mem_Ioo hs0 hs1 hn) with ⟨hn_lo, hn_hi⟩
  rcases mem_Ioo.mp (pairwiseF_mem_Ioo hs0 hs1 hnStar) with ⟨hStar_lo, hStar_hi⟩
  rw [abs_lt]
  constructor <;> linarith

end PairwisePropositionAndWeakUnidentifiability

end Papers.arxiv_2208_07543
