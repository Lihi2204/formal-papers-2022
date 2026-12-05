module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Lifshits, Arman Tadevosian, "On the
   maximum of random assignment process", arXiv:2201.11390, https://arxiv.org/abs/2201.11390.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11390.TailQuantile

import PaperLib.Analysis.Asymptotics.KaramataInverse
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Asymptotics of Expected i.i.d. Maxima

This module establishes the asymptotic equivalence $\mathbb{E}[M_n] \sim g(1/n)$ as $n \to \infty$
for the maximum $M_n = \max_{1 \le i \le n} X_i$ of $n$ i.i.d. real random variables with common law
$\mu$ satisfying $\mathbb{E}|X| < \infty$, $g(p) \to +\infty$ as $p \to 0^+$, and slow variation of
the tail quantile function $g(p) = \mathrm{tailQuantile}\,\mu\,p$ at $0^+$:

1. **Elementary exponential tail bounds**: $e^{-2p} \le 1 - p$ and $1 - (1 - p)^n \le 2np$ on
   $[0, 1/2]$.
2. **Asymptotic lower and upper bounds**: eventual $(1 - \varepsilon)\,g(1/n) \le \mathbb{E}[M_n]$
   via the layer-cake lower bound at threshold $g(V/n)$, and eventual
   $\mathbb{E}[M_n] \le (1 + \varepsilon)\,g(1/n)$ via Potter bounds for $g$ at $0^+$.
3. **Main i.i.d. asymptotic and ensemble corollaries**: convergence of the ratio
   $\mathbb{E}[M_n] / g(1/n) \to 1$, asymptotic equivalence $\mathbb{E}[M_n] \sim g(1/n)$, and
   transfer to arbitrary independent identically distributed sequences and triangular arrays.

## Main declarations

- `Papers.arxiv_2201_11390.one_sub_ge_exp_neg_two_mul`,
  `Papers.arxiv_2201_11390.one_sub_one_sub_pow_le_two_mul`: elementary inequalities on $[0, 1/2]$.
- `Papers.arxiv_2201_11390.eventually_mul_tailQuantile_le_expectedIIDMax`: asymptotic lower
  bound for `expectedIIDMax μ n`.
- `Papers.arxiv_2201_11390.eventually_expectedIIDMax_le_mul_tailQuantile`: asymptotic upper
  bound for `expectedIIDMax μ n`.
- `Papers.arxiv_2201_11390.tendsto_expectedIIDMax_div_tailQuantile`,
  `Papers.arxiv_2201_11390.isEquivalent_expectedIIDMax_tailQuantile`,
  `Papers.arxiv_2201_11390.tendsto_expectedIIDMax_succ_div_tailQuantile`,
  `Papers.arxiv_2201_11390.isEquivalent_expectedIIDMax_succ_tailQuantile`,
  `Papers.arxiv_2201_11390.isEquivalent_integral_iidMax_seq_tailQuantile`,
  `Papers.arxiv_2201_11390.isEquivalent_integral_iidMax_tailQuantile`: ratio convergence and
  asymptotic equivalence for `expectedIIDMax` and general i.i.d. ensembles.

## Source correspondence

Corresponds to Section 2, including Subsections 2.1 (Lower bound) and 2.2
(Upper bound), and equation `\eqref{e11}` of Theorem 1 in
Mikhail Lifshits and Arman Tadevosian, *"On the maximum of random assignment process"*
(`arXiv:2201.11390`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_11390

open Filter MeasureTheory Set
open scoped ENNReal Topology Asymptotics

/-! ### 1. Elementary inequalities on `[0, 1 / 2]` -/

/-- For every $p \in [0, 1/2]$, we have $\exp(-2p) \le 1 - p$. -/
theorem one_sub_ge_exp_neg_two_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    Real.exp (-(2 * p)) ≤ 1 - p := by
  have hexp_inv : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ zero_lt_two h2
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (show 0 ≤ 1 - 2 * p by linarith) (show 0 ≤ 2 * p by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hconv
  have hlin :
      (1 - 2 * p) * 1 + 2 * p * Real.exp (-1) ≤ (1 - 2 * p) * 1 + 2 * p * (1 / 2) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_inv (show 0 ≤ 2 * p by linarith))
  linarith

/-- For every $p \in [0, 1/2]$ and $n \in \mathbb{N}$, we have $1 - (1 - p)^n \le 2np$. -/
theorem one_sub_one_sub_pow_le_two_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (n : ℕ) :
    1 - (1 - p) ^ n ≤ 2 * n * p := by
  have hexp : Real.exp (-(2 * n * p)) ≤ (1 - p) ^ n := by
    calc
      Real.exp (-(2 * n * p)) = Real.exp ((n : ℝ) * -(2 * p)) := by ring_nf
      _ = (Real.exp (-(2 * p))) ^ n := Real.exp_nat_mul (-(2 * p)) n
      _ ≤ (1 - p) ^ n :=
        pow_le_pow_left₀ (Real.exp_pos _).le (one_sub_ge_exp_neg_two_mul hp0 hp1) n
  linarith [Real.one_sub_le_exp_neg (2 * n * p)]

/-! ### 2. Lower bound for `expectedIIDMax` -/

/-- Asymptotic lower bound for the expected i.i.d. maximum: under a finite first moment,
divergence of `tailQuantile μ` to $+\infty$ at $0^+$, and slow variation of `tailQuantile μ` at
$0^+$, for every $\varepsilon > 0$ we eventually have
$(1 - \varepsilon)\,\mathrm{tailQuantile}\,\mu\,n^{-1} \le \mathrm{expectedIIDMax}\,\mu\,n$. -/
theorem eventually_mul_tailQuantile_le_expectedIIDMax (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ)
    (htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop)
    (hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      (1 - ε) * tailQuantile μ (n : ℝ)⁻¹ ≤ expectedIIDMax μ n := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let V : ℝ := max 1 (-Real.log (ε' / 3))
  have hV_ge_one : 1 ≤ V := le_max_left _ _
  have hV_pos : 0 < V := zero_lt_one.trans_le hV_ge_one
  have hexp_V : Real.exp (-V) ≤ ε' / 3 := by
    have hlog : -V ≤ Real.log (ε' / 3) := by
      have : -Real.log (ε' / 3) ≤ V := le_max_right _ _
      linarith
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (by positivity))
  let C : ℝ := ∫ x, |x| ∂μ
  have hQ_top : Tendsto (fun n : ℕ ↦ tailQuantile μ (n : ℝ)⁻¹) atTop atTop :=
    tendsto_tailQuantile_inv_atTop μ htop
  have hR_ratio :
      Tendsto (fun n : ℕ ↦ tailQuantile μ (V * (n : ℝ)⁻¹) / tailQuantile μ (n : ℝ)⁻¹)
        atTop (𝓝 1) :=
    tendsto_tailQuantile_mul_inv_div μ hsv hV_pos
  filter_upwards [eventually_ge_atTop (Nat.floor V + 1), hQ_top.eventually_gt_atTop 0,
    hQ_top.eventually_ge_atTop (3 * C / ε'),
    hR_ratio.eventually (eventually_gt_nhds (by linarith : 1 - ε' / 3 < 1))] with
      n hn_V hQ_pos hQ_C hratio
  intro _
  let Q_n : ℝ := tailQuantile μ (n : ℝ)⁻¹
  let R_n : ℝ := tailQuantile μ (V * (n : ℝ)⁻¹)
  let πμ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let M_n : (Fin n → ℝ) → ℝ := iidMax fun i (x : Fin n → ℝ) ↦ x i
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hlt : V < (n : ℝ) := (Nat.lt_floor_add_one V).trans_le (by exact_mod_cast hn_V)
    exact hV_pos.trans hlt
  have hVn_pos : 0 < V * (n : ℝ)⁻¹ := mul_pos hV_pos (inv_pos.mpr hn_pos)
  have hVn_lt_one : V * (n : ℝ)⁻¹ < 1 := by
    have hlt : V < (n : ℝ) := (Nat.lt_floor_add_one V).trans_le (by exact_mod_cast hn_V)
    rw [← div_eq_mul_inv]
    exact (div_lt_one hn_pos).mpr hlt
  have hR_ge : (1 - ε' / 3) * Q_n ≤ R_n := ((lt_div_iff₀ hQ_pos).mp hratio).le
  have hR_pos : 0 < R_n := lt_of_lt_of_le (mul_pos (by linarith) hQ_pos) hR_ge
  have hC_le : C ≤ (ε' / 3) * Q_n := by
    have h3 : 3 * C ≤ Q_n * ε' := (div_le_iff₀ hε'_pos).mp hQ_C
    linarith
  have hpi_int : Integrable M_n πμ :=
    integrable_iidMax (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw) hint
  have hdecomp : expectedIIDMax μ n =
      (∫ r in Set.Ioi (0 : ℝ), πμ.real {x | r ≤ M_n x}) -
        (∫ r in Set.Ioi (0 : ℝ), πμ.real {x | M_n x ≤ -r}) := by
    rw [expectedIIDMax_def]
    exact integral_eq_setIntegral_Ioi_ge_sub_le hpi_int
  have hneg_le : ∫ r in Set.Ioi (0 : ℝ), πμ.real {x | M_n x ≤ -r} ≤ C :=
    setIntegral_Ioi_measureReal_iidMax_le_neg_le hint
  have hIoc_sub :
      ∫ r in Set.Ioc (0 : ℝ) R_n, πμ.real {x | r ≤ M_n x} ≤
        ∫ r in Set.Ioi (0 : ℝ), πμ.real {x | r ≤ M_n x} :=
    setIntegral_mono_set (integrableOn_Ioi_measureReal_ge hpi_int)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall Set.Ioc_subset_Ioi_self)
  have hconst_le :
      R_n * πμ.real {x | R_n ≤ M_n x} ≤
        ∫ r in Set.Ioc (0 : ℝ) R_n, πμ.real {x | r ≤ M_n x} := by
    have hconst_int :
        IntegrableOn (fun _ : ℝ ↦ πμ.real {x | R_n ≤ M_n x}) (Set.Ioc 0 R_n) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmono := setIntegral_mono_on hconst_int
      ((integrableOn_Ioi_measureReal_ge hpi_int).mono_set Set.Ioc_subset_Ioi_self)
      measurableSet_Ioc fun r hr ↦ measureReal_mono fun _ hx ↦ hr.2.trans hx
    rwa [setIntegral_const, Real.volume_real_Ioc_of_le hR_pos.le, sub_zero, smul_eq_mul] at hmono
  have hprob_ge : 1 - Real.exp (-V) ≤ πμ.real {x | R_n ≤ M_n x} := by
    rw [measureReal_pi_iidMax_ge μ R_n]
    have htail : V * (n : ℝ)⁻¹ ≤ μ.real (Set.Ici R_n) :=
      le_measureReal_Ici_tailQuantile μ hVn_pos hVn_lt_one
    have hpow : (1 - μ.real (Set.Ici R_n)) ^ n ≤ Real.exp (-V) := by
      calc
        (1 - μ.real (Set.Ici R_n)) ^ n
            ≤ (Real.exp (-(μ.real (Set.Ici R_n)))) ^ n :=
          pow_le_pow_left₀ (sub_nonneg.mpr measureReal_le_one) (Real.one_sub_le_exp_neg _) n
        _ = Real.exp ((n : ℝ) * -(μ.real (Set.Ici R_n))) := (Real.exp_nat_mul _ n).symm
        _ ≤ Real.exp (-V) := by
          refine Real.exp_le_exp.mpr ?_
          have hmul : V ≤ (n : ℝ) * μ.real (Set.Ici R_n) := by
            calc
              V = (n : ℝ) * (V * (n : ℝ)⁻¹) := by
                rw [mul_left_comm, mul_inv_cancel₀ hn_pos.ne', mul_one]
              _ ≤ (n : ℝ) * μ.real (Set.Ici R_n) :=
                mul_le_mul_of_nonneg_left htail hn_pos.le
          linarith
    linarith
  have hprod_ge : (1 - ε' / 3) * (1 - ε' / 3) * Q_n ≤ R_n * πμ.real {x | R_n ≤ M_n x} := by
    calc
      (1 - ε' / 3) * (1 - ε' / 3) * Q_n
          = (1 - ε' / 3) * Q_n * (1 - ε' / 3) := by ring
      _ ≤ R_n * (1 - Real.exp (-V)) :=
        mul_le_mul hR_ge (by linarith) (by linarith) hR_pos.le
      _ ≤ R_n * πμ.real {x | R_n ≤ M_n x} :=
        mul_le_mul_of_nonneg_left hprob_ge hR_pos.le
  have hlow_eps' : (1 - ε') * Q_n ≤ (1 - ε' / 3) * (1 - ε' / 3) * Q_n - (ε' / 3) * Q_n := by
    have hsq : 0 ≤ (ε' / 3) ^ 2 * Q_n := mul_nonneg (sq_nonneg _) hQ_pos.le
    linarith
  have hlow_eps : (1 - ε) * Q_n ≤ (1 - ε') * Q_n :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hε'_le 1) hQ_pos.le
  linarith

/-! ### 3. Upper bound for `expectedIIDMax` -/

/-- Asymptotic upper bound for the expected i.i.d. maximum: under a finite first moment,
divergence of `tailQuantile μ` to $+\infty$ at $0^+$, and slow variation of `tailQuantile μ` at
$0^+$, for every $\varepsilon > 0$ we eventually have
$\mathrm{expectedIIDMax}\,\mu\,n \le (1 + \varepsilon)\,\mathrm{tailQuantile}\,\mu\,n^{-1}$. -/
theorem eventually_expectedIIDMax_le_mul_tailQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ)
    (htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop)
    (hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      expectedIIDMax μ n ≤ (1 + ε) * tailQuantile μ (n : ℝ)⁻¹ := by
  let δ : ℝ := min (ε / 8) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_ε : 4 * δ ≤ ε / 2 := by
    have : δ ≤ ε / 8 := min_le_left _ _
    linarith
  let V : ℝ := max 2 ((1 + δ) / δ + 2)
  have hV_gt_one : 1 < V := by
    have : (2 : ℝ) ≤ V := le_max_left _ _
    linarith
  have hV_pos : 0 < V := zero_lt_one.trans hV_gt_one
  have hV_tail : (1 + δ) / (V - 1) ≤ δ := by
    have hV_ge : (1 + δ) / δ + 2 ≤ V := le_max_right _ _
    have h1 : (1 + δ) / δ ≤ V - 1 := by linarith
    have h2 : 1 + δ ≤ δ * (V - 1) := by
      have := mul_le_mul_of_nonneg_left h1 hδ_pos.le
      rwa [mul_div_cancel₀ _ hδ_pos.ne'] at this
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  obtain ⟨x₀, hx₀_pos, _, hpot⟩ := hsv.exists_potter_bound (measurable_tailQuantile μ)
    (A := 1 + δ / 2) (by linarith) (δ := V⁻¹) (inv_pos.mpr hV_pos)
  have hQ_top : Tendsto (fun n : ℕ ↦ tailQuantile μ (n : ℝ)⁻¹) atTop atTop :=
    tendsto_tailQuantile_inv_atTop μ htop
  filter_upwards [eventually_ge_atTop (max 3 ⌈x₀⁻¹⌉₊), hQ_top.eventually_gt_atTop 0] with
      n hn_ge hQ_pos
  intro _
  let R_n : ℝ := tailQuantile μ (n : ℝ)⁻¹
  let πμ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let M_n : (Fin n → ℝ) → ℝ := iidMax fun i (x : Fin n → ℝ) ↦ x i
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_inv_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hn_inv_le_third : (n : ℝ)⁻¹ ≤ 1 / 3 := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    rw [one_div]
    exact inv_anti₀ (by norm_num) h3
  have hn_inv_le_x₀ : (n : ℝ)⁻¹ ≤ x₀ := by
    have hceil : (⌈x₀⁻¹⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast ((le_max_right _ _).trans hn_ge)
    have hx₀_le_n : x₀⁻¹ ≤ (n : ℝ) := (Nat.le_ceil _).trans hceil
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hx₀_pos) hx₀_le_n
  have hpi_int : Integrable M_n πμ :=
    integrable_iidMax (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw) hint
  let f : ℝ → ℝ := fun r ↦ πμ.real {x | r ≤ M_n x}
  have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_measureReal_ge hpi_int
  have h_le_Ioi : expectedIIDMax μ n ≤ ∫ r in Set.Ioi (0 : ℝ), f r := by
    rw [expectedIIDMax_def, integral_eq_setIntegral_Ioi_ge_sub_le hpi_int]
    have hneg_nn : 0 ≤ ∫ r in Set.Ioi (0 : ℝ), πμ.real {x | M_n x ≤ -r} :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ measureReal_nonneg
    change (∫ r in Set.Ioi (0 : ℝ), f r) -
        (∫ r in Set.Ioi (0 : ℝ), πμ.real {x | M_n x ≤ -r}) ≤
      ∫ r in Set.Ioi (0 : ℝ), f r
    linarith
  have hsplit1 :
      ∫ r in Set.Ioi (0 : ℝ), f r =
        (∫ r in Set.Ioc 0 R_n, f r) + (∫ r in Set.Ioi R_n, f r) := by
    have hu := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hf_int.mono_set Set.Ioc_subset_Ioi_self)
      (hf_int.mono_set (Set.Ioi_subset_Ioi hQ_pos.le))
    rwa [Set.Ioc_union_Ioi_eq_Ioi hQ_pos.le] at hu
  have hIoc_le : ∫ r in Set.Ioc 0 R_n, f r ≤ R_n := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc 0 R_n) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmono := setIntegral_mono_on (hf_int.mono_set Set.Ioc_subset_Ioi_self) hconst_int
      measurableSet_Ioc fun _ _ ↦ measureReal_le_one
    rwa [setIntegral_const, Real.volume_real_Ioc_of_le hQ_pos.le, sub_zero, smul_eq_mul,
      mul_one] at hmono
  have hcov : ∫ r in Set.Ioi R_n, f r = R_n * ∫ h in Set.Ioi (1 : ℝ), f (R_n * h) := by
    have hc := integral_comp_mul_left_Ioi' f (1 : ℝ) hQ_pos
    rw [mul_one, smul_eq_mul] at hc
    exact hc.symm
  have hf_mul_int : IntegrableOn (fun h ↦ f (R_n * h)) (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_comp_mul_left_iff f (1 : ℝ) hQ_pos).mpr
      (by simpa only [mul_one] using hf_int.mono_set (Set.Ioi_subset_Ioi hQ_pos.le))
  have hsplit2 :
      ∫ h in Set.Ioi (1 : ℝ), f (R_n * h) =
        (∫ h in Set.Ioc 1 (1 + δ), f (R_n * h)) +
          (∫ h in Set.Ioi (1 + δ), f (R_n * h)) := by
    have hu := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hf_mul_int.mono_set Set.Ioc_subset_Ioi_self)
      (hf_mul_int.mono_set (Set.Ioi_subset_Ioi (show (1 : ℝ) ≤ 1 + δ by linarith)))
    rwa [Set.Ioc_union_Ioi_eq_Ioi (show (1 : ℝ) ≤ 1 + δ by linarith)] at hu
  have hμ_Ioi_Rn : μ.real (Set.Ioi R_n) ≤ (n : ℝ)⁻¹ :=
    measureReal_Ioi_tailQuantile_le μ hn_inv_pos (by linarith [hn_inv_le_third])
  have hf_mul_le : ∀ {h : ℝ}, 1 < h → f (R_n * h) ≤ 2 * (n : ℝ) * μ.real (Set.Ici (R_n * h)) := by
    intro h hh
    have hp_le : μ.real (Set.Ici (R_n * h)) ≤ 1 / 2 := by
      have hsub : Set.Ici (R_n * h) ⊆ Set.Ioi R_n := fun y hy ↦
        lt_of_lt_of_le (lt_mul_of_one_lt_right hQ_pos hh) hy
      exact ((measureReal_mono hsub).trans hμ_Ioi_Rn).trans (by linarith)
    change πμ.real {x | R_n * h ≤ M_n x} ≤ _
    rw [measureReal_pi_iidMax_ge μ (R_n * h)]
    exact one_sub_one_sub_pow_le_two_mul measureReal_nonneg hp_le n
  have h_mid : ∫ h in Set.Ioc 1 (1 + δ), f (R_n * h) ≤ 2 * δ := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Set.Ioc 1 (1 + δ)) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmono := setIntegral_mono_on (hf_mul_int.mono_set Set.Ioc_subset_Ioi_self)
      hconst_int measurableSet_Ioc fun h hh ↦ by
        have h1 : f (R_n * h) ≤ 2 * (n : ℝ) * μ.real (Set.Ici (R_n * h)) := hf_mul_le hh.1
        have h2 : μ.real (Set.Ici (R_n * h)) ≤ (n : ℝ)⁻¹ := by
          have hsub : Set.Ici (R_n * h) ⊆ Set.Ioi R_n := fun y hy ↦
            lt_of_lt_of_le (lt_mul_of_one_lt_right hQ_pos hh.1) hy
          exact (measureReal_mono hsub).trans hμ_Ioi_Rn
        calc
          f (R_n * h) ≤ 2 * (n : ℝ) * μ.real (Set.Ici (R_n * h)) := h1
          _ ≤ 2 * (n : ℝ) * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 := by rw [mul_assoc, mul_inv_cancel₀ hn_pos.ne', mul_one]
    have hval : ∫ _ in Set.Ioc 1 (1 + δ), (2 : ℝ) = 2 * δ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left,
        smul_eq_mul, mul_comm]
    exact hmono.trans_eq hval
  have h_tail : ∫ h in Set.Ioi (1 + δ), f (R_n * h) ≤ 2 * δ := by
    let G : ℝ → ℝ := fun h ↦ (2 * (1 + δ) ^ V) * h ^ (-V)
    have hG_int : IntegrableOn G (Set.Ioi (1 + δ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -V < -1) (by linarith : 0 < 1 + δ)).const_mul _
    have h_pt : ∀ h ∈ Set.Ioi (1 + δ), f (R_n * h) ≤ G h := by
      intro h hh
      have hh1 : 1 < h := (by linarith : (1 : ℝ) < 1 + δ).trans hh
      have h1δ_pos : 0 < 1 + δ := by linarith
      have hq_gt_one : 1 < h / (1 + δ) := (one_lt_div h1δ_pos).mpr hh
      have hq_pos : 0 < h / (1 + δ) := zero_lt_one.trans hq_gt_one
      let ℓ : ℝ := (h / (1 + δ)) ^ (-V)
      have hℓ_pos : 0 < ℓ := Real.rpow_pos_of_pos hq_pos _
      have hℓ_le_one : ℓ ≤ 1 := by
        dsimp only [ℓ]
        rw [Real.rpow_neg hq_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hq_gt_one.le hV_pos.le)
      have hx_mem : (n : ℝ)⁻¹ ∈ Set.Ioc 0 x₀ := ⟨hn_inv_pos, hn_inv_le_x₀⟩
      have hy_mem : ℓ * (n : ℝ)⁻¹ ∈ Set.Ioc 0 x₀ :=
        ⟨mul_pos hℓ_pos hn_inv_pos,
          (mul_le_of_le_one_left hn_inv_pos.le hℓ_le_one).trans hn_inv_le_x₀⟩
      have hpot_step := hpot (n : ℝ)⁻¹ hx_mem (ℓ * (n : ℝ)⁻¹) hy_mem
      rw [mul_div_cancel_right₀ _ hn_inv_pos.ne',
        Asymptotics.max_rpow_eq_of_le_one hℓ_pos hℓ_le_one (inv_pos.mpr hV_pos)] at hpot_step
      have hℓ_pow : ℓ ^ (-V⁻¹) = h / (1 + δ) := by
        dsimp only [ℓ]
        rw [← Real.rpow_mul hq_pos.le, neg_mul_neg, mul_inv_cancel₀ hV_pos.ne', Real.rpow_one]
      rw [hℓ_pow] at hpot_step
      have hquant_lt : tailQuantile μ (ℓ * (n : ℝ)⁻¹) < R_n * h := by
        have hlt1 : tailQuantile μ (ℓ * (n : ℝ)⁻¹) ≤ (1 + δ / 2) * (h / (1 + δ)) * R_n :=
          (div_le_iff₀ hQ_pos).mp hpot_step
        have hlt2 : (1 + δ / 2) * (h / (1 + δ)) < h := by
          have hmul : (1 + δ / 2) * (h / (1 + δ)) < (1 + δ) * (h / (1 + δ)) :=
            mul_lt_mul_of_pos_right (by linarith) hq_pos
          rwa [mul_div_cancel₀ _ h1δ_pos.ne'] at hmul
        calc
          tailQuantile μ (ℓ * (n : ℝ)⁻¹)
              ≤ (1 + δ / 2) * (h / (1 + δ)) * R_n := hlt1
          _ < h * R_n := mul_lt_mul_of_pos_right hlt2 hQ_pos
          _ = R_n * h := mul_comm h R_n
      have hℓn_lt_one : ℓ * (n : ℝ)⁻¹ < 1 :=
        (mul_le_of_le_one_left hn_inv_pos.le hℓ_le_one).trans_lt (by linarith)
      have hμ_le : μ.real (Set.Ici (R_n * h)) ≤ ℓ * (n : ℝ)⁻¹ := by
        have hsub : Set.Ici (R_n * h) ⊆ Set.Ioi (tailQuantile μ (ℓ * (n : ℝ)⁻¹)) :=
          fun y hy ↦ hquant_lt.trans_le hy
        exact (measureReal_mono hsub).trans
          (measureReal_Ioi_tailQuantile_le μ (mul_pos hℓ_pos hn_inv_pos) hℓn_lt_one)
      have h_eq_G : 2 * ℓ = G h := by
        dsimp only [ℓ, G]
        have hh_pos : 0 < h := h1δ_pos.trans hh
        rw [Real.div_rpow hh_pos.le h1δ_pos.le, Real.rpow_neg h1δ_pos.le, div_inv_eq_mul]
        ring
      calc
        f (R_n * h) ≤ 2 * (n : ℝ) * μ.real (Set.Ici (R_n * h)) := hf_mul_le hh1
        _ ≤ 2 * (n : ℝ) * (ℓ * (n : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hμ_le (by positivity)
        _ = 2 * ℓ := by rw [mul_comm ℓ, ← mul_assoc, mul_assoc 2, mul_inv_cancel₀ hn_pos.ne',
            mul_one]
        _ = G h := h_eq_G
    have hmono := setIntegral_mono_on (hf_mul_int.mono_set (Set.Ioi_subset_Ioi (by linarith)))
      hG_int measurableSet_Ioi h_pt
    have hG_eval : ∫ h in Set.Ioi (1 + δ), G h = 2 * (1 + δ) / (V - 1) := by
      have h1δ_pos : 0 < 1 + δ := by linarith
      dsimp only [G]
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -V < -1) h1δ_pos]
      have hpow_mul : (1 + δ) ^ V * (1 + δ) ^ (-V + 1) = 1 + δ := by
        rw [← Real.rpow_add h1δ_pos, show V + (-V + 1) = 1 by ring, Real.rpow_one]
      calc
        2 * (1 + δ) ^ V * (-(1 + δ) ^ (-V + 1) / (-V + 1))
            = 2 * ((1 + δ) ^ V * (1 + δ) ^ (-V + 1)) / (V - 1) := by
              field_simp [show V - 1 ≠ 0 by linarith, show -V + 1 ≠ 0 by linarith]
              ring
        _ = 2 * (1 + δ) / (V - 1) := by rw [hpow_mul]
    calc
      ∫ h in Set.Ioi (1 + δ), f (R_n * h) ≤ ∫ h in Set.Ioi (1 + δ), G h := hmono
      _ = 2 * (1 + δ) / (V - 1) := hG_eval
      _ = 2 * ((1 + δ) / (V - 1)) := by rw [mul_div_assoc]
      _ ≤ 2 * δ := mul_le_mul_of_nonneg_left hV_tail zero_le_two
  have hIoi1_le : ∫ h in Set.Ioi (1 : ℝ), f (R_n * h) ≤ ε := by linarith
  calc
    expectedIIDMax μ n ≤ R_n + R_n * ∫ h in Set.Ioi (1 : ℝ), f (R_n * h) := by linarith
    _ = R_n * (1 + ∫ h in Set.Ioi (1 : ℝ), f (R_n * h)) := by ring
    _ ≤ R_n * (1 + ε) := mul_le_mul_of_nonneg_left (by linarith) hQ_pos.le
    _ = (1 + ε) * R_n := by ring

/-! ### 4. Main i.i.d. asymptotic and ensemble corollaries -/

/-- Ratio convergence of the expected i.i.d. maximum to `tailQuantile μ n⁻¹`:
$\mathbb{E}[M_n] / g(1/n) \to 1$ as $n \to \infty$. -/
theorem tendsto_expectedIIDMax_div_tailQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ)
    (htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop)
    (hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ)) :
    Tendsto
      (fun n : ℕ ↦
        (if hn : n = 0 then 0 else @expectedIIDMax μ n ⟨hn⟩) / tailQuantile μ (n : ℝ)⁻¹)
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (eventually_ne_atTop 0).and <|
      (tendsto_tailQuantile_inv_atTop μ htop).eventually_gt_atTop 0 |>.and <|
      (eventually_mul_tailQuantile_le_expectedIIDMax μ hint htop hsv (half_pos hε)).and
      (eventually_expectedIIDMax_le_mul_tailQuantile μ hint htop hsv (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn0, hQ_pos, hlo, hhi⟩ := hN n hn
  let _inst : NeZero n := ⟨hn0⟩
  rw [dite_eq_right hn0, Real.dist_eq, abs_lt]
  have hlo' : 1 - ε / 2 ≤ expectedIIDMax μ n / tailQuantile μ (n : ℝ)⁻¹ :=
    (le_div_iff₀ hQ_pos).mpr hlo
  have hhi' : expectedIIDMax μ n / tailQuantile μ (n : ℝ)⁻¹ ≤ 1 + ε / 2 :=
    (div_le_iff₀ hQ_pos).mpr hhi
  constructor <;> linarith

/-- Shifted-index ratio convergence $\mathbb{E}[M_{n+1}] / g(1/(n+1)) \to 1$ as $n \to \infty$. -/
theorem tendsto_expectedIIDMax_succ_div_tailQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ)
    (htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop)
    (hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ)) :
    Tendsto
      (fun n : ℕ ↦ expectedIIDMax μ (n + 1) / tailQuantile μ ((n + 1 : ℕ) : ℝ)⁻¹)
      atTop (𝓝 1) := by
  have h := (tendsto_expectedIIDMax_div_tailQuantile μ hint htop hsv).comp
    (tendsto_add_atTop_nat 1)
  refine h.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [dite_eq_right (Nat.succ_ne_zero n)]

/-- Asymptotic equivalence of the expected i.i.d. maximum and the tail quantile at $1/n$:
$\mathbb{E}[M_n] \sim g(1/n)$ as $n \to \infty$. -/
theorem isEquivalent_expectedIIDMax_tailQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ)
    (htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop)
    (hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ)) :
    (fun n : ℕ ↦
      if hn : n = 0 then 0 else @expectedIIDMax μ n ⟨hn⟩) ~[atTop]
      (fun n : ℕ ↦ tailQuantile μ (n : ℝ)⁻¹) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_expectedIIDMax_div_tailQuantile μ hint htop hsv)

/-- Shifted-index asymptotic equivalence $\mathbb{E}[M_{n+1}] \sim g(1/(n+1))$ as
$n \to \infty$. -/
theorem isEquivalent_expectedIIDMax_succ_tailQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ)
    (htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop)
    (hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ)) :
    (fun n : ℕ ↦ expectedIIDMax μ (n + 1)) ~[atTop]
      (fun n : ℕ ↦ tailQuantile μ ((n + 1 : ℕ) : ℝ)⁻¹) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (tendsto_expectedIIDMax_succ_div_tailQuantile μ hint htop hsv)

/-- Single-sequence ensemble corollary: for an i.i.d. sequence $(X_i)_{i \in \mathbb{N}}$ on any
measurable space $(\Omega, P)$ with common marginal law $\mu$, the expected prefix maximum
satisfies $\mathbb{E}[\max_{0 \le i < n} X_i] \sim g(1/n)$ as $n \to \infty$. -/
theorem isEquivalent_integral_iidMax_seq_tailQuantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ)
    (htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop)
    (hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (X : ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        ∫ ω, @iidMax n ⟨hn⟩ Ω (fun i : Fin n ↦ X i) ω ∂P) ~[atTop]
      (fun n : ℕ ↦ tailQuantile μ (n : ℝ)⁻¹) := by
  refine (isEquivalent_expectedIIDMax_tailQuantile μ hint htop hsv).congr_left ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  let _inst : NeZero n := ⟨hn⟩
  rw [dite_eq_right hn, dite_eq_right hn]
  exact (integral_iidMax_eq_expectedIIDMax (hindep.precomp Fin.val_injective)
    fun i ↦ hlaw i).symm

/-- Arbitrary triangular ensemble corollary: for any family of finite independent i.i.d. arrays
with common marginal law $\mu$ across spaces $(\Omega_n, P_n)$, the expected maxima satisfy
$\mathbb{E}[\max_{i \in \mathrm{Fin}\,n} X_{n, i}] \sim g(1/n)$ as $n \to \infty$. -/
theorem isEquivalent_integral_iidMax_tailQuantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ)
    (htop : Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop)
    (hsv : Asymptotics.IsSlowlyVaryingAtZero (tailQuantile μ))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (X : ∀ n, [NeZero n] → Fin n → Ω n → ℝ)
    (hindep : ∀ n [NeZero n], ProbabilityTheory.iIndepFun (X n) (P n))
    (hlaw : ∀ n [NeZero n], ∀ i, ProbabilityTheory.HasLaw (X n i) μ (P n)) :
    (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        ∫ ω, @iidMax n ⟨hn⟩ (Ω n) (@X n ⟨hn⟩) ω ∂(P n)) ~[atTop]
      (fun n : ℕ ↦ tailQuantile μ (n : ℝ)⁻¹) := by
  refine (isEquivalent_expectedIIDMax_tailQuantile μ hint htop hsv).congr_left ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  let _inst : NeZero n := ⟨hn⟩
  rw [dite_eq_right hn, dite_eq_right hn]
  exact (integral_iidMax_eq_expectedIIDMax (hindep n) (hlaw n)).symm

end Papers.arxiv_2201_11390
