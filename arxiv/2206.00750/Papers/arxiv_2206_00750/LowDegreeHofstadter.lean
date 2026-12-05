module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, "A hidden signal in
   Hofstadter's $H$ sequence", arXiv:2206.00750 (v1), https://arxiv.org/abs/2206.00750. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2206_00750.AbsoluteContinuity
public import Papers.arxiv_2206_00750.AdditionalApplications
public import Papers.arxiv_2206_00750.Defs
public import Papers.arxiv_2206_00750.HofstadterNarayana
public import Papers.arxiv_2206_00750.ReplacementWeyl
public import TauCeti.NumberTheory.Pisot.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Low-Degree Generalized Hofstadter Sequences ($d \in \{1, 2, 5\}$)

Formalizes Section 8 (`\label{htype}`, lines 926–985) and Theorem 1.2 for $d \in \{2, 5\}$
(lines 256–262) of Rodrigo Angelo, *"A hidden signal in Hofstadter's $H$ sequence"*
(`arXiv:2206.00750v1`), together with the source discrepancies for $d = 2$ and $d = 5$ (the
quartic case
$d = 4$ resides in `Papers.arxiv_2206_00750.HofstadterDegreeFour`):
- **$d = 1$**: `hofstadterSeq_one_eq`, `hofstadterSeq_one_eq_ceil`, `genNarayana_one_eq_two_pow`,
  `tendsto_empiricalCircleMeasure_hofstadterSeq_one_haar`.
- **$d = 2$**: `hofstadterSeq_two_eq_floor`, `hofstadterSeq_two_ne_ceil` (with `H₂(2) = 1 ≠ 2`),
  `genNarayanaRoot_two_eq`, `tendsto_distToInt_genNarayana_two_iff`,
  `tendsto_empiricalCircleMeasure_hofstadterSeq_two`,
  `tendsto_empiricalCircleMeasure_hofstadterSeq_two_haar_of_notMem`, `goldenInvLimitMeasure`,
  `tendsto_empiricalCircleMeasure_hofstadterSeq_two_goldenInv`,
  `goldenInvLimitMeasure_ne_haarAddCircle`,
  `absolutelyContinuous_limitMeasure_hofstadterSeq_two_of_irrational`.
- **$d = 5$**: `genNarayanaRoot_five_cubic`, `not_root_plasticPoly_genNarayanaRoot_five`,
  `irrational_genNarayanaRoot_five`, `isPisot_genNarayanaRoot_five_inv`,
  `tendsto_distToInt_genNarayana_five_iff`,
  `tendsto_empiricalCircleMeasure_hofstadterSeq_five_haar`,
  `tendsto_empiricalCircleMeasure_hofstadterSeq_five_root_haar`.

## Formalization Notes
- $d = 2$ (line 941): stated as $\lceil n / \phi \rceil$, failing at $n = 2$; exact formula is
  $\lfloor (n + 1) / \phi \rfloor$.
- $d = 5$ (lines 972–984; Theorem 1.2): $\alpha_5 \in (0, 1)$ solves $x^3 + x^2 - 1 = 0$, not
  $x^3 - x - 1 = 0$, and period-6 cancellation gives
  $\|\beta j_k\| \to 0 \iff \beta \in \mathbb{Z}$, so $\beta H_5(n) \bmod 1$ is Haar-equidistributed
  for every irrational $\beta$.
-/

@[expose] public section
open scoped ENNReal Real
open Filter MeasureTheory Polynomial Set Topology
namespace Papers.arxiv_2206_00750

/-! ### Shared Auxiliary Helpers -/

private lemma irrational_intCast_mul' {α : ℝ} (hα : Irrational α) {d : ℤ} (hd : d ≠ 0) :
    Irrational ((d : ℝ) * α) := fun ⟨q, hq⟩ ↦ hα ⟨q / d, by
  rw [Rat.cast_div, Rat.cast_intCast, div_eq_iff (Int.cast_ne_zero.mpr hd), mul_comm]; exact hq⟩

private lemma int_eq_zero_of_abs_lt_half'' {z : ℤ} (hz : |(z : ℝ)| < 1 / 2) : z = 0 := by
  rw [abs_lt] at hz
  have : (-1 : ℤ) < z := by exact_mod_cast (by linarith : (-1 : ℝ) < z)
  have : z < 1 := by exact_mod_cast (by linarith : (z : ℝ) < 1)
  omega

private lemma rat_den_eq_one_of_dvd_pow (q : ℚ) {k : ℕ} (h : (q.den : ℤ) ∣ q.num ^ k) :
    q.den = 1 := Nat.eq_one_of_dvd_one ((q.reduced.symm.pow_right k).dvd_of_dvd_mul_right
  (by simpa [← Int.natAbs_pow] using Int.natCast_dvd.mp h))

private lemma norm_sq_eq_of_quad_neg_disc {b c : ℝ} (hc : b ^ 2 < 4 * c) {z : ℂ}
    (hz : z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) : ‖z‖ ^ 2 = c := by
  have him := congrArg Complex.im hz; have hre := congrArg Complex.re hz
  simp only [sq, Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, sub_zero, Complex.zero_im, Complex.zero_re] at him hre
  have hy : z.im ≠ 0 := fun hy0 ↦ by rw [hy0] at hre; nlinarith [sq_nonneg (2 * z.re + b)]
  have h2x : 2 * z.re + b = 0 := mul_right_cancel₀ hy (by linear_combination him)
  rw [Complex.sq_norm, Complex.normSq_apply]; linear_combination z.re * h2x - hre

/-- Tail recurrence for rounded values `round (β * genNarayana d k)` when
`Real.distInt (β * genNarayana d k) → 0`. -/
lemma round_rec_of_tendsto_distToInt {d : ℕ} (hd : 1 ≤ d) {β : ℝ}
    (hβ : Tendsto (fun k ↦ Real.distInt (β * (genNarayana d k : ℝ))) atTop (𝓝 0)) :
    let b : ℕ → ℤ := fun k ↦ round (β * (genNarayana d k : ℝ))
    ∃ N₀ : ℕ, (∀ k ≥ N₀, |β * (genNarayana d k : ℝ) - (b k : ℝ)| < 1 / 8) ∧
      ∀ k ≥ N₀, b (k + d) = b (k + d - 1) + b k := by
  intro b; set ε : ℕ → ℝ := fun k ↦ β * (genNarayana d k : ℝ) - (b k : ℝ)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (by simpa [ε, Real.distInt_def] using hβ :
    Tendsto (fun k ↦ |ε k|) atTop (𝓝 0))) (1 / 8) (by norm_num)
  have hε (k : ℕ) (hk : N₀ ≤ k) : |ε k| < 1 / 8 := by simpa [Real.dist_eq] using hN₀ k hk
  refine ⟨N₀, hε, fun k hk ↦ sub_eq_zero.mp (int_eq_zero_of_abs_lt_half'' ?_)⟩
  have hR : (genNarayana d (k + d) : ℝ) = (genNarayana d (k + d - 1) : ℝ) +
      (genNarayana d k : ℝ) := by exact_mod_cast genNarayana_add_self hd k
  rw [show ((b (k + d) - (b (k + d - 1) + b k) : ℤ) : ℝ) =
      ε (k + d - 1) + ε k - ε (k + d) by dsimp [ε]; push_cast; rw [hR]; ring]
  linarith [abs_sub (ε (k + d - 1) + ε k) (ε (k + d)), abs_add_le (ε (k + d - 1)) (ε k),
    hε (k + d) (by omega), hε (k + d - 1) (by omega), hε k hk]

private lemma integral_fourier_one_haarAddCircle :
    ∫ x : UnitAddCircle, fourier 1 x ∂AddCircle.haarAddCircle = 0 := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  rw [← hvol, ← UnitAddCircle.intervalIntegral_preimage 0 (fun x ↦ fourier 1 x), zero_add,
    show ∫ t in (0 : ℝ)..1, fourier 1 (t : UnitAddCircle) =
        ∫ t in (0 : ℝ)..1, Complex.exp ((2 * Real.pi * Complex.I) * (t : ℂ)) from
      intervalIntegral.integral_congr fun t _ ↦ by rw [fourier_coe_apply]; congr 1; push_cast; ring,
    integral_exp_mul_complex (by simp [Real.pi_ne_zero, Complex.I_ne_zero])]
  simp [Complex.exp_two_pi_mul_I]

private lemma tendsto_weylSum_genNarayana_zero_of_not_tendsto {d : ℕ} (hd : 1 ≤ d) {γ : ℝ}
    (hnot : ¬ Tendsto (fun k ↦ Real.distInt (γ * (genNarayana d k : ℝ))) atTop (𝓝 0)) :
    Tendsto (weylSum (fun n ↦ γ * (hofstadterSeq d n : ℝ))) atTop (𝓝 0) := by
  have hsh :
      ¬ Tendsto (fun k ↦ Real.distInt (γ * ((genNarayanaShift d k : ℤ) : ℝ))) atTop (𝓝 0) :=
    fun hlim ↦ hnot (by simpa [genNarayanaShift_succ] using (tendsto_add_atTop_iff_nat 1).mpr hlim)
  rw [show weylSum (fun n ↦ γ * (hofstadterSeq d n : ℝ)) = weylSum (fun n ↦ γ *
      (replacementSeq (genNarayana d) (fun k ↦ (genNarayanaShift d k : ℤ)) n : ℝ)) by
    ext n; simp [hofstadterSeq_eq_replacementSeq hd, realCast_replacementSeqNat]]
  exact tendsto_weylSum_replacementSeq_zero_of_not_tendsto (isMildSignature_genNarayana hd)
    (fun k ↦ (genNarayanaShift d k : ℤ)) γ hsh

private lemma tendsto_empiricalCircleMeasure_hofstadterSeq_haar_of_not_tendsto
    {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hnot : ∀ c : ℤ, c ≠ 0 →
      ¬ Tendsto (fun k ↦ Real.distInt (((c : ℝ) * β) * (genNarayana d k : ℝ))) atTop (𝓝 0)) :
    Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterSeq d n : ℝ))) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) := by
  refine tendsto_haarAddCircle_of_forall_fourier_tendsto_zero _ fun c hc ↦
    (tendsto_weylSum_genNarayana_zero_of_not_tendsto hd (hnot c hc)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [integral_fourier_empiricalCircleMeasure _ c hn]; congr 1; ext j; ring

/-- Haar equidistribution for `β * hofstadterSeq d n` when all signal frequencies lie in
`ℤ[α]` and `β ∉ ℚ[α]`. -/
lemma tendsto_empiricalCircleMeasure_hofstadterSeq_haar_of_notMem_adjoin
    {d : ℕ} (hd : 1 ≤ d) {α β : ℝ}
    (himp : ∀ γ : ℝ, Tendsto (fun k ↦ Real.distInt (γ * (genNarayana d k : ℝ))) atTop (𝓝 0) →
      γ ∈ Algebra.adjoin ℤ ({α} : Set ℝ)) (hβ : β ∉ Algebra.adjoin ℚ ({α} : Set ℝ)) :
    Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterSeq d n : ℝ))) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) := by
  refine tendsto_empiricalCircleMeasure_hofstadterSeq_haar_of_not_tendsto hd fun c hc hlim ↦ hβ ?_
  have hQ : (c : ℝ) * β ∈ Algebra.adjoin ℚ ({α} : Set ℝ) :=
    (Algebra.adjoin_le fun _ hx ↦ Algebra.subset_adjoin hx : Algebra.adjoin ℤ ({α} : Set ℝ) ≤
      (Algebra.adjoin ℚ ({α} : Set ℝ)).restrictScalars ℤ) (himp _ hlim)
  have heq : algebraMap ℚ ℝ (c : ℚ)⁻¹ * ((c : ℝ) * β) = β := by
    simp only [eq_ratCast, Rat.cast_inv, Rat.cast_intCast]; field_simp [Int.cast_ne_zero.mpr hc]
  exact heq ▸ mul_mem (algebraMap_mem _ _) hQ

/-- Existence of a weak limit measure for `β * hofstadterSeq d n` from the summable-or-non-signal
dichotomy on frequencies. -/
lemma tendsto_empiricalCircleMeasure_hofstadterSeq_of_cases {d : ℕ} (hd : 1 ≤ d)
    (β : ℝ) (hcase : ∀ γ : ℝ, Summable (fun k ↦ Real.distInt (γ * (genNarayana d k : ℝ))) ∨
      ¬ Tendsto (fun k ↦ Real.distInt (γ * (genNarayana d k : ℝ))) atTop (𝓝 0)) :
    ∃ μ : ProbabilityMeasure UnitAddCircle,
      Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterSeq d n : ℝ))) atTop (𝓝 μ) := by
  refine (tendsto_probabilityMeasure_of_forall_fourier_tendsto _ fun c ↦ ?_).imp fun _ h ↦ h.1
  by_cases hc : c = 0
  · subst hc; exact ⟨1, tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop 1] with n _; simp)⟩
  · have hweyl : ∃ L : ℂ,
        Tendsto (weylSum (fun n ↦ ((c : ℝ) * β) * (hofstadterSeq d n : ℝ))) atTop (𝓝 L) := by
      rcases hcase ((c : ℝ) * β) with hsum | hnot
      · have hsh : Summable (fun k ↦
            Real.distInt (((c : ℝ) * β) * ((genNarayanaShift d k : ℤ) : ℝ))) :=
          (summable_nat_add_iff 1).mp (by simpa [genNarayanaShift_succ] using hsum)
        rw [show weylSum (fun n ↦ ((c : ℝ) * β) * (hofstadterSeq d n : ℝ)) = weylSum (fun n ↦
            ((c : ℝ) * β) *
              (replacementSeq (genNarayana d) (fun k ↦ (genNarayanaShift d k : ℤ)) n : ℝ)) by
          ext n; simp [hofstadterSeq_eq_replacementSeq hd, realCast_replacementSeqNat]]
        exact tendsto_weylSum_replacementSeq_of_summable (isMildSignature_genNarayana hd)
          (fun k ↦ (genNarayanaShift d k : ℤ)) ((c : ℝ) * β) hsh
      · exact ⟨0, tendsto_weylSum_genNarayana_zero_of_not_tendsto hd hnot⟩
    obtain ⟨L, hL⟩ := hweyl; refine ⟨L, hL.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [integral_fourier_empiricalCircleMeasure _ c (by omega : n ≠ 0)]; congr 1; ext j; ring

private lemma distInt_zsmul_le (c : ℤ) (x : ℝ) :
    Real.distInt ((c : ℝ) * x) ≤ |(c : ℝ)| * Real.distInt x := by
  refine (Real.distInt_le_abs_sub_int ((c : ℝ) * x) (c * round x)).trans_eq ?_
  rw [Int.cast_mul, ← mul_sub, abs_mul, Real.distInt_def]

/-- Summability of `Real.distInt (β * genNarayana d k)` for all `β ∈ ℤ[α]` from powers of `α`.
-/
lemma summable_distToInt_of_adjoin_int {d : ℕ} {α β : ℝ}
    (hpow : ∀ m : ℕ, Summable (fun k ↦ Real.distInt (α ^ m * (genNarayana d k : ℝ))))
    (hβ : β ∈ Algebra.adjoin ℤ ({α} : Set ℝ)) :
    Summable (fun k ↦ Real.distInt (β * (genNarayana d k : ℝ))) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hβ; obtain ⟨p, rfl⟩ := hβ
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    exact Summable.of_nonneg_of_le (fun _ ↦ Real.distInt_nonneg _)
      (fun k ↦ by rw [map_add, add_mul]; exact Real.distInt_add_le _ _) (hp.add hq)
  | monomial m c =>
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.distInt_nonneg _)
      (fun k ↦ ?_) ((hpow m).mul_left |(c : ℝ)|)
    change Real.distInt (aeval α (monomial m c) * (genNarayana d k : ℝ)) ≤ _
    rw [aeval_monomial, mul_assoc]; exact distInt_zsmul_le c _

/-- Absolute continuity and bounded Radon--Nikodym derivative from bounded linear deviation. -/
lemma absolutelyContinuous_of_sub_mul_bounded {d : ℕ} {α C : ℝ} (hα : 0 < α)
    (hdev : ∀ n : ℕ, |(hofstadterSeq d n : ℝ) - α * (n : ℝ)| ≤ C) {β : ℝ} (hβ : Irrational β)
    {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterSeq d n : ℝ))) atTop (𝓝 μ)) :
    (μ : Measure UnitAddCircle) ≪ AddCircle.haarAddCircle ∧ ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
      ∀ᵐ x ∂AddCircle.haarAddCircle,
        (μ : Measure UnitAddCircle).rnDeriv AddCircle.haarAddCircle x ≤ M := by
  obtain ⟨B, C', hg, hfib⟩ := linear_growth_and_bounded_fibers_of_sub_mul_bounded hα hdev
  exact ⟨absolutelyContinuous_of_linear_growth_bounded_fibers hg (fun m ↦ (hfib m).1)
      (fun m ↦ (hfib m).2) hβ hμ, 4 * (B : ℝ≥0∞) * (C' : ℝ≥0∞), by finiteness,
    rnDeriv_le_of_linear_growth_bounded_fibers hg (fun m ↦ (hfib m).1) (fun m ↦ (hfib m).2) hβ hμ⟩

/-! ### Case $d = 1$: $H_1(n) = \lceil n / 2 \rceil$ and Universal Equidistribution -/

/-- Exact integer closed formula for the $d = 1$ generalized Hofstadter sequence:
$H_1(n) = (n + 1) / 2$ for every $n \in \mathbb{N}$. -/
theorem hofstadterSeq_one_eq (n : ℕ) : hofstadterSeq 1 n = (n + 1) / 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih => rcases n with _ | _ | m <;> [simp; simp;
      (rw [hofstadterSeq_succ_succ, Function.iterate_one, ih (m + 1) (by omega)]; omega)]

/-- Exact ceiling closed formula for $H_1$: $H_1(n) = \lceil n / 2 \rceil$ for every
$n \in \mathbb{N}$. -/
theorem hofstadterSeq_one_eq_ceil (n : ℕ) : hofstadterSeq 1 n = Nat.ceil ((n : ℝ) / 2) := by
  rcases n with _ | m; · simp
  rw [hofstadterSeq_one_eq, show m + 1 + 1 = m + 2 by omega]; symm
  rw [Nat.ceil_eq_iff (by omega), Nat.cast_sub (by omega)]
  have hlt : ((2 * ((m + 2) / 2) : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (by omega : 2 * ((m + 2) / 2) < m + 1 + 2)
  have hle : ((m + 1 : ℕ) : ℝ) ≤ ((2 * ((m + 2) / 2) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m + 1 ≤ 2 * ((m + 2) / 2))
  rw [Nat.cast_mul] at hlt hle; push_cast at hlt hle ⊢; exact ⟨by linarith, by linarith⟩

/-- The $d = 1$ generalized Narayana sequence is powers of $2$: `genNarayana 1 k = 2 ^ k`. -/
theorem genNarayana_one_eq_two_pow (k : ℕ) : genNarayana 1 k = 2 ^ k := by
  induction k with | zero => simp | succ k ih =>
    rw [genNarayana_add_self (d := 1) (by omega) k, Nat.add_sub_cancel, ih, pow_succ]; ring

/-- For every irrational $\alpha \in \mathbb{R}$, $\alpha H_1(n) \bmod 1$ is equidistributed on
`UnitAddCircle`. -/
theorem tendsto_empiricalCircleMeasure_hofstadterSeq_one_haar {α : ℝ} (hα : Irrational α) :
    Tendsto (empiricalCircleMeasure (fun n ↦ α * (hofstadterSeq 1 n : ℝ))) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) := by
  refine tendsto_empiricalCircleMeasure_hofstadterSeq_haar_of_not_tendsto (by omega) fun c hc ↦ ?_
  simpa [genNarayana_one_eq_two_pow] using
    not_tendsto_distInt_mul_pow (b := 2) (by omega) (irrational_intCast_mul' hα hc)

/-! ### Case $d = 2$: Exact Floor Formula, Fibonacci Base, and Step Limit Distribution -/

private lemma mul_goldenRatio_ne_nat (a b : ℕ) (ha : a ≠ 0) :
    (a : ℝ) * Real.goldenRatio ≠ (b : ℝ) := fun h ↦ Real.goldenRatio_irrational ⟨(b : ℚ) / a, by
  push_cast; rw [div_eq_iff (Nat.cast_ne_zero.mpr ha), mul_comm]; exact h.symm⟩

private lemma floor_golden_sub_eq {N : ℕ} (hN2 : 2 ≤ N) :
    Nat.floor (((Nat.floor ((N : ℝ) / Real.goldenRatio) : ℝ) + 1) / Real.goldenRatio) =
      N - Nat.floor (((N : ℝ) + 1) / Real.goldenRatio) := by
  set φ := Real.goldenRatio; set k := Nat.floor ((N : ℝ) / φ)
  set r := Nat.floor (((N : ℝ) + 1) / φ)
  have hpos := Real.goldenRatio_pos; have hsq := Real.goldenRatio_sq
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hr_le : r ≤ N := Nat.lt_succ_iff.mp ((Nat.cast_lt (α := ℝ)).mp
    ((Nat.floor_le (by positivity)).trans_lt
      (by push_cast; rw [div_lt_iff₀ hpos]; nlinarith [Real.one_lt_goldenRatio])))
  have hIrr (a b : ℕ) (ha : a ≠ 0) (hle : (a : ℝ) ≤ (b : ℝ) / φ) : (a : ℝ) * φ < (b : ℝ) :=
    (lt_div_iff₀ hpos).mp (lt_of_le_of_ne hle fun h ↦
      mul_goldenRatio_ne_nat a b ha ((div_eq_iff hpos.ne').mp h.symm).symm)
  have hk_lt_N : (k : ℝ) * φ < (N : ℝ) := by
    rcases eq_or_ne k 0 with hk0 | hk0
    · rw [hk0, Nat.cast_zero, zero_mul]; linarith
    · exact hIrr k N hk0 (Nat.floor_le (by positivity))
  have hN_lt_k1 : (N : ℝ) < ((k : ℝ) + 1) * φ :=
    (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one ((N : ℝ) / φ))
  have hr_cases : r = k ∨ r = k + 1 := by
    have hr_ge : k ≤ r := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hpos.le)
    have h1 : (r : ℝ) ≤ ((N : ℝ) + 1) / φ := Nat.floor_le (by positivity)
    have h2 : (N : ℝ) / φ < (k : ℝ) + 1 := (div_lt_iff₀ hpos).mpr hN_lt_k1
    have h3 : 1 / φ < 1 := (div_lt_one hpos).mpr Real.one_lt_goldenRatio
    have hlt : r < k + 2 := (Nat.cast_lt (α := ℝ)).mp (by
      push_cast; linarith [show ((N : ℝ) + 1) / φ = (N : ℝ) / φ + 1 / φ by ring])
    omega
  rw [Nat.floor_eq_iff (by positivity), Nat.cast_sub hr_le, le_div_iff₀ hpos, div_lt_iff₀ hpos]
  rcases hr_cases with hr_eq | hr_eq
  · have hN1 : (N : ℝ) + 1 < ((k : ℝ) + 1) * φ := (div_lt_iff₀ hpos).mp
      (by simpa [r, hr_eq] using Nat.lt_floor_add_one (((N : ℝ) + 1) / φ))
    have := mul_pos hpos (by linarith : 0 < ((k : ℝ) + 1) * φ - ((N : ℝ) + 1))
    have := mul_pos hpos (by linarith : 0 < (N : ℝ) - (k : ℝ) * φ)
    rw [hr_eq]; exact ⟨by nlinarith [hsq], by nlinarith [hsq]⟩
  · have hk1_lt : ((k : ℝ) + 1) * φ < (N : ℝ) + 1 := by
      simpa using hIrr (k + 1) (N + 1) (Nat.succ_ne_zero k)
        (by simpa [r, hr_eq] using Nat.floor_le (show 0 ≤ ((N : ℝ) + 1) / φ by positivity))
    have := mul_pos hpos (by linarith : 0 < ((k : ℝ) + 1) * φ - (N : ℝ))
    have := mul_pos hpos (by linarith : 0 < ((N : ℝ) + 1) - ((k : ℝ) + 1) * φ)
    rw [hr_eq]; push_cast; exact ⟨by nlinarith [hsq], by nlinarith [hsq]⟩

/-- Exact floor closed formula for the $d = 2$ generalized Hofstadter sequence:
$H_2(n) = \lfloor (n + 1) / \varphi \rfloor$ for every $n \in \mathbb{N}$. -/
theorem hofstadterSeq_two_eq_floor (n : ℕ) :
    hofstadterSeq 2 n = Nat.floor (((n : ℝ) + 1) / Real.goldenRatio) := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | m
    · simpa using (Nat.floor_eq_zero.mpr ((div_lt_one Real.goldenRatio_pos).mpr
        Real.one_lt_goldenRatio)).symm
    · rw [hofstadterSeq_one]; symm; rw [Nat.floor_eq_iff (by positivity)]
      rw [show (((0 + 1 : ℕ) : ℝ) + 1) = 2 by norm_num, Nat.cast_one]
      exact ⟨(one_le_div Real.goldenRatio_pos).mpr (by linarith [Real.goldenRatio_lt_two]),
        (div_lt_iff₀ Real.goldenRatio_pos).mpr (by linarith [Real.one_lt_goldenRatio])⟩
    · set N := m + 2
      have hrec : hofstadterSeq 2 N = N - hofstadterSeq 2 (hofstadterSeq 2 (N - 1)) := by
        simpa [N, Function.iterate_succ_apply', Function.iterate_one] using
          hofstadterSeq_succ_succ 2 m
      have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (by omega : N - 1 + 1 = N)
      have hprev : hofstadterSeq 2 (N - 1) = Nat.floor ((N : ℝ) / Real.goldenRatio) := by
        rw [ih (N - 1) (by omega), hN1]
      have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have hk_lt : Nat.floor ((N : ℝ) / Real.goldenRatio) < N := (Nat.cast_lt (α := ℝ)).mp
        ((Nat.floor_le (by positivity)).trans_lt (by
          rw [div_lt_iff₀ Real.goldenRatio_pos]; nlinarith [Real.one_lt_goldenRatio]))
      have hr_le : Nat.floor (((N : ℝ) + 1) / Real.goldenRatio) ≤ N :=
        Nat.lt_succ_iff.mp ((Nat.cast_lt (α := ℝ)).mp ((Nat.floor_le (by positivity)).trans_lt
          (by push_cast; rw [div_lt_iff₀ Real.goldenRatio_pos]
              nlinarith [Real.one_lt_goldenRatio])))
      rw [hrec, hprev, ih _ hk_lt, floor_golden_sub_eq (by omega), Nat.sub_sub_self hr_le]

/-- Concrete evaluation at $n = 2$: $H_2(2) = 1$. -/
theorem hofstadterSeq_two_at_two : hofstadterSeq 2 2 = 1 := by
  rw [hofstadterSeq_succ_succ, Function.iterate_succ_apply', Function.iterate_one,
    hofstadterSeq_one, hofstadterSeq_one]

/-- Exact ceiling value $\lceil 2 / \varphi \rceil = 2$, showing why the paper's stated formula
$G(n) = \lceil n / \phi \rceil$ fails at $n = 2$. -/
theorem ceil_two_div_goldenRatio : Nat.ceil ((2 : ℝ) / Real.goldenRatio) = 2 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; push_cast
  exact ⟨(one_lt_div Real.goldenRatio_pos).mpr Real.goldenRatio_lt_two,
    (div_le_iff₀ Real.goldenRatio_pos).mpr (by linarith [Real.one_lt_goldenRatio])⟩

/-- **Counterexample to the stated $d = 2$ ceiling formula (Section 8, line 941)**:
$H_2(2) = 1 \ne 2 = \lceil 2 / \varphi \rceil$. -/
theorem hofstadterSeq_two_ne_ceil :
    hofstadterSeq 2 2 ≠ Nat.ceil ((2 : ℝ) / Real.goldenRatio) := by
  rw [hofstadterSeq_two_at_two, ceil_two_div_goldenRatio]; decide

/-- The root `genNarayanaRoot 2` of $x^2 + x = 1$ in $(0, 1)$ equals `Real.goldenRatio⁻¹`. -/
theorem genNarayanaRoot_two_eq : genNarayanaRoot 2 = Real.goldenRatio⁻¹ := by
  refine genNarayanaRoot_eq_of_mem_Ioo (by omega) (inv_pos.mpr Real.goldenRatio_pos)
    (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio) ?_
  rw [show (Real.goldenRatio⁻¹) ^ 2 + Real.goldenRatio⁻¹ = (Real.goldenRatio + 1) /
      Real.goldenRatio ^ 2 by field_simp [Real.goldenRatio_ne_zero]; ring,
    ← Real.goldenRatio_sq, div_self (pow_ne_zero 2 Real.goldenRatio_ne_zero)]

private lemma summable_distToInt_genNarayana_two_of_mem {β : ℝ}
    (hβ : β ∈ Algebra.adjoin ℤ ({Real.goldenRatio} : Set ℝ)) :
    Summable (fun k ↦ Real.distInt (β * (genNarayana 2 k : ℝ))) := by
  have hgeom : Summable (fun k : ℕ ↦ |Real.goldenConj| ^ (k + 2)) :=
    (summable_geometric_of_lt_one (abs_nonneg _) (abs_lt.mpr
      ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans one_pos⟩)).comp_injective
      fun _ _ h ↦ Nat.add_right_cancel h
  refine summable_distToInt_of_adjoin_int (fun m ↦ ?_) hβ
  induction m with | zero => simp [Real.distInt_natCast] | succ m ih =>
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.distInt_nonneg _) (fun k ↦ ?_)
      (((summable_nat_add_iff 1).mpr ih).add (hgeom.mul_left (Real.goldenRatio ^ m)))
    rw [show Real.goldenRatio ^ (m + 1) * (genNarayana 2 k : ℝ) =
        Real.goldenRatio ^ m * (genNarayana 2 (k + 1) : ℝ) +
          (-Real.goldenRatio ^ m * Real.goldenConj ^ (k + 2)) by
      rw [genNarayana_two_eq_fib, genNarayana_two_eq_fib,
        ← Real.fib_succ_sub_goldenRatio_mul_fib (k + 2)]; ring]
    exact (Real.distInt_add_le _ _).trans (add_le_add le_rfl
      ((Real.distInt_le_abs_sub_int _ 0).trans_eq (by
        rw [Int.cast_zero, sub_zero, abs_mul, abs_neg,
          abs_of_nonneg (pow_nonneg Real.goldenRatio_pos.le m), abs_pow])))

/-- **Characterization of Fibonacci/Narayana-$2$ signal parameters**:
$\|\beta\,\mathrm{genNarayana}\,2\,k\| \to 0$ if and only if $\beta \in \mathbb{Z}[\varphi]$. -/
theorem tendsto_distToInt_genNarayana_two_iff (β : ℝ) :
    Tendsto (fun k ↦ Real.distInt (β * (genNarayana 2 k : ℝ))) atTop (𝓝 0) ↔
      β ∈ Algebra.adjoin ℤ ({Real.goldenRatio} : Set ℝ) := by
  refine ⟨fun hβ ↦ ?_, fun hβ ↦ (summable_distToInt_genNarayana_two_of_mem hβ).tendsto_atTop_zero⟩
  set φ := Real.goldenRatio; set b : ℕ → ℤ := fun k ↦ round (β * (genNarayana 2 k : ℝ))
  set ε : ℕ → ℝ := fun k ↦ β * (genNarayana 2 k : ℝ) - (b k : ℝ)
  obtain ⟨N₀, hε, hb_rec⟩ := round_rec_of_tendsto_distToInt (d := 2) (by omega) hβ
  let z : ℕ → ℝ := fun k ↦ φ * (b (k + 1) : ℝ) + (b k : ℝ); let zh : ℕ → ℝ := fun k ↦ φ ^ (k + 3)
  have hzh_eq (k : ℕ) : zh k = φ * (genNarayana 2 (k + 1) : ℝ) + (genNarayana 2 k : ℝ) := by
    simp only [zh, genNarayana_two_eq_fib]; exact (Real.goldenRatio_mul_fib_succ_add_fib _).symm
  have hratio (m : ℕ) : z (N₀ + m) / zh (N₀ + m) = z N₀ / zh N₀ := by
    induction m with | zero => simp | succ m ih =>
      have hb2 : (b (N₀ + m + 2) : ℝ) = (b (N₀ + m + 1) : ℝ) + (b (N₀ + m) : ℝ) := by
        exact_mod_cast hb_rec (N₀ + m) (by omega)
      have hzs : z (N₀ + m + 1) = φ * z (N₀ + m) := by
        dsimp [z]; rw [hb2]; linear_combination -(b (N₀ + m + 1) : ℝ) * Real.goldenRatio_sq
      rw [show N₀ + (m + 1) = N₀ + m + 1 by omega, hzs,
        show zh (N₀ + m + 1) = φ * zh (N₀ + m) by dsimp [zh]; rw [pow_succ'],
        mul_div_mul_left _ _ Real.goldenRatio_ne_zero, ih]
  have hz_lim : Tendsto (fun m ↦ z (N₀ + m) / zh (N₀ + m)) atTop (𝓝 β) := by
    have hzh_top : Tendsto (fun m ↦ zh (N₀ + m)) atTop atTop :=
      ((tendsto_add_atTop_iff_nat (N₀ + 3)).mpr
        (tendsto_pow_atTop_atTop_of_one_lt Real.one_lt_goldenRatio)).congr
        fun m ↦ by dsimp [zh]; congr 1; omega
    have hdiff : Tendsto (fun m ↦ z (N₀ + m) / zh (N₀ + m) - β) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m ↦ ?_)
        ((tendsto_const_nhds (x := (3 / 8 : ℝ))).div_atTop hzh_top)
      have hzhp : 0 < zh (N₀ + m) := pow_pos Real.goldenRatio_pos _
      rw [Real.norm_eq_abs, show z (N₀ + m) / zh (N₀ + m) - β =
          (z (N₀ + m) - β * zh (N₀ + m)) / zh (N₀ + m) by field_simp [hzhp.ne'],
        abs_div, abs_of_pos hzhp]
      refine div_le_div_of_nonneg_right ?_ hzhp.le
      rw [show z (N₀ + m) - β * zh (N₀ + m) = -φ * ε (N₀ + m + 1) - ε (N₀ + m) by
        dsimp [z, ε]; rw [hzh_eq]; ring]
      have h1 := abs_sub (-φ * ε (N₀ + m + 1)) (ε (N₀ + m))
      have := mul_le_mul_of_nonneg_right Real.goldenRatio_lt_two.le (abs_nonneg (ε (N₀ + m + 1)))
      rw [abs_mul, abs_neg, abs_of_pos Real.goldenRatio_pos] at h1
      linarith [hε (N₀ + m + 1) (by omega), hε (N₀ + m) (by omega)]
    simpa using hdiff.add (tendsto_const_nhds (x := β))
  have hβ_eq : β = z N₀ / zh N₀ :=
    (tendsto_nhds_unique tendsto_const_nhds (hz_lim.congr fun m ↦ hratio m)).symm
  have hφ_inv : φ⁻¹ = φ - 1 := (eq_inv_of_mul_eq_one_right (by linarith [Real.goldenRatio_sq])).symm
  have hφ_mem : φ ∈ Algebra.adjoin ℤ ({Real.goldenRatio} : Set ℝ) :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  rw [hβ_eq, div_eq_mul_inv, show (zh N₀)⁻¹ = (φ⁻¹) ^ (N₀ + 3) by simp [zh, inv_pow], hφ_inv]
  exact mul_mem (add_mem (mul_mem hφ_mem (algebraMap_mem _ (b (N₀ + 1))))
    (algebraMap_mem _ (b N₀))) (pow_mem (sub_mem hφ_mem (one_mem _)) _)

/-- For every $\beta \in \mathbb{R}$, the empirical circle measures of $\beta H_2(n) \bmod 1$
converge weakly on `UnitAddCircle`. -/
theorem tendsto_empiricalCircleMeasure_hofstadterSeq_two (β : ℝ) :
    ∃ μ : ProbabilityMeasure UnitAddCircle,
      Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterSeq 2 n : ℝ))) atTop (𝓝 μ) := by
  classical
  refine tendsto_empiricalCircleMeasure_hofstadterSeq_of_cases (by omega) β fun γ ↦ ?_
  by_cases hγ : γ ∈ Algebra.adjoin ℤ ({Real.goldenRatio} : Set ℝ)
  · exact Or.inl (summable_distToInt_genNarayana_two_of_mem hγ)
  · exact Or.inr fun hlim ↦ hγ ((tendsto_distToInt_genNarayana_two_iff γ).mp hlim)

/-- If $\beta \notin \mathbb{Q}[\varphi]$, then $\beta H_2(n) \bmod 1$ is equidistributed on
`UnitAddCircle`. -/
theorem tendsto_empiricalCircleMeasure_hofstadterSeq_two_haar_of_notMem {β : ℝ}
    (hβ : β ∉ Algebra.adjoin ℚ ({Real.goldenRatio} : Set ℝ)) :
    Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterSeq 2 n : ℝ))) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) :=
  tendsto_empiricalCircleMeasure_hofstadterSeq_haar_of_notMem_adjoin (by omega)
    (fun γ ↦ (tendsto_distToInt_genNarayana_two_iff γ).mp) hβ

/-- The limit measure of $\varphi^{-1} H_2(n) \bmod 1$ on `UnitAddCircle`: the pushforward of
Lebesgue measure on $[0, 1)$ under $t \mapsto -\varphi t \bmod 1$. -/
noncomputable def goldenInvLimitMeasure : ProbabilityMeasure UnitAddCircle :=
  let φ_map : ℝ → UnitAddCircle := fun t ↦ (-Real.goldenRatio * t : UnitAddCircle)
  have hmeas : Measurable φ_map := by fun_prop
  have hprob : IsProbabilityMeasure (Measure.map φ_map (volume.restrict (Set.Ico (0 : ℝ) 1))) := ⟨by
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]; norm_num⟩
  (Measure.map φ_map (volume.restrict (Set.Ico (0 : ℝ) 1))).toProbabilityMeasure

/-- Underlying measure formula for `goldenInvLimitMeasure`. -/
@[simp] lemma coe_goldenInvLimitMeasure :
    (goldenInvLimitMeasure : Measure UnitAddCircle) =
      Measure.map (fun t : ℝ ↦ (-Real.goldenRatio * t : UnitAddCircle))
        (volume.restrict (Set.Ico (0 : ℝ) 1)) := rfl

private lemma integral_empiricalCircleMeasure_sub_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (seq : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0)
    (f : C(UnitAddCircle, E)) :
    ∫ x, f x ∂(empiricalCircleMeasure seq n : Measure UnitAddCircle) =
      (1 / (n : ℝ)) • ∑ j ∈ Finset.range n, f ((seq j : ℝ) : UnitAddCircle) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [empiricalCircleMeasure_succ,
    TauCeti.Probability.integral_empiricalMeasure f.continuous.stronglyMeasurable, one_div]

private lemma integral_fourier_goldenInvLimitMeasure (d : ℤ) :
    ∫ x, fourier d x ∂(goldenInvLimitMeasure : Measure UnitAddCircle) = ∫ t in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (Real.goldenRatio : ℂ) * (t : ℂ)) := by
  rw [coe_goldenInvLimitMeasure, integral_map (by fun_prop : Measurable _).aemeasurable
    (map_continuous (fourier d)).aestronglyMeasurable, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [fourier_coe_apply]; congr 1; push_cast; ring

/-- Explicit limit probability measure on `UnitAddCircle` for $\beta H_2(n) \bmod 1$ when
$m\beta = u + v\varphi$ ($m \ge 1$, $u, v \in \mathbb{Z}$): the uniform average over
$(k, r) \in \{0,\dots,m-1\}^2$ of the pushforwards of Lebesgue measure on $[0, 1)$ under
$t \mapsto (u k + v(r + 1) - v\varphi t) / m \bmod 1$. -/
noncomputable def goldenAdjoinLimitMeasure (u v : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    ProbabilityMeasure UnitAddCircle :=
  let mapPair : Fin m × Fin m → ℝ → UnitAddCircle := fun p t ↦
    ((((u : ℝ) * ((p.1 : ℕ) : ℝ) + (v : ℝ) * (((p.2 : ℕ) : ℝ) + 1) -
      (v : ℝ) * Real.goldenRatio * t) / (m : ℝ) : ℝ) : UnitAddCircle)
  let sumMeas : Measure UnitAddCircle := Measure.sum fun p : Fin m × Fin m ↦
    Measure.map (mapPair p) (volume.restrict (Set.Ico (0 : ℝ) 1))
  let avgMeas : Measure UnitAddCircle := (((m * m : ℕ) : ℝ≥0∞)⁻¹) • sumMeas
  have hprob : IsProbabilityMeasure avgMeas := ⟨by
    have hm0 : m * m ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hsum : sumMeas Set.univ = ((m * m : ℕ) : ℝ≥0∞) := by
      dsimp [sumMeas]
      rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
      have hterm : ∀ p : Fin m × Fin m,
          Measure.map (mapPair p) (volume.restrict (Set.Ico (0 : ℝ) 1)) Set.univ = 1 := fun p ↦ by
        rw [Measure.map_apply (by fun_prop : Measurable (mapPair p)) MeasurableSet.univ,
          Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
          Real.volume_Ico]
        simp
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [show avgMeas Set.univ = (((m * m : ℕ) : ℝ≥0∞)⁻¹) * sumMeas Set.univ from rfl, hsum,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm0) (ENNReal.natCast_ne_top _)]⟩
  avgMeas.toProbabilityMeasure

/-- Underlying measure formula for `goldenAdjoinLimitMeasure`. -/
@[simp] lemma coe_goldenAdjoinLimitMeasure (u v : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    (goldenAdjoinLimitMeasure u v m hm : Measure UnitAddCircle) =
      (((m * m : ℕ) : ℝ≥0∞)⁻¹) • Measure.sum fun p : Fin m × Fin m ↦
        Measure.map (fun t : ℝ ↦ ((((u : ℝ) * ((p.1 : ℕ) : ℝ) +
          (v : ℝ) * (((p.2 : ℕ) : ℝ) + 1) - (v : ℝ) * Real.goldenRatio * t) /
            (m : ℝ) : ℝ) : UnitAddCircle))
          (volume.restrict (Set.Ico (0 : ℝ) 1)) := rfl

private lemma integral_fourier_goldenAdjoinLimitMeasure (u v : ℤ) {m : ℕ} (hm : 1 ≤ m) (d : ℤ) :
    ∫ x, fourier d x ∂(goldenAdjoinLimitMeasure u v m hm : Measure UnitAddCircle) =
      (1 / ((m * m : ℕ) : ℂ)) * ∑ r : Fin m, ∑ k : Fin m, ∫ t in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) *
          (((u : ℂ) * ((k : ℕ) : ℂ) + (v : ℂ) * (((r : ℕ) : ℂ) + 1) -
            (v : ℂ) * (Real.goldenRatio : ℂ) * (t : ℂ)) / (m : ℂ))) := by
  let mapPair : Fin m × Fin m → ℝ → UnitAddCircle := fun p t ↦
    ((((u : ℝ) * ((p.1 : ℕ) : ℝ) + (v : ℝ) * (((p.2 : ℕ) : ℝ) + 1) -
      (v : ℝ) * Real.goldenRatio * t) / (m : ℝ) : ℝ) : UnitAddCircle)
  let compMeas : Fin m × Fin m → Measure UnitAddCircle := fun p ↦
    Measure.map (mapPair p) (volume.restrict (Set.Ico (0 : ℝ) 1))
  have hfin_comp : ∀ p : Fin m × Fin m, IsFiniteMeasure (compMeas p) := fun p ↦ ⟨by
    dsimp [compMeas]
    rw [Measure.map_apply (by fun_prop : Measurable (mapPair p)) MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    simp⟩
  have hfin_sum : IsFiniteMeasure (Measure.sum compMeas) := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun p _ ↦ (hfin_comp p).measure_univ_lt_top⟩
  have hint_sum : Integrable (fun x : UnitAddCircle ↦ (fourier d x : ℂ))
      (Measure.sum compMeas) :=
    (map_continuous (fourier d)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [coe_goldenAdjoinLimitMeasure, integral_smul_measure, integral_sum_measure, tsum_fintype,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, one_div, Fintype.sum_prod_type_right]
  · congr 1
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    change ∫ x, fourier d x ∂(compMeas (k, r)) = _
    rw [show compMeas (k, r) = Measure.map (mapPair (k, r))
          (volume.restrict (Set.Ico (0 : ℝ) 1)) from rfl,
      integral_map (by fun_prop : Measurable (mapPair (k, r))).aemeasurable
        (map_continuous (fourier d)).aestronglyMeasurable,
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [fourier_coe_apply]; congr 1; push_cast; ring
  · exact hint_sum

private lemma tendsto_empiricalCircleMeasure_irrational_shift {α c : ℝ} (hα : Irrational α) :
    Tendsto (empiricalCircleMeasure (fun q : ℕ ↦ α * ((q : ℝ) + c))) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) := by
  refine tendsto_haarAddCircle_of_forall_fourier_tendsto_zero _ fun d hd ↦ ?_
  let z : ℂ := fourier 1 (((d : ℝ) * α : ℝ) : UnitAddCircle)
  let w0 : ℂ := fourier 1 (((d : ℝ) * α * c : ℝ) : UnitAddCircle)
  have hz_eq : z = fourier 1 (((d : ℝ) * α : ℝ) : UnitAddCircle) := rfl
  have hw0_eq : w0 = fourier 1 (((d : ℝ) * α * c : ℝ) : UnitAddCircle) := rfl
  have hz_ne1 : z ≠ 1 := fun hz1 ↦ by
    rw [hz_eq, fourier_coe_apply, Int.cast_one, Complex.ofReal_one, mul_one, div_one] at hz1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz1
    have hmul : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact irrational_intCast_mul' hα hd ⟨m, (Complex.ofReal_injective (mul_left_cancel₀ hmul
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using hm))).symm⟩
  have hnorm_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne1.symm)
  refine squeeze_zero_norm' ?_ (by simpa [one_div] using
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 / ‖1 - z‖))
  filter_upwards [eventually_ne_atTop 0] with N hN
  rw [integral_fourier_empiricalCircleMeasure _ d hN, weylSum_of_ne_zero _ hN, norm_mul,
    one_div, norm_inv, Complex.norm_natCast, ← one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpow : ∑ q ∈ Finset.range N, fourier 1 (((d : ℝ) * (α * ((q : ℝ) + c)) : ℝ) :
      UnitAddCircle) = w0 * ∑ q ∈ Finset.range N, z ^ q := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [hw0_eq, hz_eq, fourier_coe_apply, Int.cast_one, Complex.ofReal_one, mul_one, div_one]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hzn : ‖z‖ = 1 := by rw [hz_eq, fourier_apply]; exact Circle.norm_coe _
  have hw0n : ‖w0‖ = 1 := by rw [hw0_eq, fourier_apply]; exact Circle.norm_coe _
  rw [hpow, norm_mul, hw0n, one_mul, le_div_iff₀ hnorm_pos, mul_comm, norm_sub_rev 1 z, ← norm_mul,
    show (z - 1) * ∑ q ∈ Finset.range N, z ^ q = z ^ N - 1 by
      simpa [mul_comm] using geom_sum_mul z N]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_pow, hzn, one_pow, norm_one]; norm_num)

private lemma intervalIntegral_one_sub_distInt_mul (m : ℕ) (hm : 1 ≤ m) {ε : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) :
    ∫ s in (0 : ℝ)..1, (1 - max 0 (min 1 (2 * Real.distInt ((m : ℝ) * s) / ε - 1))) ≤ 2 * ε := by
  let χ₀ : ℝ → ℝ := fun t ↦ max 0 (min 1 (2 * Real.distInt t / ε - 1))
  have hχ₀_cont : Continuous χ₀ := continuous_const.max (continuous_const.min
    (((continuous_const.mul Real.continuous_distInt).div_const ε).sub continuous_const))
  have hχ₀_per : Function.Periodic (fun t ↦ 1 - χ₀ t) 1 := fun t ↦ by
    dsimp [χ₀]
    simpa using congrArg (fun x ↦ 1 - max 0 (min 1 (2 * x / ε - 1))) (Real.distInt_add_intCast t 1)
  have hχ₀_bd (t : ℝ) : 0 ≤ χ₀ t ∧ χ₀ t ≤ 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hχ₀_one {t : ℝ} (ht : ε ≤ Real.distInt t) : χ₀ t = 1 := by
    have h : 1 ≤ 2 * Real.distInt t / ε - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith
    dsimp [χ₀]; rw [min_eq_left h, max_eq_right zero_le_one]
  have h_int_01 : ∫ t in (0 : ℝ)..1, (1 - χ₀ t) ≤ 2 * ε := by
    have hic : Continuous (fun t ↦ 1 - χ₀ t) := continuous_const.sub hχ₀_cont
    have hc1 : ∀ a b : ℝ, IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume a b :=
      fun a b ↦ (continuous_const (y := (1 : ℝ))).intervalIntegrable a b
    have hL : ∫ t in (0 : ℝ)..ε, (1 - χ₀ t) ≤ ε :=
      (intervalIntegral.integral_mono_on hε.le (hic.intervalIntegrable 0 ε) (hc1 0 ε)
        fun t _ ↦ by linarith [(hχ₀_bd t).1]).trans_eq (by simp)
    have hR : ∫ t in (1 - ε)..1, (1 - χ₀ t) ≤ ε := (intervalIntegral.integral_mono_on (by linarith)
      (hic.intervalIntegrable (1 - ε) 1) (hc1 (1 - ε) 1)
      fun t _ ↦ by linarith [(hχ₀_bd t).1]).trans_eq (by simp)
    have hM : ∫ t in ε..(1 - ε), (1 - χ₀ t) = 0 :=
      (intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ by
        rw [Set.uIoc_of_le (by linarith)] at ht; rw [hχ₀_one ?_, sub_self]; rw [Real.distInt_def]
        rcases le_or_gt (round t) 0 with hr | hr
        · have : (round t : ℝ) ≤ 0 := by exact_mod_cast hr
          rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
        · have : (1 : ℝ) ≤ (round t : ℝ) := by exact_mod_cast (by omega : 1 ≤ round t)
          rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])).trans
        intervalIntegral.integral_zero
    linarith [intervalIntegral.integral_add_adjacent_intervals
        (hic.intervalIntegrable (μ := volume) 0 ε)
        (hic.intervalIntegrable (μ := volume) ε (1 - ε)),
      intervalIntegral.integral_add_adjacent_intervals
        (hic.intervalIntegrable (μ := volume) 0 (1 - ε))
        (hic.intervalIntegrable (μ := volume) (1 - ε) 1)]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcomp : ∫ s in (0 : ℝ)..1, (1 - χ₀ ((m : ℝ) * s)) =
      (m : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(m : ℝ), (1 - χ₀ t) := by
    simpa [smul_eq_mul, mul_zero, mul_one] using
      intervalIntegral.integral_comp_mul_left (fun t ↦ 1 - χ₀ t) hm_ne (a := (0 : ℝ)) (b := 1)
  have hadj : ∫ t in (0 : ℝ)..(m : ℝ), (1 - χ₀ t) =
      (m : ℝ) * ∫ t in (0 : ℝ)..1, (1 - χ₀ t) := by
    have hsum : ∑ k ∈ Finset.range m, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 - χ₀ t) =
        ∫ t in (0 : ℝ)..(m : ℝ), (1 - χ₀ t) := by
      simpa using intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ))
        (n := m) (f := fun t ↦ 1 - χ₀ t) (μ := volume)
        fun _ _ ↦ (continuous_const.sub hχ₀_cont).intervalIntegrable _ _
    rw [← hsum]
    have hterm (k : ℕ) : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 - χ₀ t) =
        ∫ t in (0 : ℝ)..1, (1 - χ₀ t) := by
      conv_lhs => rw [show (k : ℝ) = 0 + (k : ℝ) by ring,
        show ((k + 1 : ℕ) : ℝ) = 1 + (k : ℝ) by push_cast; ring]
      rw [← intervalIntegral.integral_comp_add_right (fun t ↦ 1 - χ₀ t) (k : ℝ)]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_succ, ← add_assoc]
          exact (hχ₀_per (t + (k : ℝ))).trans ih
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change ∫ s in (0 : ℝ)..1, (1 - χ₀ ((m : ℝ) * s)) ≤ 2 * ε
  rw [hcomp, hadj, inv_mul_cancel_left₀ hm_ne]
  exact h_int_01

private lemma tendsto_residue_fourier_goldenAdjoin (u v : ℤ) {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hβ : (m : ℝ) * β = (u : ℝ) + (v : ℝ) * Real.goldenRatio) (d : ℤ) (r : Fin m) :
    Tendsto (fun Q : ℕ ↦ (1 / (Q : ℂ)) * ∑ q ∈ Finset.range Q,
        fourier d ((β * (hofstadterSeq 2 (m * q + (r : ℕ)) : ℝ) : ℝ) : UnitAddCircle))
      atTop (𝓝 ((1 / (m : ℂ)) * ∑ k : Fin m, ∫ t in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) *
          (((u : ℂ) * ((k : ℕ) : ℂ) + (v : ℂ) * (((r : ℕ) : ℂ) + 1) -
            (v : ℂ) * (Real.goldenRatio : ℂ) * (t : ℂ)) / (m : ℂ))))) := by
  set φ := Real.goldenRatio
  have hφ0 : φ ≠ 0 := Real.goldenRatio_ne_zero
  let w : ℕ → ℝ := fun q ↦ φ⁻¹ * ((q : ℝ) + (((r : ℕ) : ℝ) + 1) / (m : ℝ))
  let g : ℝ → ℂ := fun s ↦ Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) *
    (((u : ℂ) * ((Int.floor ((m : ℝ) * s) : ℤ) : ℂ) + (v : ℂ) * (((r : ℕ) : ℂ) + 1) -
      (v : ℂ) * (φ : ℂ) * ((m : ℂ) * (s : ℂ) - ((Int.floor ((m : ℝ) * s) : ℤ) : ℂ))) / (m : ℂ)))
  have hg_norm (s : ℝ) : ‖g s‖ = 1 := by
    dsimp [g]
    have harg : 2 * Real.pi * Complex.I * (d : ℂ) * (((u : ℂ) * ((⌊(m : ℝ) * s⌋ : ℤ) : ℂ) +
        (v : ℂ) * (((r : ℕ) : ℂ) + 1) - (v : ℂ) * (φ : ℂ) *
          ((m : ℂ) * (s : ℂ) - ((⌊(m : ℝ) * s⌋ : ℤ) : ℂ))) / (m : ℂ)) =
        (((2 * Real.pi * (d : ℝ) * (((u : ℝ) * (⌊(m : ℝ) * s⌋ : ℝ) +
          (v : ℝ) * (((r : ℕ) : ℝ) + 1) - (v : ℝ) * φ *
            ((m : ℝ) * s - (⌊(m : ℝ) * s⌋ : ℝ))) / (m : ℝ))) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]; exact Complex.norm_exp_ofReal_mul_I _
  have hg_meas_all : Measurable g := Complex.continuous_exp.measurable.comp (by
    have hmf : Measurable fun s : ℝ ↦ ((⌊(m : ℝ) * s⌋ : ℤ) : ℝ) :=
      (continuous_of_discreteTopology (f := (Int.cast : ℤ → ℝ))).measurable.comp
        (Monotone.measurable fun _ _ h ↦
          Int.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)))
    have hmC : Measurable fun s : ℝ ↦ (((⌊(m : ℝ) * s⌋ : ℤ) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp hmf
    refine Measurable.mul measurable_const (Measurable.div ?_ measurable_const)
    exact ((Measurable.mul measurable_const hmC).add measurable_const).sub
      (Measurable.mul measurable_const ((measurable_const.mul
        Complex.continuous_ofReal.measurable).sub hmC)))
  have hterm_eq (q : ℕ) :
      fourier d ((β * (hofstadterSeq 2 (m * q + (r : ℕ)) : ℝ) : ℝ) : UnitAddCircle) =
        g (Int.fract (w q)) := by
    let K : ℤ := ⌊w q⌋
    let s : ℝ := Int.fract (w q)
    have hw_eq : w q = (K : ℝ) + s := (Int.floor_add_fract (w q)).symm
    have hmw : ((m * q + (r : ℕ) : ℕ) : ℝ) + 1 = (m : ℝ) * φ * ((K : ℝ) + s) := by
      rw [← hw_eq]; dsimp [w]; push_cast
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm0, hφ0]; ring
    have hH2_eq : (hofstadterSeq 2 (m * q + (r : ℕ)) : ℤ) =
        (m : ℤ) * K + ⌊(m : ℝ) * s⌋ := by
      have hfl : (hofstadterSeq 2 (m * q + (r : ℕ)) : ℤ) =
          ⌊(((m * q + (r : ℕ) : ℕ) : ℝ) + 1) / φ⌋ := by
        rw [hofstadterSeq_two_eq_floor]
        exact (Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le (by positivity),
          by exact_mod_cast Nat.lt_floor_add_one _⟩).symm
      rw [hfl, show (((m * q + (r : ℕ) : ℕ) : ℝ) + 1) / φ =
          (((m : ℤ) * K : ℤ) : ℝ) + (m : ℝ) * s by
        rw [hmw]; push_cast; field_simp [hφ0],
        Int.floor_intCast_add]
    have hφH2 : φ * (hofstadterSeq 2 (m * q + (r : ℕ)) : ℝ) =
        ((m * q + (r : ℕ) : ℕ) : ℝ) + 1 - φ * ((m : ℝ) * s - (⌊(m : ℝ) * s⌋ : ℝ)) := by
      have hH2R : (hofstadterSeq 2 (m * q + (r : ℕ)) : ℝ) =
          (m : ℝ) * (K : ℝ) + (⌊(m : ℝ) * s⌋ : ℝ) := by exact_mod_cast hH2_eq
      rw [hH2R, hmw]; ring
    have hdiff_int : β * (hofstadterSeq 2 (m * q + (r : ℕ)) : ℝ) -
        (((u : ℝ) * (⌊(m : ℝ) * s⌋ : ℝ) + (v : ℝ) * (((r : ℕ) : ℝ) + 1) -
          (v : ℝ) * φ * ((m : ℝ) * s - (⌊(m : ℝ) * s⌋ : ℝ))) / (m : ℝ)) =
        ((u * K + v * (q : ℤ) : ℤ) : ℝ) := by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hH2R : (hofstadterSeq 2 (m * q + (r : ℕ)) : ℝ) =
          (m : ℝ) * (K : ℝ) + (⌊(m : ℝ) * s⌋ : ℝ) := by exact_mod_cast hH2_eq
      have hmβ : (m : ℝ) * (β * (hofstadterSeq 2 (m * q + (r : ℕ)) : ℝ)) =
          ((u : ℝ) + (v : ℝ) * φ) * (hofstadterSeq 2 (m * q + (r : ℕ)) : ℝ) := by
        rw [← mul_assoc, hβ]
      have hm_mul : (m : ℝ) * (β * (hofstadterSeq 2 (m * q + (r : ℕ)) : ℝ) -
          (((u : ℝ) * (⌊(m : ℝ) * s⌋ : ℝ) + (v : ℝ) * (((r : ℕ) : ℝ) + 1) -
            (v : ℝ) * φ * ((m : ℝ) * s - (⌊(m : ℝ) * s⌋ : ℝ))) / (m : ℝ))) =
          (m : ℝ) * ((u * K + v * (q : ℤ) : ℤ) : ℝ) := by
        rw [mul_sub, mul_div_cancel₀ _ hm0, hmβ, add_mul, mul_assoc (v : ℝ) φ, hφH2]
        nth_rw 1 [hH2R]; push_cast; ring
      exact mul_left_cancel₀ hm0 hm_mul
    have hcoe : ((β * (hofstadterSeq 2 (m * q + (r : ℕ)) : ℝ) : ℝ) : UnitAddCircle) =
        ((((u : ℝ) * (⌊(m : ℝ) * s⌋ : ℝ) + (v : ℝ) * (((r : ℕ) : ℝ) + 1) -
          (v : ℝ) * φ * ((m : ℝ) * s - (⌊(m : ℝ) * s⌋ : ℝ))) / (m : ℝ) : ℝ) : UnitAddCircle) :=
      QuotientAddGroup.eq_iff_sub_mem.mpr ⟨u * K + v * (q : ℤ), by
        simpa [zsmul_eq_mul, mul_one] using hdiff_int.symm⟩
    rw [hcoe, fourier_coe_apply]
    change _ = Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) *
      (((u : ℂ) * ((⌊(m : ℝ) * s⌋ : ℤ) : ℂ) + (v : ℂ) * (((r : ℕ) : ℂ) + 1) -
        (v : ℂ) * (φ : ℂ) * ((m : ℂ) * (s : ℂ) - ((⌊(m : ℝ) * s⌋ : ℤ) : ℂ))) / (m : ℂ)))
    congr 1; push_cast; ring
  have hg_int_eq : ∫ s in (0 : ℝ)..1, g s = (1 / (m : ℂ)) * ∑ k : Fin m, ∫ t in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) *
        (((u : ℂ) * ((k : ℕ) : ℂ) + (v : ℂ) * (((r : ℕ) : ℂ) + 1) -
          (v : ℂ) * (φ : ℂ) * (t : ℂ)) / (m : ℂ))) := by
    let gk : ℕ → ℝ → ℂ := fun k t ↦ Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) *
      (((u : ℂ) * (k : ℂ) + (v : ℂ) * (((r : ℕ) : ℂ) + 1) -
        (v : ℂ) * (φ : ℂ) * (t : ℂ)) / (m : ℂ)))
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hadj : ∫ s in (0 : ℝ)..1, g s = ∑ k ∈ Finset.range m,
        ∫ s in ((k : ℝ) / (m : ℝ))..(((k + 1 : ℕ) : ℝ) / (m : ℝ)), g s := by
      have h1 := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ ↦ (k : ℝ) / (m : ℝ)) (n := m) (f := g) (μ := volume) fun k _ ↦ by
        refine IntervalIntegrable.mono_fun'
          ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).intervalIntegrable _ _)
          hg_meas_all.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
        change ‖g s‖ ≤ 1; rw [hg_norm s]
      simpa [div_self hm_ne] using h1.symm
    rw [hadj, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ∫ t in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (((u : ℂ) * (k : ℂ) +
        (v : ℂ) * (((r : ℕ) : ℂ) + 1) - (v : ℂ) * (φ : ℂ) * (t : ℂ)) / (m : ℂ)))) m,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hle_ep : (k : ℝ) / (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ) := by
      gcongr; exact_mod_cast Nat.le_succ k
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc ((k : ℝ) / (m : ℝ)) (((k + 1 : ℕ) : ℝ) / (m : ℝ)) →
        g s = gk k ((m : ℝ) * s - (k : ℝ)) := by
      have hne_end : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ ((k + 1 : ℕ) : ℝ) / (m : ℝ) :=
        ae_iff.mpr (by simp)
      filter_upwards [hne_end] with s hs_ne hs_mem
      rw [Set.uIoc_of_le hle_ep] at hs_mem
      have hs_lt : s < ((k + 1 : ℕ) : ℝ) / (m : ℝ) := lt_of_le_of_ne hs_mem.2 hs_ne
      have hfl_k : ⌊(m : ℝ) * s⌋ = (k : ℤ) := Int.floor_eq_iff.mpr ⟨by
        push_cast; exact (div_lt_iff₀' hm_pos).mp hs_mem.1 |>.le, by
        push_cast; exact_mod_cast (lt_div_iff₀' hm_pos).mp hs_lt⟩
      dsimp [g, gk]; rw [hfl_k]; push_cast; rfl
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_comp_mul_sub (gk k) hm_ne (k : ℝ),
      show (m : ℝ) * ((k : ℝ) / (m : ℝ)) - (k : ℝ) = 0 by field_simp [hm_ne]; ring,
      show (m : ℝ) * (((k + 1 : ℕ) : ℝ) / (m : ℝ)) - (k : ℝ) = 1 by
        push_cast; field_simp [hm_ne]; ring,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, one_div]
  rw [← hg_int_eq]
  have heq_w : Tendsto (empiricalCircleMeasure w) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) :=
    tendsto_empiricalCircleMeasure_irrational_shift Real.goldenRatio_irrational.inv
  rw [Metric.tendsto_atTop]; intro η hη
  set ε := min (1 / 8) (η / 6); have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε8 : ε ≤ 1 / 8 := min_le_left _ _
  let χ : ℝ → ℝ := fun s ↦ max 0 (min 1 (2 * Real.distInt ((m : ℝ) * s) / ε - 1))
  have hχ_cont : Continuous χ := continuous_const.max (continuous_const.min
    (((continuous_const.mul (Real.continuous_distInt.comp
      (continuous_const_mul (m : ℝ)))).div_const ε).sub continuous_const))
  have hχ_bd (s : ℝ) : 0 ≤ χ s ∧ χ s ≤ 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hχ_per : Function.Periodic χ 1 := fun s ↦ by
    dsimp [χ]
    have hadd : Real.distInt ((m : ℝ) * (s + 1)) = Real.distInt ((m : ℝ) * s) := by
      rw [mul_add, mul_one, ← Int.cast_natCast m, Real.distInt_add_intCast]
    rw [hadd]
  have hχ_zero {s : ℝ} (hs : Real.distInt ((m : ℝ) * s) ≤ ε / 2) : χ s = 0 :=
    max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ((div_le_one hε_pos).mpr (by linarith))))
  let h_real : ℝ → ℂ := fun s ↦ (χ s : ℂ) * g (Int.fract s)
  have hh_cont : Continuous h_real := continuous_iff_continuousAt.mpr fun s₀ ↦ by
    by_cases hs₀ : Real.distInt ((m : ℝ) * s₀) < ε / 2
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [(isOpen_lt (Real.continuous_distInt.comp
        (continuous_const_mul (m : ℝ))) continuous_const).mem_nhds hs₀] with s hs
      have hs' : Real.distInt ((m : ℝ) * s) < ε / 2 := hs
      dsimp [h_real]; rw [hχ_zero hs'.le]; simp
    · let K₀ : ℤ := ⌊s₀⌋; let j₀ : ℤ := ⌊(m : ℝ) * (s₀ - (K₀ : ℝ))⌋
      have hs₀_int : s₀ ≠ (K₀ : ℝ) := fun h ↦ by
        have h1 : Real.distInt ((m : ℝ) * s₀) = 0 := by
          rw [h, ← Int.cast_natCast m, ← Int.cast_mul, Real.distInt_intCast]
        rw [h1] at hs₀; exact hs₀ (half_pos hε_pos)
      have hms₀_int : (m : ℝ) * (s₀ - (K₀ : ℝ)) ≠ (j₀ : ℝ) := fun h ↦ by
        have h1 : Real.distInt ((m : ℝ) * s₀) = 0 := by
          rw [show (m : ℝ) * s₀ = (m : ℝ) * (s₀ - (K₀ : ℝ)) + ((m : ℤ) * K₀ : ℤ) by
            push_cast; ring, Real.distInt_add_intCast, h, Real.distInt_intCast]
        rw [h1] at hs₀; exact hs₀ (half_pos hε_pos)
      have hg_loc : Continuous fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) *
          (((u : ℂ) * (j₀ : ℂ) + (v : ℂ) * (((r : ℕ) : ℂ) + 1) - (v : ℂ) * (φ : ℂ) *
            ((m : ℂ) * ((s : ℂ) - (K₀ : ℂ)) - (j₀ : ℂ))) / (m : ℂ))) := by fun_prop
      refine ((Complex.continuous_ofReal.comp hχ_cont).mul hg_loc).continuousAt.congr ?_
      have hU1 : ∀ᶠ s in 𝓝 s₀, (K₀ : ℝ) < s ∧ s < (K₀ : ℝ) + 1 := isOpen_Ioo.mem_nhds
        ⟨lt_of_le_of_ne (Int.floor_le s₀) hs₀_int.symm, Int.lt_floor_add_one s₀⟩
      have hU2 : ∀ᶠ s in 𝓝 s₀, (j₀ : ℝ) < (m : ℝ) * (s - (K₀ : ℝ)) ∧
          (m : ℝ) * (s - (K₀ : ℝ)) < (j₀ : ℝ) + 1 :=
        ((isOpen_Ioo.preimage (continuous_const.mul (continuous_id.sub continuous_const))).mem_nhds
          ⟨lt_of_le_of_ne (Int.floor_le _) hms₀_int.symm, Int.lt_floor_add_one _⟩)
      filter_upwards [hU1, hU2] with s hs1 hs2
      have hKs : ⌊s⌋ = K₀ := Int.floor_eq_iff.mpr ⟨hs1.1.le, hs1.2⟩
      have hjs : ⌊(m : ℝ) * Int.fract s⌋ = j₀ := by
        rw [Int.fract, hKs]; exact Int.floor_eq_iff.mpr ⟨hs2.1.le, hs2.2⟩
      dsimp [h_real, g]; rw [hjs, Int.fract, hKs]; push_cast; rfl
  have hh_per : Function.Periodic h_real 1 := fun s ↦ by
    dsimp [h_real]; rw [hχ_per s, Int.fract_add_one]
  let oneSubPsi : C(UnitAddCircle, ℝ) :=
    1 - ⟨hχ_per.lift,
      QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr hχ_cont⟩
  let h_circle : C(UnitAddCircle, ℂ) :=
    ⟨hh_per.lift, QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr hh_cont⟩
  have h_int_χ : ∫ s in (0 : ℝ)..1, (1 - χ s) ≤ 2 * ε :=
    intervalIntegral_one_sub_distInt_mul m hm hε_pos hε8
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  have h_oneSubPsi : ∫ x, oneSubPsi x ∂AddCircle.haarAddCircle ≤ 2 * ε := by
    rw [← hvol, ← UnitAddCircle.intervalIntegral_preimage 0 (fun x ↦ oneSubPsi x), zero_add]
    simpa [oneSubPsi, Function.Periodic.lift_coe] using h_int_χ
  have hh_int_diff :
      ‖(∫ x, h_circle x ∂AddCircle.haarAddCircle) - ∫ s in (0 : ℝ)..1, g s‖ ≤ 2 * ε := by
    rw [← hvol, ← UnitAddCircle.intervalIntegral_preimage 0 (fun x ↦ h_circle x), zero_add]
    have hcongr : ∫ s in (0 : ℝ)..1, h_circle (s : UnitAddCircle) =
        ∫ s in (0 : ℝ)..1, (χ s : ℂ) * g s := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [Set.uIoc_of_le (by norm_num)] at hs
      change hh_per.lift (s : UnitAddCircle) = (χ s : ℂ) * g s; rw [Function.Periodic.lift_coe]
      rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · have hχ1 : χ 1 = 0 := hχ_zero (by
          rw [mul_one, ← Int.cast_natCast m, Real.distInt_intCast]; positivity)
        dsimp [h_real]; simp [hχ1]
      · dsimp [h_real]; rw [Int.fract_eq_self.mpr ⟨hs.1.le, hs1⟩]
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.uIoc 0 1)) :=
      hg_meas_all.aestronglyMeasurable
    have hg_int : IntervalIntegrable g volume 0 1 := IntervalIntegrable.mono_fun'
      ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).intervalIntegrable 0 1) hg_meas
      (Eventually.of_forall fun s ↦ by change ‖g s‖ ≤ 1; rw [hg_norm s])
    have hχg_int : IntervalIntegrable (fun s ↦ (χ s : ℂ) * g s) volume 0 1 :=
      IntervalIntegrable.mono_fun'
        ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).intervalIntegrable 0 1)
        ((Complex.continuous_ofReal.comp hχ_cont).aestronglyMeasurable.mul hg_meas)
        (Eventually.of_forall fun s ↦ by
          change ‖(χ s : ℂ) * g s‖ ≤ 1
          rw [norm_mul, hg_norm s, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hχ_bd s).1]; exact (hχ_bd s).2)
    rw [hcongr, ← intervalIntegral.integral_sub hχg_int hg_int]
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
      ((intervalIntegral.integral_mono_on (by norm_num) (hχg_int.sub hg_int).norm
        ((continuous_const.sub hχ_cont).intervalIntegrable 0 1) fun s _ ↦ ?_).trans h_int_χ)
    change ‖(χ s : ℂ) * g s - g s‖ ≤ 1 - χ s
    rw [show (χ s : ℂ) * g s - g s = ((χ s - 1 : ℝ) : ℂ) * g s by push_cast; ring, norm_mul,
      hg_norm s, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [(hχ_bd s).2])]; exact le_of_eq (by ring)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp
    ((MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1
      heq_w (BoundedContinuousFunction.mkOfCompact h_circle))) ε hε_pos
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp
    (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      heq_w (BoundedContinuousFunction.mkOfCompact oneSubPsi))) ε hε_pos
  refine ⟨max 1 (max N₁ N₂), fun Q hQ ↦ ?_⟩; have hQ0 : Q ≠ 0 := by omega
  have hdiff_meas : ‖((1 / (Q : ℂ)) * ∑ q ∈ Finset.range Q,
        fourier d ((β * (hofstadterSeq 2 (m * q + (r : ℕ)) : ℝ) : ℝ) : UnitAddCircle)) -
        ∫ x, h_circle x ∂(empiricalCircleMeasure w Q : Measure UnitAddCircle)‖ ≤
      ∫ x, oneSubPsi x ∂(empiricalCircleMeasure w Q : Measure UnitAddCircle) := by
    rw [integral_empiricalCircleMeasure_sub_of_ne_zero _ hQ0 h_circle,
      integral_empiricalCircleMeasure_sub_of_ne_zero _ hQ0 oneSubPsi]
    simp only [smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, norm_mul, norm_div, norm_one,
      Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_))
      (by positivity)
    have h1 : fourier d ((β * (hofstadterSeq 2 (m * q + (r : ℕ)) : ℝ) : ℝ) : UnitAddCircle) -
        h_circle (w q : UnitAddCircle) = ((1 - χ (w q) : ℝ) : ℂ) * g (Int.fract (w q)) := by
      rw [hterm_eq q]; change g (Int.fract (w q)) - hh_per.lift (w q : UnitAddCircle) = _
      rw [Function.Periodic.lift_coe]; dsimp [h_real]; push_cast; ring
    have h2 : oneSubPsi (w q : UnitAddCircle) = 1 - χ (w q) := by
      change 1 - hχ_per.lift (w q : UnitAddCircle) = 1 - χ (w q); rw [Function.Periodic.lift_coe]
    rw [h1, h2, norm_mul, hg_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [(hχ_bd (w q)).2])]
  have h1 : ‖(∫ x, h_circle x ∂(empiricalCircleMeasure w Q : Measure UnitAddCircle)) -
      ∫ x, h_circle x ∂AddCircle.haarAddCircle‖ < ε := by
    simpa [dist_eq_norm] using hN₁ Q (by omega)
  have h2 : ∫ x, oneSubPsi x ∂(empiricalCircleMeasure w Q : Measure UnitAddCircle) < 3 * ε := by
    have hlt := hN₂ Q (by omega)
    change |∫ x, oneSubPsi x ∂(empiricalCircleMeasure w Q : Measure UnitAddCircle) -
      ∫ x, oneSubPsi x ∂AddCircle.haarAddCircle| < ε at hlt
    linarith [h_oneSubPsi, (abs_lt.mp hlt).2]
  rw [dist_eq_norm]
  let A := (1 / (Q : ℂ)) * ∑ q ∈ Finset.range Q,
    fourier d ((β * (hofstadterSeq 2 (m * q + (r : ℕ)) : ℝ) : ℝ) : UnitAddCircle)
  let B := ∫ x, h_circle x ∂(empiricalCircleMeasure w Q : Measure UnitAddCircle)
  let C := ∫ x, h_circle x ∂AddCircle.haarAddCircle
  have ht1 := norm_add_le (A - B) ((B - C) + (C - ∫ s in (0 : ℝ)..1, g s))
  have ht2 := norm_add_le (B - C) (C - ∫ s in (0 : ℝ)..1, g s)
  rw [show (A - B) + ((B - C) + (C - ∫ s in (0 : ℝ)..1, g s)) =
      A - ∫ s in (0 : ℝ)..1, g s by ring] at ht1
  change ‖A - B‖ ≤ _ at hdiff_meas
  have hlt6 : ‖A - ∫ s in (0 : ℝ)..1, g s‖ < 6 * ε := by linarith
  exact hlt6.trans_le (by linarith [min_le_right (1 / 8 : ℝ) (η / 6)])

private lemma sum_range_mul_eq_sum_fin {α : Type*} [AddCommMonoid α] (m Q : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.range (m * Q), f j =
      ∑ r : Fin m, ∑ q ∈ Finset.range Q, f (m * q + (r : ℕ)) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
    congr 1; exact (Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ f (m * Q + r)) m).symm

/-- **Explicit limit distributions for $d = 2$ on $\mathbb{Q}[\varphi]$ (Section 8, line 953)**:
for any $\beta \in \mathbb{Q}[\varphi]$ written with $m\beta = u + v\varphi$ ($m \ge 1$,
$u, v \in \mathbb{Z}$), $\beta H_2(n) \bmod 1$ converges weakly to
`goldenAdjoinLimitMeasure u v m hm`. -/
theorem tendsto_empiricalCircleMeasure_hofstadterSeq_two_of_mem_adjoin {u v : ℤ} {m : ℕ}
    (hm : 1 ≤ m) {β : ℝ} (hβ : (m : ℝ) * β = (u : ℝ) + (v : ℝ) * Real.goldenRatio) :
    Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterSeq 2 n : ℝ))) atTop
      (𝓝 (goldenAdjoinLimitMeasure u v m hm)) := by
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_fourier_tendsto]; intro d
  let f : ℕ → ℂ := fun j ↦ fourier d ((β * (hofstadterSeq 2 j : ℝ) : ℝ) : UnitAddCircle)
  have hf_eq (j : ℕ) : f j = fourier d ((β * (hofstadterSeq 2 j : ℝ) : ℝ) : UnitAddCircle) := rfl
  let I : Fin m → ℂ := fun r ↦ (1 / (m : ℂ)) * ∑ k : Fin m, ∫ t in (0 : ℝ)..1,
    Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) *
      (((u : ℂ) * ((k : ℕ) : ℂ) + (v : ℂ) * (((r : ℕ) : ℂ) + 1) -
        (v : ℂ) * (Real.goldenRatio : ℂ) * (t : ℂ)) / (m : ℂ)))
  have havg_eq : (1 / (m : ℂ)) * ∑ r : Fin m, I r =
      ∫ x, fourier d x ∂(goldenAdjoinLimitMeasure u v m hm : Measure UnitAddCircle) := by
    rw [integral_fourier_goldenAdjoinLimitMeasure u v hm d]; dsimp [I]
    simp_rw [← Finset.mul_sum, ← mul_assoc]; rw [one_div_mul_one_div, ← Nat.cast_mul]
  rw [← havg_eq]
  have hQ_lim : Tendsto (fun Q : ℕ ↦ (1 / (m : ℂ)) * ∑ r : Fin m,
      ((1 / (Q : ℂ)) * ∑ q ∈ Finset.range Q, f (m * q + (r : ℕ)))) atTop
      (𝓝 ((1 / (m : ℂ)) * ∑ r : Fin m, I r)) :=
    (tendsto_finsetSum Finset.univ fun r _ ↦
      tendsto_residue_fourier_goldenAdjoin u v hm hβ d r).const_mul (1 / (m : ℂ))
  have hdiv_top : Tendsto (fun N : ℕ ↦ N / m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨m * B, fun N hN ↦ (Nat.le_div_iff_mul_le hm).mpr (by linarith)⟩
  have hQ_comp : Tendsto (fun N : ℕ ↦ (1 / (m : ℂ)) * ∑ r : Fin m,
      ((1 / ((N / m : ℕ) : ℂ)) * ∑ q ∈ Finset.range (N / m), f (m * q + (r : ℕ)))) atTop
      (𝓝 ((1 / (m : ℂ)) * ∑ r : Fin m, I r)) := hQ_lim.comp hdiv_top
  have hdiff_zero : Tendsto (fun N : ℕ ↦
      ∫ x, fourier d x ∂(empiricalCircleMeasure
        (fun n ↦ β * (hofstadterSeq 2 n : ℝ)) N : Measure UnitAddCircle) -
      (1 / (m : ℂ)) * ∑ r : Fin m,
        ((1 / ((N / m : ℕ) : ℂ)) * ∑ q ∈ Finset.range (N / m), f (m * q + (r : ℕ))))
      atTop (𝓝 0) := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrem : Tendsto (fun N : ℕ ↦ 2 * (m : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 2 * (m : ℝ))).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' ?_ hrem)
    filter_upwards [eventually_ge_atTop m] with N hNm
    set Q := N / m
    have hQ_pos : 0 < Q := Nat.div_pos hNm hm
    have hN_ne : N ≠ 0 := by omega
    have hQ_ne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmQN : m * Q ≤ N := Nat.mul_div_le N m
    have hrem_lt : N - m * Q < m := by
      have hdiv_mod : m * Q + N % m = N := Nat.div_add_mod N m
      have hmod := Nat.mod_lt N hm
      omega
    have hsplit : Finset.range N = Finset.range (m * Q) ∪ Finset.Ico (m * Q) N := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (m * Q)) (Finset.Ico (m * Q) N) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_range.mp h1).not_ge (Finset.mem_Ico.mp h2).1
    rw [integral_fourier_empiricalCircleMeasure _ d hN_ne, weylSum_of_ne_zero _ hN_ne]
    have hsum_eq : ∑ j ∈ Finset.range N, fourier 1
        (((d : ℝ) * (β * (hofstadterSeq 2 j : ℝ)) : ℝ) : UnitAddCircle) =
        ∑ j ∈ Finset.range N, f j := Finset.sum_congr rfl fun j _ ↦ by
      rw [hf_eq j, fourier_coe_apply, fourier_coe_apply]; congr 1; push_cast; ring
    rw [hsum_eq, hsplit, Finset.sum_union hdisj, sum_range_mul_eq_sum_fin]
    have hfn (j : ℕ) : ‖f j‖ = 1 := by rw [hf_eq j, fourier_apply]; exact Circle.norm_coe _
    let B := ∑ r : Fin m, (1 / (Q : ℂ)) * ∑ q ∈ Finset.range Q, f (m * q + (r : ℕ))
    have hB_norm : ‖B‖ ≤ (m : ℝ) := (norm_sum_le _ _).trans (by
      calc ∑ r : Fin m, ‖(1 / (Q : ℂ)) * ∑ q ∈ Finset.range Q, f (m * q + (r : ℕ))‖
        _ ≤ ∑ _r : Fin m, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ by
            rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
            calc (Q : ℝ)⁻¹ * ‖∑ q ∈ Finset.range Q, f (m * q + (r : ℕ))‖
              _ ≤ (Q : ℝ)⁻¹ * (Q : ℝ) := mul_le_mul_of_nonneg_left
                  ((norm_sum_le _ _).trans (by
                    simp_rw [hfn, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
                    exact le_rfl)) (by positivity)
              _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hQ_pos.ne')
        _ = (m : ℝ) := by simp)
    have hS_eq : ∑ r : Fin m, ∑ q ∈ Finset.range Q, f (m * q + (r : ℕ)) = (Q : ℂ) * B := by
      dsimp [B]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_assoc, mul_one_div_cancel hQ_ne, one_mul]
    have hdecomp : (1 / (N : ℂ)) * ((Q : ℂ) * B + ∑ j ∈ Finset.Ico (m * Q) N, f j) -
        (1 / (m : ℂ)) * B = ((1 / (N : ℂ)) * (Q : ℂ) - 1 / (m : ℂ)) * B +
          (1 / (N : ℂ)) * ∑ j ∈ Finset.Ico (m * Q) N, f j := by ring
    rw [hS_eq, hdecomp]
    have h1 : ‖((1 / (N : ℂ)) * (Q : ℂ) - 1 / (m : ℂ)) * B‖ ≤ (m : ℝ) / (N : ℝ) := by
      have hc : ‖(1 / (N : ℂ)) * (Q : ℂ) - 1 / (m : ℂ)‖ = ((N - m * Q : ℕ) : ℝ) /
          ((N : ℝ) * (m : ℝ)) := by
        rw [show (1 / (N : ℂ)) * (Q : ℂ) - 1 / (m : ℂ) =
            -((((N - m * Q : ℕ) : ℝ) / ((N : ℝ) * (m : ℝ)) : ℝ) : ℂ) by
          have hsub : ((N - m * Q : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) * (Q : ℝ) := by
            rw [Nat.cast_sub hmQN, Nat.cast_mul]
          rw [hsub]; push_cast; field_simp [Nat.cast_ne_zero.mpr hN_ne, hmC]; ring,
          norm_neg, Complex.norm_of_nonneg (by positivity)]
      rw [norm_mul, hc]
      calc (((N - m * Q : ℕ) : ℝ) / ((N : ℝ) * (m : ℝ))) * ‖B‖
        _ ≤ (((N - m * Q : ℕ) : ℝ) / ((N : ℝ) * (m : ℝ))) * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hB_norm (by positivity)
        _ = ((N - m * Q : ℕ) : ℝ) / (N : ℝ) := by field_simp [hm_ne]
        _ ≤ (m : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hrem_lt.le)
            (by positivity)
    have h2 : ‖(1 / (N : ℂ)) * ∑ j ∈ Finset.Ico (m * Q) N, f j‖ ≤ (m : ℝ) / (N : ℝ) := by
      rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
      gcongr; refine (norm_sum_le _ _).trans ?_
      simp_rw [hfn, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      exact_mod_cast hrem_lt.le
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    calc ‖((1 / (N : ℂ)) * (Q : ℂ) - 1 / (m : ℂ)) * B +
          (1 / (N : ℂ)) * ∑ j ∈ Finset.Ico (m * Q) N, f j‖
        ≤ ‖((1 / (N : ℂ)) * (Q : ℂ) - 1 / (m : ℂ)) * B‖ +
          ‖(1 / (N : ℂ)) * ∑ j ∈ Finset.Ico (m * Q) N, f j‖ := norm_add_le _ _
      _ ≤ (m : ℝ) / (N : ℝ) + (m : ℝ) / (N : ℝ) := add_le_add h1 h2
      _ = 2 * (m : ℝ) / (N : ℝ) := by ring
  simpa only [zero_add] using (hdiff_zero.add hQ_comp).congr (fun N ↦ sub_add_cancel _ _)

private lemma goldenInvLimitMeasure_eq_goldenAdjoinLimitMeasure :
    goldenInvLimitMeasure = goldenAdjoinLimitMeasure (-1) 1 1 le_rfl := by
  refine MeasureTheory.ProbabilityMeasure.ext_of_forall_integral_fourier_eq fun d ↦ ?_
  rw [integral_fourier_goldenInvLimitMeasure d,
    integral_fourier_goldenAdjoinLimitMeasure (-1) 1 le_rfl d]
  simp only [Nat.cast_one, div_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
    Fin.val_zero, Finset.sum_singleton, Nat.cast_zero, Int.cast_neg, Int.cast_one, mul_zero,
    zero_add]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show 2 * Real.pi * Complex.I * (d : ℂ) * (1 - (Real.goldenRatio : ℂ) * (t : ℂ)) =
      ((d : ℂ) * (2 * Real.pi * Complex.I)) +
        (-2 * Real.pi * Complex.I * (d : ℂ) * (Real.goldenRatio : ℂ) * (t : ℂ)) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- **Explicit weak limit for $d = 2$ at $\alpha = \varphi^{-1}$ (Section 8, lines 949–953)**:
$\varphi^{-1} H_2(n) \bmod 1$ converges weakly to `goldenInvLimitMeasure`. -/
theorem tendsto_empiricalCircleMeasure_hofstadterSeq_two_goldenInv :
    Tendsto (empiricalCircleMeasure (fun n ↦ genNarayanaRoot 2 * (hofstadterSeq 2 n : ℝ)))
      atTop (𝓝 goldenInvLimitMeasure) := by
  rw [goldenInvLimitMeasure_eq_goldenAdjoinLimitMeasure]
  refine tendsto_empiricalCircleMeasure_hofstadterSeq_two_of_mem_adjoin le_rfl ?_
  rw [Nat.cast_one, one_mul, genNarayanaRoot_two_eq, Int.cast_neg, Int.cast_one, one_mul]
  exact (eq_inv_of_mul_eq_one_right (by linear_combination Real.goldenRatio_sq)).symm

/-- **Non-uniformity of the $d = 2$ limit measure at $\alpha = \varphi^{-1}$**:
`goldenInvLimitMeasure` differs from Haar measure on `UnitAddCircle`. -/
theorem goldenInvLimitMeasure_ne_haarAddCircle :
    goldenInvLimitMeasure ≠ AddCircle.haarAddCircle.toProbabilityMeasure := by
  intro heq; have h1 := congrArg (fun m : ProbabilityMeasure UnitAddCircle ↦
    ∫ x, fourier 1 x ∂(m : Measure UnitAddCircle)) heq
  simp only [Measure.coe_toProbabilityMeasure] at h1
  rw [integral_fourier_one_haarAddCircle, integral_fourier_goldenInvLimitMeasure 1] at h1
  have hne : (-2 : ℂ) * Real.pi * Complex.I * (Real.goldenRatio : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr Real.goldenRatio_pos.ne')
  have hcongr : ∫ t in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * (1 : ℤ) * (Real.goldenRatio : ℂ) * (t : ℂ)) =
      ∫ t in (0 : ℝ)..1,
        Complex.exp ((-2 * Real.pi * Complex.I * (Real.goldenRatio : ℂ)) * (t : ℂ)) :=
    intervalIntegral.integral_congr fun t _ ↦ by congr 1; push_cast; ring
  rw [hcongr, integral_exp_mul_complex hne, Complex.ofReal_one, Complex.ofReal_zero,
    mul_one, mul_zero, Complex.exp_zero, div_eq_zero_iff] at h1
  rcases h1 with hnum | hden
  · obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hnum)
    have hmul : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact Real.goldenRatio_irrational ⟨-m, by
      simpa using (Complex.ofReal_injective (mul_left_cancel₀ hmul (by
        calc ((2 : ℂ) * Real.pi * Complex.I) * (Real.goldenRatio : ℂ)
          _ = -(-2 * Real.pi * Complex.I * (Real.goldenRatio : ℂ)) := by ring
          _ = -(↑m * (2 * Real.pi * Complex.I)) := by rw [hm]
          _ = ((2 : ℂ) * Real.pi * Complex.I) * ((-m : ℝ) : ℂ) := by push_cast; ring))).symm⟩
  · exact hne hden

/-- The root `genNarayanaRoot 2 = Real.goldenRatio⁻¹` is irrational. -/
theorem irrational_genNarayanaRoot_two : Irrational (genNarayanaRoot 2) := by
  rw [genNarayanaRoot_two_eq]; exact Real.goldenRatio_irrational.inv

/-- **Absolute continuity for $d = 2$ (Section 8 & Lemma 6.1)**: for every irrational
$\beta \in \mathbb{R}$, every weak limit measure $\mu$ of $\beta H_2(n) \bmod 1$ is absolutely
continuous with respect to Haar measure on `UnitAddCircle` with bounded Radon--Nikodym
derivative. -/
theorem absolutelyContinuous_limitMeasure_hofstadterSeq_two_of_irrational
    {β : ℝ} (hβ : Irrational β) {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterSeq 2 n : ℝ))) atTop (𝓝 μ)) :
    (μ : Measure UnitAddCircle) ≪ AddCircle.haarAddCircle ∧ ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
      ∀ᵐ x ∂AddCircle.haarAddCircle,
        (μ : Measure UnitAddCircle).rnDeriv AddCircle.haarAddCircle x ≤ M := by
  refine absolutelyContinuous_of_sub_mul_bounded (C := 1) (inv_pos.mpr Real.goldenRatio_pos)
    (fun n ↦ ?_) hβ hμ
  rw [hofstadterSeq_two_eq_floor n, abs_le]
  have hle : (Nat.floor (((n : ℝ) + 1) / Real.goldenRatio) : ℝ) ≤
      ((n : ℝ) + 1) / Real.goldenRatio := Nat.floor_le (by positivity)
  have hlt := Nat.lt_floor_add_one (((n : ℝ) + 1) / Real.goldenRatio)
  have hdiff : ((n : ℝ) + 1) / Real.goldenRatio =
      Real.goldenRatio⁻¹ * (n : ℝ) + Real.goldenRatio⁻¹ := by ring
  constructor <;> linarith [hdiff, inv_pos.mpr Real.goldenRatio_pos,
    inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio]

private lemma exists_int_combo_of_mem_adjoin_goldenRatio {β : ℝ}
    (hβ : β ∈ Algebra.adjoin ℚ ({Real.goldenRatio} : Set ℝ)) :
    ∃ (m : ℕ) (u v : ℤ), 1 ≤ m ∧ (m : ℝ) * β = (u : ℝ) + (v : ℝ) * Real.goldenRatio := by
  have hpow (k : ℕ) : ∃ a b : ℤ, Real.goldenRatio ^ k = (a : ℝ) + (b : ℝ) * Real.goldenRatio := by
    induction k with
    | zero => exact ⟨1, 0, by simp⟩
    | succ k ih =>
      obtain ⟨a, b, hk⟩ := ih
      refine ⟨b, a + b, ?_⟩
      rw [pow_succ, hk]; push_cast; linear_combination (b : ℝ) * Real.goldenRatio_sq
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hβ; obtain ⟨P, rfl⟩ := hβ
  choose a b hab using hpow
  let D : ℕ := P.support.prod fun i ↦ (P.coeff i).den
  have hD_pos : 1 ≤ D := Finset.prod_pos fun i _ ↦ (P.coeff i).pos
  refine ⟨D, ∑ i ∈ P.support, (P.coeff i).num * ((D / (P.coeff i).den : ℕ) : ℤ) * a i,
    ∑ i ∈ P.support, (P.coeff i).num * ((D / (P.coeff i).den : ℕ) : ℤ) * b i, hD_pos, ?_⟩
  change (D : ℝ) * aeval Real.goldenRatio P = _
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  push_cast; simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hdvd : (P.coeff i).den ∣ D := Finset.dvd_prod_of_mem _ hi
  have hq : ((D : ℝ) * algebraMap ℚ ℝ (P.coeff i)) =
      ((P.coeff i).num * ((D / (P.coeff i).den : ℕ) : ℤ) : ℝ) := by
    have hmul : ((D / (P.coeff i).den : ℕ) : ℝ) * ((P.coeff i).den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden : ((P.coeff i).den : ℝ) * (P.coeff i : ℝ) = ((P.coeff i).num : ℝ) := by
      exact_mod_cast Rat.den_mul_eq_num (P.coeff i)
    rw [eq_ratCast]; calc (D : ℝ) * (P.coeff i : ℝ)
      _ = ((D / (P.coeff i).den : ℕ) : ℝ) * (((P.coeff i).den : ℝ) * (P.coeff i : ℝ)) := by
          rw [← hmul]; ring
      _ = ((D / (P.coeff i).den : ℕ) : ℝ) * ((P.coeff i).num : ℝ) := by rw [hden]
      _ = _ := by rw [Int.cast_natCast]; ring
  rw [← mul_assoc, hq, hab i]; push_cast; ring

/-- **Complete non-uniformity characterization for $d = 2$ (Section 8, line 953)**:
for every $\beta \in \mathbb{R}$, if $\mu$ is the limit distribution of $\beta H_2(n) \bmod 1$, then
$\mu$ fails to be uniform (Haar measure) on `UnitAddCircle` if and only if
$\beta \in \mathbb{Q}[\varphi]$. -/
theorem tendsto_empiricalCircleMeasure_hofstadterSeq_two_nonuniform_iff (β : ℝ)
    {μ : ProbabilityMeasure UnitAddCircle}
    (hμ : Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterSeq 2 n : ℝ))) atTop (𝓝 μ)) :
    μ ≠ AddCircle.haarAddCircle.toProbabilityMeasure ↔
      β ∈ Algebra.adjoin ℚ ({Real.goldenRatio} : Set ℝ) := by
  constructor
  · intro hne
    by_contra hnot
    exact hne (tendsto_nhds_unique hμ
      (tendsto_empiricalCircleMeasure_hofstadterSeq_two_haar_of_notMem hnot))
  · intro hmem hhaar
    obtain ⟨m, u, v, hm, hβ⟩ := exists_int_combo_of_mem_adjoin_goldenRatio hmem
    have hμ_eq : μ = goldenAdjoinLimitMeasure u v m hm :=
      tendsto_nhds_unique hμ (tendsto_empiricalCircleMeasure_hofstadterSeq_two_of_mem_adjoin hm hβ)
    have hmode : ∫ x, fourier (m : ℤ) x ∂(goldenAdjoinLimitMeasure u v m hm :
        Measure UnitAddCircle) = 0 := by
      rw [← hμ_eq, hhaar, Measure.coe_toProbabilityMeasure]
      simpa [fourierCoeff, fourier_zero, Pi.single_apply, show (0 : ℤ) ≠ (m : ℤ) by omega] using
        congrFun (fourierCoeff_fourier (T := (1 : ℝ)) (m : ℤ)) 0
    rw [integral_fourier_goldenAdjoinLimitMeasure u v hm (m : ℤ)] at hmode
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp_eq (r k : Fin m) (t : ℝ) :
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
          (((u : ℂ) * ((k : ℕ) : ℂ) + (v : ℂ) * (((r : ℕ) : ℂ) + 1) -
            (v : ℂ) * (Real.goldenRatio : ℂ) * (t : ℂ)) / (m : ℂ))) =
          Complex.exp ((-2 * Real.pi * Complex.I * (v : ℂ) *
            (Real.goldenRatio : ℂ)) * (t : ℂ)) := by
      have harg : 2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) *
          (((u : ℂ) * ((k : ℕ) : ℂ) + (v : ℂ) * (((r : ℕ) : ℂ) + 1) -
            (v : ℂ) * (Real.goldenRatio : ℂ) * (t : ℂ)) / (m : ℂ)) =
          ((u * (k : ℤ) + v * ((r : ℤ) + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
            ((-2 * Real.pi * Complex.I * (v : ℂ) * (Real.goldenRatio : ℂ)) * (t : ℂ)) := by
        push_cast; field_simp [hmC]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    simp_rw [hexp_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmode
    have hconst : (1 / ((m * m : ℕ) : ℂ)) * ((m : ℂ) * ((m : ℂ) * ∫ t in (0 : ℝ)..1,
        Complex.exp ((-2 * Real.pi * Complex.I * (v : ℂ) * (Real.goldenRatio : ℂ)) * (t : ℂ)))) =
        ∫ t in (0 : ℝ)..1, Complex.exp ((-2 * Real.pi * Complex.I * (v : ℂ) *
          (Real.goldenRatio : ℂ)) * (t : ℂ)) := by
      push_cast; field_simp [hmC]
    rw [hconst] at hmode
    by_cases hv : v = 0
    · simp [hv] at hmode
    · have hc_ne : (-2 : ℂ) * Real.pi * Complex.I * (v : ℂ) * (Real.goldenRatio : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
          (Int.cast_ne_zero.mpr hv)) (Complex.ofReal_ne_zero.mpr Real.goldenRatio_pos.ne')
      rw [integral_exp_mul_complex hc_ne, Complex.ofReal_one, Complex.ofReal_zero, mul_one,
        mul_zero, Complex.exp_zero, div_eq_zero_iff] at hmode
      rcases hmode with hnum | hden
      · obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hnum)
        have hmul : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hrat : (v : ℝ) * Real.goldenRatio = (-z : ℝ) := Complex.ofReal_injective
          (mul_left_cancel₀ hmul (by
            calc ((2 : ℂ) * Real.pi * Complex.I) * ((v : ℝ) * Real.goldenRatio : ℝ)
              _ = -(-2 * Real.pi * Complex.I * (v : ℂ) * (Real.goldenRatio : ℂ)) := by
                  push_cast; ring
              _ = -((z : ℂ) * (2 * Real.pi * Complex.I)) := by rw [hz]
              _ = ((2 : ℂ) * Real.pi * Complex.I) * ((-z : ℝ) : ℂ) := by push_cast; ring))
        exact Real.goldenRatio_irrational ⟨(-z : ℚ) / v, by
          push_cast; rw [div_eq_iff (Int.cast_ne_zero.mpr hv), mul_comm]; exact hrat.symm⟩
      · exact hc_ne hden

/-! ### Case $d = 5$: Cubic Factorization, Period-6 Cancellation, and Universal Equidistribution -/

/-- Exact cubic equation $(x^3 + x^2 - 1 = 0)$ satisfied by `genNarayanaRoot 5`. -/
theorem genNarayanaRoot_five_cubic :
    (genNarayanaRoot 5) ^ 3 + (genNarayanaRoot 5) ^ 2 - 1 = 0 := by
  set α := genNarayanaRoot 5
  have hfac : (α ^ 2 - α + 1) * (α ^ 3 + α ^ 2 - 1) = α ^ 5 + α - 1 := by ring
  rw [genNarayanaRoot_spec (d := 5) (by omega), sub_self, mul_eq_zero] at hfac
  exact hfac.resolve_left (by nlinarith [sq_nonneg (α - 1 / 2)])

/-- **Erratum #1 disproof (Section 8, line 972)**: `genNarayanaRoot 5` is not a root of
$x^3 - x - 1 = 0$ (which is instead satisfied by `(genNarayanaRoot 5)⁻¹`). -/
theorem not_root_plasticPoly_genNarayanaRoot_five :
    (genNarayanaRoot 5) ^ 3 - genNarayanaRoot 5 - 1 ≠ 0 := by
  have : (genNarayanaRoot 5) ^ 3 < 1 := pow_lt_one₀
    (genNarayanaRoot_pos (d := 5) (by omega)).le (genNarayanaRoot_lt_one (d := 5) (by omega))
    (by omega)
  linarith [genNarayanaRoot_pos (d := 5) (by omega)]

/-- The $d = 5$ root `genNarayanaRoot 5` is irrational. -/
theorem irrational_genNarayanaRoot_five : Irrational (genNarayanaRoot 5) := by
  rintro ⟨q, hq⟩
  have hq_eq : q ^ 3 + q ^ 2 = 1 := Rat.cast_injective (α := ℝ)
    (by push_cast; rw [hq]; linarith [genNarayanaRoot_five_cubic])
  have hnum : q.num ^ 3 + q.num ^ 2 * (q.den : ℤ) = (q.den : ℤ) ^ 3 := by
    have h1 := congrArg (fun r : ℚ ↦ r * (q.den : ℚ) ^ 3) hq_eq
    rw [show (q ^ 3 + q ^ 2) * (q.den : ℚ) ^ 3 = (q * (q.den : ℚ)) ^ 3 +
      (q * (q.den : ℚ)) ^ 2 * (q.den : ℚ) by ring, Rat.mul_den_eq_num, one_mul] at h1
    exact_mod_cast h1
  have hden := rat_den_eq_one_of_dvd_pow q (k := 3)
    ⟨(q.den : ℤ) ^ 2 - q.num ^ 2, by linear_combination hnum⟩
  have hz : q.num ^ 3 + q.num ^ 2 = 1 := by simpa [hden] using hnum
  rcases (by omega : q.num = 0 ∨ q.num = -1 ∨ q.num ≤ -2 ∨ 1 ≤ q.num) with h | h | h | h <;>
    [(rw [h] at hz; norm_num at hz); (rw [h] at hz; norm_num at hz);
      nlinarith [sq_nonneg q.num]; nlinarith [sq_nonneg q.num]]

/-- The reciprocal plastic constant `(genNarayanaRoot 5)⁻¹` (root of $x^3 - x - 1$) is a Pisot
number. -/
theorem isPisot_genNarayanaRoot_five_inv : TauCeti.IsPisot (genNarayanaRoot 5)⁻¹ := by
  set α := genNarayanaRoot 5; set ψ := α⁻¹; have hα0 := genNarayanaRoot_pos (d := 5) (by omega)
  have hψ1 : 1 < ψ := one_lt_inv₀ hα0 |>.mpr (genNarayanaRoot_lt_one (d := 5) (by omega))
  have hψα : ψ * α = 1 := inv_mul_cancel₀ hα0.ne'
  have hψ_eq : ψ ^ 3 - ψ - 1 = 0 := by
    calc ψ ^ 3 - ψ - 1 = ψ ^ 3 - ψ * (ψ * α) ^ 2 - (ψ * α) ^ 3 := by rw [hψα]; ring
      _ = -ψ ^ 3 * (α ^ 3 + α ^ 2 - 1) := by ring
      _ = 0 := by rw [genNarayanaRoot_five_cubic, mul_zero]
  have hψ_lo : (5 / 4 : ℝ) < ψ := by_contra fun h ↦ by
    have : ψ ^ 3 ≤ (5 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (not_lt.mp h) 3; linarith
  have hψ_hi : ψ < (4 / 3 : ℝ) := by_contra fun h ↦ by
    have := mul_nonneg (show 0 ≤ ψ - 4 / 3 by linarith [not_lt.mp h])
      (by positivity : 0 ≤ ψ ^ 2 + (4 / 3) * ψ + 7 / 9)
    linarith [show ψ ^ 3 - ψ - 1 = (ψ - 4 / 3) * (ψ ^ 2 + (4 / 3) * ψ + 7 / 9) + 1 / 27 by ring]
  have hdisc : ψ ^ 2 < 4 * (ψ ^ 2 - 1) := by nlinarith
  have hc_lt1 : ψ ^ 2 - 1 < 1 := by nlinarith
  refine TauCeti.IsPisot.of_monic (by monicity! : (X ^ 3 - X - 1 : ℤ[X]).Monic)
    (by simp [hψ_eq]) hψ1 fun z hz hneψ ↦ ?_
  have hz3 : z ^ 3 - z - 1 = 0 := by
    simpa [mem_aroots, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one] using
      (mem_aroots.mp hz).2
  have hfac : (z - (ψ : ℂ)) * (z ^ 2 + (ψ : ℂ) * z + ((ψ ^ 2 - 1 : ℝ) : ℂ)) = z ^ 3 - z - 1 := by
    have hψC : (ψ : ℂ) ^ 3 - (ψ : ℂ) - 1 = 0 := by exact_mod_cast hψ_eq
    push_cast; linear_combination -hψC
  rcases mul_eq_zero.mp (hfac.trans hz3) with h1 | hq
  · exact absurd (sub_eq_zero.mp h1) hneψ
  · have := norm_sq_eq_of_quad_neg_disc hdisc (by simpa using hq); nlinarith [norm_nonneg z]

private def narFiveDiff (k : ℕ) : ℤ :=
  (genNarayana 5 (k + 3) : ℤ) - (genNarayana 5 (k + 1) : ℤ) - (genNarayana 5 k : ℤ)

private lemma narFiveDiff_add_three (k : ℕ) : narFiveDiff (k + 3) = -narFiveDiff k := by
  have h5 : (genNarayana 5 (k + 5) : ℤ) = (genNarayana 5 (k + 4) : ℤ) + (genNarayana 5 k : ℤ) := by
    exact_mod_cast (by simpa [Nat.add_comm 5 k] using genNarayana_add_self (d := 5) (by omega) k)
  have h6 : (genNarayana 5 (k + 6) : ℤ) =
      (genNarayana 5 (k + 5) : ℤ) + (genNarayana 5 (k + 1) : ℤ) := by
    exact_mod_cast (by
      simpa [Nat.add_comm 5 (k + 1), add_assoc] using
        genNarayana_add_self (d := 5) (by omega) (k + 1))
  dsimp [narFiveDiff]; rw [show k + 3 + 3 = k + 6 by omega, show k + 3 + 1 = k + 4 by omega, h6, h5]
  ring

private lemma narFiveDiff_six_mul (t : ℕ) : narFiveDiff (6 * t) = 1 := by
  induction t with
  | zero =>
    dsimp [narFiveDiff]
    rw [genNarayana_zero, genNarayana_of_lt (by omega : 1 < 5),
      genNarayana_of_lt (by omega : 3 < 5)]
    norm_num
  | succ t ih =>
    rw [mul_add, mul_one, show 6 * t + 6 = (6 * t + 3) + 3 by omega,
      narFiveDiff_add_three, narFiveDiff_add_three, neg_neg, ih]

/-- **Erratum #1 characterization (Section 8, lines 972–985)**:
because $\mathrm{genNarayana}\,5$ satisfies the period-6 cancellation
$a_{k+3} - a_{k+1} - a_k \in \{-1, 1\}$ ($1$ on multiples of $6$),
$\|\beta\,\mathrm{genNarayana}\,5\,k\| \to 0$ holds if and only if $\beta \in \mathbb{Z}$. -/
theorem tendsto_distToInt_genNarayana_five_iff (β : ℝ) :
    Tendsto (fun k ↦ Real.distInt (β * (genNarayana 5 k : ℝ))) atTop (𝓝 0) ↔
      ∃ z : ℤ, β = (z : ℝ) := by
  refine ⟨fun hβ ↦ ?_, fun ⟨z, hz⟩ ↦ tendsto_const_nhds.congr fun k ↦ by
    rw [hz, ← Int.cast_natCast, ← Int.cast_mul, Real.distInt_intCast]⟩
  have hdist0 : Real.distInt β = 0 := by
    refine le_antisymm ?_ (Real.distInt_nonneg _)
    have hbd (t : ℕ) : Real.distInt β ≤ Real.distInt (β * (genNarayana 5 (6 * t + 3) : ℝ)) +
        Real.distInt (β * (genNarayana 5 (6 * t + 1) : ℝ)) +
        Real.distInt (β * (genNarayana 5 (6 * t) : ℝ)) := by
      have hdiff : ((genNarayana 5 (6 * t + 3) : ℝ) - (genNarayana 5 (6 * t + 1) : ℝ) -
          (genNarayana 5 (6 * t) : ℝ)) = 1 := by
        simpa [narFiveDiff] using congrArg (Int.cast : ℤ → ℝ) (narFiveDiff_six_mul t)
      conv_lhs =>
        rw [show β = β * (genNarayana 5 (6 * t + 3) : ℝ) +
          (-(β * (genNarayana 5 (6 * t + 1) : ℝ)) + -(β * (genNarayana 5 (6 * t) : ℝ))) by
          calc β = β * 1 := (mul_one β).symm
            _ = _ := by rw [← hdiff]; ring]
      have := Real.distInt_add_le (β * (genNarayana 5 (6 * t + 3) : ℝ))
        (-(β * (genNarayana 5 (6 * t + 1) : ℝ)) + -(β * (genNarayana 5 (6 * t) : ℝ)))
      have := Real.distInt_add_le (-(β * (genNarayana 5 (6 * t + 1) : ℝ)))
        (-(β * (genNarayana 5 (6 * t) : ℝ)))
      simp only [Real.distInt_neg] at *; linarith
    have hadd (c : ℕ) : Tendsto (fun t : ℕ ↦ 6 * t + c) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun _ _ ↦ by omega⟩
    exact ge_of_tendsto (by simpa only [add_zero, Function.comp_apply] using
      ((hβ.comp (hadd 3)).add (hβ.comp (hadd 1))).add (hβ.comp (hadd 0))) (Eventually.of_forall hbd)
  rw [Real.distInt_def, abs_eq_zero, sub_eq_zero] at hdist0; exact ⟨round β, hdist0⟩

/-- **Erratum #1 universal equidistribution for $d = 5$ (Section 8, lines 972–985;
Theorem 1.2)**: for every irrational $\beta \in \mathbb{R}$, $\beta H_5(n) \bmod 1$ converges
weakly to Haar measure on `UnitAddCircle`. -/
theorem tendsto_empiricalCircleMeasure_hofstadterSeq_five_haar {β : ℝ} (hβ : Irrational β) :
    Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterSeq 5 n : ℝ))) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) := by
  refine tendsto_empiricalCircleMeasure_hofstadterSeq_haar_of_not_tendsto (by omega)
    fun c hc hlim ↦ ?_
  obtain ⟨z, hz⟩ := (tendsto_distToInt_genNarayana_five_iff ((c : ℝ) * β)).mp hlim
  exact irrational_intCast_mul' hβ hc ⟨z, hz.symm⟩

/-- **Erratum #1 root case for $d = 5$**: at $\alpha_5 = \mathrm{genNarayanaRoot}\,5$ (the
positive real root of $x^5 + x = 1$), $\alpha_5 H_5(n) \bmod 1$ is uniformly distributed on
`UnitAddCircle`. -/
theorem tendsto_empiricalCircleMeasure_hofstadterSeq_five_root_haar :
    Tendsto (empiricalCircleMeasure (fun n ↦ genNarayanaRoot 5 * (hofstadterSeq 5 n : ℝ)))
      atTop (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) :=
  tendsto_empiricalCircleMeasure_hofstadterSeq_five_haar irrational_genNarayanaRoot_five

end Papers.arxiv_2206_00750
