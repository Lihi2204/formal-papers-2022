module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lê Văn Thành, "On weak laws of large
   numbers for maximal partial sums of pairwise independent random variables", arXiv:2208.00130,
   https://arxiv.org/abs/2208.00130, DOI: https://doi.org/10.5802/crmath.387. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Analysis.Asymptotics.DeBruijnConjugate.Basic
public import PaperLib.Probability.Independence.KolmogorovMaximal.Basic
public import PaperLib.Probability.Independence.KolmogorovWeakLaw

/-!
# Definitions and Preliminaries for Maximal WLLNs under Pairwise Independence

This module formalizes the foundational definitions, standing regularity conventions on slowly
varying functions and their de Bruijn conjugates, stochastic domination predicates, truncation
operators, maximal partial sum carriers, convergence-in-probability criteria
(`tendstoInMeasure_zero_iff_measureReal_lt`, `tendstoInMeasure_zero_iff_measureReal_le`), and
analytic helper lemmas (Karamata geometric sum bound and Toeplitz's lemma) from Section 1 and
Section 2 of Lê Văn Thành, *On weak laws of large numbers for maximal partial sums of pairwise
independent random variables* (`arXiv:2208.00130`).
-/

public section

namespace Papers.arxiv_2208_00130

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

/-! ## Finite-set maximum of absolute values -/

/-- The maximum of `|f j|` over `j ∈ s` (equal to `0` when `s` is empty). -/
noncomputable def finsetMaxAbs (s : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  ((s.sup fun j ↦ ‖f j‖₊ : ℝ≥0) : ℝ)

@[simp]
theorem finsetMaxAbs_empty (f : ℕ → ℝ) : finsetMaxAbs ∅ f = 0 := by
  simp [finsetMaxAbs]

@[simp]
theorem finsetMaxAbs_nonneg (s : Finset ℕ) (f : ℕ → ℝ) : 0 ≤ finsetMaxAbs s f :=
  NNReal.coe_nonneg _

theorem abs_le_finsetMaxAbs {s : Finset ℕ} {f : ℕ → ℝ} {j : ℕ} (hj : j ∈ s) :
    |f j| ≤ finsetMaxAbs s f := by
  rw [← Real.norm_eq_abs, ← coe_nnNorm, finsetMaxAbs]
  exact_mod_cast Finset.le_sup (f := fun i ↦ ‖f i‖₊) hj

theorem finsetMaxAbs_le_iff {s : Finset ℕ} {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    finsetMaxAbs s f ≤ c ↔ ∀ j ∈ s, |f j| ≤ c := by
  rw [finsetMaxAbs, ← NNReal.coe_mk c hc, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine forall₂_congr fun j _ ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_mk, coe_nnNorm, Real.norm_eq_abs]

theorem lt_finsetMaxAbs_iff {s : Finset ℕ} {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    c < finsetMaxAbs s f ↔ ∃ j ∈ s, c < |f j| := by
  rw [← not_iff_not]
  push Not
  exact finsetMaxAbs_le_iff hc

@[gcongr]
theorem finsetMaxAbs_mono_set {s t : Finset ℕ} (hst : s ⊆ t) (f : ℕ → ℝ) :
    finsetMaxAbs s f ≤ finsetMaxAbs t f := by
  rw [finsetMaxAbs_le_iff (finsetMaxAbs_nonneg t f)]
  intro j hj
  exact abs_le_finsetMaxAbs (hst hj)

@[gcongr only]
theorem finsetMaxAbs_mono_fun {s : Finset ℕ} {f g : ℕ → ℝ} (h : ∀ j ∈ s, |f j| ≤ |g j|) :
    finsetMaxAbs s f ≤ finsetMaxAbs s g := by
  rw [finsetMaxAbs_le_iff (finsetMaxAbs_nonneg s g)]
  intro j hj
  exact (h j hj).trans (abs_le_finsetMaxAbs hj)

theorem finsetMaxAbs_add_le (s : Finset ℕ) (f g : ℕ → ℝ) :
    finsetMaxAbs s (fun j ↦ f j + g j) ≤ finsetMaxAbs s f + finsetMaxAbs s g := by
  rw [finsetMaxAbs_le_iff (add_nonneg (finsetMaxAbs_nonneg s f) (finsetMaxAbs_nonneg s g))]
  intro j hj
  exact (abs_add_le (f j) (g j)).trans
    (add_le_add (abs_le_finsetMaxAbs hj) (abs_le_finsetMaxAbs hj))

theorem finsetMaxAbs_sub_le (s : Finset ℕ) (f g : ℕ → ℝ) :
    finsetMaxAbs s (fun j ↦ f j - g j) ≤ finsetMaxAbs s f + finsetMaxAbs s g := by
  rw [finsetMaxAbs_le_iff (add_nonneg (finsetMaxAbs_nonneg s f) (finsetMaxAbs_nonneg s g))]
  intro j hj
  exact (abs_sub (f j) (g j)).trans
    (add_le_add (abs_le_finsetMaxAbs hj) (abs_le_finsetMaxAbs hj))

theorem finsetMaxAbs_le_sum (s : Finset ℕ) (f : ℕ → ℝ) :
    finsetMaxAbs s f ≤ ∑ j ∈ s, |f j| := by
  rw [finsetMaxAbs_le_iff (Finset.sum_nonneg fun j _ ↦ abs_nonneg (f j))]
  intro j hj
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (f i)) hj

theorem finsetMaxAbs_sq_le_sum_sq (s : Finset ℕ) (f : ℕ → ℝ) :
    (finsetMaxAbs s f) ^ 2 ≤ ∑ j ∈ s, (f j) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hmax : finsetMaxAbs (insert a s) f = max |f a| (finsetMaxAbs s f) := by
      simp [finsetMaxAbs, Finset.sup_insert, NNReal.coe_max, Real.norm_eq_abs]
    rw [hmax]
    rcases max_choice |f a| (finsetMaxAbs s f) with h1 | h2
    · rw [h1, sq_abs]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · rw [h2]
      exact ih.trans (le_add_of_nonneg_left (sq_nonneg _))

@[fun_prop]
theorem measurable_finsetMaxAbs {Ω : Type*} [MeasurableSpace Ω] (s : Finset ℕ)
    {f : ℕ → Ω → ℝ} (hf : ∀ j ∈ s, Measurable (f j)) :
    Measurable (fun ω ↦ finsetMaxAbs s (fun j ↦ f j ω)) := by
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert a s ha ih =>
    have hmax : (fun ω ↦ finsetMaxAbs (insert a s) (fun j ↦ f j ω)) =
        fun ω ↦ max |f a ω| (finsetMaxAbs s (fun j ↦ f j ω)) := by
      ext ω
      simp [finsetMaxAbs, Finset.sup_insert, NNReal.coe_max, Real.norm_eq_abs]
    rw [hmax]
    exact (continuous_abs.measurable.comp (hf a (Finset.mem_insert_self a s))).max
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

@[fun_prop]
theorem aemeasurable_finsetMaxAbs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ℕ)
    {f : ℕ → Ω → ℝ} (hf : ∀ j ∈ s, AEMeasurable (f j) P) :
    AEMeasurable (fun ω ↦ finsetMaxAbs s (fun j ↦ f j ω)) P := by
  induction s using Finset.induction_on with
  | empty => simp [aemeasurable_const]
  | @insert a s ha ih =>
    have hmax : (fun ω ↦ finsetMaxAbs (insert a s) (fun j ↦ f j ω)) =
        fun ω ↦ max |f a ω| (finsetMaxAbs s (fun j ↦ f j ω)) := by
      ext ω
      simp [finsetMaxAbs, Finset.sup_insert, NNReal.coe_max, Real.norm_eq_abs]
    rw [hmax]
    exact (continuous_abs.measurable.comp_aemeasurable (hf a (Finset.mem_insert_self a s))).max
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ## Slowly varying functions, de Bruijn conjugates, and standing regularity -/

/-- The truncated natural logarithm `x ↦ log (max x e)` used throughout the paper
(Section 1, lines 98–99). -/
noncomputable def paperLog (x : ℝ) : ℝ :=
  Real.log (max x (Real.exp 1))

theorem paperLog_apply (x : ℝ) : paperLog x = Real.log (max x (Real.exp 1)) := by rfl

@[simp]
theorem one_le_paperLog (x : ℝ) : 1 ≤ paperLog x := by
  rw [paperLog]
  have hle := Real.log_le_log (Real.exp_pos 1) (le_max_right x (Real.exp 1))
  rwa [Real.log_exp] at hle

@[simp]
theorem paperLog_pos (x : ℝ) : 0 < paperLog x :=
  lt_of_lt_of_le zero_lt_one (one_le_paperLog x)

theorem paperLog_of_exp_one_le {x : ℝ} (hx : Real.exp 1 ≤ x) :
    paperLog x = Real.log x := by
  rw [paperLog, max_eq_left hx]

theorem paperLog_monotone : Monotone paperLog := by
  intro x y hxy
  dsimp [paperLog]
  exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) (le_max_right x _))
    (max_le_max_right _ hxy)

theorem isSlowlyVarying_paperLog : IsSlowlyVarying paperLog := by
  refine isSlowlyVarying_log.congr ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  exact (paperLog_of_exp_one_le hx).symm

theorem isSlowlyVarying_paperLog_rpow (γ : ℝ) :
    IsSlowlyVarying (fun x : ℝ ↦ (paperLog x) ^ γ) :=
  isSlowlyVarying_paperLog.rpow_const γ

/-- A slowly varying function `L` satisfying the paper's standing regularity conventions
at exponent `r > 0` (Section 1, lines 102–110): `L` is slowly varying at infinity,
continuous on `[0, ∞)`, positive on `(0, ∞)`, differentiable on `[a, ∞)` for some `a ≥ 0`,
and `x ↦ x ^ r * L x` is strictly increasing on `[0, ∞)`. -/
def IsRegularSlowlyVarying (L : ℝ → ℝ) (r : ℝ) : Prop :=
  IsSlowlyVarying L ∧
  ContinuousOn L (Set.Ici 0) ∧
  (∀ x > 0, 0 < L x) ∧
  (∃ a ≥ 0, DifferentiableOn ℝ L (Set.Ici a)) ∧
  StrictMonoOn (fun x : ℝ ↦ x ^ r * L x) (Set.Ici 0)

theorem isRegularSlowlyVarying_iff {L : ℝ → ℝ} {r : ℝ} :
    IsRegularSlowlyVarying L r ↔
      IsSlowlyVarying L ∧
      ContinuousOn L (Set.Ici 0) ∧
      (∀ x > 0, 0 < L x) ∧
      (∃ a ≥ 0, DifferentiableOn ℝ L (Set.Ici a)) ∧
      StrictMonoOn (fun x : ℝ ↦ x ^ r * L x) (Set.Ici 0) := by rfl

theorem IsRegularSlowlyVarying.isSlowlyVarying {L : ℝ → ℝ} {r : ℝ}
    (h : IsRegularSlowlyVarying L r) : IsSlowlyVarying L := h.1

theorem IsRegularSlowlyVarying.continuousOn {L : ℝ → ℝ} {r : ℝ}
    (h : IsRegularSlowlyVarying L r) : ContinuousOn L (Set.Ici 0) := h.2.1

theorem IsRegularSlowlyVarying.pos {L : ℝ → ℝ} {r : ℝ}
    (h : IsRegularSlowlyVarying L r) {x : ℝ} (hx : 0 < x) : 0 < L x := h.2.2.1 x hx

theorem IsRegularSlowlyVarying.strictMonoOn {L : ℝ → ℝ} {r : ℝ}
    (h : IsRegularSlowlyVarying L r) :
    StrictMonoOn (fun x : ℝ ↦ x ^ r * L x) (Set.Ici 0) := h.2.2.2.2

theorem isRegularSlowlyVarying_const_one {r : ℝ} (hr : 0 < r) :
    IsRegularSlowlyVarying (fun _ : ℝ ↦ (1 : ℝ)) r := by
  refine ⟨isSlowlyVarying_const zero_lt_one, continuousOn_const, fun _ _ ↦ zero_lt_one,
    ⟨0, le_rfl, differentiableOn_const 1⟩, ?_⟩
  intro x hx y _ hxy
  simp only [mul_one]
  exact Real.rpow_lt_rpow hx hxy hr

/-- The normalizing sequence `b_n = n ^ (1 / p) * L(n)` from Theorem 1 and Theorem 2. -/
noncomputable def normalizer (p : ℝ) (L : ℝ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (1 / p) * L (n : ℝ)

theorem normalizer_apply (p : ℝ) (L : ℝ → ℝ) (n : ℕ) :
    normalizer p L n = (n : ℝ) ^ (1 / p) * L (n : ℝ) := by rfl

theorem IsRegularSlowlyVarying.normalizer_pos {p : ℝ} {L : ℝ → ℝ}
    (hL : IsRegularSlowlyVarying L (1 / p)) {n : ℕ} (hn : 1 ≤ n) :
    0 < normalizer p L n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  exact mul_pos (Real.rpow_pos_of_pos hn_pos _) (hL.pos hn_pos)

theorem IsRegularSlowlyVarying.normalizer_mono {p : ℝ} {L : ℝ → ℝ}
    (hL : IsRegularSlowlyVarying L (1 / p)) :
    Monotone (normalizer p L) := by
  intro m n hmn
  exact hL.strictMonoOn.monotoneOn (Nat.cast_nonneg m) (Nat.cast_nonneg n) (Nat.cast_le.mpr hmn)

theorem IsRegularSlowlyVarying.tendsto_dyadic_ratio {p : ℝ} {L : ℝ → ℝ}
    (hL : IsRegularSlowlyVarying L (1 / p)) :
    Tendsto (fun m : ℕ ↦ normalizer p L (2 ^ m) / normalizer p L (2 ^ (m - 1)))
      atTop (𝓝 (2 ^ (1 / p))) := by
  have hpow : Tendsto (fun m : ℕ ↦ ((2 ^ (m - 1) : ℕ) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun m : ℕ ↦ m - 1) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.sub_le_sub_right hab 1)
        fun k ↦ ⟨k + 1, le_rfl⟩
    have h2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    simpa [Function.comp_def] using h2.comp h1
  have hL_div := (hL.isSlowlyVarying.tendsto_div (by norm_num : (0 : ℝ) < 2)).comp hpow
  have hmain : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (1 / p) *
      (L (2 * ((2 ^ (m - 1) : ℕ) : ℝ)) / L ((2 ^ (m - 1) : ℕ) : ℝ)))
      atTop (𝓝 ((2 : ℝ) ^ (1 / p) * 1)) :=
    tendsto_const_nhds.mul hL_div
  rw [mul_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hcast : ((2 ^ m : ℕ) : ℝ) = 2 * ((2 ^ (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast hm1
  dsimp [normalizer]
  rw [hcast, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  have hpos : (0 : ℝ) < ((2 ^ (m - 1) : ℕ) : ℝ) ^ (1 / p) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (pow_pos (by norm_num) _)) _
  have hne : (((2 ^ (m - 1) : ℕ) : ℝ) ^ (1 / p)) ≠ 0 := hpos.ne'
  field_simp [hne]

theorem IsRegularSlowlyVarying.exists_dyadic_ratio_bound {p : ℝ} {L : ℝ → ℝ}
    (hL : IsRegularSlowlyVarying L (1 / p)) :
    ∃ C > 0, ∀ m ≥ 1, normalizer p L (2 ^ m) / normalizer p L (2 ^ (m - 1)) ≤ C := by
  have ht := hL.tendsto_dyadic_ratio
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (ht.eventually (Iio_mem_nhds (lt_add_one ((2 : ℝ) ^ (1 / p)))))
  let ratio : ℕ → ℝ := fun m ↦ normalizer p L (2 ^ m) / normalizer p L (2 ^ (m - 1))
  let C : ℝ := max ((2 : ℝ) ^ (1 / p) + 1) (finsetMaxAbs (Finset.Icc 1 M) ratio)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (add_pos (Real.rpow_pos_of_pos (by norm_num) _) zero_lt_one)
      (le_max_left _ _)
  refine ⟨C, hC_pos, fun m hm ↦ ?_⟩
  by_cases hmM : m ≤ M
  · have hmem : m ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hm, hmM⟩
    exact (le_abs_self (ratio m)).trans
      ((abs_le_finsetMaxAbs hmem).trans (le_max_right _ _))
  · exact (hM m (not_le.mp hmM).le).le.trans (le_max_left _ _)

/-! ## Stochastic domination, truncations, and maximal partial sums -/

/-- A family of real random variables `{X_i, i ∈ Λ}` on `(Ω, P)` is *stochastically dominated*
by a real random variable `X` on `(Ω', PX)` (Equation (1.4)) if
`P(|X_i| > t) ≤ PX(|X| > t)` for all `i ∈ Λ` and all `t ≥ 0`. -/
def IsStochasticallyDominated {Λ Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (X : Λ → Ω → ℝ) (P : Measure Ω) (Y : Ω' → ℝ) (PY : Measure Ω') : Prop :=
  ∀ i : Λ, ∀ t ≥ 0, P.real {ω | t < |X i ω|} ≤ PY.real {ω' | t < |Y ω'|}

theorem isStochasticallyDominated_iff {Λ Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : Λ → Ω → ℝ} {P : Measure Ω} {Y : Ω' → ℝ} {PY : Measure Ω'} :
    IsStochasticallyDominated X P Y PY ↔
      ∀ i : Λ, ∀ t ≥ 0, P.real {ω | t < |X i ω|} ≤ PY.real {ω' | t < |Y ω'|} := by rfl

/-- Weak stochastic domination with positive constants `C₁, C₂ > 0`
(Equation (1.5)). -/
def IsWeaklyStochasticallyDominated {Λ Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (X : Λ → Ω → ℝ) (P : Measure Ω) (Y : Ω' → ℝ) (PY : Measure Ω') : Prop :=
  ∃ C₁ > 0, ∃ C₂ > 0, ∀ i : Λ, ∀ t ≥ 0,
    P.real {ω | t < |X i ω|} ≤ C₁ * PY.real {ω' | t < C₂ * |Y ω'|}

theorem isWeaklyStochasticallyDominated_iff {Λ Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : Λ → Ω → ℝ} {P : Measure Ω} {Y : Ω' → ℝ} {PY : Measure Ω'} :
    IsWeaklyStochasticallyDominated X P Y PY ↔
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ i : Λ, ∀ t ≥ 0,
        P.real {ω | t < |X i ω|} ≤ C₁ * PY.real {ω' | t < C₂ * |Y ω'|} := by rfl

theorem IsStochasticallyDominated.isWeaklyStochasticallyDominated
    {Λ Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : Λ → Ω → ℝ} {P : Measure Ω} {Y : Ω' → ℝ} {PY : Measure Ω'}
    (h : IsStochasticallyDominated X P Y PY) :
    IsWeaklyStochasticallyDominated X P Y PY := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun i t ht ↦ ?_⟩
  simpa using h i t ht

theorem isStochasticallyDominated_of_identDistrib {Λ Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : Λ → Ω → ℝ} {P : Measure Ω} {Y : Ω' → ℝ} {PY : Measure Ω'}
    (hident : ∀ i : Λ, IdentDistrib (X i) Y P PY) :
    IsStochasticallyDominated X P Y PY := by
  intro i t _
  have hmeas : MeasurableSet {x : ℝ | t < |x|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have heq := (hident i).measure_mem_eq hmeas
  exact le_of_eq (congrArg ENNReal.toReal heq)

/-- Indicator-truncated random variable `X_{i,n} = X_i 1(|X_i| ≤ b_n)`
(Section 2, lines 355 and 426). -/
noncomputable def truncInd {Ω : Type*} (X : ℕ → Ω → ℝ) (b : ℕ → ℝ) (i n : ℕ) (ω : Ω) : ℝ :=
  if |X i ω| ≤ b n then X i ω else 0

theorem truncInd_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (b : ℕ → ℝ) (i n : ℕ) (ω : Ω) :
    truncInd X b i n ω = if |X i ω| ≤ b n then X i ω else 0 := by rfl

theorem truncInd_eq_truncClosedBall {Ω : Type*} (X : ℕ → Ω → ℝ) (b : ℕ → ℝ) (i n : ℕ) :
    truncInd X b i n = fun ω ↦ truncClosedBall (b n) (X i ω) := by
  ext ω
  simp [truncInd, truncClosedBall_apply]

theorem abs_truncInd_le {Ω : Type*} (X : ℕ → Ω → ℝ) (b : ℕ → ℝ) {i n : ℕ}
    (hb : 0 ≤ b n) (ω : Ω) :
    |truncInd X b i n ω| ≤ b n := by
  dsimp [truncInd]
  split_ifs with h
  · exact h
  · simpa using hb

@[fun_prop]
theorem measurable_truncInd {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (b : ℕ → ℝ) {i : ℕ} (hX : Measurable (X i)) (n : ℕ) :
    Measurable (truncInd X b i n) := by
  rw [truncInd_eq_truncClosedBall]
  exact (measurable_truncClosedBall (b n)).comp hX

@[fun_prop]
theorem integrable_truncInd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (b : ℕ → ℝ) {i : ℕ} (hX : AEMeasurable (X i) P) (n : ℕ) :
    Integrable (truncInd X b i n) P := by
  rw [truncInd_eq_truncClosedBall]
  exact integrable_truncClosedBall_comp hX (b n)

theorem memLp_truncInd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (b : ℕ → ℝ) {i : ℕ} (hX : AEMeasurable (X i) P)
    (n : ℕ) (q : ℝ≥0∞) :
    MemLp (truncInd X b i n) q P := by
  rw [truncInd_eq_truncClosedBall]
  exact memLp_truncClosedBall_comp hX (b n) q

/-- Monotone-clamped truncation `max (-b_n) (min X_i b_n)` used in the dependent extension
Theorem 7 (Section 3, line 541). -/
noncomputable def truncClamp {Ω : Type*} (X : ℕ → Ω → ℝ) (b : ℕ → ℝ) (i n : ℕ) (ω : Ω) : ℝ :=
  max (-b n) (min (X i ω) (b n))

theorem truncClamp_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (b : ℕ → ℝ) (i n : ℕ) (ω : Ω) :
    truncClamp X b i n ω = max (-b n) (min (X i ω) (b n)) := by rfl

/-- Partial sum centered at truncated expectations:
`∑_{i=1}^j (X_i - E[X_i 1(|X_i| ≤ b_n)])` (Equations (1.7) and (2.3)). -/
noncomputable def centeredTruncPartialSum {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (n j : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc 1 j, (X i ω - ∫ ω', truncInd X b i n ω' ∂P)

theorem centeredTruncPartialSum_apply {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (n j : ℕ) (ω : Ω) :
    centeredTruncPartialSum X P b n j ω =
      ∑ i ∈ Finset.Icc 1 j, (X i ω - ∫ ω', truncInd X b i n ω' ∂P) := by rfl

/-- Maximal partial sum centered at truncated expectations:
`max_{1 ≤ j ≤ n} |∑_{i=1}^j (X_i - E[X_i 1(|X_i| ≤ b_n)])|` (Equations (1.7) and (2.3)). -/
noncomputable def maximalCenteredTruncPartialSum {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ centeredTruncPartialSum X P b n j ω)

theorem maximalCenteredTruncPartialSum_apply {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    maximalCenteredTruncPartialSum X P b n ω =
      finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ centeredTruncPartialSum X P b n j ω) := by rfl

/-- Dyadic truncated partial sum `S_{j,m} = ∑_{i=1}^j (X_{i, 2^m} - E[X_{i, 2^m}])`
(Section 2, lines 365 and 434). -/
noncomputable def dyadicTruncPartialSum {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (m j : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc 1 j, (truncInd X b i (2 ^ m) ω - ∫ ω', truncInd X b i (2 ^ m) ω' ∂P)

theorem dyadicTruncPartialSum_apply {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (m j : ℕ) (ω : Ω) :
    dyadicTruncPartialSum X P b m j ω =
      ∑ i ∈ Finset.Icc 1 j, (truncInd X b i (2 ^ m) ω - ∫ ω', truncInd X b i (2 ^ m) ω' ∂P) := by
  rfl

theorem dyadicTruncPartialSum_zero {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (m : ℕ) (ω : Ω) :
    dyadicTruncPartialSum X P b m 0 ω = 0 := by
  simp [dyadicTruncPartialSum]

/-- Maximal dyadic truncated partial sum `max_{1 ≤ j < 2^n} |S_{j,n}|`
(Equations (2.4) and (2.9)). -/
noncomputable def maximalDyadicTruncPartialSum {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  finsetMaxAbs (Finset.Ico 1 (2 ^ n)) (fun j ↦ dyadicTruncPartialSum X P b n j ω)

theorem maximalDyadicTruncPartialSum_apply {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    maximalDyadicTruncPartialSum X P b n ω =
      finsetMaxAbs (Finset.Ico 1 (2 ^ n)) (fun j ↦ dyadicTruncPartialSum X P b n j ω) := by rfl

/-- Partial sum centered at full expectations: `∑_{i=1}^j (X_i - E[X_i])` (Equation (1.11)). -/
noncomputable def centeredMeanPartialSum {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc 1 j, (X i ω - ∫ ω', X i ω' ∂P)

theorem centeredMeanPartialSum_apply {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (j : ℕ) (ω : Ω) :
    centeredMeanPartialSum X P j ω = ∑ i ∈ Finset.Icc 1 j, (X i ω - ∫ ω', X i ω' ∂P) := by rfl

/-- Maximal partial sum centered at full expectations:
`max_{1 ≤ j ≤ n} |∑_{i=1}^j (X_i - E[X_i])|` (Equation (1.11)). -/
noncomputable def maximalCenteredMeanPartialSum {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) (ω : Ω) : ℝ :=
  finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ centeredMeanPartialSum X P j ω)

theorem maximalCenteredMeanPartialSum_apply {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) (ω : Ω) :
    maximalCenteredMeanPartialSum X P n ω =
      finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ centeredMeanPartialSum X P j ω) := by rfl

/-! ## Convergence in probability to zero -/

theorem tendstoInMeasure_zero_iff_measureReal_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (f : ℕ → Ω → ℝ) :
    TendstoInMeasure P f atTop (fun _ ↦ (0 : ℝ)) ↔
      ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε < |f n ω|}) atTop (𝓝 0) := by
  simpa [sub_zero] using tendstoInMeasure_const_iff_measureReal_abs_lt (P := P) f 0

theorem tendstoInMeasure_zero_iff_measureReal_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (f : ℕ → Ω → ℝ) :
    TendstoInMeasure P f atTop (fun _ ↦ (0 : ℝ)) ↔
      ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |f n ω|}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_zero_iff_measureReal_lt]
  simpa [sub_zero] using tendsto_measureReal_abs_lt_iff_le (P := P) f 0

/-! ## Karamata geometric sum inequality (2.12) and Toeplitz's lemma -/

/-- **Discrete Karamata geometric sum inequality (Equation (2.12))**:
if `L` is slowly varying at infinity and positive on `(0, ∞)`, then for all `α > 1` and `β ≥ 1`,
there exists a constant `C > 0` such that `∑_{k=1}^n α^k L(β^k) ≤ C α^n L(β^n)` for all `n`. -/
theorem exists_geom_sum_bound_of_isSlowlyVarying {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hL_pos : ∀ x > 0, 0 < L x) {α β : ℝ} (hα : 1 < α) (hβ : 1 ≤ β) :
    ∃ C > 0, ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, α ^ k * L (β ^ k) ≤ C * (α ^ n * L (β ^ n)) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  let u : ℕ → ℝ := fun k ↦ α ^ k * L (β ^ k)
  have hu_pos (k : ℕ) : 0 < u k :=
    mul_pos (pow_pos hα_pos k) (hL_pos (β ^ k) (pow_pos hβ_pos k))
  let q : ℝ := (1 + α) / (2 * α)
  have hq_pos : 0 < q := by positivity
  have hq_lt_one : q < 1 := by
    dsimp [q]
    rw [div_lt_one (by positivity)]
    linarith
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
  have hqα : 1 < q * α := by
    have hqα_eq : q * α = (1 + α) / 2 := by
      dsimp [q]
      field_simp [hα_pos.ne']
    rw [hqα_eq]
    linarith
  have hratio_ev : ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k > K₀, u (k - 1) ≤ q * u k := by
    rcases eq_or_lt_of_le hβ with rfl | hβ_gt
    · refine ⟨1, le_rfl, fun k hk ↦ ?_⟩
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (le_of_lt hk)
      have hpow_eq : α ^ k = α * α ^ (k - 1) := by
        conv_lhs => rw [← hk1, pow_succ']
      have h1 : α ^ (k - 1) * L 1 ≤ (q * α) * (α ^ (k - 1) * L 1) :=
        le_mul_of_one_le_left (mul_nonneg (pow_nonneg hα_pos.le _) (hL_pos 1 zero_lt_one).le)
          hqα.le
      dsimp [u]
      simp only [one_pow]
      rw [hpow_eq]
      linarith
    · have hpow_top : Tendsto (fun k : ℕ ↦ β ^ (k - 1)) atTop atTop := by
        have h1 : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
          tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.sub_le_sub_right hab 1)
            fun m ↦ ⟨m + 1, le_rfl⟩
        exact (tendsto_pow_atTop_atTop_of_one_lt hβ_gt).comp h1
      have hlim : Tendsto (fun k : ℕ ↦ L (β ^ (k - 1)) / L (β * β ^ (k - 1))) atTop (𝓝 1) := by
        simpa using ((hL.tendsto_div hβ_pos).comp hpow_top).inv₀ one_ne_zero
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hqα))
      refine ⟨max K 1, le_max_right K 1, fun k hk ↦ ?_⟩
      have hkK : K ≤ k := (le_max_left K 1).trans (le_of_lt hk)
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel ((le_max_right K 1).trans (le_of_lt hk))
      have hbound : L (β ^ (k - 1)) / L (β ^ k) < q * α := by
        have hβk : β ^ k = β * β ^ (k - 1) := by
          conv_lhs => rw [← hk1, pow_succ']
        rw [hβk]
        exact hK k hkK
      have hL_ge : L (β ^ (k - 1)) ≤ q * α * L (β ^ k) :=
        (div_le_iff₀ (hL_pos (β ^ k) (pow_pos hβ_pos k))).mp hbound.le
      have hαk : α ^ k = α * α ^ (k - 1) := by
        conv_lhs => rw [← hk1, pow_succ']
      dsimp [u]
      rw [hαk]
      calc α ^ (k - 1) * L (β ^ (k - 1))
          ≤ α ^ (k - 1) * (q * α * L (β ^ k)) :=
            mul_le_mul_of_nonneg_left hL_ge (pow_nonneg hα_pos.le _)
        _ = q * (α * α ^ (k - 1) * L (β ^ k)) := by ring
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := hratio_ev
  have hu_mono : ∀ m : ℕ, u K₀ ≤ u (K₀ + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := hK₀ (K₀ + m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      have hlt : q * u (K₀ + m + 1) ≤ u (K₀ + m + 1) :=
        mul_le_of_le_one_left (hu_pos _).le hq_lt_one.le
      exact ih.trans (hstep.trans hlt)
  have htail_sum : ∀ m : ℕ, ∑ k ∈ Finset.Icc K₀ (K₀ + m), u k ≤ (1 / (1 - q)) * u (K₀ + m) := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
      have h1 : (1 : ℝ) ≤ 1 / (1 - q) := by
        rw [le_div_iff₀ h1q_pos]
        linarith
      nlinarith [hu_pos K₀]
    | succ m ih =>
      have hIcc : Finset.Icc K₀ (K₀ + m + 1) = insert (K₀ + m + 1) (Finset.Icc K₀ (K₀ + m)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : K₀ + m + 1 ∉ Finset.Icc K₀ (K₀ + m) := by
        simp only [Finset.mem_Icc]; omega
      rw [show K₀ + (m + 1) = K₀ + m + 1 by omega, hIcc, Finset.sum_insert hnotmem]
      have hstep := hK₀ (K₀ + m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      have hq_id : (1 / (1 - q)) * q + 1 = 1 / (1 - q) := by
        field_simp [h1q_pos.ne']
        ring
      have hmul_step : (1 / (1 - q)) * u (K₀ + m) ≤ (1 / (1 - q)) * (q * u (K₀ + m + 1)) :=
        mul_le_mul_of_nonneg_left hstep (div_nonneg zero_le_one h1q_pos.le)
      calc u (K₀ + m + 1) + ∑ k ∈ Finset.Icc K₀ (K₀ + m), u k
          ≤ u (K₀ + m + 1) + (1 / (1 - q)) * u (K₀ + m) :=
            add_le_add_right ih (u (K₀ + m + 1))
        _ ≤ u (K₀ + m + 1) + (1 / (1 - q)) * (q * u (K₀ + m + 1)) :=
            add_le_add_right hmul_step (u (K₀ + m + 1))
        _ = ((1 / (1 - q)) * q + 1) * u (K₀ + m + 1) := by ring
        _ = (1 / (1 - q)) * u (K₀ + m + 1) := by rw [hq_id]
  let prefRatio : ℕ → ℝ := fun n ↦ (∑ k ∈ Finset.Icc 1 n, u k) / u n
  let C_pref : ℝ := (∑ k ∈ Finset.Icc 1 K₀, u k) / u K₀
  have hC_pref_nonneg : 0 ≤ C_pref :=
    div_nonneg (Finset.sum_nonneg fun k _ ↦ (hu_pos k).le) (hu_pos K₀).le
  let C : ℝ := max (C_pref + 1 / (1 - q)) (finsetMaxAbs (Finset.Icc 1 K₀) prefRatio)
  have hC_pos : 0 < C := by
    have : 0 < C_pref + 1 / (1 - q) := add_pos_of_nonneg_of_pos hC_pref_nonneg (by positivity)
    exact lt_of_lt_of_le this (le_max_left _ _)
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hemp : Finset.Icc 1 0 = ∅ := rfl
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg hC_pos.le (hu_pos 0).le
  · by_cases hnK : n ≤ K₀
    · have hmem : n ∈ Finset.Icc 1 K₀ := Finset.mem_Icc.mpr ⟨hn_pos, hnK⟩
      have hle : prefRatio n ≤ C :=
        (le_abs_self (prefRatio n)).trans
          ((abs_le_finsetMaxAbs hmem).trans (le_max_right _ _))
      exact (div_le_iff₀ (hu_pos n)).mp hle
    · have hK₀_le : K₀ ≤ n := le_of_lt (not_le.mp hnK)
      have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 (K₀ - 1) ∪ Finset.Icc K₀ n := by
        intro k hk
        simp only [Finset.mem_Icc, Finset.mem_union] at hk ⊢
        omega
      have hdisj : Disjoint (Finset.Icc 1 (K₀ - 1)) (Finset.Icc K₀ n) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2
        omega
      have hsub_pref : Finset.Icc 1 (K₀ - 1) ⊆ Finset.Icc 1 K₀ := by
        intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      have hsum_le : ∑ k ∈ Finset.Icc 1 n, u k ≤
          (∑ k ∈ Finset.Icc 1 K₀, u k) + ∑ k ∈ Finset.Icc K₀ n, u k := by
        calc ∑ k ∈ Finset.Icc 1 n, u k
            ≤ ∑ k ∈ Finset.Icc 1 (K₀ - 1) ∪ Finset.Icc K₀ n, u k :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (hu_pos k).le
          _ = (∑ k ∈ Finset.Icc 1 (K₀ - 1), u k) + ∑ k ∈ Finset.Icc K₀ n, u k :=
              Finset.sum_union hdisj
          _ ≤ (∑ k ∈ Finset.Icc 1 K₀, u k) + ∑ k ∈ Finset.Icc K₀ n, u k :=
              add_le_add_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_pref fun k _ _ ↦ (hu_pos k).le) _
      have huK₀_le : u K₀ ≤ u n := by
        simpa [Nat.add_sub_of_le hK₀_le] using hu_mono (n - K₀)
      have hpref_le : ∑ k ∈ Finset.Icc 1 K₀, u k ≤ C_pref * u n := by
        have h1 : ∑ k ∈ Finset.Icc 1 K₀, u k = C_pref * u K₀ :=
          (div_mul_cancel₀ _ (hu_pos K₀).ne').symm
        rw [h1]
        exact mul_le_mul_of_nonneg_left huK₀_le hC_pref_nonneg
      have htail_le : ∑ k ∈ Finset.Icc K₀ n, u k ≤ (1 / (1 - q)) * u n := by
        simpa [Nat.add_sub_of_le hK₀_le] using htail_sum (n - K₀)
      calc ∑ k ∈ Finset.Icc 1 n, u k
          ≤ C_pref * u n + (1 / (1 - q)) * u n := hsum_le.trans (add_le_add hpref_le htail_le)
        _ = (C_pref + 1 / (1 - q)) * u n := by ring
        _ ≤ C * u n := mul_le_mul_of_nonneg_right (le_max_left _ _) (hu_pos n).le

/-- If `L` is slowly varying at infinity and positive on `(0, ∞)`, then for any `α > 1` and
`β ≥ 1`, the sequence `n ↦ α ^ n * L (β ^ n)` tends to `+∞`. -/
theorem tendsto_geom_mul_atTop_of_isSlowlyVarying {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hL_pos : ∀ x > 0, 0 < L x) {α β : ℝ} (hα : 1 < α) (hβ : 1 ≤ β) :
    Tendsto (fun n : ℕ ↦ α ^ n * L (β ^ n)) atTop atTop := by
  let α₁ : ℝ := Real.sqrt α
  have hα₁_gt : 1 < α₁ := by
    dsimp [α₁]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hα
  have hα₁_pos : 0 < α₁ := zero_lt_one.trans hα₁_gt
  obtain ⟨C, hC_pos, hC⟩ := exists_geom_sum_bound_of_isSlowlyVarying hL hL_pos hα₁_gt hβ
  have hle : ∀ n ≥ 1, (α₁ ^ 1 * L (β ^ 1) / C) * α₁ ^ n ≤ α ^ n * L (β ^ n) := by
    intro n hn
    have h1 : α₁ ^ 1 * L (β ^ 1) ≤ ∑ k ∈ Finset.Icc 1 n, α₁ ^ k * L (β ^ k) :=
      Finset.single_le_sum (fun k _ ↦ mul_nonneg (pow_nonneg hα₁_pos.le k)
        (hL_pos (β ^ k) (pow_pos (zero_lt_one.trans_le hβ) k)).le)
        (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
    have h2 : α₁ ^ 1 * L (β ^ 1) / C ≤ α₁ ^ n * L (β ^ n) :=
      (div_le_iff₀ hC_pos).mpr (by linarith [h1, hC n])
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hα₁_pos.le n)
    have hα_sq : α₁ ^ n * α₁ ^ n = α ^ n := by
      rw [← mul_pow, Real.mul_self_sqrt (zero_lt_one.trans hα).le]
    calc (α₁ ^ 1 * L (β ^ 1) / C) * α₁ ^ n
        ≤ (α₁ ^ n * L (β ^ n)) * α₁ ^ n := h3
      _ = (α₁ ^ n * α₁ ^ n) * L (β ^ n) := by ring
      _ = α ^ n * L (β ^ n) := by rw [hα_sq]
  have hconst_pos : 0 < α₁ ^ 1 * L (β ^ 1) / C :=
    div_pos (mul_pos (pow_pos hα₁_pos 1) (hL_pos (β ^ 1) (pow_pos (zero_lt_one.trans_le hβ) 1)))
      hC_pos
  refine tendsto_atTop_mono' atTop (eventually_ge_atTop 1 |>.mono hle) ?_
  exact (tendsto_pow_atTop_atTop_of_one_lt hα₁_gt).const_mul_atTop hconst_pos

/-- **Toeplitz's lemma for weighted sums (Section 2, lines 456–462, 495, 514)**:
if `w : ℕ → ℝ` satisfies `0 < w n` for all `n ≥ 1`, `w n → ∞`, and `∑_{k=1}^n w k ≤ C * w n`
for some `C > 0`, then for any sequence `c : ℕ → ℝ` with `c k → 0` as `k → ∞`,
`(∑_{k=1}^n w k * c k) / w n → 0` as `n → ∞`. -/
theorem tendsto_weighted_sum_div_of_tendsto_zero {w c : ℕ → ℝ} {C : ℝ}
    (hC_pos : 0 < C) (hw_pos : ∀ k ≥ 1, 0 < w k)
    (hw_sum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, w k ≤ C * w n)
    (hw_top : Tendsto w atTop atTop) (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, w k * c k) / w n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hεC : 0 < ε / (2 * C) := div_pos hε (by positivity)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hc) (ε / (2 * C)) hεC
  let B : ℝ := ∑ k ∈ Finset.Icc 1 M, w k * |c k|
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hw_top.eventually_ge_atTop (2 * B / ε + 1))
  refine ⟨max (max M 1) N₁, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := ((le_max_right M 1).trans (le_max_left _ _)).trans hn
  have hnN₁ : N₁ ≤ n := (le_max_right _ _).trans hn
  have hwn_pos : 0 < w n := hw_pos n hn1
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hwn_pos]
  have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 M ∪ Finset.Icc (M + 1) n := by
    intro k hk; simp only [Finset.mem_Icc, Finset.mem_union] at hk ⊢; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hsum_abs : |∑ k ∈ Finset.Icc 1 n, w k * c k| ≤
      B + (ε / (2 * C)) * ∑ k ∈ Finset.Icc 1 n, w k := by
    calc |∑ k ∈ Finset.Icc 1 n, w k * c k|
        ≤ ∑ k ∈ Finset.Icc 1 n, |w k * c k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.Icc 1 n, w k * |c k| := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [abs_mul, abs_of_pos (hw_pos k (Finset.mem_Icc.mp hk).1)]
      _ ≤ ∑ k ∈ Finset.Icc 1 M ∪ Finset.Icc (M + 1) n, w k * |c k| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ by
            simp only [Finset.mem_Icc, Finset.mem_union] at hk
            have hk1 : 1 ≤ k := by omega
            exact mul_nonneg (hw_pos k hk1).le (abs_nonneg _)
      _ = B + ∑ k ∈ Finset.Icc (M + 1) n, w k * |c k| :=
          Finset.sum_union hdisj
      _ ≤ B + ∑ k ∈ Finset.Icc (M + 1) n, w k * (ε / (2 * C)) := by
          refine add_le_add_right (Finset.sum_le_sum fun k hk ↦ ?_) B
          rcases Finset.mem_Icc.mp hk with ⟨hkM, _⟩
          have hck : |c k| ≤ ε / (2 * C) := by
            have := (hM k (by omega)).le
            rwa [Real.dist_eq, sub_zero] at this
          exact mul_le_mul_of_nonneg_left hck (hw_pos k (by omega)).le
      _ = B + (ε / (2 * C)) * ∑ k ∈ Finset.Icc (M + 1) n, w k := by
          rw [← Finset.sum_mul, mul_comm (ε / (2 * C))]
      _ ≤ B + (ε / (2 * C)) * ∑ k ∈ Finset.Icc 1 n, w k := by
          refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hεC.le) B
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k hk _ ↦
            (hw_pos k (Finset.mem_Icc.mp hk).1).le
          intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  have hwn_ge : 2 * B / ε + 1 ≤ w n := hN₁ n hnN₁
  have hB_div : B / w n < ε / 2 := by
    rw [div_lt_iff₀ hwn_pos]
    have h1 : 2 * B < ε * w n := by
      have hmul := mul_le_mul_of_nonneg_left hwn_ge hε.le
      rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one] at hmul
      linarith
    linarith
  have htail_div : ((ε / (2 * C)) * ∑ k ∈ Finset.Icc 1 n, w k) / w n ≤ ε / 2 := by
    calc ((ε / (2 * C)) * ∑ k ∈ Finset.Icc 1 n, w k) / w n
        ≤ ((ε / (2 * C)) * (C * w n)) / w n := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hw_sum n) hεC.le) hwn_pos.le
      _ = ε / 2 := by
          field_simp [hC_pos.ne', hwn_pos.ne']
  calc |∑ k ∈ Finset.Icc 1 n, w k * c k| / w n
      ≤ (B + (ε / (2 * C)) * ∑ k ∈ Finset.Icc 1 n, w k) / w n :=
        div_le_div_of_nonneg_right hsum_abs hwn_pos.le
    _ = B / w n + ((ε / (2 * C)) * ∑ k ∈ Finset.Icc 1 n, w k) / w n := add_div _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hB_div htail_div
    _ = ε := add_halves ε

end Papers.arxiv_2208_00130
