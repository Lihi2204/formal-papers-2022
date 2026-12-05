module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Volume Analysis
   for the Finite-time Controllable Region of the Linear Discrete-time Systems",
   arXiv:2210.08480 (v1), https://arxiv.org/abs/2210.08480v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2210_08480.Defs
public import Papers.arxiv_2210_08480.ZonotopeVolume
public import Papers.arxiv_2210_08480.RecursiveVolume
public import Papers.arxiv_2210_08480.PhiIdentities

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Continuous-Time Reachable Region, Analytical Factors, and Capability Factors

This module formalizes the definitions, similarity laws, analytical subset factors, and
asymptotic control capability factors for linear continuous-time (LCT) systems from Section 6.3
(`\label{eq:e220292}`, `\label{eq:e220294}`–`\label{eq:e2202A00}`) of `arXiv:2210.08480v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Reachable region**: `Papers.arxiv_2210_08480.ctReachableRegion`,
  `ctSingleInputReachableRegion`, `ctIntervalIntegrable_mul_bounded`, `mem_ctReachableRegion_of_ae`,
  `ctReachableRegion_conj`, `volumeReal_ctSingleInputReachableRegion_of_conj`.
- **Analytical factors (`\label{eq:e220294}`–`\label{eq:e220296}`)**:
  `Papers.arxiv_2210_08480.ctUpsilonExp`, `ctSignedPhiFactor`, `ctPaperPhiFactor`, `ctSignCoeff`,
  `ctSignedVolumeSum`, `ctPaperVolumeSum`.
- **Capability factors & asymptotics (`\label{eq:e220297}`–`\label{eq:e2202A00}`)**:
  `Papers.arxiv_2210_08480.ctUnstableIndexSet`, `ctStableIndexSet`, `ctShapeFactorPos`,
  `ctShapeFactorNeg`, `ctFiniteShapeFactor`, `ctCircumscribedSideLength`, `ctModalControllability`,
  `abs_ctUpsilonExp_unstable_mul_phiFactor_eq`, `tendsto_ctUpsilonExp_div_unstable_atTop`,
  `tendsto_ctSignedVolumeSum_div_ctUpsilonExp`.

## Source correspondence

`paper13_2.tex` (`arXiv:2210.08480v1`): `\label{eq:e220292}`
(reachable region & similarity), `\label{eq:e220294}`–`\label{eq:e220296}` (exponential &
rational factors), `\label{eq:e220297}`–`\label{eq:e2202A00}` (capability factors).
-/

public section

namespace Papers.arxiv_2210_08480

open Set Finset Matrix MeasureTheory Filter Topology
open scoped Pointwise

/-! ### 1. Continuous-time reachable region and similarity laws -/

/-- The finite-time reachable (broad controllable) region
`R_T(A, B) = {∫_0^T exp(t A) B u(t) dt | u measurable, ∀ t ∈ [0, T], ‖u(t)‖_∞ ≤ 1}`
of a linear continuous-time system `Σ(A, B)` over `[0, T]`. -/
noncomputable def ctReachableRegion {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (T : ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ u : ℝ → Fin r → ℝ, Measurable u ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ j, |u t j| ≤ 1) ∧
    ∀ i : Fin n, (∫ t in (0 : ℝ)..T, ((NormedSpace.exp (t • A) * B) *ᵥ u t) i) = x i}

/-- Definitional unfolding of `ctReachableRegion`. -/
theorem ctReachableRegion_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (T : ℝ) :
    ctReachableRegion A B T =
      {x | ∃ u : ℝ → Fin r → ℝ, Measurable u ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ j, |u t j| ≤ 1) ∧
        ∀ i : Fin n, (∫ t in (0 : ℝ)..T, ((NormedSpace.exp (t • A) * B) *ᵥ u t) i) = x i} :=
  by rfl

/-- Membership criterion for `ctReachableRegion`. -/
@[simp, grind =]
theorem mem_ctReachableRegion_iff {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin r) ℝ} {T : ℝ} {x : Fin n → ℝ} :
    x ∈ ctReachableRegion A B T ↔
      ∃ u : ℝ → Fin r → ℝ, Measurable u ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ j, |u t j| ≤ 1) ∧
        ∀ i : Fin n, (∫ t in (0 : ℝ)..T, ((NormedSpace.exp (t • A) * B) *ᵥ u t) i) = x i :=
  by rfl

/-- The finite-time reachable region `R_T(A, b)` of a single-input linear continuous-time system
`(A, b)` over `[0, T]`. -/
noncomputable def ctSingleInputReachableRegion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (T : ℝ) : Set (Fin n → ℝ) :=
  ctReachableRegion A (singleInputMatrix b) T

/-- Definitional unfolding of `ctSingleInputReachableRegion`. -/
theorem ctSingleInputReachableRegion_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (T : ℝ) :
    ctSingleInputReachableRegion A b T = ctReachableRegion A (singleInputMatrix b) T := by rfl

/-- Membership criterion for `ctSingleInputReachableRegion`. -/
@[simp, grind =]
theorem mem_ctSingleInputReachableRegion_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {T : ℝ} {x : Fin n → ℝ} :
    x ∈ ctSingleInputReachableRegion A b T ↔
      ∃ u : ℝ → Fin 1 → ℝ, Measurable u ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ j, |u t j| ≤ 1) ∧
        ∀ i : Fin n,
          (∫ t in (0 : ℝ)..T, ((NormedSpace.exp (t • A) * singleInputMatrix b) *ᵥ u t) i) =
            x i := by rfl

/-- Scalar-input characterization of `ctSingleInputReachableRegion A b T`. -/
theorem mem_ctSingleInputReachableRegion_iff_scalar {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {T : ℝ} {x : Fin n → ℝ} :
    x ∈ ctSingleInputReachableRegion A b T ↔
      ∃ u : ℝ → ℝ, Measurable u ∧ (∀ t ∈ Set.Icc (0 : ℝ) T, |u t| ≤ 1) ∧
        ∀ i : Fin n, (∫ t in (0 : ℝ)..T, (NormedSpace.exp (t • A) *ᵥ b) i * u t) = x i := by
  have hint_eq : ∀ (v : Fin 1 → ℝ) (t : ℝ) (i : Fin n),
      ((NormedSpace.exp (t • A) * singleInputMatrix b) *ᵥ v) i =
        (NormedSpace.exp (t • A) *ᵥ b) i * v 0 := fun v t i ↦ by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm, Finset.mul_sum]
  rw [mem_ctSingleInputReachableRegion_iff]
  constructor
  · rintro ⟨u, hu, hb, hx⟩
    refine ⟨fun t ↦ u t 0, (measurable_pi_apply 0).comp hu, fun t ht ↦ hb t ht 0, fun i ↦ ?_⟩
    have hxi := hx i; simp_rw [hint_eq] at hxi; exact hxi
  · rintro ⟨u, hu, hb, hx⟩
    refine ⟨fun t _ ↦ u t, Measurable.of_eval (fun _ ↦ hu), fun t ht _ ↦ hb t ht, fun i ↦ ?_⟩
    simp_rw [hint_eq]; exact hx i

/-- Product of a continuous scalar function with a measurable `[a, b]`-bounded function is interval
integrable on `[a, b]`. -/
theorem ctIntervalIntegrable_mul_bounded {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Measurable g)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc a b, |g t| ≤ M) :
    IntervalIntegrable (fun t ↦ f t * g t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine IntegrableOn.of_bound measure_Ioc_lt_top (hf.measurable.mul hg).aestronglyMeasurable
    (max K 0 * max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self ht
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul
    (le_trans (by simpa [Real.norm_eq_abs] using hK t ht') (le_max_left (K : ℝ) 0))
    (le_trans (hM t ht') (le_max_left (M : ℝ) 0)) (abs_nonneg _) (le_max_right (K : ℝ) 0)

private lemma intervalIntegrable_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ k ∈ s, IntervalIntegrable (f k) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ k ∈ s, f k t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma abs_pow_apply_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : ℝ)
    (hM : ∀ i j, |A i j| ≤ M) (hM0 : 0 ≤ M) :
    ∀ (m : ℕ) (i j : Fin n), |(A ^ m) i j| ≤ ((n : ℝ) * M) ^ m := by
  intro m; induction m with
  | zero => intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    intro i j; rw [pow_succ, Matrix.mul_apply]
    calc |∑ k : Fin n, (A ^ m) i k * A k j|
        ≤ ∑ k : Fin n, |(A ^ m) i k * A k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, ((n : ℝ) * M) ^ m * M := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]; exact mul_le_mul (ih i k) (hM k j) (abs_nonneg _) (by positivity)
      _ = ((n : ℝ) * M) ^ (m + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
          ring

private lemma continuous_exp_smul_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) i j := by
  let M : ℝ := ∑ p : Fin n, ∑ q : Fin n, |A p q|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM : ∀ p q, |A p q| ≤ M := fun p q ↦ le_trans
    (Finset.single_le_sum (fun r _ ↦ abs_nonneg (A p r)) (Finset.mem_univ q))
    (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ abs_nonneg (A r s))
      (Finset.mem_univ p))
  let C : ℝ := (n : ℝ) * M
  have hterm_eq : ∀ (m : ℕ) (t : ℝ) (p q : Fin n),
      (((m.factorial : ℚ)⁻¹ • (t • A) ^ m) : Matrix (Fin n) (Fin n) ℝ) p q =
        ((m.factorial : ℝ)⁻¹ * t ^ m) * (A ^ m) p q := fun m t p q ↦ by
    rw [smul_pow]
    simp only [Matrix.smul_apply, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, smul_eq_mul]; ring
  have hterm_bound : ∀ (m : ℕ) (t : ℝ) {R : ℝ} (ht : |t| ≤ R) (p q : Fin n),
      ‖((m.factorial : ℝ)⁻¹ * t ^ m) * (A ^ m) p q‖ ≤ (R * C) ^ m / (m.factorial : ℝ) := by
    intro m t R ht p q; have hR0 : 0 ≤ R := le_trans (abs_nonneg t) ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    calc (m.factorial : ℝ)⁻¹ * |t| ^ m * |(A ^ m) p q|
        ≤ (m.factorial : ℝ)⁻¹ * R ^ m * C ^ m := by gcongr; exact abs_pow_apply_le A M hM hM0 m p q
      _ = (R * C) ^ m / (m.factorial : ℝ) := by rw [mul_pow]; ring
  have hexp_eq : ∀ t : ℝ, NormedSpace.exp (t • A) i j =
      ∑' m : ℕ, ((m.factorial : ℝ)⁻¹ * t ^ m) * (A ^ m) i j := fun t ↦ by
    rw [NormedSpace.exp_eq_tsum ℚ]; dsimp only
    have hs : Summable fun m : ℕ ↦ ((m.factorial : ℚ)⁻¹ • (t • A) ^ m : Fin n → Fin n → ℝ) :=
      Pi.summable.mpr fun p ↦ Pi.summable.mpr fun q ↦ Summable.of_norm_bounded
        (by simpa [div_eq_mul_inv] using Real.summable_pow_div_factorial (|t| * C)) fun m ↦ by
          rw [hterm_eq]; exact hterm_bound m t le_rfl p q
    let ev : Matrix (Fin n) (Fin n) ℝ →+ ℝ :=
      { toFun := fun X ↦ X i j, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hhas := hs.hasSum.map ev ((continuous_apply j).comp (continuous_apply i))
    change ev (∑' m : ℕ, (m.factorial : ℚ)⁻¹ • (t • A) ^ m) = _
    rw [← hhas.tsum_eq]; exact tsum_congr fun m ↦ hterm_eq m t i j
  simp_rw [hexp_eq]; rw [continuous_iff_continuousAt]; intro t₀
  let R : ℝ := |t₀| + 1
  have hcont_on : ContinuousOn
      (fun t : ℝ ↦ ∑' m : ℕ, ((m.factorial : ℝ)⁻¹ * t ^ m) * (A ^ m) i j) (Set.Icc (-R) R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_tsum (fun m ↦ by fun_prop)
      (by simpa [div_eq_mul_inv] using Real.summable_pow_div_factorial (R * C)) fun m ⟨t, ht⟩ ↦
      hterm_bound m t (abs_le.mpr ht) i j
  exact hcont_on.continuousAt
    (Icc_mem_nhds (by linarith [neg_le_abs t₀]) (by linarith [le_abs_self t₀]))

private lemma intervalIntegrable_exp_mulVec {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) {a b : ℝ} (hab : a ≤ b) {u : ℝ → Fin r → ℝ}
    (hu : Measurable u) {M : ℝ} (hM : ∀ t ∈ Set.Icc a b, ∀ j, |u t j| ≤ M) (i : Fin n) :
    IntervalIntegrable (fun t ↦ ((NormedSpace.exp (t • A) * B) *ᵥ u t) i) volume a b := by
  have heq : (fun t ↦ ((NormedSpace.exp (t • A) * B) *ᵥ u t) i) =
      fun t ↦ ∑ j : Fin r, (NormedSpace.exp (t • A) * B) i j * u t j := by
    ext t; simp [Matrix.mulVec, dotProduct]
  rw [heq]; refine intervalIntegrable_sum Finset.univ _ fun j _ ↦ ?_
  have hcont_ij : Continuous fun t : ℝ ↦ (NormedSpace.exp (t • A) * B) i j := by
    rw [show (fun t : ℝ ↦ (NormedSpace.exp (t • A) * B) i j) =
      fun t : ℝ ↦ ∑ k : Fin n, NormedSpace.exp (t • A) i k * B k j by
        ext t; simp [Matrix.mul_apply]]
    classical
    have hsum : ∀ s : Finset (Fin n),
        Continuous fun t : ℝ ↦ ∑ k ∈ s, NormedSpace.exp (t • A) i k * B k j := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert k s hk ih =>
        simp_rw [Finset.sum_insert hk]
        exact ((continuous_exp_smul_apply A i k).mul continuous_const).add ih
    exact hsum Finset.univ
  exact ctIntervalIntegrable_mul_bounded hab hcont_ij ((measurable_pi_apply j).comp hu)
    (fun t ht ↦ hM t ht j)

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ k ∈ s, IntervalIntegrable (f k) volume a b) :
    (∫ t in a..b, ∑ k ∈ s, f k t) = ∑ k ∈ s, ∫ t in a..b, f k t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
      (intervalIntegrable_sum s f fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)),
      ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)]

/-- Completeness of measurable controls with respect to `a.e.`-bounded `AEStronglyMeasurable`
controls: for `0 ≤ T`, any `u` that is `AEStronglyMeasurable` on `volume.restrict (Set.Ioc 0 T)`
and satisfies `|u t j| ≤ 1` `a.e.` yields a point of `ctReachableRegion A B T`. -/
theorem mem_ctReachableRegion_of_ae {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin r) ℝ} {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin r → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (hb : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), ∀ j, |u t j| ≤ 1) :
    (fun i ↦ ∫ t in (0 : ℝ)..T, ((NormedSpace.exp (t • A) * B) *ᵥ u t) i) ∈
      ctReachableRegion A B T := by
  let v : ℝ → Fin r → ℝ := fun t j ↦ max (-1) (min 1 (hu.mk u t j))
  have hv_meas : Measurable v := Measurable.of_eval fun j ↦
    (continuous_const.max (continuous_const.min continuous_id)).measurable.comp
      ((measurable_pi_apply j).comp hu.stronglyMeasurable_mk.measurable)
  have hv_bound : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ j, |v t j| ≤ 1 := fun t _ j ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hae_eq : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), u t = v t := by
    filter_upwards [hu.ae_eq_mk, hb] with t hmk hbt; ext j
    have hle := abs_le.mp (show |hu.mk u t j| ≤ 1 by simpa [hmk] using hbt j)
    dsimp only [v]; rw [min_eq_right hle.2, max_eq_right hle.1, ← hmk]
  refine mem_ctReachableRegion_iff.mpr ⟨v, hv_meas, hv_bound, fun i ↦ ?_⟩
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  refine MeasureTheory.integral_congr_ae ?_; filter_upwards [hae_eq] with t ht; rw [ht]

/-- Under an invertible state transformation `x̄ = W x` over `[0, T]` (`0 ≤ T`), the continuous-time
reachable region transforms as `R_T(W A W⁻¹, W B) = W R_T(A, B)`. -/
theorem ctReachableRegion_conj {n r : ℕ} (W A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (hT : 0 ≤ T) (hW : IsUnit W.det) :
    ctReachableRegion (W * A * W⁻¹) (W * B) T =
      (fun x ↦ W *ᵥ x) '' ctReachableRegion A B T := by
  have hW_unit : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).mpr hW
  have hint_conj : ∀ (u : ℝ → Fin r → ℝ) (t : ℝ) (i : Fin n),
      ((NormedSpace.exp (t • (W * A * W⁻¹)) * (W * B)) *ᵥ u t) i =
        ∑ k : Fin n, W i k * ((NormedSpace.exp (t • A) * B) *ᵥ u t) k := fun u t i ↦ by
    have hsmul : t • (W * A * W⁻¹) = W * (t • A) * W⁻¹ := by simp
    rw [hsmul, Matrix.exp_conj W (t • A) hW_unit]
    have hmat :
        W * NormedSpace.exp (t • A) * W⁻¹ * (W * B) = W * (NormedSpace.exp (t • A) * B) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc W⁻¹ W B, Matrix.nonsing_inv_mul W hW,
        Matrix.one_mul, Matrix.mul_assoc]
    rw [hmat, ← Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct]
  have hint_eq : ∀ (u : ℝ → Fin r → ℝ), Measurable u →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ j, |u t j| ≤ 1) → ∀ i : Fin n,
      (∫ t in (0 : ℝ)..T, ((NormedSpace.exp (t • (W * A * W⁻¹)) * (W * B)) *ᵥ u t) i) =
        (W *ᵥ fun k ↦ ∫ t in (0 : ℝ)..T, ((NormedSpace.exp (t • A) * B) *ᵥ u t) k) i := by
    intro u hu hb i; simp_rw [hint_conj u]
    rw [intervalIntegral_sum Finset.univ _ fun k _ ↦
      (intervalIntegrable_exp_mulVec A B hT hu hb k).const_mul (W i k)]
    simp only [intervalIntegral.integral_const_mul, Matrix.mulVec, dotProduct]
  ext x; simp only [mem_ctReachableRegion_iff, Set.mem_image]
  constructor
  · rintro ⟨u, hu, hb, hx⟩
    refine ⟨fun k ↦ ∫ t in (0 : ℝ)..T, ((NormedSpace.exp (t • A) * B) *ᵥ u t) k,
      ⟨u, hu, hb, fun _ ↦ rfl⟩, funext fun i ↦ ?_⟩; rw [← hint_eq u hu hb i, hx i]
  · rintro ⟨w, ⟨u, hu, hb, hw⟩, rfl⟩
    refine ⟨u, hu, hb, fun i ↦ ?_⟩; rw [hint_eq u hu hb i, funext hw]

private lemma volumeReal_ct_image_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (Fin n → ℝ)) :
    volume.real ((fun x ↦ M *ᵥ x) '' S) = |M.det| * volume.real S := by
  change volume.real (M.toLin' '' S) = |M.det| * volume.real S
  rw [Measure.real, Measure.addHaar_image_linearMap volume M.toLin' S, LinearMap.det_toLin',
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg M.det), ← Measure.real]

/-- Single-input continuous-time reachable-region volume under similarity transformation
`(W A W⁻¹, W *ᵥ b)` for `0 ≤ T`:
`volume.real (R_T(A, b)) = |det(W⁻¹)| * volume.real (R_T(W A W⁻¹, W *ᵥ b))`. -/
theorem volumeReal_ctSingleInputReachableRegion_of_conj {n : ℕ}
    (W A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) {T : ℝ} (hT : 0 ≤ T) (hW : IsUnit W.det) :
    volume.real (ctSingleInputReachableRegion A b T) =
      |(W⁻¹).det| * volume.real (ctSingleInputReachableRegion (W * A * W⁻¹) (W *ᵥ b) T) := by
  have hB : singleInputMatrix (W *ᵥ b) = W * singleInputMatrix b := by
    ext i j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have himg : ctSingleInputReachableRegion A b T =
      (fun x ↦ W⁻¹ *ᵥ x) '' ctSingleInputReachableRegion (W * A * W⁻¹) (W *ᵥ b) T := by
    rw [ctSingleInputReachableRegion_def, ctSingleInputReachableRegion_def, hB,
      ctReachableRegion_conj W A (singleInputMatrix b) hT hW, ← Set.image_comp]
    have hcomp : ((fun x ↦ W⁻¹ *ᵥ x) ∘ fun x ↦ W *ᵥ x) = id := by
      ext x : 1; simp [Function.comp_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hW]
    rw [hcomp, Set.image_id]
  rw [himg, volumeReal_ct_image_mulVec]

/-! ### 2. Continuous-time analytical factors -/

/-- The continuous-time exponential subset product `Υ_J^T = exp(∑_{i ∈ J} λ_i T)`. -/
noncomputable def ctUpsilonExp {n : ℕ} (lam : Fin n → ℝ) (J : Finset (Fin n)) (T : ℝ) : ℝ :=
  Real.exp (∑ i ∈ J, lam i * T)

/-- Definitional unfolding of `ctUpsilonExp`. -/
theorem ctUpsilonExp_def {n : ℕ} (lam : Fin n → ℝ) (J : Finset (Fin n)) (T : ℝ) :
    ctUpsilonExp lam J T = Real.exp (∑ i ∈ J, lam i * T) := by rfl

@[simp] theorem ctUpsilonExp_empty {n : ℕ} (lam : Fin n → ℝ) (T : ℝ) :
    ctUpsilonExp lam ∅ T = 1 := by simp [ctUpsilonExp_def]

@[simp] theorem ctUpsilonExp_zero {n : ℕ} (lam : Fin n → ℝ) (J : Finset (Fin n)) :
    ctUpsilonExp lam J 0 = 1 := by simp [ctUpsilonExp_def]

/-- Positivity of `ctUpsilonExp`. -/
theorem ctUpsilonExp_pos {n : ℕ} (lam : Fin n → ℝ) (J : Finset (Fin n)) (T : ℝ) :
    0 < ctUpsilonExp lam J T := by rw [ctUpsilonExp_def]; exact Real.exp_pos _

/-- Product factorization `ctUpsilonExp lam J T = ∏_{i ∈ J} exp(λ_i T)`. -/
theorem ctUpsilonExp_eq_prod {n : ℕ} (lam : Fin n → ℝ) (J : Finset (Fin n)) (T : ℝ) :
    ctUpsilonExp lam J T = ∏ i ∈ J, Real.exp (lam i * T) := by
  rw [ctUpsilonExp_def, Real.exp_sum]

/-- The signed continuous-time eigenvalue distribution factor
`Φ_J = (∏_{i < k in J} (λ_k - λ_i) / (λ_i + λ_k)) (∏_{i ∈ J} 1 / λ_i)` over any field `K`. -/
def ctSignedPhiFactor {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K) (J : Finset (Fin n)) : K :=
  (∏ i ∈ J, ∏ k ∈ J.filter (fun k ↦ i < k), (lam k - lam i) / (lam i + lam k)) *
    (∏ i ∈ J, 1 / lam i)

/-- Definitional unfolding of `ctSignedPhiFactor`. -/
theorem ctSignedPhiFactor_def {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K)
    (J : Finset (Fin n)) :
    ctSignedPhiFactor lam J =
      (∏ i ∈ J, ∏ k ∈ J.filter (fun k ↦ i < k), (lam k - lam i) / (lam i + lam k)) *
        (∏ i ∈ J, 1 / lam i) := by rfl

@[simp] theorem ctSignedPhiFactor_empty {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K) :
    ctSignedPhiFactor lam ∅ = 1 := by simp [ctSignedPhiFactor_def]

@[simp] theorem ctSignedPhiFactor_singleton {K : Type*} [Field K] {n : ℕ} (lam : Fin n → K)
    (i : Fin n) : ctSignedPhiFactor lam {i} = 1 / lam i := by
  rw [ctSignedPhiFactor_def, Finset.prod_singleton, Finset.prod_singleton]
  have hfilt : ({i} : Finset (Fin n)).filter (fun k ↦ i < k) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k hk ↦ by
      rw [Finset.mem_singleton.mp hk]; exact not_lt_of_ge le_rfl
  rw [hfilt, Finset.prod_empty, one_mul]

/-- The unsigned-pair continuous-time distribution factor written in `\label{eq:e220296}`:
`|∏_{i < k in J} (λ_k - λ_i) / (λ_i + λ_k)| (∏_{i ∈ J} 1 / λ_i)`. -/
noncomputable def ctPaperPhiFactor {n : ℕ} (lam : Fin n → ℝ) (J : Finset (Fin n)) : ℝ :=
  |∏ i ∈ J, ∏ k ∈ J.filter (fun k ↦ i < k), (lam k - lam i) / (lam i + lam k)| *
    (∏ i ∈ J, 1 / lam i)

/-- Definitional unfolding of `ctPaperPhiFactor`. -/
theorem ctPaperPhiFactor_def {n : ℕ} (lam : Fin n → ℝ) (J : Finset (Fin n)) :
    ctPaperPhiFactor lam J =
      |∏ i ∈ J, ∏ k ∈ J.filter (fun k ↦ i < k), (lam k - lam i) / (lam i + lam k)| *
        (∏ i ∈ J, 1 / lam i) := by rfl

@[simp] theorem ctPaperPhiFactor_empty {n : ℕ} (lam : Fin n → ℝ) :
    ctPaperPhiFactor lam ∅ = 1 := by simp [ctPaperPhiFactor_def]

/-- The continuous-time subset sign coefficient `(-1)^{|J| |Jᶜ|} c_J^{(n)}`, incorporating the
pair-limit parity `(-1)^{|J| (n - |J|)}` from `1 - exp((λ_i + λ_k) Δ) ~ -(λ_i + λ_k) Δ`. -/
def ctSignCoeff (n : ℕ) (J : Finset (Fin n)) : ℝ :=
  (-1 : ℝ) ^ (J.card * Jᶜ.card) * signCoeff n J

/-- Definitional unfolding of `ctSignCoeff`. -/
theorem ctSignCoeff_def (n : ℕ) (J : Finset (Fin n)) :
    ctSignCoeff n J = (-1 : ℝ) ^ (J.card * Jᶜ.card) * signCoeff n J := by rfl

@[simp] theorem ctSignCoeff_empty (n : ℕ) : ctSignCoeff n ∅ = 1 := by simp [ctSignCoeff_def]

@[simp] theorem abs_ctSignCoeff (n : ℕ) (J : Finset (Fin n)) : |ctSignCoeff n J| = 1 := by
  simp [ctSignCoeff_def, abs_mul]

/-- The signed continuous-time closed-form volume sum
`∑_{J ⊆ Fin n} (-1)^{|J| |Jᶜ|} c_J^{(n)} Υ_J^T Φ_J Φ_{Jᶜ}`. -/
noncomputable def ctSignedVolumeSum {n : ℕ} (T : ℝ) (lam : Fin n → ℝ) : ℝ :=
  ∑ J : Finset (Fin n),
    ctSignCoeff n J * ctUpsilonExp lam J T * ctSignedPhiFactor lam J * ctSignedPhiFactor lam Jᶜ

/-- Definitional unfolding of `ctSignedVolumeSum`. -/
theorem ctSignedVolumeSum_def {n : ℕ} (T : ℝ) (lam : Fin n → ℝ) :
    ctSignedVolumeSum T lam = ∑ J : Finset (Fin n),
      ctSignCoeff n J * ctUpsilonExp lam J T *
        ctSignedPhiFactor lam J * ctSignedPhiFactor lam Jᶜ := by rfl

/-- The verbatim continuous-time sum from `\label{eq:e220294}` using `signCoeff` and
`ctPaperPhiFactor`. -/
noncomputable def ctPaperVolumeSum {n : ℕ} (T : ℝ) (lam : Fin n → ℝ) : ℝ :=
  ∑ J : Finset (Fin n),
    signCoeff n J * ctUpsilonExp lam J T * ctPaperPhiFactor lam J * ctPaperPhiFactor lam Jᶜ

/-- Definitional unfolding of `ctPaperVolumeSum`. -/
theorem ctPaperVolumeSum_def {n : ℕ} (T : ℝ) (lam : Fin n → ℝ) :
    ctPaperVolumeSum T lam = ∑ J : Finset (Fin n),
      signCoeff n J * ctUpsilonExp lam J T *
        ctPaperPhiFactor lam J * ctPaperPhiFactor lam Jᶜ := by rfl

/-! ### 3. Continuous-time control capability factors -/

/-- The unstable eigenvalue index set `P^+ = {i | 0 < λ_i}`. -/
noncomputable def ctUnstableIndexSet {n : ℕ} (lam : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ 0 < lam i

/-- Definitional unfolding of `ctUnstableIndexSet`. -/
theorem ctUnstableIndexSet_def {n : ℕ} (lam : Fin n → ℝ) :
    ctUnstableIndexSet lam = Finset.univ.filter fun i ↦ 0 < lam i := by rfl

@[simp] theorem mem_ctUnstableIndexSet_iff {n : ℕ} {lam : Fin n → ℝ} {i : Fin n} :
    i ∈ ctUnstableIndexSet lam ↔ 0 < lam i := by simp [ctUnstableIndexSet_def]

/-- The stable eigenvalue index set `P^- = {i | λ_i < 0}`. -/
noncomputable def ctStableIndexSet {n : ℕ} (lam : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ lam i < 0

/-- Definitional unfolding of `ctStableIndexSet`. -/
theorem ctStableIndexSet_def {n : ℕ} (lam : Fin n → ℝ) :
    ctStableIndexSet lam = Finset.univ.filter fun i ↦ lam i < 0 := by rfl

@[simp] theorem mem_ctStableIndexSet_iff {n : ℕ} {lam : Fin n → ℝ} {i : Fin n} :
    i ∈ ctStableIndexSet lam ↔ lam i < 0 := by simp [ctStableIndexSet_def]

/-- When `λ_i ≠ 0` for all `i`, `(ctUnstableIndexSet lam)ᶜ = ctStableIndexSet lam`. -/
theorem compl_ctUnstableIndexSet_of_ne_zero {n : ℕ} {lam : Fin n → ℝ} (hne0 : ∀ i, lam i ≠ 0) :
    (ctUnstableIndexSet lam)ᶜ = ctStableIndexSet lam := by
  ext i; simp only [Finset.mem_compl, mem_ctUnstableIndexSet_iff, mem_ctStableIndexSet_iff, not_lt]
  exact ⟨fun hle ↦ lt_of_le_of_ne hle (hne0 i), fun hlt ↦ le_of_lt hlt⟩

/-- The continuous-time unstable-mode shape factor `F_1^+`. -/
noncomputable def ctShapeFactorPos {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  |∏ i ∈ ctUnstableIndexSet lam,
    ∏ j ∈ (ctUnstableIndexSet lam).filter (fun j : Fin n ↦ i < j),
      (lam j - lam i) / (lam i + lam j)|

/-- Definitional unfolding of `ctShapeFactorPos`. -/
theorem ctShapeFactorPos_def {n : ℕ} (lam : Fin n → ℝ) :
    ctShapeFactorPos lam = |∏ i ∈ ctUnstableIndexSet lam,
      ∏ j ∈ (ctUnstableIndexSet lam).filter (fun j : Fin n ↦ i < j),
        (lam j - lam i) / (lam i + lam j)| := by rfl

/-- The continuous-time stable-mode shape factor `F_1^-`. -/
noncomputable def ctShapeFactorNeg {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  |∏ i ∈ ctStableIndexSet lam,
    ∏ j ∈ (ctStableIndexSet lam).filter (fun j : Fin n ↦ i < j),
      (lam j - lam i) / (lam i + lam j)|

/-- Definitional unfolding of `ctShapeFactorNeg`. -/
theorem ctShapeFactorNeg_def {n : ℕ} (lam : Fin n → ℝ) :
    ctShapeFactorNeg lam = |∏ i ∈ ctStableIndexSet lam,
      ∏ j ∈ (ctStableIndexSet lam).filter (fun j : Fin n ↦ i < j),
        (lam j - lam i) / (lam i + lam j)| := by rfl

/-- The continuous-time finite-time shape factor `F_1 = F_1^+ * F_1^-`. -/
noncomputable def ctFiniteShapeFactor {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  ctShapeFactorPos lam * ctShapeFactorNeg lam

/-- Definitional unfolding of `ctFiniteShapeFactor`. -/
theorem ctFiniteShapeFactor_def {n : ℕ} (lam : Fin n → ℝ) :
    ctFiniteShapeFactor lam = ctShapeFactorPos lam * ctShapeFactorNeg lam := by rfl

/-- Product expansion of `ctFiniteShapeFactor`. -/
theorem ctFiniteShapeFactor_eq_prod {n : ℕ} (lam : Fin n → ℝ) :
    ctFiniteShapeFactor lam =
      (∏ i ∈ ctUnstableIndexSet lam,
        ∏ j ∈ (ctUnstableIndexSet lam).filter (fun j : Fin n ↦ i < j),
          |(lam j - lam i) / (lam i + lam j)|) *
      (∏ i ∈ ctStableIndexSet lam,
        ∏ j ∈ (ctStableIndexSet lam).filter (fun j : Fin n ↦ i < j),
          |(lam j - lam i) / (lam i + lam j)|) := by
  rw [ctFiniteShapeFactor_def, ctShapeFactorPos_def, ctShapeFactorNeg_def,
    Finset.abs_prod, Finset.abs_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ Finset.abs_prod _ _

/-- The continuous-time finite-time circumscribed rhombohedral side length
`F_{2,i} = |q_i b| * |1 - exp(λ_i T)| / |λ_i|`. -/
noncomputable def ctCircumscribedSideLength {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (lam : Fin n → ℝ) (T : ℝ) (i : Fin n) : ℝ :=
  |dotProduct (W.row i) b| * |1 - Real.exp (lam i * T)| / |lam i|

/-- Definitional unfolding of `ctCircumscribedSideLength`. -/
theorem ctCircumscribedSideLength_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (lam : Fin n → ℝ) (T : ℝ) (i : Fin n) :
    ctCircumscribedSideLength W b lam T i =
      |dotProduct (W.row i) b| * |1 - Real.exp (lam i * T)| / |lam i| := by rfl

/-- When `0 < λ_i` and `0 ≤ T`, `ctCircumscribedSideLength` reduces to
`|q_i b| * (exp(λ_i T) - 1) / λ_i`. -/
theorem ctCircumscribedSideLength_eq_of_pos {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    {lam : Fin n → ℝ} {T : ℝ} {i : Fin n} (hpos : 0 < lam i) (hT : 0 ≤ T) :
    ctCircumscribedSideLength W b lam T i =
      |dotProduct (W.row i) b| * (Real.exp (lam i * T) - 1) / lam i := by
  have hexp : 1 ≤ Real.exp (lam i * T) := Real.one_le_exp (mul_nonneg (le_of_lt hpos) hT)
  rw [ctCircumscribedSideLength_def, abs_of_pos hpos, abs_of_nonpos (sub_nonpos.mpr hexp), neg_sub]

/-- The continuous-time modal controllability factor `F_{3,i} = |q_i b|`. -/
noncomputable def ctModalControllability {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : Fin n) : ℝ := |dotProduct (W.row i) b|

/-- Definitional unfolding of `ctModalControllability`. -/
theorem ctModalControllability_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : Fin n) : ctModalControllability W b i = |dotProduct (W.row i) b| := by rfl

/-- Factorization of the dominant unstable-mode term (`\label{eq:e220297}`–`\label{eq:e220298}`):
when `∀ i, lam i ≠ 0`, `|Υ_{P^+}^T Φ_{P^+} Φ_{(P^+)ᶜ}|` factors into `ctFiniteShapeFactor lam`
times the modal magnitude products over `P^+` and `(P^+)ᶜ`. -/
theorem abs_ctUpsilonExp_unstable_mul_phiFactor_eq {n : ℕ} (lam : Fin n → ℝ) (T : ℝ)
    (hne0 : ∀ i, lam i ≠ 0) :
    |ctUpsilonExp lam (ctUnstableIndexSet lam) T *
      ctSignedPhiFactor lam (ctUnstableIndexSet lam) *
      ctSignedPhiFactor lam (ctUnstableIndexSet lam)ᶜ| =
      ctFiniteShapeFactor lam *
        (∏ i ∈ ctUnstableIndexSet lam, Real.exp (lam i * T) / |lam i|) *
        (∏ i ∈ (ctUnstableIndexSet lam)ᶜ, 1 / |lam i|) := by
  set P := ctUnstableIndexSet lam
  have hphi_abs : ∀ S : Finset (Fin n), |ctSignedPhiFactor lam S| =
      |∏ i ∈ S, ∏ k ∈ S.filter (fun k ↦ i < k), (lam k - lam i) / (lam i + lam k)| *
        (∏ i ∈ S, 1 / |lam i|) := fun S ↦ by
    rw [ctSignedPhiFactor_def, abs_mul]; congr 1
    rw [Finset.abs_prod]; exact Finset.prod_congr rfl fun i _ ↦ by rw [abs_div, abs_one]
  have hsn : |∏ i ∈ Pᶜ, ∏ k ∈ Pᶜ.filter (fun k ↦ i < k), (lam k - lam i) / (lam i + lam k)| =
      ctShapeFactorNeg lam := by
    rw [compl_ctUnstableIndexSet_of_ne_zero hne0, ctShapeFactorNeg_def]
  rw [abs_mul, abs_mul, abs_of_nonneg (le_of_lt (ctUpsilonExp_pos lam P T)), hphi_abs P,
    hphi_abs Pᶜ, ← ctShapeFactorPos_def, hsn, ctUpsilonExp_eq_prod, ctFiniteShapeFactor_def]
  have hpm : (∏ i ∈ P, Real.exp (lam i * T)) * (∏ i ∈ P, 1 / |lam i|) =
      ∏ i ∈ P, Real.exp (lam i * T) / |lam i| := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ mul_one_div _ _
  linear_combination (ctShapeFactorPos lam * ctShapeFactorNeg lam * (∏ i ∈ Pᶜ, 1 / |lam i|)) * hpm

/-- **Asymptotic dominance of `P^+`**: when `λ_i ≠ 0` for all `i`, for every
`J ≠ ctUnstableIndexSet lam`, `ctUpsilonExp lam J T / ctUpsilonExp lam P⁺ T → 0` as `T → ∞`. -/
theorem tendsto_ctUpsilonExp_div_unstable_atTop {n : ℕ} {lam : Fin n → ℝ}
    (hne0 : ∀ i, lam i ≠ 0) {J : Finset (Fin n)} (hJ : J ≠ ctUnstableIndexSet lam) :
    Tendsto (fun T ↦ ctUpsilonExp lam J T / ctUpsilonExp lam (ctUnstableIndexSet lam) T)
      atTop (𝓝 0) := by
  let P := ctUnstableIndexSet lam
  let c : ℝ := (∑ i ∈ J \ P, lam i) - (∑ i ∈ P \ J, lam i)
  have heq : (fun T ↦ ctUpsilonExp lam J T / ctUpsilonExp lam P T) =
      fun T ↦ Real.exp (c * T) := by
    ext T; rw [ctUpsilonExp_def, ctUpsilonExp_def, ← Real.exp_sub]; congr 1
    have h1 : (∑ i ∈ J, lam i * T) = (∑ i ∈ J \ P, lam i * T) + (∑ i ∈ J ∩ P, lam i * T) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter J P), Finset.sdiff_union_inter]
    have h2 : (∑ i ∈ P, lam i * T) = (∑ i ∈ P \ J, lam i * T) + (∑ i ∈ J ∩ P, lam i * T) := by
      rw [Finset.inter_comm J P, ← Finset.sum_union (Finset.disjoint_sdiff_inter P J),
        Finset.sdiff_union_inter]
    rw [h1, h2, add_sub_add_right_eq_sub, ← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul]
  have h1_nonpos : (∑ i ∈ J \ P, lam i) ≤ 0 := Finset.sum_nonpos fun i hi ↦ by
    have hn : i ∉ P := (Finset.mem_sdiff.mp hi).2; rwa [mem_ctUnstableIndexSet_iff, not_lt] at hn
  have h2_nonneg : 0 ≤ (∑ i ∈ P \ J, lam i) := Finset.sum_nonneg fun i hi ↦
    le_of_lt (mem_ctUnstableIndexSet_iff.mp (Finset.mem_sdiff.mp hi).1)
  have hc_neg : c < 0 := by
    dsimp only [c]; by_cases hJP : (J \ P).Nonempty
    · have hpos : 0 < ∑ i ∈ J \ P, -lam i := Finset.sum_pos (fun i hi ↦ neg_pos.mpr
        (lt_of_le_of_ne (not_lt.mp (by simpa [P] using (Finset.mem_sdiff.mp hi).2)) (hne0 i))) hJP
      rw [Finset.sum_neg_distrib] at hpos; linarith
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hJP
      have hPJ : (P \ J).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦
        hJ (Finset.Subset.antisymm hJP hsub)
      have hpos : 0 < ∑ i ∈ P \ J, lam i := Finset.sum_pos
        (fun i hi ↦ mem_ctUnstableIndexSet_iff.mp (Finset.mem_sdiff.mp hi).1) hPJ
      linarith
  rw [heq]; exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc_neg)

/-- **Asymptotic limit of `ctSignedVolumeSum`**: when `λ_i ≠ 0` for all
`i`, `ctSignedVolumeSum T lam / ctUpsilonExp lam P⁺ T` converges as `T → ∞` to the `P⁺`-term
`ctSignCoeff n P⁺ * ctSignedPhiFactor lam P⁺ * ctSignedPhiFactor lam (P⁺)ᶜ`. -/
theorem tendsto_ctSignedVolumeSum_div_ctUpsilonExp {n : ℕ} {lam : Fin n → ℝ}
    (hne0 : ∀ i, lam i ≠ 0) :
    Tendsto (fun T ↦ ctSignedVolumeSum T lam / ctUpsilonExp lam (ctUnstableIndexSet lam) T)
      atTop (𝓝 (ctSignCoeff n (ctUnstableIndexSet lam) *
        ctSignedPhiFactor lam (ctUnstableIndexSet lam) *
        ctSignedPhiFactor lam (ctUnstableIndexSet lam)ᶜ)) := by
  let P := ctUnstableIndexSet lam
  let L : Finset (Fin n) → ℝ := fun J ↦
    if J = P then ctSignCoeff n P * ctSignedPhiFactor lam P * ctSignedPhiFactor lam Pᶜ else 0
  have hsingle : ∀ J : Finset (Fin n),
      Tendsto (fun T ↦ ctSignCoeff n J * ctUpsilonExp lam J T * ctSignedPhiFactor lam J *
        ctSignedPhiFactor lam Jᶜ / ctUpsilonExp lam P T) atTop (𝓝 (L J)) := fun J ↦ by
    by_cases hJ : J = P
    · rw [hJ]; simp only [L, ↓reduceIte]
      rw [show (fun T ↦ ctSignCoeff n P * ctUpsilonExp lam P T * ctSignedPhiFactor lam P *
          ctSignedPhiFactor lam Pᶜ / ctUpsilonExp lam P T) =
          fun _ ↦ ctSignCoeff n P * ctSignedPhiFactor lam P * ctSignedPhiFactor lam Pᶜ by
        ext T; field_simp [ne_of_gt (ctUpsilonExp_pos lam P T)]]
      exact tendsto_const_nhds
    · simp only [L, hJ, ↓reduceIte]
      rw [show (fun T ↦ ctSignCoeff n J * ctUpsilonExp lam J T * ctSignedPhiFactor lam J *
          ctSignedPhiFactor lam Jᶜ / ctUpsilonExp lam P T) = fun T ↦
          (ctSignCoeff n J * ctSignedPhiFactor lam J * ctSignedPhiFactor lam Jᶜ) *
            (ctUpsilonExp lam J T / ctUpsilonExp lam P T) by ext T; ring]
      simpa using (tendsto_ctUpsilonExp_div_unstable_atTop hne0 hJ).const_mul
        (ctSignCoeff n J * ctSignedPhiFactor lam J * ctSignedPhiFactor lam Jᶜ)
  have hsum_s : ∀ s : Finset (Finset (Fin n)),
      Tendsto (fun T ↦ ∑ J ∈ s, ctSignCoeff n J * ctUpsilonExp lam J T *
        ctSignedPhiFactor lam J * ctSignedPhiFactor lam Jᶜ / ctUpsilonExp lam P T)
        atTop (𝓝 (∑ J ∈ s, L J)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hsingle a).add ih
  have hsum := hsum_s Finset.univ
  rw [show (∑ J : Finset (Fin n), L J) =
    ctSignCoeff n P * ctSignedPhiFactor lam P * ctSignedPhiFactor lam Pᶜ by
      simp only [L]; rw [Finset.sum_ite_eq' Finset.univ P]; simp] at hsum
  rwa [show (fun T ↦ ctSignedVolumeSum T lam / ctUpsilonExp lam P T) =
    fun T ↦ ∑ J : Finset (Fin n), ctSignCoeff n J * ctUpsilonExp lam J T *
      ctSignedPhiFactor lam J * ctSignedPhiFactor lam Jᶜ / ctUpsilonExp lam P T by
      ext T; rw [ctSignedVolumeSum_def, Finset.sum_div]]

end Papers.arxiv_2210_08480
