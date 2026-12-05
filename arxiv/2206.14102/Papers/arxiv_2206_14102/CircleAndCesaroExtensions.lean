module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal and Constantin P. Niculescu,
   "Korovkin type theorems for weakly nonlinear and monotone operators", arXiv:2206.14102 (v1),
   https://arxiv.org/abs/2206.14102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Papers.arxiv_2206_14102.AlmostEverywhereKorovkin
public import Papers.arxiv_2206_14102.LpKorovkin
public import Papers.arxiv_2206_14102.MeasureKorovkin

/-!
# Trigonometric Korovkin Theorems on `S^1`, Cylindrical Products `X × S^1`, and Cesàro Means

Formalization of Section 7 of Sorin G. Gal and Constantin P. Niculescu,
*Korovkin type theorems for weakly nonlinear and monotone operators* (`arXiv:2206.14102v1`),
covering:
1. **Trigonometric Korovkin theorem on `S^1` (`\label{thmtrig}`, lines 1158–1170)**: for any linear
   subspace `E ≤ C(S^1, ℝ)` (`Submodule ℝ C(unitCircleSet, ℝ)`) containing `{1, cos, sin}` and any
   sequence `(T_n)` of weakly nonlinear and monotone operators `E → C(S^1, ℝ)`, convergence on the
   5-element test set `{1, ±cos, ±sin}` implies convergence for every `f ∈ E` in almost-everywhere,
   in-measure, and `L^p(μ)`-mean modes (with zero extra lattice or operator-norm hypotheses).
2. **Mixed metric-spherical products `X × S^1` (`\label{exPopa}`, lines 1176–1197)**: Banach-lattice
   isometric identification of `C(X × S^1, ℝ)` (and `C(prodCircleSet X, ℝ)`) with the closed
   sup-norm Banach subspace `C_{2π}(X × ℝ)` of continuous functions `2π`-periodic in the angular
   variable (`twoPiPeriodicBCF`), order isomorphism with `{f : C(X × ℝ, ℝ) // ∀ x θ,
   f (x, θ + 2π) = f (x, θ)}`, and Korovkin convergence on `prodCircleSet X` from the product test
   family `u(x) v(φ)` (`MemProdCircleTestSet`) across almost-everywhere, in-measure, and `L^p(μ)`
   modes.
3. **Cesàro convergence** (lines 1199–1210): preservation of weak nonlinearity and monotonicity
   under Cesàro averages `n⁻¹ ∑_{k < n} T_k` and the resulting Cesàro Korovkin corollaries in
   almost-everywhere, in-measure, and `L^p(μ)` modes.

## Main declarations

- `unitCircleSet`, `unitCircleParam`, `unitCircleCos`, `unitCircleSin`, `MemTrigKorovkinTestSet`,
  `tendsto_ae_unitCircle_of_isWeaklyNonlinear_of_monotone`,
  `tendstoInMeasure_unitCircle_of_isWeaklyNonlinear_of_monotone`,
  `tendsto_Lp_unitCircle_of_isWeaklyNonlinear_of_monotone`: trigonometric Korovkin theorems on
  arbitrary linear subspaces `E : Submodule ℝ C(unitCircleSet, ℝ)` for `T_n : E → C(S^1, ℝ)`.
- `circleHomeomorphUnitCircle`, `addCircleHomeomorphUnitCircle`, `continuous_unitCircleParam`,
  `surjective_unitCircleParam`, `isOpenQuotientMap_unitCircleParam`, `unitCircleParam_eq_iff`,
  `twoPiPeriodicBCF`, `isClosed_twoPiPeriodicBCF`, `continuousProdUnitCircleOrderIso`,
  `continuousProdUnitCircleIsoPeriodicBCF`, `prodCircleSet`, `prodCircleHomeomorph`,
  `isCompact_prodCircleSet`, `continuousProdCircleSetIsoPeriodicBCF`: identification of
  `C(X × S^1, ℝ)` with `C_{2π}(X × ℝ)`.
- `MemProdCircleTestSet`, `MemProdCircleTestSetLp`,
  `tendsto_ae_prodCircle_of_isWeaklyNonlinear_of_monotone`,
  `tendstoInMeasure_prodCircle_of_isWeaklyNonlinear_of_monotone`,
  `tendsto_Lp_continuous_prodCircle_of_isWeaklyNonlinear_of_monotone`,
  `tendsto_Lp_prodCircle_of_isWeaklyNonlinear_of_monotone`: mixed metric-spherical Korovkin
  theorems in almost-everywhere, in-measure, and `L^p` modes.
- `tendsto_ae_cesaroMean_of_isWeaklyNonlinear_of_monotone`,
  `tendstoInMeasure_cesaroMean_of_isWeaklyNonlinear_of_monotone`,
  `tendsto_Lp_cesaroMean_of_isWeaklyNonlinear_of_monotone`: Cesàro mean Korovkin corollaries.

## Source correspondence

- `main.tex` (`arXiv:2206.14102v1`), Section 7 (lines 1147–1218):
  `\label{thmtrig}`, and Cesàro convergence.

## Formalization Notes

- In `\label{exPopa}` (line 1179), `X × S^1` for `X ⊆ ℝ^N` is written as a subset of `ℝ^{N+1}`
  rather than `ℝ^N × ℝ^2 = ℝ^{N+2}` (since `S^1 ⊂ ℝ^2`); formalized in
  `EuclideanSpace ℝ (Fin (N + 2))` via `prodCircleSet X`.
-/

@[expose] public section

open BanachLattice
open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction unitInterval ENNReal NNReal

namespace Papers.arxiv_2206_14102

local instance instContinuousMapPosSMulMono {X : Type*} [TopologicalSpace X] :
    PosSMulMono ℝ C(X, ℝ) where
  smul_le_smul_of_nonneg_left {_c} hc {_f _g} hfg x :=
    mul_le_mul_of_nonneg_left (hfg x) hc

local instance instLpPosSMulMonoCircle {α : Type*} [MeasurableSpace α]
    {p : ℝ≥0∞} {μ : Measure α} : PosSMulMono ℝ (Lp ℝ p μ) where
  smul_le_smul_of_nonneg_left {c} hc {f g} hfg := by
    rw [← Lp.coeFn_le] at hfg ⊢
    filter_upwards [Lp.coeFn_smul c f, Lp.coeFn_smul c g, hfg] with x hcf hcg hle
    rw [hcf, hcg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hle hc

/-! ### 1. Trigonometric Korovkin Theorems on the Unit Circle `S^1` -/

/-- The unit circle `S^1 = {x ∈ EuclideanSpace ℝ (Fin 2) | (x.ofLp 0)^2 + (x.ofLp 1)^2 = 1}`. -/
def unitCircleSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 = 1}

/-- The angular parametrization `θ ↦ (cos θ, sin θ) ∈ S^1`. -/
noncomputable def unitCircleParam (θ : ℝ) : unitCircleSet :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
    change (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1
    exact Real.cos_sq_add_sin_sq θ⟩

@[simp]
lemma unitCircleParam_coord_zero (θ : ℝ) : (unitCircleParam θ).1.ofLp 0 = Real.cos θ := rfl

@[simp]
lemma unitCircleParam_coord_one (θ : ℝ) : (unitCircleParam θ).1.ofLp 1 = Real.sin θ := rfl

/-- `unitCircleSet` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_unitCircleSet : IsClosed unitCircleSet :=
  isClosed_eq
    (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).pow 2 |>.add
      (((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).pow 2))
    continuous_const

/-- `unitCircleSet` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_unitCircleSet : IsCompact unitCircleSet := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_unitCircleSet, isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ ?_⟩⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
  have hx' : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 = 1 := hx
  rw [hx', Real.sqrt_one]

/-- Compactness instance on `unitCircleSet`. -/
instance instCompactSpaceUnitCircleSet : CompactSpace unitCircleSet :=
  isCompact_iff_compactSpace.mp isCompact_unitCircleSet

/-- Cosine on `S^1`, realized as the continuous first coordinate projection `pr_1 ∈ C(S^1, ℝ)`. -/
def unitCircleCos : C(unitCircleSet, ℝ) :=
  ⟨EuclideanSpace.coordProj unitCircleSet 0, EuclideanSpace.continuous_coordProj unitCircleSet 0⟩

/-- Sine on `S^1`, realized as the continuous second coordinate projection `pr_2 ∈ C(S^1, ℝ)`. -/
def unitCircleSin : C(unitCircleSet, ℝ) :=
  ⟨EuclideanSpace.coordProj unitCircleSet 1, EuclideanSpace.continuous_coordProj unitCircleSet 1⟩

@[simp]
lemma coe_unitCircleCos :
    (unitCircleCos : unitCircleSet → ℝ) = EuclideanSpace.coordProj unitCircleSet 0 := rfl

@[simp]
lemma coe_unitCircleSin :
    (unitCircleSin : unitCircleSet → ℝ) = EuclideanSpace.coordProj unitCircleSet 1 := rfl

@[simp]
lemma unitCircleCos_apply (x : unitCircleSet) : unitCircleCos x = x.1.ofLp 0 := rfl

@[simp]
lemma unitCircleSin_apply (x : unitCircleSet) : unitCircleSin x = x.1.ofLp 1 := rfl

/-- On `S^1`, the sum of squared coordinates `pr_1^2 + pr_2^2` equals the constant `1`. -/
@[simp]
theorem sumSqNorm_unitCircleSet_eq_one : EuclideanSpace.sumSqNorm unitCircleSet = 1 := by
  ext x; simp only [EuclideanSpace.sumSqNorm_apply, Fin.sum_univ_two, Pi.one_apply]; exact x.2

/-- The 5-element trigonometric Korovkin test set `{1, ±cos, ±sin}` on `S^1`
(`{1, ±pr_1, ±pr_2}`). -/
def MemTrigKorovkinTestSet (h : unitCircleSet → ℝ) : Prop :=
  h = 1 ∨ (∃ k : Fin 2, h = EuclideanSpace.coordProj unitCircleSet k) ∨
    (∃ k : Fin 2, h = -EuclideanSpace.coordProj unitCircleSet k)

/-- On `S^1`, `EuclideanSpace.MemKorovkinTestSet unitCircleSet h` reduces to the 5-element
trigonometric test set `MemTrigKorovkinTestSet h` (`{1, ±cos, ±sin}`). -/
theorem memKorovkinTestSet_unitCircleSet_iff {h : unitCircleSet → ℝ} :
    EuclideanSpace.MemKorovkinTestSet unitCircleSet h ↔ MemTrigKorovkinTestSet h := by
  simp only [EuclideanSpace.memKorovkinTestSet_iff, MemTrigKorovkinTestSet,
    sumSqNorm_unitCircleSet_eq_one]
  tauto

private lemma unitCircle_coord_abs_le_one (x : unitCircleSet) (j : Fin 2) :
    |x.1.ofLp j| ≤ 1 := by
  have hx : (x.1.ofLp 0) ^ 2 + (x.1.ofLp 1) ^ 2 = 1 := x.2
  have hsq : (x.1.ofLp j) ^ 2 ≤ 1 ^ 2 := by
    fin_cases j <;> (dsimp; nlinarith [hx, sq_nonneg (x.1.ofLp 0), sq_nonneg (x.1.ofLp 1)])
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)

private lemma unitCircle_norm_sub_sq_eq (x y : unitCircleSet) :
    ‖y.1 - x.1‖ ^ 2 =
      2 + 2 * (1 - x.1.ofLp 0) * y.1.ofLp 0 + 2 * (-y.1.ofLp 0) +
        2 * (1 - x.1.ofLp 1) * y.1.ofLp 1 + 2 * (-y.1.ofLp 1) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  have hx : (x.1.ofLp 0) ^ 2 + (x.1.ofLp 1) ^ 2 = 1 := x.2
  have hy : (y.1.ofLp 0) ^ 2 + (y.1.ofLp 1) ^ 2 = 1 := y.2
  linarith

/-- Pointwise Korovkin bound on any linear subspace `E ≤ C(S^1, ℝ)` containing `1, cos, sin`
without requiring lattice operations in `E` (nonnegative `f`). -/
private lemma exists_unitCircle_submodule_bound_nonneg
    {E : Submodule ℝ C(unitCircleSet, ℝ)}
    (h1 : (1 : C(unitCircleSet, ℝ)) ∈ E)
    (hcos : unitCircleCos ∈ E) (hsin : unitCircleSin ∈ E)
    {f : E} (hf0 : 0 ≤ (f : C(unitCircleSet, ℝ))) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : E → C(unitCircleSet, ℝ)}, IsSublinearOperator S → Monotone S →
        ∀ x : unitCircleSet,
          |S f x - f.1 x| ≤ α + C * (|S ⟨1, h1⟩ x - 1| +
            |S ⟨unitCircleCos, hcos⟩ x - unitCircleCos x| +
            |S ⟨-unitCircleCos, E.neg_mem hcos⟩ x - (-unitCircleCos x)| +
            |S ⟨unitCircleSin, hsin⟩ x - unitCircleSin x| +
            |S ⟨-unitCircleSin, E.neg_mem hsin⟩ x - (-unitCircleSin x)|) := by
  have hbdd : ∀ y : unitCircleSet, |f.1 y| ≤ ‖f.1‖ := fun y ↦ by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f.1 y
  obtain ⟨δ, hδpos, hquad⟩ :=
    exists_quad_bound_compact (K := Set.univ) isCompact_univ f.1.continuous hbdd hα
  let u1 : E := ⟨1, h1⟩
  let ucos : E := ⟨unitCircleCos, hcos⟩
  let uncos : E := ⟨-unitCircleCos, E.neg_mem hcos⟩
  let usin : E := ⟨unitCircleSin, hsin⟩
  let unsin : E := ⟨-unitCircleSin, E.neg_mem hsin⟩
  set C : ℝ := α + ‖f.1‖ + 4 * δ
  have hCpos : 0 < C := by have := norm_nonneg f.1; positivity
  refine ⟨C, hCpos, fun {S} hsub hmono x ↦ ?_⟩
  have hadd_apply : ∀ a b : E, S (a + b) x ≤ S a x + S b x := fun a b ↦ hsub.map_add_le a b x
  have hsmul_apply : ∀ {c : ℝ}, 0 ≤ c → ∀ a : E, S (c • a) x = c * S a x := fun hc a ↦ by
    rw [hsub.map_smul_of_nonneg hc a, ContinuousMap.smul_apply, smul_eq_mul]
  have hx0_abs : |x.1.ofLp 0| ≤ 1 := unitCircle_coord_abs_le_one x 0
  have hx1_abs : |x.1.ofLp 1| ≤ 1 := unitCircle_coord_abs_le_one x 1
  have hc0_nonneg : 0 ≤ 2 * (1 - x.1.ofLp 0) := by linarith [(abs_le.mp hx0_abs).2]
  have hc1_nonneg : 0 ≤ 2 * (1 - x.1.ofLp 1) := by linarith [(abs_le.mp hx1_abs).2]
  have hc0_le : 2 * (1 - x.1.ofLp 0) ≤ 4 := by linarith [(abs_le.mp hx0_abs).1]
  have hc1_le : 2 * (1 - x.1.ofLp 1) ≤ 4 := by linarith [(abs_le.mp hx1_abs).1]
  let qx : E := (2 : ℝ) • u1 + (2 * (1 - x.1.ofLp 0)) • ucos + (2 : ℝ) • uncos +
    (2 * (1 - x.1.ofLp 1)) • usin + (2 : ℝ) • unsin
  have hqx_eval : ∀ y : unitCircleSet, qx.1 y = ‖y.1 - x.1‖ ^ 2 := fun y ↦ by
    rw [unitCircle_norm_sub_sq_eq x y]
    simp only [qx, u1, ucos, uncos, usin, unsin, Submodule.coe_add, Submodule.coe_smul,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      ContinuousMap.neg_apply, unitCircleCos_apply, unitCircleSin_apply, smul_eq_mul, mul_one]
  have hfx0 : 0 ≤ f.1 x := hf0 x
  have hfxα0 : 0 ≤ f.1 x + α := by linarith
  have hupper_E : f ≤ (f.1 x + α) • u1 + δ • qx := fun y ↦ by
    change f.1 y ≤ ((f.1 x + α) • (1 : C(unitCircleSet, ℝ)) + δ • qx.1) y
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one, hqx_eval y]
    have hq := (abs_le.mp (hquad x (Set.mem_univ x) y)).2
    linarith
  have hlower_E : f.1 x • u1 ≤ f + (α • u1 + δ • qx) := fun y ↦ by
    change (f.1 x • (1 : C(unitCircleSet, ℝ))) y ≤
      (f.1 + (α • (1 : C(unitCircleSet, ℝ)) + δ • qx.1)) y
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one, hqx_eval y]
    have hq := (abs_le.mp (hquad x (Set.mem_univ x) y)).1
    linarith
  have hS_up : S f x - f.1 x * S u1 x ≤ α * S u1 x + δ * S qx x := by
    have h1' : S f x ≤ S ((f.1 x + α) • u1 + δ • qx) x := hmono hupper_E x
    have h2' : S ((f.1 x + α) • u1 + δ • qx) x ≤ (f.1 x + α) * S u1 x + δ * S qx x :=
      hsub.map_convex_le hfxα0 hδpos.le u1 qx x
    linarith
  have hS_low : f.1 x * S u1 x - S f x ≤ α * S u1 x + δ * S qx x := by
    have h0' : f.1 x * S u1 x = S (f.1 x • u1) x := (hsmul_apply hfx0 u1).symm
    have h1' : S (f.1 x • u1) x ≤ S (f + (α • u1 + δ • qx)) x := hmono hlower_E x
    have h2' : S (f + (α • u1 + δ • qx)) x ≤ S f x + S (α • u1 + δ • qx) x := hadd_apply _ _
    have h3' : S (α • u1 + δ • qx) x ≤ α * S u1 x + δ * S qx x :=
      hsub.map_convex_le hα.le hδpos.le u1 qx x
    linarith
  have habs_center : |S f x - f.1 x * S u1 x| ≤ α * S u1 x + δ * S qx x :=
    abs_le.mpr ⟨by linarith, hS_up⟩
  have hSqx_decomp : S qx x ≤
      2 * S u1 x + 2 * (1 - x.1.ofLp 0) * S ucos x + 2 * S uncos x +
        2 * (1 - x.1.ofLp 1) * S usin x + 2 * S unsin x := by
    have ha1 := hadd_apply
      ((2 : ℝ) • u1 + (2 * (1 - x.1.ofLp 0)) • ucos + (2 : ℝ) • uncos +
        (2 * (1 - x.1.ofLp 1)) • usin) ((2 : ℝ) • unsin)
    have ha2 := hadd_apply
      ((2 : ℝ) • u1 + (2 * (1 - x.1.ofLp 0)) • ucos + (2 : ℝ) • uncos)
      ((2 * (1 - x.1.ofLp 1)) • usin)
    have ha3 := hadd_apply
      ((2 : ℝ) • u1 + (2 * (1 - x.1.ofLp 0)) • ucos) ((2 : ℝ) • uncos)
    have ha4 := hadd_apply ((2 : ℝ) • u1) ((2 * (1 - x.1.ofLp 0)) • ucos)
    have hs1 := hsmul_apply (by norm_num : (0 : ℝ) ≤ 2) u1
    have hs2 := hsmul_apply hc0_nonneg ucos
    have hs3 := hsmul_apply (by norm_num : (0 : ℝ) ≤ 2) uncos
    have hs4 := hsmul_apply hc1_nonneg usin
    have hs5 := hsmul_apply (by norm_num : (0 : ℝ) ≤ 2) unsin
    dsimp only [qx]
    linarith
  have hzero_id : 2 * (1 : ℝ) + 2 * (1 - x.1.ofLp 0) * x.1.ofLp 0 + 2 * (-x.1.ofLp 0) +
      2 * (1 - x.1.ofLp 1) * x.1.ofLp 1 + 2 * (-x.1.ofLp 1) = 0 := by
    have hself := unitCircle_norm_sub_sq_eq x x
    rw [sub_self, norm_zero, zero_pow two_ne_zero] at hself
    linarith
  have hSqx_err : S qx x ≤ 4 * (|S u1 x - 1| + |S ucos x - unitCircleCos x| +
      |S uncos x - (-unitCircleCos x)| + |S usin x - unitCircleSin x| +
      |S unsin x - (-unitCircleSin x)|) := by
    have he1 : S u1 x - 1 ≤ |S u1 x - 1| := le_abs_self _
    have he2 : S ucos x - x.1.ofLp 0 ≤ |S ucos x - unitCircleCos x| := le_abs_self _
    have he3 : S uncos x - (-x.1.ofLp 0) ≤ |S uncos x - (-unitCircleCos x)| := le_abs_self _
    have he4 : S usin x - x.1.ofLp 1 ≤ |S usin x - unitCircleSin x| := le_abs_self _
    have he5 : S unsin x - (-x.1.ofLp 1) ≤ |S unsin x - (-unitCircleSin x)| := le_abs_self _
    have hm2 := mul_le_mul_of_nonneg_left he2 hc0_nonneg
    have hm4 := mul_le_mul_of_nonneg_left he4 hc1_nonneg
    have hm2' := mul_le_mul_of_nonneg_right hc0_le (abs_nonneg (S ucos x - unitCircleCos x))
    have hm4' := mul_le_mul_of_nonneg_right hc1_le (abs_nonneg (S usin x - unitCircleSin x))
    linarith [abs_nonneg (S u1 x - 1), abs_nonneg (S uncos x - (-unitCircleCos x)),
      abs_nonneg (S unsin x - (-unitCircleSin x))]
  have htri : |S f x - f.1 x| ≤ |S f x - f.1 x * S u1 x| + f.1 x * |S u1 x - 1| := by
    refine (abs_sub_le (S f x) (f.1 x * S u1 x) (f.1 x)).trans_eq ?_
    rw [show f.1 x * S u1 x - f.1 x = f.1 x * (S u1 x - 1) by ring, abs_mul, abs_of_nonneg hfx0]
  have hSu1_le : α * S u1 x ≤ α + α * |S u1 x - 1| := by
    have he1 : S u1 x - 1 ≤ |S u1 x - 1| := le_abs_self _
    nlinarith
  have hfx_le : f.1 x * |S u1 x - 1| ≤ ‖f.1‖ * |S u1 x - 1| :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hbdd x)) (abs_nonneg _)
  have hδ_mul := mul_le_mul_of_nonneg_left hSqx_err hδpos.le
  dsimp only [C]
  linarith [abs_nonneg (S ucos x - unitCircleCos x),
    abs_nonneg (S uncos x - (-unitCircleCos x)), abs_nonneg (S usin x - unitCircleSin x),
    abs_nonneg (S unsin x - (-unitCircleSin x)),
    mul_nonneg (add_nonneg hα.le (norm_nonneg f.1)) (abs_nonneg (S ucos x - unitCircleCos x)),
    mul_nonneg (add_nonneg hα.le (norm_nonneg f.1))
      (abs_nonneg (S uncos x - (-unitCircleCos x))),
    mul_nonneg (add_nonneg hα.le (norm_nonneg f.1)) (abs_nonneg (S usin x - unitCircleSin x)),
    mul_nonneg (add_nonneg hα.le (norm_nonneg f.1))
      (abs_nonneg (S unsin x - (-unitCircleSin x)))]

/-- Pointwise Korovkin bound on any linear subspace `E ≤ C(S^1, ℝ)` containing `1, cos, sin`
for weakly nonlinear monotone operators `S : E → C(S^1, ℝ)` and arbitrary `f : E`. -/
private lemma exists_unitCircle_submodule_bound
    {E : Submodule ℝ C(unitCircleSet, ℝ)}
    (h1 : (1 : C(unitCircleSet, ℝ)) ∈ E)
    (hcos : unitCircleCos ∈ E) (hsin : unitCircleSin ∈ E)
    (f : E) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : E → C(unitCircleSet, ℝ)}, IsWeaklyNonlinear (⟨1, h1⟩ : E) S → Monotone S →
        ∀ x : unitCircleSet,
          |S f x - f.1 x| ≤ α + C * (|S ⟨1, h1⟩ x - 1| +
            |S ⟨unitCircleCos, hcos⟩ x - unitCircleCos x| +
            |S ⟨-unitCircleCos, E.neg_mem hcos⟩ x - (-unitCircleCos x)| +
            |S ⟨unitCircleSin, hsin⟩ x - unitCircleSin x| +
            |S ⟨-unitCircleSin, E.neg_mem hsin⟩ x - (-unitCircleSin x)|) := by
  let u1 : E := ⟨1, h1⟩
  set M : ℝ := ‖f.1‖
  have hM0 : 0 ≤ M := norm_nonneg f.1
  let g : E := f + M • u1
  have hg0 : 0 ≤ (g : C(unitCircleSet, ℝ)) := fun x ↦ by
    change 0 ≤ f.1 x + M * 1
    have hle : |f.1 x| ≤ M := by
      simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f.1 x
    linarith [neg_abs_le (f.1 x)]
  obtain ⟨C₀, hC₀, hbound_g⟩ := exists_unitCircle_submodule_bound_nonneg h1 hcos hsin hg0 hα
  refine ⟨C₀ + M, by positivity, fun {S} hwn hmono x ↦ ?_⟩
  have htr : S g x = S f x + M * S u1 x := by
    have h := DFunLike.congr_fun (hwn.2 f M hM0) x
    simpa only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] using h
  have hdiff : S f x - f.1 x = (S g x - g.1 x) - M * (S u1 x - 1) := by
    change S f x - f.1 x = (S g x - (f.1 x + M * 1)) - M * (S u1 x - 1)
    linarith
  have htri : |S f x - f.1 x| ≤ |S g x - g.1 x| + M * |S u1 x - 1| := by
    rw [hdiff]
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_mul, abs_of_nonneg hM0]
  have hg_le := hbound_g hwn.1 hmono x
  have hRest_nonneg : 0 ≤ |S ⟨unitCircleCos, hcos⟩ x - unitCircleCos x| +
      |S ⟨-unitCircleCos, E.neg_mem hcos⟩ x - (-unitCircleCos x)| +
      |S ⟨unitCircleSin, hsin⟩ x - unitCircleSin x| +
      |S ⟨-unitCircleSin, E.neg_mem hsin⟩ x - (-unitCircleSin x)| := by positivity
  nlinarith

/-- **Trigonometric Korovkin theorem (`\label{thmtrig}`, almost-everywhere mode)**: let `E` be a
linear subspace (`Submodule ℝ C(unitCircleSet, ℝ)`) of continuous real-valued functions on `S^1`
containing `1, cos, sin`, and let `(T_n)` be a sequence of weakly nonlinear and monotone operators
carrying `E` into `C(S^1, ℝ)`. If `T_n(h) → h` almost everywhere with respect to `μ` for each of
the 5 test functions `h ∈ {1, ±cos, ±sin}`, then `T_n(f) → f` almost everywhere for every
`f ∈ E`. -/
theorem tendsto_ae_unitCircle_of_isWeaklyNonlinear_of_monotone
    {μ : Measure unitCircleSet}
    {E : Submodule ℝ C(unitCircleSet, ℝ)}
    (h1 : (1 : C(unitCircleSet, ℝ)) ∈ E)
    (hcos : unitCircleCos ∈ E)
    (hsin : unitCircleSin ∈ E)
    {T : ℕ → E → C(unitCircleSet, ℝ)}
    (hwnl : ∀ n, IsWeaklyNonlinear (⟨1, h1⟩ : E) (T n))
    (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : E, MemTrigKorovkinTestSet (h.1 : unitCircleSet → ℝ) →
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ T n h x) atTop (𝓝 (h.1 x)))
    (f : E) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ T n f x) atTop (𝓝 (f.1 x)) := by
  have ht1 := htest ⟨1, h1⟩ (Or.inl rfl)
  have htcos := htest ⟨unitCircleCos, hcos⟩ (Or.inr (Or.inl ⟨0, rfl⟩))
  have htncos := htest ⟨-unitCircleCos, E.neg_mem hcos⟩ (Or.inr (Or.inr ⟨0, rfl⟩))
  have htsin := htest ⟨unitCircleSin, hsin⟩ (Or.inr (Or.inl ⟨1, rfl⟩))
  have htnsin := htest ⟨-unitCircleSin, E.neg_mem hsin⟩ (Or.inr (Or.inr ⟨1, rfl⟩))
  filter_upwards [ht1, htcos, htncos, htsin, htnsin] with x hx1 hxcos hxncos hxsin hxnsin
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hCpos, hbound⟩ := exists_unitCircle_submodule_bound h1 hcos hsin f (half_pos hε)
  have herr : Tendsto (fun n ↦
      |T n ⟨1, h1⟩ x - 1| + |T n ⟨unitCircleCos, hcos⟩ x - unitCircleCos x| +
        |T n ⟨-unitCircleCos, E.neg_mem hcos⟩ x - (-unitCircleCos x)| +
        |T n ⟨unitCircleSin, hsin⟩ x - unitCircleSin x| +
        |T n ⟨-unitCircleSin, E.neg_mem hsin⟩ x - (-unitCircleSin x)|) atTop (𝓝 0) := by
    have z1 : Tendsto (fun n ↦ |T n ⟨1, h1⟩ x - 1|) atTop (𝓝 0) := by
      simpa only [ContinuousMap.one_apply, sub_self, abs_zero] using
        (hx1.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
    have z2 : Tendsto (fun n ↦ |T n ⟨unitCircleCos, hcos⟩ x - unitCircleCos x|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using
        (hxcos.sub (tendsto_const_nhds (x := unitCircleCos x))).abs
    have z3 : Tendsto (fun n ↦
        |T n ⟨-unitCircleCos, E.neg_mem hcos⟩ x - (-unitCircleCos x)|) atTop (𝓝 0) := by
      simpa only [ContinuousMap.neg_apply, sub_self, abs_zero] using
        (hxncos.sub (tendsto_const_nhds (x := -unitCircleCos x))).abs
    have z4 : Tendsto (fun n ↦ |T n ⟨unitCircleSin, hsin⟩ x - unitCircleSin x|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using
        (hxsin.sub (tendsto_const_nhds (x := unitCircleSin x))).abs
    have z5 : Tendsto (fun n ↦
        |T n ⟨-unitCircleSin, E.neg_mem hsin⟩ x - (-unitCircleSin x)|) atTop (𝓝 0) := by
      simpa only [ContinuousMap.neg_apply, sub_self, abs_zero] using
        (hxnsin.sub (tendsto_const_nhds (x := -unitCircleSin x))).abs
    simpa only [add_zero] using (((z1.add z2).add z3).add z4).add z5
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp herr (ε / (2 * C)) (div_pos hε (by positivity))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hsmall : |T n ⟨1, h1⟩ x - 1| + |T n ⟨unitCircleCos, hcos⟩ x - unitCircleCos x| +
      |T n ⟨-unitCircleCos, E.neg_mem hcos⟩ x - (-unitCircleCos x)| +
      |T n ⟨unitCircleSin, hsin⟩ x - unitCircleSin x| +
      |T n ⟨-unitCircleSin, E.neg_mem hsin⟩ x - (-unitCircleSin x)| < ε / (2 * C) := by
    have h := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hmul : C * (|T n ⟨1, h1⟩ x - 1| + |T n ⟨unitCircleCos, hcos⟩ x - unitCircleCos x| +
      |T n ⟨-unitCircleCos, E.neg_mem hcos⟩ x - (-unitCircleCos x)| +
      |T n ⟨unitCircleSin, hsin⟩ x - unitCircleSin x| +
      |T n ⟨-unitCircleSin, E.neg_mem hsin⟩ x - (-unitCircleSin x)|) < ε / 2 := by
    calc C * _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hsmall hCpos
      _ = ε / 2 := by field_simp [hCpos.ne']
  linarith [hbound (hwnl n) (hmono n) x]

/-- **Trigonometric Korovkin theorem (`\label{thmtrig}`, convergence-in-measure mode)**: let `E` be
a linear subspace (`Submodule ℝ C(unitCircleSet, ℝ)`) of `C(S^1, ℝ)` containing `1, cos, sin`, and
let `(T_n)` be a sequence of weakly nonlinear and monotone operators carrying `E` into `C(S^1, ℝ)`.
If `T_n(h) → h` in `μ`-measure for each `h ∈ {1, ±cos, ±sin}`, then `T_n(f) → f` in `μ`-measure
for every `f ∈ E`. -/
theorem tendstoInMeasure_unitCircle_of_isWeaklyNonlinear_of_monotone
    {μ : Measure unitCircleSet}
    {E : Submodule ℝ C(unitCircleSet, ℝ)}
    (h1 : (1 : C(unitCircleSet, ℝ)) ∈ E)
    (hcos : unitCircleCos ∈ E)
    (hsin : unitCircleSin ∈ E)
    {T : ℕ → E → C(unitCircleSet, ℝ)}
    (hwnl : ∀ n, IsWeaklyNonlinear (⟨1, h1⟩ : E) (T n))
    (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : E, MemTrigKorovkinTestSet (h.1 : unitCircleSet → ℝ) →
      TendstoInMeasure μ (fun n x ↦ T n h x) atTop h.1)
    (f : E) :
    TendstoInMeasure μ (fun n x ↦ T n f x) atTop f.1 := by
  have ht1 := tendstoInMeasure_real_iff.mp (htest ⟨1, h1⟩ (Or.inl rfl))
  have htcos := tendstoInMeasure_real_iff.mp
    (htest ⟨unitCircleCos, hcos⟩ (Or.inr (Or.inl ⟨0, rfl⟩)))
  have htncos := tendstoInMeasure_real_iff.mp
    (htest ⟨-unitCircleCos, E.neg_mem hcos⟩ (Or.inr (Or.inr ⟨0, rfl⟩)))
  have htsin := tendstoInMeasure_real_iff.mp
    (htest ⟨unitCircleSin, hsin⟩ (Or.inr (Or.inl ⟨1, rfl⟩)))
  have htnsin := tendstoInMeasure_real_iff.mp
    (htest ⟨-unitCircleSin, E.neg_mem hsin⟩ (Or.inr (Or.inr ⟨1, rfl⟩)))
  rw [tendstoInMeasure_real_iff]
  intro ε hε
  obtain ⟨C, hCpos, hbound⟩ := exists_unitCircle_submodule_bound h1 hcos hsin f (half_pos hε)
  set η : ℝ := ε / (10 * C)
  have hη : 0 < η := div_pos hε (by positivity)
  have hsum : Tendsto (fun n ↦
      μ {x | η ≤ |T n ⟨1, h1⟩ x - (1 : C(unitCircleSet, ℝ)) x|} +
      μ {x | η ≤ |T n ⟨unitCircleCos, hcos⟩ x - unitCircleCos x|} +
      μ {x | η ≤ |T n ⟨-unitCircleCos, E.neg_mem hcos⟩ x - (-unitCircleCos) x|} +
      μ {x | η ≤ |T n ⟨unitCircleSin, hsin⟩ x - unitCircleSin x|} +
      μ {x | η ≤ |T n ⟨-unitCircleSin, E.neg_mem hsin⟩ x - (-unitCircleSin) x|}) atTop (𝓝 0) := by
    simpa only [add_zero] using
      ((((ht1 η hη).add (htcos η hη)).add (htncos η hη)).add (htsin η hη)).add (htnsin η hη)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) fun n ↦ ?_
  have hsub_set : {x | ε ≤ |T n f x - f.1 x|} ⊆
      {x | η ≤ |T n ⟨1, h1⟩ x - (1 : C(unitCircleSet, ℝ)) x|} ∪
      {x | η ≤ |T n ⟨unitCircleCos, hcos⟩ x - unitCircleCos x|} ∪
      {x | η ≤ |T n ⟨-unitCircleCos, E.neg_mem hcos⟩ x - (-unitCircleCos) x|} ∪
      {x | η ≤ |T n ⟨unitCircleSin, hsin⟩ x - unitCircleSin x|} ∪
      {x | η ≤ |T n ⟨-unitCircleSin, E.neg_mem hsin⟩ x - (-unitCircleSin) x|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union, ContinuousMap.one_apply,
      ContinuousMap.neg_apply] at hx ⊢
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨⟨⟨h_1, h_2⟩, h_3⟩, h_4⟩, h_5⟩ := hnot
    have hsum_lt : |T n ⟨1, h1⟩ x - 1| + |T n ⟨unitCircleCos, hcos⟩ x - unitCircleCos x| +
        |T n ⟨-unitCircleCos, E.neg_mem hcos⟩ x - (-unitCircleCos x)| +
        |T n ⟨unitCircleSin, hsin⟩ x - unitCircleSin x| +
        |T n ⟨-unitCircleSin, E.neg_mem hsin⟩ x - (-unitCircleSin x)| < 5 * η := by linarith
    have hmul : C * (|T n ⟨1, h1⟩ x - 1| + |T n ⟨unitCircleCos, hcos⟩ x - unitCircleCos x| +
        |T n ⟨-unitCircleCos, E.neg_mem hcos⟩ x - (-unitCircleCos x)| +
        |T n ⟨unitCircleSin, hsin⟩ x - unitCircleSin x| +
        |T n ⟨-unitCircleSin, E.neg_mem hsin⟩ x - (-unitCircleSin x)|) < ε / 2 := by
      calc C * _ < C * (5 * η) := mul_lt_mul_of_pos_left hsum_lt hCpos
        _ = ε / 2 := by dsimp only [η]; field_simp [hCpos.ne']; ring
    linarith [hbound (hwnl n) (hmono n) x]
  refine (measure_mono hsub_set).trans ?_
  exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
      le_rfl)) le_rfl)

private lemma norm_continuousToLp_abs_le {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [CompactSpace α] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α} [IsFiniteMeasure μ]
    (d : C(α, ℝ)) :
    ‖ContinuousMap.toLp p μ ℝ |d|‖ ≤ ‖ContinuousMap.toLp p μ ℝ d‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℝ) μ |d|,
    ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℝ) μ d] with x hx1 hx2
  rw [hx1, hx2, ContinuousMap.abs_apply, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]

private lemma norm_continuousToLp_le_of_pointwise {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] [CompactSpace α] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : Measure α} [IsFiniteMeasure μ] {g rhs : C(α, ℝ)}
    (hle : ∀ x : α, |g x| ≤ rhs x) :
    ‖ContinuousMap.toLp p μ ℝ g‖ ≤ ‖ContinuousMap.toLp p μ ℝ rhs‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℝ) μ g,
    ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℝ) μ rhs] with x hxg hxr
  rw [hxg, hxr, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hle x).trans (le_abs_self (rhs x))

/-- **Trigonometric Korovkin theorem (`\label{thmtrig}`, `L^p`-mean mode)**: let `E` be a linear
subspace (`Submodule ℝ C(unitCircleSet, ℝ)`) of `C(S^1, ℝ)` containing `1, cos, sin`, let `μ` be
any finite Borel measure on `S^1`, let `1 ≤ p ≤ ∞`, and let `(T_n)` be a sequence of weakly
nonlinear and monotone operators carrying `E` into `C(S^1, ℝ)`. If `T_n(h) → h` in `L^p(μ)` for
each `h ∈ {1, ±cos, ±sin}`, then `T_n(f) → f` in `L^p(μ)` for every `f ∈ E` (with zero uniform
operator-norm boundedness assumption). -/
theorem tendsto_Lp_unitCircle_of_isWeaklyNonlinear_of_monotone
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : Measure unitCircleSet} [IsFiniteMeasure μ]
    {E : Submodule ℝ C(unitCircleSet, ℝ)}
    (h1 : (1 : C(unitCircleSet, ℝ)) ∈ E)
    (hcos : unitCircleCos ∈ E)
    (hsin : unitCircleSin ∈ E)
    {T : ℕ → E → C(unitCircleSet, ℝ)}
    (hwnl : ∀ n, IsWeaklyNonlinear (⟨1, h1⟩ : E) (T n))
    (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : E, MemTrigKorovkinTestSet (h.1 : unitCircleSet → ℝ) →
      Tendsto (fun n ↦ ContinuousMap.toLp p μ ℝ (T n h)) atTop
        (𝓝 (ContinuousMap.toLp p μ ℝ h.1)))
    (f : E) :
    Tendsto (fun n ↦ ContinuousMap.toLp p μ ℝ (T n f)) atTop
      (𝓝 (ContinuousMap.toLp p μ ℝ f.1)) := by
  let L : C(unitCircleSet, ℝ) →L[ℝ] Lp ℝ p μ := ContinuousMap.toLp p μ ℝ
  have ht1 := tendsto_iff_norm_sub_tendsto_zero.mp (htest ⟨1, h1⟩ (Or.inl rfl))
  have htcos := tendsto_iff_norm_sub_tendsto_zero.mp
    (htest ⟨unitCircleCos, hcos⟩ (Or.inr (Or.inl ⟨0, rfl⟩)))
  have htncos := tendsto_iff_norm_sub_tendsto_zero.mp
    (htest ⟨-unitCircleCos, E.neg_mem hcos⟩ (Or.inr (Or.inr ⟨0, rfl⟩)))
  have htsin := tendsto_iff_norm_sub_tendsto_zero.mp
    (htest ⟨unitCircleSin, hsin⟩ (Or.inr (Or.inl ⟨1, rfl⟩)))
  have htnsin := tendsto_iff_norm_sub_tendsto_zero.mp
    (htest ⟨-unitCircleSin, E.neg_mem hsin⟩ (Or.inr (Or.inr ⟨1, rfl⟩)))
  rw [Metric.tendsto_atTop]
  intro ε hε
  set α : ℝ := ε / (2 * (‖L 1‖ + 1))
  have hα : 0 < α := div_pos hε (by positivity)
  obtain ⟨C, hCpos, hbound⟩ := exists_unitCircle_submodule_bound h1 hcos hsin f hα
  have herr : Tendsto (fun n ↦
      ‖L (T n ⟨1, h1⟩) - L 1‖ + ‖L (T n ⟨unitCircleCos, hcos⟩) - L unitCircleCos‖ +
        ‖L (T n ⟨-unitCircleCos, E.neg_mem hcos⟩) - L (-unitCircleCos)‖ +
        ‖L (T n ⟨unitCircleSin, hsin⟩) - L unitCircleSin‖ +
        ‖L (T n ⟨-unitCircleSin, E.neg_mem hsin⟩) - L (-unitCircleSin)‖) atTop (𝓝 0) := by
    simpa only [add_zero] using ((((ht1.add htcos).add htncos).add htsin).add htnsin)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp herr (ε / (2 * C)) (div_pos hε (by positivity))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, ← map_sub]
  let e1 : C(unitCircleSet, ℝ) := T n ⟨1, h1⟩ - 1
  let e2 : C(unitCircleSet, ℝ) := T n ⟨unitCircleCos, hcos⟩ - unitCircleCos
  let e3 : C(unitCircleSet, ℝ) := T n ⟨-unitCircleCos, E.neg_mem hcos⟩ - (-unitCircleCos)
  let e4 : C(unitCircleSet, ℝ) := T n ⟨unitCircleSin, hsin⟩ - unitCircleSin
  let e5 : C(unitCircleSet, ℝ) := T n ⟨-unitCircleSin, E.neg_mem hsin⟩ - (-unitCircleSin)
  let rhs : C(unitCircleSet, ℝ) := α • 1 + C • (|e1| + |e2| + |e3| + |e4| + |e5|)
  have hpt : ∀ x : unitCircleSet, |(T n f - f.1) x| ≤ rhs x := fun x ↦ by
    simpa only [rhs, e1, e2, e3, e4, e5, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.neg_apply,
      ContinuousMap.abs_apply, smul_eq_mul, mul_one] using hbound (hwnl n) (hmono n) x
  have hnorm_rhs : ‖L rhs‖ ≤ α * ‖L 1‖ +
      C * (‖L e1‖ + ‖L e2‖ + ‖L e3‖ + ‖L e4‖ + ‖L e5‖) := by
    dsimp only [rhs]
    rw [map_add, map_smul, map_smul, map_add, map_add, map_add, map_add]
    have htri1 : ‖α • L 1 + C • (L |e1| + L |e2| + L |e3| + L |e4| + L |e5|)‖ ≤
        ‖α • L 1‖ + ‖C • (L |e1| + L |e2| + L |e3| + L |e4| + L |e5|)‖ := norm_add_le _ _
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hα, Real.norm_eq_abs,
      abs_of_pos hCpos] at htri1
    have htri5 : ‖L |e1| + L |e2| + L |e3| + L |e4| + L |e5|‖ ≤
        ‖L |e1|‖ + ‖L |e2|‖ + ‖L |e3|‖ + ‖L |e4|‖ + ‖L |e5|‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl))
        le_rfl)
    have habs_sum : ‖L |e1|‖ + ‖L |e2|‖ + ‖L |e3|‖ + ‖L |e4|‖ + ‖L |e5|‖ ≤
        ‖L e1‖ + ‖L e2‖ + ‖L e3‖ + ‖L e4‖ + ‖L e5‖ := by
      linarith [norm_continuousToLp_abs_le (p := p) (μ := μ) e1,
        norm_continuousToLp_abs_le (p := p) (μ := μ) e2,
        norm_continuousToLp_abs_le (p := p) (μ := μ) e3,
        norm_continuousToLp_abs_le (p := p) (μ := μ) e4,
        norm_continuousToLp_abs_le (p := p) (μ := μ) e5]
    exact htri1.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (htri5.trans habs_sum) hCpos.le))
  have hL_le : ‖L (T n f - f.1)‖ ≤ ‖L rhs‖ := norm_continuousToLp_le_of_pointwise hpt
  have hα_half : α * ‖L 1‖ < ε / 2 := by
    have hden : 0 < ‖L 1‖ + 1 := by positivity
    calc α * ‖L 1‖ < α * (‖L 1‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hα
      _ = ε / 2 := by dsimp only [α]; field_simp [hden.ne']
  have hsmall : ‖L e1‖ + ‖L e2‖ + ‖L e3‖ + ‖L e4‖ + ‖L e5‖ < ε / (2 * C) := by
    have h := hN₀ n hn
    simp only [e1, e2, e3, e4, e5, map_sub]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hC_half : C * (‖L e1‖ + ‖L e2‖ + ‖L e3‖ + ‖L e4‖ + ‖L e5‖) < ε / 2 := by
    calc C * _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hsmall hCpos
      _ = ε / 2 := by field_simp [hCpos.ne']
  linarith

/-! ### 2. Mixed Metric and Spherical Domains `X × S^1` -/

/-- Homeomorphism identifying the complex unit circle `Circle` with `unitCircleSet ⊆ ℝ^2`. -/
noncomputable def circleHomeomorphUnitCircle : Circle ≃ₜ unitCircleSet where
  toFun z := ⟨WithLp.toLp 2 ![(z : ℂ).re, (z : ℂ).im], by
    change (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1
    simpa only [Complex.normSq_apply, sq] using Circle.normSq_coe z⟩
  invFun u := ⟨((u.1.ofLp 0 : ℂ) + (u.1.ofLp 1 : ℂ) * Complex.I), by
    change ((u.1.ofLp 0 : ℂ) + (u.1.ofLp 1 : ℂ) * Complex.I) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_apply]
    have hre : ((u.1.ofLp 0 : ℂ) + (u.1.ofLp 1 : ℂ) * Complex.I).re = u.1.ofLp 0 := by simp
    have him : ((u.1.ofLp 0 : ℂ) + (u.1.ofLp 1 : ℂ) * Complex.I).im = u.1.ofLp 1 := by simp
    have hu : (u.1.ofLp 0) ^ 2 + (u.1.ofLp 1) ^ 2 = 1 := u.2
    rw [hre, him, show u.1.ofLp 0 * u.1.ofLp 0 + u.1.ofLp 1 * u.1.ofLp 1 = 1 by linarith,
      Real.sqrt_one]⟩
  left_inv z := Subtype.ext (Complex.ext (by simp) (by simp))
  right_inv u := Subtype.ext ((WithLp.ofLp_injective 2) (funext fun i ↦ by
    fin_cases i
    · change ((u.1.ofLp 0 : ℂ) + (u.1.ofLp 1 : ℂ) * Complex.I).re = u.1.ofLp 0; simp
    · change ((u.1.ofLp 0 : ℂ) + (u.1.ofLp 1 : ℂ) * Complex.I).im = u.1.ofLp 1; simp))
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · exact Complex.continuous_re.comp
        (continuous_subtype_val : Continuous (Subtype.val : Circle → ℂ))
    · exact Complex.continuous_im.comp
        (continuous_subtype_val : Continuous (Subtype.val : Circle → ℂ))
  continuous_invFun := by
    have hval : Continuous (Subtype.val : unitCircleSet → EuclideanSpace ℝ (Fin 2)) :=
      continuous_subtype_val
    have hc0 := Complex.continuous_ofReal.comp ((continuous_apply 0).comp
      ((PiLp.continuous_ofLp 2 _).comp hval))
    have hc1 := Complex.continuous_ofReal.comp ((continuous_apply 1).comp
      ((PiLp.continuous_ofLp 2 _).comp hval))
    exact Continuous.subtype_mk (hc0.add (hc1.mul continuous_const)) _

/-- Homeomorphism identifying `AddCircle (2 * π)` with `unitCircleSet`. -/
noncomputable def addCircleHomeomorphUnitCircle :
    AddCircle (2 * Real.pi) ≃ₜ unitCircleSet :=
  AddCircle.homeomorphCircle'.trans circleHomeomorphUnitCircle

@[simp]
lemma addCircleHomeomorphUnitCircle_coe (θ : ℝ) :
    addCircleHomeomorphUnitCircle (θ : AddCircle (2 * Real.pi)) = unitCircleParam θ :=
  Subtype.ext ((WithLp.ofLp_injective 2) (funext fun i ↦ by
    fin_cases i
    · change ((Circle.exp θ : Circle) : ℂ).re = Real.cos θ
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    · change ((Circle.exp θ : Circle) : ℂ).im = Real.sin θ
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]))

/-- Continuity of the angular parametrization `unitCircleParam : ℝ → S^1`. -/
theorem continuous_unitCircleParam : Continuous unitCircleParam := by
  rw [show unitCircleParam =
      addCircleHomeomorphUnitCircle ∘ (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) from
    funext fun θ ↦ (addCircleHomeomorphUnitCircle_coe θ).symm]
  exact addCircleHomeomorphUnitCircle.continuous.comp continuous_quotient_mk'

/-- Surjectivity of `unitCircleParam : ℝ → S^1`. -/
theorem surjective_unitCircleParam : Function.Surjective unitCircleParam := fun u ↦ by
  obtain ⟨q, hq⟩ := addCircleHomeomorphUnitCircle.surjective u
  induction q using QuotientAddGroup.induction_on with
  | H θ => exact ⟨θ, (addCircleHomeomorphUnitCircle_coe θ).symm.trans hq⟩

/-- `unitCircleParam : ℝ → S^1` is an open quotient map. -/
theorem isOpenQuotientMap_unitCircleParam : IsOpenQuotientMap unitCircleParam := by
  rw [show unitCircleParam =
      addCircleHomeomorphUnitCircle ∘ (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) from
    funext fun θ ↦ (addCircleHomeomorphUnitCircle_coe θ).symm]
  exact addCircleHomeomorphUnitCircle.isOpenQuotientMap.comp QuotientAddGroup.isOpenQuotientMap_mk

/-- Two angles determine the same point on `S^1` if and only if they differ by an integer multiple
of `2π`. -/
theorem unitCircleParam_eq_iff {θ₁ θ₂ : ℝ} :
    unitCircleParam θ₁ = unitCircleParam θ₂ ↔ ∃ k : ℤ, θ₂ = θ₁ + (k : ℝ) * (2 * Real.pi) := by
  rw [← addCircleHomeomorphUnitCircle_coe, ← addCircleHomeomorphUnitCircle_coe,
    addCircleHomeomorphUnitCircle.injective.eq_iff, QuotientAddGroup.eq,
    AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, h⟩ ↦ ⟨k, by linarith⟩⟩

/-- Order isomorphism identifying `C(X × S^1, ℝ)` with the space of continuous functions
`f : C(X × ℝ, ℝ)` that are `2π`-periodic in the second variable. -/
noncomputable def continuousProdUnitCircleOrderIso (X : Type*) [TopologicalSpace X] :
    C(X × unitCircleSet, ℝ) ≃o
      {f : C(X × ℝ, ℝ) // ∀ (x : X) (θ : ℝ), f (x, θ + 2 * Real.pi) = f (x, θ)} where
  toFun F := ⟨⟨fun (x, θ) ↦ F (x, unitCircleParam θ),
      F.continuous.comp (continuous_fst.prodMk (continuous_unitCircleParam.comp continuous_snd))⟩,
    fun x θ ↦ congrArg (fun u ↦ F (x, u)) (unitCircleParam_eq_iff.mpr ⟨-1, by push_cast; ring⟩)⟩
  invFun f :=
    ⟨fun (x, u) ↦ (Function.Periodic.lift (f := fun θ ↦ f.1 (x, θ)) (fun θ ↦ f.2 x θ))
        (addCircleHomeomorphUnitCircle.symm u), by
      rw [← (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_unitCircleParam).continuous_comp_iff]
      have hcomp : (fun (x, u) ↦
          (Function.Periodic.lift (f := fun θ ↦ f.1 (x, θ)) (fun θ ↦ f.2 x θ))
            (addCircleHomeomorphUnitCircle.symm u)) ∘
              Prod.map id unitCircleParam = f.1 := by
        ext ⟨x, θ⟩
        change (Function.Periodic.lift (f := fun t ↦ f.1 (x, t)) (fun t ↦ f.2 x t))
          (addCircleHomeomorphUnitCircle.symm (unitCircleParam θ)) = f.1 (x, θ)
        rw [← addCircleHomeomorphUnitCircle_coe θ, Homeomorph.symm_apply_apply]
        exact Function.Periodic.lift_coe _ θ
      rw [hcomp]; exact f.1.continuous⟩
  left_inv F := by
    ext ⟨x, u⟩; obtain ⟨θ, rfl⟩ := surjective_unitCircleParam u; dsimp
    rw [← addCircleHomeomorphUnitCircle_coe θ, Homeomorph.symm_apply_apply]
    exact (Function.Periodic.lift_coe _ θ).trans
      (congrArg (fun u ↦ F (x, u)) (addCircleHomeomorphUnitCircle_coe θ).symm)
  right_inv f := by
    ext ⟨x, θ⟩; dsimp
    rw [← addCircleHomeomorphUnitCircle_coe θ, Homeomorph.symm_apply_apply]
    exact Function.Periodic.lift_coe _ θ
  map_rel_iff' {F G} :=
    ⟨fun hle ⟨x, u⟩ ↦ by obtain ⟨θ, rfl⟩ := surjective_unitCircleParam u; exact hle (x, θ),
      fun hle ⟨x, θ⟩ ↦ hle (x, unitCircleParam θ)⟩

/-- The subspace `C_{2π}(X × ℝ)` of bounded continuous functions `f : X × ℝ →ᵇ ℝ` that are
`2π`-periodic in the angular variable (coinciding with all continuous `2π`-periodic functions on
`X × ℝ` when `X` is compact). -/
def twoPiPeriodicBCF (X : Type*) [TopologicalSpace X] : Submodule ℝ (X × ℝ →ᵇ ℝ) where
  carrier := {f : X × ℝ →ᵇ ℝ | ∀ (x : X) (θ : ℝ), f (x, θ + 2 * Real.pi) = f (x, θ)}
  zero_mem' _ _ := rfl
  add_mem' hf hg x θ := by simp [hf x θ, hg x θ]
  smul_mem' c _ hf x θ := by simp [hf x θ]

/-- Membership characterization for `twoPiPeriodicBCF`. -/
@[simp, grind =]
theorem mem_twoPiPeriodicBCF_iff {X : Type*} [TopologicalSpace X] {f : X × ℝ →ᵇ ℝ} :
    f ∈ twoPiPeriodicBCF X ↔ ∀ (x : X) (θ : ℝ), f (x, θ + 2 * Real.pi) = f (x, θ) := Iff.rfl

/-- `twoPiPeriodicBCF X` is closed in `X × ℝ →ᵇ ℝ` under the supremum norm, hence a Banach space. -/
theorem isClosed_twoPiPeriodicBCF (X : Type*) [TopologicalSpace X] :
    IsClosed (twoPiPeriodicBCF X : Set (X × ℝ →ᵇ ℝ)) := by
  have heq : (twoPiPeriodicBCF X : Set (X × ℝ →ᵇ ℝ)) =
      ⋂ (x : X) (θ : ℝ), {f : X × ℝ →ᵇ ℝ | f (x, θ + 2 * Real.pi) = f (x, θ)} := by
    ext f; simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]; rfl
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun θ ↦
    isClosed_eq (BoundedContinuousFunction.evalCLM ℝ (x, θ + 2 * Real.pi)).continuous
      (BoundedContinuousFunction.evalCLM ℝ (x, θ)).continuous

/-- **Banach-space / Banach-lattice isometric identification**: when `X` is
compact, `C(X × S^1, ℝ)` is linearly isometric (and order-isomorphic) to the Banach space
`C_{2π}(X × ℝ)` (`twoPiPeriodicBCF X`) of `2π`-periodic continuous functions on `X × ℝ` endowed
with the supremum norm. -/
noncomputable def continuousProdUnitCircleIsoPeriodicBCF (X : Type*) [TopologicalSpace X]
    [CompactSpace X] : C(X × unitCircleSet, ℝ) ≃ₗᵢ[ℝ] twoPiPeriodicBCF X where
  toFun F := ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : X × ℝ ↦ F (p.1, unitCircleParam p.2))
      (F.continuous.comp (continuous_fst.prodMk (continuous_unitCircleParam.comp continuous_snd)))
      ‖F‖ (fun p ↦ ContinuousMap.norm_coe_le_norm F (p.1, unitCircleParam p.2)),
    mem_twoPiPeriodicBCF_iff.mpr fun x θ ↦ by
      change F (x, unitCircleParam (θ + 2 * Real.pi)) = F (x, unitCircleParam θ)
      exact congrArg (fun u ↦ F (x, u))
        (unitCircleParam_eq_iff.mpr ⟨-1, by push_cast; ring⟩)⟩
  invFun f := (continuousProdUnitCircleOrderIso X).symm
    ⟨f.1.toContinuousMap, mem_twoPiPeriodicBCF_iff.mp f.2⟩
  map_add' _ _ := by ext ⟨_, _⟩; rfl
  map_smul' _ _ := by ext ⟨_, _⟩; rfl
  left_inv F := by
    refine (congrArg (continuousProdUnitCircleOrderIso X).symm ?_).trans
      ((continuousProdUnitCircleOrderIso X).symm_apply_apply F)
    exact Subtype.ext (ContinuousMap.ext fun ⟨_, _⟩ ↦ rfl)
  right_inv f := by
    ext ⟨x, θ⟩
    exact DFunLike.congr_fun
      (congrArg Subtype.val ((continuousProdUnitCircleOrderIso X).apply_symm_apply
        ⟨f.1.toContinuousMap, mem_twoPiPeriodicBCF_iff.mp f.2⟩)) (x, θ)
  norm_map' F := by
    set g : X × ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : X × ℝ ↦ F (p.1, unitCircleParam p.2))
      (F.continuous.comp (continuous_fst.prodMk (continuous_unitCircleParam.comp continuous_snd)))
      ‖F‖ (fun p ↦ ContinuousMap.norm_coe_le_norm F (p.1, unitCircleParam p.2))
    change ‖g‖ = ‖F‖
    refine le_antisymm
      (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg F) _) ?_
    rw [ContinuousMap.norm_le _ (norm_nonneg g)]
    rintro ⟨x, u⟩
    obtain ⟨θ, rfl⟩ := surjective_unitCircleParam u
    exact BoundedContinuousFunction.norm_coe_le_norm g (x, θ)

/-- Canonical embedding of `X × S^1` into `EuclideanSpace ℝ (Fin (N + 2))` for
`X ⊆ EuclideanSpace ℝ (Fin N)`. -/
def prodCircleSet {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) :
    Set (EuclideanSpace ℝ (Fin (N + 2))) :=
  {z | WithLp.toLp 2 (fun i : Fin N ↦ z.ofLp (Fin.castAdd 2 i)) ∈ X ∧
    WithLp.toLp 2 (fun j : Fin 2 ↦ z.ofLp (Fin.natAdd N j)) ∈ unitCircleSet}

/-- Homeomorphism identifying `X × S^1` with `prodCircleSet X ⊆ EuclideanSpace ℝ (Fin (N + 2))`. -/
def prodCircleHomeomorph {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) :
    X × unitCircleSet ≃ₜ prodCircleSet X where
  toFun p := ⟨WithLp.toLp 2 (Fin.append p.1.1.ofLp p.2.1.ofLp), by
    have h1 : WithLp.toLp 2 (fun i : Fin N ↦
        (WithLp.toLp 2 (Fin.append p.1.1.ofLp p.2.1.ofLp)).ofLp (Fin.castAdd 2 i)) = p.1.1 :=
      (WithLp.ofLp_injective 2) (funext fun i ↦ Fin.append_left p.1.1.ofLp p.2.1.ofLp i)
    have h2 : WithLp.toLp 2 (fun j : Fin 2 ↦
        (WithLp.toLp 2 (Fin.append p.1.1.ofLp p.2.1.ofLp)).ofLp (Fin.natAdd N j)) = p.2.1 :=
      (WithLp.ofLp_injective 2) (funext fun j ↦ Fin.append_right p.1.1.ofLp p.2.1.ofLp j)
    exact ⟨h1.symm ▸ p.1.2, h2.symm ▸ p.2.2⟩⟩
  invFun z := (⟨WithLp.toLp 2 (fun i : Fin N ↦ z.1.ofLp (Fin.castAdd 2 i)), z.2.1⟩,
    ⟨WithLp.toLp 2 (fun j : Fin 2 ↦ z.1.ofLp (Fin.natAdd N j)), z.2.2⟩)
  left_inv p :=
    Prod.ext
      (Subtype.ext ((WithLp.ofLp_injective 2)
        (funext fun i ↦ Fin.append_left p.1.1.ofLp p.2.1.ofLp i)))
      (Subtype.ext ((WithLp.ofLp_injective 2)
        (funext fun j ↦ Fin.append_right p.1.1.ofLp p.2.1.ofLp j)))
  right_inv z :=
    Subtype.ext ((WithLp.ofLp_injective 2) (funext fun k ↦
      Fin.addCases (motive := fun k ↦ Fin.append _ _ k = z.1.ofLp k)
        (fun i ↦ Fin.append_left _ _ i) (fun j ↦ Fin.append_right _ _ j) k))
  continuous_toFun := by
    have hcoord : ∀ k : Fin (N + 2),
        Continuous (fun p : X × unitCircleSet ↦ Fin.append p.1.1.ofLp p.2.1.ofLp k) :=
      Fin.addCases
        (motive := fun k ↦
          Continuous (fun p : X × unitCircleSet ↦ Fin.append p.1.1.ofLp p.2.1.ofLp k))
        (fun i ↦ by
          simp only [Fin.append_left]
          exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
            ((continuous_subtype_val : Continuous (Subtype.val : X → _)).comp continuous_fst)))
        (fun j ↦ by
          simp only [Fin.append_right]
          exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp
            ((continuous_subtype_val : Continuous (Subtype.val : unitCircleSet → _)).comp
              continuous_snd)))
    exact Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi hcoord)) _
  continuous_invFun := by
    have hval : Continuous (Subtype.val : prodCircleSet X → EuclideanSpace ℝ (Fin (N + 2))) :=
      continuous_subtype_val
    refine Continuous.prodMk ?_ ?_
    · exact Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        (continuous_apply (Fin.castAdd 2 i)).comp ((PiLp.continuous_ofLp 2 _).comp hval))) _
    · exact Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
        (continuous_apply (Fin.natAdd N j)).comp ((PiLp.continuous_ofLp 2 _).comp hval))) _

/-- If `X ⊆ EuclideanSpace ℝ (Fin N)` is compact, then `prodCircleSet X` is compact in
`EuclideanSpace ℝ (Fin (N + 2))`. -/
theorem isCompact_prodCircleSet {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} (hX : IsCompact X) :
    IsCompact (prodCircleSet X) := by
  have _ : CompactSpace X := isCompact_iff_compactSpace.mp hX
  have _ : CompactSpace (prodCircleSet X) := (prodCircleHomeomorph X).compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

/-- Compactness instance on `prodCircleSet X` when `X` is compact. -/
instance instCompactSpaceProdCircleSet {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))}
    [CompactSpace X] : CompactSpace (prodCircleSet X) :=
  (prodCircleHomeomorph X).compactSpace

/-- **Banach-space / Banach-lattice isometric identification on `prodCircleSet X`**: for compact
`X ⊆ EuclideanSpace ℝ (Fin N)`, `C(prodCircleSet X, ℝ)` is
linearly isometric to `twoPiPeriodicBCF X`. -/
noncomputable def continuousProdCircleSetIsoPeriodicBCF {N : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin N))) [CompactSpace X] :
    C(prodCircleSet X, ℝ) ≃ₗᵢ[ℝ] twoPiPeriodicBCF X :=
  let hFwd : C(X × unitCircleSet, prodCircleSet X) :=
    ⟨prodCircleHomeomorph X, (prodCircleHomeomorph X).continuous⟩
  let hInv : C(prodCircleSet X, X × unitCircleSet) :=
    ⟨(prodCircleHomeomorph X).symm, (prodCircleHomeomorph X).symm.continuous⟩
  { toLinearEquiv :=
      { toFun := fun F ↦ continuousProdUnitCircleIsoPeriodicBCF X (F.comp hFwd)
        invFun := fun f ↦ ((continuousProdUnitCircleIsoPeriodicBCF X).symm f).comp hInv
        map_add' := fun F G ↦ map_add (continuousProdUnitCircleIsoPeriodicBCF X)
          (F.comp hFwd) (G.comp hFwd)
        map_smul' := fun c F ↦ map_smul (continuousProdUnitCircleIsoPeriodicBCF X) c (F.comp hFwd)
        left_inv := fun F ↦ by
          dsimp only
          rw [LinearIsometryEquiv.symm_apply_apply]
          ext z; exact congrArg F ((prodCircleHomeomorph X).right_inv z)
        right_inv := fun f ↦ by
          dsimp only
          have hcomp : (((continuousProdUnitCircleIsoPeriodicBCF X).symm f).comp hInv).comp hFwd =
              (continuousProdUnitCircleIsoPeriodicBCF X).symm f := by
            ext p; exact congrArg ((continuousProdUnitCircleIsoPeriodicBCF X).symm f)
              ((prodCircleHomeomorph X).left_inv p)
          rw [hcomp, LinearIsometryEquiv.apply_symm_apply] }
    norm_map' := fun F ↦ by
      change ‖continuousProdUnitCircleIsoPeriodicBCF X (F.comp hFwd)‖ = ‖F‖
      rw [LinearIsometryEquiv.norm_map]
      refine le_antisymm ?_ ?_
      · rw [ContinuousMap.norm_le _ (norm_nonneg F)]
        exact fun p ↦ ContinuousMap.norm_coe_le_norm F (prodCircleHomeomorph X p)
      · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
        intro z
        simpa [hFwd, Homeomorph.apply_symm_apply] using ContinuousMap.norm_coe_le_norm
          (F.comp hFwd) ((prodCircleHomeomorph X).symm z) }

/-- On `prodCircleSet X`, the sum of all `N + 2` squared coordinates decomposes as
`(∑_{k < N} pr_k^2) + 1`. -/
theorem sumSqNorm_prodCircleSet {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N))) :
    EuclideanSpace.sumSqNorm (prodCircleSet X) =
      (fun z : prodCircleSet X ↦
        ∑ i : Fin N, (EuclideanSpace.coordProj (prodCircleSet X) (Fin.castAdd 2 i) z) ^ 2) + 1 := by
  ext z
  simp only [EuclideanSpace.sumSqNorm_apply, EuclideanSpace.coordProj_apply, Pi.add_apply,
    Pi.one_apply, Fin.sum_univ_add, Fin.sum_univ_two]
  have hcirc : (z.1.ofLp (Fin.natAdd N 0)) ^ 2 + (z.1.ofLp (Fin.natAdd N 1)) ^ 2 = 1 := z.2.2
  linarith

/-- **Product test family on `X × S^1`**:
the family of product test functions `u(x) * v(φ)` on `prodCircleSet X` where
`u ∈ {1, ±pr_1, …, ±pr_N, ∑_{k=1}^N pr_k^2}` and `v ∈ {1, ±cos, ±sin}`. -/
def MemProdCircleTestSet {N : ℕ} (X : Set (EuclideanSpace ℝ (Fin N)))
    (h : prodCircleSet X → ℝ) : Prop :=
  ∃ (u v : prodCircleSet X → ℝ),
    (u = 1 ∨ (∃ i : Fin N, u = EuclideanSpace.coordProj (prodCircleSet X) (Fin.castAdd 2 i)) ∨
      (∃ i : Fin N, u = -EuclideanSpace.coordProj (prodCircleSet X) (Fin.castAdd 2 i)) ∨
      u = fun z ↦ ∑ i : Fin N,
        (EuclideanSpace.coordProj (prodCircleSet X) (Fin.castAdd 2 i) z) ^ 2) ∧
    (v = 1 ∨ (∃ j : Fin 2, v = EuclideanSpace.coordProj (prodCircleSet X) (Fin.natAdd N j)) ∨
      (∃ j : Fin 2, v = -EuclideanSpace.coordProj (prodCircleSet X) (Fin.natAdd N j))) ∧
    h = u * v

/-- Every standard Euclidean Korovkin test function on `prodCircleSet X` (except
`sumSqNorm = u_quad + 1`) lies directly in `MemProdCircleTestSet X`, while `sumSqNorm` is the
sum of two elements of `MemProdCircleTestSet X` (`u_quad * 1 + 1 * 1`). -/
theorem memKorovkinTestSet_prodCircleSet_decomposition {N : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin N))) {h : prodCircleSet X → ℝ}
    (hh : EuclideanSpace.MemKorovkinTestSet (prodCircleSet X) h) :
    MemProdCircleTestSet X h ∨
      h = (fun z : prodCircleSet X ↦
        ∑ i : Fin N, (EuclideanSpace.coordProj (prodCircleSet X) (Fin.castAdd 2 i) z) ^ 2) + 1 := by
  rcases hh with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
  · exact Or.inl ⟨1, 1, Or.inl rfl, Or.inl rfl, (mul_one _).symm⟩
  · refine Fin.addCases (fun i ↦ Or.inl ⟨_, 1, Or.inr (Or.inl ⟨i, rfl⟩), Or.inl rfl,
        (mul_one _).symm⟩)
      (fun j ↦ Or.inl ⟨1, _, Or.inl rfl, Or.inr (Or.inl ⟨j, rfl⟩), (one_mul _).symm⟩) k
  · refine Fin.addCases (fun i ↦ Or.inl ⟨_, 1, Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)), Or.inl rfl,
        (mul_one _).symm⟩)
      (fun j ↦ Or.inl ⟨1, _, Or.inl rfl, Or.inr (Or.inr ⟨j, rfl⟩), (one_mul _).symm⟩) k
  · exact Or.inr (sumSqNorm_prodCircleSet X)

/-- **Mixed metric-spherical Korovkin theorem (`\label{exPopa}`, almost-everywhere mode)**:
for weakly nonlinear and monotone operators `T_n` on a sublattice `E` of functions on
`prodCircleSet X` containing the product test family `u(x) v(φ)`, convergence `T_n(u v) → u v`
a.e. for all product test functions implies `T_n(f) → f` a.e. for all bounded a.e.-continuous
`f ∈ E`. -/
theorem tendsto_ae_prodCircle_of_isWeaklyNonlinear_of_monotone
    {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} [MeasurableSpace (prodCircleSet X)]
    {μ : Measure (prodCircleSet X)} {E : VectorSublattice (prodCircleSet X → ℝ)}
    (h1 : (1 : prodCircleSet X → ℝ) ∈ E)
    (hpr : ∀ k : Fin (N + 2), EuclideanSpace.coordProj (prodCircleSet X) k ∈ E)
    (hquadX : (fun z : prodCircleSet X ↦
      ∑ i : Fin N, (EuclideanSpace.coordProj (prodCircleSet X) (Fin.castAdd 2 i) z) ^ 2) ∈ E)
    {T : ℕ → E → E} (hwnl : ∀ n, IsWeaklyNonlinear (⟨1, h1⟩ : E) (T n))
    (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : E, MemProdCircleTestSet X h.1 →
      ∀ᵐ z ∂μ, Tendsto (fun n ↦ (T n h).1 z) atTop (𝓝 (h.1 z)))
    {f : E} (hf : Function.IsBoundedAEContinuous μ f.1) :
    ∀ᵐ z ∂μ, Tendsto (fun n ↦ (T n f).1 z) atTop (𝓝 (f.1 z)) := by
  have hsq : EuclideanSpace.sumSqNorm (prodCircleSet X) ∈ E := by
    rw [sumSqNorm_prodCircleSet]; exact E.add_mem hquadX h1
  refine tendsto_ae_of_isWeaklyNonlinear_of_monotone h1 hpr hsq hwnl hmono (fun h hh ↦ ?_) hf
  rcases memKorovkinTestSet_prodCircleSet_decomposition X hh with hprod | hsum
  · exact htest h hprod
  · have hq_prod : MemProdCircleTestSet X (fun z : prodCircleSet X ↦
        ∑ i : Fin N, (EuclideanSpace.coordProj (prodCircleSet X) (Fin.castAdd 2 i) z) ^ 2) :=
      ⟨_, 1, Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl, (mul_one _).symm⟩
    have h1_prod : MemProdCircleTestSet X (1 : prodCircleSet X → ℝ) :=
      ⟨1, 1, Or.inl rfl, Or.inl rfl, (mul_one _).symm⟩
    have heq_sub : h = ⟨_, hquadX⟩ + (1 : ℝ) • ⟨1, h1⟩ := Subtype.ext (by
      dsimp; rw [one_smul]; exact hsum)
    filter_upwards [htest ⟨_, hquadX⟩ hq_prod, htest ⟨1, h1⟩ h1_prod] with z hqz h1z
    have hTn : ∀ n, (T n h).1 z = (T n ⟨_, hquadX⟩).1 z + (T n ⟨1, h1⟩).1 z := fun n ↦ by
      rw [heq_sub, (hwnl n).2 ⟨_, hquadX⟩ 1 zero_le_one, one_smul]; rfl
    simp_rw [hTn, hsum, Pi.add_apply, Pi.one_apply]
    exact hqz.add h1z

/-- **Mixed metric-spherical Korovkin theorem (`\label{exPopa}`, convergence-in-measure mode)**:
for compact `X ⊆ EuclideanSpace ℝ (Fin N)` and any sequence `(T_n)` of weakly nonlinear and
monotone operators `C(prodCircleSet X, ℝ) → C(prodCircleSet X, ℝ)`, convergence `T_n(u v) → u v`
in `μ`-measure on `MemProdCircleTestSet X` implies `T_n(f) → f` in `μ`-measure for every
`f ∈ C(prodCircleSet X, ℝ)`. -/
theorem tendstoInMeasure_prodCircle_of_isWeaklyNonlinear_of_monotone
    {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace X]
    {μ : Measure (prodCircleSet X)}
    {T : ℕ → C(prodCircleSet X, ℝ) → C(prodCircleSet X, ℝ)}
    (hwnl : ∀ n, IsWeaklyNonlinear (1 : C(prodCircleSet X, ℝ)) (T n))
    (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : C(prodCircleSet X, ℝ), MemProdCircleTestSet X h →
      TendstoInMeasure μ (fun n z ↦ T n h z) atTop h)
    (f : C(prodCircleSet X, ℝ)) :
    TendstoInMeasure μ (fun n z ↦ T n f z) atTop f := by
  refine tendstoInMeasure_of_isWeaklyNonlinear_of_monotone hwnl hmono (fun h hh ↦ ?_) f
  rcases memKorovkinTestSet_prodCircleSet_decomposition X hh with hprod | hsum
  · exact htest h hprod
  · let uq : C(prodCircleSet X, ℝ) :=
      ⟨fun z ↦ ∑ i : Fin N, (z.1.ofLp (Fin.castAdd 2 i)) ^ 2, by fun_prop⟩
    have hq_prod : MemProdCircleTestSet X uq :=
      ⟨uq, 1, Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl, (mul_one _).symm⟩
    have h1_prod : MemProdCircleTestSet X (1 : C(prodCircleSet X, ℝ)) :=
      ⟨1, 1, Or.inl rfl, Or.inl rfl, (mul_one _).symm⟩
    have heq_h : h = uq + (1 : ℝ) • (1 : C(prodCircleSet X, ℝ)) := by
      ext z
      have hz := congrFun hsum z
      simp only [Pi.add_apply, Pi.one_apply, EuclideanSpace.coordProj_apply] at hz
      simpa only [uq, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        ContinuousMap.coe_mk, smul_eq_mul, mul_one] using hz
    have hsum_meas : TendstoInMeasure μ
        (fun n z ↦ T n uq z + T n (1 : C(prodCircleSet X, ℝ)) z) atTop
        (fun z ↦ uq z + (1 : C(prodCircleSet X, ℝ)) z) := by
      rw [tendstoInMeasure_real_iff]
      intro ε hε
      have hadd := (tendstoInMeasure_real_iff.mp (htest uq hq_prod) (ε / 2) (half_pos hε)).add
        (tendstoInMeasure_real_iff.mp (htest 1 h1_prod) (ε / 2) (half_pos hε))
      rw [add_zero] at hadd
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
        (fun _ ↦ bot_le) fun n ↦ (measure_mono fun z hz ↦ ?_).trans (measure_union_le _ _)
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hz ⊢
      by_contra hnot; push Not at hnot
      have htri := abs_add_le (T n uq z - uq z) (T n 1 z - (1 : C(prodCircleSet X, ℝ)) z)
      rw [show (T n uq z - uq z) + (T n 1 z - (1 : C(prodCircleSet X, ℝ)) z) =
        T n uq z + T n 1 z - (uq z + (1 : C(prodCircleSet X, ℝ)) z) by ring] at htri
      linarith
    refine hsum_meas.congr (fun n ↦ Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun z ↦ ?_)
    · dsimp
      have htr := DFunLike.congr_fun ((hwnl n).2 uq 1 zero_le_one) z
      rw [one_smul, one_smul, ContinuousMap.add_apply] at htr
      rw [heq_h, one_smul, htr]
    · simp only [heq_h, ContinuousMap.add_apply, one_smul]

private lemma tendsto_Lp_continuous_of_isSublinear_of_monotone
    {M : ℕ} {Y : Set (EuclideanSpace ℝ (Fin M))} [CompactSpace Y]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure Y} [IsFiniteMeasure μ]
    {T : ℕ → C(Y, ℝ) → C(Y, ℝ)}
    (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : C(Y, ℝ), EuclideanSpace.MemKorovkinTestSet Y h →
      Tendsto (fun n ↦ ContinuousMap.toLp p μ ℝ (T n h)) atTop
        (𝓝 (ContinuousMap.toLp p μ ℝ h)))
    {f : C(Y, ℝ)} (hf0 : 0 ≤ f) :
    Tendsto (fun n ↦ ContinuousMap.toLp p μ ℝ (T n f)) atTop
      (𝓝 (ContinuousMap.toLp p μ ℝ f)) := by
  let L : C(Y, ℝ) →L[ℝ] Lp ℝ p μ := ContinuousMap.toLp p μ ℝ
  let u1 : C(Y, ℝ) := 1
  let upr : Fin M → C(Y, ℝ) := fun k ↦
    ⟨EuclideanSpace.coordProj Y k, EuclideanSpace.continuous_coordProj Y k⟩
  let unpr : Fin M → C(Y, ℝ) := fun k ↦ -upr k
  let usq : C(Y, ℝ) := ⟨EuclideanSpace.sumSqNorm Y, EuclideanSpace.continuous_sumSqNorm Y⟩
  have ht1 := tendsto_iff_norm_sub_tendsto_zero.mp (htest u1 (Or.inl rfl))
  have htpr : ∀ k : Fin M, Tendsto (fun n ↦ ‖L (T n (upr k)) - L (upr k)‖) atTop (𝓝 0) :=
    fun k ↦ tendsto_iff_norm_sub_tendsto_zero.mp (htest (upr k) (Or.inr (Or.inl ⟨k, rfl⟩)))
  have htnpr : ∀ k : Fin M, Tendsto (fun n ↦ ‖L (T n (unpr k)) - L (unpr k)‖) atTop (𝓝 0) :=
    fun k ↦ tendsto_iff_norm_sub_tendsto_zero.mp
      (htest (unpr k) (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))))
  have htsq := tendsto_iff_norm_sub_tendsto_zero.mp (htest usq (Or.inr (Or.inr (Or.inr rfl))))
  obtain ⟨C₀, hC₀⟩ := (isCompact_univ.image (continuous_subtype_val : Continuous (Subtype.val : Y →
    EuclideanSpace ℝ (Fin M)))).isBounded.subset_closedBall 0
  set R : ℝ := max C₀ 0
  have hR0 : 0 ≤ R := le_max_right C₀ 0
  have hR : ∀ z : Y, ‖z.1‖ ≤ R := fun z ↦ by
    have hmem : z.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) C₀ :=
      hC₀ ⟨z, Set.mem_univ z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left C₀ 0)
  have hcoord : ∀ (z : Y) (k : Fin M), |EuclideanSpace.coordProj Y k z| ≤ R := fun z k ↦
    (show |z.1.ofLp k| ≤ ‖z.1‖ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 k).trans (hR z)
  have hbdd : ∀ z : Y, |f z| ≤ ‖f‖ := fun z ↦ by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f z
  rw [Metric.tendsto_atTop]
  intro ε hε
  set α : ℝ := ε / (2 * (‖L 1‖ + 1))
  have hα : 0 < α := div_pos hε (by positivity)
  obtain ⟨δ, hδpos, hquad⟩ := exists_quad_bound_compact isCompact_univ f.continuous hbdd hα
  let E_err : ℕ → ℝ := fun n ↦
    (α + ‖f‖ + δ * R ^ 2) * ‖L (T n u1) - L u1‖ + δ * ‖L (T n usq) - L usq‖ +
      (4 * δ * R) * (∑ k : Fin M, ‖L (T n (upr k)) - L (upr k)‖) +
      (2 * δ * R) * (∑ k : Fin M, ‖L (T n (unpr k)) - L (unpr k)‖)
  have hE_lim : Tendsto E_err atTop (𝓝 0) := by
    have hs1 : Tendsto (fun n ↦ ∑ k : Fin M, ‖L (T n (upr k)) - L (upr k)‖) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun k _ ↦ htpr k
    have hs2 : Tendsto (fun n ↦ ∑ k : Fin M, ‖L (T n (unpr k)) - L (unpr k)‖) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun k _ ↦ htnpr k
    simpa only [E_err, mul_zero, add_zero] using
      ((((ht1.const_mul _).add (htsq.const_mul _)).add (hs1.const_mul _)).add (hs2.const_mul _))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hE_lim (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, ← map_sub]
  let rhs : C(Y, ℝ) := α • u1 + (α + ‖f‖ + δ * R ^ 2) • |T n u1 - u1| + δ • |T n usq - usq| +
    (4 * δ * R) • (∑ k : Fin M, |T n (upr k) - upr k|) +
    (2 * δ * R) • (∑ k : Fin M, |T n (unpr k) - unpr k|)
  have hpt : ∀ z : Y, |(T n f - f) z| ≤ rhs z := fun z ↦ by
    have hadd_apply : ∀ a b : C(Y, ℝ), T n (a + b) z ≤ T n a z + T n b z :=
      fun a b ↦ (hsub n).map_add_le a b z
    have hsum_apply : ∀ g : Fin M → C(Y, ℝ),
        T n (∑ k : Fin M, g k) z ≤ ∑ k : Fin M, T n (g k) z := fun g ↦ by
      have hs : T n (∑ k : Fin M, g k) z ≤ (∑ k : Fin M, T n (g k)) z :=
        (hsub n).sum_le Finset.univ g z
      simpa only [ContinuousMap.coe_sum, Finset.sum_apply] using hs
    have hfz0 : 0 ≤ f z := hf0 z
    have htri := abs_sub_le (T n f z) (T n (f z • u1) z) (f z)
    have hlip : |T n f z - T n (f z • u1) z| ≤ T n |f - f z • u1| z :=
      (hsub n).abs_sub_le_of_monotone (hmono n) f (f z • u1) z
    have hhom : |T n (f z • u1) z - f z| = f z * |T n u1 z - 1| := by
      rw [(hsub n).map_smul_of_nonneg hfz0 u1, ContinuousMap.smul_apply, smul_eq_mul,
        show f z * T n u1 z - f z = f z * (T n u1 z - 1) by ring, abs_mul, abs_of_nonneg hfz0]
    let gcomb : C(Y, ℝ) := usq +
      (2 : ℝ) • (∑ k : Fin M, (R - EuclideanSpace.coordProj Y k z) • upr k) +
      (2 * R) • (∑ k : Fin M, unpr k) + ‖z.1‖ ^ 2 • u1
    have hdom : |f - f z • u1| ≤ α • u1 + δ • gcomb := fun y ↦ by
      change |f y - f z * 1| ≤ (α • u1 + δ • gcomb) y
      rw [mul_one]
      refine (hquad z (Set.mem_univ z) y).trans_eq ?_
      rw [EuclideanSpace.norm_sub_sq_eq_test_combination y z R]
      simp only [gcomb, u1, upr, unpr, usq, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.one_apply, ContinuousMap.neg_apply,
        ContinuousMap.coe_mk, smul_eq_mul, mul_one, Pi.one_apply]
    have h1' : T n |f - f z • u1| z ≤ α * T n u1 z + δ * T n gcomb z :=
      (hmono n hdom z).trans ((hsub n).map_convex_le hα.le hδpos.le u1 gcomb z)
    have hg_le : T n gcomb z ≤ T n usq z +
        2 * (∑ k : Fin M, (R - EuclideanSpace.coordProj Y k z) * T n (upr k) z) +
        (2 * R) * (∑ k : Fin M, T n (unpr k) z) + ‖z.1‖ ^ 2 * T n u1 z := by
      have ha1 := hadd_apply
        (usq + (2 : ℝ) • (∑ k : Fin M, (R - EuclideanSpace.coordProj Y k z) • upr k) +
          (2 * R) • (∑ k : Fin M, unpr k)) (‖z.1‖ ^ 2 • u1)
      have ha2 := hadd_apply
        (usq + (2 : ℝ) • (∑ k : Fin M, (R - EuclideanSpace.coordProj Y k z) • upr k))
        ((2 * R) • (∑ k : Fin M, unpr k))
      have ha3 := hadd_apply usq
        ((2 : ℝ) • (∑ k : Fin M, (R - EuclideanSpace.coordProj Y k z) • upr k))
      have hs1 : T n ((2 : ℝ) • (∑ k : Fin M, (R - EuclideanSpace.coordProj Y k z) • upr k)) z ≤
          2 * ∑ k : Fin M, (R - EuclideanSpace.coordProj Y k z) * T n (upr k) z := by
        rw [(hsub n).map_smul_of_nonneg (by norm_num), ContinuousMap.smul_apply, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left
          ((hsum_apply fun k ↦ (R - EuclideanSpace.coordProj Y k z) • upr k).trans_eq ?_)
          (by norm_num)
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hRk : 0 ≤ R - EuclideanSpace.coordProj Y k z :=
          sub_nonneg.mpr ((le_abs_self _).trans (hcoord z k))
        rw [(hsub n).map_smul_of_nonneg hRk (upr k), ContinuousMap.smul_apply, smul_eq_mul]
      have hs2 : T n ((2 * R) • (∑ k : Fin M, unpr k)) z ≤
          (2 * R) * ∑ k : Fin M, T n (unpr k) z := by
        rw [(hsub n).map_smul_of_nonneg (by positivity), ContinuousMap.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hsum_apply unpr) (by positivity)
      have hs3 : T n (‖z.1‖ ^ 2 • u1) z = ‖z.1‖ ^ 2 * T n u1 z := by
        rw [(hsub n).map_smul_of_nonneg (sq_nonneg _), ContinuousMap.smul_apply, smul_eq_mul]
      linarith
    have hzero := EuclideanSpace.norm_sub_sq_eq_test_combination z z R
    rw [sub_self, norm_zero, zero_pow two_ne_zero] at hzero
    have hsum1_err : 2 * (∑ k : Fin M, (R - EuclideanSpace.coordProj Y k z) * T n (upr k) z -
        ∑ k : Fin M, (R - EuclideanSpace.coordProj Y k z) * EuclideanSpace.coordProj Y k z) ≤
        4 * R * ∑ k : Fin M, |T n (upr k) z - upr k z| := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hRk0 : 0 ≤ R - EuclideanSpace.coordProj Y k z :=
        sub_nonneg.mpr ((le_abs_self _).trans (hcoord z k))
      have hRk2 : R - EuclideanSpace.coordProj Y k z ≤ 2 * R := by
        linarith [(abs_le.mp (hcoord z k)).1]
      calc
        2 * ((R - EuclideanSpace.coordProj Y k z) * T n (upr k) z -
            (R - EuclideanSpace.coordProj Y k z) * EuclideanSpace.coordProj Y k z)
          = 2 * (R - EuclideanSpace.coordProj Y k z) * (T n (upr k) z - upr k z) := by
            change _ = 2 * (R - EuclideanSpace.coordProj Y k z) *
              (T n (upr k) z - EuclideanSpace.coordProj Y k z); ring
        _ ≤ 2 * (R - EuclideanSpace.coordProj Y k z) * |T n (upr k) z - upr k z| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ 4 * R * |T n (upr k) z - upr k z| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hsum2_err : (2 * R) * (∑ k : Fin M, T n (unpr k) z -
        ∑ k : Fin M, (-EuclideanSpace.coordProj Y k z)) ≤
        (2 * R) * ∑ k : Fin M, |T n (unpr k) z - unpr k z| := by
      rw [← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ le_abs_self _) (by positivity)
    have hnorm_sq_le : ‖z.1‖ ^ 2 * |T n u1 z - 1| ≤ R ^ 2 * |T n u1 z - 1| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hR z) 2) (abs_nonneg _)
    have hQ_err : T n gcomb z ≤ |T n usq z - usq z| +
        4 * R * (∑ k : Fin M, |T n (upr k) z - upr k z|) +
        2 * R * (∑ k : Fin M, |T n (unpr k) z - unpr k z|) +
        R ^ 2 * |T n u1 z - 1| := by
      have husq_le : T n usq z - EuclideanSpace.sumSqNorm Y z ≤ |T n usq z - usq z| :=
        le_abs_self _
      have hu1_le : ‖z.1‖ ^ 2 * (T n u1 z - 1) ≤ ‖z.1‖ ^ 2 * |T n u1 z - 1| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      simp only [Pi.one_apply, mul_one] at hzero
      linarith
    have hfz_le : f z * |T n u1 z - 1| ≤ ‖f‖ * |T n u1 z - 1| :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hbdd z)) (abs_nonneg _)
    have hαu1 : α * T n u1 z ≤ α + α * |T n u1 z - 1| := by
      have he : T n u1 z - 1 ≤ |T n u1 z - 1| := le_abs_self _; nlinarith
    change |T n f z - f z| ≤ _
    simp only [rhs, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, ContinuousMap.abs_apply, ContinuousMap.sub_apply, smul_eq_mul]
    have hu1_one : u1 z = 1 := rfl
    rw [hu1_one, mul_one]
    linarith [mul_le_mul_of_nonneg_left hQ_err hδpos.le]
  have hL_le : ‖L (T n f - f)‖ ≤ ‖L rhs‖ := norm_continuousToLp_le_of_pointwise hpt
  have hrhs_le : ‖L rhs‖ ≤ α * ‖L 1‖ + E_err n := by
    let t0 : Lp ℝ p μ := α • L u1
    let t1 : Lp ℝ p μ := (α + ‖f‖ + δ * R ^ 2) • L |T n u1 - u1|
    let t2 : Lp ℝ p μ := δ • L |T n usq - usq|
    let t3 : Lp ℝ p μ := (4 * δ * R) • ∑ k : Fin M, L |T n (upr k) - upr k|
    let t4 : Lp ℝ p μ := (2 * δ * R) • ∑ k : Fin M, L |T n (unpr k) - unpr k|
    have hdecomp : L rhs = t0 + t1 + t2 + t3 + t4 := by
      dsimp only [rhs, t0, t1, t2, t3, t4]
      rw [map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_smul,
        map_sum, map_sum]
    rw [hdecomp]
    have ht01234 := norm_add_le (t0 + t1 + t2 + t3) t4
    have ht0123 := norm_add_le (t0 + t1 + t2) t3
    have ht012 := norm_add_le (t0 + t1) t2
    have ht01 := norm_add_le t0 t1
    have hn0 : ‖t0‖ = α * ‖L 1‖ := by
      dsimp only [t0, u1]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
    have hn1 : ‖t1‖ ≤ (α + ‖f‖ + δ * R ^ 2) * ‖L (T n u1) - L u1‖ := by
      dsimp only [t1]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by have := norm_nonneg f; positivity)]
      exact mul_le_mul_of_nonneg_left
        (by rw [← map_sub]; exact norm_continuousToLp_abs_le _)
        (by have := norm_nonneg f; positivity)
    have hn2 : ‖t2‖ ≤ δ * ‖L (T n usq) - L usq‖ := by
      dsimp only [t2]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
      exact mul_le_mul_of_nonneg_left
        (by rw [← map_sub]; exact norm_continuousToLp_abs_le _) hδpos.le
    have hn3 : ‖t3‖ ≤ (4 * δ * R) * ∑ k : Fin M, ‖L (T n (upr k)) - L (upr k)‖ := by
      dsimp only [t3]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [← map_sub]; exact norm_continuousToLp_abs_le _)) (by positivity)
    have hn4 : ‖t4‖ ≤ (2 * δ * R) * ∑ k : Fin M, ‖L (T n (unpr k)) - L (unpr k)‖ := by
      dsimp only [t4]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [← map_sub]; exact norm_continuousToLp_abs_le _)) (by positivity)
    dsimp only [E_err]
    linarith
  have hα_half : α * ‖L 1‖ < ε / 2 := by
    have hden : 0 < ‖L 1‖ + 1 := by positivity
    calc α * ‖L 1‖ < α * (‖L 1‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hα
      _ = ε / 2 := by dsimp only [α]; field_simp [hden.ne']
  have hE_half : E_err n < ε / 2 := by
    have h := hN₀ n hn
    have hEn0 : 0 ≤ E_err n := by dsimp only [E_err]; have := norm_nonneg f; positivity
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hEn0] at h
  linarith

/-- **Mixed metric-spherical Korovkin theorem (`\label{exPopa}`, `L^p`-mean mode on
`C(X × S^1, ℝ)`)**: for compact `X ⊆ EuclideanSpace ℝ (Fin N)`, any finite Borel measure `μ` on
`prodCircleSet X`, `1 ≤ p ≤ ∞`, and any sequence `(T_n)` of weakly nonlinear and monotone
operators `C(prodCircleSet X, ℝ) → C(prodCircleSet X, ℝ)`, convergence `T_n(u v) → u v` in
`L^p(μ)` on `MemProdCircleTestSet X` implies `T_n(f) → f` in `L^p(μ)` for every
`f ∈ C(prodCircleSet X, ℝ)`. -/
theorem tendsto_Lp_continuous_prodCircle_of_isWeaklyNonlinear_of_monotone
    {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (prodCircleSet X)} [IsFiniteMeasure μ]
    {T : ℕ → C(prodCircleSet X, ℝ) → C(prodCircleSet X, ℝ)}
    (hwnl : ∀ n, IsWeaklyNonlinear (1 : C(prodCircleSet X, ℝ)) (T n))
    (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : C(prodCircleSet X, ℝ), MemProdCircleTestSet X h →
      Tendsto (fun n ↦ ContinuousMap.toLp p μ ℝ (T n h)) atTop
        (𝓝 (ContinuousMap.toLp p μ ℝ h)))
    (f : C(prodCircleSet X, ℝ)) :
    Tendsto (fun n ↦ ContinuousMap.toLp p μ ℝ (T n f)) atTop
      (𝓝 (ContinuousMap.toLp p μ ℝ f)) := by
  have htest_euclid : ∀ h : C(prodCircleSet X, ℝ),
      EuclideanSpace.MemKorovkinTestSet (prodCircleSet X) h →
        Tendsto (fun n ↦ ContinuousMap.toLp p μ ℝ (T n h)) atTop
          (𝓝 (ContinuousMap.toLp p μ ℝ h)) := fun h hh ↦ by
    rcases memKorovkinTestSet_prodCircleSet_decomposition X hh with hprod | hsum
    · exact htest h hprod
    · let uq : C(prodCircleSet X, ℝ) :=
        ⟨fun z ↦ ∑ i : Fin N, (z.1.ofLp (Fin.castAdd 2 i)) ^ 2, by fun_prop⟩
      have hq_prod : MemProdCircleTestSet X uq :=
        ⟨uq, 1, Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl, (mul_one _).symm⟩
      have h1_prod : MemProdCircleTestSet X (1 : C(prodCircleSet X, ℝ)) :=
        ⟨1, 1, Or.inl rfl, Or.inl rfl, (mul_one _).symm⟩
      have heq_h : h = uq + (1 : ℝ) • (1 : C(prodCircleSet X, ℝ)) := by
        ext z
        have hz := congrFun hsum z
        simp only [Pi.add_apply, Pi.one_apply, EuclideanSpace.coordProj_apply] at hz
        simpa only [uq, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
          ContinuousMap.coe_mk, smul_eq_mul, mul_one] using hz
      have hlim := (htest uq hq_prod).add (htest 1 h1_prod)
      refine hlim.congr' (Eventually.of_forall fun n ↦ ?_) |> fun ht ↦ by
        rwa [← map_add, show uq + (1 : C(prodCircleSet X, ℝ)) = h by
          simpa only [one_smul] using heq_h.symm] at ht
      rw [← map_add, heq_h, (hwnl n).2 uq 1 zero_le_one, one_smul]
  set B : ℝ := ‖f‖
  have hB0 : 0 ≤ B := norm_nonneg f
  have hshift0 : 0 ≤ f + B • (1 : C(prodCircleSet X, ℝ)) := fun z ↦ by
    change 0 ≤ f z + B * 1
    have hle : |f z| ≤ B := by
      simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f z
    linarith [neg_abs_le (f z)]
  have hsub_lim := (tendsto_Lp_continuous_of_isSublinear_of_monotone
    (fun n ↦ (hwnl n).1) hmono htest_euclid hshift0).sub
    ((htest_euclid 1 (Or.inl rfl)).const_smul B)
  rw [show ContinuousMap.toLp p μ ℝ (f + B • 1) - B • ContinuousMap.toLp p μ ℝ 1 =
      ContinuousMap.toLp p μ ℝ f by rw [map_add, map_smul, add_sub_cancel_right]] at hsub_lim
  exact hsub_lim.congr fun n ↦ by rw [(hwnl n).2 f B hB0, map_add, map_smul, add_sub_cancel_right]

private lemma lp_eq_of_ae_eq {α : Type*} [MeasurableSpace α] {p : ℝ≥0∞} {μ : Measure α}
    {f g : Lp ℝ p μ} (h : (f : α → ℝ) =ᵐ[μ] g) : f = g :=
  le_antisymm (by rw [← Lp.coeFn_le]; exact h.le) (by rw [← Lp.coeFn_le]; exact h.symm.le)

/-- **`L^p(μ)` product test family on `prodCircleSet X`**:
`L^p(μ)` classes of the product test functions `u(x) * v(φ)` for a Borel measure `μ` supported on
`prodCircleSet X`. -/
def MemProdCircleTestSetLp {N : ℕ} {p : ℝ≥0∞} {X : Set (EuclideanSpace ℝ (Fin N))}
    (hX : IsCompact X) {μ : Measure (EuclideanSpace ℝ (Fin (N + 2)))} [IsLocallyFiniteMeasure μ]
    (hsupp : μ (prodCircleSet X)ᶜ = 0) (h : Lp ℝ p μ) : Prop :=
  ∃ (u v : EuclideanSpace ℝ (Fin (N + 2)) → ℝ) (hu : Continuous u) (hv : Continuous v),
    (u = 1 ∨ (∃ i : Fin N, u = fun z ↦ z.ofLp (Fin.castAdd 2 i)) ∨
      (∃ i : Fin N, u = fun z ↦ -z.ofLp (Fin.castAdd 2 i)) ∨
      u = fun z ↦ ∑ i : Fin N, (z.ofLp (Fin.castAdd 2 i)) ^ 2) ∧
    (v = 1 ∨ (∃ j : Fin 2, v = fun z ↦ z.ofLp (Fin.natAdd N j)) ∨
      (∃ j : Fin 2, v = fun z ↦ -z.ofLp (Fin.natAdd N j))) ∧
    h = continuousToLp ⟨prodCircleSet X, isCompact_prodCircleSet hX, hsupp⟩ (u * v) (hu.mul hv)

/-- **Mixed metric-spherical Korovkin theorem (`\label{exPopa}`, Banach-lattice `L^p(μ)` mode)**:
for compact `X ⊆ EuclideanSpace ℝ (Fin N)`, any locally finite Borel measure `μ` supported on
`prodCircleSet X`, `1 ≤ p < ∞`, and any uniformly bounded sequence `(T_n)` of weakly nonlinear and
monotone operators `Lp ℝ p μ → Lp ℝ p μ`, convergence on `MemProdCircleTestSetLp hX hsupp` implies
`T_n(f) → f` in `Lp ℝ p μ` for every `f ∈ Lp ℝ p μ`. -/
theorem tendsto_Lp_prodCircle_of_isWeaklyNonlinear_of_monotone
    {N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {X : Set (EuclideanSpace ℝ (Fin N))} (hX : IsCompact X)
    {μ : Measure (EuclideanSpace ℝ (Fin (N + 2)))} [IsLocallyFiniteMeasure μ]
    (hsupp : μ (prodCircleSet X)ᶜ = 0)
    {T : ℕ → Lp ℝ p μ → Lp ℝ p μ}
    (hwn : ∀ n, IsWeaklyNonlinear
      (testOneLp ⟨prodCircleSet X, isCompact_prodCircleSet hX, hsupp⟩) (T n))
    (hmono : ∀ n, Monotone (T n))
    (hbdd_norm : BddAbove (Set.range (fun n ↦ sublinearOpNorm (T n))))
    (htest : ∀ h : Lp ℝ p μ, MemProdCircleTestSetLp hX hsupp h →
      Tendsto (fun n ↦ T n h) atTop (𝓝 h))
    (f : Lp ℝ p μ) :
    Tendsto (fun n ↦ T n f) atTop (𝓝 f) := by
  let hsupp' : ∃ K : Set (EuclideanSpace ℝ (Fin (N + 2))), IsCompact K ∧ μ Kᶜ = 0 :=
    ⟨prodCircleSet X, isCompact_prodCircleSet hX, hsupp⟩
  have h1_eq : testOneLp (p := p) hsupp' =
      continuousToLp hsupp' ((1 : EuclideanSpace ℝ (Fin (N + 2)) → ℝ) * 1)
        (continuous_one.mul continuous_one) := by
    refine lp_eq_of_ae_eq ?_
    filter_upwards [coeFn_testOneLp (p := p) hsupp',
      coeFn_continuousToLp (p := p) hsupp' ((1 : EuclideanSpace ℝ (Fin (N + 2)) → ℝ) * 1)
        (continuous_one.mul continuous_one)] with z h1z hto
    rw [h1z, hto, Pi.mul_apply, Pi.one_apply, mul_one]
  refine tendsto_Lp_of_isWeaklyNonlinear_of_monotone hp_top hsupp' hwn hmono hbdd_norm
    (fun h hh ↦ ?_) f
  rcases hh with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
  · exact htest _ ⟨1, 1, continuous_one, continuous_one, Or.inl rfl, Or.inl rfl, h1_eq⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have hc : Continuous fun z : EuclideanSpace ℝ (Fin (N + 2)) ↦ z.ofLp (Fin.castAdd 2 i) :=
        (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)
      refine htest _ ⟨_, 1, hc, continuous_one, Or.inr (Or.inl ⟨i, rfl⟩), Or.inl rfl,
        lp_eq_of_ae_eq ?_⟩
      filter_upwards [coeFn_testCoordProjLp (p := p) hsupp' (Fin.castAdd 2 i),
        coeFn_continuousToLp (p := p) hsupp' _ (hc.mul continuous_one)] with z hpr hto
      rw [hpr, hto, Pi.mul_apply, Pi.one_apply, mul_one]
    · have hc : Continuous fun z : EuclideanSpace ℝ (Fin (N + 2)) ↦ z.ofLp (Fin.natAdd N j) :=
        (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)
      refine htest _ ⟨1, _, continuous_one, hc, Or.inl rfl, Or.inr (Or.inl ⟨j, rfl⟩),
        lp_eq_of_ae_eq ?_⟩
      filter_upwards [coeFn_testCoordProjLp (p := p) hsupp' (Fin.natAdd N j),
        coeFn_continuousToLp (p := p) hsupp' _ (continuous_one.mul hc)] with z hpr hto
      rw [hpr, hto, Pi.mul_apply, Pi.one_apply, one_mul]
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have hc : Continuous fun z : EuclideanSpace ℝ (Fin (N + 2)) ↦ -z.ofLp (Fin.castAdd 2 i) :=
        ((continuous_apply _).comp (PiLp.continuous_ofLp 2 _)).neg
      refine htest _ ⟨_, 1, hc, continuous_one, Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)), Or.inl rfl,
        lp_eq_of_ae_eq ?_⟩
      filter_upwards [Lp.coeFn_neg (testCoordProjLp (p := p) hsupp' (Fin.castAdd 2 i)),
        coeFn_testCoordProjLp (p := p) hsupp' (Fin.castAdd 2 i),
        coeFn_continuousToLp (p := p) hsupp' _ (hc.mul continuous_one)] with z hneg hpr hto
      rw [hneg, Pi.neg_apply, hpr, hto, Pi.mul_apply, Pi.one_apply, mul_one]
    · have hc : Continuous fun z : EuclideanSpace ℝ (Fin (N + 2)) ↦ -z.ofLp (Fin.natAdd N j) :=
        ((continuous_apply _).comp (PiLp.continuous_ofLp 2 _)).neg
      refine htest _ ⟨1, _, continuous_one, hc, Or.inl rfl, Or.inr (Or.inr ⟨j, rfl⟩),
        lp_eq_of_ae_eq ?_⟩
      filter_upwards [Lp.coeFn_neg (testCoordProjLp (p := p) hsupp' (Fin.natAdd N j)),
        coeFn_testCoordProjLp (p := p) hsupp' (Fin.natAdd N j),
        coeFn_continuousToLp (p := p) hsupp' _ (continuous_one.mul hc)] with z hneg hpr hto
      rw [hneg, Pi.neg_apply, hpr, hto, Pi.mul_apply, Pi.one_apply, one_mul]
  · let uq : EuclideanSpace ℝ (Fin (N + 2)) → ℝ :=
      fun z ↦ ∑ i : Fin N, (z.ofLp (Fin.castAdd 2 i)) ^ 2
    have huq : Continuous uq := by unfold uq; fun_prop
    let uqLp : Lp ℝ p μ := continuousToLp hsupp' (uq * 1) (huq.mul continuous_one)
    have hq_lim := htest uqLp ⟨uq, 1, huq, continuous_one,
      Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl, rfl⟩
    have h1_lim := htest (testOneLp hsupp') ⟨1, 1, continuous_one, continuous_one,
      Or.inl rfl, Or.inl rfl, h1_eq⟩
    have hae_supp : ∀ᵐ z ∂μ, z ∈ prodCircleSet X := by
      rw [ae_iff]; simpa only [Set.compl_def] using hsupp
    have heq_Lp : testSumSqNormLp (p := p) hsupp' = uqLp + (1 : ℝ) • testOneLp hsupp' := by
      rw [one_smul]; refine lp_eq_of_ae_eq ?_
      filter_upwards [hae_supp, coeFn_testSumSqNormLp (p := p) hsupp',
        Lp.coeFn_add uqLp (testOneLp hsupp'),
        coeFn_continuousToLp (p := p) hsupp' (uq * 1) (huq.mul continuous_one),
        coeFn_testOneLp (p := p) hsupp'] with z hz hsq hadd huqz h1z
      rw [hsq, hadd, Pi.add_apply, huqz, h1z, Pi.mul_apply, Pi.one_apply, mul_one,
        Fin.sum_univ_add, Fin.sum_univ_two]
      have hcirc : (z.ofLp (Fin.natAdd N 0)) ^ 2 + (z.ofLp (Fin.natAdd N 1)) ^ 2 = 1 := hz.2
      dsimp only [uq]; linarith
    have hsum_lim := hq_lim.add h1_lim
    rw [show uqLp + testOneLp hsupp' = testSumSqNormLp hsupp' by rw [heq_Lp, one_smul]] at hsum_lim
    exact hsum_lim.congr fun n ↦ by rw [heq_Lp, (hwn n).2 uqLp 1 zero_le_one, one_smul]

/-! ### 3. Cesàro Mean Korovkin Corollaries (Section 7, lines 1199–1210) -/

/-- **Cesàro Korovkin corollary (almost-everywhere mode)**:
if `(T_n)` is a sequence of weakly nonlinear and monotone operators on `E` whose Cesàro means
`C_n(h) = n⁻¹ ∑_{k < n} T_k(h)` converge almost everywhere to `h` on the Euclidean Korovkin test
set `{1, ±pr_1, …, ±pr_N, ∑ pr_k^2}`, then `C_n(f) → f` almost everywhere for every bounded
a.e.-continuous `f ∈ E`. -/
theorem tendsto_ae_cesaroMean_of_isWeaklyNonlinear_of_monotone
    {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} [MeasurableSpace X] {μ : Measure X}
    {E : VectorSublattice (X → ℝ)}
    (h1 : (1 : X → ℝ) ∈ E) (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E)
    (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {T : ℕ → E → E} (hwnl : ∀ n, IsWeaklyNonlinear (⟨1, h1⟩ : E) (T n))
    (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : E, EuclideanSpace.MemKorovkinTestSet X h.1 →
      ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ ((((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, T k h) : E).1 x)
        atTop (𝓝 (h.1 x)))
    {f : E} (hf : Function.IsBoundedAEContinuous μ f.1) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ ((((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, T k f) : E).1 x)
      atTop (𝓝 (f.1 x)) :=
  tendsto_ae_of_isWeaklyNonlinear_of_monotone h1 hpr hsq
    (fun n ↦ IsWeaklyNonlinear.cesaroMean hwnl n)
    (fun n _ _ hfg ↦ smul_le_smul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦ hmono k hfg) (inv_nonneg.mpr (Nat.cast_nonneg n)))
    htest hf

/-- **Cesàro Korovkin corollary (convergence-in-measure mode)**:
if `(T_n)` is a sequence of weakly nonlinear and monotone operators on `C(X, ℝ)` (`X ⊆ ℝ^N`
compact) whose Cesàro means converge in `μ`-measure on `{1, ±pr_1, …, ±pr_N, ∑ pr_k^2}`, then
the Cesàro means converge in `μ`-measure for every `f ∈ C(X, ℝ)`. -/
theorem tendstoInMeasure_cesaroMean_of_isWeaklyNonlinear_of_monotone
    {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {T : ℕ → C(X, ℝ) → C(X, ℝ)}
    (hwnl : ∀ n, IsWeaklyNonlinear (1 : C(X, ℝ)) (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : C(X, ℝ), EuclideanSpace.MemKorovkinTestSet X h →
      TendstoInMeasure μ
        (fun (n : ℕ) x ↦ (((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, T k h) x) atTop h)
    (f : C(X, ℝ)) :
    TendstoInMeasure μ
      (fun (n : ℕ) x ↦ (((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, T k f) x) atTop f :=
  tendstoInMeasure_of_isWeaklyNonlinear_of_monotone
    (fun n ↦ IsWeaklyNonlinear.cesaroMean hwnl n)
    (fun n _ _ hfg ↦ smul_le_smul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦ hmono k hfg) (inv_nonneg.mpr (Nat.cast_nonneg n)))
    htest f

/-- **Cesàro Korovkin corollary (`L^p`-mean mode)**:
if `(T_n)` is a sequence of weakly nonlinear and monotone operators on `Lp ℝ p μ` (`1 ≤ p < ∞`,
`μ` compactly supported) whose Cesàro means have uniformly bounded sublinear operator norms and
converge in `L^p(μ)` on the test set, then the Cesàro means converge in `L^p(μ)` for every
`f ∈ Lp ℝ p μ`. -/
theorem tendsto_Lp_cesaroMean_of_isWeaklyNonlinear_of_monotone
    {N : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} [IsLocallyFiniteMeasure μ]
    (hsupp : ∃ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K ∧ μ Kᶜ = 0)
    {T : ℕ → Lp ℝ p μ → Lp ℝ p μ}
    (hwn : ∀ n, IsWeaklyNonlinear (testOneLp hsupp) (T n)) (hmono : ∀ n, Monotone (T n))
    (hbdd_norm : BddAbove (Set.range (fun n : ℕ ↦
      sublinearOpNorm (fun f ↦ ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, T k f))))
    (htest : ∀ h : Lp ℝ p μ, MemKorovkinTestSetLp hsupp h →
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, T k h) atTop (𝓝 h))
    (f : Lp ℝ p μ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, T k f) atTop (𝓝 f) :=
  tendsto_Lp_of_isWeaklyNonlinear_of_monotone hp_top hsupp
    (fun n ↦ IsWeaklyNonlinear.cesaroMean hwn n)
    (fun n _ _ hfg ↦ smul_le_smul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦ hmono k hfg) (inv_nonneg.mpr (Nat.cast_nonneg n)))
    hbdd_norm htest f

end arxiv_2206_14102

end Papers
