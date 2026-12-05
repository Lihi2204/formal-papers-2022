module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasa Krejic, Natasa Krklec Jerinkic,
   Tijana Ostojic, "Spectral Projected Subgradient Method for Nonsmooth Convex Optimization
   Problems", arXiv:2203.12681, https://arxiv.org/abs/2203.12681. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12681.Algorithm
public import PaperLib.Probability.EmpiricalProcess.ConvexULLN

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.PSeries
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Almost Sure Convergence of the Spectral Projected Subgradient (SPS) Method

Formalization of Section 3 (, `\eqref{Shapiro-ULLN}`, Theorem 3.1 ,
Corollary 3.2 , Theorem 3.3 , Proposition 3.4 , and
Theorem 3.5 ) of Krejic, Krklec Jerinkic, and Ostojic, *Spectral Projected
Subgradient Method for Nonsmooth Convex Optimization Problems* (`arXiv:2203.12681v2`, August 8,
2022):

1. **Standing stochastic assumptions (`AssumptionA1`)**:
   - Measurability in the random parameter, global continuity and convexity in the decision
     variable, uniform lower boundedness, and compact-set $L^1(P)$-domination,
     implying integrability, convexity, continuity, and lower boundedness of `expectedObj`.
2. **SAA uniform/pointwise errors and Shapiro's Variable-Sample-Size ULLN (`shapiro_ulln_vss`)**:
   - Uniform discrepancy `saaSupErrorFun`, `saaSupError`, and pointwise error `saaPointError`,
     bridged directly to `ProbabilityTheory.empiricalSupDiscrepancy` and
     `ProbabilityTheory.ae_forall_isCompact_tendsto_empiricalSupDiscrepancy_vss_of_pos`
     (`\eqref{Shapiro-ULLN}`).
3. **Deterministic sample-path convergence core**:
   - `det_sps_liminf_eq_optVal` and `det_sps_tendsto_solSet` on arbitrary bounded subsets
     `ΩBar ⊆ Ω`.
4. **Main convergence theorems of Section 3**:
   - Theorem 3.1 (`sps_liminf_eq_optVal_compact`, `sps_tendsto_solSet_compact`): almost-sure
     `liminf` optimality and iterate convergence on compact convex feasible sets.
   - Corollary 3.2 (`sps_convergence_finiteSum`, `sps_convergence_finiteSum_family`):
     deterministic convergence on finite-sum problems when the full sample is eventually retained.
   - Theorem 3.3 (`sps_liminf_eq_optVal_bounded`, `sps_tendsto_solSet_bounded`): almost-sure
     convergence on closed convex feasible sets when iterates remain in a bounded subset.
   - Proposition 3.4 (`exists_compact_subset_of_summable_saaPointError`,
     `exists_deterministic_compact_subset_of_sps`): compactness of the iterate trajectory under
     summable weighted pointwise SAA errors.
   - Theorem 3.5 (`sps_convergence_unbounded`, `sps_convergence_unbounded_pathwise`): almost-sure
     convergence on unbounded closed convex feasible sets.

## Main declarations

- `Papers.arxiv_2203_12681.AssumptionA1`: standing stochastic assumptions.
- `Papers.arxiv_2203_12681.saaSupErrorFun`, `Papers.arxiv_2203_12681.saaSupError`,
  `Papers.arxiv_2203_12681.saaPointError`, `Papers.arxiv_2203_12681.shapiro_ulln_vss`.
- `Papers.arxiv_2203_12681.det_sps_liminf_eq_optVal`,
  `Papers.arxiv_2203_12681.det_sps_tendsto_solSet`.
- `Papers.arxiv_2203_12681.sps_liminf_eq_optVal_compact`,
  `Papers.arxiv_2203_12681.sps_tendsto_solSet_compact`,
  `Papers.arxiv_2203_12681.sps_convergence_finiteSum`,
  `Papers.arxiv_2203_12681.sps_convergence_finiteSum_family`,
  `Papers.arxiv_2203_12681.sps_liminf_eq_optVal_bounded`,
  `Papers.arxiv_2203_12681.sps_tendsto_solSet_bounded`,
  `Papers.arxiv_2203_12681.exists_compact_subset_of_summable_saaPointError`,
  `Papers.arxiv_2203_12681.exists_deterministic_compact_subset_of_sps`,
  `Papers.arxiv_2203_12681.sps_convergence_unbounded`,
  `Papers.arxiv_2203_12681.sps_convergence_unbounded_pathwise`.

## Source correspondence

- Section 3: `AssumptionA1`, `AssumptionA1.integrable`,
  `AssumptionA1.convexOn_expectedObj`, `AssumptionA1.continuous_expectedObj`,
  `AssumptionA1.exists_expectedObj_lower_bound`.
- Section 3 (`\eqref{Shapiro-ULLN}`): `saaSupErrorFun`, `saaSupError`, `shapiro_ulln_vss`.
- Section 3, Theorem 3.1 (, `\eqref{t1a}`, `\eqref{t1b}`):
  `sps_liminf_eq_optVal_compact`, `sps_tendsto_solSet_compact`.
- Section 3, Corollary 3.2:
  `sps_convergence_finiteSum`, `sps_convergence_finiteSum_family`.
- Section 3, Theorem 3.3:
  `sps_liminf_eq_optVal_bounded`, `sps_tendsto_solSet_bounded`.
- Section 3, Proposition 3.4 (, `\eqref{ebar}`, `\eqref{dod2}`):
  `saaPointError`, `exists_compact_subset_of_summable_saaPointError`,
  `exists_deterministic_compact_subset_of_sps`.
- Section 3, Theorem 3.5:
  `sps_convergence_unbounded`, `sps_convergence_unbounded_pathwise`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2203_12681

/-! ### Standing Stochastic Assumptions (Assumption A1) -/

section StandingAssumptions

/-- Standing Assumption A1 on the random integrand `F : Euc n → Euc m → ℝ` and measure `P`
on `Euc m`: measurability in the random parameter, global continuity and convexity in the
decision variable, uniform lower boundedness, and compact-set `L^1(P)`-domination. -/
structure AssumptionA1 {n m : ℕ} (F : Euc n → Euc m → ℝ) (P : Measure (Euc m)) : Prop where
  aemeasurable_param : ∀ x : Euc n, AEMeasurable (F x) P
  continuous_arg : ∀ η : Euc m, Continuous (fun x : Euc n ↦ F x η)
  convexOn_arg : ∀ η : Euc m, ConvexOn ℝ Set.univ (fun x : Euc n ↦ F x η)
  exists_lower_bound : ∃ C : ℝ, ∀ (x : Euc n) (η : Euc m), C ≤ F x η
  compact_dominated : ∀ K : Set (Euc n), IsCompact K →
    ∃ h : Euc m → ℝ, Integrable h P ∧ ∀ x ∈ K, ∀ η : Euc m, |F x η| ≤ h η

namespace AssumptionA1

variable {n m : ℕ} {F : Euc n → Euc m → ℝ} {P : Measure (Euc m)}

/-- Under Assumption A1, `F x` is `P`-integrable for every `x : Euc n`. -/
theorem integrable (hA : AssumptionA1 F P) (x : Euc n) : Integrable (F x) P :=
  ProbabilityTheory.integrable_of_convexDom P F hA.aemeasurable_param hA.compact_dominated x

/-- Under Assumption A1, `expectedObj F P` is convex on `Set.univ`. -/
theorem convexOn_expectedObj (hA : AssumptionA1 F P) :
    ConvexOn ℝ Set.univ (expectedObj F P) :=
  Papers.arxiv_2203_12681.convexOn_expectedObj convex_univ F P hA.convexOn_arg
    (fun x _ ↦ hA.integrable x)

/-- Under Assumption A1, `expectedObj F P` is continuous on `Euc n`. -/
theorem continuous_expectedObj (hA : AssumptionA1 F P) :
    Continuous (expectedObj F P) := by
  have heq : expectedObj F P = fun x ↦ ∫ η, F x η ∂P := by
    ext x
    rw [expectedObj_def]
  rw [heq]
  exact ProbabilityTheory.continuous_integral_of_convexDom P F hA.aemeasurable_param
    hA.convexOn_arg hA.compact_dominated

/-- Under Assumption A1 and a probability measure `P`, `expectedObj F P` is uniformly bounded
below on `Euc n`. -/
theorem exists_expectedObj_lower_bound (hA : AssumptionA1 F P) [IsProbabilityMeasure P] :
    ∃ C : ℝ, ∀ x : Euc n, C ≤ expectedObj F P x := by
  obtain ⟨C, hC⟩ := hA.exists_lower_bound
  refine ⟨C, fun x ↦ ?_⟩
  rw [expectedObj_def]
  have hintC : Integrable (fun _ : Euc m ↦ C) P := integrable_const C
  have hle : (∫ _ : Euc m, C ∂P) ≤ ∫ η, F x η ∂P :=
    integral_mono hintC (hA.integrable x) (fun η ↦ hC x η)
  simpa using hle

end AssumptionA1

/-- Non-degenerate instantiation of Assumption A1 for arbitrary dimensions `n, m : ℕ`:
for any direction `v : Euc n` and finite measure `P` on `Euc m`, the normalized random
quadratic loss `F x η = ‖x - (1 + ‖η‖)⁻¹ • v‖ ^ 2` satisfies `AssumptionA1`. -/
theorem assumptionA1_sq_dist_normalized {n m : ℕ} (v : Euc n) (P : Measure (Euc m))
    [IsFiniteMeasure P] :
    AssumptionA1 (fun (x : Euc n) (η : Euc m) ↦ ‖x - (1 + ‖η‖)⁻¹ • v‖ ^ 2) P := by
  let c : Euc m → Euc n := fun η ↦ (1 + ‖η‖)⁻¹ • v
  have hc_cont : Continuous c :=
    ((continuous_const.add continuous_norm).inv₀
      (fun η ↦ (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg η)).ne')).smul continuous_const
  have hc_bound : ∀ η : Euc m, ‖c η‖ ≤ ‖v‖ := by
    intro η
    have hpos : 0 < 1 + ‖η‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg η)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos]
    nlinarith [norm_nonneg η, norm_nonneg v]
  refine
    { aemeasurable_param := fun x ↦ ((continuous_const.sub hc_cont).norm.pow 2).aemeasurable
      continuous_arg := fun η ↦ (continuous_id.sub continuous_const).norm.pow 2
      convexOn_arg := fun η ↦ ?_
      exists_lower_bound := ⟨0, fun _ _ ↦ sq_nonneg _⟩
      compact_dominated := fun K hK ↦ ?_ }
  · have hconv_norm : ConvexOn ℝ Set.univ (fun x : Euc n ↦ ‖x - c η‖) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      dsimp only
      have hlin : (a • x + b • y) - c η = a • (x - c η) + b • (y - c η) := by
        calc
          (a • x + b • y) - c η = (a • x + b • y) - (a + b) • c η := by rw [hab, one_smul]
          _ = a • (x - c η) + b • (y - c η) := by simp only [add_smul, smul_sub]; abel
      rw [hlin]
      exact (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; rfl)
    exact hconv_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Euc n)
    let B : ℝ := (max R 0 + ‖v‖) ^ 2
    refine ⟨fun _ ↦ B, integrable_const B, fun x hx η ↦ ?_⟩
    have hx_norm : ‖x‖ ≤ max R 0 :=
      (by simpa [dist_zero_right] using hR hx : ‖x‖ ≤ R).trans (le_max_left R 0)
    have htri : ‖x - c η‖ ≤ max R 0 + ‖v‖ :=
      (norm_sub_le x (c η)).trans (add_le_add hx_norm (hc_bound η))
    dsimp only
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2

end StandingAssumptions

/-! ### SAA Uniform and Pointwise Errors and Shapiro's Variable-Sample-Size ULLN -/

section SAAErrorAndULLN

/-- Uniform approximation discrepancy `sup_{z ∈ S} |fN z - f z|` between two functions
`fN, f : Euc n → ℝ` over `S : Set (Euc n)`. -/
def saaSupErrorFun {n : ℕ} (S : Set (Euc n)) (fN f : Euc n → ℝ) : ℝ :=
  sSup ((fun z : Euc n ↦ |fN z - f z|) '' S)

/-- Definitional unfolding of `saaSupErrorFun`. -/
theorem saaSupErrorFun_def {n : ℕ} (S : Set (Euc n)) (fN f : Euc n → ℝ) :
    saaSupErrorFun S fN f = sSup ((fun z : Euc n ↦ |fN z - f z|) '' S) := rfl

/-- Uniform SAA error over the empty set is `0`. -/
@[simp, grind =]
theorem saaSupErrorFun_empty {n : ℕ} (fN f : Euc n → ℝ) :
    saaSupErrorFun (∅ : Set (Euc n)) fN f = 0 := by
  simp [saaSupErrorFun_def]

/-- `saaSupErrorFun` is always nonnegative. -/
theorem saaSupErrorFun_nonneg {n : ℕ} (S : Set (Euc n)) (fN f : Euc n → ℝ) :
    0 ≤ saaSupErrorFun S fN f :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

/-- `saaSupErrorFun` of a function against itself is `0`. -/
@[simp, grind =]
theorem saaSupErrorFun_self {n : ℕ} (S : Set (Euc n)) (f : Euc n → ℝ) :
    saaSupErrorFun S f f = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine le_antisymm (csSup_le (hne.image _) ?_) (saaSupErrorFun_nonneg S f f)
    rintro _ ⟨z, _, rfl⟩
    simp

/-- On a compact set `S`, the pointwise discrepancies `|fN z - f z|` are bounded above when `fN`
and `f` are continuous on `S`. -/
theorem bddAbove_saaSupErrorFun_of_isCompact {n : ℕ} {S : Set (Euc n)} (hS : IsCompact S)
    {fN f : Euc n → ℝ} (hfN : ContinuousOn fN S) (hf : ContinuousOn f S) :
    BddAbove ((fun z : Euc n ↦ |fN z - f z|) '' S) :=
  (hS.image_of_continuousOn (hfN.sub hf).abs).bddAbove

/-- On a bounded set `S ⊆ Euc n`, the pointwise discrepancies `|fN z - f z|` are bounded above
when `fN` and `f` are continuous. -/
theorem bddAbove_saaSupErrorFun_of_isBounded {n : ℕ} {S : Set (Euc n)}
    (hS : Bornology.IsBounded S) {fN f : Euc n → ℝ} (hfN : Continuous fN) (hf : Continuous f) :
    BddAbove ((fun z : Euc n ↦ |fN z - f z|) '' S) :=
  (bddAbove_saaSupErrorFun_of_isCompact hS.isCompact_closure hfN.continuousOn
    hf.continuousOn).mono (Set.image_mono subset_closure)

/-- Pointwise discrepancy bound `|fN z - f z| ≤ saaSupErrorFun S fN f` for `z ∈ S`. -/
theorem abs_sub_le_saaSupErrorFun {n : ℕ} {S : Set (Euc n)} {fN f : Euc n → ℝ}
    (hbdd : BddAbove ((fun z : Euc n ↦ |fN z - f z|) '' S)) {z : Euc n} (hz : z ∈ S) :
    |fN z - f z| ≤ saaSupErrorFun S fN f :=
  le_csSup hbdd ⟨z, hz, rfl⟩

/-- Monotonicity of `saaSupErrorFun` with respect to set inclusion. -/
theorem saaSupErrorFun_mono {n : ℕ} {S T : Set (Euc n)} {fN f : Euc n → ℝ} (hST : S ⊆ T)
    (hbdd : BddAbove ((fun z : Euc n ↦ |fN z - f z|) '' T)) :
    saaSupErrorFun S fN f ≤ saaSupErrorFun T fN f := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using saaSupErrorFun_nonneg T fN f
  · exact csSup_le_csSup hbdd (hne.image _) (Set.image_mono hST)

/-- Taking the closure of a bounded set does not change `saaSupErrorFun` for continuous `fN, f`. -/
theorem saaSupErrorFun_closure {n : ℕ} {S : Set (Euc n)} (hS : Bornology.IsBounded S)
    {fN f : Euc n → ℝ} (hfN : Continuous fN) (hf : Continuous f) :
    saaSupErrorFun (closure S) fN f = saaSupErrorFun S fN f := by
  have hbdd_cl := bddAbove_saaSupErrorFun_of_isCompact hS.isCompact_closure hfN.continuousOn
    hf.continuousOn
  refine le_antisymm ?_ (saaSupErrorFun_mono subset_closure hbdd_cl)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine csSup_le ((hne.closure).image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, huS, hu_lim⟩ := mem_closure_iff_seq_limit.mp hz
    have hbdd_S := bddAbove_saaSupErrorFun_of_isBounded hS hfN hf
    have hcont : Continuous (fun w : Euc n ↦ |fN w - f w|) := (hfN.sub hf).abs
    exact le_of_tendsto (hcont.continuousAt.tendsto.comp hu_lim)
      (Eventually.of_forall fun k ↦ abs_sub_le_saaSupErrorFun hbdd_S (huS k))

/-- Uniform SAA error `sup_{z ∈ S} |f_I(z) - f(z)|` against `expectedObj F P`. -/
def saaSupError {n m : ℕ} (S : Set (Euc n)) (F : Euc n → Euc m → ℝ) (P : Measure (Euc m))
    (I : Finset ℕ) (ξ : ℕ → Euc m) : ℝ :=
  saaSupErrorFun S (finsetSaaObj F I ξ) (expectedObj F P)

/-- Definitional unfolding of `saaSupError`. -/
theorem saaSupError_def {n m : ℕ} (S : Set (Euc n)) (F : Euc n → Euc m → ℝ)
    (P : Measure (Euc m)) (I : Finset ℕ) (ξ : ℕ → Euc m) :
    saaSupError S F P I ξ = saaSupErrorFun S (finsetSaaObj F I ξ) (expectedObj F P) := rfl

/-- `saaSupError` over the empty set is `0`. -/
@[simp, grind =]
theorem saaSupError_empty {n m : ℕ} (F : Euc n → Euc m → ℝ) (P : Measure (Euc m))
    (I : Finset ℕ) (ξ : ℕ → Euc m) :
    saaSupError (∅ : Set (Euc n)) F P I ξ = 0 :=
  saaSupErrorFun_empty _ _

/-- `saaSupError` is always nonnegative. -/
theorem saaSupError_nonneg {n m : ℕ} (S : Set (Euc n)) (F : Euc n → Euc m → ℝ)
    (P : Measure (Euc m)) (I : Finset ℕ) (ξ : ℕ → Euc m) :
    0 ≤ saaSupError S F P I ξ :=
  saaSupErrorFun_nonneg S _ _

/-- Monotonicity of `saaSupError` with respect to set inclusion. -/
theorem saaSupError_mono {n m : ℕ} {S T : Set (Euc n)} (F : Euc n → Euc m → ℝ)
    (P : Measure (Euc m)) (I : Finset ℕ) (ξ : ℕ → Euc m) (hST : S ⊆ T)
    (hbdd : BddAbove ((fun z : Euc n ↦ |finsetSaaObj F I ξ z - expectedObj F P z|) '' T)) :
    saaSupError S F P I ξ ≤ saaSupError T F P I ξ :=
  saaSupErrorFun_mono hST hbdd

/-- Identification of `saaSupError` on `Finset.range N` with `empiricalSupDiscrepancy`. -/
theorem saaSupError_range_eq_empiricalSupDiscrepancy {n m : ℕ} (S : Set (Euc n))
    (F : Euc n → Euc m → ℝ) (P : Measure (Euc m)) (N : ℕ) (ξ : ℕ → Euc m) :
    saaSupError S F P (Finset.range N) ξ =
      ProbabilityTheory.empiricalSupDiscrepancy P (F '' S) (fun i : Fin N ↦ ξ i) := by
  rw [saaSupError_def, saaSupErrorFun_def, ProbabilityTheory.empiricalSupDiscrepancy_def]
  congr 1
  ext r
  simp only [Set.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  rw [finsetSaaObj_def, Finset.card_range, ProbabilityTheory.empiricalExpectation_def,
    Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun i ↦ F z (ξ i)), expectedObj_def]

/-- Identification of `saaSupError` on `Finset.range (k + 1)` with `empiricalSupDiscrepancy`. -/
theorem saaSupError_range_succ_eq_empiricalSupDiscrepancy {n m : ℕ} (S : Set (Euc n))
    (F : Euc n → Euc m → ℝ) (P : Measure (Euc m)) (k : ℕ) (ξ : ℕ → Euc m) :
    saaSupError S F P (Finset.range (k + 1)) ξ =
      ProbabilityTheory.empiricalSupDiscrepancy P (F '' S) (fun i : Fin (k + 1) ↦ ξ i) :=
  saaSupError_range_eq_empiricalSupDiscrepancy S F P (k + 1) ξ

/-- Pointwise SAA error sum `|f_I(x) - f(x)| + |f_I(x*) - f(x*)|`. -/
def saaPointError {n m : ℕ} (F : Euc n → Euc m → ℝ) (P : Measure (Euc m))
    (I : Finset ℕ) (ξ : ℕ → Euc m) (x xStar : Euc n) : ℝ :=
  |finsetSaaObj F I ξ x - expectedObj F P x| +
    |finsetSaaObj F I ξ xStar - expectedObj F P xStar|

/-- Definitional unfolding of `saaPointError`. -/
theorem saaPointError_def {n m : ℕ} (F : Euc n → Euc m → ℝ) (P : Measure (Euc m))
    (I : Finset ℕ) (ξ : ℕ → Euc m) (x xStar : Euc n) :
    saaPointError F P I ξ x xStar =
      |finsetSaaObj F I ξ x - expectedObj F P x| +
        |finsetSaaObj F I ξ xStar - expectedObj F P xStar| := rfl

/-- `saaPointError` is always nonnegative. -/
theorem saaPointError_nonneg {n m : ℕ} (F : Euc n → Euc m → ℝ) (P : Measure (Euc m))
    (I : Finset ℕ) (ξ : ℕ → Euc m) (x xStar : Euc n) :
    0 ≤ saaPointError F P I ξ x xStar :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Shapiro's Variable-Sample-Size Uniform Law of Large Numbers: under Assumption A1 and an i.i.d.
sequence `ξ`, on a single full-measure event, `saaSupError` converges to `0` simultaneously over
every bounded set `S ⊆ Euc n` and every diverging positive sample-size schedule `N k → ∞`. -/
theorem shapiro_ulln_vss {n m : ℕ} (F : Euc n → Euc m → ℝ) (P : Measure (Euc m))
    (hA : AssumptionA1 F P) {ΩProb : Type*} [MeasurableSpace ΩProb] {μ : Measure ΩProb}
    {ξ : ℕ → ΩProb → Euc m} (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_map : ∀ i, μ.map (ξ i) = P) (hξ_indep : Pairwise fun i j ↦ ξ i ⟂ᵢ[μ] ξ j) :
    ∀ᵐ ω ∂μ, ∀ S : Set (Euc n), Bornology.IsBounded S →
      ∀ N : ℕ → ℕ, (∀ k, 0 < N k) → Tendsto N atTop atTop →
        Tendsto
          (fun k ↦ saaSupError S F P (Finset.range (N k)) (fun i ↦ ξ i ω))
          atTop (𝓝 0) := by
  have hulln := ProbabilityTheory.ae_forall_isCompact_tendsto_empiricalSupDiscrepancy_vss_of_pos
    P F hA.aemeasurable_param hA.convexOn_arg hA.compact_dominated hξ_meas hξ_map hξ_indep
  filter_upwards [hulln] with ω hω S hS N hN_pos hN_top
  have hK_comp : IsCompact (closure S) := hS.isCompact_closure
  have hK_lim : Tendsto
      (fun k ↦ saaSupError (closure S) F P (Finset.range (N k)) (fun i ↦ ξ i ω))
      atTop (𝓝 0) := by
    refine (hω (closure S) hK_comp N hN_pos hN_top).congr fun k ↦ ?_
    exact (saaSupError_range_eq_empiricalSupDiscrepancy (closure S) F P (N k)
      (fun i ↦ ξ i ω)).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK_lim
    (fun k ↦ saaSupError_nonneg S F P (Finset.range (N k)) (fun i ↦ ξ i ω)) (fun k ↦ ?_)
  have hfN_cont : Continuous (finsetSaaObj F (Finset.range (N k)) (fun i ↦ ξ i ω)) :=
    continuous_finsetSaaObj F (Finset.range (N k)) (fun i ↦ ξ i ω)
      (fun i _ ↦ hA.continuous_arg (ξ i ω))
  have hbdd : BddAbove
      ((fun z : Euc n ↦
        |finsetSaaObj F (Finset.range (N k)) (fun i ↦ ξ i ω) z - expectedObj F P z|) ''
        closure S) :=
    bddAbove_saaSupErrorFun_of_isCompact hK_comp hfN_cont.continuousOn
      hA.continuous_expectedObj.continuousOn
  exact saaSupError_mono F P (Finset.range (N k)) (fun i ↦ ξ i ω) subset_closure hbdd

end SAAErrorAndULLN

/-! ### Deterministic Sample-Path Convergence Core -/

section DeterministicConvergenceCore

private lemma det_sps_frequently_lt_eventually {n m : ℕ} {Ω ΩBar : Set (Euc n)}
    {F : Euc n → Euc m → ℝ} {ξ : ℕ → Euc m} {C₁ C₂ zetaUnder zetaBar : ℝ}
    {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ} {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ}
    {f : Euc n → ℝ}
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I)
    (hsub : ΩBar ⊆ Ω) (hbdd_set : Bornology.IsBounded ΩBar) (hx_mem : ∀ k, x k ∈ ΩBar)
    (hf_cont : Continuous f) (hfN_cont : ∀ᶠ k in atTop, Continuous (finsetSaaObj F (I k) ξ))
    (hg_bdd : ∃ G, ∀ k, ‖gBar k‖ ≤ G)
    (herr_unif : Tendsto (fun k ↦ saaSupErrorFun ΩBar (finsetSaaObj F (I k) ξ) f) atTop (𝓝 0))
    (herr_pt : ∀ y ∈ Ω, Tendsto (fun k ↦ |finsetSaaObj F (I k) ξ y - f y|) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ᶠ k in atTop, f (x k) < optVal Ω f + ε := by
  by_contra hcon
  push Not at hcon
  rcases hcon with ⟨ε, hε, hnot⟩
  rw [eventually_atTop] at hnot
  rcases hnot with ⟨k₀, hk₀⟩
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have himg_ne : (f '' Ω).Nonempty := ⟨f (x 0), x 0, hsub (hx_mem 0), rfl⟩
  obtain ⟨fy, ⟨y, hy, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt himg_ne (lt_add_of_pos_right _ hδ)
  have hfx_sub_fy : ∀ k ≥ k₀, δ ≤ f (x k) - f y := by
    intro k hk
    have h1 := hk₀ k hk
    have h2 : f y < optVal Ω f + δ := hy_lt
    dsimp only [δ] at h2 ⊢
    linarith
  obtain ⟨G, hg⟩ := hg_bdd
  let e : ℕ → ℝ := fun k ↦ saaSupErrorFun ΩBar (finsetSaaObj F (I k) ξ) f
  let eY : ℕ → ℝ := fun k ↦ |finsetSaaObj F (I k) ξ y - f y|
  have herr_lim : Tendsto
      (fun k ↦ 2 * zetaBar * (e k + eY k) + alpha k * zetaBar ^ 2 * G ^ 2) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = 2 * zetaBar * (0 + 0) + 0 * zetaBar ^ 2 * G ^ 2 := by ring
    rw [h0]
    exact ((herr_unif.add (herr_pt y hy)).const_mul (2 * zetaBar)).add
      (((tendsto_sps_alpha_zero htraj).mul_const (zetaBar ^ 2)).mul_const (G ^ 2))
  have hthresh : 0 < zetaUnder * δ := mul_pos htraj.zetaUnder_pos hδ
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (herr_lim.eventually (ge_mem_nhds hthresh))
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp hfN_cont
  let K : ℕ := max (max k₀ k₁) k₂
  have hstep : ∀ j : ℕ,
      ‖x (K + j + 1) - y‖ ^ 2 ≤ ‖x (K + j) - y‖ ^ 2 + (-(zetaUnder * δ) * alpha (K + j)) := by
    intro j
    have hKj_ge_k0 : k₀ ≤ K + j :=
      le_trans (le_trans (le_max_left k₀ k₁) (le_max_left _ k₂)) (Nat.le_add_right K j)
    have hKj_ge_k1 : k₁ ≤ K + j :=
      le_trans (le_trans (le_max_right k₀ k₁) (le_max_left _ k₂)) (Nat.le_add_right K j)
    have hKj_ge_k2 : k₂ ≤ K + j :=
      le_trans (le_max_right _ k₂) (Nat.le_add_right K j)
    have hbdd_k := bddAbove_saaSupErrorFun_of_isBounded hbdd_set (hk₂ (K + j) hKj_ge_k2) hf_cont
    have herrX : |finsetSaaObj F (I (K + j)) ξ (x (K + j)) - f (x (K + j))| ≤ e (K + j) :=
      abs_sub_le_saaSupErrorFun hbdd_k (hx_mem (K + j))
    have hfy_le : f y ≤ f (x (K + j)) := by linarith [hfx_sub_fy (K + j) hKj_ge_k0]
    have hone := sps_one_step_sq_le_of_le (htraj.x_succ (K + j)) hy (htraj.alpha_nonneg (K + j))
      htraj.zetaUnder_pos.le (htraj.zeta_mem (K + j)).1 (htraj.zeta_mem (K + j)).2
      (htraj.gBar_mem (K + j)) (hg (K + j)) (le_rfl : eY (K + j) ≤ eY (K + j)) herrX hfy_le
    have hα_nonneg : 0 ≤ alpha (K + j) := htraj.alpha_nonneg (K + j)
    have hdesc : 2 * alpha (K + j) * zetaUnder * δ ≤
        2 * alpha (K + j) * zetaUnder * (f (x (K + j)) - f y) :=
      mul_le_mul_of_nonneg_left (hfx_sub_fy (K + j) hKj_ge_k0)
        (mul_nonneg (mul_nonneg zero_le_two hα_nonneg) htraj.zetaUnder_pos.le)
    have herr_bd := hk₁ (K + j) hKj_ge_k1
    have hmul_bd :
        alpha (K + j) * (2 * zetaBar * (e (K + j) + eY (K + j)) +
          alpha (K + j) * zetaBar ^ 2 * G ^ 2 - 2 * zetaUnder * δ) ≤
          alpha (K + j) * (-(zetaUnder * δ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hα_nonneg
    linarith
  have hsum_bd : ∀ s : ℕ,
      ∑ j ∈ Finset.range s, alpha (K + j) ≤ ‖x K - y‖ ^ 2 / (zetaUnder * δ) := by
    intro s
    have htele := sq_norm_add_le_of_step (fun j ↦ x (K + j)) y
      (fun j ↦ -(zetaUnder * δ) * alpha (K + j)) hstep 0 s
    simp only [zero_add, add_zero] at htele
    rw [← Finset.mul_sum] at htele
    have hsq_nonneg : 0 ≤ ‖x (K + s) - y‖ ^ 2 := sq_nonneg _
    rw [le_div_iff₀ hthresh]
    linarith
  have hsum_shift : Summable (fun j : ℕ ↦ alpha (j + K)) := by
    have hbd : Summable (fun j : ℕ ↦ alpha (K + j)) :=
      summable_of_sum_range_le (fun j ↦ htraj.alpha_nonneg (K + j)) hsum_bd
    simpa only [add_comm] using hbd
  exact (not_summable_sps_alpha htraj) ((summable_nat_add_iff K).mp hsum_shift)

private lemma exists_upper_bound_on_bounded {n : ℕ} {ΩBar : Set (Euc n)}
    (hbdd_set : Bornology.IsBounded ΩBar) {x : ℕ → Euc n} (hx_mem : ∀ k, x k ∈ ΩBar)
    {f : Euc n → ℝ} (hf_cont : Continuous f) :
    ∃ M : ℝ, ∀ k : ℕ, f (x k) ≤ M := by
  obtain ⟨M, hM⟩ := (hbdd_set.isCompact_closure.image_of_continuousOn
    hf_cont.continuousOn).bddAbove
  exact ⟨M, fun k ↦ hM ⟨x k, subset_closure (hx_mem k), rfl⟩⟩

private lemma det_sps_liminf_eq_optVal_eventually {n m : ℕ} {Ω ΩBar : Set (Euc n)}
    {F : Euc n → Euc m → ℝ} {ξ : ℕ → Euc m} {C₁ C₂ zetaUnder zetaBar : ℝ}
    {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ} {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ}
    {f : Euc n → ℝ}
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I)
    (hsub : ΩBar ⊆ Ω) (hbdd_set : Bornology.IsBounded ΩBar) (hx_mem : ∀ k, x k ∈ ΩBar)
    (hf_cont : Continuous f) (hfN_cont : ∀ᶠ k in atTop, Continuous (finsetSaaObj F (I k) ξ))
    (hbdd_f : BddBelow (f '' Ω)) (hg_bdd : ∃ G, ∀ k, ‖gBar k‖ ≤ G)
    (herr_unif : Tendsto (fun k ↦ saaSupErrorFun ΩBar (finsetSaaObj F (I k) ξ) f) atTop (𝓝 0))
    (herr_pt : ∀ y ∈ Ω, Tendsto (fun k ↦ |finsetSaaObj F (I k) ξ y - f y|) atTop (𝓝 0)) :
    Filter.liminf (fun k ↦ f (x k)) atTop = optVal Ω f := by
  obtain ⟨M, hM⟩ := exists_upper_bound_on_bounded hbdd_set hx_mem hf_cont
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop (fun k ↦ f (x k)) :=
    ⟨optVal Ω f, eventually_atTop.mpr ⟨0, fun k _ ↦ optVal_le_of_mem hbdd_f (hsub (hx_mem k))⟩⟩
  have hcobdd_ge : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ f (x k)) :=
    ⟨M, fun _ ha ↦ let ⟨N, hN⟩ := eventually_atTop.mp ha; le_trans (hN N le_rfl) (hM N)⟩
  have hfreq : ∀ ε > 0, ∃ᶠ k in atTop, f (x k) < optVal Ω f + ε :=
    det_sps_frequently_lt_eventually htraj hsub hbdd_set hx_mem hf_cont hfN_cont hg_bdd
      herr_unif herr_pt
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hle : Filter.liminf (fun k ↦ f (x k)) atTop ≤ optVal Ω f + (ε / 2) :=
      Filter.liminf_le_of_frequently_le ((hfreq (ε / 2) (half_pos hε)).mono fun _ h ↦ h.le)
        hbdd_ge
    linarith
  · exact Filter.le_liminf_of_le hcobdd_ge
      (eventually_atTop.mpr ⟨0, fun k _ ↦ optVal_le_of_mem hbdd_f (hsub (hx_mem k))⟩)

/-- Deterministic sample-path `liminf` optimality: on any bounded subset `ΩBar ⊆ Ω` containing
the iterates `{x_k}`, uniform SAA error convergence on `ΩBar` and pointwise convergence on `Ω`
imply `Filter.liminf (fun k ↦ f (x k)) atTop = optVal Ω f`. -/
theorem det_sps_liminf_eq_optVal {n m : ℕ} {Ω ΩBar : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {ξ : ℕ → Euc m} {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ}
    {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ} {f : Euc n → ℝ}
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I)
    (hsub : ΩBar ⊆ Ω) (hbdd_set : Bornology.IsBounded ΩBar) (hx_mem : ∀ k, x k ∈ ΩBar)
    (hf_cont : Continuous f) (hfN_cont : ∀ k, Continuous (finsetSaaObj F (I k) ξ))
    (hbdd_f : BddBelow (f '' Ω)) (hg_bdd : ∃ G, ∀ k, ‖gBar k‖ ≤ G)
    (herr_unif : Tendsto (fun k ↦ saaSupErrorFun ΩBar (finsetSaaObj F (I k) ξ) f) atTop (𝓝 0))
    (herr_pt : ∀ y ∈ Ω, Tendsto (fun k ↦ |finsetSaaObj F (I k) ξ y - f y|) atTop (𝓝 0)) :
    Filter.liminf (fun k ↦ f (x k)) atTop = optVal Ω f :=
  det_sps_liminf_eq_optVal_eventually htraj hsub hbdd_set hx_mem hf_cont
    (Eventually.of_forall hfN_cont) hbdd_f hg_bdd herr_unif herr_pt

/-- Deterministic sample-path frequent suboptimality gap bound: under uniform SAA error
convergence on `ΩBar` and pointwise convergence on `Ω`, `f (x k) < optVal Ω f + ε` holds
frequently for every `ε > 0`. -/
theorem det_sps_frequently_lt {n m : ℕ} {Ω ΩBar : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {ξ : ℕ → Euc m} {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ}
    {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ} {f : Euc n → ℝ}
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I)
    (hsub : ΩBar ⊆ Ω) (hbdd_set : Bornology.IsBounded ΩBar) (hx_mem : ∀ k, x k ∈ ΩBar)
    (hf_cont : Continuous f) (hfN_cont : ∀ k, Continuous (finsetSaaObj F (I k) ξ))
    (hg_bdd : ∃ G, ∀ k, ‖gBar k‖ ≤ G)
    (herr_unif : Tendsto (fun k ↦ saaSupErrorFun ΩBar (finsetSaaObj F (I k) ξ) f) atTop (𝓝 0))
    (herr_pt : ∀ y ∈ Ω, Tendsto (fun k ↦ |finsetSaaObj F (I k) ξ y - f y|) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ᶠ k in atTop, f (x k) < optVal Ω f + ε :=
  det_sps_frequently_lt_eventually htraj hsub hbdd_set hx_mem hf_cont
    (Eventually.of_forall hfN_cont) hg_bdd herr_unif herr_pt

private lemma exists_subseq_tendsto_solSet {n : ℕ} {Ω ΩBar : Set (Euc n)}
    (hΩ_closed : IsClosed Ω) (hsub : ΩBar ⊆ Ω) (hbdd_set : Bornology.IsBounded ΩBar)
    {x : ℕ → Euc n} (hx_mem : ∀ k, x k ∈ ΩBar) {f : Euc n → ℝ} (hf_cont : Continuous f)
    (hbdd_f : BddBelow (f '' Ω))
    (hliminf : Filter.liminf (fun k ↦ f (x k)) atTop = optVal Ω f) :
    ∃ xStar ∈ solSet Ω f, xStar ∈ closure ΩBar ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i ↦ x (φ i)) atTop (𝓝 xStar) := by
  obtain ⟨M, hM⟩ := exists_upper_bound_on_bounded hbdd_set hx_mem hf_cont
  have hcobdd_ge : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ f (x k)) :=
    ⟨M, fun _ ha ↦ let ⟨N, hN⟩ := eventually_atTop.mp ha; le_trans (hN N le_rfl) (hM N)⟩
  have hfreq : ∀ m : ℕ, ∃ᶠ k in atTop, f (x k) < optVal Ω f + 1 / ((m : ℝ) + 1) := by
    intro m
    have hlt : Filter.liminf (fun k ↦ f (x k)) atTop < optVal Ω f + 1 / ((m : ℝ) + 1) := by
      rw [hliminf]
      exact lt_add_of_pos_right _ (by positivity)
    exact Filter.frequently_lt_of_liminf_lt hcobdd_ge hlt
  have hex : ∀ m N : ℕ, ∃ k ≥ N, f (x k) < optVal Ω f + 1 / ((m : ℝ) + 1) :=
    fun m N ↦ (hfreq m).forall_exists_of_atTop N
  let ψ : ℕ → ℕ := Nat.rec
    (Nat.find (hex 0 0))
    (fun m prev ↦ Nat.find (hex (m + 1) (prev + 1)))
  have hψ_strict : StrictMono ψ := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    exact (Nat.find_spec (hex (m + 1) (ψ m + 1))).1
  have hψ_lt : ∀ m : ℕ, f (x (ψ m)) < optVal Ω f + 1 / ((m : ℝ) + 1) := by
    intro m
    cases m with
    | zero => exact (Nat.find_spec (hex 0 0)).2
    | succ m => exact (Nat.find_spec (hex (m + 1) (ψ m + 1))).2
  have hψ_lim : Tendsto (fun m : ℕ ↦ f (x (ψ m))) atTop (𝓝 (optVal Ω f)) := by
    have htop : Tendsto (fun m : ℕ ↦ optVal Ω f + 1 / ((m : ℝ) + 1)) atTop (𝓝 (optVal Ω f)) := by
      have h0 : optVal Ω f + 0 = optVal Ω f := add_zero _
      nth_rw 2 [← h0]
      exact tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun m ↦ optVal_le_of_mem hbdd_f (hsub (hx_mem (ψ m))))
      (fun m ↦ (hψ_lt m).le)
  obtain ⟨xStar, hxStar_cl, χ, hχ_strict, hχ_lim⟩ :=
    hbdd_set.isCompact_closure.tendsto_subseq (fun m ↦ subset_closure (hx_mem (ψ m)))
  have hxStar_mem : xStar ∈ Ω :=
    hΩ_closed.mem_of_tendsto hχ_lim (Eventually.of_forall fun i ↦ hsub (hx_mem (ψ (χ i))))
  have hf_lim1 : Tendsto (fun i : ℕ ↦ f (x (ψ (χ i)))) atTop (𝓝 (f xStar)) :=
    hf_cont.continuousAt.tendsto.comp hχ_lim
  have hf_lim2 : Tendsto (fun i : ℕ ↦ f (x (ψ (χ i)))) atTop (𝓝 (optVal Ω f)) :=
    hψ_lim.comp hχ_strict.tendsto_atTop
  have hfxStar : f xStar = optVal Ω f := tendsto_nhds_unique hf_lim1 hf_lim2
  exact ⟨xStar, ⟨hxStar_mem, hfxStar⟩, hxStar_cl, ψ ∘ χ, hψ_strict.comp hχ_strict, hχ_lim⟩

private lemma det_sps_tendsto_solSet_eventually {n m : ℕ} {Ω ΩBar : Set (Euc n)}
    {F : Euc n → Euc m → ℝ} {ξ : ℕ → Euc m} {C₁ C₂ zetaUnder zetaBar : ℝ}
    {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ} {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ}
    {f : Euc n → ℝ}
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I)
    (hsub : ΩBar ⊆ Ω) (hbdd_set : Bornology.IsBounded ΩBar) (hx_mem : ∀ k, x k ∈ ΩBar)
    (hf_cont : Continuous f) (hfN_cont : ∀ᶠ k in atTop, Continuous (finsetSaaObj F (I k) ξ))
    (hbdd_f : BddBelow (f '' Ω)) (hg_bdd : ∃ G, ∀ k, ‖gBar k‖ ≤ G)
    (hliminf : Filter.liminf (fun k ↦ f (x k)) atTop = optVal Ω f)
    (herr_sum : Summable
      (fun k : ℕ ↦ saaSupErrorFun ΩBar (finsetSaaObj F (I (k + 1)) ξ) f / ((k : ℝ) + 1))) :
    ∃ xStar ∈ solSet Ω f, Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨xStar, hxStar, hxStar_cl, φ, hφ_strict, hφ_lim⟩ :=
    exists_subseq_tendsto_solSet htraj.omega_closed hsub hbdd_set hx_mem hf_cont hbdd_f hliminf
  refine ⟨xStar, hxStar, ?_⟩
  obtain ⟨G, hg⟩ := hg_bdd
  obtain ⟨k₀, hk₀_cont⟩ := eventually_atTop.mp hfN_cont
  let e : ℕ → ℝ := fun k ↦ saaSupErrorFun ΩBar (finsetSaaObj F (I k) ξ) f
  let d : ℕ → ℝ := fun k ↦
    4 * C₂ * zetaBar * (e (k + 1) / ((k : ℝ) + 1)) + alpha (k + 1) ^ 2 * zetaBar ^ 2 * G ^ 2
  have hd_nonneg : ∀ k : ℕ, 0 ≤ d k := by
    intro k
    have he_nonneg : 0 ≤ e (k + 1) := saaSupErrorFun_nonneg ΩBar _ _
    have hζ_nonneg : 0 ≤ zetaBar := le_trans htraj.zetaUnder_pos.le htraj.zetaUnder_le_zetaBar
    have hc2_nonneg : 0 ≤ C₂ := le_trans zero_le_one htraj.one_lt_c2.le
    positivity
  have hd_sum : Summable d := by
    have h1 : Summable (fun k : ℕ ↦ 4 * C₂ * zetaBar * (e (k + 1) / ((k : ℝ) + 1))) :=
      herr_sum.mul_left (4 * C₂ * zetaBar)
    have h2 : Summable (fun k : ℕ ↦ alpha (k + 1) ^ 2 * zetaBar ^ 2 * G ^ 2) := by
      have hsq : Summable (fun k : ℕ ↦ alpha (k + 1) ^ 2) :=
        (summable_nat_add_iff 1).mpr (summable_sps_alpha_sq htraj)
      simpa [mul_assoc] using hsq.mul_right (zetaBar ^ 2 * G ^ 2)
    exact h1.add h2
  have hstep : ∀ k ≥ k₀, ‖x (k + 2) - xStar‖ ^ 2 ≤ ‖x (k + 1) - xStar‖ ^ 2 + d k := by
    intro k hk
    have hk1_cont := hk₀_cont (k + 1) (Nat.le_succ_of_le hk)
    have hbdd_cl := bddAbove_saaSupErrorFun_of_isCompact hbdd_set.isCompact_closure
      hk1_cont.continuousOn hf_cont.continuousOn
    have hcl_eq : saaSupErrorFun (closure ΩBar) (finsetSaaObj F (I (k + 1)) ξ) f = e (k + 1) :=
      saaSupErrorFun_closure hbdd_set hk1_cont hf_cont
    have herrY : |finsetSaaObj F (I (k + 1)) ξ xStar - f xStar| ≤ e (k + 1) := by
      rw [← hcl_eq]
      exact abs_sub_le_saaSupErrorFun hbdd_cl hxStar_cl
    have herrX : |finsetSaaObj F (I (k + 1)) ξ (x (k + 1)) - f (x (k + 1))| ≤ e (k + 1) := by
      rw [← hcl_eq]
      exact abs_sub_le_saaSupErrorFun hbdd_cl (subset_closure (hx_mem (k + 1)))
    have hfy : f xStar ≤ f (x (k + 1)) :=
      le_of_mem_solSet hbdd_f hxStar (hsub (hx_mem (k + 1)))
    have hone := sps_one_step_sq_le_of_le (htraj.x_succ (k + 1)) hxStar.1
      (htraj.alpha_nonneg (k + 1)) htraj.zetaUnder_pos.le (htraj.zeta_mem (k + 1)).1
      (htraj.zeta_mem (k + 1)).2 (htraj.gBar_mem (k + 1)) (hg (k + 1)) herrY herrX hfy
    have hdesc_nonneg : 0 ≤ 2 * alpha (k + 1) * zetaUnder * (f (x (k + 1)) - f xStar) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (htraj.alpha_nonneg (k + 1)))
        htraj.zetaUnder_pos.le) (sub_nonneg.mpr hfy)
    have hα_le : alpha (k + 1) ≤ C₂ / ((k : ℝ) + 1) := by
      have hmem := (htraj.alpha_mem (k + 1) (Nat.succ_pos k)).2
      simpa [Nat.cast_add, Nat.cast_one] using hmem
    have he_nonneg : 0 ≤ e (k + 1) := saaSupErrorFun_nonneg ΩBar _ _
    have hζ_nonneg : 0 ≤ zetaBar := le_trans htraj.zetaUnder_pos.le htraj.zetaUnder_le_zetaBar
    have herr_mul :
        2 * alpha (k + 1) * zetaBar * (e (k + 1) + e (k + 1)) ≤
          4 * C₂ * zetaBar * (e (k + 1) / ((k : ℝ) + 1)) := by
      calc
        2 * alpha (k + 1) * zetaBar * (e (k + 1) + e (k + 1))
            = 4 * zetaBar * e (k + 1) * alpha (k + 1) := by ring
        _ ≤ 4 * zetaBar * e (k + 1) * (C₂ / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hα_le (by positivity)
        _ = 4 * C₂ * zetaBar * (e (k + 1) / ((k : ℝ) + 1)) := by ring
    dsimp only [d]
    linarith
  have hnorm_sq : Tendsto (fun k : ℕ ↦ ‖x k - xStar‖ ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hφ_norm : Tendsto (fun i : ℕ ↦ ‖x (φ i) - xStar‖ ^ 2) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ‖xStar - xStar‖ ^ 2 := by simp
      rw [h0]
      exact ((hφ_lim.sub tendsto_const_nhds).norm).pow 2
    obtain ⟨i₁, hi₁⟩ := Metric.tendsto_atTop.mp hφ_norm (ε / 2) (half_pos hε)
    have htail : Tendsto (fun m : ℕ ↦ ∑' j : ℕ, d (j + m)) atTop (𝓝 0) :=
      tendsto_sum_nat_add d
    obtain ⟨m₁, hm₁⟩ := Metric.tendsto_atTop.mp htail (ε / 2) (half_pos hε)
    obtain ⟨i₂, hi₂⟩ := eventually_atTop.mp
      (hφ_strict.tendsto_atTop.eventually_ge_atTop (max m₁ k₀ + 1))
    let i : ℕ := max i₁ i₂
    let K : ℕ := φ i
    have hK_ge : max m₁ k₀ + 1 ≤ K := hi₂ i (le_max_right i₁ i₂)
    let M : ℕ := K - 1
    have hKM : K = M + 1 := (Nat.sub_add_cancel (le_trans (Nat.le_add_left 1 _) hK_ge)).symm
    have hM_ge : m₁ ≤ M := le_trans (le_max_left m₁ k₀) (Nat.le_sub_of_add_le hK_ge)
    have hk₀_M : k₀ ≤ M := le_trans (le_max_right m₁ k₀) (Nat.le_sub_of_add_le hK_ge)
    refine ⟨K, fun k hk ↦ ?_⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
    have htele := sq_norm_add_le_of_step (fun j ↦ x (M + j + 1)) xStar (fun j ↦ d (M + j))
      (fun j ↦ hstep (M + j) (le_trans hk₀_M (Nat.le_add_right M j))) 0 s
    simp only [zero_add, add_zero] at htele
    have htsum : ∑ j ∈ Finset.range s, d (M + j) ≤ ∑' j : ℕ, d (j + M) := by
      have hsum_eq : ∑ j ∈ Finset.range s, d (M + j) = ∑ j ∈ Finset.range s, d (j + M) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [add_comm]
      rw [hsum_eq]
      exact Summable.sum_le_tsum (Finset.range s) (fun j _ ↦ hd_nonneg (j + M))
        ((summable_nat_add_iff M).mpr hd_sum)
    have h1 : ‖x (M + 1) - xStar‖ ^ 2 < ε / 2 := by
      rw [← hKM]
      simpa [Real.dist_eq, sub_zero] using hi₁ i (le_max_left i₁ i₂)
    have h2 : ∑' j : ℕ, d (j + M) < ε / 2 := by
      have hpos : 0 ≤ ∑' j : ℕ, d (j + M) := tsum_nonneg fun j ↦ hd_nonneg (j + M)
      have hdist := hm₁ M hM_ge
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hpos] at hdist
    have hlt : ‖x (K + s) - xStar‖ ^ 2 < ε := by
      have hks : K + s = M + s + 1 := by omega
      rw [hks]
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    exact hlt
  have hnorm : Tendsto (fun k : ℕ ↦ ‖x k - xStar‖) atTop (𝓝 0) := by
    have hsqrt := hnorm_sq.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Deterministic sample-path iterate convergence: if the iterates `{x_k}` remain in a bounded
subset `ΩBar ⊆ Ω`, `liminf_{k → ∞} f(x_k) = optVal Ω f`, and the weighted uniform SAA errors on
`ΩBar` satisfy `∑_{k=0}^∞ e_{k+1} / (k + 1) < ∞`, then `{x_k}` converges to some optimal
solution `xStar ∈ solSet Ω f`. -/
theorem det_sps_tendsto_solSet {n m : ℕ} {Ω ΩBar : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {ξ : ℕ → Euc m} {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ}
    {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ} {f : Euc n → ℝ}
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I)
    (hsub : ΩBar ⊆ Ω) (hbdd_set : Bornology.IsBounded ΩBar) (hx_mem : ∀ k, x k ∈ ΩBar)
    (hf_cont : Continuous f) (hfN_cont : ∀ k, Continuous (finsetSaaObj F (I k) ξ))
    (hbdd_f : BddBelow (f '' Ω)) (hg_bdd : ∃ G, ∀ k, ‖gBar k‖ ≤ G)
    (hliminf : Filter.liminf (fun k ↦ f (x k)) atTop = optVal Ω f)
    (herr_sum : Summable
      (fun k : ℕ ↦ saaSupErrorFun ΩBar (finsetSaaObj F (I (k + 1)) ξ) f / ((k : ℝ) + 1))) :
    ∃ xStar ∈ solSet Ω f, Tendsto x atTop (𝓝 xStar) :=
  det_sps_tendsto_solSet_eventually htraj hsub hbdd_set hx_mem hf_cont
    (Eventually.of_forall hfN_cont) hbdd_f hg_bdd hliminf herr_sum

end DeterministicConvergenceCore

/-! ### Main Convergence Theorems of Section 3 -/

section MainConvergenceTheorems

private lemma isProbabilityMeasure_of_map_eq {ΩProb Ξ : Type*} [MeasurableSpace ΩProb]
    [MeasurableSpace Ξ] {μ : Measure ΩProb} [IsProbabilityMeasure μ] {P : Measure Ξ}
    {X : ΩProb → Ξ} (hX : Measurable X) (hmap : μ.map X = P) :
    IsProbabilityMeasure P :=
  ⟨by rw [← hmap, Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma tendsto_abs_sub_of_singleton_ulln {n m : ℕ} {F : Euc n → Euc m → ℝ}
    {P : Measure (Euc m)} (hA : AssumptionA1 F P) {ξ : ℕ → Euc m} {N : ℕ → ℕ}
    (hω : ∀ S : Set (Euc n), Bornology.IsBounded S →
      ∀ M : ℕ → ℕ, (∀ k, 0 < M k) → Tendsto M atTop atTop →
        Tendsto (fun k ↦ saaSupError S F P (Finset.range (M k)) ξ) atTop (𝓝 0))
    (hN_pos : ∀ k, 0 < N k) (hN_top : Tendsto N atTop atTop) (y : Euc n) :
    Tendsto (fun k ↦ |finsetSaaObj F (Finset.range (N k)) ξ y - expectedObj F P y|)
      atTop (𝓝 0) := by
  have hsing := hω {y} (@Bornology.isBounded_singleton _ _ y) N hN_pos hN_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsing
    (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
  have hfN_cont : Continuous (finsetSaaObj F (Finset.range (N k)) ξ) :=
    continuous_finsetSaaObj F (Finset.range (N k)) ξ (fun i _ ↦ hA.continuous_arg (ξ i))
  have hbdd_k := bddAbove_saaSupErrorFun_of_isBounded (@Bornology.isBounded_singleton _ _ y)
    hfN_cont hA.continuous_expectedObj
  exact abs_sub_le_saaSupErrorFun hbdd_k (Set.mem_singleton y)

private lemma det_sps_liminf_of_ulln {n m : ℕ} {Ω S : Set (Euc n)}
    {F : Euc n → Euc m → ℝ} {P : Measure (Euc m)} (hA : AssumptionA1 F P)
    {ξ : ℕ → Euc m} {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ}
    {gBar gNext : ℕ → Euc n} {N : ℕ → ℕ}
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext
      (fun k ↦ Finset.range (N k)))
    (hsub : S ⊆ Ω) (hS_bdd : Bornology.IsBounded S) (hx_mem : ∀ k, x k ∈ S)
    (hbdd_f : BddBelow (expectedObj F P '' Ω)) (hg_bdd : ∃ G, ∀ k, ‖gBar k‖ ≤ G)
    (hω : ∀ T : Set (Euc n), Bornology.IsBounded T →
      ∀ M : ℕ → ℕ, (∀ k, 0 < M k) → Tendsto M atTop atTop →
        Tendsto (fun k ↦ saaSupError T F P (Finset.range (M k)) ξ) atTop (𝓝 0))
    (hN_pos : ∀ k, 0 < N k) (hN_top : Tendsto N atTop atTop) :
    Filter.liminf (fun k ↦ expectedObj F P (x k)) atTop = optVal Ω (expectedObj F P) := by
  have hf_cont : Continuous (expectedObj F P) := hA.continuous_expectedObj
  have hfN_cont : ∀ k, Continuous (finsetSaaObj F (Finset.range (N k)) ξ) :=
    fun k ↦ continuous_finsetSaaObj F (Finset.range (N k)) ξ (fun i _ ↦ hA.continuous_arg (ξ i))
  have herr_unif : Tendsto
      (fun k ↦ saaSupErrorFun S (finsetSaaObj F (Finset.range (N k)) ξ) (expectedObj F P))
      atTop (𝓝 0) :=
    hω S hS_bdd N hN_pos hN_top
  have herr_pt : ∀ y ∈ Ω, Tendsto
      (fun k ↦ |finsetSaaObj F (Finset.range (N k)) ξ y - expectedObj F P y|) atTop (𝓝 0) :=
    fun y _ ↦ tendsto_abs_sub_of_singleton_ulln hA hω hN_pos hN_top y
  exact det_sps_liminf_eq_optVal htraj hsub hS_bdd hx_mem hf_cont hfN_cont hbdd_f hg_bdd
    herr_unif herr_pt

/-! #### Theorem 3.1: Compact Convex Feasible Set -/

/-- Almost-sure `liminf` optimality for Algorithm SPS on a compact convex feasible set `Ω`
under Assumption A1 when sample sizes `N k ω > 0` diverge to `∞` almost surely and chosen
subgradients are uniformly bounded. -/
theorem sps_liminf_eq_optVal_compact {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {P : Measure (Euc m)} (hA : AssumptionA1 F P) (hΩ_comp : IsCompact Ω)
    {ΩProb : Type*} [MeasurableSpace ΩProb] {μ : Measure ΩProb}
    {ξ : ℕ → ΩProb → Euc m} (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_map : ∀ i, μ.map (ξ i) = P) (hξ_indep : Pairwise fun i j ↦ ξ i ⟂ᵢ[μ] ξ j)
    {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → ΩProb → Euc n} {alpha zeta : ℕ → ΩProb → ℝ}
    {gBar gNext : ℕ → ΩProb → Euc n} {N : ℕ → ΩProb → ℕ}
    (htraj : ∀ ω, IsSPSTraj Ω F (fun i ↦ ξ i ω) C₁ C₂ zetaUnder zetaBar
      (x · ω) (alpha · ω) (zeta · ω) (gBar · ω) (gNext · ω) (fun k ↦ Finset.range (N k ω)))
    (hN_pos : ∀ k ω, 0 < N k ω) (hN_top : ∀ᵐ ω ∂μ, Tendsto (N · ω) atTop atTop)
    (hg_bdd : ∃ G, ∀ k ω, ‖gBar k ω‖ ≤ G) :
    ∀ᵐ ω ∂μ,
      Filter.liminf (fun k ↦ expectedObj F P (x k ω)) atTop = optVal Ω (expectedObj F P) := by
  have hulln := shapiro_ulln_vss F P hA hξ_meas hξ_map hξ_indep
  have hbdd_f : BddBelow (expectedObj F P '' Ω) :=
    bddBelow_image_of_compact hΩ_comp hA.continuous_expectedObj.continuousOn
  obtain ⟨G, hg⟩ := hg_bdd
  filter_upwards [hulln, hN_top] with ω hω hN_ω
  exact det_sps_liminf_of_ulln hA (htraj ω) Subset.rfl hΩ_comp.isBounded (htraj ω).x_mem
    hbdd_f ⟨G, fun k ↦ hg k ω⟩ hω (fun k ↦ hN_pos k ω) hN_ω

/-- Almost-sure iterate convergence to the solution set for Algorithm SPS on a compact convex
feasible set `Ω` under Assumption A1 when `N k ω > 0` diverges almost surely and the weighted
uniform SAA errors on `Ω` are almost surely summable. -/
theorem sps_tendsto_solSet_compact {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {P : Measure (Euc m)} (hA : AssumptionA1 F P) (hΩ_comp : IsCompact Ω)
    {ΩProb : Type*} [MeasurableSpace ΩProb] {μ : Measure ΩProb}
    {ξ : ℕ → ΩProb → Euc m} (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_map : ∀ i, μ.map (ξ i) = P) (hξ_indep : Pairwise fun i j ↦ ξ i ⟂ᵢ[μ] ξ j)
    {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → ΩProb → Euc n} {alpha zeta : ℕ → ΩProb → ℝ}
    {gBar gNext : ℕ → ΩProb → Euc n} {N : ℕ → ΩProb → ℕ}
    (htraj : ∀ ω, IsSPSTraj Ω F (fun i ↦ ξ i ω) C₁ C₂ zetaUnder zetaBar
      (x · ω) (alpha · ω) (zeta · ω) (gBar · ω) (gNext · ω) (fun k ↦ Finset.range (N k ω)))
    (hN_pos : ∀ k ω, 0 < N k ω) (hN_top : ∀ᵐ ω ∂μ, Tendsto (N · ω) atTop atTop)
    (hg_bdd : ∃ G, ∀ k ω, ‖gBar k ω‖ ≤ G)
    (herr_sum : ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦
      saaSupError Ω F P (Finset.range (N (k + 1) ω)) (fun i ↦ ξ i ω) / ((k : ℝ) + 1))) :
    ∀ᵐ ω ∂μ, ∃ xStar ∈ solSet Ω (expectedObj F P), Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar) := by
  have hliminf := sps_liminf_eq_optVal_compact hA hΩ_comp hξ_meas hξ_map hξ_indep htraj
    hN_pos hN_top hg_bdd
  have hf_cont : Continuous (expectedObj F P) := hA.continuous_expectedObj
  have hbdd_f : BddBelow (expectedObj F P '' Ω) :=
    bddBelow_image_of_compact hΩ_comp hf_cont.continuousOn
  obtain ⟨G, hg⟩ := hg_bdd
  filter_upwards [hliminf, herr_sum] with ω hlim_ω herr_ω
  have hfN_cont : ∀ k, Continuous (finsetSaaObj F (Finset.range (N k ω)) (fun i ↦ ξ i ω)) :=
    fun k ↦ continuous_finsetSaaObj F (Finset.range (N k ω)) (fun i ↦ ξ i ω)
      (fun i _ ↦ hA.continuous_arg (ξ i ω))
  exact det_sps_tendsto_solSet (htraj ω) Subset.rfl hΩ_comp.isBounded (htraj ω).x_mem
    hf_cont hfN_cont hbdd_f ⟨G, fun k ↦ hg k ω⟩ hlim_ω herr_ω

/-- Combined almost-sure convergence theorem for Algorithm SPS on a compact convex feasible set
`Ω` under Assumption A1: `liminf` optimality holds unconditionally when `N k ω → ∞` a.s., and
iterate convergence to `solSet Ω (expectedObj F P)` holds when the weighted uniform SAA errors are
almost surely summable. -/
theorem sps_convergence_compact {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {P : Measure (Euc m)} (hA : AssumptionA1 F P) (hΩ_comp : IsCompact Ω)
    {ΩProb : Type*} [MeasurableSpace ΩProb] {μ : Measure ΩProb}
    {ξ : ℕ → ΩProb → Euc m} (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_map : ∀ i, μ.map (ξ i) = P) (hξ_indep : Pairwise fun i j ↦ ξ i ⟂ᵢ[μ] ξ j)
    {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → ΩProb → Euc n} {alpha zeta : ℕ → ΩProb → ℝ}
    {gBar gNext : ℕ → ΩProb → Euc n} {N : ℕ → ΩProb → ℕ}
    (htraj : ∀ ω, IsSPSTraj Ω F (fun i ↦ ξ i ω) C₁ C₂ zetaUnder zetaBar
      (x · ω) (alpha · ω) (zeta · ω) (gBar · ω) (gNext · ω) (fun k ↦ Finset.range (N k ω)))
    (hN_pos : ∀ k ω, 0 < N k ω) (hN_top : ∀ᵐ ω ∂μ, Tendsto (N · ω) atTop atTop)
    (hg_bdd : ∃ G, ∀ k ω, ‖gBar k ω‖ ≤ G) :
    (∀ᵐ ω ∂μ,
      Filter.liminf (fun k ↦ expectedObj F P (x k ω)) atTop = optVal Ω (expectedObj F P)) ∧
    ((∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦
      saaSupError Ω F P (Finset.range (N (k + 1) ω)) (fun i ↦ ξ i ω) / ((k : ℝ) + 1))) →
      ∀ᵐ ω ∂μ,
        ∃ xStar ∈ solSet Ω (expectedObj F P), Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar)) :=
  ⟨sps_liminf_eq_optVal_compact hA hΩ_comp hξ_meas hξ_map hξ_indep htraj hN_pos hN_top hg_bdd,
   sps_tendsto_solSet_compact hA hΩ_comp hξ_meas hξ_map hξ_indep htraj hN_pos hN_top hg_bdd⟩

/-! #### Corollary 3.2: Finite-Sum Optimization Problems -/

/-- Every continuous globally convex function `h : Euc n → ℝ` has uniformly bounded Hilbert
subgradients over any compact set `Ω : Set (Euc n)`. -/
theorem exists_subgrad_bound_of_isCompact_convexOn {n : ℕ} {Ω : Set (Euc n)}
    (hΩ : IsCompact Ω) {h : Euc n → ℝ} (hh_cont : Continuous h)
    (hh_conv : ConvexOn ℝ Set.univ h) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Ω, ∀ g ∈ Optimization.hilbertSubdiff h x, ‖g‖ ≤ L := by
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_closedBall (0 : Euc n)
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  have hR1 : 0 ≤ R + 1 := by linarith
  have hΩ_sub : Ω ⊆ Metric.closedBall (0 : Euc n) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc n) (R + 3)).exists_bound_of_continuousOn
    hh_cont.continuousOn
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hM_bd : ∀ z ∈ Metric.ball (0 : Euc n) ((R + 1) + 2), |h z| ≤ M₀ := by
    intro z hz
    have hz_cl : z ∈ Metric.closedBall (0 : Euc n) (R + 3) := by
      have hball : Metric.ball (0 : Euc n) ((R + 1) + 2) = Metric.ball (0 : Euc n) (R + 3) := by
        ring_nf
      rw [hball] at hz
      exact Metric.ball_subset_closedBall hz
    have hz_norm : |h z| ≤ M := by simpa [Real.norm_eq_abs] using hM z hz_cl
    exact hz_norm.trans (le_max_left M 0)
  have hlip := ProbabilityTheory.lipschitz_on_closedBall_of_convexOn hR1 hM₀
    (hh_conv.subset (Set.subset_univ _) (convex_ball (0 : Euc n) ((R + 1) + 2))) hM_bd
  refine ⟨2 * M₀, mul_nonneg zero_le_two hM₀, fun x hx g hg ↦ ?_⟩
  rcases eq_or_ne g 0 with rfl | hg0
  · simp [mul_nonneg zero_le_two hM₀]
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    let t : ℝ := 1 / ‖g‖
    let y : Euc n := x + t • g
    have hy_sub : y - x = t • g := add_sub_cancel_left x (t • g)
    have hdist_yx : dist y x = 1 := by
      rw [dist_eq_norm, hy_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      dsimp only [t]
      rw [one_div_mul_cancel hg_pos.ne']
    have hle_R1 : R ≤ R + 1 := by linarith
    have hx_ball : x ∈ Metric.closedBall (0 : Euc n) (R + 1) :=
      Metric.closedBall_subset_closedBall hle_R1 (hΩ_sub hx)
    have hy_ball : y ∈ Metric.closedBall (0 : Euc n) (R + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx_norm : ‖x‖ ≤ R := by simpa [dist_zero_right] using hΩ_sub hx
      have hyx_norm : ‖y - x‖ = 1 := by simpa [dist_eq_norm] using hdist_yx
      calc
        ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le x (y - x)
        _ ≤ R + 1 := add_le_add hx_norm hyx_norm.le
    have hsub_ineq : ⟪g, y - x⟫_ℝ ≤ h y - h x := by
      linarith [Optimization.mem_hilbertSubdiff_iff.mp hg y]
    have hinner_eq : ⟪g, y - x⟫_ℝ = ‖g‖ := by
      rw [hy_sub, real_inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp only [t]
      field_simp [hg_pos.ne']
    have hlip_yx := hlip y hy_ball x hx_ball
    rw [hdist_yx, mul_one] at hlip_yx
    linarith [le_abs_self (h y - h x)]

/-- Deterministic convergence of Algorithm SPS on a finite-sum problem `saaObj F N ξ` over a
compact convex feasible set `Ω` once the full sample `Finset.range N` is eventually retained. -/
theorem sps_convergence_finiteSum {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {ξ : ℕ → Euc m} (hΩ_comp : IsCompact Ω)
    {N : ℕ} (hF_cont : ∀ i < N, Continuous (fun x ↦ F x (ξ i)))
    (hF_conv : ∀ i < N, ConvexOn ℝ Set.univ (fun x ↦ F x (ξ i)))
    {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ}
    {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ}
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I)
    (hI_event : ∃ k₀, ∀ k ≥ k₀, I k = Finset.range N) :
    ∃ xStar ∈ solSet Ω (saaObj F N ξ), Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨k₀, hk₀⟩ := hI_event
  let f : Euc n → ℝ := saaObj F N ξ
  have hf_cont : Continuous f :=
    continuous_saaObj F N ξ (fun i hi ↦ hF_cont i (Finset.mem_range.mp hi))
  have hf_conv : ConvexOn ℝ Set.univ f :=
    convexOn_saaObj convex_univ F N ξ (fun i hi ↦ hF_conv i (Finset.mem_range.mp hi))
  have hbdd_f : BddBelow (f '' Ω) := bddBelow_image_of_compact hΩ_comp hf_cont.continuousOn
  obtain ⟨G₁, _, hG₁⟩ := exists_subgrad_bound_of_isCompact_convexOn hΩ_comp hf_cont hf_conv
  have hne_range : (Finset.range (k₀ + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos k₀)⟩
  let G₀ : ℝ := (Finset.range (k₀ + 1)).sup' hne_range (fun k ↦ ‖gBar k‖)
  let G : ℝ := max G₀ G₁
  have hfun : ∀ k ≥ k₀, finsetSaaObj F (I k) ξ = f := by
    intro k hk
    ext z
    dsimp only [f]
    rw [hk₀ k hk, saaObj_eq_finsetSaaObj]
  have hg_bdd : ∃ G, ∀ k, ‖gBar k‖ ≤ G := by
    refine ⟨G, fun k ↦ ?_⟩
    by_cases hk : k < k₀
    · have hk_mem : k ∈ Finset.range (k₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)
      exact (Finset.le_sup' (fun j ↦ ‖gBar j‖) hk_mem).trans (le_max_left G₀ G₁)
    · have hk_ge : k₀ ≤ k := Nat.le_of_not_gt hk
      have hg_mem : gBar k ∈ Optimization.hilbertSubdiff f (x k) := by
        have hmem := htraj.gBar_mem k
        rwa [hfun k hk_ge] at hmem
      exact (hG₁ (x k) (htraj.x_mem k) (gBar k) hg_mem).trans (le_max_right G₀ G₁)
  have hfN_ev : ∀ᶠ k in atTop, Continuous (finsetSaaObj F (I k) ξ) := by
    refine eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩
    rw [hfun k hk]
    exact hf_cont
  have herr_unif : Tendsto (fun k ↦ saaSupErrorFun Ω (finsetSaaObj F (I k) ξ) f) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩)
    dsimp only
    rw [hfun k hk, saaSupErrorFun_self]
  have herr_pt : ∀ y ∈ Ω, Tendsto (fun k ↦ |finsetSaaObj F (I k) ξ y - f y|) atTop (𝓝 0) := by
    intro y _
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩)
    dsimp only
    rw [hfun k hk, sub_self, abs_zero]
  have hliminf : Filter.liminf (fun k ↦ f (x k)) atTop = optVal Ω f :=
    det_sps_liminf_eq_optVal_eventually htraj Subset.rfl hΩ_comp.isBounded htraj.x_mem
      hf_cont hfN_ev hbdd_f hg_bdd herr_unif herr_pt
  have herr_sum : Summable
      (fun k : ℕ ↦ saaSupErrorFun Ω (finsetSaaObj F (I (k + 1)) ξ) f / ((k : ℝ) + 1)) := by
    refine summable_of_ne_finset_zero (s := Finset.range k₀) fun k hk ↦ ?_
    have hk_ge : k₀ ≤ k := by
      by_contra hlt
      exact hk (Finset.mem_range.mpr (Nat.not_le.mp hlt))
    rw [hfun (k + 1) (Nat.le_succ_of_le hk_ge), saaSupErrorFun_self, zero_div]
  exact det_sps_tendsto_solSet_eventually htraj Subset.rfl hΩ_comp.isBounded htraj.x_mem
    hf_cont hfN_ev hbdd_f hg_bdd hliminf herr_sum

/-- Deterministic convergence of Algorithm SPS on an indexed finite-sum problem
`N⁻¹ * ∑ i ∈ Finset.range N, fᵢ i x` over a compact convex feasible set `Ω` once the full sample
`Finset.range N` is eventually retained. -/
theorem sps_convergence_finiteSum_family {n N : ℕ} (hN : 0 < N) (fᵢ : ℕ → Euc n → ℝ)
    (hfᵢ_cont : ∀ i < N, Continuous (fᵢ i))
    (hfᵢ_conv : ∀ i < N, ConvexOn ℝ Set.univ (fᵢ i))
    {Ω : Set (Euc n)} (hΩ_ne : Ω.Nonempty) (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    {C₁ C₂ zetaUnder zetaBar : ℝ} (hc1_pos : 0 < C₁) (hc1_lt : C₁ < 1) (hc2_gt : 1 < C₂)
    (hzu_pos : 0 < zetaUnder) (hzu_le : zetaUnder ≤ zetaBar)
    {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ} {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ}
    (hx0 : x 0 ∈ Ω) (hz0 : zeta 0 ∈ Set.Icc zetaUnder zetaBar)
    (hgBar : ∀ k, gBar k ∈ Optimization.hilbertSubdiff
      (fun z ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, fᵢ i z) (x k))
    (hα0 : 0 ≤ alpha 0)
    (hα : ∀ k : ℕ, k ≥ 1 → alpha k ∈ Set.Icc (C₁ / (k : ℝ)) (C₂ / (k : ℝ)))
    (hx_succ : ∀ k, x (k + 1) = Optimization.metricProj Ω (x k - (alpha k * zeta k) • gBar k))
    (hgNext : ∀ k, gNext k ∈ Optimization.hilbertSubdiff
      (fun z ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, fᵢ i z) (x (k + 1)))
    (hζ_succ : ∀ k,
      zeta (k + 1) = spectralCoeff zetaUnder zetaBar (x (k + 1) - x k) (gNext k - gBar k))
    (hI_event : ∃ k₀, (∀ k < k₀, (I k).Nonempty) ∧ ∀ k ≥ k₀, I k = Finset.range N) :
    ∃ xStar ∈ solSet Ω (fun z ↦ ((N : ℝ)⁻¹) * ∑ i ∈ Finset.range N, fᵢ i z),
      Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨k₀, hk₀_ne, hk₀_eq⟩ := hI_event
  let ξ : ℕ → Euc 1 := fun i ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![((i : ℕ) : ℝ)]
  let F : Euc n → Euc 1 → ℝ := fun z w ↦ fᵢ (Nat.floor (w 0)) z
  have hF_eval : ∀ (i : ℕ) (z : Euc n), F z (ξ i) = fᵢ i z := by
    intro i z
    have hcoord : (ξ i) 0 = ((i : ℕ) : ℝ) := rfl
    dsimp only [F]
    rw [hcoord, Nat.floor_natCast]
  have hfin_eq : ∀ J : Finset ℕ,
      finsetSaaObj F J ξ = fun z ↦ ((J.card : ℝ)⁻¹) * ∑ i ∈ J, fᵢ i z := by
    intro J
    ext z
    rw [finsetSaaObj_def]
    simp_rw [hF_eval]
  have hsaa_eq : saaObj F N ξ = fun z ↦ ((N : ℝ)⁻¹) * ∑ i ∈ Finset.range N, fᵢ i z := by
    ext z
    rw [saaObj_eq_finsetSaaObj, hfin_eq, Finset.card_range]
  have hI_ne : ∀ k, (I k).Nonempty := by
    intro k
    by_cases hk : k < k₀
    · exact hk₀_ne k hk
    · rw [hk₀_eq k (Nat.le_of_not_gt hk)]
      exact Finset.nonempty_range_iff.mpr hN.ne'
  have htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I :=
    { omega_nonempty := hΩ_ne
      omega_closed := hΩ_comp.isClosed
      omega_convex := hΩ_conv
      c1_pos := hc1_pos
      c1_lt_one := hc1_lt
      one_lt_c2 := hc2_gt
      zetaUnder_pos := hzu_pos
      zetaUnder_le_zetaBar := hzu_le
      sample_nonempty := hI_ne
      x0_mem := hx0
      zeta0_mem := hz0
      gBar_mem := fun k ↦ by rw [hfin_eq]; exact hgBar k
      alpha_zero_nonneg := hα0
      alpha_mem := hα
      x_succ := hx_succ
      gNext_mem := fun k ↦ by rw [hfin_eq]; exact hgNext k
      zeta_succ := hζ_succ }
  have hres := sps_convergence_finiteSum hΩ_comp
    (fun i hi ↦ by simpa only [hF_eval] using hfᵢ_cont i hi)
    (fun i hi ↦ by simpa only [hF_eval] using hfᵢ_conv i hi)
    htraj ⟨k₀, hk₀_eq⟩
  simpa only [hsaa_eq] using hres

/-! #### Theorem 3.3: Bounded Iterate Sequence on Closed Convex Feasible Set -/

/-- Almost-sure `liminf` optimality for Algorithm SPS on a closed convex feasible set `Ω` under
Assumption A1 when the iterates remain almost surely in a bounded subset `ΩBar`. -/
theorem sps_liminf_eq_optVal_bounded {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {P : Measure (Euc m)} (hA : AssumptionA1 F P)
    {ΩProb : Type*} [MeasurableSpace ΩProb] {μ : Measure ΩProb} [IsProbabilityMeasure μ]
    {ξ : ℕ → ΩProb → Euc m} (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_map : ∀ i, μ.map (ξ i) = P) (hξ_indep : Pairwise fun i j ↦ ξ i ⟂ᵢ[μ] ξ j)
    {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → ΩProb → Euc n} {alpha zeta : ℕ → ΩProb → ℝ}
    {gBar gNext : ℕ → ΩProb → Euc n} {N : ℕ → ΩProb → ℕ}
    (htraj : ∀ ω, IsSPSTraj Ω F (fun i ↦ ξ i ω) C₁ C₂ zetaUnder zetaBar
      (x · ω) (alpha · ω) (zeta · ω) (gBar · ω) (gNext · ω) (fun k ↦ Finset.range (N k ω)))
    (hN_pos : ∀ k ω, 0 < N k ω) (hN_top : ∀ᵐ ω ∂μ, Tendsto (N · ω) atTop atTop)
    (hg_bdd : ∃ G, ∀ k ω, ‖gBar k ω‖ ≤ G)
    (hΩBar : ∃ ΩBar : Set (Euc n), Bornology.IsBounded ΩBar ∧ ∀ᵐ ω ∂μ, ∀ k, x k ω ∈ ΩBar) :
    ∀ᵐ ω ∂μ,
      Filter.liminf (fun k ↦ expectedObj F P (x k ω)) atTop = optVal Ω (expectedObj F P) := by
  obtain ⟨ΩBar, hΩBar_bdd, hx_mem⟩ := hΩBar
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_of_map_eq (hξ_meas 0) (hξ_map 0)
  obtain ⟨C, hC⟩ := @AssumptionA1.exists_expectedObj_lower_bound _ _ _ _ hA hP_prob
  have hbdd_f : BddBelow (expectedObj F P '' Ω) := ⟨C, by rintro _ ⟨z, _, rfl⟩; exact hC z⟩
  have hulln := shapiro_ulln_vss F P hA hξ_meas hξ_map hξ_indep
  obtain ⟨G, hg⟩ := hg_bdd
  let S : Set (Euc n) := Ω ∩ ΩBar
  have hS_bdd : Bornology.IsBounded S := hΩBar_bdd.subset Set.inter_subset_right
  filter_upwards [hulln, hN_top, hx_mem] with ω hω hN_ω hx_ω
  exact det_sps_liminf_of_ulln hA (htraj ω) Set.inter_subset_left hS_bdd
    (fun k ↦ ⟨(htraj ω).x_mem k, hx_ω k⟩) hbdd_f ⟨G, fun k ↦ hg k ω⟩ hω
    (fun k ↦ hN_pos k ω) hN_ω

private lemma det_sps_tendsto_solSet_of_bounded_super {n m : ℕ} {Ω ΩBar : Set (Euc n)}
    {F : Euc n → Euc m → ℝ} {P : Measure (Euc m)} (hA : AssumptionA1 F P)
    {ξ : ℕ → Euc m} {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ}
    {gBar gNext : ℕ → Euc n} {N : ℕ → ℕ}
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext
      (fun k ↦ Finset.range (N k)))
    (hbdd_f : BddBelow (expectedObj F P '' Ω)) (hΩBar_bdd : Bornology.IsBounded ΩBar)
    (hx_mem : ∀ k, x k ∈ ΩBar) (hg_bdd : ∃ G, ∀ k, ‖gBar k‖ ≤ G)
    (hlim : Filter.liminf (fun k ↦ expectedObj F P (x k)) atTop = optVal Ω (expectedObj F P))
    (herr_sum : Summable (fun k : ℕ ↦
      saaSupError ΩBar F P (Finset.range (N (k + 1))) ξ / ((k : ℝ) + 1))) :
    ∃ xStar ∈ solSet Ω (expectedObj F P), Tendsto x atTop (𝓝 xStar) := by
  let S : Set (Euc n) := Ω ∩ ΩBar
  have hS_bdd : Bornology.IsBounded S := hΩBar_bdd.subset Set.inter_subset_right
  have hf_cont : Continuous (expectedObj F P) := hA.continuous_expectedObj
  have hfN_cont : ∀ k, Continuous (finsetSaaObj F (Finset.range (N k)) ξ) :=
    fun k ↦ continuous_finsetSaaObj F (Finset.range (N k)) ξ (fun i _ ↦ hA.continuous_arg (ξ i))
  have herr_S : Summable (fun k : ℕ ↦
      saaSupErrorFun S (finsetSaaObj F (Finset.range (N (k + 1))) ξ)
        (expectedObj F P) / ((k : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) herr_sum
    · exact div_nonneg (saaSupErrorFun_nonneg S _ _) (by positivity)
    · have hbdd_k := bddAbove_saaSupErrorFun_of_isBounded hΩBar_bdd (hfN_cont (k + 1)) hf_cont
      have hsub : S ⊆ ΩBar := Set.inter_subset_right
      exact div_le_div_of_nonneg_right (saaSupErrorFun_mono hsub hbdd_k) (by positivity)
  exact det_sps_tendsto_solSet htraj Set.inter_subset_left hS_bdd
    (fun k ↦ ⟨htraj.x_mem k, hx_mem k⟩) hf_cont hfN_cont hbdd_f hg_bdd hlim herr_S

/-- Almost-sure iterate convergence to the solution set for Algorithm SPS on a closed convex
feasible set `Ω` under Assumption A1 when iterates remain almost surely in a bounded set `ΩBar`
and the weighted uniform SAA errors on `ΩBar` are almost surely summable. -/
theorem sps_tendsto_solSet_bounded {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {P : Measure (Euc m)} (hA : AssumptionA1 F P)
    {ΩProb : Type*} [MeasurableSpace ΩProb] {μ : Measure ΩProb} [IsProbabilityMeasure μ]
    {ξ : ℕ → ΩProb → Euc m} (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_map : ∀ i, μ.map (ξ i) = P) (hξ_indep : Pairwise fun i j ↦ ξ i ⟂ᵢ[μ] ξ j)
    {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → ΩProb → Euc n} {alpha zeta : ℕ → ΩProb → ℝ}
    {gBar gNext : ℕ → ΩProb → Euc n} {N : ℕ → ΩProb → ℕ}
    (htraj : ∀ ω, IsSPSTraj Ω F (fun i ↦ ξ i ω) C₁ C₂ zetaUnder zetaBar
      (x · ω) (alpha · ω) (zeta · ω) (gBar · ω) (gNext · ω) (fun k ↦ Finset.range (N k ω)))
    (hN_pos : ∀ k ω, 0 < N k ω) (hN_top : ∀ᵐ ω ∂μ, Tendsto (N · ω) atTop atTop)
    (hg_bdd : ∃ G, ∀ k ω, ‖gBar k ω‖ ≤ G)
    {ΩBar : Set (Euc n)} (hΩBar_bdd : Bornology.IsBounded ΩBar)
    (hx_mem : ∀ᵐ ω ∂μ, ∀ k, x k ω ∈ ΩBar)
    (herr_sum : ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦
      saaSupError ΩBar F P (Finset.range (N (k + 1) ω)) (fun i ↦ ξ i ω) / ((k : ℝ) + 1))) :
    ∀ᵐ ω ∂μ, ∃ xStar ∈ solSet Ω (expectedObj F P), Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar) := by
  have hliminf := sps_liminf_eq_optVal_bounded hA hξ_meas hξ_map hξ_indep htraj hN_pos hN_top
    hg_bdd ⟨ΩBar, hΩBar_bdd, hx_mem⟩
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_of_map_eq (hξ_meas 0) (hξ_map 0)
  obtain ⟨C, hC⟩ := @AssumptionA1.exists_expectedObj_lower_bound _ _ _ _ hA hP_prob
  have hbdd_f : BddBelow (expectedObj F P '' Ω) := ⟨C, by rintro _ ⟨z, _, rfl⟩; exact hC z⟩
  obtain ⟨G, hg⟩ := hg_bdd
  filter_upwards [hliminf, hx_mem, herr_sum] with ω hlim_ω hx_ω herr_ω
  exact det_sps_tendsto_solSet_of_bounded_super hA (htraj ω) hbdd_f hΩBar_bdd hx_ω
    ⟨G, fun k ↦ hg k ω⟩ hlim_ω herr_ω

/-- Combined almost-sure convergence theorem for Algorithm SPS on a closed convex feasible set `Ω`
under Assumption A1 when iterates remain in a bounded subset `ΩBar`. -/
theorem sps_convergence_bounded {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {P : Measure (Euc m)} (hA : AssumptionA1 F P)
    {ΩProb : Type*} [MeasurableSpace ΩProb] {μ : Measure ΩProb} [IsProbabilityMeasure μ]
    {ξ : ℕ → ΩProb → Euc m} (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_map : ∀ i, μ.map (ξ i) = P) (hξ_indep : Pairwise fun i j ↦ ξ i ⟂ᵢ[μ] ξ j)
    {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → ΩProb → Euc n} {alpha zeta : ℕ → ΩProb → ℝ}
    {gBar gNext : ℕ → ΩProb → Euc n} {N : ℕ → ΩProb → ℕ}
    (htraj : ∀ ω, IsSPSTraj Ω F (fun i ↦ ξ i ω) C₁ C₂ zetaUnder zetaBar
      (x · ω) (alpha · ω) (zeta · ω) (gBar · ω) (gNext · ω) (fun k ↦ Finset.range (N k ω)))
    (hN_pos : ∀ k ω, 0 < N k ω) (hN_top : ∀ᵐ ω ∂μ, Tendsto (N · ω) atTop atTop)
    (hg_bdd : ∃ G, ∀ k ω, ‖gBar k ω‖ ≤ G)
    (hΩBar : ∃ ΩBar : Set (Euc n), Bornology.IsBounded ΩBar ∧ ∀ k ω, x k ω ∈ ΩBar) :
    (∀ᵐ ω ∂μ,
      Filter.liminf (fun k ↦ expectedObj F P (x k ω)) atTop = optVal Ω (expectedObj F P)) ∧
    (∀ ΩBar : Set (Euc n), Bornology.IsBounded ΩBar → (∀ k ω, x k ω ∈ ΩBar) →
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦
        saaSupError ΩBar F P (Finset.range (N (k + 1) ω)) (fun i ↦ ξ i ω) / ((k : ℝ) + 1))) →
      ∀ᵐ ω ∂μ,
        ∃ xStar ∈ solSet Ω (expectedObj F P), Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar)) := by
  obtain ⟨ΩBar₀, hΩBar₀_bdd, hx₀⟩ := hΩBar
  refine ⟨sps_liminf_eq_optVal_bounded hA hξ_meas hξ_map hξ_indep htraj hN_pos hN_top hg_bdd
    ⟨ΩBar₀, hΩBar₀_bdd, Eventually.of_forall fun ω k ↦ hx₀ k ω⟩, ?_⟩
  intro ΩBar hΩBar_bdd hx_mem herr_sum
  exact sps_tendsto_solSet_bounded hA hξ_meas hξ_map hξ_indep htraj hN_pos hN_top hg_bdd
    hΩBar_bdd (Eventually.of_forall fun ω k ↦ hx_mem k ω) herr_sum

/-! #### Proposition 3.4: Compactness of Iterate Sequence -/

private lemma norm_sub_solSet_sq_le_of_sps {n m : ℕ} {Ω : Set (Euc n)}
    {F : Euc n → Euc m → ℝ} {P : Measure (Euc m)} {ξ : ℕ → Euc m}
    {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ}
    {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ}
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I)
    (hbdd_f : BddBelow (expectedObj F P '' Ω))
    {xStar : Euc n} (hxStar : xStar ∈ solSet Ω (expectedObj F P))
    {G : ℝ} (hg : ∀ k, ‖gBar k‖ ≤ G)
    (herr_sum : Summable (fun k : ℕ ↦
      saaPointError F P (I (k + 1)) ξ (x (k + 1)) xStar / ((k : ℝ) + 1))) :
    ∀ k : ℕ, ‖x k - xStar‖ ^ 2 ≤
      (‖x 0 - xStar‖ + alpha 0 * zetaBar * G) ^ 2 +
        2 * C₂ * zetaBar *
          (∑' j : ℕ, saaPointError F P (I (j + 1)) ξ (x (j + 1)) xStar / ((j : ℝ) + 1)) +
        zetaBar ^ 2 * G ^ 2 * (∑' j : ℕ, (C₂ / ((j : ℝ) + 1)) ^ 2) := by
  have hζ_nonneg : 0 ≤ zetaBar := le_trans htraj.zetaUnder_pos.le htraj.zetaUnder_le_zetaBar
  have hG_nonneg : 0 ≤ G := le_trans (norm_nonneg (gBar 0)) (hg 0)
  have hc2_nonneg : 0 ≤ C₂ := le_trans zero_le_one htraj.one_lt_c2.le
  let B₁ : ℝ := ‖x 0 - xStar‖ + alpha 0 * zetaBar * G
  have hB₁_ge_x0 : ‖x 0 - xStar‖ ≤ B₁ :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg (htraj.alpha_nonneg 0) hζ_nonneg) hG_nonneg)
  have hx1_le : ‖x 1 - xStar‖ ≤ B₁ := by
    have hlip := (Optimization.lipschitzWith_one_metricProj Ω).dist_le_mul
      (x 0 - (alpha 0 * zeta 0) • gBar 0) xStar
    rw [Optimization.metricProj_eq_self hxStar.1, NNReal.coe_one, one_mul, dist_eq_norm,
      dist_eq_norm, ← htraj.x_succ 0,
      show x 0 - (alpha 0 * zeta 0) • gBar 0 - xStar =
        (x 0 - xStar) - (alpha 0 * zeta 0) • gBar 0 by abel] at hlip
    have htri : ‖(x 0 - xStar) - (alpha 0 * zeta 0) • gBar 0‖ ≤
        ‖x 0 - xStar‖ + alpha 0 * zeta 0 * ‖gBar 0‖ :=
      (norm_sub_le _ _).trans_eq (by
        rw [norm_smul, Real.norm_of_nonneg
          (mul_nonneg (htraj.alpha_nonneg 0) (htraj.zeta_pos 0).le), mul_assoc])
    have hmul : alpha 0 * zeta 0 * ‖gBar 0‖ ≤ alpha 0 * zetaBar * G := by
      have h1 : zeta 0 * ‖gBar 0‖ ≤ zetaBar * G :=
        mul_le_mul (htraj.zeta_mem 0).2 (hg 0) (norm_nonneg _) hζ_nonneg
      calc
        alpha 0 * zeta 0 * ‖gBar 0‖ = alpha 0 * (zeta 0 * ‖gBar 0‖) := by ring
        _ ≤ alpha 0 * (zetaBar * G) := mul_le_mul_of_nonneg_left h1 (htraj.alpha_nonneg 0)
        _ = alpha 0 * zetaBar * G := by ring
    dsimp only [B₁]
    linarith
  let eBar : ℕ → ℝ := fun j ↦ saaPointError F P (I (j + 1)) ξ (x (j + 1)) xStar / ((j : ℝ) + 1)
  let aSq : ℕ → ℝ := fun j ↦ (C₂ / ((j : ℝ) + 1)) ^ 2
  have haSq_sum : Summable aSq := by
    refine ((summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (C₂ ^ 2))).congr fun j ↦ ?_
    dsimp only [aSq]; push_cast; field_simp
  let d : ℕ → ℝ := fun j ↦ 2 * C₂ * zetaBar * eBar j + zetaBar ^ 2 * G ^ 2 * aSq j
  have hd_nonneg : ∀ j, 0 ≤ d j := fun j ↦ add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc2_nonneg) hζ_nonneg)
      (div_nonneg (saaPointError_nonneg F P (I (j + 1)) ξ (x (j + 1)) xStar) (by positivity)))
    (mul_nonneg (mul_nonneg (sq_nonneg zetaBar) (sq_nonneg G)) (sq_nonneg _))
  have hd_sum : Summable d :=
    (herr_sum.mul_left (2 * C₂ * zetaBar)).add (haSq_sum.mul_left (zetaBar ^ 2 * G ^ 2))
  have htsum_eq : ∑' j : ℕ, d j =
      2 * C₂ * zetaBar * (∑' j : ℕ, eBar j) + zetaBar ^ 2 * G ^ 2 * (∑' j : ℕ, aSq j) := by
    dsimp only [d]
    rw [Summable.tsum_add (herr_sum.mul_left _) (haSq_sum.mul_left _),
      tsum_mul_left, tsum_mul_left]
  have htsum_nonneg : 0 ≤ ∑' j : ℕ, d j := tsum_nonneg hd_nonneg
  have hstep : ∀ j : ℕ, ‖x (j + 2) - xStar‖ ^ 2 ≤ ‖x (j + 1) - xStar‖ ^ 2 + d j := by
    intro j
    have hone := sps_one_step_sq_le (htraj.x_succ (j + 1)) hxStar.1
      (htraj.alpha_nonneg (j + 1)) (htraj.zeta_pos (j + 1)).le (htraj.zeta_mem (j + 1)).2
      (htraj.gBar_mem (j + 1)) (hg (j + 1))
      (le_rfl : |finsetSaaObj F (I (j + 1)) ξ xStar - expectedObj F P xStar| ≤ _)
      (le_rfl : |finsetSaaObj F (I (j + 1)) ξ (x (j + 1)) - expectedObj F P (x (j + 1))| ≤ _)
    have hfy : expectedObj F P xStar ≤ expectedObj F P (x (j + 1)) :=
      le_of_mem_solSet hbdd_f hxStar (htraj.x_mem (j + 1))
    have hdesc_nonneg : 0 ≤ 2 * alpha (j + 1) * zeta (j + 1) *
        (expectedObj F P (x (j + 1)) - expectedObj F P xStar) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (htraj.alpha_nonneg (j + 1)))
        (htraj.zeta_pos (j + 1)).le) (sub_nonneg.mpr hfy)
    have hα_le : alpha (j + 1) ≤ C₂ / ((j : ℝ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using (htraj.alpha_mem (j + 1) (Nat.succ_pos j)).2
    have hpt_nonneg : 0 ≤ saaPointError F P (I (j + 1)) ξ (x (j + 1)) xStar :=
      saaPointError_nonneg F P (I (j + 1)) ξ (x (j + 1)) xStar
    have herr_mul :
        2 * alpha (j + 1) * zetaBar *
          (|finsetSaaObj F (I (j + 1)) ξ (x (j + 1)) - expectedObj F P (x (j + 1))| +
            |finsetSaaObj F (I (j + 1)) ξ xStar - expectedObj F P xStar|) ≤
          2 * C₂ * zetaBar * eBar j := by
      rw [← saaPointError_def]
      calc
        2 * alpha (j + 1) * zetaBar * saaPointError F P (I (j + 1)) ξ (x (j + 1)) xStar
            = 2 * zetaBar * saaPointError F P (I (j + 1)) ξ (x (j + 1)) xStar * alpha (j + 1) := by
              ring
        _ ≤ 2 * zetaBar * saaPointError F P (I (j + 1)) ξ (x (j + 1)) xStar *
              (C₂ / ((j : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hα_le (by positivity)
        _ = 2 * C₂ * zetaBar * eBar j := by dsimp only [eBar]; ring
    have hα_sq : alpha (j + 1) ^ 2 ≤ aSq j :=
      pow_le_pow_left₀ (htraj.alpha_nonneg (j + 1)) hα_le 2
    have hquad_mul : alpha (j + 1) ^ 2 * zetaBar ^ 2 * G ^ 2 ≤ zetaBar ^ 2 * G ^ 2 * aSq j := by
      calc
        alpha (j + 1) ^ 2 * zetaBar ^ 2 * G ^ 2
            = zetaBar ^ 2 * G ^ 2 * alpha (j + 1) ^ 2 := by ring
        _ ≤ zetaBar ^ 2 * G ^ 2 * aSq j := mul_le_mul_of_nonneg_left hα_sq (by positivity)
    dsimp only [d]
    linarith
  intro k
  rw [add_assoc (B₁ ^ 2), ← htsum_eq]
  cases k with
  | zero =>
    exact (pow_le_pow_left₀ (norm_nonneg _) hB₁_ge_x0 2).trans
      (le_add_of_nonneg_right htsum_nonneg)
  | succ m =>
    have htele := sq_norm_add_le_of_step (fun j ↦ x (j + 1)) xStar d hstep 0 m
    simp only [zero_add] at htele
    have hsq1 : ‖x 1 - xStar‖ ^ 2 ≤ B₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx1_le 2
    have hsum_le : ∑ j ∈ Finset.range m, d j ≤ ∑' j : ℕ, d j :=
      Summable.sum_le_tsum (Finset.range m) (fun j _ ↦ hd_nonneg j) hd_sum
    linarith

/-- Pathwise deterministic compactness of the SPS iterate sequence: if the weighted pointwise
SAA errors at an optimal solution `xStar` are summable, then `{x_k}` remains inside a compact
subset `ΩBar ⊆ Ω`. -/
theorem exists_compact_subset_of_summable_saaPointError {n m : ℕ} {Ω : Set (Euc n)}
    {F : Euc n → Euc m → ℝ} {P : Measure (Euc m)} {ξ : ℕ → Euc m}
    {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ}
    {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ}
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I)
    (hbdd_f : BddBelow (expectedObj F P '' Ω))
    {xStar : Euc n} (hxStar : xStar ∈ solSet Ω (expectedObj F P))
    (hg_bdd : ∃ G, ∀ k, ‖gBar k‖ ≤ G)
    (herr_sum : Summable (fun k : ℕ ↦
      saaPointError F P (I (k + 1)) ξ (x (k + 1)) xStar / ((k : ℝ) + 1))) :
    ∃ ΩBar ⊆ Ω, IsCompact ΩBar ∧ ∀ k, x k ∈ ΩBar := by
  obtain ⟨G, hg⟩ := hg_bdd
  have hsq := norm_sub_solSet_sq_le_of_sps htraj hbdd_f hxStar hg herr_sum
  let R2 : ℝ :=
    (‖x 0 - xStar‖ + alpha 0 * zetaBar * G) ^ 2 +
      2 * C₂ * zetaBar *
        (∑' j : ℕ, saaPointError F P (I (j + 1)) ξ (x (j + 1)) xStar / ((j : ℝ) + 1)) +
      zetaBar ^ 2 * G ^ 2 * (∑' j : ℕ, (C₂ / ((j : ℝ) + 1)) ^ 2)
  let R : ℝ := √R2
  refine ⟨Ω ∩ Metric.closedBall xStar R, Set.inter_subset_left, ?_, fun k ↦ ?_⟩
  · exact (isCompact_closedBall xStar R).of_isClosed_subset
      (htraj.omega_closed.inter Metric.isClosed_closedBall) Set.inter_subset_right
  · refine ⟨htraj.x_mem k, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (hsq k)

/-- Uniform stochastic compactness of the SPS iterate sequence: when `x 0`, `alpha 0`, `‖gBar k‖`,
and the weighted pointwise SAA error series at `xStar` are uniformly bounded almost surely, there
exists a deterministic compact subset `ΩBar ⊆ Ω` containing `{x_k}` almost surely. -/
theorem exists_deterministic_compact_subset_of_sps {n m : ℕ} {Ω : Set (Euc n)}
    {F : Euc n → Euc m → ℝ} {P : Measure (Euc m)}
    {ΩProb : Type*} [MeasurableSpace ΩProb] {μ : Measure ΩProb} [IsProbabilityMeasure μ]
    {ξ : ℕ → ΩProb → Euc m}
    {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → ΩProb → Euc n} {alpha zeta : ℕ → ΩProb → ℝ}
    {gBar gNext : ℕ → ΩProb → Euc n} {I : ℕ → ΩProb → Finset ℕ}
    (htraj : ∀ ω, IsSPSTraj Ω F (fun i ↦ ξ i ω) C₁ C₂ zetaUnder zetaBar
      (x · ω) (alpha · ω) (zeta · ω) (gBar · ω) (gNext · ω) (I · ω))
    (hbdd_f : BddBelow (expectedObj F P '' Ω))
    (hx₀ : ∃ x₀, ∀ ω, x 0 ω = x₀) (hα₀ : ∃ A₀, ∀ ω, alpha 0 ω ≤ A₀)
    (hg_bdd : ∃ G, ∀ k ω, ‖gBar k ω‖ ≤ G)
    {xStar : Euc n} (hxStar : xStar ∈ solSet Ω (expectedObj F P))
    (herr_sum : ∃ C₄ : ℝ, ∀ᵐ ω ∂μ,
      Summable (fun k : ℕ ↦
        saaPointError F P (I (k + 1) ω) (fun i ↦ ξ i ω) (x (k + 1) ω) xStar / ((k : ℝ) + 1)) ∧
      (∑' k : ℕ,
        saaPointError F P (I (k + 1) ω) (fun i ↦ ξ i ω) (x (k + 1) ω) xStar / ((k : ℝ) + 1)) ≤
        C₄) :
    ∃ ΩBar ⊆ Ω, IsCompact ΩBar ∧ ∀ᵐ ω ∂μ, ∀ k, x k ω ∈ ΩBar := by
  obtain ⟨ω₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure μ
  obtain ⟨x₀, hx₀_eq⟩ := hx₀
  obtain ⟨A₀, hα₀_le⟩ := hα₀
  obtain ⟨G, hg⟩ := hg_bdd
  obtain ⟨C₄, hC₄⟩ := herr_sum
  have hζ_nonneg : 0 ≤ zetaBar :=
    le_trans (htraj ω₀).zetaUnder_pos.le (htraj ω₀).zetaUnder_le_zetaBar
  have hG_nonneg : 0 ≤ G := le_trans (norm_nonneg (gBar 0 ω₀)) (hg 0 ω₀)
  have hc2_nonneg : 0 ≤ C₂ := le_trans zero_le_one (htraj ω₀).one_lt_c2.le
  let B₁ : ℝ := ‖x₀ - xStar‖ + max A₀ 0 * zetaBar * G
  let R2 : ℝ := B₁ ^ 2 + 2 * C₂ * zetaBar * max C₄ 0 +
    zetaBar ^ 2 * G ^ 2 * (∑' j : ℕ, (C₂ / ((j : ℝ) + 1)) ^ 2)
  refine ⟨Ω ∩ Metric.closedBall xStar (√R2), Set.inter_subset_left,
    (isCompact_closedBall xStar (√R2)).of_isClosed_subset
      ((htraj ω₀).omega_closed.inter Metric.isClosed_closedBall) Set.inter_subset_right, ?_⟩
  filter_upwards [hC₄] with ω ⟨hsum_ω, htsum_ω⟩ k
  refine ⟨(htraj ω).x_mem k, Metric.mem_closedBall.mpr ?_⟩
  rw [dist_eq_norm]
  have hsq_ω := norm_sub_solSet_sq_le_of_sps (htraj ω) hbdd_f hxStar (fun j ↦ hg j ω) hsum_ω k
  have hB₁_ω : ‖x 0 ω - xStar‖ + alpha 0 ω * zetaBar * G ≤ B₁ := by
    rw [hx₀_eq ω]
    have hprod : alpha 0 ω * zetaBar * G ≤ max A₀ 0 * zetaBar * G :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((hα₀_le ω).trans (le_max_left A₀ 0)) hζ_nonneg) hG_nonneg
    dsimp only [B₁]; linarith
  have hB₁_sq : (‖x 0 ω - xStar‖ + alpha 0 ω * zetaBar * G) ^ 2 ≤ B₁ ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (norm_nonneg _)
      (mul_nonneg (mul_nonneg ((htraj ω).alpha_nonneg 0) hζ_nonneg) hG_nonneg)) hB₁_ω 2
  have hC₄_ω : 2 * C₂ * zetaBar * (∑' j : ℕ, saaPointError F P (I (j + 1) ω)
      (fun i ↦ ξ i ω) (x (j + 1) ω) xStar / ((j : ℝ) + 1)) ≤ 2 * C₂ * zetaBar * max C₄ 0 :=
    mul_le_mul_of_nonneg_left (htsum_ω.trans (le_max_left C₄ 0))
      (mul_nonneg (mul_nonneg zero_le_two hc2_nonneg) hζ_nonneg)
  exact Real.le_sqrt_of_sq_le (by dsimp only [R2]; linarith)

/-- Proposition 3.4 formulation: existence of a deterministic compact feasible subset `ΩBar ⊆ Ω`
containing all iterates `{x_k}` almost surely under summable weighted pointwise SAA errors. -/
theorem sps_iterates_compact_of_summable_error {n m : ℕ} {Ω : Set (Euc n)}
    {F : Euc n → Euc m → ℝ} {P : Measure (Euc m)}
    {ΩProb : Type*} [MeasurableSpace ΩProb] {μ : Measure ΩProb} [IsProbabilityMeasure μ]
    {ξ : ℕ → ΩProb → Euc m}
    {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → ΩProb → Euc n} {alpha zeta : ℕ → ΩProb → ℝ}
    {gBar gNext : ℕ → ΩProb → Euc n} {I : ℕ → ΩProb → Finset ℕ}
    (htraj : ∀ ω, IsSPSTraj Ω F (fun i ↦ ξ i ω) C₁ C₂ zetaUnder zetaBar
      (x · ω) (alpha · ω) (zeta · ω) (gBar · ω) (gNext · ω) (I · ω))
    (hbdd_f : BddBelow (expectedObj F P '' Ω))
    (hx₀ : ∃ x₀, ∀ ω, x 0 ω = x₀) (hα₀ : ∃ A₀, ∀ ω, alpha 0 ω ≤ A₀)
    (hg_bdd : ∃ G, ∀ k ω, ‖gBar k ω‖ ≤ G)
    (herr_sum : ∃ xStar ∈ solSet Ω (expectedObj F P), ∃ C₄ : ℝ, ∀ᵐ ω ∂μ,
      Summable (fun k : ℕ ↦
        saaPointError F P (I (k + 1) ω) (fun i ↦ ξ i ω) (x (k + 1) ω) xStar / ((k : ℝ) + 1)) ∧
      (∑' k : ℕ,
        saaPointError F P (I (k + 1) ω) (fun i ↦ ξ i ω) (x (k + 1) ω) xStar / ((k : ℝ) + 1)) ≤
        C₄) :
    ∃ ΩBar ⊆ Ω, IsCompact ΩBar ∧ ∀ᵐ ω ∂μ, ∀ k, x k ω ∈ ΩBar := by
  obtain ⟨xStar, hxStar, C₄, hC₄⟩ := herr_sum
  exact exists_deterministic_compact_subset_of_sps htraj hbdd_f hx₀ hα₀ hg_bdd hxStar ⟨C₄, hC₄⟩

/-! #### Theorem 3.5: Unbounded Closed Convex Feasible Set -/

/-- Almost-sure convergence of Algorithm SPS on an unbounded closed convex feasible set `Ω` under
Assumption A1 when the weighted pointwise SAA error series at an optimal solution is uniformly
bounded almost surely (yielding a deterministic compact set `ΩBar ⊆ Ω` containing the iterates
almost surely). -/
theorem sps_convergence_unbounded {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {P : Measure (Euc m)} (hA : AssumptionA1 F P)
    {ΩProb : Type*} [MeasurableSpace ΩProb] {μ : Measure ΩProb} [IsProbabilityMeasure μ]
    {ξ : ℕ → ΩProb → Euc m} (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_map : ∀ i, μ.map (ξ i) = P) (hξ_indep : Pairwise fun i j ↦ ξ i ⟂ᵢ[μ] ξ j)
    {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → ΩProb → Euc n} {alpha zeta : ℕ → ΩProb → ℝ}
    {gBar gNext : ℕ → ΩProb → Euc n} {N : ℕ → ΩProb → ℕ}
    (htraj : ∀ ω, IsSPSTraj Ω F (fun i ↦ ξ i ω) C₁ C₂ zetaUnder zetaBar
      (x · ω) (alpha · ω) (zeta · ω) (gBar · ω) (gNext · ω) (fun k ↦ Finset.range (N k ω)))
    (hx₀ : ∃ x₀, ∀ ω, x 0 ω = x₀) (hα₀ : ∃ A₀, ∀ ω, alpha 0 ω ≤ A₀)
    (hg_bdd : ∃ G, ∀ k ω, ‖gBar k ω‖ ≤ G)
    (hN_pos : ∀ k ω, 0 < N k ω) (hN_top : ∀ᵐ ω ∂μ, Tendsto (N · ω) atTop atTop)
    (herr_sum : ∃ xStar ∈ solSet Ω (expectedObj F P), ∃ C₄ : ℝ, ∀ᵐ ω ∂μ,
      Summable (fun k : ℕ ↦
        saaPointError F P (Finset.range (N (k + 1) ω)) (fun i ↦ ξ i ω) (x (k + 1) ω) xStar /
          ((k : ℝ) + 1)) ∧
      (∑' k : ℕ,
        saaPointError F P (Finset.range (N (k + 1) ω)) (fun i ↦ ξ i ω) (x (k + 1) ω) xStar /
          ((k : ℝ) + 1)) ≤ C₄) :
    ∃ ΩBar ⊆ Ω, IsCompact ΩBar ∧ (∀ᵐ ω ∂μ, ∀ k, x k ω ∈ ΩBar) ∧
      (∀ᵐ ω ∂μ,
        Filter.liminf (fun k ↦ expectedObj F P (x k ω)) atTop = optVal Ω (expectedObj F P)) ∧
      ((∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦
        saaSupError ΩBar F P (Finset.range (N (k + 1) ω)) (fun i ↦ ξ i ω) / ((k : ℝ) + 1))) →
        ∀ᵐ ω ∂μ,
          ∃ xStar' ∈ solSet Ω (expectedObj F P), Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar')) := by
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_of_map_eq (hξ_meas 0) (hξ_map 0)
  obtain ⟨C, hC⟩ := @AssumptionA1.exists_expectedObj_lower_bound _ _ _ _ hA hP_prob
  have hbdd_f : BddBelow (expectedObj F P '' Ω) := ⟨C, by rintro _ ⟨z, _, rfl⟩; exact hC z⟩
  obtain ⟨ΩBar, hΩBar_sub, hΩBar_comp, hx_mem⟩ :=
    sps_iterates_compact_of_summable_error htraj hbdd_f hx₀ hα₀ hg_bdd herr_sum
  refine ⟨ΩBar, hΩBar_sub, hΩBar_comp, hx_mem, ?_, ?_⟩
  · exact sps_liminf_eq_optVal_bounded hA hξ_meas hξ_map hξ_indep htraj hN_pos hN_top hg_bdd
      ⟨ΩBar, hΩBar_comp.isBounded, hx_mem⟩
  · intro hsup_sum
    exact sps_tendsto_solSet_bounded hA hξ_meas hξ_map hξ_indep htraj hN_pos hN_top hg_bdd
      hΩBar_comp.isBounded hx_mem hsup_sum

/-- Pathwise almost-sure convergence of Algorithm SPS on an unbounded closed convex feasible set `Ω`
under Assumption A1 when the weighted pointwise SAA error series at some optimal solution is
summable almost surely (allowing sample-path-dependent compact envelopes `ΩBar(ω)`). -/
theorem sps_convergence_unbounded_pathwise {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {P : Measure (Euc m)} (hA : AssumptionA1 F P)
    {ΩProb : Type*} [MeasurableSpace ΩProb] {μ : Measure ΩProb} [IsProbabilityMeasure μ]
    {ξ : ℕ → ΩProb → Euc m} (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_map : ∀ i, μ.map (ξ i) = P) (hξ_indep : Pairwise fun i j ↦ ξ i ⟂ᵢ[μ] ξ j)
    {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → ΩProb → Euc n} {alpha zeta : ℕ → ΩProb → ℝ}
    {gBar gNext : ℕ → ΩProb → Euc n} {N : ℕ → ΩProb → ℕ}
    (htraj : ∀ ω, IsSPSTraj Ω F (fun i ↦ ξ i ω) C₁ C₂ zetaUnder zetaBar
      (x · ω) (alpha · ω) (zeta · ω) (gBar · ω) (gNext · ω) (fun k ↦ Finset.range (N k ω)))
    (hg_bdd : ∃ G, ∀ k ω, ‖gBar k ω‖ ≤ G)
    (hN_pos : ∀ k ω, 0 < N k ω) (hN_top : ∀ᵐ ω ∂μ, Tendsto (N · ω) atTop atTop)
    (herr_sum : ∀ᵐ ω ∂μ, ∃ xStar ∈ solSet Ω (expectedObj F P), Summable (fun k : ℕ ↦
      saaPointError F P (Finset.range (N (k + 1) ω)) (fun i ↦ ξ i ω) (x (k + 1) ω) xStar /
        ((k : ℝ) + 1))) :
    (∀ᵐ ω ∂μ,
      Filter.liminf (fun k ↦ expectedObj F P (x k ω)) atTop = optVal Ω (expectedObj F P)) ∧
    ((∀ᵐ ω ∂μ, ∃ ΩBar : Set (Euc n), Bornology.IsBounded ΩBar ∧ (∀ k, x k ω ∈ ΩBar) ∧
      Summable (fun k : ℕ ↦
        saaSupError ΩBar F P (Finset.range (N (k + 1) ω)) (fun i ↦ ξ i ω) / ((k : ℝ) + 1))) →
      ∀ᵐ ω ∂μ,
        ∃ xStar' ∈ solSet Ω (expectedObj F P), Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar')) := by
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_of_map_eq (hξ_meas 0) (hξ_map 0)
  obtain ⟨C, hC⟩ := @AssumptionA1.exists_expectedObj_lower_bound _ _ _ _ hA hP_prob
  have hbdd_f : BddBelow (expectedObj F P '' Ω) := ⟨C, by rintro _ ⟨z, _, rfl⟩; exact hC z⟩
  have hulln := shapiro_ulln_vss F P hA hξ_meas hξ_map hξ_indep
  obtain ⟨G, hg⟩ := hg_bdd
  have hliminf : ∀ᵐ ω ∂μ,
      Filter.liminf (fun k ↦ expectedObj F P (x k ω)) atTop = optVal Ω (expectedObj F P) := by
    filter_upwards [hulln, hN_top, herr_sum] with ω hω hN_ω ⟨xStar, hxStar, herr_ω⟩
    obtain ⟨ΩBar, hΩBar_sub, hΩBar_comp, hx_ω⟩ :=
      exists_compact_subset_of_summable_saaPointError (htraj ω) hbdd_f hxStar
        ⟨G, fun k ↦ hg k ω⟩ herr_ω
    exact det_sps_liminf_of_ulln hA (htraj ω) hΩBar_sub hΩBar_comp.isBounded hx_ω
      hbdd_f ⟨G, fun k ↦ hg k ω⟩ hω (fun k ↦ hN_pos k ω) hN_ω
  refine ⟨hliminf, fun hsup_sum ↦ ?_⟩
  filter_upwards [hliminf, hsup_sum] with ω hlim_ω ⟨ΩBar, hΩBar_bdd, hx_ω, herr_ω⟩
  exact det_sps_tendsto_solSet_of_bounded_super hA (htraj ω) hbdd_f hΩBar_bdd hx_ω
    ⟨G, fun k ↦ hg k ω⟩ hlim_ω herr_ω

end MainConvergenceTheorems

end Papers.arxiv_2203_12681
