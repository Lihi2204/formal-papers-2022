module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiammetta Battaglia, Elisa Prato,
   "Generalized Laurent monomials in nonrational toric geometry", arXiv:2212.11104,
   https://arxiv.org/abs/2212.11104, DOI: https://doi.org/10.1090/conm/794/15927. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2212_11104.LaurentMonomial
public import Papers.arxiv_2212_11104.LocalConeGroup
public import Papers.arxiv_2212_11104.ToricQuasifold

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Canonical Quasifold Atlas and Generalized Laurent Chart Transitions

Section 2.4 (Theorem 2.3) of Battaglia–Prato (`arXiv:2212.11104`):

- **Chart domains `V_σ = U_σ / N_ℂ`** (`chartDomain`, `isOpen_chartDomain`,
  `fixedPoint_mem_chartDomain`, `iUnion_chartDomain`, `nonempty_chartDomain_inter`): open cover
  of the complex toric quasifold `X_Σ` indexed by maximal cones `σ` of `Σ`.
- **Canonical charts `(ℂ^n, Γ_σ, V_σ, η_σ)`** (`chartLift`, `chartMap`, `chartHomeomorph`,
  `isOpenEmbedding_chartMap`, `QuasifoldChart`, `canonicalChart`, `canonicalAtlas`): for each
  maximal cone `σ` and renumbering `e : Fin n ≃ I_σ`, the orbit projection yields a homeomorphism
  `η_σ : ℂ^n / Γ_σ ≃ₜ V_σ` sending `[0 : ⋯ : 0]` to the fixed point associated to `σ`.
- **Generalized Laurent transition mappings** (`chartOverlap`, `chartTransition`,
  `chartTransition_eq_laurent`, `chartTransition_eq_laurent_chosenLog`,
  `chartTransition_standard_renumbering`, `chartTransition_torus_eq_laurentMonomial`,
  `chartTransition_local_holomorphic`): explicit computation of `η_σ⁻¹ ∘ η_τ` via an element of
  `exp(𝔫_ℂ)` in terms of generalized Laurent monomials, together with local holomorphicity of the
  lifted coordinate transitions.

## Main declarations

- `Papers.arxiv_2212_11104.localQuasifoldMk`, `Papers.arxiv_2212_11104.QuasifoldChart`.
- `Papers.arxiv_2212_11104.FundamentalTriple.chartDomain`, `isOpen_chartDomain`,
  `fixedPoint_mem_chartDomain`, `iUnion_chartDomain`, `nonempty_chartDomain_inter`.
- `Papers.arxiv_2212_11104.FundamentalTriple.chartLift`, `chartMap`, `chartMap_zero`,
  `chartMap_injective`, `range_chartMap_eq_chartDomain`, `chartHomeomorph`,
  `isOpenEmbedding_chartMap`, `canonicalChart`, `canonicalAtlas`.
- `Papers.arxiv_2212_11104.FundamentalTriple.chartOverlap`, `chartTransition`,
  `chartTransition_eq_laurent`, `chartTransition_eq_laurent_chosenLog`,
  `chartTransition_standard_renumbering`, `chartTransition_torus_eq_laurentMonomial`,
  `chartTransition_local_holomorphic`.

## Source correspondence

Compiled source: `laurent.tex` (`arXiv:2212.11104`),
Section 2.4, Theorem 2.3 (lines 565–620).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_11104

open Convex Convex.PolyhedralFan

/-! ### 0. Quotient Projection, Local Logarithm Branches, and Quasifold Charts -/

/-- The quotient projection `ℂ^n → ℂ^n / Γ` onto a local quasifold model. -/
def localQuasifoldMk {n : ℕ} (Γ : Subgroup (Fin n → ℂ)ˣ) :
    (Fin n → ℂ) → LocalQuasifoldModel n Γ :=
  Quotient.mk''

/-- Definitional unfolding of `localQuasifoldMk`. -/
theorem localQuasifoldMk_def {n : ℕ} (Γ : Subgroup (Fin n → ℂ)ˣ) (z : Fin n → ℂ) :
    localQuasifoldMk Γ z = Quotient.mk'' z := by rfl

/-- Equality of classes in `LocalQuasifoldModel n Γ` via `localQuasifoldMk`. -/
theorem localQuasifoldMk_eq_iff {n : ℕ} {Γ : Subgroup (Fin n → ℂ)ˣ} {z w : Fin n → ℂ} :
    localQuasifoldMk Γ z = localQuasifoldMk Γ w ↔ ∃ γ ∈ Γ, (γ : Fin n → ℂ) * w = z :=
  localQuasifoldModel_mk_eq_iff

/-- Local holomorphic branch of `z ↦ log(z) / (2πi)` centered at a nonzero point `c : ℂ`. -/
noncomputable def localLog (c z : ℂ) : ℂ :=
  chosenLog c + Complex.log (z / c) / (2 * ↑Real.pi * Complex.I)

/-- Definitional unfolding of `localLog`. -/
theorem localLog_def (c z : ℂ) :
    localLog c z = chosenLog c + Complex.log (z / c) / (2 * ↑Real.pi * Complex.I) := by rfl

private theorem mem_slitPlane_div_of_mem_ball {c z : ℂ} (hc : c ≠ 0)
    (hz : z ∈ Metric.ball c ‖c‖) : z / c ∈ Complex.slitPlane := by
  have hnorm : ‖z / c - 1‖ < 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hsub : z / c - 1 = (z - c) / c := by field_simp [hc]
    rw [hsub, norm_div, div_lt_one (norm_pos_iff.mpr hc)]
    exact hz
  have hre : 0 < (z / c).re := by
    have habs : |(z / c - 1).re| ≤ ‖z / c - 1‖ := Complex.abs_re_le_norm (z / c - 1)
    have hlt : |(z / c).re - 1| < 1 := by simpa using habs.trans_lt hnorm
    linarith [(abs_lt.mp hlt).1]
  exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)

/-- Every point in the open ball `Metric.ball c ‖c‖` centered at a nonzero `c : ℂ` is nonzero. -/
theorem ne_zero_of_mem_ball {c z : ℂ} (hc : c ≠ 0) (hz : z ∈ Metric.ball c ‖c‖) :
    z ≠ 0 := by
  intro hz0
  have hdiv : z / c ≠ 0 := Complex.slitPlane_ne_zero (mem_slitPlane_div_of_mem_ball hc hz)
  exact hdiv (by simp [hz0])

/-- `exp(2πi · localLog c z) = z` on the open disk `ball c ‖c‖`. -/
theorem exp_localLog {c z : ℂ} (hc : c ≠ 0) (hz : z ∈ Metric.ball c ‖c‖) :
    Complex.exp (2 * ↑Real.pi * Complex.I * localLog c z) = z := by
  have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiv : z / c ≠ 0 := Complex.slitPlane_ne_zero (mem_slitPlane_div_of_mem_ball hc hz)
  rw [localLog_def, mul_add, Complex.exp_add, exp_chosenLog hc, mul_div_cancel₀ _ h2piI,
    Complex.exp_log hdiv, mul_div_cancel₀ _ hc]

private theorem differentiableAt_localLog {c z : ℂ} (hc : c ≠ 0)
    (hz : z ∈ Metric.ball c ‖c‖) : DifferentiableAt ℂ (localLog c) z := by
  have hfn : localLog c = fun w ↦ chosenLog c + Complex.log (w / c) / (2 * ↑Real.pi * Complex.I) :=
    funext fun w ↦ localLog_def c w
  rw [hfn]
  have hlog : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log (w / c)) z := by
    have h := (Complex.differentiableAt_log (mem_slitPlane_div_of_mem_ball hc hz)).comp z
      (differentiableAt_id.div_const c)
    simpa [Function.comp_def] using h
  exact (differentiableAt_const _).add (hlog.div_const _)

private theorem continuousAt_localLog {c z : ℂ} (hc : c ≠ 0) (hz : z ∈ Metric.ball c ‖c‖) :
    ContinuousAt (localLog c) z :=
  (differentiableAt_localLog hc hz).continuousAt

private theorem differentiableAt_expRealPower (a : ℝ) (w : ℂ) :
    DifferentiableAt ℂ (expRealPower a) w := by
  have h : expRealPower a = fun u ↦ Complex.exp (2 * ↑Real.pi * Complex.I * (a : ℂ) * u) :=
    funext fun u ↦ expRealPower_def a u
  rw [h]
  exact Complex.differentiableAt_exp.comp w ((differentiableAt_const _).mul differentiableAt_id)

private theorem differentiableAt_finset_prod {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {s : Finset ι} {f : ι → E → ℂ} {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    have heq : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y :=
      funext fun y ↦ Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousAt_finset_prod {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} {f : ι → X → ℂ} {x : X}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    have heq : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y :=
      funext fun y ↦ Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- A complex quasifold chart `(ℂ^n, Γ, V, η)` on a topological space `X`: a countable subgroup
`Γ ≤ (S¹)^n ≤ (ℂ*)^n`, an open subset `V ⊆ X`, and a homeomorphism `η : ℂ^n / Γ ≃ₜ V`. -/
structure QuasifoldChart (n : ℕ) (X : Type*) [TopologicalSpace X] where
  /-- The countable group `Γ ≤ (ℂ*)^n` acting on `ℂ^n`. -/
  group : Subgroup (Fin n → ℂ)ˣ
  /-- `Γ` is countable. -/
  countable_group : Countable group
  /-- `Γ` is contained in the unit torus `(S¹)^n`. -/
  group_le_unitTorus : group ≤ unitTorusSubgroup (Fin n)
  /-- The chart open subset `V ⊆ X`. -/
  domain : Set X
  /-- `V` is open in `X`. -/
  isOpen_domain : IsOpen domain
  /-- The chart homeomorphism `η : ℂ^n / Γ ≃ₜ V`. -/
  homeomorph : LocalQuasifoldModel n group ≃ₜ domain

namespace FundamentalTriple

variable {n d : ℕ} (T : FundamentalTriple n d)

/-! ### 1. Chart Open Sets `V_σ = U_σ / N_ℂ` -/

section ChartDomains

/-- The chart open subset `V_σ = U_σ / N_ℂ ⊆ X_Σ` associated to a maximal cone `σ`. -/
noncomputable def chartDomain {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (_hσ : σ ∈ maximalCones T.fan) : Set (ToricQuasifold T) :=
  T.toricMk '' {z : T.openFanSet | (z : Fin d → ℂ) ∈ T.openConeSet σ}

/-- Definitional unfolding of `FundamentalTriple.chartDomain`. -/
theorem chartDomain_def {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) :
    T.chartDomain hσ =
      T.toricMk '' {z : T.openFanSet | (z : Fin d → ℂ) ∈ T.openConeSet σ} := by rfl

/-- Membership in `T.chartDomain hσ`. -/
theorem mem_chartDomain_iff {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) {x : ToricQuasifold T} :
    x ∈ T.chartDomain hσ ↔
      ∃ z : T.openFanSet, (z : Fin d → ℂ) ∈ T.openConeSet σ ∧ T.toricMk z = x := by rfl

/-- A quotient class `T.toricMk z` lies in `V_σ` iff its representative `z` lies in `U_σ`. -/
@[simp]
theorem toricMk_mem_chartDomain_iff {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) {z : T.openFanSet} :
    T.toricMk z ∈ T.chartDomain hσ ↔ (z : Fin d → ℂ) ∈ T.openConeSet σ := by
  constructor
  · rintro ⟨w, hw, hwz⟩
    obtain ⟨g, _, hgw⟩ := T.toricMk_eq_iff.mp hwz.symm
    rw [← hgw]
    exact T.unit_smul_mem_openConeSet_iff.mpr hw
  · exact fun hz ↦ ⟨z, hz, rfl⟩

/-- Every chart domain `V_σ` is open in `ToricQuasifold T`. -/
theorem isOpen_chartDomain {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) : IsOpen (T.chartDomain hσ) := by
  rw [chartDomain_def]
  exact T.isOpenMap_toricMk _ ((T.isOpen_openConeSet σ).preimage continuous_subtype_val)

/-- The fixed point associated to `σ` belongs to `V_σ`. -/
theorem fixedPoint_mem_chartDomain {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) : T.fixedPoint hσ ∈ T.chartDomain hσ := by
  rw [fixedPoint_def, toricMk_mem_chartDomain_iff, mem_openConeSet_iff]
  intro j hj
  simp [hj]

/-- The open dense quasitorus orbit `T.coneOrbit ⊥` is contained in every chart domain `V_σ`. -/
theorem coneOrbit_bot_subset_chartDomain {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) : T.coneOrbit ⊥ ⊆ T.chartDomain hσ := by
  intro x hx
  obtain ⟨z, rfl⟩ := T.toricMk_surjective x
  rw [toricMk_mem_coneOrbit_iff] at hx
  rw [toricMk_mem_chartDomain_iff, mem_openConeSet_iff]
  intro j _
  simpa using (hx j).not

/-- The chart domains `V_σ` over all maximal cones `σ` cover `ToricQuasifold T`. -/
theorem iUnion_chartDomain :
    (⋃ (σ) (hσ : σ ∈ maximalCones T.fan), T.chartDomain hσ) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨z, rfl⟩ := T.toricMk_surjective x
  obtain ⟨σ, hσ, hzσ⟩ := T.mem_openFanSet_iff.mp z.2
  exact ⟨σ, hσ, (T.toricMk_mem_chartDomain_iff hσ).mpr hzσ⟩

/-- Any two chart domains `V_σ` and `V_τ` have nonempty intersection (both contain `[1 : ⋯ : 1]`).
-/
theorem nonempty_chartDomain_inter {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (hτ : τ ∈ maximalCones T.fan) :
    (T.chartDomain hσ ∩ T.chartDomain hτ).Nonempty := by
  let z₁ : T.openFanSet := ⟨fun _ ↦ 1, T.mem_openFanSet_of_forall_ne_zero fun _ ↦ one_ne_zero⟩
  refine ⟨T.toricMk z₁, ?_, ?_⟩
  · exact (T.toricMk_mem_chartDomain_iff hσ).mpr (T.mem_openConeSet_iff.mpr fun _ _ ↦ one_ne_zero)
  · exact (T.toricMk_mem_chartDomain_iff hτ).mpr (T.mem_openConeSet_iff.mpr fun _ _ ↦ one_ne_zero)

end ChartDomains

/-! ### 2. Canonical Chart Homeomorphisms `η_σ : ℂ^n / Γ_σ ≃ₜ V_σ` -/

section CanonicalCharts

/-- Lift of the canonical chart `ℂ^n → U_Σ`: places `z` on the coordinates `I_σ` via `e` and sets
all remaining coordinates to `1`. -/
noncomputable def chartLift {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) (z : Fin n → ℂ) : T.openFanSet := by
  classical
  refine ⟨fun j ↦ if h : j ∈ T.indexSet σ then z (e.symm ⟨j, h⟩) else 1, ?_⟩
  exact T.openConeSet_subset_openFanSet hσ (T.mem_openConeSet_iff.mpr fun j hj ↦ by simp [hj])

/-- Coordinate of `T.chartLift hσ e z` at an index `j ∈ I_σ`. -/
@[simp]
theorem chartLift_coe_of_mem {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) (z : Fin n → ℂ) {j : Fin d}
    (hj : j ∈ T.indexSet σ) :
    (T.chartLift hσ e z : Fin d → ℂ) j = z (e.symm ⟨j, hj⟩) := by
  classical
  simp only [chartLift, hj, ↓reduceDIte]

/-- Coordinate of `T.chartLift hσ e z` at an index `j ∉ I_σ`. -/
@[simp]
theorem chartLift_coe_of_notMem {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) (z : Fin n → ℂ) {j : Fin d}
    (hj : j ∉ T.indexSet σ) :
    (T.chartLift hσ e z : Fin d → ℂ) j = 1 := by
  classical
  simp only [chartLift, hj, ↓reduceDIte]

/-- Coordinate of `T.chartLift hσ e z` at `(e k).1` is `z k`. -/
theorem chartLift_coe_equiv {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) (z : Fin n → ℂ) (k : Fin n) :
    (T.chartLift hσ e z : Fin d → ℂ) (e k).1 = z k := by
  rw [T.chartLift_coe_of_mem hσ e z (e k).2]
  simp

/-- Every value of `T.chartLift hσ e` lies in `U_σ`. -/
theorem chartLift_mem_openConeSet {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) (z : Fin n → ℂ) :
    (T.chartLift hσ e z : Fin d → ℂ) ∈ T.openConeSet σ :=
  T.mem_openConeSet_iff.mpr fun j hj ↦ by
    rw [T.chartLift_coe_of_notMem hσ e z hj]
    exact one_ne_zero

/-- `T.chartLift hσ e : ℂ^n → U_Σ` is continuous. -/
theorem continuous_chartLift {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) :
    Continuous (T.chartLift hσ e) := by
  classical
  refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
  by_cases hj : j ∈ T.indexSet σ
  · simpa only [hj, ↓reduceDIte] using continuous_apply (e.symm ⟨j, hj⟩)
  · simpa only [hj, ↓reduceDIte] using continuous_const

/-- Embedding of `T.reindexLocalConeGroup hσ e` into `T.complexKernel` extending by `1` outside
`I_σ`. -/
private noncomputable def reindexToComplexKernel {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ)
    (γ : T.reindexLocalConeGroup hσ e) : T.complexKernel := by
  classical
  refine ⟨{ val := fun j ↦ if h : j ∈ T.indexSet σ then (γ.1 : Fin n → ℂ) (e.symm ⟨j, h⟩) else 1
            inv := fun j ↦ if h : j ∈ T.indexSet σ then
              ((γ.1⁻¹ : (Fin n → ℂ)ˣ) : Fin n → ℂ) (e.symm ⟨j, h⟩) else 1
            val_inv := funext fun j ↦ by
              by_cases h : j ∈ T.indexSet σ
              · simp only [Pi.mul_apply, Pi.one_apply, h, ↓reduceDIte]
                exact congrFun γ.1.val_inv (e.symm ⟨j, h⟩)
              · simp only [Pi.mul_apply, Pi.one_apply, h, ↓reduceDIte, mul_one]
            inv_val := funext fun j ↦ by
              by_cases h : j ∈ T.indexSet σ
              · simp only [Pi.mul_apply, Pi.one_apply, h, ↓reduceDIte]
                exact congrFun γ.1.inv_val (e.symm ⟨j, h⟩)
              · simp only [Pi.mul_apply, Pi.one_apply, h, ↓reduceDIte, mul_one] }, ?_⟩
  obtain ⟨x, hxq, hxu⟩ := (T.mem_reindexLocalConeGroup_iff hσ e).mp γ.2
  refine T.coneGroup_le_complexKernel hσ ((T.mem_coneGroup_iff hσ).mpr ?_)
  let y : Fin d → ℝ := fun j ↦ if h : j ∈ T.indexSet σ then x (e.symm ⟨j, h⟩) else 0
  refine ⟨y, fun j hj ↦ by simp only [y, hj, ↓reduceDIte], ?_, ?_⟩
  · rw [T.rayLinearMap_eq_piRestricted hσ (fun j hj ↦ by simp only [y, hj, ↓reduceDIte])]
    have hy : (fun i : T.indexSet σ ↦ y i.1) = x ∘ e.symm :=
      funext fun i ↦ by simp only [y, i.2, ↓reduceDIte, Function.comp_apply]
    rwa [hy]
  · ext j
    by_cases h : j ∈ T.indexSet σ
    · simp only [realTorusExp_coe_apply, y, h, ↓reduceDIte, ← hxu]
    · simp only [realTorusExp_coe_apply, y, h, ↓reduceDIte, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero]

/-- Equivariance of `T.chartLift hσ e` under the local cone group `Γ_σ` (identified via `e`). -/
theorem chartLift_smul_reindexLocalConeGroup {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ)
    (γ : T.reindexLocalConeGroup hσ e) (z : Fin n → ℂ) :
    ∃ g : T.complexKernel, T.chartLift hσ e (γ • z) = g • T.chartLift hσ e z := by
  classical
  refine ⟨T.reindexToComplexKernel hσ e γ, ?_⟩
  ext j
  simp only [complexKernel_smul_openFanSet_coe, Pi.mul_apply]
  by_cases hj : j ∈ T.indexSet σ
  · rw [T.chartLift_coe_of_mem hσ e _ hj, T.chartLift_coe_of_mem hσ e _ hj]
    change (γ.1 : Fin n → ℂ) (e.symm ⟨j, hj⟩) * z (e.symm ⟨j, hj⟩) = _
    simp only [reindexToComplexKernel, hj, ↓reduceDIte]
  · rw [T.chartLift_coe_of_notMem hσ e _ hj, T.chartLift_coe_of_notMem hσ e _ hj, mul_one]
    simp only [reindexToComplexKernel, hj, ↓reduceDIte]

/-- The canonical chart map `ℂ^n / Γ_σ → X_Σ` descending `T.toricMk ∘ T.chartLift hσ e`. -/
noncomputable def chartMap {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) :
    LocalQuasifoldModel n (T.reindexLocalConeGroup hσ e) → ToricQuasifold T :=
  Quotient.lift (fun z ↦ T.toricMk (T.chartLift hσ e z)) fun _ _ hrel ↦ by
    obtain ⟨γ, rfl⟩ := hrel
    obtain ⟨g, hg⟩ := T.chartLift_smul_reindexLocalConeGroup hσ e γ _
    rw [hg, T.toricMk_smul_complexKernel]

/-- Evaluation of `T.chartMap hσ e` on a quotient class `localQuasifoldMk _ z`. -/
@[simp]
theorem chartMap_mk {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) (z : Fin n → ℂ) :
    T.chartMap hσ e (localQuasifoldMk (T.reindexLocalConeGroup hσ e) z) =
      T.toricMk (T.chartLift hσ e z) := by rfl

/-- `T.chartMap hσ e` is continuous. -/
theorem continuous_chartMap {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) :
    Continuous (T.chartMap hσ e) :=
  (isOpenQuotientMap_localQuasifoldMk _).isQuotientMap.continuous_iff.mpr
    (T.continuous_toricMk.comp (T.continuous_chartLift hσ e))

/-- The canonical chart sends `[0 : ⋯ : 0]` to the fixed point associated to `σ`. -/
theorem chartMap_zero {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) :
    T.chartMap hσ e (localQuasifoldMk (T.reindexLocalConeGroup hσ e) 0) = T.fixedPoint hσ := by
  rw [chartMap_mk, fixedPoint_def]
  congr 1
  ext j
  by_cases hj : j ∈ T.indexSet σ
  · simp [hj]
  · simp [hj]

/-- Every value of `T.chartMap hσ e` lies in `T.chartDomain hσ`. -/
theorem chartMap_mem_chartDomain {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ)
    (x : LocalQuasifoldModel n (T.reindexLocalConeGroup hσ e)) :
    T.chartMap hσ e x ∈ T.chartDomain hσ := by
  obtain ⟨z, rfl⟩ := (isOpenQuotientMap_localQuasifoldMk _).surjective x
  exact (T.toricMk_mem_chartDomain_iff hσ).mpr (T.chartLift_mem_openConeSet hσ e z)

/-- `T.chartMap hσ e` is injective. -/
theorem chartMap_injective {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) :
    Function.Injective (T.chartMap hσ e) := by
  intro x₁ x₂ heq
  obtain ⟨z₁, rfl⟩ := (isOpenQuotientMap_localQuasifoldMk _).surjective x₁
  obtain ⟨z₂, rfl⟩ := (isOpenQuotientMap_localQuasifoldMk _).surjective x₂
  change localQuasifoldMk _ z₁ = localQuasifoldMk _ z₂
  rw [localQuasifoldMk_eq_iff]
  obtain ⟨g, hg_ker, hgz⟩ := T.toricMk_eq_iff.mp heq
  have hg_out : ∀ j, j ∉ T.indexSet σ → (g : Fin d → ℂ) j = 1 := fun j hj ↦ by
    have hcoord := congrFun hgz j
    simpa [hj] using hcoord
  have hg_cone : g ∈ T.coneGroup hσ :=
    (T.mem_coneGroup_iff_mem_complexKernel_and_eq_one_outside hσ).mpr ⟨hg_ker, hg_out⟩
  obtain ⟨x, hx0, hxq, rfl⟩ := (T.mem_coneGroup_iff hσ).mp hg_cone
  refine ⟨realTorusExp (fun k ↦ x (e k).1), ?_, funext fun k ↦ ?_⟩
  · refine (T.mem_reindexLocalConeGroup_iff hσ e).mpr ⟨fun k ↦ x (e k).1, ?_, rfl⟩
    have hc : (fun k ↦ x (e k).1) ∘ e.symm = fun i : T.indexSet σ ↦ x i.1 := by
      ext i; simp
    rwa [hc, ← T.rayLinearMap_eq_piRestricted hσ hx0]
  · have hcoord := congrFun hgz (e k).1
    simpa using hcoord

/-- Scaling any point `u ∈ U_σ` by the element of `exp(𝔫_ℂ)` built from logarithm branches
`w_j` (`j ∉ I_σ`) brings `u` into the image of `T.chartLift hσ e`. -/
private theorem chartMap_eq_toricMk_of_exp {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ)
    (u : T.openFanSet) (w : {j : Fin d // j ∉ T.indexSet σ} → ℂ)
    (hw : ∀ j : {j : Fin d // j ∉ T.indexSet σ},
      Complex.exp (2 * ↑Real.pi * Complex.I * w j) = (u : Fin d → ℂ) j.1) :
    T.chartMap hσ e (localQuasifoldMk (T.reindexLocalConeGroup hσ e) fun k ↦
      (∏ j : {j : Fin d // j ∉ T.indexSet σ},
        expRealPower (T.rayExponents hσ j.1 (e k).1) (w j)) * (u : Fin d → ℂ) (e k).1) =
      T.toricMk u := by
  classical
  let g : (Fin d → ℂ)ˣ := torusExp fun k ↦
    if hk : k ∈ T.indexSet σ then
      ∑ j : {j : Fin d // j ∉ T.indexSet σ}, w j * (T.rayExponents hσ j.1 k : ℂ)
    else -w ⟨k, hk⟩
  have hg : g ∈ T.complexKernel :=
    T.expComplexLieAlg_le_complexKernel (T.torusExp_rayExponents_mem_expComplexLieAlg hσ w)
  rw [chartMap_mk, toricMk_eq_iff]
  refine ⟨g, hg, funext fun k ↦ ?_⟩
  simp only [Pi.mul_apply]
  by_cases hk : k ∈ T.indexSet σ
  · rw [T.chartLift_coe_of_mem hσ e _ hk]
    have hek : (e (e.symm ⟨k, hk⟩)).1 = k := by simp
    rw [hek]
    congr 1
    simp only [g, torusExp_coe_apply, hk, ↓reduceDIte, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [expRealPower_def]
    congr 1
    ring
  · rw [T.chartLift_coe_of_notMem hσ e _ hk]
    simp only [g, torusExp_coe_apply, hk, ↓reduceDIte, mul_neg, Complex.exp_neg, hw ⟨k, hk⟩]
    exact inv_mul_cancel₀ (hw ⟨k, hk⟩ ▸ Complex.exp_ne_zero _)

/-- The range of `T.chartMap hσ e` is precisely `T.chartDomain hσ`. -/
theorem range_chartMap_eq_chartDomain {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) :
    Set.range (T.chartMap hσ e) = T.chartDomain hσ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact T.chartMap_mem_chartDomain hσ e y
  · intro hx
    obtain ⟨u, hu, rfl⟩ := (T.mem_chartDomain_iff hσ).mp hx
    refine ⟨localQuasifoldMk _ fun k ↦
      (∏ j : {j : Fin d // j ∉ T.indexSet σ},
        expRealPower (T.rayExponents hσ j.1 (e k).1) (chosenLog ((u : Fin d → ℂ) j.1))) *
        (u : Fin d → ℂ) (e k).1, ?_⟩
    exact T.chartMap_eq_toricMk_of_exp hσ e u (fun j ↦ chosenLog ((u : Fin d → ℂ) j.1))
      fun j ↦ exp_chosenLog ((T.mem_openConeSet_iff.mp hu) j.1 j.2)

/-- The chart bijection `ℂ^n / Γ_σ ≃ V_σ`. -/
private noncomputable def chartEquiv {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) :
    LocalQuasifoldModel n (T.reindexLocalConeGroup hσ e) ≃ T.chartDomain hσ :=
  Equiv.ofBijective (fun x ↦ ⟨T.chartMap hσ e x, T.chartMap_mem_chartDomain hσ e x⟩)
    ⟨fun _ _ h ↦ T.chartMap_injective hσ e (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, hx⟩ := (T.range_chartMap_eq_chartDomain hσ e).symm ▸ hy
      exact ⟨x, Subtype.ext hx⟩⟩

/-- The canonical chart homeomorphism `η_σ : ℂ^n / Γ_σ ≃ₜ V_σ`. -/
noncomputable def chartHomeomorph {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) :
    LocalQuasifoldModel n (T.reindexLocalConeGroup hσ e) ≃ₜ T.chartDomain hσ where
  toEquiv := T.chartEquiv hσ e
  continuous_toFun := (T.continuous_chartMap hσ e).subtype_mk _
  continuous_invFun := by
    rw [continuous_def]
    intro W hW
    have hV :
        IsOpen (Subtype.val '' ((T.chartEquiv hσ e).symm ⁻¹' W) : Set (ToricQuasifold T)) := by
      rw [← T.isOpenQuotientMap_toricMk.isQuotientMap.isOpen_preimage, isOpen_iff_mem_nhds]
      intro u₀ hu₀
      have hu₀_dom : T.toricMk u₀ ∈ T.chartDomain hσ := by
        obtain ⟨y, _, hy⟩ := hu₀
        exact hy ▸ y.2
      have hu₀_cone : ∀ j, j ∉ T.indexSet σ → (u₀ : Fin d → ℂ) j ≠ 0 :=
        T.mem_openConeSet_iff.mp ((T.toricMk_mem_chartDomain_iff hσ).mp hu₀_dom)
      let N : Set T.openFanSet :=
        ⋂ j : {j : Fin d // j ∉ T.indexSet σ},
          {u : T.openFanSet | (u : Fin d → ℂ) j.1 ∈ Metric.ball ((u₀ : Fin d → ℂ) j.1)
            ‖(u₀ : Fin d → ℂ) j.1‖}
      have hN_open : IsOpen N := isOpen_iInter_of_finite fun j ↦
        Metric.isOpen_ball.preimage ((continuous_apply j.1).comp continuous_subtype_val)
      have hu₀_N : u₀ ∈ N := Set.mem_iInter.mpr fun j ↦
        Metric.mem_ball_self (norm_pos_iff.mpr (hu₀_cone j.1 j.2))
      let ψ : T.openFanSet → LocalQuasifoldModel n (T.reindexLocalConeGroup hσ e) := fun u ↦
        localQuasifoldMk _ fun k ↦
          (∏ j : {j : Fin d // j ∉ T.indexSet σ},
            expRealPower (T.rayExponents hσ j.1 (e k).1)
              (localLog ((u₀ : Fin d → ℂ) j.1) ((u : Fin d → ℂ) j.1))) *
            (u : Fin d → ℂ) (e k).1
      have hψ_eq : ∀ u (hu : u ∈ N), ψ u =
          (T.chartEquiv hσ e).symm ⟨T.toricMk u,
            (T.toricMk_mem_chartDomain_iff hσ).mpr (T.mem_openConeSet_iff.mpr fun j hj ↦
              ne_zero_of_mem_ball (hu₀_cone j hj) (Set.mem_iInter.mp hu ⟨j, hj⟩))⟩ := by
        intro u hu
        apply (T.chartEquiv hσ e).injective
        rw [Equiv.apply_symm_apply]
        apply Subtype.ext
        exact T.chartMap_eq_toricMk_of_exp hσ e u
          (fun j ↦ localLog ((u₀ : Fin d → ℂ) j.1) ((u : Fin d → ℂ) j.1))
          fun j ↦ exp_localLog (hu₀_cone j.1 j.2) (Set.mem_iInter.mp hu j)
      have hψ_cont : ContinuousAt ψ u₀ := by
        have hlift : ContinuousAt (fun u : T.openFanSet ↦ fun k : Fin n ↦
            (∏ j : {j : Fin d // j ∉ T.indexSet σ},
              expRealPower (T.rayExponents hσ j.1 (e k).1)
                (localLog ((u₀ : Fin d → ℂ) j.1) ((u : Fin d → ℂ) j.1))) *
              (u : Fin d → ℂ) (e k).1) u₀ := by
          rw [continuousAt_pi]
          intro k
          have hprod : ContinuousAt (fun u : T.openFanSet ↦
              ∏ j : {j : Fin d // j ∉ T.indexSet σ},
                expRealPower (T.rayExponents hσ j.1 (e k).1)
                  (localLog ((u₀ : Fin d → ℂ) j.1) ((u : Fin d → ℂ) j.1))) u₀ := by
            refine continuousAt_finset_prod fun j _ ↦ ?_
            have hcoord : ContinuousAt (fun u : T.openFanSet ↦ (u : Fin d → ℂ) j.1) u₀ :=
              ((continuous_apply j.1).comp continuous_subtype_val).continuousAt
            have hlog : ContinuousAt (fun u : T.openFanSet ↦
                localLog ((u₀ : Fin d → ℂ) j.1) ((u : Fin d → ℂ) j.1)) u₀ :=
              ContinuousAt.comp (f := fun u : T.openFanSet ↦ (u : Fin d → ℂ) j.1)
                (continuousAt_localLog (hu₀_cone j.1 j.2)
                  (Metric.mem_ball_self (norm_pos_iff.mpr (hu₀_cone j.1 j.2)))) hcoord
            exact ContinuousAt.comp (f := fun u : T.openFanSet ↦
                localLog ((u₀ : Fin d → ℂ) j.1) ((u : Fin d → ℂ) j.1))
              (differentiableAt_expRealPower _ _).continuousAt hlog
          exact hprod.mul ((continuous_apply (e k).1).comp continuous_subtype_val).continuousAt
        exact ((isOpenQuotientMap_localQuasifoldMk _).continuous.continuousAt).comp hlift
      have hψ_u₀ : ψ u₀ ∈ W := by
        rw [hψ_eq u₀ hu₀_N]
        obtain ⟨y, hyW, hyu⟩ := hu₀
        have hy_eq : (⟨T.toricMk u₀, hu₀_dom⟩ : T.chartDomain hσ) = y := Subtype.ext hyu.symm
        simpa [hy_eq] using hyW
      have hmem_nhds : N ∩ ψ ⁻¹' W ∈ nhds u₀ :=
        Filter.inter_mem (hN_open.mem_nhds hu₀_N) (hψ_cont.preimage_mem_nhds (hW.mem_nhds hψ_u₀))
      refine Filter.mem_of_superset hmem_nhds fun u ⟨huN, huW⟩ ↦ ?_
      have hu_dom : T.toricMk u ∈ T.chartDomain hσ :=
        (T.toricMk_mem_chartDomain_iff hσ).mpr (T.mem_openConeSet_iff.mpr fun j hj ↦
          ne_zero_of_mem_ball (hu₀_cone j hj) (Set.mem_iInter.mp huN ⟨j, hj⟩))
      exact ⟨⟨T.toricMk u, hu_dom⟩, by simpa [hψ_eq u huN] using huW, rfl⟩
    change IsOpen ((T.chartEquiv hσ e).symm ⁻¹' W)
    have hpre : ((T.chartEquiv hσ e).symm ⁻¹' W) =
        Subtype.val ⁻¹' (Subtype.val '' ((T.chartEquiv hσ e).symm ⁻¹' W)) :=
      (Set.preimage_image_eq _ Subtype.val_injective).symm
    rw [hpre]
    exact hV.preimage continuous_subtype_val

/-- Underlying point of `T.chartHomeomorph hσ e x` in `ToricQuasifold T`. -/
@[simp]
theorem chartHomeomorph_coe {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ)
    (x : LocalQuasifoldModel n (T.reindexLocalConeGroup hσ e)) :
    (T.chartHomeomorph hσ e x : ToricQuasifold T) = T.chartMap hσ e x := by rfl

/-- `T.chartMap hσ e` applied to `(T.chartHomeomorph hσ e).symm y` recovers `y.1`. -/
@[simp]
theorem chartMap_chartHomeomorph_symm {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) (y : T.chartDomain hσ) :
    T.chartMap hσ e ((T.chartHomeomorph hσ e).symm y) = y.1 := by
  have h := congrArg Subtype.val ((T.chartHomeomorph hσ e).apply_symm_apply y)
  exact h

/-- `T.chartMap hσ e : ℂ^n / Γ_σ → X_Σ` is an open embedding. -/
theorem isOpenEmbedding_chartMap {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) :
    Topology.IsOpenEmbedding (T.chartMap hσ e) := by
  have hcomp : T.chartMap hσ e = Subtype.val ∘ T.chartHomeomorph hσ e := rfl
  rw [hcomp]
  exact (T.isOpen_chartDomain hσ).isOpenEmbedding_subtypeVal.comp
    (T.chartHomeomorph hσ e).isOpenEmbedding

/-- The canonical chart `(ℂ^n, Γ_σ, V_σ, η_σ)` attached to a maximal cone `σ` and a renumbering
`e : Fin n ≃ I_σ`. -/
noncomputable def canonicalChart {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) :
    QuasifoldChart n (ToricQuasifold T) where
  group := T.reindexLocalConeGroup hσ e
  countable_group := T.countable_reindexLocalConeGroup hσ e
  group_le_unitTorus := T.reindexLocalConeGroup_le_unitTorusSubgroup hσ e
  domain := T.chartDomain hσ
  isOpen_domain := T.isOpen_chartDomain hσ
  homeomorph := T.chartHomeomorph hσ e

/-- The canonical order-preserving enumeration `Fin n ≃ I_σ` of the active rays of a maximal cone
`σ`. -/
noncomputable def canonicalIndexEquiv {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) : Fin n ≃ T.indexSet σ :=
  ((T.indexSet σ).orderIsoOfFin (T.card_indexSet_of_mem_maximalCones hσ)).toEquiv

/-- The canonical finite atlas on `ToricQuasifold T`, assigning one chart `(ℂ^n, Γ_σ, V_σ, η_σ)`
to each maximal cone `σ` of `T.fan`. -/
noncomputable def canonicalAtlas :
    maximalCones T.fan → QuasifoldChart n (ToricQuasifold T) :=
  fun σ ↦ T.canonicalChart σ.2 (T.canonicalIndexEquiv σ.2)

/-- The index set of maximal cones (and hence of `T.canonicalAtlas`) is finite. -/
theorem finite_maximalCones : (maximalCones T.fan).Finite :=
  T.fan.finite_cones.subset fun _ hσ ↦ (mem_maximalCones_iff.mp hσ).1

/-- The chart domains of `T.canonicalAtlas` cover all of `ToricQuasifold T`. -/
theorem canonicalAtlas_covers :
    (⋃ σ : maximalCones T.fan, (T.canonicalAtlas σ).domain) = Set.univ := by
  simpa [canonicalAtlas, canonicalChart, Set.iUnion_subtype] using T.iUnion_chartDomain

/-- For each maximal cone `σ`, the chart `T.canonicalAtlas ⟨σ, hσ⟩` sends `[0 : ⋯ : 0]` to the
corresponding fixed point `T.fixedPoint hσ`. -/
theorem canonicalAtlas_chart_at_fixedPoint (σ : maximalCones T.fan) :
    ((T.canonicalAtlas σ).homeomorph (localQuasifoldMk _ 0) : ToricQuasifold T) =
      T.fixedPoint σ.2 :=
  T.chartMap_zero σ.2 (T.canonicalIndexEquiv σ.2)

end CanonicalCharts

/-! ### 3. Chart Transitions in Terms of Generalized Laurent Monomials -/

section ChartTransitions

/-- The overlap preimage `η_τ⁻¹(V_σ ∩ V_τ) ⊆ ℂ^n / Γ_τ`. -/
noncomputable def chartOverlap {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) :
    Set (LocalQuasifoldModel n (T.reindexLocalConeGroup hτ eτ)) :=
  T.chartMap hτ eτ ⁻¹' T.chartDomain hσ

/-- Definitional unfolding of `FundamentalTriple.chartOverlap`. -/
theorem chartOverlap_def {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) :
    T.chartOverlap hτ eτ hσ = T.chartMap hτ eτ ⁻¹' T.chartDomain hσ := by rfl

/-- `T.chartOverlap hτ eτ hσ` is open in `ℂ^n / Γ_τ`. -/
theorem isOpen_chartOverlap {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) :
    IsOpen (T.chartOverlap hτ eτ hσ) :=
  (T.isOpen_chartDomain hσ).preimage (T.continuous_chartMap hτ eτ)

/-- Characterization of the overlap preimage `η_τ⁻¹(V_σ ∩ V_τ)`: a class `[z]` belongs to the
overlap iff every coordinate indexed by `I_τ \ I_σ` is nonzero. -/
theorem mem_chartOverlap_iff {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) {z : Fin n → ℂ} :
    localQuasifoldMk (T.reindexLocalConeGroup hτ eτ) z ∈ T.chartOverlap hτ eτ hσ ↔
      ∀ l : Fin n, (eτ l).1 ∉ T.indexSet σ → z l ≠ 0 := by
  rw [chartOverlap_def, Set.mem_preimage, chartMap_mk, toricMk_mem_chartDomain_iff,
    mem_openConeSet_iff]
  constructor
  · intro hz l hl
    have h := hz (eτ l).1 hl
    rwa [T.chartLift_coe_equiv hτ eτ z l] at h
  · intro hz j hj
    by_cases hjτ : j ∈ T.indexSet τ
    · rw [T.chartLift_coe_of_mem hτ eτ z hjτ]
      refine hz (eτ.symm ⟨j, hjτ⟩) ?_
      simpa using hj
    · rw [T.chartLift_coe_of_notMem hτ eτ z hjτ]
      exact one_ne_zero

/-- The overlap preimage `η_τ⁻¹(V_σ ∩ V_τ)` is always nonempty. -/
theorem nonempty_chartOverlap {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) :
    (T.chartOverlap hτ eτ hσ).Nonempty :=
  ⟨localQuasifoldMk _ (fun _ ↦ 1),
    (T.mem_chartOverlap_iff hτ eτ hσ).mpr fun _ _ ↦ one_ne_zero⟩

/-- The chart transition bijection `η_τ⁻¹(V_σ ∩ V_τ) ≃ η_σ⁻¹(V_σ ∩ V_τ)`. -/
private noncomputable def chartTransitionEquiv {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) (eσ : Fin n ≃ T.indexSet σ) :
    T.chartOverlap hτ eτ hσ ≃ T.chartOverlap hσ eσ hτ where
  toFun x :=
    ⟨(T.chartHomeomorph hσ eσ).symm ⟨T.chartMap hτ eτ x.1, x.2⟩, by
      rw [chartOverlap_def, Set.mem_preimage, chartMap_chartHomeomorph_symm]
      exact T.chartMap_mem_chartDomain hτ eτ x.1⟩
  invFun y :=
    ⟨(T.chartHomeomorph hτ eτ).symm ⟨T.chartMap hσ eσ y.1, y.2⟩, by
      rw [chartOverlap_def, Set.mem_preimage, chartMap_chartHomeomorph_symm]
      exact T.chartMap_mem_chartDomain hσ eσ y.1⟩
  left_inv x := by
    apply Subtype.ext
    apply T.chartMap_injective hτ eτ
    simp only [chartMap_chartHomeomorph_symm]
  right_inv y := by
    apply Subtype.ext
    apply T.chartMap_injective hσ eσ
    simp only [chartMap_chartHomeomorph_symm]

/-- The chart transition homeomorphism
`η_σ⁻¹ ∘ η_τ : η_τ⁻¹(V_σ ∩ V_τ) ≃ₜ η_σ⁻¹(V_σ ∩ V_τ)`. -/
noncomputable def chartTransition {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) (eσ : Fin n ≃ T.indexSet σ) :
    T.chartOverlap hτ eτ hσ ≃ₜ T.chartOverlap hσ eσ hτ where
  toEquiv := T.chartTransitionEquiv hτ eτ hσ eσ
  continuous_toFun :=
    ((T.chartHomeomorph hσ eσ).symm.continuous.comp
      (((T.continuous_chartMap hτ eτ).comp continuous_subtype_val).subtype_mk _)).subtype_mk _
  continuous_invFun :=
    ((T.chartHomeomorph hτ eτ).symm.continuous.comp
      (((T.continuous_chartMap hσ eσ).comp continuous_subtype_val).subtype_mk _)).subtype_mk _

/-- `T.chartMap hσ eσ ∘ T.chartTransition hτ eτ hσ eσ = T.chartMap hτ eτ` on the overlap. -/
@[simp]
theorem chartMap_chartTransition {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) (eσ : Fin n ≃ T.indexSet σ)
    (x : T.chartOverlap hτ eτ hσ) :
    T.chartMap hσ eσ (T.chartTransition hτ eτ hσ eσ x).1 = T.chartMap hτ eτ x.1 :=
  T.chartMap_chartHomeomorph_symm hσ eσ ⟨T.chartMap hτ eτ x.1, x.2⟩

/-- The inverse of `T.chartTransition hτ eτ hσ eσ` is `T.chartTransition hσ eσ hτ eτ`. -/
theorem chartTransition_symm {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) (eσ : Fin n ≃ T.indexSet σ) :
    (T.chartTransition hτ eτ hσ eσ).symm = T.chartTransition hσ eσ hτ eτ := by
  ext x
  rfl

/-- The explicit element of `exp(𝔫_ℂ)` moving a lifted `τ`-chart representative into the `σ`-chart
section: on `I_σ` it multiplies by `∏_{j ∈ I_τ \ I_σ} z_j^{a_{i, j}}`, on `I_τ \ I_σ` by `z_j⁻¹`,
and outside `I_σ ∪ I_τ` by `1`. -/
noncomputable def transitionOrbitElement {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (_hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan)
    (w : {l : Fin n // (eτ l).1 ∉ T.indexSet σ} → ℂ) : (Fin d → ℂ)ˣ := by
  classical
  let wExt : {j : Fin d // j ∉ T.indexSet σ} → ℂ := fun j ↦
    if hj : j.1 ∈ T.indexSet τ then w ⟨eτ.symm ⟨j.1, hj⟩, by simpa using j.2⟩ else 0
  exact torusExp fun k ↦
    if hk : k ∈ T.indexSet σ then
      ∑ j : {j : Fin d // j ∉ T.indexSet σ}, wExt j * (T.rayExponents hσ j.1 k : ℂ)
    else -wExt ⟨k, hk⟩

/-- `T.transitionOrbitElement` belongs to `exp(𝔫_ℂ)`. -/
theorem transitionOrbitElement_mem_expComplexLieAlg
    {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan)
    (w : {l : Fin n // (eτ l).1 ∉ T.indexSet σ} → ℂ) :
    T.transitionOrbitElement hτ eτ hσ w ∈ T.expComplexLieAlg := by
  classical
  exact T.torusExp_rayExponents_mem_expComplexLieAlg hσ fun j ↦
    if hj : j.1 ∈ T.indexSet τ then w ⟨eτ.symm ⟨j.1, hj⟩, by simpa using j.2⟩ else 0

/-- Coordinate of `T.transitionOrbitElement` at an index `k ∈ I_σ`. -/
theorem transitionOrbitElement_coe_of_mem_sigma
    {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan)
    (w : {l : Fin n // (eτ l).1 ∉ T.indexSet σ} → ℂ) {k : Fin d} (hk : k ∈ T.indexSet σ) :
    (T.transitionOrbitElement hτ eτ hσ w : Fin d → ℂ) k =
      ∏ l : {l : Fin n // (eτ l).1 ∉ T.indexSet σ},
        expRealPower (T.rayExponents hσ (eτ l).1 k) (w l) := by
  classical
  simp only [transitionOrbitElement, torusExp_coe_apply, hk, ↓reduceDIte, Finset.mul_sum,
    Complex.exp_sum]
  let f : {j : Fin d // j ∉ T.indexSet σ} → ℂ := fun j ↦
    Complex.exp (2 * ↑Real.pi * Complex.I *
      ((if hj : j.1 ∈ T.indexSet τ then w ⟨eτ.symm ⟨j.1, hj⟩, by simpa using j.2⟩ else 0) *
        (T.rayExponents hσ j.1 k : ℂ)))
  change ∏ j : {j : Fin d // j ∉ T.indexSet σ}, f j = _
  have hfilter :
      (∏ j : {j : Fin d // j ∉ T.indexSet σ}, f j) =
      ∏ j ∈ Finset.univ.filter (fun j : {j : Fin d // j ∉ T.indexSet σ} ↦ j.1 ∈ T.indexSet τ),
        f j := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    have hjτ : j.1 ∉ T.indexSet τ := by simpa [Finset.mem_filter] using hj
    simp only [f, hjτ, ↓reduceDIte, zero_mul, mul_zero, Complex.exp_zero]
  rw [hfilter]
  symm
  refine Finset.prod_bij
    (fun l _ ↦ (⟨(eτ l).1, l.2⟩ : {j : Fin d // j ∉ T.indexSet σ}))
    (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eτ l).2⟩) ?_ ?_ ?_
  · intro l₁ _ l₂ _ heq
    have hval : (eτ l₁.1).1 = (eτ l₂.1).1 :=
      congrArg (Subtype.val : {j : Fin d // j ∉ T.indexSet σ} → Fin d) heq
    exact Subtype.ext (eτ.injective (Subtype.ext hval))
  · intro j hj
    have hjτ : j.1 ∈ T.indexSet τ := (Finset.mem_filter.mp hj).2
    refine ⟨⟨eτ.symm ⟨j.1, hjτ⟩, by simpa using j.2⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    simp
  · intro l _
    simp only [f, (eτ l).2, ↓reduceDIte, expRealPower_def]
    have hl : (⟨eτ.symm ⟨(eτ l).1, (eτ l).2⟩, by simpa using l.2⟩ :
        {l : Fin n // (eτ l).1 ∉ T.indexSet σ}) = l := Subtype.ext (by simp)
    rw [hl]
    congr 1
    ring

/-- Coordinate of `T.transitionOrbitElement` at an index `k ∈ I_τ \ I_σ`. -/
theorem transitionOrbitElement_coe_of_mem_tau_diff
    {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan)
    (w : {l : Fin n // (eτ l).1 ∉ T.indexSet σ} → ℂ) {k : Fin d}
    (hkσ : k ∉ T.indexSet σ) (hkτ : k ∈ T.indexSet τ) :
    (T.transitionOrbitElement hτ eτ hσ w : Fin d → ℂ) k =
      (Complex.exp (2 * ↑Real.pi * Complex.I *
        w ⟨eτ.symm ⟨k, hkτ⟩, by simpa using hkσ⟩))⁻¹ := by
  classical
  simp only [transitionOrbitElement, torusExp_coe_apply, hkσ, hkτ, ↓reduceDIte, mul_neg,
    Complex.exp_neg]

/-- Coordinate of `T.transitionOrbitElement` outside `I_σ ∪ I_τ` is `1`. -/
theorem transitionOrbitElement_coe_of_notMem_union
    {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan)
    (w : {l : Fin n // (eτ l).1 ∉ T.indexSet σ} → ℂ) {k : Fin d}
    (hkσ : k ∉ T.indexSet σ) (hkτ : k ∉ T.indexSet τ) :
    (T.transitionOrbitElement hτ eτ hσ w : Fin d → ℂ) k = 1 := by
  classical
  simp only [transitionOrbitElement, torusExp_coe_apply, hkσ, hkτ, ↓reduceDIte, neg_zero,
    mul_zero, Complex.exp_zero]

/-- Coordinatewise Laurent transition formula `ℂ^n → ℂ^n` attached to logarithm branches `w` on
`I_τ \ I_σ`. -/
noncomputable def transitionLift {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (_hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) (eσ : Fin n ≃ T.indexSet σ)
    (z : Fin n → ℂ) (w : {l : Fin n // (eτ l).1 ∉ T.indexSet σ} → ℂ) : Fin n → ℂ := by
  classical
  exact fun k ↦
    let factor :=
      ∏ l : {l : Fin n // (eτ l).1 ∉ T.indexSet σ},
        expRealPower (T.rayExponents hσ (eτ l).1 (eσ k).1) (w l)
    if h : (eσ k).1 ∈ T.indexSet τ then
      factor * z (eτ.symm ⟨(eσ k).1, h⟩)
    else
      factor

/-- Coordinate of `T.transitionLift` when `(eσ k).1 ∉ I_τ`. -/
@[simp]
theorem transitionLift_apply_of_notMem {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) (eσ : Fin n ≃ T.indexSet σ)
    (z : Fin n → ℂ) (w : {l : Fin n // (eτ l).1 ∉ T.indexSet σ} → ℂ) {k : Fin n}
    (hk : (eσ k).1 ∉ T.indexSet τ) :
    T.transitionLift hτ eτ hσ eσ z w k =
      ∏ l : {l : Fin n // (eτ l).1 ∉ T.indexSet σ},
        expRealPower (T.rayExponents hσ (eτ l).1 (eσ k).1) (w l) := by
  classical
  simp only [transitionLift, hk, ↓reduceDIte]

/-- Coordinate of `T.transitionLift` when `(eσ k).1 ∈ I_τ`. -/
@[simp]
theorem transitionLift_apply_of_mem {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) (eσ : Fin n ≃ T.indexSet σ)
    (z : Fin n → ℂ) (w : {l : Fin n // (eτ l).1 ∉ T.indexSet σ} → ℂ) {k : Fin n}
    (hk : (eσ k).1 ∈ T.indexSet τ) :
    T.transitionLift hτ eτ hσ eσ z w k =
      (∏ l : {l : Fin n // (eτ l).1 ∉ T.indexSet σ},
        expRealPower (T.rayExponents hσ (eτ l).1 (eσ k).1) (w l)) *
        z (eτ.symm ⟨(eσ k).1, hk⟩) := by
  classical
  simp only [transitionLift, hk, ↓reduceDIte]

/-- Acting on `T.chartLift hτ eτ z` by `T.transitionOrbitElement` produces
`T.chartLift hσ eσ (T.transitionLift ...)`. -/
theorem transitionOrbitElement_smul_chartLift
    {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) (eσ : Fin n ≃ T.indexSet σ)
    {z : Fin n → ℂ} (w : {l : Fin n // (eτ l).1 ∉ T.indexSet σ} → ℂ)
    (hw : ∀ l : {l : Fin n // (eτ l).1 ∉ T.indexSet σ},
      Complex.exp (2 * ↑Real.pi * Complex.I * w l) = z l.1) :
    (⟨T.transitionOrbitElement hτ eτ hσ w,
      T.expComplexLieAlg_le_complexKernel
        (T.transitionOrbitElement_mem_expComplexLieAlg hτ eτ hσ w)⟩ : T.complexKernel) •
      T.chartLift hτ eτ z =
      T.chartLift hσ eσ (T.transitionLift hτ eτ hσ eσ z w) := by
  ext k
  simp only [complexKernel_smul_openFanSet_coe, Pi.mul_apply]
  by_cases hkσ : k ∈ T.indexSet σ
  · rw [T.transitionOrbitElement_coe_of_mem_sigma hτ eτ hσ w hkσ,
      T.chartLift_coe_of_mem hσ eσ _ hkσ]
    have heσk : (eσ (eσ.symm ⟨k, hkσ⟩)).1 = k := by simp
    by_cases hkτ : k ∈ T.indexSet τ
    · rw [T.chartLift_coe_of_mem hτ eτ z hkτ,
        T.transitionLift_apply_of_mem hτ eτ hσ eσ z w (heσk.symm ▸ hkτ)]
      simp only [heσk]
    · rw [T.chartLift_coe_of_notMem hτ eτ z hkτ, mul_one,
        T.transitionLift_apply_of_notMem hτ eτ hσ eσ z w (heσk.symm ▸ hkτ)]
      simp only [heσk]
  · rw [T.chartLift_coe_of_notMem hσ eσ _ hkσ]
    by_cases hkτ : k ∈ T.indexSet τ
    · rw [T.transitionOrbitElement_coe_of_mem_tau_diff hτ eτ hσ w hkσ hkτ,
        T.chartLift_coe_of_mem hτ eτ z hkτ, hw ⟨eτ.symm ⟨k, hkτ⟩, by simpa using hkσ⟩]
      exact inv_mul_cancel₀
        (hw ⟨eτ.symm ⟨k, hkτ⟩, by simpa using hkσ⟩ ▸ Complex.exp_ne_zero _)
    · rw [T.transitionOrbitElement_coe_of_notMem_union hτ eτ hσ w hkσ hkτ,
        T.chartLift_coe_of_notMem hτ eτ z hkτ, mul_one]

/-- **Theorem 2.3 (generalized Laurent transition formula)**: for any `z` in the overlap and any
choice of logarithm branches `w` for the `I_τ \ I_σ` coordinates, the transition homeomorphism
`η_σ⁻¹ ∘ η_τ` sends `[z]` to `[T.transitionLift hτ eτ hσ eσ z w]`. -/
theorem chartTransition_eq_laurent
    {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) (eσ : Fin n ≃ T.indexSet σ)
    {z : Fin n → ℂ} (hz : ∀ l : Fin n, (eτ l).1 ∉ T.indexSet σ → z l ≠ 0)
    (w : {l : Fin n // (eτ l).1 ∉ T.indexSet σ} → ℂ)
    (hw : ∀ l : {l : Fin n // (eτ l).1 ∉ T.indexSet σ},
      Complex.exp (2 * ↑Real.pi * Complex.I * w l) = z l.1) :
    (T.chartTransition hτ eτ hσ eσ
      ⟨localQuasifoldMk _ z, (T.mem_chartOverlap_iff hτ eτ hσ).mpr hz⟩).1 =
      localQuasifoldMk _ (T.transitionLift hτ eτ hσ eσ z w) := by
  apply T.chartMap_injective hσ eσ
  rw [chartMap_chartTransition, chartMap_mk, chartMap_mk,
    ← T.transitionOrbitElement_smul_chartLift hτ eτ hσ eσ w hw,
    T.toricMk_smul_complexKernel]

/-- Canonical principal-logarithm specialization of `chartTransition_eq_laurent`. -/
theorem chartTransition_eq_laurent_chosenLog
    {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) (eσ : Fin n ≃ T.indexSet σ)
    {z : Fin n → ℂ} (hz : ∀ l : Fin n, (eτ l).1 ∉ T.indexSet σ → z l ≠ 0) :
    (T.chartTransition hτ eτ hσ eσ
      ⟨localQuasifoldMk _ z, (T.mem_chartOverlap_iff hτ eτ hσ).mpr hz⟩).1 =
      localQuasifoldMk _
        (T.transitionLift hτ eτ hσ eσ z fun l ↦ chosenLog (z l.1)) :=
  T.chartTransition_eq_laurent hτ eτ hσ eσ hz (fun l ↦ chosenLog (z l.1))
    fun l ↦ exp_chosenLog (hz l.1 l.2)

/-- **Theorem 2.3 (aligned-index transition formula)**: when `I_σ` places `I_σ \ I_τ` in positions
`0, ..., h - 1` and `I_σ ∩ I_τ` in positions `h, ..., n - 1`, while `I_τ` places `I_σ ∩ I_τ` in
positions `0, ..., n - h - 1` (matching `eσ k` with `eτ (k - h)`) and `I_τ \ I_σ` in positions
`n - h, ..., n - 1`, the transition map takes `[z]` to `[y]` where
`y k = ∏_{l ≥ n - h} z_l^{a_{k, l}}` for `k < h` and
`y k = (∏_{l ≥ n - h} z_l^{a_{k, l}}) * z_{k - h}` for `k ≥ h`. -/
theorem chartTransition_standard_renumbering
    {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) (eσ : Fin n ≃ T.indexSet σ)
    {h : ℕ}
    (hσ_mem : ∀ k : Fin n, (eσ k).1 ∈ T.indexSet τ ↔ h ≤ k.1)
    (hτ_mem : ∀ l : Fin n, (eτ l).1 ∈ T.indexSet σ ↔ l.1 < n - h)
    (hmatch : ∀ (k : Fin n) (hk : h ≤ k.1), (eσ k).1 = (eτ ⟨k.1 - h, by omega⟩).1)
    {z : Fin n → ℂ} (hz : ∀ l : Fin n, n - h ≤ l.1 → z l ≠ 0) :
    (T.chartTransition hτ eτ hσ eσ
      ⟨localQuasifoldMk _ z, (T.mem_chartOverlap_iff hτ eτ hσ).mpr fun l hl ↦
        hz l (by have := (hτ_mem l).not.mp hl; omega)⟩).1 =
      localQuasifoldMk _ fun k : Fin n ↦
        let factor :=
          ∏ l ∈ Finset.univ.filter (fun l : Fin n ↦ n - h ≤ l.1),
            expRealPower (T.rayExponents hσ (eτ l).1 (eσ k).1) (chosenLog (z l))
        if hk : h ≤ k.1 then factor * z ⟨k.1 - h, by omega⟩ else factor := by
  have hz' : ∀ l : Fin n, (eτ l).1 ∉ T.indexSet σ → z l ≠ 0 :=
    fun l hl ↦ hz l (by have := (hτ_mem l).not.mp hl; omega)
  rw [T.chartTransition_eq_laurent_chosenLog hτ eτ hσ eσ hz']
  congr 1
  ext k
  have hprod :
      (∏ l : {l : Fin n // (eτ l).1 ∉ T.indexSet σ},
        expRealPower (T.rayExponents hσ (eτ l).1 (eσ k).1) (chosenLog (z l.1))) =
      ∏ l ∈ Finset.univ.filter (fun l : Fin n ↦ n - h ≤ l.1),
        expRealPower (T.rayExponents hσ (eτ l).1 (eσ k).1) (chosenLog (z l)) := by
    refine Finset.prod_bij (fun l _ ↦ l.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro l _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by have := (hτ_mem l.1).not.mp l.2; omega⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro l hl
      rw [Finset.mem_filter] at hl
      exact ⟨⟨l, (hτ_mem l).not.mpr (by omega)⟩, Finset.mem_univ _, rfl⟩
  by_cases hk : h ≤ k.1
  · have hkτ : (eσ k).1 ∈ T.indexSet τ := (hσ_mem k).mpr hk
    rw [T.transitionLift_apply_of_mem hτ eτ hσ eσ z _ hkτ, hprod]
    simp only [hk, ↓reduceDIte]
    congr 2
    apply eτ.injective
    apply Subtype.ext
    simpa using hmatch k hk
  · have hkτ : (eσ k).1 ∉ T.indexSet τ := (hσ_mem k).not.mpr hk
    rw [T.transitionLift_apply_of_notMem hτ eτ hσ eσ z _ hkτ, hprod]
    simp only [hk, ↓reduceDIte]

/-- For an active ray index `i ∈ I_σ`, `T.rayExponents hσ i` is the standard basis vector `e_i`. -/
private theorem rayExponents_of_mem_indexSet {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) {i : Fin d} (hi : i ∈ T.indexSet σ) (k : Fin d) :
    T.rayExponents hσ i k = if k = i then 1 else 0 := by
  have hzero : ∀ j, j ∉ T.indexSet σ → (Pi.single i (1 : ℝ) : Fin d → ℝ) j = 0 := fun j hj ↦ by
    have hne : j ≠ i := fun h ↦ hj (h.symm ▸ hi)
    simp [Pi.single_eq_of_ne hne]
  have hpi : T.piRestricted hσ (fun j : T.indexSet σ ↦ T.rayExponents hσ i j.1) =
      T.piRestricted hσ (fun j : T.indexSet σ ↦ (Pi.single i (1 : ℝ) : Fin d → ℝ) j.1) := by
    rw [← T.rayLinearMap_eq_piRestricted hσ (fun _ hj ↦ T.rayExponents_apply_of_notMem hσ i hj),
      ← T.rayLinearMap_eq_piRestricted hσ hzero, T.rayLinearMap_rayExponents hσ i,
      T.rayLinearMap_single, one_smul]
  have hinj := (T.piRestricted hσ).injective hpi
  by_cases hk : k ∈ T.indexSet σ
  · have hcoord := congrFun hinj ⟨k, hk⟩
    simpa [Pi.single_apply] using hcoord
  · rw [T.rayExponents_apply_of_notMem hσ i hk]
    have hne : k ≠ i := fun h ↦ hk (h.symm ▸ hi)
    simp [hne]

/-- Exponent vectors `a_l ∈ ℝ^n` (`l : Fin n`) expressing the torus transition
`(ℂ*)^n / Γ_τ → (ℂ*)^n / Γ_σ` as a single multi-variable generalized Laurent monomial
`laurentMonomial`. -/
noncomputable def transitionExponents {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (_hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) (eσ : Fin n ≃ T.indexSet σ)
    (l : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k : Fin n ↦ T.rayExponents hσ (eτ l).1 (eσ k).1

/-- Every column `T.transitionExponents hτ eτ hσ eσ l` belongs to the target quasilattice
`T.reindexQuasilattice hσ eσ`. -/
theorem transitionExponents_mem_reindexQuasilattice
    {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) (eσ : Fin n ≃ T.indexSet σ) (l : Fin n) :
    T.transitionExponents hτ eτ hσ eσ l ∈ T.reindexQuasilattice hσ eσ := by
  rw [mem_reindexQuasilattice_iff]
  have hfun : ((T.transitionExponents hτ eτ hσ eσ l).ofLp ∘ eσ.symm) =
      fun j : T.indexSet σ ↦ T.rayExponents hσ (eτ l).1 j.1 := by
    ext j
    simp [transitionExponents]
  rw [hfun, ← T.rayLinearMap_eq_piRestricted hσ
      (fun _ hj ↦ T.rayExponents_apply_of_notMem hσ (eτ l).1 hj),
    T.rayLinearMap_rayExponents hσ (eτ l).1]
  exact T.rays_mem_quasilattice (eτ l).1

/-- Canonical embedding `(ℂ*)^n / exp(Q_σ) → ℂ^n / Γ_σ` of the local quasitorus model into the
local quasifold chart. -/
noncomputable def quasitorusToLocalChart {σ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hσ : σ ∈ maximalCones T.fan) (e : Fin n ≃ T.indexSet σ) :
    LocalQuasitorusModel n (expQuasilattice (T.reindexQuasilattice hσ e)) →
      LocalQuasifoldModel n (T.reindexLocalConeGroup hσ e) :=
  Quotient.lift (fun z : (Fin n → ℂ)ˣ ↦ localQuasifoldMk _ (z : Fin n → ℂ)) fun _ _ hrel ↦ by
    obtain ⟨⟨γ, hγ⟩, hγz⟩ := hrel
    rw [localQuasifoldMk_eq_iff]
    exact ⟨γ, (T.reindexLocalConeGroup_eq_expQuasilattice hσ e).symm ▸ hγ, congrArg Units.val hγz⟩

/-- On the torus `(ℂ*)^n`, the chart transition `η_σ⁻¹ ∘ η_τ` coincides with the multi-variable
generalized Laurent monomial `laurentMonomial` of `LaurentMonomial.lean`. -/
theorem chartTransition_torus_eq_laurentMonomial
    {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) (eσ : Fin n ≃ T.indexSet σ)
    (z : (Fin n → ℂ)ˣ) :
    (T.chartTransition hτ eτ hσ eσ
      ⟨localQuasifoldMk _ (z : Fin n → ℂ), (T.mem_chartOverlap_iff hτ eτ hσ).mpr fun l _ ↦
        left_ne_zero_of_mul_eq_one (congrFun z.val_inv l)⟩).1 =
      T.quasitorusToLocalChart hσ eσ
        (laurentMonomial (T.reindexQuasilattice hσ eσ) Finset.univ
          (T.transitionExponents hτ eτ hσ eσ) z) := by
  classical
  have hz_ne : ∀ l : Fin n, (z : Fin n → ℂ) l ≠ 0 :=
    fun l ↦ left_ne_zero_of_mul_eq_one (congrFun z.val_inv l)
  rw [T.chartTransition_eq_laurent_chosenLog hτ eτ hσ eσ (fun l _ ↦ hz_ne l), laurentMonomial_def]
  change localQuasifoldMk _ _ = localQuasifoldMk _ _
  congr 1
  ext k
  rw [laurentMonomialVec_coe_apply]
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun l : Fin n ↦ (eτ l).1 ∉ T.indexSet σ)
    (f := fun l : Fin n ↦
      expRealPower (T.transitionExponents hτ eτ hσ eσ l k)
        (chosenLog ((z : Fin n → ℂ) l)))).symm
  rw [hsplit]
  have hfirst :
      (∏ l ∈ Finset.univ.filter (fun l : Fin n ↦ (eτ l).1 ∉ T.indexSet σ),
        expRealPower (T.transitionExponents hτ eτ hσ eσ l k) (chosenLog ((z : Fin n → ℂ) l))) =
      ∏ l : {l : Fin n // (eτ l).1 ∉ T.indexSet σ},
        expRealPower (T.rayExponents hσ (eτ l).1 (eσ k).1) (chosenLog ((z : Fin n → ℂ) l.1)) := by
    symm
    refine Finset.prod_bij (fun l _ ↦ l.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro l hl; exact ⟨⟨l, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, rfl⟩
  rw [hfirst]
  by_cases hk : (eσ k).1 ∈ T.indexSet τ
  · rw [T.transitionLift_apply_of_mem hτ eτ hσ eσ (z : Fin n → ℂ) _ hk]
    congr 1
    let l₀ : Fin n := eτ.symm ⟨(eσ k).1, hk⟩
    have hl₀_mem : l₀ ∈ Finset.univ.filter (fun l : Fin n ↦ ¬(eτ l).1 ∉ T.indexSet σ) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [l₀]⟩
    symm
    rw [Finset.prod_eq_single l₀]
    · have heq : (eτ l₀).1 = (eσ k).1 := by simp [l₀]
      change expRealPower (T.rayExponents hσ (eτ l₀).1 (eσ k).1)
        (chosenLog ((z : Fin n → ℂ) l₀)) = (z : Fin n → ℂ) l₀
      rw [heq, T.rayExponents_of_mem_indexSet hσ (eσ k).2 (eσ k).1]
      simp [exp_chosenLog (hz_ne l₀)]
    · intro l hl hne
      have hlσ : (eτ l).1 ∈ T.indexSet σ := not_not.mp (Finset.mem_filter.mp hl).2
      have hval_ne : (eσ k).1 ≠ (eτ l).1 := by
        intro heq
        apply hne
        apply eτ.injective
        apply Subtype.ext
        simpa [l₀] using heq.symm
      change expRealPower (T.rayExponents hσ (eτ l).1 (eσ k).1)
        (chosenLog ((z : Fin n → ℂ) l)) = 1
      rw [T.rayExponents_of_mem_indexSet hσ hlσ (eσ k).1]
      simp [hval_ne]
    · exact fun h ↦ absurd hl₀_mem h
  · rw [T.transitionLift_apply_of_notMem hτ eτ hσ eσ (z : Fin n → ℂ) _ hk]
    suffices h1 :
        (∏ l ∈ Finset.univ.filter (fun l : Fin n ↦ ¬(eτ l).1 ∉ T.indexSet σ),
          expRealPower (T.transitionExponents hτ eτ hσ eσ l k)
            (chosenLog ((z : Fin n → ℂ) l))) = 1 by
      rw [h1, mul_one]
    refine Finset.prod_eq_one fun l hl ↦ ?_
    have hlσ : (eτ l).1 ∈ T.indexSet σ := not_not.mp (Finset.mem_filter.mp hl).2
    have hval_ne : (eσ k).1 ≠ (eτ l).1 := fun h ↦ hk (h ▸ (eτ l).2)
    change expRealPower (T.rayExponents hσ (eτ l).1 (eσ k).1)
      (chosenLog ((z : Fin n → ℂ) l)) = 1
    rw [T.rayExponents_of_mem_indexSet hσ hlσ (eσ k).1]
    simp [hval_ne]

/-- **Local holomorphicity of chart transitions**: around any point `z₀` in the overlap, the chart
transition `η_σ⁻¹ ∘ η_τ` admits an explicit holomorphic lift `Φ : ℂ^n → ℂ^n` on the open polydisk
`{z | ∀ l, (eτ l).1 ∉ I_σ → z l ∈ ball (z₀ l) ‖z₀ l‖}`. -/
theorem chartTransition_local_holomorphic
    {σ τ : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    (hτ : τ ∈ maximalCones T.fan) (eτ : Fin n ≃ T.indexSet τ)
    (hσ : σ ∈ maximalCones T.fan) (eσ : Fin n ≃ T.indexSet σ)
    {z₀ : Fin n → ℂ} (hz₀ : ∀ l : Fin n, (eτ l).1 ∉ T.indexSet σ → z₀ l ≠ 0) :
    let U : Set (Fin n → ℂ) :=
      {z | ∀ l : Fin n, (eτ l).1 ∉ T.indexSet σ → z l ∈ Metric.ball (z₀ l) ‖z₀ l‖}
    let Φ : (Fin n → ℂ) → (Fin n → ℂ) := fun z ↦
      T.transitionLift hτ eτ hσ eσ z fun l ↦ localLog (z₀ l.1) (z l.1)
    IsOpen U ∧ z₀ ∈ U ∧ DifferentiableOn ℂ Φ U ∧
      ∀ (z : Fin n → ℂ) (hzU : z ∈ U),
        (T.chartTransition hτ eτ hσ eσ
          ⟨localQuasifoldMk _ z, (T.mem_chartOverlap_iff hτ eτ hσ).mpr fun l hl ↦
            ne_zero_of_mem_ball (hz₀ l hl) (hzU l hl)⟩).1 =
          localQuasifoldMk _ (Φ z) := by
  classical
  dsimp only
  let U : Set (Fin n → ℂ) :=
    {z | ∀ l : Fin n, (eτ l).1 ∉ T.indexSet σ → z l ∈ Metric.ball (z₀ l) ‖z₀ l‖}
  let Φ : (Fin n → ℂ) → (Fin n → ℂ) := fun z ↦
    T.transitionLift hτ eτ hσ eσ z fun l ↦ localLog (z₀ l.1) (z l.1)
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ l : {l : Fin n // (eτ l).1 ∉ T.indexSet σ},
        {z : Fin n → ℂ | z l.1 ∈ Metric.ball (z₀ l.1) ‖z₀ l.1‖} := by
      ext z; simp [U]
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun l ↦ Metric.isOpen_ball.preimage (continuous_apply l.1)
  have hz₀_mem : z₀ ∈ U := fun l hl ↦ Metric.mem_ball_self (norm_pos_iff.mpr (hz₀ l hl))
  have hdiff : DifferentiableOn ℂ Φ U := by
    intro z hzU
    refine DifferentiableAt.differentiableWithinAt ?_
    rw [differentiableAt_pi]
    intro k
    have hprod : DifferentiableAt ℂ
        (fun w : Fin n → ℂ ↦ ∏ l : {l : Fin n // (eτ l).1 ∉ T.indexSet σ},
          expRealPower (T.rayExponents hσ (eτ l).1 (eσ k).1) (localLog (z₀ l.1) (w l.1))) z := by
      refine differentiableAt_finset_prod fun l _ ↦ ?_
      have hcoord : DifferentiableAt ℂ (fun w : Fin n → ℂ ↦ w l.1) z :=
        differentiableAt_apply l.1 z
      have hlog : DifferentiableAt ℂ (fun w : Fin n → ℂ ↦ localLog (z₀ l.1) (w l.1)) z :=
        DifferentiableAt.comp (g := localLog (z₀ l.1)) z
          (differentiableAt_localLog (hz₀ l.1 l.2) (hzU l.1 l.2)) hcoord
      exact DifferentiableAt.comp (g := expRealPower (T.rayExponents hσ (eτ l).1 (eσ k).1)) z
        (differentiableAt_expRealPower _ _) hlog
    by_cases hk : (eσ k).1 ∈ T.indexSet τ
    · have heq : (fun w : Fin n → ℂ ↦ Φ w k) = fun w ↦
          (∏ l : {l : Fin n // (eτ l).1 ∉ T.indexSet σ},
            expRealPower (T.rayExponents hσ (eτ l).1 (eσ k).1) (localLog (z₀ l.1) (w l.1))) *
            w (eτ.symm ⟨(eσ k).1, hk⟩) :=
        funext fun w ↦ T.transitionLift_apply_of_mem hτ eτ hσ eσ w _ hk
      rw [heq]
      exact hprod.mul (differentiableAt_apply (eτ.symm ⟨(eσ k).1, hk⟩) z)
    · have heq : (fun w : Fin n → ℂ ↦ Φ w k) = fun w ↦
          ∏ l : {l : Fin n // (eτ l).1 ∉ T.indexSet σ},
            expRealPower (T.rayExponents hσ (eτ l).1 (eσ k).1) (localLog (z₀ l.1) (w l.1)) :=
        funext fun w ↦ T.transitionLift_apply_of_notMem hτ eτ hσ eσ w _ hk
      rw [heq]
      exact hprod
  refine ⟨hU_open, hz₀_mem, hdiff, fun z hzU ↦ ?_⟩
  exact T.chartTransition_eq_laurent hτ eτ hσ eσ
    (fun l hl ↦ ne_zero_of_mem_ball (hz₀ l hl) (hzU l hl))
    (fun l ↦ localLog (z₀ l.1) (z l.1))
    fun l ↦ exp_localLog (hz₀ l.1 l.2) (hzU l.1 l.2)

end ChartTransitions

end FundamentalTriple

end Papers.arxiv_2212_11104
