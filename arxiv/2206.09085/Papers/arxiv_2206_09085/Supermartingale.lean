module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wu, Mario E. Villanueva, Boris Houska,
   "Ambiguity Tube MPC", arXiv:2206.09085, https://arxiv.org/abs/2206.09085. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2206_09085.ConcaveCost

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed-Loop Process, Non-Singleton Counterexample, and Singleton Supermartingale

Section 3.3 (`\label{sec::supermartingale}`) of Wu–Villanueva–Houska (`arXiv:2206.09085`) under
standard Lean axioms (`paper.tex`, `\eqref{eq::ClosedLoop}`,
`\eqref{eq::Vup}`–`\eqref{eq::Jdecent}`, Theorem 2 `\label{thm::martingale}`).
- **Main declarations**: `pathMeasure`, `coordFiltration`, `closedLoopState`,
  `measurableProbOrbit`, `stateFiltration`, `condExp_comp_closedLoopState_ae_eq`,
  `map_closedLoopState_eq_measurableProbOrbit`, `not_supermartingale_mpcValue_nonSingleton`,
  `stageCost_add_integral_mpcValue_le`, `condExp_mpcValue_add_stageCost_ae_le_singleton`,
  `setIntegral_mpcValue_add_stageCost_le_singleton`,
  `integral_mpcValue_add_stageCost_le_singleton`, `supermartingale_mpcValue_singleton`,
  `supermartingale_mpcValue_singleton_coord`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_09085

private theorem bdd_of_continuous_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [Nonempty α] {g : α → ℝ} (hg : Continuous g) : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C :=
  let ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.norm.continuousOn
  ⟨‖g x₀‖, fun x ↦ hx₀ (Set.mem_univ x)⟩

/-! ### 1. Canonical stochastic closed-loop process, filtrations, and conditional expectation -/

section ClosedLoopProcess

/-- Infinite-product probability measure on disturbance paths `ℕ → ↥W` induced by `ω`. -/
def pathMeasure {nw : ℕ} {W : EuclideanDomain nw} (ω : ℕ → ProbSpace ↥W) : Measure (ℕ → ↥W) :=
  Measure.infinitePi (fun k ↦ ((ω k : ProbabilityMeasure ↥W) : Measure ↥W))
/-- Definitional formula for `pathMeasure`. -/
theorem pathMeasure_def {nw : ℕ} {W : EuclideanDomain nw} (ω : ℕ → ProbSpace ↥W) :
    pathMeasure ω = Measure.infinitePi (fun k ↦ ((ω k : ProbabilityMeasure ↥W) : Measure ↥W)) :=
  by unfold pathMeasure; rfl
/-- `pathMeasure ω` is a probability measure on `ℕ → ↥W`. -/
scoped instance instIsProbabilityMeasurePathMeasure {nw : ℕ} {W : EuclideanDomain nw}
    (ω : ℕ → ProbSpace ↥W) : IsProbabilityMeasure (pathMeasure ω) := by
  rw [pathMeasure_def]; infer_instance

/-- Canonical coordinate filtration `k ↦ σ(w_0, …, w_{k-1})` on `ℕ → ↥W`. -/
def coordFiltration {nw : ℕ} (W : EuclideanDomain nw) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ↥W)) where
  seq k := Filtration.piFinset (X := fun _ : ℕ ↦ ↥W) (Finset.range k)
  mono' _ _ h := (Filtration.piFinset (X := fun _ : ℕ ↦ ↥W)).mono (Finset.range_mono h)
  le' k := (Filtration.piFinset (X := fun _ : ℕ ↦ ↥W)).le (Finset.range k)
/-- Definitional formula for `coordFiltration`. -/
theorem coordFiltration_apply {nw : ℕ} (W : EuclideanDomain nw) (k : ℕ) :
    coordFiltration W k = Filtration.piFinset (X := fun _ : ℕ ↦ ↥W) (Finset.range k) := by
  unfold coordFiltration; rfl

variable {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}

/-- Closed-loop state trajectory `y_k(w)` starting at `y₀` under policy `μ` and path `w`. -/
def closedLoopState (f : ↥X → ↥U → ↥W → ↥X) (μ : ↥X → ↥U) (y₀ : ↥X) : ℕ → (ℕ → ↥W) → ↥X
  | 0, _ => y₀
  | k + 1, w => f (closedLoopState f μ y₀ k w) (μ (closedLoopState f μ y₀ k w)) (w k)
/-- Initial condition `closedLoopState f μ y₀ 0 w = y₀`. -/
@[simp] theorem closedLoopState_zero (f : ↥X → ↥U → ↥W → ↥X) (μ : ↥X → ↥U) (y₀ : ↥X)
    (w : ℕ → ↥W) : closedLoopState f μ y₀ 0 w = y₀ := by conv_lhs => unfold closedLoopState
/-- One-step recursion for `closedLoopState`. -/
@[simp] theorem closedLoopState_succ (f : ↥X → ↥U → ↥W → ↥X) (μ : ↥X → ↥U) (y₀ : ↥X) (k : ℕ)
    (w : ℕ → ↥W) : closedLoopState f μ y₀ (k + 1) w = f (closedLoopState f μ y₀ k w)
      (μ (closedLoopState f μ y₀ k w)) (w k) := by conv_lhs => unfold closedLoopState

/-- Distributional recursion `p_{k+1} = Φ(p_k, μ, ω_k)` for a Borel measurable policy `μ`. -/
def measurableProbOrbit (f : ↥X → ↥U → ↥W → ↥X)
    (hf : Continuous (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2)) (p₀ : ProbSpace ↥X)
    (μ : ↥X → ↥U) (hμ : Measurable μ) (ω : ℕ → ProbSpace ↥W) : ℕ → ProbSpace ↥X
  | 0 => p₀
  | k + 1 => measurableTransitionPhi f hf (measurableProbOrbit f hf p₀ μ hμ ω k) μ hμ (ω k)
/-- Initial condition `measurableProbOrbit ... 0 = p₀`. -/
@[simp] theorem measurableProbOrbit_zero (f : ↥X → ↥U → ↥W → ↥X)
    (hf : Continuous (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2)) (p₀ : ProbSpace ↥X)
    (μ : ↥X → ↥U) (hμ : Measurable μ) (ω : ℕ → ProbSpace ↥W) :
    measurableProbOrbit f hf p₀ μ hμ ω 0 = p₀ := by conv_lhs => unfold measurableProbOrbit
/-- One-step recursion for `measurableProbOrbit`. -/
@[simp] theorem measurableProbOrbit_succ (f : ↥X → ↥U → ↥W → ↥X)
    (hf : Continuous (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2)) (p₀ : ProbSpace ↥X)
    (μ : ↥X → ↥U) (hμ : Measurable μ) (ω : ℕ → ProbSpace ↥W) (k : ℕ) :
    measurableProbOrbit f hf p₀ μ hμ ω (k + 1) = measurableTransitionPhi f hf
      (measurableProbOrbit f hf p₀ μ hμ ω k) μ hμ (ω k) := by
  conv_lhs => unfold measurableProbOrbit

/-- Natural state filtration `k ↦ σ(y₀, y₁, …, y_k)` generated by the closed-loop trajectory. -/
def stateFiltration (f : ↥X → ↥U → ↥W → ↥X) (μ : ↥X → ↥U) (y₀ : ↥X) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ↥W)) where
  seq k := (⨆ i ≤ k, MeasurableSpace.comap (closedLoopState f μ y₀ i) inferInstance) ⊓
    (inferInstance : MeasurableSpace (ℕ → ↥W))
  mono' _ _ hij := inf_le_inf_right _ (biSup_mono fun _ hi ↦ le_trans hi hij)
  le' _ := inf_le_right

private def closedLoopPrefix (f : ↥X → ↥U → ↥W → ↥X) (μ : ↥X → ↥U) (y₀ : ↥X) :
    (k : ℕ) → (Π _ : Finset.range k, ↥W) → ↥X
  | 0, _ => y₀
  | k + 1, u => let p := closedLoopPrefix f μ y₀ k (Finset.restrict₂ (π := fun _ : ℕ ↦ ↥W)
      (Finset.range_mono (Nat.le_succ k)) u)
    f p (μ p) (u ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩)
private theorem closedLoopState_eq_closedLoopPrefix (f : ↥X → ↥U → ↥W → ↥X) (μ : ↥X → ↥U)
    (y₀ : ↥X) : ∀ (k : ℕ) (w : ℕ → ↥W),
      closedLoopState f μ y₀ k w = closedLoopPrefix f μ y₀ k ((Finset.range k).restrict w)
  | 0, _ => by rw [closedLoopState_zero]; rfl
  | k + 1, w => by rw [closedLoopState_succ, closedLoopState_eq_closedLoopPrefix f μ y₀ k w]; rfl
private def splitPrefix (k : ℕ) (w : ℕ → ↥W) : (Π _ : Finset.range k, ↥W) × ↥W :=
  ((Finset.range k).restrict w, w k)
private theorem measurePreserving_splitPrefix (ω : ℕ → ProbSpace ↥W) (k : ℕ) :
    MeasurePreserving (splitPrefix (W := W) k) (pathMeasure ω)
      ((Measure.pi fun i : Finset.range k ↦ ((ω i.1 : ProbabilityMeasure ↥W) : Measure ↥W)).prod
        ((ω k : ProbabilityMeasure ↥W) : Measure ↥W)) := by
  let μW : ℕ → Measure ↥W := fun i ↦ ((ω i : ProbabilityMeasure ↥W) : Measure ↥W)
  let I := Finset.range k; let J : Finset ℕ := {k}
  have hIJ : Disjoint I J := Finset.disjoint_singleton_right.2 Finset.notMem_range_self
  let e1 := (MeasurableEquiv.piFinsetUnion (fun _ : ℕ ↦ ↥W) hIJ).symm
  have hcomp : splitPrefix (W := W) k =
      (Prod.map id (MeasurableEquiv.piUnique fun _ : J ↦ ↥W) ∘ e1) ∘ (I ∪ J).restrict := by
    funext w; let p := e1 ((I ∪ J).restrict w)
    have hp : e1.symm (p.1, p.2) = (I ∪ J).restrict w := e1.symm_apply_apply _
    refine Prod.ext (funext fun ⟨i, hi⟩ ↦ (congrArg (fun z : Π _ : ↥(I ∪ J), ↥W ↦
        z ⟨i, Finset.mem_union_left J hi⟩) hp).symm.trans (Equiv.piFinsetUnion_left
      (fun _ : ℕ ↦ ↥W) hIJ (f := p.1) (g := p.2) hi _)) ?_
    have hkJ : k ∈ J := Finset.mem_singleton_self k; change w k = p.2 default
    rw [show (default : J) = ⟨k, hkJ⟩ from Subsingleton.elim _ _]
    exact (congrArg (fun z : Π _ : ↥(I ∪ J), ↥W ↦ z ⟨k, Finset.mem_union_right I hkJ⟩)
      hp).symm.trans (Equiv.piFinsetUnion_right (fun _ : ℕ ↦ ↥W) hIJ (f := p.1) (g := p.2) hkJ _)
  have hJ : (default : J).1 = k := Finset.mem_singleton.1 (default : J).2
  have hpU : MeasurePreserving (MeasurableEquiv.piUnique fun _ : J ↦ ↥W)
      (Measure.pi fun i : J ↦ μW i.1) (μW k) := by
    rw [show μW k = μW (default : J).1 from congrArg μW hJ.symm]
    exact measurePreserving_piUnique fun i : J ↦ μW i.1
  rw [hcomp]; exact (((MeasurePreserving.id _).prod hpU).comp
    (measurePreserving_piFinsetUnion hIJ μW).symm).comp
    ⟨Finset.measurable_restrict _, by rw [pathMeasure_def, Measure.infinitePi_map_restrict]⟩
private theorem norm_integral_prob_le {α : Type*} [MeasurableSpace α] (μ : ProbabilityMeasure α)
    {C : ℝ} {g : α → ℝ} (hg : ∀ a, ‖g a‖ ≤ C) : ‖∫ a, g a ∂(μ : Measure α)‖ ≤ C :=
  (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
    norm_nonneg _) (integrable_const C) (Eventually.of_forall hg)).trans_eq (by simp))

section
variable {f : ↥X → ↥U → ↥W → ↥X} (hf : Continuous (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2))
  {μ : ↥X → ↥U} (hμ : Measurable μ) (y₀ : ↥X)
include hf hμ

private theorem measurable_closedLoopPrefix :
    ∀ k : ℕ, Measurable (closedLoopPrefix (W := W) f μ y₀ k)
  | 0 => measurable_const
  | k + 1 => by
      have hp : Measurable fun u : Π _ : Finset.range (k + 1), ↥W ↦ closedLoopPrefix f μ y₀ k
          (Finset.restrict₂ (π := fun _ : ℕ ↦ ↥W) (Finset.range_mono (Nat.le_succ k)) u) :=
        (measurable_closedLoopPrefix k).comp (Finset.measurable_restrict₂ _)
      exact hf.measurable.comp (hp.prodMk ((hμ.comp hp).prodMk
        (measurable_pi_apply ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩)))

/-- `closedLoopState f μ y₀ k` is measurable with respect to `coordFiltration W k`. -/
theorem measurable_closedLoopState_coord (k : ℕ) :
    Measurable[coordFiltration W k] (closedLoopState f μ y₀ k) := by
  rw [show closedLoopState f μ y₀ k = closedLoopPrefix (W := W) f μ y₀ k ∘
    (Finset.range k).restrict from funext (closedLoopState_eq_closedLoopPrefix f μ y₀ k),
    coordFiltration_apply]; exact (measurable_closedLoopPrefix hf hμ y₀ k).comp (comap_measurable _)

/-- `closedLoopState f μ y₀ k` is strongly measurable with respect to `coordFiltration W k`. -/
theorem stronglyMeasurable_closedLoopState_coord (k : ℕ) :
    StronglyMeasurable[coordFiltration W k] (closedLoopState f μ y₀ k) :=
  (measurable_closedLoopState_coord hf hμ y₀ k).stronglyMeasurable

/-- `closedLoopState f μ y₀ k` is measurable with respect to the product Borel σ-algebra. -/
theorem measurable_closedLoopState (k : ℕ) : Measurable (closedLoopState (W := W) f μ y₀ k) :=
  (measurable_closedLoopState_coord hf hμ y₀ k).mono ((coordFiltration W).le k) le_rfl

/-- `stateFiltration f μ y₀ k` equals the supremum of state comaps up to step `k`. -/
theorem stateFiltration_eq_biSup (k : ℕ) : stateFiltration (W := W) f μ y₀ k =
    ⨆ i ≤ k, MeasurableSpace.comap (closedLoopState f μ y₀ i) inferInstance := by
  unfold stateFiltration
  exact inf_of_le_left (iSup₂_le fun i _ ↦ (measurable_closedLoopState hf hμ y₀ i).comap_le)

/-- `stateFiltration f μ y₀ k ≤ coordFiltration W k`. -/
theorem stateFiltration_le_coordFiltration (k : ℕ) :
    stateFiltration (W := W) f μ y₀ k ≤ coordFiltration W k := by
  rw [stateFiltration_eq_biSup hf hμ y₀ k]; exact iSup₂_le fun i hik ↦
    (measurable_closedLoopState_coord hf hμ y₀ i).comap_le.trans ((coordFiltration W).mono hik)

/-- `closedLoopState f μ y₀` is strongly adapted to `stateFiltration f μ y₀`. -/
theorem stronglyAdapted_closedLoopState :
    StronglyAdapted (stateFiltration (W := W) f μ y₀) (closedLoopState f μ y₀) := fun k ↦ by
  rw [stateFiltration_eq_biSup hf hμ y₀ k]; exact (measurable_iff_comap_le.2 (le_iSup₂ (f := fun i
    (_ : i ≤ k) ↦ MeasurableSpace.comap (closedLoopState (W := W) f μ y₀ i) inferInstance)
    k (le_refl k))).stronglyMeasurable

/-- Set-integral one-step conditional expectation identity over any `coordFiltration W k` event. -/
theorem setIntegral_comp_closedLoopState_succ (ω : ℕ → ProbSpace ↥W) (k : ℕ)
    {φ : ↥X → ℝ} (hφ : Measurable φ) (hφ_bdd : ∃ C, ∀ x, ‖φ x‖ ≤ C)
    {A : Set (ℕ → ↥W)} (hA : MeasurableSet[coordFiltration W k] A) :
    ∫ w in A, φ (closedLoopState f μ y₀ (k + 1) w) ∂(pathMeasure ω) =
      ∫ w in A, (∫ wk : ↥W,
        φ (f (closedLoopState f μ y₀ k w) (μ (closedLoopState f μ y₀ k w)) wk)
        ∂((ω k : ProbabilityMeasure ↥W) : Measure ↥W)) ∂(pathMeasure ω) := by
  obtain ⟨C, hC⟩ := hφ_bdd; rw [coordFiltration_apply, Filtration.piFinset,
    MeasurableSpace.measurableSet_comap] at hA; rcases hA with ⟨B, hB, rfl⟩
  let Pk := Π _ : Finset.range k, ↥W; let mp := measurePreserving_splitPrefix (W := W) ω k
  let μI := Measure.pi fun i : Finset.range k ↦ ((ω i.1 : ProbabilityMeasure ↥W) : Measure ↥W)
  let μk : Measure ↥W := ((ω k : ProbabilityMeasure ↥W) : Measure ↥W)
  let gP := closedLoopPrefix (W := W) f μ y₀ k; have hgP := measurable_closedLoopPrefix hf hμ y₀ k
  let F : Pk × ↥W → ℝ := fun p ↦ φ (f (gP p.1) (μ (gP p.1)) p.2)
  have hF : Measurable F := hφ.comp (hf.measurable.comp ((hgP.comp measurable_fst).prodMk
    ((hμ.comp (hgP.comp measurable_fst)).prodMk measurable_snd)))
  let G : Pk → ℝ := fun u ↦ ∫ wk : ↥W, F (u, wk) ∂μk
  have hG := hF.stronglyMeasurable.integral_prod_right' (ν := μk)
  have hmap (H : Pk × ↥W → ℝ) (hH : StronglyMeasurable H) :
      ∫ w in (Finset.range k).restrict ⁻¹' B, H (splitPrefix (W := W) k w) ∂(pathMeasure ω) =
        ∫ p in B ×ˢ Set.univ, H p ∂(μI.prod μk) := by
    rw [show (Finset.range k).restrict ⁻¹' B = splitPrefix (W := W) k ⁻¹' (B ×ˢ Set.univ) from by
        ext w; simp [splitPrefix], ← mp.map_eq, setIntegral_map (hB.prod MeasurableSet.univ)
      hH.aestronglyMeasurable mp.measurable.aemeasurable]
  simp_rw [show ∀ w, φ (closedLoopState f μ y₀ (k + 1) w) = F (splitPrefix (W := W) k w) from
      fun w ↦ by rw [closedLoopState_succ, closedLoopState_eq_closedLoopPrefix]; rfl,
    show ∀ w, (∫ wk : ↥W, φ (f (closedLoopState f μ y₀ k w) (μ (closedLoopState f μ y₀ k w)) wk)
      ∂((ω k : ProbabilityMeasure ↥W) : Measure ↥W)) = G (splitPrefix (W := W) k w).1 from
      fun w ↦ by simp_rw [closedLoopState_eq_closedLoopPrefix]; rfl]
  rw [hmap F hF.stronglyMeasurable, hmap (fun p ↦ G p.1) (hG.comp_measurable measurable_fst),
    setIntegral_prod F (Integrable.of_bound hF.aestronglyMeasurable C
      (Eventually.of_forall fun _ ↦ hC _)).integrableOn,
    setIntegral_prod (fun p : Pk × ↥W ↦ G p.1) (Integrable.of_bound
      (hG.comp_measurable measurable_fst).aestronglyMeasurable C
      (Eventually.of_forall fun _ ↦ norm_integral_prob_le _ fun _ ↦ hC _)).integrableOn]
  refine setIntegral_congr_fun hB fun u _ ↦ by
    dsimp only; rw [setIntegral_univ, setIntegral_univ, integral_const]; simp [G, μk]

private theorem condExp_comp_closedLoopState_ae_eq_of_le (ω : ℕ → ProbSpace ↥W) (k : ℕ)
    {m : MeasurableSpace (ℕ → ↥W)} (hm_le : m ≤ coordFiltration W k)
    (hm_meas : Measurable[m] (closedLoopState f μ y₀ k))
    {φ : ↥X → ℝ} (hφ : Measurable φ) (hφ_bdd : ∃ C, ∀ x, ‖φ x‖ ≤ C) :
    (pathMeasure ω)[fun w ↦ φ (closedLoopState f μ y₀ (k + 1) w) | m] =ᵐ[pathMeasure ω]
      fun w ↦ ∫ wk : ↥W, φ (f (closedLoopState f μ y₀ k w) (μ (closedLoopState f μ y₀ k w)) wk)
        ∂((ω k : ProbabilityMeasure ↥W) : Measure ↥W) := by
  obtain ⟨C, hC⟩ := hφ_bdd; have hm_amb := hm_le.trans ((coordFiltration W).le k)
  have hg_sm : StronglyMeasurable[m] (fun w ↦ ∫ wk : ↥W, φ (f (closedLoopState f μ y₀ k w)
      (μ (closedLoopState f μ y₀ k w)) wk) ∂((ω k : ProbabilityMeasure ↥W) : Measure ↥W)) :=
    (hφ.comp (measurable_uncurry_f_prod hf hμ)).stronglyMeasurable.integral_prod_right'
      |>.comp_measurable hm_meas
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm_amb (Integrable.of_bound (hφ.comp
    (measurable_closedLoopState hf hμ y₀ (k + 1))).aestronglyMeasurable C (Eventually.of_forall
    fun _ ↦ hC _)) (fun _ _ _ ↦ (Integrable.of_bound (hg_sm.mono hm_amb).aestronglyMeasurable C
      (Eventually.of_forall fun _ ↦ norm_integral_prob_le _ fun _ ↦ hC _)).integrableOn)
    (fun _ hs _ ↦ (setIntegral_comp_closedLoopState_succ hf hμ y₀ ω k hφ ⟨C, hC⟩
      (hm_le _ hs)).symm) hg_sm.aestronglyMeasurable).symm

/-- Exact conditional expectation identity with respect to `coordFiltration W k`. -/
theorem condExp_comp_closedLoopState_ae_eq_coord (ω : ℕ → ProbSpace ↥W) (k : ℕ)
    {φ : ↥X → ℝ} (hφ : Measurable φ) (hφ_bdd : ∃ C, ∀ x, ‖φ x‖ ≤ C) :
    (pathMeasure ω)[fun w ↦ φ (closedLoopState f μ y₀ (k + 1) w) | coordFiltration W k]
      =ᵐ[pathMeasure ω] fun w ↦ ∫ wk : ↥W, φ (f (closedLoopState f μ y₀ k w)
        (μ (closedLoopState f μ y₀ k w)) wk) ∂((ω k : ProbabilityMeasure ↥W) : Measure ↥W) :=
  condExp_comp_closedLoopState_ae_eq_of_le hf hμ y₀ ω k le_rfl
    (measurable_closedLoopState_coord hf hμ y₀ k) hφ hφ_bdd

/-- Exact conditional expectation identity with respect to `stateFiltration f μ y₀ k`. -/
theorem condExp_comp_closedLoopState_ae_eq (ω : ℕ → ProbSpace ↥W) (k : ℕ)
    {φ : ↥X → ℝ} (hφ : Measurable φ) (hφ_bdd : ∃ C, ∀ x, ‖φ x‖ ≤ C) :
    (pathMeasure ω)[fun w ↦ φ (closedLoopState f μ y₀ (k + 1) w) |
        stateFiltration (W := W) f μ y₀ k] =ᵐ[pathMeasure ω]
      fun w ↦ ∫ wk : ↥W, φ (f (closedLoopState f μ y₀ k w) (μ (closedLoopState f μ y₀ k w)) wk)
        ∂((ω k : ProbabilityMeasure ↥W) : Measure ↥W) :=
  condExp_comp_closedLoopState_ae_eq_of_le hf hμ y₀ ω k
    (stateFiltration_le_coordFiltration hf hμ y₀ k)
    (stronglyAdapted_closedLoopState hf hμ y₀ k).measurable hφ hφ_bdd

/-- Exact distributional equivalence between `closedLoopState` and `measurableProbOrbit`. -/
theorem map_closedLoopState_eq_measurableProbOrbit (ω : ℕ → ProbSpace ↥W) : ∀ k : ℕ,
    (pathMeasure ω).map (closedLoopState f μ y₀ k) =
      ((measurableProbOrbit f hf (diracProb y₀) μ hμ ω k : ProbabilityMeasure ↥X) : Measure ↥X)
  | 0 => by rw [show closedLoopState (W := W) f μ y₀ 0 = fun _ ↦ y₀ from funext
      (closedLoopState_zero f μ y₀), Measure.map_const, measure_univ, one_smul,
      measurableProbOrbit_zero, toMeasure_diracProb]
  | k + 1 => by
      have ih := map_closedLoopState_eq_measurableProbOrbit ω k
      let gP := closedLoopPrefix (W := W) f μ y₀ k
      have hgP := measurable_closedLoopPrefix hf hμ y₀ k
      have hmap_S : (pathMeasure ω).map (fun w ↦ (closedLoopState f μ y₀ k w, w k)) =
          ((measurableProbOrbit f hf (diracProb y₀) μ hμ ω k : ProbabilityMeasure ↥X) :
            Measure ↥X).prod ((ω k : ProbabilityMeasure ↥W) : Measure ↥W) := by
        rw [show (fun w ↦ (closedLoopState f μ y₀ k w, w k)) = Prod.map gP id ∘
            splitPrefix (W := W) k from funext fun w ↦ by
              simp [splitPrefix, gP, closedLoopState_eq_closedLoopPrefix],
          ← Measure.map_map (hgP.prodMap measurable_id)
            (measurePreserving_splitPrefix ω k).measurable,
          (measurePreserving_splitPrefix ω k).map_eq, ← ih,
          ← show (Measure.pi fun i : Finset.range k ↦ ((ω i.1 : ProbabilityMeasure ↥W) :
              Measure ↥W)).map gP = (pathMeasure ω).map (closedLoopState f μ y₀ k) from by
            rw [← show (pathMeasure ω).map (Finset.range k).restrict = Measure.pi fun
                i : Finset.range k ↦ ((ω i.1 : ProbabilityMeasure ↥W) : Measure ↥W) from by
                rw [pathMeasure_def, Measure.infinitePi_map_restrict],
              Measure.map_map hgP (Finset.measurable_restrict _)]
            exact congrArg ((pathMeasure ω).map)
              (funext (closedLoopState_eq_closedLoopPrefix f μ y₀ k)).symm,
          ← Measure.map_prod_map _ _ hgP measurable_id, Measure.map_id]
      rw [show closedLoopState (W := W) f μ y₀ (k + 1) = (fun xw : ↥X × ↥W ↦
          f xw.1 (μ xw.1) xw.2) ∘ (fun w ↦ (closedLoopState f μ y₀ k w, w k)) from funext fun w ↦
            by rw [closedLoopState_succ]; rfl, ← Measure.map_map (measurable_uncurry_f_prod hf hμ)
          ((measurable_closedLoopState hf hμ y₀ k).prodMk (measurable_pi_apply k)), hmap_S,
        measurableProbOrbit_succ, toMeasure_measurableTransitionPhi]

/-- Expectation identity relating `closedLoopState` and `measurableProbOrbit`. -/
theorem integral_comp_closedLoopState (ω : ℕ → ProbSpace ↥W) (k : ℕ)
    {φ : ↥X → ℝ} (hφ : Continuous φ) :
    ∫ w, φ (closedLoopState f μ y₀ k w) ∂(pathMeasure ω) =
      ∫ x, φ x ∂((measurableProbOrbit f hf (diracProb y₀) μ hμ ω k : ProbabilityMeasure ↥X) :
        Measure ↥X) := by
  rw [← map_closedLoopState_eq_measurableProbOrbit hf hμ y₀ ω k,
    integral_map (measurable_closedLoopState hf hμ y₀ k).aemeasurable hφ.aestronglyMeasurable]

end
end ClosedLoopProcess

/-! ### 2. Non-singleton disturbance ambiguity counterexample -/

section NonSingletonCounterexample

private abbrev ceX : EuclideanDomain 1 := intervalDomain 0 6 (by norm_num)
private abbrev ceU : EuclideanDomain 1 := boxDomain 0 0 (fun _ ↦ le_rfl)
private abbrev ceW : EuclideanDomain 1 := intervalDomain (-1) 1 (by norm_num)
private def ceXPt (t : ℝ) (h0 : 0 ≤ t) (h6 : t ≤ 6) : ↥ceX :=
  ⟨WithLp.toLp 2 fun _ ↦ t, (mem_intervalDomain _).2 ⟨h0, h6⟩⟩
private lemma ce1_dist {lo hi : ℝ} {h : lo < hi} (a b : ↥(intervalDomain lo hi h)) :
    dist a b = |a.1 0 - b.1 0| := by
  change dist a.1 b.1 = _; rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq,
    Real.sqrt_sq (abs_nonneg _)]
private lemma max0_le {x c : ℝ} (h : x ≤ c) : max 0 (x - c) = 0 := max_eq_left (by linarith)
private lemma max0_ge {x c : ℝ} (h : c ≤ x) : max 0 (x - c) = x - c := max_eq_right (by linarith)
private def ceGNeg (x : ℝ) : ℝ := 6 * max 0 (x - 1) - 10 * max 0 (x - 2) + 2 * max 0 (x - 3) +
  2 * max 0 (x - 4) + 6 * max 0 (x - 5)
private def ceGPos (x : ℝ) : ℝ :=
  4 * max 0 (x - 2) - 2 * max 0 (x - 3) - 8 * max 0 (x - 4) + 12 * max 0 (x - 5)
private def ceDynRaw (x w : ℝ) : ℝ := ((1 - w) / 2) * ceGNeg x + ((1 + w) / 2) * ceGPos x
private def ceMReal (x : ℝ) : ℝ := min 3 (3 * x) + max 0 (x - 5)
private lemma ceMReal_l {y : ℝ} (hy : y ≤ 1) : ceMReal y = 3 * y := by
  rw [ceMReal, min_eq_right (by linarith), max0_le (by linarith)]; ring
private lemma ceMReal_m {y : ℝ} (h1 : 1 ≤ y) (h5 : y ≤ 5) : ceMReal y = 3 := by
  rw [ceMReal, min_eq_left (by linarith), max0_le h5]; ring
private lemma ceMReal_r {y : ℝ} (h5 : 5 ≤ y) : ceMReal y = y - 2 := by
  rw [ceMReal, min_eq_left (by linarith), max0_ge h5]; ring
private lemma ceMReal_le4 {y : ℝ} (hy : y ≤ 6) : ceMReal y ≤ 4 := by
  rw [ceMReal]; linarith [min_le_left (3 : ℝ) (3 * y),
    max_le (by norm_num : (0 : ℝ) ≤ 1) (by linarith : y - 5 ≤ 1)]

private lemma ceG_props {x : ℝ} (_h0 : 0 ≤ x) (_h6 : x ≤ 6) :
    0 ≤ ceGNeg x ∧ ceGNeg x ≤ 6 ∧ 0 ≤ ceGPos x ∧ ceGPos x ≤ 6 ∧
      (3 / 4 : ℝ) * ceMReal (ceGNeg x) + (1 / 4 : ℝ) * ceMReal (ceGPos x) ≤ ceMReal x ∧
      (1 / 4 : ℝ) * ceMReal (ceGNeg x) + (3 / 4 : ℝ) * ceMReal (ceGPos x) ≤ ceMReal x := by
  by_cases h1 : x ≤ 1
  · have ⟨hn, hp⟩ : ceGNeg x = 0 ∧ ceGPos x = 0 := by constructor <;> [rw [ceGNeg, max0_le h1,
      max0_le, max0_le, max0_le, max0_le]; rw [ceGPos, max0_le, max0_le, max0_le, max0_le]] <;>
      linarith
    rw [hn, hp]; refine ⟨le_rfl, by norm_num, le_rfl, by norm_num, ?_, ?_⟩ <;>
      linarith [ceMReal_l h1, ceMReal_l (by norm_num : (0 : ℝ) ≤ 1)]
  · by_cases h2 : x ≤ 2
    · have ⟨hn, hp⟩ : ceGNeg x = 6 * x - 6 ∧ ceGPos x = 0 := by constructor <;> [rw [ceGNeg,
        max0_ge, max0_le h2, max0_le, max0_le, max0_le]; rw [ceGPos, max0_le h2, max0_le, max0_le,
        max0_le]] <;> linarith
      rw [hn, hp]; refine ⟨by linarith, by linarith, le_rfl, by norm_num, ?_, ?_⟩ <;>
        linarith [ceMReal_le4 (by linarith : 6 * x - 6 ≤ 6),
          ceMReal_m (by linarith) (by linarith : x ≤ 5), ceMReal_l (by norm_num : (0 : ℝ) ≤ 1)]
    · by_cases h3 : x ≤ 3
      · have ⟨hn, hp⟩ : ceGNeg x = 14 - 4 * x ∧ ceGPos x = 4 * x - 8 := by constructor <;>
          [rw [ceGNeg, max0_ge, max0_ge, max0_le h3, max0_le, max0_le];
           rw [ceGPos, max0_ge, max0_le h3, max0_le, max0_le]] <;> linarith
        rw [hn, hp]; have hmx := ceMReal_m (by linarith : 1 ≤ x) (by linarith : x ≤ 5)
        refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
        by_cases h94 : x ≤ 9 / 4
        · constructor <;> linarith [hmx, ceMReal_r (by linarith : 5 ≤ 14 - 4 * x),
            ceMReal_l (by linarith : 4 * x - 8 ≤ 1)]
        · constructor <;> linarith [hmx, ceMReal_m (by linarith) (by linarith : 14 - 4 * x ≤ 5),
            ceMReal_m (by linarith : 1 ≤ 4 * x - 8) (by linarith)]
      · by_cases h4 : x ≤ 4
        · have ⟨hn, hp⟩ : ceGNeg x = 8 - 2 * x ∧ ceGPos x = 2 * x - 2 := by constructor <;>
            [rw [ceGNeg, max0_ge, max0_ge, max0_ge, max0_le h4, max0_le];
             rw [ceGPos, max0_ge, max0_ge, max0_le h4, max0_le]] <;> linarith
          rw [hn, hp]; have hmx := ceMReal_m (by linarith : 1 ≤ x) (by linarith : x ≤ 5)
          refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
          by_cases h72 : x ≤ 7 / 2
          · constructor <;> linarith [hmx, ceMReal_m (by linarith : 1 ≤ 8 - 2 * x) (by linarith),
              ceMReal_m (by linarith) (by linarith : 2 * x - 2 ≤ 5)]
          · constructor <;> linarith [hmx, ceMReal_l (by linarith : 8 - 2 * x ≤ 1),
              ceMReal_r (by linarith : 5 ≤ 2 * x - 2)]
        · by_cases h5 : x ≤ 5
          · have ⟨hn, hp⟩ : ceGNeg x = 0 ∧ ceGPos x = 30 - 6 * x := by constructor <;>
              [rw [ceGNeg, max0_ge, max0_ge, max0_ge, max0_ge, max0_le h5];
               rw [ceGPos, max0_ge, max0_ge, max0_ge, max0_le h5]] <;> linarith
            rw [hn, hp]; refine ⟨le_rfl, by norm_num, by linarith, by linarith, ?_, ?_⟩ <;>
              linarith [ceMReal_le4 (by linarith : 30 - 6 * x ≤ 6), ceMReal_m (by linarith) h5,
                ceMReal_l (by norm_num : (0 : ℝ) ≤ 1)]
          · have ⟨hn, hp⟩ : ceGNeg x = 6 * x - 30 ∧ ceGPos x = 6 * x - 30 := by constructor <;>
              [rw [ceGNeg, max0_ge, max0_ge, max0_ge, max0_ge, max0_ge];
               rw [ceGPos, max0_ge, max0_ge, max0_ge, max0_ge]] <;> linarith
            rw [hn, hp]; have hsub : ceMReal (6 * x - 30) ≤ x - 2 := by
              rw [ceMReal]; have := min_le_left (3 : ℝ) (3 * (6 * x - 30))
              by_cases h5' : 6 * x - 30 ≤ 5 <;>
                [rw [max0_le h5']; rw [max0_ge (le_of_not_ge h5')]] <;> linarith
            refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩ <;>
              linarith [ceMReal_r (le_of_not_ge h5)]

private lemma ceDynRaw_bounds (x : ↥ceX) (w : ↥ceW) :
    0 ≤ ceDynRaw (x.1 0) (w.1 0) ∧ ceDynRaw (x.1 0) (w.1 0) ≤ 6 := by
  rcases (mem_intervalDomain _).1 x.2 with ⟨hx0, hx6⟩
  rcases (mem_intervalDomain _).1 w.2 with ⟨hw0, hw1⟩
  obtain ⟨hn0, hn6, hp0, hp6, _⟩ := ceG_props hx0 hx6
  have ha : 0 ≤ (1 - w.1 0) / 2 := by linarith
  have hb : 0 ≤ (1 + w.1 0) / 2 := by linarith
  rw [ceDynRaw]; exact ⟨by nlinarith, by nlinarith⟩

private def ceDyn (x : ↥ceX) (_ : ↥ceU) (w : ↥ceW) : ↥ceX :=
  ceXPt _ (ceDynRaw_bounds x w).1 (ceDynRaw_bounds x w).2
private lemma abs_max0_sub (c a b : ℝ) : |max 0 (a - c) - max 0 (b - c)| ≤ |a - b| := by
  rw [abs_le]; rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb <;>
    simp only [max0_le, max0_ge, ha, hb] <;> cases abs_cases (a - b) <;> constructor <;> linarith
private lemma ceDyn_lip : LipschitzWith 55 (fun z : WithLp 1 (↥ceX × WithLp 1 (↥ceU × ↥ceW)) ↦
    ceDyn z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2) := by
  rw [lipschitzWith_triple_iff]; intro x x' u u' w w'
  rw [NNReal.coe_ofNat, ce1_dist, ce1_dist x x', ce1_dist w w']
  rcases Set.mem_Icc.1 ((mem_intervalDomain _).1 x'.2) with ⟨hx0, hx6⟩
  rcases Set.mem_Icc.1 ((mem_intervalDomain _).1 w.2) with ⟨hw0, hw1⟩
  obtain ⟨hn0, hn6, hp0, hp6, _⟩ := ceG_props hx0 hx6
  have hm := fun c ↦ abs_le.1 (abs_max0_sub c (x.1 0) (x'.1 0))
  have h1 := hm 1; have h2 := hm 2; have h3 := hm 3; have h4 := hm 4; have h5 := hm 5
  have hgn : |ceGNeg (x.1 0) - ceGNeg (x'.1 0)| ≤ 26 * |x.1 0 - x'.1 0| := by
    rw [ceGNeg, ceGNeg, abs_le]; constructor <;> linarith
  have hgp : |ceGPos (x.1 0) - ceGPos (x'.1 0)| ≤ 26 * |x.1 0 - x'.1 0| := by
    rw [ceGPos, ceGPos, abs_le]; constructor <;> linarith
  have hd : |(ceDyn x u w).1 0 - (ceDyn x' u' w').1 0| ≤
      52 * |x.1 0 - x'.1 0| + 3 * |w.1 0 - w'.1 0| := by
    change |ceDynRaw (x.1 0) (w.1 0) - ceDynRaw (x'.1 0) (w'.1 0)| ≤ _
    rw [show ceDynRaw (x.1 0) (w.1 0) - ceDynRaw (x'.1 0) (w'.1 0) =
      ((1 - w.1 0) / 2) * (ceGNeg (x.1 0) - ceGNeg (x'.1 0)) +
      ((1 + w.1 0) / 2) * (ceGPos (x.1 0) - ceGPos (x'.1 0)) +
      ((w'.1 0 - w.1 0) / 2) * (ceGNeg (x'.1 0) - ceGPos (x'.1 0)) by rw [ceDynRaw, ceDynRaw]; ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (1 - w.1 0) / 2),
        abs_of_nonneg (by linarith : 0 ≤ (1 + w.1 0) / 2)]
      nlinarith [abs_nonneg (ceGNeg (x.1 0) - ceGNeg (x'.1 0)),
        abs_nonneg (ceGPos (x.1 0) - ceGPos (x'.1 0))]
    · rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm (w'.1 0)]
      linarith [mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩ :
        |ceGNeg (x'.1 0) - ceGPos (x'.1 0)| ≤ 6)
        (div_nonneg (abs_nonneg (w.1 0 - w'.1 0)) (by norm_num : (0 : ℝ) ≤ 2))]
  linarith [dist_nonneg (x := u) (y := u'), abs_nonneg (x.1 0 - x'.1 0),
    abs_nonneg (w.1 0 - w'.1 0)]

private def ceM (x : ↥ceX) : ℝ := ceMReal (x.1 0)
private lemma ceM_lip : LipschitzWith 4 ceM := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_; rw [NNReal.coe_ofNat, Real.dist_eq, ce1_dist]
  have hmin : |min (3 : ℝ) (3 * a.1 0) - min 3 (3 * b.1 0)| ≤ 3 * |a.1 0 - b.1 0| := by
    rw [abs_le]; rcases le_total 3 (3 * a.1 0) with ha | ha <;>
      rcases le_total 3 (3 * b.1 0) with hb | hb <;> simp only [min_eq_left, min_eq_right, ha, hb]
      <;> cases abs_cases (a.1 0 - b.1 0) <;> constructor <;> linarith
  have hmax := abs_le.1 (abs_max0_sub 5 (a.1 0) (b.1 0))
  rw [abs_le] at hmin ⊢; dsimp only [ceM, ceMReal]; constructor <;> linarith
private def ceMu0 : LipPolicy ceX ceU := constPolicy ceX ⟨0, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
private def ceF : AncillaryFamily ceX ceU := uniformLipFamily {ceMu0} ⟨ceMu0, rfl⟩
  isCompact_singleton 0 (fun ν hν ↦ by rw [Set.mem_singleton_iff.1 hν]; exact LipschitzWith.const _)
  1 zero_lt_one (fun ν₁ hν₁ ν₂ hν₂ _ ↦ by
    rw [Set.mem_singleton_iff.1 hν₁, Set.mem_singleton_iff.1 hν₂, dist_self]
    exact mul_nonneg zero_le_one (hilbertSobolevDist_nonneg _ _))
private def ceWNeg : ↥ceW :=
  ⟨WithLp.toLp 2 fun _ ↦ -1, (mem_intervalDomain _).2 ⟨by norm_num, by norm_num⟩⟩
private def ceWPos : ↥ceW :=
  ⟨WithLp.toLp 2 fun _ ↦ 1, (mem_intervalDomain _).2 ⟨by norm_num, by norm_num⟩⟩
private def ceOmegaA : ProbSpace ↥ceW :=
  convexCombProb (3 / 4) (by norm_num) (by norm_num) (diracProb ceWNeg) (diracProb ceWPos)
private def ceOmegaB : ProbSpace ↥ceW :=
  convexCombProb (1 / 4) (by norm_num) (by norm_num) (diracProb ceWNeg) (diracProb ceWPos)
private def ceOmega : AmbiguitySet ↥ceW := ({ceOmegaA} : AmbiguitySet ↥ceW) ⊔ {ceOmegaB}
private lemma integral_ceComb {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {φ : ↥ceW → ℝ}
    (hφ : Continuous φ) : ∫ w, φ w ∂((convexCombProb θ h0 h1 (diracProb ceWNeg)
      (diracProb ceWPos) : ProbabilityMeasure ↥ceW) : Measure ↥ceW) =
    θ * φ ceWNeg + (1 - θ) * φ ceWPos := by
  rw [integral_convexCombProb θ h0 h1 _ _ (integrable_of_continuous_probSpace hφ _)
    (integrable_of_continuous_probSpace hφ _), integral_diracProb, integral_diracProb]
private lemma ceOmegaA_ne_ceOmegaB : ceOmegaA ≠ ceOmegaB := by
  intro heq; have hφ : Continuous (fun w : ↥ceW ↦ w.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val
  have h1 : ∫ w, w.1 0 ∂((ceOmegaA : ProbabilityMeasure ↥ceW) : Measure ↥ceW) = -1 / 2 := by
    simp only [ceOmegaA]; rw [integral_ceComb _ _ hφ]; norm_num [ceWNeg, ceWPos]
  have h2 : ∫ w, w.1 0 ∂((ceOmegaB : ProbabilityMeasure ↥ceW) : Measure ↥ceW) = 1 / 2 := by
    simp only [ceOmegaB]; rw [integral_ceComb _ _ hφ]; norm_num [ceWNeg, ceWPos]
  rw [heq, h2] at h1; norm_num at h1
private lemma ceDyn_wNeg (x : ↥ceX) (u : ↥ceU) : (ceDyn x u ceWNeg).1 0 = ceGNeg (x.1 0) := by
  change ceDynRaw (x.1 0) (-1) = _; rw [ceDynRaw]; ring
private lemma ceDyn_wPos (x : ↥ceX) (u : ↥ceU) : (ceDyn x u ceWPos).1 0 = ceGPos (x.1 0) := by
  change ceDynRaw (x.1 0) 1 = _; rw [ceDynRaw]; ring
private lemma ce_continuous_w {ψ : ↥ceX → ℝ} (hψ : Continuous ψ) (y : ↥ceX) :
    Continuous (fun w : ↥ceW ↦ ψ (ceDyn y (ceMu0 y) w)) := hψ.comp
  ((continuous_of_lipschitzWith_triple ceDyn_lip).comp ((continuous_const (y := y)).prodMk
    ((continuous_const (y := ceMu0 y)).prodMk continuous_id)))
private lemma ce_continuous_x (w₀ : ↥ceW) :
    Continuous (fun x : ↥ceX ↦ ceM (ceDyn x (ceMu0 x) w₀)) :=
  ceM_lip.continuous.comp ((continuous_of_lipschitzWith_triple ceDyn_lip).comp
    (continuous_id.prodMk (ceMu0.continuous.prodMk (continuous_const (y := w₀)))))
private def ceStep2Cost (θ₁ θ₂ : ℝ) (y : ℝ) : ℝ :=
  θ₁ * (θ₂ * ceMReal (ceGNeg (ceGNeg y)) + (1 - θ₂) * ceMReal (ceGPos (ceGNeg y))) +
    (1 - θ₁) * (θ₂ * ceMReal (ceGNeg (ceGPos y)) + (1 - θ₂) * ceMReal (ceGPos (ceGPos y)))
private lemma integral_ceTransition2_dirac {θ₁ θ₂ : ℝ} (h10 : 0 ≤ θ₁) (h11 : θ₁ ≤ 1)
    (h20 : 0 ≤ θ₂) (h21 : θ₂ ≤ 1) (y : ↥ceX) :
    ∫ z, ceM z ∂((transitionPhi ceDyn ceDyn_lip (transitionPhi ceDyn ceDyn_lip (diracProb y) ceMu0
      (convexCombProb θ₁ h10 h11 (diracProb ceWNeg) (diracProb ceWPos))) ceMu0
      (convexCombProb θ₂ h20 h21 (diracProb ceWNeg) (diracProb ceWPos)) :
        ProbabilityMeasure ↥ceX) : Measure ↥ceX) = ceStep2Cost θ₁ θ₂ (y.1 0) := by
  let Φ₂ : ↥ceX → ℝ := fun x ↦ θ₂ * ceM (ceDyn x (ceMu0 x) ceWNeg) +
    (1 - θ₂) * ceM (ceDyn x (ceMu0 x) ceWPos)
  have hΦ₂ : Continuous Φ₂ := (continuous_const.mul (ce_continuous_x ceWNeg)).add
    (continuous_const.mul (ce_continuous_x ceWPos))
  rw [integral_transitionPhi ceDyn ceDyn_lip _ _ _ ceM_lip.continuous]
  simp_rw [fun x : ↥ceX ↦ integral_ceComb h20 h21 (ce_continuous_w ceM_lip.continuous x)]
  rw [integral_transitionPhi ceDyn ceDyn_lip _ _ _ hΦ₂, integral_diracProb,
    integral_ceComb h10 h11 (ce_continuous_w hΦ₂ y)]
  simp only [Φ₂, ceM, ceDyn_wNeg, ceDyn_wPos, ceStep2Cost]

private lemma ce_mpcValue_eq_max4
    (hLM : IsProperStageTerminalCost ceF (fun _ _ ↦ (0 : ℝ)) (worstCasePerformance ceM))
    (y : ↥ceX) : mpcValue ceDyn ceDyn_lip ceF ceOmega (1 + 1) (fun _ _ ↦ (0 : ℝ))
      (worstCasePerformance ceM) y =
    max (max (ceStep2Cost (3 / 4) (3 / 4) (y.1 0)) (ceStep2Cost (3 / 4) (1 / 4) (y.1 0)))
      (max (ceStep2Cost (1 / 4) (3 / 4) (y.1 0)) (ceStep2Cost (1 / 4) (1 / 4) (y.1 0))) := by
  let μSeq : Fin (1 + 1) → ↥ceF.carrier := fun _ ↦ ⟨ceMu0, rfl⟩
  have : Nonempty (Fin (1 + 1) → ↥ceF.carrier) := ⟨μSeq⟩
  have huniq : ∀ ν : Fin (1 + 1) → ↥ceF.carrier, ν = μSeq := fun ν ↦ by
    ext i : 1; exact Subtype.ext (Set.mem_singleton_iff.1 (ν i).2)
  rw [mpcValue_eq_costToGo_diracAmbiguity ceDyn ceDyn_lip ceF ceOmega (1 + 1) hLM y, costToGo_def,
    le_antisymm (ciInf_le ⟨_, by rintro _ ⟨ν, rfl⟩; rw [huniq ν]⟩ μSeq)
      (le_ciInf fun ν ↦ by rw [huniq ν]),
    auxCost_eq_mpcObjective_forwardAmbiguityTube ceDyn ceDyn_lip ceF ceOmega (1 + 1) hLM
      μSeq (diracAmbiguity y), mpcObjective_apply, show ∑ k : Fin (1 + 1), (0 : ℝ) = 0 by simp,
    zero_add, show forwardAmbiguityTube ceDyn ceDyn_lip ceOmega (diracAmbiguity y)
      (fun k ↦ (μSeq k).1) (Fin.last (1 + 1)) = ambiguityTransition ceDyn ceDyn_lip ceOmega
        (ambiguityTransition ceDyn ceDyn_lip ceOmega (diracAmbiguity y) ceMu0) ceMu0 by
      rw [show (Fin.last (1 + 1) : Fin (1 + 1 + 1)) = (1 : Fin (1 + 1)).succ from rfl,
        forwardAmbiguityTube_succ, show (1 : Fin (1 + 1)).castSucc = (0 : Fin (1 + 1)).succ from
          rfl, forwardAmbiguityTube_succ, Fin.castSucc_zero, forwardAmbiguityTube_zero]]
  let Q₂ := ambiguityTransition ceDyn ceDyn_lip ceOmega
    (ambiguityTransition ceDyn ceDyn_lip ceOmega (diracAmbiguity y) ceMu0) ceMu0
  have hstep {θ₁ θ₂ : ℝ} (h10 : 0 ≤ θ₁) (h11 : θ₁ ≤ 1) (h20 : 0 ≤ θ₂) (h21 : θ₂ ≤ 1)
      (hm₁ : convexCombProb θ₁ h10 h11 (diracProb ceWNeg) (diracProb ceWPos) ∈
        (ceOmega : Set (ProbSpace ↥ceW)))
      (hm₂ : convexCombProb θ₂ h20 h21 (diracProb ceWNeg) (diracProb ceWPos) ∈
        (ceOmega : Set (ProbSpace ↥ceW))) :
      ceStep2Cost θ₁ θ₂ (y.1 0) ≤ worstCasePerformance ceM Q₂ :=
    (integral_ceTransition2_dirac h10 h11 h20 h21 y).symm.trans_le
      (integral_le_worstCasePerformance ceM_lip.continuous ((mem_ambiguityTransition_iff _ _ _
        _ _ _).2 ⟨_, (mem_ambiguityTransition_iff _ _ _ _ _ _).2 ⟨diracProb y,
        Set.mem_singleton _, _, hm₁, rfl⟩, _, hm₂, rfl⟩))
  have hmA : ceOmegaA ∈ (ceOmega : Set (ProbSpace ↥ceW)) := by simp [ceOmega]
  have hmB : ceOmegaB ∈ (ceOmega : Set (ProbSpace ↥ceW)) := by simp [ceOmega]
  refine le_antisymm ?_ (max_le (max_le (hstep _ _ _ _ hmA hmA) (hstep _ _ _ _ hmA hmB))
    (max_le (hstep _ _ _ _ hmB hmA) (hstep _ _ _ _ hmB hmB)))
  change worstCasePerformance ceM Q₂ ≤ _; rw [worstCasePerformance_def]
  refine csSup_le (Q₂.nonempty.image _) ?_; rintro _ ⟨r, hr, rfl⟩
  obtain ⟨p₁, hp₁, ω₂, hω₂, rfl⟩ := (mem_ambiguityTransition_iff _ _ _ _ _ _).1 hr
  obtain ⟨p₀, hp₀, ω₁, hω₁, rfl⟩ := (mem_ambiguityTransition_iff _ _ _ _ _ _).1 hp₁
  rw [(mem_diracAmbiguity y p₀).1 hp₀]; dsimp only
  simp only [ceOmega, NonemptyCompacts.coe_sup, NonemptyCompacts.coe_singleton, Set.mem_union,
    Set.mem_singleton_iff] at hω₁ hω₂
  rcases hω₁ with rfl | rfl <;> rcases hω₂ with rfl | rfl <;>
    [rw [ceOmegaA, integral_ceTransition2_dirac];
     rw [ceOmegaA, ceOmegaB, integral_ceTransition2_dirac];
     rw [ceOmegaB, ceOmegaA, integral_ceTransition2_dirac];
     rw [ceOmegaB, integral_ceTransition2_dirac]] <;> simp [le_max_iff]

private lemma ceOmega_integral_ceM {ω : ProbSpace ↥ceW}
    (hω : ω ∈ (ceOmega : Set (ProbSpace ↥ceW))) :
    Continuous (fun x : ↥ceX ↦
      ∫ w, ceM (ceDyn x (ceMu0 x) w) ∂((ω : ProbabilityMeasure ↥ceW) : Measure ↥ceW)) ∧
      ∀ x : ↥ceX, ∫ w, ceM (ceDyn x (ceMu0 x) w)
        ∂((ω : ProbabilityMeasure ↥ceW) : Measure ↥ceW) ≤ ceM x := by
  simp only [ceOmega, NonemptyCompacts.coe_sup, NonemptyCompacts.coe_singleton, Set.mem_union,
    Set.mem_singleton_iff] at hω
  have hc (θ : ℝ) : Continuous (fun x : ↥ceX ↦
      θ * ceM (ceDyn x (ceMu0 x) ceWNeg) + (1 - θ) * ceM (ceDyn x (ceMu0 x) ceWPos)) :=
    (continuous_const.mul (ce_continuous_x ceWNeg)).add
      (continuous_const.mul (ce_continuous_x ceWPos))
  rcases hω with rfl | rfl <;>
    [simp_rw [ceOmegaA, integral_ceComb _ _ (ce_continuous_w ceM_lip.continuous _)];
     simp_rw [ceOmegaB, integral_ceComb _ _ (ce_continuous_w ceM_lip.continuous _)]] <;>
    refine ⟨hc _, fun x ↦ ?_⟩ <;>
    rcases Set.mem_Icc.1 ((mem_intervalDomain _).1 x.2) with ⟨hx0, hx6⟩ <;>
    simp only [ceM, ceDyn_wNeg, ceDyn_wPos] <;>
    [linarith [(ceG_props hx0 hx6).2.2.2.2.1]; linarith [(ceG_props hx0 hx6).2.2.2.2.2]]

/-- Explicit 1D counterexample on `[0, 6]` showing that the MPC value process fails to be a
supermartingale for non-singleton disturbance ambiguity sets even when the dynamics are globally
Lipschitz and the stage and terminal costs satisfy both `IsProperStageTerminalCost` and
`IsAdmissibleTerminalCost`. -/
theorem not_supermartingale_mpcValue_nonSingleton :
    let X : EuclideanDomain 1 := intervalDomain 0 6 (by norm_num)
    let U : EuclideanDomain 1 := boxDomain 0 0 (fun _ ↦ le_rfl)
    let W : EuclideanDomain 1 := intervalDomain (-1) 1 (by norm_num)
    ∃ (K_f : ℝ≥0) (f : ↥X → ↥U → ↥W → ↥X)
      (hf : LipschitzWith K_f
        (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
      (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W)
      (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (M : AmbiguitySet ↥X → ℝ)
      (hLM : IsProperStageTerminalCost ℱ L M) (y₀ : ↥X) (ω_seq : ℕ → ProbSpace ↥W),
      IsAdmissibleTerminalCost f hf ℱ Ω L M ∧ (Ω : Set (ProbSpace ↥W)).Nontrivial ∧
      (∀ k, ω_seq k ∈ (Ω : Set (ProbSpace ↥W))) ∧ mpcValue f hf ℱ Ω (1 + 1) L M y₀ = 5 / 2 ∧
      (∫ w, mpcValue f hf ℱ Ω (1 + 1) L M
        (closedLoopState f (mpcFeedbackLaw hf ℱ Ω 1 hLM.continuous_stage
          hLM.continuous_terminal (hLM.continuous_mpcValue hf Ω (1 + 1))) y₀ 1 w)
        ∂pathMeasure ω_seq) = 3 ∧
      ¬ Supermartingale
        (fun k w ↦ mpcValue f hf ℱ Ω (1 + 1) L M
          (closedLoopState f (mpcFeedbackLaw hf ℱ Ω 1 hLM.continuous_stage
            hLM.continuous_terminal (hLM.continuous_mpcValue hf Ω (1 + 1))) y₀ k w))
        (stateFiltration f (mpcFeedbackLaw hf ℱ Ω 1 hLM.continuous_stage
          hLM.continuous_terminal (hLM.continuous_mpcValue hf Ω (1 + 1))) y₀)
        (pathMeasure ω_seq) := by
  dsimp only
  let L : AmbiguitySet ↥ceX → LipPolicy ceX ceU → ℝ := fun _ _ ↦ 0
  let M : AmbiguitySet ↥ceX → ℝ := worstCasePerformance ceM
  have hLM : IsProperStageTerminalCost ceF L M := ⟨fun _ _ ↦ isProperAmbiguityMeasure_zero ceX,
    isProperAmbiguityMeasure_worstCasePerformance ceM_lip, continuous_const⟩
  have hterm : IsAdmissibleTerminalCost ceDyn ceDyn_lip ceF ceOmega L M := by
    refine ⟨fun _ _ _ ↦ le_rfl, fun P ↦ worstCasePerformance_nonneg ceM_lip.continuous (fun x ↦
      add_nonneg (le_min (by norm_num) (by linarith [((mem_intervalDomain _).1 x.2).1]))
        (le_max_left _ _)) P, fun P ↦ ⟨ceMu0, rfl, ?_⟩⟩
    obtain ⟨q, hq, hq_eq⟩ := exists_mem_worstCasePerformance_eq ceM_lip.continuous
      (ambiguityTransition ceDyn ceDyn_lip ceOmega P ceMu0)
    dsimp only [L, M]; rw [← hq_eq, zero_add]
    obtain ⟨p, hp, ω, hω, rfl⟩ := (mem_ambiguityTransition_iff _ _ _ _ _ _).1 hq
    rw [integral_transitionPhi ceDyn ceDyn_lip p ceMu0 ω ceM_lip.continuous]
    obtain ⟨hcont_lhs, hint_le⟩ := ceOmega_integral_ceM hω
    exact (integral_mono (integrable_of_continuous_probSpace hcont_lhs p)
      (integrable_of_continuous_probSpace ceM_lip.continuous p) hint_le).trans
      (integral_le_worstCasePerformance ceM_lip.continuous hp)
  let y₀ := ceXPt 3 (by norm_num) (by norm_num); let y2 := ceXPt 2 (by norm_num) (by norm_num)
  let y4 := ceXPt 4 (by norm_num) (by norm_num); let ω_seq : ℕ → ProbSpace ↥ceW := fun _ ↦ ceOmegaA
  have hV3 : mpcValue ceDyn ceDyn_lip ceF ceOmega (1 + 1) L M y₀ = 5 / 2 := by
    rw [ce_mpcValue_eq_max4 hLM y₀]; norm_num [y₀, ceXPt, ceStep2Cost, ceGNeg, ceGPos, ceMReal]
  have hV2 : mpcValue ceDyn ceDyn_lip ceF ceOmega (1 + 1) L M y2 = 3 := by
    rw [ce_mpcValue_eq_max4 hLM y2]; norm_num [y2, ceXPt, ceStep2Cost, ceGNeg, ceGPos, ceMReal]
  have hV4 : mpcValue ceDyn ceDyn_lip ceF ceOmega (1 + 1) L M y4 = 3 := by
    rw [ce_mpcValue_eq_max4 hLM y4]; norm_num [y4, ceXPt, ceStep2Cost, ceGNeg, ceGPos, ceMReal]
  have hV_cont := hLM.continuous_mpcValue ceDyn_lip ceOmega (1 + 1)
  let μMPC := mpcFeedbackLaw ceDyn_lip ceF ceOmega 1 hLM.continuous_stage
    hLM.continuous_terminal hV_cont
  have hμ := measurable_mpcFeedbackLaw ceDyn_lip ceF ceOmega 1 hLM.continuous_stage
    hLM.continuous_terminal hV_cont
  have hEV1 : ∫ w, mpcValue ceDyn ceDyn_lip ceF ceOmega (1 + 1) L M
      (closedLoopState ceDyn μMPC y₀ 1 w) ∂pathMeasure ω_seq = 3 := by
    have hset := setIntegral_comp_closedLoopState_succ
      (continuous_of_lipschitzWith_triple ceDyn_lip) hμ y₀ ω_seq 0 hV_cont.measurable
      (bdd_of_continuous_compact hV_cont) (A := Set.univ) MeasurableSet.univ
    simp only [setIntegral_univ, closedLoopState_zero, ω_seq] at hset
    have hcw : Continuous (fun w : ↥ceW ↦ mpcValue ceDyn ceDyn_lip ceF ceOmega (1 + 1) L M
        (ceDyn y₀ (μMPC y₀) w)) := hV_cont.comp ((continuous_of_lipschitzWith_triple
      ceDyn_lip).comp ((continuous_const (y := y₀)).prodMk
        ((continuous_const (y := μMPC y₀)).prodMk continuous_id)))
    have hinner : ∫ wk : ↥ceW, mpcValue ceDyn ceDyn_lip ceF ceOmega (1 + 1) L M
        (ceDyn y₀ (μMPC y₀) wk) ∂((ceOmegaA : ProbabilityMeasure ↥ceW) : Measure ↥ceW) = 3 := by
      rw [ceOmegaA, integral_ceComb _ _ hcw,
        show ceDyn y₀ (μMPC y₀) ceWNeg = y2 from by
          ext i; rw [Fin.eq_zero i]; change ceDynRaw (y₀.1 0) (-1) = 2
          norm_num [y₀, ceXPt, ceDynRaw, ceGNeg, ceGPos],
        show ceDyn y₀ (μMPC y₀) ceWPos = y4 from by
          ext i; rw [Fin.eq_zero i]; change ceDynRaw (y₀.1 0) 1 = 4
          norm_num [y₀, ceXPt, ceDynRaw, ceGNeg, ceGPos],
        hV2, hV4]; norm_num
    dsimp only [μMPC] at hinner; rw [hset]; simp_rw [hinner]
    rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  refine ⟨55, ceDyn, ceDyn_lip, ceF, ceOmega, L, M, hLM, y₀, ω_seq, hterm,
    ⟨ceOmegaA, by simp [ceOmega], ceOmegaB, by simp [ceOmega], ceOmegaA_ne_ceOmegaB⟩,
    fun _ ↦ by simp [ω_seq, ceOmega], hV3, hEV1, fun hsup ↦ ?_⟩
  have hle := hsup.setIntegral_le (zero_le_one : (0 : ℕ) ≤ 1) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, hEV1] at hle
  simp only [closedLoopState_zero, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul, hV3] at hle; linarith

end NonSingletonCounterexample

/-! ### 3. Repaired singleton-disturbance supermartingale and tighter Bellman descent -/

section SingletonSupermartingale

variable {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
  {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
  (hf : LipschitzWith K_f
    (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
  (ℱ : AncillaryFamily X U)

/-- Nonnegativity of `mpcValue` when stage and terminal costs are nonnegative. -/
theorem mpcValue_nonneg (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hterm : IsAdmissibleTerminalCost f hf ℱ Ω L M) (y : ↥X) :
    0 ≤ mpcValue f hf ℱ Ω N L M y := by
  rw [mpcValue_def]; refine le_csInf ((mpcFeasibleSet_nonempty f hf ℱ Ω N y).image _) ?_
  rintro _ ⟨⟨P, μ⟩, _, rfl⟩; rw [mpcObjective_apply]
  exact add_nonneg (Finset.sum_nonneg fun k _ ↦ hterm.stage_nonneg _ _ (μ k).2)
    (hterm.terminal_nonneg _)

/-- Pointwise one-step Bellman–Jensen descent for a singleton disturbance ambiguity set
`singletonAmbiguity ω`. -/
theorem stageCost_add_integral_mpcValue_le (ω : ProbSpace ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M)
    (hterm : IsAdmissibleTerminalCost f hf ℱ (singletonAmbiguity ω) L M) (y : ↥X) :
    let hV := hLM.continuous_mpcValue hf (singletonAmbiguity ω) (N + 1)
    let μMPC := mpcFeedbackLaw hf ℱ (singletonAmbiguity ω) N
      hLM.continuous_stage hLM.continuous_terminal hV
    let σ := mpcOptimalSelector hf ℱ (singletonAmbiguity ω) (N + 1)
      hLM.continuous_stage hLM.continuous_terminal hV
    L ((σ y).1 0) ((σ y).2 0).1 +
        ∫ w : ↥W, mpcValue f hf ℱ (singletonAmbiguity ω) (N + 1) L M (f y (μMPC y) w)
          ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W) ≤
      mpcValue f hf ℱ (singletonAmbiguity ω) (N + 1) L M y := by
  extract_lets hV μMPC σ; set Popt := (σ y).1; set μopt := (σ y).2
  have hfeas := (mem_mpcFeasibleSet_iff _ _ _ _ _ _ _).1 (mpcOptimalSelector_mem_feasible hf ℱ
    (singletonAmbiguity ω) (N + 1) hLM.continuous_stage hLM.continuous_terminal hV y)
  let q₁ := transitionPhi f hf (diracProb y) (μopt 0).1 ω
  obtain ⟨μ_ext, hμ_ext, _⟩ := hterm.terminal_descent (Popt (Fin.last (N + 1)))
  let P' : Fin (N + 2) → AmbiguitySet ↥X := Fin.snoc (fun i : Fin (N + 1) ↦ Popt i.succ)
    (ambiguityTransition f hf (singletonAmbiguity ω) (Popt (Fin.last (N + 1))) μ_ext)
  let μ' : Fin (N + 1) → ↥ℱ.carrier := Fin.snoc (fun i : Fin N ↦ μopt i.succ) ⟨μ_ext, hμ_ext⟩
  have hP'_feas : P' ∈ auxCostFeasibleSet f hf ℱ (singletonAmbiguity ω) (N + 1) (Popt 1) μ' := by
    rw [mem_auxCostFeasibleSet_iff]; refine ⟨?_, Fin.lastCases ?_ fun j ↦ ?_⟩
    · rw [show P' 0 = Popt 1 from by dsimp [P']; rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; rfl]
      exact ambiguityEnclosed_refl _
    · dsimp [P', μ']; rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
      exact ambiguityEnclosed_refl _
    · dsimp [P', μ']; rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc,
        Fin.snoc_castSucc]; exact hfeas.2 j.succ
  have hobj_sum : L (Popt 0) (μopt 0).1 + mpcObjective L M (P', μ') ≤
      mpcObjective L M (Popt, μopt) := by
    simp only [mpcObjective_apply]; rw [Fin.sum_univ_castSucc (n := N) (f := fun k : Fin (N + 1) ↦
      L (P' k.castSucc) (μ' k).1), Fin.sum_univ_succ (n := N) (f := fun k : Fin (N + 1) ↦
      L (Popt k.castSucc) (μopt k).1)]
    dsimp only [P', μ']; simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last,
      Fin.castSucc_zero, Fin.castSucc_succ]; linarith
  calc L (Popt 0) (μopt 0).1 + ∫ w : ↥W, mpcValue f hf ℱ (singletonAmbiguity ω) (N + 1) L M
        (f y (μMPC y) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W)
    _ = L (Popt 0) (μopt 0).1 + ∫ x : ↥X, mpcValue f hf ℱ (singletonAmbiguity ω) (N + 1) L M x
          ∂((q₁ : ProbabilityMeasure ↥X) : Measure ↥X) := by
        rw [integral_transitionPhi f hf (diracProb y) (μopt 0).1 ω hV, integral_diracProb]
        simp_rw [μMPC, mpcFeedbackLaw_apply, mpcFirstPolicy_apply]; rfl
    _ ≤ L (Popt 0) (μopt 0).1 + costToGo f hf ℱ (singletonAmbiguity ω) (N + 1) L M (Popt 1) :=
        add_le_add le_rfl ((integral_mpcValue_le_costToGo_singleton f hf ℱ ω (N + 1) hLM q₁).trans
          ((costToGo_mono hf ℱ (singletonAmbiguity ω) (N + 1) hLM
            ((ambiguityEnclosed_singleton_of_mem ((mem_ambiguityTransition_iff f hf
              (singletonAmbiguity ω) (Popt 0) (μopt 0).1 q₁).2
              ⟨diracProb y, hfeas.1, ω, rfl, rfl⟩)).trans (hfeas.2 0))).trans_eq rfl))
    _ ≤ L (Popt 0) (μopt 0).1 + mpcObjective L M (P', μ') := add_le_add le_rfl
        ((costToGo_le_auxCost hf ℱ (singletonAmbiguity ω) (N + 1) hLM μ' (Popt 1)).trans
          (auxCost_le_of_mem hLM.continuous_stage hLM.continuous_terminal hP'_feas))
    _ ≤ mpcObjective L M (σ y) := hobj_sum
    _ = mpcValue f hf ℱ (singletonAmbiguity ω) (N + 1) L M y := mpcObjective_mpcOptimalSelector
        hf ℱ (singletonAmbiguity ω) (N + 1) hLM.continuous_stage hLM.continuous_terminal hV y

private theorem integrable_mpcValue_closedLoop (ω : ProbSpace ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M) (y₀ : ↥X) (k : ℕ) :
    let hV := hLM.continuous_mpcValue hf (singletonAmbiguity ω) (N + 1)
    let μMPC := mpcFeedbackLaw hf ℱ (singletonAmbiguity ω) N
      hLM.continuous_stage hLM.continuous_terminal hV
    Integrable (fun w ↦ mpcValue f hf ℱ (singletonAmbiguity ω) (N + 1) L M
      (closedLoopState f μMPC y₀ k w)) (pathMeasure (fun _ : ℕ ↦ ω)) := by
  extract_lets hV μMPC; obtain ⟨CV, hCV⟩ := bdd_of_continuous_compact hV
  exact Integrable.of_bound (hV.measurable.comp (measurable_closedLoopState
    (continuous_of_lipschitzWith_triple hf) (measurable_mpcFeedbackLaw hf ℱ (singletonAmbiguity ω) N
      hLM.continuous_stage hLM.continuous_terminal hV) y₀ k)).aestronglyMeasurable
    CV (Eventually.of_forall fun _ ↦ hCV _)

/-- Conditional expectation descent with stage-cost slack with respect to `stateFiltration` for
singleton disturbance `singletonAmbiguity ω`. -/
theorem condExp_mpcValue_add_stageCost_ae_le_singleton (ω : ProbSpace ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M)
    (hterm : IsAdmissibleTerminalCost f hf ℱ (singletonAmbiguity ω) L M) (y₀ : ↥X) (k : ℕ) :
    let hV := hLM.continuous_mpcValue hf (singletonAmbiguity ω) (N + 1)
    let σ := mpcOptimalSelector hf ℱ (singletonAmbiguity ω) (N + 1)
      hLM.continuous_stage hLM.continuous_terminal hV
    let V := mpcValue f hf ℱ (singletonAmbiguity ω) (N + 1) L M
    let μMPC := mpcFeedbackLaw hf ℱ (singletonAmbiguity ω) N
      hLM.continuous_stage hLM.continuous_terminal hV
    (pathMeasure (fun _ : ℕ ↦ ω))[fun w ↦ V (closedLoopState f μMPC y₀ (k + 1) w) |
        stateFiltration (W := W) f μMPC y₀ k] +
      (fun w ↦ L ((σ (closedLoopState f μMPC y₀ k w)).1 0)
        ((σ (closedLoopState f μMPC y₀ k w)).2 0).1) ≤ᵐ[pathMeasure (fun _ : ℕ ↦ ω)]
      fun w ↦ V (closedLoopState f μMPC y₀ k w) := by
  extract_lets hV σ V μMPC; have hμ := measurable_mpcFeedbackLaw hf ℱ (singletonAmbiguity ω) N
    hLM.continuous_stage hLM.continuous_terminal hV
  filter_upwards [condExp_comp_closedLoopState_ae_eq (continuous_of_lipschitzWith_triple hf) hμ
    y₀ (fun _ ↦ ω) k hV.measurable (bdd_of_continuous_compact hV)] with w hw
  change (pathMeasure (fun _ ↦ ω))[fun w ↦ V (closedLoopState f μMPC y₀ (k + 1) w) |
    stateFiltration (W := W) f μMPC y₀ k] w + _ ≤ _
  rw [hw, add_comm]
  exact stageCost_add_integral_mpcValue_le hf ℱ ω N hLM hterm (closedLoopState f μMPC y₀ k w)

/-- Set-integral descent with stage-cost slack over any `stateFiltration`-measurable event `A`. -/
theorem setIntegral_mpcValue_add_stageCost_le_singleton (ω : ProbSpace ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M)
    (hterm : IsAdmissibleTerminalCost f hf ℱ (singletonAmbiguity ω) L M)
    (y₀ : ↥X) (k : ℕ) {A : Set (ℕ → ↥W)}
    (hA : MeasurableSet[stateFiltration (W := W) f (mpcFeedbackLaw hf ℱ (singletonAmbiguity ω) N
      hLM.continuous_stage hLM.continuous_terminal
      (hLM.continuous_mpcValue hf (singletonAmbiguity ω) (N + 1))) y₀ k] A) :
    let hV := hLM.continuous_mpcValue hf (singletonAmbiguity ω) (N + 1)
    let V := mpcValue f hf ℱ (singletonAmbiguity ω) (N + 1) L M
    let σ := mpcOptimalSelector hf ℱ (singletonAmbiguity ω) (N + 1)
      hLM.continuous_stage hLM.continuous_terminal hV
    let μMPC := mpcFeedbackLaw hf ℱ (singletonAmbiguity ω) N
      hLM.continuous_stage hLM.continuous_terminal hV
    ∫ w in A, V (closedLoopState f μMPC y₀ (k + 1) w) ∂pathMeasure (fun _ : ℕ ↦ ω) +
      ∫ w in A, L ((σ (closedLoopState f μMPC y₀ k w)).1 0)
        ((σ (closedLoopState f μMPC y₀ k w)).2 0).1 ∂pathMeasure (fun _ : ℕ ↦ ω) ≤
      ∫ w in A, V (closedLoopState f μMPC y₀ k w) ∂pathMeasure (fun _ : ℕ ↦ ω) := by
  extract_lets hV V σ μMPC; have := compactSpace_ambiguitySet X; have := ℱ.compactSpaceCarrier
  have : Nonempty (AmbiguitySet ↥X × ↥ℱ.carrier) :=
    ⟨⟨diracAmbiguity (Classical.arbitrary ↥X), ⟨ℱ.nonempty.choose, ℱ.nonempty.choose_spec⟩⟩⟩
  have hμ := measurable_mpcFeedbackLaw hf ℱ (singletonAmbiguity ω) N
    hLM.continuous_stage hLM.continuous_terminal hV
  obtain ⟨CL, hCL⟩ := bdd_of_continuous_compact hLM.continuous_stage
  have hst_m : Measurable (fun y : ↥X ↦ L ((σ y).1 0) ((σ y).2 0).1) :=
    hLM.continuous_stage.measurable.comp ((((continuous_apply 0).comp continuous_fst).prodMk
      ((continuous_apply 0).comp continuous_snd)).measurable.comp (measurable_mpcOptimalSelector
        hf ℱ (singletonAmbiguity ω) (N + 1) hLM.continuous_stage hLM.continuous_terminal hV))
  have hst_int : Integrable (fun w ↦ L ((σ (closedLoopState f μMPC y₀ k w)).1 0)
      ((σ (closedLoopState f μMPC y₀ k w)).2 0).1) (pathMeasure (fun _ : ℕ ↦ ω)) :=
    Integrable.of_bound (hst_m.comp (measurable_closedLoopState
      (continuous_of_lipschitzWith_triple hf) hμ y₀ k)).aestronglyMeasurable CL
      (Eventually.of_forall fun _ ↦ hCL (_, _))
  rw [← setIntegral_condExp ((stateFiltration (W := W) f μMPC y₀).le k)
      (integrable_mpcValue_closedLoop hf ℱ ω N hLM y₀ (k + 1)) hA,
    ← integral_add integrable_condExp.integrableOn hst_int.integrableOn]
  exact integral_mono_ae (integrable_condExp.integrableOn.add hst_int.integrableOn)
    (integrable_mpcValue_closedLoop hf ℱ ω N hLM y₀ k).integrableOn
    (ae_restrict_of_ae (condExp_mpcValue_add_stageCost_ae_le_singleton hf ℱ ω N hLM hterm y₀ k))

/-- Global expected descent with stage-cost slack for singleton disturbance `singletonAmbiguity ω`.
-/
theorem integral_mpcValue_add_stageCost_le_singleton (ω : ProbSpace ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M)
    (hterm : IsAdmissibleTerminalCost f hf ℱ (singletonAmbiguity ω) L M) (y₀ : ↥X) (k : ℕ) :
    let V := mpcValue f hf ℱ (singletonAmbiguity ω) (N + 1) L M
    let hV := hLM.continuous_mpcValue hf (singletonAmbiguity ω) (N + 1)
    let σ := mpcOptimalSelector hf ℱ (singletonAmbiguity ω) (N + 1)
      hLM.continuous_stage hLM.continuous_terminal hV
    let μMPC := mpcFeedbackLaw hf ℱ (singletonAmbiguity ω) N
      hLM.continuous_stage hLM.continuous_terminal hV
    ∫ w, V (closedLoopState f μMPC y₀ (k + 1) w) ∂pathMeasure (fun _ : ℕ ↦ ω) +
      ∫ w, L ((σ (closedLoopState f μMPC y₀ k w)).1 0)
        ((σ (closedLoopState f μMPC y₀ k w)).2 0).1 ∂pathMeasure (fun _ : ℕ ↦ ω) ≤
      ∫ w, V (closedLoopState f μMPC y₀ k w) ∂pathMeasure (fun _ : ℕ ↦ ω) := by
  simpa using setIntegral_mpcValue_add_stageCost_le_singleton hf ℱ ω N hLM hterm y₀ k
    MeasurableSet.univ

/-- Repaired supermartingale property for singleton disturbance ambiguity: the closed-loop MPC
value process `k ↦ 𝒱(y_k)` is a supermartingale with respect to `stateFiltration` under
`pathMeasure (fun _ ↦ ω)`. -/
theorem supermartingale_mpcValue_singleton (ω : ProbSpace ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M)
    (hterm : IsAdmissibleTerminalCost f hf ℱ (singletonAmbiguity ω) L M) (y₀ : ↥X) :
    let hV := hLM.continuous_mpcValue hf (singletonAmbiguity ω) (N + 1)
    let μMPC := mpcFeedbackLaw hf ℱ (singletonAmbiguity ω) N
      hLM.continuous_stage hLM.continuous_terminal hV
    Supermartingale (fun k w ↦ mpcValue f hf ℱ (singletonAmbiguity ω) (N + 1) L M
        (closedLoopState f μMPC y₀ k w))
      (stateFiltration (W := W) f μMPC y₀) (pathMeasure (fun _ ↦ ω)) := by
  extract_lets hV μMPC; set σ := mpcOptimalSelector hf ℱ (singletonAmbiguity ω) (N + 1)
    hLM.continuous_stage hLM.continuous_terminal hV
  have hμ := measurable_mpcFeedbackLaw hf ℱ (singletonAmbiguity ω) N
    hLM.continuous_stage hLM.continuous_terminal hV
  refine supermartingale_nat (fun k ↦ (hV.measurable.comp (stronglyAdapted_closedLoopState
      (continuous_of_lipschitzWith_triple hf) hμ y₀ k).measurable).stronglyMeasurable)
    (fun k ↦ integrable_mpcValue_closedLoop hf ℱ ω N hLM y₀ k) fun k ↦ ?_
  filter_upwards [condExp_mpcValue_add_stageCost_ae_le_singleton hf ℱ ω N hLM hterm y₀ k]
    with w hw
  have hnn := hterm.stage_nonneg ((σ (closedLoopState f μMPC y₀ k w)).1 0)
    ((σ (closedLoopState f μMPC y₀ k w)).2 0).1 ((σ (closedLoopState f μMPC y₀ k w)).2 0).2
  change (pathMeasure (fun _ ↦ ω))[fun w ↦ mpcValue f hf ℱ (singletonAmbiguity ω) (N + 1) L M
      (closedLoopState f μMPC y₀ (k + 1) w) | stateFiltration (W := W) f μMPC y₀ k] w +
      L ((σ (closedLoopState f μMPC y₀ k w)).1 0) ((σ (closedLoopState f μMPC y₀ k w)).2 0).1 ≤
    mpcValue f hf ℱ (singletonAmbiguity ω) (N + 1) L M (closedLoopState f μMPC y₀ k w) at hw
  linarith

/-- Supermartingale property of the closed-loop MPC value process with respect to
`coordFiltration W` for singleton disturbance ambiguity `singletonAmbiguity ω`. -/
theorem supermartingale_mpcValue_singleton_coord (ω : ProbSpace ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hLM : IsProperStageTerminalCost ℱ L M)
    (hterm : IsAdmissibleTerminalCost f hf ℱ (singletonAmbiguity ω) L M) (y₀ : ↥X) :
    let hV := hLM.continuous_mpcValue hf (singletonAmbiguity ω) (N + 1)
    let μMPC := mpcFeedbackLaw hf ℱ (singletonAmbiguity ω) N
      hLM.continuous_stage hLM.continuous_terminal hV
    Supermartingale (fun k w ↦ mpcValue f hf ℱ (singletonAmbiguity ω) (N + 1) L M
        (closedLoopState f μMPC y₀ k w))
      (coordFiltration W) (pathMeasure (fun _ ↦ ω)) := by
  extract_lets hV μMPC; set σ := mpcOptimalSelector hf ℱ (singletonAmbiguity ω) (N + 1)
    hLM.continuous_stage hLM.continuous_terminal hV
  have hμ := measurable_mpcFeedbackLaw hf ℱ (singletonAmbiguity ω) N
    hLM.continuous_stage hLM.continuous_terminal hV
  refine supermartingale_nat (fun k ↦ (hV.measurable.comp (measurable_closedLoopState_coord
      (continuous_of_lipschitzWith_triple hf) hμ y₀ k)).stronglyMeasurable)
    (fun k ↦ integrable_mpcValue_closedLoop hf ℱ ω N hLM y₀ k) fun k ↦ ?_
  filter_upwards [condExp_comp_closedLoopState_ae_eq_coord
    (continuous_of_lipschitzWith_triple hf) hμ y₀ (fun _ ↦ ω) k hV.measurable
    (bdd_of_continuous_compact hV)] with w hw
  change (pathMeasure (fun _ ↦ ω))[fun w ↦ mpcValue f hf ℱ (singletonAmbiguity ω) (N + 1) L M
      (closedLoopState f μMPC y₀ (k + 1) w) | coordFiltration W k] w ≤ _
  rw [hw]; have hst := stageCost_add_integral_mpcValue_le hf ℱ ω N hLM hterm
    (closedLoopState f μMPC y₀ k w)
  have hnn := hterm.stage_nonneg ((σ (closedLoopState f μMPC y₀ k w)).1 0)
    ((σ (closedLoopState f μMPC y₀ k w)).2 0).1 ((σ (closedLoopState f μMPC y₀ k w)).2 0).2
  dsimp only at hst; linarith

end SingletonSupermartingale

end Papers.arxiv_2206_09085
end
