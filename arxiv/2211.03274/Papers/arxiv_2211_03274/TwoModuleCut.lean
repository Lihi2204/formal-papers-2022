module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yang Liu and Robert J. B. Goudie, "A General Framework for Cutting Feedback within Modularised
Bayesian Inference", arXiv:2211.03274 (v1), https://arxiv.org/abs/2211.03274 (published in J R Stat
Soc Series B Stat Methodol (2025) 87(4):1171-1199, https://doi.org/10.1093/jrsssb/qkaf012).
Original paper copyright (c) 2022-2025 Yang Liu and Robert J. B. Goudie, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_03274.MarkovModel
public import Papers.arxiv_2211_03274.TwoModuleSeparation
public import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture

/-!
# Two-Module Posteriors, Cut Distributions, and Full-Parameter KL Divergence Optimality

This module formalizes the density-level two-module posterior factorizations, Rule 3
cut-sub-graph posterior invariance and standard-posterior bridges, Definition 4 conditional
self-contained posteriors, Section 2.4
within-module cut densities, Rule 4 two-module cut distributions, and Theorem 2
full-parameter Kullback–Leibler divergence optimality from Sections 2.3.2–2.4 and
Appendices A.2–A.5 of Yang Liu and Robert J. B. Goudie, *"A General Framework for Cutting Feedback
within Modularised Bayesian Inference"* (`arXiv:2211.03274v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_03274.DAGMarkovModel.moduleFourFactorProd`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.condChildFactorProd`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.condChildPosterior`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.withinModuleCut`
- `Papers.arxiv_2211_03274.DAGMarkovModel.twoModuleCutAB`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.twoModuleCutBA`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.twoModuleCutUnordered`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.twoModuleCandidate`
- `Papers.arxiv_2211_03274.DAGMarkovModel.modulePosterior_cutSubgraph_eq`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.condDensity_ruleOneObs_cutSubgraph_eq_modulePosterior`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.condDensity_obs_cutSubgraph_eq_modulePosterior`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.condDensity_deleteInEdges_eq_modulePosterior`
- `Papers.arxiv_2211_03274.DAGMarkovModel.condDensity_params_eq_twoModule_standard`,
  `DAGMarkovModel.twoModuleCutUnordered_eq_condDensity_of_moduleInter_eq_empty`
- `Papers.arxiv_2211_03274.DAGMarkovModel.norms_ne_zero_of_bounded_obs_factors`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.densityKLDiv_twoModuleCandidate_jointDensity_sub_eq`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.densityKLDiv_twoModuleCutAB_jointDensity_le`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.densityKLDiv_twoModuleCandidate_jointDensity_eq_iff`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.densityKLDiv_twoModuleCutAB_le`,
  `Papers.arxiv_2211_03274.DAGMarkovModel.densityKLDiv_twoModuleCandidate_eq_iff`

## Source correspondence

- `\label{l3}` (Section 2.3.3, Theorem 1 density part & Appendix A.3): `moduleFourFactorProd`,
  `moduleFourFactorProd_eq_subFactorProd_core`, `modulePosterior_eq_moduleFourFactorProd_div`.
- `\label{Ar3}` (Section 2.3.3, Rule 3): `moduleNorm_cutSubgraph_eq`,
  `modulePosterior_cutSubgraph_eq`, `condDensity_ruleOneObs_cutSubgraph_eq_modulePosterior`,
  `condDensity_obs_cutSubgraph_eq_modulePosterior`, `condDensity_deleteInEdges_eq_modulePosterior`
  (see `Examples.lean` for `exists_fin_four_cutSubgraph_condDensity_ne_modulePosterior`).
- `\label{DE2}` & Section 2.4 (Definition 4 & within-module cut): `condChildNorm`,
  `condChildPosterior`, `withinModuleCut`, `marginalize_withinModuleCut_unfix_eq_prior`,
  `marginalize_withinModuleCut_eq_one`.
- `\label{l2}` (Section 2.3.2, Lemma 2 density part & Appendix A.2):
  `jointDensity_eq_compl_mul_condChild_mul_moduleFour`, `condDensity_params_eq_twoModule_standard`,
  `condDensity_params_eq_twoModule_standard_symm`.
- `\label{Ar4}` (Section 2.3.4, Rule 4): `twoModuleCutAB`, `twoModuleCutBA`,
  `twoModuleCutUnordered`, `marginalize_twoModuleCutAB_compl_eq_modulePosterior`,
  `marginalize_twoModuleCutAB_eq_one`,
  `twoModuleCutUnordered_eq_condDensity_of_moduleInter_eq_empty`.
- `\label{Th2}` (Section 2.3.4, Theorem 2 & Appendix A.5): `twoModuleCandidate`,
  `twoModuleKLDiscrepancy`, `norms_ne_zero_of_bounded_obs_factors`,
  `twoModuleCandidate_div_jointDensity`, `densityKLDiv_twoModuleCandidate_jointDensity_sub_eq`,
  `densityKLDiv_twoModuleCutAB_jointDensity_le`,
  `densityKLDiv_twoModuleCandidate_jointDensity_eq_iff`,
  `densityKLDiv_condDensity_eq_add_log_marginalDensity`, `densityKLDiv_twoModuleCandidate_sub_eq`,
  `densityKLDiv_twoModuleCutAB_le`, `densityKLDiv_twoModuleCandidate_eq_iff`.

## Formalization Notes

- **Item 2** (`README.md#formalization-notes`): in Rule 3 (`\label{Ar3}`, Section 2.3.3,
  line 597 of `arXiv:2211.03274v1`), the text notes that under the cut-sub-graph
  $G_{\mathrm{cut}(\Psi_{(B \setminus A) \cup (A \cup B)^\mathsf{c}})}$, the standard posterior
  distribution of $\Theta_A$ equals the module posterior $p(\Theta_A \mid X_A)$. When a vertex in
  $\Theta_A \cup X_A^\ast$ has a directed path in $G_{\mathrm{cut}}$ into a boundary observable in
  $X_A \setminus X_A^\ast$, the standard conditional density in $G_{\mathrm{cut}}$ retains that
  boundary observable's likelihood factor whereas `modulePosterior` omits incoming factors at
  $X_A \setminus X_A^\ast$ (`exists_fin_four_cutSubgraph_condDensity_ne_modulePosterior` in
  `Examples.lean`). Exact equality holds on $G_{\mathrm{cut}}$ whenever `ruleOneCore G X X_A` is
  disjoint from the $G_{\mathrm{cut}}$-ancestors of `ruleOneObs G X X_A \ X_A`
  (`condDensity_ruleOneObs_cutSubgraph_eq_modulePosterior`,
  `condDensity_obs_cutSubgraph_eq_modulePosterior`), and unconditionally on the incoming-pruned
  surgical graph `G.deleteInEdges (X \ X_A)` (`condDensity_deleteInEdges_eq_modulePosterior`).
-/

@[expose] public section

namespace Papers.arxiv_2211_03274

open MeasureTheory Real Relation
open scoped ENNReal

/-- Removing shared parameters `paramInter G X X_A X_B` from `ruleOneParams G X X_B` leaves the
exclusive parameter slice `paramDiff G X X_B X_A`. -/
theorem ruleOneParams_diff_paramInter_eq {V : Type*} (G : Digraph V) (X X_A X_B : Set V) :
    ruleOneParams G X X_B \ paramInter G X X_A X_B = paramDiff G X X_B X_A := by
  ext u; simp only [Set.mem_sdiff, mem_ruleOneParams_iff, mem_paramInter_iff, mem_paramDiff_iff,
    mem_moduleInter_iff, mem_moduleDiff_iff]; tauto

private lemma disjoint_condChildSet_core {V : Type*} {G : Digraph V} {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X) (hdisj : Disjoint X_A X_B) :
    Disjoint (paramDiff G X X_B X_A ∪ obsDiff G X X_B X_A ∪ (obsInter G X X_A X_B ∩ X_B))
      (ruleOneCore G X X_A) := by
  rw [← ruleOneCore_diff_paramInter_eq hBX hpart]
  refine Set.disjoint_left.mpr fun u ⟨huB, hnpI⟩ huA ↦ ?_
  by_cases huX : u ∈ X
  · rw [← ruleOneCore_inter_eq hAX, ← ruleOneCore_inter_eq hBX] at hdisj
    exact Set.disjoint_left.mp hdisj ⟨huA, huX⟩ ⟨huB, huX⟩
  · exact hnpI ⟨⟨ruleOneCore_subset_ruleOneModule hAX huA,
      ruleOneCore_subset_ruleOneModule hBX huB⟩, huX⟩

private lemma condChildSet_union_core_eq_moduleUnion {V : Type*} {G : Digraph V}
    {X X_A X_B : Set V} (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X) :
    (paramDiff G X X_B X_A ∪ obsDiff G X X_B X_A ∪ (obsInter G X X_A X_B ∩ X_B)) ∪
        ruleOneCore G X X_A = moduleUnion G X X_A X_B := by
  rw [← ruleOneCore_diff_paramInter_eq hBX hpart,
    show (ruleOneCore G X X_B \ paramInter G X X_A X_B) ∪ ruleOneCore G X X_A =
        ruleOneCore G X X_B ∪ ruleOneCore G X X_A by
      ext u; have hpI : u ∈ paramInter G X X_A X_B → u ∈ ruleOneCore G X X_A := fun hu ↦
        (ruleOneCore_eq_params_union hAX).symm ▸ .inl ⟨hu.1.1, hu.2⟩
      simp only [Set.mem_union, Set.mem_sdiff]; tauto,
    ← ruleOneCore_union G X X_B X_A, Set.union_comm X_B X_A, hpart, moduleUnion_def,
    ← ruleOneModule_union hAX hBX, hpart, ruleOneModule_eq_core_union_parents subset_rfl,
    dagParents_ruleOneCore_eq subset_rfl]
  ext u; simp [mem_ruleOneObs_iff]

private lemma compl_obs_diff_ruleOneParams_eq {V : Type*} (G : Digraph V) (X X_A X_B : Set V) :
    Xᶜ \ ruleOneParams G X X_A = paramDiff G X X_B X_A ∪ paramCompl G X X_A X_B := by
  ext u; simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_union, mem_ruleOneParams_iff,
    mem_paramDiff_iff, mem_paramCompl_iff, mem_moduleDiff_iff, mem_moduleCompl_iff]; tauto

private lemma measurable_updateSlice_uncurry {V : Type*} {Ω : V → Type*}
    [∀ v, MeasurableSpace (Ω v)] (S : Set V) :
    Measurable (fun p : (∀ v, Ω v) × (∀ v : S, Ω v.1) ↦ updateSlice S p.1 p.2) := by
  rw [measurable_pi_iff]; intro v; by_cases hv : v ∈ S
  · simp only [updateSlice_of_mem hv]; exact (measurable_pi_apply (⟨v, hv⟩ : S)).comp measurable_snd
  · simp only [updateSlice_of_notMem hv]; exact (measurable_pi_apply v).comp measurable_fst

private lemma mul_log_div_sub_info {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) - (a - b) ∧ (a * Real.log (a / b) - (a - b) = 0 ↔ a = b) := by
  have h1 : a * (b / a - 1) = b - a := by rw [mul_sub, mul_div_cancel₀ b ha.ne', mul_one]
  have h2 : a * Real.log (a / b) = -(a * Real.log (b / a)) := by rw [← mul_neg, ← log_inv, inv_div]
  have hle := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  refine ⟨by linarith, fun h ↦ ?_, fun h ↦ by subst h; simp [ha.ne']⟩
  exact ((div_eq_one_iff_eq ha.ne').mp (by_contra fun hne ↦ (log_lt_sub_one_of_pos
    (div_pos hb ha) hne).ne (mul_left_cancel₀ ha.ne' (by linarith)))).symm

namespace DAGMarkovModel
variable {V : Type*} [Fintype V] {G : Digraph V} {Ω : V → Type*} [∀ v, MeasurableSpace (Ω v)]
variable (M : DAGMarkovModel G Ω)

/-- Joint measurability of `M.marginalize S g` for any measurable `g : (∀ v, Ω v) → ℝ`. -/
@[fun_prop] theorem marginalize_measurable (S : Set V) {g : (∀ v, Ω v) → ℝ} (hg : Measurable g) :
    Measurable (M.marginalize S g) :=
  ((hg.comp (measurable_updateSlice_uncurry S)).stronglyMeasurable).integral_prod_right'.measurable

private lemma moduleCondPosterior_measurable (X X_star Θ_fix : Set V) :
    Measurable (M.moduleCondPosterior X X_star Θ_fix) :=
  (funext (M.moduleCondPosterior_def X X_star Θ_fix)).symm ▸ (M.subFactorProd_measurable _).div
    ((funext (M.moduleCondNorm_def X X_star Θ_fix)).symm ▸
      M.marginalize_measurable _ (M.subFactorProd_measurable _))

private lemma modulePosterior_measurable (X X_star : Set V) :
    Measurable (M.modulePosterior X X_star) :=
  (funext (M.moduleCondPosterior_empty X X_star)).symm ▸ M.moduleCondPosterior_measurable X X_star ∅

private lemma modulePosterior_nonneg (X X_star : Set V) (x : ∀ v, Ω v) :
    0 ≤ M.modulePosterior X X_star x :=
  div_nonneg (M.subFactorProd_nonneg _ x) (M.marginalize_nonneg _ (M.subFactorProd_nonneg _) x)

private lemma moduleCondPosterior_nonneg (X X_star Θ_fix : Set V) (x : ∀ v, Ω v) :
    0 ≤ M.moduleCondPosterior X X_star Θ_fix x :=
  div_nonneg (M.subFactorProd_nonneg _ x) (M.marginalize_nonneg _ (M.subFactorProd_nonneg _) x)

private lemma modulePosterior_congr_compl_params {X X_A : Set V} (hAX : X_A ⊆ X)
    {z₁ z₂ : ∀ v, Ω v} (hz : ∀ v ∉ Xᶜ \ ruleOneParams G X X_A, z₁ v = z₂ v) :
    M.modulePosterior X X_A z₁ = M.modulePosterior X X_A z₂ :=
  M.modulePosterior_congr hAX fun v hv ↦ hz v fun hnot ↦ hnot.2 ⟨hv, hnot.1⟩

private lemma subFactorProd_core_congr {X Y : Set V} (hY : Y ⊆ X) {z₁ z₂ : ∀ v, Ω v}
    (h : ∀ v ∈ ruleOneModule G X Y, z₁ v = z₂ v) :
    M.subFactorProd (ruleOneCore G X Y) z₁ = M.subFactorProd (ruleOneCore G X Y) z₂ :=
  M.subFactorProd_congr (fun v hv ↦ h v (ruleOneCore_subset_ruleOneModule hY hv))
    fun u hu ↦ h u ((ruleOneModule_eq_core_union_parents hY).symm ▸ .inr hu)

private lemma marginalize_union_of_marginalize_eq_one {S T : Set V} (hST : Disjoint S T)
    {F g : (∀ v, Ω v) → ℝ} (hF_m : Measurable F) (hF_nn : ∀ z, 0 ≤ F z) (hg_m : Measurable g)
    (hg_nn : ∀ z, 0 ≤ g z) (hg_inv : ∀ {z₁ z₂ : ∀ v, Ω v}, (∀ v ∉ T, z₁ v = z₂ v) → g z₁ = g z₂)
    {x : ∀ v, Ω v} (hF1 : ∀ y : (∀ v : S, Ω v.1), M.marginalize T F (updateSlice S x y) = 1) :
    M.marginalize (S ∪ T) (fun z ↦ F z * g z) x = M.marginalize S g x := by
  rw [marginalize_def, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ mul_nonneg (hF_nn _) (hg_nn _))
      ((hF_m.mul hg_m).comp (measurable_updateSlice (S ∪ T) x)).aestronglyMeasurable,
    M.lintegral_updateSlice_union hST (F := fun z ↦ ENNReal.ofReal (F z * g z))
      (hF_m.mul hg_m).ennreal_ofReal x]
  have hinner (y : ∀ v : S, Ω v.1) : (∫⁻ z, ENNReal.ofReal (F (updateSlice T (updateSlice S x y) z)
      * g (updateSlice T (updateSlice S x y) z)) ∂M.sliceMeasure T) =
      ENNReal.ofReal (g (updateSlice S x y)) := by
    simp_rw [hg_inv (z₂ := updateSlice S x y) fun _ hv ↦ updateSlice_of_notMem hv,
      ENNReal.ofReal_mul (hF_nn _)]
    rw [lintegral_mul_const _ (show Measurable fun z : (∀ v : T, Ω v.1) ↦
          F (updateSlice T (updateSlice S x y) z) from
          hF_m.comp (measurable_updateSlice T _)).ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one (hF1 y))
        (ae_of_all _ fun _ ↦ hF_nn _), ← marginalize_def, hF1 y, ENNReal.ofReal_one, one_mul]
  simp_rw [hinner, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hg_nn _)
    (hg_m.comp (measurable_updateSlice S x)).aestronglyMeasurable, ← marginalize_def]

-- 1. Factor products, Definition 4, Rule 4, & Theorem 1
/-- Four-factor product of local conditional densities over `paramDiff G X X_A X_B`,
`paramInter G X X_A X_B`, `obsDiff G X X_A X_B`, and `obsInter G X X_A X_B ∩ X_A`. -/
noncomputable def moduleFourFactorProd (X X_A X_B : Set V) (x : ∀ v, Ω v) : ℝ :=
  M.subFactorProd (paramDiff G X X_A X_B) x * M.subFactorProd (paramInter G X X_A X_B) x *
    M.subFactorProd (obsDiff G X X_A X_B) x * M.subFactorProd (obsInter G X X_A X_B ∩ X_A) x

/-- Three-factor conditional child-module product over `paramDiff G X X_B X_A`,
`obsDiff G X X_B X_A`, and `obsInter G X X_A X_B ∩ X_B`. -/
noncomputable def condChildFactorProd (X X_A X_B : Set V) (x : ∀ v, Ω v) : ℝ :=
  M.subFactorProd (paramDiff G X X_B X_A) x * M.subFactorProd (obsDiff G X X_B X_A) x *
    M.subFactorProd (obsInter G X X_A X_B ∩ X_B) x

/-- Factor product $p(\Theta_{(A \cup B)^\mathsf{c}} \mid \mathrm{pa})$ over parameters outside
both modules (`paramCompl G X X_A X_B`). -/
noncomputable def complFactorProd (X X_A X_B : Set V) (x : ∀ v, Ω v) : ℝ :=
  M.subFactorProd (paramCompl G X X_A X_B) x

/-- Conditional child-module normalizing integral $Z_{B \mid A}(\Theta_{A \cap B}, X_B)$ over
`paramDiff G X X_B X_A`. -/
noncomputable def condChildNorm (X X_A X_B : Set V) (x : ∀ v, Ω v) : ℝ :=
  M.moduleCondNorm X X_B (paramInter G X X_A X_B) x

/-- Conditional self-contained child-module posterior density
$p(\Theta_{B \setminus A} \mid \Theta_{A \cap B}, X_{B \setminus A}, X_{A \cap B})$. -/
noncomputable def condChildPosterior (X X_A X_B : Set V) (x : ∀ v, Ω v) : ℝ :=
  M.moduleCondPosterior X X_B (paramInter G X X_A X_B) x

/-- Within-module cut density combining the conditional module posterior on unfixed parameters
`ruleOneParams G X X_B \ Θ_fix` with the prior factor product `M.subFactorProd Θ_fix`. -/
noncomputable def withinModuleCut (X X_B Θ_fix : Set V) (x : ∀ v, Ω v) : ℝ :=
  M.moduleCondPosterior X X_B Θ_fix x * M.subFactorProd Θ_fix x

/-- Directed two-module cut density $p_{A \rightharpoonup B}(\Theta \mid X)$ propagating
`modulePosterior X X_A` into `condChildPosterior X X_A X_B` and `complFactorProd X X_A X_B`. -/
noncomputable def twoModuleCutAB (X X_A X_B : Set V) (x : ∀ v, Ω v) : ℝ :=
  M.complFactorProd X X_A X_B x * M.condChildPosterior X X_A X_B x * M.modulePosterior X X_A x

/-- Reverse-ordered two-module cut density $p_{B \rightharpoonup A}(\Theta \mid X)$ propagating
`modulePosterior X X_B` into `condChildPosterior X X_B X_A` and `complFactorProd X X_A X_B`. -/
noncomputable def twoModuleCutBA (X X_A X_B : Set V) (x : ∀ v, Ω v) : ℝ :=
  M.complFactorProd X X_A X_B x * M.condChildPosterior X X_B X_A x * M.modulePosterior X X_B x

/-- Unordered two-module cut density $p_{(A, B)}(\Theta \mid X)$ multiplying independent module
posteriors `modulePosterior X X_B` and `modulePosterior X X_A` with `complFactorProd`. -/
noncomputable def twoModuleCutUnordered (X X_A X_B : Set V) (x : ∀ v, Ω v) : ℝ :=
  M.complFactorProd X X_A X_B x * M.modulePosterior X X_B x * M.modulePosterior X X_A x

/-- Candidate full-parameter variational density $p_f(\Theta)$ substituting a candidate conditional
density `f` on `paramDiff G X X_B X_A` in place of `condChildPosterior X X_A X_B`. -/
noncomputable def twoModuleCandidate (X X_A X_B : Set V) (f : (∀ v, Ω v) → ℝ) (x : ∀ v, Ω v) : ℝ :=
  M.complFactorProd X X_A X_B x * f x * M.modulePosterior X X_A x

/-- Weighted pointwise Kullback–Leibler discrepancy integrand between a candidate conditional
density `f` and `condChildPosterior X X_A X_B`. -/
noncomputable def twoModuleKLDiscrepancy (X X_A X_B : Set V) (f : (∀ v, Ω v) → ℝ) (z : ∀ v, Ω v) :
    ℝ := M.complFactorProd X X_A X_B z * M.modulePosterior X X_A z *
  (f z * Real.log (f z / M.condChildPosterior X X_A X_B z) -
    (f z - M.condChildPosterior X X_A X_B z))

/-- Evaluating `twoModuleCandidate` at `condChildPosterior` recovers `twoModuleCutAB`. -/
@[simp] theorem twoModuleCandidate_condChildPosterior (X X_A X_B : Set V) (x : ∀ v, Ω v) :
    M.twoModuleCandidate X X_A X_B (M.condChildPosterior X X_A X_B) x =
      M.twoModuleCutAB X X_A X_B x := rfl

/-- The directed two-module cut density `M.twoModuleCutAB X X_A X_B` is nonnegative everywhere. -/
theorem twoModuleCutAB_nonneg (X X_A X_B : Set V) (x : ∀ v, Ω v) :
    0 ≤ M.twoModuleCutAB X X_A X_B x :=
  mul_nonneg (mul_nonneg (M.subFactorProd_nonneg _ x) (M.moduleCondPosterior_nonneg X X_B _ x))
    (M.modulePosterior_nonneg X X_A x)

/-- Symmetry of the external-parameter factor product `complFactorProd` in `X_A` and `X_B`. -/
theorem complFactorProd_comm (X X_A X_B : Set V) (x : ∀ v, Ω v) :
    M.complFactorProd X X_A X_B x = M.complFactorProd X X_B X_A x := by
  rw [complFactorProd, complFactorProd, paramCompl_comm]

/-- On an acyclic digraph `G`, `complFactorProd X X_A X_B` integrates to `1` over
`paramCompl G X X_A X_B`. -/
theorem marginalize_complFactorProd_eq_one (hG : G.IsAcyclic) (X X_A X_B : Set V) (x : ∀ v, Ω v) :
    M.marginalize (paramCompl G X X_A X_B) (M.complFactorProd X X_A X_B) x = 1 :=
  M.marginalize_subFactorProd_eq_one hG (paramCompl G X X_A X_B) x

/-- When `X_A ⊆ X` and `X_A ∪ X_B = X`, the four-factor product `moduleFourFactorProd X X_A X_B`
equals the core factor product `M.subFactorProd (ruleOneCore G X X_A)`. -/
theorem moduleFourFactorProd_eq_subFactorProd_core {X X_A X_B : Set V} (hAX : X_A ⊆ X)
    (hpart : X_A ∪ X_B = X) (x : ∀ v, Ω v) :
    M.moduleFourFactorProd X X_A X_B x = M.subFactorProd (ruleOneCore G X X_A) x := by
  have hdisj_obs : Disjoint (obsDiff G X X_A X_B) (obsInter G X X_A X_B ∩ X_A) :=
    Set.disjoint_left.mpr fun _ hD hI ↦ hD.1.2 hI.1.1.2
  have hdisj_pa : Disjoint (ruleOneParams G X X_A) X_A :=
    Set.disjoint_left.mpr fun _ h hA ↦ h.2 (hAX hA)
  have hdisj_dp : Disjoint (paramDiff G X X_A X_B) (paramInter G X X_A X_B) :=
    Set.disjoint_left.mpr fun _ hD hI ↦ hD.1.2 hI.1.2
  have hXA : M.subFactorProd X_A x = M.subFactorProd (obsDiff G X X_A X_B) x *
      M.subFactorProd (obsInter G X X_A X_B ∩ X_A) x := by
    conv_lhs => rw [obs_eq_obsDiff_union_inter (G := G) hAX hpart]
    exact M.subFactorProd_union_of_disjoint hdisj_obs x
  rw [ruleOneCore_eq_params_union hAX, M.subFactorProd_union_of_disjoint hdisj_pa,
    ← paramDiff_union_paramInter G X X_A X_B, M.subFactorProd_union_of_disjoint hdisj_dp,
    hXA, moduleFourFactorProd, mul_assoc]

/-- When `X_A ⊆ X` and `X_A ∪ X_B = X`, `moduleFourFactorProd X X_A X_B` depends only on
coordinates in `ruleOneModule G X X_A`. -/
theorem moduleFourFactorProd_congr {X X_A X_B : Set V} (hAX : X_A ⊆ X) (hpart : X_A ∪ X_B = X)
    {x y : ∀ v, Ω v} (h : ∀ v ∈ ruleOneModule G X X_A, x v = y v) :
    M.moduleFourFactorProd X X_A X_B x = M.moduleFourFactorProd X X_A X_B y := by
  rw [M.moduleFourFactorProd_eq_subFactorProd_core hAX hpart,
    M.moduleFourFactorProd_eq_subFactorProd_core hAX hpart]; exact M.subFactorProd_core_congr hAX h

/-- When `X_A ⊆ X` and `X_A ∪ X_B = X`, `modulePosterior X X_A` equals `moduleFourFactorProd`
divided by `moduleNorm X X_A`. -/
theorem modulePosterior_eq_moduleFourFactorProd_div {X X_A X_B : Set V} (hAX : X_A ⊆ X)
    (hpart : X_A ∪ X_B = X) (x : ∀ v, Ω v) :
    M.modulePosterior X X_A x = M.moduleFourFactorProd X X_A X_B x / M.moduleNorm X X_A x := by
  rw [modulePosterior_def, M.moduleFourFactorProd_eq_subFactorProd_core hAX hpart]

/-- `condChildFactorProd X X_A X_B` equals the combined factor product over
`paramDiff G X X_B X_A ∪ obsDiff G X X_B X_A ∪ (obsInter G X X_A X_B ∩ X_B)`. -/
theorem condChildFactorProd_eq_subFactorProd (X X_A X_B : Set V) (x : ∀ v, Ω v) :
    M.condChildFactorProd X X_A X_B x = M.subFactorProd
      (paramDiff G X X_B X_A ∪ obsDiff G X X_B X_A ∪ (obsInter G X X_A X_B ∩ X_B)) x := by
  have hdisj1 : Disjoint (paramDiff G X X_B X_A ∪ obsDiff G X X_B X_A)
      (obsInter G X X_A X_B ∩ X_B) := by
    rw [← moduleDiff_eq_paramDiff_union_obsDiff]
    exact Set.disjoint_left.mpr fun _ hD hI ↦ hD.2 hI.1.1.1
  have hdisj2 : Disjoint (paramDiff G X X_B X_A) (obsDiff G X X_B X_A) :=
    Set.disjoint_left.mpr fun _ hp ho ↦ hp.2 ho.2
  rw [M.subFactorProd_union_of_disjoint hdisj1, M.subFactorProd_union_of_disjoint hdisj2,
    condChildFactorProd]

/-- When `X_B ⊆ X` and `X_A ∪ X_B = X`, `condChildNorm X X_A X_B` equals the marginalization of
`condChildFactorProd X X_A X_B` over `paramDiff G X X_B X_A`. -/
theorem condChildNorm_eq_marginalize_condChildFactorProd {X X_A X_B : Set V} (hBX : X_B ⊆ X)
    (hpart : X_A ∪ X_B = X) (x : ∀ v, Ω v) : M.condChildNorm X X_A X_B x =
      M.marginalize (paramDiff G X X_B X_A) (M.condChildFactorProd X X_A X_B) x := by
  rw [condChildNorm, moduleCondNorm_def, ruleOneParams_diff_paramInter_eq,
    ruleOneCore_diff_paramInter_eq hBX hpart]
  exact M.marginalize_congr_fun fun _ ↦ (M.condChildFactorProd_eq_subFactorProd X X_A X_B _).symm

/-- When `X_B ⊆ X` and `X_A ∪ X_B = X`, `condChildPosterior X X_A X_B` equals
`condChildFactorProd X X_A X_B` divided by `condChildNorm X X_A X_B`. -/
theorem condChildPosterior_eq_div {X X_A X_B : Set V} (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X)
    (x : ∀ v, Ω v) : M.condChildPosterior X X_A X_B x =
      M.condChildFactorProd X X_A X_B x / M.condChildNorm X X_A X_B x := by
  rw [condChildPosterior, moduleCondPosterior_def, condChildNorm,
    ruleOneCore_diff_paramInter_eq hBX hpart, M.condChildFactorProd_eq_subFactorProd]

/-- `condChildPosterior X X_A X_B` integrates to `1` over `paramDiff G X X_B X_A` whenever
`condChildNorm X X_A X_B x ≠ 0`. -/
theorem marginalize_condChildPosterior_eq_one {X X_A X_B : Set V} {x : ∀ v, Ω v}
    (hZ : M.condChildNorm X X_A X_B x ≠ 0) :
    M.marginalize (paramDiff G X X_B X_A) (M.condChildPosterior X X_A X_B) x = 1 :=
  ruleOneParams_diff_paramInter_eq G X X_A X_B ▸ M.marginalize_moduleCondPosterior_eq_one hZ

/-- When `moduleInter G X X_A X_B = ∅`, `twoModuleCutAB` coincides with `twoModuleCutUnordered`. -/
theorem twoModuleCutAB_eq_twoModuleCutUnordered_of_moduleInter_eq_empty {X X_A X_B : Set V}
    (hinter : moduleInter G X X_A X_B = ∅) (x : ∀ v, Ω v) :
    M.twoModuleCutAB X X_A X_B x = M.twoModuleCutUnordered X X_A X_B x := by
  simp [twoModuleCutAB, twoModuleCutUnordered, condChildPosterior, paramInter_def, hinter]

private lemma marginalize_union_paramCompl (hG : G.IsAcyclic) {X X_A X_B S : Set V}
    (hS : Disjoint S (paramCompl G X X_A X_B)) {g : (∀ v, Ω v) → ℝ} (hg_m : Measurable g)
    (hg_nn : ∀ z, 0 ≤ g z) (hg_i : ∀ {z₁ z₂ : ∀ v, Ω v}, (∀ v ∉ paramCompl G X X_A X_B, z₁ v = z₂ v)
      → g z₁ = g z₂) (x : ∀ v, Ω v) :
    M.marginalize (S ∪ paramCompl G X X_A X_B) (fun z ↦ M.complFactorProd X X_A X_B z * g z) x =
      M.marginalize S g x :=
  M.marginalize_union_of_marginalize_eq_one hS (M.subFactorProd_measurable _)
    (M.subFactorProd_nonneg _) hg_m hg_nn hg_i fun y ↦
      M.marginalize_complFactorProd_eq_one hG X X_A X_B (updateSlice S x y)

private lemma marginalize_compl_mul_eq_one (hG : G.IsAcyclic) {X X_A X_B : Set V}
    {f : (∀ v, Ω v) → ℝ} (hf_m : Measurable f) (hf_nn : ∀ z, 0 ≤ f z)
    (hf_c : ∀ {z₁ z₂ : ∀ v, Ω v}, (∀ v ∉ paramCompl G X X_A X_B, z₁ v = z₂ v) → f z₁ = f z₂)
    {x : ∀ v, Ω v} (hf_n : M.marginalize (paramDiff G X X_B X_A) f x = 1) : M.marginalize
      (Xᶜ \ ruleOneParams G X X_A) (fun z ↦ M.complFactorProd X X_A X_B z * f z) x = 1 := by
  rw [compl_obs_diff_ruleOneParams_eq G X X_A X_B, M.marginalize_union_paramCompl hG
    (S := paramDiff G X X_B X_A) (Set.disjoint_left.mpr fun _ hD hC ↦ hC.1 (.inr hD.1.1))
    hf_m hf_nn hf_c, hf_n]

private lemma marginalize_twoModuleCandidate_eq_one_slice (hG : G.IsAcyclic) {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) {f : (∀ v, Ω v) → ℝ} (hf_m : Measurable f) (hf_nn : ∀ z, 0 ≤ f z)
    (hf_c : ∀ {z₁ z₂ : ∀ v, Ω v}, (∀ v ∉ paramCompl G X X_A X_B, z₁ v = z₂ v) → f z₁ = f z₂)
    {x : ∀ v, Ω v} (hZA : M.moduleNorm X X_A x ≠ 0)
    (hf_n : ∀ y : (∀ v : ruleOneParams G X X_A, Ω v.1),
      M.marginalize (paramDiff G X X_B X_A) f (updateSlice (ruleOneParams G X X_A) x y) = 1) :
    M.marginalize Xᶜ (M.twoModuleCandidate X X_A X_B f) x = 1 := by
  rw [← show ruleOneParams G X X_A ∪ (Xᶜ \ ruleOneParams G X X_A) = Xᶜ from
      Set.union_comm _ _ ▸ Set.sdiff_union_of_subset (fun _ hp ↦ hp.2),
    show M.twoModuleCandidate X X_A X_B f = fun z ↦
      (M.complFactorProd X X_A X_B z * f z) * M.modulePosterior X X_A z from rfl,
    M.marginalize_union_of_marginalize_eq_one disjoint_sdiff_self_right
      (F := fun z ↦ M.complFactorProd X X_A X_B z * f z) ((M.subFactorProd_measurable _).mul hf_m)
      (fun z ↦ mul_nonneg (M.subFactorProd_nonneg _ z) (hf_nn z))
      (M.modulePosterior_measurable X X_A) (M.modulePosterior_nonneg X X_A)
      (M.modulePosterior_congr_compl_params hAX)
      (fun y ↦ M.marginalize_compl_mul_eq_one hG hf_m hf_nn hf_c (hf_n y)),
    M.marginalize_modulePosterior_eq_one hZA]

/-- On an acyclic digraph `G`, if `X_A ⊆ X`, `f` is measurable, nonnegative, invariant under
`paramCompl G X X_A X_B`, and normalized to `1` over `paramDiff G X X_B X_A`, and
`M.moduleNorm X X_A x ≠ 0`, then `twoModuleCandidate X X_A X_B f` integrates to `1` over `Xᶜ`. -/
theorem marginalize_twoModuleCandidate_eq_one (hG : G.IsAcyclic) {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) {f : (∀ v, Ω v) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ z, 0 ≤ f z)
    (hf_compl : ∀ {z₁ z₂ : ∀ v, Ω v}, (∀ v ∉ paramCompl G X X_A X_B, z₁ v = z₂ v) → f z₁ = f z₂)
    (hf_norm : ∀ z, M.marginalize (paramDiff G X X_B X_A) f z = 1) {x : ∀ v, Ω v}
    (hZA : M.moduleNorm X X_A x ≠ 0) : M.marginalize Xᶜ (M.twoModuleCandidate X X_A X_B f) x = 1 :=
  M.marginalize_twoModuleCandidate_eq_one_slice hG hAX hf_meas hf_nonneg hf_compl hZA fun _ ↦
    hf_norm _

-- 2. Rule 3 pruning invariance, condDensity bridges, & within-module cut
private lemma subFactorProd_core_eq_of_factor_eq {H : Digraph V} {X X_A : Set V}
    (M' : DAGMarkovModel H Ω) (hfac : ∀ v ∈ ruleOneCore G X X_A, M'.factor v = M.factor v)
    (z : ∀ v, Ω v) :
    M'.subFactorProd (ruleOneCore G X X_A) z = M.subFactorProd (ruleOneCore G X X_A) z := by
  classical
  rw [subFactorProd_def, subFactorProd_def]
  exact Finset.prod_congr rfl fun v hv ↦ congrFun (hfac v (Set.mem_toFinset.mp hv)) z

private lemma marginalize_core_eq_moduleNorm {H : Digraph V} {X X_A : Set V}
    (M' : DAGMarkovModel H Ω) (hμ : M'.μ = M.μ)
    (hfac : ∀ v ∈ ruleOneCore G X X_A, M'.factor v = M.factor v) (x : ∀ v, Ω v) :
    M'.marginalize (ruleOneParams G X X_A) (M'.subFactorProd (ruleOneCore G X X_A)) x =
      M.moduleNorm X X_A x := by
  rw [moduleNorm_def, marginalize_def, marginalize_def,
    show M'.sliceMeasure (ruleOneParams G X X_A) = M.sliceMeasure (ruleOneParams G X X_A) from
      congrArg (@Measure.pi _ _ (Fintype.ofFinite _) _) (funext fun v ↦ congrFun hμ v.1)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ M.subFactorProd_core_eq_of_factor_eq M' hfac _)

/-- Invariance of the module normalizing integral `moduleNorm X X_A` when passing to a Markov
model on `cutSubgraph G (ruleOneModule G X X_A)ᶜ` sharing reference measures and core factors. -/
theorem moduleNorm_cutSubgraph_eq {X X_A : Set V} (hAX : X_A ⊆ X)
    (M' : DAGMarkovModel (cutSubgraph G (ruleOneModule G X X_A)ᶜ) Ω)
    (hμ : M'.μ = M.μ) (hfac : ∀ v ∈ ruleOneCore G X X_A, M'.factor v = M.factor v) :
    M'.moduleNorm X X_A = M.moduleNorm X X_A := by
  ext x; rw [moduleNorm_def,
    show ruleOneParams (cutSubgraph G (ruleOneModule G X X_A)ᶜ) X X_A = ruleOneParams G X X_A by
      rw [ruleOneParams_def, ruleOneParams_def, ruleOneModule_cutSubgraph_eq hAX],
    ruleOneCore_cutSubgraph_eq hAX]
  exact M.marginalize_core_eq_moduleNorm M' hμ hfac x

/-- Invariance of the module posterior density `modulePosterior X X_A` when passing to a Markov
model on `cutSubgraph G (ruleOneModule G X X_A)ᶜ` sharing reference measures and core factors. -/
theorem modulePosterior_cutSubgraph_eq {X X_A : Set V} (hAX : X_A ⊆ X)
    (M' : DAGMarkovModel (cutSubgraph G (ruleOneModule G X X_A)ᶜ) Ω) (hμ : M'.μ = M.μ)
    (hfac : ∀ v ∈ ruleOneCore G X X_A, M'.factor v = M.factor v) :
    M'.modulePosterior X X_A = M.modulePosterior X X_A := by
  ext x; rw [modulePosterior_def, modulePosterior_def, ruleOneCore_cutSubgraph_eq hAX,
    M.subFactorProd_core_eq_of_factor_eq M' hfac x,
    congrFun (M.moduleNorm_cutSubgraph_eq hAX M' hμ hfac) x]

private lemma condDensity_subdigraph_eq_modulePosterior {H : Digraph V} (hHG : H ≤ G)
    (hG : G.IsAcyclic) {X X_A Ψ_mod : Set V} (hAX : X_A ⊆ X)
    (hP : Ψ_mod ∩ Xᶜ = ruleOneParams G X X_A) (hX_sub : ruleOneObs G X X_A ⊆ Ψ_mod ∩ X)
    (hdisj : Disjoint (ruleOneCore G X X_A) (H.ancestorSet ((Ψ_mod ∩ X) \ X_A)))
    (M' : DAGMarkovModel H Ω) (hμ : M'.μ = M.μ)
    (hfac : ∀ v ∈ ruleOneCore G X X_A, M'.factor v = M.factor v) {x : ∀ v, Ω v}
    (hden : M'.marginalDensity (Ψ_mod ∩ X) x ≠ 0) :
    M'.condDensity (Ψ_mod ∩ Xᶜ) (Ψ_mod ∩ X) x = M.modulePosterior X X_A x := by
  have hcore : (Ψ_mod ∩ Xᶜ) ∪ X_A = ruleOneCore G X X_A := by
    rw [hP, ← ruleOneCore_eq_params_union hAX]
  have hpa : dagParents H ((Ψ_mod ∩ Xᶜ) ∪ X_A) ⊆ (Ψ_mod ∩ X) \ X_A := by
    rw [hcore]; rintro u ⟨hu, v, hv, huv⟩
    have huG : u ∈ ruleOneObs G X X_A \ X_A :=
      dagParents_ruleOneCore_eq hAX ▸ ⟨hu, v, hv, hHG huv⟩
    exact ⟨hX_sub huG.1, huG.2⟩
  rw [M'.condDensity_eq_selfContainedFullPosterior (hG.anti hHG)
    ((subset_ruleOneObs hAX).trans hX_sub) hpa (hcore.symm ▸ hdisj) hden]
  change M'.subFactorProd ((Ψ_mod ∩ Xᶜ) ∪ X_A) x /
      M'.marginalize (Ψ_mod ∩ Xᶜ) (M'.subFactorProd ((Ψ_mod ∩ Xᶜ) ∪ X_A)) x =
    M.modulePosterior X X_A x
  rw [hcore, hP, M.subFactorProd_core_eq_of_factor_eq M' hfac x,
    M.marginalize_core_eq_moduleNorm M' hμ hfac x, ← modulePosterior_def]

/-- In a Markov model `M'` on `cutSubgraph G (ruleOneModule G X X_A)ᶜ` agreeing with `M` on `μ` and
`ruleOneCore G X X_A`, if `ruleOneCore G X X_A` has no directed paths in the cut subgraph into the
boundary covariates `ruleOneObs G X X_A \ X_A`, then the standard conditional density of
`ruleOneParams G X X_A` given `ruleOneObs G X X_A` equals `M.modulePosterior X X_A`. -/
theorem condDensity_ruleOneObs_cutSubgraph_eq_modulePosterior (hG : G.IsAcyclic) {X X_A : Set V}
    (hAX : X_A ⊆ X) (M' : DAGMarkovModel (cutSubgraph G (ruleOneModule G X X_A)ᶜ) Ω)
    (hμ : M'.μ = M.μ) (hfac : ∀ v ∈ ruleOneCore G X X_A, M'.factor v = M.factor v)
    (hdisj : Disjoint (ruleOneCore G X X_A)
      ((cutSubgraph G (ruleOneModule G X X_A)ᶜ).ancestorSet (ruleOneObs G X X_A \ X_A)))
    {x : ∀ v, Ω v} (hden : M'.marginalDensity (ruleOneObs G X X_A) x ≠ 0) :
    M'.condDensity (ruleOneParams G X X_A) (ruleOneObs G X X_A) x = M.modulePosterior X X_A x :=
  M.condDensity_subdigraph_eq_modulePosterior (cutSubgraph_le G _) hG
    (Ψ_mod := ruleOneModule G X X_A) hAX rfl subset_rfl hdisj M' hμ hfac hden

/-- In a Markov model `M'` on `cutSubgraph G (ruleOneModule G X X_A)ᶜ` agreeing with `M` on `μ` and
`ruleOneCore G X X_A`, if `ruleOneCore G X X_A` has no directed paths in the cut subgraph into
`ruleOneObs G X X_A \ X_A`, then the full-data conditional density
`M'.condDensity (ruleOneParams G X X_A) X` equals `M.modulePosterior X X_A`. -/
theorem condDensity_obs_cutSubgraph_eq_modulePosterior (hG : G.IsAcyclic) {X X_A : Set V}
    (hAX : X_A ⊆ X) (M' : DAGMarkovModel (cutSubgraph G (ruleOneModule G X X_A)ᶜ) Ω)
    (hμ : M'.μ = M.μ) (hfac : ∀ v ∈ ruleOneCore G X X_A, M'.factor v = M.factor v)
    (hdisj : Disjoint (ruleOneCore G X X_A)
      ((cutSubgraph G (ruleOneModule G X X_A)ᶜ).ancestorSet (ruleOneObs G X X_A \ X_A)))
    {x : ∀ v, Ω v} (hden : M'.marginalDensity X x ≠ 0) :
    M'.condDensity (ruleOneParams G X X_A) X x = M.modulePosterior X X_A x := by
  let Ψ_mod := ruleOneParams G X X_A ∪ X
  have hP : Ψ_mod ∩ Xᶜ = ruleOneParams G X X_A := by
    ext v; simp only [Ψ_mod, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
      mem_ruleOneParams_iff]; tauto
  have hO : Ψ_mod ∩ X = X := Set.union_inter_cancel_right
  have hfwd : ∀ {a b : V}, a ∈ ruleOneModule G X X_A →
      ReflTransGen (cutSubgraph G (ruleOneModule G X X_A)ᶜ).Adj a b → b ∈ ruleOneModule G X X_A :=
    fun ha hab ↦ by
      induction hab with
      | refl => exact ha
      | tail _ hxy ih => exact hxy.2.elim not_not.mp fun h ↦ (h.2 ih).elim
  have hdisjX : Disjoint (ruleOneCore G X X_A)
      ((cutSubgraph G (ruleOneModule G X X_A)ᶜ).ancestorSet (X \ X_A)) :=
    Set.disjoint_left.mpr fun u hu ⟨b, hb, hub⟩ ↦ Set.disjoint_left.mp hdisj hu
      ⟨b, ⟨⟨hfwd (ruleOneCore_subset_ruleOneModule hAX hu) hub, hb.1⟩, hb.2⟩, hub⟩
  simpa only [hP, hO] using M.condDensity_subdigraph_eq_modulePosterior (cutSubgraph_le G _) hG
    (Ψ_mod := Ψ_mod) hAX hP (hO.symm ▸ Set.inter_subset_right) (hO.symm ▸ hdisjX) M' hμ hfac
    (hO.symm ▸ hden)

/-- On the incoming-pruned surgical digraph `G.deleteInEdges (X \ X_A)`, for any Markov model `M'`
agreeing with `M` on `μ` and `ruleOneCore G X X_A`, the standard full-data posterior density
`M'.condDensity (ruleOneParams G X X_A) X` unconditionally equals `M.modulePosterior X X_A`. -/
theorem condDensity_deleteInEdges_eq_modulePosterior (hG : G.IsAcyclic) {X X_A : Set V}
    (hAX : X_A ⊆ X) (M' : DAGMarkovModel (G.deleteInEdges (X \ X_A)) Ω) (hμ : M'.μ = M.μ)
    (hfac : ∀ v ∈ ruleOneCore G X X_A, M'.factor v = M.factor v) {x : ∀ v, Ω v}
    (hden : M'.marginalDensity X x ≠ 0) :
    M'.condDensity (ruleOneParams G X X_A) X x = M.modulePosterior X X_A x := by
  let Ψ_mod := ruleOneParams G X X_A ∪ X
  have hP : Ψ_mod ∩ Xᶜ = ruleOneParams G X X_A := by
    ext v; simp only [Ψ_mod, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
      mem_ruleOneParams_iff]; tauto
  have hO : Ψ_mod ∩ X = X := Set.union_inter_cancel_right
  have hdisj : Disjoint (ruleOneCore G X X_A) ((G.deleteInEdges (X \ X_A)).ancestorSet (X \ X_A)) :=
    Set.disjoint_left.mpr fun u hu ⟨b, hb, hub⟩ ↦ by
      cases hub with
      | refl => exact hb.2 ((ruleOneCore_inter_eq hAX).subset ⟨hu, hb.1⟩)
      | tail _ hcb => exact ((Digraph.deleteInEdges_adj G (X \ X_A) _ b).mp hcb).1 hb
  simpa only [hP, hO] using M.condDensity_subdigraph_eq_modulePosterior (G.deleteInEdges_le _) hG
    (Ψ_mod := Ψ_mod) hAX hP (hO.symm ▸ Set.inter_subset_right) (hO.symm ▸ hdisj) M' hμ hfac
    (hO.symm ▸ hden)

/-- Multiplying `withinModuleCut X X_B Θ_fix` by `moduleCondNorm X X_B Θ_fix` recovers the core
factor product `M.subFactorProd (ruleOneCore G X X_B)` whenever `Θ_fix ⊆ ruleOneParams G X X_B`. -/
theorem withinModuleCut_mul_moduleCondNorm_eq {X X_B Θ_fix : Set V} (hBX : X_B ⊆ X)
    (hfix : Θ_fix ⊆ ruleOneParams G X X_B) {x : ∀ v, Ω v} (hZ : M.moduleCondNorm X X_B Θ_fix x ≠ 0)
    : M.withinModuleCut X X_B Θ_fix x * M.moduleCondNorm X X_B Θ_fix x =
      M.subFactorProd (ruleOneCore G X X_B) x := by
  rw [withinModuleCut, moduleCondPosterior_def, mul_right_comm, div_mul_cancel₀ _ hZ,
    ← M.subFactorProd_union_of_disjoint disjoint_sdiff_self_left, Set.sdiff_union_of_subset
      ((ruleOneCore_eq_params_union hBX).symm ▸ hfix.trans Set.subset_union_left)]

private lemma subFactorProd_fix_congr_unfix {X X_B Θ_fix : Set V}
    (hpa : Disjoint (dagParents G Θ_fix) (ruleOneParams G X X_B \ Θ_fix))
    {z₁ z₂ : ∀ v, Ω v} (hz : ∀ v ∉ ruleOneParams G X X_B \ Θ_fix, z₁ v = z₂ v) :
    M.subFactorProd Θ_fix z₁ = M.subFactorProd Θ_fix z₂ :=
  M.subFactorProd_congr (fun v hv ↦ hz v fun h ↦ h.2 hv)
    fun u hu ↦ hz u (Set.disjoint_left.mp hpa hu)

/-- Marginalizing `withinModuleCut X X_B Θ_fix` over the unfixed parameters
`ruleOneParams G X X_B \ Θ_fix` recovers the prior factor product `M.subFactorProd Θ_fix`. -/
theorem marginalize_withinModuleCut_unfix_eq_prior {X X_B Θ_fix : Set V}
    (hpa : Disjoint (dagParents G Θ_fix) (ruleOneParams G X X_B \ Θ_fix)) {x : ∀ v, Ω v}
    (hZ : M.moduleCondNorm X X_B Θ_fix x ≠ 0) :
    M.marginalize (ruleOneParams G X X_B \ Θ_fix) (M.withinModuleCut X X_B Θ_fix) x =
      M.subFactorProd Θ_fix x := by
  rw [show M.withinModuleCut X X_B Θ_fix = fun z ↦
      M.moduleCondPosterior X X_B Θ_fix z * M.subFactorProd Θ_fix z from rfl,
    M.marginalize_mul_right (M.subFactorProd_fix_congr_unfix hpa),
    M.marginalize_moduleCondPosterior_eq_one hZ, one_mul]

/-- On an acyclic digraph `G`, `withinModuleCut X X_B Θ_fix` integrates to `1` over all module
parameters `ruleOneParams G X X_B` when `Θ_fix` has no parents in `ruleOneParams G X X_B \ Θ_fix`.
-/
theorem marginalize_withinModuleCut_eq_one (hG : G.IsAcyclic) {X X_B Θ_fix : Set V}
    (hfix : Θ_fix ⊆ ruleOneParams G X X_B)
    (hpa : Disjoint (dagParents G Θ_fix) (ruleOneParams G X X_B \ Θ_fix)) {x : ∀ v, Ω v}
    (hZ : ∀ y : (∀ v : Θ_fix, Ω v.1), M.moduleCondNorm X X_B Θ_fix (updateSlice Θ_fix x y) ≠ 0) :
    M.marginalize (ruleOneParams G X X_B) (M.withinModuleCut X X_B Θ_fix) x = 1 := by
  rw [← show Θ_fix ∪ (ruleOneParams G X X_B \ Θ_fix) = ruleOneParams G X X_B from
      Set.union_comm _ _ ▸ Set.sdiff_union_of_subset hfix,
    show M.withinModuleCut X X_B Θ_fix = fun z ↦
      M.moduleCondPosterior X X_B Θ_fix z * M.subFactorProd Θ_fix z from rfl,
    M.marginalize_union_of_marginalize_eq_one disjoint_sdiff_self_right
      (M.moduleCondPosterior_measurable X X_B Θ_fix) (M.moduleCondPosterior_nonneg X X_B Θ_fix)
      (M.subFactorProd_measurable Θ_fix) (M.subFactorProd_nonneg Θ_fix)
      (M.subFactorProd_fix_congr_unfix hpa)
      (fun y ↦ M.marginalize_moduleCondPosterior_eq_one (hZ y)),
    M.marginalize_subFactorProd_eq_one hG Θ_fix x]

-- 3. Partitioned two-module posteriors, Lemma 2, & Rule 4
/-- When `X_B ⊆ X`, `condChildPosterior X X_A X_B` depends only on coordinates in
`paramDiff G X X_B X_A ∪ paramInter G X X_A X_B ∪ obsDiff G X X_B X_A ∪ obsInter G X X_A X_B`. -/
theorem condChildPosterior_congr {X X_A X_B : Set V} (hBX : X_B ⊆ X) {x y : ∀ v, Ω v}
    (h : ∀ v ∈ paramDiff G X X_B X_A ∪ paramInter G X X_A X_B ∪
        obsDiff G X X_B X_A ∪ obsInter G X X_A X_B, x v = y v) :
    M.condChildPosterior X X_A X_B x = M.condChildPosterior X X_A X_B y :=
  M.moduleCondPosterior_congr hBX fun v hv ↦ h v (by
    rw [← moduleDiff_union_moduleInter G X X_B X_A, moduleDiff_eq_paramDiff_union_obsDiff,
      moduleInter_comm, moduleInter_eq_paramInter_union_obsInter] at hv
    simp only [Set.mem_union] at hv ⊢; tauto)

private lemma condChildPosterior_congr_paramCompl {X X_A X_B : Set V} (hBX : X_B ⊆ X)
    {z₁ z₂ : ∀ v, Ω v} (hz : ∀ v ∉ paramCompl G X X_A X_B, z₁ v = z₂ v) :
    M.condChildPosterior X X_A X_B z₁ = M.condChildPosterior X X_A X_B z₂ :=
  M.moduleCondPosterior_congr hBX fun v hvB ↦ hz v fun hC ↦ hC.1 (.inr hvB)

/-- Marginalizing `twoModuleCutAB X X_A X_B` over all parameters outside `ruleOneParams G X X_A`
recovers the parent-module posterior `modulePosterior X X_A`. -/
theorem marginalize_twoModuleCutAB_compl_eq_modulePosterior (hG : G.IsAcyclic) {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) {x : ∀ v, Ω v} (hZ : M.condChildNorm X X_A X_B x ≠ 0) :
    M.marginalize (Xᶜ \ ruleOneParams G X X_A) (M.twoModuleCutAB X X_A X_B) x =
      M.modulePosterior X X_A x := by
  rw [show M.twoModuleCutAB X X_A X_B = fun z ↦ (M.complFactorProd X X_A X_B z *
      M.condChildPosterior X X_A X_B z) * M.modulePosterior X X_A z from rfl,
    M.marginalize_mul_right (M.modulePosterior_congr_compl_params hAX),
    M.marginalize_compl_mul_eq_one hG (f := M.condChildPosterior X X_A X_B)
      (M.moduleCondPosterior_measurable X X_B _) (M.moduleCondPosterior_nonneg X X_B _)
      (M.condChildPosterior_congr_paramCompl hBX) (M.marginalize_condChildPosterior_eq_one hZ),
    one_mul]

/-- On an acyclic digraph `G`, `twoModuleCutAB X X_A X_B` integrates to `1` over the full parameter
set `Xᶜ` whenever `moduleNorm X X_A` and every slice of `condChildNorm X X_A X_B` are nonzero. -/
theorem marginalize_twoModuleCutAB_eq_one (hG : G.IsAcyclic) {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) {x : ∀ v, Ω v} (hZA : M.moduleNorm X X_A x ≠ 0)
    (hZBA : ∀ y : (∀ v : ruleOneParams G X X_A, Ω v.1),
      M.condChildNorm X X_A X_B (updateSlice (ruleOneParams G X X_A) x y) ≠ 0) :
    M.marginalize Xᶜ (M.twoModuleCutAB X X_A X_B) x = 1 :=
  M.marginalize_twoModuleCandidate_eq_one_slice hG hAX (M.moduleCondPosterior_measurable X X_B _)
    (M.moduleCondPosterior_nonneg X X_B _) (M.condChildPosterior_congr_paramCompl hBX) hZA fun y ↦
    M.marginalize_condChildPosterior_eq_one (hZBA y)

section Partitioned
variable {X X_A X_B : Set V} (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X)
  (hdisj : Disjoint X_A X_B)
include hAX hBX hpart hdisj

/-- When `X_A` and `X_B` partition `X`, `condChildFactorProd X X_A X_B` depends only on
`paramDiff G X X_B X_A ∪ paramInter G X X_A X_B ∪ obsDiff G X X_B X_A ∪ obsInter G X X_A X_B`. -/
theorem condChildFactorProd_congr {x y : ∀ v, Ω v}
    (h : ∀ v ∈ paramDiff G X X_B X_A ∪ paramInter G X X_A X_B ∪
        obsDiff G X X_B X_A ∪ obsInter G X X_A X_B, x v = y v) :
    M.condChildFactorProd X X_A X_B x = M.condChildFactorProd X X_A X_B y := by
  rw [M.condChildFactorProd_eq_subFactorProd, M.condChildFactorProd_eq_subFactorProd]
  refine M.subFactorProd_congr (fun v hv ↦ ?_) (fun u hu ↦ ?_)
  · rcases hv with (h1 | h1) | ⟨h1, _⟩
    exacts [h v (.inl (.inl (.inl h1))), h v (.inl (.inr h1)), h v (.inr h1)]
  · rcases dagParents_condModuleB_subset hAX hBX hpart hdisj hu with h1 | ⟨h1, _⟩
    exacts [h u (.inl (.inl (.inr h1))), h u (.inr h1)]

/-- When `X_A` and `X_B` partition `X`, `condChildNorm X X_A X_B` depends only on coordinates in
`paramInter G X X_A X_B ∪ obsDiff G X X_B X_A ∪ obsInter G X X_A X_B`. -/
theorem condChildNorm_congr {x y : ∀ v, Ω v}
    (h : ∀ v ∈ paramInter G X X_A X_B ∪ obsDiff G X X_B X_A ∪ obsInter G X X_A X_B, x v = y v) :
    M.condChildNorm X X_A X_B x = M.condChildNorm X X_A X_B y := by
  rw [M.condChildNorm_eq_marginalize_condChildFactorProd hBX hpart,
    M.condChildNorm_eq_marginalize_condChildFactorProd hBX hpart, marginalize_def, marginalize_def]
  refine integral_congr_ae (ae_of_all _ fun u ↦
    M.condChildFactorProd_congr hAX hBX hpart hdisj fun v hv ↦ ?_)
  by_cases hvD : v ∈ paramDiff G X X_B X_A
  · simp [hvD]
  · rw [updateSlice_of_notMem hvD, updateSlice_of_notMem hvD]
    rcases hv with ((h1 | h1) | h1) | h1
    exacts [(hvD h1).elim, h v (.inl (.inl h1)), h v (.inl (.inr h1)), h v (.inr h1)]

/-- When `X_A` and `X_B` partition `X`, `M.jointDensity` factorizes into `complFactorProd`,
`condChildFactorProd X X_A X_B`, and `moduleFourFactorProd X X_A X_B`. -/
theorem jointDensity_eq_compl_mul_condChild_mul_moduleFour (x : ∀ v, Ω v) :
    M.jointDensity x = M.complFactorProd X X_A X_B x * M.condChildFactorProd X X_A X_B x *
      M.moduleFourFactorProd X X_A X_B x := by
  rw [jointDensity_def, ← show paramCompl G X X_A X_B ∪ moduleUnion G X X_A X_B = Set.univ by
      rw [← moduleCompl_eq_paramCompl hpart, moduleCompl_def, Set.compl_union_self],
    M.subFactorProd_union_of_disjoint (by
      rw [← moduleCompl_eq_paramCompl hpart, moduleCompl_def]; exact disjoint_compl_left),
    ← condChildSet_union_core_eq_moduleUnion hAX hBX hpart,
    M.subFactorProd_union_of_disjoint (disjoint_condChildSet_core hAX hBX hpart hdisj),
    ← complFactorProd, ← M.condChildFactorProd_eq_subFactorProd,
    ← M.moduleFourFactorProd_eq_subFactorProd_core hAX hpart, mul_assoc]

/-- Symmetric two-module factorization of `M.jointDensity` ordering `X_B` before `X_A`. -/
theorem jointDensity_eq_compl_mul_condChild_mul_moduleFour_symm (x : ∀ v, Ω v) :
    M.jointDensity x = M.complFactorProd X X_A X_B x * M.condChildFactorProd X X_B X_A x *
      M.moduleFourFactorProd X X_B X_A x :=
  M.complFactorProd_comm X X_A X_B x ▸ M.jointDensity_eq_compl_mul_condChild_mul_moduleFour
    hBX hAX (Set.union_comm X_A X_B ▸ hpart) hdisj.symm x

/-- On an acyclic digraph `G`, the marginal density on `moduleUnion G X X_A X_B` equals the product
of `condChildFactorProd X X_A X_B` and `moduleFourFactorProd X X_A X_B`. -/
theorem marginalDensity_moduleUnion (hG : G.IsAcyclic) (x : ∀ v, Ω v) :
    M.marginalDensity (moduleUnion G X X_A X_B) x =
      M.condChildFactorProd X X_A X_B x * M.moduleFourFactorProd X X_A X_B x := by
  rw [M.marginalDensity_of_isAncestralSet hG (isAncestralSet_moduleUnion hAX hBX hpart),
    ← condChildSet_union_core_eq_moduleUnion hAX hBX hpart,
    M.subFactorProd_union_of_disjoint (disjoint_condChildSet_core hAX hBX hpart hdisj),
    ← M.condChildFactorProd_eq_subFactorProd,
    ← M.moduleFourFactorProd_eq_subFactorProd_core hAX hpart]

/-- On an acyclic digraph `G`, the marginal density on `ruleOneParams G X X_A ∪ X` equals
`condChildNorm X X_A X_B` times `moduleFourFactorProd X X_A X_B`. -/
theorem marginalDensity_ruleOneParams_union_obs (hG : G.IsAcyclic) (x : ∀ v, Ω v) :
    M.marginalDensity (ruleOneParams G X X_A ∪ X) x =
      M.condChildNorm X X_A X_B x * M.moduleFourFactorProd X X_A X_B x := by
  rw [marginalDensity_def, show (ruleOneParams G X X_A ∪ X)ᶜ =
        paramDiff G X X_B X_A ∪ paramCompl G X X_A X_B by
      rw [Set.compl_union, Set.inter_comm, ← Set.sdiff_eq, compl_obs_diff_ruleOneParams_eq],
    M.marginalize_congr_fun (g := fun z ↦ M.complFactorProd X X_A X_B z *
        M.condChildFactorProd X X_A X_B z * M.moduleFourFactorProd X X_A X_B z)
      (fun _ ↦ M.jointDensity_eq_compl_mul_condChild_mul_moduleFour hAX hBX hpart hdisj _),
    M.marginalize_mul_right (S := paramDiff G X X_B X_A ∪ paramCompl G X X_A X_B)
      (fun hz ↦ M.moduleFourFactorProd_congr hAX hpart fun v hvA ↦ hz v fun h ↦
        h.elim (fun hvD ↦ hvD.1.2 hvA) fun hvC ↦ hvC.1 (.inl hvA)),
    M.marginalize_union_paramCompl hG (S := paramDiff G X X_B X_A)
      (Set.disjoint_left.mpr fun _ hD hC ↦ hC.1 (.inr hD.1.1))
      ((funext (M.condChildFactorProd_eq_subFactorProd X X_A X_B)) ▸ M.subFactorProd_measurable _)
      (fun z ↦ (M.condChildFactorProd_eq_subFactorProd X X_A X_B z).symm ▸
        M.subFactorProd_nonneg _ z)
      (fun hz ↦ M.condChildFactorProd_congr hAX hBX hpart hdisj fun v hv ↦ hz v fun hC ↦ by
        rcases hv with ((h | h) | h) | h
        exacts [hC.1 (.inr h.1.1), hC.1 (.inl h.1.1), hC.1 (.inr h.1.1), hC.1 (.inl h.1.1)]),
    ← M.condChildNorm_eq_marginalize_condChildFactorProd hBX hpart]

/-- Exact standard full-posterior factorization ordering `X_A` first: whenever `X_A` and `X_B`
partition `X` on an acyclic digraph `G` and `condChildNorm X X_A X_B x ≠ 0`, `M.condDensity Xᶜ X`
equals `complFactorProd * condChildPosterior X X_A X_B * M.condDensity (ruleOneParams G X X_A) X`.
-/
theorem condDensity_params_eq_twoModule_standard (hG : G.IsAcyclic) {x : ∀ v, Ω v}
    (hZ : M.condChildNorm X X_A X_B x ≠ 0) :
    M.condDensity Xᶜ X x = M.complFactorProd X X_A X_B x * M.condChildPosterior X X_A X_B x *
      M.condDensity (ruleOneParams G X X_A) X x := by
  rw [M.condDensity_compl_self, M.condDensity_def,
    M.jointDensity_eq_compl_mul_condChild_mul_moduleFour hAX hBX hpart hdisj,
    M.marginalDensity_ruleOneParams_union_obs hAX hBX hpart hdisj hG,
    M.condChildPosterior_eq_div hBX hpart]
  by_cases hpX : M.marginalDensity X x = 0 <;> [simp [hpX]; field_simp [hZ, hpX]]

/-- Symmetric standard full-posterior factorization ordering `X_B` before `X_A`. -/
theorem condDensity_params_eq_twoModule_standard_symm (hG : G.IsAcyclic) {x : ∀ v, Ω v}
    (hZ : M.condChildNorm X X_B X_A x ≠ 0) :
    M.condDensity Xᶜ X x = M.complFactorProd X X_A X_B x * M.condChildPosterior X X_B X_A x *
      M.condDensity (ruleOneParams G X X_B) X x :=
  M.complFactorProd_comm X X_A X_B x ▸ M.condDensity_params_eq_twoModule_standard
    hBX hAX (Set.union_comm X_A X_B ▸ hpart) hdisj.symm hG hZ

/-- On an acyclic digraph `G`, when `X_A` and `X_B` partition `X` with empty module overlap
`moduleInter G X X_A X_B = ∅`, the observable marginal density `M.marginalDensity X` factors as
`M.moduleNorm X X_B * M.moduleNorm X X_A`. -/
theorem marginalDensity_obs_eq_moduleNorm_mul_of_moduleInter_eq_empty (hG : G.IsAcyclic)
    (hinter : moduleInter G X X_A X_B = ∅) (x : ∀ v, Ω v) :
    M.marginalDensity X x = M.moduleNorm X X_B x * M.moduleNorm X X_A x := by
  have hB_m := M.subFactorProd_measurable (ruleOneCore G X X_B)
  have hA_m := M.subFactorProd_measurable (ruleOneCore G X X_A)
  have hB_nn := M.subFactorProd_nonneg (ruleOneCore G X X_B)
  have hA_nn := M.subFactorProd_nonneg (ruleOneCore G X X_A)
  have hmB : Measurable fun y ↦ M.subFactorProd (ruleOneCore G X X_B) (updateSlice _ x y) :=
    hB_m.comp (measurable_updateSlice (ruleOneParams G X X_B) x)
  have hmA : Measurable fun z ↦ M.subFactorProd (ruleOneCore G X X_A) (updateSlice _ x z) :=
    hA_m.comp (measurable_updateSlice (ruleOneParams G X X_A) x)
  rw [marginalDensity_def, show Xᶜ = (ruleOneParams G X X_B ∪ ruleOneParams G X X_A) ∪
        paramCompl G X X_A X_B by ext u; simp only [Set.mem_compl_iff, Set.mem_union,
          mem_ruleOneParams_iff, mem_paramCompl_iff, mem_moduleCompl_iff]; tauto,
    M.marginalize_congr_fun (g := fun z ↦ M.complFactorProd X X_A X_B z *
        (M.subFactorProd (ruleOneCore G X X_B) z * M.subFactorProd (ruleOneCore G X X_A) z))
      (fun _ ↦ by rw [M.jointDensity_eq_compl_mul_condChild_mul_moduleFour hAX hBX hpart hdisj,
        M.condChildFactorProd_eq_subFactorProd, ← ruleOneCore_diff_paramInter_eq hBX hpart,
        paramInter_def, hinter, Set.empty_inter, Set.sdiff_empty,
        M.moduleFourFactorProd_eq_subFactorProd_core hAX hpart, mul_assoc]),
    M.marginalize_union_paramCompl hG (S := ruleOneParams G X X_B ∪ ruleOneParams G X X_A)
      (Set.disjoint_left.mpr fun _ hu hC ↦ hC.1 (hu.elim (fun h ↦ .inr h.1) (fun h ↦ .inl h.1)))
      (g := fun z ↦ M.subFactorProd (ruleOneCore G X X_B) z *
        M.subFactorProd (ruleOneCore G X X_A) z)
      (hB_m.mul hA_m) (fun z ↦ mul_nonneg (hB_nn z) (hA_nn z)) (fun hz ↦ congrArg₂ (· * ·)
        (M.subFactorProd_core_congr hBX fun v hv ↦ hz v fun hC ↦ hC.1 (.inr hv))
        (M.subFactorProd_core_congr hAX fun v hv ↦ hz v fun hC ↦ hC.1 (.inl hv))),
    marginalize_def, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ mul_nonneg (hB_nn _) (hA_nn _))
      ((hB_m.mul hA_m).comp (measurable_updateSlice _ x)).aestronglyMeasurable,
    M.lintegral_updateSlice_union (S := ruleOneParams G X X_B) (T := ruleOneParams G X X_A)
      (Set.disjoint_left.mpr fun u hB hA ↦ Set.eq_empty_iff_forall_notMem.mp hinter u ⟨hA.1, hB.1⟩)
      (F := fun z ↦ ENNReal.ofReal (M.subFactorProd (ruleOneCore G X X_B) z *
        M.subFactorProd (ruleOneCore G X X_A) z)) (hB_m.mul hA_m).ennreal_ofReal x]
  have hpt (y : ∀ v : ruleOneParams G X X_B, Ω v.1) (z : ∀ v : ruleOneParams G X X_A, Ω v.1) :
      ENNReal.ofReal (M.subFactorProd (ruleOneCore G X X_B) (updateSlice _ (updateSlice _ x y) z) *
        M.subFactorProd (ruleOneCore G X X_A) (updateSlice _ (updateSlice _ x y) z)) =
      ENNReal.ofReal (M.subFactorProd (ruleOneCore G X X_B) (updateSlice _ x y)) *
        ENNReal.ofReal (M.subFactorProd (ruleOneCore G X X_A) (updateSlice _ x z)) := by
    rw [M.subFactorProd_core_congr hBX (z₂ := updateSlice _ x y) fun v hvB ↦
          updateSlice_of_notMem fun (hA : v ∈ ruleOneParams G X X_A) ↦
            Set.eq_empty_iff_forall_notMem.mp hinter v ⟨hA.1, hvB⟩,
      M.subFactorProd_core_congr hAX (z₂ := updateSlice _ x z) fun v hvA ↦ by
        have hnotB : v ∉ ruleOneParams G X X_B := fun hB ↦
          Set.eq_empty_iff_forall_notMem.mp hinter v ⟨hvA, hB.1⟩
        by_cases hvA' : v ∈ ruleOneParams G X X_A <;> simp [hvA', hnotB],
      ENNReal.ofReal_mul (hB_nn _)]
  simp_rw [hpt, lintegral_const_mul _ hmA.ennreal_ofReal]
  rw [lintegral_mul_const _ hmB.ennreal_ofReal, ENNReal.toReal_mul,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hB_nn _) hmB.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hA_nn _) hmA.aestronglyMeasurable,
    ← marginalize_def, ← marginalize_def, ← moduleNorm_def, ← moduleNorm_def]

/-- When `X_A` and `X_B` partition `X` on an acyclic digraph `G` with empty module overlap
`moduleInter G X X_A X_B = ∅`, the unordered cut density `twoModuleCutUnordered` equals the
standard full-parameter Bayesian posterior `M.condDensity Xᶜ X`. -/
theorem twoModuleCutUnordered_eq_condDensity_of_moduleInter_eq_empty (hG : G.IsAcyclic)
    (hinter : moduleInter G X X_A X_B = ∅) (x : ∀ v, Ω v) :
    M.twoModuleCutUnordered X X_A X_B x = M.condDensity Xᶜ X x := by
  have hZB : M.condChildNorm X X_A X_B x = M.moduleNorm X X_B x := by
    simp [condChildNorm, moduleCondNorm_def, moduleNorm_def, paramInter_def, hinter]
  rw [← M.twoModuleCutAB_eq_twoModuleCutUnordered_of_moduleInter_eq_empty hinter,
    twoModuleCutAB, M.condChildPosterior_eq_div hBX hpart,
    M.modulePosterior_eq_moduleFourFactorProd_div hAX hpart, condDensity_compl_self,
    M.jointDensity_eq_compl_mul_condChild_mul_moduleFour hAX hBX hpart hdisj,
    M.marginalDensity_obs_eq_moduleNorm_mul_of_moduleInter_eq_empty hAX hBX hpart hdisj hG hinter,
    hZB]; ring
end Partitioned

-- 4. Positivity under bounded observable factors & Theorem 2 KL optimality
/-- Strictly positive local density factors imply strict positivity of `M.subFactorProd S`. -/
theorem subFactorProd_pos (hpos : ∀ v z, 0 < M.factor v z) (S : Set V) (x : ∀ v, Ω v) :
    0 < M.subFactorProd S x := by
  classical rw [subFactorProd_def]; exact Finset.prod_pos fun v _ ↦ hpos v x

/-- On an acyclic digraph `G`, every product reference measure `M.sliceMeasure S` is nonzero. -/
theorem sliceMeasure_ne_zero (hG : G.IsAcyclic) (S : Set V) (x : ∀ v, Ω v) :
    M.sliceMeasure S ≠ 0 := fun h0 ↦ by
  have h1 := M.lintegral_subFactorProd_eq_one hG S x; simp [h0] at h1

/-- On an acyclic digraph `G`, any strictly positive slice-integrable function has strictly
positive `M.marginalize S` integral. -/
theorem marginalize_pos_of_pos (hG : G.IsAcyclic) {S : Set V} {g : (∀ v, Ω v) → ℝ} {x : ∀ v, Ω v}
    (hg_pos : ∀ y : (∀ v : S, Ω v.1), 0 < g (updateSlice S x y))
    (hg_int : Integrable (fun y : (∀ v : S, Ω v.1) ↦ g (updateSlice S x y)) (M.sliceMeasure S)) :
    0 < M.marginalize S g x := by
  rw [marginalize_def, integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y ↦ (hg_pos y).le)
    hg_int, show Function.support (fun y : (∀ v : S, Ω v.1) ↦ g (updateSlice S x y)) = Set.univ by
      ext y; simp [(hg_pos y).ne'], pos_iff_ne_zero]
  exact mt Measure.measure_univ_eq_zero.mp (M.sliceMeasure_ne_zero hG S x)

private lemma marginalize_subFactorProd_pos_of_diff_subset (hG : G.IsAcyclic)
    (hpos : ∀ v z, 0 < M.factor v z) {X : Set V} (hbdd : ∀ v ∈ X, ∃ C : ℝ, ∀ z, M.factor v z ≤ C)
    {S W : Set V} (hSW : S ⊆ W) (hWS : W \ S ⊆ X) (x : ∀ v, Ω v) :
    0 < M.marginalize S (M.subFactorProd W) x := by
  classical
  let B : V → ℝ := fun v ↦ if hv : v ∈ X then (hbdd v hv).choose else 0
  have hB : ∀ v ∈ W \ S, ∀ z, M.factor v z ≤ B v := fun v hv z ↦ by
    simp only [B, hWS hv, ↓reduceDIte]; exact (hbdd v (hWS hv)).choose_spec z
  let K₀ : ℝ := ∏ v ∈ (W \ S).toFinset, B v
  have hle (z : ∀ v, Ω v) : M.subFactorProd W z ≤ K₀ * M.subFactorProd S z := by
    rw [show W = S ∪ (W \ S) from (Set.union_sdiff_cancel hSW).symm,
      M.subFactorProd_union_of_disjoint disjoint_sdiff_self_right, mul_comm K₀]
    refine mul_le_mul_of_nonneg_left ?_ (M.subFactorProd_nonneg S z)
    rw [subFactorProd_def]; dsimp [K₀]
    convert Finset.prod_le_prod₀ (fun v _ ↦ M.factor_nonneg v z)
      fun v hv ↦ hB v (Set.mem_toFinset.mp hv) z
  refine M.marginalize_pos_of_pos hG (fun _ ↦ M.subFactorProd_pos hpos W _) ?_
  exact ((M.integrable_subFactorProd hG S x).const_mul K₀).mono'
    ((M.subFactorProd_measurable W).comp (measurable_updateSlice S x)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ (Real.norm_of_nonneg (M.subFactorProd_nonneg W _)).trans_le (hle _))

/-- Whenever local density factors are strictly positive and every observable factor (`v ∈ X`) is
bounded above, `marginalDensity X`, `moduleNorm X X_A`, and all parameter slices of
`condChildNorm X X_A X_B` are automatically nonzero, and `twoModuleCutAB` integrates to `1`. -/
theorem norms_ne_zero_of_bounded_obs_factors (hG : G.IsAcyclic) {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hpos : ∀ v z, 0 < M.factor v z)
    (hbdd : ∀ v ∈ X, ∃ C : ℝ, ∀ z, M.factor v z ≤ C) (x : ∀ v, Ω v) :
    M.marginalDensity X x ≠ 0 ∧ M.moduleNorm X X_A x ≠ 0 ∧
      (∀ y : (∀ v : ruleOneParams G X X_A, Ω v.1),
        M.condChildNorm X X_A X_B (updateSlice (ruleOneParams G X X_A) x y) ≠ 0) ∧
      M.marginalize Xᶜ (M.twoModuleCutAB X X_A X_B) x = 1 := by
  have hpX : M.marginalDensity X x ≠ 0 :=
    (M.marginalize_subFactorProd_pos_of_diff_subset hG hpos hbdd (S := Xᶜ) (W := Set.univ)
      (Set.subset_univ _) (fun _ h ↦ not_not.mp h.2) x).ne'
  have hZA : M.moduleNorm X X_A x ≠ 0 :=
    (M.marginalize_subFactorProd_pos_of_diff_subset hG hpos hbdd (S := ruleOneParams G X X_A)
      (W := ruleOneCore G X X_A) (fun _ h ↦ (ruleOneCore_eq_params_union hAX).symm ▸ .inl h)
      (fun v hv ↦ by
        rcases (ruleOneCore_eq_params_union hAX ▸ hv.1) with h1 | h2
        exacts [(hv.2 h1).elim, hAX h2]) x).ne'
  have hZBA (z : ∀ v, Ω v) : M.condChildNorm X X_A X_B z ≠ 0 :=
    (M.marginalize_subFactorProd_pos_of_diff_subset hG hpos hbdd
      (S := ruleOneParams G X X_B \ paramInter G X X_A X_B)
      (W := ruleOneCore G X X_B \ paramInter G X X_A X_B)
      (fun _ h ↦ ⟨(ruleOneCore_eq_params_union hBX).symm ▸ .inl h.1, h.2⟩)
      (fun v hv ↦ by
        rcases (ruleOneCore_eq_params_union hBX ▸ hv.1.1) with h1 | h2
        exacts [(hv.2 ⟨h1, hv.1.2⟩).elim, hBX h2]) z).ne'
  exact ⟨hpX, hZA, fun y ↦ hZBA _, M.marginalize_twoModuleCutAB_eq_one hG hAX hBX hZA fun y ↦
    hZBA _⟩

/-- Pointwise ratio between `twoModuleCandidate X X_A X_B f` and the joint density `M.jointDensity`
when local factors are positive and `moduleNorm` and `condChildNorm` are nonzero at `z`. -/
theorem twoModuleCandidate_div_jointDensity {X X_A X_B : Set V} (hAX : X_A ⊆ X) (hBX : X_B ⊆ X)
    (hpart : X_A ∪ X_B = X) (hdisj : Disjoint X_A X_B) (hpos : ∀ v z, 0 < M.factor v z)
    (f : (∀ v, Ω v) → ℝ) {z : ∀ v, Ω v}
    (hZA : M.moduleNorm X X_A z ≠ 0) (hZBA : M.condChildNorm X X_A X_B z ≠ 0) :
    M.twoModuleCandidate X X_A X_B f z / M.jointDensity z =
      (1 / (M.moduleNorm X X_A z * M.condChildNorm X X_A X_B z)) *
        (f z / M.condChildPosterior X X_A X_B z) := by
  have hc : M.complFactorProd X X_A X_B z ≠ 0 := (M.subFactorProd_pos hpos _ z).ne'
  have hfour : M.moduleFourFactorProd X X_A X_B z ≠ 0 :=
    (M.moduleFourFactorProd_eq_subFactorProd_core hAX hpart z).symm ▸
      (M.subFactorProd_pos hpos _ z).ne'
  have hcc : M.condChildFactorProd X X_A X_B z ≠ 0 :=
    (M.condChildFactorProd_eq_subFactorProd X X_A X_B z).symm ▸ (M.subFactorProd_pos hpos _ z).ne'
  rw [twoModuleCandidate, M.modulePosterior_eq_moduleFourFactorProd_div hAX hpart,
    M.jointDensity_eq_compl_mul_condChild_mul_moduleFour hAX hBX hpart hdisj,
    M.condChildPosterior_eq_div hBX hpart]; field_simp [hc, hfour, hcc, hZA, hZBA]

/-- Pointwise ratio between `twoModuleCandidate X X_A X_B f` and the standard posterior
`M.condDensity Xᶜ X` when `moduleNorm` and `condChildNorm` are nonzero. -/
theorem twoModuleCandidate_div_condDensity {X X_A X_B : Set V} (hAX : X_A ⊆ X) (hBX : X_B ⊆ X)
    (hpart : X_A ∪ X_B = X) (hdisj : Disjoint X_A X_B) (hpos : ∀ v z, 0 < M.factor v z)
    (f : (∀ v, Ω v) → ℝ) {z : ∀ v, Ω v}
    (hZA : M.moduleNorm X X_A z ≠ 0) (hZBA : M.condChildNorm X X_A X_B z ≠ 0) :
    M.twoModuleCandidate X X_A X_B f z / M.condDensity Xᶜ X z =
      (M.marginalDensity X z / (M.moduleNorm X X_A z * M.condChildNorm X X_A X_B z)) *
        (f z / M.condChildPosterior X X_A X_B z) := by
  rw [condDensity_compl_self, div_div_eq_mul_div, mul_div_right_comm,
    M.twoModuleCandidate_div_jointDensity hAX hBX hpart hdisj hpos f hZA hZBA]; ring

private lemma norm_ne_zero_and_ae_condChildNorm_of_cut_eq_one (hG : G.IsAcyclic) {X X_A X_B : Set V}
    (hAX : X_A ⊆ X) (hBX : X_B ⊆ X) (hpart : X_A ∪ X_B = X) (hdisj : Disjoint X_A X_B)
    (hpos : ∀ v z, 0 < M.factor v z) {x : ∀ v, Ω v}
    (hcut_prob : M.marginalize Xᶜ (M.twoModuleCutAB X X_A X_B) x = 1) :
    M.moduleNorm X X_A x ≠ 0 ∧
      (∀ᵐ y : (∀ v : ruleOneParams G X X_A, Ω v.1) ∂M.sliceMeasure (ruleOneParams G X X_A),
        M.condChildNorm X X_A X_B (updateSlice (ruleOneParams G X X_A) x y) ≠ 0) ∧
      (∀ᵐ θ : (∀ v : ↥Xᶜ, Ω v.1) ∂M.sliceMeasure Xᶜ,
        M.condChildNorm X X_A X_B (updateSlice Xᶜ x θ) ≠ 0) := by
  set SA := ruleOneParams G X X_A; set TR := Xᶜ \ SA
  have hun : SA ∪ TR = Xᶜ :=
    Set.union_comm _ _ ▸ Set.sdiff_union_of_subset (fun _ hp ↦ hp.2 : SA ⊆ Xᶜ)
  have hZA : M.moduleNorm X X_A x ≠ 0 := fun h0 ↦ by
    have hzero : M.marginalize Xᶜ (M.twoModuleCutAB X X_A X_B) x = 0 := by
      rw [marginalize_def]; refine integral_eq_zero_of_ae (ae_of_all _ fun θ ↦ ?_)
      have hZθ := M.moduleNorm_congr_obs hAX (x := updateSlice Xᶜ x θ) (y := x) fun v hv ↦
        updateSlice_of_notMem (Set.notMem_compl_iff.mpr hv.2)
      simp [twoModuleCutAB, modulePosterior_def, hZθ, h0]
    linarith
  have hTR_Z (y : ∀ v : SA, Ω v.1) (w : ∀ v : TR, Ω v.1) :
      M.condChildNorm X X_A X_B (updateSlice TR (updateSlice SA x y) w) =
        M.condChildNorm X X_A X_B (updateSlice SA x y) :=
    M.condChildNorm_congr hAX hBX hpart hdisj fun v hv ↦ updateSlice_of_notMem fun hvTR ↦ by
      rcases hv with (h | h) | h; exacts [hvTR.2 ⟨h.1.1, h.2⟩, hvTR.1 h.2, hvTR.1 h.2]
  let I : (∀ v : SA, Ω v.1) → ℝ := fun y ↦ M.marginalize TR
    (fun z ↦ M.complFactorProd X X_A X_B z * M.condChildPosterior X X_A X_B z) (updateSlice SA x y)
  have hI_val (y : ∀ v : SA, Ω v.1) :
      (M.condChildNorm X X_A X_B (updateSlice SA x y) = 0 → I y = 0) ∧
        (M.condChildNorm X X_A X_B (updateSlice SA x y) ≠ 0 → I y = 1) := by
    refine ⟨fun hz ↦ ?_, fun hz ↦ M.marginalize_compl_mul_eq_one hG
      (M.moduleCondPosterior_measurable X X_B _) (M.moduleCondPosterior_nonneg X X_B _)
      (M.condChildPosterior_congr_paramCompl hBX) (M.marginalize_condChildPosterior_eq_one hz)⟩
    dsimp only [I]; rw [marginalize_def]
    refine integral_eq_zero_of_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only; unfold condChildPosterior; rw [moduleCondPosterior_def]
    change _ * (M.subFactorProd _ _ / M.condChildNorm X X_A X_B _) = 0
    rw [hTR_Z y w, hz, div_zero, mul_zero]
  let pA : (∀ v : SA, Ω v.1) → ℝ := fun y ↦ M.modulePosterior X X_A (updateSlice SA x y)
  have hpA_pos (y : ∀ v : SA, Ω v.1) : 0 < pA y :=
    div_pos (M.subFactorProd_pos hpos _ _) (lt_of_le_of_ne
      (M.marginalize_nonneg _ (M.subFactorProd_nonneg _) _) (by
        rw [M.moduleNorm_congr_obs hAX fun v hv ↦ updateSlice_of_notMem fun (h : v ∈ SA) ↦ h.2 hv.2]
        exact hZA.symm))
  have hpA_1 : ∫ y, pA y ∂M.sliceMeasure SA = 1 := M.marginalize_modulePosterior_eq_one hZA
  have hIpA_1 : ∫ y, I y * pA y ∂M.sliceMeasure SA = 1 := by
    have h1 : M.marginalize (SA ∪ TR) (M.twoModuleCutAB X X_A X_B) x = 1 := hun.symm ▸ hcut_prob
    rw [M.marginalize_union disjoint_sdiff_self_right (integrable_of_integral_eq_one h1),
      marginalize_def] at h1
    rw [← h1]; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    exact (M.marginalize_mul_right (f := fun z ↦ M.complFactorProd X X_A X_B z *
      M.condChildPosterior X X_A X_B z) (M.modulePosterior_congr_compl_params hAX) _).symm
  have hsub_0 : ∫ y, (pA y - I y * pA y) ∂M.sliceMeasure SA = 0 := by
    rw [integral_sub (integrable_of_integral_eq_one hpA_1)
      (integrable_of_integral_eq_one hIpA_1), hpA_1, hIpA_1, sub_self]
  have hae_SA : ∀ᵐ y ∂M.sliceMeasure SA, M.condChildNorm X X_A X_B (updateSlice SA x y) ≠ 0 := by
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun y ↦ by
        by_cases hz : M.condChildNorm X X_A X_B (updateSlice SA x y) = 0
        · simp [(hI_val y).1 hz, (hpA_pos y).le]
        · simp [(hI_val y).2 hz])
      ((integrable_of_integral_eq_one hpA_1).sub (integrable_of_integral_eq_one hIpA_1))).mp hsub_0
    filter_upwards [hae0] with y hy hz
    have h0 : pA y = 0 := by simpa [(hI_val y).1 hz] using hy
    exact (hpA_pos y).ne' h0
  let E : (∀ v, Ω v) → ℝ≥0∞ := Set.indicator {z | M.condChildNorm X X_A X_B z = 0} 1
  have hE_m : Measurable E := measurable_const.indicator
    (measurableSet_eq_fun (M.marginalize_measurable _ (M.subFactorProd_measurable _))
      measurable_const)
  have hlin0 : ∫⁻ θ : (∀ v : ↥Xᶜ, Ω v.1), E (updateSlice Xᶜ x θ) ∂M.sliceMeasure Xᶜ = 0 := by
    rw [← hun, M.lintegral_updateSlice_union disjoint_sdiff_self_right hE_m x]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hae_SA] with y hy
    refine (lintegral_congr_ae (ae_of_all _ fun w ↦ ?_)).trans lintegral_zero
    dsimp only [E]
    exact Set.indicator_of_notMem (by
      change M.condChildNorm X X_A X_B (updateSlice TR (updateSlice SA x y) w) ≠ 0
      rw [hTR_Z y w]; exact hy) 1
  have hae_X : ∀ᵐ θ : (∀ v : ↥Xᶜ, Ω v.1) ∂M.sliceMeasure Xᶜ,
      M.condChildNorm X X_A X_B (updateSlice Xᶜ x θ) ≠ 0 := by
    filter_upwards [(lintegral_eq_zero_iff (hE_m.comp (measurable_updateSlice Xᶜ x))).mp hlin0]
      with θ hθ hz
    simp [E, hz] at hθ
  exact ⟨hZA, hae_SA, hae_X⟩

private lemma kl_joint_pointwise_info {X X_A X_B : Set V} (hAX : X_A ⊆ X) (hBX : X_B ⊆ X)
    (hpart : X_A ∪ X_B = X) (hdisj : Disjoint X_A X_B) (hpos : ∀ v z, 0 < M.factor v z)
    {f : (∀ v, Ω v) → ℝ} (hf_pos : ∀ z, 0 < f z) {z : ∀ v, Ω v}
    (hZA_z : M.moduleNorm X X_A z ≠ 0) (hZBA_z : M.condChildNorm X X_A X_B z ≠ 0) :
    0 ≤ M.twoModuleKLDiscrepancy X X_A X_B f z ∧
      (M.twoModuleKLDiscrepancy X X_A X_B f z = 0 ↔ f z = M.condChildPosterior X X_A X_B z) ∧
      M.twoModuleKLDiscrepancy X X_A X_B f z =
        (M.twoModuleCandidate X X_A X_B f z *
            Real.log (M.twoModuleCandidate X X_A X_B f z / M.jointDensity z) -
          M.twoModuleCutAB X X_A X_B z *
            Real.log (M.twoModuleCutAB X X_A X_B z / M.jointDensity z)) -
        (M.modulePosterior X X_A z *
            (Real.log (1 / (M.moduleNorm X X_A z * M.condChildNorm X X_A X_B z)) + 1)) *
          (M.complFactorProd X X_A X_B z * f z -
            M.complFactorProd X X_A X_B z * M.condChildPosterior X X_A X_B z) := by
  have hZA_p : 0 < M.moduleNorm X X_A z :=
    lt_of_le_of_ne (M.marginalize_nonneg _ (M.subFactorProd_nonneg _) z) hZA_z.symm
  have hZBA_p : 0 < M.condChildNorm X X_A X_B z :=
    lt_of_le_of_ne (M.marginalize_nonneg _ (M.subFactorProd_nonneg _) z) hZBA_z.symm
  have hc_p : 0 < M.complFactorProd X X_A X_B z := M.subFactorProd_pos hpos _ z
  have hpA_p : 0 < M.modulePosterior X X_A z := div_pos (M.subFactorProd_pos hpos _ z) hZA_p
  have hq_p : 0 < M.condChildPosterior X X_A X_B z := (M.condChildPosterior_eq_div hBX hpart z).symm
    ▸ div_pos ((M.condChildFactorProd_eq_subFactorProd X X_A X_B z).symm ▸
      M.subFactorProd_pos hpos _ z) hZBA_p
  obtain ⟨hnn, heq0⟩ := mul_log_div_sub_info (hf_pos z) hq_p
  refine ⟨mul_nonneg (mul_nonneg hc_p.le hpA_p.le) hnn,
    by rw [twoModuleKLDiscrepancy, mul_eq_zero, or_iff_right (mul_pos hc_p hpA_p).ne', heq0], ?_⟩
  rw [twoModuleKLDiscrepancy, M.twoModuleCandidate_div_jointDensity hAX hBX hpart hdisj hpos f
      hZA_z hZBA_z,
    log_mul (one_div_pos.mpr (mul_pos hZA_p hZBA_p)).ne' (div_pos (hf_pos z) hq_p).ne',
    show M.twoModuleCutAB X X_A X_B z / M.jointDensity z =
        1 / (M.moduleNorm X X_A z * M.condChildNorm X X_A X_B z) by
      rw [← M.twoModuleCandidate_condChildPosterior,
        M.twoModuleCandidate_div_jointDensity hAX hBX hpart hdisj hpos _ hZA_z hZBA_z,
        div_self hq_p.ne', mul_one],
    twoModuleCandidate, twoModuleCutAB]; ring

section TheoremTwoJoint
variable (hG : G.IsAcyclic) {X X_A X_B : Set V} (hAX : X_A ⊆ X) (hBX : X_B ⊆ X)
  (hpart : X_A ∪ X_B = X) (hdisj : Disjoint X_A X_B) (hpos : ∀ v z, 0 < M.factor v z)
  {f : (∀ v, Ω v) → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ z, 0 < f z)
  (hf_compl : ∀ {z₁ z₂ : ∀ v, Ω v}, (∀ v ∉ paramCompl G X X_A X_B, z₁ v = z₂ v) → f z₁ = f z₂)
  (hf_norm : ∀ z, M.marginalize (paramDiff G X X_B X_A) f z = 1)
  {x : ∀ v, Ω v} (hcut_prob : M.marginalize Xᶜ (M.twoModuleCutAB X X_A X_B) x = 1)
  (hint_cand : Integrable (fun θ : (∀ v : ↥Xᶜ, Ω v.1) ↦
    M.twoModuleCandidate X X_A X_B f (updateSlice Xᶜ x θ) *
      Real.log (M.twoModuleCandidate X X_A X_B f (updateSlice Xᶜ x θ) /
        M.jointDensity (updateSlice Xᶜ x θ))) (M.sliceMeasure Xᶜ))
  (hint_cut : Integrable (fun θ : (∀ v : ↥Xᶜ, Ω v.1) ↦
    M.twoModuleCutAB X X_A X_B (updateSlice Xᶜ x θ) *
      Real.log (M.twoModuleCutAB X X_A X_B (updateSlice Xᶜ x θ) /
        M.jointDensity (updateSlice Xᶜ x θ))) (M.sliceMeasure Xᶜ))
include hG hAX hBX hpart hdisj hpos hf_meas hf_pos hf_compl hf_norm hcut_prob hint_cand hint_cut

/-- Excess Kullback–Leibler divergence decomposition of a candidate variational density
`twoModuleCandidate X X_A X_B f` relative to `twoModuleCutAB X X_A X_B` against the joint density
`M.jointDensity`, expressed as the integral of `twoModuleKLDiscrepancy`. -/
theorem densityKLDiv_twoModuleCandidate_jointDensity_sub_eq :
    Integrable (fun θ : (∀ v : ↥Xᶜ, Ω v.1) ↦
        M.twoModuleKLDiscrepancy X X_A X_B f (updateSlice Xᶜ x θ)) (M.sliceMeasure Xᶜ) ∧
      InformationTheory.densityKLDiv (M.sliceMeasure Xᶜ)
          (fun θ ↦ M.twoModuleCandidate X X_A X_B f (updateSlice Xᶜ x θ))
          (fun θ ↦ M.jointDensity (updateSlice Xᶜ x θ)) -
        InformationTheory.densityKLDiv (M.sliceMeasure Xᶜ)
          (fun θ ↦ M.twoModuleCutAB X X_A X_B (updateSlice Xᶜ x θ))
          (fun θ ↦ M.jointDensity (updateSlice Xᶜ x θ)) =
      M.marginalize Xᶜ (M.twoModuleKLDiscrepancy X X_A X_B f) x := by
  obtain ⟨hZA_ne, hae_SA, hae_X⟩ :=
    M.norm_ne_zero_and_ae_condChildNorm_of_cut_eq_one hG hAX hBX hpart hdisj hpos hcut_prob
  set SA := ruleOneParams G X X_A; set TR := Xᶜ \ SA
  have hun : SA ∪ TR = Xᶜ :=
    Set.union_comm _ _ ▸ Set.sdiff_union_of_subset (fun _ hp ↦ hp.2 : SA ⊆ Xᶜ)
  let g : (∀ v, Ω v) → ℝ := fun z ↦ M.twoModuleCandidate X X_A X_B f z *
      Real.log (M.twoModuleCandidate X X_A X_B f z / M.jointDensity z) -
    M.twoModuleCutAB X X_A X_B z * Real.log (M.twoModuleCutAB X X_A X_B z / M.jointDensity z)
  let K : (∀ v, Ω v) → ℝ := M.twoModuleKLDiscrepancy X X_A X_B f
  have hmc : Measurable (M.complFactorProd X X_A X_B) := M.subFactorProd_measurable _
  have hmq : Measurable (M.condChildPosterior X X_A X_B) := M.moduleCondPosterior_measurable X X_B _
  have hmpA : Measurable (M.modulePosterior X X_A) := M.modulePosterior_measurable X X_A
  have hg_m : Measurable g :=
    (((hmc.mul hf_meas).mul hmpA).mul (((hmc.mul hf_meas).mul hmpA).div
      M.jointDensity_measurable).log).sub
    (((hmc.mul hmq).mul hmpA).mul (((hmc.mul hmq).mul hmpA).div M.jointDensity_measurable).log)
  have hK_m : Measurable K := (hmc.mul hmpA).mul ((hf_meas.mul (hf_meas.div hmq).log).sub
    (hf_meas.sub hmq))
  have hg_iu : Integrable (fun u : (∀ v : ↥(SA ∪ TR), Ω v.1) ↦ g (updateSlice (SA ∪ TR) x u))
      (M.sliceMeasure (SA ∪ TR)) := hun.symm ▸ hint_cand.sub hint_cut
  have hfin : (∫⁻ y : (∀ v : SA, Ω v.1), ∫⁻ w : (∀ v : TR, Ω v.1),
      ENNReal.ofReal ‖g (updateSlice TR (updateSlice SA x y) w)‖ ∂M.sliceMeasure TR
        ∂M.sliceMeasure SA) < ⊤ := by
    rw [← M.lintegral_updateSlice_union disjoint_sdiff_self_right
      (F := fun z ↦ ENNReal.ofReal ‖g z‖) hg_m.norm.ennreal_ofReal x]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ norm_nonneg _)).mp hg_iu.norm.2
  have hae_g : ∀ᵐ y : (∀ v : SA, Ω v.1) ∂M.sliceMeasure SA,
      Integrable (fun w : (∀ v : TR, Ω v.1) ↦ g (updateSlice TR (updateSlice SA x y) w))
        (M.sliceMeasure TR) := by
    have hmp : Measurable (fun p : (∀ v : SA, Ω v.1) × (∀ v : TR, Ω v.1) ↦
        ENNReal.ofReal ‖g (updateSlice TR (updateSlice SA x p.1) p.2)‖) :=
      hg_m.norm.ennreal_ofReal.comp ((measurable_updateSlice_uncurry TR).comp
        (((measurable_updateSlice SA x).comp measurable_fst).prodMk measurable_snd))
    filter_upwards [ae_lt_top hmp.lintegral_prod_right' hfin.ne] with y hy
    exact Integrable.mono ⟨(hg_m.norm.comp (measurable_updateSlice TR _)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ norm_nonneg _)).mpr hy⟩
      (hg_m.comp (measurable_updateSlice TR _)).aestronglyMeasurable (ae_of_all _ fun _ ↦ by simp)
  have hslice_eq (y : ∀ v : SA, Ω v.1)
      (hgy : Integrable (fun w : (∀ v : TR, Ω v.1) ↦ g (updateSlice TR (updateSlice SA x y) w))
        (M.sliceMeasure TR))
      (hyZ : M.condChildNorm X X_A X_B (updateSlice SA x y) ≠ 0) :
      (∀ w : (∀ v : TR, Ω v.1), 0 ≤ K (updateSlice TR (updateSlice SA x y) w)) ∧
        Integrable (fun w : (∀ v : TR, Ω v.1) ↦ K (updateSlice TR (updateSlice SA x y) w))
          (M.sliceMeasure TR) ∧
        M.marginalize TR K (updateSlice SA x y) = M.marginalize TR g (updateSlice SA x y) := by
    set y' := updateSlice SA x y
    have hcf_1 := M.marginalize_compl_mul_eq_one hG hf_meas (fun z ↦ (hf_pos z).le) hf_compl
      (hf_norm y')
    have hcq_1 := M.marginalize_compl_mul_eq_one hG hmq (M.moduleCondPosterior_nonneg X X_B _)
      (M.condChildPosterior_congr_paramCompl hBX) (M.marginalize_condChildPosterior_eq_one hyZ)
    have hcf_i := integrable_of_integral_eq_one hcf_1
    have hcq_i := integrable_of_integral_eq_one hcq_1
    set c₀ := M.modulePosterior X X_A y' *
      (Real.log (1 / (M.moduleNorm X X_A x * M.condChildNorm X X_A X_B y')) + 1)
    let rem : (∀ v : TR, Ω v.1) → ℝ := fun w ↦ c₀ * (M.complFactorProd X X_A X_B
      (updateSlice TR y' w) * f (updateSlice TR y' w) - M.complFactorProd X X_A X_B
      (updateSlice TR y' w) * M.condChildPosterior X X_A X_B (updateSlice TR y' w))
    have hrem_i : Integrable rem (M.sliceMeasure TR) := (hcf_i.sub hcq_i).const_mul _
    have hZA_w (w : ∀ v : TR, Ω v.1) : M.moduleNorm X X_A (updateSlice TR y' w) =
        M.moduleNorm X X_A x := M.moduleNorm_congr_obs hAX fun v hv ↦ by
      simp [y', show v ∉ TR from fun h ↦ h.1 hv.2, show v ∉ SA from fun h ↦ h.2 hv.2]
    have hZB_w (w : ∀ v : TR, Ω v.1) : M.condChildNorm X X_A X_B (updateSlice TR y' w) =
        M.condChildNorm X X_A X_B y' :=
      M.condChildNorm_congr hAX hBX hpart hdisj fun v hv ↦ updateSlice_of_notMem fun hvTR ↦ by
        rcases hv with (h | h) | h; exacts [hvTR.2 ⟨h.1.1, h.2⟩, hvTR.1 h.2, hvTR.1 h.2]
    have hK_sl : (fun w ↦ K (updateSlice TR y' w)) = fun w ↦ g (updateSlice TR y' w) - rem w :=
      funext fun w ↦ by
        have hpA := M.modulePosterior_congr_compl_params hAX (z₁ := updateSlice TR y' w) (z₂ := y')
          fun _ hv ↦ updateSlice_of_notMem hv
        have hid := (M.kl_joint_pointwise_info hAX hBX hpart hdisj hpos hf_pos
          (hZA_w w ▸ hZA_ne) (hZB_w w ▸ hyZ)).2.2
        dsimp only [K, g, rem, c₀] at hid ⊢; rwa [hpA, hZA_w w, hZB_w w] at hid
    refine ⟨fun w ↦ (M.kl_joint_pointwise_info hAX hBX hpart hdisj hpos hf_pos
      (hZA_w w ▸ hZA_ne) (hZB_w w ▸ hyZ)).1, hK_sl ▸ hgy.sub hrem_i, ?_⟩
    rw [marginalize_def, hK_sl, integral_sub hgy hrem_i, show ∫ w, rem w ∂M.sliceMeasure TR = 0 by
      dsimp only [rem]; rw [integral_const_mul, integral_sub hcf_i hcq_i]
      rw [marginalize_def] at hcf_1 hcq_1; rw [hcf_1, hcq_1, sub_self, mul_zero],
      sub_zero, ← marginalize_def]
  have hae_K_nn : 0 ≤ᵐ[M.sliceMeasure Xᶜ] fun θ : (∀ v : ↥Xᶜ, Ω v.1) ↦ K (updateSlice Xᶜ x θ) := by
    filter_upwards [hae_X] with θ hθ
    have hZA_θ := M.moduleNorm_congr_obs hAX (x := updateSlice Xᶜ x θ) (y := x) fun v hv ↦
      updateSlice_of_notMem (Set.notMem_compl_iff.mpr hv.2)
    exact (M.kl_joint_pointwise_info hAX hBX hpart hdisj hpos hf_pos (hZA_θ ▸ hZA_ne) hθ).1
  have hK_int : Integrable (fun θ : (∀ v : ↥Xᶜ, Ω v.1) ↦ K (updateSlice Xᶜ x θ))
      (M.sliceMeasure Xᶜ) := by
    refine ⟨(hK_m.comp (measurable_updateSlice Xᶜ x)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hae_K_nn).mpr ?_⟩
    rw [← hun, M.lintegral_updateSlice_union disjoint_sdiff_self_right hK_m.ennreal_ofReal x]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
    filter_upwards [hae_g, hae_SA] with y hgy hyZ; obtain ⟨hK_w, hKy, hmarg_eq⟩ := hslice_eq y hgy
      hyZ
    rw [← ofReal_integral_eq_lintegral_ofReal hKy (ae_of_all _ hK_w), ← marginalize_def,
      hmarg_eq, marginalize_def]
    exact (ENNReal.ofReal_le_ofReal ((le_norm_self _).trans
      (norm_integral_le_integral_norm _))).trans_eq
      (ofReal_integral_eq_lintegral_ofReal hgy.norm (ae_of_all _ fun _ ↦ norm_nonneg _))
  refine ⟨hK_int, ?_⟩
  rw [InformationTheory.densityKLDiv_def, InformationTheory.densityKLDiv_def,
    ← integral_sub hint_cand hint_cut]
  change M.marginalize Xᶜ g x = M.marginalize Xᶜ K x
  rw [← hun, M.marginalize_union disjoint_sdiff_self_right hg_iu,
    M.marginalize_union disjoint_sdiff_self_right (hun.symm ▸ hK_int), marginalize_def,
    marginalize_def]
  exact integral_congr_ae
    ((hae_g.and hae_SA).mono fun y ⟨hgy, hyZ⟩ ↦ (hslice_eq y hgy hyZ).2.2.symm)

/-- Global Kullback–Leibler divergence optimality of the cut distribution `twoModuleCutAB` against
the joint density `M.jointDensity` over all candidate conditional densities `f` on
`paramDiff G X X_B X_A`. -/
theorem densityKLDiv_twoModuleCutAB_jointDensity_le :
    InformationTheory.densityKLDiv (M.sliceMeasure Xᶜ)
        (fun θ ↦ M.twoModuleCutAB X X_A X_B (updateSlice Xᶜ x θ))
        (fun θ ↦ M.jointDensity (updateSlice Xᶜ x θ)) ≤
      InformationTheory.densityKLDiv (M.sliceMeasure Xᶜ)
        (fun θ ↦ M.twoModuleCandidate X X_A X_B f (updateSlice Xᶜ x θ))
        (fun θ ↦ M.jointDensity (updateSlice Xᶜ x θ)) := by
  obtain ⟨hZA_ne, _, hae_X⟩ :=
    M.norm_ne_zero_and_ae_condChildNorm_of_cut_eq_one hG hAX hBX hpart hdisj hpos hcut_prob
  have hsub := (M.densityKLDiv_twoModuleCandidate_jointDensity_sub_eq hG hAX hBX hpart hdisj hpos
    hf_meas hf_pos hf_compl hf_norm hcut_prob hint_cand hint_cut).2
  have hnn : 0 ≤ M.marginalize Xᶜ (M.twoModuleKLDiscrepancy X X_A X_B f) x := by
    rw [marginalize_def]; refine integral_nonneg_of_ae (hae_X.mono fun θ hθ ↦ ?_)
    have hZA_θ := M.moduleNorm_congr_obs hAX (x := updateSlice Xᶜ x θ) (y := x) fun v hv ↦
      updateSlice_of_notMem (Set.notMem_compl_iff.mpr hv.2)
    exact (M.kl_joint_pointwise_info hAX hBX hpart hdisj hpos hf_pos (hZA_θ ▸ hZA_ne) hθ).1
  linarith

/-- Unique almost-everywhere minimizer characterization against `M.jointDensity`:
`twoModuleCandidate X X_A X_B f` attains the minimum KL divergence against `M.jointDensity` if and
only if `f` agrees `M.sliceMeasure Xᶜ`-almost everywhere with `condChildPosterior X X_A X_B`. -/
theorem densityKLDiv_twoModuleCandidate_jointDensity_eq_iff :
    InformationTheory.densityKLDiv (M.sliceMeasure Xᶜ)
        (fun θ ↦ M.twoModuleCandidate X X_A X_B f (updateSlice Xᶜ x θ))
        (fun θ ↦ M.jointDensity (updateSlice Xᶜ x θ)) =
      InformationTheory.densityKLDiv (M.sliceMeasure Xᶜ)
        (fun θ ↦ M.twoModuleCutAB X X_A X_B (updateSlice Xᶜ x θ))
        (fun θ ↦ M.jointDensity (updateSlice Xᶜ x θ)) ↔
      (fun θ : (∀ v : ↥Xᶜ, Ω v.1) ↦ f (updateSlice Xᶜ x θ)) =ᵐ[M.sliceMeasure Xᶜ]
        (fun θ ↦ M.condChildPosterior X X_A X_B (updateSlice Xᶜ x θ)) := by
  obtain ⟨hZA_ne, _, hae_X⟩ :=
    M.norm_ne_zero_and_ae_condChildNorm_of_cut_eq_one hG hAX hBX hpart hdisj hpos hcut_prob
  obtain ⟨hK_int, hsub⟩ := M.densityKLDiv_twoModuleCandidate_jointDensity_sub_eq hG hAX hBX hpart
    hdisj hpos hf_meas hf_pos hf_compl hf_norm hcut_prob hint_cand hint_cut
  have hae_info := hae_X.mono fun θ hθ ↦ by
    have hZA_θ := M.moduleNorm_congr_obs hAX (x := updateSlice Xᶜ x θ) (y := x) fun v hv ↦
      updateSlice_of_notMem (Set.notMem_compl_iff.mpr hv.2)
    exact M.kl_joint_pointwise_info hAX hBX hpart hdisj hpos hf_pos (hZA_θ ▸ hZA_ne) hθ
  rw [← sub_eq_zero, hsub, marginalize_def,
    integral_eq_zero_iff_of_nonneg_ae (hae_info.mono fun _ h ↦ h.1) hK_int]
  exact Filter.eventually_congr (hae_info.mono fun _ h ↦ h.2.1)
end TheoremTwoJoint

private lemma mul_log_div_condDensity_eq (hpos : ∀ v z, 0 < M.factor v z) {X : Set V}
    {q : (∀ v : ↥Xᶜ, Ω v.1) → ℝ} (hq_nn : ∀ θ, 0 ≤ q θ) {x : ∀ v, Ω v}
    (hpX : M.marginalDensity X x ≠ 0) (θ : ∀ v : ↥Xᶜ, Ω v.1) :
    q θ * Real.log (q θ / M.condDensity Xᶜ X (updateSlice Xᶜ x θ)) =
      q θ * Real.log (q θ / M.jointDensity (updateSlice Xᶜ x θ)) +
        Real.log (M.marginalDensity X x) * q θ := by
  by_cases hq0 : q θ = 0
  · simp [hq0]
  · have hq_p : 0 < q θ := lt_of_le_of_ne (hq_nn θ) (Ne.symm hq0)
    have hpX_p : 0 < M.marginalDensity X x :=
      lt_of_le_of_ne (M.marginalize_nonneg _ M.jointDensity_nonneg x) hpX.symm
    have hJ_p : 0 < M.jointDensity (updateSlice Xᶜ x θ) := M.subFactorProd_pos hpos _ _
    rw [M.condDensity_compl_self, M.marginalDensity_congr (x := updateSlice Xᶜ x θ) (y := x)
        fun _ hv ↦ updateSlice_of_notMem (Set.notMem_compl_iff.mpr hv),
      div_div_eq_mul_div, mul_div_right_comm, log_mul (div_pos hq_p hJ_p).ne' hpX_p.ne']; ring

/-- Bayesian log-evidence KL shift: for any nonnegative parameter density `q` integrating to `1` on
`M.sliceMeasure Xᶜ`, the KL divergence against the standard posterior `M.condDensity Xᶜ X` equals
the KL divergence against `M.jointDensity` plus `Real.log (M.marginalDensity X x)`. -/
theorem densityKLDiv_condDensity_eq_add_log_marginalDensity (hpos : ∀ v z, 0 < M.factor v z)
    {X : Set V} {q : (∀ v : ↥Xᶜ, Ω v.1) → ℝ} (hq_nn : ∀ θ, 0 ≤ q θ)
    (hq_int1 : ∫ θ, q θ ∂M.sliceMeasure Xᶜ = 1) {x : ∀ v, Ω v} (hpX : M.marginalDensity X x ≠ 0)
    (hint : Integrable (fun θ ↦ q θ * Real.log (q θ / M.condDensity Xᶜ X (updateSlice Xᶜ x θ)))
      (M.sliceMeasure Xᶜ)) :
    Integrable (fun θ ↦ q θ * Real.log (q θ / M.jointDensity (updateSlice Xᶜ x θ)))
        (M.sliceMeasure Xᶜ) ∧
      InformationTheory.densityKLDiv (M.sliceMeasure Xᶜ) q
          (fun θ ↦ M.condDensity Xᶜ X (updateSlice Xᶜ x θ)) =
        InformationTheory.densityKLDiv (M.sliceMeasure Xᶜ) q
          (fun θ ↦ M.jointDensity (updateSlice Xᶜ x θ)) + Real.log (M.marginalDensity X x) := by
  have hq_i := integrable_of_integral_eq_one hq_int1
  have hshift := funext (M.mul_log_div_condDensity_eq hpos hq_nn hpX)
  have hintJ : Integrable (fun θ ↦ q θ * Real.log (q θ / M.jointDensity (updateSlice Xᶜ x θ)))
      (M.sliceMeasure Xᶜ) := by
    convert hint.sub (hq_i.const_mul (Real.log (M.marginalDensity X x))) using 1
    ext θ; dsimp only [Pi.sub_apply]; rw [M.mul_log_div_condDensity_eq hpos hq_nn hpX θ]; ring
  refine ⟨hintJ, ?_⟩
  rw [InformationTheory.densityKLDiv_def, InformationTheory.densityKLDiv_def, hshift,
    integral_add hintJ (hq_i.const_mul _), integral_const_mul, hq_int1, mul_one]

section TheoremTwoPosterior
variable (hG : G.IsAcyclic) {X X_A X_B : Set V} (hAX : X_A ⊆ X) (hBX : X_B ⊆ X)
  (hpart : X_A ∪ X_B = X) (hdisj : Disjoint X_A X_B) (hpos : ∀ v z, 0 < M.factor v z)
  {f : (∀ v, Ω v) → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ z, 0 < f z)
  (hf_compl : ∀ {z₁ z₂ : ∀ v, Ω v}, (∀ v ∉ paramCompl G X X_A X_B, z₁ v = z₂ v) → f z₁ = f z₂)
  (hf_norm : ∀ z, M.marginalize (paramDiff G X X_B X_A) f z = 1)
  {x : ∀ v, Ω v} (hX_ne : M.marginalDensity X x ≠ 0)
  (hcut_prob : M.marginalize Xᶜ (M.twoModuleCutAB X X_A X_B) x = 1)
  (hint_cand : Integrable (fun θ : (∀ v : ↥Xᶜ, Ω v.1) ↦
    M.twoModuleCandidate X X_A X_B f (updateSlice Xᶜ x θ) *
      Real.log (M.twoModuleCandidate X X_A X_B f (updateSlice Xᶜ x θ) /
        M.condDensity Xᶜ X (updateSlice Xᶜ x θ))) (M.sliceMeasure Xᶜ))
  (hint_cut : Integrable (fun θ : (∀ v : ↥Xᶜ, Ω v.1) ↦
    M.twoModuleCutAB X X_A X_B (updateSlice Xᶜ x θ) *
      Real.log (M.twoModuleCutAB X X_A X_B (updateSlice Xᶜ x θ) /
        M.condDensity Xᶜ X (updateSlice Xᶜ x θ))) (M.sliceMeasure Xᶜ))
include hG hAX hBX hpart hdisj hpos hf_meas hf_pos hf_compl hf_norm hX_ne hcut_prob
  hint_cand hint_cut

/-- Excess Kullback–Leibler divergence decomposition of `twoModuleCandidate X X_A X_B f` relative
to `twoModuleCutAB X X_A X_B` against the standard Bayesian posterior `M.condDensity Xᶜ X`. -/
theorem densityKLDiv_twoModuleCandidate_sub_eq :
    Integrable (fun θ : (∀ v : ↥Xᶜ, Ω v.1) ↦
        M.twoModuleKLDiscrepancy X X_A X_B f (updateSlice Xᶜ x θ)) (M.sliceMeasure Xᶜ) ∧
      InformationTheory.densityKLDiv (M.sliceMeasure Xᶜ)
          (fun θ ↦ M.twoModuleCandidate X X_A X_B f (updateSlice Xᶜ x θ))
          (fun θ ↦ M.condDensity Xᶜ X (updateSlice Xᶜ x θ)) -
        InformationTheory.densityKLDiv (M.sliceMeasure Xᶜ)
          (fun θ ↦ M.twoModuleCutAB X X_A X_B (updateSlice Xᶜ x θ))
          (fun θ ↦ M.condDensity Xᶜ X (updateSlice Xᶜ x θ)) =
      M.marginalize Xᶜ (M.twoModuleKLDiscrepancy X X_A X_B f) x := by
  have hZA_ne := (M.norm_ne_zero_and_ae_condChildNorm_of_cut_eq_one hG hAX hBX hpart hdisj hpos
    hcut_prob).1
  have hcand_1 : ∫ θ, M.twoModuleCandidate X X_A X_B f (updateSlice Xᶜ x θ) ∂M.sliceMeasure Xᶜ =
      1 := M.marginalize_twoModuleCandidate_eq_one hG hAX hf_meas (fun z ↦ (hf_pos z).le) hf_compl
    hf_norm hZA_ne
  obtain ⟨hcandJ, hcand_eq⟩ := M.densityKLDiv_condDensity_eq_add_log_marginalDensity hpos
    (q := fun θ ↦ M.twoModuleCandidate X X_A X_B f (updateSlice Xᶜ x θ))
    (fun θ ↦ mul_nonneg (mul_nonneg (M.subFactorProd_nonneg _ _) (hf_pos _).le)
      (M.modulePosterior_nonneg _ _ _)) hcand_1 hX_ne hint_cand
  obtain ⟨hcutJ, hcut_eq⟩ := M.densityKLDiv_condDensity_eq_add_log_marginalDensity hpos
    (fun θ ↦ M.twoModuleCutAB_nonneg _ _ _ _) hcut_prob hX_ne hint_cut
  obtain ⟨hK_int, hsubJ⟩ := M.densityKLDiv_twoModuleCandidate_jointDensity_sub_eq hG hAX hBX hpart
    hdisj hpos hf_meas hf_pos hf_compl hf_norm hcut_prob hcandJ hcutJ
  exact ⟨hK_int, by linarith⟩

/-- Global Kullback–Leibler divergence optimality of `twoModuleCutAB` against the standard Bayesian
posterior `M.condDensity Xᶜ X` over all candidate conditional densities `f`. -/
theorem densityKLDiv_twoModuleCutAB_le :
    InformationTheory.densityKLDiv (M.sliceMeasure Xᶜ)
        (fun θ ↦ M.twoModuleCutAB X X_A X_B (updateSlice Xᶜ x θ))
        (fun θ ↦ M.condDensity Xᶜ X (updateSlice Xᶜ x θ)) ≤
      InformationTheory.densityKLDiv (M.sliceMeasure Xᶜ)
        (fun θ ↦ M.twoModuleCandidate X X_A X_B f (updateSlice Xᶜ x θ))
        (fun θ ↦ M.condDensity Xᶜ X (updateSlice Xᶜ x θ)) := by
  obtain ⟨hZA_ne, _, hae_X⟩ :=
    M.norm_ne_zero_and_ae_condChildNorm_of_cut_eq_one hG hAX hBX hpart hdisj hpos hcut_prob
  have hsub := (M.densityKLDiv_twoModuleCandidate_sub_eq hG hAX hBX hpart hdisj hpos hf_meas
    hf_pos hf_compl hf_norm hX_ne hcut_prob hint_cand hint_cut).2
  have hnn : 0 ≤ M.marginalize Xᶜ (M.twoModuleKLDiscrepancy X X_A X_B f) x := by
    rw [marginalize_def]; refine integral_nonneg_of_ae (hae_X.mono fun θ hθ ↦ ?_)
    have hZA_θ := M.moduleNorm_congr_obs hAX (x := updateSlice Xᶜ x θ) (y := x) fun v hv ↦
      updateSlice_of_notMem (Set.notMem_compl_iff.mpr hv.2)
    exact (M.kl_joint_pointwise_info hAX hBX hpart hdisj hpos hf_pos (hZA_θ ▸ hZA_ne) hθ).1
  linarith

/-- Unique almost-everywhere minimizer characterization against `M.condDensity Xᶜ X`:
`twoModuleCandidate X X_A X_B f` attains the minimum KL divergence against `M.condDensity Xᶜ X` if
and only if `f` agrees `M.sliceMeasure Xᶜ`-almost everywhere with `condChildPosterior X X_A X_B`. -/
theorem densityKLDiv_twoModuleCandidate_eq_iff :
    InformationTheory.densityKLDiv (M.sliceMeasure Xᶜ)
        (fun θ ↦ M.twoModuleCandidate X X_A X_B f (updateSlice Xᶜ x θ))
        (fun θ ↦ M.condDensity Xᶜ X (updateSlice Xᶜ x θ)) =
      InformationTheory.densityKLDiv (M.sliceMeasure Xᶜ)
        (fun θ ↦ M.twoModuleCutAB X X_A X_B (updateSlice Xᶜ x θ))
        (fun θ ↦ M.condDensity Xᶜ X (updateSlice Xᶜ x θ)) ↔
      (fun θ : (∀ v : ↥Xᶜ, Ω v.1) ↦ f (updateSlice Xᶜ x θ)) =ᵐ[M.sliceMeasure Xᶜ]
        (fun θ ↦ M.condChildPosterior X X_A X_B (updateSlice Xᶜ x θ)) := by
  obtain ⟨hZA_ne, _, hae_X⟩ :=
    M.norm_ne_zero_and_ae_condChildNorm_of_cut_eq_one hG hAX hBX hpart hdisj hpos hcut_prob
  obtain ⟨hK_int, hsub⟩ := M.densityKLDiv_twoModuleCandidate_sub_eq hG hAX hBX hpart hdisj hpos
    hf_meas hf_pos hf_compl hf_norm hX_ne hcut_prob hint_cand hint_cut
  have hae_info := hae_X.mono fun θ hθ ↦ by
    have hZA_θ := M.moduleNorm_congr_obs hAX (x := updateSlice Xᶜ x θ) (y := x) fun v hv ↦
      updateSlice_of_notMem (Set.notMem_compl_iff.mpr hv.2)
    exact M.kl_joint_pointwise_info hAX hBX hpart hdisj hpos hf_pos (hZA_θ ▸ hZA_ne) hθ
  rw [← sub_eq_zero, hsub, marginalize_def,
    integral_eq_zero_iff_of_nonneg_ae (hae_info.mono fun _ h ↦ h.1) hK_int]
  exact Filter.eventually_congr (hae_info.mono fun _ h ↦ h.2.1)
end TheoremTwoPosterior

end DAGMarkovModel

end Papers.arxiv_2211_03274
