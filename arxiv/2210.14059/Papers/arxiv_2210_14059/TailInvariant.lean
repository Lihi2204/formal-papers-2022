module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bezuglyi, Palle E. T. Jorgensen,
   "IFS measures on generalized Bratteli diagrams", arXiv:2210.14059,
   https://arxiv.org/abs/2210.14059. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2210_14059.Basic

/-!
# Tail-Invariant Measures on Generalized Bratteli Path Spaces

Borel tail-invariant measures on generalized Bratteli path spaces, level tail vectors,
pseudogroup invariance equivalence under `tailSetoid`, transposed-incidence equation
`A_n μ^{(n+1)} = μ^{(n)}`, and unique Ionescu–Tulcea trajectory reconstruction from Section 2.2
of `arXiv:2210.14059`, formalized under standard Lean axioms.

## Main declarations

- `GenBratteliDiagram.IsTailInvariant`, `GenBratteliDiagram.tailVector`,
  `GenBratteliDiagram.isTailInvariant_iff_isMeasurePreserving_tailSetoid`: tail-invariant Borel
  measures, level vectors `μ^{(n)}`, vertex-cylinder dimension formula, and equivalence with
  pseudogroup invariance under `tailSetoid`.
- `GenBratteliDiagram.IsTailInvariant.tsum_incidence_mul_tailVector`,
  `GenBratteliDiagram.existsUnique_tailInvariant_measure`,
  `GenBratteliDiagram.existsUnique_tailInvariant_probMeasure`: transposed-incidence equation
  `A_n μ^{(n+1)} = μ^{(n)}` and unique Kolmogorov/Ionescu–Tulcea reconstruction.

## Source correspondence

Corresponds to `IFS.tex` Section 2.2 (`\label{ss_measures}`,
Definition 2.7, Theorem 2.8, and equations `(2.3)`–`(2.5)`):
- `\label{def tail inv m}`, `\label{eq_inv measures}`, `\label{eq def og mu(n)}` ↔
  `GenBratteliDiagram.IsTailInvariant`, `GenBratteliDiagram.tailVector`,
  `GenBratteliDiagram.IsTailInvariant.measure_cylinder_eq_tailVector`,
  `GenBratteliDiagram.IsTailInvariant.measure_vertCylinder`,
  `GenBratteliDiagram.isTailInvariant_iff_isMeasurePreserving_tailSetoid`.
- `\label{thm inv measures}`, `\label{eq_inv meas via A_n}` ↔
  `GenBratteliDiagram.IsTailInvariant.tsum_tailVector_outEdges`,
  `GenBratteliDiagram.IsTailInvariant.tsum_incidence_mul_tailVector`,
  `GenBratteliDiagram.existsUnique_tailInvariant_measure`,
  `GenBratteliDiagram.existsUnique_tailInvariant_probMeasure`.
-/

@[expose] public section

open Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped Topology BigOperators ENNReal NNReal

universe u v

namespace Papers.arxiv_2210_14059

namespace GenBratteliDiagram

/-! ### 1. Cylinder Identities, Uniqueness, Non-Atomicity, and Tail-Invariant Measures -/

section TailInvariant
variable (B : GenBratteliDiagram.{u, v})

private lemma continuous_edge_coord (n : ℕ) :
    @Continuous _ _ inferInstance ⊥ (fun x : B.PathSpace ↦ x.edge n) := by
  let _ (k : ℕ) : TopologicalSpace (B.E k) := ⊥
  exact (continuous_apply n).comp B.isClosedEmbedding_edge.continuous

/-- Every cylinder set decomposes as the disjoint union of its one-step outgoing extensions. -/
theorem cylinder_eq_iUnion_snoc {n : ℕ} (p : B.RootPath n) :
    B.cylinder p = ⋃ e : B.outEdges n p.target, B.cylinder (p.snoc e.1 e.2.symm) := by
  ext x; simp only [mem_cylinder_iff, mem_iUnion]
  refine ⟨fun hx ↦ ?_, fun ⟨e, hx⟩ ↦ ?_⟩
  · have hs : B.s n (x.edge n) = p.target := by rw [x.src_edge n, ← x.prefixPath_target n, hx]
    refine ⟨⟨x.edge n, hs⟩, ?_⟩
    conv_lhs => rw [← (x.prefixPath (n + 1)).snoc_init_last]
    exact RootPath.ext_edge (by simp [hx]) fun k ↦
      Fin.lastCases (by simp) (fun j ↦ by simp [hx]) k
  · rw [← x.prefixPath_take (Nat.le_succ n), hx]; exact RootPath.init_snoc p e.1 e.2.symm

/-- Countable additivity of any Borel measure across the one-step outgoing extensions of `[p]`. -/
theorem measure_cylinder_eq_tsum_snoc (μ : Measure B.PathSpace) {n : ℕ} (p : B.RootPath n) :
    μ (B.cylinder p) = ∑' e : B.outEdges n p.target, μ (B.cylinder (p.snoc e.1 e.2.symm)) := by
  have hdisj : Pairwise (Disjoint on fun e : B.outEdges n p.target ↦
      B.cylinder (p.snoc e.1 e.2.symm)) := fun _ _ hne ↦
    B.cylinder_disjoint_of_ne fun heq ↦ hne <| Subtype.ext <| by
      simpa using congrArg (fun r : B.RootPath (n + 1) ↦ r.edge (Fin.last n)) heq
  conv_lhs => rw [B.cylinder_eq_iUnion_snoc p]
  exact measure_iUnion hdisj fun _ ↦ B.measurableSet_cylinder _

/-- Summing a vertex function over outgoing edges from `w` equals summing against the `n`-th
transposed incidence column `v ↦ B.incidence n v w`. -/
theorem tsum_outEdges_eq_tsum_incidence (n : ℕ) (w : B.V) (f : B.V → ℝ≥0∞) :
    ∑' e : B.outEdges n w, f (B.r n e.1) = ∑' v : B.V, (B.incidence n v w : ℝ≥0∞) * f v := by
  let eqv : (Σ v : B.V, {e : B.E n // B.s n e = w ∧ B.r n e = v}) ≃ B.outEdges n w :=
    { toFun := fun p ↦ ⟨p.2.1, p.2.2.1⟩, invFun := fun e ↦ ⟨B.r n e.1, ⟨e.1, e.2, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, _, hr⟩⟩ ↦ by subst hr; rfl, right_inv := fun _ ↦ rfl }
  have h1 : (∑' p : (Σ v : B.V, {e : B.E n // B.s n e = w ∧ B.r n e = v}), f p.1) =
      ∑' e : B.outEdges n w, f (B.r n e.1) := by
    have h := Equiv.tsum_eq eqv fun e ↦ f (B.r n e.1)
    refine Eq.trans ?_ h
    refine tsum_congr fun ⟨v, ⟨e, he, hr⟩⟩ ↦ ?_
    change f v = f (B.r n e)
    rw [hr]
  have h2 : (∑' p : (Σ v : B.V, {e : B.E n // B.s n e = w ∧ B.r n e = v}), f p.1) =
      ∑' (v : B.V) (_ : {e : B.E n // B.s n e = w ∧ B.r n e = v}), f v :=
    tsum_sigma fun v _ ↦ f v
  rw [← h1, h2]; refine tsum_congr fun v ↦ ?_
  classical
  let _ : Fintype {e : B.E n // B.s n e = w ∧ B.r n e = v} := Fintype.ofFinite _
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, B.incidence_def n v w,
    Nat.card_eq_fintype_card]

/-- Every cylinder set has finite `μ`-measure iff every level-`0` vertex cylinder does. -/
theorem forall_cylinder_lt_top_iff (μ : Measure B.PathSpace) :
    (∀ (n : ℕ) (p : B.RootPath n), μ (B.cylinder p) < ⊤) ↔
      ∀ v : B.V, μ (B.vertCylinder 0 v) < ⊤ := by
  refine ⟨fun h v ↦ B.cylinder_nil_eq_vertCylinder_zero v ▸ h 0 (RootPath.nil B v), fun h n p ↦ ?_⟩
  refine (measure_mono ?_).trans_lt (h p.start)
  rw [← B.cylinder_nil_eq_vertCylinder_zero p.start, ← p.take_zero]
  exact B.cylinder_subset_cylinder_take (Nat.zero_le n) p

/-- If every level-`0` vertex cylinder has finite measure, `μ` is `σ`-finite. -/
theorem sigmaFinite_of_forall_vertCylinder_zero_lt_top {μ : Measure B.PathSpace}
    (hfin : ∀ v : B.V, μ (B.vertCylinder 0 v) < ⊤) : SigmaFinite μ := by
  obtain ⟨γ, hγ⟩ := exists_surjective_nat B.V
  exact ⟨⟨{ set := fun k ↦ B.vertCylinder 0 (γ k), set_mem := fun _ ↦ trivial
            finite := fun k ↦ hfin (γ k), spanning := eq_univ_of_forall fun x ↦
              let ⟨k, hk⟩ := hγ (x.vert 0); mem_iUnion.2 ⟨k, hk.symm⟩ }⟩⟩

/-- Two Borel measures on `B.PathSpace` with finite level-`0` vertex-cylinder masses coincide
whenever they agree on all cylinder sets. -/
theorem measure_ext_of_cylinder {μ₁ μ₂ : Measure B.PathSpace}
    (hfin : ∀ v : B.V, μ₁ (B.vertCylinder 0 v) < ⊤)
    (hcyl : ∀ (n : ℕ) (p : B.RootPath n), μ₁ (B.cylinder p) = μ₂ (B.cylinder p)) : μ₁ = μ₂ := by
  have hres : ∀ v₀ : B.V, μ₁.restrict (B.vertCylinder 0 v₀) =
      μ₂.restrict (B.vertCylinder 0 v₀) := fun v₀ ↦ by
    have _ : IsFiniteMeasure (μ₁.restrict (B.vertCylinder 0 v₀)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin v₀⟩
    refine ext_of_generate_finite B.cylinderPiSystem B.borel_eq_generateFrom_cylinderPiSystem
      B.isPiSystem_cylinderPiSystem (fun S hS ↦ ?_) ?_
    · rcases hS with rfl | ⟨m, r, rfl⟩
      · simp
      · simp only [Measure.restrict_apply (B.measurableSet_cylinder r),
          ← B.cylinder_nil_eq_vertCylinder_zero v₀, inter_comm (B.cylinder r)]
        by_cases hs : r.start = v₀
        · have ht : r.take 0 (Nat.zero_le m) = RootPath.nil B v₀ := by rw [r.take_zero, hs]
          rw [B.cylinder_inter_eq_of_take_eq (Nat.zero_le m) ht, hcyl m r]
        · have ht : r.take 0 (Nat.zero_le m) ≠ RootPath.nil B v₀ := fun h ↦
            hs (by simpa using congrArg RootPath.start h)
          rw [B.cylinder_inter_eq_empty_of_take_ne (Nat.zero_le m) ht, measure_empty, measure_empty]
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ,
        ← B.cylinder_nil_eq_vertCylinder_zero v₀, hcyl 0 (RootPath.nil B v₀)]
  ext A hA
  have hpart : A = ⋃ v₀ : B.V, A ∩ B.vertCylinder 0 v₀ := by
    rw [← inter_iUnion, B.iUnion_vertCylinder_eq_univ 0, inter_univ]
  have hdisj : Pairwise (Disjoint on fun v₀ : B.V ↦ A ∩ B.vertCylinder 0 v₀) :=
    fun _ _ hne ↦ (B.pairwise_disjoint_vertCylinder 0 hne).mono inter_subset_right
      inter_subset_right
  have hmeas : ∀ v₀ : B.V, MeasurableSet (A ∩ B.vertCylinder 0 v₀) :=
    fun v₀ ↦ hA.inter (B.measurableSet_vertCylinder 0 v₀)
  calc
    μ₁ A = ∑' v₀ : B.V, μ₁ (A ∩ B.vertCylinder 0 v₀) := by
      conv_lhs => rw [hpart]; exact measure_iUnion hdisj hmeas
    _ = ∑' v₀ : B.V, μ₂ (A ∩ B.vertCylinder 0 v₀) := tsum_congr fun v₀ ↦ by
      rw [← Measure.restrict_apply hA, hres v₀, Measure.restrict_apply hA]
    _ = μ₂ A := by
      conv_rhs => rw [hpart]
      exact (measure_iUnion (μ := μ₂) hdisj hmeas).symm

/-- A Borel measure on `B.PathSpace` vanishes on singletons whenever the measure of the prefix
cylinders of each infinite path tends to `0`. -/
theorem nullSingletonClass_of_tendsto_cylinder {μ : Measure B.PathSpace}
    (htend : ∀ x : B.PathSpace, Tendsto (fun n : ℕ ↦ μ (B.cylinder (x.prefixPath n))) atTop (𝓝 0)) :
    NullSingletonClass μ where
  measure_singleton x := le_antisymm
    (ge_of_tendsto' (htend x) fun _ ↦ measure_mono (singleton_subset_iff.2 rfl)) bot_le

/-- A Borel measure `μ` on `B.PathSpace` is tail-invariant if cylinder sets with the same terminal
vertex have equal `μ`-measure at every level. -/
def IsTailInvariant (μ : Measure B.PathSpace) : Prop :=
  ∀ (n : ℕ) (p₁ p₂ : B.RootPath n), p₁.target = p₂.target → μ (B.cylinder p₁) = μ (B.cylinder p₂)

/-- Definitional unfolding of `GenBratteliDiagram.IsTailInvariant`. -/
theorem isTailInvariant_def (μ : Measure B.PathSpace) :
    B.IsTailInvariant μ = ∀ (n : ℕ) (p₁ p₂ : B.RootPath n),
      p₁.target = p₂.target → μ (B.cylinder p₁) = μ (B.cylinder p₂) := rfl

/-- Logical characterization of `GenBratteliDiagram.IsTailInvariant`. -/
@[simp, grind =]
theorem isTailInvariant_iff {μ : Measure B.PathSpace} :
    B.IsTailInvariant μ ↔ ∀ (n : ℕ) (p₁ p₂ : B.RootPath n),
      p₁.target = p₂.target → μ (B.cylinder p₁) = μ (B.cylinder p₂) := Iff.rfl

/-- Sequence of non-negative level vectors `μ^{(n)}_v = μ([e])` associated with `μ`. -/
noncomputable def tailVector (μ : Measure B.PathSpace) (n : ℕ) (v : B.V) : ℝ≥0∞ :=
  μ (B.cylinder (Classical.choice (B.instNonemptyFinPath n v)).1)

/-- Definitional unfolding of `GenBratteliDiagram.tailVector`. -/
theorem tailVector_def (μ : Measure B.PathSpace) (n : ℕ) (v : B.V) :
    B.tailVector μ n v = μ (B.cylinder (Classical.choice (B.instNonemptyFinPath n v)).1) := rfl

/-- For a tail-invariant measure `μ`, `μ (B.cylinder p) = B.tailVector μ n p.target`. -/
theorem IsTailInvariant.measure_cylinder_eq_tailVector {B : GenBratteliDiagram.{u, v}}
    {μ : Measure B.PathSpace} (h : B.IsTailInvariant μ) {n : ℕ} (p : B.RootPath n) :
    μ (B.cylinder p) = B.tailVector μ n p.target :=
  let q := Classical.choice (B.instNonemptyFinPath n p.target)
  h n p q.1 q.2.symm

/-- At level `0`, `B.tailVector μ 0 v` equals `μ (B.vertCylinder 0 v)`. -/
@[simp, grind =]
theorem tailVector_zero (μ : Measure B.PathSpace) (v : B.V) :
    B.tailVector μ 0 v = μ (B.vertCylinder 0 v) := by
  rw [tailVector_def]
  have hq : Classical.choice (B.instNonemptyFinPath 0 v) = default := Subsingleton.elim _ _
  rw [hq]; exact congrArg μ (B.cylinder_nil_eq_vertCylinder_zero v)

/-- For a tail-invariant measure `μ`, `μ (B.vertCylinder n v) = B.dim n v * B.tailVector μ n v`. -/
theorem IsTailInvariant.measure_vertCylinder {B : GenBratteliDiagram.{u, v}}
    {μ : Measure B.PathSpace} (h : B.IsTailInvariant μ) (n : ℕ) (v : B.V) :
    μ (B.vertCylinder n v) = (B.dim n v : ℝ≥0∞) * B.tailVector μ n v := by
  classical
  let _ : Fintype (B.FinPath n v) := Fintype.ofFinite (B.FinPath n v)
  have hdisj : Pairwise (Disjoint on fun p : B.FinPath n v ↦ B.cylinder p.1) :=
    fun _ _ hne ↦ B.cylinder_disjoint_of_ne (Subtype.coe_ne_coe.2 hne)
  rw [B.vertCylinder_eq_iUnion_finPath n v,
    measure_iUnion hdisj fun p ↦ B.measurableSet_cylinder p.1, tsum_fintype]
  have hterm : ∀ p : B.FinPath n v, μ (B.cylinder p.1) = B.tailVector μ n v := fun p ↦ by
    rw [h.measure_cylinder_eq_tailVector p.1, p.2]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, B.dim_def n v,
    Nat.card_eq_fintype_card]

/-- A tail-invariant measure with finite level-`0` tail-vector entries is `σ`-finite. -/
theorem IsTailInvariant.sigmaFinite_of_forall_tailVector_zero_lt_top {B : GenBratteliDiagram.{u, v}}
    {μ : Measure B.PathSpace} (_ : B.IsTailInvariant μ)
    (hfin : ∀ v : B.V, B.tailVector μ 0 v < ⊤) : SigmaFinite μ :=
  B.sigmaFinite_of_forall_vertCylinder_zero_lt_top fun v ↦ by simpa using hfin v

/-- A tail-invariant measure assigning finite mass to every cylinder set is `σ`-finite. -/
theorem IsTailInvariant.sigmaFinite_of_forall_cylinder_lt_top {B : GenBratteliDiagram.{u, v}}
    {μ : Measure B.PathSpace} (_ : B.IsTailInvariant μ)
    (hfin : ∀ (n : ℕ) (p : B.RootPath n), μ (B.cylinder p) < ⊤) : SigmaFinite μ :=
  B.sigmaFinite_of_forall_vertCylinder_zero_lt_top ((B.forall_cylinder_lt_top_iff μ).1 hfin)

private noncomputable def replacePrefixOnVert {N : ℕ} {v : B.V} (q : B.FinPath N v)
    (x : B.PathSpace) : B.PathSpace := by
  classical exact if hx : x.vert N = v then x.replacePrefix ⟨q.1, q.2.trans hx.symm⟩ else x

private lemma replacePrefixOnVert_of_mem {N : ℕ} {v : B.V} (q : B.FinPath N v) {x : B.PathSpace}
    (hx : x.vert N = v) :
    B.replacePrefixOnVert q x = x.replacePrefix ⟨q.1, q.2.trans hx.symm⟩ := by
  classical simp [replacePrefixOnVert, hx]

private lemma replacePrefixOnVert_of_not_mem {N : ℕ} {v : B.V} (q : B.FinPath N v)
    {x : B.PathSpace} (hx : x.vert N ≠ v) : B.replacePrefixOnVert q x = x := by
  classical simp [replacePrefixOnVert, hx]

private lemma continuous_replacePrefixOnVert {N : ℕ} {v : B.V} (q : B.FinPath N v) :
    Continuous (B.replacePrefixOnVert q) := by
  let _ (k : ℕ) : TopologicalSpace (B.E k) := ⊥
  have hind : Topology.IsInducing (PathSpace.edge : B.PathSpace → ∀ k, B.E k) :=
    B.isClosedEmbedding_edge.isEmbedding.isInducing
  rw [hind.continuous_iff, continuous_pi_iff]
  intro k; rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ B.vertCylinder N v
  · have hmem : B.vertCylinder N v ∈ 𝓝 x := (B.isClopen_vertCylinder N v).isOpen.mem_nhds hx
    by_cases hk : k < N
    · refine (continuousAt_const (y := q.1.edge ⟨k, hk⟩)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hmem fun y hy ↦ ?_)
      change (B.replacePrefixOnVert q y).edge k = q.1.edge ⟨k, hk⟩
      rw [B.replacePrefixOnVert_of_mem q hy, PathSpace.replacePrefix_edge_of_lt _ _ hk]
    · refine (B.continuous_edge_coord k).continuousAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem hmem fun y hy ↦ ?_)
      change (B.replacePrefixOnVert q y).edge k = y.edge k
      rw [B.replacePrefixOnVert_of_mem q hy,
        PathSpace.replacePrefix_edge_of_ge _ _ (Nat.le_of_not_lt hk)]
  · have hmem : (B.vertCylinder N v)ᶜ ∈ 𝓝 x :=
      (B.isClopen_vertCylinder N v).compl.isOpen.mem_nhds hx
    refine (B.continuous_edge_coord k).continuousAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun y hy ↦ ?_)
    change (B.replacePrefixOnVert q y).edge k = y.edge k
    rw [B.replacePrefixOnVert_of_not_mem q hy]

private lemma mem_cylinder_replacePrefixOnVert {N : ℕ} {v : B.V} (q₁ q₂ : B.FinPath N v)
    {x : B.PathSpace} (hx : x ∈ B.cylinder q₁.1) :
    B.replacePrefixOnVert q₂ x ∈ B.cylinder q₂.1 := by
  have hv : x.vert N = v := by rw [← x.prefixPath_target N, mem_cylinder_iff.1 hx, q₁.2]
  rw [mem_cylinder_iff, B.replacePrefixOnVert_of_mem q₂ hv]
  exact x.replacePrefix_prefixPath ⟨q₂.1, q₂.2.trans hv.symm⟩

private lemma replacePrefixOnVert_left_inv {N : ℕ} {v : B.V} (q₁ q₂ : B.FinPath N v)
    {x : B.PathSpace} (hx : x ∈ B.cylinder q₁.1) :
    B.replacePrefixOnVert q₁ (B.replacePrefixOnVert q₂ x) = x := by
  have hv : x.vert N = v := by rw [← x.prefixPath_target N, mem_cylinder_iff.1 hx, q₁.2]
  have hy := B.mem_cylinder_replacePrefixOnVert q₁ q₂ hx
  have hvy : (B.replacePrefixOnVert q₂ x).vert N = v := by
    rw [← (B.replacePrefixOnVert q₂ x).prefixPath_target N, mem_cylinder_iff.1 hy, q₂.2]
  refine PathSpace.ext_edge fun k ↦ ?_
  rw [B.replacePrefixOnVert_of_mem q₁ hvy]
  by_cases hk : k < N
  · rw [PathSpace.replacePrefix_edge_of_lt _ _ hk]
    exact (congrArg (fun r : B.RootPath N ↦ r.edge ⟨k, hk⟩) (mem_cylinder_iff.1 hx)).symm
  · rw [PathSpace.replacePrefix_edge_of_ge _ _ (Nat.le_of_not_lt hk),
      B.replacePrefixOnVert_of_mem q₂ hv,
      PathSpace.replacePrefix_edge_of_ge _ _ (Nat.le_of_not_lt hk)]

private noncomputable def prefixSwapPartialBorelEquiv {N : ℕ} {v : B.V} (q₁ q₂ : B.FinPath N v) :
    B.tailSetoid.PartialBorelEquiv where
  toPartialEquiv :=
    { toFun := B.replacePrefixOnVert q₂, invFun := B.replacePrefixOnVert q₁
      source := B.cylinder q₁.1, target := B.cylinder q₂.1
      map_source' := fun _ hx ↦ B.mem_cylinder_replacePrefixOnVert q₁ q₂ hx
      map_target' := fun _ hy ↦ B.mem_cylinder_replacePrefixOnVert q₂ q₁ hy
      left_inv' := fun _ hx ↦ B.replacePrefixOnVert_left_inv q₁ q₂ hx
      right_inv' := fun _ hy ↦ B.replacePrefixOnVert_left_inv q₂ q₁ hy }
  measurableSet_source := B.measurableSet_cylinder q₁.1
  measurableSet_target := B.measurableSet_cylinder q₂.1
  measurable_toFun := (B.continuous_replacePrefixOnVert q₂).measurable.comp measurable_subtype_coe
  measurable_invFun := (B.continuous_replacePrefixOnVert q₁).measurable.comp measurable_subtype_coe
  rel_toFun x hx := by
    have hv : x.vert N = v := by rw [← x.prefixPath_target N, mem_cylinder_iff.1 hx, q₁.2]
    rw [B.replacePrefixOnVert_of_mem q₂ hv]
    exact B.tailSetoid_replacePrefix x ⟨q₂.1, q₂.2.trans hv.symm⟩

/-- Every Borel measure preserved by `B.tailSetoid` is tail-invariant. -/
theorem isTailInvariant_of_isMeasurePreserving_tailSetoid {μ : Measure B.PathSpace}
    (hmp : B.tailSetoid.IsMeasurePreserving μ) : B.IsTailInvariant μ := fun _ p₁ p₂ ht ↦
  (hmp.measure_target_eq_measure_source
    (B.prefixSwapPartialBorelEquiv ⟨p₁, rfl⟩ ⟨p₂, ht.symm⟩)).symm

private lemma measure_image_replacePrefixOnVert {μ : Measure B.PathSpace}
    (hinv : B.IsTailInvariant μ) (hfin : ∀ w : B.V, μ (B.vertCylinder 0 w) < ⊤)
    {N : ℕ} {v : B.V} (q₁ q₂ : B.FinPath N v) {D : Set B.PathSpace}
    (hD : MeasurableSet D) (hsub : D ⊆ B.cylinder q₁.1) :
    μ (B.replacePrefixOnVert q₂ '' D) = μ D := by
  have hg_meas : Measurable (B.replacePrefixOnVert q₁) :=
    (B.continuous_replacePrefixOnVert q₁).measurable
  let μ₁ := μ.restrict (B.cylinder q₁.1)
  let μ₂ := (μ.restrict (B.cylinder q₂.1)).map (B.replacePrefixOnVert q₁)
  have _ : IsFiniteMeasure μ₁ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact ((B.forall_cylinder_lt_top_iff μ).2 hfin) N q₁.1⟩
  have hμeq : μ₁ = μ₂ := by
    refine ext_of_generate_finite B.cylinderPiSystem B.borel_eq_generateFrom_cylinderPiSystem
      B.isPiSystem_cylinderPiSystem (fun S hS ↦ ?_) ?_
    · rcases hS with rfl | ⟨m, r, rfl⟩
      · simp [μ₁, μ₂]
      · rw [Measure.restrict_apply (B.measurableSet_cylinder r),
          Measure.map_apply hg_meas (B.measurableSet_cylinder r),
          Measure.restrict_apply ((B.measurableSet_cylinder r).preimage hg_meas)]
        rcases le_or_gt m N with hle | hlt
        · by_cases htake : q₁.1.take m hle = r
          · have hsub₁ : B.cylinder q₁.1 ⊆ B.cylinder r :=
              htake ▸ B.cylinder_subset_cylinder_take hle q₁.1
            have hsub₂ : B.cylinder q₂.1 ⊆ B.replacePrefixOnVert q₁ ⁻¹' B.cylinder r :=
              fun _ hy ↦ hsub₁ (B.mem_cylinder_replacePrefixOnVert q₂ q₁ hy)
            rw [inter_eq_right.2 hsub₁, inter_eq_right.2 hsub₂]
            exact hinv N q₁.1 q₂.1 (q₁.2.trans q₂.2.symm)
          · have hinter : B.cylinder r ∩ B.cylinder q₁.1 = ∅ :=
              B.cylinder_inter_eq_empty_of_take_ne hle htake
            rw [hinter, measure_empty]
            have hemp : B.replacePrefixOnVert q₁ ⁻¹' B.cylinder r ∩ B.cylinder q₂.1 = ∅ :=
              eq_empty_of_forall_notMem fun y ⟨hyr, hyq⟩ ↦ htake <| by
                have hy₁ := B.mem_cylinder_replacePrefixOnVert q₂ q₁ hyq
                rw [← mem_cylinder_iff.1 hy₁, (B.replacePrefixOnVert q₁ y).prefixPath_take hle,
                  mem_cylinder_iff.1 hyr]
            rw [hemp, measure_empty]
        · have hle : N ≤ m := hlt.le
          by_cases htake : r.take N hle = q₁.1
          · have hsub₁ : B.cylinder r ⊆ B.cylinder q₁.1 :=
              htake ▸ B.cylinder_subset_cylinder_take hle r
            rw [inter_eq_left.2 hsub₁]
            let r' : B.RootPath m := (B.replacePrefixOnVert q₂ r.extend).prefixPath m
            have hrext_q₁ : r.extend ∈ B.cylinder q₁.1 := hsub₁ r.extend_prefixPath
            have hrext_vert : r.extend.vert N = v := by
              rw [← r.extend.prefixPath_target N, mem_cylinder_iff.1 hrext_q₁, q₁.2]
            have hr'_tgt : r'.target = r.target := by
              obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
              have hm : m = N + d + 1 := by omega
              subst hm
              have hfext : B.replacePrefixOnVert q₂ r.extend =
                  r.extend.replacePrefix ⟨q₂.1, q₂.2.trans hrext_vert.symm⟩ :=
                B.replacePrefixOnVert_of_mem q₂ hrext_vert
              change B.r (N + d) ((B.replacePrefixOnVert q₂ r.extend).edge (N + d)) = r.target
              rw [hfext, PathSpace.replacePrefix_edge_of_ge _ _ (Nat.le_add_right N d)]
              have hrext_eq : r.extend.edge (N + d) = r.edge (Fin.last (N + d)) :=
                congrArg (fun p : B.RootPath (N + d + 1) ↦ p.edge (Fin.last (N + d)))
                  r.extend_prefixPath
              rw [hrext_eq, ← r.target_succ]
            have hpre : B.replacePrefixOnVert q₁ ⁻¹' B.cylinder r ∩ B.cylinder q₂.1 =
                B.cylinder r' := by
              ext y; simp only [mem_inter_iff, mem_preimage, mem_cylinder_iff]
              refine ⟨fun ⟨hyr, hyq⟩ ↦ ?_, fun hyr' ↦ ?_⟩
              · have hvy : y.vert N = v := by rw [← y.prefixPath_target N, hyq, q₂.2]
                refine RootPath.ext_edge_of_pos (Nat.lt_of_le_of_lt (Nat.zero_le N) hlt) fun k ↦ ?_
                rw [PathSpace.prefixPath_edge]
                by_cases hk : k.1 < N
                · exact (congrArg (fun p : B.RootPath N ↦ p.edge ⟨k.1, hk⟩) hyq).trans
                    (congrArg (fun p : B.RootPath N ↦ p.edge ⟨k.1, hk⟩)
                      (B.mem_cylinder_replacePrefixOnVert q₁ q₂ hrext_q₁)).symm
                · have hge : N ≤ k.1 := Nat.le_of_not_lt hk
                  have h1 : (B.replacePrefixOnVert q₁ y).edge k.1 = r.edge k :=
                    congrArg (fun p : B.RootPath m ↦ p.edge k) hyr
                  rw [B.replacePrefixOnVert_of_mem q₁ hvy,
                    PathSpace.replacePrefix_edge_of_ge _ _ hge] at h1
                  have h2 : (B.replacePrefixOnVert q₂ r.extend).edge k.1 = r.edge k := by
                    rw [B.replacePrefixOnVert_of_mem q₂ hrext_vert,
                      PathSpace.replacePrefix_edge_of_ge _ _ hge]
                    exact congrArg (fun p : B.RootPath m ↦ p.edge k) r.extend_prefixPath
                  exact h1.trans h2.symm
              · have hyq : y ∈ B.cylinder q₂.1 := by
                  rw [mem_cylinder_iff, ← y.prefixPath_take hle, hyr']
                  exact B.mem_cylinder_replacePrefixOnVert q₁ q₂ hrext_q₁
                have hvy : y.vert N = v := by
                  rw [← y.prefixPath_target N, mem_cylinder_iff.1 hyq, q₂.2]
                refine ⟨RootPath.ext_edge_of_pos (Nat.lt_of_le_of_lt (Nat.zero_le N) hlt)
                  fun k ↦ ?_, hyq⟩
                rw [PathSpace.prefixPath_edge, B.replacePrefixOnVert_of_mem q₁ hvy]
                by_cases hk : k.1 < N
                · rw [PathSpace.replacePrefix_edge_of_lt _ _ hk]
                  exact (congrArg (fun p : B.RootPath N ↦ p.edge ⟨k.1, hk⟩) htake).symm
                · have hge : N ≤ k.1 := Nat.le_of_not_lt hk
                  rw [PathSpace.replacePrefix_edge_of_ge _ _ hge]
                  have h1 := congrArg (fun p : B.RootPath m ↦ p.edge k) hyr'
                  have h2 : (B.replacePrefixOnVert q₂ r.extend).edge k.1 = r.edge k := by
                    rw [B.replacePrefixOnVert_of_mem q₂ hrext_vert,
                      PathSpace.replacePrefix_edge_of_ge _ _ hge]
                    exact congrArg (fun p : B.RootPath m ↦ p.edge k) r.extend_prefixPath
                  exact h1.trans h2
            rw [hpre]; exact hinv m r r' hr'_tgt.symm
          · rw [inter_comm (B.cylinder r),
              B.cylinder_inter_eq_empty_of_take_ne hle htake, measure_empty]
            have hemp : B.replacePrefixOnVert q₁ ⁻¹' B.cylinder r ∩ B.cylinder q₂.1 = ∅ :=
              eq_empty_of_forall_notMem fun y ⟨hyr, hyq⟩ ↦ htake <| by
                have hy₁ := B.mem_cylinder_replacePrefixOnVert q₂ q₁ hyq
                rw [← mem_cylinder_iff.1 hyr, (B.replacePrefixOnVert q₁ y).prefixPath_take hle,
                  mem_cylinder_iff.1 hy₁]
            rw [hemp, measure_empty]
    · rw [Measure.restrict_apply_univ, Measure.map_apply hg_meas MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply_univ]
      exact hinv N q₁.1 q₂.1 (q₁.2.trans q₂.2.symm)
  have heval := congrArg (fun ν : Measure B.PathSpace ↦ ν D) hμeq
  dsimp only [μ₁, μ₂] at heval
  rw [Measure.restrict_apply hD, inter_eq_left.2 hsub, Measure.map_apply hg_meas hD,
    Measure.restrict_apply (hD.preimage hg_meas)] at heval
  have himg : B.replacePrefixOnVert q₁ ⁻¹' D ∩ B.cylinder q₂.1 = B.replacePrefixOnVert q₂ '' D := by
    ext y; simp only [mem_inter_iff, mem_preimage, mem_image]
    refine ⟨fun ⟨hyd, hyq⟩ ↦ ⟨B.replacePrefixOnVert q₁ y, hyd,
      B.replacePrefixOnVert_left_inv q₂ q₁ hyq⟩, ?_⟩
    rintro ⟨x, hxD, rfl⟩
    refine ⟨?_, B.mem_cylinder_replacePrefixOnVert q₁ q₂ (hsub hxD)⟩
    rwa [B.replacePrefixOnVert_left_inv q₁ q₂ (hsub hxD)]
  rw [← himg]; exact heval.symm

/-- Every tail-invariant Borel measure with finite level-`0` vertex-cylinder masses is preserved by
the full pseudogroup of `B.tailSetoid`. -/
theorem IsTailInvariant.isMeasurePreserving_tailSetoid {B : GenBratteliDiagram.{u, v}}
    {μ : Measure B.PathSpace} (hinv : B.IsTailInvariant μ)
    (hfin : ∀ v : B.V, μ (B.vertCylinder 0 v) < ⊤) :
    B.tailSetoid.IsMeasurePreserving μ := by
  classical
  intro θ C hC hsub
  let Idx := Σ (N : ℕ) (v : B.V), B.FinPath N v × B.FinPath N v
  have _ : Nonempty Idx :=
    let ⟨v⟩ := B.nonempty_V; let ⟨p⟩ := B.instNonemptyFinPath 0 v; ⟨⟨0, v, p, p⟩⟩
  obtain ⟨γ, hγ⟩ := exists_surjective_nat Idx
  let inc : C → θ.source := fun x ↦ ⟨x.1, hsub x.2⟩
  let fC : C → B.PathSpace := fun x ↦ θ (inc x)
  have hfC : Measurable fC := θ.measurable_toFun.comp (Measurable.subtype_mk measurable_subtype_coe)
  let piece : ℕ → Set C := fun k ↦
    {x : C | x.1 ∈ B.cylinder (γ k).2.2.1.1 ∧ fC x = B.replacePrefixOnVert (γ k).2.2.2 x.1}
  have hpiece_meas : ∀ k, MeasurableSet (piece k) := fun k ↦
    ((B.measurableSet_cylinder _).preimage measurable_subtype_coe).inter
      (measurableSet_eq_fun hfC
        ((B.continuous_replacePrefixOnVert _).measurable.comp measurable_subtype_coe))
  let D : ℕ → Set C := fun k ↦ piece k \ ⋃ j : Fin k, piece j.1
  have hD_meas : ∀ k, MeasurableSet (D k) := fun k ↦
    (hpiece_meas k).diff (MeasurableSet.iUnion fun j : Fin k ↦ hpiece_meas j.1)
  let Cseq : ℕ → Set B.PathSpace := fun k ↦ Subtype.val '' D k
  have hCseq_meas : ∀ k, MeasurableSet (Cseq k) := fun k ↦
    (MeasurableEmbedding.subtype_coe hC).measurableSet_image.2 (hD_meas k)
  have hCseq_sub : ∀ k, Cseq k ⊆ C := fun _ ↦ by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hCseq_cyl : ∀ k, Cseq k ⊆ B.cylinder (γ k).2.2.1.1 := fun _ ↦ by
    rintro _ ⟨x, hx, rfl⟩; exact hx.1.1
  have hCseq_disj : Pairwise (Disjoint on Cseq) := fun i j hij ↦ by
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨x, hxi, rfl⟩ ⟨y, hyj, hxy⟩
    obtain rfl : x = y := Subtype.ext hxy.symm
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hyj.2 (mem_iUnion.2 ⟨⟨i, hlt⟩, hxi.1⟩)
    · exact hxi.2 (mem_iUnion.2 ⟨⟨j, hgt⟩, hyj.1⟩)
  have hCseq_union : ⋃ k, Cseq k = C := by
    refine Subset.antisymm (iUnion_subset hCseq_sub) fun x hx ↦ ?_
    obtain ⟨N, hN⟩ := θ.rel_apply (hsub hx)
    have hv : (θ x).vert N = x.vert N := by
      rw [← (θ x).src_edge N, ← hN N le_rfl, x.src_edge N]
    let q₁ : B.FinPath N (x.vert N) := x.finPrefix N
    let q₂ : B.FinPath N (x.vert N) := ⟨(θ x).prefixPath N, ((θ x).prefixPath_target N).trans hv⟩
    obtain ⟨m, hm⟩ := hγ ⟨N, x.vert N, q₁, q₂⟩
    have hmem_m : (⟨x, hx⟩ : C) ∈ piece m := by
      dsimp only [piece]; rw [hm]
      refine ⟨show x ∈ B.cylinder (x.prefixPath N) from rfl, ?_⟩
      change θ x = B.replacePrefixOnVert q₂ x
      rw [B.replacePrefixOnVert_of_mem q₂ rfl]
      refine PathSpace.ext_edge fun k ↦ ?_
      by_cases hk : k < N
      · rw [PathSpace.replacePrefix_edge_of_lt _ _ hk]; rfl
      · rw [PathSpace.replacePrefix_edge_of_ge _ _ (Nat.le_of_not_lt hk)]
        exact (hN k (Nat.le_of_not_lt hk)).symm
    have hex : ∃ k : ℕ, (⟨x, hx⟩ : C) ∈ piece k := ⟨m, hmem_m⟩
    refine mem_iUnion.2 ⟨Nat.find hex, ⟨x, hx⟩, ⟨Nat.find_spec hex, ?_⟩, rfl⟩
    intro hmem; obtain ⟨j, hj⟩ := mem_iUnion.1 hmem; exact Nat.find_min hex j.2 hj
  have himg_eq : ∀ k, θ.toPartialEquiv '' Cseq k = B.replacePrefixOnVert (γ k).2.2.2 '' Cseq k :=
    fun k ↦ by
      ext y; simp only [Setoid.PartialBorelEquiv.coe_toPartialEquiv, mem_image]
      refine ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzy⟩ ↦ ⟨z.1, ⟨z, hz, rfl⟩, ?_⟩,
        fun ⟨_, ⟨z, hz, rfl⟩, hzy⟩ ↦ ⟨z.1, ⟨z, hz, rfl⟩, ?_⟩⟩
      · exact hz.1.2.symm.trans hzy
      · exact hz.1.2.trans hzy
  have himg_disj : Pairwise (Disjoint on fun k ↦ θ.toPartialEquiv '' Cseq k) := fun i j hij ↦ by
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨x, hxi, rfl⟩ ⟨y, hyj, hxy⟩
    obtain rfl : x = y := θ.toPartialEquiv.injOn (hsub (hCseq_sub i hxi))
      (hsub (hCseq_sub j hyj)) hxy.symm
    exact disjoint_left.1 (hCseq_disj hij) hxi hyj
  have himg_meas : ∀ k, MeasurableSet (θ.toPartialEquiv '' Cseq k) := fun k ↦
    θ.measurableSet_image_of_subset_source (hCseq_meas k) ((hCseq_sub k).trans hsub)
  calc
    μ (θ.toPartialEquiv '' C) = μ (⋃ k, θ.toPartialEquiv '' Cseq k) := by
      rw [← image_iUnion, hCseq_union]
    _ = ∑' k, μ (θ.toPartialEquiv '' Cseq k) := measure_iUnion himg_disj himg_meas
    _ = ∑' k, μ (Cseq k) := tsum_congr fun k ↦ by
      rw [himg_eq k]
      exact B.measure_image_replacePrefixOnVert hinv hfin (γ k).2.2.1 (γ k).2.2.2
        (hCseq_meas k) (hCseq_cyl k)
    _ = μ (⋃ k, Cseq k) := (measure_iUnion hCseq_disj hCseq_meas).symm
    _ = μ C := by rw [hCseq_union]

/-- Equivalence between tail invariance and `B.tailSetoid.IsMeasurePreserving` for Borel measures
with finite level-`0` vertex-cylinder masses. -/
theorem isTailInvariant_iff_isMeasurePreserving_tailSetoid (μ : Measure B.PathSpace)
    (hfin : ∀ v : B.V, μ (B.vertCylinder 0 v) < ⊤) :
    B.IsTailInvariant μ ↔ B.tailSetoid.IsMeasurePreserving μ :=
  ⟨fun h ↦ h.isMeasurePreserving_tailSetoid hfin,
    B.isTailInvariant_of_isMeasurePreserving_tailSetoid⟩

/-- Equivalence between tail invariance and `B.tailSetoid.IsMeasurePreserving` for finite Borel
measures on `B.PathSpace`. -/
theorem isTailInvariant_iff_isMeasurePreserving_tailSetoid_of_isFiniteMeasure
    (μ : Measure B.PathSpace) [IsFiniteMeasure μ] :
    B.IsTailInvariant μ ↔ B.tailSetoid.IsMeasurePreserving μ :=
  B.isTailInvariant_iff_isMeasurePreserving_tailSetoid μ fun _ ↦ measure_lt_top μ _

end TailInvariant

/-! ### Private Ionescu–Tulcea Trajectory Engine on `PathSpace` -/

section TrajectoryEngine

/-- Discrete-topology wrapper around level-`n` edge type `B.E n` for Ionescu–Tulcea
trajectory construction. -/
structure EdgeDisc (B : GenBratteliDiagram.{u, v}) (n : ℕ) : Type v where
  /-- Underlying edge of `B.E n`. -/
  val : B.E n

instance (B : GenBratteliDiagram.{u, v}) (n : ℕ) : MeasurableSpace (EdgeDisc B n) := ⊤
instance (B : GenBratteliDiagram.{u, v}) (n : ℕ) :
    DiscreteMeasurableSpace (EdgeDisc B n) := ⟨fun _ ↦ trivial⟩
instance (B : GenBratteliDiagram.{u, v}) (n : ℕ) : Countable (EdgeDisc B n) := by
  have _ : Countable (B.E n) := B.countable_E n
  exact Function.Injective.countable (f := EdgeDisc.val) fun x y h ↦ by
    cases x; cases y; cases h; rfl
instance (B : GenBratteliDiagram.{u, v}) (n : ℕ) : TopologicalSpace (EdgeDisc B n) := ⊥
instance (B : GenBratteliDiagram.{u, v}) (n : ℕ) : DiscreteTopology (EdgeDisc B n) := ⟨rfl⟩
instance (B : GenBratteliDiagram.{u, v}) (n : ℕ) : BorelSpace (EdgeDisc B n) :=
  DiscreteMeasurableSpace.toBorelSpace

/-- Embedding of `B.PathSpace` into the product of discrete edge spaces `Π n, EdgeDisc B n`. -/
def toEdgeDisc (B : GenBratteliDiagram.{u, v}) (x : B.PathSpace) : ∀ n : ℕ, EdgeDisc B n :=
  fun n ↦ ⟨x.edge n⟩

private lemma continuous_toEdgeDisc (B : GenBratteliDiagram.{u, v}) (n : ℕ) :
    Continuous (fun x : B.PathSpace ↦ toEdgeDisc B x n) := by
  let _ : TopologicalSpace (B.E n) := ⊥
  have h1 : Continuous (fun x : B.PathSpace ↦ x.edge n) := B.continuous_edge_coord n
  have h2 : Continuous (fun e : B.E n ↦ (⟨e⟩ : EdgeDisc B n)) := continuous_bot
  exact h2.comp h1

private lemma measurableEmbedding_toEdgeDisc (B : GenBratteliDiagram.{u, v}) :
    MeasurableEmbedding (toEdgeDisc B) := by
  have hinj : Injective (toEdgeDisc B) := fun x y h ↦
    PathSpace.ext_edge fun n ↦ congrArg EdgeDisc.val (congrFun h n)
  have hmeas : Measurable (toEdgeDisc B) := by
    rw [measurable_pi_iff]; intro n
    exact (B.continuous_toEdgeDisc n).measurable
  have hcomap : MeasurableSpace.comap (toEdgeDisc B) inferInstance =
      (inferInstance : MeasurableSpace B.PathSpace) := by
    refine le_antisymm hmeas.comap_le ?_
    rw [B.borel_eq_generateFrom_cylinderPiSystem]
    refine MeasurableSpace.generateFrom_le ?_
    rintro S (rfl | ⟨n, p, rfl⟩)
    · exact ⟨∅, MeasurableSet.empty, preimage_empty⟩
    · refine ⟨((fun y : ∀ k, EdgeDisc B k ↦ y 0) ⁻¹'
          {e : EdgeDisc B 0 | B.s 0 e.val = p.start}) ∩
        ⋂ k : Fin n, (fun y : ∀ j, EdgeDisc B j ↦ y k.1) ⁻¹' {⟨p.edge k⟩}, ?_, ?_⟩
      · exact (measurable_pi_apply 0 .of_discrete).inter
          (MeasurableSet.iInter fun k ↦ measurable_pi_apply k.1 .of_discrete)
      · ext x; simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_iInter,
          mem_cylinder_iff, mem_singleton_iff, toEdgeDisc]
        exact ⟨fun ⟨hs, he⟩ ↦ RootPath.ext_edge hs fun k ↦ congrArg EdgeDisc.val (he k),
          fun hx ↦ ⟨hx ▸ rfl, fun k ↦ congrArg EdgeDisc.mk (hx ▸ rfl)⟩⟩
  have hrange : MeasurableSet (range (toEdgeDisc B)) := by
    have heq : range (toEdgeDisc B) = ⋂ n : ℕ, ⋃ e : B.E n,
        ((fun y : ∀ k, EdgeDisc B k ↦ y n) ⁻¹' {⟨e⟩}) ∩
          ((fun y : ∀ k, EdgeDisc B k ↦ y (n + 1)) ⁻¹'
            {f : EdgeDisc B (n + 1) | B.r n e = B.s (n + 1) f.val}) := by
      ext y; simp only [mem_range, mem_iInter, mem_iUnion, mem_inter_iff, mem_preimage,
        mem_singleton_iff, mem_ofPred_eq]
      refine ⟨fun ⟨x, hx⟩ n ↦ ⟨x.edge n, (congrFun hx n).symm, ?_⟩, fun hy ↦ ?_⟩
      · have hy' : y (n + 1) = ⟨x.edge (n + 1)⟩ := (congrFun hx (n + 1)).symm
        rw [hy']; exact x.tgt_eq_src n
      · refine ⟨⟨fun n ↦ (y n).val, fun n ↦ ?_⟩, funext fun _ ↦ rfl⟩
        obtain ⟨e, he, hr⟩ := hy n
        have hv : (y n).val = e := congrArg EdgeDisc.val he
        rw [hv]; exact hr
    rw [heq]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun _ ↦
      (measurable_pi_apply n .of_discrete).inter (measurable_pi_apply (n + 1) .of_discrete)
  refine ⟨hinj, hmeas, fun s hs ↦ ?_⟩
  have hs' : @MeasurableSet B.PathSpace
      (MeasurableSpace.comap (toEdgeDisc B) inferInstance) s := by rw [hcomap]; exact hs
  obtain ⟨t, ht, rfl⟩ := hs'
  rw [image_preimage_eq_inter_range]; exact ht.inter hrange

/-- Raw outgoing-edge Dirac mixture measure on `EdgeDisc B n` for transition weights `prob n w`. -/
noncomputable def rawStepMeasure (B : GenBratteliDiagram.{u, v})
    (prob : ∀ n : ℕ, B.V → B.E n → ℝ≥0∞) (n : ℕ) (w : B.V) : Measure (EdgeDisc B n) :=
  Measure.sum fun e : B.outEdges n w ↦ prob n w e.1 • Measure.dirac ⟨e.1⟩

/-- Normalized probability step measure on `EdgeDisc B n` falling back to a default outgoing edge
when row weights do not sum to `1`. -/
noncomputable def stepProbMeasure (B : GenBratteliDiagram.{u, v})
    (prob : ∀ n : ℕ, B.V → B.E n → ℝ≥0∞) (n : ℕ) (w : B.V) : Measure (EdgeDisc B n) := by
  classical
  exact if ∑' e : B.outEdges n w, prob n w e.1 = 1 then rawStepMeasure B prob n w
  else Measure.dirac ⟨(Classical.choice (B.instNonemptyOutEdges n w)).1⟩

instance isProbabilityMeasure_stepProbMeasure (B : GenBratteliDiagram.{u, v})
    (prob : ∀ n : ℕ, B.V → B.E n → ℝ≥0∞) (n : ℕ) (w : B.V) :
    IsProbabilityMeasure (stepProbMeasure B prob n w) := by
  classical
  dsimp only [stepProbMeasure]; split_ifs with hsum
  · refine ⟨?_⟩
    rw [rawStepMeasure, Measure.sum_apply _ MeasurableSet.univ]
    have huniv : ∀ e : B.outEdges n w,
        (prob n w e.1 • Measure.dirac (⟨e.1⟩ : EdgeDisc B n)) univ = prob n w e.1 := fun e ↦ by
      rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
    simp_rw [huniv]; exact hsum
  · exact Measure.dirac.isProbabilityMeasure

private lemma stepProbMeasure_eq_raw (B : GenBratteliDiagram.{u, v})
    (prob : ∀ n : ℕ, B.V → B.E n → ℝ≥0∞)
    (hsum : ∀ (n : ℕ) (w : B.V), ∑' e : B.outEdges n w, prob n w e.1 = 1) (n : ℕ) (w : B.V) :
    stepProbMeasure B prob n w = rawStepMeasure B prob n w := by
  classical simp [stepProbMeasure, hsum n w]

private lemma rawStepMeasure_singleton (B : GenBratteliDiagram.{u, v})
    (prob : ∀ n : ℕ, B.V → B.E n → ℝ≥0∞)
    (hzero : ∀ (n : ℕ) (w : B.V) (e : B.E n), B.s n e ≠ w → prob n w e = 0)
    (n : ℕ) (w : B.V) (e₀ : EdgeDisc B n) :
    rawStepMeasure B prob n w {e₀} = prob n w e₀.val := by
  classical
  rw [rawStepMeasure, Measure.sum_apply _ MeasurableSet.of_discrete]
  by_cases hs : B.s n e₀.val = w
  · have hterm : ∀ e : B.outEdges n w,
        (prob n w e.1 • Measure.dirac (⟨e.1⟩ : EdgeDisc B n)) {e₀} =
          if e = ⟨e₀.val, hs⟩ then prob n w e₀.val else 0 := fun e ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .of_discrete]
      by_cases he : e = ⟨e₀.val, hs⟩
      · subst he; simp
      · have hne : e₀ ≠ ⟨e.1⟩ := fun h ↦ he (Subtype.ext (congrArg EdgeDisc.val h.symm))
        simp [he, hne]
    simp_rw [hterm, tsum_ite_eq]
  · have hterm : ∀ e : B.outEdges n w,
        (prob n w e.1 • Measure.dirac (⟨e.1⟩ : EdgeDisc B n)) {e₀} = 0 := fun e ↦ by
      have hne : e₀ ≠ ⟨e.1⟩ := fun h ↦ hs (by rw [congrArg EdgeDisc.val h, e.2])
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .of_discrete]; simp [hne]
    simp_rw [hterm, tsum_zero, hzero n w e₀.val hs]

private lemma rawStepMeasure_src_ne (B : GenBratteliDiagram.{u, v})
    (prob : ∀ n : ℕ, B.V → B.E n → ℝ≥0∞) (n : ℕ) (w : B.V) :
    rawStepMeasure B prob n w {e : EdgeDisc B n | B.s n e.val ≠ w} = 0 := by
  rw [rawStepMeasure, Measure.sum_apply _ .of_discrete]
  have hterm : ∀ e : B.outEdges n w,
      (prob n w e.1 • Measure.dirac (⟨e.1⟩ : EdgeDisc B n))
        {e' : EdgeDisc B n | B.s n e'.val ≠ w} = 0 := fun e ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .of_discrete]; simp [e.2]
  simp_rw [hterm, tsum_zero]

/-- One-step Markov kernel extending an `n`-edge prefix to level `n + 1`. -/
noncomputable def stepKernel (B : GenBratteliDiagram.{u, v})
    (prob : ∀ n : ℕ, B.V → B.E n → ℝ≥0∞) (n : ℕ) :
    Kernel (Π i : Finset.Iic n, EdgeDisc B i.1) (EdgeDisc B (n + 1)) where
  toFun z := stepProbMeasure B prob (n + 1) (B.r n (z ⟨n, Finset.mem_Iic.2 le_rfl⟩).val)
  measurable' := (Measurable.of_discrete
      (f := fun e : EdgeDisc B n ↦ stepProbMeasure B prob (n + 1) (B.r n e.val))).comp
    (measurable_pi_apply (⟨n, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic n))

instance isMarkovKernel_stepKernel (B : GenBratteliDiagram.{u, v})
    (prob : ∀ n : ℕ, B.V → B.E n → ℝ≥0∞) (n : ℕ) : IsMarkovKernel (stepKernel B prob n) :=
  ⟨fun z ↦ isProbabilityMeasure_stepProbMeasure B prob (n + 1)
    (B.r n (z ⟨n, Finset.mem_Iic.2 le_rfl⟩).val)⟩

/-- Ionescu–Tulcea trajectory measure on `Π n, EdgeDisc B n` started from vertex `v₀ : B.V`. -/
noncomputable def rawTrajMeasure (B : GenBratteliDiagram.{u, v})
    (prob : ∀ n : ℕ, B.V → B.E n → ℝ≥0∞) (v₀ : B.V) : Measure (∀ n : ℕ, EdgeDisc B n) :=
  Kernel.trajMeasure (stepProbMeasure B prob 0 v₀) (stepKernel B prob)

/-- Borel measure on `B.PathSpace` obtained by mixing `rawTrajMeasure` over initial weights `q`
and pulling back along `toEdgeDisc`. -/
noncomputable def mkPathMeasure (B : GenBratteliDiagram.{u, v})
    (q : B.V → ℝ≥0∞) (prob : ∀ n : ℕ, B.V → B.E n → ℝ≥0∞) : Measure B.PathSpace :=
  Measure.sum fun v₀ : B.V ↦ q v₀ • (rawTrajMeasure B prob v₀).comap (toEdgeDisc B)

private lemma rawTrajMeasure_frestrictLe_singleton (B : GenBratteliDiagram.{u, v})
    (prob : ∀ n : ℕ, B.V → B.E n → ℝ≥0∞)
    (hzero : ∀ (n : ℕ) (w : B.V) (e : B.E n), B.s n e ≠ w → prob n w e = 0)
    (hsum : ∀ (n : ℕ) (w : B.V), ∑' e : B.outEdges n w, prob n w e.1 = 1) (v₀ : B.V) :
    ∀ (m : ℕ) (z : Π i : Finset.Iic m, EdgeDisc B i.1),
      ((rawTrajMeasure B prob v₀).map (frestrictLe m)) {z} =
        prob 0 v₀ (z ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).val *
          ∏ k : Fin m, prob (k.1 + 1)
            (B.r k.1 (z ⟨k.1, Finset.mem_Iic.2 (Nat.le_of_lt k.2)⟩).val)
            (z ⟨k.1 + 1, Finset.mem_Iic.2 k.2⟩).val
  | 0, z => by
    dsimp only [rawTrajMeasure, Kernel.trajMeasure]
    rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp, MeasurableEquiv.map_apply]
    have hpre : ((MeasurableEquiv.piUnique fun i : Finset.Iic 0 ↦ EdgeDisc B i.1).symm ⁻¹'
        ({z} : Set (Π i : Finset.Iic 0, EdgeDisc B i.1))) =
        {z ⟨0, Finset.mem_Iic.2 le_rfl⟩} := by
      ext e; simp only [mem_preimage, mem_singleton_iff, funext_iff]
      refine ⟨fun h ↦ h ⟨0, Finset.mem_Iic.2 le_rfl⟩, fun h i ↦ ?_⟩
      obtain ⟨k, hk⟩ := i
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.1 hk)
      exact h
    rw [hpre, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      stepProbMeasure_eq_raw B prob hsum 0 v₀, rawStepMeasure_singleton B prob hzero 0 v₀]
  | m + 1, z => by
    let z₀ : Π i : Finset.Iic m, EdgeDisc B i.1 :=
      fun i ↦ z ⟨i.1, Finset.mem_Iic.2 (Nat.le_succ_of_le (Finset.mem_Iic.1 i.2))⟩
    let em : EdgeDisc B (m + 1) := z ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩
    have hpre : frestrictLe (m + 1) ⁻¹' ({z} : Set (Π i : Finset.Iic (m + 1), EdgeDisc B i.1)) =
        (fun x : ∀ k, EdgeDisc B k ↦ (frestrictLe m x, x (m + 1))) ⁻¹' ({z₀} ×ˢ {em}) := by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_prod, funext_iff, frestrictLe_apply]
      refine ⟨fun h ↦ ⟨fun i ↦ h ⟨i.1, Finset.mem_Iic.2 (Nat.le_succ_of_le (Finset.mem_Iic.1 i.2))⟩,
        h ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩⟩, fun ⟨h₁, h₂⟩ ⟨k, hk⟩ ↦ ?_⟩
      rcases (Finset.mem_Iic.1 hk).lt_or_eq with hlt | rfl
      · exact h₁ ⟨k, Finset.mem_Iic.2 (Nat.le_of_lt_succ hlt)⟩
      · exact h₂
    have hm_meas : Measurable (fun x : ∀ k, EdgeDisc B k ↦ (frestrictLe m x, x (m + 1))) :=
      (measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1))
    rw [Measure.map_apply (measurable_frestrictLe (m + 1)) (measurableSet_singleton z), hpre,
      ← Measure.map_apply hm_meas ((measurableSet_singleton z₀).prod .of_discrete)]
    dsimp only [rawTrajMeasure]
    rw [← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply_prod (measurableSet_singleton z₀) .of_discrete,
      lintegral_singleton]
    have hκ : stepKernel B prob m z₀ {em} =
        prob (m + 1) (B.r m (z ⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩).val) em.val := by
      dsimp only [stepKernel]
      change stepProbMeasure B prob (m + 1) _ {em} = _
      rw [stepProbMeasure_eq_raw B prob hsum (m + 1),
        rawStepMeasure_singleton B prob hzero (m + 1)]
    have hih := rawTrajMeasure_frestrictLe_singleton B prob hzero hsum v₀ m z₀
    dsimp only [rawTrajMeasure] at hih
    have hprod_tail : (∏ k : Fin (m + 1), prob (k.1 + 1)
          (B.r k.1 (z ⟨k.1, Finset.mem_Iic.2 (Nat.le_of_lt k.2)⟩).val)
          (z ⟨k.1 + 1, Finset.mem_Iic.2 k.2⟩).val) =
        (∏ k : Fin m, prob (k.1 + 1)
          (B.r k.1 (z₀ ⟨k.1, Finset.mem_Iic.2 (Nat.le_of_lt k.2)⟩).val)
          (z₀ ⟨k.1 + 1, Finset.mem_Iic.2 k.2⟩).val) *
          prob (m + 1) (B.r m (z ⟨m, Finset.mem_Iic.2 (Nat.le_succ m)⟩).val) em.val := by
      rw [Fin.prod_univ_castSucc]; rfl
    rw [hκ, hih, mul_comm (prob (m + 1) _ _), hprod_tail, ← mul_assoc]

private lemma rawTrajMeasure_compl_range_edge (B : GenBratteliDiagram.{u, v})
    (prob : ∀ n : ℕ, B.V → B.E n → ℝ≥0∞)
    (hsum : ∀ (n : ℕ) (w : B.V), ∑' e : B.outEdges n w, prob n w e.1 = 1) (v₀ : B.V) :
    rawTrajMeasure B prob v₀ (range (toEdgeDisc B))ᶜ = 0 := by
  have hsub : (range (toEdgeDisc B))ᶜ ⊆
      ⋃ m : ℕ, {x : ∀ k, EdgeDisc B k | B.s (m + 1) (x (m + 1)).val ≠ B.r m (x m).val} := by
    intro x hx; by_contra hgood
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hgood
    exact hx ⟨⟨fun m ↦ (x m).val, fun m ↦ (Classical.not_not.1 (hgood m)).symm⟩, rfl⟩
  refine measure_mono_null hsub (measure_iUnion_null fun m ↦ ?_)
  let bad : Set ((Π i : Finset.Iic m, EdgeDisc B i.1) × EdgeDisc B (m + 1)) :=
    ⋃ e : EdgeDisc B m,
      ((fun z : Π i : Finset.Iic m, EdgeDisc B i.1 ↦ z ⟨m, Finset.mem_Iic.2 le_rfl⟩) ⁻¹' {e}) ×ˢ
        {f : EdgeDisc B (m + 1) | B.s (m + 1) f.val ≠ B.r m e.val}
  have hbad_meas : MeasurableSet bad :=
    MeasurableSet.iUnion fun _ ↦
      ((measurable_pi_apply (⟨m, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic m)) .of_discrete).prod
        .of_discrete
  have hpre : {x : ∀ k, EdgeDisc B k | B.s (m + 1) (x (m + 1)).val ≠ B.r m (x m).val} =
      (fun x : ∀ k, EdgeDisc B k ↦ (frestrictLe m x, x (m + 1))) ⁻¹' bad := by
    ext x; simp only [bad, mem_ofPred_eq, mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff,
      frestrictLe_apply]
    exact ⟨fun h ↦ ⟨x m, rfl, h⟩, fun ⟨_, he, h⟩ ↦ he ▸ h⟩
  have hm_meas : Measurable (fun x : ∀ k, EdgeDisc B k ↦ (frestrictLe m x, x (m + 1))) :=
    (measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1))
  rw [hpre, ← Measure.map_apply hm_meas hbad_meas]
  dsimp only [rawTrajMeasure]
  rw [← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.compProd_apply hbad_meas]
  have hzero_int : ∀ z : Π i : Finset.Iic m, EdgeDisc B i.1,
      stepKernel B prob m z (Prod.mk z ⁻¹' bad) = 0 := fun z ↦ by
    have hsec : Prod.mk z ⁻¹' bad =
        {f : EdgeDisc B (m + 1) |
          B.s (m + 1) f.val ≠ B.r m (z ⟨m, Finset.mem_Iic.2 le_rfl⟩).val} := by
      ext f; simp only [bad, mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff, mem_ofPred_eq]
      exact ⟨fun ⟨_, he, hf⟩ ↦ he ▸ hf, fun hf ↦ ⟨_, rfl, hf⟩⟩
    rw [hsec]; dsimp only [stepKernel]
    change stepProbMeasure B prob (m + 1) _ _ = 0
    rw [stepProbMeasure_eq_raw B prob hsum (m + 1), rawStepMeasure_src_ne]
  simp_rw [hzero_int, lintegral_zero]

lemma mkPathMeasure_cylinder (B : GenBratteliDiagram.{u, v})
    (q : B.V → ℝ≥0∞) (prob : ∀ n : ℕ, B.V → B.E n → ℝ≥0∞)
    (hzero : ∀ (n : ℕ) (w : B.V) (e : B.E n), B.s n e ≠ w → prob n w e = 0)
    (hsum : ∀ (n : ℕ) (w : B.V), ∑' e : B.outEdges n w, prob n w e.1 = 1)
    {n : ℕ} (p : B.RootPath n) :
    mkPathMeasure B q prob (B.cylinder p) =
      q p.start * ∏ k : Fin n, prob k.1 (B.s k.1 (p.edge k)) (p.edge k) := by
  have hemb := measurableEmbedding_toEdgeDisc B
  have hfiber : ∀ v₀ : B.V,
      (rawTrajMeasure B prob v₀).comap (toEdgeDisc B) (B.cylinder p) =
        let _ := Classical.propDecidable
        if p.start = v₀ then ∏ k : Fin n, prob k.1 (B.s k.1 (p.edge k)) (p.edge k) else 0 := by
    intro v₀; classical
    have hnull := rawTrajMeasure_compl_range_edge B prob hsum v₀
    have hcomap_pre : ∀ {S : Set (∀ k, EdgeDisc B k)}, MeasurableSet S →
        (rawTrajMeasure B prob v₀).comap (toEdgeDisc B) (toEdgeDisc B ⁻¹' S) =
          rawTrajMeasure B prob v₀ S := fun {S} hS ↦ by
      rw [Measure.comap_preimage (toEdgeDisc B) _ hemb.injective hemb.measurable
        (fun _ ht ↦ (hemb.measurableSet_image.2 ht).nullMeasurableSet) hS]
      have hnull_diff : rawTrajMeasure B prob v₀ (S \ range (toEdgeDisc B)) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hnull
      calc
        rawTrajMeasure B prob v₀ (S ∩ range (toEdgeDisc B))
          = rawTrajMeasure B prob v₀ (S ∩ range (toEdgeDisc B)) +
              rawTrajMeasure B prob v₀ (S \ range (toEdgeDisc B)) := by rw [hnull_diff, add_zero]
        _ = rawTrajMeasure B prob v₀
              (S ∩ range (toEdgeDisc B) ∪ S \ range (toEdgeDisc B)) :=
              (measure_union disjoint_inf_sdiff (hS.diff hemb.measurableSet_range)).symm
        _ = rawTrajMeasure B prob v₀ S := by rw [inter_union_sdiff]
    cases n with
    | zero =>
      let S₀ : Set (∀ k, EdgeDisc B k) :=
        (fun y : ∀ k, EdgeDisc B k ↦ y 0) ⁻¹' {e : EdgeDisc B 0 | B.s 0 e.val = p.start}
      have hS₀ : MeasurableSet S₀ := measurable_pi_apply 0 .of_discrete
      have hcyl : B.cylinder p = toEdgeDisc B ⁻¹' S₀ := by
        ext x; simp only [S₀, mem_cylinder_iff, mem_preimage, mem_ofPred_eq, toEdgeDisc]
        exact ⟨fun hx ↦ congrArg RootPath.start hx,
          fun hs ↦ RootPath.ext_edge hs fun k ↦ Fin.elim0 k⟩
      rw [hcyl, hcomap_pre hS₀]
      have _ : IsProbabilityMeasure (rawTrajMeasure B prob v₀) := by
        dsimp only [rawTrajMeasure]; infer_instance
      have h0_eq : ∀ T : Set (EdgeDisc B 0),
          rawTrajMeasure B prob v₀ ((fun y : ∀ k, EdgeDisc B k ↦ y 0) ⁻¹' T) =
            rawStepMeasure B prob 0 v₀ T := fun T ↦ by
        let eqv := MeasurableEquiv.piUnique fun i : Finset.Iic 0 ↦ EdgeDisc B i.1
        have hproj : (fun y : ∀ k, EdgeDisc B k ↦ y 0) = eqv ∘ frestrictLe 0 := rfl
        have hT' : MeasurableSet (eqv ⁻¹' T) := eqv.measurable .of_discrete
        rw [hproj, preimage_comp, ← Measure.map_apply (measurable_frestrictLe 0) hT']
        dsimp only [rawTrajMeasure, Kernel.trajMeasure]
        rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
          Kernel.partialTraj_self, Measure.id_comp, MeasurableEquiv.map_apply]
        have hpre : (eqv.symm ⁻¹' (eqv ⁻¹' T)) = T := by
          ext e; simp [eqv]
        rw [hpre, stepProbMeasure_eq_raw B prob hsum 0 v₀]
      have hsrc0 := h0_eq {e : EdgeDisc B 0 | B.s 0 e.val ≠ v₀}
      rw [rawStepMeasure_src_ne B prob 0 v₀] at hsrc0
      split_ifs with hs
      · subst hs; simp only [Finset.univ_eq_empty, Finset.prod_empty]
        have hu := measure_add_measure_compl (μ := rawTrajMeasure B prob p.start) hS₀
        have hcompl : S₀ᶜ = (fun y : ∀ k, EdgeDisc B k ↦ y 0) ⁻¹'
            {e : EdgeDisc B 0 | B.s 0 e.val ≠ p.start} := rfl
        rw [hcompl, hsrc0, add_zero, measure_univ] at hu; exact hu
      · refine measure_mono_null (fun x hx ↦ ?_) hsrc0
        have hx0 : B.s 0 (x 0).val = p.start := hx
        exact fun hxv ↦ hs (hx0.symm.trans hxv)
    | succ m =>
      let z : Π i : Finset.Iic m, EdgeDisc B i.1 :=
        fun i ↦ ⟨p.edge ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.1 i.2)⟩⟩
      have hsing_z : MeasurableSet ({z} : Set (Π i : Finset.Iic m, EdgeDisc B i.1)) :=
        measurableSet_singleton z
      have hcyl : B.cylinder p = toEdgeDisc B ⁻¹' (frestrictLe m ⁻¹' {z}) := by
        ext x; simp only [mem_cylinder_iff, mem_preimage, mem_singleton_iff, funext_iff,
          frestrictLe_apply, toEdgeDisc]
        exact ⟨fun hx i ↦ congrArg EdgeDisc.mk <| congrArg (fun r : B.RootPath (m + 1) ↦
            r.edge ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.1 i.2)⟩) hx,
          fun hz ↦ RootPath.ext_edge_of_pos (Nat.zero_lt_succ m) fun ⟨k, hk⟩ ↦
            congrArg EdgeDisc.val (hz ⟨k, Finset.mem_Iic.2 (Nat.le_of_lt_succ hk)⟩)⟩
      have hval : rawTrajMeasure B prob v₀ (frestrictLe m ⁻¹' {z}) =
          ((rawTrajMeasure B prob v₀).map (frestrictLe m)) {z} :=
        (Measure.map_apply (measurable_frestrictLe m) hsing_z).symm
      rw [hcyl, hcomap_pre (hsing_z.preimage (measurable_frestrictLe m)), hval,
        rawTrajMeasure_frestrictLe_singleton B prob hzero hsum v₀ m z]
      have hp0 : p.start = B.s 0 (p.edge 0) := p.start_eq_src (Nat.zero_lt_succ m)
      have hprod_tail : (∏ k : Fin m, prob (k.1 + 1)
          (B.r k.1 (z ⟨k.1, Finset.mem_Iic.2 (Nat.le_of_lt k.2)⟩).val)
          (z ⟨k.1 + 1, Finset.mem_Iic.2 k.2⟩).val) =
          ∏ k : Fin m, prob k.succ.1 (B.s k.succ.1 (p.edge k.succ)) (p.edge k.succ) :=
        Finset.prod_congr rfl fun k _ ↦ by
          have hts := p.tgt_eq_src k.1 k.succ.2
          change prob (k.1 + 1) (B.r k.1 (p.edge ⟨k.1, _⟩)) (p.edge ⟨k.1 + 1, _⟩) = _
          rw [hts]; rfl
      rw [hprod_tail]; split_ifs with hs
      · rw [← hs, hp0, Fin.prod_univ_succ]; rfl
      · have hne : B.s 0 (z ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩).val ≠ v₀ := hp0 ▸ hs
        rw [hzero 0 v₀ _ hne, zero_mul]
  rw [mkPathMeasure, Measure.sum_apply _ (B.measurableSet_cylinder p)]
  classical
  have hterm : ∀ v₀ : B.V,
      (q v₀ • (rawTrajMeasure B prob v₀).comap (toEdgeDisc B)) (B.cylinder p) =
        if v₀ = p.start then
          q p.start * ∏ k : Fin n, prob k.1 (B.s k.1 (p.edge k)) (p.edge k)
        else 0 := fun v₀ ↦ by
    rw [smul_apply, smul_eq_mul, hfiber v₀]
    by_cases hv : v₀ = p.start
    · subst hv; simp
    · simp [hv, Ne.symm hv]
  simp_rw [hterm, tsum_ite_eq]

end TrajectoryEngine

/-! ### 2. Characterization of Tail-Invariant Measures -/

section TailInvariantCharacterization
variable (B : GenBratteliDiagram.{u, v})

/-- For any tail-invariant Borel measure `μ`, summing `B.tailVector μ (n + 1)` over outgoing edges
from `w` at level `n` recovers `B.tailVector μ n w`. -/
theorem IsTailInvariant.tsum_tailVector_outEdges {B : GenBratteliDiagram.{u, v}}
    {μ : Measure B.PathSpace} (h : B.IsTailInvariant μ) (n : ℕ) (w : B.V) :
    ∑' e : B.outEdges n w, B.tailVector μ (n + 1) (B.r n e.1) = B.tailVector μ n w := by
  let q := Classical.choice (B.instNonemptyFinPath n w)
  have hcyl := B.measure_cylinder_eq_tsum_snoc μ q.1
  rw [h.measure_cylinder_eq_tailVector q.1] at hcyl
  let eqv : B.outEdges n q.1.target ≃ B.outEdges n w :=
    { toFun := fun e ↦ ⟨e.1, e.2.trans q.2⟩, invFun := fun e ↦ ⟨e.1, e.2.trans q.2.symm⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcast : (∑' e : B.outEdges n q.1.target, μ (B.cylinder (q.1.snoc e.1 e.2.symm))) =
      ∑' e : B.outEdges n w, B.tailVector μ (n + 1) (B.r n e.1) := by
    have he := Equiv.tsum_eq eqv fun e ↦ B.tailVector μ (n + 1) (B.r n e.1)
    dsimp only [eqv] at he
    rw [← he]
    refine tsum_congr fun e ↦ ?_
    rw [h.measure_cylinder_eq_tailVector, RootPath.snoc_target]
    rfl
  rw [← hcast, ← hcyl, q.2]

/-- For any tail-invariant Borel measure `μ`, level vectors obey `A_n μ^{(n+1)} = μ^{(n)}`. -/
theorem IsTailInvariant.tsum_incidence_mul_tailVector {B : GenBratteliDiagram.{u, v}}
    {μ : Measure B.PathSpace} (h : B.IsTailInvariant μ) (n : ℕ) (w : B.V) :
    ∑' v : B.V, (B.incidence n v w : ℝ≥0∞) * B.tailVector μ (n + 1) v = B.tailVector μ n w := by
  rw [← B.tsum_outEdges_eq_tsum_incidence n w (B.tailVector μ (n + 1))]
  exact h.tsum_tailVector_outEdges n w

/-- Equivalence between outgoing-edge consistency and `A_n vec^{(n+1)} = vec^{(n)}`. -/
theorem tsum_outEdges_eq_iff_tsum_incidence_eq (vec : ℕ → B.V → ℝ≥0∞) :
    (∀ (n : ℕ) (w : B.V), ∑' e : B.outEdges n w, vec (n + 1) (B.r n e.1) = vec n w) ↔
      ∀ (n : ℕ) (w : B.V),
        ∑' v : B.V, (B.incidence n v w : ℝ≥0∞) * vec (n + 1) v = vec n w := by
  simp_rw [B.tsum_outEdges_eq_tsum_incidence]

/-- Canonical edge-transition weights `vec (n + 1) (r e) / vec n w` (with a unit fallback when
`vec n w = 0`) induced by a sequence of level vectors `vec`. -/
noncomputable def tailVecProb (B : GenBratteliDiagram.{u, v})
    (vec : ℕ → B.V → ℝ≥0∞) (n : ℕ) (w : B.V) (e : B.E n) : ℝ≥0∞ := by
  classical
  exact if vec n w = 0 then
    if e = (Classical.choice (B.instNonemptyOutEdges n w)).1 then 1 else 0
  else if B.s n e = w then vec (n + 1) (B.r n e) / vec n w else 0

/-- Definitional unfolding of `GenBratteliDiagram.tailVecProb`. -/
theorem tailVecProb_def (B : GenBratteliDiagram.{u, v})
    (vec : ℕ → B.V → ℝ≥0∞) (n : ℕ) (w : B.V) (e : B.E n) :
    tailVecProb B vec n w e = by
      classical
      exact if vec n w = 0 then
        if e = (Classical.choice (B.instNonemptyOutEdges n w)).1 then 1 else 0
      else if B.s n e = w then vec (n + 1) (B.r n e) / vec n w else 0 := rfl

/-- Tail-invariant measure on `B.PathSpace` constructed from a consistent sequence of level
vectors `vec`. -/
noncomputable def measureOfTailVector (B : GenBratteliDiagram.{u, v})
    (vec : ℕ → B.V → ℝ≥0∞) : Measure B.PathSpace :=
  mkPathMeasure B (vec 0) (tailVecProb B vec)

/-- Definitional unfolding of `GenBratteliDiagram.measureOfTailVector`. -/
theorem measureOfTailVector_def (B : GenBratteliDiagram.{u, v}) (vec : ℕ → B.V → ℝ≥0∞) :
    measureOfTailVector B vec = mkPathMeasure B (vec 0) (tailVecProb B vec) := rfl

lemma tailVecProb_zero_of_ne (B : GenBratteliDiagram.{u, v}) (vec : ℕ → B.V → ℝ≥0∞)
    (n : ℕ) (w : B.V) (e : B.E n) (hne : B.s n e ≠ w) : tailVecProb B vec n w e = 0 := by
  classical
  dsimp only [tailVecProb]
  by_cases hv0 : vec n w = 0
  · by_cases he : e = (Classical.choice (B.instNonemptyOutEdges n w)).1
    · exact absurd (he ▸ (Classical.choice (B.instNonemptyOutEdges n w)).2) hne
    · simp [hv0, he]
  · simp [hv0, hne]

lemma tailVecProb_tsum_eq_one (B : GenBratteliDiagram.{u, v}) {vec : ℕ → B.V → ℝ≥0∞}
    (hfin : ∀ (n : ℕ) (v : B.V), vec n v < ⊤)
    (hinv : ∀ (n : ℕ) (w : B.V), ∑' e : B.outEdges n w, vec (n + 1) (B.r n e.1) = vec n w)
    (n : ℕ) (w : B.V) : ∑' e : B.outEdges n w, tailVecProb B vec n w e.1 = 1 := by
  classical
  by_cases hv0 : vec n w = 0
  · let e₀ := Classical.choice (B.instNonemptyOutEdges n w)
    have hterm : ∀ e : B.outEdges n w,
        tailVecProb B vec n w e.1 = if e = e₀ then 1 else 0 := fun e ↦ by
      simp [tailVecProb, hv0, Subtype.ext_iff, e₀]
    simp_rw [hterm, tsum_ite_eq]
  · have hterm : ∀ e : B.outEdges n w,
        tailVecProb B vec n w e.1 = vec (n + 1) (B.r n e.1) * (vec n w)⁻¹ := fun e ↦ by
      simp [tailVecProb, hv0, e.2, div_eq_mul_inv]
    simp_rw [hterm]; rw [ENNReal.tsum_mul_right, hinv n w, ENNReal.mul_inv_cancel hv0 (hfin n w).ne]

lemma tailVecProb_lt_top (B : GenBratteliDiagram.{u, v}) {vec : ℕ → B.V → ℝ≥0∞}
    (hfin : ∀ (n : ℕ) (v : B.V), vec n v < ⊤) (n : ℕ) (w : B.V) (e : B.E n) :
    tailVecProb B vec n w e < ⊤ := by
  classical
  dsimp only [tailVecProb]; split_ifs with hv0
  · exact ENNReal.one_lt_top
  · exact ENNReal.zero_lt_top
  · exact ENNReal.div_lt_top (hfin (n + 1) (B.r n e)).ne hv0
  · exact ENNReal.zero_lt_top

lemma measureOfTailVector_cylinder (B : GenBratteliDiagram.{u, v})
    {vec : ℕ → B.V → ℝ≥0∞} (hfin : ∀ (n : ℕ) (v : B.V), vec n v < ⊤)
    (hinv : ∀ (n : ℕ) (w : B.V), ∑' e : B.outEdges n w, vec (n + 1) (B.r n e.1) = vec n w) :
    ∀ {n : ℕ} (p : B.RootPath n), measureOfTailVector B vec (B.cylinder p) = vec n p.target := by
  intro n p
  rw [measureOfTailVector, mkPathMeasure_cylinder B (vec 0) (tailVecProb B vec)
    (tailVecProb_zero_of_ne B vec) (tailVecProb_tsum_eq_one B hfin hinv) p]
  induction n with
  | zero => simp
  | succ m ih =>
    let e := p.edge (Fin.last m)
    have hprod : (∏ k : Fin (m + 1), tailVecProb B vec k.1 (B.s k.1 (p.edge k)) (p.edge k)) =
        (∏ k : Fin m, tailVecProb B vec k.1 (B.s k.1 (p.init.edge k)) (p.init.edge k)) *
          tailVecProb B vec m (B.s m e) e := by rw [Fin.prod_univ_castSucc]; rfl
    rw [hprod, ← mul_assoc, ← p.init_start, ih p.init, p.init_target, p.target_succ]
    classical
    by_cases hv0 : vec m (B.s m e) = 0
    · rw [hv0, zero_mul]
      have hsum0 := hinv m (B.s m e)
      rw [hv0, tsum_eq_zero_iff] at hsum0
      exact (hsum0 ⟨e, rfl⟩).symm
    · have hprob : tailVecProb B vec m (B.s m e) e = vec (m + 1) (B.r m e) / vec m (B.s m e) := by
        simp [tailVecProb, hv0]
      rw [hprob]; exact ENNReal.mul_div_cancel hv0 (hfin m (B.s m e)).ne

/-- Every finite-valued sequence of vectors `vec` satisfying `A_n vec^{(n+1)} = vec^{(n)}` defines
a unique tail-invariant Borel measure `μ` on `B.PathSpace` with `B.tailVector μ = vec`; moreover,
`μ` is `σ`-finite and `μ univ = ∑' v, vec 0 v`. -/
theorem existsUnique_tailInvariant_measure (vec : ℕ → B.V → ℝ≥0∞)
    (hfin : ∀ (n : ℕ) (v : B.V), vec n v < ⊤)
    (hinv : ∀ (n : ℕ) (w : B.V),
      ∑' v : B.V, (B.incidence n v w : ℝ≥0∞) * vec (n + 1) v = vec n w) :
    ∃! μ : Measure B.PathSpace,
      B.IsTailInvariant μ ∧ (∀ (n : ℕ) (v : B.V), B.tailVector μ n v = vec n v) ∧
        SigmaFinite μ ∧ μ univ = ∑' v : B.V, vec 0 v := by
  have hinv_out := (B.tsum_outEdges_eq_iff_tsum_incidence_eq vec).2 hinv
  let μ := measureOfTailVector B vec
  have hcyl : ∀ {n : ℕ} (p : B.RootPath n), μ (B.cylinder p) = vec n p.target :=
    measureOfTailVector_cylinder B hfin hinv_out
  have htail : B.IsTailInvariant μ := fun _ p₁ p₂ ht ↦ by rw [hcyl p₁, hcyl p₂, ht]
  have hvec : ∀ (n : ℕ) (v : B.V), B.tailVector μ n v = vec n v := fun n v ↦ by
    let q := Classical.choice (B.instNonemptyFinPath n v)
    change μ (B.cylinder q.1) = vec n v; rw [hcyl q.1, q.2]
  have hfin0 : ∀ v : B.V, μ (B.vertCylinder 0 v) < ⊤ := fun v ↦ by
    rw [← B.tailVector_zero μ v, hvec 0 v]; exact hfin 0 v
  have huniv : μ univ = ∑' v : B.V, vec 0 v := by
    rw [← B.iUnion_vertCylinder_eq_univ 0,
      measure_iUnion (B.pairwise_disjoint_vertCylinder 0) (B.measurableSet_vertCylinder 0)]
    exact tsum_congr fun v ↦ by rw [← B.tailVector_zero μ v, hvec 0 v]
  refine ⟨μ, ⟨htail, hvec, B.sigmaFinite_of_forall_vertCylinder_zero_lt_top hfin0, huniv⟩, ?_⟩
  rintro ν ⟨hν_tail, hν_vec, -, -⟩
  refine B.measure_ext_of_cylinder (fun v ↦ ?_) fun n p ↦ ?_
  · rw [← B.tailVector_zero ν v, hν_vec 0 v]; exact hfin 0 v
  · rw [hν_tail.measure_cylinder_eq_tailVector p, hν_vec n p.target, hcyl p]

/-- Probability specialization: `vec` with `A_n vec^{(n+1)} = vec^{(n)}` and `∑' v, vec 0 v = 1`
defines a unique tail-invariant Borel probability measure on `B.PathSpace`. -/
theorem existsUnique_tailInvariant_probMeasure (vec : ℕ → B.V → ℝ≥0∞)
    (hinv : ∀ (n : ℕ) (w : B.V),
      ∑' v : B.V, (B.incidence n v w : ℝ≥0∞) * vec (n + 1) v = vec n w)
    (hprob : ∑' v : B.V, vec 0 v = 1) :
    ∃! μ : Measure B.PathSpace,
      IsProbabilityMeasure μ ∧ B.IsTailInvariant μ ∧
        ∀ (n : ℕ) (v : B.V), B.tailVector μ n v = vec n v := by
  have hinv_out := (B.tsum_outEdges_eq_iff_tsum_incidence_eq vec).2 hinv
  have hfin : ∀ (n : ℕ) (v : B.V), vec n v < ⊤ := by
    intro n; induction n with
    | zero =>
      intro v; refine (le_tsum (vec 0) v).trans_lt ?_; rw [hprob]; exact ENNReal.one_lt_top
    | succ m ih =>
      intro v; obtain ⟨e, he⟩ := B.surjective_r m v
      have hle := le_tsum (fun e' : B.outEdges m (B.s m e) ↦ vec (m + 1) (B.r m e'.1)) ⟨e, rfl⟩
      dsimp only at hle; rw [he, hinv_out m (B.s m e)] at hle
      exact hle.trans_lt (ih (B.s m e))
  obtain ⟨μ, ⟨htail, hvec, -, huniv⟩, huniq⟩ := B.existsUnique_tailInvariant_measure vec hfin hinv
  refine ⟨μ, ⟨⟨huniv.trans hprob⟩, htail, hvec⟩, ?_⟩
  rintro ν ⟨hν_pm, hν_tail, hν_vec⟩
  exact huniq ν ⟨hν_tail, hν_vec,
    B.sigmaFinite_of_forall_vertCylinder_zero_lt_top fun _ ↦ measure_lt_top ν _,
    hν_pm.measure_univ.trans hprob.symm⟩

end TailInvariantCharacterization
end GenBratteliDiagram

end Papers.arxiv_2210_14059
