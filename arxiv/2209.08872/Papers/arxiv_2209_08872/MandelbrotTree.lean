module

/- Source paper attribution (adapted work):
   Adapted from: Jacques Peyrière, "Explicit fixed points of the smoothing
   transformation", arXiv:2209.08872 (v1), https://arxiv.org/abs/2209.08872.
   Copyright (c) 2022 Jacques Peyrière, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.IdentDistrib

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Ulam–Harris Tree Space and Generation-$n$ Mandelbrot Cascades

This module constructs the canonical random-branching Ulam–Harris tree probability space on
`List ℕ → ℕ × (ℕ → ℝ)` with offspring distribution `κ` and edge-weight distribution `μ`, proves
the root-and-subtree independence decomposition, and develops the generation-`n` Mandelbrot cascade
`Y_n` together with its top-down branching recursion and multi-index path-sum expansion.

## Main declarations

* `Papers.arxiv_2209_08872.treeProductMeasure`, `Papers.arxiv_2209_08872.subtreeShift`,
  `Papers.arxiv_2209_08872.measurePreserving_subtreeShift`,
  `Papers.arxiv_2209_08872.iIndepFun_subtreeShift_singleton`: Ulam–Harris product tree measure and
  shift-invariance / independence of child subtrees.
* `Papers.arxiv_2209_08872.mandelbrotVertexMeasure`,
  `Papers.arxiv_2209_08872.mandelbrotTreeMeasure`,
  `Papers.arxiv_2209_08872.mandelbrotRootCount`,
  `Papers.arxiv_2209_08872.mandelbrotRootWeight`: canonical Ulam–Harris random-branching cascade
  space together with marginal laws and joint independence of root offspring count, root weights,
  and child subtrees.
* `Papers.arxiv_2209_08872.measurePreserving_mandelbrotDecomp`,
  `Papers.arxiv_2209_08872.indepFun_mandelbrotRootWeights_subtreeShift`,
  `Papers.arxiv_2209_08872.indepFun_mandelbrotRootCount_prod_mandelbrotRootWeights_subtreeShift`:
  measure-preserving root-and-subtree decomposition on the Ulam–Harris cascade space.
* `Papers.arxiv_2209_08872.mandelbrotGen`, `Papers.arxiv_2209_08872.mandelbrotAliveWords`,
  `Papers.arxiv_2209_08872.mandelbrotPathWeight`,
  `Papers.arxiv_2209_08872.mandelbrotGen_eq_sum_aliveWords`,
  `Papers.arxiv_2209_08872.mandelbrotGen_succ_eq_sum_aliveWords`: generation-`n` Mandelbrot
  cascade satisfying both the top-down branching recursion and the explicit multi-index path-sum
  formula.

## Source correspondence

* `main.tex`, "The Mandelbrot martingales" (lines 61–82):
  explicit multi-index cascade `Y_n` and top-down branching recursion `\eqref{recur}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08872

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma measurePreserving_fst_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) (μ₂ : Measure β) [IsProbabilityMeasure μ₂] :
    MeasurePreserving Prod.fst (μ₁.prod μ₂) μ₁ := ⟨measurable_fst, Measure.fst_prod⟩

private lemma measurePreserving_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) (μ₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    MeasurePreserving Prod.snd (μ₁.prod μ₂) μ₂ := ⟨measurable_snd, Measure.snd_prod⟩

/-! ### 0. Ulam–Harris tree product measure and subtree shifts -/

section TreeProduct

/-- Canonical product probability measure `μ^(List β)` on Ulam–Harris trees indexed by
`List β`. -/
def treeProductMeasure (β : Type*) {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Measure (List β → α) :=
  Measure.infinitePi fun _ : List β ↦ μ

/-- Defining infinite-product formula for `treeProductMeasure`. -/
theorem treeProductMeasure_def (β : Type*) {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    treeProductMeasure β μ = Measure.infinitePi fun _ : List β ↦ μ := (rfl)

/-- `treeProductMeasure β μ` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureTreeProductMeasure (β : Type*) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (treeProductMeasure β μ) := by
  rw [treeProductMeasure_def]; infer_instance

/-- Coordinate evaluation at `u : List β` is measure-preserving from `treeProductMeasure β μ` to
`μ`. -/
theorem measurePreserving_eval_treeProductMeasure (β : Type*) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (u : List β) :
    MeasurePreserving (fun ω : List β → α ↦ ω u) (treeProductMeasure β μ) μ := by
  rw [treeProductMeasure_def]
  exact measurePreserving_eval_infinitePi (fun _ : List β ↦ μ) u

/-- Subtree shift `ω ↦ (v ↦ ω (u ++ v))` re-rooting a tree configuration at node `u`. -/
def subtreeShift {β α : Type*} (u : List β) (ω : List β → α) : List β → α :=
  fun v ↦ ω (u ++ v)

/-- Evaluation formula for `subtreeShift`. -/
@[simp]
theorem subtreeShift_apply {β α : Type*} (u : List β) (ω : List β → α) (v : List β) :
    subtreeShift u ω v = ω (u ++ v) := (rfl)

/-- Shifting by the empty word `[]` is the identity. -/
@[simp]
theorem subtreeShift_nil {β α : Type*} (ω : List β → α) :
    subtreeShift ([] : List β) ω = ω := by
  ext v
  rw [subtreeShift_apply, List.nil_append]

/-- Composition law `subtreeShift (u ++ v) ω = subtreeShift v (subtreeShift u ω)`. -/
theorem subtreeShift_append {β α : Type*} (u v : List β) (ω : List β → α) :
    subtreeShift (u ++ v) ω = subtreeShift v (subtreeShift u ω) := by
  ext w; simp [subtreeShift, List.append_assoc]

/-- Measurability of `subtreeShift u`. -/
@[fun_prop]
theorem measurable_subtreeShift {β α : Type*} [MeasurableSpace α] (u : List β) :
    Measurable (subtreeShift (α := α) u) :=
  measurable_pi_iff.2 fun v ↦ measurable_pi_apply (u ++ v)

/-- Pushing `treeProductMeasure β μ` forward along `subtreeShift u` preserves the measure. -/
theorem treeProductMeasure_map_subtreeShift {β α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (u : List β) :
    (treeProductMeasure β μ).map (subtreeShift u) = treeProductMeasure β μ := by
  rw [treeProductMeasure_def]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List β ↦ μ)
    (fun _ _ h ↦ List.append_cancel_left h)

/-- `subtreeShift u` is measure-preserving on `treeProductMeasure β μ`. -/
theorem measurePreserving_subtreeShift {β α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (u : List β) :
    MeasurePreserving (subtreeShift u) (treeProductMeasure β μ) (treeProductMeasure β μ) :=
  ⟨measurable_subtreeShift u, treeProductMeasure_map_subtreeShift μ u⟩

private lemma iIndepFun_subtreeShift_singleton_id {β α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    iIndepFun (fun j : β ↦ subtreeShift (α := α) [j]) (treeProductMeasure β μ) := by
  classical
  rw [treeProductMeasure_def, iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hsets
    let A : Set (List β) := {w | ∃ v, w = a :: v}
    let B : Set (List β) := {w | ∃ i ∈ s, ∃ v, w = i :: v}
    have hdisj : Disjoint A B := Set.disjoint_left.2 fun w ⟨v₁, hw₁⟩ ⟨i, hi, v₂, hw₂⟩ ↦ by
      rw [hw₁] at hw₂
      exact ha ((List.cons.inj hw₂).1 ▸ hi)
    have hd := TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : List β ↦ μ) hdisj
    let gA : (↥A → α) → (List β → α) := fun x v ↦ x ⟨a :: v, v, rfl⟩
    let gB : (↥B → α) → (↥s → List β → α) := fun x i v ↦ x ⟨i.1 :: v, i.1, i.2, v, rfl⟩
    have hgA : Measurable gA := measurable_pi_iff.2 fun v ↦ measurable_pi_apply _
    have hgB : Measurable gB :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun v ↦ measurable_pi_apply _
    have hind : IndepFun (subtreeShift (α := α) [a])
        (fun ω (i : ↥s) ↦ subtreeShift [i.1] ω) (Measure.infinitePi fun _ : List β ↦ μ) :=
      hd.comp hgA hgB
    have hB_meas : MeasurableSet (Set.univ.pi fun i : ↥s ↦ sets i.1) :=
      MeasurableSet.univ_pi fun i ↦ hsets i.1 (Finset.mem_insert_of_mem i.2)
    have hpre : (fun ω (i : ↥s) ↦ subtreeShift [i.1] ω) ⁻¹'
        (Set.univ.pi fun i : ↥s ↦ sets i.1) =
        ⋂ i ∈ s, subtreeShift [i] ⁻¹' sets i := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_iInter, Subtype.forall]
    have hbi : (⋂ i ∈ insert a s, subtreeShift (α := α) [i] ⁻¹' sets i) =
        subtreeShift [a] ⁻¹' sets a ∩ ⋂ i ∈ s, subtreeShift [i] ⁻¹' sets i := by
      ext ω; simp
    rw [hbi, Finset.prod_insert ha, ← hpre,
      hind.measure_inter_preimage_eq_mul (sets a) (Set.univ.pi fun i : ↥s ↦ sets i.1)
        (hsets a (Finset.mem_insert_self a s)) hB_meas,
      hpre, ih fun i hi ↦ hsets i (Finset.mem_insert_of_mem hi)]

/-- Under `treeProductMeasure β μ`, any measurable observable composed with the first-generation
child subtree shifts `(subtreeShift [j])_{j : β}` forms a mutually independent family. -/
theorem iIndepFun_subtreeShift_singleton {β α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : (List β → α) → γ} (hf : Measurable f) :
    iIndepFun (fun j : β ↦ fun ω : List β → α ↦ f (subtreeShift [j] ω))
      (treeProductMeasure β μ) :=
  (iIndepFun_subtreeShift_singleton_id μ).comp (fun _ : β ↦ f) (fun _ : β ↦ hf)

end TreeProduct

/-! ### 1. Canonical Ulam–Harris random-branching cascade space -/

section TreeSpace

/-- Single-vertex distribution `κ ⊗ μ^ℕ` on `ℕ × (ℕ → ℝ)` assigning offspring count law `κ`
and independent identically distributed edge weights with law `μ`. -/
def mandelbrotVertexMeasure (κ : Measure ℕ) (μ : Measure ℝ) : Measure (ℕ × (ℕ → ℝ)) :=
  κ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)

/-- Defining product-measure formula for `mandelbrotVertexMeasure`. -/
theorem mandelbrotVertexMeasure_def (κ : Measure ℕ) (μ : Measure ℝ) :
    mandelbrotVertexMeasure κ μ = κ.prod (Measure.infinitePi fun _ : ℕ ↦ μ) := (rfl)

/-- `mandelbrotVertexMeasure κ μ` is a probability measure whenever `κ` and `μ` are probability
measures. -/
instance instIsProbabilityMeasureMandelbrotVertexMeasure (κ : Measure ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure κ] [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (mandelbrotVertexMeasure κ μ) := by
  rw [mandelbrotVertexMeasure_def]; infer_instance

/-- Canonical Ulam–Harris tree probability measure on `List ℕ → ℕ × (ℕ → ℝ)` with vertex
distribution `mandelbrotVertexMeasure κ μ`. -/
def mandelbrotTreeMeasure (κ : Measure ℕ) (μ : Measure ℝ) :
    Measure (List ℕ → ℕ × (ℕ → ℝ)) :=
  treeProductMeasure ℕ (mandelbrotVertexMeasure κ μ)

/-- Defining tree-product formula for `mandelbrotTreeMeasure`. -/
theorem mandelbrotTreeMeasure_def (κ : Measure ℕ) (μ : Measure ℝ) :
    mandelbrotTreeMeasure κ μ = treeProductMeasure ℕ (mandelbrotVertexMeasure κ μ) := (rfl)

/-- `mandelbrotTreeMeasure κ μ` is a probability measure whenever `κ` and `μ` are probability
measures. -/
instance instIsProbabilityMeasureMandelbrotTreeMeasure (κ : Measure ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure κ] [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (mandelbrotTreeMeasure κ μ) := by
  rw [mandelbrotTreeMeasure_def]; infer_instance

/-- Offspring count at the root vertex `[]` of a Mandelbrot cascade tree. -/
def mandelbrotRootCount (ω : List ℕ → ℕ × (ℕ → ℝ)) : ℕ := (ω []).1

/-- Defining evaluation formula for `mandelbrotRootCount`. -/
theorem mandelbrotRootCount_def (ω : List ℕ → ℕ × (ℕ → ℝ)) :
    mandelbrotRootCount ω = (ω []).1 := (rfl)

/-- Measurability of `mandelbrotRootCount`. -/
@[fun_prop]
theorem measurable_mandelbrotRootCount : Measurable mandelbrotRootCount :=
  measurable_fst.comp (measurable_pi_apply [])

/-- Weight attached to the `j`-th edge emanating from the root vertex `[]`. -/
def mandelbrotRootWeight (j : ℕ) (ω : List ℕ → ℕ × (ℕ → ℝ)) : ℝ := (ω []).2 j

/-- Defining evaluation formula for `mandelbrotRootWeight`. -/
theorem mandelbrotRootWeight_def (j : ℕ) (ω : List ℕ → ℕ × (ℕ → ℝ)) :
    mandelbrotRootWeight j ω = (ω []).2 j := (rfl)

/-- Measurability of `mandelbrotRootWeight j`. -/
@[fun_prop]
theorem measurable_mandelbrotRootWeight (j : ℕ) : Measurable (mandelbrotRootWeight j) :=
  (measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply []))

section TreeLaws

variable (κ : Measure ℕ) (μ : Measure ℝ) [IsProbabilityMeasure κ] [IsProbabilityMeasure μ]

private lemma measurePreserving_eval_mandelbrotTree (u : List ℕ) :
    MeasurePreserving (fun ω : List ℕ → ℕ × (ℕ → ℝ) ↦ ω u)
      (mandelbrotTreeMeasure κ μ) (mandelbrotVertexMeasure κ μ) :=
  measurePreserving_eval_treeProductMeasure ℕ (mandelbrotVertexMeasure κ μ) u

private lemma measurePreserving_rootWeights :
    MeasurePreserving (fun ω : List ℕ → ℕ × (ℕ → ℝ) ↦ (ω []).2)
      (mandelbrotTreeMeasure κ μ) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  (measurePreserving_snd_prod κ (Measure.infinitePi fun _ : ℕ ↦ μ)).comp
    (measurePreserving_eval_mandelbrotTree κ μ [])

/-- Under `mandelbrotTreeMeasure κ μ`, the root offspring count `mandelbrotRootCount` has law
`κ`. -/
theorem hasLaw_mandelbrotRootCount : HasLaw mandelbrotRootCount κ (mandelbrotTreeMeasure κ μ) :=
  ((measurePreserving_fst_prod κ (Measure.infinitePi fun _ : ℕ ↦ μ)).comp
    (measurePreserving_eval_mandelbrotTree κ μ [])).hasLaw

/-- Under `mandelbrotTreeMeasure κ μ`, each root edge weight `mandelbrotRootWeight j` has law
`μ`. -/
theorem hasLaw_mandelbrotRootWeight (j : ℕ) :
    HasLaw (mandelbrotRootWeight j) μ (mandelbrotTreeMeasure κ μ) :=
  ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j).comp
    (measurePreserving_rootWeights κ μ)).hasLaw

/-- Under `mandelbrotTreeMeasure κ μ`, the root edge weights `(mandelbrotRootWeight j)_{j : ℕ}`
are mutually independent. -/
theorem iIndepFun_mandelbrotRootWeight :
    iIndepFun mandelbrotRootWeight (mandelbrotTreeMeasure κ μ) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_mandelbrotRootWeight]
  have hmap : (mandelbrotTreeMeasure κ μ).map (fun ω i ↦ mandelbrotRootWeight i ω) =
      Measure.infinitePi fun _ : ℕ ↦ μ := (measurePreserving_rootWeights κ μ).map_eq
  rw [hmap]
  exact congrArg Measure.infinitePi (funext fun j ↦ (hasLaw_mandelbrotRootWeight κ μ j).map_eq.symm)

/-- Under `mandelbrotTreeMeasure κ μ`, the root offspring count `mandelbrotRootCount` is
independent of the entire sequence of root edge weights. -/
theorem indepFun_mandelbrotRootCount_mandelbrotRootWeights :
    IndepFun mandelbrotRootCount (fun ω j ↦ mandelbrotRootWeight j ω)
      (mandelbrotTreeMeasure κ μ) :=
  (indepFun_iff_hasLaw_prodMk_prod (hasLaw_mandelbrotRootCount κ μ)
    (measurePreserving_rootWeights κ μ).hasLaw).mpr
    (measurePreserving_eval_mandelbrotTree κ μ []).hasLaw

/-- Under `mandelbrotTreeMeasure κ μ`, the root offspring count `mandelbrotRootCount` is
independent of each root edge weight `mandelbrotRootWeight j`. -/
theorem indepFun_mandelbrotRootCount_mandelbrotRootWeight (j : ℕ) :
    IndepFun mandelbrotRootCount (mandelbrotRootWeight j) (mandelbrotTreeMeasure κ μ) :=
  (indepFun_mandelbrotRootCount_mandelbrotRootWeights κ μ).comp measurable_id
    (measurable_pi_apply j)

/-- Under `mandelbrotTreeMeasure κ μ`, the root label `ω []` is independent of the entire family
of first-generation child subtrees `(subtreeShift [j] ω)_{j : ℕ}`. -/
theorem indepFun_eval_nil_subtreeShift_all :
    IndepFun (fun ω : List ℕ → ℕ × (ℕ → ℝ) ↦ ω [])
      (fun ω (j : ℕ) ↦ subtreeShift [j] ω) (mandelbrotTreeMeasure κ μ) := by
  have hind : IndepFun (fun ω : List ℕ → ℕ × (ℕ → ℝ) ↦ ({[]} : Set (List ℕ)).domRestrict ω)
      (fun ω : List ℕ → ℕ × (ℕ → ℝ) ↦ ({[]} : Set (List ℕ))ᶜ.domRestrict ω)
      (mandelbrotTreeMeasure κ μ) := by
    rw [mandelbrotTreeMeasure_def, treeProductMeasure_def]
    exact TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : List ℕ ↦ mandelbrotVertexMeasure κ μ) disjoint_compl_right
  exact hind.comp (measurable_pi_apply (⟨[], rfl⟩ : ↥({[]} : Set (List ℕ))))
    (measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun v ↦
      measurable_pi_apply (⟨j :: v, List.cons_ne_nil j v⟩ : ↥({[]} : Set (List ℕ))ᶜ))

/-- Canonical root-and-subtree decomposition
`ω ↦ (mandelbrotRootCount ω, ((ω []).2, fun j ↦ subtreeShift [j] ω))`
is measure-preserving from `mandelbrotTreeMeasure κ μ` to
`κ.prod ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦
mandelbrotTreeMeasure κ μ))`. -/
theorem measurePreserving_mandelbrotDecomp :
    MeasurePreserving
      (fun ω : List ℕ → ℕ × (ℕ → ℝ) ↦
        (mandelbrotRootCount ω, (fun j ↦ mandelbrotRootWeight j ω, fun j ↦ subtreeShift [j] ω)))
      (mandelbrotTreeMeasure κ μ)
      (κ.prod ((Measure.infinitePi fun _ : ℕ ↦ μ).prod
        (Measure.infinitePi fun _ : ℕ ↦ mandelbrotTreeMeasure κ μ))) := by
  refine ⟨measurable_mandelbrotRootCount.prodMk
      ((measurable_pi_iff.2 measurable_mandelbrotRootWeight).prodMk
        (measurable_pi_iff.2 fun j ↦ measurable_subtreeShift [j])), ?_⟩
  have hsub_indep : iIndepFun (fun j (ω : List ℕ → ℕ × (ℕ → ℝ)) ↦ subtreeShift [j] ω)
      (mandelbrotTreeMeasure κ μ) := by
    have h0 := iIndepFun_subtreeShift_singleton (β := ℕ) (mandelbrotVertexMeasure κ μ)
      (measurable_id : Measurable (id : (List ℕ → ℕ × (ℕ → ℝ)) → _))
    simpa only [mandelbrotTreeMeasure_def, id_eq] using h0
  have hsub_law := hsub_indep.hasLaw_infinitePi
    (fun j ↦ (measurePreserving_subtreeShift (mandelbrotVertexMeasure κ μ) [j]).hasLaw)
    (measurable_pi_iff.2 fun j ↦ measurable_subtreeShift [j]).aemeasurable
  have hpair_law := (indepFun_eval_nil_subtreeShift_all κ μ).hasLaw_prod
    (measurePreserving_eval_mandelbrotTree κ μ []).hasLaw hsub_law
  exact ((measurePreserving_prodAssoc κ (Measure.infinitePi fun _ : ℕ ↦ μ)
    (Measure.infinitePi fun _ : ℕ ↦ mandelbrotTreeMeasure κ μ)).fun_comp_hasLaw hpair_law).map_eq

/-- Under `mandelbrotTreeMeasure κ μ`, the root weight sequence is independent of the child
subtree family `(subtreeShift [j] ω)_{j : ℕ}`. -/
theorem indepFun_mandelbrotRootWeights_subtreeShift :
    IndepFun (fun ω j ↦ mandelbrotRootWeight j ω) (fun ω (j : ℕ) ↦ subtreeShift [j] ω)
      (mandelbrotTreeMeasure κ μ) := by
  let Q₁ := Measure.infinitePi fun _ : ℕ ↦ μ
  let Q₂ := Measure.infinitePi fun _ : ℕ ↦ mandelbrotTreeMeasure κ μ
  have hmp_snd := (measurePreserving_snd_prod κ (Q₁.prod Q₂)).comp
    (measurePreserving_mandelbrotDecomp κ μ)
  exact (indepFun_iff_hasLaw_prodMk_prod (measurePreserving_rootWeights κ μ).hasLaw
    ((measurePreserving_snd_prod Q₁ Q₂).comp hmp_snd).hasLaw).mpr hmp_snd.hasLaw

/-- Under `mandelbrotTreeMeasure κ μ`, the root offspring count `mandelbrotRootCount` is
independent of `(mandelbrotRootWeight, (subtreeShift [j] ·)_{j : ℕ})`. -/
theorem indepFun_mandelbrotRootCount_prod_mandelbrotRootWeights_subtreeShift :
    IndepFun mandelbrotRootCount
      (fun ω ↦ (fun j ↦ mandelbrotRootWeight j ω, fun j ↦ subtreeShift [j] ω))
      (mandelbrotTreeMeasure κ μ) := by
  let Q₀ := (Measure.infinitePi fun _ : ℕ ↦ μ).prod
    (Measure.infinitePi fun _ : ℕ ↦ mandelbrotTreeMeasure κ μ)
  have hdecomp := measurePreserving_mandelbrotDecomp κ μ
  exact (indepFun_iff_hasLaw_prodMk_prod (hasLaw_mandelbrotRootCount κ μ)
    ((measurePreserving_snd_prod κ Q₀).comp hdecomp).hasLaw).mpr hdecomp.hasLaw

end TreeLaws

end TreeSpace

/-! ### 2. Generation-$n$ Mandelbrot cascade and path-sum expansion -/

section MandelbrotGen

/-- Generation-`n` Mandelbrot cascade `Y_n(ω)` defined by the top-down branching recursion:
`Y_0(ω) = 1` and `Y_{n+1}(ω) = b⁻¹ * ∑_{0 ≤ j < N(ω)} W_j(ω) * Y_n(θ_{[j]} ω)`. -/
def mandelbrotGen (b : ℝ) : ℕ → (List ℕ → ℕ × (ℕ → ℝ)) → ℝ
  | 0, _ => 1
  | n + 1, ω =>
      b⁻¹ * ∑ j ∈ Finset.range (ω []).1, (ω []).2 j * mandelbrotGen b n (subtreeShift [j] ω)

/-- Zero-generation value `Y_0(ω) = 1` of the Mandelbrot cascade. -/
@[simp, grind =]
theorem mandelbrotGen_zero (b : ℝ) (ω : List ℕ → ℕ × (ℕ → ℝ)) :
    mandelbrotGen b 0 ω = 1 := (rfl)

/-- Top-down branching recursion for `mandelbrotGen b (n + 1)`. -/
theorem mandelbrotGen_succ (b : ℝ) (n : ℕ) (ω : List ℕ → ℕ × (ℕ → ℝ)) :
    mandelbrotGen b (n + 1) ω =
      b⁻¹ * ∑ j ∈ Finset.range (ω []).1,
        (ω []).2 j * mandelbrotGen b n (subtreeShift [j] ω) := (rfl)

/-- Generation-`1` formula `Y_1(ω) = b⁻¹ * ∑_{0 ≤ j < N(ω)} W_j(ω)` for the Mandelbrot cascade. -/
theorem mandelbrotGen_one (b : ℝ) (ω : List ℕ → ℕ × (ℕ → ℝ)) :
    mandelbrotGen b 1 ω = b⁻¹ * ∑ j ∈ Finset.range (ω []).1, (ω []).2 j := by
  simp [mandelbrotGen_succ]

/-- Measurability of `mandelbrotGen b n`. -/
@[fun_prop]
theorem measurable_mandelbrotGen (b : ℝ) (n : ℕ) : Measurable (mandelbrotGen b n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hm_pair : Measurable (fun ω : List ℕ → ℕ × (ℕ → ℝ) ↦ ((ω []).1, ω)) :=
      (measurable_fst.comp (measurable_pi_apply [])).prodMk measurable_id
    have hm_sum : Measurable (fun p : ℕ × (List ℕ → ℕ × (ℕ → ℝ)) ↦
        b⁻¹ * ∑ j ∈ Finset.range p.1, (p.2 []).2 j * mandelbrotGen b n (subtreeShift [j] p.2)) :=
      measurable_from_prod_countable_right fun k ↦ by
        dsimp only
        exact measurable_const.mul (Finset.measurable_sum (Finset.range k) fun j _ ↦ by fun_prop)
    have hcomp : mandelbrotGen b (n + 1) = (fun p : ℕ × (List ℕ → ℕ × (ℕ → ℝ)) ↦
        b⁻¹ * ∑ j ∈ Finset.range p.1, (p.2 []).2 j * mandelbrotGen b n (subtreeShift [j] p.2)) ∘
        fun ω ↦ ((ω []).1, ω) := rfl
    rw [hcomp]; exact hm_sum.comp hm_pair

private lemma ae_all_nonneg_mandelbrotTree (κ : Measure ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure κ] [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) :
    ∀ᵐ ω ∂(mandelbrotTreeMeasure κ μ), ∀ (u : List ℕ) (j : ℕ), 0 ≤ (ω u).2 j := by
  rw [ae_all_iff]; intro u; rw [ae_all_iff]; intro j
  have hmp := ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j).comp
    (measurePreserving_snd_prod κ (Measure.infinitePi fun _ : ℕ ↦ μ))).comp
    (measurePreserving_eval_mandelbrotTree κ μ u)
  have hmap : (mandelbrotTreeMeasure κ μ).map
      (fun ω : List ℕ → ℕ × (ℕ → ℝ) ↦ (ω u).2 j) = μ := hmp.map_eq
  have hiff := ae_map_iff (μ := mandelbrotTreeMeasure κ μ)
    (f := fun ω : List ℕ → ℕ × (ℕ → ℝ) ↦ (ω u).2 j) (p := fun x : ℝ ↦ 0 ≤ x)
    hmp.measurable.aemeasurable measurableSet_Ici
  rw [← hiff, hmap, ae_iff]; convert hμ using 2; ext x; simp

/-- Almost-sure nonnegativity of `mandelbrotGen b n` when `0 < b` and `μ (Iio 0) = 0`. -/
theorem ae_nonneg_mandelbrotGen {κ : Measure ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure μ]
    {b : ℝ} (hb : 0 < b) (hμ : μ (Iio 0) = 0) (n : ℕ) :
    ∀ᵐ ω ∂(mandelbrotTreeMeasure κ μ), 0 ≤ mandelbrotGen b n ω := by
  filter_upwards [ae_all_nonneg_mandelbrotTree κ μ hμ] with ω hω
  suffices ∀ m u, 0 ≤ mandelbrotGen b m (subtreeShift u ω) by
    simpa [subtreeShift_nil] using this n []
  intro m; induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro u; rw [mandelbrotGen_succ]
    refine mul_nonneg (inv_nonneg.mpr hb.le) (Finset.sum_nonneg fun j _ ↦ ?_)
    rw [subtreeShift_apply, ← subtreeShift_append]
    exact mul_nonneg (by simpa only [List.append_nil] using hω u j) (ih (u ++ [j]))

/-- Each shifted generation-`n` cascade `mandelbrotGen b n ∘ subtreeShift [j]` is
equidistributed with `mandelbrotGen b n` under `mandelbrotTreeMeasure κ μ`. -/
theorem identDistrib_mandelbrotGen_subtreeShift (κ : Measure ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure κ] [IsProbabilityMeasure μ] (b : ℝ) (n j : ℕ) :
    IdentDistrib (fun ω ↦ mandelbrotGen b n (subtreeShift [j] ω)) (mandelbrotGen b n)
      (mandelbrotTreeMeasure κ μ) (mandelbrotTreeMeasure κ μ) :=
  ⟨((measurable_mandelbrotGen b n).comp (measurable_subtreeShift [j])).aemeasurable,
    (measurable_mandelbrotGen b n).aemeasurable, by
      have hcomp : (fun ω ↦ mandelbrotGen b n (subtreeShift [j] ω)) =
          mandelbrotGen b n ∘ subtreeShift [j] := rfl
      rw [hcomp, ← Measure.map_map (measurable_mandelbrotGen b n) (measurable_subtreeShift [j]),
        mandelbrotTreeMeasure_def, treeProductMeasure_map_subtreeShift]⟩

/-- The shifted generation-`n` cascades `(mandelbrotGen b n ∘ subtreeShift [j])_{j : ℕ}` are
mutually independent under `mandelbrotTreeMeasure κ μ`. -/
theorem iIndepFun_mandelbrotGen_subtreeShift (κ : Measure ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure κ] [IsProbabilityMeasure μ] (b : ℝ) (n : ℕ) :
    iIndepFun (fun j ω ↦ mandelbrotGen b n (subtreeShift [j] ω)) (mandelbrotTreeMeasure κ μ) := by
  simpa only [mandelbrotTreeMeasure_def] using
    iIndepFun_subtreeShift_singleton (β := ℕ) (mandelbrotVertexMeasure κ μ)
      (measurable_mandelbrotGen b n)

/-- The root offspring count `mandelbrotRootCount` is independent of
`mandelbrotGen b n ∘ subtreeShift [j]`. -/
theorem indepFun_mandelbrotRootCount_mandelbrotGen_subtreeShift (κ : Measure ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure κ] [IsProbabilityMeasure μ] (b : ℝ) (n j : ℕ) :
    IndepFun mandelbrotRootCount (fun ω ↦ mandelbrotGen b n (subtreeShift [j] ω))
      (mandelbrotTreeMeasure κ μ) :=
  ((indepFun_eval_nil_subtreeShift_all κ μ).comp measurable_fst (measurable_pi_apply j)).comp
    measurable_id (measurable_mandelbrotGen b n)

/-- Each root edge weight `mandelbrotRootWeight k` is independent of
`mandelbrotGen b n ∘ subtreeShift [j]`. -/
theorem indepFun_mandelbrotRootWeight_mandelbrotGen_subtreeShift (κ : Measure ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure κ] [IsProbabilityMeasure μ] (b : ℝ) (n k j : ℕ) :
    IndepFun (mandelbrotRootWeight k) (fun ω ↦ mandelbrotGen b n (subtreeShift [j] ω))
      (mandelbrotTreeMeasure κ μ) :=
  (indepFun_mandelbrotRootWeights_subtreeShift κ μ).comp (measurable_pi_apply k)
    ((measurable_mandelbrotGen b n).comp (measurable_pi_apply j))

/-- Set of alive Ulam–Harris paths of length `n` in the tree `ω`, defined recursively by
branching into `Finset.range (ω []).1` at the root. -/
def mandelbrotAliveWords : ℕ → (List ℕ → ℕ × (ℕ → ℝ)) → Finset (List ℕ)
  | 0, _ => {[]}
  | n + 1, ω =>
      (Finset.range (ω []).1).biUnion fun j ↦
        (mandelbrotAliveWords n (subtreeShift [j] ω)).image (j :: ·)

/-- At generation `0`, the only alive Ulam–Harris path is `[]`. -/
@[simp, grind =]
theorem mandelbrotAliveWords_zero (ω : List ℕ → ℕ × (ℕ → ℝ)) :
    mandelbrotAliveWords 0 ω = {[]} := (rfl)

/-- Top-down recursion for `mandelbrotAliveWords (n + 1)`. -/
theorem mandelbrotAliveWords_succ (n : ℕ) (ω : List ℕ → ℕ × (ℕ → ℝ)) :
    mandelbrotAliveWords (n + 1) ω =
      (Finset.range (ω []).1).biUnion fun j ↦
        (mandelbrotAliveWords n (subtreeShift [j] ω)).image (j :: ·) := (rfl)

/-- Every word in `mandelbrotAliveWords n ω` has length `n`. -/
theorem length_eq_of_mem_mandelbrotAliveWords {n : ℕ} {ω : List ℕ → ℕ × (ℕ → ℝ)}
    {u : List ℕ} (hu : u ∈ mandelbrotAliveWords n ω) : u.length = n := by
  induction n generalizing ω u with
  | zero =>
    rw [mandelbrotAliveWords_zero, Finset.mem_singleton] at hu; subst hu; rfl
  | succ n ih =>
    rw [mandelbrotAliveWords_succ, Finset.mem_biUnion] at hu
    rcases hu with ⟨j, _, hv⟩
    rw [Finset.mem_image] at hv; rcases hv with ⟨v, hv, rfl⟩
    simp [ih hv]

/-- Bottom-up expansion of `mandelbrotAliveWords (n + 1) ω` obtained by extending each alive
length-`n` word `u` by `0 ≤ j < (ω u).1`. -/
theorem mandelbrotAliveWords_succ_eq_biUnion (n : ℕ) (ω : List ℕ → ℕ × (ℕ → ℝ)) :
    mandelbrotAliveWords (n + 1) ω =
      (mandelbrotAliveWords n ω).biUnion fun u ↦
        (Finset.range (ω u).1).image (fun j ↦ u ++ [j]) := by
  induction n generalizing ω with
  | zero => ext w; simp [mandelbrotAliveWords_succ, mandelbrotAliveWords_zero, eq_comm]
  | succ n ih =>
    ext w
    rw [mandelbrotAliveWords_succ, Finset.mem_biUnion]
    conv_rhs => rw [mandelbrotAliveWords_succ, Finset.mem_biUnion]
    constructor
    · rintro ⟨k, hk, hmem⟩
      rw [Finset.mem_image] at hmem; rcases hmem with ⟨v, hv, rfl⟩
      rw [ih (subtreeShift [k] ω), Finset.mem_biUnion] at hv; rcases hv with ⟨u', hu', hmem'⟩
      rw [Finset.mem_image] at hmem'; rcases hmem' with ⟨j, hj, rfl⟩
      refine ⟨k :: u', Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_image.2 ⟨u', hu', rfl⟩⟩, ?_⟩
      exact Finset.mem_image.2 ⟨j, hj, by simp⟩
    · rintro ⟨u, hu, hmem⟩
      rw [Finset.mem_biUnion] at hu; rcases hu with ⟨k, hk, hu'⟩
      rw [Finset.mem_image] at hu' hmem
      rcases hu' with ⟨v, hv, rfl⟩; rcases hmem with ⟨j, hj, rfl⟩
      refine ⟨k, hk, Finset.mem_image.2 ⟨v ++ [j], ?_, by simp⟩⟩
      rw [ih (subtreeShift [k] ω)]
      exact Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_image.2 ⟨j, hj, by simp⟩⟩

/-- Product of edge weights along an Ulam–Harris word `u : List ℕ`. -/
def mandelbrotPathWeight : List ℕ → (List ℕ → ℕ × (ℕ → ℝ)) → ℝ
  | [], _ => 1
  | j :: u, ω => (ω []).2 j * mandelbrotPathWeight u (subtreeShift [j] ω)

/-- Path weight of the empty root word `[]` is `1`. -/
@[simp, grind =]
theorem mandelbrotPathWeight_nil (ω : List ℕ → ℕ × (ℕ → ℝ)) :
    mandelbrotPathWeight [] ω = 1 := (rfl)

/-- Recursive factorization of `mandelbrotPathWeight (j :: u)` at the root edge `j`. -/
theorem mandelbrotPathWeight_cons (j : ℕ) (u : List ℕ) (ω : List ℕ → ℕ × (ℕ → ℝ)) :
    mandelbrotPathWeight (j :: u) ω = (ω []).2 j * mandelbrotPathWeight u (subtreeShift [j] ω) :=
  (rfl)

/-- Appending a single child step `j` multiplies `mandelbrotPathWeight u ω` by `(ω u).2 j`. -/
theorem mandelbrotPathWeight_append_singleton (u : List ℕ) (j : ℕ) (ω : List ℕ → ℕ × (ℕ → ℝ)) :
    mandelbrotPathWeight (u ++ [j]) ω = mandelbrotPathWeight u ω * (ω u).2 j := by
  induction u generalizing ω with
  | nil => simp [mandelbrotPathWeight_cons]
  | cons k u ih =>
    simp only [List.cons_append, mandelbrotPathWeight_cons, ih (subtreeShift [k] ω),
      subtreeShift_apply, List.nil_append, mul_assoc]

/-- Multi-index path-sum expansion of the generation-`n` Mandelbrot cascade:
`Y_n(ω) = b^{-n} ∑_{u ∈ mandelbrotAliveWords n ω} mandelbrotPathWeight u ω`. -/
theorem mandelbrotGen_eq_sum_aliveWords (b : ℝ) (n : ℕ) (ω : List ℕ → ℕ × (ℕ → ℝ)) :
    mandelbrotGen b n ω =
      (b⁻¹) ^ n * ∑ u ∈ mandelbrotAliveWords n ω, mandelbrotPathWeight u ω := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    rw [mandelbrotGen_succ, mandelbrotAliveWords_succ, Finset.sum_biUnion]
    · have himg : ∀ j : ℕ, ∑ u ∈ (mandelbrotAliveWords n (subtreeShift [j] ω)).image (j :: ·),
          mandelbrotPathWeight u ω =
          ∑ v ∈ mandelbrotAliveWords n (subtreeShift [j] ω),
            (ω []).2 j * mandelbrotPathWeight v (subtreeShift [j] ω) := fun j ↦ by
        rw [Finset.sum_image fun _ _ _ _ h ↦ (List.cons.inj h).2]
        rfl
      simp_rw [himg, ← Finset.mul_sum, ih]
      have hfactor : ∑ j ∈ Finset.range (ω []).1,
          (ω []).2 j * ((b⁻¹) ^ n *
            ∑ v ∈ mandelbrotAliveWords n (subtreeShift [j] ω),
              mandelbrotPathWeight v (subtreeShift [j] ω)) =
          (b⁻¹) ^ n * ∑ j ∈ Finset.range (ω []).1,
            (ω []).2 j * ∑ v ∈ mandelbrotAliveWords n (subtreeShift [j] ω),
              mandelbrotPathWeight v (subtreeShift [j] ω) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfactor, ← mul_assoc, ← pow_succ']
    · intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.2 fun s hs₁ hs₂ ↦ ?_
      rw [Finset.mem_image] at hs₁ hs₂
      rcases hs₁ with ⟨v₁, _, rfl⟩; rcases hs₂ with ⟨v₂, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

/-- Multiplicative step expansion of `mandelbrotGen b (n + 1)` over generation-`n` alive words. -/
theorem mandelbrotGen_succ_eq_sum_aliveWords (b : ℝ) (n : ℕ) (ω : List ℕ → ℕ × (ℕ → ℝ)) :
    mandelbrotGen b (n + 1) ω =
      (b⁻¹) ^ n * ∑ u ∈ mandelbrotAliveWords n ω,
        mandelbrotPathWeight u ω * (b⁻¹ * ∑ j ∈ Finset.range (ω u).1, (ω u).2 j) := by
  rw [mandelbrotGen_eq_sum_aliveWords, mandelbrotAliveWords_succ_eq_biUnion, Finset.sum_biUnion]
  · have himg : ∀ u : List ℕ, ∑ w ∈ (Finset.range (ω u).1).image (fun j ↦ u ++ [j]),
        mandelbrotPathWeight w ω =
        mandelbrotPathWeight u ω * ∑ j ∈ Finset.range (ω u).1, (ω u).2 j := fun u ↦ by
      rw [Finset.sum_image fun _ _ _ _ h ↦ List.singleton_inj.mp (List.append_cancel_left h)]
      simp_rw [mandelbrotPathWeight_append_singleton, ← Finset.mul_sum]
    simp_rw [himg]
    have hfactor : ∑ u ∈ mandelbrotAliveWords n ω,
        mandelbrotPathWeight u ω * (b⁻¹ * ∑ j ∈ Finset.range (ω u).1, (ω u).2 j) =
        b⁻¹ * ∑ u ∈ mandelbrotAliveWords n ω,
          mandelbrotPathWeight u ω * ∑ j ∈ Finset.range (ω u).1, (ω u).2 j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hfactor, ← mul_assoc, ← pow_succ]
  · intro u₁ hu₁ u₂ hu₂ hne
    refine Finset.disjoint_left.2 fun s hs₁ hs₂ ↦ ?_
    rw [Finset.mem_image] at hs₁ hs₂
    rcases hs₁ with ⟨j₁, _, rfl⟩; rcases hs₂ with ⟨j₂, _, heq⟩
    have hlen : u₂.length = u₁.length :=
      (length_eq_of_mem_mandelbrotAliveWords hu₂).trans
        (length_eq_of_mem_mandelbrotAliveWords hu₁).symm
    exact hne (List.append_inj heq hlen).1.symm

end MandelbrotGen

end Papers.arxiv_2209_08872

end

end
