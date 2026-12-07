module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Favaro, Sandra Fortini, Stefano
   Peluchetti, "Large-width asymptotics for ReLU neural networks with $\alpha$-Stable
   initializations", arXiv:2206.08065 (v3), https://arxiv.org/abs/2206.08065. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2206_08065.Defs
public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Symmetric $\alpha$-stable weight initializations and product-measure realizations

This module formalizes the random weight initialization `W(0)` of Section 2 (`sec2`) of
Favaro, Fortini, and Peluchetti (`arXiv:2206.08065v3`), where all scalar first-layer and
second-layer weights are mutually independent with common symmetric centered `α`-stable law
`TauCeti.Probability.stableMeasure α 0 1 0`.

## Main declarations

* `Papers.arxiv_2206_08065.AlphaStableInit`: random initialization with i.i.d. symmetric
  `α`-stable scalar weights, plus neuron-level and layer-level independence consequences.
* `Papers.arxiv_2206_08065.canonicalInit`: canonical finite product-measure realization for
  any fixed width `m`.
* `Papers.arxiv_2206_08065.canonicalSharedInit`: single shared infinite-product probability
  space supporting `α`-stable initializations of all widths `m : ℕ` simultaneously.

## Source correspondence

* Section 2 (`sec2`, lines 242–247): `AlphaStableInit`, `canonicalInit`, `canonicalSharedInit`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08065

open MeasureTheory ProbabilityTheory Set

/-- An i.i.d. symmetric `α`-stable initialization `W(0)` of width `m` and input dimension `d`
on a measurable space `(Ω, P)`, with scalar weights distributed as `stableMeasure α 0 1 0`. -/
@[ext]
structure AlphaStableInit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (d m : ℕ) where
  /-- Random initial weight vector `W(0)`. -/
  W0 : Ω → NNWeights d m
  /-- Measurability of `W0`. -/
  measurable_W0 : Measurable W0
  /-- Mutual independence of all scalar first-layer and second-layer coordinates of `W0`. -/
  indep : iIndepFun
    (Sum.elim (fun (p : Fin m × Fin d) ω ↦ (W0 ω).w0 p.1 p.2)
      (fun (i : Fin m) ω ↦ (W0 ω).w i)) P
  /-- Marginal symmetric `α`-stable law of each first-layer coordinate. -/
  law_w0 : ∀ i r,
    HasLaw (fun ω ↦ (W0 ω).w0 i r) (TauCeti.Probability.stableMeasure α 0 1 0) P
  /-- Marginal symmetric `α`-stable law of each second-layer weight. -/
  law_w : ∀ i,
    HasLaw (fun ω ↦ (W0 ω).w i) (TauCeti.Probability.stableMeasure α 0 1 0) P

namespace AlphaStableInit

/-- The ambient measure `P` of an `AlphaStableInit` is a probability measure. -/
theorem isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {d m : ℕ} (init : AlphaStableInit P α d m) :
    IsProbabilityMeasure P :=
  init.indep.isProbabilityMeasure

@[fun_prop]
theorem measurable_w0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {d m : ℕ} (init : AlphaStableInit P α d m) (i : Fin m) :
    Measurable (fun ω ↦ (init.W0 ω).w0 i) :=
  (NNWeights.measurable_w0 i).comp init.measurable_W0

@[fun_prop]
theorem measurable_w0_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {d m : ℕ} (init : AlphaStableInit P α d m) (i : Fin m) (r : Fin d) :
    Measurable (fun ω ↦ (init.W0 ω).w0 i r) :=
  (PiLp.continuous_apply 2 _ r).measurable.comp (init.measurable_w0 i)

@[fun_prop]
theorem measurable_w {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {d m : ℕ} (init : AlphaStableInit P α d m) (i : Fin m) :
    Measurable (fun ω ↦ (init.W0 ω).w i) :=
  (NNWeights.measurable_w i).comp init.measurable_W0

/-- Mutual independence of the per-neuron weight pairs `((W0 ω).w0 i, (W0 ω).w i)` across
`i : Fin m`. -/
theorem iIndepFun_neurons {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {d m : ℕ} (init : AlphaStableInit P α d m) :
    iIndepFun (fun i ω ↦ ((init.W0 ω).w0 i, (init.W0 ω).w i)) P := by
  let Z : (Fin m × Fin d) ⊕ Fin m → Ω → ℝ :=
    Sum.elim (fun (p : Fin m × Fin d) ω ↦ (init.W0 ω).w0 p.1 p.2)
      (fun (i : Fin m) ω ↦ (init.W0 ω).w i)
  let B : Fin m → Set ((Fin m × Fin d) ⊕ Fin m) := fun i ↦
    {idx | match idx with | Sum.inl (i', _) => i' = i | Sum.inr i' => i' = i}
  have hZ_meas : ∀ idx, Measurable (Z idx) := by
    rintro (⟨i, r⟩ | i)
    · exact init.measurable_w0_coord i r
    · exact init.measurable_w i
  have h_neuron_meas : ∀ i : Fin m,
      Measurable[TauCeti.Probability.blockSigma Z (B i)]
        (fun ω ↦ ((init.W0 ω).w0 i, (init.W0 ω).w i)) := by
    intro i
    have h1 : Measurable[TauCeti.Probability.blockSigma Z (B i)]
        (fun ω ↦ (init.W0 ω).w0 i) := by
      have hw0_eq : (fun ω ↦ (init.W0 ω).w0 i) =
          WithLp.toLp 2 ∘ (fun ω r ↦ Z (Sum.inl (i, r)) ω) := by
        ext ω r
        rfl
      rw [hw0_eq]
      refine Measurable.comp (mα := TauCeti.Probability.blockSigma Z (B i))
        (WithLp.measurable_toLp 2 _) ?_
      exact @Measurable.of_eval Ω (Fin d) (fun _ ↦ ℝ)
        (TauCeti.Probability.blockSigma Z (B i)) _ _ fun r ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := B i)
          (i := Sum.inl (i, r)) rfl
    have h2 : Measurable[TauCeti.Probability.blockSigma Z (B i)]
        (fun ω ↦ (init.W0 ω).w i) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := B i)
        (i := Sum.inr i) rfl
    exact h1.prodMk h2
  have h_block_indep : iIndep (fun i ↦ TauCeti.Probability.blockSigma Z (B i)) P := by
    have := init.isProbabilityMeasure
    rw [iIndep_iff]
    intro S f hf
    induction S using Finset.induction with
    | empty => simp
    | @insert a S ha ih =>
      have hfS : ∀ i ∈ S, MeasurableSet[TauCeti.Probability.blockSigma Z (B i)] (f i) :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have h_disj : Disjoint (B a) (⋃ i ∈ S, B i) := by
        rw [Set.disjoint_iUnion_right]
        intro i
        rw [Set.disjoint_iUnion_right]
        intro hi
        refine Set.disjoint_left.mpr ?_
        rintro (⟨i', _⟩ | i') h1 h2
        · change i' = a at h1
          change i' = i at h2
          exact ha (h1 ▸ h2 ▸ hi)
        · change i' = a at h1
          change i' = i at h2
          exact ha (h1 ▸ h2 ▸ hi)
      have h_ind := TauCeti.Probability.indep_blockSigma_of_disjoint init.indep hZ_meas h_disj
      have hfa : MeasurableSet[TauCeti.Probability.blockSigma Z (B a)] (f a) :=
        hf a (Finset.mem_insert_self a S)
      have hfS_biInter :
          MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ i ∈ S, B i)] (⋂ i ∈ S, f i) := by
        refine S.measurableSet_biInter fun i hi ↦ ?_
        exact TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hi) _ (hfS i hi)
      have hinter :=
        ((indep_iff_forall_indepSet P).mp h_ind _ _ hfa hfS_biInter).measure_inter_eq_mul
      rw [Finset.set_biInter_insert, Finset.prod_insert ha, hinter, ih hfS]
  rw [iIndepFun_iff_iIndep]
  exact iIndep_of_iIndep_of_le h_block_indep fun i ↦ (h_neuron_meas i).comap_le

/-- Mutual independence of the first-layer neuron weight vectors `(W0 ω).w0 i` across
`i : Fin m`. -/
theorem iIndepFun_w0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {d m : ℕ} (init : AlphaStableInit P α d m) :
    iIndepFun (fun i ω ↦ (init.W0 ω).w0 i) P :=
  init.iIndepFun_neurons.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)

/-- Mutual independence of the second-layer neuron weights `(W0 ω).w i` across `i : Fin m`. -/
theorem iIndepFun_w {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {d m : ℕ} (init : AlphaStableInit P α d m) :
    iIndepFun (fun i ω ↦ (init.W0 ω).w i) P :=
  init.iIndepFun_neurons.comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd)

/-- Mutual independence of the coordinates `(W0 ω).w0 i r` across `r : Fin d` for a fixed
neuron `i`. -/
theorem iIndepFun_w0_coords {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {d m : ℕ} (init : AlphaStableInit P α d m) (i : Fin m) :
    iIndepFun (fun r ω ↦ (init.W0 ω).w0 i r) P :=
  init.indep.precomp (g := fun r ↦ Sum.inl (i, r)) fun _ _ h ↦ by
    simpa using h

/-- Independence of the entire first-layer weight family `ω ↦ (W0 ω).w0` and the entire
second-layer weight family `ω ↦ (W0 ω).w`. -/
theorem indepFun_w0_w {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {d m : ℕ} (init : AlphaStableInit P α d m) :
    IndepFun (fun ω i ↦ (init.W0 ω).w0 i) (fun ω i ↦ (init.W0 ω).w i) P := by
  have h_sum : IndepFun (fun ω (p : Fin m × Fin d) ↦ (init.W0 ω).w0 p.1 p.2)
      (fun ω i ↦ (init.W0 ω).w i) P :=
    init.indep.indepFun_fun_sumElim
      (fun p ↦ init.measurable_w0_coord p.1 p.2)
      (fun i ↦ init.measurable_w i)
  have hφ : Measurable (fun (f : Fin m × Fin d → ℝ) (i : Fin m) ↦
      WithLp.toLp 2 (fun r : Fin d ↦ f (i, r))) :=
    measurable_pi_iff.mpr fun i ↦
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (i, r))
  exact h_sum.comp hφ measurable_id

/-- Independence of `(W0 ω).w0 i` and `(W0 ω).w i` at each neuron `i : Fin m`. -/
theorem indepFun_w0_w_at {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {d m : ℕ} (init : AlphaStableInit P α d m) (i : Fin m) :
    IndepFun (fun ω ↦ (init.W0 ω).w0 i) (fun ω ↦ (init.W0 ω).w i) P :=
  init.indepFun_w0_w.comp (measurable_pi_apply i) (measurable_pi_apply i)

/-- Law of each first-layer neuron weight vector `(W0 ω).w0 i`. -/
theorem hasLaw_w0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {d m : ℕ} (init : AlphaStableInit P α d m) (i : Fin m) :
    HasLaw (fun ω ↦ (init.W0 ω).w0 i)
      ((Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.stableMeasure α 0 1 0)).map
        (WithLp.toLp 2)) P := by
  have hpi : HasLaw (fun ω r ↦ (init.W0 ω).w0 i r)
      (Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.stableMeasure α 0 1 0)) P :=
    (init.iIndepFun_w0_coords i).hasLaw_pi (fun r ↦ init.law_w0 i r)
  have hfun : (fun ω ↦ (init.W0 ω).w0 i) =
      (WithLp.toLp 2) ∘ (fun ω r ↦ (init.W0 ω).w0 i r) := by
    ext ω r
    rfl
  refine ⟨(init.measurable_w0 i).aemeasurable, ?_⟩
  rw [hfun, ← Measure.map_map (WithLp.measurable_toLp 2 _)
    (measurable_pi_iff.mpr fun r ↦ init.measurable_w0_coord i r), hpi.map_eq]

/-- First-layer neuron weight vectors `(W0 ω).w0 i` and `(W0 ω).w0 i'` are identically
distributed. -/
theorem identDistrib_w0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {d m : ℕ} (init : AlphaStableInit P α d m) (i i' : Fin m) :
    IdentDistrib (fun ω ↦ (init.W0 ω).w0 i) (fun ω ↦ (init.W0 ω).w0 i') P P :=
  ⟨(init.measurable_w0 i).aemeasurable, (init.measurable_w0 i').aemeasurable,
    (init.hasLaw_w0 i).map_eq.trans (init.hasLaw_w0 i').map_eq.symm⟩

/-- Second-layer neuron weights `(W0 ω).w i` and `(W0 ω).w i'` are identically
distributed. -/
theorem identDistrib_w {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {d m : ℕ} (init : AlphaStableInit P α d m) (i i' : Fin m) :
    IdentDistrib (fun ω ↦ (init.W0 ω).w i) (fun ω ↦ (init.W0 ω).w i') P P :=
  ⟨(init.measurable_w i).aemeasurable, (init.measurable_w i').aemeasurable,
    (init.law_w i).map_eq.trans (init.law_w i').map_eq.symm⟩

/-- Law of the neuron weight pair `((W0 ω).w0 i, (W0 ω).w i)`. -/
theorem hasLaw_neuron {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {d m : ℕ} (init : AlphaStableInit P α d m) (i : Fin m) :
    HasLaw (fun ω ↦ ((init.W0 ω).w0 i, (init.W0 ω).w i))
      (((Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.stableMeasure α 0 1 0)).map
        (WithLp.toLp 2)).prod (TauCeti.Probability.stableMeasure α 0 1 0)) P := by
  have := init.isProbabilityMeasure
  exact ⟨((init.measurable_w0 i).prodMk (init.measurable_w i)).aemeasurable,
    (indepFun_iff_hasLaw_prodMk_prod (init.hasLaw_w0 i) (init.law_w i)).mp
      (init.indepFun_w0_w_at i) |>.map_eq⟩

/-- Neuron weight pairs `((W0 ω).w0 i, (W0 ω).w i)` are identically distributed across
`i : Fin m`. -/
theorem identDistrib_neuron {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {d m : ℕ} (init : AlphaStableInit P α d m) (i i' : Fin m) :
    IdentDistrib (fun ω ↦ ((init.W0 ω).w0 i, (init.W0 ω).w i))
      (fun ω ↦ ((init.W0 ω).w0 i', (init.W0 ω).w i')) P P :=
  ⟨((init.measurable_w0 i).prodMk (init.measurable_w i)).aemeasurable,
    ((init.measurable_w0 i').prodMk (init.measurable_w i')).aemeasurable,
    (init.hasLaw_neuron i).map_eq.trans (init.hasLaw_neuron i').map_eq.symm⟩

end AlphaStableInit

/-- Canonical product sample space for a fixed width-`m` `α`-stable initialization. -/
abbrev canonicalInitSpace (d m : ℕ) :=
  (Fin m × Fin d) ⊕ Fin m → ℝ

/-- Canonical product measure on `canonicalInitSpace d m` with i.i.d. `stableMeasure α 0 1 0`
marginals. -/
def canonicalInitMeasure (α : ℝ) (d m : ℕ) : Measure (canonicalInitSpace d m) :=
  Measure.pi (fun _ ↦ TauCeti.Probability.stableMeasure α 0 1 0)

/-- Unapplied definition of `canonicalInitMeasure`. -/
theorem canonicalInitMeasure_def (α : ℝ) (d m : ℕ) :
    canonicalInitMeasure α d m =
      Measure.pi (fun _ : (Fin m × Fin d) ⊕ Fin m ↦
        TauCeti.Probability.stableMeasure α 0 1 0) := by
  rfl

/-- Canonical initial weight map `ω ↦ W(0)(ω)` on `canonicalInitSpace d m`. -/
def canonicalInitW0 {d m : ℕ} (ω : canonicalInitSpace d m) : NNWeights d m :=
  NNWeights.mk (fun i ↦ WithLp.toLp 2 (fun r ↦ ω (Sum.inl (i, r))))
    (fun i ↦ ω (Sum.inr i))

@[simp]
theorem canonicalInitW0_w0 {d m : ℕ} (ω : canonicalInitSpace d m) (i : Fin m) (r : Fin d) :
    (canonicalInitW0 ω).w0 i r = ω (Sum.inl (i, r)) := by
  simp [canonicalInitW0]

@[simp]
theorem canonicalInitW0_w {d m : ℕ} (ω : canonicalInitSpace d m) (i : Fin m) :
    (canonicalInitW0 ω).w i = ω (Sum.inr i) := by
  simp [canonicalInitW0]

/-- `canonicalInitMeasure α d m` is a probability measure whenever `α ∈ (0, 2]`. -/
theorem isProbabilityMeasure_canonicalInitMeasure {α : ℝ} (hα : α ∈ Set.Ioc 0 2)
    (d m : ℕ) :
    IsProbabilityMeasure (canonicalInitMeasure α d m) := by
  have _hprob := TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) hα
    (by norm_num) 1 0
  rw [canonicalInitMeasure_def]
  infer_instance

/-- Canonical inhabited `AlphaStableInit` for fixed width `m` on `canonicalInitMeasure α d m`. -/
def canonicalInit {α : ℝ} (hα : α ∈ Set.Ioc 0 2) (d m : ℕ) :
    AlphaStableInit (canonicalInitMeasure α d m) α d m where
  W0 := canonicalInitW0
  measurable_W0 := by
    refine NNWeights.measurable_mk ?_ ?_
    · refine measurable_pi_iff.mpr fun i ↦
        (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun r ↦ ?_)
      exact measurable_pi_apply (Sum.inl (i, r))
    · refine measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inr i)
  indep := by
    have _hprob := TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) hα
      (by norm_num) 1 0
    have hind : iIndepFun (fun idx (ω : canonicalInitSpace d m) ↦ ω idx)
        (canonicalInitMeasure α d m) :=
      iIndepFun_pi (μ := fun _ ↦ TauCeti.Probability.stableMeasure α 0 1 0)
        (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)
    convert hind using 1
    funext idx ω
    rcases idx with ⟨i, r⟩ | i <;> simp
  law_w0 i r := by
    have _hprob := TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) hα
      (by norm_num) 1 0
    rw [canonicalInitMeasure_def]
    simpa only [canonicalInitW0_w0] using
      (measurePreserving_eval (fun _ : (Fin m × Fin d) ⊕ Fin m ↦
        TauCeti.Probability.stableMeasure α 0 1 0) (Sum.inl (i, r))).hasLaw
  law_w i := by
    have _hprob := TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) hα
      (by norm_num) 1 0
    rw [canonicalInitMeasure_def]
    simpa only [canonicalInitW0_w] using
      (measurePreserving_eval (fun _ : (Fin m × Fin d) ⊕ Fin m ↦
        TauCeti.Probability.stableMeasure α 0 1 0) (Sum.inr i)).hasLaw

/-- Coordinate index type for a single shared probability space accommodating all widths `m : ℕ`
simultaneously. -/
abbrev SharedInitIndex (d : ℕ) :=
  (m : ℕ) × ((Fin m × Fin d) ⊕ Fin m)

/-- Single shared product sample space supporting `α`-stable initializations of all widths
`m : ℕ`. -/
abbrev canonicalSharedSpace (d : ℕ) :=
  SharedInitIndex d → ℝ

/-- Single shared product probability measure on `canonicalSharedSpace d`. -/
def canonicalSharedMeasure (α : ℝ) (d : ℕ) : Measure (canonicalSharedSpace d) :=
  Measure.infinitePi (fun _ ↦ TauCeti.Probability.stableMeasure α 0 1 0)

/-- Unapplied definition of `canonicalSharedMeasure`. -/
theorem canonicalSharedMeasure_def (α : ℝ) (d : ℕ) :
    canonicalSharedMeasure α d =
      Measure.infinitePi (fun _ : SharedInitIndex d ↦
        TauCeti.Probability.stableMeasure α 0 1 0) := by
  rfl

/-- Width-`m` weight map extracted from a sample in `canonicalSharedSpace d`. -/
def canonicalSharedW0 {d : ℕ} (m : ℕ) (ω : canonicalSharedSpace d) : NNWeights d m :=
  NNWeights.mk (fun i ↦ WithLp.toLp 2 (fun r ↦ ω ⟨m, Sum.inl (i, r)⟩))
    (fun i ↦ ω ⟨m, Sum.inr i⟩)

@[simp]
theorem canonicalSharedW0_w0 {d : ℕ} (m : ℕ) (ω : canonicalSharedSpace d)
    (i : Fin m) (r : Fin d) :
    (canonicalSharedW0 m ω).w0 i r = ω ⟨m, Sum.inl (i, r)⟩ := by
  simp [canonicalSharedW0]

@[simp]
theorem canonicalSharedW0_w {d : ℕ} (m : ℕ) (ω : canonicalSharedSpace d) (i : Fin m) :
    (canonicalSharedW0 m ω).w i = ω ⟨m, Sum.inr i⟩ := by
  simp [canonicalSharedW0]

/-- `canonicalSharedMeasure α d` is a probability measure whenever `α ∈ (0, 2]`. -/
theorem isProbabilityMeasure_canonicalSharedMeasure {α : ℝ} (hα : α ∈ Set.Ioc 0 2)
    (d : ℕ) :
    IsProbabilityMeasure (canonicalSharedMeasure α d) := by
  have _hprob := TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) hα
    (by norm_num) 1 0
  rw [canonicalSharedMeasure_def]
  infer_instance

/-- Canonical width-`m` `AlphaStableInit` realized on the single shared probability space
`(canonicalSharedSpace d, canonicalSharedMeasure α d)` for every `m : ℕ`. -/
def canonicalSharedInit {α : ℝ} (hα : α ∈ Set.Ioc 0 2) (d m : ℕ) :
    AlphaStableInit (canonicalSharedMeasure α d) α d m where
  W0 := canonicalSharedW0 m
  measurable_W0 := by
    refine NNWeights.measurable_mk ?_ ?_
    · refine measurable_pi_iff.mpr fun i ↦
        (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun r ↦ ?_)
      exact measurable_pi_apply (⟨m, Sum.inl (i, r)⟩ : SharedInitIndex d)
    · refine measurable_pi_iff.mpr fun i ↦
        measurable_pi_apply (⟨m, Sum.inr i⟩ : SharedInitIndex d)
  indep := by
    have _hprob := TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) hα
      (by norm_num) 1 0
    have hind : iIndepFun (fun idx (ω : canonicalSharedSpace d) ↦ ω idx)
        (canonicalSharedMeasure α d) :=
      iIndepFun_infinitePi (P := fun _ : SharedInitIndex d ↦
        TauCeti.Probability.stableMeasure α 0 1 0) (X := fun _ (x : ℝ) ↦ x)
        (fun _ ↦ measurable_id)
    have hpre := hind.precomp
      (g := fun idx : (Fin m × Fin d) ⊕ Fin m ↦ (⟨m, idx⟩ : SharedInitIndex d))
      fun _ _ h ↦ by simpa using h
    convert hpre using 1
    funext idx ω
    rcases idx with ⟨i, r⟩ | i <;> simp
  law_w0 i r := by
    have _hprob := TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) hα
      (by norm_num) 1 0
    rw [canonicalSharedMeasure_def]
    simpa only [canonicalSharedW0_w0] using
      (⟨(measurable_pi_apply (⟨m, Sum.inl (i, r)⟩ : SharedInitIndex d)).aemeasurable,
        Measure.infinitePi_map_eval
          (fun _ : SharedInitIndex d ↦ TauCeti.Probability.stableMeasure α 0 1 0)
          (⟨m, Sum.inl (i, r)⟩ : SharedInitIndex d)⟩ :
        HasLaw (fun ω : canonicalSharedSpace d ↦ ω (⟨m, Sum.inl (i, r)⟩ : SharedInitIndex d))
          _ _)
  law_w i := by
    have _hprob := TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) hα
      (by norm_num) 1 0
    rw [canonicalSharedMeasure_def]
    simpa only [canonicalSharedW0_w] using
      (⟨(measurable_pi_apply (⟨m, Sum.inr i⟩ : SharedInitIndex d)).aemeasurable,
        Measure.infinitePi_map_eval
          (fun _ : SharedInitIndex d ↦ TauCeti.Probability.stableMeasure α 0 1 0)
          (⟨m, Sum.inr i⟩ : SharedInitIndex d)⟩ :
        HasLaw (fun ω : canonicalSharedSpace d ↦ ω (⟨m, Sum.inr i⟩ : SharedInitIndex d))
          _ _)

end Papers.arxiv_2206_08065
